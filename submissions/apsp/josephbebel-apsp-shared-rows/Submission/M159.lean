module

public import Submission.M129
public import Submission.M135
public import Submission.M138
public import Submission.M141
public import Submission.M144
public import Submission.M145
public import Submission.M153
public import Submission.M155
public import Submission.M156
public import Submission.M157
public import Submission.M158
public import Submission.M161
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
# WP5a: decoder / mask / numeric side of `Sr2lnkrtTuAsNU9Hyp`, structures (`ModSr2LayNestedKindRamTuAsWP5aa`)
GENERATED: field statements are verbatim copies of `ModSr2LayNestedKindRamTuAsNU9a`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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

/-- The decided name-bit mask `en_rs8` (child name bits `NS`). -/
def sr2lnkrtTuAsWP5a_nsMask {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (xq : ℕ → Sr2lcEdge numR numJ nPv) : ℕ → ℕ → Bool := fun q p =>
  decide (p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp)
    (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val))
    (Γ.tag t (π (xq q).2.1).val)
    (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)))


/-- WP5a bundle: exactly the decoder/mask/numeric fields of `Sr2lnkrtTuAsNU9Hyp`. -/
structure Sr2lnkrtTuAsWP5aDec : Type where
  ec_FT : Sr2lnkrexrF
  ec_FA : Sr2lnkrexrF
  ec_wm : ℕ
  ec_X : ℕ
  hbody : cfg.bEc = sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA ec_FT ec_FA Λ
  htb : cfg.tbEc = sr2lnkrtTuAsNU8ClT h.t Λ h.Kc ec_FT ec_FA ec_wm ec_X ks
  hMl : ∀ q < pl.nE, sr2lnkrtEdTtL ec_FT ec_FA Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb
  hlX : ∀ q < pl.nE, pl.lv (pl.ec.te q) ≤ ec_X
  hwA : ∀ y ∈ ec_FA.wl, y ≤ ec_wm
  hwT : ∀ y ∈ ec_FT.wl, y ≤ ec_wm
  ec_hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t ec_FA.wl.length ec_FT.wl.length ec_wm (ec_FA.bs Λ h.t h.Kc ks).prod (ec_FT.bs Λ h.t h.Kc ks).prod ec_X : ℕ) : ℤ) ≤ lim.word
  hPA : h.PA = Γ.PA t
  hT : ec_FT.nk = 2
  hA : ec_FA.nk = 5
  hbA : ec_FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hbT : ec_FT.bs Λ h.t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT
  hth : h.t = t
  hcls : ∀ x : Sr2lcEdge numR numJ nPv, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val
  eg_FT : Sr2lnkrexrF
  eg_FA : Sr2lnkrexrF
  eg_wm : ℕ
  eg_X : ℕ
  eg_HY : List ℕ
  eg_hbody : cfg.bEg = sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE eg_FT eg_FA eg_HY Λ
  eg_htb : cfg.tbEg = sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) eg_FA.wl.length eg_FT.wl.length eg_wm eg_X (eg_FA.bs Λ h.t h.Kc ks).prod eg_HY.length + 400
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hFT : eg_FT.bs Λ t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)
  hFA : eg_FA.bs Λ t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hHY : ∀ i, eg_HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 = if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent)
  eg_hT : eg_FT.nk = 2
  eg_hA : eg_FA.nk = 5
  haX : ∀ q < pl.nE, w8 q 4 ≤ eg_X
  eg_hwA : ∀ y ∈ eg_FA.wl, y ≤ eg_wm
  eg_hwT : ∀ y ∈ eg_FT.wl, y ≤ eg_wm
  hwY : ∀ y ∈ eg_HY, y ≤ eg_wm
  hW16 : ((16 * ((eg_FA.bs Λ h.t h.Kc ks).prod + 2 ^ eg_wm + 2) : ℕ) : ℤ) ≤ lim.word
  eg_hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t eg_FA.wl.length eg_FT.wl.length eg_wm (eg_FA.bs Λ h.t h.Kc ks).prod (eg_FT.bs Λ h.t h.Kc ks).prod eg_X + eg_HY.length) : ℕ) : ℤ) ≤ lim.word
  er_X : ℕ
  er_N8 : ℕ
  er_PV8 : ℕ
  er_Cb8 : ℕ
  er_Y8 : ℕ
  er_sPV8 : ℕ
  er_sN8 : ℕ
  er_tS8 : ℕ
  er_tF8 : ℕ
  er_eS8 : ℕ → ℕ → Sr2lnkrexE
  er_eF8 : ℕ → ℕ → Sr2lnkrexE
  er_rs8 : ℕ → ℕ → Bool
  er_fb8 : ℕ → ℕ → Bool
  er_hbody : cfg.bEr = sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE er_sPV8 er_sN8 er_eS8 er_eF8
  er_htb : cfg.tbEr = sr2lnkrtTuNxErT er_N8 er_tS8 er_tF8 er_Cb8 er_X er_Y8 + 405
  hsN : er_sN8 < sr2lnkrtTuLayK
  hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sN8 = er_N8
  hsP : er_sPV8 < sr2lnkrtTuLayK
  er_hvP : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sPV8 = er_PV8
  hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eS8 env er_N8 (fun p => if er_rs8 q p then 1 else 0) er_tS8
  hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eF8 env er_N8 (fun p => if er_fb8 q p then 1 else 0) er_tF8
  hCb : ∀ q < pl.nE, ((Finset.range er_N8).filter fun p => er_rs8 q p).card ≤ er_Cb8
  hX : ∀ q < pl.nE, w8 q 1 ≤ er_X
  hP1 : 1 ≤ er_PV8
  hY : er_PV8 ≤ er_Y8
  er_hW : (sr2lnkrtTuNxErB er_N8 er_Cb8 er_X er_Y8 : ℤ) ≤ lim.word
  hNW : (er_N8 : ℤ) ≤ lim.word
  hPV : er_PV8 = Γ.PV t
  hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < er_N8 ∧ er_rs8 q p = true
  hfm : ∀ q < pl.nE, ∀ p < er_N8, er_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  en_X : ℕ
  en_N8 : ℕ
  en_nP8 : ℕ
  en_nJ8 : ℕ
  en_PA8 : ℕ
  en_nPv8 : ℕ
  en_Cb8 : ℕ
  en_Y8 : ℕ
  en_sPOOL8 : ℕ
  en_sPA8 : ℕ
  en_snPv8 : ℕ
  en_sN8 : ℕ
  en_snP8 : ℕ
  en_snJ8 : ℕ
  en_tS8 : ℕ
  en_tF8 : ℕ
  en_eS8 : ℕ → ℕ → Sr2lnkrexE
  en_eF8 : ℕ → ℕ → Sr2lnkrexE
  en_rs8 : ℕ → ℕ → Bool
  en_fb8 : ℕ → ℕ → Bool
  en_a18 : ℕ → ℕ
  en_hbody : cfg.bEn = sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE en_sPOOL8 en_sPA8 en_snPv8 en_sN8 en_snP8 en_snJ8 en_eS8 en_eF8
  en_htb : cfg.tbEn = sr2lnkrtTuNxEnT en_N8 en_tS8 en_tF8 en_X en_Y8 + 815
  hsN' : en_sN8 < sr2lnkrtTuLayK
  hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sN8 = en_N8
  hsP' : en_snP8 < sr2lnkrtTuLayK
  hvP' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snP8 = en_nP8
  hsJ' : en_snJ8 < sr2lnkrtTuLayK
  hvJ' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snJ8 = en_nJ8
  hsO : en_sPOOL8 < sr2lnkrtTuLayK
  hvO : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPOOL8 = h.POOL
  hsA : en_sPA8 < sr2lnkrtTuLayK
  hvA : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPA8 = en_PA8
  en_hsN : en_snPv8 < sr2lnkrtTuLayK
  en_hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snPv8 = en_nPv8
  en_hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eS8 env en_N8 (fun p => if en_rs8 q p then 1 else 0) en_tS8
  en_hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eF8 env en_N8 (fun p => if en_fb8 q p then 1 else 0) en_tF8
  en_hCb : ∀ q < pl.nE, ((Finset.range en_N8).filter fun p => en_rs8 q p).card ≤ en_Cb8
  hj : ∀ q < pl.nE, w8 q 2 ≤ en_X
  hJ : en_nJ8 ≤ en_X
  ha : ∀ q < pl.nE, en_a18 q ≤ en_X
  hPv : en_nPv8 ≤ en_X
  hnP1 : 1 ≤ en_nP8
  hnP : en_nP8 ≤ en_Y8
  hPA1 : 1 ≤ en_PA8
  en_hPA : en_PA8 ≤ en_Y8
  en_hW : (sr2lnkrtTuNxEnB en_N8 en_Cb8 en_X en_Y8 : ℤ) ≤ lim.word
  en_hNW : (en_N8 : ℤ) ≤ lim.word
  hnPW : (en_nP8 : ℤ) ≤ lim.word
  hnJW : (en_nJ8 : ℤ) ≤ lim.word
  hnP8 : en_nP8 = nP
  hnJ8 : en_nJ8 = numJ
  hPA8 : en_PA8 = Γ.PA t
  hnPv8 : en_nPv8 = nPv
  ha1 : ∀ q < pl.nE, en_a18 q = (π (xq q).2.1).val
  en_hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < en_N8 ∧ en_rs8 q p = true
  en_hfm : ∀ q < pl.nE, ∀ p < en_N8, en_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  hZb : cfg.Zb = Zb
  htG : 1 ≤ t * sr2lnklG ent
  hWpos : 1 ≤ Γ.nktW
  hKc : 1 ≤ Γ.Kc
  sig_FT : Sr2lnkrexrF
  sig_TabT : List ℕ
  sig_MetaT : List ℕ
  sig_WM0T : List ℕ
  sig_WM1T : List ℕ
  sig_JT : ℕ
  sig_WmT : ℕ
  sig_RmT : ℕ
  sig_MT : ℕ
  sig_WnT : ℕ
  sig_mkT : ℕ
  sig_XT : ℕ
  sig_wmT : ℕ
  sig_wm0T : ℕ
  sig_wm1T : ℕ
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_JT sig_WmT sig_RmT sig_MT sig_WnT sig_mkT sig_XT sig_wmT sig_wm0T sig_wm1T
  sig_FP : Sr2lnkrexrF
  sig_TabP : List ℕ
  sig_MetaP : List ℕ
  sig_WM0P : List ℕ
  sig_WM1P : List ℕ
  sig_JP : ℕ
  sig_WmP : ℕ
  sig_RmP : ℕ
  sig_MP : ℕ
  sig_WnP : ℕ
  sig_mkP : ℕ
  sig_XP : ℕ
  sig_wmP : ℕ
  sig_wm0P : ℕ
  sig_wm1P : ℕ
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_JP sig_WmP sig_RmP sig_MP sig_WnP sig_mkP sig_XP sig_wmP sig_wm0P sig_wm1P
  sig_FE : Sr2lnkrexrF
  sig_TabE : List ℕ
  sig_MetaE : List ℕ
  sig_WM0E : List ℕ
  sig_WM1E : List ℕ
  sig_HYE : List ℕ
  sig_JE : ℕ
  sig_WmE : ℕ
  sig_RmE : ℕ
  sig_ME : ℕ
  sig_WnE : ℕ
  sig_mkE : ℕ
  sig_XE : ℕ
  sig_wmE : ℕ
  sig_wm0E : ℕ
  sig_wm1E : ℕ
  sig_wyE : ℕ
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_JE sig_WmE sig_RmE sig_ME sig_WnE sig_mkE sig_XE sig_wmE sig_wm0E sig_wm1E sig_wyE
  hmkT : sig_mkT = pl.sig.N
  heT : pl.sig.eT = sr2lnkrtTuNxTB sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_FT Λ sig_WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)
  htT : pl.sig.tT = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0T.length sig_wm0T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT)) (sr2lnkrtTuNxT1T sig_WM1T.length sig_wm1T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT) (15 + 80 + sr2lnkrexeTDL sig_XT (sig_FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FT.nk) sig_FT.wl.length sig_wmT)) sig_WmT sig_WnT sig_mkT
  hvT : ∀ τ < h.nT, ∀ p < sig_mkT, pl.sig.vT τ p = sr2lnkrtTuNxMkV ks sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabT sig_MetaT sig_WM0T sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 sig_TabT sig_MetaT sig_WM1T sig_FT Λ h.t h.Kc ks sig_WnT (pl.xv τ) p)
  hmkP : sig_mkP = pl.sig.N
  heP : pl.sig.eP = sr2lnkrtTuNxTB sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_FP Λ sig_WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)
  htP : pl.sig.tP = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0P.length sig_wm0P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP)) (sr2lnkrtTuNxT1T sig_WM1P.length sig_wm1P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP) (15 + 80 + sr2lnkrexeTDL sig_XP (sig_FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FP.nk) sig_FP.wl.length sig_wmP)) sig_WmP sig_WnP sig_mkP
  hvP : ∀ τ < h.nT, ∀ p < sig_mkP, pl.sig.vP τ p = sr2lnkrtTuNxMkV ks sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabP sig_MetaP sig_WM0P sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 sig_TabP sig_MetaP sig_WM1P sig_FP Λ h.t h.Kc ks sig_WnP (pl.lv τ) p)
  hmkE : sig_mkE = pl.sig.N
  heE : pl.sig.eE = sr2lnkrtTuNxEB sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_FE Λ sig_WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)
  htE : pl.sig.tE = sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T sig_WM0E.length sig_wm0E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE)) (sr2lnkrtTuNxT1T sig_WM1E.length sig_wm1E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE) (15 + 80 + sr2lnkrexeTDL sig_XE (sig_FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FE.nk) sig_FE.wl.length sig_wmE + 15 * sig_HYE.length + 30 * sig_wyE + 600)) sig_WmE sig_WnE sig_mkE
  hvE : ∀ τ < h.nT, ∀ p < sig_mkE, pl.sig.vE τ p = sr2lnkrtTuNxMkV ks sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 sig_TabE sig_MetaE sig_WM0E sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 sig_TabE sig_MetaE sig_WM1E sig_HYE sig_FE Λ h.t h.Kc ks sig_WnE (pl.κv τ) p)

/-- Free data (not canonical): stage slots, expressions, sig-table data, cfg anchors. -/
structure Sr2lnkrtTuAsWP5aFree : Type where
  cfg_hb : ℕ
  cfg_phSrc : ℕ
  er_sPV8 : ℕ
  er_sN8 : ℕ
  er_tS8 : ℕ
  er_tF8 : ℕ
  er_eS8 : ℕ → ℕ → Sr2lnkrexE
  er_eF8 : ℕ → ℕ → Sr2lnkrexE
  en_sPOOL8 : ℕ
  en_sPA8 : ℕ
  en_snPv8 : ℕ
  en_sN8 : ℕ
  en_snP8 : ℕ
  en_snJ8 : ℕ
  en_tS8 : ℕ
  en_tF8 : ℕ
  en_eS8 : ℕ → ℕ → Sr2lnkrexE
  en_eF8 : ℕ → ℕ → Sr2lnkrexE
  sig_FT : Sr2lnkrexrF
  sig_TabT : List ℕ
  sig_MetaT : List ℕ
  sig_WM0T : List ℕ
  sig_WM1T : List ℕ
  sig_JT : ℕ
  sig_WmT : ℕ
  sig_RmT : ℕ
  sig_MT : ℕ
  sig_WnT : ℕ
  sig_XT : ℕ
  sig_wmT : ℕ
  sig_wm0T : ℕ
  sig_wm1T : ℕ
  sig_FP : Sr2lnkrexrF
  sig_TabP : List ℕ
  sig_MetaP : List ℕ
  sig_WM0P : List ℕ
  sig_WM1P : List ℕ
  sig_JP : ℕ
  sig_WmP : ℕ
  sig_RmP : ℕ
  sig_MP : ℕ
  sig_WnP : ℕ
  sig_XP : ℕ
  sig_wmP : ℕ
  sig_wm0P : ℕ
  sig_wm1P : ℕ
  sig_FE : Sr2lnkrexrF
  sig_TabE : List ℕ
  sig_MetaE : List ℕ
  sig_WM0E : List ℕ
  sig_WM1E : List ℕ
  sig_HYE : List ℕ
  sig_JE : ℕ
  sig_WmE : ℕ
  sig_RmE : ℕ
  sig_ME : ℕ
  sig_WnE : ℕ
  sig_XE : ℕ
  sig_wmE : ℕ
  sig_wm0E : ℕ
  sig_wm1E : ℕ
  sig_wyE : ℕ
/-- **WP5a residual hypotheses**: the facts of the decoder side of `Sr2lnkrtTuAsNU9Hyp` that are NOT derived
in `sr2lnkrtTuAsWP5a_dec` (word/space bounds, header-slot values, mask-builder rules, numeric records, positivity),
plus the inputs supplied by other packages (`hpl hcfg hks`, NU10 word bounds `hwb eg_hwb en_hwb ha1b hlW hnJZ hnPvZ`). -/
structure Sr2lnkrtTuAsWP5aRes (Fr : Sr2lnkrtTuAsWP5aFree) : Prop where
  -- inputs from other packages
  hks : ks = Γ.ks
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := Fr.cfg_hb, Zb := Zb, phSrc := Fr.cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := Fr.er_sPV8, er_sN8 := Fr.er_sN8, er_tS8 := Fr.er_tS8, er_tF8 := Fr.er_tF8, er_eS8 := Fr.er_eS8, er_eF8 := Fr.er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := Fr.en_sPOOL8, en_sPA8 := Fr.en_sPA8, en_snPv8 := Fr.en_snPv8, en_sN8 := Fr.en_sN8, en_snP8 := Fr.en_snP8, en_snJ8 := Fr.en_snJ8, en_tS8 := Fr.en_tS8, en_tF8 := Fr.en_tF8, en_eS8 := Fr.en_eS8, en_eF8 := Fr.en_eF8 } { sig_FT := Fr.sig_FT, sig_TabT := Fr.sig_TabT, sig_MetaT := Fr.sig_MetaT, sig_WM0T := Fr.sig_WM0T, sig_WM1T := Fr.sig_WM1T, sig_WmT := Fr.sig_WmT, sig_RmT := Fr.sig_RmT, sig_WnT := Fr.sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := Fr.sig_XT, sig_wmT := Fr.sig_wmT, sig_wm0T := Fr.sig_wm0T, sig_wm1T := Fr.sig_wm1T, sig_FP := Fr.sig_FP, sig_TabP := Fr.sig_TabP, sig_MetaP := Fr.sig_MetaP, sig_WM0P := Fr.sig_WM0P, sig_WM1P := Fr.sig_WM1P, sig_WmP := Fr.sig_WmP, sig_RmP := Fr.sig_RmP, sig_WnP := Fr.sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := Fr.sig_XP, sig_wmP := Fr.sig_wmP, sig_wm0P := Fr.sig_wm0P, sig_wm1P := Fr.sig_wm1P, sig_FE := Fr.sig_FE, sig_TabE := Fr.sig_TabE, sig_MetaE := Fr.sig_MetaE, sig_WM0E := Fr.sig_WM0E, sig_WM1E := Fr.sig_WM1E, sig_WmE := Fr.sig_WmE, sig_RmE := Fr.sig_RmE, sig_WnE := Fr.sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := Fr.sig_XE, sig_wmE := Fr.sig_wmE, sig_wm0E := Fr.sig_wm0E, sig_wm1E := Fr.sig_wm1E, sig_HYE := Fr.sig_HYE, sig_wyE := Fr.sig_wyE } Dm h Λ ks
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  ha1b : ∀ q < pl.nE, (π (xq q).2.1).val ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hnJZ : numJ ≤ Zb
  hnPvZ : nPv ≤ Zb
  -- residual decoder facts
  hMl : ∀ q < pl.nE, sr2lnkrtEdTtL (sr2lnkrtTuAsNU11_ecFT Γ) (sr2lnkrtTuAsNU11_FA Γ) Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb
  ec_hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkrtTuAsNU11_FA Γ).wl.length (sr2lnkrtTuAsNU11_ecFT Γ).wl.length (sr2lnkrtTuAsNU11_wm Γ Z) ((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod ((sr2lnkrtTuAsNU11_ecFT Γ).bs Λ h.t h.Kc ks).prod Zb : ℕ) : ℤ) ≤ lim.word
  hPA : h.PA = Γ.PA t
  hth : h.t = t
  hcls : ∀ x : Sr2lcEdge numR numJ nPv, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hW16 : ((16 * (((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod + 2 ^ (sr2lnkrtTuAsNU11_wm Γ Z) + 2) : ℕ) : ℤ) ≤ lim.word
  eg_hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkrtTuAsNU11_FA Γ).wl.length (sr2lnkrtTuAsNU11_egFT Γ Z).wl.length (sr2lnkrtTuAsNU11_wm Γ Z) ((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod ((sr2lnkrtTuAsNU11_egFT Γ Z).bs Λ h.t h.Kc ks).prod Zb + (sr2lnkrtTuAsNU11_HY Γ Z).length) : ℕ) : ℤ) ≤ lim.word
  hsN : Fr.er_sN8 < sr2lnkrtTuLayK
  hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.er_sN8 = (Γ.nktNPos t)
  hsP : Fr.er_sPV8 < sr2lnkrtTuLayK
  er_hvP : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.er_sPV8 = (Γ.PV t)
  hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.er_eS8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq) q p then 1 else 0) Fr.er_tS8
  hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.er_eF8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) q p then 1 else 0) Fr.er_tF8
  hP1 : 1 ≤ (Γ.PV t)
  er_hW : (sr2lnkrtTuNxErB (Γ.nktNPos t) (Γ.nktNPos t) Zb (Γ.PV t) : ℤ) ≤ lim.word
  hNW : ((Γ.nktNPos t) : ℤ) ≤ lim.word
  hsN' : Fr.en_sN8 < sr2lnkrtTuLayK
  hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_sN8 = (Γ.nktNPos t)
  hsP' : Fr.en_snP8 < sr2lnkrtTuLayK
  hvP' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_snP8 = nP
  hsJ' : Fr.en_snJ8 < sr2lnkrtTuLayK
  hvJ' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_snJ8 = numJ
  hsO : Fr.en_sPOOL8 < sr2lnkrtTuLayK
  hvO : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_sPOOL8 = h.POOL
  hsA : Fr.en_sPA8 < sr2lnkrtTuLayK
  hvA : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_sPA8 = (Γ.PA t)
  en_hsN : Fr.en_snPv8 < sr2lnkrtTuLayK
  en_hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_snPv8 = nPv
  en_hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.en_eS8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq) q p then 1 else 0) Fr.en_tS8
  en_hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.en_eF8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) q p then 1 else 0) Fr.en_tF8
  hnP1 : 1 ≤ nP
  hPA1 : 1 ≤ (Γ.PA t)
  en_hW : (sr2lnkrtTuNxEnB (Γ.nktNPos t) (Γ.nktNPos t) Zb (max nP (Γ.PA t)) : ℤ) ≤ lim.word
  en_hNW : ((Γ.nktNPos t) : ℤ) ≤ lim.word
  hnPW : (nP : ℤ) ≤ lim.word
  hnJW : (numJ : ℤ) ≤ lim.word
  htG : 1 ≤ t * sr2lnklG ent
  hWpos : 1 ≤ Γ.nktW
  hKc : 1 ≤ Γ.Kc
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WM1T Fr.sig_JT Fr.sig_WmT Fr.sig_RmT Fr.sig_MT Fr.sig_WnT (Γ.nktNPos t) Fr.sig_XT Fr.sig_wmT Fr.sig_wm0T Fr.sig_wm1T
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WM1P Fr.sig_JP Fr.sig_WmP Fr.sig_RmP Fr.sig_MP Fr.sig_WnP (Γ.nktNPos t) Fr.sig_XP Fr.sig_wmP Fr.sig_wm0P Fr.sig_wm1P
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ Fr.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WM1E Fr.sig_HYE Fr.sig_JE Fr.sig_WmE Fr.sig_RmE Fr.sig_ME Fr.sig_WnE (Γ.nktNPos t) Fr.sig_XE Fr.sig_wmE Fr.sig_wm0E Fr.sig_wm1E Fr.sig_wyE
  hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM1T Fr.sig_FT Λ h.t h.Kc ks Fr.sig_WnT (pl.xv τ) p)
  hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM1P Fr.sig_FP Λ h.t h.Kc ks Fr.sig_WnP (pl.lv τ) p)
  hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM1E Fr.sig_HYE Fr.sig_FE Λ h.t h.Kc ks Fr.sig_WnE (pl.κv τ) p)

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
# WP5a: the decoder-side bundle lemma `sr2lnkrtTuAsWP5a_dec` (`ModSr2LayNestedKindRamTuAsWP5ab`)

Prefix `sr2lnkrtTuAsWP5a`. Agent WP5a.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG Finset

theorem sr2lnkrtTuAsWP5a_Gpos {t G : ℕ} (h : 1 ≤ t * G) : 0 < G := by
  rcases Nat.eq_zero_or_pos G with h0 | h0
  · subst h0; simp at h
  · exact h0

theorem sr2lnkrtTuAsWP5a_card (N : ℕ) (f : ℕ → Bool) : ((Finset.range N).filter fun p => f p).card ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem sr2lnkrtTuAsWP5a_hSmN {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (xq : ℕ → Sr2lcEdge numR numJ nPv) (nE : ℕ) :
    ∀ q < nE, ∀ p, p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < Γ.nktNPos t ∧ sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq q p = true := by
  intro q _ p
  unfold sr2lnkrtTuAsWP5a_nsMask
  rw [decide_eq_true_iff]
  constructor
  · intro hp
    refine ⟨?_, hp⟩
    have h1 : p ∈ Γ.nktReal t := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    unfold Sr2lnklGeo.nktReal at h1
    exact Finset.mem_range.mp (Finset.mem_filter.mp h1).1
  · exact fun h => h.2

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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


/-- **WP5a bundle lemma.** The decoder / mask / numeric fields of `Sr2lnkrtTuAsNU9Hyp` from the residual structure. -/
noncomputable def sr2lnkrtTuAsWP5a_dec (Fr : Sr2lnkrtTuAsWP5aFree)
    (R : Sr2lnkrtTuAsWP5aRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr) :
    Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8 where
  ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ)
  ec_FA := (sr2lnkrtTuAsNU11_FA Γ)
  ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z)
  ec_X := Zb
  hbody := by rw [R.hcfg]; rfl
  htb := by rw [R.hcfg]; rfl
  hMl := R.hMl
  hlX := fun q _ => R.hlW _
  hwA := sr2lnkrtTuAsNU11_hwA Γ Z
  hwT := sr2lnkrtTuAsNU11_hwT Γ Z
  ec_hW := R.ec_hW
  hPA := R.hPA
  hT := rfl
  hA := rfl
  hbA := by rw [R.hth]; exact sr2lnkrtTuAsNU11_hbA Γ t h.Kc Λ ks R.hG R.hks R.eg_hKc
  hbT := by rw [R.hth]; exact sr2lnkrtTuAsNU11_hbT Γ Z t h.Kc Λ ks R.hG R.hks R.eg_hKc
  hth := R.hth
  hcls := R.hcls
  eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z)
  eg_FA := (sr2lnkrtTuAsNU11_FA Γ)
  eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z)
  eg_X := Zb
  eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z)
  eg_hbody := by rw [R.hcfg]; rfl
  eg_htb := by rw [R.hcfg]; rfl
  eg_hKc := R.eg_hKc
  hG := R.hG
  hFT := by exact sr2lnkrtTuAsNU11_hFT Γ Z t h.Kc Λ ks R.hG R.hks R.eg_hKc
  hFA := by exact sr2lnkrtTuAsNU11_hbA Γ t h.Kc Λ ks R.hG R.hks R.eg_hKc
  hHY := sr2lnkrtTuAsNU11_hHY Γ Z (sr2lnkrtTuAsWP5a_Gpos R.htG)
  eg_hT := rfl
  eg_hA := rfl
  haX := R.eg_hwb
  eg_hwA := sr2lnkrtTuAsNU11_hwA Γ Z
  eg_hwT := sr2lnkrtTuAsNU11_eg_hwT Γ Z
  hwY := sr2lnkrtTuAsNU11_hwY Γ Z
  hW16 := R.hW16
  eg_hW := R.eg_hW
  er_X := Zb
  er_N8 := (Γ.nktNPos t)
  er_PV8 := (Γ.PV t)
  er_Cb8 := (Γ.nktNPos t)
  er_Y8 := (Γ.PV t)
  er_sPV8 := Fr.er_sPV8
  er_sN8 := Fr.er_sN8
  er_tS8 := Fr.er_tS8
  er_tF8 := Fr.er_tF8
  er_eS8 := Fr.er_eS8
  er_eF8 := Fr.er_eF8
  er_rs8 := (sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq)
  er_fb8 := (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq)
  er_hbody := by rw [R.hcfg]; rfl
  er_htb := by rw [R.hcfg]; rfl
  hsN := R.hsN
  hvN := R.hvN
  hsP := R.hsP
  er_hvP := R.er_hvP
  hRS := R.hRS
  hF := R.hF
  hCb := fun q _ => sr2lnkrtTuAsWP5a_card _ _
  hX := R.hwb
  hP1 := R.hP1
  hY := le_refl _
  er_hW := R.er_hW
  hNW := R.hNW
  hPV := rfl
  hSm := sr2lnkrtTuAsNU11_hSm Γ Z t fp π xq _ rfl pl.nE
  hfm := fun _ _ _ _ => rfl
  en_X := Zb
  en_N8 := (Γ.nktNPos t)
  en_nP8 := nP
  en_nJ8 := numJ
  en_PA8 := (Γ.PA t)
  en_nPv8 := nPv
  en_Cb8 := (Γ.nktNPos t)
  en_Y8 := (max nP (Γ.PA t))
  en_sPOOL8 := Fr.en_sPOOL8
  en_sPA8 := Fr.en_sPA8
  en_snPv8 := Fr.en_snPv8
  en_sN8 := Fr.en_sN8
  en_snP8 := Fr.en_snP8
  en_snJ8 := Fr.en_snJ8
  en_tS8 := Fr.en_tS8
  en_tF8 := Fr.en_tF8
  en_eS8 := Fr.en_eS8
  en_eF8 := Fr.en_eF8
  en_rs8 := (sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq)
  en_fb8 := (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq)
  en_a18 := (fun q => (π (xq q).2.1).val)
  en_hbody := by rw [R.hcfg]; rfl
  en_htb := by rw [R.hcfg]; rfl
  hsN' := R.hsN'
  hvN' := R.hvN'
  hsP' := R.hsP'
  hvP' := R.hvP'
  hsJ' := R.hsJ'
  hvJ' := R.hvJ'
  hsO := R.hsO
  hvO := R.hvO
  hsA := R.hsA
  hvA := R.hvA
  en_hsN := R.en_hsN
  en_hvN := R.en_hvN
  en_hRS := R.en_hRS
  en_hF := R.en_hF
  en_hCb := fun q _ => sr2lnkrtTuAsWP5a_card _ _
  hj := R.en_hwb
  hJ := R.hnJZ
  ha := R.ha1b
  hPv := R.hnPvZ
  hnP1 := R.hnP1
  hnP := le_max_left _ _
  hPA1 := R.hPA1
  en_hPA := le_max_right _ _
  en_hW := R.en_hW
  en_hNW := R.en_hNW
  hnPW := R.hnPW
  hnJW := R.hnJW
  hnP8 := rfl
  hnJ8 := rfl
  hPA8 := rfl
  hnPv8 := rfl
  ha1 := fun _ _ => rfl
  en_hSm := sr2lnkrtTuAsWP5a_hSmN Γ Z t fp π xq pl.nE
  en_hfm := fun _ _ _ _ => rfl
  hZb := by rw [R.hcfg]; rfl
  htG := R.htG
  hWpos := R.hWpos
  hKc := R.hKc
  sig_FT := Fr.sig_FT
  sig_TabT := Fr.sig_TabT
  sig_MetaT := Fr.sig_MetaT
  sig_WM0T := Fr.sig_WM0T
  sig_WM1T := Fr.sig_WM1T
  sig_JT := Fr.sig_JT
  sig_WmT := Fr.sig_WmT
  sig_RmT := Fr.sig_RmT
  sig_MT := Fr.sig_MT
  sig_WnT := Fr.sig_WnT
  sig_mkT := (Γ.nktNPos t)
  sig_XT := Fr.sig_XT
  sig_wmT := Fr.sig_wmT
  sig_wm0T := Fr.sig_wm0T
  sig_wm1T := Fr.sig_wm1T
  sig_NT := R.sig_NT
  sig_FP := Fr.sig_FP
  sig_TabP := Fr.sig_TabP
  sig_MetaP := Fr.sig_MetaP
  sig_WM0P := Fr.sig_WM0P
  sig_WM1P := Fr.sig_WM1P
  sig_JP := Fr.sig_JP
  sig_WmP := Fr.sig_WmP
  sig_RmP := Fr.sig_RmP
  sig_MP := Fr.sig_MP
  sig_WnP := Fr.sig_WnP
  sig_mkP := (Γ.nktNPos t)
  sig_XP := Fr.sig_XP
  sig_wmP := Fr.sig_wmP
  sig_wm0P := Fr.sig_wm0P
  sig_wm1P := Fr.sig_wm1P
  sig_NP := R.sig_NP
  sig_FE := Fr.sig_FE
  sig_TabE := Fr.sig_TabE
  sig_MetaE := Fr.sig_MetaE
  sig_WM0E := Fr.sig_WM0E
  sig_WM1E := Fr.sig_WM1E
  sig_HYE := Fr.sig_HYE
  sig_JE := Fr.sig_JE
  sig_WmE := Fr.sig_WmE
  sig_RmE := Fr.sig_RmE
  sig_ME := Fr.sig_ME
  sig_WnE := Fr.sig_WnE
  sig_mkE := (Γ.nktNPos t)
  sig_XE := Fr.sig_XE
  sig_wmE := Fr.sig_wmE
  sig_wm0E := Fr.sig_wm0E
  sig_wm1E := Fr.sig_wm1E
  sig_wyE := Fr.sig_wyE
  sig_NE := R.sig_NE
  hmkT := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  heT := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  htT := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  hvT := R.hvT
  hmkP := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  heP := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  htP := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  hvP := R.hvP
  hmkE := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  heE := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  htE := by have hc := R.hcfg; have hp := R.hpl; subst hc; subst hp; rfl
  hvE := R.hvE

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP5c: non-word residual of WP5a (`ModSr2LayNestedKindRamTuAsWP5ca`)

Prefix `sr2lnkrtTuAsWP5c`. Agent WP5c, 2026-12-24.
## Statements (proved here)
RESIDUAL `Par` (needs WP2 param-block cell values or the `Free` design; none is false as far as checked):
* inputs from other packages `hks hpl hcfg hwb eg_hwb en_hwb ha1b hlW hnJZ hnPvZ` (as in WP5ab);
* loaded header values (WP2): `hth hPA hG eg_hKc hPVh`; instance positivity `htG hKc hnP1` (`Dn2e sr2lnkre_Kc_pos`, `hnP1` from `hset`: needs the final instance `Γ := sr2lnkreΓ ..`, not available for a generic `Γ`);
* DESIGN GAP (hvN hvN' en_hvN, with `hsN hsN' en_hsN`): no header slot holds `Γ.nktNPos t = t*G*Kc*3*nktW` (`TP17h` slots: `nB = t*G*Kc`-like, `nW = 3 nB`, ex slots `30..36 38..40 54..63` free) and `h.nPv = PA` in `TP17h`
  (`nPv := PA`), while `en_hvN` asks for the instance `nPv`. Needs: either WP2/prologue writes `nktNPos t` into a new ex slot (change `TDQEx` + the prologue), or NU8 `er/en` take `N8` from a slot product;
  OR `nPv = PA` at the instance (then `en_hvN` is `hPA`);
* mask rules and numeric records `hRS hF en_hRS en_hF sig_NT sig_NP sig_NE hvT hvP hvE`: require the free data of `Sr2lnkrtTuAsWP5aFree` (`er_tS8 er_eS8 sig_*` ...), which nobody has chosen yet (WP5a lists them as FREE). Not provable until those are fixed.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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

/-- WP4's word/space budget fields of `Sr2lnkrtTuAsWP5aRes` (verbatim). -/
structure Sr2lnkrtTuAsWP5cWord (Fr : Sr2lnkrtTuAsWP5aFree) : Prop where
  hMl : ∀ q < pl.nE, sr2lnkrtEdTtL (sr2lnkrtTuAsNU11_ecFT Γ) (sr2lnkrtTuAsNU11_FA Γ) Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb
  ec_hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkrtTuAsNU11_FA Γ).wl.length (sr2lnkrtTuAsNU11_ecFT Γ).wl.length (sr2lnkrtTuAsNU11_wm Γ Z) ((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod ((sr2lnkrtTuAsNU11_ecFT Γ).bs Λ h.t h.Kc ks).prod Zb : ℕ) : ℤ) ≤ lim.word
  eg_hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkrtTuAsNU11_FA Γ).wl.length (sr2lnkrtTuAsNU11_egFT Γ Z).wl.length (sr2lnkrtTuAsNU11_wm Γ Z) ((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod ((sr2lnkrtTuAsNU11_egFT Γ Z).bs Λ h.t h.Kc ks).prod Zb + (sr2lnkrtTuAsNU11_HY Γ Z).length) : ℕ) : ℤ) ≤ lim.word
  hW16 : ((16 * (((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod + 2 ^ (sr2lnkrtTuAsNU11_wm Γ Z) + 2) : ℕ) : ℤ) ≤ lim.word
  er_hW : (sr2lnkrtTuNxErB (Γ.nktNPos t) (Γ.nktNPos t) Zb (Γ.PV t) : ℤ) ≤ lim.word
  hNW : ((Γ.nktNPos t) : ℤ) ≤ lim.word
  en_hW : (sr2lnkrtTuNxEnB (Γ.nktNPos t) (Γ.nktNPos t) Zb (max nP (Γ.PA t)) : ℤ) ≤ lim.word
  en_hNW : ((Γ.nktNPos t) : ℤ) ≤ lim.word
  hnPW : (nP : ℤ) ≤ lim.word
  hnJW : (numJ : ℤ) ≤ lim.word

/-- Verbatim from `Sr2lnkrtTuAsWP5aRes`, plus `hPVh`. -/
structure Sr2lnkrtTuAsWP5cPar (Fr : Sr2lnkrtTuAsWP5aFree) : Prop where
  hks : ks = Γ.ks
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := Fr.cfg_hb, Zb := Zb, phSrc := Fr.cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := Fr.er_sPV8, er_sN8 := Fr.er_sN8, er_tS8 := Fr.er_tS8, er_tF8 := Fr.er_tF8, er_eS8 := Fr.er_eS8, er_eF8 := Fr.er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := Fr.en_sPOOL8, en_sPA8 := Fr.en_sPA8, en_snPv8 := Fr.en_snPv8, en_sN8 := Fr.en_sN8, en_snP8 := Fr.en_snP8, en_snJ8 := Fr.en_snJ8, en_tS8 := Fr.en_tS8, en_tF8 := Fr.en_tF8, en_eS8 := Fr.en_eS8, en_eF8 := Fr.en_eF8 } { sig_FT := Fr.sig_FT, sig_TabT := Fr.sig_TabT, sig_MetaT := Fr.sig_MetaT, sig_WM0T := Fr.sig_WM0T, sig_WM1T := Fr.sig_WM1T, sig_WmT := Fr.sig_WmT, sig_RmT := Fr.sig_RmT, sig_WnT := Fr.sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := Fr.sig_XT, sig_wmT := Fr.sig_wmT, sig_wm0T := Fr.sig_wm0T, sig_wm1T := Fr.sig_wm1T, sig_FP := Fr.sig_FP, sig_TabP := Fr.sig_TabP, sig_MetaP := Fr.sig_MetaP, sig_WM0P := Fr.sig_WM0P, sig_WM1P := Fr.sig_WM1P, sig_WmP := Fr.sig_WmP, sig_RmP := Fr.sig_RmP, sig_WnP := Fr.sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := Fr.sig_XP, sig_wmP := Fr.sig_wmP, sig_wm0P := Fr.sig_wm0P, sig_wm1P := Fr.sig_wm1P, sig_FE := Fr.sig_FE, sig_TabE := Fr.sig_TabE, sig_MetaE := Fr.sig_MetaE, sig_WM0E := Fr.sig_WM0E, sig_WM1E := Fr.sig_WM1E, sig_WmE := Fr.sig_WmE, sig_RmE := Fr.sig_RmE, sig_WnE := Fr.sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := Fr.sig_XE, sig_wmE := Fr.sig_wmE, sig_wm0E := Fr.sig_wm0E, sig_wm1E := Fr.sig_wm1E, sig_HYE := Fr.sig_HYE, sig_wyE := Fr.sig_wyE } Dm h Λ ks
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  ha1b : ∀ q < pl.nE, (π (xq q).2.1).val ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hnJZ : numJ ≤ Zb
  hnPvZ : nPv ≤ Zb
  hPA : h.PA = Γ.PA t
  hth : h.t = t
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hsN : Fr.er_sN8 < sr2lnkrtTuLayK
  hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.er_sN8 = (Γ.nktNPos t)
  hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.er_eS8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq) q p then 1 else 0) Fr.er_tS8
  hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.er_eF8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) q p then 1 else 0) Fr.er_tF8
  hsN' : Fr.en_sN8 < sr2lnkrtTuLayK
  hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_sN8 = (Γ.nktNPos t)
  en_hsN : Fr.en_snPv8 < sr2lnkrtTuLayK
  en_hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 Fr.en_snPv8 = nPv
  en_hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.en_eS8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq) q p then 1 else 0) Fr.en_tS8
  en_hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν Fr.en_eF8 env (Γ.nktNPos t) (fun p => if (sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) q p then 1 else 0) Fr.en_tF8
  hnP1 : 1 ≤ nP
  htG : 1 ≤ t * sr2lnklG ent
  hKc : 1 ≤ Γ.Kc
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WM1T Fr.sig_JT Fr.sig_WmT Fr.sig_RmT Fr.sig_MT Fr.sig_WnT (Γ.nktNPos t) Fr.sig_XT Fr.sig_wmT Fr.sig_wm0T Fr.sig_wm1T
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WM1P Fr.sig_JP Fr.sig_WmP Fr.sig_RmP Fr.sig_MP Fr.sig_WnP (Γ.nktNPos t) Fr.sig_XP Fr.sig_wmP Fr.sig_wm0P Fr.sig_wm1P
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ Fr.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WM1E Fr.sig_HYE Fr.sig_JE Fr.sig_WmE Fr.sig_RmE Fr.sig_ME Fr.sig_WnE (Γ.nktNPos t) Fr.sig_XE Fr.sig_wmE Fr.sig_wm0E Fr.sig_wm1E Fr.sig_wyE
  hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM1T Fr.sig_FT Λ h.t h.Kc ks Fr.sig_WnT (pl.xv τ) p)
  hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM1P Fr.sig_FP Λ h.t h.Kc ks Fr.sig_WnP (pl.lv τ) p)
  hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM1E Fr.sig_HYE Fr.sig_FE Λ h.t h.Kc ks Fr.sig_WnE (pl.κv τ) p)
  hPVh : h.PV = Γ.PV t

/-- Slot choices of the `Free` data that the derived slot values use. -/
structure Sr2lnkrtTuAsWP5cSlots (Fr : Sr2lnkrtTuAsWP5aFree) : Prop where
  er_sPV8 : Fr.er_sPV8 = 13
  en_snP8 : Fr.en_snP8 = 64
  en_snJ8 : Fr.en_snJ8 = 50
  en_sPOOL8 : Fr.en_sPOOL8 = 23
  en_sPA8 : Fr.en_sPA8 = 16


theorem sr2lnkrtTuAsWP5c_hWpos {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) : 1 ≤ Γ.nktW := by
  unfold Sr2lnklGeo.nktW; omega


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
# WP4d: geometry/word/layout arithmetic (`ModSr2LayNestedKindRamTuAsWP4da`)

Prefix `sr2lnkrtTuAsWP4d`. Agent WP4d, 2026-12-24.

## KEY CHECK (answer to WP4b): `2^Cb` with `Cb = nktNPos` IS POLYNOMIAL (no STOP)
`sr2lnkre_npos_le` (EdDn11c): `Γ.nktNPos t ≤ Wn3 * Z.nBlk t`; `sr2lnkre_inst_bounds` (EdDn11h, `b5`): `2 ^ (Wn3 * nBlk t) ≤ N ^ Kw`
(`Kw = sr2lnkreKw L nc η = 2 Kt Cw + 1`), for `N ≥ 2^(K Bp)`; so `2^Cb ≤ 2^(Wn3 nBlk) ≤ N^Kw` (layer 2 file WP4db).  `nBlk = t G Kc` is polylog (SZ9a: `nPos ≤ pow C 1 N 0`).
So `NxErB`/`NxEnB` are `≤ c * Y^3` with `Y = polyBound` ≥ all atoms.  No ledger guard.  The WP4b constants `cB`/`jM = 12` suffice
for the degrees below (max degree 3 in atoms, 12 > 3 * (3+1)); the extra exponent needed is the N-power atoms `N^(Ka)`, `N^Kw` (see layer 2):
the WP4b `k = jM * (Eb + 1 + cB)` must be RAISED by `jM * KG` where `KG := 8 * Ka + K0 + Kw` (new constant `sr2lnkrtTuAsWP4dKG`, layer 2).

## TABLE  field -> bound (all in `Y`, any `Y >= 1` with every atom `<= Y`) -> lemma (this file)
| field of `Sr2lnkrtTuAsWP5cWord` | bound | lemma |
| `ec_hW` `16 * StM (tGKc5) (tGKc2) Kc G t lA lT wm prodA prodT Zb` | `<= 2^11 * Y^3` | `_stm_le`, `_ec` |
| `eg_hW` `16 * (StM .. lA lE wm prodA prodE Zb + HY.length)` | `<= 2^11 * Y^3` (HY.length <= Y) | `_eg` |
| `hW16` `16 * (prodA + 2^wm + 2)` | `<= 2^6 * Y` | `_w16` |
| `er_hW` `NxErB Cb Cb Zb PV` | `<= 128 * Y^2` (`2^Cb <= Y`) | `_er` |
| `en_hW` `NxEnB Cb Cb Zb (max nP PA)` | `<= 128 * Y^3` | `_en` |
| `hNW en_hNW` `nktNPos <= word`; `hnPW hnJW` | `<= 1 * Y^1` (`Cb < 2^Cb <= Y`) | `_cb_le`, `_word_of` |
| `hMl` `EdTtL + PA*w8 + PA + w8 + q + 2 <= space + 4000 Zb` | `enc < prodA <= Y`; `<= 8 Y^2 <= polyBound <= space` | `_hMl_val`, `_space_of` |
Atoms (each `<= Y`): `h.t, Λ.G, h.Kc, lA lT lE (wl lengths, constants nb*5, nb*2), wm, 2^wm, prodA prodT prodE (bs.prod), PA, PV, nP, numJ, 2^Cb, Cb, Zb, w8 q _, q, HY.length`
(`Y = polyBound sY kY ps`; each `x <= N^K` goes via `_pbN`; `Zb` via `WP4_Zb_le`; layer 2 `ModSr2LayNestedKindRamTuAsWP4db` proves these from `sr2lnkrfd_pk_at`).
Generic combinator `_word_of`: `v <= c * Y^j`, `c <= 2^b`, `Y <= polyBound sY kY ps`, `sY*j+b <= s`, `kY*j <= k` gives `v <= lim.word` (from `Need.Ok`).
Std at `lim0 = {lim with space := PB + D}`: `_std_lim0` (`Std lim0` = `space <= word`, `100 <= word`).
LAYOUT (geometry-free, closed term): `_layout`: `PL1S0 + Total + 1 <= TUP + 400 * Zb + 400` from `z`-atoms `<= Zb` (`nT, nE*nW, nW*totW, nW*totN, nMK, nI*totW, nInv, totJ, nTg`),
`Total <= 82 Zb` (TP2a `_total_le`), `B0 = TUP + 1 + 16 nT`, and `done0` tables ending `<= ChAE` (`TD9_S0_eq`; main must supply this from TD9 `_tabs_le`).
`_layout_bnd`: with `Zb <= polyBound s1 k1 ps`, `s >= s1 + 10`: `400 Zb + 400 <= polyBound`, so `+1 <= bnd_tu` by `WP4c_pb_le_bnd`-style (`5k + s + 1 <= d`).
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


/-- The combinator: `v <= c * Y^j` with `Y` a `polyBound` gives a word bound. -/
theorem sr2lnkrtTuAsWP4d_word_of {needE : List ℕ → Need} {s k sY kY v c j b Y A dp : ℕ} {ps : List ℕ} {lim : Limits}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hv : v ≤ c * Y ^ j) (hc : c ≤ 2 ^ b)
    (hY : Y ≤ polyBound sY kY ps) (hs : sY * j + b ≤ s) (hk : kY * j ≤ k) : (v : ℤ) ≤ lim.word := by
  refine sr2lnkrtTuAsWP4_word_of_le h (hv.trans ?_)
  have h1 := sr2lnkrtTuAsWP4_pow_le j hY
  have h2 := sr2lnkrtTuAsWP4b_pb_mul_const c b (sY * j) (kY * j) ps hc
  exact (Nat.mul_le_mul_left c h1).trans (h2.trans (sr2lnkrtTuAsWP4b_pb_mono ps (by omega) hk))

/-- The same, as a `lim.space` bound (`polyBound <= space`). -/
theorem sr2lnkrtTuAsWP4d_space_of {needE : List ℕ → Need} {s k sY kY v c j b Y A dp : ℕ} {ps : List ℕ} {lim : Limits}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hv : v ≤ c * Y ^ j) (hc : c ≤ 2 ^ b)
    (hY : Y ≤ polyBound sY kY ps) (hs : sY * j + b ≤ s) (hk : kY * j ≤ k) : v ≤ lim.space := by
  obtain ⟨_, h2, _, _⟩ := sr2lnkrtTuAsWP4_ok_own h
  have h1 := sr2lnkrtTuAsWP4_pow_le j hY
  have h3 := sr2lnkrtTuAsWP4b_pb_mul_const c b (sY * j) (kY * j) ps hc
  have h4 := hv.trans ((Nat.mul_le_mul_left c h1).trans (h3.trans (sr2lnkrtTuAsWP4b_pb_mono ps (by omega) hk)))
  omega

theorem sr2lnkrtTuAsWP4d_cb_le {Cb Y : ℕ} (h : 2 ^ Cb ≤ Y) : Cb ≤ Y :=
  (Nat.lt_two_pow_self).le.trans h

theorem sr2lnkrtTuAsWP4d_stm_le {t G Kc lA lT wm pA pT X Y : ℕ} (hY : 1 ≤ Y) (ht : t ≤ Y) (hG : G ≤ Y) (hKc : Kc ≤ Y)
    (hlA : lA ≤ Y) (hlT : lT ≤ Y) (hwm : wm ≤ Y) (hw2 : 2 ^ wm ≤ Y) (hpA : pA ≤ Y) (hpT : pT ≤ Y) (hX : X ≤ Y) :
    sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X ≤ 128 * Y ^ 3 := by
  have h1 : t * G * Kc ≤ Y ^ 3 := by
    calc t * G * Kc ≤ Y * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul ht hG) hKc
      _ = Y ^ 3 := by ring
  have h2 : t * G ≤ Y ^ 3 := by
    calc t * G ≤ Y * Y := Nat.mul_le_mul ht hG
      _ ≤ Y ^ 3 := by
        calc Y * Y = Y ^ 2 := by ring
          _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
  have h3 : Y ≤ Y ^ 3 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
  have h4 : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY
  unfold sr2lnkrtEdStM sr2lnkrexrB
  generalize t * G * Kc = u at *
  generalize t * G = v at *
  generalize Y ^ 3 = y3 at *
  generalize 2 ^ wm = a at *
  omega

theorem sr2lnkrtTuAsWP4d_ec {t G Kc lA lT wm pA pT X Y : ℕ} (hY : 1 ≤ Y) (ht : t ≤ Y) (hG : G ≤ Y) (hKc : Kc ≤ Y)
    (hlA : lA ≤ Y) (hlT : lT ≤ Y) (hwm : wm ≤ Y) (hw2 : 2 ^ wm ≤ Y) (hpA : pA ≤ Y) (hpT : pT ≤ Y) (hX : X ≤ Y) :
    16 * sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X ≤ 2048 * Y ^ 3 := by
  have := sr2lnkrtTuAsWP4d_stm_le hY ht hG hKc hlA hlT hwm hw2 hpA hpT hX
  omega

theorem sr2lnkrtTuAsWP4d_eg {t G Kc lA lT lH wm pA pT X Y : ℕ} (hY : 1 ≤ Y) (ht : t ≤ Y) (hG : G ≤ Y) (hKc : Kc ≤ Y)
    (hlA : lA ≤ Y) (hlT : lT ≤ Y) (hlH : lH ≤ Y) (hwm : wm ≤ Y) (hw2 : 2 ^ wm ≤ Y) (hpA : pA ≤ Y) (hpT : pT ≤ Y)
    (hX : X ≤ Y) :
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X + lH) ≤ 4096 * Y ^ 3 := by
  have := sr2lnkrtTuAsWP4d_stm_le hY ht hG hKc hlA hlT hwm hw2 hpA hpT hX
  have h3 : Y ≤ Y ^ 3 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
  omega

theorem sr2lnkrtTuAsWP4d_w16 {pA wm Y : ℕ} (hpA : pA ≤ Y) (hw2 : 2 ^ wm ≤ Y) (hY : 1 ≤ Y) :
    16 * (pA + 2 ^ wm + 2) ≤ 64 * Y ^ 1 := by
  rw [pow_one]; omega

theorem sr2lnkrtTuAsWP4d_er {Cb Zb PV Y : ℕ} (hY : 1 ≤ Y) (hC : 2 ^ Cb ≤ Y) (hZ : Zb ≤ Y) (hP : PV ≤ Y) :
    sr2lnkrtTuNxErB Cb Cb Zb PV ≤ 128 * Y ^ 2 := by
  have hCb := sr2lnkrtTuAsWP4d_cb_le hC
  have h1 : 2 ^ Cb * (Zb + 1) ≤ 2 * Y ^ 2 := by
    calc 2 ^ Cb * (Zb + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul hC (by omega)
      _ ≤ 2 * Y ^ 2 := by nlinarith
  have h2 : Y ≤ Y ^ 2 := by nlinarith
  have h3 : 1 ≤ Y ^ 2 := by nlinarith
  unfold sr2lnkrtTuNxErB
  nlinarith

theorem sr2lnkrtTuAsWP4d_en {Cb Zb nP PA Y : ℕ} (hY : 1 ≤ Y) (hC : 2 ^ Cb ≤ Y) (hZ : Zb ≤ Y) (hn : nP ≤ Y) (hP : PA ≤ Y) :
    sr2lnkrtTuNxEnB Cb Cb Zb (max nP PA) ≤ 128 * Y ^ 3 := by
  have hCb := sr2lnkrtTuAsWP4d_cb_le hC
  have hm : max nP PA ≤ Y := max_le hn hP
  have h1 : (Zb + 1) * ((Zb + 1) * 2 ^ Cb + Zb) ≤ (Y + 1) * ((Y + 1) * Y + Y) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul (by omega) hC) hZ)
  have h2 : Y ≤ Y ^ 2 := by nlinarith
  have h2' : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
  have h4 : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY
  have h3 : (Y + 1) * ((Y + 1) * Y + Y) = Y ^ 3 + 3 * Y ^ 2 + 2 * Y := by ring
  unfold sr2lnkrtTuNxEnB
  nlinarith

theorem sr2lnkrtTuAsWP4d_hMl_val {enc PA w q Y : ℕ} (hY : 1 ≤ Y) (he : enc ≤ Y) (hP : PA ≤ Y) (hw : w ≤ Y) (hq : q ≤ Y) :
    enc + PA * w + PA + w + q + 2 ≤ 8 * Y ^ 2 := by
  have h1 : PA * w ≤ Y * Y := Nat.mul_le_mul hP hw
  have h2 : Y ≤ Y ^ 2 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 2 := Nat.pow_le_pow_right hY (by norm_num)
  have h3 : Y * Y = Y ^ 2 := by ring
  generalize PA * w = u at *
  generalize Y * Y = v at *
  generalize Y ^ 2 = y2 at *
  omega


/-- **The layout end, closed term** (`PL1S0 + Total + 1`), from the `z`-atoms. -/
theorem sr2lnkrtTuAsWP4d_layout (B0 TUP Zb : ℕ) (z : Sr2lnkrtTuSz) (done0 : List Sr2lnkrtTuChATab) (Tot : ℕ)
    (hdone : ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z) (hB0 : B0 = TUP + 1 + 16 * z.nT)
    (hnT : z.nT ≤ Zb) (hEW : z.nE * z.nW ≤ Zb) (hWW : z.nW * z.totW ≤ Zb) (hNN : z.nW * z.totN ≤ Zb)
    (hMK : z.nMK ≤ Zb) (hIW : z.nI * z.totW ≤ Zb) (hInv : z.nInv ≤ Zb) (hJ : z.totJ ≤ Zb) (hTg : z.nTg ≤ Zb)
    (hTot : Tot ≤ 82 * Zb) :
    sr2lnkrtTuAsPL1S0 B0 z done0 + Tot + 1 ≤ TUP + 400 * Zb + 400 := by
  rw [sr2lnkrtTuAsTD9_S0_eq B0 z done0 hdone]
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
    sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH sr2lnkrtTuLayK
  generalize z.nE * z.nW = a at *
  generalize z.nW * z.totW = b at *
  generalize z.nW * z.totN = c at *
  generalize z.nI * z.totW = d at *
  omega

/-- The layout slack is a polynomial bound: `400 Zb + 400 <= polyBound (s1 + 9) k1`. -/
theorem sr2lnkrtTuAsWP4d_layout_bnd {Zb s1 k1 : ℕ} {ps : List ℕ} (hZ : Zb ≤ polyBound s1 k1 ps) :
    400 * Zb + 400 ≤ polyBound (s1 + 10) k1 ps := by
  have h1 := sr2lnkrtTuAsWP4b_pb_mul_const 400 9 s1 k1 ps (by norm_num)
  have h2 := sr2lnkrtTuAsWP4_pb_ge (s1 + 9) k1 ps
  have h5 : 2 ^ 9 ≤ 2 ^ (s1 + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : polyBound (s1 + 9) k1 ps + polyBound (s1 + 9) k1 ps = polyBound (s1 + 10) k1 ps :=
    sr2lnkrtTuAsWP4b_pb_add (s1 + 9) k1 ps
  have h4 : 400 * Zb ≤ 400 * polyBound s1 k1 ps := Nat.mul_le_mul_left _ hZ
  omega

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
# WP4d layer 2: assembly of `Sr2lnkrtTuAsWP5cWord` from atom bounds (`ModSr2LayNestedKindRamTuAsWP4db`)

Prefix `sr2lnkrtTuAsWP4d`. Agent WP4d.
`sr2lnkrtTuAsWP4d_word`: from `Need.Ok` and the atom bounds `<= Y` (`Y <= polyBound sY kY ps`, `3 sY + 12 <= s`, `3 kY <= k`) produces
the whole structure `Sr2lnkrtTuAsWP5cWord` (9 fields).  Atom hypotheses `Sr2lnkrtTuAsWP4dAtoms` (all `<= Y`) are listed in the structure.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  {numR numI numJ w nPv : ℕ} (h : Sr2lnkrtTuHv) (nP : ℕ) (lim : Limits) (Zb : ℕ)
  (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)

/-- The atoms of the word fields, all bounded by one `Y`. -/
structure Sr2lnkrtTuAsWP4dAtoms (Y : ℕ) : Prop where
  hY : 1 ≤ Y
  ht : h.t ≤ Y
  hG : Λ.G ≤ Y
  hKc : h.Kc ≤ Y
  hlA : (sr2lnkrtTuAsNU11_FA Γ).wl.length ≤ Y
  hlT : (sr2lnkrtTuAsNU11_ecFT Γ).wl.length ≤ Y
  hlE : (sr2lnkrtTuAsNU11_egFT Γ Z).wl.length ≤ Y
  hlH : (sr2lnkrtTuAsNU11_HY Γ Z).length ≤ Y
  hwm : sr2lnkrtTuAsNU11_wm Γ Z ≤ Y
  hw2 : 2 ^ sr2lnkrtTuAsNU11_wm Γ Z ≤ Y
  hpA : ((sr2lnkrtTuAsNU11_FA Γ).bs Λ h.t h.Kc ks).prod ≤ Y
  hpT : ((sr2lnkrtTuAsNU11_ecFT Γ).bs Λ h.t h.Kc ks).prod ≤ Y
  hpE : ((sr2lnkrtTuAsNU11_egFT Γ Z).bs Λ h.t h.Kc ks).prod ≤ Y
  hZ : Zb ≤ Y
  hPA : h.PA ≤ Y
  hGPA : Γ.PA t ≤ Y
  hPV : Γ.PV t ≤ Y
  hC : 2 ^ (Γ.nktNPos t) ≤ Y
  hnP : nP ≤ Y
  hnJ : numJ ≤ Y
  hnE : pl.nE ≤ Y

theorem sr2lnkrtTuAsWP4d_word {needE : List ℕ → Need} {s k sY kY Y A dp : ℕ} {ps : List ℕ}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs : sY * 3 + 12 ≤ s) (hk : kY * 3 ≤ k) (At : Sr2lnkrtTuAsWP4dAtoms Z t h nP Zb Λ ks pl Y)
    (hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb) (Fr : Sr2lnkrtTuAsWP5aFree) :
    Sr2lnkrtTuAsWP5cWord Z t h nP lim Zb Λ ks pl w8 Fr := by
  have hY1 := At.hY
  have hpw : ∀ {v c j b : ℕ}, v ≤ c * Y ^ j → c ≤ 2 ^ b → sY * j + b ≤ s → kY * j ≤ k → (v : ℤ) ≤ lim.word :=
    fun hv hc hs' hk' => sr2lnkrtTuAsWP4d_word_of hok hv hc hYp hs' hk'
  have hCb := sr2lnkrtTuAsWP4d_cb_le At.hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have henc : sr2lnkrtEdTtL (sr2lnkrtTuAsNU11_ecFT Γ) (sr2lnkrtTuAsNU11_FA Γ) Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) ≤ Y :=
      (Nat.le_of_lt (sr2lnkre_encS_mod_lt _ (fun i => Sr2lnkrexG.sr2lnkrexr_bs_pos (F := sr2lnkrtTuAsNU11_FA Γ) (Λ := Λ) h.t h.Kc ks i) _)).trans At.hpA
    have hq' : q ≤ Y := (Nat.le_of_lt hq).trans At.hnE
    have hw' : w8 q 1 ≤ Y := (hwb q hq).trans At.hZ
    have := sr2lnkrtTuAsWP4d_hMl_val hY1 henc At.hPA hw' hq'
    have h2 := sr2lnkrtTuAsWP4d_space_of hok this (c := 8) (b := 3) (by norm_num) hYp (by omega) (by omega)
    omega
  · exact hpw (j := 3) (b := 11) (sr2lnkrtTuAsWP4d_ec hY1 At.ht At.hG At.hKc At.hlA At.hlT At.hwm At.hw2 At.hpA At.hpT At.hZ) (by norm_num : 2048 ≤ 2 ^ 11) (by omega) hk
  · exact hpw (j := 3) (b := 12) (sr2lnkrtTuAsWP4d_eg hY1 At.ht At.hG At.hKc At.hlA At.hlE At.hlH At.hwm At.hw2 At.hpA At.hpE At.hZ) (by norm_num : 4096 ≤ 2 ^ 12) (by omega) hk
  · exact hpw (j := 1) (b := 6) (sr2lnkrtTuAsWP4d_w16 At.hpA At.hw2 hY1) (by norm_num : 64 ≤ 2 ^ 6) (by omega) (by omega)
  · exact hpw (j := 2) (b := 7) (sr2lnkrtTuAsWP4d_er hY1 At.hC At.hZ At.hPV) (by norm_num : 128 ≤ 2 ^ 7) (by omega) (by omega)
  · exact hpw (v := Γ.nktNPos t) (c := 1) (j := 1) (b := 0) (by rw [pow_one, one_mul]; exact hCb) (by norm_num) (by omega) (by omega)
  · exact hpw (j := 3) (b := 7) (sr2lnkrtTuAsWP4d_en hY1 At.hC At.hZ At.hnP At.hGPA) (by norm_num : 128 ≤ 2 ^ 7) (by omega) hk
  · exact hpw (v := Γ.nktNPos t) (c := 1) (j := 1) (b := 0) (by rw [pow_one, one_mul]; exact hCb) (by norm_num) (by omega) (by omega)
  · exact hpw (v := nP) (c := 1) (j := 1) (b := 0) (by rw [pow_one, one_mul]; exact At.hnP) (by norm_num) (by omega) (by omega)
  · exact hpw (v := numJ) (c := 1) (j := 1) (b := 0) (by rw [pow_one, one_mul]; exact At.hnJ) (by norm_num) (by omega) (by omega)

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
# WP4e layer 1: the FINAL constants (`ModSr2LayNestedKindRamTuAsWP4ea`)

Prefix `sr2lnkrtTuAsWP4e`. Agent WP4e, 2026-12-24.

## FINAL CONSTANTS (all depend only on `L nc eta`)
* `sY := WP4bCn L nc eta` (`Cn`), `kY := Eb + 1 + KGe`, `KGe := 8 Ka + Kw >= KG = sr2lnkrtTuAsWP4dKG = Ka + Kw` (own def: `PkX = (N^Ka)^8`).
* `s := WP4bs + (3 * sY + 12)`, `k := WP4bk + 3 * kY`   (WP4b's old constants plus the room for the `Y^3` fields).
* `Y ps := polyBound sY kY ps`.
* `d0 := max (dE + 1) (5 k + s + 1)`, `c0 := cE + 1` (layer 3).
Proved here: `_s_ge` `_k_ge` (old `s k <=`), `_hs : 3 sY + 12 <= s`, `_hk : 3 kY <= k`, `_kY_ge : Eb + 1 + KG <= kY`,
`_Zb_le : Zb <= Y` (from `WP4_Zb_le`), `_NK_le : N^K <= Y` (`K <= KG`), `_hW_lim0` (WP4b's word fact at the final `s k`).
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

noncomputable def sr2lnkrtTuAsWP4eSY (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ := sr2lnkrtTuAsWP4bCn L nc η

/-- `KGe := 8 Ka + Kw` (`>= KG = Ka + Kw` of WP4dc; `PkX = (N^Ka)^8` needs the `8`). -/
noncomputable def sr2lnkrtTuAsWP4eKG (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  8 * sr2lnkrfdPkKa L nc η + sr2lnkreKw L nc η


noncomputable def sr2lnkrtTuAsWP4eKY (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsWP4bEb L η + 1 + sr2lnkrtTuAsWP4eKG L nc η

/-- BLDRB: polynomial constants dominating the param machine word `sr2lnkrxVeng` (exponent bookkeeping only). -/
noncomputable def sr2lnkrtTuAsWP4eCu (L : Sr2LaySpec) (η : ℚ) : ℕ :=
  ∑ i ∈ Finset.range 3, ⌈(∑ j, |sr2lnkrsF L i j| + η) / η⌉₊

noncomputable def sr2lnkrtTuAsWP4eVA (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  Classical.choose (sr2lnkrx_veng_pb L nc η) + sr2lnkrtTuAsWP4eCu L η

noncomputable def sr2lnkrtTuAsWP4eVE (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  Classical.choose (Classical.choose_spec (sr2lnkrx_veng_pb L nc η))

theorem sr2lnkrtTuAsWP4e_veng_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ps : List ℕ) :
    sr2lnkrxVeng L nc η (ps.getD 0 0) ≤
      polyBound (sr2lnkrtTuAsWP4eVA L nc η) (sr2lnkrtTuAsWP4eVE L nc η) ps := by
  have h := Classical.choose_spec (Classical.choose_spec (sr2lnkrx_veng_pb L nc η)) (ps.getD 0 0)
  set A := Classical.choose (sr2lnkrx_veng_pb L nc η)
  set e := sr2lnkrtTuAsWP4eVE L nc η
  have hX := sr2lvkdn_getD_le_prod ps 0
  have hp : (ps.getD 0 0 + 1) ^ e ≤ (ps.map (· + 1)).prod ^ e := Nat.pow_le_pow_left hX e
  have hA : A ≤ 2 ^ (A + sr2lnkrtTuAsWP4eCu L η) :=
    (Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold polyBound sr2lnkrtTuAsWP4eVA
  exact h.trans (Nat.mul_le_mul hA hp)

noncomputable def sr2lnkrtTuAsWP4eS (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsWP4bs L nc η + (3 * sr2lnkrtTuAsWP4eSY L nc η + 12) + L.np + sr2lnkrtTuAsWP4eVA L nc η

noncomputable def sr2lnkrtTuAsWP4eK (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsWP4bk L nc η + 3 * sr2lnkrtTuAsWP4eKY L nc η + sr2lnkrtTuAsWP4eVE L nc η

noncomputable def sr2lnkrtTuAsWP4eY (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ps : List ℕ) : ℕ :=
  polyBound (sr2lnkrtTuAsWP4eSY L nc η) (sr2lnkrtTuAsWP4eKY L nc η) ps

theorem sr2lnkrtTuAsWP4e_veng_le_eSK (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ps : List ℕ) :
    sr2lnkrxVeng L nc η (ps.getD 0 0) ≤
      polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps :=
  (sr2lnkrtTuAsWP4e_veng_le L nc η ps).trans
    (polyBound_mono (by unfold sr2lnkrtTuAsWP4eS; omega) (by unfold sr2lnkrtTuAsWP4eK; omega) ps)

theorem sr2lnkrtTuAsWP4e_cu_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ps : List ℕ) :
    sr2lnkrtTuAsWP4eCu L η ≤
      polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps := by
  have h1 : sr2lnkrtTuAsWP4eCu L η ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η) := by
    refine (Nat.lt_two_pow_self (n := sr2lnkrtTuAsWP4eCu L η)).le.trans (Nat.pow_le_pow_right (by omega) ?_)
    unfold sr2lnkrtTuAsWP4eS sr2lnkrtTuAsWP4eVA; omega
  have h2 : 1 ≤ ((ps.map (· + 1)).prod) ^ (sr2lnkrtTuAsWP4eK L nc η) := by
    apply Nat.one_le_pow
    apply List.prod_pos
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    omega
  unfold polyBound
  exact h1.trans (Nat.le_mul_of_pos_right _ h2)



theorem sr2lnkrtTuAsWP4e_hs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    3 * sr2lnkrtTuAsWP4eSY L nc η + 12 ≤ sr2lnkrtTuAsWP4eS L nc η := by
  unfold sr2lnkrtTuAsWP4eS; omega

theorem sr2lnkrtTuAsWP4e_np_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    L.np ≤ sr2lnkrtTuAsWP4eS L nc η := by
  unfold sr2lnkrtTuAsWP4eS; omega

theorem sr2lnkrtTuAsWP4e_hk (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    3 * sr2lnkrtTuAsWP4eKY L nc η ≤ sr2lnkrtTuAsWP4eK L nc η := by
  unfold sr2lnkrtTuAsWP4eK; omega


/-- `s >= 7` (for `Std lim0`). -/
theorem sr2lnkrtTuAsWP4e_s7 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : 7 ≤ sr2lnkrtTuAsWP4eS L nc η := by
  have := sr2lnkrtTuAsWP4e_hs L nc η; omega

theorem sr2lnkrtTuAsWP4e_sY_ge' (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : 1 ≤ sr2lnkrtTuAsWP4eSY L nc η := by
  have h := sr2lnkrtTuAsWP4b_Cn_ge L nc η
  have hC : 0 ≤ sr2lnkrtTuAsWP4bC L nc η := by unfold sr2lnkrtTuAsWP4bC; positivity
  have : (1 : ℝ) ≤ (sr2lnkrtTuAsWP4bCn L nc η : ℝ) := by linarith
  have h2 : 1 ≤ sr2lnkrtTuAsWP4bCn L nc η := by exact_mod_cast this
  exact h2

/-- `Zb <= Y`. -/
theorem sr2lnkrtTuAsWP4e_Zb_le {L : Sr2LaySpec} {nc : ℕ} {η : ℚ} {N numR numI numJ w : ℕ} {E : ℚ}
    (hN : 1 ≤ N) (hE : 0 ≤ E) (hEb : E ≤ sr2lnkrtTuAsWP4bEb L η) :
    sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) N E * sr2lnkrtTuAsTP5Y N ≤
      sr2lnkrtTuAsWP4eY L nc η (sr2lkrwPs N numR numI numJ w) := by
  have hC : 0 ≤ sr2lnkrtTuAsWP4bC L nc η := by
    unfold sr2lnkrtTuAsWP4bC; positivity
  refine (sr2lnkrtTuAsWP4_Zb_le (s := sr2lnkrtTuAsWP4eSY L nc η) (numR := numR) (numI := numI) (numJ := numJ) (w := w) hC hN hE hEb
    (sr2lnkrtTuAsWP4b_Cn_ge L nc η) (sr2lnkrtTuAsWP4b_Cn_le L nc η)).trans ?_
  unfold sr2lnkrtTuAsWP4eY
  exact sr2lnkrtTuAsWP4b_pb_mono _ le_rfl (by unfold sr2lnkrtTuAsWP4eKY; omega)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP4e layer 3: layout fit, `lim0` facts and the package constants (`ModSr2LayNestedKindRamTuAsWP4ec`)

Prefix `sr2lnkrtTuAsWP4e`. Agent WP4e, 2026-12-24.

* `_layout_lt`: `PL1S0 + Tot + 1 < TUP + bnd_tu c d ps` from the `z`-atoms `<= Zb`, `Tot <= 82 Zb`, `Zb <= polyBound sY kY ps`, `c >= 1`, `d >= 5k+s+1`
  (`WP4d_layout` + `_layout_bnd` + `WP4c_pb_le_bnd`).  `hdone` comes from TD9 `_tabs_le` (`_hdone_of_chain`: `done0 = L.map ChACTab`, chain `ChAC_ok` at `E := ChAE`).
* `_std_lim0`, `_hW_final`: `Std lim0` and `PB + D + 4000 Zb <= lim.word` at the FINAL constants.
* `sr2lnkrtTuAsWP4ePkgNeed` (structure) and `sr2lnkrtTuAsWP4e_pkgNeed` : the Tu package data `need c0 d0 N0` over Ed's `needE cE dE N0E` with their proofs.
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light



/-- `hdone` from the TD9 table lemma: the tables of a `ChAC_ok` chain at `E := ChAE` end `<= ChAE`. -/
theorem sr2lnkrtTuAsWP4e_hdone_of_chain {lim : Limits} {P : Program} {d PB D B0 : ℕ} {μ0 : ℕ → ℤ} (z : Sr2lnkrtTuSz)
    (Lc : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab)
    (h : Sr2lnkrtTuChAC_ok lim P d PB D B0 (sr2lnkrtTuChAE B0 z) μ0 Lc done) :
    ∀ t ∈ Lc.map sr2lnkrtTuChACTab, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z :=
  sr2lnkrtTuAsTD9_tabs_le Lc done h



/-- The cost exponent `E = sr2lnkraE` is in `[0, Eb]` (feeds `WP4e_Zb_le`). -/
theorem sr2lnkrtTuAsWP4e_E_bounds {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ sr2lnkraE S L η N es ∧ sr2lnkraE S L η N es ≤ (sr2lnkrtTuAsWP4bEb L η : ℕ) := by
  obtain ⟨h1, _, h3, _, h5⟩ := sr2lnkre_exps hset hF hη hdom
  exact ⟨h1.trans h3, sr2lnkrtTuAsWP4b_Eb_ge L η h5⟩

/-! ## The package constants -/

/-- The Tu need: Ed's need plus the own polynomial, at the final constants. -/
noncomputable def sr2lnkrtTuAsWP4eNeed (L : Sr2LaySpec) (nc : ℕ) (needE : ℚ → List ℕ → Need) (η : ℚ) (ps : List ℕ) : Need :=
  sr2lnkrtTuAsWP4Need (needE η) (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps

def sr2lnkrtTuAsWP4eC0 (cE : ℚ → ℕ) (η : ℚ) : ℕ := cE η + 1

noncomputable def sr2lnkrtTuAsWP4eD0 (L : Sr2LaySpec) (nc : ℕ) (dE : ℚ → ℕ) (η : ℚ) : ℕ :=
  max (dE η + 1) (5 * sr2lnkrtTuAsWP4eK L nc η + sr2lnkrtTuAsWP4eS L nc η + 1)

/-- `N0 := max N0E (max (2^(K Bp)) Wn3)`: gives `N >= 1`, `2^(K Bp) <= N`, `Wn3 <= N`, `N0E <= N`. -/
noncomputable def sr2lnkrtTuAsWP4eN0 (L : Sr2LaySpec) (nc : ℕ) (N0E : ℚ → ℕ) (η : ℚ) : ℕ :=
  max (N0E η) (max (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (sr2lnkreWn3 L nc))

/-- The data and facts the Tu package takes from this work package. -/
structure Sr2lnkrtTuAsWP4ePkgNeed (L : Sr2LaySpec) (nc : ℕ) (needE : ℚ → List ℕ → Need) (cE dE : ℚ → ℕ)
    (N0E : ℚ → ℕ) where
  need : ℚ → List ℕ → Need
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  N0 : ℚ → ℕ
  hneed : (∀ η : ℚ, 0 < η → PolyNeedN (needE η)) → ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  hed : ∀ (η : ℚ) (ps : List ℕ) (lim : Limits) (A dp : ℕ), (need η ps).Ok lim A dp → (needE η ps).Ok lim A dp
  hc0 : ∀ η, c0 η = cE η + 1
  hd0 : ∀ η, dE η + 1 ≤ d0 η ∧ 5 * sr2lnkrtTuAsWP4eK L nc η + sr2lnkrtTuAsWP4eS L nc η + 1 ≤ d0 η
  hN0 : ∀ η N, N0 η ≤ N → N0E η ≤ N ∧ 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N ∧ sr2lnkreWn3 L nc ≤ N ∧ 1 ≤ N
  hbudget : ∀ (η : ℚ) {c d X N numR numI numJ w : ℕ}, 1 ≤ N → c0 η ≤ c → d0 η ≤ d →
    X ≤ polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) (sr2lkrwPs N numR numI numJ w) →
    sr2lkrwBnd (cE η) (dE η) (sr2lkrwPs N numR numI numJ w) + X + 1 ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)
  hok : ∀ (η : ℚ) (ps : List ℕ) (lim : Limits) (A dp : ℕ), (need η ps).Ok lim A dp →
    (polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps : ℤ) ≤ lim.word ∧
      A + polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps ≤ lim.space ∧
      (lim.space : ℤ) ≤ lim.word ∧ dp + polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) ps ≤ lim.depth

noncomputable def sr2lnkrtTuAsWP4e_pkgNeed (L : Sr2LaySpec) (nc : ℕ) (needE : ℚ → List ℕ → Need) (cE dE : ℚ → ℕ)
    (N0E : ℚ → ℕ) : Sr2lnkrtTuAsWP4ePkgNeed L nc needE cE dE N0E where
  need := sr2lnkrtTuAsWP4eNeed L nc needE
  c0 := sr2lnkrtTuAsWP4eC0 cE
  d0 := sr2lnkrtTuAsWP4eD0 L nc dE
  N0 := sr2lnkrtTuAsWP4eN0 L nc N0E
  hneed := fun h η hη => sr2lnkrtTuAsWP4_hneed (h η hη) _ _
  hed := fun η ps lim A dp h => sr2lnkrtTuAsWP4_ok_ed lim A dp h
  hc0 := fun _ => rfl
  hd0 := fun η => ⟨le_max_left _ _, le_max_right _ _⟩
  hN0 := by
    intro η N h
    have h1 : N0E η ≤ N := (le_max_left _ _).trans h
    have h2 : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans h
    have h3 : sr2lnkreWn3 L nc ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans h
    refine ⟨h1, h2, h3, ?_⟩
    exact (Nat.one_le_two_pow).trans h2
  hbudget := by
    intro η c d X N numR numI numJ w hN hc hd hX
    have hc' : cE η + 1 ≤ c := hc
    have hd' := hd
    exact sr2lnkrtTuAsWP4_budget (cE := cE η) (dE := dE η) (c := c) (d := d) hN hX hc'
      ((le_max_left _ _).trans hd') ((le_max_right _ _).trans hd')
  hok := fun η ps lim A dp h => sr2lnkrtTuAsWP4_ok_own h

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
# WP4e layer 2: the atoms at `Γ = sr2lnkreΓ ..` (`ModSr2LayNestedKindRamTuAsWP4eb`)

Prefix `sr2lnkrtTuAsWP4e`. Agent WP4e, 2026-12-24.
`sr2lnkrtTuAsWP4e_atoms`: `Sr2lnkrtTuAsWP4dAtoms (sr2lnkreZ ..) T h nP Zb Λ ks pl Y` with `Y := WP4eY L nc eta ps`, `T := sr2lnksT`,
from `Sr2lnkrfdPkAt` (`sr2lnkrfd_pk_at`) and the size record `Sr2lnkrfdPkSz` (`sr2lnkrfd_pk_sz`: `nP numJ PA <= PkX = (N^Ka)^8`),
the ties `h.t = T`, `h.Kc = Γ.Kc`, `h.PA = Γ.PA T`, `Λ = sr2lnkreΛ L`, `ks = Γ.ks`, `Zb <= Y` (`_Zb_le`), `pl.nE <= Zb` (WP5bb `hnEZ0`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light





theorem sr2lnkrtTuAsWP4_mx_le {l : List ℕ} {B : ℕ} (h : ∀ y ∈ l, y ≤ B) : sr2lnkrtTuAsNU11_mx l ≤ B := by
  induction l with
  | nil => simp [sr2lnkrtTuAsNU11_mx]
  | cons a l ih =>
    unfold sr2lnkrtTuAsNU11_mx at *
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sr2lnkrtTuAsWP4e_famOf_le {G nk B : ℕ} {w : ℕ → ℕ → ℕ} (h : ∀ g < G, ∀ q < nk, w g q ≤ B) :
    ∀ y ∈ (sr2lnkrtTuAsNU11_famOf G nk w).wl, y ≤ B := by
  intro y hy
  unfold sr2lnkrtTuAsNU11_famOf at hy
  obtain ⟨i, hlt, hi⟩ := List.mem_iff_getElem.1 hy
  rw [List.length_ofFn] at hlt
  simp only [List.getElem_ofFn] at hi
  have hnk : 0 < nk := by
    rcases Nat.eq_zero_or_pos nk with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  rw [← hi]
  exact h _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)) _ (Nat.mod_lt _ hnk)

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- Every entry of the concrete families is `<= Wm`, hence the common width `wm <= Wm`. -/
theorem sr2lnkrtTuAsWP4e_wm_le :
    sr2lnkrtTuAsNU11_wm (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) ≤ sr2lnkreWm L nc := by
  have hG : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := (sr2lnkre_G nc η N es).symm
  unfold sr2lnkrtTuAsNU11_wm
  refine sr2lnkrtTuAsWP4_mx_le ?_
  intro y hy
  simp only [List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · refine sr2lnkrtTuAsWP4e_famOf_le (G := sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (nk := 5)
      (w := (sr2lnkreΓ hk hL nc om η N es).wA) ?_ y hy
    intro g hg q hq
    rw [hG] at hg
    have := (sr2lnkre_FA_H hk hL nc om η N es).wA g hg q hq
    rw [← this, sr2lnkreFA_w L nc hg hq]
    split_ifs <;> exact sr2lnkre_w_le L nc hg (by simp)
  · refine sr2lnkrtTuAsWP4e_famOf_le (G := sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (nk := 2)
      (w := fun g q => if q = 0 then (sr2lnkreΓ hk hL nc om η N es).tg g else (sr2lnkreΓ hk hL nc om η N es).ch g) ?_ y hy
    intro g hg q hq
    rw [hG] at hg
    have e : (if q = 0 then (sr2lnkreΓ hk hL nc om η N es).tg g else (sr2lnkreΓ hk hL nc om η N es).ch g) =
        (if q = 0 then sr2lnksTG L nc g else sr2lnksCH L nc g) := by split_ifs <;> rfl
    rw [e]
    split_ifs <;> exact sr2lnkre_w_le L nc hg (by simp)
  · refine sr2lnkrtTuAsWP4e_famOf_le (G := sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (nk := 2)
      (w := sr2lnktWI (sr2lnkreZ hk hL nc om η N es)) ?_ y hy
    intro g hg q hq
    rw [hG] at hg
    have e : sr2lnktWI (sr2lnkreZ hk hL nc om η N es) g q =
        (if q = 0 then sr2lnkreHi L nc g else sr2lnkreYi L nc g) := by
      unfold sr2lnktWI; split_ifs <;> rfl
    rw [e]
    have := sr2lnkre_hy_le L nc hg
    split_ifs
    · exact this.1
    · exact this.2


/-- The eg family's radix product is at most the ec family's (`hi <= tg`, `yi <= ch`). -/
theorem sr2lnkrtTuAsWP4e_prodE_le {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Z : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hG : Λ.G = sr2lnklG ent) :
    ((sr2lnkrtTuAsNU11_egFT Γ Z).bs Λ t Kc ks).prod ≤ ((sr2lnkrtTuAsNU11_ecFT Γ).bs Λ t Kc ks).prod := by
  unfold sr2lnkrtTuAsNU11_egFT sr2lnkrtTuAsNU11_ecFT
  rw [sr2lnkrtTuAsNU11_famOf_bs _ _ _ _ hG, sr2lnkrtTuAsNU11_famOf_bs _ _ _ _ hG]
  unfold sr2lnklBs
  rw [List.prod_ofFn, List.prod_ofFn]
  refine Finset.prod_le_prod' fun i _ => ?_
  unfold sr2lnklR
  simp only [sr2lnktWI]
  split_ifs <;> first
    | exact le_rfl
    | (apply Nat.pow_le_pow_right (by norm_num); first | exact (hZ _).1 | exact (hZ _).2)
    | exact Nat.one_le_two_pow

end Inst

section Inst2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}


end Inst2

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
Prefix `sr2lnkrtTuAsASMP`. 2026-12-24.

## INVENTORY (field -> route).  Universal route: `Y := WP4eY L nc η ps` (all atoms `<= Y`, `Y <= polyBound sY kY ps`), `Need.Ok` of
`WP4Need needE s k ps` at `(PB+np) dp` (`WP4_ok_own`), combinator `WP4d_word_of` (`v <= c*Y^j`, `c <= 2^b`, `sY j + b <= s`, `kY j <= k`, `j <= 3`),
address sums `PB + c*Y` via `WP4_hW_of`, `PB + D + 4000 Y <= word` via `WP4e_hW_final` (needs `D <= np + polyBound s0 k0`, `s0+1 <= s`).
* scalar words `hwt hwK hwT hwF hwB hwA hnJ hnPw hW1 hW2 hw1 hw2 hw3 hScr hwWc hbNW p1..p6 hbA hbX`: `WP4d_word_of` with atoms `t Kc nTg nF nB PA numJ nP <= Y` (PkAt/PkSz), `hw1 = nInv`, `hw2 = nMK` via ties hz7 hz9 and SZ `tight`.
* address words (`hwL hspO hwT0..hwD hwu hwau hbL0 hbCh hbIW hbJ hbL hbEx hbT hbU hwnE hwC hwT'`): `End + (sum of <= 60 atoms)`, `<= PB + 4000 Y` (layout_lt gives `End < PB`).
* NU9: `hpIn hpOut` are addresses `<= lim.space` (not `<= Zb`).
STOP items (sent to main): (1) `hpO`/`hbEx 13`: `pO = hb+1+|HE|+74 <= lim.word` not derivable (hb arbitrary). (2) `q.TS q.EI q.ED + 16 <= word` when CSR arrays are empty.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light


/-- Generic facts from `Ok` at `A = PB + np`. -/
structure Sr2lnkrtTuAsASMPG0 (lim : Limits) (PB np dp : ℕ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : dp + 1 < lim.depth
  hd4 : dp + 4 < lim.depth
  hd5 : dp + 5 < lim.depth
  h16 : (16 : ℤ) ≤ lim.word
  hw1 : (1 : ℤ) ≤ lim.word
  hw2 : (2 : ℤ) ≤ lim.word
  hspP : PB + np + 23 ≤ lim.space
  hsc : PB + np + 128 ≤ lim.space
  hScr : ((PB + np : ℕ) : ℤ) ≤ lim.word

theorem sr2lnkrtTuAsASMP_G0 {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {PB np dp : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hs : 7 ≤ s) :
    Sr2lnkrtTuAsASMPG0 lim PB np dp := by
  obtain ⟨h1, h2, h3, h4⟩ := sr2lnkrtTuAsWP4_ok_own h
  have h8 : 128 ≤ 2 ^ s := by
    calc 128 = 2 ^ 7 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hp := sr2lnkrtTuAsWP4_pb_ge s k ps
  have hd5 := sr2lnkrtTuAsWP4_depth h (by omega)
  refine ⟨h3, by omega, by omega, hd5, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · exact le_trans (by exact_mod_cast (by omega : 16 ≤ polyBound s k ps)) h1
  · exact le_trans (by exact_mod_cast (by omega : 1 ≤ polyBound s k ps)) h1
  · exact le_trans (by exact_mod_cast (by omega : 2 ≤ polyBound s k ps)) h1
  · exact le_trans (by exact_mod_cast (by omega : PB + np ≤ lim.space)) h3

theorem sr2lnkrtTuAsASMP_hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ sr2lnkrtTuAsWP3Dpv := by
  unfold sr2lnkrtTuAsTDPDivD sr2lnkrtTuAsWP3Dpv; decide +kernel

/-- `np >= M + 32 + nb` (the param block holds the header and `ks`). -/
theorem sr2lnkrtTuAsASMP_np_ge (nb nX : ℕ) : sr2lnkrmM nb + 32 + nb ≤ sr2lnkrmNp nb nX := by
  unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega

section PV
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **B5: the word bound `Sr2lnkrfdPvB` for the V family** (a `need.word` item: degree 3 in `Y`). -/
theorem sr2lnkrtTuAsASMP_pvB {needE : List ℕ → Need} {s k sY kY Y A dp : ℕ} {ps : List ℕ} {lim : Limits}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs : sY * 3 + 7 ≤ s) (hkk : kY * 3 ≤ k) (hY : 1 ≤ Y)
    (ht : sr2lnksT L nc η N es ≤ Y) (hKc : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ Y) (hnb : L.nb ≤ Y)
    (hw2 : 2 ^ sr2lnkreWm L nc ≤ Y)
    (hPV : (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) ≤ Y) :
    Sr2lnkrfdPvB lim.word (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkreWm L nc) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    unfold sr2lnkreFV at hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hg : i / 2 < L.nb := by omega
    split_ifs
    · exact sr2lnkre_w_le L nc (g := i / 2) hg (by simp)
    · exact sr2lnkre_w_le L nc (g := i / 2) hg (by simp)
  · have hbv := sr2lnkrtTuAsWP3_pv_eq hk hL nc om η N es (sr2lnksT L nc η N es)
    have hlen : (sr2lnkreFV L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFV]
    have hnk : (sr2lnkreFV L nc).nk = 2 := rfl
    have hG : (sr2lnkreΛ L).G = L.nb := rfl
    have hwm : sr2lnkreWm L nc ≤ Y := (Nat.lt_two_pow_self).le.trans hw2
    refine sr2lnkrtTuAsWP4d_word_of (c := 64) (j := 3) (b := 7) (Y := Y) hok ?_ (by norm_num) hYp hs hkk
    rw [hbv, hnk, hlen, hG]
    unfold sr2lnkrexrB
    have h1 : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc ≤ Y ^ 3 := by
      calc _ ≤ Y * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul ht hnb) hKc
        _ = Y ^ 3 := by ring
    have h2 : sr2lnksT L nc η N es * L.nb ≤ Y ^ 3 := by
      calc _ ≤ Y * Y := Nat.mul_le_mul ht hnb
        _ ≤ Y ^ 3 := by nlinarith [Nat.one_le_pow 2 Y hY, Nat.pow_le_pow_right hY (show 2 ≤ 3 by norm_num)]
    have h3 : Y ≤ Y ^ 3 := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
    have h4 : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY
    have e1 : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2 =
        2 * (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc) := by ring
    have e2 : L.nb * 2 = 2 * L.nb := by ring
    rw [e1]
    generalize sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc = u at *
    generalize sr2lnksT L nc η N es * L.nb = v at *
    generalize Y ^ 3 = y3 at *
    generalize 2 ^ sr2lnkreWm L nc = a at *
    omega

/-- **B5: `Pro.hG`** with `PV := Γ.PV t`, `Dpv := 23`, `Tpv := WP3Tpv`. -/
theorem sr2lnkrtTuAsASMP_hG {lim : Limits} {μ : ℕ → ℤ} {P Scr : ℕ}
    (h3 : μ (P + (sr2lnkrmM L.nb + 3)) = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hks : ∀ g < L.nb, μ (P + (sr2lnkrmM L.nb + 32 + g)) = (((sr2lnkreΓ hk hL nc om η N es).ks g : ℕ) : ℤ))
    (hksle : ∀ g < L.nb, (sr2lnkreΓ hk hL nc om η N es).ks g ≤ (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hKc : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Scr) (hSp : Scr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (B : Sr2lnkrfdPvB lim.word (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkreWm L nc)) :
    ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv
        (sr2lnkrtEdIn Scr [(P : ℤ), (sr2lnksT L nc η N es : ℕ), Scr] μ'') (sr2lnkrtTuAsWP3E L nc)
        [P, sr2lnksT L nc η N es, Scr] ((sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
        (sr2lnkrtTuAsWP3Tpv L nc (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreWm L nc)) := by
  intro μ'' hμ
  have := Sr2lnkrexG.sr2lnkrtTuAsWP3_hG (L := L) (nc := nc) (lim := lim) (μ := μ) (P := P)
    (t := sr2lnksT L nc η N es) (Kc := (sr2lnkreΓ hk hL nc om η N es).Kc) (Scr := Scr) (wm := sr2lnkreWm L nc)
    (ks := (sr2lnkreΓ hk hL nc om η N es).ks) h3 hks hksle hKc hS hSp hsw B μ'' hμ
  rwa [sr2lnkrtTuAsWP3_pv_eq hk hL nc om η N es] at this

end PV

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
`Sr2lnkrtTuAsASMPScOut` = the `Pro` fields `hwt hwK hwT hwF hwB hwA hnJ hnPw hW1 hW2 hw1 hw2 hw3` (verbatim types), from the atom bundle
`Sr2lnkrtTuAsASMPSc` (all `<= Y`, `Y <= polyBound sY kY ps`; atoms from `PkAt`/`PkSz`/SZ `tight`) and `Need.Ok` (route `WP4d_word_of`, `j = 1`).
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMPSc (t Kc nTg nF nB PA numJ nP Y : ℕ) : Prop where
  hY : 1 ≤ Y
  ht : t ≤ Y
  hKc : Kc ≤ Y
  hTg : nTg ≤ Y
  hF : nF ≤ Y
  hB : nB ≤ Y
  hPA : PA ≤ Y
  hJ : numJ ≤ Y
  hP : nP ≤ Y
  hInv : (numJ / nP + 1) * PA ≤ Y

structure Sr2lnkrtTuAsASMPScOut (lim : Limits) (t Kc nTg nF nB PA numJ nP : ℕ) : Prop where
  hwt : (t : ℤ) ≤ lim.word
  hwK : (Kc : ℤ) ≤ lim.word
  hwT : (nTg : ℤ) ≤ lim.word
  hwF : (nF : ℤ) ≤ lim.word
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  hwA : (PA : ℤ) ≤ lim.word
  hnJ : (numJ : ℤ) ≤ lim.word
  hnPw : (nP : ℤ) ≤ lim.word
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word

theorem sr2lnkrtTuAsASMP_sc {needE : List ℕ → Need} {s k sY kY Y A dp : ℕ} {ps : List ℕ} {lim : Limits}
    {t Kc nTg nF nB PA numJ nP : ℕ}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs : sY * 1 + 7 ≤ s) (hkk : kY * 1 ≤ k) (At : Sr2lnkrtTuAsASMPSc t Kc nTg nF nB PA numJ nP Y) :
    Sr2lnkrtTuAsASMPScOut lim t Kc nTg nF nB PA numJ nP := by
  have hw : ∀ {v c : ℕ}, v ≤ c * Y ^ 1 → c ≤ 2 ^ 7 → (v : ℤ) ≤ lim.word := fun hv hc =>
    sr2lnkrtTuAsWP4d_word_of (j := 1) (b := 7) hok hv hc hYp hs hkk
  have hdiv : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have hmk : nF * (nTg / nF) ≤ nTg := Nat.mul_div_le _ _
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := At
  have e := fun {v : ℕ} (h : v ≤ 100 * Y) => hw (c := 100) (v := v) (by simpa using h) (by norm_num)
  exact ⟨e (by omega), e (by omega), e (by omega), e (by omega), e (by omega), e (by omega), e (by omega),
    e (by omega), e (by omega), e (by omega), e (by omega), e (by omega), e (by omega)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM-R0: the front record `R0 : Sr2lnkrtTuAsTP14Res` of bucket S2 (`ModSr2LayNestedKindRamTuAsASMR0a`)

Prefix `sr2lnkrtTuAsASMR0`. Agent R0, 2026-12-24.

## DESIGN POINT (needs main): R0.b is not needed and is likely unprovable
`Sr2lnkrtTuAsTP14Res` also has the field `b` (BRes at `ex := TP13Ex0`, i.e. header slot 37 = 0). `sr2lnkrtTuAsTP14_hFr` never reads `R.b` and `_hB` never reads `R.fr`/`R.mbIn`
(only `R1`).

## FIELD TABLE of `FrRes` (field : producer; all at start memory `mu1` with `Mfr mu1 = WP1cMfrDef mu Scr Dpv`: cells `< Scr` or `>= Scr+Dpv` agree with the run memory `mu`;
every cell fact below is read from `mu` and moved to `mu1` by that agreement, valid since the cells are `< PB <= Scr` )
* `N : Sr2lnkrtTuFNum W S Zb B0 P0 .. z Ds` (`F1`) : bound atoms `znT .. zEW zWW zWN zFI <= Zb` from SZ9 tight (`sr2lnkrtTuAsSZI_all`, needs `hom`) with `Zb := Zc*Y1` (`TP5_big_ge`);
  `one`, `hnT1` positivity (instance); `hW : S + 4000 Zb <= W` from `Need.Ok` (`need.word` polynomial, WP4d `_word_of`); `hPD : PB + D <= S`, `hEPB aE aP aFR aEDGE aPOOL` layout
  (WP4d `_layout`, bucket P `ASMPa`); `hD hD1 hD2 ..` expression depths `3 + dep e <= D` of the front stage bodies (WP1d `hDall`/WP4 depth atoms; `Ds` = the `.s3` bodies of `sp.fx`).
* `hE : E = ChAE B0 z` : budget choice. NOTE consistency: the ledger says `E + 1 = EDG` (`EDG` = Ed output address); then `ChAE B0 z + 1 = EDG` must hold, i.e. `B0`/`z` are chosen so that the layout end is `EDG - 1` (WP4 SPACE BUDGET LEMMA, ASM B11). S2 has `ChAE B0 z <= lim.space` only. Producer: bucket Z / main.
* `hhas : forall tau < nT, exists i < nE, tau i = tau` : `tau` is the edge-target map of the run (`sr2lnkraEdC` post `Sr2lcEdgesLoc`; every vertex `< nT` has an edge target); bucket S3/Ed post, same data as `hed`.
* `sp nl hnl hlib Bb hP` : placement. `sp, nl` from `gap_sp` (`sp.nl = nl`, shapes) [Lc/G1]; `hlib : HLib P nl` from `Sr2lnkraAt` libs `hdiv hpow hlog` (WP1_place); `Bb` = the chain-B body `TP15BBody`;
  `hP` = `H`-locator over `TP14H sp hb (FBody ..) Bb` (TP17 `_loc` from `hP` of the whole `TP17H`, `hAt`).
* `hnE : z.nE <= lim.space` : `znE <= Zb <= S` (`FNum`) or Ed post + `hnE` of P bucket.
* `hed : forall i < nE, (EDGE+1+5i+4 < B0 or E <= ..) and .. < PB and mu1 (..) = tau i and tau i < nT` : Ed post cells (`Sr2lcEdgesLoc`, loader `hld`, TP16) read at `mu`, address `< PB <= Scr` so `Mfr` transfers;
  `< B0 or E <= ` from `EDG + 1 + 5 nE <= ChAE` placement (WP4 space budget).
* `hW hN hJ` : `XpV Q.cr/cn/cj (fun _ => 1) z.nT = z.totW/totN/totJ`: `rfl` when `z := sr2lnkrtTuAsPSz lab cn ..` and `Q.cr = lab.cR`, `Q.cn = cn`, `Q.cj = lab.cJ` (`sr2lnkrtTuAsPSz_W/_N/_J`); `Q := WP6Q0 Ysz` data tie (bucket Z / Lc).
* `hnW hMK` : `rfl` (`sr2lnkrtTuAsPSz_nW`, `_MK`) for `z := PSz`, with `nB` the run's `nB` and `z.nI = nTg/nF`.
* `Lambda ks dg Dm C` : `C : Sr2lnkrtTuCtx Lambda lim.word lim.space PB D B0 E mu1 (LayHv ..) ks dg Dm` = the NU9 `C` loader/package context (WP5b B8: `WP5b_ties`, `WP5b_atoms`, loader memory `mu1 = TP16Mem`); `Lambda ks dg` = Ed/NU9 data
  `sr2lnkrexrL` of `Sr2lnkrtTuAsWP5dSig` (WP5d), `Dm` depth budget. Bucket `W`/B8.
* `hDs : forall i < 19, (HFrontShs sp.fx)[i] = .s3 hl e -> e in Ds` and `hfxbd : sp.fx.bd = PtDE SlDWE SlnW (3 + LayK)` : by choice of `Ds := all .s3 expressions of HFrontShs sp.fx` and of `sp.fx.bd` in the `sp` built in `gap_sp`
  (Lc/G1: `sp` is existential; add `sp.fx.bd` to its conclusion).
* `R0, R1 : TP14Stg` (the two stage records; `R0` at `ChAE B0 z0` with `z0 = TP10z0 z`, `R1` at `E`/`z`): `CD` (`TLFColD`) from the front chain TT1a (`front_total`, `TT1a` column data) at `mu1`;
  `hcx hck hcb hcl hc1 : TLFHcol` from `WP5dFr` mask data (`WP5d_toPar`, `_rs`, `_ns`, `_db`, `_pfq_app`) + `Sr2lnkrtTuCtx` `C`; `hxZ hkZ hbZ hlZ h1Z hcrZ hcnZ hcjZ hsR hsN hsJ <= Zb` from `Q = WP6Q0`/SZ9 counts and `Zb := Zc*Y1` (bucket Z);
  `VR VN VJ hVR hVN hVJ` value maps with `VR qf i 0 0 = Q.cr i` (Lc/WP6 `Q` data, definitional choice `VR := fun _ i _ _ => Q.cr i`); `hbR hbN hbJ : PfQ ..` from WP5c/WP5d `_Fr` slots + `en/er` mask rules (WP5a `_dec`, WP5dGap `hnPv`).
* `h15 h16 h17 h18 h19 : ChAIG ..` : the stage `Meets` for the five column stages `TLFsDwe/sWb/sNb/sMkx/sMkt` at `hb + 4 + 3*14..18` : TP14/TT1a chain-stage lemmas (`TT1a _stage`, TP14d) from `R0.CD`, `hcx..`, `TLFIPre` done-lists.
* `hprov` : frame provenance of `TP11fl` at `TP14b2`: TP11/TP12 `FrOk` frame lemmas (`sr2lnkrtTuAsTP11_*`, TP14b `_okAt`); pure combinatorics, no run data.
* `hT : sr2lake3sStArgs.. + 2 + QrT nE + TLT .. <= Tfr` : time bound; `Tfr` is chosen = the LHS (S2 passes `Tfr` as parameter; TM `hF` of WP6c: `TT1a _front_total <= cF*X0`). Bucket Z/WP6c.
* `hd4 : d + 4 < lim.depth` : `Need.Ok` depth (`need.depth`, `d >= d0`; WP4e `hd`). Bucket P/WP4.
* `mbIn` : `ChAPost -> Mb` : `WP8Mb` is `Mfr`-definitional (`sr2lnkrtTuAsWP8_Mb_of_post`) from `ChAPost` and the `z.nT` layout (`WP8_hMb_lay`): derivable by `WP8_Mb_of_post` once `Mb` unfolds; left as a field only because `Mb` is abstract here.

## NOT DERIVED HERE / residual
Everything in `Sr2lnkrtTuAsASMR0Rem` (all fields above except `hex hlim hword`) plus `hd4`, `mbIn`: the whole content is `Sr2lnkrtTuAsASMR0Res`. The producers are in other buckets (P, T2/Dd, Z/WP6c, S3, WP5b/B8) as listed; none was found FALSE.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The residual fields of `Sr2lnkrtTuAsTP14FrRes` (verbatim types) after removing `hex hlim hword`. -/
structure Sr2lnkrtTuAsASMR0Rem (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) : Type where
  N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds
  hE : E = sr2lnkrtTuChAE B0 z
  hhas : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  hnl : nl = sp.nl
  hlib : Sr2lnkrtTuAsHLib P nl
  Bb : Stmt
  hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb)[j]?
  hnE : z.nE ≤ lim.space
  hed : ∀ i < z.nE, (EDGE + 1 + 5 * i + 4 < B0 ∨ E ≤ EDGE + 1 + 5 * i + 4) ∧
      EDGE + 1 + 5 * i + 4 < PB ∧ μ0 (EDGE + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < z.nT
  hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW
  hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN
  hJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ
  hnW : z.nW = 3 * nB
  hMK : z.nMK = nF * z.nI
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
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



/-- `FrRes` from the remainder: `hlim hword` by the choice `S := lim.space`, `W := lim.word`, `hex` from the word bounds. -/
def sr2lnkrtTuAsASMR0_mkFr {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {Tfr : ℕ} (R : Sr2lnkrtTuAsASMR0Rem W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr)
    (hS : lim.space = S) (hWd : lim.word = W) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuAsTP14FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr :=
  { hex := hex, hlim := hS, hword := hWd, N := R.N, hE := R.hE, hhas := R.hhas, sp := R.sp, nl := R.nl, hnl := R.hnl, hlib := R.hlib, Bb := R.Bb, hP := R.hP, hnE := R.hnE, hed := R.hed, hW := R.hW, hN := R.hN, hJ := R.hJ, hnW := R.hnW, hMK := R.hMK, Λ := R.Λ, ks := R.ks, dg := R.dg, Dm := R.Dm, C := R.C, hDs := R.hDs, hfxbd := R.hfxbd, R0 := R.R0, R1 := R.R1, h15 := R.h15, h16 := R.h16, h17 := R.h17, h18 := R.h18, h19 := R.h19, hprov := R.hprov, hT := R.hT }

/-- **The ONE residual structure of the front record `R0`** (exact terms: see the docstring table).
`rem` is the `FrRes` remainder at every start memory `μ1` with `Mfr μ1`; `mbIn` is the `ChAPost -> Mb` step (WP8 `Mb`). -/
structure Sr2lnkrtTuAsASMR0Res (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tfr : ℕ) (Mfr Mb : (ℕ → ℤ) → Prop) : Type where
  hd4 : d + 4 < lim.depth
  rem : ∀ μ1, Mfr μ1 → Sr2lnkrtTuAsASMR0Rem W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ1 Tfr
  mbIn : ∀ (μ1 μ2 : ℕ → ℤ), Mfr μ1 → (
    ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj) → Mb μ2



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM-S7: bucket B6 adapted to the C/R0/R1 changes (`ModSr2LayNestedKindRamTuAsASMS7a`)

Prefix `sr2lnkrtTuAsASMS7`. Agent S7, 2026-12-24. PRIMED copy (ASMS2a is NOT edited: R1a imports S2a, so S7a imports R1a).

## Changes vs `ASMS2a`
* `Sr2lnkrtTuAsASMS2Out` is already generic in `Mb Mt`; used unchanged with `Mb := ASMR1Mb Mfr PB D B0 E z (LayHv ..) tau Q0`. `Out.hMb` is `sr2lnkrtTuAsASMR1_hMb`.
* `Sr2lnkrtTuAsASMS7R0Res`: primed copy of `ASMR0Res` (`hd4 rem mbIn`) whose `mbIn` is exactly the `mbIn` field type of `Sr2lnkrtTuAsASMCRes`
  (post of `ASMC_front`: `qf = Qf0`, ID cells). `ASMR0Res.mbIn` is too weak to give `ASMR1Mb`. `ASMR0Rem`/`_mkFr`/`_hex` of `ASMR0a` are reused unchanged.
* `sr2lnkrtTuAsASMS7_hFr`: `ASMC_hFr` for `R0` (needs only `hd4 fr mbIn`; the chain-B part `b` of `CRes` is not provided at `ex = TP13Ex0`).
* `Sr2lnkrtTuAsASMS7Res`: `R0 : ASMS7R0Res`, `R1 : ASMR1Res` (run data `S0 L hk hL nc om η Nr es hnc hη numI w inst` are parameters). The IB record is ONE field `ib` with exactly the conclusion of
  `sr2lnkrtTuAsASMC_ibStage` (`A := q.ibA, X := CRa, Y := q.nlA, p := pIB, done := doneIB`), plus `hqu : q.ibA = u.ibA`, `hnTu : u.nT = nT`, `hFiu`; `hd0` is the stronger `done0 ⊆ doneIB`
  (give `Or.inr`). hMt cells `eEO eLO xEO yEO xLO yLO` stay residual (loader/NU2 facts, not derivable here).
* `sr2lnkrtTuAsASMS7_B6`: `S2Out` from `S7Res`; `hFr` = `S7_hFr`, `hB` = `ASMC_hB (ASMR1_R1 ..)`. Extra hypotheses vs `S2_B6`: `hd : d + 4 < lim.depth`, `hS : lim.space = S`, `hW : lim.word = W`,
  `hex : forall i < 64, (TP13Ex0 N nE EDG CLS (nTg/nF) nP pO i : Z) <= W` (`ASMR0_hex`).
* `sr2lnkrtTuAsASMS7_hfNU1`: the `NU1Tabs` part of `R1Res.b.hf`: `ChACHolds mu3 (NU1Tabs h pl)` from `ChBPost`, the chain-B frame `ASMCFr mu2 mu3`, the ID cells at `mu2`
  (part of the strengthened `R1Post`; `qf = Qf0` is also there) and `ChAE B0 z <= PB` (via `ASMC_hID3` + `NU1_holds`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- **R0 residual structure, primed**: `ASMR0Res` with the `mbIn` of `ASMCRes`. -/
structure Sr2lnkrtTuAsASMS7R0Res (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tfr : ℕ) (Mfr Mb : (ℕ → ℤ) → Prop) : Type where
  hd4 : d + 4 < lim.depth
  rem : ∀ μ1, Mfr μ1 → Sr2lnkrtTuAsASMR0Rem W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ1 Tfr
  mbIn : ∀ (μ1 μ2 : ℕ → ℤ), Mfr μ1 → (
    ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj ∧ (∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧
        Sr2lnkrtTuChACHolds μ2 (sr2lnkrtTuChAFinTabs B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf))) → Mb μ2

/-- **`hFr` from the primed R0 structure** (copy of `ASMC_hFr`, `fr` from `rem` + `hS hWd hex`). -/
theorem sr2lnkrtTuAsASMS7_hFr {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {Tfr : ℕ} {Mfr Mb : (ℕ → ℤ) → Prop} {qf : ℕ → ℕ}
    (R : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Tfr Mfr Mb)
    (hS : lim.space = S) (hWd : lim.word = W) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W) :
    ∀ μ1, Mfr μ1 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf) args →
      Meets lim P (hb + 61) (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2) := by
  intro μ1 hm args hargs
  have fr := sr2lnkrtTuAsASMR0_mkFr (R.rem μ1 hm) hS hWd hex
  have H := sr2lnkrtTuAsASMC_front (W := W) (S := S) (Zb := Zb) (Ds := Ds) (ex := ex) (hex := fr.hex) (lim := lim) (Pg := P) (d := d + 1) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ1) (z := z) (P0 := P0) (t := t) (Kc := Kc) (FR := FR) (nF := nF) (nB := nB) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (nPv := nPv) (EDGE := EDGE) (POOL := POOL) (numR := numR) (N := fr.N) (hlim := fr.hlim) (hword := fr.hword) (hE := fr.hE) (hd := by have := R.hd4; omega) (tau := tau) (Q := Q) (hhas := fr.hhas) (sp := fr.sp) (hb := hb) (nl := fr.nl) (hnl := fr.hnl) (hlib := fr.hlib) (Bb := fr.Bb) (hP := fr.hP) (hnE := fr.hnE) (hed := fr.hed) (hW := fr.hW) (hN := fr.hN) (hJ := fr.hJ) (hnW := fr.hnW) (hMK := fr.hMK) (Λ := fr.Λ) (ks := fr.ks) (dg := fr.dg) (Dm := fr.Dm) (C := fr.C) (hDs := fr.hDs) (hfxbd := fr.hfxbd) (R0 := fr.R0) (R1 := fr.R1) (h15 := fr.h15) (h16 := fr.h16) (h17 := fr.h17) (h18 := fr.h18) (h19 := fr.h19) (args := args) (qf0 := qf) (hargs := hargs) (hprov := fr.hprov qf args hargs)
  exact Meets.mono H fr.hT (fun r μ2 h => ⟨h.1, R.mbIn μ1 μ2 hm h.2⟩)

/-- **The residual structure of B6** (adapted). -/
structure Sr2lnkrtTuAsASMS7Res {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ)
    (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ)
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type where
  R0 : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P' d pB PB D B0 E z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
    (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) tau Q0 hb Tfr (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) (sr2lnkrtTuAsASMR1Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0)
  R1 : Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB PB D B0 E z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
    (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) Tfr Tb S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB
  ib : ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P' d PB D B0 E μ s doneIB ∧
      s.A = q.ibA ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [q.ibA, CRa, q.nlA] ∧ s.p = pIB ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = q.ibA + nT ∧ (s.val i : ℤ) = (u.FiIB : ℤ))
  hqu : q.ibA = u.ibA
  hnTu : u.nT = nT
  hd0 : ∀ t ∈ done0, t ∈ doneIB
  eEO : μ (q.EO + q.numR) = q.psEIc
  xEO : sr2lnkrtTuXzO PB D (q.EO + q.numR)
  yEO : q.EO + q.numR < B0 ∨ E ≤ q.EO + q.numR
  eLO : μ (q.LO + q.numRJ) = q.lvN
  xLO : sr2lnkrtTuXzO PB D (q.LO + q.numRJ)
  yLO : q.LO + q.numRJ < B0 ∨ E ≤ q.LO + q.numRJ


/-- **`NU1Tabs` Holds at `μ3`** (the front-table part of `R1Res.b.hf`): chain-B post, chain-B frame, ID cells at `μ2`, `ChAE B0 z ≤ PB`. -/
theorem sr2lnkrtTuAsASMS7_hfNU1 {numR numJ nPv : ℕ} {PB D B0 E : ℕ} {μ0 μ2 μ3 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    (hq : Sr2lnkrtTuChBPost PB D B0 E μ0 μ3 h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj rclv vofv inv0 jofv)
    (hF : sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3) (hI : ∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ))
    (hEPB : sr2lnkrtTuChAE B0 z ≤ PB)
    (hO : h.O = sr2lnkrtTuLayOW B0)
    (eID : pl.ID = sr2lnkrtTuChAID B0 z) (eCR : pl.CRa = sr2lnkrtTuChACR B0 z ∧ pl.nCR = z.nT)
    (eCJ : pl.CJa = sr2lnkrtTuChACJ B0 z ∧ pl.nCJ = z.nT)
    (eOJ : pl.OJa = sr2lnkrtTuLayOJ B0 z ∧ pl.nOJ = z.nT + 1) (eOW : pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1)
    (tcr : ∀ τ < h.nT, pl.cr τ = cr τ) (tcj : ∀ τ < h.nT, pl.cj τ = cj τ)
    (toj : ∀ τ ≤ h.nT, pl.oj τ = pj τ) (tow : ∀ τ ≤ h.nT, pl.ow τ = off τ)
    (txv : ∀ τ < h.nT, pl.xv τ = xv τ) (tκ : ∀ τ < h.nT, pl.κv τ = κv τ)
    (tbb : ∀ τ < h.nT, (if pl.bb τ then 1 else 0 : ℕ) = bv τ)
    (tlv : ∀ τ < h.nT, pl.lv τ = lv τ) (tdw : ∀ τ < h.nT, pl.dw τ = dw τ) (tk1 : ∀ τ < h.nT, pl.k1 τ = k1 τ) :
    Sr2lnkrtTuChACHolds μ3 (sr2lnkrtTuAsNU1Tabs h pl) := by
  have hnT : h.nT = z.nT := hq.A.lay.2.1
  have hI3 := sr2lnkrtTuAsASMC_hID3 hEPB hF hI
  exact sr2lnkrtTuAsNU1_holds h pl hq.A (by rw [hnT]; exact hI3) hO eID eCR eCJ eOJ eOW tcr tcj toj tow txv tκ tbb tlv tdw tk1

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


/-! Before RCL reads the tag lookup and IB reads NL, compute both from
the real B header. Preserve the other five calls and their local indices. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill
open Light

/-- The offset, count and divisor are stage-specific. Header slots 3..98
are shared by all three calls. -/
def shared : List Expr := (List.range' 8 96).map Expr.var

def lamArgs : List Expr :=
  [v 77, v 12, v 3, v 4, k 0, k 0, k 0] ++ shared

def nlArgs : List Expr :=
  [v 77 +' v 12 +' v 41 +' k 13, v 6, v 3, v 4,
   v 29 +' v 41 *' v 17, v 6, k 1] ++ shared

def labelA (h : Sr2lnkrtTuHv) := h.ex 37 + h.nTg + h.ex 1 + 13
def idA (h : Sr2lnkrtTuHv) := h.DWE + h.ex 1 * h.nW

def lamVals (h : Sr2lnkrtTuHv) (B0 PB : ℕ) :=
  sr2lake3sStArgs (h.ex 37) h.nTg B0 PB (sr2lnkrtTuHvL h 0 0 0)
def nlVals (h : Sr2lnkrtTuHv) (B0 PB : ℕ) :=
  sr2lake3sStArgs (labelA h) h.nT B0 PB (sr2lnkrtTuHvL h (idA h) h.nT 1)

def valid (lim : Limits) (loc μ : ℕ → ℤ) (args : List Expr) (vals : List ℤ) :=
  (∀ e ∈ args, Expr.Safe lim ⟨loc, μ⟩ e) ∧
  args.map (fun e => e.val ⟨loc, μ⟩) = vals

private theorem shared_safe {lim : Limits} {loc μ : ℕ → ℤ} :
    ∀ e ∈ shared, Expr.Safe lim ⟨loc, μ⟩ e := by
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  simp [Expr.Safe]

variable {lim : Limits} {h : Sr2lnkrtTuHv} {μ : ℕ → ℤ}
    {PB B0 numJ nP nPv POOL : ℕ} {z : Sr2lnkrtTuSz}

theorem lam_valid (x : ℤ) (hw : 13 ≤ lim.word) :
    valid lim (frame (x :: sr2lnkrtTuAsTP12BArgs PB B0 z h numJ nP nPv POOL)) μ
      lamArgs (lamVals h B0 PB) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he|he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe] <;> omega
    · exact shared_safe _ he
  · rfl

theorem nl_valid (x : ℤ) (hw : 13 ≤ lim.word)
    (hn : (labelA h : ℤ) ≤ lim.word) (hi : (idA h : ℤ) ≤ lim.word) :
    valid lim (frame (x :: sr2lnkrtTuAsTP12BArgs PB B0 z h numJ nP nPv POOL)) μ
      nlArgs (nlVals h B0 PB) := by
  let loc := frame (x :: sr2lnkrtTuAsTP12BArgs PB B0 z h numJ nP nPv POOL)
  have e1 : loc 77 = h.ex 37 := by rfl
  have e2 : loc 12 = h.nTg := by rfl
  have e3 : loc 41 = h.ex 1 := by rfl
  have e4 : loc 29 = h.DWE := by rfl
  have e5 : loc 17 = h.nW := by rfl
  refine ⟨?_, ?_⟩
  · change ∀ e ∈ nlArgs, Expr.Safe lim ⟨loc, μ⟩ e
    intro e he
    rcases List.mem_append.mp he with he|he
    · unfold labelA at hn
      unfold idA at hi
      have hpos : 0 ≤ (h.ex 1 : ℤ) * (h.nW : ℤ) := by positivity
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hn hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Expr.Safe, Expr.val, Op.eval, e1, e2, e3, e4, e5, abs_le, true_and] <;> omega
    · exact shared_safe _ he
  · unfold nlVals sr2lake3sStArgs
    rw [show (labelA h : ℤ) = (h.ex 37 : ℤ) + h.nTg + h.ex 1 + 13 by simp [labelA]]
    have hv : sr2lnkrtTuHvL h (idA h) h.nT 1 =
        idA h :: (sr2lnkrtTuHvL h (idA h) h.nT 1).tail := by rfl
    rw [hv, List.map_cons, show (idA h : ℤ) = (h.DWE : ℤ) + h.ex 1 * h.nW by simp [idA]]
    rfl

def overhead := (lamArgs.map Expr.cost).sum + 2 + (nlArgs.map Expr.cost).sum + 2

theorem overhead_le : overhead ≤ 240 := by decide

private theorem frame_update (x y : ℤ) (xs : List ℤ) :
    Function.update (frame (x :: xs)) 0 y = frame (y :: xs) := by
  ext j
  cases j <;> simp [Function.update, frame]

/-- Inline the existing five-call procedure so its call depth is unchanged. -/
def body (hT pLam : ℕ) : Stmt :=
  .call pLam lamArgs 0 ;; .call (sr2lnkrtTuAsNU1P hT 7) nlArgs 0 ;;
  sr2lnkrtTuAsTP15BBody hT

theorem meets {P : Program} {d hT pLam pB TL TN TB T : ℕ}
    {RL : ℤ → (ℕ → ℤ) → Prop} {RN : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop}
    {R : ℤ → (ℕ → ℤ) → Prop} {args : List ℤ}
    (hd : d < lim.depth) (hw : 13 ≤ lim.word)
    (hn : (labelA h : ℤ) ≤ lim.word) (hi : (idA h : ℤ) ≤ lim.word)
    (hp : P[pB]? = some (body hT pLam))
    (hbare : P[sr2lnkrtTuAsWP1pB hT]? = some (sr2lnkrtTuAsTP15BBody hT))
    (hargs : Sr2lnkrtTuAsTP12BOk PB B0 z h numJ nP nPv POOL args)
    (hl : Meets lim P pLam (d + 1) (lamVals h B0 PB) μ TL RL)
    (hnl : ∀ r μ1, RL r μ1 →
      Meets lim P (sr2lnkrtTuAsNU1P hT 7) (d + 1) (nlVals h B0 PB) μ1 TN (RN μ1))
    (hb : ∀ r μ1, RL r μ1 → ∀ s μ2, RN μ1 s μ2 →
      ∀ xs, Sr2lnkrtTuAsTP12BOk PB B0 z h numJ nP nPv POOL xs →
      Meets lim P (sr2lnkrtTuAsWP1pB hT) d xs μ2 TB R)
    (ht : 240 + TL + TN + TB ≤ T) :
    Meets lim P pB d args μ T R := by
  obtain ⟨x, rfl⟩ := hargs
  have ho := overhead_le
  unfold overhead at ho
  refine ⟨_, hp, ?_⟩
  unfold body
  refine Ends.callThen hl ?_ (lam_valid x hw) hd (by omega)
  intro r μ1 h1
  rw [frame_update]
  refine Ends.callThen (hnl r μ1 h1) ?_ (nl_valid r hw hn hi) hd (by omega)
  intro s μ2 h2
  rw [frame_update]
  obtain ⟨b, hbp, he⟩ := hb r μ1 h1 s μ2 h2 _ ⟨s, rfl⟩
  rw [hbare] at hbp
  cases Option.some.inj hbp
  exact Ends.mono he (by omega) fun _ e => e

end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

end
end

section

@[expose] public section


/-! Append helper code after PPV. All previously used addresses still
name the same bodies, including the bare B routine at hT + 77. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill
open Light

def first (hT tsz : ℕ) := sr2lnkrtTuAsWP1ppv hT tsz + 1
def entry (hT tsz : ℕ) := first hT tsz + 3

def lamE (L : Sr2LaySpec) (nc : ℕ) :=
  sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK
    (sr2lnkrtTuAsGLlamB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) sr2lnkrtTuLayK)

def extra (L : Sr2LaySpec) (nc nl hT tsz : ℕ) : List Stmt :=
  [sr2lake3sStBody (first hT tsz + 1) sr2lnkrtTuLayK,
   sr2lake3FillBody (first hT tsz + 2),
   sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl (lamE L nc),
   body hT (first hT tsz)]

theorem prefix_at {P : Program} {nl i hb : ℕ} {b : Stmt} {H extra : List Stmt}
    (ha : Sr2lnkraAt P nl i hb b (H ++ extra)) :
    Sr2lnkraAt P nl i hb b H := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, fun j hj => ?_⟩
  exact (ha.2.2.2.2 j (by rw [List.length_append]; omega)).trans (List.getElem?_append_left hj)


end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

end
end

section

@[expose] public section


/-!
`Sr2lnkrtTuAsASMEZRes` = `Sr2lnkrtTuAsWP1cRes` (WP1cc) with the field `hcode` REMOVED (the body at `i` is now `sr2lnkrtTuAsASMEZBody`, not `Ld ;; Rest`)
and the field `hnE0 : 0 < nE` ADDED. All other fields keep their names and types, so the bucket producers (C, P, S7, T4, T6, W, Z) plug into it unchanged.
`sr2lnkrtTuAsASMEZ_rest_ends` is the copy of `sr2lnkrtTuAsWP1c_meets_all` up to the `Rest` run.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Sr2lnkrtTuAsWP1cRes` without `hcode`, with `hnE0`. -/
structure Sr2lnkrtTuAsASMEZRes (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  /-- `Γ.nktW`, the program numeral of the `ex 54` set -/
  Wc : ℕ
  loc : ℕ → ℤ
  μ1 : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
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
  PR : Sr2lnkrtTuAsWP1cPro lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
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
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3180)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0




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
# WP6cc: `sr2lnkrtTuAsWP6c_time`, `_BC`, `_ZQ` and the hypothesis structure `Sr2lnkrtTuAsWP6cHyp`

Prefix `sr2lnkrtTuAsWP6c`. Agent WP6c, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The count envelope `Zb = Zc * Y1`. -/
noncomputable abbrev sr2lnkrtTuAsWP6cZb (C : ℝ) (N : ℕ) (E : ℚ) : ℕ := sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N


/-- IB is a seven-argument Xp stage. The four-entries-per-item
generator has its own charge later in the tail. -/
theorem sr2lnkrtTuAsWP6c_prefix {Y Z nT Lib Tib : ℕ}
    (hlog : Nat.log2 (Z + 1) ≤ Y) (hL : Lib ≤ Y) (hn : nT + 1 ≤ Z)
    (ht : Tib ≤ sr2lnkrtTuXfT (nT + 1) 500 + 10 * 3 + 20) :
    Lib + 2 + Tib ≤ (Z + 1) * sr2lnkrtTuAsTP5Q0 Y := by
  obtain ⟨_, _, _, h1, _⟩ := sr2lnkrtTuAsWP6c_env hlog
  have hx := sr2lnkrtTuAsTT_xfZ (K' := Lib + 46) (tq := 500) le_rfl
    (le_trans (by omega) (h1 Lib hL)) hn (le_refl (sr2lnkrtTuAsTP5Q0 Y))
  omega


/-! ### The hypothesis structure -/

/-- Interface parameters: the `TM`/`BC` data of `Sr2lnkrtTuAsTP15Res` (`Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU mE nSE nE2 mL nSL nI nT2 cR cJ`)
and the numerics `N E Eb Cn Ke C1 C3 C4 sz`; `Ysz = sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz`. Internal data (front record `D`, chain-B arguments, back-end sets) are fields. -/
structure Sr2lnkrtTuAsWP6cHyp (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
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




/-- **TP3 `hQ`**: `Q := cT * (Y1 * WP6Q0 Ysz)` is polylog if every free item of `sz` is (`hsz`); the exponent is `3 (k + Ke + 1) + 1`.
(TP3 `hZ` is `WP6_hZ` with `E >= 0`, `E <= Eb` from `WP4e_E_bounds`.) -/
theorem sr2lnkrtTuAsWP6c_ZQ {Pd : ℕ → List ℕ → Prop} {Cn Eb Ke k N1 cT : ℕ} {sz : ℕ → List ℕ → sr2lnkrtTuAsWP6cSz} {csz : ℝ}
    (hc : 0 ≤ csz)
    (hsz : ∀ N es, max 1 N1 ≤ N → Pd N es → ∀ x ∈ (sz N es).items, (x : ℝ) ≤ csz * (Real.log N + 1) ^ k) :
    ∃ cq : ℝ, 0 ≤ cq ∧ ∀ N es, max 1 N1 ≤ N → Pd N es →
      ((cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N (sz N es))) : ℕ) : ℝ) ≤
        cq * (Real.log N + 1) ^ (3 * (k + Ke + 1) + 1) := by
  have hc' : (0 : ℝ) ≤ 26 * csz + 8 * ((Cn : ℝ) + Eb + 2) + 2 ^ Ke := by positivity
  obtain ⟨cq, hcq, h⟩ := sr2lnkrtTuAsWP6_hQ' (Pd := Pd) (Ysz := fun N es => sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N (sz N es))
    (csz := 26 * csz + 8 * ((Cn : ℝ) + Eb + 2) + 2 ^ Ke) (k := k + Ke + 1) (cT := cT) (N1 := max 1 N1) hc'
    (fun N es hN hP => sr2lnkrtTuAsWP6c_Ysz_poly hc (le_trans (le_max_left _ _) hN) (hsz N es (by simpa using hN) hP))
  refine ⟨cq, hcq, fun N es hN hP => h N es ?_ hP⟩
  simpa using hN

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
# ASM bucket Z, part a: the polylog residual `hsz` of bucket G (`ModSr2LayNestedKindRamTuAsASMZa`)

Prefix `sr2lnkrtTuAsASMZ`. Agent Z, 2026-12-24.

## Framework
`PL S f` (`sr2lnkrtTuAsASMZPL`): `f N es <= csz (log N + 1)^k` for `N1 <= N`, `S.dom (es.map (srExchRate N))` (some `csz k N1`, `1 <= N1`).
Closed under `of_le`, `add`, `mulc`, `const`, and `poly` (`Y` polylog -> `(Y+1)^m` polylog). `sr2lnkrtTuAsASMZ_hsz` : from `PL` of each of the 25 fields of a record family `szf`
(`sr2lnkrtTuAsASMZFns`) the EXACT `hsz` of `sr2lnkrtTuAsASMG_zq` (with one `csz k N1`).

## Items (what is proved)
* `Lfr Lb Lib` (constants 7.. via `ASMG_len_*`), `ne = m` (`ASMG_ne`), `np` (N-free), `pe = 12 dE + 1` (`PolyE_cost`, `dE` N-free): `_Lfr _Lb _Lib _ne _np _pe`.
* `Tpv` : `_Tpv` from `WP3_Tpv_le` given the three size functions `t*G*Kc*nk`, `wm`, `|wl|` are `PL`.
* `s7 s12` : `_s7/_s12` define `s7Of/s12Of` (SUM of the TT1c premise quantities); `_B7/_B12` : `ENB7Tw <= 60000 (s7Of+1)^3`, `ENB12Td <= 70000 (s12Of+1)^3` (so `H.hB7/hB12` at `Y >= s7Of..`),
  and `s7Of/s12Of` are `PL` iff each premise quantity is (`_s7_PL/_s12_PL`).
* column stage time `sr2lnkrtEdStTxT` (`tX tK tB tL tK1` of the front record): `_TxT_le` : `<= 100000 (Y+1)^3` if `n, len, lT, nA, lA <= Y`, `2^wm <= Y`, `log2 X, log2 PA <= Y`.
  NOTE the `2^wm` (the old linear-in-`V` encoding time `sr2lnkrexeTE .. (2^wm)`): polylog ONLY because `wm` is a family constant (`FA.wl`, `FT.wl` depend on `L nc` only).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- `f` is bounded by `csz (log N + 1)^k` on the domain, for `N >= N1 >= 1`. -/
def sr2lnkrtTuAsASMZPL (S : Sr2NodeSpec) (f : ℕ → List ℕ → ℕ) : Prop :=
  ∃ (csz : ℝ) (k N1 : ℕ), 0 ≤ csz ∧ 1 ≤ N1 ∧ ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) →
    (f N es : ℝ) ≤ csz * (Real.log N + 1) ^ k

theorem sr2lnkrtTuAsASMZ_u1 {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ Real.log N + 1 := by
  have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  linarith

theorem sr2lnkrtTuAsASMZ_PL_const (S : Sr2NodeSpec) (c : ℕ) : sr2lnkrtTuAsASMZPL S (fun _ _ => c) :=
  ⟨c, 0, 1, Nat.cast_nonneg _, le_rfl, fun N es _ _ => by simp⟩

theorem sr2lnkrtTuAsASMZ_PL_of_le {S : Sr2NodeSpec} {f g : ℕ → List ℕ → ℕ} (hg : sr2lnkrtTuAsASMZPL S g)
    (h : ∀ N es, f N es ≤ g N es) : sr2lnkrtTuAsASMZPL S f := by
  obtain ⟨c, k, N1, hc, h1, hb⟩ := hg
  exact ⟨c, k, N1, hc, h1, fun N es hN hd => le_trans (by exact_mod_cast h N es) (hb N es hN hd)⟩

theorem sr2lnkrtTuAsASMZ_PL_add {S : Sr2NodeSpec} {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrtTuAsASMZPL S f)
    (hg : sr2lnkrtTuAsASMZPL S g) : sr2lnkrtTuAsASMZPL S (fun N es => f N es + g N es) := by
  obtain ⟨c1, k1, n1, hc1, h11, hb1⟩ := hf
  obtain ⟨c2, k2, n2, hc2, h12, hb2⟩ := hg
  refine ⟨c1 + c2, max k1 k2, max n1 n2, by positivity, le_trans h11 (le_max_left _ _), fun N es hN hd => ?_⟩
  have hN1 : 1 ≤ N := le_trans h11 (le_trans (le_max_left _ _) hN)
  have hu := sr2lnkrtTuAsASMZ_u1 hN1
  have e1 := hb1 N es (le_trans (le_max_left _ _) hN) hd
  have e2 := hb2 N es (le_trans (le_max_right _ _) hN) hd
  have p1 : (Real.log N + 1) ^ k1 ≤ (Real.log N + 1) ^ (max k1 k2) := pow_le_pow_right₀ hu (le_max_left _ _)
  have p2 : (Real.log N + 1) ^ k2 ≤ (Real.log N + 1) ^ (max k1 k2) := pow_le_pow_right₀ hu (le_max_right _ _)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left p1 hc1, mul_le_mul_of_nonneg_left p2 hc2]

theorem sr2lnkrtTuAsASMZ_PL_mulc {S : Sr2NodeSpec} {f : ℕ → List ℕ → ℕ} (c : ℕ) (hf : sr2lnkrtTuAsASMZPL S f) :
    sr2lnkrtTuAsASMZPL S (fun N es => c * f N es) := by
  obtain ⟨c1, k1, n1, hc1, h11, hb1⟩ := hf
  refine ⟨c * c1, k1, n1, by positivity, h11, fun N es hN hd => ?_⟩
  have := hb1 N es hN hd
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

theorem sr2lnkrtTuAsASMZ_PL_poly {S : Sr2NodeSpec} {Y : ℕ → List ℕ → ℕ} (m : ℕ) (hY : sr2lnkrtTuAsASMZPL S Y) :
    sr2lnkrtTuAsASMZPL S (fun N es => (Y N es + 1) ^ m) := by
  obtain ⟨c1, k1, n1, hc1, h11, hb1⟩ := hY
  refine ⟨(c1 + 1) ^ m, k1 * m, n1, by positivity, h11, fun N es hN hd => ?_⟩
  have hN1 : 1 ≤ N := le_trans h11 hN
  have hu := sr2lnkrtTuAsASMZ_u1 hN1
  have e1 := hb1 N es hN hd
  have hp : (1 : ℝ) ≤ (Real.log N + 1) ^ k1 := one_le_pow₀ hu
  have h2 : ((Y N es : ℕ) : ℝ) + 1 ≤ (c1 + 1) * (Real.log N + 1) ^ k1 := by nlinarith
  push_cast
  calc ((Y N es : ℝ) + 1) ^ m ≤ ((c1 + 1) * (Real.log N + 1) ^ k1) ^ m :=
        pow_le_pow_left₀ (by positivity) h2 m
    _ = (c1 + 1) ^ m * (Real.log N + 1) ^ (k1 * m) := by rw [mul_pow, ← pow_mul]

/-! ### The record family and `hsz` -/

structure Sr2lnkrtTuAsASMZFns where
  tX : ℕ → List ℕ → ℕ
  tK : ℕ → List ℕ → ℕ
  tB : ℕ → List ℕ → ℕ
  tL : ℕ → List ℕ → ℕ
  tK1 : ℕ → List ℕ → ℕ
  tR : ℕ → List ℕ → ℕ
  tN : ℕ → List ℕ → ℕ
  tJ : ℕ → List ℕ → ℕ
  tDw : ℕ → List ℕ → ℕ
  tWb : ℕ → List ℕ → ℕ
  tNb : ℕ → List ℕ → ℕ
  tMkx : ℕ → List ℕ → ℕ
  tMkt : ℕ → List ℕ → ℕ
  sg : ℕ → List ℕ → ℕ
  qe : ℕ → List ℕ → ℕ
  Kk : ℕ → List ℕ → ℕ
  Lfr : ℕ → List ℕ → ℕ
  Lb : ℕ → List ℕ → ℕ
  Lib : ℕ → List ℕ → ℕ
  Tpv : ℕ → List ℕ → ℕ
  ne : ℕ → List ℕ → ℕ
  np : ℕ → List ℕ → ℕ
  pe : ℕ → List ℕ → ℕ
  s7 : ℕ → List ℕ → ℕ
  s12 : ℕ → List ℕ → ℕ

/-- The `szf` of `sr2lnkrtTuAsASMG_zq` built from a record family. -/
def Sr2lnkrtTuAsASMZFns.szf (F : Sr2lnkrtTuAsASMZFns) (N : ℕ) (es : List ℕ) : sr2lnkrtTuAsWP6cSz :=
  ⟨F.tX N es, F.tK N es, F.tB N es, F.tL N es, F.tK1 N es, F.tR N es, F.tN N es, F.tJ N es, F.tDw N es, F.tWb N es,
    F.tNb N es, F.tMkx N es, F.tMkt N es, F.sg N es, F.qe N es, F.Kk N es, F.Lfr N es, F.Lb N es, F.Lib N es,
    F.Tpv N es, F.ne N es, F.np N es, F.pe N es, F.s7 N es, F.s12 N es⟩

/-- All 25 field functions polylog. -/
structure Sr2lnkrtTuAsASMZAll (S : Sr2NodeSpec) (F : Sr2lnkrtTuAsASMZFns) : Prop where
  tX : sr2lnkrtTuAsASMZPL S F.tX
  tK : sr2lnkrtTuAsASMZPL S F.tK
  tB : sr2lnkrtTuAsASMZPL S F.tB
  tL : sr2lnkrtTuAsASMZPL S F.tL
  tK1 : sr2lnkrtTuAsASMZPL S F.tK1
  tR : sr2lnkrtTuAsASMZPL S F.tR
  tN : sr2lnkrtTuAsASMZPL S F.tN
  tJ : sr2lnkrtTuAsASMZPL S F.tJ
  tDw : sr2lnkrtTuAsASMZPL S F.tDw
  tWb : sr2lnkrtTuAsASMZPL S F.tWb
  tNb : sr2lnkrtTuAsASMZPL S F.tNb
  tMkx : sr2lnkrtTuAsASMZPL S F.tMkx
  tMkt : sr2lnkrtTuAsASMZPL S F.tMkt
  sg : sr2lnkrtTuAsASMZPL S F.sg
  qe : sr2lnkrtTuAsASMZPL S F.qe
  Kk : sr2lnkrtTuAsASMZPL S F.Kk
  Lfr : sr2lnkrtTuAsASMZPL S F.Lfr
  Lb : sr2lnkrtTuAsASMZPL S F.Lb
  Lib : sr2lnkrtTuAsASMZPL S F.Lib
  Tpv : sr2lnkrtTuAsASMZPL S F.Tpv
  ne : sr2lnkrtTuAsASMZPL S F.ne
  np : sr2lnkrtTuAsASMZPL S F.np
  pe : sr2lnkrtTuAsASMZPL S F.pe
  s7 : sr2lnkrtTuAsASMZPL S F.s7
  s12 : sr2lnkrtTuAsASMZPL S F.s12

theorem sr2lnkrtTuAsASMZ_sum_PL {S : Sr2NodeSpec} {F : Sr2lnkrtTuAsASMZFns} (H : Sr2lnkrtTuAsASMZAll S F) :
    sr2lnkrtTuAsASMZPL S (fun N es => (F.szf N es).items.sum) := by
  have h := sr2lnkrtTuAsASMZ_PL_add H.tX (sr2lnkrtTuAsASMZ_PL_add H.tK (sr2lnkrtTuAsASMZ_PL_add H.tB
    (sr2lnkrtTuAsASMZ_PL_add H.tL (sr2lnkrtTuAsASMZ_PL_add H.tK1 (sr2lnkrtTuAsASMZ_PL_add H.tR
    (sr2lnkrtTuAsASMZ_PL_add H.tN (sr2lnkrtTuAsASMZ_PL_add H.tJ (sr2lnkrtTuAsASMZ_PL_add H.tDw
    (sr2lnkrtTuAsASMZ_PL_add H.tWb (sr2lnkrtTuAsASMZ_PL_add H.tNb (sr2lnkrtTuAsASMZ_PL_add H.tMkx
    (sr2lnkrtTuAsASMZ_PL_add H.tMkt (sr2lnkrtTuAsASMZ_PL_add H.sg (sr2lnkrtTuAsASMZ_PL_add H.qe
    (sr2lnkrtTuAsASMZ_PL_add H.Kk (sr2lnkrtTuAsASMZ_PL_add H.Lfr (sr2lnkrtTuAsASMZ_PL_add H.Lb
    (sr2lnkrtTuAsASMZ_PL_add H.Lib (sr2lnkrtTuAsASMZ_PL_add H.Tpv (sr2lnkrtTuAsASMZ_PL_add H.ne
    (sr2lnkrtTuAsASMZ_PL_add H.np (sr2lnkrtTuAsASMZ_PL_add H.pe (sr2lnkrtTuAsASMZ_PL_add H.s7 H.s12)))))))))))))))))))))))
  refine sr2lnkrtTuAsASMZ_PL_of_le h (fun N es => ?_)
  simp [Sr2lnkrtTuAsASMZFns.szf, sr2lnkrtTuAsWP6cSz.items]

/-- **THE `hsz` of `sr2lnkrtTuAsASMG_zq`** (exact statement, one `csz k N1`). -/
theorem sr2lnkrtTuAsASMZ_hsz {S : Sr2NodeSpec} {F : Sr2lnkrtTuAsASMZFns} (H : Sr2lnkrtTuAsASMZAll S F) :
    ∃ (csz : ℝ) (k N1 : ℕ), 0 ≤ csz ∧ 1 ≤ N1 ∧
      ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) → ∀ x ∈ (F.szf N es).items,
        (x : ℝ) ≤ csz * (Real.log N + 1) ^ k := by
  obtain ⟨c, k, N1, hc, h1, hb⟩ := sr2lnkrtTuAsASMZ_sum_PL H
  refine ⟨c, k, N1, hc, h1, fun N es hN hd x hx => ?_⟩
  exact le_trans (by exact_mod_cast List.le_sum_of_mem hx) (hb N es hN hd)

/-! ### Proved items -/








/-- `Tpv` (`WP3Tpv`): quadratic in a polylog size `Y >= t G Kc nk, wm, |wl|`. -/
theorem sr2lnkrtTuAsASMZ_Tpv {S : Sr2NodeSpec} (L : Sr2LaySpec) (nc : ℕ) (tf Kcf wmf Yf : ℕ → List ℕ → ℕ)
    (hY : sr2lnkrtTuAsASMZPL S Yf)
    (hn : ∀ N es, tf N es * (sr2lnkreΛ L).G * Kcf N es * (sr2lnkreFV L nc).nk ≤ Yf N es)
    (hw : ∀ N es, wmf N es ≤ Yf N es) (hl : ∀ N es, (sr2lnkreFV L nc).wl.length ≤ Yf N es) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsWP3Tpv L nc (tf N es) (Kcf N es) (wmf N es)) := by
  refine sr2lnkrtTuAsASMZ_PL_of_le (sr2lnkrtTuAsASMZ_PL_mulc 3000 (sr2lnkrtTuAsASMZ_PL_poly 2 hY)) (fun N es => ?_)
  exact sr2lnkrtTuAsWP3_Tpv_le L nc _ _ _ _ (hn N es) (hw N es) (hl N es)

/-! ### `s7 s12` (TT1c premises) -/

def sr2lnkrtTuAsASMZs7Of (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV BB : ℕ) : ℕ :=
  h.t * Λ.G * h.Kc * FV.nk + FV.wl.length + wmV + Nat.log2 Wm + Nat.log2 BB + h.nB * 2 + Tab.length + Meta.length +
    Nat.log2 Dm + Nat.log2 Rm + Nat.log2 h.nTg + Nat.log2 (FT.bs Λ h.t h.Kc ks).prod +
    h.t * Λ.G * h.Kc * FT.nk + FT.wl.length + wm

theorem sr2lnkrtTuAsASMZ_B7 (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV BB : ℕ) :
    sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB ≤
      60000 * (sr2lnkrtTuAsASMZs7Of Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB + 1) ^ 3 := by
  unfold sr2lnkrtTuAsASMZs7Of
  exact sr2lnkrtTuAsTT_B7Tw_le Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

def sr2lnkrtTuAsASMZs12Of (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV wf BB : ℕ) : ℕ :=
  h.t * Λ.G * h.Kc * FA.nk + FA.wl.length + wmV + Nat.log2 (Wm + Dm) + Nat.log2 Wm + wf + Nat.log2 BB + h.nB * 5 +
    Tab.length + Meta.length + Nat.log2 Dm + Nat.log2 Rm + Nat.log2 h.nTg + Nat.log2 (FT.bs Λ h.t h.Kc ks).prod +
    h.t * Λ.G * h.Kc * FT.nk + FT.wl.length + wm + (FTl.length + OTl.length)

theorem sr2lnkrtTuAsASMZ_B12 (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV wf BB : ℕ) :
    sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB ≤
      70000 * (sr2lnkrtTuAsASMZs12Of Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB + 1) ^ 3 := by
  have key := sr2lnkrtTuAsTT_B12Td_le Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB
    (sr2lnkrtTuAsASMZs12Of Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB)
  unfold sr2lnkrtTuAsASMZs12Of at key ⊢
  apply key <;> omega

/-! ### Column stage time -/




/-- Generalised prologue bump: `T0' <= T0 + j * X0` costs `j` more units of `cP` (BLDRC: the copy stage). -/
theorem sr2lnkrtTuAsASMZ_TM_bumpn {T0 T0' Tfra Tba Tt Tfin Tbe X0 cP cF : ℕ} (j : ℕ)
    (TM : Sr2lnkrtTuAsTP4Time T0 Tfra Tba Tt Tfin Tbe X0 cP cF) (h : T0' ≤ T0 + j * X0) :
    Sr2lnkrtTuAsTP4Time T0' Tfra Tba Tt Tfin Tbe X0 (cP + j) cF := by
  obtain ⟨hP, hF, hB, hM, hFin, hX⟩ := TM
  refine ⟨?_, hF, hB, hM, hFin, hX⟩
  have : (cP + j) * X0 = cP * X0 + j * X0 := by ring
  omega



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
# WP2a: loader locals, loaded memory, param-block cells (`ModSr2LayNestedKindRamTuAsWP2a`)

Prefix `sr2lnkrtTuAsWP2`. Agent WP2, 2026-12-24. See `ModSr2LayNestedKindRamTuAsWP2b` for the statement of the output structure.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### (1) the frame of the Tu call -/

theorem sr2lnkrtTuAsWP2_frame_args (A : List ℤ) (hA : A.length = 14) (FR PH TUP : ℤ) (esL : List ℤ) (ne : ℕ)
    (hes : esL.length = ne) (jL : ℤ) :
    (∀ i < 14, frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) i = A.getD i 0) ∧
    frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) 14 = FR ∧
    frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) 15 = PH ∧
    frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) 16 = TUP ∧
    frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) (17 + ne) = jL ∧
    (∀ x, 18 + ne ≤ x → frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) x = 0) := by
  have hlen : (A ++ [FR, PH, TUP] ++ esL ++ [jL]).length = 18 + ne := by simp [hA, hes]; omega
  have hpre : (A ++ [FR, PH, TUP]).length = 17 := by simp [hA]
  have hsh : ∀ i, frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) (17 + i) = (esL ++ [jL]).getD i 0 := by
    intro i
    simp only [frame]
    rw [show A ++ [FR, PH, TUP] ++ esL ++ [jL] = (A ++ [FR, PH, TUP]) ++ (esL ++ [jL]) by simp,
      List.getD_append_right _ _ _ _ (by omega), hpre]
    congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    simp only [frame, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
  · simp only [frame, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hA]
  · simp only [frame, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hA]
  · simp only [frame, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hA]
  · rw [hsh, List.getD_append_right _ _ _ _ (by omega)]
    simp [hes]
  · intro x hx
    simp only [frame]
    rw [List.getD_eq_default _ _ (by omega)]


/-! ### (2) the locals after the loader -/

/-- The locals written by the loader sets (above the argument frame). -/
def sr2lnkrtTuAsWP2Spec (c : ℕ) : List ℕ :=
  [c, c + 1, c + 2, c + 3, c + 19, c + 20, c + 23, c + 24, c + 125, c + 126, c + 127, c + 128, c + 129, c + 130,
    c + 131, c + 132, c + 162]

theorem sr2lnkrtTuAsWP2_loc (c ne np bnd sb : ℕ) (hc : 18 + ne ≤ c) (hsb : c + 170 ≤ sb)
    (A : List ℤ) (hA : A.length = 14) (FR PH TUP : ℤ) (esL : List ℤ) (hes : esL.length = ne) (jL r : ℤ) :
    let loc := sr2lnkrtTuAsTP16Fin c ne np bnd sb (frame (A ++ [FR, PH, TUP] ++ esL ++ [jL])) r
    loc c = jL ∧ loc (c + 1) = A.getD 3 0 ∧ loc (c + 2) = A.getD 11 0 ∧ loc (c + 3) = jL + np ∧
    loc (c + 19) = jL - bnd ∧ loc (c + 20) = jL - bnd - 1 ∧ loc (c + 23) = TUP ∧ loc (c + 24) = A.getD 0 0 ∧
    loc (c + 125) = A.getD 1 0 ∧ loc (c + 126) = A.getD 5 0 ∧ loc (c + 127) = A.getD 6 0 ∧
    loc (c + 128) = A.getD 7 0 ∧ loc (c + 129) = A.getD 8 0 ∧ loc (c + 130) = A.getD 9 0 ∧
    loc (c + 131) = A.getD 10 0 ∧ loc (c + 132) = PH ∧ loc (c + 162) = A.getD 2 0 ∧
    loc 14 = FR ∧ loc 12 = A.getD 12 0 ∧ loc (17 + ne) = jL ∧
    (∀ x, c ≤ x → x < sb → x ∉ sr2lnkrtTuAsWP2Spec c → loc x = 0) := by
  intro loc
  obtain ⟨fA, f14, f15, f16, fJ, fz⟩ := sr2lnkrtTuAsWP2_frame_args A hA FR PH TUP esL ne hes jL
  set a := frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]) with ha
  have hL : ∀ x, ¬ (sb ≤ x ∧ x < sb + np) → x ≠ 0 → loc x = sr2lnkrtTuAsTP16Tgt c ne np bnd a x := by
    intro x h1 h2
    simp only [loc, sr2lnkrtTuAsTP16Fin]
    rw [if_neg h1, Function.update_of_ne h2]
  have T0 : a 0 = A.getD 0 0 := fA 0 (by omega)
  have T1 : a 1 = A.getD 1 0 := fA 1 (by omega)
  have T2 : a 2 = A.getD 2 0 := fA 2 (by omega)
  have T3 : a 3 = A.getD 3 0 := fA 3 (by omega)
  have T5 : a 5 = A.getD 5 0 := fA 5 (by omega)
  have T6 : a 6 = A.getD 6 0 := fA 6 (by omega)
  have T7 : a 7 = A.getD 7 0 := fA 7 (by omega)
  have T8 : a 8 = A.getD 8 0 := fA 8 (by omega)
  have T9 : a 9 = A.getD 9 0 := fA 9 (by omega)
  have T10 : a 10 = A.getD 10 0 := fA 10 (by omega)
  have T11 : a 11 = A.getD 11 0 := fA 11 (by omega)
  have T12 : a 12 = A.getD 12 0 := fA 12 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [hL _ (by omega) (by omega)]; unfold sr2lnkrtTuAsTP16Tgt
                 repeat rw [if_neg (by omega)]
                 try rw [if_pos rfl]
                 simp only [fJ, f14, f15, f16, T0, T1, T2, T3, T5, T6, T7, T8, T9, T10, T11, T12]
                 )
  intro x hx1 hx2 hx
  simp only [sr2lnkrtTuAsWP2Spec, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [hL x (by omega) (by omega)]
  unfold sr2lnkrtTuAsTP16Tgt
  repeat rw [if_neg (by omega)]
  exact fz x (by omega)


/-! ### (3) the loaded memory -/

theorem sr2lnkrtTuAsWP2_mem_in {jn np : ℕ} {μ0 μ' : ℕ → ℤ} {a : ℕ} (h : jn ≤ a ∧ a < jn + np) :
    sr2lnkrtTuAsTP16Mem jn np μ0 μ' a = μ0 a := by
  unfold sr2lnkrtTuAsTP16Mem; rw [if_pos h]

theorem sr2lnkrtTuAsWP2_mem_out {jn np : ℕ} {μ0 μ' : ℕ → ℤ} {a : ℕ} (h : ¬ (jn ≤ a ∧ a < jn + np)) :
    sr2lnkrtTuAsTP16Mem jn np μ0 μ' a = μ' a := by
  unfold sr2lnkrtTuAsTP16Mem; rw [if_neg h]

/-! ### (4) the param-block cells -/

section Par

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

/-- The generic cells of the param block `Seg μ0 P (sr2lnkraPar ..)`. -/
theorem sr2lnkrtTuAsWP2_par {μ0 : ℕ → ℤ} {P : ℕ} (hseg : Seg μ0 P (sr2lnkraPar L nc η nX ssX N es)) :
    μ0 (P + (sr2lnkrmM L.nb + 2)) = ((sr2lnksT L nc η N es : ℕ) : ℤ) ∧
    μ0 (P + (sr2lnkrmM L.nb + 3)) = (((sr2lnkreΓ hk hL nc om η N es).Kc : ℕ) : ℤ) ∧
    μ0 (P + (sr2lnkrmM L.nb + 9)) = (((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    μ0 (P + (sr2lnkrmM L.nb + 11)) = (((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    μ0 (P + (sr2lnkrmM L.nb + 14)) = (((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    μ0 (P + 3) = (((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    ∀ g < L.nb, μ0 (P + (sr2lnkrmM L.nb + 32 + g)) = (((sr2lnkreΓ hk hL nc om η N es).ks g : ℕ) : ℤ) := by
  have V := sr2lnkrfPB_vals hk hL nc om hη hX hdom
  have hl : ∀ i, i < sr2lnkrmM L.nb + 32 + L.nb → i < (sr2lnkrfPar L nc η nX ssX N es).length := fun i hi => by
    rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM] at hi ⊢; omega
  have hm : 0 < sr2lnkrmM L.nb := by unfold sr2lnkrmM; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.t]
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.kc]
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.ntag]
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.nfam]
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.nblk]
  · rw [sr2lnkrf_seg_get hseg (hl _ (by omega)), V.pa]
  · intro g hg
    rw [sr2lnkrf_seg_get hseg (hl _ (by omega))]
    have := V.ks ⟨g, hg⟩
    simp only at this
    rw [this]
    show _ = ((sr2lnklmKs (sr2lnksKs L nc η N es) g : ℕ) : ℤ)
    simp [sr2lnklmKs, hg]

end Par


/-! ### (5) the Ed post: the cells `EDG` and `CLS` lie inside `[EDG, END)` and hold the counts -/

theorem sr2lnkrtTuAsWP2_edges {numR numI numJ w nP : ℕ} {μ' : ℕ → ℤ} {EDG CLS nb END : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ' EDG CLS nb END inst π F etup cls) (hEC : EDG ≤ CLS) :
    EDG < END ∧ CLS < END ∧ μ' EDG = (((sr2lcEdges inst π F).card : ℕ) : ℤ) ∧ μ' CLS = ((cls.length : ℕ) : ℤ) := by
  obtain ⟨lst, hnd, hfin, hE, -, hC, -⟩ := h μ' (fun a _ _ => rfl)
  have hcd : lst.length = (sr2lcEdges inst π F).card := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  refine ⟨?_, ?_, by rw [hE, hcd], hC⟩
  · by_contra hn
    push Not at hn
    obtain ⟨lst2, hnd2, hfin2, hE2, -⟩ := h (Function.update μ' EDG (μ' EDG + 1))
      (fun a h1 h2 => by rw [Function.update_of_ne (by omega)])
    have hcard : lst.length = lst2.length := by
      rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd2, hfin, hfin2]
    rw [Function.update_self, hE, ← hcard] at hE2
    omega
  · by_contra hn
    push Not at hn
    obtain ⟨lst2, hnd2, hfin2, hE2, hq2, hC2, -⟩ := h (Function.update μ' CLS (μ' CLS + 1))
      (fun a h1 h2 => by rw [Function.update_of_ne (by omega)])
    rw [Function.update_self, hC] at hC2
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP2b: the loaded-header structure `Sr2lnkrtTuAsWP2Hdr` and the loader run (`ModSr2LayNestedKindRamTuAsWP2b`)

Prefix `sr2lnkrtTuAsWP2`. Agent WP2, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The csr/`q` ties of the loaded input locals (`hin0`) and of the two table counts (`hMt`). -/
def sr2lnkrtTuAsWP2Qc {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (PH : ℕ) (q : Sr2lnkrtTuAsTDQTIn) : Prop :=
  q.numR = numR ∧ q.numJ = numJ ∧ q.TS = csr.T_TAB ∧ q.EO = csr.E_OFF ∧ q.EI = csr.E_I ∧ q.ED = csr.E_D ∧
    q.LO = csr.L_OFF ∧ q.LV = csr.L_VAL ∧ q.PH = PH ∧ q.nIc = numI ∧ q.psEIc = csr.eOff numR ∧
    q.lvN = csr.lOff (numR * numJ)




/-- **The loaded-header facts** (see the docstring). -/
structure Sr2lnkrtTuAsWP2Hdr {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (lim : Limits) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (μ0 : ℕ → ℤ) (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (nX : ℕ) (c M P Scr t Kc nTg nF nB PA PV EDG nE CLS nT TUP FR POOL PH PB jFR jPOOL jPB bT bE : ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (loc μ1 : ℕ → ℤ) : Prop where
  hM : M = sr2lnkrmM L.nb
  hPP : P = PB
  hPBt : PB = TUP + bT
  hEDGe : EDG + bE = PB
  hbE : bE + 1 ≤ bT
  hScr : Scr = PB + sr2lnkrmNp L.nb nX
  ht : t = sr2lnksT L nc η N es
  hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc
  hnTg : nTg = (sr2lnkreZ hk hL nc om η N es).nTag t
  hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t
  hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t
  hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t
  hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV t
  hnE : nE = (sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
    ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)).card
  hnT : nT = (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
    fun c => (c.pop, c.sig)).length
  h2 : μ1 (P + (M + 2)) = t
  h3 : μ1 (P + (M + 3)) = Kc
  h9 : μ1 (P + (M + 9)) = nTg
  h11 : μ1 (P + (M + 11)) = nF
  h14 : μ1 (P + (M + 14)) = nB
  hpa : μ1 (P + 3) = PA
  hks : ∀ g < L.nb, μ1 (P + (M + 32 + g)) = (((sr2lnkreΓ hk hL nc om η N es).ks g : ℕ) : ℤ)
  hksle : ∀ g < L.nb, (sr2lnkreΓ hk hL nc om η N es).ks g ≤ Kc
  hKc0 : 0 < Kc
  hE : μ1 EDG = nE
  hC : μ1 (EDG - 1) = CLS
  hT : μ1 CLS = nT
  h1 : 1 ≤ EDG
  hCLSge : EDG ≤ CLS
  hCLSlt : CLS < P
  hEDGlt : EDG < P
  hmem : ∀ a < EDG, a ≠ EDG - 1 → μ1 a = μ0 a
  hmemP : ∀ a, P ≤ a → a < Scr → μ1 a = μ0 a
  hMt1 : μ1 (q.EO + q.numR) = q.psEIc ∧ μ1 (q.LO + q.numRJ) = q.lvN
  hEO : q.EO + q.numR < TUP ∧ q.LO + q.numRJ < TUP
  hnF1 : 1 ≤ nF
  hnP1 : 1 ≤ nP
  hPA1 : 1 ≤ PA
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  hlE : loc (c + 19) = EDG
  hlU : loc (c + 23) = TUP
  hlN : loc (c + 24) = N
  hFRv : loc jFR = FR
  hPOv : loc jPOOL = POOL
  hPBv : loc jPB = PB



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
Bridge the guarded tuple program to the existing loader, resource and time proofs.
Use the original loader bound for the actual run and for WP6cHyp. Reserve five
more steps inside ASMFRes2.Tld. The conditional itself spends those steps.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows
open Light




/-- The empty branch needs only the loader cost and the three loader size bounds.
No positivity premise on the number of edges or tuples occurs here. -/
theorem sr2lnkrtTuAsASMGuard_empty_time {C Ce : ℝ} {E : ℚ}
    {Ted Ke N ne np cE dE : ℕ} {sz : sr2lnkrtTuAsWP6cSz}
    (c sb Cn Eb cF : ℕ) (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hN : 1 ≤ N) (hE : 0 ≤ E)
    (hTed : (Ted : ℝ) ≤ sr2lcPow Ce Ke N E)
    (hne : ne ≤ sz.ne) (hnp : np ≤ sz.np) (hpe : (sr2lkrwPolyE cE dE).cost ≤ sz.pe) :
    sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted + 12 ≤
      (sr2lnkrtTuAsTP5Zc C N E + 1) * ((⌈Ce⌉₊ + 21 + cF + 102648) *
        (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz))) := by
  let Y := sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz
  have g : ∀ {x : ℕ}, x ∈ sz.items → x ≤ Y := fun hx => sr2lnkrtTuAsWP6c_Ysz_ge hx
  have hQ0 := sr2lnkrtTuAsWP6_Q0_ge Y
  have hA := sr2lnkrtTuAsWP6_Ted_abs hC hCe hN hE hTed (K := Ke) (Q0 := sr2lnkrtTuAsWP6Q0 Y)
    (sr2lnkrtTuAsWP6c_yk_le.trans hQ0.2.1)
  have hP := sr2lnkrtTuAsWP6_hP (c := c) (ne := ne) (np := np) (cE := cE) (dE := dE)
    (sb := sb) (Tpro := 0) (Y := Y) (sr2lnkrtTuAsWP6_hY1 N) hA
    (hne.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (hnp.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (hpe.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (Nat.zero_le _)
  refine le_trans ?_ (sr2lnkrtTuAsWP6_habs (⌈Ce⌉₊ + 21) cF _ _ _)
  exact le_trans (le_trans (by omega) hP) (Nat.mul_le_mul_right _ (by omega))


/-- Directly matches the postcondition of Sr2lnkraTuC. -/
def sr2lnkrtTuAsASMGuardPost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (μ0 : ℕ → ℤ) (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (ξ : ℕ → ZMod (2 ^ w)) (TUP bT : ℕ) (res : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ TUP + bT ∧
    Sr2TupMemLoc μ' TUP TEND
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
    ∀ a < TUP, μ' a = μ0 a


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
# WP5b: `Sr2lnkrtTuAsWP5bHyp` = `Sr2lnkrtTuAsNU9Hyp` with `hnIeq : h.nI = numI` replaced by `hnIZb : h.nI ≤ Zb`; `hZ0` strengthened to `16 * pow ≤ Zb` and `hnEd : 9 * pl.nE ≤ SZnEd` weakened to `pl.nE ≤ SZnEd` (NU9's `hnEd` was FALSE: `SZnEd = card edges = nE`, `9 nE ≤ nE`)
(`ModSr2LayNestedKindRamTuAsWP5ba`). Agent WP5b. Only these two uses of `hnIeq` existed (NU9b: `pl.nI ≤ Zb`, `pl.nLm ≤ Zb`).
-/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- **The minimal package hypotheses of `sr2lnkrtTuAsNU9_num`** (checklist in the file docstring). -/
structure Sr2lnkrtTuAsWP5bHyp : Type where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  ps0Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psEI.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))
  ps1Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psPH.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))
  ps2Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLO.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))
  ps3Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLV.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))
  ps4Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psST.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))
  ps5Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psOX.p (.mul (.v 2) (.c 1))
  ps6Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psID.p (.mul (.v 2) (.c 1))
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  ps0v : h.ex 43 = pl.psEI.c
  ps1v : h.ex 44 = pl.psPH.c
  ps2v : h.ex 45 = pl.psLO.c
  ps3v : h.ex 46 = pl.psLV.c
  ps4v : h.ex 25 = pl.psST.c
  nlv : h.ex 4 = pl.nI
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  eiv : h.ex 16 = pl.ei.Src
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  edv : h.ex 17 = pl.ed.Src
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧ h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  hStd : Std lim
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
  hZ0 : 16 * sr2lcPow SZC4 0 SZN SZE ≤ (Zb : ℝ)
  hnEd : pl.nE ≤ SZnEd
  hnIZb : h.nI ≤ Zb
  hZ1 : sr2lcPow SZC4 1 SZN SZE ≤ (Zb : ℝ)
  hZ0c : sr2lcPow SZC3 0 SZN SZE ≤ (Zb : ℝ)
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos
  hnIz : h.nI ≤ z.nI
  hZb : cfg.Zb = Zb
  ei_hloc : csr.E_I + csr.eOff numR ≤ B0
  ed_hloc : csr.E_D + csr.eOff numR ≤ B0
  hw : 2 ^ w ≤ Zb
  ph_hloc : cfg.phSrc + F.nCls ≤ B0
  hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)
  lo_hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0
  lv_hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0
  hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)
  hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb
  ox_hloc : csr.E_OFF + (numR + 1) ≤ B0
  st_hloc : csr.T_TAB + numI * numJ ≤ B0
  nl_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.nlP (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4)))
  tt_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.tt.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pl.tt.pIn pl.tt.pOut pl.sig.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9)))
  hnT1 : 1 ≤ h.nT
  hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb
  hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ
  hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb
  hoff : ∀ τ ≤ h.nT, off τ ≤ Zb
  hpIn : pl.tt.pIn ≤ Zb
  hpOut : pl.tt.pOut ≤ Zb
  hJB : pl.tt.JB ≤ lim.space
  hSG : pl.tt.SG ≤ lim.space
  sb_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.sbP sr2lnkrtTuXpE
  ib_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.ibP sr2lnkrtTuXpE
  hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1
  sig_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.sig.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.sig.nG)))
  hnG : 1 ≤ pl.sig.nG
  htG : 1 ≤ t * sr2lnklG ent
  hWpos : 1 ≤ Γ.nktW
  hKc : 1 ≤ Γ.Kc
  hxW : ∀ τ, pl.xv τ ≤ Zb
  hκW : ∀ τ, pl.κv τ ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hdW : ∀ τ, pl.dw τ ≤ lim.space
  h1W : ∀ τ, pl.k1 τ ≤ Zb
  sig_FT : Sr2lnkrexrF
  sig_TabT : List ℕ
  sig_MetaT : List ℕ
  sig_WM0T : List ℕ
  sig_WM1T : List ℕ
  sig_JT : ℕ
  sig_WmT : ℕ
  sig_RmT : ℕ
  sig_MT : ℕ
  sig_WnT : ℕ
  sig_mkT : ℕ
  sig_XT : ℕ
  sig_wmT : ℕ
  sig_wm0T : ℕ
  sig_wm1T : ℕ
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_JT sig_WmT sig_RmT sig_MT sig_WnT sig_mkT sig_XT sig_wmT sig_wm0T sig_wm1T
  hmkT : sig_mkT = pl.sig.N
  heT : pl.sig.eT = sr2lnkrtTuNxTB sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_FT Λ sig_WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)
  htT : pl.sig.tT = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0T.length sig_wm0T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT)) (sr2lnkrtTuNxT1T sig_WM1T.length sig_wm1T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT) (15 + 80 + sr2lnkrexeTDL sig_XT (sig_FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FT.nk) sig_FT.wl.length sig_wmT)) sig_WmT sig_WnT sig_mkT
  hvT : ∀ τ < h.nT, ∀ p < sig_mkT, pl.sig.vT τ p = sr2lnkrtTuNxMkV ks sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabT sig_MetaT sig_WM0T sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 sig_TabT sig_MetaT sig_WM1T sig_FT Λ h.t h.Kc ks sig_WnT (pl.xv τ) p)
  sig_FP : Sr2lnkrexrF
  sig_TabP : List ℕ
  sig_MetaP : List ℕ
  sig_WM0P : List ℕ
  sig_WM1P : List ℕ
  sig_JP : ℕ
  sig_WmP : ℕ
  sig_RmP : ℕ
  sig_MP : ℕ
  sig_WnP : ℕ
  sig_mkP : ℕ
  sig_XP : ℕ
  sig_wmP : ℕ
  sig_wm0P : ℕ
  sig_wm1P : ℕ
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_JP sig_WmP sig_RmP sig_MP sig_WnP sig_mkP sig_XP sig_wmP sig_wm0P sig_wm1P
  hmkP : sig_mkP = pl.sig.N
  heP : pl.sig.eP = sr2lnkrtTuNxTB sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_FP Λ sig_WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)
  htP : pl.sig.tP = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0P.length sig_wm0P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP)) (sr2lnkrtTuNxT1T sig_WM1P.length sig_wm1P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP) (15 + 80 + sr2lnkrexeTDL sig_XP (sig_FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FP.nk) sig_FP.wl.length sig_wmP)) sig_WmP sig_WnP sig_mkP
  hvP : ∀ τ < h.nT, ∀ p < sig_mkP, pl.sig.vP τ p = sr2lnkrtTuNxMkV ks sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabP sig_MetaP sig_WM0P sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 sig_TabP sig_MetaP sig_WM1P sig_FP Λ h.t h.Kc ks sig_WnP (pl.lv τ) p)
  sig_FE : Sr2lnkrexrF
  sig_TabE : List ℕ
  sig_MetaE : List ℕ
  sig_WM0E : List ℕ
  sig_WM1E : List ℕ
  sig_HYE : List ℕ
  sig_JE : ℕ
  sig_WmE : ℕ
  sig_RmE : ℕ
  sig_ME : ℕ
  sig_WnE : ℕ
  sig_mkE : ℕ
  sig_XE : ℕ
  sig_wmE : ℕ
  sig_wm0E : ℕ
  sig_wm1E : ℕ
  sig_wyE : ℕ
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_JE sig_WmE sig_RmE sig_ME sig_WnE sig_mkE sig_XE sig_wmE sig_wm0E sig_wm1E sig_wyE
  hmkE : sig_mkE = pl.sig.N
  heE : pl.sig.eE = sr2lnkrtTuNxEB sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_FE Λ sig_WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)
  htE : pl.sig.tE = sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T sig_WM0E.length sig_wm0E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE)) (sr2lnkrtTuNxT1T sig_WM1E.length sig_wm1E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE) (15 + 80 + sr2lnkrexeTDL sig_XE (sig_FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FE.nk) sig_FE.wl.length sig_wmE + 15 * sig_HYE.length + 30 * sig_wyE + 600)) sig_WmE sig_WnE sig_mkE
  hvE : ∀ τ < h.nT, ∀ p < sig_mkE, pl.sig.vE τ p = sr2lnkrtTuNxMkV ks sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 sig_TabE sig_MetaE sig_WM0E sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 sig_TabE sig_MetaE sig_WM1E sig_HYE sig_FE Λ h.t h.Kc ks sig_WnE (pl.κv τ) p)
  hES : E ≤ lim.space
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  itm_Pr : sr2lnkrtTuAsG2Pr P D pl.itm.hv.length pl.itm.p (sr2lnkrtTuIpE pl.itm.hv.length (sr2lnkrtTuTlItE2 pl.itm.hv.length 4 5) (sr2lnkrtTuTlItE3 pl.itm.hv.length 4 5 6 7))
  hnI : 0 < pl.nI
  znU : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  zRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI
  htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV
  htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR
  hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb
  hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)
  hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls
  hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb
  hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb
  hun : ∀ τ, pl.lab.un τ = true
  hoff0 : off 0 = 0
  hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ
  hW : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  hBW : ((lim.space + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word
  hsp : PB + D ≤ lim.space
  hd : d + 3 < lim.depth
  hEPB : E ≤ PB
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  ec_FT : Sr2lnkrexrF
  ec_FA : Sr2lnkrexrF
  ec_wm : ℕ
  ec_X : ℕ
  w8 : ℕ → ℕ → ℕ
  hbody : cfg.bEc = sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA ec_FT ec_FA Λ
  htb : cfg.tbEc = sr2lnkrtTuAsNU8ClT h.t Λ h.Kc ec_FT ec_FA ec_wm ec_X ks
  hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ec.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.ec.body))
  hDW : h.DWE + pl.nE * h.nW ≤ lim.space
  S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8
  hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val
  hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F
  hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
  hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT
  hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb
  hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb
  hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb
  hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb
  h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb
  hth : h.t = t
  hT : ec_FT.nk = 2
  hA : ec_FA.nk = 5
  hbA : ec_FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hbT : ec_FT.bs Λ h.t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT
  hMl : ∀ q < pl.nE, sr2lnkrtEdTtL ec_FT ec_FA Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb
  hlX : ∀ q < pl.nE, pl.lv (pl.ec.te q) ≤ ec_X
  hwA : ∀ y ∈ ec_FA.wl, y ≤ ec_wm
  hwT : ∀ y ∈ ec_FT.wl, y ≤ ec_wm
  ec_hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t ec_FA.wl.length ec_FT.wl.length ec_wm (ec_FA.bs Λ h.t h.Kc ks).prod (ec_FT.bs Λ h.t h.Kc ks).prod ec_X : ℕ) : ℤ) ≤ lim.word
  hPA : h.PA = Γ.PA t
  hcls : ∀ x : Sr2lcEdge numR numJ nPv, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val
  eg_FT : Sr2lnkrexrF
  eg_FA : Sr2lnkrexrF
  eg_wm : ℕ
  eg_X : ℕ
  eg_HY : List ℕ
  eg_hbody : cfg.bEg = sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE eg_FT eg_FA eg_HY Λ
  eg_htb : cfg.tbEg = sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) eg_FA.wl.length eg_FT.wl.length eg_wm eg_X (eg_FA.bs Λ h.t h.Kc ks).prod eg_HY.length + 400
  eg_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.eg.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.eg.body))
  hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hFT : eg_FT.bs Λ t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)
  hFA : eg_FA.bs Λ t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hHY : ∀ i, eg_HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 = if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent)
  eg_hT : eg_FT.nk = 2
  eg_hA : eg_FA.nk = 5
  haX : ∀ q < pl.nE, w8 q 4 ≤ eg_X
  eg_hwA : ∀ y ∈ eg_FA.wl, y ≤ eg_wm
  eg_hwT : ∀ y ∈ eg_FT.wl, y ≤ eg_wm
  hwY : ∀ y ∈ eg_HY, y ≤ eg_wm
  hW16 : ((16 * ((eg_FA.bs Λ h.t h.Kc ks).prod + 2 ^ eg_wm + 2) : ℕ) : ℤ) ≤ lim.word
  eg_hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t eg_FA.wl.length eg_FT.wl.length eg_wm (eg_FA.bs Λ h.t h.Kc ks).prod (eg_FT.bs Λ h.t h.Kc ks).prod eg_X + eg_HY.length) : ℕ) : ℤ) ≤ lim.word
  er_X : ℕ
  er_N8 : ℕ
  er_PV8 : ℕ
  er_Cb8 : ℕ
  er_Y8 : ℕ
  er_sPV8 : ℕ
  er_sN8 : ℕ
  er_tS8 : ℕ
  er_tF8 : ℕ
  er_eS8 : ℕ → ℕ → Sr2lnkrexE
  er_eF8 : ℕ → ℕ → Sr2lnkrexE
  er_rs8 : ℕ → ℕ → Bool
  er_fb8 : ℕ → ℕ → Bool
  er_hbody : cfg.bEr = sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE er_sPV8 er_sN8 er_eS8 er_eF8
  er_htb : cfg.tbEr = sr2lnkrtTuNxErT er_N8 er_tS8 er_tF8 er_Cb8 er_X er_Y8 + 405
  er_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.er.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.er.body))
  hsN : er_sN8 < sr2lnkrtTuLayK
  hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sN8 = er_N8
  hsP : er_sPV8 < sr2lnkrtTuLayK
  er_hvP : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sPV8 = er_PV8
  hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eS8 env er_N8 (fun p => if er_rs8 q p then 1 else 0) er_tS8
  hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eF8 env er_N8 (fun p => if er_fb8 q p then 1 else 0) er_tF8
  hCb : ∀ q < pl.nE, ((Finset.range er_N8).filter fun p => er_rs8 q p).card ≤ er_Cb8
  hX : ∀ q < pl.nE, w8 q 1 ≤ er_X
  hP1 : 1 ≤ er_PV8
  hY : er_PV8 ≤ er_Y8
  er_hW : (sr2lnkrtTuNxErB er_N8 er_Cb8 er_X er_Y8 : ℤ) ≤ lim.word
  hNW : (er_N8 : ℤ) ≤ lim.word
  hPV : er_PV8 = Γ.PV t
  hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < er_N8 ∧ er_rs8 q p = true
  hfm : ∀ q < pl.nE, ∀ p < er_N8, er_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  en_X : ℕ
  en_N8 : ℕ
  en_nP8 : ℕ
  en_nJ8 : ℕ
  en_PA8 : ℕ
  en_nPv8 : ℕ
  en_Cb8 : ℕ
  en_Y8 : ℕ
  en_sPOOL8 : ℕ
  en_sPA8 : ℕ
  en_snPv8 : ℕ
  en_sN8 : ℕ
  en_snP8 : ℕ
  en_snJ8 : ℕ
  en_tS8 : ℕ
  en_tF8 : ℕ
  en_eS8 : ℕ → ℕ → Sr2lnkrexE
  en_eF8 : ℕ → ℕ → Sr2lnkrexE
  en_rs8 : ℕ → ℕ → Bool
  en_fb8 : ℕ → ℕ → Bool
  en_a18 : ℕ → ℕ
  en_hbody : cfg.bEn = sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE en_sPOOL8 en_sPA8 en_snPv8 en_sN8 en_snP8 en_snJ8 en_eS8 en_eF8
  en_htb : cfg.tbEn = sr2lnkrtTuNxEnT en_N8 en_tS8 en_tF8 en_X en_Y8 + 815
  en_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.en.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.en.body))
  hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  hsN' : en_sN8 < sr2lnkrtTuLayK
  hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sN8 = en_N8
  hsP' : en_snP8 < sr2lnkrtTuLayK
  hvP' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snP8 = en_nP8
  hsJ' : en_snJ8 < sr2lnkrtTuLayK
  hvJ' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snJ8 = en_nJ8
  hsO : en_sPOOL8 < sr2lnkrtTuLayK
  hvO : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPOOL8 = h.POOL
  hsA : en_sPA8 < sr2lnkrtTuLayK
  hvA : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPA8 = en_PA8
  en_hsN : en_snPv8 < sr2lnkrtTuLayK
  en_hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snPv8 = en_nPv8
  hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧ μ0 (h.POOL + w8 q 2) = (en_a18 q : ℤ)
  ha1b : ∀ q < pl.nE, en_a18 q ≤ Zb
  en_hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eS8 env en_N8 (fun p => if en_rs8 q p then 1 else 0) en_tS8
  en_hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eF8 env en_N8 (fun p => if en_fb8 q p then 1 else 0) en_tF8
  en_hCb : ∀ q < pl.nE, ((Finset.range en_N8).filter fun p => en_rs8 q p).card ≤ en_Cb8
  hj : ∀ q < pl.nE, w8 q 2 ≤ en_X
  hJ : en_nJ8 ≤ en_X
  ha : ∀ q < pl.nE, en_a18 q ≤ en_X
  hPv : en_nPv8 ≤ en_X
  hnP1 : 1 ≤ en_nP8
  hnP : en_nP8 ≤ en_Y8
  hPA1 : 1 ≤ en_PA8
  en_hPA : en_PA8 ≤ en_Y8
  en_hW : (sr2lnkrtTuNxEnB en_N8 en_Cb8 en_X en_Y8 : ℤ) ≤ lim.word
  en_hNW : (en_N8 : ℤ) ≤ lim.word
  hnPW : (en_nP8 : ℤ) ≤ lim.word
  hnJW : (en_nJ8 : ℤ) ≤ lim.word
  hnP8 : en_nP8 = nP
  hnJ8 : en_nJ8 = numJ
  hPA8 : en_PA8 = Γ.PA t
  hnPv8 : en_nPv8 = nPv
  ha1 : ∀ q < pl.nE, en_a18 q = (π (xq q).2.1).val
  en_hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < en_N8 ∧ en_rs8 q p = true
  en_hfm : ∀ q < pl.nE, ∀ p < en_N8, en_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  sr_w : ℕ → ℕ → ℕ
  sr_hPr : Sr2lnkrtTuTLPrF P D pl.srP sr2lnkrtTuSrE
  hHr : B0 ≤ pl.hdSr.A ∧ pl.hdSr.A ≤ E
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  sr_hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb
  hnCR : h.nT ≤ pl.nCR
  hnCJ : h.nT ≤ pl.nCJ
  hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT
  sr_S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE sr_w
  sr_hw : ∀ q < pl.nE, ∀ f < 5, sr_w q (f + 1) = ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0
  hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧ (h.POOL + j < B0 ∨ E ≤ h.POOL + j)
  sr_ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val
  hbK : ∀ q < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq q) ≤ pl.Bd ∧ 1 ≤ numJ
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd
  hdSr_Pr : Sr2lnkrtTuTLPrF P D pl.hdSr.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW)
  e47 : h.ex 47 = pl.eg.A
  e48 : h.ex 48 = pl.er.A
  e49 : h.ex 49 = pl.en.A
  e50 : h.ex 50 = pl.ec.A
  e6 : h.ex 6 = pl.CRa
  e7 : h.ex 7 = pl.CJa
  e9 : h.ex 9 = pl.sbA
  enR : h.nR = numR
  e15 : h.ex 15 = numJ
  e29 : h.ex 29 = pl.nP
  hdEt_Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)
  hdGs_Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)
  e1 : h.ex 51 = pl.srA
  e2 : h.ex 52 = pl.R0
  e3 : h.ex 4 = pl.nLm
  e4 : h.ex 21 = pl.cZ
  e5 : h.ex 22 = pl.DUMJ
  hdGsv_e2 : h.ex 53 = pl.gsA
  hdGsv_e4 : h.ex 1 = pl.nE
  hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE
  hK : ∀ c < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq c) ≤ pl.Bd
  hg : ∀ c < pl.nE, pl.lab.eg (pl.xq c) ≤ pl.Bd
  hrow_hnP : pl.nP ≤ Zb
  hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb
  hc : ∀ c < pl.nE, (pl.F.cls ((pl.xq c).1, pl.π (pl.xq c).2.1)).val ≤ pl.Bd
  rz_Pr : Sr2lnkrtTuTLPrF P D pl.rz.p (.c 0)
  gsSt_Pr : Sr2lnkrtTuTLPrF P D pl.gsP sr2lnkrtTuGsStE
  et_Pr : Sr2lnkrtTuTLPrF P D pl.etP sr2lnkrtTuEtE
  hpS_nl : ℕ
  hb : ∀ k < 1, P[pS + k]? = (sr2lnkrtTuAsHBlk hpS_nl .sort pS)[k]?
  gsSc_nl : ℕ
  hlib : Sr2lnkrtTuAsHLib P gsSc_nl
  gsSc_hb : ∀ k < 3, P[pG + k]? = (sr2lnkrtTuAsHBlk gsSc_nl (.sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE) pG)[k]?
  h1 : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D
  h2 : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D

end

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


/-! # WP5b: `sr2lnkrtTuAsWP5b_num` for `Sr2lnkrtTuAsWP5bHyp` (copy of NU9b, `hnIeq` -> `hnIZb`). -/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

set_option maxHeartbeats 16000000 in
/-- **`Sr2lnkrtTuNum` at the concrete placement, from the minimal hypotheses.** -/
theorem sr2lnkrtTuAsWP5b_num
    (H : Sr2lnkrtTuAsWP5bHyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl) :
    Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG := by
  have hpl := H.hpl
  have hBd0 : pl.Bd = Zb + h.nT * (numR * numJ) := by
    subst hpl; rw [← H.hZb]; rfl
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0)
  rw [← hpl] at tabs
  have hlay : Sr2lnkrtTuTLLay h B0 E pl := by
    rw [hpl]; exact sr2lnkrtTuAsNU5_lay Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) H.hS H.hE
  have hd0d : ∀ t' ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t'.1 + t'.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t'.1 := by
    rw [hpl]; exact sr2lnkrtTuAsNU5_d0d Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB done0
      (by have := H.hE; omega)
  have hd0b : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1 ∧ t'.1 + t'.2.1 ≤ E :=
    sr2lnkrtTuAsNU5_d0b Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB done0 H.hE H.hlow
  have hcr0 : ∀ τ < h.nT, pl.cr τ = pl.lab.cR τ := by
    intro τ hτ; have := tabs.2.2.2.2.2.1 τ hτ; rw [this, tabs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hcj0 : ∀ τ < h.nT, pl.cj τ = pl.lab.cJ τ := by
    intro τ hτ; have := tabs.2.2.2.2.2.2.1 τ hτ; rw [this, tabs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have At0 : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls :=
    sr2lnkrtTuAsNU2_at_of H.SZ.tightD (by have := H.hZ0; have := H.SZ.tightD.one; linarith)
  have one0 : 1 ≤ Zb := At0.one
  have hnT0 : h.nT ≤ Zb := by have := At0.nT; have := H.hz; omega
  have h80 : 8 * h.nT ≤ Zb := by have := At0.nT; have := H.hz; omega
  have hZl0 : csr.lOff (numR * numJ) ≤ Zb := by have := At0.nLv; omega
  have hZe0 : csr.eOff numR ≤ Zb := by have := At0.nEr; omega
  have hnIN : numI ≤ Zb := by
    have := At0.stIJ
    have h1 : numI ≤ (numJ + 1) * numI := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hnIZ0 : pl.nI ≤ Zb := by
    have e : pl.nI = h.nI := by subst hpl; rfl
    have := H.hnIZb; omega
  have ps0c0 : pl.psEI.c ≤ Zb := by
    have e : pl.psEI.c = csr.eOff numR := by subst hpl; rfl
    have := At0.nEr; omega
  have ps1c0 : pl.psPH.c ≤ Zb := by
    have e : pl.psPH.c = F.nCls + 1 := by subst hpl; rfl
    have := At0.nCls; omega
  have ps2c0 : pl.psLO.c ≤ Zb := by
    have e : pl.psLO.c = numR * numJ + 3 := by subst hpl; rfl
    have := At0.numRJ; rw [e]; generalize numR * numJ = k at this ⊢; omega
  have ps3c0 : pl.psLV.c ≤ Zb := by
    have e : pl.psLV.c = csr.lOff (numR * numJ) := by subst hpl; rfl
    have := At0.nLv; omega
  have ps4c0 : pl.psST.c ≤ Zb := by
    have e : pl.psST.c = numI := by subst hpl; rfl
    have := hnIN; omega
  have Gd := sr2lnkrtTuAsNU7_G_of (d := d) (PB := PB) (D := D) (hpl := H.hpl) (hAr := hlay.2) (At := At0) (hz := H.hz) (hnI := hnIZ0) (hW := H.hW) (hsp := H.hsp) (hd := H.hd) (hEPB := H.hEPB) (hHv := H.hHv) ..
  have hB00 : B0 ≤ lim.space := by
    have := H.hS; have := H.hE; have := Gd.hEPB; have := Gd.hsp; omega
  have hS00 : sr2lnkrtTuChAE B0 z ≤ sr2lnkrtTuAsPL1S0 B0 z done0 :=
    le_trans (Nat.le_add_right _ _) (le_max_left _ _)
  have hge0 : ∀ s ∈ sr2lnkrtTuTLSlots h pl, sr2lnkrtTuAsPL1S0 B0 z done0 ≤ s.1 := by
    intro s hs
    rw [hpl, sr2lnkrtTuAsNU5_slots, sr2lnkrtTuAsNU2_Pl_slots] at hs
    exact (sr2lnkrtTuAsNU2_lt h _ H.hE s hs).1
  have key : ∀ x : ℕ, (x : ℝ) ≤ sr2lcPow H.SZC4 0 H.SZN H.SZE → 16 * x ≤ Zb := fun x hx => by
    have : (16 * x : ℝ) ≤ Zb := by linarith [H.hZ0]
    exact_mod_cast this
  have hn0 : 9 * pl.nE ≤ Zb := by
    have := key pl.nE (by exact_mod_cast H.SZ.tightD.nE pl.nE H.hnEd)
    omega
  have hnEZ0 : pl.nE ≤ Zb := by omega
  have znGall := sr2lnkrtTuAsNU5_sigNum H.SZ.tightD H.hZ1 H.hnG H.hnGb (show 1 ≤ z.nT by have := H.hnT1; have := H.hz; omega)
  have znG0 : pl.sig.nG ≤ Zb := znGall.1
  have znGT0 : pl.sig.nG * h.nT ≤ Zb := by rw [H.hz]; exact znGall.2.1
  have zN0 : pl.sig.N ≤ Zb := by have := znGall.2.2; have := H.hNpos; omega
  have hLm0 : pl.nLm ≤ Zb := by
    have e : pl.nLm = h.nI := by subst hpl; rfl
    have := H.hnIZb; omega
  have hcZ0 : pl.cZ ≤ Zb := by
    have e : pl.cZ = F.nCls := by subst hpl; rfl
    have := At0.nCls; omega
  have hDJ0 : pl.DUMJ ≤ Zb := by
    have e : pl.DUMJ = numR * numJ + 1 := by subst hpl; rfl
    have := At0.numRJ; rw [e]; generalize numR * numJ = k at this ⊢; omega
  have hR0 : numR ≤ Zb := by have := At0.numR2; omega
  have hJ0 : numJ ≤ Zb := by have := At0.numJ1; omega
  have hnLm0 : pl.nLm * pl.nE ≤ Zb := by
    have e : pl.nLm = h.nI := by subst hpl; rfl
    have := H.SZ.tightC.nE_nLm pl.nE pl.nLm (by have := H.hnEd; omega) (by have := H.hnIz; omega)
    have h2 : ((pl.nE * pl.nLm : ℕ) : ℝ) ≤ Zb := le_trans this H.hZ0c
    have h3 : pl.nE * pl.nLm ≤ Zb := by exact_mod_cast h2
    rw [Nat.mul_comm]; exact h3
  have hrowv := sr2lnkrtTuAsNU8_hrowL (hBW := (by rw [hBd0]; exact H.hBW)) (hZB := (by rw [hBd0]; omega)) (hER := H.hER) (hK := H.hK) (hg := H.hg) (hnP := H.hrow_hnP) (hR := hR0) (hJ := hJ0) (hs := H.hs) (hc := H.hc)
  have hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E := hlay.2
  have hps0 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psEI.p pl.psEI.A 2 pl.psEI.c (sr2lnkrtTuSlEx 43) :=
    sr2lnkrtTuAsNU2_ps H.ps0Pr ps0c0 H.hZsp (by simpa using hAr (pl.psEI.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hps1 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psPH.p pl.psPH.A 2 pl.psPH.c (sr2lnkrtTuSlEx 44) :=
    sr2lnkrtTuAsNU2_ps H.ps1Pr ps1c0 H.hZsp (by simpa using hAr (pl.psPH.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hps2 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psLO.p pl.psLO.A 2 pl.psLO.c (sr2lnkrtTuSlEx 45) :=
    sr2lnkrtTuAsNU2_ps H.ps2Pr ps2c0 H.hZsp (by simpa using hAr (pl.psLO.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hps3 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psLV.p pl.psLV.A 2 pl.psLV.c (sr2lnkrtTuSlEx 46) :=
    sr2lnkrtTuAsNU2_ps H.ps3Pr ps3c0 H.hZsp (by simpa using hAr (pl.psLV.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hps4 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psST.p pl.psST.A 2 pl.psST.c (sr2lnkrtTuSlEx 25) :=
    sr2lnkrtTuAsNU2_ps H.ps4Pr ps4c0 H.hZsp (by simpa using hAr (pl.psST.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hOX1 : pl.psOX.c = 1 := by rw [hpl]; rfl
  have hID1 : pl.psID.c = 1 := by rw [hpl]; rfl
  have hps5 : Sr2lnkrtTuTMPsC lim P D B0 E Zb pl.psOX.p pl.psOX.A 2 pl.psOX.c := by
    rw [hOX1]
    exact sr2lnkrtTuAsNU2_ps1C Gd.hEPB Gd.hsp one0 H.ps5Pr (by simpa using hAr (pl.psOX.A, 2) (by simp [sr2lnkrtTuTLSlots]))
  have hps6 : Sr2lnkrtTuTMPsC lim P D B0 E Zb pl.psID.p pl.psID.A (pl.nE + 1) pl.psID.c := by
    rw [hID1]
    exact sr2lnkrtTuAsNU2_ps1C Gd.hEPB Gd.hsp one0 H.ps6Pr (by simpa using hAr (pl.psID.A, pl.nE + 1) (by simp [sr2lnkrtTuTLSlots]))
  exact ⟨Gd, H.C, hlay, hOX1, hID1, hd0b, hd0d,
    sr2lnkrtTuAsNU1_mCR h pl H.hsub, sr2lnkrtTuAsNU1_mCJ h pl H.hsub, sr2lnkrtTuAsNU1_mOJ h pl H.hsub,
    sr2lnkrtTuAsNU1_mOW h pl H.hsub, sr2lnkrtTuAsNU1_mID h pl H.hsub, sr2lnkrtTuAsNU1_mCx h pl H.hsub,
    sr2lnkrtTuAsNU1_mCk h pl H.hsub, sr2lnkrtTuAsNU1_mCb h pl H.hsub, sr2lnkrtTuAsNU1_mCl h pl H.hsub,
    sr2lnkrtTuAsNU1_mCd h pl H.hsub, sr2lnkrtTuAsNU1_mCk1 h pl H.hsub,
    hps0, H.ps0v, hps1, H.ps1v, hps2, H.ps2v, hps3, H.ps3v, hps4, H.ps4v, hps5, hps6,
    sr2lnkrtTuAsNU7_nl_of (P := P) (D := D) (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (Pr := H.nl_Pr) (hnT := hnT0) (one := one0) (hnI := hnIZ0) .., H.nlv, sr2lnkrtTuAsNU7_ib_of (P := P) (D := D) (hpl := H.hpl) (hAr := hlay.2) (hge := hge0) (hS0 := hS00) (Pr := H.ib_Pr) (hz := H.hz) (one := one0) (hnI := hnIZ0) (hRB := H.hRB) (hIB := H.hIB) (hnl := H.hnl) .., sr2lnkrtTuAsNU7_sb_of (P := P) (D := D) (hpl := H.hpl) (hAr := hlay.2) (hge := hge0) (hS0 := hS00) (Pr := H.sb_Pr) (hz := H.hz) (hRB := H.hRB) (hSB := H.hSB) (hc1 := H.hc1) ..,
    H.eiPr, H.eiv, sr2lnkrtTuAsNU7_eiN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.ei_hloc) (hB0 := hB00) (hnI := hnIN) (PB := PB) (D := D) .., H.edPr, H.edv, sr2lnkrtTuAsNU7_edN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.ed_hloc) (hB0 := hB00) (hw := H.hw) (PB := PB) (D := D) .., H.oxPr, H.oxv, sr2lnkrtTuAsNU7_oxN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.ox_hloc) (hB0 := hB00) (hZe := hZe0) (PB := PB) (D := D) .., H.stPr, H.stv, sr2lnkrtTuAsNU7_stN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.st_hloc) (hB0 := hB00) (hw := H.hw) (PB := PB) (D := D) ..,
    H.phPr, H.phv, sr2lnkrtTuAsNU7_phN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.ph_hloc) (hB0 := hB00) (hw := H.hw) (hμ := H.hμ) (PB := PB) (D := D) .., H.loPr, H.lov, sr2lnkrtTuAsNU7_loN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.lo_hloc) (hB0 := hB00) (hZl := hZl0) (PB := PB) (D := D) .., H.lvPr, H.lvv, sr2lnkrtTuAsNU7_lvN_of (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (At := At0) (hloc := H.lv_hloc) (hB0 := hB00) (hLnn := H.hLnn) (hLw := H.hLw) (PB := PB) (D := D) ..,
    sr2lnkrtTuAsNU7_sig_of (P := P) (PB := PB) (D := D) (Λ := Λ) (ks := ks) (dg := dg) (Dm := Dm) (C := H.C) (done := (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 17 done0)) (hpl := H.hpl) (hAr := hlay.2) (Pr := H.sig_Pr) (hnT := H.hnT1) (hnG := H.hnG) (znG := znG0) (znGT := znGT0) (zN := zN0) (htG := H.htG) (hWpos := H.hWpos) (hKc := H.hKc) (one := one0) (hxW := H.hxW) (hκW := H.hκW) (hlW := H.hlW) (hdW := H.hdW) (h1W := H.h1W) (FT := H.sig_FT) (TabT := H.sig_TabT) (MetaT := H.sig_MetaT) (WM0T := H.sig_WM0T) (WM1T := H.sig_WM1T) (JT := H.sig_JT) (WmT := H.sig_WmT) (RmT := H.sig_RmT) (MT := H.sig_MT) (WnT := H.sig_WnT) (mkT := H.sig_mkT) (XT := H.sig_XT) (wmT := H.sig_wmT) (wm0T := H.sig_wm0T) (wm1T := H.sig_wm1T) (NT := H.sig_NT) (hmkT := H.hmkT) (heT := H.heT) (htT := H.htT) (hvT := H.hvT) (FP := H.sig_FP) (TabP := H.sig_TabP) (MetaP := H.sig_MetaP) (WM0P := H.sig_WM0P) (WM1P := H.sig_WM1P) (JP := H.sig_JP) (WmP := H.sig_WmP) (RmP := H.sig_RmP) (MP := H.sig_MP) (WnP := H.sig_WnP) (mkP := H.sig_mkP) (XP := H.sig_XP) (wmP := H.sig_wmP) (wm0P := H.sig_wm0P) (wm1P := H.sig_wm1P) (NP := H.sig_NP) (hmkP := H.hmkP) (heP := H.heP) (htP := H.htP) (hvP := H.hvP) (FE := H.sig_FE) (TabE := H.sig_TabE) (MetaE := H.sig_MetaE) (WM0E := H.sig_WM0E) (WM1E := H.sig_WM1E) (HYE := H.sig_HYE) (JE := H.sig_JE) (WmE := H.sig_WmE) (RmE := H.sig_RmE) (ME := H.sig_ME) (WnE := H.sig_WnE) (mkE := H.sig_mkE) (XE := H.sig_XE) (wmE := H.sig_wmE) (wm0E := H.sig_wm0E) (wm1E := H.sig_wm1E) (wyE := H.sig_wyE) (NE := H.sig_NE) (hmkE := H.hmkE) (heE := H.heE) (htE := H.htE) (hvE := H.hvE) .., H.sigv, sr2lnkrtTuAsNU7_tt_of (P := P) (D := D) (hpl := H.hpl) (hZb := H.hZb) (hAr := hlay.2) (Pr := H.tt_Pr) (hz := H.hz) (h8 := h80) (hnT1 := H.hnT1) (one := one0) (hRB := H.hRB) (hSB := H.hSB) (hc1 := H.hc1) (hpj := H.hpj) (hoff := H.hoff) (hpIn := H.hpIn) (hpOut := H.hpOut) (hJB := H.hJB) (hSG := H.hSG) (hGT := znGT0) .., H.ttv, sr2lnkrtTuAsNU7_itm_of (P := P) (D := D) (done0 := done0) (hpl := H.hpl) (hAr := hlay.2) (hES := H.hES) (hd0b := hd0b) (hmOW := sr2lnkrtTuAsNU1_mOW h pl H.hsub) (hmV := H.hmV) (hmR := H.hmR) (hmP := H.hmP) (Pr := H.itm_Pr) (hnT := hnT0) (one := one0) (hnI := H.hnI) (hnIZ := hnIZ0) (znU := H.znU) (zRB := H.zRB) (hnl := H.hnl) (hnLab := H.hnLab) (htot := H.htot) (htotR := H.htotR) (hS4000 := H.hS4000) (hvofB := H.hvofB) (hrclB := H.hrclB) (hvofBW := H.hvofBW) (hrclBW := H.hrclBW) (hw := H.hw) (hun := H.hun) (hoff0 := H.hoff0) (hoffS := H.hoffS) ..,
    (by rw [hpl]; simp [sr2lnkrtTuAsNU5Pl]),
    (by rw [tabs.2.2.2.2.1.2, H.hz]),
    sr2lnkrtTuAsNU8_eg_of (HY := H.eg_HY) (hte := (by subst hpl; rfl)) (hV := (by subst hpl; rfl)) (hbb := (by subst hpl; rfl)) (hbody := (by subst hpl; exact H.eg_hbody)) (htb := (by subst hpl; exact H.eg_htb)) (G := Gd) (C := H.C) (hlay := hlay) (hd0b := hd0b) (hd0d := hd0d) (hPr := H.eg_hPr) (hnEZ := hnEZ0) (hDW := H.hDW) (S := H.S) (hw4 := H.hw4) (hw5 := H.hw5) (hwb := H.eg_hwb) (hxqE := H.hxqE) (hxqT := H.hxqT) (mx := sr2lnkrtTuAsNU1_mCx h pl H.hsub) (mk := sr2lnkrtTuAsNU1_mCk h pl H.hsub) (mb := sr2lnkrtTuAsNU1_mCb h pl H.hsub) (ml := sr2lnkrtTuAsNU1_mCl h pl H.hsub) (m1 := sr2lnkrtTuAsNU1_mCk1 h pl H.hsub) (hXb := H.hXb) (hKb := H.hKb) (hBb := H.hBb) (hLb := H.hLb) (h1b := H.h1b) (hth := H.hth) (hKc := H.eg_hKc) (hG := H.hG) (hFT := H.hFT) (hFA := H.hFA) (hHY := H.hHY) (hT := H.eg_hT) (hA := H.eg_hA) (haX := H.haX) (hwA := H.eg_hwA) (hwT := H.eg_hwT) (hwY := H.hwY) (hW16 := H.hW16) (hW := H.eg_hW) .., sr2lnkrtTuAsNU8_er_of (N8 := H.er_N8) (PV8 := H.er_PV8) (Cb8 := H.er_Cb8) (Y8 := H.er_Y8) (sPV8 := H.er_sPV8) (sN8 := H.er_sN8) (tS8 := H.er_tS8) (tF8 := H.er_tF8) (eS8 := H.er_eS8) (eF8 := H.er_eF8) (rs8 := H.er_rs8) (fb8 := H.er_fb8) (hte := (by subst hpl; rfl)) (hV := (by subst hpl; rfl)) (hbody := (by subst hpl; exact H.er_hbody)) (htb := (by subst hpl; exact H.er_htb)) (G := Gd) (hlay := hlay) (hd0b := hd0b) (hd0d := hd0d) (hnEZ := hnEZ0) (hDW := H.hDW) (S := H.S) (hw5 := H.hw5) (hxqT := H.hxqT) (mx := sr2lnkrtTuAsNU1_mCx h pl H.hsub) (mk := sr2lnkrtTuAsNU1_mCk h pl H.hsub) (mb := sr2lnkrtTuAsNU1_mCb h pl H.hsub) (ml := sr2lnkrtTuAsNU1_mCl h pl H.hsub) (m1 := sr2lnkrtTuAsNU1_mCk1 h pl H.hsub) (hXb := H.hXb) (hKb := H.hKb) (hBb := H.hBb) (hLb := H.hLb) (h1b := H.h1b) (hPr := H.er_hPr) (hw1 := H.hw1) (hwb := H.hwb) (hsN := H.hsN) (hvN := H.hvN) (hsP := H.hsP) (hvP := H.er_hvP) (hRS := H.hRS) (hF := H.hF) (hCb := H.hCb) (hX := H.hX) (hP1 := H.hP1) (hY := H.hY) (hW := H.er_hW) (hNW := H.hNW) (hPV := H.hPV) (hSm := H.hSm) (hfm := H.hfm) .., sr2lnkrtTuAsNU8_en_of (N8 := H.en_N8) (nP8 := H.en_nP8) (nJ8 := H.en_nJ8) (PA8 := H.en_PA8) (nPv8 := H.en_nPv8) (Cb8 := H.en_Cb8) (Y8 := H.en_Y8) (sPOOL8 := H.en_sPOOL8) (sPA8 := H.en_sPA8) (snPv8 := H.en_snPv8) (sN8 := H.en_sN8) (snP8 := H.en_snP8) (snJ8 := H.en_snJ8) (tS8 := H.en_tS8) (tF8 := H.en_tF8) (eS8 := H.en_eS8) (eF8 := H.en_eF8) (rs8 := H.en_rs8) (fb8 := H.en_fb8) (a18 := H.en_a18) (hte := (by subst hpl; rfl)) (hV := (by subst hpl; rfl)) (hbody := (by subst hpl; exact H.en_hbody)) (htb := (by subst hpl; exact H.en_htb)) (G := Gd) (hlay := hlay) (hd0b := hd0b) (hd0d := hd0d) (hnEZ := hnEZ0) (hDW := H.hDW) (S := H.S) (hw5 := H.hw5) (hxqT := H.hxqT) (mx := sr2lnkrtTuAsNU1_mCx h pl H.hsub) (mk := sr2lnkrtTuAsNU1_mCk h pl H.hsub) (mb := sr2lnkrtTuAsNU1_mCb h pl H.hsub) (ml := sr2lnkrtTuAsNU1_mCl h pl H.hsub) (m1 := sr2lnkrtTuAsNU1_mCk1 h pl H.hsub) (hXb := H.hXb) (hKb := H.hKb) (hBb := H.hBb) (hLb := H.hLb) (h1b := H.h1b) (hPr := H.en_hPr) (hw2 := H.hw2) (hwb := H.en_hwb) (hsN' := H.hsN') (hvN' := H.hvN') (hsP' := H.hsP') (hvP' := H.hvP') (hsJ' := H.hsJ') (hvJ' := H.hvJ') (hsO := H.hsO) (hvO := H.hvO) (hsA := H.hsA) (hvA := H.hvA) (hsN := H.en_hsN) (hvN := H.en_hvN) (hPool := H.hPool) (ha1b := H.ha1b) (hRS := H.en_hRS) (hF := H.en_hF) (hCb := H.en_hCb) (hj := H.hj) (hJ := H.hJ) (ha := H.ha) (hPv := H.hPv) (hnP1 := H.hnP1) (hnP := H.hnP) (hPA1 := H.hPA1) (hPA := H.en_hPA) (hW := H.en_hW) (hNW := H.en_hNW) (hnPW := H.hnPW) (hnJW := H.hnJW) (hnP8 := H.hnP8) (hnJ8 := H.hnJ8) (hPA8 := H.hPA8) (hnPv8 := H.hnPv8) (ha1 := H.ha1) (hSm := H.en_hSm) (hfm := H.en_hfm) .., sr2lnkrtTuAsNU8_ec_of (hte := (by subst hpl; rfl)) (hV := (by subst hpl; rfl)) (hlv := (by subst hpl; rfl)) (hbody := (by subst hpl; exact H.hbody)) (htb := (by subst hpl; exact H.htb)) (G := Gd) (C := H.C) (hlay := hlay) (hd0b := hd0b) (hd0d := hd0d) (hPr := H.hPr) (hnEZ := hnEZ0) (hDW := H.hDW) (S := H.S) (hw1 := H.hw1) (hw5 := H.hw5) (hwb := H.hwb) (hxqE := H.hxqE) (hrep := H.hrep) (hxqT := H.hxqT) (mx := sr2lnkrtTuAsNU1_mCx h pl H.hsub) (mk := sr2lnkrtTuAsNU1_mCk h pl H.hsub) (mb := sr2lnkrtTuAsNU1_mCb h pl H.hsub) (ml := sr2lnkrtTuAsNU1_mCl h pl H.hsub) (m1 := sr2lnkrtTuAsNU1_mCk1 h pl H.hsub) (hXb := H.hXb) (hKb := H.hKb) (hBb := H.hBb) (hLb := H.hLb) (h1b := H.h1b) (hth := H.hth) (hT := H.hT) (hA := H.hA) (hbA := H.hbA) (hbT := H.hbT) (hMl := H.hMl) (hlX := H.hlX) (hwA := H.hwA) (hwT := H.hwT) (hW := H.ec_hW) (hPA := H.hPA) (hcls := H.hcls) .., sr2lnkrtTuAsNU8_hdSr_of (hl := hlay) (hdLe := (by subst hpl; rfl)) (Pr := H.hdSr_Pr) .., sr2lnkrtTuAsNU8_hdSrv_of (hdLe := (by subst hpl; rfl)) (e47 := H.e47) (e48 := H.e48) (e49 := H.e49) (e50 := H.e50) (e6 := H.e6) (e7 := H.e7) (e9 := H.e9) (enR := H.enR) (e15 := H.e15) (e29 := H.e29) .., sr2lnkrtTuAsNU8_sr_of (w := H.sr_w) (hVg := (by subst hpl; intro q _; rfl)) (hVr := (by subst hpl; intro q _; rfl)) (hVn := (by subst hpl; intro q _; rfl)) (hVc := (by subst hpl; intro q _; rfl)) (hdLe := (by subst hpl; rfl)) (hcr := hcr0) (hcj := hcj0) (hBd := hBd0) (hBW := (by rw [hBd0]; exact H.hBW)) (G := Gd) (hlay := hlay) (hd0b := hd0b) (hd0d := hd0d) (hPr := H.sr_hPr) (hHr := H.hHr) (hnB := H.hnB) (hdW := H.sr_hdW) (mCR := sr2lnkrtTuAsNU1_mCR h pl H.hsub) (mCJ := sr2lnkrtTuAsNU1_mCJ h pl H.hsub) (hnCR := H.hnCR) (hnCJ := H.hnCJ) (hxt := H.hxt) (S := H.sr_S) (hw := H.sr_hw) (hpool0 := H.hpool0) (ha1 := H.sr_ha1) (hbK := H.hbK) (hbv := H.hbv) (hbS := H.hbS) ..,
    sr2lnkrtTuAsNU4_hpS (P := P) (nl := H.hpS_nl) (p := pS) (hb := H.hb) .., H.hStd, sr2lnkrtTuAsNU4_hER (pl := pl) (hER := H.hER) .., sr2lnkrtTuAsNU8_hdEt_of (hl := hlay) (Pr := H.hdEt_Pr) .., sr2lnkrtTuAsNU8_hdEtv_of (e1 := H.e1) (e2 := H.e2) (e3 := H.e3) (e4 := H.e4) (e5 := H.e5) .., sr2lnkrtTuAsNU4_et (G := Gd) (hl := hlay) (Pr := H.et_Pr) (hR0 := (by subst hpl; rfl)) (hrowW := hrowv) (hLm := hLm0) (hcZ := hcZ0) (hDJ := hDJ0) (hn := hn0) .., sr2lnkrtTuAsNU8_hdGs_of (hl := hlay) (Pr := H.hdGs_Pr) .., sr2lnkrtTuAsNU8_hdGsv_of (e1 := H.e1) (e2 := H.hdGsv_e2) (e3 := H.e3) (e4 := H.hdGsv_e4) .., sr2lnkrtTuAsNU4_gsSt (hl := hlay) (Pr := H.gsSt_Pr) (hrowW := hrowv) (hnLm := hnLm0) (hnZ := hnEZ0) .., sr2lnkrtTuAsNU4_rz (hl := hlay) (Pr := H.rz_Pr) .., sr2lnkrtTuAsNU4_gsSc (P := P) (nl := H.gsSc_nl) (p := pG) (D := D) (hlib := H.hlib) (hb := H.gsSc_hb) (h1 := H.h1) (h2 := H.h2) ..⟩


end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRT Option B: the Ed-call constants (`ModSr2LayNestedKindRamTuAsASMBldRTed`)

| name | value | role |
|---|---|---|
| `sr2lnkrtTuAsASMEdC c0 η` | `c0 η + 32` | the `c` the loader passes to the Ed package (`>= QE.c0 η`) |
| `sr2lnkrtTuAsASMEdD L nc om d0 η` | `max (d0 η) (5 (KY + 3 TSK) + (SY + 2))` | the `d` the loader passes to Ed (`>= QE.d0 η`) |
| `sr2lnkrtTuAsASMEdC_ge`, `sr2lnkrtTuAsASMEdD_ge` | `QE.c0 η <= cEd`, `QE.d0 η <= dEd` | the only use of the Ed contract: `QE.meets .. c d hc hd` |
| `sr2lnkrtTuAsASMEdD_wide` | `5 (KY + 3 TSK) + (SY + 2) <= dEd` | makes `bE = cEd * Sum^dEd >= 32 * Ywide` (BldRTl) |

The Ed contract `Sr2lnkraEdC` holds for every `c >= c0`, `d >= d0` at any caller-given `EDG`, so the
assembly calls Ed with these larger constants and reserves `bE := Bnd cEd dEd` below `PB`. The
Tu package constants `c0 := WP4eC0 cEd`, `d0 := ASMWideD0 .. dEd` are chosen by us; the exponent is unchanged
(`d` enters only space and `N`-independent time constants).
-/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

/-- The Ed-call `c`: `QE.c0 η + 32`. -/
def sr2lnkrtTuAsASMEdC (c0 : ℚ → ℕ) (η : ℚ) : ℕ := c0 η + 32

/-- The Ed-call `d`: at least `QE.d0 η` and the exponent of `32 * Ywide`. -/
noncomputable def sr2lnkrtTuAsASMEdD (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (d0 : ℚ → ℕ)
    (η : ℚ) : ℕ :=
  max (d0 η) (5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) +
    (sr2lnkrtTuAsWP4eSY L nc η + 2))

theorem sr2lnkrtTuAsASMEdC_ge (c0 : ℚ → ℕ) (η : ℚ) : c0 η ≤ sr2lnkrtTuAsASMEdC c0 η :=
  Nat.le_add_right _ _

theorem sr2lnkrtTuAsASMEdC_32 (c0 : ℚ → ℕ) (η : ℚ) : 32 ≤ sr2lnkrtTuAsASMEdC c0 η :=
  Nat.le_add_left _ _

theorem sr2lnkrtTuAsASMEdD_ge (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (d0 : ℚ → ℕ) (η : ℚ) :
    d0 η ≤ sr2lnkrtTuAsASMEdD L nc om d0 η :=
  le_max_left _ _

theorem sr2lnkrtTuAsASMEdD_wide (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (d0 : ℚ → ℕ) (η : ℚ) :
    5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) + (sr2lnkrtTuAsWP4eSY L nc η + 2) ≤
      sr2lnkrtTuAsASMEdD L nc om d0 η :=
  le_max_right _ _

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket L: the data structure `Sr2lnkrtTuAsASMLData` (`ModSr2LayNestedKindRamTuAsASMLa`)

Prefix `sr2lnkrtTuAsASML`. Agent L, 2026-12-24. Buckets B0, B1, B2, B3, B11 of the ASMa LEDGER.

## `Sr2lnkrtTuAsASMLData`: the loose data of `Sr2lnkrtTuAsWP1cRes` (B11), ONE structure, all equations definitional
Parameters (run values; NO hypotheses): `EDG` (= `loc (c+19)`, the Ed output base), `Zc Y1` (`Zc := TP5Zc C N E_exp`, `Y1 := TP5Y N`),
`np`, `ps` (`sr2lkrwPs N numR numI numJ w`), `S0 K0` (`s0 k0` of `WP4e_hW_final`), `Lc`.
Fields (all with their defining equation, so a user rewrites with `Data.hX`):
* `E`  with `hE : E + 1 = EDG`          (memory end of the tail: strictly below the Ed output base; `E := EDG - 1`; `E = CLS = loc (c+20)`).
* `RECE` with `hRECE : RECE = EDG`      (BE `RECE`: Ed output base, local `c+19`).
* `Zb` with `hZb : Zb = Zc * Y1`        (the `Zb` of TL/NU9/NU10/WP4 bounds; `WP4_Zb_le` gives `Zb <= polyBound s1 k1 ps`).
* `D`  with `hD : D = np + polyBound S0 K0 ps` (so `hDle : D <= np + polyBound S0 K0 ps` of `WP4e_hW_final` and `np + Dpv <= D` as soon as `Dpv <= polyBound S0 K0 ps`;
  the usual use: `S0 + 1 <= WP4eS`, `K0 <= WP4eK`, e.g. `S0 := WP4eS - 1`, `K0 := WP4eK`).
  `D` is BOTH the memory slack `[PB, PB+D)` (lim0 = {lim with space := PB + D}) and the depth bound of NU9 `hDall`: constants `<= 2^S0 <= polyBound S0 K0 ps`.
* `done0 := Lc.map ChACTab` (`hdone0`), `Lc` a parameter (bucket S supplies `Lc` with its `ChAC_ok .. (ChAE B0 z)` proof; `doneIB` is owned by S); `off τ = Σ_{τ'<τ} cR τ'`, `pj τ = Σ_{τ'<τ} cJ τ'`
  (`hoff hpj`, `pj_succ off_succ pj_zero off_zero`; `cR cJ := pl.lab.cR / cJ`).
* NAMED HYPOTHESIS shared by P/S/E: `hChAE : sr2lnkrtTuChAE B0 z + 1 ≤ EDG` (bucket P layout fact); then `Data.hEge hChAE : ChAE B0 z ≤ E`, and `Data.hdone` gives the tables end `<= ChAE`.
* `iE := hb` (`hiE`), `sb := WP1sb ne = c + 170`, `cE := QE.c0 η`, `dE := QE.d0 η` are the loader parameters taken from `Ld`'s own shape in `ASMbody` (`hcode`); the loader numerals
  `c = WP1c ne = 18 + ne`, `K = K2 = K3 = c+170` are WP1a defs.
NOT in Data (other buckets / run binders): `Λ = sr2lnkreΛ L`, `ks = Γ.ks`, `dg`, `Dm` (WP5c `Par`), `pl = NU5Pl`, `h` (`hhdef`), `numI w` (the run binders), `PB = loc jPB`, `Mfr..`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The loose data of one run (bucket B11). `Lc` = the stage chain whose tables are `done0` (bucket S supplies `Lc` and its `ChAC_ok`);
`cR cJ` = `pl.lab.cR / cJ`. -/
structure Sr2lnkrtTuAsASMLData (S0 K0 : ℕ) (ps : List ℕ) (B0 EDG np Zc Y1 : ℕ)
    (Lc : List Sr2lnkrtTuChAStg) (cR cJ : ℕ → ℕ) where
  E : ℕ
  hE : E + 1 = EDG
  RECE : ℕ
  hRECE : RECE = EDG
  Zb : ℕ
  hZb : Zb = Zc * Y1
  D : ℕ
  hD : D = np + polyBound S0 K0 ps
  done0 : List Sr2lnkrtTuChATab
  hdone0 : done0 = Lc.map sr2lnkrtTuChACTab
  /-- `off τ = Σ_{τ'<τ} cR τ'`, `pj τ = Σ_{τ'<τ} cJ τ'` -/
  off : ℕ → ℕ
  hoff : ∀ τ, off τ = ∑ τ' ∈ Finset.range τ, cR τ'
  pj : ℕ → ℕ
  hpj : ∀ τ, pj τ = ∑ τ' ∈ Finset.range τ, cJ τ'


namespace Sr2lnkrtTuAsASMLData
variable {S0 K0 : ℕ} {ps : List ℕ} {B0 EDG np Zc Y1 : ℕ} {Lc : List Sr2lnkrtTuChAStg} {cR cJ : ℕ → ℕ}
  (X : Sr2lnkrtTuAsASMLData S0 K0 ps B0 EDG np Zc Y1 Lc cR cJ)










end Sr2lnkrtTuAsASMLData

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP1d: the PROGRAM bucket of `Sr2lnkrtTuAsNU9Hyp` (`ModSr2LayNestedKindRamTuAsWP1da`)

Prefix `sr2lnkrtTuAsWP1d`. Agent WP1d, 2026-12-24.

## Statements (exact)
* `sr2lnkrtTuAsWP1dShs par : List Sr2lnkrtTuAsHSh` the 33 tail shapes in `NU1Sz` order. `par : Sr2lnkrtTuAsWP1dPar` holds ONLY the family constants
  the shapes mention: `pIn pOut nG` (literals `0`, `L.np - 1`, `sr2lnklG ent = L.nb`), `eT eE eP` (cfg), `itmK` (`= 8`), `bEg bEr bEn bEc` (cfg). No N-data.
  (`TlTTE` reads `pIn pOut nG`, `TlSgB` reads `nG eT eE eP`, `itm` is `s3 8 (IpE 8 ..)`; at `NU5Pl` all of these are `rfl`: `Tie`.)
* `sr2lnkrtTuAsWP1dProg` : structure with exactly the 38 PROGRAM fields of `NU9Hyp` (same names and types) plus the two data fields `hpS_nl gsSc_nl`.
* `sr2lnkrtTuAsWP1d_program` : from `hAt : Sr2lnkraAt P nl i hb body (TP17H Eb HE sp hb pdivB ppvB)`, `hsh : sp.tail.map (·.sh) = WP1dShs par`,
  `Tie pl par`, `PTies pl hT` (the `.p` ties; `_pties_of`/`_tie_of` derive them from `hpl` at `NU5Pl`, `cfg.hb = hT`), `hpS : pS = NU1P hT 26`, `hpG : pG = NU1P hT 32`
  and the minimal residual `sr2lnkrtTuAsWP1dRes` (`hStd`, `hAr`, `hDall`), the result `Prog`.
* `sr2lnkrtTuAsWP1d_std_of_ok` : `Std lim` from `(WP4Need ..).Ok lim A dp` and `7 <= s`.
* RESIDUAL `Res`: `hStd : Std lim` (from WP4 Ok), `hAr` (= `hlay.2`, slots in `[B0+LayK, E)`; gives `hHr`), `hDall : forall shape in Shs, forall e in exprs, 3 + dep e <= D`.
  `hDall` is the depth fact (closed terms: a number; `Bq/Tl/Ed` bodies: depends on cfg). `h1 h2` are its last two instances.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsWP1dPar : Type where
  pIn : ℕ
  pOut : ℕ
  nG : ℕ
  eT : ℕ → ℕ → Sr2lnkrexE
  eE : ℕ → ℕ → Sr2lnkrexE
  eP : ℕ → ℕ → Sr2lnkrexE
  itmK : ℕ
  bEg : Sr2lnkrexE
  bEr : Sr2lnkrexE
  bEn : Sr2lnkrexE
  bEc : Sr2lnkrexE

section
open Sr2lnkrtTuAsHSh

def sr2lnkrtTuAsWP1dEdS (K : ℕ) (b : Sr2lnkrexE) : Sr2lnkrtTuAsHSh :=
  .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlEdP K sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl
    sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 b))

/-- The 33 tail shapes in `NU1Sz` order. -/
def sr2lnkrtTuAsWP1dShs (par : Sr2lnkrtTuAsWP1dPar) : List Sr2lnkrtTuAsHSh :=
  let K := sr2lnkrtTuLayK
  [.s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.c 1))),
   .s3 K (sr2lnkrtTuKPhE 0 K (.mul (.v 2) (.c 1))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlNlE K sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4))),
   .s3 3 sr2lnkrtTuXpE,
   .s3 3 sr2lnkrtTuXpE,
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlCpE K (sr2lnkrtTuSlEx 16))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlCpE K (sr2lnkrtTuSlEx 17))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlSTE K (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlSTE K (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlCzE K (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlCzE K (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlCzE K (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuP6E (sr2lnkrtTuInRdE K sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE K sr2lnkrtTuSlCk)
      (sr2lnkrtTuInRdE K sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE K sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE K sr2lnkrtTuSlCd)
      (sr2lnkrtTuInRdE K sr2lnkrtTuSlCk1)
      (sr2lnkrtTuTlSgB K (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) par.eT par.eE par.eP par.nG))),
   .s3 K (sr2lnkrtTuBqE K (sr2lnkrtTuTlTTE K par.pIn par.pOut par.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6)
      (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9))),
   .s3 par.itmK (sr2lnkrtTuIpE par.itmK (sr2lnkrtTuTlItE2 par.itmK 4 5) (sr2lnkrtTuTlItE3 par.itmK 4 5 6 7)),
   sr2lnkrtTuAsWP1dEdS K par.bEg, sr2lnkrtTuAsWP1dEdS K par.bEr, sr2lnkrtTuAsWP1dEdS K par.bEn,
   sr2lnkrtTuAsWP1dEdS K par.bEc,
   .f2 (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW),
   .f2 sr2lnkrtTuSrE,
   .sort,
   .f2 (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW),
   .f2 sr2lnkrtTuEtE,
   .f2 (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW),
   .f2 sr2lnkrtTuGsStE,
   .f2 (.c 0),
   .sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE]

/-- The expressions of a shape (their depth is bounded by `D - 3`). -/
def sr2lnkrtTuAsWP1dExprs : Sr2lnkrtTuAsHSh → List Sr2lnkrexE
  | .s3 _ e => [e]
  | .f2 e => [e]
  | .sv3 e1 e2 => [e1, e2]
  | _ => []
end


theorem sr2lnkrtTuAsWP1dShs_sz (par : Sr2lnkrtTuAsWP1dPar) :
    (sr2lnkrtTuAsWP1dShs par).map sr2lnkrtTuAsHSz = sr2lnkrtTuAsNU1Sz := rfl

/-- Locator of tail block `j` at `NU1P hb j`, for a tail with the given shapes. -/
theorem sr2lnkrtTuAsWP1d_blk_at {sp : Sr2lnkrtTuAsHSpec} {hb : ℕ} {P : Program} {shs : List Sr2lnkrtTuAsHSh}
    (hP : ∀ j < (sr2lnkrtTuAsTP15H sp hb).length, P[hb + j]? = (sr2lnkrtTuAsTP15H sp hb)[j]?)
    (hsh : sp.tail.map (·.sh) = shs) (hsz : shs.map sr2lnkrtTuAsHSz = sr2lnkrtTuAsNU1Sz) (j : ℕ)
    {sh : Sr2lnkrtTuAsHSh} (hj : shs[j]? = some sh) :
    ∀ k < sr2lnkrtTuAsHSz sh, P[sr2lnkrtTuAsNU1P hb j + k]? =
      (sr2lnkrtTuAsHBlk sp.nl sh (sr2lnkrtTuAsNU1P hb j))[k]? := by
  have hlen : j < sp.tail.length := by
    have : j < shs.length := (List.getElem?_eq_some_iff.1 hj).1
    rw [← hsh] at this; simpa using this
  have hsh' : sp.tail[j].sh = sh := by
    subst hsh
    simpa [List.getElem?_map, List.getElem?_eq_getElem hlen] using hj
  have hs : sp.tail.map (fun t => sr2lnkrtTuAsHSz t.sh) = sr2lnkrtTuAsNU1Sz := by
    rw [← hsz, ← hsh, List.map_map]; rfl
  have := sr2lnkrtTuAsWP1_loc_tail sp hb hP j hlen
  rw [sr2lnkrtTuAsNU1P_eq_off sp.tail hs hb j, hsh'] at this
  exact this

/-- `Sr2lnkrtTuTLPrF` of an `f2` block. -/
theorem sr2lnkrtTuAsWP1d_prF {P : Program} {nl p D : ℕ} {e : Sr2lnkrexE} (hlib : Sr2lnkrtTuAsHLib P nl)
    (h : ∀ k < 2, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.f2 e) p)[k]?) (hD : 3 + sr2lnkrexDep e ≤ D) :
    Sr2lnkrtTuTLPrF P D p e := by
  obtain ⟨a, b⟩ := sr2lnkrtTuAsH_at_f2 h
  exact ⟨p + 1, nl + 1, nl + 2, nl, a, b, hlib.2.1, hlib.2.2, hlib.1, hD⟩

/-- Ties of the non-address data of `pl` with the family constants `par` (all `rfl` at `NU5Pl`). -/
structure Sr2lnkrtTuAsWP1dTie {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (par : Sr2lnkrtTuAsWP1dPar) : Prop where
  pIn : pl.tt.pIn = par.pIn
  pOut : pl.tt.pOut = par.pOut
  nG : pl.sig.nG = par.nG
  eT : pl.sig.eT = par.eT
  eE : pl.sig.eE = par.eE
  eP : pl.sig.eP = par.eP
  itmK : pl.itm.hv.length = par.itmK
  bEg : pl.eg.body = par.bEg
  bEr : pl.er.body = par.bEr
  bEn : pl.en.body = par.bEn
  bEc : pl.ec.body = par.bEc

/-- The procedure-index ties (`NU5_ties`, with `cfg.hb = hb`). -/
structure Sr2lnkrtTuAsWP1dPTies {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (hb : ℕ) : Prop where
  p0 : pl.psEI.p = sr2lnkrtTuAsNU1P hb 0
  p1 : pl.psPH.p = sr2lnkrtTuAsNU1P hb 1
  p2 : pl.psLO.p = sr2lnkrtTuAsNU1P hb 2
  p3 : pl.psLV.p = sr2lnkrtTuAsNU1P hb 3
  p4 : pl.psST.p = sr2lnkrtTuAsNU1P hb 4
  p5 : pl.psOX.p = sr2lnkrtTuAsNU1P hb 5
  p6 : pl.psID.p = sr2lnkrtTuAsNU1P hb 6
  p7 : pl.nlP = sr2lnkrtTuAsNU1P hb 7
  p8 : pl.ibP = sr2lnkrtTuAsNU1P hb 8
  p9 : pl.sbP = sr2lnkrtTuAsNU1P hb 9
  p10 : pl.ei.p = sr2lnkrtTuAsNU1P hb 10
  p11 : pl.ed.p = sr2lnkrtTuAsNU1P hb 11
  p12 : pl.ox.p = sr2lnkrtTuAsNU1P hb 12
  p13 : pl.st.p = sr2lnkrtTuAsNU1P hb 13
  p14 : pl.ph.p = sr2lnkrtTuAsNU1P hb 14
  p15 : pl.lo.p = sr2lnkrtTuAsNU1P hb 15
  p16 : pl.lv'.p = sr2lnkrtTuAsNU1P hb 16
  p17 : pl.sig.p = sr2lnkrtTuAsNU1P hb 17
  p18 : pl.tt.p = sr2lnkrtTuAsNU1P hb 18
  p19 : pl.itm.p = sr2lnkrtTuAsNU1P hb 19
  p20 : pl.eg.p = sr2lnkrtTuAsNU1P hb 20
  p21 : pl.er.p = sr2lnkrtTuAsNU1P hb 21
  p22 : pl.en.p = sr2lnkrtTuAsNU1P hb 22
  p23 : pl.ec.p = sr2lnkrtTuAsNU1P hb 23
  p24 : pl.hdSr.p = sr2lnkrtTuAsNU1P hb 24
  p25 : pl.srP = sr2lnkrtTuAsNU1P hb 25
  p27 : pl.hdEt.p = sr2lnkrtTuAsNU1P hb 27
  p28 : pl.etP = sr2lnkrtTuAsNU1P hb 28
  p29 : pl.hdGs.p = sr2lnkrtTuAsNU1P hb 29
  p30 : pl.gsP = sr2lnkrtTuAsNU1P hb 30
  p31 : pl.rz.p = sr2lnkrtTuAsNU1P hb 31

/-- The minimal residual. -/
structure Sr2lnkrtTuAsWP1dRes {numR numJ nPv : ℕ} (lim : Limits) (D B0 E : ℕ) (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (par : Sr2lnkrtTuAsWP1dPar) : Prop where
  hStd : Std lim
  hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs par, ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D

/-- `Std lim` from the Tu need. -/
theorem sr2lnkrtTuAsWP1d_std_of_ok {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {A dp : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hs : 7 ≤ s) : Std lim := by
  obtain ⟨h1, _, h3, _⟩ := sr2lnkrtTuAsWP4_ok_own h
  have h8 : 128 ≤ 2 ^ s := by
    calc 128 = 2 ^ 7 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := sr2lnkrtTuAsWP4_pb_ge s k ps
  exact ⟨h3, by omega⟩

/-- The 38 PROGRAM fields of `Sr2lnkrtTuAsNU9Hyp` (same names and types). -/
structure Sr2lnkrtTuAsWP1dProg {numR numJ nPv : ℕ} (lim : Limits) (P : Program) (D B0 E pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Type where
  ps0Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psEI.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))
  ps1Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psPH.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))
  ps2Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLO.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))
  ps3Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLV.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))
  ps4Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psST.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))
  ps5Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psOX.p (.mul (.v 2) (.c 1))
  ps6Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psID.p (.mul (.v 2) (.c 1))
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  hStd : Std lim
  nl_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.nlP (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4)))
  tt_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.tt.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pl.tt.pIn pl.tt.pOut pl.sig.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9)))
  sb_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.sbP sr2lnkrtTuXpE
  ib_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.ibP sr2lnkrtTuXpE
  sig_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.sig.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.sig.nG)))
  itm_Pr : sr2lnkrtTuAsG2Pr P D pl.itm.hv.length pl.itm.p (sr2lnkrtTuIpE pl.itm.hv.length (sr2lnkrtTuTlItE2 pl.itm.hv.length 4 5) (sr2lnkrtTuTlItE3 pl.itm.hv.length 4 5 6 7))
  hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ec.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.ec.body))
  eg_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.eg.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.eg.body))
  er_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.er.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.er.body))
  en_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.en.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.en.body))
  sr_hPr : Sr2lnkrtTuTLPrF P D pl.srP sr2lnkrtTuSrE
  hHr : B0 ≤ pl.hdSr.A ∧ pl.hdSr.A ≤ E
  hdSr_Pr : Sr2lnkrtTuTLPrF P D pl.hdSr.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW)
  hdEt_Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)
  hdGs_Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)
  rz_Pr : Sr2lnkrtTuTLPrF P D pl.rz.p (.c 0)
  gsSt_Pr : Sr2lnkrtTuTLPrF P D pl.gsP sr2lnkrtTuGsStE
  et_Pr : Sr2lnkrtTuTLPrF P D pl.etP sr2lnkrtTuEtE
  hpS_nl : ℕ
  hb : ∀ k < 1, P[pS + k]? = (sr2lnkrtTuAsHBlk hpS_nl .sort pS)[k]?
  gsSc_nl : ℕ
  hlib : Sr2lnkrtTuAsHLib P gsSc_nl
  gsSc_hb : ∀ k < 3, P[pG + k]? = (sr2lnkrtTuAsHBlk gsSc_nl (.sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE) pG)[k]?
  h1 : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D
  h2 : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D

end APSPResearch.Modular.SharedRows

end
end

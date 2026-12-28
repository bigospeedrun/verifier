module

public import Submission.M128
public import Submission.M131
public import Submission.M135
public import Submission.M138
public import Submission.M141
public import Submission.M143
public import Submission.M144
public import Submission.M146
public import Submission.M153
public import Submission.M154
public import Submission.M155
public import Submission.M157
public import Submission.M158
public import Submission.M159
public import Submission.M174
public import Submission.M176
public import Submission.M177
public import Submission.M178
public import Submission.M179
public import Submission.M180
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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


/-! # BLDRK a: shrink of `BldRPKRes` (`R0 R1 h15..h19`) : the SZ9 count bounds, decoder bounds, `hoff`, `hdZ`, `bb` are DERIVED

Prefix `bldRK_` / `Sr2lnkrtTuAsASMBldRK*`. Agent BLDRK, 2026-12-24. Backups `/tmp/asmBLDRKbak/`. ONE file, ONE bq.
DELIVERABLE: `Case.bldRK_toRPK S0 tm sz hQc (R : BldRKRes ..) : BldRPKRes ..` (plug `BldRKRes` where `BldRPKRes` was the residual). Extra hypotheses (all already available in the BLDRPG/H context):
`S0 : BldBStart`, `tm : BldHTimes`, `sz : WP6cSz` and the canonical decoder `hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq ..) tm) sz` (the same hypothesis as `bldRPH_R1b.hQ`).

## DERIVED (this file)
| field | how |
|---|---|
| `KStg.hcrZ hcnZ hcjZ` (`∀ j, Q.cr/cn/cj j ≤ Zfront`) | `B4_lab_cR/cJ` with `R := M = N^TSK` (`bldRK_R`: `B4_pow_npos`), `I.cn_le`, `numR numJ PA ≤ M` (`Ok.frontAt`), `nPv = PA` (`Ok.nPv_eq`), `M >= 2` (`bldRK_M2`), arithmetic `bldRK_arith`; `bldRK_colsM` (fine bounds) / `bldRK_cols` |
| `KStg.hsR hsN hsJ` (`XpV c 1 (nT+1) ≤ Zfront`) | `XpV .. (nT+1) = tot + c nT` (`sum_range_succ`), `frontAt.zW zN zJ ≤ M`, fine bounds (needs `M ≥ 2`): `bldRK_sums` |
| `KStg.hxZ hκZ hbZ hlZ h1Z` | `TLD_hxT/_hκF/_hlT/_hk1F/_hbb` on the canonical `Q`, `frontAt.znTg znF ≤ M`: `bldRK_dec` |
| `KWb/KNb` data `bb` and `hbb` | CHOICE `bb τ := decide (Q.bv qf τ = 1)`, `hbb` from `bv ≤ 1` (`bldRK_bb`) |
| `KWb/KNb.hoff` | `rfl` after `hQ.cr/cn` (`BldGQTie`) |
| `KWb/KNb.hxZ hκZ hlZ h1Z` | `bldRK_dec` |
| `KWb/KNb.hdZ : DWE + qf τ * nW ≤ lim.space` | `qf τ ≤ nE` (`TFBV`, clamp), `DWE + nE*nW + (5nT+2) = WB ≤ ChAE` (`AsF_lay_le`), `ChAE ≤ PB ≤ space` (`S0.hEge`, `S0.hlay`, `H.hlim`): `bldRK_hdZ` |
COUNTS (fields incl. data): `KStg` 20 -> `RKStgR` 9; `KWb` 53 -> 45; `KNb` 59 -> 51. `KStg0` 8, `KDwe` 37, `KMkx` 26, `KMkt` 31 unchanged.

## RESIDUAL, with the missing producer (checked, none FALSE)
* `R1.CD` (`TLFColD`: `jf af a1f` bounds `≤ Zb`, `ColSrc` = edge cells `ej ea e1 xj xa x1` at `μ1`): from `U.i_Loc`/`i_hLst` (`Sr2lcEdgesLoc`) moved to `μ1` by `bldRPG_hed`-style `RPGMfr` agreement (edge cells `< PB ≤ Scr`, outside `[Ph,Ph+np)`), with `af = TLBA lst qf`, `a1f = TLBA1`; the `≤ Zb` bounds from `Sr2lcEdge` indices `< numR/PA ≤ M`. NO lemma packages `ColSrc` for the loaded run (checked: `TT1a`/`TF9a` take it as hypothesis). Cheapest next item.
* `R1.hcx hck hcb hcl hc1` and ALL of `KStg0` (`hcx..hc1 hbR hbN hbJ`, 8 fields, same statements at the `z0` header): need (1) the design equation `sp.fx.bx = sr2lnkrtEdStTxE FT FA Λ (3+|hv|+4) (3+|hv|+2)` (and `bl bk bb bk1`), i.e. `fx_bx..` is NOT in `BldGDes` (only `hfxbd`, `hDs`); (2) `hval : Q.xv qf i = sr2itEncS (FT.bs ..) (fun i' => incSplitDigit (FA.bs ..) (af i) ..)` = `Γ.tagIx a = EncS ..` (`EdSt` `_tag_eq` lemmas exist for `Γ.tag`, not for `tagIx`); (3) exact time `Q.tX = sr2lnkrtEdStTxT ..` (BLDK: set `sz.tX` to the lemma expression); (4) `FT.nk = 2`, `FA.nk = 5` (`Λt_B4At.nkT nkA`), `haX`, `16*EdStM ≤ word` (`H.front_word`). R0 versions: only the totals slots of `HvL` differ; no lemma that `sr2lnkrexG` of the column body is independent of the totals slots, so NOT derived from R1 (would need body closedness).
* `hbR hbN hbJ` (`PfQ` of the six-column stages, R1 and R0): `WP5a_dec`/`WP5d_toPar`/`_pfq_app` + `en/er` mask rules; no packaged lemma at the `ChACHolds` level.
* `KDwe` (37): `hlP` (`Λ.lP = 3 + SlP`: TRUE for `Λt L`, data `Λ` is free in the record), `hvfZ hjfZ ha1Z` (edge cells `≤ Zb`, same producer as `CD`), `hmem` (edge cells + `NxDwH` NL tables), `hcells`, `ov oj o1` (`PtOk`), `htie0 : Q.tDw = ChADwTD ..` (time equality).
* `KWb/KNb` remaining: `N2 hMd1` (`FNumM`: `Wn Nn Cb R M Wm` choice; `hMd1` is `FNumM.hMd0` with `Zb -> S`), `hp hfp hq hdiv hpow hlog hbe` (program placement: `TP14H`/`WP1d` locators + `Ok.lookups`), `hT0 hE0 hP6 (hR0)` (mask rules), `hwdv hTv hEv hPv (hRv) hwm hCb hρ` (SZ9 counts via `B4_lab_*`, `TLD2 _wr_le/_nr_le`, `TLB4`), `htie0 htie1` (`Q.wV/nV`, `Q.tWb/tNb` equalities).
* `KMkx/KMkt`: `hmkX` is `rfl` once `Y := I.split`, `Γ := I.geo` are fixed (they are DATA fields here; `hmkT` is a tie on `tm.mkT`: choose `tm.mkT := fun _ κ g => sr2lnktMk Z t κ g`), `hT hA hwA hwT` from `Λt_B4At`/`TLB4 _hwl`, `hbA hbT` from `sr2lnkre_FA_bs/_FT_bs` (stated for `sr2lnkreΛ`, NOT `Λt`: needs the `Λt` version), `N2`, program placement, times.
* `hprov`: `frame args (b2+i) = Flat.getD i 0` is argument-list indexing (`b2 = 1 + |REP args| + sizes of the 14 earlier stages`, `TP12FrOk`), needs `Light.frame` unfolding; not done. The `H.fr` fields `R0 R1 h15..h19 hprov hT` have the same shapes at `ex := TP13ExB`: the `BldRKMu` shrink applies verbatim (bounds do not mention `ex`), via `BldK_R0R1_gen`/`_h15_19_gen`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldRK_arith {M : ℕ} (hM : 2 ≤ M) :
    M ≤ 4 * M ^ 3 ∧ M * (M + 1) ≤ 4 * M ^ 3 ∧ M + M * (M + 1) ≤ 4 * M ^ 3 ∧
    (M + 1) * ((M + 1) * M) ≤ 4 * M ^ 3 ∧ M + (M + 1) * ((M + 1) * M) ≤ 4 * M ^ 3 ∧
    M + M ≤ 4 * M ^ 3 ∧ 1 ≤ 4 * M ^ 3 := by
  have h3 : M ^ 3 = M * M * M := by ring
  have h1 : 1 ≤ M * M * M := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul hM hM, Nat.mul_le_mul (Nat.mul_le_mul hM hM) hM]

structure Sr2lnkrtTuAsASMBldRKStgR (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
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

structure Sr2lnkrtTuAsASMBldRKWbR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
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
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))) ∈ Ds
  wd : ℕ → ℕ → ℕ
  T : ℕ → ℕ → Bool
  E' : ℕ → ℕ → Bool
  Pm : ℕ → ℕ → Bool
  vT : ℕ → ℕ → ℕ
  vE : ℕ → ℕ → ℕ
  vP : ℕ → ℕ → ℕ
  hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = (Q.dweV qf) (qf τ * z.nW + i)
  hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT
  hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE
  hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ, (Q.k1 qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP
  hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0
  hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0
  hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0
  hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm
  hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q => sr2lnkrtTuWbIR ((fun τ => decide (Q.bv qf τ = 1)) τ) (T τ q) (E' τ q) (Pm τ q) = true).card ≤ Cb
  hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ρ ≤ R
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.wV qf τ ρ j = sr2lnkrtTuWbVf Wn (fun τ => decide (Q.bv qf τ = 1)) T E' Pm wd τ ρ j
  htie1 : Q.tWb = (sr2lnkrtTuWbTf Wn Nn Wm Cb R tT tE tP)

structure Sr2lnkrtTuAsASMBldRKNbR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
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
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))) ∈ Ds
  wd : ℕ → ℕ → ℕ
  T : ℕ → ℕ → Bool
  E' : ℕ → ℕ → Bool
  Pm : ℕ → ℕ → Bool
  Rm : ℕ → ℕ → Bool
  vT : ℕ → ℕ → ℕ
  vE : ℕ → ℕ → ℕ
  vP : ℕ → ℕ → ℕ
  vR : ℕ → ℕ → ℕ
  hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = (Q.dweV qf) (qf τ * z.nW + i)
  hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT
  hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE
  hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ, (Q.k1 qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP
  hR0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if (fun τ => decide (Q.bv qf τ = 1)) τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eR env Nn (vR τ) tR
  hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0
  hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0
  hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0
  hRv : ∀ τ < z.nT, ∀ p < Nn, vR τ p = if Rm τ p then 1 else 0
  hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm
  hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q => sr2lnkrtTuNbIR ((fun τ => decide (Q.bv qf τ = 1)) τ) (T τ q) (E' τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb
  hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ρ ≤ R
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.nV qf τ ρ j = sr2lnkrtTuNbVf Wn (fun τ => decide (Q.bv qf τ = 1)) T E' Pm Rm wd τ ρ j
  htie1 : Q.tNb = (sr2lnkrtTuNbTf Wn Nn Wm Cb R tT tE tP tR)

structure Sr2lnkrtTuAsASMBldRKMu (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldRKStgR lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE0 rfl rfl rfl (R1.CD qf hv))
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkx W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkt W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm



/-- `KWb` from the shrunk `RKWbR`: `bb := (Q.bv qf = 1)` and the derived `hoff hxZ hκZ hlZ hdZ h1Z hbb`. -/
def Sr2lnkrtTuAsASMBldRKWbR.toK {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ} {qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (R : Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm)
    (hoff : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW)
    (hxZ : ∀ τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ τ, Q.κv qf τ ≤ Zb) (hlZ : ∀ τ, Q.lv qf τ ≤ Zb)
    (hdZ : ∀ τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW ≤ S) (h1Z : ∀ τ, Q.k1 qf τ ≤ Zb) (hbq : ∀ τ, Q.bv qf τ ≤ 1) :
    Sr2lnkrtTuAsASMBldKWb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  Wn := R.Wn
  Nn := R.Nn
  Cb := R.Cb
  R := R.R
  M := R.M
  tT := R.tT
  tE := R.tE
  tP := R.tP
  Wm := R.Wm
  N2 := R.N2
  hMd1 := R.hMd1
  eT := R.eT
  eE := R.eE
  eP := R.eP
  hoff := hoff
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  bb := fun τ => decide (Q.bv qf τ = 1)
  wd := R.wd
  T := R.T
  E' := R.E'
  Pm := R.Pm
  vT := R.vT
  vE := R.vE
  vP := R.vP
  hxZ := hxZ
  hκZ := hκZ
  hlZ := hlZ
  hdZ := hdZ
  h1Z := h1Z
  hwdv := R.hwdv
  hT0 := R.hT0
  hE0 := R.hE0
  hP6 := R.hP6
  hTv := R.hTv
  hEv := R.hEv
  hPv := R.hPv
  hwm := R.hwm
  hCb := R.hCb
  hρ := R.hρ
  hbb := funext fun τ => by
    have := hbq τ
    by_cases h : Q.bv qf τ = 1 <;> simp [h] <;> omega
  htie0 := R.htie0
  htie1 := R.htie1

/-- `KNb` from the shrunk `RKNbR`: `bb := (Q.bv qf = 1)` and the derived `hoff hxZ hκZ hlZ hdZ h1Z hbb`. -/
def Sr2lnkrtTuAsASMBldRKNbR.toK {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ} {qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (R : Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm)
    (hoff : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN)
    (hxZ : ∀ τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ τ, Q.κv qf τ ≤ Zb) (hlZ : ∀ τ, Q.lv qf τ ≤ Zb)
    (hdZ : ∀ τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW ≤ S) (h1Z : ∀ τ, Q.k1 qf τ ≤ Zb) (hbq : ∀ τ, Q.bv qf τ ≤ 1) :
    Sr2lnkrtTuAsASMBldKNb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  Wn := R.Wn
  Nn := R.Nn
  Cb := R.Cb
  R := R.R
  M := R.M
  tT := R.tT
  tE := R.tE
  tP := R.tP
  tR := R.tR
  Wm := R.Wm
  N2 := R.N2
  hMd1 := R.hMd1
  eT := R.eT
  eE := R.eE
  eP := R.eP
  eR := R.eR
  hoff := hoff
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  bb := fun τ => decide (Q.bv qf τ = 1)
  wd := R.wd
  T := R.T
  E' := R.E'
  Pm := R.Pm
  Rm := R.Rm
  vT := R.vT
  vE := R.vE
  vP := R.vP
  vR := R.vR
  hxZ := hxZ
  hκZ := hκZ
  hlZ := hlZ
  hdZ := hdZ
  h1Z := h1Z
  hwdv := R.hwdv
  hT0 := R.hT0
  hE0 := R.hE0
  hP6 := R.hP6
  hR0 := R.hR0
  hTv := R.hTv
  hEv := R.hEv
  hPv := R.hPv
  hRv := R.hRv
  hwm := R.hwm
  hCb := R.hCb
  hρ := R.hρ
  hbb := funext fun τ => by
    have := hbq τ
    by_cases h : Q.bv qf τ = 1 <;> simp [h] <;> omega
  htie0 := R.htie0
  htie1 := R.htie1

section conv
variable {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}

/-- `KStg` from the shrunk residual and the nine DERIVED bound facts. -/
def Sr2lnkrtTuAsASMBldRKStgR.toK (R : Sr2lnkrtTuAsASMBldRKStgR lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks)
    (hxZ : ∀ qf τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ qf τ, Q.κv qf τ ≤ Zb) (hbZ : ∀ qf τ, Q.bv qf τ ≤ Zb)
    (hlZ : ∀ qf τ, Q.lv qf τ ≤ Zb) (h1Z : ∀ qf τ, Q.k1 qf τ ≤ Zb)
    (hcrZ : ∀ j, Q.cr j ≤ Zb) (hcnZ : ∀ j, Q.cn j ≤ Zb) (hcjZ : ∀ j, Q.cj j ≤ Zb)
    (hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (z.nT + 1) ≤ Zb) (hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (z.nT + 1) ≤ Zb)
    (hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (z.nT + 1) ≤ Zb) :
    Sr2lnkrtTuAsASMBldKStg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks where
  CD := R.CD
  hcx := R.hcx
  hck := R.hck
  hcb := R.hcb
  hcl := R.hcl
  hc1 := R.hc1
  hxZ := fun qf _ => hxZ qf
  hκZ := fun qf _ => hκZ qf
  hbZ := fun qf _ => hbZ qf
  hlZ := fun qf _ => hlZ qf
  h1Z := fun qf _ => h1Z qf
  hbR := R.hbR
  hbN := R.hbN
  hbJ := R.hbJ
  hcrZ := hcrZ
  hcnZ := hcnZ
  hcjZ := hcjZ
  hsR := hsR
  hsN := hsN
  hsJ := hsJ

/-- `BldKMu` from the shrunk `BldRKMu` and the derived bounds. -/
def Sr2lnkrtTuAsASMBldRKMu.toKMu {hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E}
    (K : Sr2lnkrtTuAsASMBldRKMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm hE0)
    (hxZ : ∀ qf τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ qf τ, Q.κv qf τ ≤ Zb) (hbZ : ∀ qf τ, Q.bv qf τ ≤ Zb)
    (hlZ : ∀ qf τ, Q.lv qf τ ≤ Zb) (h1Z : ∀ qf τ, Q.k1 qf τ ≤ Zb)
    (hcrZ : ∀ j, Q.cr j ≤ Zb) (hcnZ : ∀ j, Q.cn j ≤ Zb) (hcjZ : ∀ j, Q.cj j ≤ Zb)
    (hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (z.nT + 1) ≤ Zb) (hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (z.nT + 1) ≤ Zb)
    (hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (z.nT + 1) ≤ Zb)
    (hoffW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW) (hoffN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN)
    (hdZ : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW ≤ S)
    (hbq : ∀ qf τ, Q.bv qf τ ≤ 1) :
    Sr2lnkrtTuAsASMBldKMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm hE0 where
  R1 := K.R1.toK hxZ hκZ hbZ hlZ h1Z hcrZ hcnZ hcjZ hsR hsN hsJ
  R0 := K.R0
  k15 := K.k15
  k16 := fun qf hv => (K.k16 qf hv).toK hoffW (hxZ qf) (hκZ qf) (hlZ qf) (hdZ qf hv) (h1Z qf) (hbq qf)
  k17 := fun qf hv => (K.k17 qf hv).toK hoffN (hxZ qf) (hκZ qf) (hlZ qf) (hdZ qf hv) (h1Z qf) (hbq qf)
  k18 := K.k18
  k19 := K.k19

end conv

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldRK_M2 (H : I.Ok) (hnc : 0 < nc) : 2 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have hN := H.hNall.2.1
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ I.N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  exact hN2.trans (Nat.le_self_pow (by unfold sr2lnkrtTuAsTSK; omega) _)

theorem bldRK_R (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have hN := H.hNall.2.1
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN1 : 1 ≤ I.N := le_trans Nat.one_le_two_pow hN
  have h1 := sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le hN H.pre.dom
  exact h1.trans (Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega))

/-- Fine bounds of the three label columns, at `M = N ^ TSK`. -/
theorem bldRK_colsM (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE : ℕ) :
    (∀ j, I.label.cR j ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) * ((I.N ^ sr2lnkrtTuAsTSK L nc om η) + 1)) ∧
    (∀ j, I.cn j ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η) ∧
    (∀ j, I.label.cJ j ≤ ((I.N ^ sr2lnkrtTuAsTSK L nc om η) + 1) * (((I.N ^ sr2lnkrtTuAsTSK L nc om η) + 1) * (I.N ^ sr2lnkrtTuAsTSK L nc om η))) := by
  have hR := bldRK_R H hnc hη
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hPv : I.fam.nPv ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := (H.nPv_eq hnc hη.le).trans_le F.znPv
  have hnR := F.znR
  have hnJ := F.znJ
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have h := sr2lnkrtTuAsB4_lab_cR I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnkreY hk hL nc om η I.N I.es I.φ)
      I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP hR j
    have : I.numR + 1 ≤ M + 1 := Nat.succ_le_succ hnR
    exact (h.trans (Nat.mul_le_mul_left _ this))
  · exact ((cn_le I j).trans hR)
  · have h := sr2lnkrtTuAsB4_lab_cJ I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnkreY hk hL nc om η I.N I.es I.φ)
      I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP hR j
    have h1 : I.numJ + 1 ≤ M + 1 := Nat.succ_le_succ hnJ
    have h2 : I.fam.nPv + 1 ≤ M + 1 := Nat.succ_le_succ hPv
    exact (h.trans (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)))

/-- The three label columns are bounded by `Zfront`, for every index. -/
theorem bldRK_cols (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE : ℕ) :
    (∀ j, I.label.cR j ≤ I.Zfront) ∧ (∀ j, I.cn j ≤ I.Zfront) ∧ (∀ j, I.label.cJ j ≤ I.Zfront) := by
  have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
  obtain ⟨c1, c2, c3⟩ := bldRK_colsM H hnc hη nE
  unfold Zfront
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
  exact ⟨fun j => (c1 j).trans hA.2.1, fun j => (c2 j).trans hA.1, fun j => (c3 j).trans hA.2.2.2.1⟩

/-- `hsR hsN hsJ` (prefix sums at `nT + 1`) for a decoder tied to the labels. -/
theorem bldRK_sums (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (hQ : BldGQTie I Q) :
    sr2lnkrtTuXpV Q.cr (fun _ => 1) ((I.shape nE).nT + 1) ≤ I.Zfront ∧
    sr2lnkrtTuXpV Q.cn (fun _ => 1) ((I.shape nE).nT + 1) ≤ I.Zfront ∧
    sr2lnkrtTuXpV Q.cj (fun _ => 1) ((I.shape nE).nT + 1) ≤ I.Zfront := by
  have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
  obtain ⟨c1, c2, c3⟩ := bldRK_colsM H hnc hη nE
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have eW : sr2lnkrtTuXpV Q.cr (fun _ => 1) ((I.shape nE).nT + 1) =
      (I.shape nE).totW + I.label.cR I.label.nT := by
    rw [hQ.cr]; change ∑ j ∈ Finset.range (I.label.nT + 1), I.label.cR j * 1 = _
    rw [Finset.sum_range_succ, Nat.mul_one]; rfl
  have eN : sr2lnkrtTuXpV Q.cn (fun _ => 1) ((I.shape nE).nT + 1) =
      (I.shape nE).totN + I.cn I.label.nT := by
    rw [hQ.cn]; change ∑ j ∈ Finset.range (I.label.nT + 1), I.cn j * 1 = _
    rw [Finset.sum_range_succ, Nat.mul_one]; rfl
  have eJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) ((I.shape nE).nT + 1) =
      (I.shape nE).totJ + I.label.cJ I.label.nT := by
    rw [hQ.cj]; change ∑ j ∈ Finset.range (I.label.nT + 1), I.label.cJ j * 1 = _
    rw [Finset.sum_range_succ, Nat.mul_one]; rfl
  have hW := F.zW
  have hN := F.zN
  have hJ := F.zJ
  have a1 := c1 I.label.nT
  have a2 := c2 I.label.nT
  have a3 := c3 I.label.nT
  rw [eW, eN, eJ]
  unfold Zfront
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
  exact ⟨by nlinarith [hA.2.2.1], by nlinarith [hA.2.2.2.2.1], by nlinarith [hA.2.2.2.2.1]⟩

/-- `hxZ hκZ hbZ hlZ h1Z` for the canonical decoder (`xv κv bv lv k1` of `bldG_Q0d I (bldH_canon ..) sz` are the `TLB*` columns). -/
theorem bldRK_dec (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (Q : Sr2lnkrtTuAsTLFDat)
    (hQ : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) :
    (∀ qf τ, Q.xv qf τ ≤ I.Zfront) ∧ (∀ qf τ, Q.κv qf τ ≤ I.Zfront) ∧ (∀ qf τ, Q.bv qf τ ≤ I.Zfront) ∧
    (∀ qf τ, Q.lv qf τ ≤ I.Zfront) ∧ (∀ qf τ, Q.k1 qf τ ≤ I.Zfront) := by
  have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hTg : I.split.nTag I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znTg
  have hFa : I.split.nFam I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znF
  subst hQ
  unfold Zfront
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
  refine ⟨fun qf τ => ?_, fun qf τ => ?_, fun qf τ => ?_, fun qf τ => ?_, fun qf τ => ?_⟩
  · exact (((sr2lnkrtTuAsTLD_hxT (I.split) (I.steps) (lst := bldH_lst I U (H.nPv_eq hnc hη.le)) (qf := qf) rfl τ).le).trans hTg).trans hA.1
  · exact (((sr2lnkrtTuAsTLD_hκF (I.split) (I.steps) (lst := bldH_lst I U (H.nPv_eq hnc hη.le)) (qf := qf) rfl τ).le).trans hFa).trans hA.1
  · exact (sr2lnkrtTuAsTLD_hbb (I.split) (I.steps) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf τ).trans
      (by have := hA.2.2.2.2.2.2; omega)
  · exact (((sr2lnkrtTuAsTLD_hlT (I.split) (I.steps) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf rfl τ).le).trans hTg).trans hA.1
  · exact (((sr2lnkrtTuAsTLD_hk1F (I.split) (I.steps) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf rfl τ).le).trans hFa).trans hA.1

/-- **ONE residual for `R0 R1 h15..h19`** (shrunk `BldRPKRes`). -/
structure BldRKRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldRKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


theorem bldRK_bb (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (Q : Sr2lnkrtTuAsTLFDat)
    (hQ : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) : ∀ qf τ, Q.bv qf τ ≤ 1 := by
  subst hQ
  intro qf τ
  exact sr2lnkrtTuAsTLD_hbb (I.split) (I.steps) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf τ

/-- `hdZ` of the `WB/NB` stages: the donor pointer `DWE + qf τ * nW` is an address `≤ lim.space`. -/
theorem bldRK_hdZ (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (U : I.EdgeData μ' CLS nE nT) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ τ,
      sr2lnkrtTuLayDWE I.B0 (I.shape nE) + qf τ * (I.shape nE).nW ≤ I.lim.space := by
  intro qf hv τ
  have hq : qf τ ≤ nE := by
    by_cases h : τ < (I.shape nE).nT
    · exact (hv.1 τ h).1.le
    · rw [hv.2 τ (by omega)]; exact Nat.zero_le _
  have hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB :=
    S0.hEge.trans (S0.hlay.2.le.trans (by unfold EDG; omega))
  have hWB := (sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)).2.2.2.2.2.2.2.2.2.2.2.1
  have e : sr2lnkrtTuLayWB I.B0 (I.shape nE) = sr2lnkrtTuLayDWE I.B0 (I.shape nE) + nE * (I.shape nE).nW + (5 * (I.shape nE).nT + 2) := rfl
  have h1 : qf τ * (I.shape nE).nW ≤ nE * (I.shape nE).nW := Nat.mul_le_mul_right _ hq
  have h2 := H.hlim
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


/-! # BLDRK b: `R1.CD` (`TLFColD`) and the edge atoms of `KDwe` from the loaded edge table

Prefix `bldRK_`. Agent BLDRK. Pattern of `bldRPG_hed`: cells `< PB <= Scr` and outside `[Ph, Ph+np)` agree between `μ1` and `I.mem μ'` (`RPGMfr`).
| item | producer | status |
|---|---|---|
| `bldRK_colSrc` (`Sr2lnkrtTuColSrc PB B0 E μ1 h qf jf af a1f`, `jf i = (xq (qf i)).2.1`, `af i = (xq (qf i)).2.2.2`, `a1f i = π (xq (qf i)).2.1`) | `U.i_hLst` cells `EDG+1+5q+{1,3}`, `Loaded.i_hPoolIn`, `RPGMfr` agreement, `ChAE ≤ liveEnd < EDG`, `TUP ≤ B0` | DERIVED |
| `KDwe.hvfZ/hjfZ/ha1Z` | `vf jf a1f` are data fields tied to the residual `hmem` (Nx hypothesis), so they cannot be shrunk without also fixing and proving `hmem` | RESIDUAL (not done; nothing false) |
| `BldRKStgR2`/`BldRKMu2`/`BldRKRes2` (R1 without `CD`) and `bldRK_toRK : BldRKRes2 -> BldRKRes` | `bldRK_CD` | DERIVED, R1 residual 9 -> 8 |
| `bldRK_CD : TLFColD` (adds `jf af a1f ≤ Zb`: `numJ, PA ≤ M`) | `frontAt` | DERIVED |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light
structure Sr2lnkrtTuAsASMBldRKStgR2 (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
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


def Sr2lnkrtTuAsASMBldRKStgR2.toR {lim : Limits} {S Zb PB D B0 EE : ℕ} {μ0 : ℕ → ℤ} {zz : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
    {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf}
    (R : Sr2lnkrtTuAsASMBldRKStgR2 lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD) :
    Sr2lnkrtTuAsASMBldRKStgR lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks where
  CD := CD
  hcx := R.hcx
  hck := R.hck
  hcb := R.hcb
  hcl := R.hcl
  hc1 := R.hc1
  hbR := R.hbR
  hbN := R.hbN
  hbJ := R.hbJ

structure Sr2lnkrtTuAsASMBldRKMu2 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldRKStgR2 lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD
  R0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE0 rfl rfl rfl (CD qf hv))
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkx W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkt W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm
def Sr2lnkrtTuAsASMBldRKMu2.toMu {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    {CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf}
    {hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E}
    (K : Sr2lnkrtTuAsASMBldRKMu2 W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm CD hE0) :
    Sr2lnkrtTuAsASMBldRKMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm hE0 where
  R1 := K.R1.toR
  R0 := K.R0
  k15 := K.k15
  k16 := K.k16
  k17 := K.k17
  k18 := K.k18
  k19 := K.k19

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

def rkJf (U : I.EdgeData μ' CLS nE nT) (qf : ℕ → ℕ) (i : ℕ) : ℕ := (U.xq (qf i)).2.1.val
def rkAf (U : I.EdgeData μ' CLS nE nT) (qf : ℕ → ℕ) (i : ℕ) : ℕ := (U.xq (qf i)).2.2.2.val
def rkA1 (U : I.EdgeData μ' CLS nE nT) (qf : ℕ → ℕ) (i : ℕ) : ℕ := (I.π (U.xq (qf i)).2.1).val

theorem bldRK_ag {μ1 : ℕ → ℤ} (hm : I.RPGMfr μ' μ1) : ∀ a < I.PB, μ1 a = I.mem μ' a := by
  intro a ha
  have hS : I.PB ≤ I.scr := Nat.le_add_right _ _
  exact hm.1 a (.inl (ha.trans_le hS)) (fun h => by have := h.1; have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl; omega)

theorem bldRK_colSrc (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (qf : ℕ → ℕ)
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
    rw [e, bldRK_ag hm _ (by have := hcell i hi 1 (by omega); omega)]
    have := (U.i_hLst.2.2.2 (qf i) (hq' i hi)).2.1
    rw [this, hx i hi]; rfl
  · have e : h.EDGE + (qf i * 5 + 4) = I.EDG + 1 + 5 * qf i + 3 := by rw [h2]; omega
    rw [e, bldRK_ag hm _ (by have := hcell i hi 3 (by omega); omega)]
    have := (U.i_hLst.2.2.2 (qf i) (hq' i hi)).2.2.2.1
    rw [this, hx i hi]; rfl
  · rw [h3, bldRK_ag hm _ (by have := hpool i hi; omega)]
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

/-- **`R1.CD`**: the column data (`TLFColD`) of the representative edges, from the loaded edge table. -/
def bldRK_CD (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (qf : ℕ → ℕ)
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
  src := bldRK_colSrc B H S0 U μ1 hm qf hv h1 h2 h3

structure BldRKRes2 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRK c: `Λt` versions of `FA_bs/FT_bs` and the `hbA hbT` atoms of `KMkx/KMkt`

`Sr2lnkrexrF.bs Λ t Kc ks = sr2lnklBs t Λ.G Kc F.nk (sr2lnklR ks F.w)` reads `Λ` only through `Λ.G`, so every `Λ` with `Λ.G = (sr2lnkreΛ L).G`
(in particular `sr2lnkrtTuAsASMΛt L`, `Dt.Λ` under the tie `hΛ`) gives the same list.
| item | status |
|---|---|
| `rk_FA_bs_G`, `rk_FT_bs_G`, `rk_FA_bs_Λt`, `rk_FT_bs_Λt` | DERIVED (`Λ.G` congruence) |
| `rk_hbA`, `rk_hbT` (the `KMkt.hbA/hbT` statements at `Γ := geo`, `Y := split`, `FA := sr2lnkreFA`, `FT := sr2lnkreFT`) | DERIVED, hypotheses `Λ.G = L.nb`-form `hG`, `ks = geo.ks`, `Kc = geo.Kc` (ties to be supplied: `Dt.ks = I.geo.ks`) |
| `BldRKMktR` / `BldRKMkxR` (+ `.toK`) | `KMkt` 31 -> 20 fields; `KMkx` 26 -> 22 fields (ent Γ Y FT FA become parameters) | DERIVED |
| `BldRKMu3`, `BldRKRes3`, `bldRK_toRK2 : Res3 -> Res2` | `hbA hbT hT hA hmkT hmkX` (KMkt) and `hmkX` (KMkx) via `rk_hbA/hbT`, `hQc`, canonical `mkX` | DERIVED under ties `Dt.Λ.G = L.nb`, `Dt.ks = I.geo.ks`, `∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g` |
| residual `KMkt` (20): `fp q iDiv iPow iLog wm X hwA hwT hmk hxX hp hfp hq hdiv hpow hlog hbe N2 htie0` | program placement / width bounds / time tie | RESIDUAL |
| residual `KMkx` (22): `fp q iDiv iPow iLog hZ FT FF FI wm X HF hKc hp hfp hq hdiv hpow hlog hbe N2 htie0` (no canonical `FI`) | | RESIDUAL |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light
section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem rk_FA_bs_G (Λ : Sr2lnkrexrL) (hG : Λ.G = (sr2lnkreΛ L).G) (t Kc : ℕ) (ks : ℕ → ℕ) :
    (sr2lnkreFA L nc).bs Λ t Kc ks = (sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks := by
  unfold Sr2lnkrexrF.bs; rw [hG]

theorem rk_FT_bs_G (Λ : Sr2lnkrexrL) (hG : Λ.G = (sr2lnkreΛ L).G) (t Kc : ℕ) (ks : ℕ → ℕ) :
    (sr2lnkreFT L nc).bs Λ t Kc ks = (sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks := by
  unfold Sr2lnkrexrF.bs; rw [hG]



/-- `KMkt.hbA` at the canonical `Γ`, `FA`, for any `Λ` with the right `G`, `ks = Γ.ks`, `Kc = Γ.Kc`. -/
theorem rk_hbA (Λ : Sr2lnkrexrL) (hG : Λ.G = (sr2lnkreΛ L).G) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks) :
    (sr2lnkreFA L nc).bs Λ t Kc ks =
      sr2lnkrtEdStBA (Γ := sr2lnkreΓ hk hL nc om η N es) t := by
  subst hKc hks
  rw [rk_FA_bs_G (nc := nc) Λ hG, sr2lnkre_FA_bs hk hL nc om η N es t]

theorem rk_hbT (Λ : Sr2lnkrexrL) (hG : Λ.G = (sr2lnkreΛ L).G) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks) :
    (sr2lnkreFT L nc).bs Λ t Kc ks =
      sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnkreΓ hk hL nc om η N es).Kc 2
        (sr2lnkreZ hk hL nc om η N es).rT := by
  subst hKc hks
  rw [rk_FT_bs_G (nc := nc) Λ hG, sr2lnkre_FT_bs hk hL nc om η N es t]

end

structure Sr2lnkrtTuAsASMBldRKMktR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FT FA : Sr2lnkrexrF) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  wm : ℕ
  X : ℕ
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
  htie0 : Q.tMkt = (200 + sr2lnkrtEdTtLT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) FA.wl.length FT.wl.length wm X (FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod (FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod)

structure Sr2lnkrtTuAsASMBldRKMkxR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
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
  htie0 : Q.tMkx = (sr2lnkrtTuChAMkxT X (sr2lnkretxT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length FI.wl.length wm (sr2lnkretxBF Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod X))

section conv
variable {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ} {qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} 

def Sr2lnkrtTuAsASMBldRKMktR.toK {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ} {FT FA : Sr2lnkrexrF}
    (R : Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm ent Γ Y FT FA)
    (hbA : FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks = sr2lnkrtEdStBA (Γ := Γ) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t)
    (hbT : FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks = sr2lnklBs (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (hmkT : ∀ κ g, (Q.mkT qf) κ g = sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g)
    (hmkX : ∀ κ g, (Q.mkX qf) κ g = Y.tagIx (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g)) :
    Sr2lnkrtTuAsASMBldKMkt W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  ent := ent
  Γ := Γ
  Y := Y
  FT := FT
  FA := FA
  hbA := hbA
  hbT := hbT
  hT := hT
  hA := hA
  hmkT := hmkT
  hmkX := hmkX
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  wm := R.wm
  X := R.X
  hwA := R.hwA
  hwT := R.hwT
  hmk := R.hmk
  hxX := R.hxX
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  N2 := R.N2
  htie0 := R.htie0

def Sr2lnkrtTuAsASMBldRKMkxR.toK {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (R : Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm ent Γ Y)
    (hmkX : ∀ κ g, (Q.mkX qf) κ g = Y.tagIx (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g)) :
    Sr2lnkrtTuAsASMBldKMkx W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  ent := ent
  Γ := Γ
  Y := Y
  hmkX := hmkX
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  hZ := R.hZ
  FT := R.FT
  FF := R.FF
  FI := R.FI
  wm := R.wm
  X := R.X
  HF := R.HF
  hKc := R.hKc
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  N2 := R.N2
  htie0 := R.htie0

end conv

structure Sr2lnkrtTuAsASMBldRKMu3 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldRKStgR2 lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD
  R0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE0 rfl rfl rfl (CD qf hv))
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm ent Γ Y
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm ent Γ Y FTa FAa

def Sr2lnkrtTuAsASMBldRKMu3.toMu2 {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ} {FTa FAa : Sr2lnkrexrF} {CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf} {hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E} 
    (K : Sr2lnkrtTuAsASMBldRKMu3 W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0)
    (hbA : FAa.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hbT : FTa.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FTa.nk = 2) (hA : FAa.nk = 5)
    (hmkT : ∀ qf, ∀ κ g, (Q.mkT qf) κ g = sr2lnktMk Y t κ g)
    (hmkX : ∀ qf, ∀ κ g, (Q.mkX qf) κ g = Y.tagIx t (sr2lnktMk Y t κ g)) :
    Sr2lnkrtTuAsASMBldRKMu2 W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm CD hE0 where
  R1 := K.R1
  R0 := K.R0
  k15 := K.k15
  k16 := K.k16
  k17 := K.k17
  k18 := fun qf hv => (K.k18 qf hv).toK (hmkX qf)
  k19 := fun qf hv => (K.k19 qf hv).toK hbA hbT hT hA (hmkT qf) (hmkX qf)

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldRKRes3 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu3 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRY a: canonical `KMkx/KMkt` (22/20 fields -> 15/14 fields)

Prefix `Sr2lnkrtTuAsASMBldRY..`. Agent BLDRY, 2026-12-24. Backups `/tmp/asmBLDRYbak/`.
The primed structures `BldRYMkxR`/`BldRYMktR` are parameterised by the canonical instance `(hk hL nc om η N es)` (`ent := sr2lnksEnt L (sr2lnkpN L nc) nc η N es`,
`Γ := sr2lnkreΓ`, `Y := sr2lnkreZ`, `FT FF FA := sr2lnkreFT/FF/FA`, `FI := sr2lnkrpdFI` (`sr2lnkreFI` does not exist; `sr2lnkrpdFI` is the one used by `sr2lnkrpd_bundle`)).
| field | `KMkx` (`BldRKMkxR`, 22) | `KMkt` (`BldRKMktR`, 20) |
|---|---|---|
| `ent Γ Y` | canonical | canonical |
| `hZ` | `sr2lnkt_split_hZ` | (not a field) |
| `FT FF FI` / `FT FA` | canonical | canonical |
| `wm` | `sr2lnkreWm L nc` | `sr2lnkreWm L nc` |
| `HF : Sr2lnkretxH` | DERIVED from `hG : Λ.G = (sr2lnkreΛ L).G` (`Λt` satisfies it by `rfl`), `hks : ks = Γ.ks`, `sr2lnkreFT_w/FF_w/rpdFI_w/_le` (PeBd pattern) | -- |
| `hKc : GXHx.Kc = Γ.Kc` | tie (`rfl` when `Kc := I.geo.Kc`) taken as hypothesis `hKc` of `.toR` | -- |
| `hwA hwT` | -- | DERIVED (`sr2lnkreFA_le`, `sr2lnkreFT_le`) |
| `hmk` | -- | DERIVED (`sr2lnkretg_tag_mk` with `hZ`) |
| `X`, `hxX` | `X` stays a RESIDUAL choice (`nF*nI <= X` is inside `N2`) | `X := nTag t` canonical, `hxX` DERIVED (`sr2lnkec_tagIx_lt`); then `N2` must prove `X <= S + 4000 Zb` for `X = nTag t` (Tight counts) |
| `fp q iDiv iPow iLog hp hfp hq hdiv hpow hlog hbe` | RESIDUAL (program placement, no producer) | RESIDUAL |
| `N2 htie0` | RESIDUAL (numerics / time tie) | RESIDUAL |
Counts: KMkx 22 -> 15 fields (`fp q iDiv iPow iLog X hp hfp hq hdiv hpow hlog hbe N2 htie0`); KMkt 20 -> 14 (`fp q iDiv iPow iLog hp hfp hq hdiv hpow hlog hbe N2 htie0`; X canonical).
`.toR` convert back to `BldRKMkxR`/`BldRKMktR` (hence by `.toK` to `BldKMkx/Mkt`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section
structure Sr2lnkrtTuAsASMBldRYMkxR {SS : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK SS L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  X : ℕ
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∈ Ds
  N2 : Sr2lnkrtTuFNumX W S Zb nF z.nI X (sr2lnkretxM ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2) (sr2lnkreΓ hk hL nc om η N es).Kc Λ.G (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length (sr2lnkreWm L nc) (sr2lnkretxBT (sr2lnkreZ hk hL nc om η N es) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBF (sr2lnkreZ hk hL nc om η N es) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI (sr2lnkreZ hk hL nc om η N es) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod X)
  htie0 : Q.tMkx = (sr2lnkrtTuChAMkxT X (sr2lnkretxT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2) (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length (sr2lnkreWm L nc) (sr2lnkretxBF (sr2lnkreZ hk hL nc om η N es) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI (sr2lnkreZ hk hL nc om η N es) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod X))

structure Sr2lnkrtTuAsASMBldRYMktR {SS : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK SS L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∈ Ds
  N2 : Sr2lnkrtTuFNumT W S Zb ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t) (sr2lnkrtEdStM ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc Λ.G (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod ((sr2lnkreFT L nc).bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t))
  htie0 : Q.tMkt = (200 + sr2lnkrtEdTtLT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t) ((sr2lnkreFA L nc).bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod ((sr2lnkreFT L nc).bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod)
end

noncomputable section conv
variable {SS : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK SS L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}
  {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ} {qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}

theorem bldRY_HF (hG : Λ.G = (sr2lnkreΛ L).G) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks) :
    Sr2lnkretxH (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) Λ ks (sr2lnkreWm L nc) where
  G := hG.trans (sr2lnkre_G nc η N es)
  nT := rfl
  nF := rfl
  nI := rfl
  wT := fun g hg q hq => by
    have hg' : g < L.nb := by rw [hG] at hg; exact hg
    rw [sr2lnkreFT_w L nc hg' hq]; rfl
  wF := fun g hg q hq => by
    have hg' : g < L.nb := by rw [hG] at hg; exact hg
    rw [sr2lnkreFF_w L nc hg' hq]; rfl
  wI := fun g hg q hq => by
    have hg' : g < L.nb := by rw [hG] at hg; exact hg
    rw [sr2lnkrpdFI_w L nc hg' hq]; rfl
  ks := fun g _ => by rw [hks]
  mT := fun y hy => sr2lnkreFT_le nc hy
  mF := fun y hy => sr2lnkreFF_le nc hy
  mI := fun y hy => sr2lnkrpdFI_le L nc hy

def Sr2lnkrtTuAsASMBldRYMkxR.toR
    (R : Sr2lnkrtTuAsASMBldRYMkxR hk hL nc om η N es W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm)
    (hG : Λ.G = (sr2lnkreΛ L).G) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hKc : (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm
      (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) where
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  hZ := fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g
  FT := sr2lnkreFT L nc
  FF := sr2lnkreFF L nc
  FI := sr2lnkrpdFI L nc
  wm := sr2lnkreWm L nc
  X := R.X
  HF := bldRY_HF hG hks
  hKc := hKc
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  N2 := R.N2
  htie0 := R.htie0

def Sr2lnkrtTuAsASMBldRYMktR.toR
    (R : Sr2lnkrtTuAsASMBldRYMktR hk hL nc om η N es W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm) :
    Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm
      (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFA L nc) where
  fp := R.fp
  q := R.q
  iDiv := R.iDiv
  iPow := R.iPow
  iLog := R.iLog
  wm := sr2lnkreWm L nc
  X := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t
  hwA := fun y hy => sr2lnkreFA_le nc hy
  hwT := fun y hy => sr2lnkreFT_le nc hy
  hmk := fun i _ => sr2lnkretg_tag_mk (fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g) _ _
  hxX := fun i _ => (sr2lnkec_tagIx_lt _ _ _).le
  hp := R.hp
  hfp := R.hfp
  hq := R.hq
  hdiv := R.hdiv
  hpow := R.hpow
  hlog := R.hlog
  hbe := R.hbe
  N2 := R.N2
  htie0 := R.htie0

end conv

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


/-! # BLDRK d: the five column `Hcol` atoms `hcx hck hcb hcl hc1` from the design equations

Prefix `rk_`. Generic producers (hypotheses = design equations `sp.fx.b* = ..`, time ties `Q.t* = ..`, numeric atoms), via `sr2lnkrtTuPtSW_x/_l/_k/_b/_k1`.

TABLE (derived vs residual):
| item | status |
|---|---|
| `rk_hcol_x/_l/_k/_k1/_b` (generic, via `PtSW_*`) | DERIVED |
| `rk_vals` (`Q.xv κv lv k1 bv` at the canonical `bldG_Q0d`/`bldH_canon`, via `bH_castL/castPi` and `Sr2lcFam.pv` val = `π` val) | DERIVED |
| `rk_tx`, `rk_fx`, `rk_hbF`, `bldRK_hHY` (`tagIx/famIx` = `EncS` digit forms; `hbF`; `HY` table) | DERIVED |
| `bldRK_hcx/hck/hcb/hcl/hc1` | DERIVED from `BldRKDes` + `BldRKTimes` + `BldRKNum` |
| `BldRKStgR3` (R1 without `CD hcx..hc1`: 3 fields `hbR hbN hbJ`), `BldRKMu4`, `BldRKRes4`, `bldRK_toRK3 : Res4 -> Res3` | DERIVED plumbing |
| `BldRKDes L nc Λ fx` (5 equations `fx.bx bl bk bb bk1`), `rkFixFx` (canonical `fx`, `BldRKDes` by `rfl`) | DESIGN (BLDA must satisfy; program def: `rkFixFx` here, uniform in N) |
| `BldRKTimes I Λ ks Q` (5 time equalities `Q.tX tL tK tK1 tB`) | choose `sz.t* := expr` (then `rfl`) |
| `BldRKNum` (`hW hWf hW1`, word bounds) | RESIDUAL (3 atoms) |

FINDING (false field): `sr2lnkrtTuAsHFxOf` (AsH4, used by BLDA `fx`) has `bk bb bk1 := EdStFxE FT ..`; the family index `Z.famIx` is the `rF`-radix
encoding (`EdSvFx FF ..`, `sr2lnkrtTuNx_fx_eq`, `sr2lnkre_FF_bs`), so these three bodies must use `FF`; with `FT` (`rT`-radix) the value is a
different mixed-radix number whenever some `hi/yi > 0` (e.g. `nb = 1`, `tg=3, ch=2, hi=yi=1`: radices `(8,4)` vs `(4,2)`). `rkFixFx` is the corrected record.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light

theorem rk_hcol_x {lim : Limits} {PB D B0 S Zb : ℕ} {h : Sr2lnkrtTuHv} {nT : ℕ} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {body : Sr2lnkrexE} {val af a1f : ℕ → ℕ} {tq : ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ}
    (hbody : body = sr2lnkrtEdStTxE FT FA Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2))
    (htq : tq = sr2lnkrtEdStTxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ h.t h.Kc ks).prod + 600)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (haX : ∀ i < nT, af i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < nT, val i = sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (af i) (i' / 2 * 5 + i' % 2) % (FT.bs Λ h.t h.Kc ks).getD i' 1) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb h nT Λ ks body val tq af a1f := by
  subst hbody htq
  intro i hi ν q j a a1 B ha ha1 H0
  have e := sr2lnkrtTuHvL_len h 0 0 0
  have := sr2lnkrtTuPtSW_x (lim := lim) (PB := PB) (D := D) (H := B0) (n := nT) (hv := sr2lnkrtTuHvL h 0 0 0)
    hT hA af a1f val haX hwA hwT (by simpa using hW) hval i hi ν B ha ha1 H0
  rw [e] at this
  exact this


theorem rk_hcol_l
    {lim : Limits} {PB D B0 S Zb : ℕ} {h : Sr2lnkrtTuHv} {nT : ℕ} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {body : Sr2lnkrexE} {val af a1f : ℕ → ℕ} {tq : ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ}
    (hbody : body = sr2lnkrtEdStTxE FT FA Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3))
    (htq : tq = sr2lnkrtEdStTxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod + 600)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (ha1X : ∀ i < nT, a1f i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < nT, val i = sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) % (FT.bs Λ h.t h.Kc ks).getD i' 1) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb h nT Λ ks body val tq af a1f := by
  subst hbody htq
  intro i hi ν q j a a1 B ha ha1 H0
  have e := sr2lnkrtTuHvL_len h 0 0 0
  have := sr2lnkrtTuPtSW_l (lim := lim) (PB := PB) (D := D) (H := B0) (n := nT) (hv := sr2lnkrtTuHvL h 0 0 0)
    hT hA af a1f val ha1X hwA hwT (by simpa using hW) hval i hi ν B ha ha1 H0
  rw [e] at this
  exact this

theorem rk_hcol_k
    {lim : Limits} {PB D B0 S Zb : ℕ} {h : Sr2lnkrtTuHv} {nT : ℕ} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {body : Sr2lnkrexE} {val af a1f : ℕ → ℕ} {tq : ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ} {HY : List ℕ}
    (hbody : body = sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2))
    (htq : tq = sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod HY.length + 600)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (haX : ∀ i < nT, af i ≤ X)
    (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < nT, val i = sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (af i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ h.t h.Kc ks).getD i' 1) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb h nT Λ ks body val tq af a1f := by
  subst hbody htq
  intro i hi ν q j a a1 B ha ha1 H0
  have e := sr2lnkrtTuHvL_len h 0 0 0
  have := sr2lnkrtTuPtSW_k (lim := lim) (PB := PB) (D := D) (H := B0) (n := nT) (hv := sr2lnkrtTuHvL h 0 0 0)
    hT hA af a1f val haX hwA hwT hwY (by simpa using hW) hval i hi ν B ha ha1 H0
  rw [e] at this
  exact this

theorem rk_hcol_k1
    {lim : Limits} {PB D B0 S Zb : ℕ} {h : Sr2lnkrtTuHv} {nT : ℕ} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {body : Sr2lnkrexE} {val af a1f : ℕ → ℕ} {tq : ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ} {HY : List ℕ}
    (hbody : body = sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3))
    (htq : tq = sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod HY.length + 600)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (ha1X : ∀ i < nT, a1f i ≤ X)
    (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < nT, val i = sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ h.t h.Kc ks).getD i' 1) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb h nT Λ ks body val tq af a1f := by
  subst hbody htq
  intro i hi ν q j a a1 B ha ha1 H0
  have e := sr2lnkrtTuHvL_len h 0 0 0
  have := sr2lnkrtTuPtSW_k1 (lim := lim) (PB := PB) (D := D) (H := B0) (n := nT) (hv := sr2lnkrtTuHvL h 0 0 0)
    hT hA af a1f val ha1X hwA hwT hwY (by simpa using hW) hval i hi ν B ha ha1 H0
  rw [e] at this
  exact this

theorem rk_hcol_b
    {lim : Limits} {PB D B0 S Zb : ℕ} {h : Sr2lnkrtTuHv} {nT : ℕ} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {body : Sr2lnkrexE} {val af a1f : ℕ → ℕ} {tq : ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ} {HY : List ℕ}
    (hbody : body = .eq (sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)) (sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)) (.c 0) (.c 1))
    (htq : tq = 2 * sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod HY.length + 700)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (haX : ∀ i < nT, af i ≤ X) (ha1X : ∀ i < nT, a1f i ≤ X) (hW1 : (1 : ℤ) ≤ lim.word)
    (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < nT, val i = if (sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (af i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ h.t h.Kc ks).getD i' 1) =
        (sr2itEncS (FT.bs Λ h.t h.Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ h.t h.Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ h.t h.Kc ks).getD i' 1) then 0 else 1) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb h nT Λ ks body val tq af a1f := by
  subst hbody htq
  intro i hi ν q j a a1 B ha ha1 H0
  have e := sr2lnkrtTuHvL_len h 0 0 0
  have := sr2lnkrtTuPtSW_b (lim := lim) (PB := PB) (D := D) (H := B0) (n := nT) (hv := sr2lnkrtTuHvL h 0 0 0)
    hT hA af a1f val haX ha1X hwA hwT hwY (by simpa using hW) hW1 hval i hi ν B ha ha1 H0
  rw [e] at this
  exact this


section vals
theorem rk_castA {numR numJ n m : ℕ} (e : n = m) (l : List (Sr2lcEdge numR numJ n)) (k : ℕ) :
    (((bH_castL e l)[k]?).map fun x => x.2.2.2.val).getD 0 = ((l[k]?).map fun x => x.2.2.2.val).getD 0 := by
  subst e; rfl

theorem rk_castA1 {numR numJ n m : ℕ} (e : n = m) (π : Fin numJ → Fin n) (l : List (Sr2lcEdge numR numJ n)) (k : ℕ) :
    (((bH_castL e l)[k]?).map fun x => ((bH_castPi e π) x.2.1).val).getD 0 = ((l[k]?).map fun x => (π x.2.1).val).getD 0 := by
  subst e; rfl

theorem rk_tx (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hbT : FT.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT)
    (hbA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t) (a : ℕ) :
    Z.tagIx t a = sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
      incSplitDigit (FA.bs Λ t Kc ks) a (i' / 2 * 5 + i' % 2) % (FT.bs Λ t Kc ks).getD i' 1 :=
  (sr2lnkrtTuNx_tx_eq Z t hbT hbA a).symm

theorem rk_fx (FF FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t Kc : ℕ) (ks : ℕ → ℕ) (HY : List ℕ)
    (hK : Kc = Γ.Kc) (hG : Λ.G = sr2lnklG ent)
    (hbF : FF.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF)
    (hbA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hHY : ∀ g < sr2lnklG ent, HY.getD (g * 2) 0 = Z.hi g ∧ HY.getD (g * 2 + 1) 0 = Z.yi g) (a : ℕ) :
    Z.famIx t a = sr2itEncS (FF.bs Λ t Kc ks) fun i' =>
      incSplitDigit (FA.bs Λ t Kc ks) a (i' / 2 * 5 + i' % 2) /
        2 ^ HY.getD (i' / 2 / Kc % Λ.G * 2 + i' % 2) 0 % (FF.bs Λ t Kc ks).getD i' 1 :=
  (sr2lnkrtTuNx_fx_eq Z t hK hG hbF hbA hHY a).symm
end vals



theorem rk_hbF {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (Λ : Sr2lnkrexrL) (hG : Λ.G = (sr2lnkreΛ L).G) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks) :
    (sr2lnkreFF L nc).bs Λ t Kc ks =
      sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnkreΓ hk hL nc om η N es).Kc 2
        (sr2lnkreZ hk hL nc om η N es).rF := by
  subst hKc hks
  unfold Sr2lnkrexrF.bs; rw [hG]
  exact sr2lnkre_FF_bs hk hL nc om η N es t

section gen
structure Sr2lnkrtTuAsASMBldRKStgR3 (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
    (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf) : Type where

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

def Sr2lnkrtTuAsASMBldRKStgR3.toR2 {lim : Limits} {S Zb PB D B0 EE : ℕ} {μ0 : ℕ → ℤ} {zz : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf} 
    (R : Sr2lnkrtTuAsASMBldRKStgR3 lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD)
    (hcx : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX (CD qf hv).af (CD qf hv).a1f)
    (hck : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK (CD qf hv).af (CD qf hv).a1f)
    (hcb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB (CD qf hv).af (CD qf hv).a1f)
    (hcl : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL (CD qf hv).af (CD qf hv).a1f)
    (hc1 : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 (CD qf hv).af (CD qf hv).a1f)
    : Sr2lnkrtTuAsASMBldRKStgR2 lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD where
  hcx := hcx
  hck := hck
  hcb := hcb
  hcl := hcl
  hc1 := hc1
  hbR := R.hbR
  hbN := R.hbN
  hbJ := R.hbJ

structure Sr2lnkrtTuAsASMBldRKMu4 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldRKStgR3 lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD
  R0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE0 rfl rfl rfl (CD qf hv))
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm ent Γ Y
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm ent Γ Y FTa FAa


def Sr2lnkrtTuAsASMBldRKMu4.toMu3 {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ} {FTa FAa : Sr2lnkrexrF} {CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf} {hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E} 
    (K : Sr2lnkrtTuAsASMBldRKMu4 W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0)
    (hcx : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX (CD qf hv).af (CD qf hv).a1f)
    (hck : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK (CD qf hv).af (CD qf hv).a1f)
    (hcb : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB (CD qf hv).af (CD qf hv).a1f)
    (hcl : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL (CD qf hv).af (CD qf hv).a1f)
    (hc1 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 (CD qf hv).af (CD qf hv).a1f)
    : Sr2lnkrtTuAsASMBldRKMu3 W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0 where
  R1 := K.R1.toR2 hcx hck hcb hcl hc1
  R0 := K.R0
  k15 := K.k15
  k16 := K.k16
  k17 := K.k17
  k18 := K.k18
  k19 := K.k19

end gen

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The canonical decoder, with `bldRK` named `Q`: the five column values at a representative edge. -/
theorem rk_vals (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) (qf : ℕ → ℕ) (i : ℕ) (hq : qf i < nE) :
    Q.xv qf i = I.split.tagIx I.steps (rkAf U qf i) ∧
    Q.κv qf i = I.split.famIx I.steps (rkAf U qf i) ∧
    Q.lv qf i = I.split.tagIx I.steps (rkA1 U qf i) ∧
    Q.k1 qf i = I.split.famIx I.steps (rkA1 U qf i) ∧
    Q.bv qf i = (if I.split.famIx I.steps (rkAf U qf i) = I.split.famIx I.steps (rkA1 U qf i) then 0 else 1) := by
  have hl : U.lst[qf i]? = some (U.xq (qf i)) := U.i_hxq _ (hq.trans_le U.hlen.symm.le)
  have e := H.nPv_eq hnc hη.le
  have hA : sr2lnkrtTuAsTLBA (bldH_lst I U e) qf i = rkAf U qf i := by
    unfold sr2lnkrtTuAsTLBA bldH_lst; rw [rk_castA]; simp [hl, rkAf]
  have hA1 : sr2lnkrtTuAsTLBA1 (bldH_pi I e) (bldH_lst I U e) qf i = rkA1 U qf i := by
    unfold sr2lnkrtTuAsTLBA1 bldH_lst bldH_pi; rw [rk_castA1]; simp [hl, rkA1, Sr2lcFam.pv]
  subst hQc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show sr2lnkrtTuAsTLBXv _ _ _ _ _ = _
    unfold sr2lnkrtTuAsTLBXv; rw [hA] <;> rfl
  · show sr2lnkrtTuAsTLBKv _ _ _ _ _ = _
    unfold sr2lnkrtTuAsTLBKv; rw [hA] <;> rfl
  · show sr2lnkrtTuAsTLBLv _ _ _ _ _ _ = _
    unfold sr2lnkrtTuAsTLBLv; rw [hA1] <;> rfl
  · show sr2lnkrtTuAsTLBK1 _ _ _ _ _ _ = _
    unfold sr2lnkrtTuAsTLBK1; rw [hA1] <;> rfl
  · show sr2lnkrtTuAsTLBBv _ _ _ _ _ _ = _
    unfold sr2lnkrtTuAsTLBBv; rw [hA, hA1] <;> rfl

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- **The design equations** (canonical program, uniform in `N`: they mention only `L nc`, `Λ` and the layout constant `LayK`).
NOTE `bk bb bk1` use the family code `FF` (`rF`), not `FT`: `Z.famIx` is the `rF`-radix encoding (cf. `sr2lnkrtEdSvFx FF ..`, `sr2lnkrtTuNx_fx_eq`);
`sr2lnkrtTuAsHFxOf` (AsH4) with `FT` in those three bodies is NOT the family index. -/
structure BldRKDes (L : Sr2LaySpec) (nc : ℕ) (Λ : Sr2lnkrexrL) (fx : Sr2lnkrtTuAsHFx) : Prop where
  hx : fx.bx = sr2lnkrtEdStTxE (sr2lnkreFT L nc) (sr2lnkreFA L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)
  hl : fx.bl = sr2lnkrtEdStTxE (sr2lnkreFT L nc) (sr2lnkreFA L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)
  hk : fx.bk = sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)
  hb : fx.bb = .eq (sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2))
    (sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)) (.c 0) (.c 1)
  h1 : fx.bk1 = sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)



/-- Common derived facts for the column producers at a header `h` (`h.t = steps`, `h.Kc = geo.Kc`). -/
structure BldRKCtx (I : Sr2lnkrtTuAsASMCase A) (h : Sr2lnkrtTuHv) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) : Prop where
  ht : h.t = I.steps
  hK : h.Kc = I.geo.Kc
  hG : Λ.G = (sr2lnkreΛ L).G
  hks : ks = I.geo.ks

theorem bldRK_hHY (L : Sr2LaySpec) (nc : ℕ) {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Z.hi g = sr2lnkreHi L nc g ∧ Z.yi g = sr2lnkreYi L nc g) (hG : sr2lnklG ent = L.nb) :
    ∀ g < sr2lnklG ent, (sr2lnkreHY L nc).getD (g * 2) 0 = Z.hi g ∧ (sr2lnkreHY L nc).getD (g * 2 + 1) 0 = Z.yi g := by
  intro g hg
  rw [hG] at hg
  have h0 := sr2lnkreHY_get L nc (g := g) (q := 0) hg (by norm_num)
  have h1 := sr2lnkreHY_get L nc (g := g) (q := 1) hg (by norm_num)
  rw [if_pos rfl] at h0
  rw [if_neg (by norm_num)] at h1
  exact ⟨h0.trans (hZ g).1.symm, h1.trans (hZ g).2.symm⟩

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- **The five column `Hcol` atoms** (`hcx hck hcb hcl hc1`) at the canonical `Q` (`hQc`), from the design equations, the exact time ties and two word bounds.
`X := I.PA`, `wm := sr2lnkreWm L nc`, `FT FF FA HY := sr2lnkreFT/FF/FA/HY`. -/
theorem bldRK_hcx (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    {lim : Limits} {PB D B0 Sp Zb : ℕ} {h : Sr2lnkrtTuHv} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hc : BldRKCtx I h Λ ks)
    {fx : Sr2lnkrtTuAsHFx} (des : BldRKDes L nc Λ fx) (nTz : ℕ) (hnT : nTz = nT)
    (hnTle : ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ i < nTz, qf i < nE)
    (hwA : ∀ y ∈ (sr2lnkreFA L nc).wl, y ≤ sr2lnkreWm L nc)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).prod I.PA : ℕ) : ℤ) ≤ lim.word)
    (hWf : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ lim.word)
    (hW1 : (1 : ℤ) ≤ lim.word) (hxPA : ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA)
    (qf : ℕ → ℕ) (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (htX : Q.tX = sr2lnkrtEdStTxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod + 600) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 Sp Zb h nTz Λ ks fx.bx (Q.xv qf) Q.tX (rkAf U qf) (rkA1 U qf) := by
  have hbT := rk_hbT hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbA := rk_hbA hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  refine rk_hcol_x (FT := sr2lnkreFT L nc) (FA := sr2lnkreFA L nc) (X := I.PA) (wm := sr2lnkreWm L nc)
    des.hx htX rfl rfl ?_ hwA (fun y hy => sr2lnkreFT_le (L := L) (nc := nc) hy) hW ?_
  · intro i hi
    exact (hxPA (qf i)).1
  · intro i hi
    have := (rk_vals H U hnc hη tm sz hQc qf i (hnTle qf hv i (hnT ▸ hi) |>.trans_eq rfl)).1
    rw [this, ← hc.ht]
    exact rk_tx _ _ Λ I.split h.t h.Kc ks hbT hbA _


theorem bldRK_hcl (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    {lim : Limits} {PB D B0 Sp Zb : ℕ} {h : Sr2lnkrtTuHv} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hc : BldRKCtx I h Λ ks)
    {fx : Sr2lnkrtTuAsHFx} (des : BldRKDes L nc Λ fx) (nTz : ℕ) (hnT : nTz = nT)
    (hnTle : ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ i < nTz, qf i < nE)
    (hwA : ∀ y ∈ (sr2lnkreFA L nc).wl, y ≤ sr2lnkreWm L nc)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).prod I.PA : ℕ) : ℤ) ≤ lim.word)
    (hWf : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ lim.word)
    (hW1 : (1 : ℤ) ≤ lim.word) (hxPA : ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA)
    (qf : ℕ → ℕ) (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (htq : Q.tL = sr2lnkrtEdStTxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod + 600) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 Sp Zb h nTz Λ ks fx.bl (Q.lv qf) Q.tL (rkAf U qf) (rkA1 U qf) := by
  have hbT := rk_hbT hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbA := rk_hbA hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbF := rk_hbF hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hGe : Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := hc.hG.trans (sr2lnkre_G (L := L) nc η I.N I.es)
  have hHY := bldRK_hHY L nc I.split (fun g => ⟨rfl, rfl⟩) ((sr2lnkre_G (L := L) nc η I.N I.es).symm.trans (sr2lnkreΛ_G (L := L)))
  have hq : ∀ i < nTz, qf i < nE := hnTle qf hv
  have hFx : ∀ a, I.split.famIx h.t a = sr2itEncS ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) /
        2 ^ (sr2lnkreHY L nc).getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_fx _ _ Λ I.split h.t h.Kc ks _ (hc.hK.trans rfl) hGe hbF hbA hHY a
  have hTx : ∀ a, I.split.tagIx h.t a = sr2itEncS ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) % ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_tx _ _ Λ I.split h.t h.Kc ks hbT hbA a
  refine rk_hcol_l (FT := sr2lnkreFT L nc) (FA := sr2lnkreFA L nc) (X := I.PA) (wm := sr2lnkreWm L nc) des.hl htq rfl rfl ?_ hwA (fun y hy => sr2lnkreFT_le (L := L) (nc := nc) hy) hW ?_
  · intro i hi; exact (hxPA (qf i)).2
  · intro i hi
    rw [(rk_vals H U hnc hη tm sz hQc qf i (hq i (hnT ▸ hi))).2.2.1, ← hc.ht]
    exact hTx _
theorem bldRK_hck (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    {lim : Limits} {PB D B0 Sp Zb : ℕ} {h : Sr2lnkrtTuHv} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hc : BldRKCtx I h Λ ks)
    {fx : Sr2lnkrtTuAsHFx} (des : BldRKDes L nc Λ fx) (nTz : ℕ) (hnT : nTz = nT)
    (hnTle : ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ i < nTz, qf i < nE)
    (hwA : ∀ y ∈ (sr2lnkreFA L nc).wl, y ≤ sr2lnkreWm L nc)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).prod I.PA : ℕ) : ℤ) ≤ lim.word)
    (hWf : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ lim.word)
    (hW1 : (1 : ℤ) ≤ lim.word) (hxPA : ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA)
    (qf : ℕ → ℕ) (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (htq : Q.tK = sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod (sr2lnkreHY L nc).length + 600) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 Sp Zb h nTz Λ ks fx.bk (Q.κv qf) Q.tK (rkAf U qf) (rkA1 U qf) := by
  have hbT := rk_hbT hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbA := rk_hbA hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbF := rk_hbF hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hGe : Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := hc.hG.trans (sr2lnkre_G (L := L) nc η I.N I.es)
  have hHY := bldRK_hHY L nc I.split (fun g => ⟨rfl, rfl⟩) ((sr2lnkre_G (L := L) nc η I.N I.es).symm.trans (sr2lnkreΛ_G (L := L)))
  have hq : ∀ i < nTz, qf i < nE := hnTle qf hv
  have hFx : ∀ a, I.split.famIx h.t a = sr2itEncS ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) /
        2 ^ (sr2lnkreHY L nc).getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_fx _ _ Λ I.split h.t h.Kc ks _ (hc.hK.trans rfl) hGe hbF hbA hHY a
  have hTx : ∀ a, I.split.tagIx h.t a = sr2itEncS ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) % ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_tx _ _ Λ I.split h.t h.Kc ks hbT hbA a
  refine rk_hcol_k (FT := sr2lnkreFF L nc) (FA := sr2lnkreFA L nc) (HY := sr2lnkreHY L nc) (X := I.PA) (wm := sr2lnkreWm L nc) des.hk htq rfl rfl ?_ hwA (fun y hy => sr2lnkreFF_le (L := L) (nc := nc) hy) (fun y hy => sr2lnkreHY_le (L := L) (nc := nc) hy) hWf ?_
  · intro i hi; exact (hxPA (qf i)).1
  · intro i hi
    rw [(rk_vals H U hnc hη tm sz hQc qf i (hq i (hnT ▸ hi))).2.1, ← hc.ht]
    exact hFx _
theorem bldRK_hc1 (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    {lim : Limits} {PB D B0 Sp Zb : ℕ} {h : Sr2lnkrtTuHv} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hc : BldRKCtx I h Λ ks)
    {fx : Sr2lnkrtTuAsHFx} (des : BldRKDes L nc Λ fx) (nTz : ℕ) (hnT : nTz = nT)
    (hnTle : ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ i < nTz, qf i < nE)
    (hwA : ∀ y ∈ (sr2lnkreFA L nc).wl, y ≤ sr2lnkreWm L nc)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).prod I.PA : ℕ) : ℤ) ≤ lim.word)
    (hWf : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ lim.word)
    (hW1 : (1 : ℤ) ≤ lim.word) (hxPA : ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA)
    (qf : ℕ → ℕ) (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (htq : Q.tK1 = sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod (sr2lnkreHY L nc).length + 600) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 Sp Zb h nTz Λ ks fx.bk1 (Q.k1 qf) Q.tK1 (rkAf U qf) (rkA1 U qf) := by
  have hbT := rk_hbT hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbA := rk_hbA hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbF := rk_hbF hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hGe : Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := hc.hG.trans (sr2lnkre_G (L := L) nc η I.N I.es)
  have hHY := bldRK_hHY L nc I.split (fun g => ⟨rfl, rfl⟩) ((sr2lnkre_G (L := L) nc η I.N I.es).symm.trans (sr2lnkreΛ_G (L := L)))
  have hq : ∀ i < nTz, qf i < nE := hnTle qf hv
  have hFx : ∀ a, I.split.famIx h.t a = sr2itEncS ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) /
        2 ^ (sr2lnkreHY L nc).getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_fx _ _ Λ I.split h.t h.Kc ks _ (hc.hK.trans rfl) hGe hbF hbA hHY a
  have hTx : ∀ a, I.split.tagIx h.t a = sr2itEncS ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) % ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_tx _ _ Λ I.split h.t h.Kc ks hbT hbA a
  refine rk_hcol_k1 (FT := sr2lnkreFF L nc) (FA := sr2lnkreFA L nc) (HY := sr2lnkreHY L nc) (X := I.PA) (wm := sr2lnkreWm L nc) des.h1 htq rfl rfl ?_ hwA (fun y hy => sr2lnkreFF_le (L := L) (nc := nc) hy) (fun y hy => sr2lnkreHY_le (L := L) (nc := nc) hy) hWf ?_
  · intro i hi; exact (hxPA (qf i)).2
  · intro i hi
    rw [(rk_vals H U hnc hη tm sz hQc qf i (hq i (hnT ▸ hi))).2.2.2.1, ← hc.ht]
    exact hFx _
theorem bldRK_hcb (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) {Q : Sr2lnkrtTuAsTLFDat}
    (hQc : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    {lim : Limits} {PB D B0 Sp Zb : ℕ} {h : Sr2lnkrtTuHv} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hc : BldRKCtx I h Λ ks)
    {fx : Sr2lnkrtTuAsHFx} (des : BldRKDes L nc Λ fx) (nTz : ℕ) (hnT : nTz = nT)
    (hnTle : ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf → ∀ i < nTz, qf i < nE)
    (hwA : ∀ y ∈ (sr2lnkreFA L nc).wl, y ≤ sr2lnkreWm L nc)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).prod I.PA : ℕ) : ℤ) ≤ lim.word)
    (hWf : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ lim.word)
    (hW1 : (1 : ℤ) ≤ lim.word) (hxPA : ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA)
    (qf : ℕ → ℕ) (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (htq : Q.tB = 2 * sr2lnkrtEdStFxT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks).prod (sr2lnkreHY L nc).length + 700) :
    Sr2lnkrtTuAsTLFHcol lim PB D B0 Sp Zb h nTz Λ ks fx.bb (Q.bv qf) Q.tB (rkAf U qf) (rkA1 U qf) := by
  have hbT := rk_hbT hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbA := rk_hbA hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hbF := rk_hbF hk hL nc om η I.N I.es Λ hc.hG h.t h.Kc ks hc.hK hc.hks
  have hGe : Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := hc.hG.trans (sr2lnkre_G (L := L) nc η I.N I.es)
  have hHY := bldRK_hHY L nc I.split (fun g => ⟨rfl, rfl⟩) ((sr2lnkre_G (L := L) nc η I.N I.es).symm.trans (sr2lnkreΛ_G (L := L)))
  have hq : ∀ i < nTz, qf i < nE := hnTle qf hv
  have hFx : ∀ a, I.split.famIx h.t a = sr2itEncS ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) /
        2 ^ (sr2lnkreHY L nc).getD (i' / 2 / h.Kc % Λ.G * 2 + i' % 2) 0 % ((sr2lnkreFF L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_fx _ _ Λ I.split h.t h.Kc ks _ (hc.hK.trans rfl) hGe hbF hbA hHY a
  have hTx : ∀ a, I.split.tagIx h.t a = sr2itEncS ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks) fun i' =>
      incSplitDigit ((sr2lnkreFA L nc).bs Λ h.t h.Kc ks) a (i' / 2 * 5 + i' % 2) % ((sr2lnkreFT L nc).bs Λ h.t h.Kc ks).getD i' 1 :=
    fun a => rk_tx _ _ Λ I.split h.t h.Kc ks hbT hbA a
  refine rk_hcol_b (FT := sr2lnkreFF L nc) (FA := sr2lnkreFA L nc) (HY := sr2lnkreHY L nc) (X := I.PA) (wm := sr2lnkreWm L nc) des.hb htq rfl rfl ?_ ?_ hW1 hwA (fun y hy => sr2lnkreFF_le (L := L) (nc := nc) hy) (fun y hy => sr2lnkreHY_le (L := L) (nc := nc) hy) hWf ?_
  · intro i hi; exact (hxPA (qf i)).1
  · intro i hi; exact (hxPA (qf i)).2
  · intro i hi
    rw [(rk_vals H U hnc hη tm sz hQc qf i (hq i (hnT ▸ hi))).2.2.2.2, ← hc.ht, hFx, hFx]


/-- The header record of the stage atoms at `(P0 := RPGPh, D := RPGBnd)`. -/
def rkH (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR)
    (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)))

/-- Numeric atoms of the five columns (`X := I.PA`, `wm := sr2lnkreWm L nc`, `t := steps`, `Kc := geo.Kc`): the two word bounds and `1 <= word`. -/
structure BldRKNum (I : Sr2lnkrtTuAsASMCase A) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) : Prop where
  hW : ((16 * sr2lnkrtEdStM (I.steps * Λ.G * I.geo.Kc * 5) (I.steps * Λ.G * I.geo.Kc * 2) I.geo.Kc Λ.G I.steps (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod ((sr2lnkreFT L nc).bs Λ I.steps I.geo.Kc ks).prod I.PA : ℕ) : ℤ) ≤ I.lim.word
  hWf : ((16 * (sr2lnkrtEdStM (I.steps * Λ.G * I.geo.Kc * 5) (I.steps * Λ.G * I.geo.Kc * 2) I.geo.Kc Λ.G I.steps (sr2lnkreFA L nc).wl.length
      (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod ((sr2lnkreFF L nc).bs Λ I.steps I.geo.Kc ks).prod I.PA
        + (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ I.lim.word
  hW1 : (1 : ℤ) ≤ I.lim.word

/-- The exact time ties (`sz.t* := ...`): hypotheses on the canonical `Q0d` (they hold by `rfl` once `sz` is chosen so). -/
structure BldRKTimes (I : Sr2lnkrtTuAsASMCase A) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) : Prop where
  tX : Q.tX = sr2lnkrtEdStTxT (I.steps * Λ.G * I.geo.Kc * 2) (I.steps * Λ.G * I.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod + 600
  tL : Q.tL = sr2lnkrtEdStTxT (I.steps * Λ.G * I.geo.Kc * 2) (I.steps * Λ.G * I.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod + 600
  tK : Q.tK = sr2lnkrtEdStFxT (I.steps * Λ.G * I.geo.Kc * 2) (I.steps * Λ.G * I.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod (sr2lnkreHY L nc).length + 600
  tK1 : Q.tK1 = sr2lnkrtEdStFxT (I.steps * Λ.G * I.geo.Kc * 2) (I.steps * Λ.G * I.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod (sr2lnkreHY L nc).length + 600
  tB : Q.tB = 2 * sr2lnkrtEdStFxT (I.steps * Λ.G * I.geo.Kc * 2) (I.steps * Λ.G * I.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreWm L nc) I.PA ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod (sr2lnkreHY L nc).length + 700

theorem bldRK_hxPA (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ i, (U.xq i).2.2.2.val ≤ I.PA ∧ (I.π (U.xq i).2.1).val ≤ I.PA := by
  intro i
  have e := H.nPv_eq hnc hη.le
  have h1 := (U.xq i).2.2.2.isLt
  have h2 := (I.π (U.xq i).2.1).isLt
  have h3 := H.nP_lt_PA hnc hη.le
  have h1' : (U.xq i).2.2.2.val < I.PA := lt_of_lt_of_eq h1 e
  exact ⟨h1'.le, by omega⟩

structure BldRKRes4 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu4 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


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


/-! # BLDRM a: the six-column stages `hbR hbN hbJ` at the front (Q-level), reduction to the mask records

Prefix `bldRM_`. Agent BLDRM, 2026-12-24. Backups `/tmp/asmBLDRMbak/`.

## TABLE
| item | statement | status |
|---|---|---|
| `bldRM_hT0 hE0 hP6 hR0` | the front mask rules (`PfQ` at the 4- or 6-slot prefix `[xv, κv, bv, lv (, dw, k1)]`, stage count `m = z.nT`, `A = ChACR/CN/CJ`) from `Ctx.frame` + `ChAMkT/E/R.rule4/.rule6` + `NU5_pfq_congr` (ASMT6b pattern with `te := id`) | DERIVED from the records `NT NE NP NR` |
| `bldRM_cr` | `hbR` shape: `PfQ` of `ChACrB K N (NxAnd (NxQB (9+K) eT eE) eP)`, value `2^|T/E mask ∩ P| * (numR/PV+1)`, time `15 + NxCT N (40+tT+tE+tP+20) Cb X Y + 15` (`ChAS_crHb`) | DERIVED from records + numerics |
| `bldRM_cn bldRM_cj` | same for `hbN` (`2^|NS|`, `15 + ChACnT + 15`) and `hbJ` (`SL*(AO*2^|NS|)`, `15 + (ChACnT+100) + 15`) | DERIVED from records + `NR` |
RESIDUAL inputs (unavoidable, listed per theorem): records `ChAMkT NT NP`, `ChAMkE NE`, `ChAMkR NR` (numerics `hM0 hM1 hV hWD hdD hwl ..`), `Ctx` (R, F: CA atoms), count bound `hCb`, numerics `hW hX hY hP1 hNW hKx hNx`, and the two ties to the decoder `Q`:
value `Q.cr/cn/cj τ = ..` (semantic label tie: T6c `_hrs` + `sr2lnktLab`) and time `Q.tR/tN/tJ = ..`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

theorem bldRM_prefix (bv : ℕ → ℕ) (hbv : ∀ τ, bv τ ≤ 1) (xv κv lv dw k1 : ℕ → ℕ) :
    (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ]) =
      fun τ => [xv τ, κv τ, if decide (bv τ = 1) = true then 1 else 0, lv τ, dw τ, k1 τ] := by
  funext τ
  rw [sr2lnkrtTuAsASMT6_ind (hbv τ)]

theorem bldRM_prefix4 (bv : ℕ → ℕ) (hbv : ∀ τ, bv τ ≤ 1) (xv κv lv : ℕ → ℕ) :
    (fun τ => [xv τ, κv τ, bv τ, lv τ]) =
      fun τ => [xv τ, κv τ, if decide (bv τ = 1) = true then 1 else 0, lv τ] := by
  funext τ
  rw [sr2lnkrtTuAsASMT6_ind (hbv τ)]

theorem bldRM_mkV3_le (ks : ℕ → ℕ) (Wn G Kc p w0 w1 w2 : ℕ) : sr2lnkrtTuNxMkV3 ks Wn G Kc p w0 w1 w2 ≤ 1 := by
  unfold sr2lnkrtTuNxMkV3
  have a0 := Nat.mod_lt (w0 / 2 ^ (p % Wn)) (show 0 < 2 by norm_num)
  have a1 := Nat.mod_lt (w1 / 2 ^ (p % Wn)) (show 0 < 2 by norm_num)
  have a2 := Nat.mod_lt (w2 / 2 ^ (p % Wn)) (show 0 < 2 by norm_num)
  split_ifs <;> omega

section Front

variable (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (h : Sr2lnkrtTuHv)
  {lim : Limits} {PB D B0 E : ℕ} {μ0 : ℕ → ℤ} (z : Sr2lnkrtTuSz) (o0 : ℕ)
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
  (A : ℕ) (hA : B0 ≤ A ∧ A + z.nT ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)
  (xv κv bv lv dw k1 : ℕ → ℕ)

include C hA hH

theorem bldRM_hT0 {mk : ℕ}
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 z.nT 1
  have R := NT.rule4 (dv := 1) (off := fun c => c) Fm bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

theorem bldRM_hE0 {mk : ℕ}
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 z.nT 1
  have R := NE.rule4 (dv := 1) (off := fun c => c) Fm xv bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

theorem bldRM_hP6 {mk : ℕ}
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 z.nT 1
  have R := NP.rule6 (dv := 1) (off := fun c => c) Fm xv κv bv dw
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm


theorem bldRM_hR0 {Wm w0 w1 w2 M mk : ℕ} (wr0 wr1 wr2 : List ℕ)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT mk Wm w0 w1 w2) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) env mk
        (fun p => if decide (sr2lnkrtTuNxMkV3 ks sg.sig_WnT Λ.G h.Kc p (2 ^ wr0.getD (p / sg.sig_WnT / 3 / h.Kc % Λ.G) 0 - 1)
          (2 ^ wr1.getD (p / sg.sig_WnT / 3 / h.Kc % Λ.G) 0 - 1) (2 ^ wr2.getD (p / sg.sig_WnT / 3 / h.Kc % Λ.G) 0 - 1) = 1) then 1 else 0)
        (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
          (15 * wr2.length + 30 * w2 + 200) Wm sg.sig_WnT mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 z.nT 1
  have R := NR.rule4 (mb := z.nT) (dv := 1) (off := fun c => c) Fm xv κv bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (bldRM_mkV3_le _ _ _ _ _ _ _ _)).symm


/-- **`hbR` shape** (front stage CR at the six-column prefix). -/
theorem bldRM_cr {mk numR PV Cb X Y : ℕ} (hbv : ∀ τ, bv τ ≤ 1)
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T)
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE)
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P)
    (hW1 : (1 : ℤ) ≤ lim.word)
    (hnR : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnR = numR) (hPV : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlPV = PV)
    (hCb : ∀ τ < z.nT, ((Finset.range mk).filter fun p =>
      ((if decide (bv τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1)
        else decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1)) &&
        decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1)) = true).card ≤ Cb)
    (hX : numR ≤ X) (hP1 : 1 ≤ PV) (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxCB mk Cb X Y : ℤ) ≤ lim.word)
    (hNW : (mk : ℤ) ≤ lim.word)
    (hNx : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW * sg.sig_WnT = mk)
    (hnWW : ((sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ lim.word) (hWnW : (sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuChACrB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK)
            (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)) (sr2lnkrtTuAsWP5d_eP sg Λ))) env
          (2 ^ ((Finset.range mk).filter fun p =>
            ((if decide (bv τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1)
              else decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1)) &&
              decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1)) = true).card * (numR / PV + 1))
          (15 + sr2lnkrtTuNxCT mk (40 + sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk + sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk
            + sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk + 20) Cb X Y + 45) := by
  intro μ hx
  have h0 := bldRM_hT0 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv NT μ hx
  have h1 := bldRM_hE0 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv NE μ hx
  have h6 := bldRM_hP6 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv dw k1 NP μ hx
  rw [bldRM_prefix bv hbv xv κv lv dw k1]
  exact sr2lnkrtTuChAS_crHb (bb := fun τ => decide (bv τ = 1)) (hvf := sr2lnkrtTuHvf h o0 z.nT 1)
    (eT := sr2lnkrtTuAsWP5d_eT sg Λ) (eE := sr2lnkrtTuAsWP5d_eE sg Λ) (eP := sr2lnkrtTuAsWP5d_eP sg Λ)
    (T := fun τ p => decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1))
    (E' := fun τ p => decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1))
    (Pm := fun τ p => decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1))
    (vT := fun τ p => if decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1) then 1 else 0)
    (vE := fun τ p => if decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1) then 1 else 0)
    (vP := fun τ p => if decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1) then 1 else 0)
    (by unfold sr2lnkrtTuLayK sr2lnkrtTuSlPV sr2lnkrtTuSlnR; omega) h0 h1 h6
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hW1 hnR hPV hCb hX hP1 hY hW hNW
    (by unfold sr2lnkrtTuLayK sr2lnkrtTuSlnW; omega) hNx hnWW hWnW


/-- the real-position mask bit at builder value level -/
def bldRM_Rv (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Kc : ℕ) (wr0 wr1 wr2 : List ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV3 ks sg.sig_WnT Λ.G Kc p (2 ^ wr0.getD (p / sg.sig_WnT / 3 / Kc % Λ.G) 0 - 1)
    (2 ^ wr1.getD (p / sg.sig_WnT / 3 / Kc % Λ.G) 0 - 1) (2 ^ wr2.getD (p / sg.sig_WnT / 3 / Kc % Λ.G) 0 - 1)

/-- the NS mask (builder level) -/
def bldRM_NSm (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (wr0 wr1 wr2 : List ℕ)
    (xv κv bv lv k1 : ℕ → ℕ) (τ p : ℕ) : Bool :=
  decide (bldRM_Rv sg Λ ks h.Kc wr0 wr1 wr2 p = 1) && !decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1) &&
    !(if decide (bv τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1)
      else decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1))

theorem bldRM_ns {mk Wm w0 w1 w2 M : ℕ} (wr0 wr1 wr2 : List ℕ) (hbv : ∀ τ, bv τ ≤ 1)
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T)
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE)
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT mk Wm w0 w1 w2)
    (hW1 : (1 : ℤ) ≤ lim.word) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB lim.word lim.space PB D ν
          (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) (sr2lnkrtTuAsWP5d_eP sg Λ)
            (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ))) env mk
          (fun p => if bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p then 1 else 0)
          (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
            (15 * wr2.length + 30 * w2 + 200) Wm sg.sig_WnT mk + sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk +
            (40 + sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk + sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) + 120) := by
  intro μ hx
  have h0 := bldRM_hT0 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv NT μ hx
  have h1 := bldRM_hE0 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv NE μ hx
  have h6 := bldRM_hP6 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv dw k1 NP μ hx
  have hr := bldRM_hR0 sg Λ ks dg Dm h z o0 C A hA hH xv κv (fun τ => if decide (bv τ = 1) = true then 1 else 0) lv wr0 wr1 wr2 NR μ hx
  rw [bldRM_prefix bv hbv xv κv lv dw k1]
  exact sr2lnkrtTuChAS_nsRule (bb := fun τ => decide (bv τ = 1)) (hvf := sr2lnkrtTuHvf h o0 z.nT 1)
    (eT := sr2lnkrtTuAsWP5d_eT sg Λ) (eE := sr2lnkrtTuAsWP5d_eE sg Λ) (eP := sr2lnkrtTuAsWP5d_eP sg Λ)
    (eR := sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT)
    (T := fun τ p => decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1))
    (E' := fun τ p => decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1))
    (Pm := fun τ p => decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1))
    (Rm := fun τ p => decide (bldRM_Rv sg Λ ks h.Kc wr0 wr1 wr2 p = 1))
    (vT := fun τ p => if decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1) then 1 else 0)
    (vE := fun τ p => if decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1) then 1 else 0)
    (vP := fun τ p => if decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1) then 1 else 0)
    (vR := fun τ p => if decide (bldRM_Rv sg Λ ks h.Kc wr0 wr1 wr2 p = 1) then 1 else 0)
    h0 h1 h6 hr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hW1


/-- **`hbN` shape** (front stage CN). -/
theorem bldRM_cn {mk Wm w0 w1 w2 M Cb : ℕ} (wr0 wr1 wr2 : List ℕ) (hbv : ∀ τ, bv τ ≤ 1)
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T)
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE)
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT mk Wm w0 w1 w2)
    (hW1 : (1 : ℤ) ≤ lim.word)
    (hCb : ∀ τ < z.nT, ((Finset.range mk).filter fun p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = true).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + mk + 4 : ℕ) : ℤ) ≤ lim.word) (hNW : (mk : ℤ) ≤ lim.word)
    (hNx : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW * sg.sig_WnT = mk)
    (hnWW : ((sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ lim.word) (hWnW : (sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuChACnB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) (sr2lnkrtTuAsWP5d_eP sg Λ)
            (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)))) env
          (2 ^ ((Finset.range mk).filter fun p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = true).card)
          (15 + sr2lnkrtTuChACnT mk (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
            (15 * wr2.length + 30 * w2 + 200) Wm sg.sig_WnT mk + sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk +
            (40 + sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk + sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) + 120) Cb + 45) := by
  intro μ hx
  have hns := bldRM_ns sg Λ ks dg Dm h z o0 C A hA hH xv κv bv lv dw k1 wr0 wr1 wr2 hbv NT NE NP NR hW1 μ hx
  exact sr2lnkrtTuChACn_hb (hvf := sr2lnkrtTuHvf h o0 z.nT 1) (rs := fun τ p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p)
    (pf := fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ]) (fun τ => rfl) hns hCb hW hNW
    (by unfold sr2lnkrtTuLayK sr2lnkrtTuSlnW; omega) hNx hnWW hWnW

/-- **`hbJ` shape** (front stage CJ). -/
theorem bldRM_cj {mk Wm w0 w1 w2 M Cb SL AO : ℕ} (wr0 wr1 wr2 : List ℕ) (hbv : ∀ τ, bv τ ≤ 1)
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T)
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE)
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm z.nT lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT mk Wm w0 w1 w2)
    (hW1 : (1 : ℤ) ≤ lim.word)
    (hSL : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlSL = SL) (hAO : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlAO = AO)
    (hCb : ∀ τ < z.nT, ((Finset.range mk).filter fun p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = true).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + mk + 4 + SL + AO + AO * 2 ^ Cb + SL * (AO * 2 ^ Cb) : ℕ) : ℤ) ≤ lim.word) (hNW : (mk : ℤ) ≤ lim.word)
    (hNx : sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW * sg.sig_WnT = mk)
    (hnWW : ((sr2lnkrtTuHvf h o0 z.nT 1 sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ lim.word) (hWnW : (sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 z.nT 1) μ z.nT 1 (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuChACjB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) (sr2lnkrtTuAsWP5d_eP sg Λ)
            (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)))) env
          (SL * (AO * 2 ^ ((Finset.range mk).filter fun p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = true).card))
          (15 + (sr2lnkrtTuChACnT mk (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
            (15 * wr2.length + 30 * w2 + 200) Wm sg.sig_WnT mk + sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk +
            (40 + sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk + sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) + 120) Cb + 100) + 45) := by
  intro μ hx
  have hns := bldRM_ns sg Λ ks dg Dm h z o0 C A hA hH xv κv bv lv dw k1 wr0 wr1 wr2 hbv NT NE NP NR hW1 μ hx
  exact sr2lnkrtTuChACj_hb (hvf := sr2lnkrtTuHvf h o0 z.nT 1) (rs := fun τ p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p)
    (pf := fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
    (by unfold sr2lnkrtTuLayK sr2lnkrtTuSlSL sr2lnkrtTuSlAO; omega) (fun τ => rfl) hns hSL hAO hCb hW hNW
    (by unfold sr2lnkrtTuLayK sr2lnkrtTuSlnW; omega) hNx hnWW hWnW

end Front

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


/-! # BLDRM b: `hbR hbN hbJ` of `BldRKStgR` (R1) and `KStg0` (R0) from the mask-record bundle

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE
| item | statement | status |
|---|---|---|
| `bldRM_lay_CR/CN/CJ/H` | layout: `B0 <= ChACR/CN/CJ z`, `ChACR/CN/CJ z + nT <= ChAE z`, `B0 + K <= ChAE z` | DERIVED (omega over the layout defs) |
| `bldRM_pfq_G` | change value / time / expression of a `Sr2lnkrexG` stage rule on the live range | DERIVED |
| `Sr2lnkrtTuAsASMBldRMRec` | bundle: `sg` (sig tables), `wr0 wr1 wr2` (real-mask width lists), numerics `Wm w0 w1 w2 M mk` and the per-`qf` records `NT NE NP NR` (`ChAMkT/E/R`, `mb = z.nT`) | INPUT (residual, one bundle for hbR hbN hbJ at one `z`) |
| `bldRM_hbR` / `bldRM_hbN` / `bldRM_hbJ` | the fields `hbR hbN hbJ` of `BldRKStgR(2)` (and of `KStg0` with `z := TP10z0 z`, `EE := ChAE B0 (z0 z)`) from `Rec`, `Ctx` at the `GXHx` header, the design equations `sp.fx.cr/cn/cj = ChACrB/ChACnB/ChACjB ..` (`BldA.fx_cr/cn/cj` are `rfl` for the concrete `fx L nc om`; NOT in `BldGDes`), the label ties `Q.cr/cn/cj τ = 2^|mask|*..` and times `Q.tR/tN/tJ = ..` | DERIVED from those inputs |
Nothing false found. Remaining inputs per stage: the `Rec` numerics (`hM0 hM1 hV hWD hdD hwl ..` of `ChAMk*`), `hbv` (= `bldRK_bb`), `Ctx` (CA atoms; `GX_ctx_ex`, `TP10_ctx`), count bounds `hCb*`, word numerics `hW* hNW*`, the label tie (T6c `_hrs` + `sr2lnktLab` definition of `cR`) and the time ties.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

theorem bldRM_lay (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    (B0 ≤ sr2lnkrtTuChACR B0 z ∧ sr2lnkrtTuChACR B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z) ∧
    (B0 ≤ sr2lnkrtTuChACN B0 z ∧ sr2lnkrtTuChACN B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z) ∧
    (B0 ≤ sr2lnkrtTuChACJ B0 z ∧ sr2lnkrtTuChACJ B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z) ∧
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE B0 z := by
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

theorem bldRM_pfq_G {PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {m dv : ℕ} {off : ℕ → ℕ}
    {pf : ℕ → List ℕ} {W : ℤ} {S : ℕ} {e e' : Sr2lnkrexE} {v v' : ℕ → ℕ} {t t' : ℕ}
    (h : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env => Sr2lnkrexG W S PB D ν e env (v τ) t)
    (he : e = e') (hv : ∀ τ < m, v τ = v' τ) (ht : t = t') :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env => Sr2lnkrexG W S PB D ν e' env (v' τ) t' := by
  subst he ht
  unfold Sr2lnkrtTuPfQ Sr2lnkrtTuBqSQ at h ⊢
  intro ν h1 h2 τ hτ ρ hρ f hf xs hE
  have := h ν h1 h2 τ hτ ρ hρ f hf xs hE
  simp only at this ⊢
  rwa [hv τ hτ] at this

/-- The mask-record bundle of one front chain (`z`, decoder `Q`). -/
structure Sr2lnkrtTuAsASMBldRMRec (lim : Limits) (h : Sr2lnkrtTuHv) (zz : Sr2lnkrtTuSz) (tau : ℕ → ℕ)
    (Q : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  sg : Sr2lnkrtTuAsWP5aFree
  wr0 : List ℕ
  wr1 : List ℕ
  wr2 : List ℕ
  Wm : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  M : ℕ
  Nn : ℕ
  NT : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.xv qf) (Q.κv qf) sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT Nn sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T
  NE : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.κv qf) sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE Nn sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE
  NP : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.lv qf) (Q.k1 qf) sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP Nn sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P
  NR : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT Nn Wm w0 w1 w2

section Stages

variable {lim : Limits} {PB D B0 EE : ℕ} {μ0 : ℕ → ℤ} {zz : Sr2lnkrtTuSz} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
  {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {h : Sr2lnkrtTuHv} {sp : Sr2lnkrtTuAsHSpec}
  (Rc : Sr2lnkrtTuAsASMBldRMRec lim h zz tau Q Λ ks dg Dm)
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 EE μ0 h ks dg Dm)
  (hEE : sr2lnkrtTuChAE B0 zz ≤ EE) (hbv : ∀ qf τ, Q.bv qf τ ≤ 1)
  (hW1 : (1 : ℤ) ≤ lim.word)

include C hEE hbv hW1

/-- **`hbR`** (the field of `BldRKStgR`). `numR PV Cb X Y` are the CR numerics. -/
theorem bldRM_hbR {numR PV Cb X Y : ℕ}
    (hfx : sp.fx.cr = sr2lnkrtTuChACrB sr2lnkrtTuLayK Rc.sg.sig_WnT (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK)
            (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ)) (sr2lnkrtTuAsWP5d_eP Rc.sg Λ)))
    (hnR : h.nR = numR) (hPV : h.PV = PV)
    (hcr : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cr τ =
      2 ^ ((Finset.range Rc.Nn).filter fun p =>
            ((if decide (Q.bv qf τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE Rc.sg Λ ks dg h (Q.κv qf) τ p = 1)
              else decide (sr2lnkrtTuAsASMT6_vT Rc.sg Λ ks dg h (Q.xv qf) (Q.κv qf) τ p = 1)) &&
              decide (sr2lnkrtTuAsASMT6_vP Rc.sg Λ ks dg h (Q.lv qf) (Q.k1 qf) τ p = 1)) = true).card * (numR / PV + 1))
    (htR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tR = 15 + sr2lnkrtTuNxCT Rc.Nn (40 + sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm h Rc.Nn +
      sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm h Rc.Nn + sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm h Rc.Nn + 20) Cb X Y + 45)
    (hCb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      ((if decide (Q.bv qf τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE Rc.sg Λ ks dg h (Q.κv qf) τ p = 1)
        else decide (sr2lnkrtTuAsASMT6_vT Rc.sg Λ ks dg h (Q.xv qf) (Q.κv qf) τ p = 1)) &&
        decide (sr2lnkrtTuAsASMT6_vP Rc.sg Λ ks dg h (Q.lv qf) (Q.k1 qf) τ p = 1)) = true).card ≤ Cb)
    (hX : numR ≤ X) (hP1 : 1 ≤ PV) (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxCB Rc.Nn Cb X Y : ℤ) ≤ lim.word)
    (hNW : (Rc.Nn : ℤ) ≤ lim.word) (hNx : h.nW * Rc.sg.sig_WnT = Rc.Nn)
    (hnWW : (h.nW : ℤ) ≤ lim.word) (hWnW : (Rc.sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done,
      (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 9), t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf h (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (Q.cr τ) Q.tR := by
  intro qf hv μ hx done hd hH
  have lay := bldRM_lay B0 zz
  have r := bldRM_cr Rc.sg Λ ks dg Dm h zz (sr2lnkrtTuChAID B0 zz) C (sr2lnkrtTuChACR B0 zz)
    ⟨lay.1.1, lay.1.2.trans hEE⟩ (lay.2.2.2.trans hEE) (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf)
    (fun τ => sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW) (Q.k1 qf) (hbv qf) (Rc.NT qf hv) (Rc.NE qf hv) (Rc.NP qf hv)
    hW1 (by simpa [sr2lnkrtTuHvf] using hnR) (by simpa [sr2lnkrtTuHvf] using hPV) (hCb qf hv) hX hP1 hY hW hNW
    (by simpa [sr2lnkrtTuHvf] using hNx) (by simpa [sr2lnkrtTuHvf] using hnWW) hWnW μ hx
  exact bldRM_pfq_G r hfx.symm (fun τ hτ => (hcr qf hv τ hτ).symm) (htR qf hv).symm


/-- time of the NS mask rule (shared by `hbN hbJ`) -/
def bldRM_tNS (Rc : Sr2lnkrtTuAsASMBldRMRec lim h zz tau Q Λ ks dg Dm) : ℕ :=
  sr2lnkrtTuNxMkT3 (15 * Rc.wr0.length + 30 * Rc.w0 + 200) (15 * Rc.wr1.length + 30 * Rc.w1 + 200)
    (15 * Rc.wr2.length + 30 * Rc.w2 + 200) Rc.Wm Rc.sg.sig_WnT Rc.Nn + sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm h Rc.Nn +
    (40 + sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm h Rc.Nn + sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm h Rc.Nn) + 120

/-- **`hbN`**. -/
theorem bldRM_hbN {Cb : ℕ}
    (hfx : sp.fx.cn = sr2lnkrtTuChACnB sr2lnkrtTuLayK Rc.sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT)
      (sr2lnkrtTuAsWP5d_eP Rc.sg Λ) (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ))))
    (hcn : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cn τ =
      2 ^ ((Finset.range Rc.Nn).filter fun p => bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card)
    (htN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tN = 15 + sr2lnkrtTuChACnT Rc.Nn (bldRM_tNS Rc) Cb + 45)
    (hCb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + Rc.Nn + 4 : ℕ) : ℤ) ≤ lim.word) (hNW : (Rc.Nn : ℤ) ≤ lim.word) (hNx : h.nW * Rc.sg.sig_WnT = Rc.Nn)
    (hnWW : (h.nW : ℤ) ≤ lim.word) (hWnW : (Rc.sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done,
      (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 10), t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf h (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (Q.cn τ) Q.tN := by
  intro qf hv μ hx done hd hH
  have lay := bldRM_lay B0 zz
  have r := bldRM_cn Rc.sg Λ ks dg Dm h zz (sr2lnkrtTuChAID B0 zz) C (sr2lnkrtTuChACN B0 zz)
    ⟨lay.2.1.1, lay.2.1.2.trans hEE⟩ (lay.2.2.2.trans hEE) (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf)
    (fun τ => sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW) (Q.k1 qf) Rc.wr0 Rc.wr1 Rc.wr2 (hbv qf) (Rc.NT qf hv) (Rc.NE qf hv)
    (Rc.NP qf hv) (Rc.NR qf hv) hW1 (hCb qf hv) hW hNW
    (by simpa [sr2lnkrtTuHvf] using hNx) (by simpa [sr2lnkrtTuHvf] using hnWW) hWnW μ hx
  exact bldRM_pfq_G r hfx.symm (fun τ hτ => (hcn qf hv τ hτ).symm) (htN qf hv).symm

/-- **`hbJ`**. -/
theorem bldRM_hbJ {Cb SL AO : ℕ}
    (hfx : sp.fx.cj = sr2lnkrtTuChACjB sr2lnkrtTuLayK Rc.sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT)
      (sr2lnkrtTuAsWP5d_eP Rc.sg Λ) (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ))))
    (hSL : h.SL = SL) (hAO : h.AO = AO)
    (hcj : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cj τ =
      SL * (AO * 2 ^ ((Finset.range Rc.Nn).filter fun p => bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card))
    (htJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tJ = 15 + (sr2lnkrtTuChACnT Rc.Nn (bldRM_tNS Rc) Cb + 100) + 45)
    (hCb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + Rc.Nn + 4 + SL + AO + AO * 2 ^ Cb + SL * (AO * 2 ^ Cb) : ℕ) : ℤ) ≤ lim.word)
    (hNW : (Rc.Nn : ℤ) ≤ lim.word) (hNx : h.nW * Rc.sg.sig_WnT = Rc.Nn)
    (hnWW : (h.nW : ℤ) ≤ lim.word) (hWnW : (Rc.sg.sig_WnT : ℤ) ≤ lim.word) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done,
      (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 11), t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf h (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (Q.cj τ) Q.tJ := by
  intro qf hv μ hx done hd hH
  have lay := bldRM_lay B0 zz
  have r := bldRM_cj Rc.sg Λ ks dg Dm h zz (sr2lnkrtTuChAID B0 zz) C (sr2lnkrtTuChACJ B0 zz)
    ⟨lay.2.2.1.1, lay.2.2.1.2.trans hEE⟩ (lay.2.2.2.trans hEE) (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf)
    (fun τ => sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW) (Q.k1 qf) Rc.wr0 Rc.wr1 Rc.wr2 (hbv qf) (Rc.NT qf hv) (Rc.NE qf hv)
    (Rc.NP qf hv) (Rc.NR qf hv) hW1 (by simpa [sr2lnkrtTuHvf] using hSL) (by simpa [sr2lnkrtTuHvf] using hAO)
    (hCb qf hv) hW hNW (by simpa [sr2lnkrtTuHvf] using hNx) (by simpa [sr2lnkrtTuHvf] using hnWW) hWnW μ hx
  exact bldRM_pfq_G r hfx.symm (fun τ hτ => (hcj qf hv τ hτ).symm) (htJ qf hv).symm

end Stages

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRQ a: R0 `KStg0` shrunk 8 -> 3 (`hcx hck hcb hcl hc1` derived at the `z0` header)

Prefix `bldRQ_` / `rq`. Agent BLDRQ, 2026-12-24. Backups `/tmp/asmBLDRQbak/`.

## TABLE (derived vs residual) of `BldRQMu5.R0` (`BldRKStgR3` at `z0 = TP10z0 z`, `E0 = ChAE B0 z0`)
| field | status |
|---|---|
| `hcx hck hcb hcl hc1` (R0) | DERIVED: `bldRK_hcx/hck/hcb/hcl/hc1` are generic in the header `h` (they read only `h.t`, `h.Kc` through `BldRKCtx` = `⟨rfl, rfl, hG, hks⟩`), so the totals-slot difference of `LayHv B0 z0` is irrelevant: NO closedness lemma needed. Same `des`, `tt`, `nu` as R1 |
| `hbR hbN hbJ` (R0) | RESIDUAL (3) (`PfQ` of the six-column stages; producers `bldRM_hbR/hbN/hbJ`, see BldRQb) |
Plumbing: `BldRQMu5` (= `BldRKMu4` with `R0 : BldRKStgR3 .. z0`), `BldRQRes5`, `bldRQ_toRK4 : Res5 -> Res4` (then `bldRK_toRK3`).
Count: `KStg0` 8 -> 3.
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

/-- The header at `z0` (totals `0`). -/
def rkH0 (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv (I.B0) (sr2lnkrtTuAsTP10z0 (I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR)
    (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)))

end
end Sr2lnkrtTuAsASMCase

structure Sr2lnkrtTuAsASMBldRQMu5 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldRKStgR3 lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks CD
  R0 : Sr2lnkrtTuAsASMBldRKStgR3 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE0 rfl rfl rfl (CD qf hv))
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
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


structure BldRQRes5 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu5 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))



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


/-! # BLDRM c: `hprov` (frame provenance of the five `TP11fl` stages at `TP14b2`)

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE
| item | statement | status |
|---|---|---|
| `bldRM_hvf_eq` | the two headers `GXHx (LayHv B0 (TP10z0 z) ..) ex` and `GXHx (LayHv B0 z ..) ex` agree on every slot `s < 99` except `14 (NB) 19 (INV) 31 (MKT) 32 (MKX)` (the `totW totN` dependent ones) | DERIVED (rfl) |
| `bldRM_lens` | `TP10lens PB (take 14 (TLFL .. qf))` is independent of `qf` and `z.tot*` | DERIVED |
| `bldRM_F_eq` | the flats of `TP11LL PB B0 (TP10z0 z) H0` and `TP11LL PB B0 z H1` agree off the 25 fixup cells `TP11fl` | DERIVED |
| `bldRM_hprov` | the field `BldRPGMuR.hprov`: `frame args (b2 + i) = (TP11Flat ..).getD i 0` outside `TP11fl` (`args = x0 :: (REP ++ flat L0)`: `Light.frame = getD`, `b2 = 1 + 5 + Σ lens`) | DERIVED |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section
variable (B0 : ℕ) (z : Sr2lnkrtTuSz) (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ)

theorem bldRM_hvf_eq (off m dv s : ℕ) (hs : s < 99) (h14 : s ≠ 14) (h19 : s ≠ 19) (h31 : s ≠ 31) (h32 : s ≠ 32) :
    sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) off m dv s =
    sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) off m dv s := by
  by_cases h35 : s < 35
  · interval_cases s <;> first | rfl | (exfalso; contradiction)
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ s by omega)
    rw [Nat.add_comm 35 u]
    rfl

end

theorem bldRM_lens (PB B0 hb : ℕ) (z z' : Sr2lnkrtTuSz) (h h' : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat) (qf qf' : ℕ → ℕ) :
    sr2lnkrtTuAsTP10lens PB ((sr2lnkrtTuAsTLFL B0 z h hb Q qf).take 14) =
      sr2lnkrtTuAsTP10lens PB ((sr2lnkrtTuAsTLFL B0 z' h' hb Q qf').take 14) := by
  simp [sr2lnkrtTuAsTP10lens, sr2lnkrtTuAsTLFL, sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol,
    sr2lnkrtTuAsTLFsCd, sr2lnkrtTuAsTLFsSix, sr2lnkrtTuAsTLFsPk, sr2lake3sStArgs, sr2lnkrtTuHvL_len]


theorem bldRM_mem_slot (b2 k s : ℕ) (hk : k < 5) (hs : s = 14 ∨ s = 19 ∨ s = 31 ∨ s = 32) :
    b2 + (103 * k + (4 + s)) ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst := by
  rcases hs with rfl | rfl | rfl | rfl <;> interval_cases k <;>
    simp [sr2lnkrtTuAsTP11fl, sr2lnkrtTuAsTP11Four]

theorem bldRM_mem_cells (b2 : ℕ) :
    b2 + 104 ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst ∧ b2 + 206 ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst ∧
    b2 + 207 ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst ∧ b2 + 309 ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst ∧
    b2 + 412 ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst := by
  simp [sr2lnkrtTuAsTP11fl, sr2lnkrtTuAsTP11Four]


theorem bldRM_stage_eq (a n a' n' B0 PB off m dv : ℕ) (h0 h1 : Sr2lnkrtTuHv) (j : ℕ) (hj : j < 103)
    (ha : j = 0 → a = a') (hn : j = 1 → n = n')
    (hh : ∀ s < 99, j = 4 + s → sr2lnkrtTuHvf h0 off m dv s = sr2lnkrtTuHvf h1 off m dv s) :
    (sr2lake3sStArgs a n B0 PB (sr2lnkrtTuHvL h0 off m dv)).getD j 0 =
      (sr2lake3sStArgs a' n' B0 PB (sr2lnkrtTuHvL h1 off m dv)).getD j 0 := by
  by_cases h4 : j < 4
  · interval_cases j
    · simp [sr2lake3sStArgs, ha rfl]
    · simp [sr2lake3sStArgs, hn rfl]
    · simp [sr2lake3sStArgs]
    · simp [sr2lake3sStArgs]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    have hs : s < 99 := by omega
    rw [sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs, hh s hs rfl]

section
variable (B0 : ℕ) (z : Sr2lnkrtTuSz) (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ)

theorem bldRM_F_eq (PB b2 i : ℕ) (hi : i < 515)
    (hfl : b2 + i ∉ (sr2lnkrtTuAsTP11fl b2).map Prod.fst) :
    (sr2lnkrtTuAsTP11LL PB B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)).flatten.getD i 0 =
    (sr2lnkrtTuAsTP11LL PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)).flatten.getD i 0 := by
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 5 ∧ j < 103 ∧ i = 103 * k + j :=
    ⟨i / 103, i % 103, by omega, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 103).symm⟩
  have hhs : ∀ s < 99, ∀ off m dv, j = 4 + s →
      sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) off m dv s =
      sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) off m dv s := by
    intro s hs off m dv hjs
    subst hjs
    refine bldRM_hvf_eq B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex off m dv s hs ?_ ?_ ?_ ?_ <;>
      intro hx <;> exact hfl (bldRM_mem_slot b2 k s hk (by omega))
  have c := bldRM_mem_cells b2
  have e1 := sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 (sr2lnkrtTuAsTP10z0 z)
    (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)) k
    (by simp [sr2lnkrtTuAsTP11LL]; omega) j hj
  have e2 := sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z
    (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)) k
    (by simp [sr2lnkrtTuAsTP11LL]; omega) j hj
  rw [e1, e2]
  interval_cases k
  · exact bldRM_stage_eq _ _ _ _ _ _ _ _ _ _ _ j hj (fun _ => rfl) (fun _ => rfl) (fun s hs hjs => hhs s hs _ _ _ hjs)
  · exact bldRM_stage_eq _ _ _ _ _ _ _ _ _ _ _ j hj (fun _ => rfl)
      (fun hj1 => absurd (by rw [hj1]; show b2 + 104 ∈ _; exact c.1) hfl) (fun s hs hjs => hhs s hs _ _ _ hjs)
  · exact bldRM_stage_eq _ _ _ _ _ _ _ _ _ _ _ j hj (fun hj0 => absurd (by rw [hj0]; show b2 + 206 ∈ _; exact c.2.1) hfl)
      (fun hj1 => absurd (by rw [hj1]; show b2 + 207 ∈ _; exact c.2.2.1) hfl) (fun s hs hjs => hhs s hs _ _ _ hjs)
  · exact bldRM_stage_eq _ _ _ _ _ _ _ _ _ _ _ j hj (fun hj0 => absurd (by rw [hj0]; show b2 + 309 ∈ _; exact c.2.2.2.1) hfl)
      (fun _ => rfl) (fun s hs hjs => hhs s hs _ _ _ hjs)
  · exact bldRM_stage_eq _ _ _ _ _ _ _ _ _ _ _ j hj (fun hj0 => absurd (by rw [hj0]; show b2 + 412 ∈ _; exact c.2.2.2.2) hfl)
      (fun _ => rfl) (fun s hs hjs => hhs s hs _ _ _ hjs)


/-- **`hprov`** (field of `BldRPGMuR`, and of `Sr2lnkrtTuAsTP14FrRes`). -/
theorem bldRM_hprov (PB hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    ∀ (qf0 : ℕ → ℕ) (args : List ℤ),
      Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z)
        (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
      ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0 := by
  intro qf0 args ⟨x0, hargs⟩ qf i hi hfl
  set H0 := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex with hH0
  set L0 := sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) H0 hb Q qf0 with hL0
  have hF := bldRM_F_eq B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex PB (sr2lnkrtTuAsTP14b2 PB B0 z H0 hb Q) i hi hfl
  rw [sr2lnkrtTuAsTP11_flat_eq PB B0 hb z _ Q qf]
  rw [← hF]
  -- the left side
  have hsplit : (L0.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten =
      ((L0.take 14).map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten ++
        sr2lnkrtTuAsTP11Flat PB (L0.drop 14) := by
    conv_lhs => rw [← List.take_append_drop 14 L0]
    rw [List.map_append, List.flatten_append]
    rfl
  have hlen : (((L0.take 14).map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten).length =
      (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z H0 hb Q)).sum := by
    rw [List.length_flatten, List.map_map]
    exact congrArg List.sum (bldRM_lens PB B0 hb (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTP10z0 z) H0 H0 Q qf0 (fun _ => 0))
  have hrep : (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 (sr2lnkrtTuAsTP10z0 z)) (sr2lnkrtTuAsTP10z0 z).nE B0 PB [EDGE]).length = 5 := by
    simp [sr2lake3sStArgs]
  unfold sr2lnkrtTuAsTP12FrArgs at hargs
  rw [hargs]
  unfold sr2lnkrtTuAsTP14b2
  rw [show 1 + 5 + (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z H0 hb Q)).sum + i =
    (5 + ((sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z H0 hb Q)).sum + i)) + 1 by omega]
  simp only [frame, List.getD_cons_succ]
  rw [← hrep, sr2lnkrtTuAsTP11_getD_append_right]
  rw [hsplit, ← hlen]
  exact sr2lnkrtTuAsTP11_getD_append_right _ _ _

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


/-! # BLDRM d: the context atoms `CA` of `BldRPGMuR` (`Sr2lnkrtTuAsASMRPGCAt`)

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE (instance `I`, `Dt : BldBData`, `μ1` with `RPGMfr`)
| field | source | status |
|---|---|---|
| `bldRM_nd` | `I.fam.nd = nBlk (nTag + nFam)` | DERIVED (rfl) |
| `CA.Kc0` | `B.header q0 q0_ok`: `hKc0` (`0 < Γ.Kc`) | DERIVED |
| `CA.ksle` | `hks` of the header + `hksle`, `Dt.ks g = Γ.ks g` via `hksT` and `Seg` | DERIVED (tie `hksT`) |
| `CA.hnB` | `nBlk t = t * sr2lnklG ent * Kc`, `sr2lnks_G`, `hΛ` | DERIVED (tie `hΛ`) |
| `CA.extF` | `FR + nd <= TUP <= B0` (`H.hfr`) | DERIVED |
| `CA.F` | digits: `hmem` of the header (`FR+s < TUP < EDG`), `H.hdig`, `RPGMfr` (below `PB <= Scr`); `hFR`: `<= TUP <= PB`; `hFS`: `<= PB <= space`; `dgD` | DERIVED given the ties `hdgT : Dt.dg i = (sr2lcDigits I.φ).getD i 0` and `hDm : Dt.dg i <= Dt.Dm` |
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

theorem bldRM_nd : I.fam.nd = I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) := by
  rfl


theorem bldRM_CA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (nE0 : ℕ) :
    Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE0)) μ1
      (sr2lnkrtTuLayHv I.B0 (I.shape nE0) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE0).numR) Dt.Λ Dt.ks Dt.dg Dt.Dm := by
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
    rw [hm.1 _ (.inl (hlt.trans_le hS)) (fun h => by have := h.1; omega)]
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

@[expose] public section


/-! # BLDRQ b: `hbR hbN hbJ` (R1 and R0) fed with canonical inputs: ONE shared record `BldRQHb` replaces the six `PfQ` fields

Prefix `bldRQ_` / `rq`. Agent BLDRQ, 2026-12-24. Backups `/tmp/asmBLDRQbak/`.

## TABLE (derived vs residual); producers `bldRM_hbR/hbN/hbJ` (RMb) applied at `(h1, z, E)` (R1) and `(h0, z0, E0)` (R0)
| input of `bldRM_hb*` | source | status |
|---|---|---|
| `C : Sr2lnkrtTuCtx` at the `GXHx (LayHv B0 z ..)` header, `E = ChAE B0 z` (R1) | `GX_ctx_ex (bldRPG_C H S0 Dt hΛ hksT μ1 hm rfl (bldRM_CA B H Dt hΛ hksT hdgT hDm μ1 hm nE))` | DERIVED (ties `hΛ hksT hdgT hDm`) |
| `C` at the `z0` header, `E0 = ChAE B0 z0` (R0) | `sr2lnkrtTuAsTP10_ctx` from the R1 `C` | DERIVED |
| `hEE` | `le_rfl` (R1: `EE = ChAE B0 z`; R0: `EE = ChAE B0 z0`) | DERIVED |
| `hbv : Q.bv qf τ ≤ 1` | `bldRK_bb` | DERIVED |
| `hW1 : 1 ≤ lim.word` | `BldRKNum.hW1` | DERIVED (from the `nu` of BldRK) |
| `hfx` (`sp.fx.cr/cn/cj = ChACrB/ChACnB/ChACjB K Nn (..sg..)`) | `BldRQDesC`; `bldRQ_desC : BldRQDesC (BldA.sg L nc om) Λt (wr 0) (wr 1) (wr 2) (BldA.fx L nc om)` is `rfl` (`ChAC*B` ignore `N`, `fx_cr/cn/cj`) | DERIVED for `BldA.fx` (field `des` of `BldRQHb` is the design equation to satisfy: `Rc.sg = BldA.sg`, `wr_i = BldA.wr i`) |
| R0 versus R1 | `Rc`, all numerics/ties do not depend on the totals slots (`h0` and `h1` differ only in `LayHv` totals, `z0.nT = z.nT`) | the SAME record `BldRQHb` serves R0 and R1 (checked by defeq: the build below uses `hb` for both) |
| `Rc : BldRMRec` (`sg wr0 wr1 wr2 Wm w0 w1 w2 M Nn`, records `NT NE NP NR` = `ChAMkT/E/R`) | residual: `ChAMk*` numerics `hM0 hM1 hV hWD hdD hwl ..` | RESIDUAL (record) |
| label ties `hcr hcn hcj` (`Q.cr τ = 2^|mask| * (numR/PV+1)` etc.; `Q.cr = I.label.cR` from `BldGQTie`) | needs the semantic lemma `I.label.cR/cJ` = mask cardinality formula (`sr2lnktLab`, T6c `_hrs`) | RESIDUAL (3) |
| time ties `htR htN htJ` | `Q.tR = sz.tR` etc. (`bldG_Q0d`): the expressions mention `Rc.Nn`, `Cb`, `X`, `Y`, so `sz.tR/tN/tJ := expr` is a constraint on the upstream `sz` | RESIDUAL (3, `sz` choice) |
| counts `hCb hCbN hCbJ`, numerics `hX hP1 hY hW hNW hNx hWN hWJ`, `numR PV SL AO Cb X Y`, ties `hnR hPV hSL hAO` | `B4_lab_*`, `Ok.nPv_eq`, word bounds | RESIDUAL (numerics) |
Counts: R0 `hbR hbN hbJ` (3) + R1 `hbR hbN hbJ` (3) -> ONE record `BldRQHb` (data `Rc` + 26 fields; all fields shared by R0 and R1).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- The design equations of the three mask bodies at the `sg` and the mask-width lists of a record. -/
structure BldRQDesC (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (wr0 wr1 wr2 : List ℕ) (fx : Sr2lnkrtTuAsHFx) (Nn : ℕ) : Prop where
  cr : fx.cr = sr2lnkrtTuChACrB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK)
            (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)) (sr2lnkrtTuAsWP5d_eP sg Λ))
  cn : fx.cn = sr2lnkrtTuChACnB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT)
      (sr2lnkrtTuAsWP5d_eP sg Λ) (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)))
  cj : fx.cj = sr2lnkrtTuChACjB sr2lnkrtTuLayK sg.sig_WnT (sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT)
      (sr2lnkrtTuAsWP5d_eP sg Λ) (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)))

theorem bldRQ_desC (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (Nn : ℕ) :
    BldRQDesC (Sr2lnkrtTuAsBldA.sg L nc om) (sr2lnkrtTuAsASMΛt L) (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) (Sr2lnkrtTuAsBldA.fx L nc om) Nn := ⟨rfl, rfl, rfl⟩


/-- The shared inputs of the six `PfQ` fields (R1 at `(h, zz)`, R0 at `(h0, z0)`; see the TABLE). -/
structure BldRQHb (lim : Limits) (sp : Sr2lnkrtTuAsHSpec) (h : Sr2lnkrtTuHv) (zz : Sr2lnkrtTuSz) (tau : ℕ → ℕ)
    (Q : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  Rc : Sr2lnkrtTuAsASMBldRMRec lim h zz tau Q Λ ks dg Dm
  des : BldRQDesC Rc.sg Λ Rc.wr0 Rc.wr1 Rc.wr2 sp.fx Rc.Nn
  numR : ℕ
  PV : ℕ
  CbR : ℕ
  X : ℕ
  Y : ℕ
  CbN : ℕ
  CbJ : ℕ
  SL : ℕ
  AO : ℕ
  hnR : h.nR = numR
  hPV : h.PV = PV
  hSL : h.SL = SL
  hAO : h.AO = AO
  hcr : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cr τ =
      2 ^ ((Finset.range Rc.Nn).filter fun p =>
            ((if decide (Q.bv qf τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE Rc.sg Λ ks dg h (Q.κv qf) τ p = 1)
              else decide (sr2lnkrtTuAsASMT6_vT Rc.sg Λ ks dg h (Q.xv qf) (Q.κv qf) τ p = 1)) &&
              decide (sr2lnkrtTuAsASMT6_vP Rc.sg Λ ks dg h (Q.lv qf) (Q.k1 qf) τ p = 1)) = true).card * (numR / PV + 1)
  htR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tR = 15 + sr2lnkrtTuNxCT Rc.Nn (40 + sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm h Rc.Nn +
      sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm h Rc.Nn + sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm h Rc.Nn + 20) CbR X Y + 45
  hCbR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      ((if decide (Q.bv qf τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE Rc.sg Λ ks dg h (Q.κv qf) τ p = 1)
        else decide (sr2lnkrtTuAsASMT6_vT Rc.sg Λ ks dg h (Q.xv qf) (Q.κv qf) τ p = 1)) &&
        decide (sr2lnkrtTuAsASMT6_vP Rc.sg Λ ks dg h (Q.lv qf) (Q.k1 qf) τ p = 1)) = true).card ≤ CbR
  hX : numR ≤ X
  hP1 : 1 ≤ PV
  hY : PV ≤ Y
  hW : (sr2lnkrtTuNxCB Rc.Nn CbR X Y : ℤ) ≤ lim.word
  hNW : (Rc.Nn : ℤ) ≤ lim.word
  hNx : h.nW * Rc.sg.sig_WnT = Rc.Nn
  hnWW : (h.nW : ℤ) ≤ lim.word
  hWnW : (Rc.sg.sig_WnT : ℤ) ≤ lim.word
  hcn : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cn τ =
      2 ^ ((Finset.range Rc.Nn).filter fun p => bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card
  htN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tN = 15 + sr2lnkrtTuChACnT Rc.Nn (bldRM_tNS Rc) CbN + 45
  hCbN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card ≤ CbN
  hWN : ((2 ^ CbN + CbN + Rc.Nn + 4 : ℕ) : ℤ) ≤ lim.word
  hcj : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, Q.cj τ =
      SL * (AO * 2 ^ ((Finset.range Rc.Nn).filter fun p => bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card)
  htJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Q.tJ = 15 + (sr2lnkrtTuChACnT Rc.Nn (bldRM_tNS Rc) CbJ + 100) + 45
  hCbJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ < zz.nT, ((Finset.range Rc.Nn).filter fun p =>
      bldRM_NSm Rc.sg Λ ks dg h Rc.wr0 Rc.wr1 Rc.wr2 (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ p = true).card ≤ CbJ
  hWJ : ((2 ^ CbJ + CbJ + Rc.Nn + 4 + SL + AO + AO * 2 ^ CbJ + SL * (AO * 2 ^ CbJ) : ℕ) : ℤ) ≤ lim.word


structure Sr2lnkrtTuAsASMBldRQMu6 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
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

/-- Transport of the shared record from the `z` header to the `z0` header (defeq on the used projections `t Kc FR nTg nF nB nR PV SL AO ex`). -/
def bldRQ_hb0 {I : Sr2lnkrtTuAsASMCase A} {nE CLS : ℕ} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    (K : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    BldRQHb I.lim (A.sp I.nl) (rkH0 I nE CLS) (sr2lnkrtTuAsTP10z0 (I.shape nE)) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm where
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

structure BldRQRes6 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu6 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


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


/-! # BLDRY b: semantic lemma for the label ties `hcr hcn hcj` of `BldRQHb`

Prefix `bldRY_`. Agent BLDRY, 2026-12-24. Backups `/tmp/asmBLDRYbak/`.
`BldRYSem` bundles the (canonical) geometry premises of T6d (`hvT_of/hvP_of/hvE_of`) and T6c (`hrs/hns`). TABLE:
| item | statement | status |
|---|---|---|
| `bldRY_vT/vP/vE` | builder values `ASMT6_vT/vP/vE (BldA.sg)` at `(TLBXv, TLBKv)`, `(TLBLv, TLBK1)`, `TLBKv` equal `if NU5_sT/TQP/NU5_sE` (via T6d, `sg := BldA.sg`) | DERIVED |
| `bldRY_rs_pt`, `bldRY_ns_pt` | per position `p < nktNPos`: the decided builder mask (`hbR` shape, `bldRM_NSm`) = `decide (p ∈ sr2lnktRS/NS (Tr τ))` (T6c `hrs/hns` at `nE = 1`) | DERIVED |
| `bldRY_rs_card`, `bldRY_ns_card` | `card (filter (range Nn) ..) = card RS/NS (Tr τ)` (`RS ⊆ Tgt ⊆ range NPos`, `NS ⊆ Real`) | DERIVED |
| `bldRY_cR_eq`, `bldRY_cn_eq`, `bldRY_cJ_eq` | `label.cR τ = 2^card filter * (numR/PV+1)`, `I.cn τ`, `label.cJ τ` shapes of `hcr hcn hcj` | DERIVED (`rfl` of `sr2lnktLab`, `bldH_hcnL`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section Sem
variable {SS : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK SS L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- Canonical-geometry premises of T6c/T6d for one decoder `qf` on `τ < m`. -/
structure BldRYSem {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (pIn pOut nP t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (m : ℕ) (FI : Sr2lnkrexrF) (wm : ℕ) : Prop where
  hZ : ∀ g, (sr2lnkreZ hk hL nc om η N es).hi g ≤ (sr2lnkreΓ hk hL nc om η N es).tg g ∧ (sr2lnkreZ hk hL nc om η N es).yi g ≤ (sr2lnkreΓ hk hL nc om η N es).ch g
  hb : ∀ g, (sr2lnkreZ hk hL nc om η N es).bW g ≤ (sr2lnkreΓ hk hL nc om η N es).fS g
  ho : ∀ g, (sr2lnkreZ hk hL nc om η N es).oi g ≤ (sr2lnkreΓ hk hL nc om η N es).oS g
  hE2 : Sr2lnkteTwo (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)
  HH : Sr2lnkretxH (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc) FI Λ (sr2lnkreΓ hk hL nc om η N es).ks wm
  hdg : ∀ i < (sr2lnkreZ hk hL nc om η N es).nd t, dg i = Sr2lnkdSplit.dig φ i
  hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks
  hKc : h.Kc = (sr2lnkreΓ hk hL nc om η N es).Kc
  ht : h.t = t
  hnTg : h.nTg = (sr2lnkreZ hk hL nc om η N es).nTag t
  hnF : h.nF = (sr2lnkreZ hk hL nc om η N es).nFam t
  hnB : h.nB = (sr2lnkreZ hk hL nc om η N es).nBlk t
  hWn : sr2lnkreDn18WnC L nc = (sr2lnkreΓ hk hL nc om η N es).nktW
  hrep : ∀ τ < m, sr2lnkrtTuAsTLBRep (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst pIn pOut nP qf τ

variable {hk hL nc om η N es}
variable {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {pIn pOut nP t : ℕ} {rad : ℕ}
    {φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {h : Sr2lnkrtTuHv} {m : ℕ} {FI : Sr2lnkrexrF} {wm : ℕ}

theorem bldRY_vT (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    (if sr2lnkrtTuAsNU5_sT (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf τ p = true then 1 else 0) =
      sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf)
        (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p := by
  have e := sr2lnkrtTuAsASMT6_hvT_of (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es) inst π F lst qf pIn pOut nP t φ S.HH
    (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc)
    (fun g hg => by unfold sr2lnkreWF; rw [sr2lnkre_getD_map hg]; rfl)
    (fun g hg => by unfold sr2lnkreWO; rw [sr2lnkre_getD_map hg]; rfl)
    (dg := dg) S.hdg (nT := h.nTg) (nF := h.nF) (nB := h.nB) S.hnTg S.hnF S.hnB S.hrep
    (vT := fun τ p => if sr2lnkrtTuAsNU5_sT (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf τ p = true then 1 else 0)
    (fun _ _ => rfl) τ hτ p hp
  rw [e]
  have hW : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = (sr2lnkreΓ hk hL nc om η N es).nktW := S.hWn
  unfold sr2lnkrtTuAsASMT6_vT
  rw [hW, S.hKc, S.ht, S.hks]
  rfl

theorem bldRY_vP (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    (if sr2lnkrtTuAsTQP (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ p = true then 1 else 0) =
      sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf)
        (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p := by
  have e := sr2lnkrtTuAsASMT6_hvP_of (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es) inst π F lst qf pIn pOut nP t φ S.HH
    (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc)
    (fun g hg => by unfold sr2lnkreWF; rw [sr2lnkre_getD_map hg]; rfl)
    (fun g hg => by unfold sr2lnkreWO; rw [sr2lnkre_getD_map hg]; rfl)
    (dg := dg) S.hdg (nT := h.nTg) (nF := h.nF) (nB := h.nB) S.hnTg S.hnF S.hnB S.hrep
    (vP := fun τ p => if sr2lnkrtTuAsTQP (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ p = true then 1 else 0)
    (fun _ _ => rfl) τ hτ p hp
  rw [e]
  have hW : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnP = (sr2lnkreΓ hk hL nc om η N es).nktW := S.hWn
  unfold sr2lnkrtTuAsASMT6_vP
  rw [hW, S.hKc, S.ht, S.hks]
  rfl

theorem bldRY_vE (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    (if sr2lnkrtTuAsNU5_sE (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf τ p = true then 1 else 0) =
      sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p := by
  have e := sr2lnkrtTuAsASMT6_hvE_of (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es) inst π F lst qf pIn pOut nP t φ S.hZ S.hb S.ho S.hE2 S.HH
    (WM0 := sr2lnkreWE0 L nc) (WM1 := sr2lnkreWE1 L nc) (HY := sr2lnkreHY L nc)
    (fun g hg => by rw [sr2lnkreWE0_get L nc hg]; rfl)
    (fun g hg => by rw [sr2lnkreWE1_get L nc hg]; rfl)
    (fun g hg => by
      have := sr2lnkreHY_get L nc (g := g) (q := 1) hg (by norm_num)
      rw [if_neg (by norm_num : ¬ (1 : ℕ) = 0)] at this
      exact this)
    (dg := dg) S.hdg (nT := h.nTg) (nF := h.nF) (nB := h.nB) S.hnTg S.hnF S.hnB S.hrep
    (vE := fun τ p => if sr2lnkrtTuAsNU5_sE (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf τ p = true then 1 else 0)
    (fun _ _ => rfl) τ hτ p hp
  rw [e]
  have hW : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnE = (sr2lnkreΓ hk hL nc om η N es).nktW := S.hWn
  unfold sr2lnkrtTuAsASMT6_vE
  rw [hW, S.hKc, S.ht, S.hks]
  rfl

theorem bldRY_bv (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) :
    decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = sr2lnkrtTuAsTQbb (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ := by
  rw [sr2lnkrtTuAsNU1_bv (sr2lnkreZ hk hL nc om η N es) t _ inst π F (S.hrep τ hτ)]
  cases sr2lnkrtTuAsTQbb (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ <;> simp

theorem bldRY_rs_pt (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    ((if decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = true then
        decide (sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)
      else decide (sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf)
        (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)) &&
      decide (sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf)
        (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = 1)) =
      decide (p ∈ sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ))
        (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1
        (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1
        (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1) := by
  obtain ⟨x, hxl, hxe, het⟩ := S.hrep τ hτ
  have hTr := sr2lnkrtTuAsASMT6_tr_etup (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F pIn pOut nP hxe
  rw [het] at hTr
  have key := sr2lnkrtTuAsASMT6_hrs (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf (fun _ => x) (fun _ => τ)
    (fun τ' => sr2lnkrtTuAsTQbb (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ') 1
    (fun τ' p => sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ' p)
    (fun τ' p => sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ' p)
    (fun τ' p => sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ' p)
    (fun _ _ => hxe) (fun _ _ => het.symm) (fun _ => rfl)
    (fun _ _ p' hp' => bldRY_vT S hτ hp') (fun _ _ p' hp' => bldRY_vE S hτ hp') (fun _ _ p' hp' => bldRY_vP S hτ hp') 0 (by norm_num) p hp
  rw [bldRY_bv S hτ]
  rw [hTr]
  exact key

theorem bldRY_wr_get (k : ℕ) (hk3 : k < 3) {g : ℕ} (hg : g < L.nb) :
    (Sr2lnkrtTuAsBldA.wr L nc k).getD g 0 = (sr2lnkreΓ hk hL nc om η N es).nktWd g k := by
  unfold Sr2lnkrtTuAsBldA.wr
  rw [sr2lnkre_getD_map hg]
  unfold Sr2lnklGeo.nktWd
  interval_cases k <;> rfl

theorem bldRY_Rv (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    decide (bldRM_Rv (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks h.Kc (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) p = 1) = decide (p ∈ (sr2lnkreΓ hk hL nc om η N es).nktReal t) := by
  have hG : Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := S.HH.G
  have hGL : L.nb = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := sr2lnkre_G nc η N es
  have e := sr2lnkrtTuNxRl_real (sr2lnkreΓ hk hL nc om η N es) t (WM0 := Sr2lnkrtTuAsBldA.wr L nc 0) (WM1 := Sr2lnkrtTuAsBldA.wr L nc 1)
    (WM2 := Sr2lnkrtTuAsBldA.wr L nc 2) hp (fun g hg => bldRY_wr_get 0 (by norm_num) (hGL ▸ hg)) (fun g hg => bldRY_wr_get 1 (by norm_num) (hGL ▸ hg))
    (fun g hg => bldRY_wr_get 2 (by norm_num) (hGL ▸ hg))
  have hW : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = (sr2lnkreΓ hk hL nc om η N es).nktW := S.hWn
  unfold bldRM_Rv
  rw [hW, S.hKc, hG, S.hks, e]
  by_cases hm : p ∈ (sr2lnkreΓ hk hL nc om η N es).nktReal t <;> simp [hm]

theorem bldRY_ns_pt (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {p : ℕ}
    (hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf)
      (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p =
      decide (p ∈ sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1) := by
  obtain ⟨x, hxl, hxe, het⟩ := S.hrep τ hτ
  have hTr := sr2lnkrtTuAsASMT6_tr_etup (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F pIn pOut nP hxe
  rw [het] at hTr
  have key := sr2lnkrtTuAsASMT6_hns (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf (fun _ => x) (fun _ => τ)
    (fun τ' => sr2lnkrtTuAsTQbb (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F τ') 1
    (fun τ' p => sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ' p)
    (fun τ' p => sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ' p)
    (fun τ' p => sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ' p)
    (fun _ _ => hxe) (fun _ _ => het.symm) (fun _ => rfl)
    (fun _ _ p' hp' => bldRY_vT S hτ hp') (fun _ _ p' hp' => bldRY_vE S hτ hp') (fun _ _ p' hp' => bldRY_vP S hτ hp') 0 (by norm_num) p hp
  unfold bldRM_NSm
  rw [bldRY_Rv S hp, bldRY_bv S hτ, hTr]
  exact key

theorem bldRY_rs_card (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    ((Finset.range Nn).filter fun p =>
      ((if decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = true then
        decide (sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)
      else decide (sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf)
        (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)) &&
      decide (sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf)
        (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = 1)) = true).card =
      (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hf⟩
    have := bldRY_rs_pt S hτ (hNn ▸ hp)
    rw [hf] at this
    exact of_decide_eq_true this.symm
  · intro hmem
    have hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t := by
      have h2 : p ∈ (sr2lnkreΓ hk hL nc om η N es).nktTgt ((sr2lnkreZ hk hL nc om η N es).fp t φ) t (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1 := (Finset.mem_inter.1 hmem).2
      exact Finset.mem_range.1 (sr2lnkrtEdZs_tgt_sub (sr2lnkreΓ hk hL nc om η N es) t _ _ h2)
    refine ⟨hNn ▸ hp, ?_⟩
    rw [bldRY_rs_pt S hτ hp]
    exact decide_eq_true hmem

theorem bldRY_ns_card (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    ((Finset.range Nn).filter fun p =>
      bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf)
      (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = true).card =
      (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hf⟩
    have := bldRY_ns_pt S hτ (hNn ▸ hp)
    rw [hf] at this
    exact of_decide_eq_true this.symm
  · intro hmem
    have hp : p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t := by
      have h2 : p ∈ (sr2lnkreΓ hk hL nc om η N es).nktReal t := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hmem).1).1
      exact Finset.mem_range.1 (Finset.mem_filter.1 h2).1
    refine ⟨hNn ▸ hp, ?_⟩
    rw [bldRY_ns_pt S hτ hp]
    exact decide_eq_true hmem

/-- `hcr` shape: `label.cR τ = 2^|filter| * (numR/PV+1)` (`PV := Γ.PV t`). -/
theorem bldRY_cR_eq (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F pIn pOut nP).cR τ =
      2 ^ ((Finset.range Nn).filter fun p =>
      ((if decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = true then
        decide (sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)
      else decide (sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf)
        (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p = 1)) &&
      decide (sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf)
        (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = 1)) = true).card * (numR / (sr2lnkreΓ hk hL nc om η N es).PV t + 1) := by
  rw [bldRY_rs_card S hτ hNn]
  rfl

/-- `hcj` shape: `label.cJ τ = SL * (AO * 2^|filter|)` with `SL = sr2lvgSL numJ nP`, `AO = sr2lnktAO Γ t nPv`. -/
theorem bldRY_cJ_eq (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F pIn pOut nP).cJ τ =
      sr2lvgSL numJ nP * (sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) t nPv * 2 ^ ((Finset.range Nn).filter fun p =>
      bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf)
      (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = true).card) := by
  rw [bldRY_ns_card S hτ hNn]
  rfl

/-- `cn` shape: `2^|filter NS| = 2^|NS (Tr τ)|` (the `I.cn` value via `bldH_hcnL`). -/
theorem bldRY_cn_eq (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) :
    2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1).card =
      2 ^ ((Finset.range Nn).filter fun p =>
      bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf)
      (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p = true).card := by
  rw [bldRY_ns_card S hτ hNn]

/-! ### decoder-field versions (pointwise ties `Q.xv qf τ = TLBXv ..` etc.) -/

theorem bldRY_vT_congr (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) {xv κv xv' κv' : ℕ → ℕ} {τ : ℕ}
    (hx : xv τ = xv' τ) (hkv : κv τ = κv' τ) (p : ℕ) :
    sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv' κv' τ p := by
  unfold sr2lnkrtTuAsASMT6_vT; rw [hx, hkv]

theorem bldRY_vP_congr (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) {lv k1 lv' k1' : ℕ → ℕ} {τ : ℕ}
    (hx : lv τ = lv' τ) (hkv : k1 τ = k1' τ) (p : ℕ) :
    sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv' k1' τ p := by
  unfold sr2lnkrtTuAsASMT6_vP; rw [hx, hkv]

theorem bldRY_vE_congr (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) {κv κv' : ℕ → ℕ} {τ : ℕ}
    (hkv : κv τ = κv' τ) (p : ℕ) :
    sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv' τ p := by
  unfold sr2lnkrtTuAsASMT6_vE; rw [hkv]

theorem bldRY_NSm_congr (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (wr0 wr1 wr2 : List ℕ)
    {xv κv bv lv k1 xv' κv' bv' lv' k1' : ℕ → ℕ} {τ : ℕ}
    (hx : xv τ = xv' τ) (hkv : κv τ = κv' τ) (hb : bv τ = bv' τ) (hl : lv τ = lv' τ) (h1 : k1 τ = k1' τ) (p : ℕ) :
    bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv' κv' bv' lv' k1' τ p := by
  unfold bldRM_NSm
  rw [bldRY_vP_congr sg Λ ks dg h hl h1, bldRY_vE_congr sg Λ ks dg h hkv, bldRY_vT_congr sg Λ ks dg h hx hkv, hb]

/-- `hcr` for decoder fields `xv .. k1` that agree with `TLB*` at `τ`. -/
theorem bldRY_cR_Q (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) {xv κv bv lv k1 : ℕ → ℕ}
    (hx : xv τ = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf τ) (hkv : κv τ = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf τ)
    (hb : bv τ = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) (hl : lv τ = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ)
    (h1 : k1 τ = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) :
    (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F pIn pOut nP).cR τ =
      2 ^ ((Finset.range Nn).filter fun p =>
      ((if decide (bv τ = 1) = true then
        decide (sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h κv τ p = 1)
      else decide (sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h xv κv τ p = 1)) &&
      decide (sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h lv k1 τ p = 1)) = true).card * (numR / (sr2lnkreΓ hk hL nc om η N es).PV t + 1) := by
  rw [bldRY_cR_eq S hτ hNn]
  refine congrArg (fun c => 2 ^ c * (numR / _ + 1)) (congrArg Finset.card (Finset.filter_congr ?_))
  intro p _
  rw [hb, bldRY_vE_congr _ Λ ks dg h hkv, bldRY_vT_congr _ Λ ks dg h hx hkv, bldRY_vP_congr _ Λ ks dg h hl h1]

theorem bldRY_cJ_Q (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) {xv κv bv lv k1 : ℕ → ℕ}
    (hx : xv τ = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf τ) (hkv : κv τ = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf τ)
    (hb : bv τ = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) (hl : lv τ = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ)
    (h1 : k1 τ = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) :
    (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F pIn pOut nP).cJ τ =
      sr2lvgSL numJ nP * (sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) t nPv * 2 ^ ((Finset.range Nn).filter fun p =>
      bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) xv κv bv lv k1 τ p = true).card) := by
  rw [bldRY_cJ_eq S hτ hNn]
  refine congrArg (fun c => sr2lvgSL numJ nP * (sr2lnktAO _ t nPv * 2 ^ c)) (congrArg Finset.card (Finset.filter_congr ?_))
  intro p _
  rw [bldRY_NSm_congr _ Λ ks dg h _ _ _ hx hkv hb hl h1]

theorem bldRY_cn_Q (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) {Nn : ℕ}
    (hNn : Nn = (sr2lnkreΓ hk hL nc om η N es).nktNPos t) {xv κv bv lv k1 : ℕ → ℕ}
    (hx : xv τ = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf τ) (hkv : κv τ = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf τ)
    (hb : bv τ = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) (hl : lv τ = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ)
    (h1 : k1 τ = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf τ) :
    2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ).2.2.1).card =
      2 ^ ((Finset.range Nn).filter fun p =>
      bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
      (Sr2lnkrtTuAsBldA.wr L nc 2) xv κv bv lv k1 τ p = true).card := by
  rw [bldRY_cn_eq S hτ hNn]
  refine congrArg (fun c => 2 ^ c) (congrArg Finset.card (Finset.filter_congr ?_))
  intro p _
  rw [bldRY_NSm_congr _ Λ ks dg h _ _ _ hx hkv hb hl h1]

end Sem

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRM e: re-basing `b.Tf/hsub/hf` on `ASMSaved.saved` (the NL Holds), primed (`ModSr2LayNestedKindRamTuAsASMBldRMe`)

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE
| item | statement | status |
|---|---|---|
| `bldRM_labels_holds` | NL Holds `μ3 (labelA g + i) = nl i` from `saved Mfr C E tags labels μ1` and the chain-B ext `Ext PB D B0 C μ1 μ3` | DERIVED (`Prefill.cells`) |
| `bldRM_tags_holds` | `hLμ` cells `μ3 (g.ex 37 + i) = lam i` from the same | DERIVED (`Prefill.tag_cells`) |
| `bldRM_hf` | `ChACHolds μ3 (NU1Tabs h pl ++ [labels g nl])` from `ChBPost` (`hq.A.ext`), the chain-B frame `ASMCFr μ2 μ3`, the ID cells at `μ2`, the 15 `pl` ties | DERIVED (`ASMS7_hfNU1` + `bldRM_labels_holds`) |
| `bldRM_hsub_cons` | membership: `t ∈ doneIB'` with `doneIB' = labels :: done` iff `t = labels ∨ t ∈ done` | DERIVED |

## FINDING 1 (design change; consumers must adopt)
`b : ∀ μ1 μ2, RPGMfr μ1 → R1Post μ1 μ2 → ..` cannot have `Tf` containing the NL table: `RPGMfr μ1` freezes `μ1` to `I.mem μ'` (the loader post) off the scratch,
which says nothing about the NL (`labelA ..`) and tag (`ex 37 ..`) cells.
So `BldRPHRes.fr/.b` must read `Mfr'` in place of `RPGMfr μ Scr Dpv PB P np` (types `Sr2lnkrtTuAsASMBldRPHRes`, `BldRPHTy`), `doneIB` there is `done0 ++ [REP] ++ B4Tabs` (NO NL),
and `bcall` returns `WP8Mt Mfr PB D B0 E (labels g nl :: done)`: the IB stage's `doneIB` is `labels g nl :: done` with `labels g nl = (labelA g, g.nT, nl)`
and `nl = TMNlv h pl` (`BldI_mem_nl` must be restated at `labelA g`).

## FINDING 2 (`hf` is under-specified: it is FALSE-looking as stated)
`R1Res.b.hf : ∀ μ3, ChBPost PB D B0 E μ1 μ3 .. → ChACHolds μ3 Tf` does not mention `μ2`. The ID table (in `NU1Tabs`) lies inside the layout `[B0, ChAE)`, so
`ChBPost.A.ext` says nothing about it and `ChBPost.A` has no ID field: `μ3 (ID + c) = c` needs the chain-B frame `ASMCFr PB B0 z μ2 μ3` plus the ID cells of the chain-A post at `μ2`.
FIX: `hf : ∀ μ3, ASMCFr PB B0 z μ2 μ3 → (∃ qf .., ChBPost ..) → ChACHolds μ3 Tf` (the hypothesis `ASMCFr` is what `ASMC_hB` provides).

## The 15 `pl` ties of `bldRM_hf` (`eID eCR eCJ eOJ eOW tcr tcj toj tow txv tκ tbb tlv tdw tk1`)
Structural (`eID eCR eCJ eOJ eOW`): `rfl` at `pl = bldBpl B H U Dt` (BldBa table: `hIDt hCRt hCJt` rfl, checked); `eOJ eOW` by the same NU2Pl field definitions (NOT re-checked here).
Value ties (`tcr tcj`: via `BldGQTie` (`Q.cr = label.cR`, `Q.cj = label.cJ`) and the `if τ < nT` of `NU5Pl`; `toj tow`: via `bldBoff/bldBpj` = prefix sums vs the `off pj` of `ChAPost` (`offStep`, `off0`);
`txv tκ tbb tlv tdw tk1`: `pl.xv.. = Q.xv qf ..` with `Q = bldG_Q0d I (bldH_canon ..) sz`, `qf = U.qf` on `τ < nT`, which needs `qf τ = U.qf τ` from the canonical `qf` (`BldI_qfc`, `Qf0`)).
None of the 10 value ties is proved here.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section
open Sr2lnkrtTuAsPrefill


theorem bldRM_tags_holds {PB D B0 C E : ℕ} {Mfr : (ℕ → ℤ) → Prop} {g : Sr2lnkrtTuHv} {lam nl : ℕ → ℕ}
    {μ₁ μ₃ : ℕ → ℤ} (hb : E ≤ PB) (ht : g.ex 37 = C) (he : C + g.nTg ≤ E)
    (hm : saved Mfr C E (tags g lam) (labels g nl) μ₁) (hx : Sr2lnkrtTuExt PB D B0 C μ₁ μ₃) :
    ∀ i < g.nTg, μ₃ (g.ex 37 + i) = (lam i : ℤ) :=
  tag_cells hb ht he hm hx



end
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRM f: primed `BldRPHRes'` / `BldRPHTy'` with the `saved` memory class, and `bldRPH_R1b'` (`ModSr2LayNestedKindRamTuAsASMBldRMf`)

Prefix `bldRM_` / names with suffix `M`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE (primed name -> original, change)
| primed | original | change |
|---|---|---|
| `bldRM_Mfr' μ Scr Dpv PB P np B0 z E g lam nl` | `ASMRPGMfr μ Scr Dpv PB P np` | `Prefill.saved (ASMRPGMfr ..) (ChAE B0 z) E (tags g lam) (labels g nl)` |
| `Sr2lnkrtTuAsASMBldRPHResM g lam nl` | `BldRPHRes` | the `Mfr` of `fr`, `b` (hyp `μ1`) is `bldRM_Mfr'`; extra explicit binders `g lam nl` (`g` = the B-call header, `g.ex 37 = ChAE`; `lam nl` the tag/NL table values); `E` is the `saved` endpoint (`liveEnd`) |
| `Sr2lnkrtTuAsASMBldRPHTyM g lam nl` | `BldRPHTy` | `R1Res .. (Mfr := bldRM_Mfr' ..)`; `doneIB` is the list WITHOUT the NL entry (`done0 ++ [REP] ++ B4Tabs`) |
| `bldRM_hed'` | `bldRPG_hed` | at `saved` memory (cells `> liveEnd`) |
| `bldRPH_R1bM` | `bldRPH_R1b` | at the primed types; only `hed` changes |
NOTE (correction of BldRMe finding 2): `R1Res.b.hf` ALREADY carries `ASMCFr PB B0 z μ2 μ3 ∧ REP cells` inside its `ChBPost` conjunction (the line is long); no change to `hf` is needed.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- **The memory class of the R1 record under the saved-tables design.** -/
abbrev bldRM_Mfr' (μ : ℕ → ℤ) (Scr Dpv PB P np B0 : ℕ) (z : Sr2lnkrtTuSz) (E : ℕ) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) :
    (ℕ → ℤ) → Prop :=
  Sr2lnkrtTuAsPrefill.saved (sr2lnkrtTuAsASMRPGMfr μ Scr Dpv PB P np) (sr2lnkrtTuChAE B0 z) E
    (Sr2lnkrtTuAsPrefill.tags g lam) (Sr2lnkrtTuAsPrefill.labels g nl)

structure Sr2lnkrtTuAsASMBldRPHResM (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) (pπ : Fin numJ → Fin PA) (pF : Sr2lcFrame q.numR numJ PA) (plst : List (Sr2lcEdge q.numR numJ PA)) (pφ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es)) (pnE : ℕ) (pnI : ℕ) (psp : Sr2lnkrtTuAsHSpec) (pΛ : Sr2lnkrexrL) (pks : ℕ → ℕ) (pdg : ℕ → ℕ) (pDm : ℕ) : Type where
  fr : ∀ μ1, (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) μ1 → Sr2lnkrtTuAsASMBldHFr2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb μ1 Tfr psp pΛ pks pdg pDm
  b : ∀ μ1 μ2, (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsASMBldHBk2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB pπ pF plst pφ pnE pnI

abbrev Sr2lnkrtTuAsASMBldRPHTyM (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type :=
  Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) Tfr Tb S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldRM_hed' (U : I.EdgeData μ' CLS nE nT) {E B0 Es : ℕ} (hEs : Es ≤ I.EDG + 1) (he : E ≤ I.EDG)
    {g : Sr2lnkrtTuHv} {lam nl : ℕ → ℕ} {C : ℕ}
    (μ1 : ℕ → ℤ) (hm : Sr2lnkrtTuAsPrefill.saved (I.RPGMfr μ') C Es (Sr2lnkrtTuAsPrefill.tags g lam) (Sr2lnkrtTuAsPrefill.labels g nl) μ1) :
    ∀ i < nE, (I.EDG + 1 + 5 * i + 4 < B0 ∨ E ≤ I.EDG + 1 + 5 * i + 4) ∧
      I.EDG + 1 + 5 * i + 4 < I.PB ∧ μ1 (I.EDG + 1 + 5 * i + 4) = (U.tau i : ℤ) ∧ U.tau i < nT := by
  intro i hi
  obtain ⟨μ1', hm', hag⟩ := hm.1
  obtain ⟨a, b, c, d⟩ := bldRPG_hed U he μ1' hm' i hi
  refine ⟨a, b, ?_, d⟩
  rw [hag _ (Or.inr (by omega))]
  exact c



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


/-! # BLDRM g: primed `BldRO` B6 (`sr2lnkrtTuAsASMBldRO_B6M`) under the saved-tables design (`ModSr2LayNestedKindRamTuAsASMBldRMg`)

Prefix `bldRM_` / `..B6M`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE (change vs `sr2lnkrtTuAsASMBldRO_B6`)
| item | change |
|---|---|
| `R1` (and `R0`'s program `pB1`) | `R1Res .. (Mfr := saved Mfr (ChAE B0 z) E (tags g lam) (labels g nl))`, program `pB1 = WP1pB hT` (the bare B body, `hpB1`), `Tb := TB`, `doneIB := done` (NO NL entry) |
| `Mt`, `doneIB` of the output | `WP8Mt Mfr PB D B0 E (labels g nl :: done)`; `hsub : done0 ⊆ done` |
| `hB` | from `Prefill.bcall` (with `hr` := `ASMC_hB` of `R1_R1` at `Mfr'`), depth `d + 1` of the B call; time `T` with `240 + TL + TN + TB ≤ T` |
| `ib` | the IB stage record at `doneIB' = labels g nl :: done` (`ChAStuff` at that list) |
| NEW residual fields | `hl` (lam call `Meets .. pLam (d+2) (lamVals g B0 PB) μ₂ TL (KPost ..)`), `hn` (NL stage `ChAStuff` at `NU1P hT 7`), `hp`, `hbare`, `hw0 hw1 hw2 hlE hdl hmk hnw hbE` |
`g = bldRM_gB ..` = `TP13hB .. (TP13ExB .. (ChAE B0 z))` (the B-call header, `g.ex 37 = ChAE B0 z` by `rfl`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The B-call header `g`. -/
abbrev bldRM_gB (B0 : ℕ) (z : Sr2lnkrtTuSz) (Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR N nE CLS nTg pO : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR
    (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))

/-- **B6M**. -/
theorem sr2lnkrtTuAsASMBldRO_B6M {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P' : Program}
    {d pB pB1 PB D B0 E : ℕ} {z : Sr2lnkrtTuSz} {P Ph t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ} {tau : ℕ → ℕ}
    {Q0 : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ : ℕ → ℤ} {Scr Dpv np : ℕ} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    {done done0 : List Sr2lnkrtTuChATab} {nT pIB Tfr TB T Tib pFr CRa TL TN hT pLam : ℕ} {lam nl : ℕ → ℕ} {qf : ℕ → ℕ}
    {S0 : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S0 L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {Nr : ℕ} {es : List ℕ} {hnc : 0 < nc} {hη : 0 ≤ η} {numI w : ℕ} {inst : SrListInst q.numR numI numJ w}
    {Mfr : (ℕ → ℤ) → Prop}
    (hEle : sr2lnkrtTuChAE B0 z ≤ E) (hChAE : sr2lnkrtTuChAE B0 z ≤ lim.space)
    (hpFr : pFr = hb + 61) (hS : lim.space = S) (hW : lim.word = W)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO i : ℕ) : ℤ) ≤ W)
    (hMfrC : ∀ μ1 : ℕ → ℤ, sr2lnkrtTuAsASMRPGMfr μ Scr Dpv P Ph np μ1 → Mfr μ1)
    (hFo0 : ∀ μ1, Mfr μ1 → ∀ x, x < PB → μ1 x = μ x)
    (R0 : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P' d pB1 PB D B0 (sr2lnkrtTuChAE B0 z) z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
      (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) tau Q0 hb Tfr Mfr (sr2lnkrtTuAsASMR1Mb Mfr PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0))
    (R1 : Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB1 PB D B0 (sr2lnkrtTuChAE B0 z) z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
      (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (Sr2lnkrtTuAsPrefill.saved Mfr (sr2lnkrtTuChAE B0 z) E (Sr2lnkrtTuAsPrefill.tags (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) lam) (Sr2lnkrtTuAsPrefill.labels (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) nl)) Tfr TB S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) done)
    (ib : ∀ μ1, Mfr μ1 → ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P' d PB D B0 E μ1 s (Sr2lnkrtTuAsPrefill.labels (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) nl :: done) ∧
      s.A = q.ibA ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [q.ibA, CRa, q.nlA] ∧ s.p = pIB ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = u.ibA + u.nT ∧ (s.val i : ℤ) = (u.FiIB : ℤ)))
    (hsub : ∀ t ∈ done0, t ∈ done)
    (hpB1 : pB1 = sr2lnkrtTuAsWP1pB hT)
    (hmk : z.nMK = nF * z.nI) (hnw : z.nW = 3 * nB) (hbE : E ≤ PB)
    (hdl : d + 1 < lim.depth) (hw0 : 13 ≤ lim.word)
    (hw1 : ((Sr2lnkrtTuAsPrefill.labelA (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) : ℕ) : ℤ) ≤ lim.word) (hw2 : ((Sr2lnkrtTuAsPrefill.idA (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) : ℕ) : ℤ) ≤ lim.word)
    (hlE : Sr2lnkrtTuAsPrefill.labelA (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) + (((bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)).nT) ≤ E)
    (hp : P'[pB]? = some (Sr2lnkrtTuAsPrefill.body hT pLam))
    (hbare : P'[sr2lnkrtTuAsWP1pB hT]? = some (sr2lnkrtTuAsTP15BBody hT))
    (hl : ∀ μ₁, Mfr μ₁ → ∀ μ₂, Sr2lnkrtTuExt PB D B0 E μ₁ μ₂ →
      Meets lim P' pLam (d + 1 + 1) (Sr2lnkrtTuAsPrefill.lamVals (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) B0 PB) μ₂ TL
        (sr2lnkrtTuKPost PB D (((bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)).ex 37) (((bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)).nTg) B0 (sr2lnkrtTuHvL (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) 0 0 0) lam μ₂))
    (hn : ∀ μ₁, Mfr μ₁ → ∀ qf : ℕ → ℕ,
      (∀ i < z.nT, qf i < z.nE ∧ tau (qf i) = i) → (∀ i, z.nT ≤ i → qf i = 0) →
      (∀ i < z.nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE i) →
      Sr2lnkrtTuChAStuff lim P' (d + 1) PB D B0 E μ₁
        ⟨sr2lnkrtTuAsNU1P hT 7, Sr2lnkrtTuAsPrefill.labelA (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO), ((bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)).nT, B0, sr2lnkrtTuHvL (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) (Sr2lnkrtTuAsPrefill.idA (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)) ((bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO)).nT 1, nl, TN⟩
        (Sr2lnkrtTuAsPrefill.inputs B0 z (Q0.bv qf)))
    (ht : 240 + TL + TN + TB ≤ T)
    (eEO : μ (q.EO + q.numR) = q.psEIc) (xEO : q.EO + q.numR < PB) (yEO : q.EO + q.numR < B0 ∨ E ≤ q.EO + q.numR)
    (eLO : μ (q.LO + q.numRJ) = q.lvN) (xLO : q.LO + q.numRJ < PB) (yLO : q.LO + q.numRJ < B0 ∨ E ≤ q.LO + q.numRJ) :
    Sr2lnkrtTuAsASMBldROOut lim P' d μ Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 z pFr pB pIB Tfr T Tib
      Mfr (sr2lnkrtTuAsASMR1Mb Mfr PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0)
      (sr2lnkrtTuAsWP8Mt Mfr PB D B0 E (Sr2lnkrtTuAsPrefill.labels (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) nl :: done)) (sr2lnkrtTuAsASMBldROMu Mfr PB D B0 E done0 (u.ibA + u.nT) u.FiIB) q u.FiIB u PB D E done0 (Sr2lnkrtTuAsPrefill.labels (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) nl :: done) POOL hb CRa Q0 qf := by
  have R1c := sr2lnkrtTuAsASMR1_R1 (hd := R0.hd4) (hS := hS) (hW := hW) (hSLe := rfl) (hAOe := rfl) (hh := rfl) (hzW := rfl) (hzN := rfl) (hzJ := rfl) (hnbE := rfl) (hnbOE := rfl) R1
  refine ⟨hMfrC, sr2lnkrtTuAsASMR1_hMb z Ph t Kc FR nF nB PV PA _ _ _ EDG POOL q.numR tau Q0, sr2lnkrtTuAsASMS2_hspO B0 z hChAE, ?_, ?_, fun _ h => h, fun _ h => h.2, ?_, ?_⟩
  · intro μ3 hm args hargs
    exact sr2lnkrtTuAsASMBldRO_hIB (A := q.ibA) (n := nT + 1) (H := B0) (hv := [q.ibA, CRa, q.nlA]) (p := pIB) ib (fun t ht => List.mem_cons_of_mem _ (hsub t ht)) μ3 hm args hargs
  · intro μ3 hm
    exact sr2lnkrtTuAsASMBldRO_hMt hFo0 eEO eLO xEO yEO xLO yLO μ3 hm
  · intro μ1 hm args hargs
    have H := sr2lnkrtTuAsASMS7_hFr R0 hS hW hex μ1 hm args hargs (qf := qf)
    rwa [hpFr]
  · subst hpB1
    have hr : ∀ μ₄, sr2lnkrtTuAsASMR1Mb (Sr2lnkrtTuAsPrefill.saved Mfr (sr2lnkrtTuChAE B0 z) E (Sr2lnkrtTuAsPrefill.tags (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) lam) (Sr2lnkrtTuAsPrefill.labels (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) nl))
        PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ₄ → ∀ args,
        Sr2lnkrtTuAsTP12BOk PB B0 z (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) numJ nP PA POOL args →
        Meets lim P' (sr2lnkrtTuAsWP1pB hT) (d + 1) args μ₄ TB (fun r μ₅ => r = 0 ∧ sr2lnkrtTuAsWP8Mt
          (Sr2lnkrtTuAsPrefill.saved Mfr (sr2lnkrtTuChAE B0 z) E (Sr2lnkrtTuAsPrefill.tags (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) lam) (Sr2lnkrtTuAsPrefill.labels (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO) nl))
          PB D B0 (sr2lnkrtTuChAE B0 z) done μ₅) :=
      fun μ₄ hm args hok => sr2lnkrtTuAsASMC_hB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1c μ₄ hm args hok
    intro μ2 hm args hok
    exact Sr2lnkrtTuAsPrefill.bcall (h := sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) (g := (bldRM_gB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR N nE CLS nTg pO))
      (τ := tau) (Q := Q0) (hh := rfl) hmk hnw hbE rfl hlE hdl hw0 hw1 hw2 hp hbare hl hn hr ht μ2 hm args hok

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


/-! # BLDRM h: primed `BldI` list lemmas for `doneIB' = labels g nl :: done` (`ModSr2LayNestedKindRamTuAsASMBldRMh`)

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.

## TABLE
| primed | original | change |
|---|---|---|
| `bldRM_done` | the R1-level `done` | `done0 ++ [REP] ++ B4Tabs` (no NL entry) |
| `bldRM_doneIB` | `BldI_doneIB` | `(labelA g, g.nT, nl) :: bldRM_done ..` |
| `bldRM_hsub` | `BldI_hsub` | `done0 ⊆ doneIB'` |
| `bldRM_mem_cr` | `BldI_mem_cr` | CR table `∈ doneIB'` |
| `bldRM_mem_nl` | `BldI_mem_nl` | `(labelA g, nT, nl) ∈ doneIB'` (head of the list); with `labelA g = q.nlA` it is `hmy` of `BldI_ib` |
| `bldRM_hdone_cons` | (new) | the `hdone` bounds of `BldIIb` for `labels :: done` from those of `done` and the label-table bounds |
`BldI_ib` (generic in `done`) and `bldRO_hdn_of_chain` (only about `done0`) are reused unchanged at `done := bldRM_doneIB ..`; `BldI_chain` is unchanged.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The R1-level done list (no NL entry). -/
def bldRM_done (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (off pj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  sr2lnkrtTuAsASMBldI_done0 B0 z h hb Q qf ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] ++
    sr2lnkrtTuAsASMS2B4Tabs B0 z h off pj rclv vofv inv0 jofv

/-- The IB-level done list `labels g nl :: done`. -/
def bldRM_doneIB (g : Sr2lnkrtTuHv) (nl : ℕ → ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (off pj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  Sr2lnkrtTuAsPrefill.labels g nl :: bldRM_done B0 z h hb Q qf off pj rclv vofv inv0 jofv

section
variable (g : Sr2lnkrtTuHv) (nl : ℕ → ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (off pj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ)

theorem bldRM_hsub : ∀ t ∈ sr2lnkrtTuAsASMBldI_done0 B0 z h hb Q qf,
    t ∈ bldRM_doneIB g nl B0 z h hb Q qf off pj rclv vofv inv0 jofv := by
  intro t ht
  unfold bldRM_doneIB bldRM_done
  simp [ht]


theorem bldRM_mem_cr :
    (sr2lnkrtTuChACR B0 z, z.nT, Q.cr) ∈ bldRM_doneIB g nl B0 z h hb Q qf off pj rclv vofv inv0 jofv := by
  apply bldRM_hsub
  simp [sr2lnkrtTuAsASMBldI_done0, sr2lnkrtTuAsTLFL, sr2lnkrtTuChACTab, sr2lnkrtTuAsTLFsSix]

theorem bldRM_mem_nl :
    Sr2lnkrtTuAsPrefill.labels g nl ∈ bldRM_doneIB g nl B0 z h hb Q qf off pj rclv vofv inv0 jofv := by
  unfold bldRM_doneIB
  simp

theorem bldRM_mem_nl' {Y nT : ℕ} (hY : Sr2lnkrtTuAsPrefill.labelA g = Y) (hn : g.nT = nT) :
    (Y, nT, nl) ∈ bldRM_doneIB g nl B0 z h hb Q qf off pj rclv vofv inv0 jofv := by
  subst hY hn
  exact bldRM_mem_nl g nl B0 z h hb Q qf off pj rclv vofv inv0 jofv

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


/-! # BLDRM i: the `pl` ties of `bldRM_hf` at the placement `NU5Pl` (`ModSr2LayNestedKindRamTuAsASMBldRMi`)

Prefix `bldRM_`. Agent BLDRM. Backups `/tmp/asmBLDRMbak/`.
`pl := NU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf' off' pj' ER xq a1q PHa vofB rclB S0` (`qf' = U.qf`, `off' pj'` the prefix sums `bldBoff/bldBpj`),
and the chain-B parameters are `off = XpV Q.cr 1`, `pj = XpV Q.cj 1`, `cr = Q.cr`, `cj = Q.cj`, `xv = Q.xv qf` ..., `qf` the chain's `qf`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)


/-- `XpV x 1` is the prefix sum (links `bldBoff`/`bldBpj` to the chain's `off pj`). -/
theorem bldRM_XpV_one (x : ℕ → ℕ) (i : ℕ) : sr2lnkrtTuXpV x (fun _ => 1) i = ∑ j ∈ Finset.range i, x j := by
  simp [sr2lnkrtTuXpV]

theorem bldRM_ties_cols (qc : ℕ → ℕ) {τ : ℕ} (hq : qc τ = qf τ) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    pl.xv τ = sr2lnkrtTuAsTLBXv Z t lst qc τ ∧ pl.κv τ = sr2lnkrtTuAsTLBKv Z t lst qc τ ∧
    pl.lv τ = sr2lnkrtTuAsTLBLv Z t π lst qc τ ∧ pl.k1 τ = sr2lnkrtTuAsTLBK1 Z t π lst qc τ ∧
    pl.dw τ = sr2lnkrtTuLayDWE B0 z + qc τ * z.nW := by
  intro pl
  have e : sr2lnkrtTuAsTLBA lst qc τ = sr2lnkrtTuAsTLBA lst qf τ := by unfold sr2lnkrtTuAsTLBA; rw [hq]
  have e1 : sr2lnkrtTuAsTLBA1 π lst qc τ = sr2lnkrtTuAsTLBA1 π lst qf τ := by unfold sr2lnkrtTuAsTLBA1; rw [hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show sr2lnkrtTuAsTLBXv Z t lst qf τ = _
    unfold sr2lnkrtTuAsTLBXv; rw [e]
  · show sr2lnkrtTuAsTLBKv Z t lst qf τ = _
    unfold sr2lnkrtTuAsTLBKv; rw [e]
  · show sr2lnkrtTuAsTLBLv Z t π lst qf τ = _
    unfold sr2lnkrtTuAsTLBLv; rw [e1]
  · show sr2lnkrtTuAsTLBK1 Z t π lst qf τ = _
    unfold sr2lnkrtTuAsTLBK1; rw [e1]
  · show sr2lnkrtTuLayDWE B0 z + qf τ * z.nW = _
    rw [hq]

theorem bldRM_tie_bb (qc : ℕ → ℕ) {τ pIn' pOut' nP' : ℕ} (hq : qc τ = qf τ)
    (hr : sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qc τ) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (if pl.bb τ then 1 else 0 : ℕ) = sr2lnkrtTuAsTLBBv Z t π lst qc τ := by
  intro pl
  rw [sr2lnkrtTuAsNU1_bv Z t fp inst π F hr]
  rfl

theorem bldRM_ties_cc {cr cj : ℕ → ℕ}
    (hcr : ∀ τ < h.nT, cr τ = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR τ)
    (hcj : ∀ τ < h.nT, cj τ = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cJ τ) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ < h.nT, pl.cr τ = cr τ) ∧ (∀ τ < h.nT, pl.cj τ = cj τ) := by
  intro pl
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [hcr τ hτ]; show (if τ < h.nT then _ else 0) = _
    rw [if_pos hτ]; rfl
  · rw [hcj τ hτ]; show (if τ < h.nT then _ else 0) = _
    rw [if_pos hτ]; rfl

theorem bldRM_ties_off {offc pjc : ℕ → ℕ}
    (hoff : ∀ τ ≤ h.nT, off τ = offc τ) (hpj : ∀ τ ≤ h.nT, pj τ = pjc τ) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ ≤ h.nT, pl.oj τ = pjc τ) ∧ (∀ τ ≤ h.nT, pl.ow τ = offc τ) := by
  intro pl
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [← hpj τ hτ]; show (if τ ≤ h.nT then _ else 0) = _
    rw [if_pos hτ]; rfl
  · rw [← hoff τ hτ]; show (if τ ≤ h.nT then _ else 0) = _
    rw [if_pos hτ]; rfl

end

section cast
variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ) {numR numJ n m : ℕ}

/-- The `nPv` cast is invisible to the `TLB*` columns. -/
theorem bldRM_cast_cols (e : n = m) (lst : List (Sr2lcEdge numR numJ n)) (π : Fin numJ → Fin n) (qf : ℕ → ℕ) (τ : ℕ) :
    sr2lnkrtTuAsTLBXv Z t (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBXv Z t lst qf τ ∧
    sr2lnkrtTuAsTLBKv Z t (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBKv Z t lst qf τ ∧
    sr2lnkrtTuAsTLBLv Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBLv Z t π lst qf τ ∧
    sr2lnkrtTuAsTLBK1 Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBK1 Z t π lst qf τ ∧
    sr2lnkrtTuAsTLBBv Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBBv Z t π lst qf τ := by
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end cast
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


/-! # BLDRY c: instance-level label ties and the primed `BldRQHb` (`BldRYHb`)

Prefix `bldRY_`. Agent BLDRY, 2026-12-24. Backups `/tmp/asmBLDRYbak/`.
TABLE (`BldRQHb` -> `BldRYHb`)
| field of `BldRQHb` | status |
|---|---|
| `Rc.sg wr0 wr1 wr2 Nn` | CANONICAL: `BldA.sg`, `BldA.wr 0/1/2`, `Nn` parameter (must be `Γ.nktNPos steps`, see FINDING) |
| `des` | DERIVED (`bldRQ_desC`, needs `hΛ : Dt.Λ = Λt` and `hfx : (A.sp I.nl).fx = BldA.fx`) |
| `numR PV SL AO`, `hnR hPV hSL hAO` | CHOSEN `h.nR h.PV h.SL h.AO` (the four ties are `rfl`) |
| `X Y` | CHOSEN `X := h.nR`, `Y := h.PV` (`hX hY` are `le_rfl`) |
| `CbR CbN CbJ`, `hCbR hCbN hCbJ` | CHOSEN `Nn` (`card_filter_le`, `card_range`) |
| `hcr hcn hcj` | DERIVED (`bldRY_hcr/hcn/hcj` from `BldRYTies` + `bldRY_cR_Q` ..) |
| `htR htN htJ` | DERIVED from `BldRYTimes` (primed `BldRKTimes`, `rfl`) |
| `hP1 hW hNW hNx hWN hWJ` | RESIDUAL numerics (`hP1` DERIVABLE at the instance: `PV_pos`) |
FINDING (needs main): `hNx : h.ex 0 = Rc.Nn` and `(rkH I nE CLS).ex 0 = I.N` (`TP13Ex0 (I.N) ..`, slot 0), while the semantic lemma (T6d `hvT_of`..) needs
`Rc.Nn = Γ.nktNPos I.steps` (positions `p < nktNPos`; `filter (range Nn)` counts `p` beyond `nktNPos` otherwise, where the builder values are not controlled).
So the front header slot 0 must carry `Γ.nktNPos I.steps` (i.e. `TP13Ex0 (Γ.nktNPos I.steps) ..`), not `I.N`.  Exact false-unless term: `I.N = (sr2lnkreΓ hk hL nc om η I.N I.es).nktNPos I.steps`.
Remaining residual numerics: `hP1 hW hNW hNx hWN hWJ` (BldRYHb), `BldRYRec.{Wm w0 w1 w2 M NT NE NP NR}`, and `BldRYTies` (hG hks hdgT hom), `hQc`, `hNn`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The sig numerics (BLDFIN repair): `J Wm Rm M X wm wm0 wm1 wy` enter only the Props `ChAMkT/E` and the times `ASMT6_t*`, never the
program text (`WP5d_eT/eE/eP` read only the tables and `sig_WnT`); `Wn` stays the N-free constant of `BldA.nu`. -/
structure BldRYNum where
  sJ : ℕ
  sWm : ℕ
  sRm : ℕ
  sM : ℕ
  sX : ℕ
  swm : ℕ
  swm0 : ℕ
  swm1 : ℕ
  swy : ℕ

/-- The sig record with producer-chosen numerics (tables and `Wn` as the canonical `BldA.sg`). -/
def bldRY_sg (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (n : BldRYNum) : Sr2lnkrtTuAsWP5aFree :=
  sr2lnkrtTuAsWP5dSig L nc om ⟨n.sJ, n.sWm, n.sRm, n.sM, n.sX, n.swm, n.swm0, n.swm1, n.swy, Sr2lnkrtTuAsBldA.Wn L nc⟩

/-- The canonical mask-record data (`sg wr0 wr1 wr2 Nn` fixed; the numerics are the residual). -/
structure BldRYRec {L : Sr2LaySpec} {nc : ℕ} (om : Sr2lnkxOm L nc) (Nn : ℕ) (lim : Limits) (h : Sr2lnkrtTuHv) (zz : Sr2lnkrtTuSz) (tau : ℕ → ℕ)
    (Q : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  nu : BldRYNum
  /-- The `X` numeric (`:= I.Zfront` at the instance). -/
  Xz : ℕ
  /-- BLDMJ tie: the same numerics as the RA tail (`bldMJ_sg`, `S := lim.space`; see `bldMJ_nu`, `bldMJ_sg_eq`). -/
  hnu : bldRY_sg L nc om nu = bldMJ_sg L nc om lim.space Xz
  Wm : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  M : ℕ
  NT : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkT lim.word Λ (bldRY_sg L nc om nu).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.xv qf) (Q.κv qf) (bldRY_sg L nc om nu).sig_TabT
      (bldRY_sg L nc om nu).sig_MetaT (bldRY_sg L nc om nu).sig_WM0T (bldRY_sg L nc om nu).sig_WM1T (bldRY_sg L nc om nu).sig_JT
      (bldRY_sg L nc om nu).sig_WmT (bldRY_sg L nc om nu).sig_RmT (bldRY_sg L nc om nu).sig_MT (bldRY_sg L nc om nu).sig_WnT Nn
      (bldRY_sg L nc om nu).sig_XT (bldRY_sg L nc om nu).sig_wmT (bldRY_sg L nc om nu).sig_wm0T (bldRY_sg L nc om nu).sig_wm1T
  NE : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkE lim.word Λ (bldRY_sg L nc om nu).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.κv qf) (bldRY_sg L nc om nu).sig_TabE
      (bldRY_sg L nc om nu).sig_MetaE (bldRY_sg L nc om nu).sig_WM0E (bldRY_sg L nc om nu).sig_WM1E (bldRY_sg L nc om nu).sig_HYE
      (bldRY_sg L nc om nu).sig_JE (bldRY_sg L nc om nu).sig_WmE (bldRY_sg L nc om nu).sig_RmE (bldRY_sg L nc om nu).sig_ME
      (bldRY_sg L nc om nu).sig_WnE Nn (bldRY_sg L nc om nu).sig_XE (bldRY_sg L nc om nu).sig_wmE (bldRY_sg L nc om nu).sig_wm0E
      (bldRY_sg L nc om nu).sig_wm1E (bldRY_sg L nc om nu).sig_wyE
  NP : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkT lim.word Λ (bldRY_sg L nc om nu).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm zz.nT (Q.lv qf) (Q.k1 qf) (bldRY_sg L nc om nu).sig_TabP
      (bldRY_sg L nc om nu).sig_MetaP (bldRY_sg L nc om nu).sig_WM0P (bldRY_sg L nc om nu).sig_WM1P (bldRY_sg L nc om nu).sig_JP
      (bldRY_sg L nc om nu).sig_WmP (bldRY_sg L nc om nu).sig_RmP (bldRY_sg L nc om nu).sig_MP (bldRY_sg L nc om nu).sig_WnP Nn
      (bldRY_sg L nc om nu).sig_XP (bldRY_sg L nc om nu).sig_wmP (bldRY_sg L nc om nu).sig_wm0P (bldRY_sg L nc om nu).sig_wm1P
  NR : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf →
    Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2) M
      (bldRY_sg L nc om nu).sig_WnT Nn Wm w0 w1 w2

def BldRYRec.toRc {L : Sr2LaySpec} {nc : ℕ} {om : Sr2lnkxOm L nc} {Nn : ℕ} {lim : Limits} {h : Sr2lnkrtTuHv} {zz : Sr2lnkrtTuSz} {tau : ℕ → ℕ}
    {Q : Sr2lnkrtTuAsTLFDat} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (R : BldRYRec om Nn lim h zz tau Q Λ ks dg Dm) :
    Sr2lnkrtTuAsASMBldRMRec lim h zz tau Q Λ ks dg Dm where
  sg := bldRY_sg L nc om R.nu
  wr0 := Sr2lnkrtTuAsBldA.wr L nc 0
  wr1 := Sr2lnkrtTuAsBldA.wr L nc 1
  wr2 := Sr2lnkrtTuAsBldA.wr L nc 2
  Wm := R.Wm
  w0 := R.w0
  w1 := R.w1
  w2 := R.w2
  M := R.M
  Nn := Nn
  NT := R.NT
  NE := R.NE
  NP := R.NP
  NR := R.NR

/-- Residual numerics of the primed `BldRQHb` (`X := h.nR`, `Y := h.PV`, `Cb* := Nn`). -/
structure BldRYHb {L : Sr2LaySpec} {nc : ℕ} (om : Sr2lnkxOm L nc) (Nn : ℕ) (lim : Limits) (h : Sr2lnkrtTuHv) (zz : Sr2lnkrtTuSz) (tau : ℕ → ℕ)
    (Q : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  Rc : BldRYRec om Nn lim h zz tau Q Λ ks dg Dm
  hP1 : 1 ≤ h.PV
  hW : (sr2lnkrtTuNxCB Nn Nn h.nR h.PV : ℤ) ≤ lim.word
  hNW : (Nn : ℤ) ≤ lim.word
  hNx : h.nW * (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = Nn
  hnWW : (h.nW : ℤ) ≤ lim.word
  hWnW : ((Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT : ℤ) ≤ lim.word
  hWN : ((2 ^ Nn + Nn + Nn + 4 : ℕ) : ℤ) ≤ lim.word
  hWJ : ((2 ^ Nn + Nn + Nn + 4 + h.SL + h.AO + h.AO * 2 ^ Nn + h.SL * (h.AO * 2 ^ Nn) : ℕ) : ℤ) ≤ lim.word

theorem bldRY_dig {nd rad : ℕ} (φ : Fin nd → Fin rad) (i : ℕ) (hi : i < nd) :
    (sr2lcDigits φ).getD i 0 = Sr2lnkdSplit.dig φ i := by
  simp [sr2lcDigits, Sr2lnkdSplit.dig, hi, List.getD_eq_getElem?_getD]

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- Generic ties for the instance semantic lemma. -/
structure BldRYTies (I : Sr2lnkrtTuAsASMCase A) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  hG : Dt.Λ.G = (sr2lnkreΛ L).G
  hks : Dt.ks = I.geo.ks
  hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0
  hom : Sr2lnkxOmOK L nc om

theorem bldRY_semI {Dt : Sr2lnkrtTuAsASMBldBData} (T : BldRYTies I Dt) (U : I.EdgeData μ' CLS nE nT) {qf : ℕ → ℕ}
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf) :
    BldRYSem hk hL nc om η I.N I.es I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst qf 0 (L.np - 1) I.nP I.steps I.φ Dt.Λ Dt.ks Dt.dg (rkH I nE CLS)
      (I.shape nE).nT (sr2lnkrpdFI L nc) (sr2lnkreWm L nc) := by
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om g
  refine ⟨hZ, ?_, ?_, ?_, bldRY_HF T.hG rfl, ?_, T.hks, rfl, rfl, rfl, rfl, rfl, (sr2lnkreDn18_nktW_eq hk hL nc om η I.N I.es).symm, ?_⟩
  · intro g
    show (sr2lnksPos L nc g).b ≤ (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f
    omega
  · intro g
    show (sr2lnksPos L nc g).oi ≤ (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of
    omega
  · exact sr2lnkte_two_inst L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om T.hom hZ I.steps I.φ
  · intro i hi
    have hi' : i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) := hi
    rw [T.hdgT i hi']
    exact bldRY_dig I.φ i hi
  · intro τ hτ
    refine sr2lnkrtTuAsASMT5_rep I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst 0 (L.np - 1) I.nP qf
      U.i_hLst.2.1 (fun τ' hτ' => ?_) hτ
    obtain ⟨hq, ht⟩ := hv.1 τ' hτ'
    exact ⟨U.xq (qf τ'), U.i_hxq _ (U.hlen.symm ▸ hq), ht⟩

/-- Pointwise decoder ties of the canonical `Q0d` (the `bH_castL/castPi` casts are invisible: `bldRM_cast_cols`). -/
theorem bldRY_dec {U : I.EdgeData μ' CLS nE nT} {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz} {e : I.fam.nPv = I.PA}
    {Q : Sr2lnkrtTuAsTLFDat} (hQc : Q = bldG_Q0d I (bldH_canon I U e tm) sz) (qf : ℕ → ℕ) (τ : ℕ) :
    Q.xv qf τ = sr2lnkrtTuAsTLBXv I.split I.steps U.lst qf τ ∧ Q.κv qf τ = sr2lnkrtTuAsTLBKv I.split I.steps U.lst qf τ ∧
    Q.bv qf τ = sr2lnkrtTuAsTLBBv I.split I.steps (I.fam.pv I.π) U.lst qf τ ∧
    Q.lv qf τ = sr2lnkrtTuAsTLBLv I.split I.steps (I.fam.pv I.π) U.lst qf τ ∧
    Q.k1 qf τ = sr2lnkrtTuAsTLBK1 I.split I.steps (I.fam.pv I.π) U.lst qf τ := by
  subst hQc
  have c := bldRM_cast_cols I.split I.steps e U.lst (I.fam.pv I.π) qf τ
  exact ⟨c.1, c.2.1, c.2.2.2.2, c.2.2.1, c.2.2.2.1⟩

theorem bldRY_AO2 (e : I.fam.nPv = I.PA) : sr2lnktAO (sr2lnkreΓ hk hL nc om η I.N I.es) I.steps I.fam.nPv = 2 := by
  unfold sr2lnktAO
  rw [e]
  have h1 : I.PA / I.geo.PA I.steps = 1 := Nat.div_self (Sr2lnklGeo.PA_pos I.geo I.steps)
  show I.PA / I.geo.PA I.steps + 1 = 2
  omega

section Ties
variable {Dt : Sr2lnkrtTuAsASMBldBData} {U : I.EdgeData μ' CLS nE nT} {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz} {e : I.fam.nPv = I.PA}
  {Nn : ℕ}

theorem bldRY_hcr (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) (hNn : Nn = I.geo.nktNPos I.steps) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf), ∀ τ < (I.shape nE).nT, Dt.Q0d.cr τ =
      2 ^ ((Finset.range Nn).filter fun p =>
            ((if decide (Dt.Q0d.bv qf τ = 1) = true then decide (sr2lnkrtTuAsASMT6_vE (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.κv qf) τ p = 1)
              else decide (sr2lnkrtTuAsASMT6_vT (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf) τ p = 1)) &&
              decide (sr2lnkrtTuAsASMT6_vP (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf) τ p = 1)) = true).card *
        ((I.fullQ nE).numR / I.geo.PV I.steps + 1) := by
  intro qf hv τ hτ
  have S := bldRY_semI T U hv
  have hc : Dt.Q0d.cr τ = I.label.cR τ := by rw [hQc]; rfl
  obtain ⟨hx, hk', hb, hl, h1⟩ := bldRY_dec hQc qf τ
  rw [hc]
  exact bldRY_cR_Q S hτ hNn hx hk' hb hl h1

theorem bldRY_hcj (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) (hNn : Nn = I.geo.nktNPos I.steps) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf), ∀ τ < (I.shape nE).nT, Dt.Q0d.cj τ =
      ((I.numJ / I.nP + 1 : ℕ)) * (2 * 2 ^ ((Finset.range Nn).filter fun p =>
        bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
          (Sr2lnkrtTuAsBldA.wr L nc 2) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf) (Dt.Q0d.bv qf) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf) τ p = true).card) := by
  intro qf hv τ hτ
  have S := bldRY_semI T U hv
  have hc : Dt.Q0d.cj τ = I.label.cJ τ := by rw [hQc]; rfl
  obtain ⟨hx, hk', hb, hl, h1⟩ := bldRY_dec hQc qf τ
  rw [hc]
  have := bldRY_cJ_Q S hτ hNn hx hk' hb hl h1
  rw [bldRY_AO2 e] at this
  exact this

theorem bldRY_hcn (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) (hNn : Nn = I.geo.nktNPos I.steps) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf), ∀ τ < (I.shape nE).nT, Dt.Q0d.cn τ =
      2 ^ ((Finset.range Nn).filter fun p =>
        bldRM_NSm (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
          (Sr2lnkrtTuAsBldA.wr L nc 2) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf) (Dt.Q0d.bv qf) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf) τ p = true).card := by
  intro qf hv τ hτ
  have S := bldRY_semI T U hv
  have hc : Dt.Q0d.cn τ = I.cn τ := by rw [hQc]; rfl
  obtain ⟨hx, hk', hb, hl, h1⟩ := bldRY_dec hQc qf τ
  rw [hc, bldH_hcnL I e τ]
  have cc := (sr2lnkrtTuAsASMBldH_cast (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es) e I.φ I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.nP).2.2.2 τ
  unfold bldH_pi bldH_F
  rw [cc]
  exact bldRY_cn_Q S hτ hNn hx hk' hb hl h1

end Ties

/-- **`BldRKTimes'`**: `BldRKTimes` plus the three mask times `tR tN tJ` as exact expressions (so `htR htN htJ` of `BldRQHb` are projections). -/
structure BldRKTimes' (I : Sr2lnkrtTuAsASMCase A) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (Q : Sr2lnkrtTuAsTLFDat) {Nn : ℕ} {h : Sr2lnkrtTuHv}
    {zz : Sr2lnkrtTuSz} {tau : ℕ → ℕ} (R : BldRYRec om Nn I.lim h zz tau Q Λ ks dg Dm) : Prop extends BldRKTimes I Λ ks Q where
  tR : Q.tR = 15 + sr2lnkrtTuNxCT Nn (40 + sr2lnkrtTuAsASMT6_tT R.toRc.sg Λ ks Dm h Nn +
      sr2lnkrtTuAsASMT6_tE R.toRc.sg Λ ks Dm h Nn + sr2lnkrtTuAsASMT6_tP R.toRc.sg Λ ks Dm h Nn + 20) Nn h.nR h.PV + 45
  tN : Q.tN = 15 + sr2lnkrtTuChACnT Nn (bldRM_tNS R.toRc) Nn + 45
  tJ : Q.tJ = 15 + (sr2lnkrtTuChACnT Nn (bldRM_tNS R.toRc) Nn + 100) + 45

/-- **`BldRYHb -> BldRQHb`**: the primed residual (numerics only) plus the derived label ties, design equation and times. -/
def bldRY_toQ {Dt : Sr2lnkrtTuAsASMBldBData} {U : I.EdgeData μ' CLS nE nT} {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
    {e : I.fam.nPv = I.PA} {Nn : ℕ}
    (R : BldRYHb om Nn I.lim (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm)
    (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) (hNn : Nn = I.geo.nktNPos I.steps)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (hfx : (A.sp I.nl).fx = Sr2lnkrtTuAsBldA.fx L nc om)
    (TM : BldRKTimes' I Dt.Λ Dt.ks Dt.dg Dt.Dm Dt.Q0d R.Rc) :
    BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm where
  Rc := R.Rc.toRc
  des := by
    have h := bldRQ_desC L nc om Nn
    rw [← hΛ, ← hfx] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3⟩
  numR := (rkH I nE CLS).nR
  PV := (rkH I nE CLS).PV
  CbR := Nn
  X := (rkH I nE CLS).nR
  Y := (rkH I nE CLS).PV
  CbN := Nn
  CbJ := Nn
  SL := (rkH I nE CLS).SL
  AO := (rkH I nE CLS).AO
  hnR := rfl
  hPV := rfl
  hSL := rfl
  hAO := rfl
  hcr := bldRY_hcr T hQc hNn
  htR := fun _ _ => TM.tR
  hCbR := fun _ _ _ _ => (Finset.card_filter_le _ _).trans (by simp [BldRYRec.toRc])
  hX := le_rfl
  hP1 := R.hP1
  hY := le_rfl
  hW := R.hW
  hNW := R.hNW
  hNx := R.hNx
  hnWW := R.hnWW
  hWnW := R.hWnW
  hcn := bldRY_hcn T hQc hNn
  htN := fun _ _ => TM.tN
  hCbN := fun _ _ _ _ => (Finset.card_filter_le _ _).trans (by simp [BldRYRec.toRc])
  hWN := R.hWN
  hcj := bldRY_hcj T hQc hNn
  htJ := fun _ _ => TM.tJ
  hCbJ := fun _ _ _ _ => (Finset.card_filter_le _ _).trans (by simp [BldRYRec.toRc])
  hWJ := R.hWJ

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
# BLDR1 N i: the option-(a) chain-B tables `bldR1N_vofC/rclC` and their live/global facts (`ModSr2LayNestedKindRamTuAsASMBldR1Ni`)

Agent BLDR1, 2026-12-25 (option (a), approved by main). Backups `/tmp/asmBLDR1bak/optA/`.
Imported by `BldRDa`, whose `bldRD_Dt` sets `vofB := bldR1N_vofC H U hnc hη`, `rclB := bldR1N_rclC H U hnc hη`
(the exact chain-B values `ChBFrVofV`/`GL4RclV` of `bldR1N_hf`'s `tV`/`tR`, at the canonical `dg`, `mkT := sr2lnktMk`,
`mkX := tagIx ∘ sr2lnktMk`, `off := XpV label.cR 1`, `lamx := EnLamOf`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldR1N_digAll {nd rad : ℕ} (φ : Fin nd → Fin rad) (i : ℕ) :
    (sr2lcDigits φ).getD i 0 = Sr2lnkdSplit.dig φ i := by
  by_cases hi : i < nd
  · simp [sr2lcDigits, Sr2lnkdSplit.dig, hi, List.getD_eq_getElem?_getD]
  · simp [sr2lcDigits, Sr2lnkdSplit.dig, hi, List.getD_eq_getElem?_getD]

theorem bldR1N_XpV_succ (x : ℕ → ℕ) (i : ℕ) :
    sr2lnkrtTuXpV x (fun _ => 1) (i + 1) = sr2lnkrtTuXpV x (fun _ => 1) i + x i := by
  simp [sr2lnkrtTuXpV, Finset.sum_range_succ]

section Cast
variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)

theorem bldR1N_tr_cast {n m : ℕ} (e : n = m) (π : Fin numJ → Fin n) (F : Sr2lcFrame numR numJ n) (τ : ℕ) :
    sr2lnktTr Γ t fp Y inst (bH_castPi e π) (bH_castF e F) τ = sr2lnktTr Γ t fp Y inst π F τ := by
  subst e; rfl

theorem bldR1N_jOf_cast {n m : ℕ} (e : n = m) (π : Fin numJ → Fin n) (F : Sr2lcFrame numR numJ n) (pIn pOut nP τ j : ℕ) :
    (sr2lnktLab Γ t fp Y inst (bH_castPi e π) (bH_castF e F) pIn pOut nP).jOf τ j =
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).jOf τ j := by
  subst e; rfl

end Cast

theorem bldR1N_cols_cast {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    {numR numJ n m : ℕ} (e : n = m) (lst : List (Sr2lcEdge numR numJ n)) (π : Fin numJ → Fin n) (qf : ℕ → ℕ) (τ : ℕ) :
    sr2lnkrtTuAsTLBXv Z t (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBXv Z t lst qf τ ∧
    sr2lnkrtTuAsTLBKv Z t (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBKv Z t lst qf τ ∧
    sr2lnkrtTuAsTLBLv Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBLv Z t π lst qf τ ∧
    sr2lnkrtTuAsTLBK1 Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBK1 Z t π lst qf τ ∧
    sr2lnkrtTuAsTLBBv Z t (bH_castPi e π) (bH_castL e lst) qf τ = sr2lnkrtTuAsTLBBv Z t π lst qf τ := by
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bldR1N_lamOf_tag {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ) (Y : Sr2lnkdSplit Γ) (a : ℕ) :
    sr2lnkrtEdEnLamOf Γ t Y (Y.tagIx t a) = Γ.tag t a := by
  obtain ⟨-, h1, h2⟩ := sr2lnkrtEdEn_lamOf_ok Γ t Y _ (sr2lnkec_tagIx_lt Y t a)
  exact sr2lnkzt_tagIx_inj Y t h1 (Sr2lnklGeo.nkt_tag_tag Γ t a) (h2.trans (sr2lnkrtEdW5_tx_tag Y t a).symm)

section Gen
variable {Λ : Sr2lnkrexrL} {FV FT : Sr2lnkrexrF} {Tab Meta : List ℕ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
  {mkT mkX : ℕ → ℕ → ℕ} {xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 off lamx : ℕ → ℕ}

theorem bldR1N_vof_gen {τ ρ f r : ℕ} (hτ : τ < h.nT) (hoff : ρ < off (τ + 1) - off τ) (hf : f < h.nI)
    (hr : sr2lnkrtTuChB7Rv Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv)
      (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 τ ρ f = r) :
    sr2lnkrtTuChBFrVofV Λ FV FT Tab Meta h ks dg mkX xv κv bv wd c2 off τ ρ f = if r < h.nR then r + 1 else 0 := by
  have e : sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv)
      (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f = r := by
    unfold sr2lnkrtTuChB7RvC; rw [if_pos (And.intro hτ (And.intro hoff hf)), hr]
  unfold sr2lnkrtTuChBFrVofV; rw [e]

theorem bldR1N_rcl_gen {τ ρ f r : ℕ} (hτ : τ < h.nT) (hoff : ρ < off (τ + 1) - off τ) (hf : f < h.nI)
    (hr : sr2lnkrtTuChB7Rv Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv)
      (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 τ ρ f = r) :
    sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx τ ρ f =
      sr2lnkrtTuChB8Cl h.nT bv τ * sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
        (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) + (1 - sr2lnkrtTuChB8Cl h.nT bv τ) * lamx (sr2lnkrtTuChB8Cl h.nT xv τ) +
      h.PA * r := by
  have e : sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv)
      (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f = r := by
    unfold sr2lnkrtTuChB7RvC; rw [if_pos (And.intro hτ (And.intro hoff hf)), hr]
  unfold sr2lnkrtTuAsGL4RclV; rw [e]

theorem bldR1N_vofV_le (τ ρ f : ℕ) :
    sr2lnkrtTuChBFrVofV Λ FV FT Tab Meta h ks dg mkX xv κv bv wd c2 off τ ρ f ≤ h.nR := by
  unfold sr2lnkrtTuChBFrVofV; split_ifs <;> omega

end Gen

theorem bldR1N_B4At_tr {M : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {ks : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv' : ℕ}
    {B0 : ℕ} {z : Sr2lnkrtTuSz} {P P' t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numR' : ℕ} (e : numR = numR')
    (hA : Sr2lnkrtTuAsB4At M Λ FV FT FA (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks
      Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv') :
    Sr2lnkrtTuAsB4At M Λ FV FT FA (sr2lnkrtTuLayHv B0 z P' t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR') ks
      Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv' := by
  subst e
  exact ⟨hA.one, hA.nkT, hA.nkV, hA.nkA, hA.zt, hA.zKc, hA.zG, hA.znT, hA.znTg, hA.znF, hA.znB, hA.znI, hA.znR,
    hA.zPV, hA.zPA, hA.zSL, hA.zAO, hA.zlT, hA.zlV, hA.zlA, hA.z2wm, hA.z2wmV, hA.z2wf, hA.zpT, hA.zpV, hA.zpA,
    hA.zWm, hA.zDm, hA.zW, hA.zN, hA.zJ, hA.zFTl, hA.zOTl, hA.znJ, hA.znPJ, hA.znPv⟩

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem bldR1N_fullQ_numR : (I.fullQ nE).numR = I.numR := rfl

/-- **`RR1.b.A`.** -/
theorem bldR1N_A (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsB4At (I.N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) I.geo.ks
      (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA :=
  bldR1N_B4At_tr (P := I.PB) (numR := I.numR) bldR1N_fullQ_numR.symm
    (H.frontAt (nE := nE) (B0 := I.B0) hnc hη (sr2lnkrfdWm_ge nc) (sr2lnkrfdWm_ge nc) (sr2lnkrfdWm_ge nc)
      (le_of_eq (sr2lnkreWF_length nc)) (le_of_eq (sr2lnkreWO_length nc)))

/-- `RR1.b.A` with `ks := Γ.ks` (the field's form). -/
theorem bldR1N_A' (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsB4At (I.N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η I.N I.es).ks
      (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA :=
  bldR1N_A H hnc hη

/-- `RR1.b.hPV1`. -/
theorem bldR1N_hPV1 : 1 ≤ (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR).PV := I.geo.PV_pos I.steps

/-- **The chain-B VOF table** (`tV`'s right side at the canonical data). -/
def bldR1N_vofC (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) : ℕ → ℕ → ℕ → ℕ :=
  sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (fun i => (sr2lcDigits I.φ).getD i 0) (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV I.label.cR fun _ => 1)

/-- **The chain-B RCL table** (`tR`'s right side at the canonical data, `lamx := EnLamOf`). -/
def bldR1N_rclC (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) : ℕ → ℕ → ℕ → ℕ :=
  sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (fun i => (sr2lcDigits I.φ).getD i 0) (fun κ g => sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g) (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV I.label.cR fun _ => 1) (fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) I.steps (sr2lnkreZ hk hL nc om η (I.N) (I.es)) i)

theorem bldR1N_repx (U : I.EdgeData μ' CLS nE nT) {τ : ℕ} (hτ : τ < (I.shape nE).nT) :
    ∃ x, U.lst[(sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ]? = some x ∧ (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ) = (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x) := by
  have hn : (I.shape nE).nT = nT := U.nT_eq
  have hh : ∀ τ < (I.shape nE).nT, ∃ i < (I.shape nE).nE, U.tau i = τ := fun τ hτ => U.hhas τ (hn ▸ hτ)
  have hv := (sr2lnkrtTuAsASMBldI_qfc_tfbv hh).1
  have hrep := sr2lnkrtTuAsASMT5_rep (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst 0 (L.np - 1) I.nP
      (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) U.i_hLst.2.1 (fun τ' hτ' => by
        obtain ⟨hq, ht⟩ := hv.1 τ' hτ'
        exact ⟨U.xq _, U.i_hxq _ (U.hlen.symm ▸ hq), ht⟩) hτ
  exact sr2lnkrtTuAsTLB_tr_eq hrep

theorem bldR1N_NI : (I.shape nE).nI = (sr2lnktNI (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es))) ∧ 0 < (sr2lnktNI (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es))) := by
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om g
  have e := sr2lnkrpd_nTag_eq (sr2lnkreZ hk hL nc om η (I.N) (I.es)) hZ (sr2lnksT L nc η (I.N) (I.es))
  have hF := sr2lnkrpd_nFam_pos (Y := (sr2lnkreZ hk hL nc om η (I.N) (I.es))) (sr2lnksT L nc η (I.N) (I.es))
  have h0 : 0 < (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nTag (sr2lnksT L nc η (I.N) (I.es)) := by
    rw [sr2lnkw_nTag_eq L _ nc (sr2lnkp_caps hk hL nc) η I.N I.es om (sr2lnksT L nc η (I.N) (I.es))]; positivity
  refine ⟨?_, ?_⟩
  · show (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nTag (sr2lnksT L nc η (I.N) (I.es)) / (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nFam (sr2lnksT L nc η (I.N) (I.es)) = _
    rw [e, Nat.mul_div_cancel_left _ hF]
  · rw [e] at h0; exact Nat.pos_of_mul_pos_left h0

/-- `g < nLab τ` bounds `g` by the shape's `nI`. -/
theorem bldR1N_gI {τ g : ℕ} (hg : g < I.label.nLab τ) : g < (I.shape nE).nI := by
  obtain ⟨e, hp⟩ := bldR1N_NI (I := I) (nE := nE)
  rw [e]
  have h : I.label.nLab τ = if (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 then (sr2lnktNI (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es))) else 1 := rfl
  rw [h] at hg
  split_ifs at hg <;> omega

theorem bldR1N_off {τ ρ : ℕ} (hρ : ρ < I.label.cR τ) :
    ρ < sr2lnkrtTuXpV I.label.cR (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV I.label.cR (fun _ => 1) τ := by
  rw [bldR1N_XpV_succ]; omega

theorem bldR1N_row (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) {τ ρ g : ℕ}
    (hτ : τ < (I.shape nE).nT) {x : Sr2lcEdge I.numR I.numJ I.fam.nPv} (hx : U.lst[(sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ]? = some x)
    (hTr : (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ) = (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x)) (hg : g < I.label.nLab τ) :
    sr2lnkrtTuChB7Rv (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (fun i => (sr2lcDigits I.φ).getD i 0) (sr2lnkrtTuChB8Fl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g))) (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) τ ρ g = sr2lnktRow (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.2.2 ρ g := by
  have e := H.nPv_eq hnc hη.le
  have cc := bldR1N_cols_cast (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) e U.lst (I.fam.pv I.π) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ
  have hTc : (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) = (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ) := bldR1N_tr_cast (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) I.inst e (I.fam.pv I.π) (I.fam.frame I.φ) τ
  have hκk := sr2lnkrtTuAsTLB_k (Z := (sr2lnkreZ hk hL nc om η (I.N) (I.es))) (t := (sr2lnksT L nc η (I.N) (I.es))) (fp := ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (π := I.fam.pv I.π) hx
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om g
  have hG : L.nb = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := sr2lnkre_G nc η I.N I.es
  have hdg : ∀ i, (fun i => (sr2lcDigits I.φ).getD i 0) i = Sr2lnkdSplit.dig I.φ i := fun i => bldR1N_digAll I.φ i
  have hbsT : (sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).Kc (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks = sr2lnkretxBT (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) := by
    rw [sr2lnkretx_fam_bs (w := fun g q => if q = 0 then (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tg g else (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ch g) (fun _ _ => rfl)
      (fun g hg q hq => by rw [sr2lnkreFT_w L nc hg hq]; rfl)]
    rw [show (sr2lnkrtTuAsASMΛt L).G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) from hG]
    rfl
  obtain ⟨hnI, hNI⟩ := bldR1N_NI (I := I) (nE := nE)
  have hg' : g < (if (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 then (sr2lnktNI (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es))) else 1) := by
    have h : I.label.nLab τ = if (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 then (sr2lnktNI (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es))) else 1 := rfl
    rw [h, hTr] at hg; exact hg
  have hgY : (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 = true → g < (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))).nInd := fun hb => by rw [hb] at hg'; exact hg'
  have hgN : (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 = true → g < (I.shape nE).nI := fun hb => hnI ▸ hgY hb
  have hτ' : τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT := hτ
  have hxg0 := sr2lnkrtTuAsTLB_xg (Z := (sr2lnkreZ hk hL nc om η (I.N) (I.es))) (t := (sr2lnksT L nc η (I.N) (I.es))) (fp := ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (π := I.fam.pv I.π) hx (nI := (I.shape nE).nI) hnI
    (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g)) (fun _ _ => rfl) g g rfl hgN
  have e1 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (I.fam.pv I.π) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.2.2.2.2
  have e2 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.2.1
  have e3 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.1
  have hxg : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ * (sr2lnkrtTuChB8Fl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g))) ((sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + g) + (1 - (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ) * (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ =
      if (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 then (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))).mkT ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ))) g) else (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) := by
    rw [e1, e2, e3]; exact hxg0
  have hκ : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) := e2.trans (sr2lnkrtEdW5_fx_tag (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)).symm
  have hEx : (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) = (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x) := hTc.trans hTr
  have hc2 : (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) τ = 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).2.1
      (if (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 then (sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) else (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ))).card := by
    show 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card = _
    rw [hEx, hκk]
  have hwd : ∀ s < (sr2lnksT L nc η (I.N) (I.es)), ∀ g' < L.nb, ∀ c < (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).Kc, ∀ k < 3, (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) τ ρ ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).bIx s g' c) k =
      (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).nktRd (sr2lnktF (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).2.1
        (if (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 then (sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) else (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).2.2.2 ρ 0) s g' c k := by
    intro s hs g' hg' c hc k hk3
    refine (sr2lnkrtTuAsTLD_wr_blk hs (hG ▸ hg') hc hk3).trans ?_
    show (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).nktRd (sr2lnktF (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.2 ρ 0) s g' c k = _
    rw [hEx, hκk]
  have key := sr2lnkrtTuChBLab_row (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := I.N) (es := I.es)
    hZ (sr2lnksT L nc η (I.N) (I.es)) I.φ (FV := (sr2lnkreFV L nc)) (FT := (sr2lnkreFT L nc)) (Λ := (sr2lnkrtTuAsASMΛt L)) (ks := (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks) rfl (fun _ _ => rfl) rfl
    (fun g hg q hq => by rw [sr2lnkreFV_w L nc hg hq]; rfl) hbsT (h := (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR)) rfl rfl rfl rfl rfl rfl rfl rfl
    (mkx := (sr2lnkrtTuChB8Fl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI (fun κ g => (sr2lnkreZ hk hL nc om η (I.N) (I.es)).tagIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g)))) (xv := (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)))) (κv := (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)))) (bv := (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)))) (wd := (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))) (c2 := (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card))
    hdg τ ρ g (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).2.1 (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).2.2.2 g hgY hxg hκ hc2 hwd
  refine key.trans ?_
  rw [hTr, hκk]

theorem bldR1N_vof_live (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < I.label.cR τ, ∀ g < I.label.nLab τ,
      bldR1N_vofC H U hnc hη τ ρ g = (I.label.vOf τ ρ g).elim 0 (fun v => v.val + 1) := by
  intro τ hτ ρ hρ g hg
  obtain ⟨x, hx, hTr⟩ := bldR1N_repx U hτ
  refine (bldR1N_vof_gen (h := (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR)) hτ (bldR1N_off hρ) (bldR1N_gI (nE := nE) hg) (bldR1N_row H U hnc hη hτ hx hTr hg)).trans ?_
  exact sr2lnkrtTuChBLab_vof (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP τ ρ g _ I.numR rfl rfl

theorem bldR1N_rcl_live (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < I.label.cR τ, ∀ g < I.label.nLab τ, (I.label.vOf τ ρ g).isSome →
      bldR1N_rclC H U hnc hη τ ρ g = I.label.rcl τ ρ g := by
  intro τ hτ ρ hρ g hg _
  obtain ⟨x, hx, hTr⟩ := bldR1N_repx U hτ
  refine (bldR1N_rcl_gen (h := (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR)) (mkT := (fun κ g => sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g)) (lamx := (fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) I.steps (sr2lnkreZ hk hL nc om η (I.N) (I.es)) i)) hτ (bldR1N_off hρ) (bldR1N_gI (nE := nE) hg)
    (bldR1N_row H U hnc hη hτ hx hTr hg)).trans ?_
  have e := H.nPv_eq hnc hη.le
  have cc := bldR1N_cols_cast (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) e U.lst (I.fam.pv I.π) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ
  have hκk := sr2lnkrtTuAsTLB_k (Z := (sr2lnkreZ hk hL nc om η (I.N) (I.es))) (t := (sr2lnksT L nc η (I.N) (I.es))) (fp := ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (π := I.fam.pv I.π) hx
  have hb := sr2lnkrtTuAsTLB_b (Z := (sr2lnkreZ hk hL nc om η (I.N) (I.es))) (t := (sr2lnksT L nc η (I.N) (I.es))) (fp := ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (π := I.fam.pv I.π) hx
  have hτ' : τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT := hτ
  have e1 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (I.fam.pv I.π) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.2.2.2.2
  have e2 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.2.1
  have e3 : (sr2lnkrtTuChB8Cl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT))) τ = (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := (if_pos hτ').trans cc.1
  have hgI : g < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI := bldR1N_gI (nE := nE) hg
  show _ = sr2lnktRT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.2.1 g + (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).PA (sr2lnksT L nc η (I.N) (I.es)) * sr2lnktRow (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ).2.2.2 ρ g
  rw [hTr]
  refine sr2lnkrtTuChBLab_rcl _ _ _ _ _ _ (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1 (e1.trans hb.symm) ?_
  rw [e2, e3, hκk]
  cases hb' : (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.fam.pv I.π) x).1
  · simp only [Bool.false_eq_true, if_false, sr2lnktRT]
    exact bldR1N_lamOf_tag (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)
  · simp only [if_true, sr2lnktRT]
    have h1 : (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ < (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nFam (sr2lnksT L nc η (I.N) (I.es)) := sr2lnkec_famIx_lt _ _ _
    have hlt : (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + g < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nF * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI := by
      show _ < (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nFam (sr2lnksT L nc η (I.N) (I.es)) * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI
      calc (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + g < (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI := by omega
        _ = ((sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ + 1) * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI := by ring
        _ ≤ (sr2lnkreZ hk hL nc om η (I.N) (I.es)).nFam (sr2lnksT L nc η (I.N) (I.es)) * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI := Nat.mul_le_mul_right _ h1
    unfold sr2lnkrtTuChB8ClN sr2lnkrtTuChB8Fl
    rw [if_pos hlt]
    have d1 : ((sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + g) / (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI = (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hgI]; simp
    have d2 : ((sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI + g) % (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI = g := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgI]
    rw [d1, d2]
    show sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ)) g = sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).famIx (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreΓ hk hL nc om η (I.N) (I.es)).tag (sr2lnksT L nc η (I.N) (I.es)) (sr2lnkrtTuAsTLBA U.lst (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) τ))) g
    rw [sr2lnkrtEdW5_fx_tag]

theorem bldR1N_vof_le (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ τ ρ g, bldR1N_vofC H U hnc hη τ ρ g ≤ I.numR :=
  fun τ ρ g => bldR1N_vofV_le (h := (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR)) τ ρ g

theorem bldR1N_rcl_le (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ τ ρ g, bldR1N_rclC H U hnc hη τ ρ g ≤ I.Zfront := by
  intro τ ρ g
  have A := bldR1N_A' (nE := nE) H hnc hη
  have e := H.nPv_eq hnc hη.le
  have hc2 : ∀ τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT, 1 ≤ (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) τ ∧ (sr2lnkrtTuXpV I.label.cR fun _ => 1) (τ + 1) = (sr2lnkrtTuXpV I.label.cR fun _ => 1) τ + (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) τ * ((sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nR / (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).PV + 1) := by
    intro τ _
    refine ⟨Nat.one_le_two_pow, ?_⟩
    rw [bldR1N_XpV_succ]
    have hTc : (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) = (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (I.fam.pv I.π) (I.fam.frame I.φ) τ) := bldR1N_tr_cast (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) I.inst e (I.fam.pv I.π) (I.fam.frame I.φ) τ
    show _ + I.label.cR τ = _ + 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card * ((sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nR / (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).PV + 1)
    rw [hTc]; rfl
  have hbb : ∀ τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT, (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) τ ≤ 1 := by
    intro τ _; unfold sr2lnkrtTuAsTLBBv; split_ifs <;> omega
  have hmkT : ∀ i < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nF * (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI, sr2lnkrtTuChB8Fl (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nI (fun κ g => sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g) i ≤ I.PA := by
    intro i _; unfold sr2lnkrtTuChB8Fl; exact (sr2lnkretg_mk_lt _ _).le
  have hLamT : ∀ i, (fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) I.steps (sr2lnkreZ hk hL nc om η (I.N) (I.es)) i) i ≤ I.PA := fun i => (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _).le
  have hle : bldR1N_rclC H U hnc hη τ ρ g ≤ 2 * I.PA + (I.N ^ sr2lnkrtTuAsTSK L nc om η) * (2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η)) :=
    sr2lnkrtTuAsTQ_rcl_le hbb hmkT hLamT A.zPA (fun τ ρ f => sr2lnkrtTuAsTLD_rvC_le A bldR1N_hPV1 hc2 τ ρ f) τ ρ g
  have hM : 1 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := A.one
  have hPA : I.PA ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := A.zPA
  show _ ≤ 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
  refine le_trans hle ?_
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at hM hPA ⊢
  have h1 : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have h2 : M * M ≤ M ^ 3 := by
    calc M * M = M ^ 2 := (sq M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have h3 : M * (2 * M) = 2 * (M * M) := by ring
  omega

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRD a: the canonical decoder-data record `bldRD_Dt` and its pins (`ModSr2LayNestedKindRamTuAsASMBldRDa`)

Agent BLDRD, 2026-12-24. New names only.

## TABLE (pin of `Dt : Sr2lnkrtTuAsASMBldBData` -> status in `bldRD_Dt`)
| pin | where it is a hypothesis | `bldRD_Dt` | proof |
|---|---|---|---|
| `hΛ : Dt.Λ = Λt L` | RIg `BldRIRes`, RTd, RMd, RPGb/c | `Λ := Λt L` | `rfl` |
| `hksT : (Dt.ks g:ℤ) = par.getD (kOff+g) 0` | RIg, RTd, RMd, RPGb/c | `ks g := (par.getD (kOff+g) 0).toNat` | needs `0 ≤ par entries` = `H.parBound hη` (`bldRD_hksT`) |
| `hBud : Dt.Bud = I.PB` | RIg, RTd | `Bud := I.PB` | `rfl` |
| `hcfgHb : Dt.cfg.hb = I.hT` | RIg | `cfg := {F.cfg with hb := I.hT}` | `rfl` |
| `hdgT : Dt.dg i = (sr2lcDigits φ).getD i 0` | RMd | `dg i := (sr2lcDigits φ).getD i 0` | `rfl` |
| `hDm : Dt.dg i ≤ Dt.Dm` | RMd | `Dm := (sr2lcDigits φ).sum + 2^wm * 2^wm` (BLDFIN2 repair: the mask `hdD` needs `Dm >= ` every tag digit, see the Fin2a docstring) | `bldRD_hDm` |
| `hQc : Dt.Q0d = bldG_Q0d I (bldH_canon ..) sz` | RKa..d, RPGc, RMf | `Q0d := bldG_Q0d ..` | `rfl` |
| `i_ha1def : Dt.a1q = fun q => JiPv π (xq q).2.1.val` | BldDb | `a1q := ..` | `rfl` |
| `i_hvB i_hrB` | BldDb | `vofB/rclB := bldR1N_vofC/rclC H U hnc hη` (option (a), BLDR1 2026-12-25: the chain-B values; was `T5vofB/T5rclB`) | `VofOK/RclOK` (`bldR1N_vof_live/_le`, `bldR1N_rcl_live/_le`, `Zfront ≤ Ztail`) |
| NOT canonical here | `i_hw8`, `d_hcfg` (full), `d_hks` (`Dt.ks = Γ.ks`), `d_hG`, `jf af a1f`, `rkFixFx`, `BldRKTimes` | see report | |
The free record `F` supplies every other field (numerals `Tfr Tb Tib Tfin cP cF Zc Y1 Q0 nU.. cR cJ cj rclv vofv inv0 jofv done0 doneIB w8`), whose constraints are `BC hY1 TM habs hTfin hd0 hdIB hTib`.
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

/-- Stage 1: the pins independent of the label table. -/
def bldRD_Dt1 (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { F with
    Λ := sr2lnkrtTuAsASMΛt L
    ks := fun g => ((sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0).toNat
    Bud := I.PB
    cfg := { F.cfg with hb := I.hT }
    dg := fun i => (sr2lcDigits I.φ).getD i 0
    Dm := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc
    Q0d := bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz
    a1q := fun q => sr2lnkrtTuJiPv (I.fam.pv I.π) (U.xq q).2.1.val }

/-- **The canonical `Dt`**: stage 1 plus `vofB/rclB` := the chain-B values `bldR1N_vofC/rclC` (option (a)). -/
def bldRD_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { bldRD_Dt1 H U hnc hη tm sz F with
    vofB := bldR1N_vofC H U hnc hη
    rclB := bldR1N_rclC H U hnc hη }

theorem bldRD_hΛ (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    (bldRD_Dt B H U hnc hη tm sz F).Λ = sr2lnkrtTuAsASMΛt L := rfl




theorem bldRD_hdgT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ i, (bldRD_Dt B H U hnc hη tm sz F).dg i = (sr2lcDigits I.φ).getD i 0 := fun _ => rfl

theorem bldRD_hDm (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ i, (bldRD_Dt B H U hnc hη tm sz F).dg i ≤ (bldRD_Dt B H U hnc hη tm sz F).Dm := by
  intro i
  show (sr2lcDigits I.φ).getD i 0 ≤ (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc
  apply le_trans _ (Nat.le_add_right _ _)
  by_cases h : i < (sr2lcDigits I.φ).length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]; exact Nat.zero_le _



theorem bldRD_hvB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    sr2lnkrtTuAsASMVofOK (bldRPpl B H U (bldRD_Dt B H U hnc hη tm sz F)).lab (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT
      (bldRD_Dt B H U hnc hη tm sz F).vofB :=
  ⟨bldR1N_vof_live H U hnc hη, fun τ ρ g => bldR1N_vof_le H U hnc hη τ ρ g⟩

theorem bldRD_hrB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    sr2lnkrtTuAsASMRclOK (bldRPpl B H U (bldRD_Dt B H U hnc hη tm sz F)).lab (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT I.Ztail
      (bldRD_Dt B H U hnc hη tm sz F).rclB :=
  ⟨bldR1N_rcl_live H U hnc hη, fun τ ρ g => (bldR1N_rcl_le H U hnc hη τ ρ g).trans (le_max_left _ _)⟩

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRW a: the 15 `pl` ties of `bldRM_hf` at `pl = bldBpl B H U Dt` (`ModSr2LayNestedKindRamTuAsASMBldRWa`)

Prefix `bldRW_`. Agent BLDRW. Backups `/tmp/asmBLDRWbak/`.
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




/-- **The ONE residual structure of `bldRW_hf`** (no producer yet in the pipeline):
TABLE
| field | statement | producer / consumer |
|---|---|---|
| `hm` | `saved Mfr (ChAE B0 z) liveEnd (tags g lam) (labels g nl) μ1` | the R1 hypothesis `Mfr' μ1` (`bldRM_Mfr'`), unfolds to it (supplied by the caller `b μ1 μ2 hm hp`) |
| `ha` | `later (ChAE B0 z) liveEnd (labels g nl)`, i.e. `ChAE ≤ labelA g ∧ labelA g + g.nT ≤ liveEnd` | `hlE` of `bldRM_B6M`/`BCall` (label table placement; same atom there) |
-/
structure BldRWRes (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Mfr : (ℕ → ℤ) → Prop) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ)
    (μ1 : ℕ → ℤ) : Prop where
  hm : Sr2lnkrtTuAsPrefill.saved Mfr (sr2lnkrtTuChAE I.B0 (I.shape nE)) I.liveEnd
    (Sr2lnkrtTuAsPrefill.tags g lam) (Sr2lnkrtTuAsPrefill.labels g nl) μ1
  ha : Sr2lnkrtTuAsPrefill.later (sr2lnkrtTuChAE I.B0 (I.shape nE)) I.liveEnd (Sr2lnkrtTuAsPrefill.labels g nl)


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
# BLDRD b: the four `BldRIRes` pins at `bldRD_Dt`, and the label-table placement atom `ha`/`hlE` (`ModSr2LayNestedKindRamTuAsASMBldRDb`)

Agent BLDRD, 2026-12-24.

## TABLE
| item | statement | status |
|---|---|---|
| `bldRD_ha` | `later (ChAE B0 z) liveEnd (labels g nl)` for `g := bldBh/bldRPh` | DERIVED from `Tight.ibFits` (`q.nlA+nT+1 = q.ibA`, `q.ibA+nT+1 <= liveEnd`) and `lamB = ChAE` (`End = LayEnd`): `labelA g = lamB + nTg + nE + 13 = q.nlA`; no new atom, only `Tight` |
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


/-- **The placement atom `ha`** at the front header `bldBh`: from `Tight.ibFits` (the `fullQ` has `End = LayEnd`). -/
theorem bldRD_ha (T : I.Tight nE) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (ID : ℕ) (nl : ℕ → ℕ) :
    Sr2lnkrtTuAsPrefill.later (sr2lnkrtTuChAE I.B0 (I.shape nE)) I.liveEnd
      (Sr2lnkrtTuAsPrefill.labels (I.bldBh nE CLS ID) nl) := by
  have hi := T.ibFits H U hset hF hnc hη (q := I.fullQ nE) rfl rfl rfl rfl
  have h5 : (I.fullQ nE).lamB = sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    change (I.fullQ nE).End + (5 * (I.fullQ nE).nT + 2) = _
    rw [sr2lnkrtTuChAE_eq]; rfl
  have h6 : (I.fullQ nE).nlA = (I.fullQ nE).lamB + (I.fullQ nE).nTg + 12 + ((I.fullQ nE).nE + 1) := rfl
  have h7 : (I.fullQ nE).ibA = (I.fullQ nE).nlA + (I.fullQ nE).nT + 1 := rfl
  have e37 : (I.bldBh nE CLS ID).ex 37 = (I.fullQ nE).lamB := rfl
  have e1 : (I.bldBh nE CLS ID).ex 1 = nE := rfl
  have eg : (I.bldBh nE CLS ID).nTg = (I.fullQ nE).nTg := rfl
  have en : (I.bldBh nE CLS ID).nT = (I.fullQ nE).nT := rfl
  have hnE : (I.fullQ nE).nE = nE := rfl
  unfold Sr2lnkrtTuAsPrefill.later Sr2lnkrtTuAsPrefill.labels Sr2lnkrtTuAsPrefill.labelA
  simp only [e37, e1, eg, en]
  rw [hnE] at h6
  omega

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRA a: first shrink of `BldRTAt` (primed copy; `RT*`, `RD*`, `RM*` untouched)

Agent BLDRA, 2026-12-24. Tag `RA`; backups `/tmp/asmBLDRAbak/`. Structure `Sr2lnkrtTuAsASMBldRAAt` = `BldRTAt` (51 fields) minus the 4 derived below (47 left).

## TABLE (fields of `BldRTAt`; D = derived here, R = still residual)
| field | status | producer |
|---|---|---|
| `CA` | D | `bldRA_CA` = `bldRM_CA` (with `Dt.hΛ hksT hdgT hDm`, ties proved by `bldRD_hΛ/hksT/hdgT/hDm`) with `extF` re-proved at `E := liveEnd` (right disjunct, `H.hfr`) |
| `i_ha1def` | D | tie `ha1 : Dt.a1q = ..` (`bldRD_ha1`, rfl) |
| `i_hvB` `i_hrB` | D | ties `hvB hrB`: `VofOK/RclOK` at `Ztail` (`bldRD_hvB/hrB`, option (a)) |
| all other 47 | R | unchanged (later files) |
Ties are hypotheses of `bldRA_toRT`; at `Dt := bldRD_Dt ..` they are `bldRD_*`.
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

/-- Residual structure of the primed record (RAa): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRRAaAt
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
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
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

theorem bldRA_CA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) Dt.Λ Dt.ks Dt.dg Dt.Dm := by
  have c := bldRM_CA B H Dt hΛ hksT hdgT hDm μ1 hm nE
  have hfr := H.hfr
  have hnd := bldRM_nd (I := I)
  rw [hnd] at hfr
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  refine ⟨c.F, c.hnB, Or.inr ?_, c.Kc0, c.ksle⟩
  change I.FR + I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) ≤ I.B0
  omega

/-- The residual at the single choice of data. -/
abbrev BldRRAaAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRRAaAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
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

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDRA b: second shrink of `BldRTAt` (primed copy; supersedes `BldRAa`; `RT*`, `RD*`, `RM*` untouched)

Agent BLDRA, 2026-12-24. Structure `Sr2lnkrtTuAsASMBldRAbAt` = `BldRTAt` (51 fields) minus 8 derived = 43 residual.
`BldRAbFin` = `BldRTFin` over the canonical `Dt := bldRA_Dt` (= `bldRD_Dt` with `w8 := T5w (lab).etup xq`): the 3 pins `hΛ hksT hBud` are gone, `hd0` is a pin field (as `BldRORes.hd0`).

## TABLE (fields of `BldRTAt`; D = derived here, R = still residual)
| field | status | producer |
|---|---|---|
| `CA` | D | `bldRA_CA` (`bldRM_CA` + `extF` at `E := liveEnd`) with ties `hΛ hksT hdgT hDm` (`bldRD_*`) |
| `i_ha1def i_hvB i_hrB` | D | ties (`bldRD_ha1` rfl; `bldRD_hvB/hrB`: `VofOK/RclOK`, option (a)) |
| `i_hw8` | D | choice `bldRA_Dt.w8 := T5w (sr2lnktLab ..).etup xq` (`rfl`) |
| `r4_hlow` | D | `ASMT4_hlow` for `done0 = BldI_done0 ..` (tie `hd0`; `LayWB/LayNB >= B0 + LayK` by unfolding) |
| `r4_hnIdef` | D | `I.nI_eq` (`sr2lnkrpd_nI`; `h.nI = nTag/nFam` is `rfl`) |
| `hnGb` | D | `pl.sig.nG = sr2lnklG ent = L.nb` by `simp` through `NU5Pl/NU2Pl/NU1Fix/PL1Pl`, `sr2lnks_G` |
| `r5_hmP` | R (HARD, see below) | `pl.itm.PH = PHa = (fullQ).phA` vs `pl.ph.A` (shifted placement address): needs the `ASMS3Fld` address chain (`ASMS3b e147`), not `rfl` |
| `x4_hE` | R | `Tight.placement (Tot := TP2Total ..)` + `ASMT4_hTot` (14 count hyps on `T4Pl0`); `PL1S0 + Tot + 1 < EDG = liveEnd + 1` |
| `r4_hHv` | R | `ASMT4_hHv` (32 field bounds `<= space + 4000 Zb`) + `TDQEx_le` |
| `d_*` (15), `m_*` (8), `i_hw2Z i_hnW i_hnCls i_hAr i_hDWEsp`, `r5_hmV hmR hrclLt`, `r4_hbv hnB hpOutZ`, `x4_hsub hd hnPvInv`, `p_hnl p_hsh p_hDall`, `o_O` | R | unchanged |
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

/-- Residual structure of the primed record (Ab): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRAbAt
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
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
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
  x4_hnPvInv : nPv ≤ z.nInv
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

/-- The canonical `Dt`: `bldRD_Dt` with `w8` chosen (`T5w` of the label table). -/
def bldRA_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { bldRD_Dt B H U hnc hη tm sz F with
    w8 := sr2lnkrtTuAsASMT5w (sr2lnktLab I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ))
      I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP).etup U.xq }

theorem bldRA_nGb (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    (bldRPpl B H U Dt).sig.nG ≤ L.nb := by
  have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
  have : (bldRPpl B H U Dt).sig.nG = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := by
    simp [bldRPpl, sr2lnkrtTuAsNU5Pl, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsPL1Pl, sr2lnkrtTuAsPL1Pl0,
      sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00, sr2lnkrtTuAsNU2Shift]
  omega

theorem bldRA_hlowWB (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayWB B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayNB B0 z := by
  unfold sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  omega


theorem bldRAb_CA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) Dt.Λ Dt.ks Dt.dg Dt.Dm :=
  bldRA_CA B H Dt hΛ hksT hdgT hDm μ1 hm

/-- The residual at the single choice of data. -/
abbrev BldRAbAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAbAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRA_Dt`. -/
structure BldRAbFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRA_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hd0 : (bldRA_Dt B H U hnc hη tm sz F).done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT
    (bldRA_Dt B H U hnc hη tm sz F).Q0d (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAbAtI B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRA c: third shrink of `BldRTAt` (primed copy; supersedes `BldRAb`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAcAt` = `BldRTAt` (51 fields) minus 10 derived = 41 residual. `BldRAcFin` as `BldRAbFin` (canonical `Dt := bldRA_Dt`; takes `S0`).

## TABLE (delta to `BldRAb`; see its docstring for the first 8)
| field | status | producer |
|---|---|---|
| `x4_hnPvInv` | D | `nPv = PA` (`Ok.nPv_eq`), `z.nInv = (numJ/nP+1)*PA` (rfl): `Nat.le_mul_of_pos_left` |
| `i_hDWEsp` | D | `h.DWE = LayDWE`; `DWE + nE*nW <= ChAE` (`ASMT4_lay_le`), `ChAE <= liveEnd` (`S0.hEge`), `liveEnd <= PB <= space` |
| `r4_hpOutZ` | R, TRUE-BUT-UNLINKED | `pOut = L.np - 1 <= Ztail`: `I.nP` is a free field of `Sr2lnkrtTuAsASMCase`, no stated link `L.np - 1 <= I.nP` (needs a Case/Plan hypothesis; `Sr2lnkiLab .. 0 (L.np-1) nP` is the pOut population) |
| `x4_hd : d + 3 < lim.depth` | R | from `H.hok` / `H.hd`, depth not yet traced |
| `r5_hmP` | R | see BldRAb (needs the `ASMS3Fld` address chain) |
| `x4_hE r4_hHv` | R | `Tight.placement` + `ASMT4_hTot` / `ASMT4_hHv` (14 + 33 hypotheses on `T4Pl0`/`h`) |
| `d_* (15) m_* (8) i_hw2Z i_hnW i_hnCls i_hAr r5_hmV r5_hmR r5_hrclLt r4_hbv r4_hnB x4_hsub p_hnl p_hsh p_hDall o_O` | R | unchanged |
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

/-- Residual structure of the primed record (Ac): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRAcAt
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

theorem bldRA_nPvInv (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) : I.fam.nPv ≤ (I.shape nE).nInv := by
  rw [H.nPv_eq hnc hη.le]
  show I.PA ≤ (I.numJ / I.nP + 1) * I.PA
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem bldRA_DWEsp (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) :
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).DWE ≤ I.lim.space :=
  (Nat.le_add_right _ _).trans ((sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).1.trans
    (S0.hEge.trans (I.liveEnd_le.trans H.i_hPBsp)))

/-- The residual at the single choice of data. -/
abbrev BldRAcAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAcAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRA_Dt`. -/
structure BldRAcFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRA_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hd0 : (bldRA_Dt B H U hnc hη tm sz F).done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT
    (bldRA_Dt B H U hnc hη tm sz F).Q0d (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAcAtI B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRA_Dt B H U hnc hη tm sz F) μ1 hm


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDMJ1: the N-dependent sig numerics `bldMJ_nu` (formula route) and the mask-record facts it discharges

Prefix `bldMJ_`. Agent BLDMJ, 2026-12-25. `BldRYRec.nu : BldRYNum` is the producer-chosen numerics; the canonical choice is
`bldMJ_nu L nc om S Xz` with `S := I.lim.space`, `Xz := I.Zfront`:
`J = 6 nb`, `Rm = TbR`, `Wm = TbW + 2^wm + 1`, `wm = wm0 = wm1 = wy = sr2lnkreWm`, `M = X = S`.
Tie: `R.nu = bldMJ_nu L nc om I.lim.space R.Xz` (a field equation `hnu`, or replace the field by this term).

RESIDUAL OBLIGATIONS (named atoms; each is a "fits in `lim.space`/`lim.word`" bound from `Need.Ok`), per record `T`/`P`
(`E` additionally `hDm : Dm <= S`, `hgM`, `hY2`, `hYl`):
 `A_HT : TbK L nc om Dm + Wm <= S` (the `HT` field; `bldMJ_HT*`),
 `A_M0 : c0 + FR + nB*(nT+nF) + Dm + nT + nF + nB <= S` (`hM0`, `bldMJ_hM0`), `A_M1 : c1 + 2*nB <= S` (`hM1`),
 `A_V  : mk + Wn + Kc + 3G + 16 (Wm + 2^Wn + 4) + Wn + 8 <= S` (`hV`), `hmM : mk <= S`, `hxM : xv <= S`,
 `hMW : S <= lim.word`, `A_WD : 16 (B .. + X + 4) <= lim.word` (`hWD`), `hdD`, `hm`, `hnB`, `hG`, `hx hκ hxX`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

section
variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The canonical N-dependent numerics. -/
def bldMJ_nu (S Xz : ℕ) : BldRYNum :=
  ⟨6 * L.nb, sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1, sr2lnkreTbR L nc, S, Xz, sr2lnkreWm L nc,
    sr2lnkreWm L nc, sr2lnkreWm L nc, sr2lnkreWm L nc⟩

theorem bldMJ_HT (S Xz Dm : ℕ) (hM : sr2lnkreTbK L nc om Dm + (bldMJ_nu L nc om S Xz).sWm ≤ S) :
    Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (bldMJ_nu L nc om S Xz).sJ Dm
      (bldMJ_nu L nc om S Xz).sWm (bldMJ_nu L nc om S Xz).sRm (bldMJ_nu L nc om S Xz).sM :=
  sr2lnkre_XTB' nc om (Nat.le_succ_of_le (Nat.le_add_right _ _)) hM





theorem bldMJ_hWm0 (S Xz : ℕ) : 2 ^ (bldMJ_nu L nc om S Xz).swm0 ≤ (bldMJ_nu L nc om S Xz).sWm := by
  simp [bldMJ_nu]; omega

theorem bldMJ_hWm1 (S Xz : ℕ) : 2 ^ (bldMJ_nu L nc om S Xz).swm1 ≤ (bldMJ_nu L nc om S Xz).sWm := by
  simp [bldMJ_nu]; omega




end

end APSPResearch.Modular.SharedRows

end
end

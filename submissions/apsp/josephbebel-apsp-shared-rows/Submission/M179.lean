module

public import Submission.M130
public import Submission.M138
public import Submission.M153
public import Submission.M155
public import Submission.M159
public import Submission.M174
public import Submission.M176
public import Submission.M177
public import Submission.M178
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-! # BLDK d: the BldB-instantiated deliverables `sr2lnkrtTuAsASMBldK_R0R1` and `sr2lnkrtTuAsASMBldK_h15_19` (see the table in `BldKc`).

`BldKRes` has the same shape as `BldGRes2` (`mu : ∀ μ1, Mfr μ1 → KMu ..`), replacing the 7 fields `R0 R1 h15..h19` of `BldGMu2` (the remaining `C hprov hT` stay with BLDJ/BLDE).
`bldK_R0R1 Rs μ1 hm : R0 × R1`; `bldK_h15_19 hex TF hd4 C Rs μ1 hm : h15 ∧ .. ∧ h19` (`hex` from `ASMR0_hex`, `TF := BldBTailFacts`, `C := Mu2.C`).
-/
set_option autoImplicit false
set_option linter.defProp false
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

/-- **THE ONE RESIDUAL for `R0 R1 h15..h19`** over the BldB inputs. -/
structure BldKRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, (sr2lnkrtTuAsWP1cMfrDef ((I.mem μ')) (I.scr) (sr2lnkrtTuAsWP3Dpv)) μ1 → Sr2lnkrtTuAsASMBldKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.D) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.PB) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDH a: the bucket run record `G.R1 : ASMR1Res` of `BldCResid` (at `E := ChAE B0 z`) from the loaded run and ONE residual.

Tag BLDH. Imports `BldCb` (type of `BldCGen.R1`). Counts: `ASMR1Res.fr` has 33 fields, `.b` 98 fields (incl. `Tf hsub hf`);
this file DERIVES 2 + 10 of them and leaves `BldHFr` (31) + `BldHBk` (88) + `hPA` as the ONE residual `BldHRes` (same binders as `BldCGen`).
`bldH_R1 (R : BldHRes ..) : BldHTy ..` (= `BldCGen.R1`'s type) is the deliverable; plug `G.R1 := bldH_R1 R`.

## TABLE (derived here)
| field | how | status |
|---|---|---|
| `fr.hE` (`E = ChAE B0 z`) | `rfl` (E is instantiated to `ChAE`) | DERIVED |
| `fr.hhas` | `U.hhas` (`EdgeData`), `U.nT_eq` (`z.nT = label.nT`, `tau = etup ∘ xq`) | DERIVED |
| `b.hPV hnInv hZb ht hKc hnF` | `rfl` (`I.geo/I.split/I.steps` are `sr2lnkreΓ/Z/sT`) | DERIVED |
| `b.hAO` (`2 = nPv / Γ.PA + 1`, `nPv := PA`) | `Nat.div_self` from the new residual atom `hPA : 0 < I.PA` | DERIVED from `hPA` |
| `b.hdom` | `H.pre.dom` | DERIVED |
| `b.hsp b.hsw` | `H.hlim`, `H.hword` | DERIVED |
| (inside `ASMR1_R1`, not fields) `hd4 hlim hword hh hzW.. hSL hSL1 hAO1 hoffW hoffJ hMK N' hpost mbIn mtIn` | already derived in R1a | -- |

## TABLE (residual, with producer and consumer)
Front `fr μ1 (hm : Mfr μ1)` (31 fields, consumer `TP14Res.fr` via `ASMR1_R1`):
| fields | producer | note |
|---|---|---|
| `hex N hnE hed hW hN hJ hnW hMK Λ ks dg Dm C hDs` | word/space bucket P (`ASMPOut`, `ASMEM`, `WP4d_atoms`), loader cells (`Mfr` agreement, `hed`) | `hnW hMK` are `rfl` on `I.shape` (`PSz.nW = 3*nB`, `nMK = nF*nI`, checked) but stay fields until `fr` is stated at `I.shape` (they are `z.nW = 3*nB` for the generic `z`); `hW hN hJ` are `PSz.totW/N/J` once `Q.cr/cn/cj = label.cR/cn/cJ` (see Q0d below) |
| `sp nl hnl hlib Bb hP hfxbd` | `WP1d_program`, `WP1_place`, `BldBDes.hnl` (`(D.sp nl).nl = nl`) | design (BLDA) |
| `R0 R1 h15..h19 hprov` | TF/TQ/GX/GL/EN/ChB stage lemmas (`TP14Stg`) | BLDG front run supplies R0 |
| `hT` (front time `≤ Tfr`) | Z/WP6c (`hsz_inst`), BLDE owns the BC/TM/habs/hY1 block: take as exact residual | BLDE |
Back `b μ1 μ2 hm hp` (88 fields, consumer `TP14BRes` via `ASMR1_R1`):
| fields | producer | note |
|---|---|---|
| `hN π F lst φ nE nI hz hnP FTl OTl hFTn hOTn hFTg hOTg` | run (`I.N`, `I.π`, `I.fam.frame I.φ`, `U.lst`), bucket T2 | see OPEN POINT 1 |
| `hcrL hcjL hcnL hQx hQk hQb hQl hQ1 hQw hQn hQmk hmkTq` | decoder `Q0`: `rfl` iff `Dt.Q0d` is the canonical `TLFDat` built from `lst π F φ` | OPEN POINT 2 |
| `C dg B A hLS hLK hexS lamx T1 hLamT hT1Z hPV1` | bucket P (`WP4d_atoms`, `sr2lnkrtTuAsB4_at_pow`) | |
| `pR..iLog hpR..hbody hDR hDV hDZ hDJ1 hDJ2 hDO` | `WP1d_program`, `Dep ASMDep_hDall` (depth `<= D`) | |
| `hpool0 hLμ` | loader `Mfr` (`μ1` = actual memory off `[Scr, Scr+Dpv)`), front stage output | |
| `hT` (chain-B time `≤ Tb`) | Z/WP6c, `TT1b` rcl/vof/jof, TQ3a/d | BLDE |
| `Tf hsub hf` | `NU1Tabs` (`sr2lnkrtTuAsNU1_holds`), `ASMS7_hfNU1` (`mtIn` supply) | BLDI `doneIB := done0 ++ [(REP,nT,qfc)] ++ S2B4Tabs ++ [(nlA,nT,TMNlv h pl)]`: the NL table is NOT in `B4Tabs`, so it goes into `Tf` (`Tf := (NU1 tabs) ++ [(nlA,nT,TMNlv h pl)]`, `hsub` then holds by BldI's shape of `doneIB`); `hf` must also give `ChACHolds μ3` for it: `μ3 (nlA+j) = TMNlv j`, cells in `[ChAE, liveEnd)` untouched by chain B and by `Mfr` (frees only `[Scr, Scr+Dpv)`), `= I.mem μ'` (Prefill NL call `nlVals`). Exact atom, in `b.hf`/`b.hsub` |

## OPEN POINTS (exact; none refuted yet)
1. `nPv`. `R1Res` fixes `nPv := I.PA` (= `Γ.PA t`), but `I.fam.nPv = sr2lnkdNPv .. nP = max I.nP Γ.PA` (`sr2lnkFamOf`), and `I.label`, `I.fam.pv I.π : Fin numJ → Fin I.fam.nPv`,
   `U.lst : List (Sr2lcEdge numR numJ I.fam.nPv)`. They agree only under the tie `I.nP ≤ I.PA` (`hnPv : I.fam.nPv = I.PA`, NOT `rfl`, checked). So `π F lst` stay fields (`hz`
   is TRUE only if `max I.nP I.PA = I.PA`; if `I.nP > I.PA` then `hz` is false for every `π : Fin numJ → Fin I.PA`): atom `I.nP ≤ I.PA`, producer bucket T2 / WP5dGap.hnPv; plus `0 < I.PA` (`hPA`).
2. `Dt.Q0d` is a free field of `BldBData`; the ties `hcrL.. hQmk` are hypotheses on it, not `rfl`. They become `rfl` only with a canonical `Q0d`
   (`xv := TLBXv Z t lst`, `κv := TLBKv`, `bv := TLBBv .. π lst`, `lv`, `k1`, `cr := label.cR`, `cj := label.cJ`, `cn := I.cn`, `wV/nV := TLDwr/TLDnr`, `mkX := tagIx ∘ TLMk`),
   which needs the cast of OPEN POINT 1 for `lst`/`π`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Front residual of the bucket run (`ASMR1FrRes` minus the fields derived at the loaded run, see the table). -/
structure Sr2lnkrtTuAsASMBldHFr (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) : Type where
  hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W
  N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds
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

/-- Back residual of the bucket run (`ASMR1BRes` minus the fields derived at the loaded run). -/
structure Sr2lnkrtTuAsASMBldHBk (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI : ℕ) (w : ℕ) (inst : SrListInst numR numI numJ w) (h : Sr2lnkrtTuHv) (totW : ℕ) (totN : ℕ) (totJ : ℕ) (nb : ℕ) (nbO : ℕ) (doneIB : List Sr2lnkrtTuChATab) : Type where
  hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N
  π : Fin numJ → Fin nPv
  F : Sr2lcFrame numR numJ nPv
  lst : List (Sr2lcEdge numR numJ nPv)
  φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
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
  nE : ℕ
  nI : ℕ
  hz : z = (sr2lnkrtTuAsPSz (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) Q.cn nE nB nI nF numJ nP nPv ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)))
  dg : ℕ → ℕ
  C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
  hcrL : Q.cr = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cR
  hcjL : Q.cj = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cJ
  hcnL : ∀ τ < h.nT, Q.cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card
  FTl : List ℕ
  OTl : List ℕ
  hFTn : FTl.length = L.nb
  hOTn : OTl.length = L.nb
  hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g
  hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  hPV1 : 1 ≤ h.PV
  lamx : ℕ → ℕ
  T1 : ℕ
  hLamT : ∀ i, lamx i ≤ T1
  hT1Z : T1 ≤ Zb
  hexS : ∀ i < 64, ex i ≤ S
  hLS : ex 37 + h.nTg ≤ lim.space
  hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg
  hQx : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.xv qf = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.κv qf = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQb : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.bv qf = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQl : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.lv qf = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQ1 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.k1 qf = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQw : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.wV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQn : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.nV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQmk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ κ g, Q.mkX qf κ g = (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g)
  hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1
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
  hnP : 1 ≤ nP
  hpool0 : ∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j)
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
  hLμ : ∀ i < h.nTg, μ2 (ex 37 + i) = (lamx i : ℤ)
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

/-- The bucket run record type (`BldCGen.R1`). -/
abbrev Sr2lnkrtTuAsASMBldHTy {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type :=
  Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) Tfr Tb S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB

/-- **The ONE residual of the bucket run record** (same binders as `BldCGen`). -/
structure Sr2lnkrtTuAsASMBldHRes {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type where
  fr : ∀ μ1, (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) μ1 → Sr2lnkrtTuAsASMBldHFr W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb μ1 Tfr
  hPA : 0 < PA
  b : ∀ μ1 μ2, (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsASMBldHBk W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB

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

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # BLDH b: bucket run record `G.R1` v2: canonical `Q0d`, built `π F lst φ hz`, loader/placement facts derived.

`bldH_R1b` (Case namespace) : `BldHRes2 .. : BldHTy ..`. ONE residual `Sr2lnkrtTuAsASMBldHRes2` (`fr` 11 fields of `BldHFr2`, `b` 70 fields of `BldHBk2`); was 31 + 88 + hPA.
Extra theorem hypotheses (not fields): `S0 : BldBStart`, `TF : BldBTailFacts`, `Des`, `hAD : ∀ nl, A.sp nl = D.sp nl`, `GDes : BldGDes`, `tm : BldHTimes`, `sz`, and the ONE decoder hypothesis
`hQ : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq ..) tm) sz` (BLDG's canonical record over my `base` built from `lst π F φ`).

## nPv resolved
`Ok.nPv_eq : I.fam.nPv = I.PA` (`Ok.nP_lt_PA`); `bldH_pi/bldH_F/bldH_lst` = casts (`bH_castPi/F/L`) of `I.fam.pv I.π`, `I.fam.frame I.φ`, `U.lst`; `sr2lnkrtTuAsASMBldH_cast` (by `subst`) shows lab `cR cJ nT` and `Tr` are cast-invariant. `0 < PA` from `nP < PA`. `hPA` field removed.

## DERIVED here (fr)
`hE` rfl; `hhas` (`U.hhas`); `N := TF.num`; `sp nl hnl hlib Bb hP hnE hed hnW hMK` (BLDG `bldG_place/hnE`, `Des.hnl`, `U.hed`); `hW hN hJ` (`BldGQTie` of `bldG_Q0d`); `Λ ks dg Dm := Dt.*`; `hDs hfxbd` (`GDes`).
(b) `π F lst φ nE nI hz` (`bldH_shape`), `hcrL hcjL hcnL` (cast lemma, `bldH_hcnL`), `hQx hQk hQb hQl hQ1 hQw hQn hQmk` (rfl at `bldG_Q0d .. base`), plus the 10 fields of BldHa.
## RESIDUAL (11 fr): `hex C R0 R1 h15 h16 h17 h18 h19 hprov hT`.
## RESIDUAL (70 b): `hN`; program `pR..iLog hpR..hbody hDR hDV hDZ hDJ1 hDJ2 hDO`; `dg C B A FTl OTl hFTn hOTn hFTg hOTg hPV1 hnP`; `lamx T1 hLamT hT1Z hexS hLS hLK hmkTq`; `hpool0 hLμ`; `hT`; `Tf hsub hf`.
## NL table (BLDI `doneIB` has `(nlA,nT,TMNlv h pl)`): goes in `Tf`; its Holds `μ3 (nlA+j) = TMNlv j` is inside `b.hf` (NOT proved here).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The decoder data of `base` that no tie constrains (times are overridden by `bldG_Q0d`). -/
structure Sr2lnkrtTuAsASMBldHTimes where
  dweV : (ℕ → ℕ) → ℕ → ℕ
  mkT : (ℕ → ℕ) → ℕ → ℕ → ℕ
  nbW : ℕ
  nbN : ℕ

def bH_castPi {numJ n m : ℕ} (e : n = m) (π : Fin numJ → Fin n) : Fin numJ → Fin m := fun j => Fin.cast e (π j)
def bH_castF {numR numJ n m : ℕ} (e : n = m) (F : Sr2lcFrame numR numJ n) : Sr2lcFrame numR numJ m := e ▸ F
def bH_castL {numR numJ n m : ℕ} (e : n = m) (l : List (Sr2lcEdge numR numJ n)) : List (Sr2lcEdge numR numJ m) := e ▸ l

section
variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S0 L} {nc : ℕ}
  {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}

noncomputable abbrev sr2lnkrtTuAsASMBldH_fp (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) :=
  (sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ

noncomputable abbrev sr2lnkrtTuAsASMBldH_Y (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) :=
  sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ)

/-- the nested labelling at the R1 data. -/
noncomputable abbrev sr2lnkrtTuAsASMBldH_lab {numR numI numJ w nPv : ℕ} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (nP : ℕ) :=
  sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ) (sr2lnkrtTuAsASMBldH_Y hk hL nc om η N es φ) inst π F 0 (L.np - 1) nP

noncomputable abbrev sr2lnkrtTuAsASMBldH_tr {numR numI numJ w nPv : ℕ} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) :=
  sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ) (sr2lnkrtTuAsASMBldH_Y hk hL nc om η N es φ) inst π F

/-- **The canonical decoder base** built from `lst π F φ` (`cr cn cj t*` are overridden by `bldG_Q0d`; the decoder fields make all `hQ*` ties `rfl`). -/
noncomputable def sr2lnkrtTuAsASMBldH_Q0d {numR numI numJ w nPv : ℕ} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (lst : List (Sr2lcEdge numR numJ nPv)) (nP : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) : Sr2lnkrtTuAsTLFDat where
  xv := sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst
  κv := sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst
  bv := sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst
  lv := sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst
  k1 := sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst
  cr := (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst π F nP).cR
  cn := fun τ => 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ) (sr2lnkrtTuAsASMBldH_Y hk hL nc om η N es φ)
    (sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ).1 (sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ).2.1 (sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ).2.2.1).card
  cj := (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst π F nP).cJ
  dweV := tm.dweV
  wV := fun _ τ ρ j => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ) τ ρ j
  nV := fun _ τ ρ j => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η N es φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ) τ ρ j
  mkT := tm.mkT
  mkX := fun _ κ g => (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g)
  tX := 0
  tK := 0
  tB := 0
  tL := 0
  tK1 := 0
  tR := 0
  tN := 0
  tJ := 0
  tDw := 0
  tWb := 0
  tNb := 0
  tMkx := 0
  tMkt := 0
  nbW := tm.nbW
  nbN := tm.nbN

/-- The `nPv` cast is invisible to the labelling data. -/
theorem sr2lnkrtTuAsASMBldH_cast {numR numI numJ w n m : ℕ} (e : n = m)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin n) (F : Sr2lcFrame numR numJ n) (nP : ℕ) :
    (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst (bH_castPi e π) (bH_castF e F) nP).cR = (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst π F nP).cR ∧
    (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst (bH_castPi e π) (bH_castF e F) nP).cJ = (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst π F nP).cJ ∧
    (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst (bH_castPi e π) (bH_castF e F) nP).nT = (sr2lnkrtTuAsASMBldH_lab hk hL nc om η N es φ inst π F nP).nT ∧
    ∀ τ, sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst (bH_castPi e π) (bH_castF e F) τ = sr2lnkrtTuAsASMBldH_tr hk hL nc om η N es φ inst π F τ := by
  subst e
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
end

/-- Front residual (v2). -/
structure Sr2lnkrtTuAsASMBldHFr2 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (dg : ℕ → ℕ) (Dm : ℕ) : Type where
  hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W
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

/-- Back residual (v2); `π F lst φ nE nI` are parameters (built from the run). -/
structure Sr2lnkrtTuAsASMBldHBk2 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI : ℕ) (w : ℕ) (inst : SrListInst numR numI numJ w) (h : Sr2lnkrtTuHv) (totW : ℕ) (totN : ℕ) (totJ : ℕ) (nb : ℕ) (nbO : ℕ) (doneIB : List Sr2lnkrtTuChATab) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (lst : List (Sr2lcEdge numR numJ nPv)) (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) (nE : ℕ) (nI : ℕ) : Type where
  hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N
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
  dg : ℕ → ℕ
  C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
  FTl : List ℕ
  OTl : List ℕ
  hFTn : FTl.length = L.nb
  hOTn : OTl.length = L.nb
  hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g
  hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  hPV1 : 1 ≤ h.PV
  lamx : ℕ → ℕ
  T1 : ℕ
  hLamT : ∀ i, lamx i ≤ T1
  hT1Z : T1 ≤ Zb
  hexS : ∀ i < 64, ex i ≤ S
  hLS : ex 37 + h.nTg ≤ lim.space
  hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg
  hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1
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
  hnP : 1 ≤ nP
  hpool0 : ∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j)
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
  hLμ : ∀ i < h.nTg, μ2 (ex 37 + i) = (lamx i : ℤ)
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

/-- The ONE residual (v2). -/
structure Sr2lnkrtTuAsASMBldHRes2 {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) (pπ : Fin numJ → Fin PA) (pF : Sr2lcFrame q.numR numJ PA) (plst : List (Sr2lcEdge q.numR numJ PA)) (pφ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es)) (pnE : ℕ) (pnI : ℕ) (psp : Sr2lnkrtTuAsHSpec) (pΛ : Sr2lnkrexrL) (pks : ℕ → ℕ) (pdg : ℕ → ℕ) (pDm : ℕ) : Type where
  fr : ∀ μ1, (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) μ1 → Sr2lnkrtTuAsASMBldHFr2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb μ1 Tfr psp pΛ pks pdg pDm
  b : ∀ μ1 μ2, (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsASMBldHBk2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB pπ pF plst pφ pnE pnI


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

def bldH_pi (I : Sr2lnkrtTuAsASMCase A) (e : I.fam.nPv = I.PA) : Fin I.numJ → Fin I.PA := bH_castPi e (I.fam.pv I.π)
def bldH_F (I : Sr2lnkrtTuAsASMCase A) (e : I.fam.nPv = I.PA) : Sr2lcFrame I.numR I.numJ I.PA := bH_castF e (I.fam.frame I.φ)
def bldH_lst (I : Sr2lnkrtTuAsASMCase A) (U : I.EdgeData μ' CLS nE nT) (e : I.fam.nPv = I.PA) : List (Sr2lcEdge I.numR I.numJ I.PA) := bH_castL e U.lst

/-- the canonical `base` at the loaded run (final `Dt.Q0d := bldG_Q0d I base sz`). -/
def bldH_canon (I : Sr2lnkrtTuAsASMCase A) (U : I.EdgeData μ' CLS nE nT) (e : I.fam.nPv = I.PA) (tm : Sr2lnkrtTuAsASMBldHTimes) : Sr2lnkrtTuAsTLFDat :=
  sr2lnkrtTuAsASMBldH_Q0d hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) (bldH_lst I U e) I.nP tm

theorem bldH_shape (I : Sr2lnkrtTuAsASMCase A) (e : I.fam.nPv = I.PA) :
    I.shape nE = sr2lnkrtTuAsPSz (sr2lnkrtTuAsASMBldH_lab hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) I.nP)
      I.cn nE (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) I.numJ I.nP I.PA (I.split.nTag I.steps) := by
  have c := sr2lnkrtTuAsASMBldH_cast (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es) e I.φ I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.nP
  unfold shape sr2lnkrtTuAsTP17z sr2lnkrtTuAsPSz bldH_pi bldH_F
  rw [c.1, c.2.1, c.2.2.1]
  rfl

theorem bldH_hcnL (I : Sr2lnkrtTuAsASMCase A) (e : I.fam.nPv = I.PA) (τ : ℕ) :
    I.cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η I.N I.es) (sr2lnksT L nc η I.N I.es) (sr2lnkrtTuAsASMBldH_fp hk hL nc om η I.N I.es I.φ) (sr2lnkrtTuAsASMBldH_Y hk hL nc om η I.N I.es I.φ)
      (sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) τ).1 (sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) τ).2.1
      (sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) τ).2.2.1).card := by
  have c := sr2lnkrtTuAsASMBldH_cast (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es) e I.φ I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.nP
  unfold bldH_pi bldH_F
  rw [c.2.2.2 τ]
  rfl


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
# BLDRP c: bridge `RP.. = Cpy..`, `rest_eq'`, `Positive` from a `CpyEZRes` (`ModSr2LayNestedKindRamTuAsASMBldRPc`)

Agent BLDRP, 2026-12-24. DECISION (least cascade): `ASMInput` WAS edited in place (48 downstream modules, all rebuilt): `Input.rest/helpers` now use the
statement-level copy-stage program of `ASMRPprog` (imports no Cpy file: `Cpyf` is downstream of `Input`, so `Input` cannot import it).
Further in-place edits: `ASMLoad.Positive` (now the semantic statement, see TABLE), `ASMWrap_meets` (hypothesis `hne` semantic),
`BldBb.Ok.additions` and `BldA.helpers_lookup` (use `RP_lookup`), `BldBd` (removed `bldB_sy`, `bldB_positive`), `BldA` (removed `rest_eq`),
`BldFa` (see there). Backups in `/tmp/asmBLDRPbak/`.

## TABLE (old statement -> new statement)
| old | new |
|---|---|
| `Input.rest nl hb := ASMGRestC (DnWnC) L.nb m L.nb hT tsz (L.np-1) (entry hT tsz)` | `RPRestC (DnWnC) L.nb m L.nb hT tsz (L.np-1) (RPPSh hT tsz) (2^(WP4eS+6)) (WideK) (np) (entry hT tsz)` (`hT = hb+1+(QE.H ..).length`) |
| `Input.helpers .. ++ Prefill.extra L nc nl hT tsz` | `.. ++ RPExtra L nc nl hT tsz` (= `extra ++ [sr2lkrtShiftBody]`) |
| `ASMCpyRestC` (Cpyf; `c0' = 1`) | `RPRestC` has the parameter `c0`; instantiated with `c0 = 2^(WP4eS+6)`; see FINDING 1 |
| `Case.Positive := ∃ sy : EZRes .., .. ∧ EZRest sy = A.rest` | `Case.Positive := ∀ r μ' CLS nE nT, Loaded → 0<nE → ∃ T2, I.Tld + 5 + T2 ≤ T0 ∧ Ends I.lim I.P I.dp (A.rest nl hb) ⟨loc r, mem μ'⟩ T2 (I.post)` |
| `Wrap_meets (hne : .. ∃ sy : EZRes ..)` | `hne : 0 < nE → ∃ T2, Tld + 5 + T2 ≤ T0 ∧ Ends .. Rest ⟨loc, μ1⟩ T2 (GuardPost ..)` (so `Solve`, `Close.Build` text unchanged) |
| `BldA.rest_eq` (`EZRest SY = planB.rest`, 23 pins) | `rest_eq` below (`CpyEZRest SY = A.rest nl hb`; extra pins `hpSh hjX hjD hjN hjB' hc0 hK0 hnp`) |
| `bldB_sy`/`bldB_positive` (BldBd, `EZRes`) | `BldRPd` (`CpyEZRes`) |
| `Ok.lookups/additions` (`Prefill.lookup H.hin`) | unchanged statements, proof via `RP_lookup` (4 old facts + `Ok.shift : P[RPPSh hT tsz]? = some sr2lkrtShiftBody`) |

## FINDING 1 (defect of Cpyf, fixed)
`ASMCpyRestC` passes `c0' = 1`: the program then computes `Ph = PB + prod^K0`, but the adapter table of `Cpya` needs `Ph = PB + polyBound (WP4eS+6) WideK ps`
(stages use `[PB, PB+Dq)` with `Dq >= polyBound s0 k0`, `s0 <= WP4eS+6`, so `kB : PB + Dq <= Ph` fails for `c0' = 1`). `RPRestC` takes `c0 := 2^(WP4eS+6)`;
`RP_bnd_eq : Bnd (2^s) K ps = polyBound s K ps` (`ps.length = 5`). All Cpy lemmas are generic in `c0'` (`hc1 : 1 <= c0'`).
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows
open Light

/-! ### bridge `RP.. = Cpy..` -/

theorem sr2lnkrtTuAsASMRP_Pi_eq : sr2lnkrtTuAsASMRPPi = sr2lnkrtTuAsASMCpyPi := rfl

theorem sr2lnkrtTuAsASMRP_Poly_eq (c d : ℕ) : sr2lnkrtTuAsASMRPPoly c d = sr2lnkrtTuAsASMCpyPoly c d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sr2lnkrtTuAsASMRPPoly, sr2lnkrtTuAsASMCpyPoly, ih, sr2lnkrtTuAsASMRP_Pi_eq]

theorem sr2lnkrtTuAsASMRP_Stage_eq : @sr2lnkrtTuAsASMRPStage = @sr2lnkrtTuAsASMCpyStage := by
  funext c pSh jX jD jN jB c0 K np
  simp only [sr2lnkrtTuAsASMRPStage, sr2lnkrtTuAsASMCpyStage, sr2lnkrtTuAsASMRP_Poly_eq]

theorem sr2lnkrtTuAsASMRP_Rest_eq : @sr2lnkrtTuAsASMRPRest = @sr2lnkrtTuAsASMCpyRest := by
  funext Wc c M pdiv ppv pO pSh jX jD jN jB c0' K0 np pFr pB pIB K K2 K3 jPB jPOOL jsFr jsB q u tailS
  simp only [sr2lnkrtTuAsASMRPRest, sr2lnkrtTuAsASMCpyRest, sr2lnkrtTuAsASMRP_Stage_eq]

theorem sr2lnkrtTuAsASMRP_JX (m : ℕ) : sr2lnkrtTuAsASMRPJX m = sr2lnkrtTuAsASMCpyJX m := rfl
theorem sr2lnkrtTuAsASMRP_JD (m : ℕ) : sr2lnkrtTuAsASMRPJD m = sr2lnkrtTuAsASMCpyJD m := rfl
theorem sr2lnkrtTuAsASMRP_JN (m : ℕ) : sr2lnkrtTuAsASMRPJN m = sr2lnkrtTuAsASMCpyJN m := rfl
theorem sr2lnkrtTuAsASMRP_JB (m : ℕ) : sr2lnkrtTuAsASMRPJB m = sr2lnkrtTuAsASMCpyJB m := rfl

theorem sr2lnkrtTuAsASMRP_bnd_eq {ps : List ℕ} (h : ps.length = 5) (s K : ℕ) :
    sr2lnkrtTuAsASMCpyBnd (2 ^ s) K ps = polyBound s K ps := by
  rw [sr2lnkrtTuAsASMCpy_polyBound h]; rfl


namespace Sr2lnkrtTuAsASMCase
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η} {I : Sr2lnkrtTuAsASMCase A}

/-- The shift helper is placed at `RPPSh hT tsz` (the 5th appended helper). -/
theorem Ok.shift (H : I.Ok) : I.P[sr2lnkrtTuAsASMRPPSh I.hT I.tsz]? = some sr2lkrtShiftBody :=
  (sr2lnkrtTuAsASMRP_lookup (L := L) (nc := nc) (sp := A.sp I.nl) H.hin rfl rfl).2.2.2.2



end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRP d: the arithmetic ties of the copy stage at `Case.Ok` (`ModSr2LayNestedKindRamTuAsASMBldRPd`)

`Ok.cpy_arith`: for every `H : I.Ok` with `addressThreshold L nc ≤ I.N` (planB: `BldA.neu_addr`), with `s = WP4eS+6`, `K0 = WideK`,
`c0 = 2^s`, `np = sr2lnkrmNp L.nb 0`, `Q = Bnd c0 K0 ps`:
`ps.length = 5`, `Q = polyBound s K0 ps` (so `hPh : Ph = PB + polyBound ..`), `Q <= word` (`hwBnd`), `np <= Q` (`hnpQ`),
`PB + Q + np <= lim.space` (`htop`), `lim.space <= word` (`hsw`). ALL TRUE (no mismatch): `htop` is `Cpy_top` with
`I.D = SpaceD (QE.need η) s K0 ps np` (`Case.D`, by `rfl`) and `H.hlim : lim.space = PB + D`; `hnpQ` is `Cpy_np_le_Q` with
`np <= N` from `addressThreshold` and `1 <= K0` (`WP4e_hk`, `KY >= 1`); `hwBnd`/`hsw` are `H.hwide`.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η} {I : Sr2lnkrtTuAsASMCase A}

theorem wideK_pos (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : 1 ≤ sr2lnkrtTuAsASMWideK L nc om η := by
  have hY : 1 ≤ sr2lnkrtTuAsWP4eKY L nc η := by unfold sr2lnkrtTuAsWP4eKY; omega
  have := sr2lnkrtTuAsWP4e_hk L nc η
  unfold sr2lnkrtTuAsASMWideK
  omega

theorem Ok.cpy_arith (H : I.Ok) (ht : Sr2lnkrtTuAsASMCase.addressThreshold L nc ≤ I.N) :
    I.ps.length = 5 ∧
    sr2lnkrtTuAsASMCpyBnd (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps =
      polyBound (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) I.ps ∧
    ((sr2lnkrtTuAsASMCpyBnd (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps : ℕ) : ℤ) ≤ I.lim.word ∧
    sr2lnkrmNp L.nb 0 ≤ sr2lnkrtTuAsASMCpyBnd (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps ∧
    I.PB + sr2lnkrtTuAsASMCpyBnd (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps
      + sr2lnkrmNp L.nb 0 ≤ I.lim.space ∧
    (I.lim.space : ℤ) ≤ I.lim.word := by
  have h5 : I.ps.length = 5 := rfl
  have hb := sr2lnkrtTuAsASMRP_bnd_eq h5 (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η)
  have hwide := H.hwide
  have hlim := H.hlim
  have hD : I.D = sr2lnkrtTuAsASMSpaceD (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6)
      (sr2lnkrtTuAsASMWideK L nc om η) I.ps (sr2lnkrmNp L.nb 0) := rfl
  have htop := sr2lnkrtTuAsASMCpy_top (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) I.ps
    I.PB (sr2lnkrmNp L.nb 0) I.D hD
  have hnN : sr2lnkrmNp L.nb 0 ≤ I.N := by
    have := ht; simp only [Sr2lnkrtTuAsASMCase.addressThreshold, max_le_iff] at this; exact this.2.2
  have hnQ := sr2lnkrtTuAsASMCpy_np_le_Q h5 (np := sr2lnkrmNp L.nb 0) (by exact hnN)
    (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) (wideK_pos L nc om η)
  refine ⟨h5, hb, ?_, ?_, ?_, ?_⟩
  · rw [hb]
    refine le_trans ?_ hwide
    exact_mod_cast Nat.le_add_left _ _
  · rw [hb]; exact hnQ
  · rw [hb, hlim]; exact htop
  · rw [hlim]
    refine le_trans ?_ hwide
    exact_mod_cast Nat.le_add_right _ _

end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRPG a: PRIMED TYPES (copy stage): `BldRPGMu2`, `BldRPGRes`, `BldRPHRes`/`BldRPHTy`, `BldRPKRes`   [TYPE DEFINITIONS ONLY in this file]

Prefix `sr2lnkrtTuAsASMBldRPG` / Case namespace names `RPGBnd RPGPh RPGMfr BldRPGMu2 BldRPGRes BldRPKRes`. Agent BLDRPG, 2026-12-24. Backups `/tmp/asmBLDRPGbak/`.

## Substitution (old -> new), `Bnd := polyBound (WP4eS+6) WideK I.ps`, `Ph := I.PB + Bnd`, `np := sr2lnkrmNp L.nb 0`
| old | new |
|---|---|
| `WP1cMfrDef (I.mem μ') I.scr Dpv` (hyp `Mfr μ1`) | `I.RPGMfr μ' μ1 := sr2lnkrtTuAsASMRPGMfr (I.mem μ') I.scr Dpv I.PB Ph np μ1` = `(∀ a, (a<Scr ∨ Scr+Dpv ≤ a) → ¬(Ph ≤ a ∧ a<Ph+np) → μ1 a = μ a) ∧ (∀ j<np, μ1 (Ph+j) = μ (PB+j))` |
| `BldGMu2 .. PB D B0 E z P0 ..` with `D := I.D`, `P0 := I.PB` | `BldRPGMu2 μ1 := BldGMu2 .. PB (I.RPGBnd) B0 E z (I.RPGPh) ..` (abbrev; ALL 12 fields incl. `C`) |
| `BldGRes2.mu : ∀ μ1, Mfr μ1 → BldGMu2` | `BldRPGRes.mu : ∀ μ1, RPGMfr μ1 → BldRPGMuR` (RESIDUAL, per `μ1`) |
| `BldHRes2` (fr, b) | `BldRPHRes` (same binders; `Mfr` hyp = `RPGMfr μ Scr Dpv PB P np`; instantiate `D := Bnd`, `P := Ph`); `BldHTy` -> `BldRPHTy` (= `ASMR1Res .. Mfr := RPGMfr ..`) |
| `BldKRes.mu` | `BldRPKRes.mu : ∀ μ1, RPGMfr μ1 → BldKMu .. (D := Bnd) (P0 := Ph)` |

## RESIDUAL TABLE of `BldRPGMuR` (per `μ1` with `RPGMfr`): fields of `BldRPGMu2` and their source
| field | source |
|---|---|
| `C` | DERIVED (`bldRPG_C`, file b) from `CA : Sr2lnkrtTuAsASMRPGCAt` + ties (hΛ, hksT) + `RPGMfr` + `H`; `R` = `⟨hks, kS, kB, Kc0, ksle, SW⟩` |
| `R0 R1 h15..h19` | DERIVED from `BldRPKRes` (file b: `bldRPK_*`) |
| `CA.F` (`NxFr S PB Bnd μ1 FR nTg nF nB dg Dm`) | RESIDUAL atom (frame digits `dg` at `FR + i`, `hFR : FR + nB(nTg+nF) ≤ PB ∨ PB+Bnd ≤ FR`, `hFS`, `dgD`) |
| `CA.hnB : nB = t * G * Kc` | RESIDUAL atom (design identity `Z.nBlk t = t * nb * Kc`) |
| `CA.extF : E ≤ FR ∨ FR + nB(nTg+nF) ≤ B0` | RESIDUAL atom |
| `CA.Kc0 : 0 < Kc`, `CA.ksle : ks g ≤ Kc` | RESIDUAL atoms (`Γ.Kc ≥ 1`, `Γ.ks ≤ Γ.Kc`) |
| `hprov`, `hT` | RESIDUAL (as before: TP11/TP12 frame lemmas / WP6c time) |
Ties (hypotheses of `bldRPG_C`, to be added to `BldBData`/`BldB*` facts; state exactly): `hΛ : Dt.Λ = sr2lnkreΛ L`;
`hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0` (from `sr2lnkrfPB_vals.ks` once `Dt.ks = Γ.ks`);
facts `Dt.Λ.G = L.nb` and `kOff = M+32` hold by `hΛ`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The memory class after the copy stage: outside the PV window and outside the copy cells `[Ph,Ph+np)`, `μ1` agrees with `μ`; the copy cells hold the param block. -/
def sr2lnkrtTuAsASMRPGMfr (μ : ℕ → ℤ) (Scr Dpv PB Ph np : ℕ) (μ1 : ℕ → ℤ) : Prop :=
  (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → ¬(Ph ≤ a ∧ a < Ph + np) → μ1 a = μ a) ∧ (∀ j < np, μ1 (Ph + j) = μ (PB + j))

/-- The loader-memory atoms of the context `C` that are not derived (see TABLE). -/
structure Sr2lnkrtTuAsASMRPGCAt (S PB D B0 E : ℕ) (μ0 : ℕ → ℤ) (h : Sr2lnkrtTuHv) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Prop where
  F : Sr2lnkrtTuNxFr S PB D μ0 h.FR h.nTg h.nF h.nB dg Dm
  hnB : h.nB = h.t * Λ.G * h.Kc
  extF : E ≤ h.FR ∨ h.FR + h.nB * (h.nTg + h.nF) ≤ B0
  Kc0 : 0 < h.Kc
  ksle : ∀ g < Λ.G, ks g ≤ h.Kc

/-- Residual of `BldRPGMu2` (per `μ1`): `hprov`, `hT` and the context atoms `CA` (everything else is derived). -/
structure Sr2lnkrtTuAsASMBldRPGMuR (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  CA : Sr2lnkrtTuAsASMRPGCAt lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) Λ ks dg Dm
  hprov : ∀ (qf0 : ℕ → ℕ) (args : List ℤ), Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
    ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) ≤ Tfr

structure Sr2lnkrtTuAsASMBldRPHRes {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) (pπ : Fin numJ → Fin PA) (pF : Sr2lcFrame q.numR numJ PA) (plst : List (Sr2lcEdge q.numR numJ PA)) (pφ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es)) (pnE : ℕ) (pnI : ℕ) (psp : Sr2lnkrtTuAsHSpec) (pΛ : Sr2lnkrexrL) (pks : ℕ → ℕ) (pdg : ℕ → ℕ) (pDm : ℕ) : Type where
  fr : ∀ μ1, (sr2lnkrtTuAsASMRPGMfr μ Scr Dpv PB P (sr2lnkrmNp L.nb 0)) μ1 → Sr2lnkrtTuAsASMBldHFr2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb μ1 Tfr psp pΛ pks pdg pDm
  b : ∀ μ1 μ2, (sr2lnkrtTuAsASMRPGMfr μ Scr Dpv PB P (sr2lnkrmNp L.nb 0)) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsASMBldHBk2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB pπ pF plst pφ pnE pnI

abbrev Sr2lnkrtTuAsASMBldRPHTy {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type :=
  Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (sr2lnkrtTuAsASMRPGMfr μ Scr Dpv PB P (sr2lnkrmNp L.nb 0)) Tfr Tb S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- `Dq := polyBound (WP4eS+6) WideK ps` (the machine-frame size after the copy). -/
def RPGBnd (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  polyBound (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) I.ps

/-- `Ph := PB + Dq` (the copied param block). -/
def RPGPh (I : Sr2lnkrtTuAsASMCase A) : ℕ := I.PB + I.RPGBnd

/-- The copy-aware memory class. -/
def RPGMfr (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (μ1 : ℕ → ℤ) : Prop :=
  sr2lnkrtTuAsASMRPGMfr (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0) μ1

/-- **`BldRPGMu2`**: `BldGMu2` at `D := Dq`, `P0 := Ph` (all fields, incl. `C`). -/
abbrev BldRPGMu2 (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) : Type :=
  Sr2lnkrtTuAsASMBldGMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

/-- **ONE residual for `BldRPGMu2`** (see TABLE). -/
structure BldRPGRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldRPGMuR (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

/-- **ONE residual for `R0 R1 h15..h19`** (primed `BldKRes`). -/
structure BldRPKRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))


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
# BLDRPF a: primed `PR` producer (`ModSr2LayNestedKindRamTuAsASMBldRPFa`)

Prefix `sr2lnkrtTuAsASMRPF`. Agent BLDRPF, 2026-12-24. New definitions only. Primed analogue of `ASMFd` (`FPRRes`, `F_PR`).
ADAPTER (old -> new): `WP1cPro` -> `ASMCpyPro`; `ASMS2Out` -> `ASMRPFS2Out` (`hMfr` from `RPGMfr`, `hFr/hB` at `Ph`);
`FPRRes` -> `RPFPRRes` (extra `Ph`, `hhdef` at `Ph`); `F_PR` -> `RPF_PR` (extra hypotheses `hA19'` (`hbA` at `Ph`) and `CF : RPFCpy` = the
20 new CpyPro fields not derivable inside the F chain; `hScrE` derived from `H.hScr`, `H.hPP`, `hnp`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Primed B6 output** (`ASMS2Out` with `hMfr` from the copy-aware `RPGMfr`, `Ph` in `hFr/hB`). PRODUCER: the chain of BLDRPG (`BldRPGRes/BldRPHRes/BldRPKRes`). -/
structure Sr2lnkrtTuAsASMRPFS2Out (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ)
    (Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (pFr pB pIB Tfr Tb Tib : ℕ) (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop) (q : Sr2lnkrtTuAsTDQTIn) (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn) (PB D E : ℕ) (done0 doneIB : List Sr2lnkrtTuChATab) (POOL hb CRa : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) : Prop where
  hMfr : ∀ μ1 : ℕ → ℤ, sr2lnkrtTuAsASMRPGMfr μ Scr Dpv P Ph np μ1 → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)

structure Sr2lnkrtTuAsASMRPFCpy (lim : Limits) (P' : Program) (μ loc : ℕ → ℤ)
    (c P Ph N np pSh jX jD jN jB c0' K0 K2 : ℕ) (ps : List ℕ) : Prop where
  hps5 : ps.length = 5
  hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ)
  hNps : N = ps.getD 0 0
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

/-- `hbA` at `Ph`: only the first entry (`P`) changes. -/
theorem sr2lnkrtTuAsASMRPF_hbA {lim : Limits} {P Ph numJ nP Scr t Kc nTg nF nB PA PV : ℕ}
    (h : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word)
    (hPh : (Ph : ℤ) + 16 ≤ lim.word) :
    ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word := by
  intro i hi
  have e : ∀ Q : ℕ, ∃ T : List ℤ, sr2lnkrtTuAsTDPA19 Q numJ nP Scr t Kc nTg nF nB PA PV = (Q : ℤ) :: T ∧
      T = (sr2lnkrtTuAsTDPA19 0 numJ nP Scr t Kc nTg nF nB PA PV).tail := by
    intro Q
    refine ⟨_, ?_, rfl⟩
    simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals]
  obtain ⟨T1, e1, hT1⟩ := e P
  obtain ⟨T2, e2, hT2⟩ := e Ph
  have hTT : T1 = T2 := hT1.trans hT2.symm
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [e2]; simp only [List.getD_cons_zero]
    exact ⟨Int.natCast_nonneg _, hPh⟩
  · have := h i hi
    rw [e1] at this
    rw [e2, ← hTT]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simpa only [List.getD_cons_succ] using this

structure Sr2lnkrtTuAsASMRPFPRRes
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (Ph : ℕ)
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
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hzg : z.nTg = nTg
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
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hhdef : h = { sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }
  hB0 : B0 = TUP + 1 + 16 * nT
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl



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


/-! # BLDI a: the chain `Lc/hOk/done0`, `doneIB`, `hsub`, and the IB record (`G.ib`).

## TABLE (fields of `BldCResid`; producer / status)
| field | producer | status |
|---|---|---|
| `Lc` | `TLFL B0 z (GXHx (LayHv ..) ex) hb Q0d qfc` (19 front stages, NO `sIB`) with the canonical `qfc` (`BldI_qfc`) | defined |
| `μc` | any `μ1` with `Mfr μ1` (`Mfr = WP1cMfrDef (I.mem μ') Scr Dpv`, `μ1 := I.mem μ'`) | consumer chooses |
| `dn` | `[(LayREP B0 z, z.nT, qfc)]` | defined |
| `hdone0 : Dt.done0 = Lc.map ChACTab` | CHOICE `Dt.done0 := BldI_done0 ..` (rfl) | defined |
| `Tib` | CHOICE `Dt.Tib := BldI_Tib nT = XfT (nT+1) 500 + 10*3 + 20` (exact value needed by `hTib`) | defined |

## MISMATCHES (message main)
1. `BldCResid.hOk` is stated at depth `I.dp`; the front chain is at `d + 1` (`ASMC_hOk`: `ChAC_ok lim P (d+1) ..`, `fr` at `d`). `BldCResid.hOk` must read `I.dp + 1` (`hdone` is d-generic).
2. `doneIB` must contain the NL table `(q.nlA, nT, TMNlv h pl)` (hmy; the IB stage reads it, `Y + nT + 1 ≤ E = liveEnd`). It is NOT in `Tf ++ B4Tabs`
   (`ASMS2_mtIn` `hsub`), so BLDH must add its Holds: `μ3 (nlA + j) = TMNlv j` (cells in `[ChAE, liveEnd)`, framed by chain B and `Mfr`, equal to `I.mem μ'` = the Prefill NL call).
3. qf canonical: `Dt` has no `qf`; `qfc := if τ < nT then (ASMCQf0 tau nE τ).toNat else 0` is `TFBV` (`BldI_qfc_tfbv`) and equals `Qf0` on `τ < nT` (what `R0.mbIn` gives).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light

/-- the canonical `qf` (last edge with target `τ`). -/
def sr2lnkrtTuAsASMBldI_qfc (tau : ℕ → ℕ) (nE nT : ℕ) : ℕ → ℕ :=
  fun τ => if τ < nT then (sr2lnkrtTuAsASMCQf0 tau nE τ).toNat else 0

theorem sr2lnkrtTuAsASMBldI_svc {tau : ℕ → ℕ} {τ : ℕ} :
    ∀ n, (∃ i < n, tau i = τ) → ∃ i < n, tau i = τ ∧ sr2lnkrtTuSvC tau (fun i => ((i : ℕ) : ℤ)) (fun _ => 0) n τ = i := by
  intro n
  induction n with
  | zero => intro h; obtain ⟨i, hi, _⟩ := h; omega
  | succ n ih =>
    intro h
    by_cases e : tau n = τ
    · exact ⟨n, Nat.lt_succ_self _, e, by simp [sr2lnkrtTuSvC, e]⟩
    · have h' : ∃ i < n, tau i = τ := by
        obtain ⟨i, hi, hti⟩ := h
        refine ⟨i, ?_, hti⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
        · exact h1
        · subst h1; exact absurd hti e
      obtain ⟨i, hi, hti, hv⟩ := ih h'
      refine ⟨i, by omega, hti, ?_⟩
      simp [sr2lnkrtTuSvC, e, hv]

theorem sr2lnkrtTuAsASMBldI_qfc_tfbv {z : Sr2lnkrtTuSz} {tau : ℕ → ℕ} (hhas : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ) :
    sr2lnkrtTuAsTFBV z tau (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) ∧
      ∀ τ < z.nT, ((sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT τ : ℕ) : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ := by
  have key : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ ∧ sr2lnkrtTuAsASMCQf0 tau z.nE τ = (i : ℤ) := fun τ hτ => by
    obtain ⟨i, hi, h1, h2⟩ := sr2lnkrtTuAsASMBldI_svc z.nE (hhas τ hτ)
    exact ⟨i, hi, h1, h2⟩
  refine ⟨⟨fun τ hτ => ?_, fun τ hτ => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨i, hi, h1, h2⟩ := key τ hτ
    simp only [sr2lnkrtTuAsASMBldI_qfc, if_pos hτ, h2, Int.toNat_natCast]
    exact ⟨hi, h1⟩
  · simp only [sr2lnkrtTuAsASMBldI_qfc]; rw [if_neg (by omega)]
  · obtain ⟨i, hi, h1, h2⟩ := key τ hτ
    simp only [sr2lnkrtTuAsASMBldI_qfc, if_pos hτ, h2, Int.toNat_natCast]

/-- The chosen `done0`: the tables of the 19 front stages. -/
def sr2lnkrtTuAsASMBldI_done0 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) :
    List Sr2lnkrtTuChATab :=
  (sr2lnkrtTuAsTLFL B0 z h hb Q qf).map sr2lnkrtTuChACTab

/-- The chosen `doneIB`: `done0 ++ [REP] ++ the four chain-B tables ++ [NL]`. -/
def sr2lnkrtTuAsASMBldI_doneIB (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (off pj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) (nlA nT : ℕ) (ys : ℕ → ℕ) :
    List Sr2lnkrtTuChATab :=
  sr2lnkrtTuAsASMBldI_done0 B0 z h hb Q qf ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] ++
    sr2lnkrtTuAsASMS2B4Tabs B0 z h off pj rclv vofv inv0 jofv ++ [(nlA, nT, ys)]

/-- The IB time: exactly the `hTib` of `ASMC_ibStage`. -/
def sr2lnkrtTuAsASMBldI_Tib (nT : ℕ) : ℕ := sr2lnkrtTuXfT (nT + 1) 500 + 10 * 3 + 20




/-- **`hOk`** for the canonical `qfc`, from the front record `R0` (any start memory `μ1` with `Mfr μ1`). -/
theorem sr2lnkrtTuAsASMBldI_chain {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {Tfr : ℕ} {Mfr Mb : (ℕ → ℤ) → Prop}
    (R : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Tfr Mfr Mb)
    (hS : lim.space = S) (hWd : lim.word = W) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {μ1 : ℕ → ℤ} (hm : Mfr μ1) :
    Sr2lnkrtTuChAC_ok lim P (d + 1) PB D B0 E μ1
      (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q
        (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT))
      [(sr2lnkrtTuLayREP B0 z, z.nT, sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)] := by
  have fr := sr2lnkrtTuAsASMR0_mkFr (R.rem μ1 hm) hS hWd hex
  have hv := (sr2lnkrtTuAsASMBldI_qfc_tfbv fr.hhas).1
  exact sr2lnkrtTuAsASMC_hOk fr (by have := R.hd4; omega) hv

/-- Disjointness of the IB stage from every table of `done`, from the layout bounds. -/
theorem sr2lnkrtTuAsASMBldI_hdis {PB D B0 E A nT p : ℕ} {done : List Sr2lnkrtTuChATab} {X Y : ℕ} {val : ℕ → ℕ} {T : ℕ}
    (hEPB : E ≤ PB)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + (nT + 1) ≤ t.1)) :
    ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, nT + 1, B0, [A, X, Y], val, T⟩ t := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hdone t ht
  refine ⟨Or.inr ?_, h3, Or.inl (by omega)⟩
  simp [sr2lnkrtTuLayK] at h1 ⊢
  omega

/-- **The residual of the IB record**: the hypotheses of `ASMC_ibStage` that the run must supply (producer / consumer in the docstring table). -/
structure Sr2lnkrtTuAsASMBldIIb (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (z : Sr2lnkrtTuSz)
    (p A X Y nT : ℕ) (xs ys : ℕ → ℕ) (done : List Sr2lnkrtTuChATab) (FiIB : ℕ) : Prop where
  /-- producer: `TLR.ib_Pr` (`pl.ibP = NU1P hT 8 = pIB`, `p_hhb`, `tlie`) -/
  hPr : sr2lnkrtTuAsG2Pr P D 3 p sr2lnkrtTuXpE
  hEPB : E ≤ PB
  hBE : B0 + 3 ≤ E
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : d + 3 < lim.depth
  hAr : B0 ≤ A ∧ A + (z.nT + 1) ≤ E
  hHA : B0 + 2 < A
  hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X)
  hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y)
  hXH : B0 + 3 ≤ X
  hYH : B0 + 3 ≤ Y
  hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + (z.nT + 1) ≤ t.1)
  hxW : ∀ j, (xs j : ℤ) ≤ lim.word
  hyW : ∀ j, (ys j : ℤ) ≤ lim.word
  hb : (sr2lnkrtTuXpV xs ys (z.nT + 1) : ℤ) ≤ lim.word
  hnT : nT = z.nT
  hFi : sr2lnkrtTuXpV xs ys nT = FiIB

/-- **`G.ib`**: the IB run conclusion at `doneIB` (`done` contains the tables `(X, z.nT, xs)`, `(Y, z.nT, ys)`). -/
theorem sr2lnkrtTuAsASMBldI_ib {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {p A X Y nT : ℕ} {xs ys : ℕ → ℕ} {done : List Sr2lnkrtTuChATab} {FiIB Tib : ℕ}
    (G : Sr2lnkrtTuAsASMBldIIb lim P d PB D B0 E z p A X Y nT xs ys done FiIB)
    (hmx : (X, z.nT, xs) ∈ done) (hmy : (Y, z.nT, ys) ∈ done)
    (hTib : sr2lnkrtTuAsASMBldI_Tib z.nT ≤ Tib) :
    ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done ∧
      s.A = A ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [A, X, Y] ∧ s.p = p ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = A + nT ∧ (s.val i : ℤ) = (FiIB : ℤ)) := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := G.hPr
  exact sr2lnkrtTuAsASMC_ibStage G.hEPB G.hBE hp hfp hq hdiv hpow hlog hD G.hsp G.hsw G.hd G.hAr G.hHA G.hXr G.hYr G.hXH G.hYH
    hmx hmy le_rfl le_rfl G.hxW G.hyW G.hb (sr2lnkrtTuAsASMBldI_hdis G.hEPB G.hdone) G.hnT G.hFi hTib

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
# BLDRO a: primed B6 bundle `RPFS2Out` at `D := Dq`, `P := Ph` (generic layer) (`ModSr2LayNestedKindRamTuAsASMBldROa`)

Prefix `sr2lnkrtTuAsASMBldRO`. Agent BLDRO, 2026-12-24. New definitions only. Backups `/tmp/asmBLDRObak/`.

## FINDING (STOP): the field `hIB` (hence `Mu`/`hMu`) of `BldRPFRes.O` is FALSE at the stated type
`BldRPFRes.O : RPFS2Out .. (Mu := I.rpfMu nE Dt μ') .. PB D := I.RPGBnd ..` with `rpfMu := WP8Mu PB Bnd B0 liveEnd (I.mem μ') done0 cell FiIB`, i.e.
`Mu μ4 = (μ4 cell = FiIB ∧ Ext PB Bnd B0 E (I.mem μ') μ4 ∧ Holds μ4 done0)`, `Ext PB Bnd B0 E μ μ4 := ∀ x, (x < PB ∨ PB + Bnd ≤ x) → (x < B0 ∨ E ≤ x) → μ4 x = μ x`.
But `Mt μ3 = (∃ μ1, RPGMfr μ1 ∧ Ext PB Bnd B0 E μ1 μ3) ∧ Holds μ3 doneIB` and `RPGMfr μ1` only gives `μ1 (Ph+j) = μ (PB+j)` (copy cells, `Ph = PB+Bnd`).
The IB stage leaves cells outside its table `[ibA, ibA+nT+1)`, hence `μ4 (Ph+j) = μ3 (Ph+j) = μ (PB+j)`, while `Mu μ4` demands `μ4 (Ph+j) = μ (Ph+j)`
(`x := Ph + j`, `PB + Bnd ≤ x`, `E ≤ PB ≤ x`). Therefore `hIB` is false unless `μ (Ph+j) = μ (PB+j)` for all `j < np`. The consumer `CpyPro.hMu : .. Ext PB D B0 E μ μ4 ..`
(and the TL/BE start hypothesis `Ext PB D B0 E μ0 μ`) has the same defect at `D := Bnd` (the TL stage also needs `μ4 (Ph+j) = μ (PB+j)`, which `Ext .. μ μ4` contradicts).
No `Ext` weakening repairs it: `cpy_ext_mono` goes `Ext PB Dq → Ext PB D` for `Dq ≤ D`, but `D` is ONE binder of `RPFRes2/CpyPro` shared with `TL`/`BE`/`hDpv` (frame must be `Bnd`, since `Ph = PB+Bnd`).
FIX (done here, no other file touched): `BldROOut` = `RPFS2Out` with ONLY `hMu` changed to the class form `Mu μ4 → .. ∧ (∃ μ1, Mfr μ1 ∧ Ext PB D B0 E μ1 μ4) ∧ ..`
(`BldROMu`, same shape as `WP8Mt`). Bridge `bldRO_hMu_bridge` gives back `Ext PB D' B0 E μ μ4` (any `D' ≥ Bnd + np`) AND `μ4 (Ph+j) = μ (PB+j)`. Consumers (`CpyPro.hMu`, `TL`, `BE`) must take the class form (or those two consequences).

## TABLE (field of `BldROOut` / producer)
| field | producer |
|---|---|
| `hMfr` | `hMfrC` (identity for `Mfr := RPGMfr`) |
| `hMb` | `ASMR1_hMb` (generic in `Mfr`, `P := Ph`) |
| `hspO` | `ASMS2_hspO` from `ChAE ≤ lim.space` |
| `hIB` | `bldRO_hIB` (copy of `WP8_hIB`, base memory `μ1` of `Mt` instead of `μ`; IB record `ib` per `μ1`; `hd0` from `hsub`) |
| `hMt` | `bldRO_hMt`: cells `< PB` (`EO+numR`, `LO+numRJ` `< TUP ≤ B0 ≤ PB`) agree with `μ` through `Mfr` (`hFo0`) |
| `hMu` | `fun _ h => h` (`BldROMu` is the right side) |
| `mtIn` | `fun _ h => h.2` |
| `hFr` | `ASMS7_hFr R0` (`hS hW hex`) |
| `hB` | `ASMC_hB (ASMR1_R1 R1)` + `BldC_Mt_mono` (`ChAE ≤ E`) |
Depth adapter: `bldRO_hdn_of_chain` (`ChAC_ok .. (d+1)`, the depth of `BldI_chain`/`ASMC_hOk`, gives `hdn`; `hdone_of_chain` is `d`-generic, so `BldCResid.hOk` read at `dp` must read `dp + 1`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Mu` in class form: the output of the IB stage extends SOME `Mfr`-memory `μ1` (not the pre-copy memory `μ`). -/
def sr2lnkrtTuAsASMBldROMu (Mfr : (ℕ → ℤ) → Prop) (PB D B0 E : ℕ) (done0 : List Sr2lnkrtTuChATab) (cell FiIB : ℕ)
    (μ4 : ℕ → ℤ) : Prop :=
  μ4 cell = FiIB ∧ (∃ μ1, Mfr μ1 ∧ Sr2lnkrtTuExt PB D B0 E μ1 μ4) ∧ Sr2lnkrtTuChACHolds μ4 done0

/-- **Corrected primed B6 output**: `RPFS2Out` with `hMu` in class form. -/
structure Sr2lnkrtTuAsASMBldROOut (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ)
    (Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (pFr pB pIB Tfr Tb Tib : ℕ) (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop) (q : Sr2lnkrtTuAsTDQTIn) (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn) (PB D E : ℕ) (done0 doneIB : List Sr2lnkrtTuChATab) (POOL hb CRa : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) : Prop where
  hMfr : ∀ μ1 : ℕ → ℤ, sr2lnkrtTuAsASMRPGMfr μ Scr Dpv P Ph np μ1 → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ (∃ μ1, Mfr μ1 ∧ Sr2lnkrtTuExt PB D B0 E μ1 μ4) ∧ Sr2lnkrtTuChACHolds μ4 done0
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)


/-- **`hIB`** (copy of `WP8_hIB` at base memory `μ1` of `Mt`; the stage record `ib` is per `μ1`). -/
theorem sr2lnkrtTuAsASMBldRO_hIB {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {Mfr : (ℕ → ℤ) → Prop}
    {doneIB done0 : List Sr2lnkrtTuChATab} {cell FiIB Tib A n H p : ℕ} {hv : List ℕ}
    (ib : ∀ μ1, Mfr μ1 → ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P d PB D B0 E μ1 s doneIB ∧
      s.A = A ∧ s.n = n ∧ s.H = H ∧ s.hv = hv ∧ s.p = p ∧ s.T ≤ Tib ∧ (∃ i < s.n, s.A + i = cell ∧ (s.val i : ℤ) = FiIB))
    (hsub : ∀ t ∈ done0, t ∈ doneIB) :
    ∀ μ3, sr2lnkrtTuAsWP8Mt Mfr PB D B0 E doneIB μ3 → ∀ args : List ℤ,
      Sr2lnkrtTuAsWP8IBArgs A n H PB hv args →
      Meets lim P p (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ sr2lnkrtTuAsASMBldROMu Mfr PB D B0 E done0 cell FiIB μ4) := by
  intro μ3 hm args hargs
  obtain ⟨⟨μ1, hm1, hext⟩, hh⟩ := hm
  obtain ⟨s, hS, hsA, hsn, hsH, hsv, hsp, hsT, hcell⟩ := ib μ1 hm1
  have hargs' : args = sr2lake3sStArgs s.A s.n s.H PB s.hv := by
    unfold Sr2lnkrtTuAsWP8IBArgs at hargs
    rw [hsA, hsn, hsH, hsv]; exact hargs
  subst hargs'
  have H1 := hS.1 μ3 hext hh
  rw [hsp] at H1
  refine Meets.mono H1 hsT (fun r μ4 hk => ⟨hk.1, ?_, ?_, ?_⟩)
  · obtain ⟨i, hi, hA, hv⟩ := hcell
    have := hk.2.1 i hi
    rw [hA] at this; rw [this, hv]
  · refine ⟨μ1, hm1, fun x hx hx' => ?_⟩
    have hA := hS.2.2.1
    have hH := hS.2.2.2.1
    have e := hk.2.2.2 x hx (by omega) (by omega)
    rw [e]; exact hext x hx hx'
  · intro t ht i hi
    have hdj := hS.2.2.2.2 t (hsub t ht)
    obtain ⟨d1, d2, d3⟩ := hdj
    have e := hk.2.2.2 (t.1 + i) (by unfold sr2lnkrtTuXzO; omega) (by omega) (by omega)
    rw [e]; exact hh t (hsub t ht) i hi

/-- **`hMt`**: cells `< PB` of the actual memory survive in every `Mt` memory (through `Mfr`). -/
theorem sr2lnkrtTuAsASMBldRO_hMt {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {doneIB : List Sr2lnkrtTuChATab} {μ : ℕ → ℤ}
    (hFo0 : ∀ μ1, Mfr μ1 → ∀ x, x < PB → μ1 x = μ x)
    {a1 a2 : ℕ} {v1 v2 : ℤ} (e1 : μ a1 = v1) (e2 : μ a2 = v2) (x1 : a1 < PB) (y1 : a1 < B0 ∨ E ≤ a1)
    (x2 : a2 < PB) (y2 : a2 < B0 ∨ E ≤ a2) :
    ∀ μ3, sr2lnkrtTuAsWP8Mt Mfr PB D B0 E doneIB μ3 → μ3 a1 = v1 ∧ μ3 a2 = v2 := by
  intro μ3 hm
  obtain ⟨⟨μ1, h1, h2⟩, -⟩ := hm
  exact ⟨by rw [h2 a1 (Or.inl x1) y1, hFo0 μ1 h1 a1 x1, e1], by rw [h2 a2 (Or.inl x2) y2, hFo0 μ1 h1 a2 x2, e2]⟩


/-- **Depth adapter for `hdn`**: `BldI_chain`/`ASMC_hOk` deliver `ChAC_ok .. (d + 1)`; `hdone_of_chain` is generic in the depth,
so the chain at `dp + 1` (what is produced) is exactly what `hdn` needs. (`BldCResid.hOk` stated at `dp` is read at `dp + 1`.) -/
theorem sr2lnkrtTuAsASMBldRO_hdn_of_chain {lim : Limits} {P : Program} {d PB D B0 : ℕ} {μ0 : ℕ → ℤ} (z : Sr2lnkrtTuSz)
    (Lc : List Sr2lnkrtTuChAStg) (dn : List Sr2lnkrtTuChATab) {done0 : List Sr2lnkrtTuChATab}
    (hOk : Sr2lnkrtTuChAC_ok lim P (d + 1) PB D B0 (sr2lnkrtTuChAE B0 z) μ0 Lc dn)
    (hdone0 : done0 = Lc.map sr2lnkrtTuChACTab) :
    ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z := by
  rw [hdone0]
  exact sr2lnkrtTuAsWP4e_hdone_of_chain z Lc dn hOk

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRPF b: primed `F_res2` (`ModSr2LayNestedKindRamTuAsASMBldRPFb`)

Prefix `sr2lnkrtTuAsASMRPF`. Agent BLDRPF, 2026-12-24. Primed analogue of `ASMFf` (`F_PRRes`, `FRes2`, `F_res2`): produces
`Sr2lnkrtTuAsASMCpyEZRes lim P' d μ0 args R T0 i`.
* `RPF_PRRes`: copy of `F_PRRes` with `hhd`/`hhdef` at `Ph`.
* `RPFRes2`: `FRes2` minus `l hEge s7 inst' Zfront` (unused / replaced by `O : RPFS2Out`, the B6 bundle of BLDRPG), plus `CF : RPFCpy`, `Ph pSh jX jD jN jB c0' K0 ps`;
  `TM` carries `+ CpyT K0 np` and `JsFr/JsB` at `Ph`; `TL`, `BE` are fields (NOT produced from `TLBRes`: `TLBRes.geo.hhP : h.P = PB`
  contradicts `hhdef` at `Ph`; primed `ASMTLB_TL/_BE` are needed).
* `RPF_res2`: the producer. The data-choice equations `hMfrd hMbd hMtd hMud hFi hpFr` of the old chain are gone (`O` is a hypothesis about the free `Mfr Mb Mt Mu`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASMRPF_PRRes {lim : Limits} {P' : Program} {d : ℕ} {μ1 loc : ℕ → ℤ}
    {Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph : ℕ} {ePV : Sr2lnkrexE}
    {EDG nE CLS nT TUP N B0 : ℕ} {z : Sr2lnkrtTuSz} {pFr pB pIB Tfr Tb Tib : ℕ}
    {Mfr Mb Mt Mu : (ℕ → ℤ) → Prop} {q : Sr2lnkrtTuAsTDQTIn} {FiIB : ℕ} {u : Sr2lnkrtTuAsTDQUIn}
    {PB D E : ℕ} {done0 : List Sr2lnkrtTuChATab} {numR' numJ' nPv' : ℕ}
    {jFR jPOOL jPB K FR POOL : ℕ} {h : Sr2lnkrtTuHv} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    {K2 K3 hb : ℕ} {Q0 : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ}
    (lab : Sr2ltmLab numR' numJ' nPv') (cn : ℕ → ℕ) (nB' : ℕ) (numRq TS EO EI ED LO LV PH psEIc lvN nGc nIc : ℕ)
    (hzd : z = sr2lnkrtTuAsTP17z lab cn nE nB nF numJ nP PA nTg)
    (hqd : q = sr2lnkrtTuAsTP17q B0 z numRq numJ nF Kc PA nTg TS EO EI ED LO LV PH psEIc lvN nGc Wc nIc)
    (hud : u = sr2lnkrtTuAsTP17u q FiIB)
    (hhd : h = sr2lnkrtTuAsASMGLh B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO Wc q u pl)
    (hB0d : B0 = TUP + 1 + 16 * nT)
    (hlab : lab.nT = nT)
    (hD : 3 + sr2lnkrexDep ePV ≤ Dpv)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ1 a) →
      Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv)
    (hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl) :
    Sr2lnkrtTuAsASMRPFPRRes lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph ePV
      EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0 qf := by
  subst hhd hud hqd hzd hB0d
  exact
    { hz1 := hlab, hz2 := rfl, hz3 := rfl, hz7 := rfl, hz8 := rfl, hz9 := rfl, hzg := rfl
      hqJ := rfl, hqK := rfl, hqG := rfl, hqP := rfl, hqI := rfl, hqT := rfl, hqE := rfl
      hqOJ := rfl, hqJO := rfl, hqV := rfl, hqR := rfl, hqEnd := rfl, hu := rfl, hhdef := rfl, hB0 := rfl
      hD := hD, hG := hG, hTie := hTie }


structure Sr2lnkrtTuAsASMRPFRes2 (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) (Y : ℕ)
    (Wc : ℕ)
    (loc : ℕ → ℤ)
    (μ1 : ℕ → ℤ)
    (c : ℕ)
    (M : ℕ)
    (P : ℕ)
    (numJ : ℕ)
    (nP : ℕ)
    (pO : ℕ)
    (Scr : ℕ)
    (t : ℕ)
    (Kc : ℕ)
    (nTg : ℕ)
    (nF : ℕ)
    (nB : ℕ)
    (PA : ℕ)
    (PV : ℕ)
    (pdiv : ℕ)
    (ppv : ℕ)
    (iDiv : ℕ)
    (iPow : ℕ)
    (iLog : ℕ)
    (Dpv : ℕ)
    (Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG : ℕ)
    (nE : ℕ)
    (CLS : ℕ)
    (nT : ℕ)
    (TUP : ℕ)
    (N : ℕ)
    (B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr : ℕ)
    (pB : ℕ)
    (pIB : ℕ)
    (Tfr : ℕ)
    (Tb : ℕ)
    (Tib : ℕ)
    (Mfr : (ℕ → ℤ) → Prop)
    (Mb : (ℕ → ℤ) → Prop)
    (Mt : (ℕ → ℤ) → Prop)
    (Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB : ℕ)
    (D : ℕ)
    (E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' : ℕ)
    (numJ' : ℕ)
    (nPv' : ℕ)
    (jFR : ℕ)
    (jPOOL : ℕ)
    (jPB : ℕ)
    (K : ℕ)
    (FR : ℕ)
    (POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 : ℕ)
    (K3 : ℕ)
    (hb : ℕ)
    (Q0d : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    (Zb : ℕ)
    (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ)
    (dg : ℕ → ℕ)
    (Dm : ℕ)
    (pS : ℕ)
    (pG : ℕ)
    (fin : Stmt)
    (Tld : ℕ)
    (Tfin : ℕ)
    (cP : ℕ)
    (cF : ℕ)
    (Zc : ℕ)
    (Y1 : ℕ)
    (Q0 : ℕ)
    (nU : ℕ)
    (mE : ℕ)
    (nSE : ℕ)
    (nE2 : ℕ)
    (mL : ℕ)
    (nSL : ℕ)
    (nI : ℕ)
    (nT2 : ℕ)
    (cR : ℕ → ℕ)
    (cJ : ℕ → ℕ)
    (iE : ℕ)
    (ne : ℕ)
    (np : ℕ)
    (cE : ℕ)
    (dE : ℕ)
    (sb : ℕ)
    (RECE : ℕ)
    (numI : ℕ)
    (w : ℕ)
    (doneIB : List Sr2lnkrtTuChATab)
    (Lp1 : List Sr2lnkrtTuChAStg)
    (Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ))
    (Ph pSh jX jD jN jB c0' K0 : ℕ) (ps : List ℕ)
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (es : List ℕ)
    (lab : Sr2ltmLab numR' numJ' nPv') (cn : ℕ → ℕ) (numRq TS EO EI ED LO LV PH psEIc lvN nGc nIc : ℕ)
    : Type where
  hnE0 : 0 < nE
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ1 a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hlab : lab.nT = nT
  pt : Sr2lnkrtTuAsWP1dPTies pl hb
  hIDt : pl.ID = sr2lnkrtTuChAID B0 z
  hCRt : pl.CRa = sr2lnkrtTuChACR B0 z
  hCJt : pl.CJa = sr2lnkrtTuChACJ B0 z
  hDpv : np + Dpv ≤ D
  p : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) B0 TUP P Scr PV z q u
  p2 : Sr2lnkrtTuAsASMFResP2 PB Y z
  O : Sr2lnkrtTuAsASMRPFS2Out lim P' d μ1 Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 doneIB POOL hb pl.CRa Q0d qf
  CF : Sr2lnkrtTuAsASMRPFCpy lim P' μ1 loc c P Ph N np pSh jX jD jN jB c0' K0 K2 ps
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin (fun σ => R (σ.loc 0) σ.mem)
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

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDRI d: `RPF_PR` with `O : BldROOut` and result `CpyProI` (`ModSr2LayNestedKindRamTuAsASMBldRId`)
STATEMENT table: `sr2lnkrtTuAsASMRPF_PR` -> `..RPF_PRI`: `O : RPFS2Out` -> `BldROOut` (class-form `hMu`), result `CpyPro` -> `CpyProI`; proof text unchanged
(`hMu := O.hMu`, `hMfr := fun μ1 h1 h2 => O.hMfr μ1 ⟨h1, h2⟩`).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASMRPF_PRI {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ} {lim : Limits} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0} {π : Fin numJ → Fin nP}
    {φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad}
    {nX : ℕ} {P' : Program} {d : ℕ} {loc μ1 : ℕ → ℤ}
    {Wc c M P pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ} {ePV : Sr2lnkrexE}
    {Ph pSh jX jD jN jB c0' K0 : ℕ} {ps : List ℕ}
    {EDG nE CLS nT TUP B0 : ℕ} {z : Sr2lnkrtTuSz} {pFr pB pIB Tfr Tb Tib : ℕ}
    {Mfr Mb Mt Mu : (ℕ → ℤ) → Prop} {q : Sr2lnkrtTuAsTDQTIn} {FiIB : ℕ} {u : Sr2lnkrtTuAsTDQUIn}
    {PB D E : ℕ} {done0 doneIB : List Sr2lnkrtTuChATab} {numR' numJ' nPv' : ℕ}
    {jFR jPOOL jPB K FR POOL PH bT bE : ℕ} {h : Sr2lnkrtTuHv} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    {K2 K3 hb : ℕ} {Q0 : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ} {np : ℕ}
    -- loader and numerals
    (H : Sr2lnkrtTuAsWP2Hdr hk hL nc om η N es lim inst μ0 csr π φ nX c M P Scr t Kc nTg nF nB PA PV EDG nE CLS nT TUP FR POOL PH
      PB jFR jPOOL jPB bT bE q loc μ1)
    (Nm : Sr2lnkrtTuAsASMLNum es.length) (hc : c = sr2lnkrtTuAsWP1c es.length)
    (hjF' : jFR = sr2lnkrtTuAsWP1jFR) (hjO' : jPOOL = sr2lnkrtTuAsWP1jPOOL) (hjBe : jPB = sr2lnkrtTuAsWP1jPB es.length)
    (hK' : K = sr2lnkrtTuAsWP1K es.length) (hK2' : K2 = sr2lnkrtTuAsWP1K2 es.length) (hK3' : K3 = sr2lnkrtTuAsWP1K3 es.length)
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body) (hlog : P'[iLog]? = some srLog2Body)
    -- word/space
    (hnp : np = sr2lnkrmNp L.nb nX) (hDpv : Dpv = sr2lnkrtTuAsWP3Dpv)
    (PO : Sr2lnkrtTuAsASMPOut lim PB np d t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) pO B0 Wc TUP z q u)
    (hA19 : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word)
    (EM : ((pl.ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0) ∧
      pl.CRa = pl.ID + (nT + 1) ∧ pl.CJa = pl.ID + (3 * nT + 1) ∧
      ((pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word) ∧
      (∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word) ∧
      (∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧
        (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word))
    (O : Sr2lnkrtTuAsASMBldROOut lim P' d μ1 Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 z pFr pB pIB Tfr Tb Tib
      Mfr Mb Mt Mu q FiIB u PB D E done0 doneIB POOL hb pl.CRa Q0 qf)
    (CF : Sr2lnkrtTuAsASMRPFCpy lim P' μ1 loc c P Ph N np pSh jX jD jN jB c0' K0 K2 ps)
    (R : Sr2lnkrtTuAsASMRPFPRRes lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph ePV
      EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0 qf) :
    Sr2lnkrtTuAsASMCpyProI lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps ePV
      EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0 qf := by
  obtain ⟨eID, eCR, eCJ, ebID, ebL, ebL0⟩ := EM
  have hM := H.hM; have hPP := H.hPP; have hSc := H.hScr
  have hnpge := sr2lnkrtTuAsASMP_np_ge L.nb nX
  have hdd : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv := hDpv ▸ PO.hDdiv
  have hDp23 : Dpv = 23 := hDpv
  have hs : P + (M + 14) < lim.space := by have := PO.g0.hsc; omega
  have hsw := PO.g0.hsw
  refine
    { hpd := hpd, hpp := hpp, hdiv := hdiv, hpow := hpow, hlog := hlog
      h2 := H.h2, h3 := H.h3, h9 := H.h9, h11 := H.h11, h14 := H.h14, hpa := H.hpa
      hs := hs
      hw0 := by have := Int.ofNat_le.mpr (le_of_lt hs); omega
      hwt := PO.sc.hwt, hwK := PO.sc.hwK, hwT := PO.sc.hwT, hwF := PO.sc.hwF, hwB := PO.sc.hwB, hwA := PO.sc.hwA
      hnF := H.hnF1, hnP := H.hnP1, hPA := H.hPA1
      hnJ := PO.sc.hnJ, hnPw := PO.sc.hnPw, hpO := PO.hpO
      hScr := by rw [hSc, ← hnp]; exact PO.g0.hScr
      hW1 := PO.sc.hW1, hW2 := PO.sc.hW2, hw1 := PO.sc.hw1, hw2 := PO.sc.hw2, hw3 := PO.sc.hw3
      hw4 := PO.g0.hw2
      hsp := by have := PO.g0.hspP; omega
      hsw := hsw, hd := PO.g0.hd, hG := R.hG, hD := R.hD, hDdiv := hdd
      hspP := by have := PO.g0.hspP; omega
      hin := H.hin
      hz1 := R.hz1, hz2 := R.hz2, hz3 := R.hz3, hz7 := R.hz7, hz8 := R.hz8, hz9 := R.hz9, hB0 := R.hB0
      hwL := PO.ad.hwL, h16 := PO.g0.h16, hlE := H.hlE, hlU := H.hlU, hlN := H.hlN, h1 := H.h1
      hEs := by have := H.hEDGlt; omega
      hCs := by have := H.hCLSlt; omega
      hw1' := PO.ad.hw1', hwE := PO.ad.hwE, hE := H.hE, hC := H.hC, hT := H.hT
      hwnE := PO.ad.hwnE, hwC := PO.ad.hwC, hwT' := by have := PO.ad.hwT'; rwa [R.hz1] at this
      hEDs := by have := H.hEDGlt; omega
      hCLSs := by have := H.hCLSlt; omega
      c0 := hc ▸ Nm.c0, hc4 := hc ▸ Nm.hc4
      hMfr := fun μ1 h1 h2 => O.hMfr μ1 ⟨h1, h2⟩, hMb := O.hMb, hspO := PO.ad.hspO, hIB := O.hIB
      hqJ := R.hqJ, hqK := R.hqK, hqG := R.hqG, hqP := R.hqP, hqI := R.hqI, hqT := R.hqT, hqE := R.hqE
      hqOJ := R.hqOJ, hqJO := R.hqJO, hqV := R.hqV, hqR := R.hqR, hqEnd := R.hqEnd
      hin0 := H.hin0, hzI := H.hzI
      hwT0 := PO.ad.hwT0, hwT1 := PO.ad.hwT1, hwT2 := PO.ad.hwT2, hwD := PO.ad.hwD, hnGq0 := PO.ad.hnGq0
      hW3 := PO.ad.hW3, hnI := PO.ad.hnI, hs1 := PO.ad.hs1, hs2 := PO.ad.hs2
      hMt := O.hMt, hu := R.hu
      hwu := PO.ad.hwu, hnGu := PO.ad.hnGu, hsu := PO.ad.hsu, hwau := PO.ad.hwau, hibu := PO.ad.hibu
      hMu := O.hMu, hhdef := R.hhdef, hzg := R.hzg
      hFRv := H.hFRv, hPOv := H.hPOv, hPBv := H.hPBv
      hjF := hc ▸ hjF' ▸ Nm.hjF, hjO := hc ▸ hjO' ▸ Nm.hjO, hjB := hc ▸ hjBe ▸ Nm.hjB
      hK := hc ▸ hK' ▸ Nm.hK, hFK := hjF' ▸ hK' ▸ Nm.hFK, hOK := hjO' ▸ hK' ▸ Nm.hOK, hBK := hjBe ▸ hK' ▸ Nm.hBK
      hTie := R.hTie
      hK2 := hc ▸ hK2' ▸ Nm.hK2, hK3 := hc ▸ hK3' ▸ Nm.hK3
      hjK2 := hjF' ▸ hjO' ▸ hjBe ▸ hK2' ▸ Nm.hjK2, hjK3 := hjF' ▸ hjO' ▸ hjBe ▸ hK3' ▸ Nm.hjK3
      hzS := H.hzS
      hbL0 := ebL0
      hbCh := PO.ad.hbCh, hbIW := PO.ad.hbIW, hbJ := PO.ad.hbJ
      hFr := O.hFr, hB := O.hB
      hbA := hA19, hbX := by have := PO.ad.hbX; rwa [R.hz1] at this, hwWc := PO.ad.hwWc, hbNW := PO.ad.hbNW
      hID := eID, hCR := eCR, hCJ := eCJ, hbID := ebID, hbL := ebL
      hbEx := PO.lists.hbEx, hbT := PO.lists.hbT, hbU := PO.lists.hbU
      p1 := PO.ad.p1, p2 := PO.ad.p2, p3 := PO.ad.p3, p4 := PO.ad.p4, p5 := PO.ad.p5, p6 := PO.ad.p6
      hps5 := CF.hps5, hpl := CF.hpl, hNps := CF.hNps, hScrE := by rw [hSc, hPP, hnp], hPh := CF.hPh
      hjX := CF.hjX, hjD := CF.hjD, hjN := CF.hjN, hjB' := CF.hjB', hXD := CF.hXD, hXN := CF.hXN, hXB := CF.hXB
      hDN := CF.hDN, hDB := CF.hDB, hNB := CF.hNB, hsh := CF.hsh, hc1 := CF.hc1, hwBnd := CF.hwBnd, hnpQ := CF.hnpQ
      htop := CF.htop, hv := CF.hv }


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
# BLDRI c: `CpyEZRes` / `CpyEZ_rest_ends` with `PR : CpyProI` and `∀ μ1, Mfr μ1 →` `TL`/`BE` (`ModSr2LayNestedKindRamTuAsASMBldRIc`)
STATEMENT table (old -> new): `CpyEZRes.PR : CpyPro ..` -> `CpyProI ..`; `CpyEZRes.TL : TP15Tail .. μ1 ..` -> `∀ μ1', Mfr μ1' → TP15Tail .. μ1' ..`;
`CpyEZRes.BE` likewise; `CpyEZ_rest_ends`: `SY.TL.num`, `SY.BE.hfin` -> `(SY.TL μ1' hm1).num`, `(SY.BE μ1' hm1).hfin` with `⟨μ1', hm1, hExt'⟩ := hExt`.
Names `..CpyEZResI`, `..CpyEZRestI` (body identical to `CpyEZRest`), `..CpyEZ_rest_endsI`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Sr2lnkrtTuAsWP1cRes` without `hcode`, with `hnE0`. -/
structure Sr2lnkrtTuAsASMCpyEZResI (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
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
  PR : Sr2lnkrtTuAsASMCpyProI lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  TL : ∀ μ1' : ℕ → ℤ, Mfr μ1' → Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1' done0 Λ ks dg Dm pl pS pG
  BE : ∀ μ1' : ℕ → ℤ, Mfr μ1' → Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1' c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin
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
def sr2lnkrtTuAsASMCpyEZRestI {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ} (SY : Sr2lnkrtTuAsASMCpyEZResI lim P' d μ0 args R T0 i) : Stmt :=
  sr2lnkrtTuAsASMCpyRest SY.Wc SY.c SY.M SY.pdiv SY.ppv SY.pO SY.pSh SY.jX SY.jD SY.jN SY.jB SY.c0' SY.K0 SY.np SY.pFr SY.pB SY.pIB SY.K SY.K2 SY.K3 SY.jPB SY.jPOOL
    (sr2lnkrtTuAsTP15JsFr SY.c SY.jFR SY.jPOOL SY.jPB SY.K2 SY.B0 SY.Ph SY.t SY.Kc SY.FR SY.nF SY.nB SY.PV SY.PA SY.numJ SY.nP SY.EDG SY.POOL SY.N SY.nE SY.CLS SY.nTg SY.pO SY.z SY.q)
    (sr2lnkrtTuAsTP15JsB SY.c SY.jFR SY.jPOOL SY.jPB SY.K3 SY.B0 SY.Ph SY.t SY.Kc SY.FR SY.nF SY.nB SY.PV SY.PA SY.numJ SY.nP SY.EDG SY.POOL SY.N SY.nE SY.CLS SY.nTg SY.pO SY.z SY.q) SY.q SY.u
    (sr2lnkrtTuAsTP15TailS SY.pS SY.pG SY.Lp1 SY.Lp2 SY.J1 (sr2lnkrtTuAsTD12JS SY.K)
      (sr2lnkrtTuAsTD11J SY.c SY.jFR SY.jPOOL SY.jPB SY.K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG SY.c SY.jFR SY.jPOOL SY.jPB SY.K) SY.fin)

set_option maxHeartbeats 16000000 in
/-- **The nonempty-branch composition** (copy of `sr2lnkrtTuAsWP1c_meets_all` up to the `Rest` run, `hcode` dropped):
the `Rest` run from the loader post state `⟨SY.loc, SY.μ1⟩` in time `T2` with `Tld + T2 ≤ T0`. -/
theorem sr2lnkrtTuAsASMCpyEZ_rest_endsI {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ} (SY : Sr2lnkrtTuAsASMCpyEZResI lim P' d μ0 args R T0 i) :
    ∃ T2, SY.Tld + T2 ≤ T0 ∧
      Ends lim P' d (sr2lnkrtTuAsASMCpyEZRestI SY) ⟨SY.loc, SY.μ1⟩ T2 (fun σ => R (σ.loc 0) σ.mem) := by
  have htaileq := sr2lnkrtTuAsTP15_tail_eq SY.c SY.jFR SY.jPOOL SY.jPB SY.K SY.pS SY.pG SY.h SY.z SY.B0 SY.pl SY.fin
    SY.Lp1 SY.Lp2 SY.J1 SY.hp1 SY.hp2 SY.hJ1
  have hr := sr2lnkrtTuAsASMCpy_pro_endsI (tailS := sr2lnkrtTuAsTP4TailS SY.c SY.jFR SY.jPOOL SY.jPB SY.K SY.pS SY.pG SY.h SY.z SY.B0 SY.pl SY.fin)
    (Tt := sr2lnkrtTuAsTMT SY.PB SY.h SY.z SY.B0 SY.pl SY.Tfin) (Q := fun σ => R (σ.loc 0) σ.mem) SY.PR
    (fun loc' μ4 hOut _ hPre hkp hExt hCh => by
      obtain ⟨hl1, hS, hS0, hl2, hG, hG0⟩ := hOut
      obtain ⟨μ1', hm1, hExt'⟩ := hExt
      exact sr2lnkrtTuAsGYTail_ok (SY.TL μ1' hm1).num loc' _ _ _ _ hl1 hS hS0 hl2 hG hG0
        (fun loc'' hc μ' hx hh hfa => (SY.BE μ1' hm1).hfin loc' ⟨hl1, hS, hS0, hl2, hG, hG0⟩ hPre
          (sr2lnkrtTuAsWP7b_loc_of SY.hLoc0 hkp) loc'' hc μ' hx hh hfa) μ4 hExt' hCh)
  rw [htaileq] at hr
  have hbe := sr2lnkrtTuAsTP4_be_le SY.BC
  have hY : (SY.Zc * SY.Y1 + 1) * SY.Q0 ≤ (SY.Zc + 1) * (SY.Y1 * SY.Q0) := by
    have h1 : SY.Q0 ≤ SY.Y1 * SY.Q0 := Nat.le_mul_of_pos_left _ SY.hY1
    calc (SY.Zc * SY.Y1 + 1) * SY.Q0 = SY.Zc * (SY.Y1 * SY.Q0) + SY.Q0 := by ring
      _ ≤ SY.Zc * (SY.Y1 * SY.Q0) + SY.Y1 * SY.Q0 := by omega
      _ = _ := by ring
  have hT := sr2lnkrtTuAsTP4_total SY.TM (hbe.trans (Nat.mul_le_mul_left _ hY))
  refine ⟨_, ?_, hr⟩
  have habs := SY.habs
  generalize (SY.cP + SY.cF + 102648) * ((SY.Zc + 1) * (SY.Y1 * SY.Q0)) = W at hT habs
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
# BLDRI e: `RPFRes2I` / `RPF_res2I` (`ModSr2LayNestedKindRamTuAsASMBldRIe`)
STATEMENT table: `RPFRes2` -> `RPFRes2I`: `O : RPFS2Out` -> `BldROOut`; `TL`/`BE` -> `∀ μ1', Mfr μ1' → ..` (types `RTTLTy/RTBETy` at `Mfr := RPGMfr μ'`);
`RPF_res2` -> `RPF_res2I` : result `CpyEZResI` (PR := `RPF_PRI`).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMRPFRes2I (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) (Y : ℕ)
    (Wc : ℕ)
    (loc : ℕ → ℤ)
    (μ1 : ℕ → ℤ)
    (c : ℕ)
    (M : ℕ)
    (P : ℕ)
    (numJ : ℕ)
    (nP : ℕ)
    (pO : ℕ)
    (Scr : ℕ)
    (t : ℕ)
    (Kc : ℕ)
    (nTg : ℕ)
    (nF : ℕ)
    (nB : ℕ)
    (PA : ℕ)
    (PV : ℕ)
    (pdiv : ℕ)
    (ppv : ℕ)
    (iDiv : ℕ)
    (iPow : ℕ)
    (iLog : ℕ)
    (Dpv : ℕ)
    (Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG : ℕ)
    (nE : ℕ)
    (CLS : ℕ)
    (nT : ℕ)
    (TUP : ℕ)
    (N : ℕ)
    (B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr : ℕ)
    (pB : ℕ)
    (pIB : ℕ)
    (Tfr : ℕ)
    (Tb : ℕ)
    (Tib : ℕ)
    (Mfr : (ℕ → ℤ) → Prop)
    (Mb : (ℕ → ℤ) → Prop)
    (Mt : (ℕ → ℤ) → Prop)
    (Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB : ℕ)
    (D : ℕ)
    (E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' : ℕ)
    (numJ' : ℕ)
    (nPv' : ℕ)
    (jFR : ℕ)
    (jPOOL : ℕ)
    (jPB : ℕ)
    (K : ℕ)
    (FR : ℕ)
    (POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 : ℕ)
    (K3 : ℕ)
    (hb : ℕ)
    (Q0d : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    (Zb : ℕ)
    (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ)
    (dg : ℕ → ℕ)
    (Dm : ℕ)
    (pS : ℕ)
    (pG : ℕ)
    (fin : Stmt)
    (Tld : ℕ)
    (Tfin : ℕ)
    (cP : ℕ)
    (cF : ℕ)
    (Zc : ℕ)
    (Y1 : ℕ)
    (Q0 : ℕ)
    (nU : ℕ)
    (mE : ℕ)
    (nSE : ℕ)
    (nE2 : ℕ)
    (mL : ℕ)
    (nSL : ℕ)
    (nI : ℕ)
    (nT2 : ℕ)
    (cR : ℕ → ℕ)
    (cJ : ℕ → ℕ)
    (iE : ℕ)
    (ne : ℕ)
    (np : ℕ)
    (cE : ℕ)
    (dE : ℕ)
    (sb : ℕ)
    (RECE : ℕ)
    (numI : ℕ)
    (w : ℕ)
    (doneIB : List Sr2lnkrtTuChATab)
    (Lp1 : List Sr2lnkrtTuChAStg)
    (Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ))
    (Ph pSh jX jD jN jB c0' K0 : ℕ) (ps : List ℕ)
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (es : List ℕ)
    (lab : Sr2ltmLab numR' numJ' nPv') (cn : ℕ → ℕ) (numRq TS EO EI ED LO LV PH psEIc lvN nGc nIc : ℕ)
    : Type where
  hnE0 : 0 < nE
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ1 a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hlab : lab.nT = nT
  pt : Sr2lnkrtTuAsWP1dPTies pl hb
  hIDt : pl.ID = sr2lnkrtTuChAID B0 z
  hCRt : pl.CRa = sr2lnkrtTuChACR B0 z
  hCJt : pl.CJa = sr2lnkrtTuChACJ B0 z
  hDpv : np + Dpv ≤ D
  p : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) B0 TUP P Scr PV z q u
  p2 : Sr2lnkrtTuAsASMFResP2 PB Y z
  O : Sr2lnkrtTuAsASMBldROOut lim P' d μ1 Scr Dpv P Ph np FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 doneIB POOL hb pl.CRa Q0d qf
  CF : Sr2lnkrtTuAsASMRPFCpy lim P' μ1 loc c P Ph N np pSh jX jD jN jB c0' K0 K2 ps
  TL : ∀ μ1' : ℕ → ℤ, Mfr μ1' → Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1' done0 Λ ks dg Dm pl pS pG
  BE : ∀ μ1' : ℕ → ℤ, Mfr μ1' → Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1' c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin (fun σ => R (σ.loc 0) σ.mem)
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + sr2lnkrtTuAsASMCpyT K0 np + 3180)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0

noncomputable def sr2lnkrtTuAsASMRPF_res2I {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {es : List ℕ} {numR : ℕ}
    {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ}
    {Y : ℕ} {np0 : ℕ}
    {Wc : ℕ}
    {loc : ℕ → ℤ}
    {μ1 : ℕ → ℤ}
    {c : ℕ}
    {M : ℕ}
    {P : ℕ}
    {numJ : ℕ}
    {nP : ℕ}
    {pO : ℕ}
    {Scr : ℕ}
    {t : ℕ}
    {Kc : ℕ}
    {nTg : ℕ}
    {nF : ℕ}
    {nB : ℕ}
    {PA : ℕ}
    {PV : ℕ}
    {pdiv : ℕ}
    {ppv : ℕ}
    {iDiv : ℕ}
    {iPow : ℕ}
    {iLog : ℕ}
    {Dpv : ℕ}
    {Tpv : ℕ}
    {ePV : Sr2lnkrexE}
    {EDG : ℕ}
    {nE : ℕ}
    {CLS : ℕ}
    {nT : ℕ}
    {TUP : ℕ}
    {N : ℕ}
    {B0 : ℕ}
    {z : Sr2lnkrtTuSz}
    {pFr : ℕ}
    {pB : ℕ}
    {pIB : ℕ}
    {Tfr : ℕ}
    {Tb : ℕ}
    {Tib : ℕ}
    {Mfr : (ℕ → ℤ) → Prop}
    {Mb : (ℕ → ℤ) → Prop}
    {Mt : (ℕ → ℤ) → Prop}
    {Mu : (ℕ → ℤ) → Prop}
    {q : Sr2lnkrtTuAsTDQTIn}
    {FiIB : ℕ}
    {u : Sr2lnkrtTuAsTDQUIn}
    {PB : ℕ}
    {D : ℕ}
    {E : ℕ}
    {done0 : List Sr2lnkrtTuChATab}
    {numR' : ℕ}
    {numJ' : ℕ}
    {nPv' : ℕ}
    {jFR : ℕ}
    {jPOOL : ℕ}
    {jPB : ℕ}
    {K : ℕ}
    {FR : ℕ}
    {POOL : ℕ}
    {h : Sr2lnkrtTuHv}
    {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    {K2 : ℕ}
    {K3 : ℕ}
    {hb : ℕ}
    {Q0d : Sr2lnkrtTuAsTLFDat}
    {qf : ℕ → ℕ}
    {Zb : ℕ}
    {Λ : Sr2lnkrexrL}
    {ks : ℕ → ℕ}
    {dg : ℕ → ℕ}
    {Dm : ℕ}
    {pS : ℕ}
    {pG : ℕ}
    {fin : Stmt}
    {Tld : ℕ}
    {Tfin : ℕ}
    {cP : ℕ}
    {cF : ℕ}
    {Zc : ℕ}
    {Y1 : ℕ}
    {Q0 : ℕ}
    {nU : ℕ}
    {mE : ℕ}
    {nSE : ℕ}
    {nE2 : ℕ}
    {mL : ℕ}
    {nSL : ℕ}
    {nI : ℕ}
    {nT2 : ℕ}
    {cR : ℕ → ℕ}
    {cJ : ℕ → ℕ}
    {iE : ℕ}
    {ne : ℕ}
    {np : ℕ}
    {cE : ℕ}
    {dE : ℕ}
    {sb : ℕ}
    {RECE : ℕ}
    {numI : ℕ}
    {w : ℕ}
    {doneIB : List Sr2lnkrtTuChATab}
    {Lp1 : List Sr2lnkrtTuChAStg}
    {Lp2 : List Sr2lnkrtTuChAStg}
    {J1 : List (List ℕ)}
    {inst : SrListInst numR numI numJ w} {csr : SrListCsr inst μ0} {π : Fin numJ → Fin nP}
    {φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad}
    {nX PH bT bE : ℕ}
    {lab : Sr2ltmLab numR' numJ' nPv'} {cn : ℕ → ℕ} {numRq TS EO EI ED LO LV PHq psEIc lvN nGc nIc : ℕ}
    {Ph pSh jX jD jN jB c0' K0 : ℕ} {ps : List ℕ}
    {needE : List ℕ → Need} {s k sY kY : ℕ}
    (Rr : Sr2lnkrtTuAsASMRPFRes2I lim P' d μ0 args R T0 i Y Wc loc μ1 c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf Zb Λ ks dg Dm pS pG fin Tld Tfin cP cF Zc Y1 Q0 nU mE nSE nE2 mL nSL nI nT2 cR cJ iE ne np cE dE sb RECE numI w doneIB Lp1 Lp2 J1 Ph pSh jX jD jN jB c0' K0 ps S L hk hL nc om η es lab cn numRq TS EO EI ED LO LV PHq psEIc lvN nGc nIc)
    (hld : Ends lim P' d (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb) ⟨Light.frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩))
    (H : Sr2lnkrtTuAsWP2Hdr hk hL nc om η N es lim inst μ0 csr π φ nX c M P Scr t Kc nTg nF nB PA PV EDG nE CLS nT TUP FR POOL PH
      PB jFR jPOOL jPB bT bE q loc μ1)
    (hc : c = sr2lnkrtTuAsWP1c es.length)
    (hjF' : jFR = sr2lnkrtTuAsWP1jFR) (hjO' : jPOOL = sr2lnkrtTuAsWP1jPOOL) (hjB' : jPB = sr2lnkrtTuAsWP1jPB es.length)
    (hK' : K = sr2lnkrtTuAsWP1K es.length) (hK2' : K2 = sr2lnkrtTuAsWP1K2 es.length) (hK3' : K3 = sr2lnkrtTuAsWP1K3 es.length)
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body) (hlog : P'[iLog]? = some srLog2Body)
    (hnp : np = sr2lnkrmNp L.nb nX) (hDpv' : Dpv = sr2lnkrtTuAsWP3Dpv) (hpO0 : pO = np0 - 1)
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) d) (hYp : Y ≤ polyBound sY kY ps)
    (hs3 : sY * 3 + 10 ≤ s) (hk3 : kY * 3 ≤ k) (hnp0 : np0 ≤ s)
    (hzd : z = sr2lnkrtTuAsTP17z lab cn nE nB nF numJ nP PA nTg)
    (hqd : q = sr2lnkrtTuAsTP17q B0 z numRq numJ nF Kc PA nTg TS EO EI ED LO LV PHq psEIc lvN nGc Wc nIc)
    (hud : u = sr2lnkrtTuAsTP17u q FiIB)
    (hhd : h = sr2lnkrtTuAsASMGLh B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO Wc q u pl)
    (hB0d : B0 = TUP + 1 + 16 * nT)
    (hLp1 : Lp1 = sr2lnkrtTuAsWP1Lp1 hb) (hLp2 : Lp2 = sr2lnkrtTuAsWP1Lp2 hb)
    (hJ1d : J1 = sr2lnkrtTuAsWP1J1 c jFR jPOOL jPB K h pl) :
    Sr2lnkrtTuAsASMCpyEZResI lim P' d μ0 args R T0 i := by
  have hPRR : Sr2lnkrtTuAsASMRPFPRRes lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph ePV
      EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf :=
    sr2lnkrtTuAsASMRPF_PRRes lab cn nB numRq TS EO EI ED LO LV PHq psEIc lvN nGc nIc hzd hqd hud hhd hB0d Rr.hlab Rr.hD Rr.hG Rr.hTie
  have hF := sr2lnkrtTuAsASMF_P (Wc := Wc) hok hYp hs3 hk3 hnp0 Rr.p
    (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl) (by subst hhd hud hqd hzd hB0d; rfl)
  rw [← hpO0] at hF
  have PO := hF.1
  have hA19 := hF.2
  have hB0le : B0 ≤ PB := le_trans (sr2lnkrtTuAsASMP_lay_le B0 z).1 Rr.p.hLay
  have hEM := sr2lnkrtTuAsASMF_EM hok hYp hs3 hk3 Rr.p.Sc.hY Rr.p2 Rr.p.hLay hB0le (show z.nT = nT by rw [hzd]; exact Rr.hlab).symm Rr.hIDt Rr.hCRt Rr.hCJt
  have hnpge := sr2lnkrtTuAsASMP_np_ge L.nb nX
  have hPh16 : (Ph : ℤ) + 16 ≤ lim.word := by
    have h1 := Rr.CF.htop
    have h2 := Rr.CF.hPh
    have h3 := PO.g0.hsw
    have h4 : Ph + 16 ≤ lim.space := by
      have h16 : 16 ≤ np := by
        have := hnpge; rw [← hnp] at this
        unfold sr2lnkrmM at this; omega
      omega
    have h5 : ((Ph + 16 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4) h3
    push_cast at h5; exact h5
  have hA19' := sr2lnkrtTuAsASMRPF_hbA hA19 hPh16
  have hPR := sr2lnkrtTuAsASMRPF_PRI hk hL H (sr2lnkrtTuAsASML_num es.length) hc hjF' hjO' hjB' hK' hK2' hK3' hpd hpp hdiv hpow hlog hnp hDpv'
    PO hA19' hEM Rr.O Rr.CF hPRR
  exact ⟨Wc, loc, μ1, c, M, P, Ph, pSh, jX, jD, jN, jB, c0', K0, ps, numJ, nP, pO, Scr, t, Kc, nTg, nF, nB, PA, PV, pdiv, ppv, iDiv, iPow, iLog, Dpv, Tpv, ePV, EDG, nE, CLS, nT, TUP, N, B0, z, pFr, pB, pIB, Tfr, Tb, Tib, Mfr, Mb, Mt, Mu, q, FiIB, u, PB, D, E, done0, numR', numJ', nPv', jFR, jPOOL, jPB, K, FR, POOL, h, pl, K2, K3, hb, Q0d, qf, Zb, Λ, ks, dg, Dm, pS, pG, fin, Tld, Tfin, cP, cF, Zc, Y1, Q0, nU, mE, nSE, nE2, mL, nSL, nI, nT2, cR, cJ, iE, ne, np, cE, dE, sb, RECE, numI, w, doneIB, Lp1, Lp2, J1, hld, Rr.hnE0, sr2lnkrtTuAsASMGL_hp1 h z B0 pl Rr.pt |>.trans (by rw [hLp1]), sr2lnkrtTuAsASMGL_hp2 B0 pl Rr.pt |>.trans (by rw [hLp2]), (by rw [hJ1d]; exact sr2lnkrtTuAsASMGL_hJ1 c jFR jPOOL jPB K h pl), hPR, Rr.TL, Rr.BE, Rr.O.mtIn, Rr.hDpv, PO.g0.hd4, Rr.hLoc0, Rr.BC, Rr.hY1, Rr.TM, Rr.habs⟩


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
# BLDRI f: `rest_coreI`, `rest_eqI`, `positive_of_cpyI` over `CpyEZResI` (`ModSr2LayNestedKindRamTuAsASMBldRIf`)
Copies of `BldRPc.rest_core/rest_eq/positive_of_cpy` (statements identical up to `CpyEZRes -> CpyEZResI`, `CpyEZRest -> CpyEZRestI`, `CpyEZ_rest_ends -> ..I`).
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows
open Light

/-- `CpyEZRes` pins vs. `RPRestC` (the proof of `Cpyf.Cpy_rest_core` with the free constant `c0`). -/
theorem sr2lnkrtTuAsASMRP_rest_coreI {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ} (SY : Sr2lnkrtTuAsASMCpyEZResI lim P' d μ0 args R T0 i)
    (W0 G0 m nb hT tsz pO0 pSh0 c00 K0' np0 : ℕ)
    (hW : SY.Wc = W0) (hq1 : SY.q.nGc = G0) (hq2 : SY.q.Wc = W0)
    (hc : SY.c = sr2lnkrtTuAsWP1c m) (hK : SY.K = sr2lnkrtTuAsWP1K m) (hK2 : SY.K2 = sr2lnkrtTuAsWP1K2 m)
    (hK3 : SY.K3 = sr2lnkrtTuAsWP1K3 m) (hjF : SY.jFR = sr2lnkrtTuAsWP1jFR) (hjO : SY.jPOOL = sr2lnkrtTuAsWP1jPOOL)
    (hjB : SY.jPB = sr2lnkrtTuAsWP1jPB m) (hM : SY.M = sr2lnkrmM nb) (hhb : SY.hb = hT)
    (hpFr : SY.pFr = sr2lnkrtTuAsWP1pFr SY.hb) (hpB : SY.pB = Sr2lnkrtTuAsPrefill.entry SY.hb tsz)
    (hpO : SY.pO = pO0) (hpIB : SY.pIB = sr2lnkrtTuAsWP1pIB SY.hb)
    (hpS : SY.pS = sr2lnkrtTuAsWP1pS SY.hb) (hpG : SY.pG = sr2lnkrtTuAsWP1pG SY.hb)
    (hpdiv : SY.pdiv = sr2lnkrtTuAsWP1pdiv SY.hb tsz) (hppv : SY.ppv = sr2lnkrtTuAsWP1ppv SY.hb tsz)
    (hL1 : SY.Lp1 = sr2lnkrtTuAsWP1Lp1 SY.hb) (hL2 : SY.Lp2 = sr2lnkrtTuAsWP1Lp2 SY.hb)
    (hfin : SY.fin = sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl SY.c (SY.K + 528) 4) (SY.hb + 78 + tsz) (sr2lnkrtTuAsWP7Js (SY.K + 528)))
    (hpSh : SY.pSh = pSh0) (hjX : SY.jX = sr2lnkrtTuAsASMCpyJX m) (hjD : SY.jD = sr2lnkrtTuAsASMCpyJD m)
    (hjN : SY.jN = sr2lnkrtTuAsASMCpyJN m) (hjB' : SY.jB = sr2lnkrtTuAsASMCpyJB m)
    (hc0 : SY.c0' = c00) (hK0 : SY.K0 = K0') (hnp : SY.np = np0) :
    sr2lnkrtTuAsASMCpyEZRestI SY =
      sr2lnkrtTuAsASMRPRestC W0 G0 m nb hT tsz pO0 pSh0 c00 K0' np0 (Sr2lnkrtTuAsPrefill.entry hT tsz) := by
  have hu1 : SY.u.nGc = G0 := by rw [SY.PR.hu]; exact hq1
  have hJ1 : SY.J1 = sr2lnkrtTuAsTD11J SY.c SY.jFR SY.jPOOL SY.jPB SY.K sr2lnkrtTuAsASMGKdL1 0 := by
    rw [SY.hJ1]; exact sr2lnkrtTuAsASMG_J1_eq _ _ _ _ _ _ _ SY.PR.hTie.itmHv
  unfold sr2lnkrtTuAsASMCpyEZRestI sr2lnkrtTuAsASMRPRestC
  rw [sr2lnkrtTuAsASMG_JsFr_eq, sr2lnkrtTuAsASMG_JsB_eq]
  rw [sr2lnkrtTuAsASMRP_Rest_eq]
  unfold sr2lnkrtTuAsASMCpyRest
  simp only [hq1, hq2, hu1, sr2lnkrtTuAsASMGq, sr2lnkrtTuAsASMGu, hJ1, hfin, hW, hpFr, hpB, hpO, hpIB, hpS, hpG, hpdiv, hppv,
    hL1, hL2, hc, hK, hK2, hK3, hjF, hjO, hjB, hM, hhb, hpSh, hjX, hjD, hjN, hjB', hc0, hK0, hnp,
    sr2lnkrtTuAsASMRP_JX, sr2lnkrtTuAsASMRP_JD, sr2lnkrtTuAsASMRP_JN, sr2lnkrtTuAsASMRP_JB]

namespace Sr2lnkrtTuAsASMCase
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η} {I : Sr2lnkrtTuAsASMCase A}

/-- **`rest_eq'`**: the pins that make a `CpyEZRes` rest equal the uniform `A.rest`. -/
theorem rest_eqI {R : ℤ → (ℕ → ℤ) → Prop} {T0 : ℕ}
    (SY : Sr2lnkrtTuAsASMCpyEZResI I.lim I.P I.dp I.μ I.args R T0 I.i)
    (hW : SY.Wc = sr2lnkreDn18WnC L nc) (hq1 : SY.q.nGc = L.nb) (hq2 : SY.q.Wc = sr2lnkreDn18WnC L nc)
    (hc : SY.c = sr2lnkrtTuAsWP1c m) (hK : SY.K = sr2lnkrtTuAsWP1K m) (hK2 : SY.K2 = sr2lnkrtTuAsWP1K2 m)
    (hK3 : SY.K3 = sr2lnkrtTuAsWP1K3 m) (hjF : SY.jFR = sr2lnkrtTuAsWP1jFR) (hjO : SY.jPOOL = sr2lnkrtTuAsWP1jPOOL)
    (hjB : SY.jPB = sr2lnkrtTuAsWP1jPB m) (hM : SY.M = sr2lnkrmM L.nb)
    (hhb : SY.hb = I.hb + 1 + (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)).length)
    (hpFr : SY.pFr = sr2lnkrtTuAsWP1pFr SY.hb)
    (hpB : SY.pB = Sr2lnkrtTuAsPrefill.entry SY.hb (sr2lnkrtTuAsHTailSz (A.sp I.nl).tail))
    (hpO : SY.pO = L.np - 1) (hpIB : SY.pIB = sr2lnkrtTuAsWP1pIB SY.hb)
    (hpS : SY.pS = sr2lnkrtTuAsWP1pS SY.hb) (hpG : SY.pG = sr2lnkrtTuAsWP1pG SY.hb)
    (hpdiv : SY.pdiv = sr2lnkrtTuAsWP1pdiv SY.hb (sr2lnkrtTuAsHTailSz (A.sp I.nl).tail))
    (hppv : SY.ppv = sr2lnkrtTuAsWP1ppv SY.hb (sr2lnkrtTuAsHTailSz (A.sp I.nl).tail))
    (hL1 : SY.Lp1 = sr2lnkrtTuAsWP1Lp1 SY.hb) (hL2 : SY.Lp2 = sr2lnkrtTuAsWP1Lp2 SY.hb)
    (hfin : SY.fin = sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl SY.c (SY.K + 528) 4)
      (SY.hb + 78 + sr2lnkrtTuAsHTailSz (A.sp I.nl).tail) (sr2lnkrtTuAsWP7Js (SY.K + 528)))
    (hpSh : SY.pSh = sr2lnkrtTuAsASMRPPSh I.hT I.tsz)
    (hjX : SY.jX = sr2lnkrtTuAsASMCpyJX m) (hjD : SY.jD = sr2lnkrtTuAsASMCpyJD m)
    (hjN : SY.jN = sr2lnkrtTuAsASMCpyJN m) (hjB' : SY.jB = sr2lnkrtTuAsASMCpyJB m)
    (hc0 : SY.c0' = 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (hK0 : SY.K0 = sr2lnkrtTuAsASMWideK L nc om η)
    (hnp : SY.np = sr2lnkrmNp L.nb 0) :
    sr2lnkrtTuAsASMCpyEZRestI SY = A.rest I.nl I.hb :=
  sr2lnkrtTuAsASMRP_rest_coreI SY (sr2lnkreDn18WnC L nc) L.nb m L.nb _ _ (L.np - 1) _ _ _ _ hW hq1 hq2 hc hK hK2 hK3 hjF hjO hjB hM
    hhb hpFr hpB hpO hpIB hpS hpG hpdiv hppv hL1 hL2 hfin hpSh hjX hjD hjN hjB' hc0 hK0 hnp

/-- `Positive` from a `CpyEZRes` at one loaded run. -/
theorem positive_of_cpyI {r : ℤ} {μ' : ℕ → ℤ}
    (sy : Sr2lnkrtTuAsASMCpyEZResI I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i)
    (h1 : sy.Tld = I.Tld + 5) (h2 : sy.loc = I.loc r) (h3 : sy.μ1 = I.mem μ')
    (h4 : sr2lnkrtTuAsASMCpyEZRestI sy = A.rest I.nl I.hb) :
    ∃ T2, (I.Tld + 5) + T2 ≤ A.T 0 I.N I.es ∧
      Ends I.lim I.P I.dp (A.rest I.nl I.hb) ⟨I.loc r, I.mem μ'⟩ T2 (fun σ => I.post (σ.loc 0) σ.mem) := by
  obtain ⟨T2, ht, he⟩ := sr2lnkrtTuAsASMCpyEZ_rest_endsI sy
  rw [h4, h2, h3] at he
  exact ⟨T2, by omega, he⟩

end Sr2lnkrtTuAsASMCase

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDF a: assembly of `sr2_concrete_build`

`Sr2lnkrtTuAsASMBldFRes` = the remaining run residuals (one structure, per loaded run), i.e. `BldBRes` WITHOUT
`hcfgHb`, `hAr` (both derived here from `TLR`, see `BldFRes.toB`) and with the tie `tlie`
(`TLR.hbP + 1 + TLR.HE.length = I.hT`, `rfl` once `TLR.hbP := I.hb`, `TLR.HE := QE.H ..`).
`sr2_concrete_build : Sr2lnkrtTuAsASMBldFResAll → Sr2lnkrtTuAsASMBuild` from `build_of_run`, `bldB_start`, `bldB_tailFacts`.

BLDRP (2026-12-24): the program now has the copy stage, so the old `EZRes`-producer `bldB_positive` is gone (BldBd). NEW HYPOTHESIS STRUCTURE
`BldFRes'` = `BldFRes` (unchanged, all old residuals) + the `Sr2lnkrtTuAsASMCpyEZRes` record `sy` of the run with its three ties and the
rest identity `CpyEZRest sy = A.rest` (to be produced by the primed `ASMF_res3` once the F/G/H/K chains are re-pointed to `CpyPro/CpyRes`;
the pins are `Case.rest_eq` of `BldRPc`). `FResAll` is stated with `BldFRes'`; the proof of `sr2_concrete_build` is `positive_of_cpy`.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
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

/-- The remaining residual of one loaded run: `BldBRes` minus `hcfgHb`, `hAr` (derived in `BldFRes.toB`), plus the tie `tlie`. -/
structure BldFRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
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
  /-- the tail-header index of `TLR` is the run's `hT` (`rfl` for `hbP := I.hb`, `HE := QE.H ..`) -/
  tlie : TLR.hbP + 1 + TLR.HE.length = I.hT


/-- BLDRP: `BldFRes` plus the `CpyEZRes` record of the run (producer: primed `F_res3`). -/
structure BldFRes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type
    extends BldFRes B H U Tl Dt hnc hη where
  sy : Sr2lnkrtTuAsASMCpyEZRes I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i
  hTld : sy.Tld = I.Tld + 5
  hloc : sy.loc = I.loc r
  hμ1 : sy.μ1 = I.mem μ'
  hrest : sr2lnkrtTuAsASMCpyEZRest sy = A.rest I.nl I.hb

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase
variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The uniform tail record of the design (all by `BldA`). -/
noncomputable def tlC (Ne : ℕ) : Sr2lnkrtTuAsASMBldBTail (design L nc om) (Neu L nc om Ne) where
  par := parC L nc om 0 (L.np - 1)
  hsh := fun nl => sp_tail_sh L nc om nl
  Ds := staticExprs L nc om
  hDs := fun _ he => Neu_dep L nc om Ne he
  hDall := fun _ hs _ he => Neu_dep L nc om Ne (mem_static_tail L nc om hs he)
  h2 := by have := Neu_dep L nc om Ne (mem_static_pv L nc om); omega

theorem desC (Ne : ℕ) : Sr2lnkrtTuAsASMBldBDes L nc (design L nc om) (Neu L nc om Ne) where
  hnl := fun nl => rfl
  hthr := max_le (Neu_addr L nc om Ne) (Neu_pow L nc om Ne)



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
# BLDRPF c: Case-level producer of the `CpyEZRes` (`ModSr2LayNestedKindRamTuAsASMBldRPFc`)

Agent BLDRPF, 2026-12-24. Primed analogue of `BldBd` (`bldB_rr`, `bldB_sy`) and of `BldFa`'s `FResAll`.
* `I.bldRPh`/`I.bldRPpl`: `bldBh`/`bldBpl` with `P := I.RPGPh` (`Ph = PB + Bnd`).
* `I.rpfMfr/rpfMb/rpfMt/rpfMu`: the chosen `Mfr Mb Mt Mu` (copy-aware: `RPGMfr`, `D := I.RPGBnd`, `h` at `Ph`).
* `Ok.cpy_dpv`: `np + 23 ≤ Bnd`.
* `BldRPFRes`: the ONE residual (replaces `BldFRes'`): see field docs. `bldRPF_sy`: `sy : CpyEZRes` with its ties and `CpyEZRest sy = A.rest`.
* `FResAll'` / `sr2_concrete_build'`.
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

/-- The header record at `Ph`. -/
def bldRPh (I : Sr2lnkrtTuAsASMCase A) (nE CLS ID : ℕ) : Sr2lnkrtTuHv :=
  { sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
      (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR with
    ex := sr2lnkrtTuAsWP1cEx (sr2lnkreDn18WnC L nc) ID (I.shape nE) I.N nE I.EDG CLS
      (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1) (I.fullQ nE) (I.fullU nE) }

def bldRPpl (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Sr2lnkrtTuTLPl I.numR I.numJ I.fam.nPv :=
  sr2lnkrtTuAsNU5Pl I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
    Dt.cfg (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP
    U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq)
    U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB (sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0)

def rpfMfr (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) : (ℕ → ℤ) → Prop := fun μ1 => I.RPGMfr μ' μ1

def rpfMb (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (μ' : ℕ → ℤ) :
    (ℕ → ℤ) → Prop :=
  sr2lnkrtTuAsASMR1Mb (I.rpfMfr μ') I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) (I.shape nE)
    (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
      (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) U.tau Dt.Q0d

def rpfMt (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) (μ' : ℕ → ℤ) : (ℕ → ℤ) → Prop :=
  sr2lnkrtTuAsWP8Mt (I.rpfMfr μ') I.PB I.RPGBnd I.B0 I.liveEnd Dt.doneIB

def rpfMu (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) (μ' : ℕ → ℤ) : (ℕ → ℤ) → Prop :=
  sr2lnkrtTuAsWP8Mu I.PB I.RPGBnd I.B0 I.liveEnd (I.mem μ') Dt.done0 ((I.fullU nE).ibA + (I.fullU nE).nT) (I.fullU nE).FiIB

/-- The record `RPFRes2` at the single choice of data. -/
abbrev BldRPF2 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMRPFRes2 I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i I.Ywide (sr2lnkreDn18WnC L nc) (I.loc r) (I.mem μ') (sr2lnkrtTuAsWP1c m) (sr2lnkrmM L.nb) I.PB I.numJ I.nP (L.np - 1) I.scr I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) (sr2lnkrtTuAsWP1pdiv I.hT I.tsz) (sr2lnkrtTuAsWP1ppv I.hT I.tsz) (I.nl + 1) (I.nl + 2) I.nl sr2lnkrtTuAsWP3Dpv I.pvTime (sr2lnkrtTuAsWP3E L nc) I.EDG nE CLS nT I.TUP I.N I.B0 (I.shape nE) (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (I.rpfMfr μ') (I.rpfMb nE U Dt μ') (I.rpfMt nE Dt μ') (I.rpfMu nE Dt μ') (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.RPGBnd I.liveEnd Dt.done0 I.numR I.numJ I.fam.nPv sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) I.FR I.POOL (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt) (sr2lnkrtTuAsWP1K2 m) (sr2lnkrtTuAsWP1K3 m) I.hT Dt.Q0d U.qf I.Ztail Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528))) (I.Tld + 5) Dt.Tfin Dt.cP Dt.cF Dt.Zc Dt.Y1 Dt.Q0 Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 Dt.cR Dt.cJ I.hb m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) I.EDG I.numI I.w Dt.doneIB (sr2lnkrtTuAsWP1Lp1 I.hT) (sr2lnkrtTuAsWP1Lp2 I.hT) (sr2lnkrtTuAsWP1J1 (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt)) I.RPGPh (sr2lnkrtTuAsASMRPPSh I.hT I.tsz) (sr2lnkrtTuAsASMCpyJX m) (sr2lnkrtTuAsASMCpyJD m) (sr2lnkrtTuAsASMCpyJN m) (sr2lnkrtTuAsASMCpyJB m) (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps S L hk hL nc om η I.es I.label I.cn I.numR I.csr.T_TAB I.csr.E_OFF I.csr.E_I I.csr.E_D I.csr.L_OFF I.csr.L_VAL I.PH (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) L.nb I.numI

/-! ### loader locals -/

theorem Loaded.cpy_loc (H : I.Ok) (har : Sr2Arity S m) :
    (∀ i, 1 ≤ i → i < 5 → I.loc r i = (I.ps.getD i 0 : ℤ)) ∧
    (∀ x, sr2lnkrtTuAsWP1c m + 3000 ≤ x → I.loc r x = 0) := by
  have he : I.es.length = m := by simpa using har _ H.pre.dom
  have hlen : I.args.length = 18 + m := by
    simp [Sr2lnkrtTuAsASMCase.args, sr2lcArgs, sr2stCsrArgs, he]; omega
  constructor
  · intro i h1 h2
    unfold Sr2lnkrtTuAsASMCase.loc sr2lnkrtTuAsTP16Fin
    have hsb : ¬ (sr2lnkrtTuAsWP1sb m ≤ i ∧ i < sr2lnkrtTuAsWP1sb m + sr2lnkrmNp L.nb 0) := by
      unfold sr2lnkrtTuAsWP1sb sr2lnkrtTuAsWP1c; omega
    rw [if_neg hsb, Function.update_of_ne (by omega)]
    rw [sr2lnkrtTuAsTP16Tgt_lt (by unfold sr2lnkrtTuAsWP1c; omega)]
    interval_cases i <;> rfl
  · intro x hx
    unfold Sr2lnkrtTuAsASMCase.loc sr2lnkrtTuAsTP16Fin
    unfold sr2lnkrtTuAsWP1c at hx
    by_cases hsb : sr2lnkrtTuAsWP1sb m ≤ x ∧ x < sr2lnkrtTuAsWP1sb m + sr2lnkrmNp L.nb 0
    · rw [if_pos hsb]
    · rw [if_neg hsb, Function.update_of_ne (by omega)]
      unfold sr2lnkrtTuAsTP16Tgt sr2lnkrtTuAsWP1c
      repeat rw [if_neg (by omega)]
      show I.args.getD x 0 = 0
      exact List.getD_eq_default _ _ (by omega)

/-- `np + Dpv ≤ Bnd`. -/
theorem Ok.cpy_dpv (H : I.Ok) (ht : Sr2lnkrtTuAsASMCase.addressThreshold L nc ≤ I.N) :
    sr2lnkrmNp L.nb 0 + sr2lnkrtTuAsWP3Dpv ≤ I.RPGBnd := by
  have h5 : I.ps.length = 5 := rfl
  have hnN : sr2lnkrmNp L.nb 0 ≤ I.N := by
    have := ht; simp only [Sr2lnkrtTuAsASMCase.addressThreshold, max_le_iff] at this; exact this.2.2
  unfold RPGBnd
  rw [sr2lnkrtTuAsASMCpy_polyBound h5]
  have hpos := sr2lnkrtTuAsASMCpyPi5_pos I.ps
  have h0 : I.ps.getD 0 0 + 1 ≤ sr2lnkrtTuAsASMCpyPi5 I.ps := by
    unfold sr2lnkrtTuAsASMCpyPi5
    exact Nat.le_of_dvd (by unfold sr2lnkrtTuAsASMCpyPi5 at hpos; omega)
      ⟨(I.ps.getD 1 0 + 1) * (I.ps.getD 2 0 + 1) * (I.ps.getD 3 0 + 1) * (I.ps.getD 4 0 + 1), by ring⟩
  have h1 : sr2lnkrtTuAsASMCpyPi5 I.ps ≤ sr2lnkrtTuAsASMCpyPi5 I.ps ^ (sr2lnkrtTuAsASMWideK L nc om η) := by
    calc sr2lnkrtTuAsASMCpyPi5 I.ps = sr2lnkrtTuAsASMCpyPi5 I.ps ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hpos (wideK_pos L nc om η)
  have h2 : 2 ^ 6 ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN0 : I.ps.getD 0 0 = I.N := rfl
  have hD : sr2lnkrtTuAsWP3Dpv = 23 := rfl
  calc sr2lnkrmNp L.nb 0 + sr2lnkrtTuAsWP3Dpv ≤ 2 ^ 6 * sr2lnkrtTuAsASMCpyPi5 I.ps := by omega
    _ ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6) * sr2lnkrtTuAsASMCpyPi5 I.ps ^ (sr2lnkrtTuAsASMWideK L nc om η) :=
      Nat.mul_le_mul h2 h1

/-- **THE ONE RESIDUAL** of the primed run (replaces `BldFRes'`). Old residuals kept verbatim: `hdn BC hY1 habs`.
RESTATED (primed types): `TM` (`+ CpyT`, `JsFr/JsB` at `Ph`), `TL`/`BE` (replace `TLR ein hTfin`: `TLBRes.geo.hhP : h.P = PB` contradicts `h.P = Ph`),
`O` (replaces `s7`: the B6 bundle of the BLDRPG chain at `D := Bnd`, `P := Ph`). NEW atoms: `hcfgHb` (was derived from `TLR.p_hhb`), `hpar`. -/
structure BldRPFRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hcfgHb : Dt.cfg.hb = I.hT
  /-- ATOM: the entries of the param list are words (`0 ≤ x ≤ word`) -/
  hpar : sr2lnkrtTuAsASMCpyParBound (sr2lnkraPar L nc η 0 [] I.N I.es) I.lim.word
  O : Sr2lnkrtTuAsASMRPFS2Out I.lim I.P I.dp (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0) I.FR I.numJ I.nP (L.np - 1)
    I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) I.EDG nE CLS nT I.N I.B0 (I.shape nE)
    (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (I.rpfMfr μ') (I.rpfMb nE U Dt μ') (I.rpfMt nE Dt μ')
    (I.rpfMu nE Dt μ') (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.RPGBnd I.liveEnd Dt.done0 Dt.doneIB I.POOL I.hT (bldRPpl B H U Dt).CRa Dt.Q0d U.qf
  TL : Sr2lnkrtTuAsTP15Tail I.lim I.P I.dp (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.PB I.RPGBnd I.B0 I.liveEnd I.Ztail
    (I.mem μ') Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (bldRPpl B H U Dt) (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT)
  BE : Sr2lnkrtTuAsWP7bBackEnd I.lim I.P I.dp (I.mem μ') (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m)
    (sr2lnkrtTuAsWP1K m) I.PB I.RPGBnd I.B0 I.liveEnd 4 I.EDG I.TUP I.numI I.w (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE)
    (bldRPpl B H U Dt) Dt.done0
    (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)))
    Dt.Tfin (fun σ => I.post (σ.loc 0) σ.mem)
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


/-! # BLDRPG b: proofs at the primed types (copy stage)

Prefix `bldRPG_`. DERIVED (this file):
| item | statement / source |
|---|---|
| `bldRPG_ywide`, `_Bnd_ge`, `_staticDepth` | `Ywide <= Bnd` (as `wideD`, with `pb_mono`), `2^(WP4eS+6) <= Bnd`, `3 + dep e <= N -> 3 + dep e <= Bnd` |
| `bldRPG_top` | `Ph + np <= lim.space` (`Cpy_top`, `H.hlim`) |
| `bldRPG_num` | `BldBTailFacts.num` transported to `FNum .. P := Ph, D := Bnd` (changed fields `aP hPD hD hD1 hD2`; the rest unchanged; extra hypothesis `hNe : Ne' <= I.N`) |
| `bldRPG_hed` | `EdgeData.hed` at `RPGMfr` (edge cells `< PB <= Scr`, `Ph >= PB`, so outside `[Ph, Ph+np)`) |
| `bldRPG_C` | the Ctx atom `C` at `(PB, Bnd, P0 := Ph, mu1)`; `R = <hks, kS, kB, Kc0, ksle, SW>` (hks: `hm.2` + `Seg` + tie `hksT`; `kS`: `Cpy_kS`; `kB`: `le_rfl`; `SW`: `H.hwide`) |
| `bldRPG_mu2` | `BldRPGMu2` from `BldRPGRes` (hprov hT CA) + `BldRPKRes` (R0 R1 h15..h19) + derived `C` |
| `bldRPG_R0'` | primed `bldG_R0'` (`ASMS7R0Res` with `Mfr := RPGMfr`, `D := Bnd`, `P0 := Ph`) |
| `bldRPH_R1b` | primed `bldH_R1b` (`BldRPHTy` from `BldRPHRes`) |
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


theorem bldRPG_ywide (I : Sr2lnkrtTuAsASMCase A) : I.Ywide ≤ I.RPGBnd := by
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  exact sr2lnkrtTuAsWP4b_pb_mono I.ps (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega)

theorem bldRPG_Bnd_ge (I : Sr2lnkrtTuAsASMCase A) : 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6) ≤ I.RPGBnd := by
  unfold RPGBnd
  rw [sr2lnkrtTuAsASMCpy_polyBound (show I.ps.length = 5 from rfl)]
  exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (sr2lnkrtTuAsASMCpyPi5_pos _))

theorem bldRPG_staticDepth (I : Sr2lnkrtTuAsASMCase A) {e : Sr2lnkrexE} (ht : 3 + sr2lnkrexDep e ≤ I.N) :
    3 + sr2lnkrexDep e ≤ I.RPGBnd := by
  have h : I.N ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := Nat.le_self_pow
    (by unfold sr2lnkrtTuAsTSK; omega) _
  have h3 := Nat.le_self_pow (by decide : 3 ≠ 0) (I.N ^ sr2lnkrtTuAsTSK L nc om η)
  exact ht.trans (h.trans (h3.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (I.front_le.trans (bldRPG_ywide I)))))

theorem bldRPG_top (H : I.Ok) : I.PB + I.RPGBnd + sr2lnkrmNp L.nb 0 ≤ I.lim.space := by
  have := sr2lnkrtTuAsASMCpy_top (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6)
    (sr2lnkrtTuAsASMWideK L nc om η) I.ps I.PB (sr2lnkrmNp L.nb 0) I.D rfl
  rw [H.hlim]
  unfold RPGBnd
  omega

theorem bldRPG_num (H : I.Ok) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) :
    Sr2lnkrtTuFNum I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA
      I.EDG I.POOL I.numR I.PB I.RPGBnd (I.shape nE) Tl.Ds := by
  have N := TF.num
  have ht := bldRPG_top H
  have hB := bldRPG_Bnd_ge I
  have hs3 : 3 ≤ sr2lnkrtTuAsWP4eS L nc η := by unfold sr2lnkrtTuAsWP4eS; omega
  have h512 : 2 ^ 9 ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h23 : 23 ≤ I.RPGBnd := le_trans (by norm_num) (h512.trans hB)
  have hPD : I.PB + I.RPGBnd ≤ I.lim.space := le_trans (Nat.le_add_right _ _) ht
  have hPh : I.RPGPh ≤ I.lim.space := hPD
  exact ⟨N.one, N.hW, hPD, N.hEPB, N.aE, hPh, N.aFR, N.aEDGE, N.aPOOL, N.znT, N.znTg, N.znE, N.znW, N.zW, N.zN,
    N.zJ, N.znI, N.znMK, N.znInv, N.zt, N.zKc, N.znF, N.znB, N.zPV, N.zPA, N.zSL, N.zAO, N.znPv, N.znR, N.zEW,
    N.zWW, N.zWN, N.zFI, N.hnT1, fun e he => bldRPG_staticDepth I ((Tl.hDs e he).trans hNe),
    le_trans (by decide) h23, le_trans (by decide) h23⟩

theorem bldRPG_hed (U : I.EdgeData μ' CLS nE nT) {E B0 : ℕ} (he : E ≤ I.EDG)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    ∀ i < nE, (I.EDG + 1 + 5 * i + 4 < B0 ∨ E ≤ I.EDG + 1 + 5 * i + 4) ∧
      I.EDG + 1 + 5 * i + 4 < I.PB ∧ μ1 (I.EDG + 1 + 5 * i + 4) = (U.tau i : ℤ) ∧ U.tau i < nT := by
  intro i hi
  have hi' := hi.trans_le U.hlen.symm.le
  have hp := (sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst i hi').trans_le U.i_hEND
  refine ⟨Or.inr (by omega), hp, ?_, U.hxqT _⟩
  have hS : I.PB ≤ I.scr := Nat.le_add_right _ _
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  rw [hm.1 _ (.inl (hp.trans_le hS)) (fun h => by have := h.1; omega)]
  have hx : U.lst[i] = U.xq i := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans (U.i_hxq i hi'))
  have hv := (U.i_hLst.2.2.2 i hi').2.2.2.2
  rw [hx] at hv
  exact hv

theorem bldRPG_C (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) {h : Sr2lnkrtTuHv} (hP : h.P = I.RPGPh)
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


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRO b: the Case-level residual `BldRORes` and `bldRO_O` (`ModSr2LayNestedKindRamTuAsASMBldROb`)

Prefix `sr2lnkrtTuAsASMBldRO` / Case names `roMu BldROOutTy BldRORes bldRO_O bldRO_hdn`. Agent BLDRO, 2026-12-24. Backups `/tmp/asmBLDRObak/`. See `BldROa` for the FINDING
(`BldRPFRes.O` at the stated type is FALSE in `hIB`: `Mu`/`Ext PB Bnd .. (I.mem μ')` contradicts the copy cells `[Ph, Ph+np)`); the delivered `O` is `BldROOutTy` = `RPFS2Out` with `Mu := I.roMu`
(`BldROMu`: class form `∃ μ1, RPGMfr μ1 ∧ Ext PB Bnd B0 E μ1 μ4`) and `hMu` in class form; `BldRPFRes.O` must be replaced by `BldROOutTy` (one-line type change) and the consumers `CpyPro.hMu`/`TL`/`BE`
take the class form (or the two consequences of `bldRO_hMu_bridge`).

## TABLE of `BldRORes` (ONE residual; everything else of `O` is DERIVED by `bldRO_O`)
| field | meaning / producer |
|---|---|
| `hex` | `∀ i<64, TP13Ex0 .. i ≤ word` (as the hypothesis `hex` of `bldRPG_R0'`) |
| `R0` | front-run record: EXACTLY the output of `bldRPG_R0'` (BldRPGc; from `BldRPGRes`, `BldRPKRes`, `hΛ hksT hQ hNe Des GDes`) |
| `R1` | bucket-run record at `E = ChAE`: EXACTLY the output of `bldRPH_R1b` (BldRPGc; from `BldRPHRes`, `tm sz hQ`) |
| `hd0` | CHOICE `Dt.done0 := BldI_done0 ..` (the 19 front stages with canonical `qfc`; `rfl`) |
| `ys hdIB` | CHOICE `Dt.doneIB := BldI_doneIB ..` (`done0 ++ [REP] ++ B4Tabs ++ [NL]`) with the NL values `ys` |
| `IB` | `BldIIb` at `D := Bnd`, `E := liveEnd` (hypotheses of `ASMC_ibStage`; same atoms as BLDI) |
| `hTib` | `BldI_Tib nT ≤ Dt.Tib` |
DERIVED here: `hMfr`, `hMb`, `hspO`, `hIB` (from `IB`, `hdIB`; `ib` per `μ1`), `hMt` (cells `< TUP ≤ B0 ≤ PB`), `hMu`, `mtIn`, `hFr` (from `R0`), `hB` (from `R1`), and **`hdn`** (`bldRO_hdn`: the chain `BldI_chain` at depth `dp + 1`
and the depth adapter `bldRO_hdn_of_chain`; `hOk` needs a start memory in the `RPGMfr` class: `bldRO_Mfr_ne`).
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

/-- The copy-aware class is nonempty (start memory for `BldI_chain`). -/
theorem sr2lnkrtTuAsASMBldRO_Mfr_ne (μ : ℕ → ℤ) (Scr Dpv PB Ph np : ℕ) :
    ∃ μ1 : ℕ → ℤ, sr2lnkrtTuAsASMRPGMfr μ Scr Dpv PB Ph np μ1 := by
  refine ⟨fun x => if Ph ≤ x ∧ x < Ph + np then μ (PB + (x - Ph)) else μ x, fun a _ hn => ?_, fun j hj => ?_⟩
  · simp only [if_neg hn]
  · have h : Ph ≤ Ph + j ∧ Ph + j < Ph + np := ⟨by omega, by omega⟩
    simp only [if_pos h, Nat.add_sub_cancel_left]

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- `Mu` of the corrected bundle (class form). -/
def roMu (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) (μ' : ℕ → ℤ) : (ℕ → ℤ) → Prop :=
  sr2lnkrtTuAsASMBldROMu (I.rpfMfr μ') I.PB I.RPGBnd I.B0 I.liveEnd Dt.done0 ((I.fullU nE).ibA + (I.fullU nE).nT) (I.fullU nE).FiIB

/-- The corrected `O` (replaces `BldRPFRes.O`). -/
abbrev BldROOutTy (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Prop :=
  Sr2lnkrtTuAsASMBldROOut I.lim I.P I.dp (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0) I.FR I.numJ I.nP (L.np - 1) I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) I.EDG nE CLS nT I.N I.B0 (I.shape nE) (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (I.rpfMfr μ') (I.rpfMb nE U Dt μ') (I.rpfMt nE Dt μ') (I.roMu nE Dt μ') (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.RPGBnd I.liveEnd Dt.done0 Dt.doneIB I.POOL I.hT (bldRPpl B H U Dt).CRa Dt.Q0d U.qf

/-- The canonical `h` of the front stages (`GXHx (LayHv .. Ph ..) ex`). -/
def roHx (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
    (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR)
    (sr2lnkrtTuAsTP13Ex0 I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1))

/-- **THE ONE RESIDUAL of `O`** (see TABLE). -/
structure BldRORes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  R0 : Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d))
  R1 : Sr2lnkrtTuAsASMBldRPHTy (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) Dt.doneIB Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  hd0 : Dt.done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  ys : ℕ → ℕ
  hdIB : Dt.doneIB = sr2lnkrtTuAsASMBldI_doneIB I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv
    (I.fullQ nE).nlA (I.shape nE).nT ys
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr ys Dt.doneIB (I.fullU nE).FiIB
  hTib : sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT ≤ Dt.Tib



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDD a: producers of the TLR record (`Sr2lnkrtTuAsASMTLBRes` at the single choice of data of BldB)

Prefix `sr2lnkrtTuAsASMBldD` / `bldD_`.

CHANGE TO BldB (approved by main): the `Zb` binder of `BldBRes.TLR` and `FRes3` is `I.Ztail` (not `I.Zb`), because the SZ atom
`a_.hbig : 16 * pow C4 1 N E <= Zb` only holds at `4 * I.Zb <= I.Ztail` (`ASMWide_big`).

## FIELD -> PRODUCER TABLE (builder args: `B H U S0 hset hF hη hnc hdn R`; `R : BldDResI B H U Dt` = residual)
DATA (the Fr/choice fields; instance values): `sg = BldA.sg L nc om`, `hb = I.hT`, `phSrc = PH = I.PH`, `Wm = sr2lnkreWm`, `tF = QTDbT ..`,
`w0 w1 w2 = Wm` (design `wr_k = Wm`), `Wc = DnWnC`, `φs = I.geo.phis`, `TUP PH POOL EDG = I`, `CLS`, `nbc = L.nb`, `END = U.fin`,
`cls = (fam.tups ..).map (pop,sig)`, `body = A.body`, `Eb = QE.body`, `HE = QE.H ..`, `hbP = I.hb` (so `bldD_tlie : hbP + 1 + HE.length = I.hT` is `rfl`),
`pdivB ppvB`, `sp = A.sp I.nl`, `nl = I.nl`, `ip = I.i`, `cn nE nB nI nF numJ2 nPJ nPv2 nTg` (shape data), `m_dweV = TQwe ..`,
SZ data `SZN .. SZeRec` = the arguments of `I.Tight nE`.
T2 (decoder): `d_hFrame d_hex d_hWnT d_htF d_hPA d_hth d_eg_hKc d_hPVh d_hKc` PRODUCED (`rfl`, `BldA.Wn_eq`, `S0.hdr`);
  RESIDUAL `d_Wb d_Wd d_G d_hNW d_hks d_hcfg d_hG d_hnP1 d_htG d_sig_NT/NP/NE d_hvT d_hvP d_hvE` (`ASMT2Hyp` / `ASMT2_HT_sig` / `Dt` ties `ks Λ cfg`).
T3 (program): PRODUCED `p_hAt` (`Prefill.prefix_at H.hin`), `p_hhb` (from `d_hcfg`, `hb = I.hT`), `p_hpS p_hpG` (`rfl`), `p_hStd` (`H.p_hStd`);
  RESIDUAL `p_hnl p_hsh p_hDall` (need `hAD : A.sp = D.sp`, `Tl.hsh`, and `Tl.par = ASMTLBPar ent cfg 0 (np-1)` = CfgTie of `Dt.cfg`).
T4/SZ: PRODUCED `SZ = S0.tight`, `hnEd x4_hU x4_hEz x4_hL`, `a_ = U.atoms` (at Ztail), `r4_hqf r4_h1J r4_hpInZ r4_hTag r4_hFam r4_hnI0`,
  `x4_hEPB x4_hChAE x4_hZsp x4_hnPle x4_hS` (`Tight.placement`, Tot = 0), `geo hphSrcPH hcfgPH hcfgZb hzdef`;
  RESIDUAL `r4_hlow r4_hHv r4_ctxR r4_ctxF r4_ctxnB r4_ctxextF r4_ctxlP/lt/lK r4_hnIdef r4_hbv r4_hnB r4_hpOutZ x4_hsub x4_hE x4_hd x4_hnPvInv hnGb`
  (`x4_hE` = `Tight.placement` + `ASMT4_hTot` for Tot; `r4_hlow` = `ASMT4_hlow` once `done0 = Lc.map ChACTab`; `r4_hHv` = `ASMT4_hHv`; ctx = loader memory/Λ choice).
T5 (loader): PRODUCED `i_Room i_hTB i_hB0PB i_hEE i_hEND i_hEDGPB i_hPBsp i_hPHle i_hPH i_hPoolIn i_hPoolB i_Loc i_hLst i_hxq i_hxqmem i_hLab i_hqf
  i_hnR i_hnJ i_hnPv i_hnPz i_hdLe i_hEsp i_hdoneE (from hdn + hEge) r5_hEI0 r5_hLV0 r5_hST0`;
  RESIDUAL `i_hw2Z i_hnW i_hnCls i_hw8 i_ha1def i_hvB i_hrB i_hAr i_hDWEsp r5_hmV r5_hmR r5_hmP r5_hrclLt` (`Dt` ties for `w8 a1q vofB rclB`; `hAr`: layout slots from `x4_hS/hE`).
T6 (masks/words): PRODUCED `m_hdv`; RESIDUAL `m_hmem m_hnW3 m_hAer m_hAen m_hWmd m_hSp m_NR` (`ASMT6_*`; `done0` membership).
P (bucket words): PRODUCED `pb_hWb pb_hBW` (`Ok.tail_word` at Ztail); `o_O` RESIDUAL (`ASMLM_ties/_layout/_tie` with the Cr/Cj-free tie; needs `hdn`, `Dt` ties).
Known obstacle: `Dt.cfg` etc. must equal the canonical values (`d_hcfg`, `d_hks`, `i_hw8` ..): the consumer chooses `Dt` accordingly.
-/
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


theorem bldD_hKc (S0 : BldBStart I r μ' CLS nE nT) : 1 ≤ I.geo.Kc := by
  have hd := S0.hdr
  unfold Hdr at hd
  exact hd.hKc0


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
# BLDRB b: the param block entries are words (`ModSr2LayNestedKindRamTuAsASMBldRBb`)

`sr2lnkrtTuAsASMBldRB_parBound`: every entry of `sr2lnkraPar L nc η 0 [] N es` is in `[0, W]` once `Veng ≤ W` and `Cu L η ≤ W`
(`Cu`: constant bounding the three uncapped tile indices, `⌈(Σ|f_j| + η)/η⌉`). The machine-written cells are bounded by the safety
`sr2lnkrx_ok` (generic lemma `sr2lkriRun_bound`), the untouched initial cells are `Ns_j ≤ B ≤ Veng` and the tile indices `≤ Cu`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lnkrtTuAsASMBldRB_linmem_nonneg (PB : ℕ) (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    ∀ (ss : List Sr2lvkdrLS) (μ : ℕ → ℤ), (∀ x, 0 ≤ μ x) → ∀ x, 0 ≤ sr2lvkdrLinMem PB lf n μ ss x
  | [], μ, h => h
  | s :: t, μ, h => by
    unfold sr2lvkdrLinMem at *
    simp only [List.foldl]
    refine sr2lnkrtTuAsASMBldRB_linmem_nonneg PB lf n t _ ?_
    intro x
    rw [Function.update_apply]
    split_ifs
    · exact Int.natCast_nonneg _
    · exact h x

theorem sr2lnkrtTuAsASMBldRB_tile_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (i : ℕ) (hi : i < 3) :
    (sr2lvkdpbSiS (sr2lnkrsF L i) η η i).val (sr2lvkdqLf0 L N es) (Nat.log2 N) ≤
      sr2lnkrtTuAsWP4eCu L η := by
  have hlf := sr2lnkrb_tab L N es
  rw [sr2lvkdpb_Si_val (sr2lnkrsF L i) η η i (sr2lvkdqLf0 L N es)
    (fun j => L.lam (es.map (srExchRate N)) j) hlf (hL.lam_sum _ hdom) (Nat.log2 N)]
  have hsingle : ⌈(∑ j, |sr2lnkrsF L i j| + η) / η⌉₊ ≤ sr2lnkrtTuAsWP4eCu L η :=
    Finset.single_le_sum (f := fun i => ⌈(∑ j, |sr2lnkrsF L i j| + η) / η⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  refine le_trans (Nat.ceil_mono ?_) hsingle
  refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) hη.le
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨l0, l1⟩ := sr2lnkrx_lam_le hL hdom j
  have h1 : sr2lnkrsF L i j ≤ |sr2lnkrsF L i j| := le_abs_self _
  have h2 : 0 ≤ |sr2lnkrsF L i j| := abs_nonneg _
  nlinarith

theorem sr2lnkrtTuAsASMBldRB_ofs {i : Sr2lkriIns} : i.o ∈ i.offs := by
  cases i <;> simp [Sr2lkriIns.o, Sr2lkriIns.offs]

theorem sr2lnkrtTuAsASMBldRB_parBound {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {W : ℤ} (hV : (sr2lnkrxVeng L nc η N : ℤ) ≤ W)
    (hC : (sr2lnkrtTuAsWP4eCu L η : ℤ) ≤ W) :
    sr2lnkrtTuAsASMCpyParBound (sr2lnkraPar L nc η 0 [] N es) W := by
  have hX : Sr2lnkrbXOk L.nb 0 [] := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hW0 : 0 ≤ W := le_trans (by positivity) hV
  have hok := sr2lnkrx_ok hk hL nc hη.le hX N es W hdom hV
  have hs := sr2lnkrb_shape hk hL nc hη.le hX
  obtain ⟨hz, hN, hS⟩ := sr2lnkrb_g0 hk hL nc hη.le hX N es
  set G0 := sr2lnkrqG0 L (sr2lnkrbSs L nc η []) N es with hG0
  have g0nn : ∀ x, 0 ≤ G0 x := by
    intro x
    rw [hG0]
    unfold sr2lnkrqG0
    exact sr2lnkrtTuAsASMBldRB_linmem_nonneg 0 _ _ _ _ (fun _ => le_rfl) x
  have hBV : (sr2lnkrxB (sr2lnkrxBc L η) N : ℤ) ≤ W := by
    refine le_trans ?_ hV
    unfold sr2lnkrxVeng sr2lnkroW
    have : sr2lnkrxB (sr2lnkrxBc L η) N ≤
        (L.nb + 1) ^ 2 * (sr2lnkrxB (sr2lnkrxBc L η) N + 1) * (sr2lnkrxWm L nc + 1) := by
      have h1 : 1 ≤ (L.nb + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ sr2lnkrxWm L nc + 1 := by omega
      calc _ ≤ 1 * (sr2lnkrxB (sr2lnkrxBc L η) N + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
    exact_mod_cast (by omega : _ ≤ _)
  have g0le : ∀ x < sr2lnkrmNp L.nb 0, G0 x ≤ W := by
    intro x hx
    by_cases hm : ∃ s ∈ sr2lnkrbSs L nc η [], s.o = x
    · obtain ⟨s, hsm, rfl⟩ := hm
      simp only [sr2lnkrbSs, List.append_nil, List.mem_append] at hsm
      rcases hsm with hsm | hsm
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hsm
        have := hN j
        simp only [sr2lnkrpNsLS] at this ⊢
        rw [this]
        exact le_trans (by exact_mod_cast sr2lnkrx_ns_le hk hL nc hη.le hdom j) hBV
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hsm
        have := hS i
        simp only at this ⊢
        rw [this]
        refine le_trans ?_ hC
        exact_mod_cast sr2lnkrtTuAsASMBldRB_tile_le hL hη hdom i i.isLt
    · push_neg at hm
      have : G0 x = 0 := by
        rw [hG0]
        unfold sr2lnkrqG0
        exact sr2lvkdrLinMem_not_mem 0 _ _ _ _ _ (fun s hs' h => hm s hs' (by omega))
      rw [this]; exact hW0
  have hb := sr2lkriRun_bound hW0 (sr2lnkrbL L nc η) G0
    (np := sr2lnkrmNp L.nb 0)
    (fun i hi => sr2lnkrm_offs L.nb 0 _ _ _ _ _ _ i hi i.o sr2lnkrtTuAsASMBldRB_ofs)
    g0nn g0le hok
  intro y hy
  simp only [sr2lnkraPar, sr2lnkrqPar, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact ⟨hb.1 _, hb.2 _ i.isLt⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRB c: `Ok.parBound` (`ModSr2LayNestedKindRamTuAsASMBldRBc`)

Discharges the atom `sr2lnkrtTuAsASMCpyParBound (sr2lnkraPar L nc η 0 [] I.N I.es) I.lim.word` from `Ok.hword`
(`Veng ≤ polyBound eS eK ps` and `Cu ≤ polyBound eS eK ps`, WP4ea).
-/
set_option autoImplicit false
namespace APSPResearch.Modular.SharedRows
open Light

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}

namespace Sr2lnkrtTuAsASMCase
variable {A : Sr2lnkrtTuAsASMPlan QE m η} {I : Sr2lnkrtTuAsASMCase A}

theorem Ok.parBound (H : I.Ok) (hη : 0 < η) :
    sr2lnkrtTuAsASMCpyParBound (sr2lnkraPar L nc η 0 [] I.N I.es) I.lim.word := by
  have hw := H.hword
  have h1 := sr2lnkrtTuAsWP4e_veng_le_eSK L nc η I.ps
  have h2 := sr2lnkrtTuAsWP4e_cu_le L nc η I.ps
  have h0 : I.ps.getD 0 0 = I.N := rfl
  rw [h0] at h1
  refine sr2lnkrtTuAsASMBldRB_parBound hk hL nc hη H.pre.dom ?_ ?_
  · have : sr2lnkrxVeng L nc η I.N ≤ I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η)
      (sr2lnkrtTuAsWP4eK L nc η) I.ps := by omega
    exact le_trans (by exact_mod_cast this) hw
  · have : sr2lnkrtTuAsWP4eCu L η ≤ I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η)
      (sr2lnkrtTuAsWP4eK L nc η) I.ps := by omega
    exact le_trans (by exact_mod_cast this) hw

end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

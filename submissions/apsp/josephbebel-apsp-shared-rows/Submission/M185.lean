module

public import Submission.M120
public import Submission.M126
public import Submission.M13
public import Submission.M131
public import Submission.M143
public import Submission.M151
public import Submission.M152
public import Submission.M156
public import Submission.M158
public import Submission.M161
public import Submission.M164
public import Submission.M170
public import Submission.M176
public import Submission.M177
public import Submission.M181
public import Submission.M182
public import Submission.M183
public import Submission.M184
public import Submission.M186
public import Submission.M188
public import Submission.M193
public meta import Submission.M3
public import Submission.M34
public import Submission.M348
public import Submission.M349
public import Submission.M50
public import Submission.M51
public import Submission.M55
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# BLDPS b: the PRODUCER side of the seed-time choices, Dw / Mkx / Mkt stage records (`ModSr2LayNestedKindRamTuAsASMBldPSb`)

Agent BLDPS, 2026-12-25. New file. `M0 := N^TSK`, `Zf := I.Zfront = 4 M0^3`, `S := lim.space`, `X_pl := PkX * N^K0`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows

theorem bldPS_sq_le {M a b : ℕ} (hM : 1 ≤ M) (ha : a ≤ M) (hb : b ≤ M) : (a + 1) * (b + 1) ≤ 4 * M ^ 3 := by
  have h1 : (a + 1) * (b + 1) ≤ (2 * M) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * M ≤ M ^ 3 := by
    calc M * M = M * M * 1 := by ring
      _ ≤ M * M * M := Nat.mul_le_mul_left _ hM
      _ = M ^ 3 := by ring
  have e : (2 * M) * (2 * M) = 4 * (M * M) := by ring
  omega

theorem bldPS_xM_arith {M t G Kc lT lF lI wm PT PF PI X : ℕ} (hM : 1 ≤ M) (ht : t ≤ M) (hG : G ≤ M) (hK : Kc ≤ M)
    (hlT : lT ≤ M) (hlF : lF ≤ M) (hlI : lI ≤ M) (hw : 2 ^ wm ≤ M) (hPT : PT ≤ M) (hPF : PF ≤ M) (hPI : PI ≤ M)
    (hX : X ≤ M) :
    16 * sr2lnkretxM (t * G * Kc * 2) Kc G t lT lF lI wm PT PF PI X ≤ 4000 * (4 * M ^ 3) := by
  unfold sr2lnkretxM sr2lnkrexrB
  have a := sr2lnkrtTuAsB4_mul3 ht hG hK
  have b := sr2lnkrtTuAsB4_mul2 ht hG
  have c := bldPS_sq_le hM hPF hPI
  have d := sr2lnkrtTuAsB4_le hM (le_refl M)
  have e : wm < 2 ^ wm := Nat.lt_two_pow_self
  generalize t * G * Kc = a' at *
  generalize t * G = b' at *
  generalize (PF + 1) * (PI + 1) = c' at *
  generalize 2 ^ wm = w' at *
  generalize M ^ 3 = d' at *
  omega

theorem bldPS_tM_arith {M t G Kc lA lT wm PA PT X : ℕ} (hM : 1 ≤ M) (ht : t ≤ M) (hG : G ≤ M) (hK : Kc ≤ M)
    (hlA : lA ≤ M) (hlT : lT ≤ M) (hw : 2 ^ wm ≤ M) (hPA : PA ≤ M) (hPT : PT ≤ M) (hX : X ≤ M) :
    16 * sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm PA PT X ≤ 4000 * (4 * M ^ 3) := by
  unfold sr2lnkrtEdStM sr2lnkrexrB
  have a := sr2lnkrtTuAsB4_mul3 ht hG hK
  have b := sr2lnkrtTuAsB4_mul2 ht hG
  have d := sr2lnkrtTuAsB4_le hM (le_refl M)
  have e : wm < 2 ^ wm := Nat.lt_two_pow_self
  generalize t * G * Kc = a' at *
  generalize t * G = b' at *
  generalize 2 ^ wm = w' at *
  generalize M ^ 3 = d' at *
  omega

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA Light
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The atoms of the Mkx/Mkt numerals, all `<= M0`. -/
theorem bldPS_front (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    let M0 := I.N ^ sr2lnkrtTuAsTSK L nc om η
    1 ≤ M0 ∧ I.steps ≤ M0 ∧ I.geo.Kc ≤ M0 ∧ (sr2lnkrtTuAsASMΛt L).G ≤ M0 ∧
    (sr2lnkreFT L nc).wl.length ≤ M0 ∧ (sr2lnkreFF L nc).wl.length ≤ M0 ∧ (sr2lnkrpdFI L nc).wl.length ≤ M0 ∧
    (sr2lnkreFA L nc).wl.length ≤ M0 ∧ 2 ^ sr2lnkreWm L nc ≤ M0 ∧ I.split.nTag I.steps ≤ M0 ∧
    I.split.nFam I.steps ≤ M0 ∧ sr2lnktNI I.split I.steps ≤ M0 ∧
    ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ M0 ∧
    ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ M0 := by
  intro M0
  have hw : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := by unfold sr2lnkrfdWm; omega
  have F := H.frontAt (nE := 0) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    hw (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _) (Nat.zero_le _)
  have eF : (sr2lnkreFF L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreFF, sr2lnkreFT]
  have eI : (sr2lnkrpdFI L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkrpdFI, sr2lnkreFT]
  have hnI : sr2lnktNI I.split I.steps ≤ M0 := by
    have := F.znI
    change I.split.nTag I.steps / I.split.nFam I.steps ≤ M0 at this
    rwa [I.nI_eq] at this
  exact ⟨F.one, F.zt, F.zKc, F.zG, F.zlT, eF ▸ F.zlT, eI ▸ F.zlT, F.zlA, F.z2wm, F.znTg, F.znF, hnI, F.zpA, F.zpT⟩

/-- **Mkx `N2`** at `X := nFam * NI` (the plan's `ASMZ_mkx` X). -/
theorem bldPS_N2X (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuFNumX I.lim.word I.lim.space I.Zfront (I.split.nFam I.steps) (I.shape nE).nI
      (I.split.nFam I.steps * sr2lnktNI I.split I.steps)
      (sr2lnkretxM (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2) I.geo.Kc (sr2lnkrtTuAsASMΛt L).G I.steps
        (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length (sr2lnkreWm L nc)
        (sr2lnkretxBT I.split I.steps).prod (sr2lnkretxBF I.split I.steps).prod (sr2lnkretxBI I.split I.steps).prod
        (I.split.nFam I.steps * sr2lnktNI I.split I.steps)) := by
  obtain ⟨h1, ht, hK, hG, hlT, hlF, hlI, hlA, hw, hTg, hFa, hNI, hPA, hPT⟩ := bldPS_front (om := om) H hnc hη
  have hnI : (I.shape nE).nI = sr2lnktNI I.split I.steps := I.nI_eq
  have hX : I.split.nFam I.steps * sr2lnktNI I.split I.steps = I.split.nTag I.steps := by
    rw [← I.nI_eq]; exact I.nMK_eq
  have hS := (Nat.le_add_left (4000 * I.Zfront) I.lim.space)
  have hZ : 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = I.Zfront := rfl
  have hM := sr2lnkrtTuAsB4_le h1 (le_refl (I.N ^ sr2lnkrtTuAsTSK L nc om η))
  have hxM := bldPS_xM_arith h1 ht hG hK hlT hlF hlI hw hTg hFa hNI (hX ▸ hTg)
  rw [hZ] at hxM hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnI]; exact I.nI_eq ▸ I.nI_pos
  · rw [hnI]
  · rw [hnI, hX]; omega
  · exact hxM.trans (by omega)

/-- **Mkt `N2`** at `X := nTag`. -/
theorem bldPS_N2T (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuFNumT I.lim.word I.lim.space I.Zfront (I.split.nTag I.steps)
      (sr2lnkrtEdStM (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2)
        I.geo.Kc (sr2lnkrtTuAsASMΛt L).G I.steps (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
        ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod
        ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod (I.split.nTag I.steps)) := by
  obtain ⟨h1, ht, hK, hG, hlT, hlF, hlI, hlA, hw, hTg, hFa, hNI, hPA, hPT⟩ := bldPS_front (om := om) H hnc hη
  have hZ : 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = I.Zfront := rfl
  have hM := sr2lnkrtTuAsB4_le h1 (le_refl (I.N ^ sr2lnkrtTuAsTSK L nc om η))
  have htM := bldPS_tM_arith h1 ht hG hK hlA hlT hw hPA hPT hTg
  rw [hZ] at htM hM
  exact ⟨by omega, by omega⟩

/-- **Dw `N2`** at `M := S + 4000 Zf`. -/
theorem bldPS_N2D (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    Sr2lnkrtTuFNumD I.lim.word I.lim.space I.Zfront (I.lim.space + 4000 * I.Zfront) (I.split.nBlk I.steps) := by
  have h1 := bldRB_htG (hk := hk) (hL := hL) (om := om) (I := I) H hnc hη
  have h2 := bldD_hKc S0
  have hB : I.split.nBlk I.steps = I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc := rfl
  have hZ1 : 1 ≤ I.Zfront := (bldRK_arith (bldRK_M2 (I := I) (om := om) (η := η) H hnc)).2.2.2.2.2.2
  refine ⟨?_, by omega, le_rfl⟩
  rw [hB]; exact Nat.mul_pos h1 h2

/-- **Dw `hX`** at `X := X_pl = PkX * N^K0`. -/
theorem bldPS_hX (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT) (e : ℕ) :
    rqVf U e ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η ∧
    rqA1 U e ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η := by
  have K := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have hN1 : 1 ≤ I.N ^ sr2lnkreK0 L nc η := Nat.one_le_pow _ _ H.hNall.2.2.2
  have hX : sr2lnkrfdPkX L nc η I.N ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η :=
    Nat.le_mul_of_pos_right _ hN1
  have hR := K.hR
  have hP := K.hP
  refine ⟨?_, ?_⟩
  · unfold rqVf
    cases h : U.lst[e]? with
    | none => simp
    | some x => simp only [Option.map_some, Option.getD_some]; have := x.1.isLt; omega
  · unfold rqA1
    cases h : U.lst[e]? with
    | none => simp
    | some x => simp only [Option.map_some, Option.getD_some]; have := (I.π x.2.1).isLt; omega

variable {B0 P0 FR PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {ex : ℕ → ℕ} {Ds : List Sr2lnkrexE} {lim : Limits}
  {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau qf : ℕ → ℕ} {dg : ℕ → ℕ} {Dm : ℕ}

/-- The real stage header (`t := steps`, `Kc := geo.Kc`, `nB := nBlk`, `z := shape nE`), the other slots free. -/
abbrev bldPS_hd (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) : Sr2lnkrtTuHv :=
  bldRX_H B0 (I.shape nE) P0 I.steps I.geo.Kc FR nF (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR ex

/-- **The Mkx stage record** at `X := nFam * NI`, `Λ := Λt` (`N2`, `htie0` constructed; placement in). -/
def bldPS_KMkx (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) {ks : ℕ → ℕ}
    (pl : BldRXPl Pg p (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L)
          (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length)))
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L)
          (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length) ∈ Ds)
    (hQ : Q.tMkx = fin2_tMkx (hk := hk) (hL := hL) (om := om) I) :
    Sr2lnkrtTuAsASMBldRYMkxR hk hL nc om η I.N I.es I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR PB D (I.shape nE) Ds ex lim Pg d E μ0 hb p
      Q tau qf (sr2lnkrtTuAsASMΛt L) ks dg Dm where
  fp := pl.fp
  q := pl.q
  iDiv := pl.iDiv
  iPow := pl.iPow
  iLog := pl.iLog
  X := I.split.nFam I.steps * sr2lnktNI I.split I.steps
  hp := pl.h.1
  hfp := pl.h.2.1
  hq := pl.h.2.2.1
  hdiv := pl.h.2.2.2.1
  hpow := pl.h.2.2.2.2.1
  hlog := pl.h.2.2.2.2.2
  hbe := hbe
  N2 := bldPS_N2X (om := om) H hnc hη
  htie0 := hQ

/-- **The Mkt stage record** at `X := nTag` (canonical), `Λ := Λt`, `ks := geo.ks` (`N2`, `htie0` constructed; placement in). -/
def bldPS_KMkt (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η)
    (pl : BldRXPl Pg p (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L)
          (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length)))
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L)
          (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length) ∈ Ds)
    (hQ : Q.tMkt = fin2_tMkt I) :
    Sr2lnkrtTuAsASMBldRYMktR hk hL nc om η I.N I.es I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR PB D (I.shape nE) Ds ex lim Pg d E μ0 hb p
      Q tau qf (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) dg Dm where
  fp := pl.fp
  q := pl.q
  iDiv := pl.iDiv
  iPow := pl.iPow
  iLog := pl.iLog
  hp := pl.h.1
  hfp := pl.h.2.1
  hq := pl.h.2.2.1
  hdiv := pl.h.2.2.2.1
  hpow := pl.h.2.2.2.2.1
  hlog := pl.h.2.2.2.2.2
  hbe := hbe
  N2 := bldPS_N2T (om := om) H hnc hη
  htie0 := hQ

theorem bldPS_HvL_len (h1 h2 : Sr2lnkrtTuHv) : (sr2lnkrtTuHvL h1 0 0 0).length = (sr2lnkrtTuHvL h2 0 0 0).length := rfl

/-- `htie0` of the Dw stage at the real header, tables and numerals. -/
theorem bldPS_tieDw {nF : ℕ} (hQ : Q.tDw = fin2_tDw I nE CLS) :
    Q.tDw = sr2lnkrtTuChADwTD (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) (3 + (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length + 5))
      (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc)
      I.steps I.geo.Kc (fun g => I.geo.ks g) (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkreWm L nc)
      (fin2_DmDw I) (sr2lnkreTbR L nc) (I.split.nBlk I.steps)
      + 2 * sr2lnkrexmLdT ((I.shape nE).nE * (I.shape nE).nW) (I.shape nE).nW + 2000 := by
  have e := bldPS_HvL_len (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) (rkH I nE CLS)
  rw [hQ, e]
  rfl

/-- The Dw stage evaluator body at the real tables and `Λt`. -/
abbrev bldPS_dwE (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (hl mo : ℕ) : Sr2lnkrexE :=
  sr2lnkrtTuKPhE 0 hl (sr2lnkrtTuAsQFB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
    (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrtTuAsASMΛt L) mo
    (3 + hl) (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR))

/-- **The Dw stage record** at `X := X_pl`, `wm := reWm`, `Rm := TbR`, `M := S + 4000 Zf`, the real tables, `Λ := Λt`,
`ks := geo.ks`, `Dm := fin2_Dm`, `vf jf a1f := rqVf rqJf rqA1` (`N2 hlP hX htie0` constructed). -/
def bldPS_KDw (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) (U : I.EdgeData μ' CLS nE nT)
    {nF : ℕ} (mo nT' : ℕ) (dg : ℕ → ℕ) (Wm : ℕ)
    (Pr : ∃ fp q iDiv iPow iLog,
      BldRXPlP Pg p (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (bldPS_dwE L nc om (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length mo)
        fp q iDiv iPow iLog ∧
      3 + sr2lnkrexDep (bldPS_dwE L nc om (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length mo) ≤ D)
    (hcells : ∀ x, Sr2lnkrtTuChADwCells P0 mo (sr2lnkrtTuAsASMΛt L).kOff (sr2lnkrtTuAsASMΛt L).G FR
        (I.split.nBlk I.steps * (nT' + nF)) x →
      sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧
        (x < sr2lnkrtTuLayDWE B0 (I.shape nE) ∨ sr2lnkrtTuLayDWE B0 (I.shape nE) + (I.shape nE).nE * (I.shape nE).nW ≤ x))
    (hmem4 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuNxDwH lim.word lim.space PB D μ (sr2lnkrfTab L nc om)
      (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) (3 + (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length + 5))
      mo P0 I.steps I.geo.Kc FR nT' nF (I.split.nBlk I.steps) (fun g => I.geo.ks g) dg
      (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkreWm L nc) (I.lim.space + 4000 * I.Zfront) (fin2_DmDw I) Wm
      (sr2lnkreTbR L nc))
    (hval : ∀ i < (I.shape nE).nE * (I.shape nE).nW, (Q.dweV qf) i = sr2lnkrtTuNxDwV (sr2lnkrfTab L nc om)
      (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) (3 + (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length + 5))
      I.steps I.geo.Kc (fun g => I.geo.ks g) dg nT' nF (I.split.nBlk I.steps)
      (rqVf U (i / (I.shape nE).nW)) (rqA1 U (i / (I.shape nE).nW)) (i % (I.shape nE).nW))
    (hQ : Q.tDw = fin2_tDw I nE CLS) :
    Sr2lnkrtTuAsASMBldRQDweR I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR nF (I.split.nBlk I.steps) PV PA SL AO
      nPv EDGE POOL numR PB D (I.shape nE) Ds ex lim Pg d E μ0 hb p Q tau qf
      (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) where
  M := I.lim.space + 4000 * I.Zfront
  N2 := bldPS_N2D (om := om) H hnc hη S0
  Tab := sr2lnkrfTab L nc om
  Meta := sr2lnkrfMeta L nc
  WF := sr2lnkreWF L nc
  WO := sr2lnkreWO L nc
  HY := sr2lnkreHY L nc
  FV := sr2lnkreFV L nc
  FA := sr2lnkreFA L nc
  FT := sr2lnkreFT L nc
  FF := sr2lnkreFF L nc
  Λ := sr2lnkrtTuAsASMΛt L
  mo := mo
  nT' := nT'
  ks := fun g => I.geo.ks g
  dg := dg
  X := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η
  wm := sr2lnkreWm L nc
  Dm := fin2_DmDw I
  Wm := Wm
  Rm := sr2lnkreTbR L nc
  Pr := by
    obtain ⟨fp, q, iDiv, iPow, iLog, h, hD⟩ := Pr
    exact ⟨fp, q, iDiv, iPow, iLog, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hD⟩
  hlP := rfl
  hX := fun i _ => ⟨(bldPS_hX (om := om) H hnc hη U _).1, (bldPS_hX (om := om) H hnc hη U _).2⟩
  hcells := hcells
  hmem4 := hmem4
  hval := hval
  htie0 := bldPS_tieDw (om := om) hQ

/-- **The real-run ties** consumed by the constructors: on `Dt := bldWM_Dt .. tm sz' F` (`sz'` = `finishSize` of the seed
`fin2_seed .. WmW`, `tm := finishTm U (finishNw z) (finishNn z)`), the five seed times, `Λ ks Dm`, `nbW nbN` and the `dweV` bound
hold (`rfl` / `bldPS_dwe_le`). -/
theorem bldPS_run_ties (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (sz0 : sr2lnkrtTuAsWP6cSz) (F0 F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) (WmW : ℕ) :
    let tm := finishTm U (finishNw (I.shape nE)) (finishNn (I.shape nE))
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) I sz0 nE CLS WmW
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    Dt.Q0d.tWb = fin2_tWb I nE CLS WmW ∧ Dt.Q0d.tNb = fin2_tNb I nE CLS WmW ∧ Dt.Q0d.tDw = fin2_tDw I nE CLS ∧
    Dt.Q0d.tMkx = fin2_tMkx (hk := hk) (hL := hL) (om := om) I ∧ Dt.Q0d.tMkt = fin2_tMkt I ∧
    Dt.Λ = sr2lnkrtTuAsASMΛt L ∧ Dt.ks = (fun g => I.geo.ks g) ∧ Dt.Dm = fin2_Dm I ∧
    Dt.Q0d.nbW = finishNw (I.shape nE) ∧ Dt.Q0d.nbN = finishNn (I.shape nE) ∧
    (∀ qf idx, Dt.Q0d.dweV qf idx ≤ bldPS_WmW L nc) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, bldPS_dwe_le U (finishNw (I.shape nE)) (finishNn (I.shape nE))⟩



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
# BLDPS c: program placements (Mkx / Mkt / Dw), Dw `hcells` / `hval`, the WB/NB stage-value congruence (`ModSr2LayNestedKindRamTuAsASMBldPSc`)

Agent BLDPS, 2026-12-25. New file. Real run: `Pg := I.P`, `hb := I.hT`, `Ds := Tl.Ds`, `PB := I.PB`, `D := I.RPGBnd`,
`P0 := I.RPGPh`, `B0 := I.B0`, `FR := I.FR`, `K := sr2lnkrtTuLayK` (= `(HvL h 0 0 0).length`, `sr2lnkrtTuHvL_len`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-! ### Stage-value congruence (generic) -/

theorem bldPS_KPost_congr {PB D A n H : ℕ} {hv : List ℕ} {val val' : ℕ → ℕ} (μ : ℕ → ℤ)
    (h : ∀ i < n, val i = val' i) :
    sr2lnkrtTuKPost PB D A n H hv val μ = sr2lnkrtTuKPost PB D A n H hv val' μ := by
  funext r μ''
  unfold sr2lnkrtTuKPost
  apply propext
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, fun i hi => by rw [b i hi, h i hi], c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, fun i hi => by rw [b i hi, h i hi], c, d⟩

/-- `ChAIG` reads the stage value only on `[0, n)`. -/
theorem bldPS_IG_val_congr {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab}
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
  rw [bldPS_KPost_congr μ h]
  exact hm

/-- In-range congruence of the staged block value. -/
theorem bldPS_bqs_congr {cr : ℕ → ℕ} {nT nW totW : ℕ} {V V' : ℕ → ℕ → ℕ → ℕ}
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

section WbNb
variable {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}

/-- **Weak WB tie**: the WB stage hypothesis for the decoder table `wV` from the one for `wV'` when they agree in range. -/
theorem bldPS_wb_weak {lim : Limits} {P : Program} {d PB D E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab}
    {p : ℕ} {cr : ℕ → ℕ} {wV wV' : ℕ → ℕ → ℕ → ℕ} {nb tWb : ℕ}
    (hnW : h.nW = z.nW) (htot : z.totW ≤ sr2lnkrtTuXpV cr (fun _ => 1) h.nT)
    (hV : ∀ τ < h.nT, ∀ ρ < sr2lnkrtTuXpV cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cr (fun _ => 1) τ, ∀ f < h.nW,
      wV τ ρ f = wV' τ ρ f)
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 z h p cr wV' nb tWb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 z h p cr wV nb tWb) pre := by
  unfold sr2lnkrtTuAsTLFsWb at hG ⊢
  refine bldPS_IG_val_congr _ _ _ _ _ _ _ _ (fun i hi => ?_) hG
  rw [← hnW] at hi
  exact bldPS_bqs_congr htot hV i (by rw [hnW] at hi ⊢; exact hi)

/-- **Weak NB tie**. -/
theorem bldPS_nb_weak {lim : Limits} {P : Program} {d PB D E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab}
    {p : ℕ} {cn : ℕ → ℕ} {nV nV' : ℕ → ℕ → ℕ → ℕ} {nb tNb : ℕ}
    (hnW : h.nW = z.nW) (htot : z.totN ≤ sr2lnkrtTuXpV cn (fun _ => 1) h.nT)
    (hV : ∀ τ < h.nT, ∀ ρ < sr2lnkrtTuXpV cn (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cn (fun _ => 1) τ, ∀ f < h.nW,
      nV τ ρ f = nV' τ ρ f)
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 z h p cn nV' nb tNb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 z h p cn nV nb tNb) pre := by
  unfold sr2lnkrtTuAsTLFsNb at hG ⊢
  refine bldPS_IG_val_congr _ _ _ _ _ _ _ _ (fun i hi => ?_) hG
  exact bldPS_bqs_congr htot hV i (by rw [hnW]; exact hi)

end WbNb

/-! ### Dw `hcells` (generic layout arithmetic) -/

theorem bldPS_layDWE (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayDWE B0 z ∧ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuChAE B0 z := by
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

theorem bldPS_hcells {PB D B0 P0 FR mo kOff G Nc : ℕ} {z : Sr2lnkrtTuSz}
    (hEPB : sr2lnkrtTuChAE B0 z ≤ PB) (hP0 : PB + D ≤ P0) (hFR : FR + Nc ≤ B0) :
    ∀ x, Sr2lnkrtTuChADwCells P0 mo kOff G FR Nc x →
      sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧
        (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x) := by
  obtain ⟨l1, l2⟩ := bldPS_layDWE B0 z
  intro x hx
  unfold sr2lnkrtTuXzO
  rcases hx with h | h | h | h | h | ⟨g, _, h⟩ | ⟨i, hi, h⟩ <;> subst h <;> omega

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-! ### Design equations and placements -/

theorem bldPS_fxE (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl) :
    (A.sp I.nl).fx.mkx = sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L)
        sr2lnkrtTuLayK ∧
    (A.sp I.nl).fx.mkt = sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) sr2lnkrtTuLayK ∧
    sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK (A.sp I.nl).fx.dwe = bldPS_dwE L nc om sr2lnkrtTuLayK (sr2lnkrmM L.nb) := by
  rw [hAsp]
  exact ⟨rfl, rfl, rfl⟩

/-- Placement of front index `i` on the real program. -/
theorem bldPS_plIdx (H : I.Ok) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE}
    (hs : (sr2lnkrtTuAsHFrontShs (A.sp I.nl).fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e) :
    e ∈ Tl.Ds ∧ ∃ fp q iDiv iPow iLog, BldRXPlP I.P (I.hT + 4 + 3 * i) hl e fp q iDiv iPow iLog := by
  have hpl := bldG_place H
  have hnl : I.nl = (A.sp I.nl).nl := (bldRA2_hnl hAsp).symm
  have N := bldRPG_num H Tl hNe TF (nE := nE)
  have he : e ∈ Tl.Ds := GDes.hDs I.nl i hi (by rw [← hAD I.nl]; exact hs)
  exact ⟨he, bldRX_place N (A.sp I.nl) I.hT hnl hpl.1 (F := sr2lnkrtTuAsTP15FBody I.hT)
    (B := sr2lnkrtTuAsTP15BBody I.hT) (fun j hj => hpl.2 j hj) i hi hs he⟩

variable {B0 P0 FR PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ}

theorem bldPS_plMkx_ex (H : I.Ok) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) :
    sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length) ∈ Tl.Ds ∧
    ∃ fp q iDiv iPow iLog, BldRXPlP I.P (I.hT + 4 + 3 * 17) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrtTuChAMkxB (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length)) fp q iDiv iPow iLog := by
  rw [sr2lnkrtTuHvL_len]
  exact bldPS_plIdx H Tl hNe TF hAsp hAD GDes 17 (by norm_num) (by rw [← (bldPS_fxE (I := I) hAsp).1]; rfl)

theorem bldPS_plMkt_ex (H : I.Ok) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) :
    sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length) ∈ Tl.Ds ∧
    ∃ fp q iDiv iPow iLog, BldRXPlP I.P (I.hT + 4 + 3 * 18) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrtTuChAMktB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length)) fp q iDiv iPow iLog := by
  rw [sr2lnkrtTuHvL_len]
  exact bldPS_plIdx H Tl hNe TF hAsp hAD GDes 18 (by norm_num) (by rw [← (bldPS_fxE (I := I) hAsp).2.1]; rfl)

/-- **The Dw `Pr`** (placement + depth). -/
theorem bldPS_PrDw (H : I.Ok) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) {nF : ℕ} :
    ∃ fp q iDiv iPow iLog,
      BldRXPlP I.P (I.hT + 4 + 3 * 14) (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length
        (bldPS_dwE L nc om (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrmM L.nb))
        fp q iDiv iPow iLog ∧
      3 + sr2lnkrexDep (bldPS_dwE L nc om (sr2lnkrtTuHvL (bldPS_hd I nE B0 P0 FR nF PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length (sr2lnkrmM L.nb)) ≤ I.RPGBnd := by
  rw [sr2lnkrtTuHvL_len]
  obtain ⟨he, fp, q, iDiv, iPow, iLog, hP⟩ := bldPS_plIdx H Tl hNe TF hAsp hAD GDes 14 (by norm_num)
    (hl := sr2lnkrtTuLayK) (e := bldPS_dwE L nc om sr2lnkrtTuLayK (sr2lnkrmM L.nb))
    (by rw [← (bldPS_fxE (I := I) hAsp).2.2]; rfl)
  exact ⟨fp, q, iDiv, iPow, iLog, hP, bldRPG_staticDepth I ((Tl.hDs _ he).trans hNe)⟩

/-! ### Dw `hval` and `hcells` on the real run -/

/-- **Dw `hval`** on the real donor table (`finishTm .. dweV = TQwe ..`). -/
theorem bldPS_hval (U : I.EdgeData μ' CLS nE nT) {Q : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ} {nw nn : ℕ}
    (hdw : Q.dweV qf = (finishTm U nw nn).dweV qf) (ℓ : ℕ) :
    ∀ i < (I.shape nE).nE * (I.shape nE).nW, Q.dweV qf i = sr2lnkrtTuNxDwV (sr2lnkrfTab L nc om)
      (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) ℓ)
      I.steps I.geo.Kc (fun g => I.geo.ks g) (fun i => Sr2lnkdSplit.dig I.φ i) (I.split.nTag I.steps) (I.split.nFam I.steps)
      (I.split.nBlk I.steps)
      (rqVf U (i / (I.shape nE).nW)) (rqA1 U (i / (I.shape nE).nW)) (i % (I.shape nE).nW) := by
  intro i hi
  have hnW : (I.shape nE).nW = 3 * I.split.nBlk I.steps := rfl
  have hnE : (I.shape nE).nE = nE := rfl
  rw [hdw]
  show sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (i / (3 * I.split.nBlk I.steps))
      (i % (3 * I.split.nBlk I.steps)) = _
  rw [hnW] at hi ⊢
  rw [hnE] at hi
  have hpos : 0 < 3 * I.split.nBlk I.steps := by
    rcases Nat.eq_zero_or_pos (3 * I.split.nBlk I.steps) with h | h
    · rw [h] at hi; simp at hi
    · exact h
  have he : i / (3 * I.split.nBlk I.steps) < U.lst.length := by
    rw [U.hlen]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hx : U.lst[i / (3 * I.split.nBlk I.steps)]? = some (U.lst[i / (3 * I.split.nBlk I.steps)]) :=
    List.getElem?_eq_getElem he
  have hj : i % (3 * I.split.nBlk I.steps) / 3 < I.split.nBlk I.steps := by
    have := Nat.mod_lt i hpos; omega
  have hv : rqVf U (i / (3 * I.split.nBlk I.steps)) = (U.lst[i / (3 * I.split.nBlk I.steps)]).1.val := by
    unfold rqVf; rw [hx]; rfl
  have ha : rqA1 U (i / (3 * I.split.nBlk I.steps)) = ((I.fam.pv I.π) (U.lst[i / (3 * I.split.nBlk I.steps)]).2.1).val := by
    unfold rqA1; rw [hx]; rfl
  unfold sr2lnkrtTuAsTQwe
  rw [hx]
  dsimp only
  rw [if_pos hj, hv, ha]
  show _ = sr2lnkrtEdW5V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have h := sr2lnkrfd_hw5 hk hL nc om η I.N I.es (t := I.steps) (Kc := I.geo.Kc) (nT := I.split.nTag I.steps)
    (nF := I.split.nFam I.steps) (nB := I.split.nBlk I.steps) (ks := fun g => I.geo.ks g)
    (dg := fun i => Sr2lnkdSplit.dig I.φ i) rfl rfl rfl rfl rfl rfl I.φ (fun _ => rfl)
    (U.lst[i / (3 * I.split.nBlk I.steps)]).1.val ((I.fam.pv I.π) (U.lst[i / (3 * I.split.nBlk I.steps)]).2.1).val
    (k := i % (3 * I.split.nBlk I.steps) % 3) hj (Nat.mod_lt _ (by norm_num))
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) = L.nb := sr2lnks_G _ _ _ _ _ _
  rw [hGe]
  exact h.symm

/-- **Dw `hcells`** at the real layout (`P0 := RPGPh`, `PB := I.PB`, `D := RPGBnd`, `FR := I.FR`, `B0 := I.B0`). -/
theorem bldPS_hcellsR (H : I.Ok) (hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB) (mo kOff G : ℕ) :
    ∀ x, Sr2lnkrtTuChADwCells I.RPGPh mo kOff G I.FR
      (I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps)) x →
      sr2lnkrtTuXzO I.PB I.RPGBnd x ∧ (x < I.B0 ∨ I.B0 + sr2lnkrtTuLayK ≤ x) ∧
        (x < sr2lnkrtTuLayDWE I.B0 (I.shape nE) ∨ sr2lnkrtTuLayDWE I.B0 (I.shape nE) + (I.shape nE).nE * (I.shape nE).nW ≤ x) := by
  have hfr := H.hfr
  rw [bldRM_nd] at hfr
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  exact bldPS_hcells hEPB (le_refl _) (by omega)

/-! ### The three records on the real run -/

variable {lim : Limits} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau qf : ℕ → ℕ} {dg : ℕ → ℕ} {Dm : ℕ}

/-- **Mkx record, real run** (placement constructed). -/
def bldPS_KMkx_run (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) {ks : ℕ → ℕ} {PB D' : ℕ}
    (hQ : Q.tMkx = fin2_tMkx (hk := hk) (hL := hL) (om := om) I) :
    Sr2lnkrtTuAsASMBldRYMkxR hk hL nc om η I.N I.es I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR PB D' (I.shape nE) Tl.Ds ex lim I.P d E μ0 hb
      (I.hT + 4 + 3 * 17) Q tau qf (sr2lnkrtTuAsASMΛt L) ks dg Dm :=
  bldPS_KMkx (om := om) H hnc hη (bldRX_pl (bldPS_plMkx_ex (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H Tl hNe TF hAsp hAD GDes).2)
    (bldPS_plMkx_ex (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H Tl hNe TF hAsp hAD GDes).1 hQ

/-- **Mkt record, real run** (placement constructed). -/
def bldPS_KMkt_run (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) {PB D' : ℕ}
    (hQ : Q.tMkt = fin2_tMkt I) :
    Sr2lnkrtTuAsASMBldRYMktR hk hL nc om η I.N I.es I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR PB D' (I.shape nE) Tl.Ds ex lim I.P d E μ0 hb
      (I.hT + 4 + 3 * 18) Q tau qf (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) dg Dm :=
  bldPS_KMkt (om := om) H hnc hη (bldRX_pl (bldPS_plMkt_ex (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H Tl hNe TF hAsp hAD GDes).2)
    (bldPS_plMkt_ex (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H Tl hNe TF hAsp hAD GDes).1 hQ

/-- **Dw record, real run**: `Pr hcells hval` constructed (`mo := rmM L.nb`, `nT' := nTag`, `dg := dig I.φ`, `nF := nFam`, `P0 := RPGPh`,
`PB := I.PB`, `D := RPGBnd`, `B0 := I.B0`, `FR := I.FR`). Remaining inputs: `Wm`, `hmem4`, `hdw` (`rfl` on the real `Dt`), `hQ`. -/
def bldPS_KDw_run (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) (Wm : ℕ) {nw nn : ℕ}
    (hmem4 : ∀ μ, Sr2lnkrtTuExt I.PB I.RPGBnd I.B0 E μ0 μ → Sr2lnkrtTuNxDwH lim.word lim.space I.PB I.RPGBnd μ (sr2lnkrfTab L nc om)
      (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) (3 + (sr2lnkrtTuHvL (bldPS_hd I nE I.B0 I.RPGPh I.FR (I.split.nFam I.steps) PV PA SL AO nPv EDGE POOL numR ex) 0 0 0).length + 5))
      (sr2lnkrmM L.nb) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps)
      (fun g => I.geo.ks g) (fun i => Sr2lnkdSplit.dig I.φ i)
      (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkreWm L nc) (I.lim.space + 4000 * I.Zfront) (fin2_DmDw I) Wm
      (sr2lnkreTbR L nc))
    (hdw : Q.dweV qf = (finishTm U nw nn).dweV qf)
    (hQ : Q.tDw = fin2_tDw I nE CLS) :
    Sr2lnkrtTuAsASMBldRQDweR I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
      (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR I.PB I.RPGBnd (I.shape nE) Tl.Ds ex lim I.P d E μ0 hb
      (I.hT + 4 + 3 * 14) Q tau qf
      (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) :=
  bldPS_KDw (om := om) H hnc hη S0 U (sr2lnkrmM L.nb) (I.split.nTag I.steps) (fun i => Sr2lnkdSplit.dig I.φ i) Wm
    (bldPS_PrDw (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H Tl hNe TF hAsp hAD GDes)
    (bldPS_hcellsR (om := om) H (bldRPG_num H Tl hNe TF (nE := nE)).hEPB _ _ _)
    hmem4 (bldPS_hval U hdw _) hQ

/-- The real decoder tables (`rfl`): `wV`/`nV` of the canonical `Q0d` are the guarded lab tables `TLDwr`/`TLDnr`, independent of `qf`. -/
theorem bldPS_wV_real {numR numI numJ w nPv : ℕ}
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η I.N I.es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η I.N I.es))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (lst : List (Sr2lcEdge numR numJ nPv)) (nP : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (qf : ℕ → ℕ) :
    (bldG_Q0d I (sr2lnkrtTuAsASMBldH_Q0d hk hL nc om η I.N I.es φ inst π F lst nP tm) sz).wV qf =
      (fun τ ρ j => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η I.N I.es) (sr2lnksT L nc η I.N I.es)
        (sr2lnkrtTuAsASMBldH_fp hk hL nc om η I.N I.es φ) ((sr2lnkreZ hk hL nc om η I.N I.es).nBlk (sr2lnksT L nc η I.N I.es))
        (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es φ inst π F τ) τ ρ j) ∧
    (bldG_Q0d I (sr2lnkrtTuAsASMBldH_Q0d hk hL nc om η I.N I.es φ inst π F lst nP tm) sz).nV qf =
      fun τ ρ j => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η I.N I.es) (sr2lnksT L nc η I.N I.es)
        (sr2lnkrtTuAsASMBldH_fp hk hL nc om η I.N I.es φ) ((sr2lnkreZ hk hL nc om η I.N I.es).nBlk (sr2lnksT L nc η I.N I.es))
        (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es φ inst π F τ) τ ρ j := ⟨rfl, rfl⟩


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
# BLDPS d: the WB/NB decoder ties IN RANGE on the real run (`ModSr2LayNestedKindRamTuAsASMBldPSd`)

Agent BLDPS, 2026-12-25. New file.

## TABLE
| item | statement | status |
|---|---|---|
| `bldPS_wb_IG_real`, `bldPS_nb_IG_real` | drop-in for the `rw [K.htie0]` step of `BldK_h16/h17`: `ChAIG (TLFsWb .. (WbVf ..))` -> `ChAIG (TLFsWb ..
| `bldPS_wb_sem`, `bldPS_nb_sem` | instance level under `BldRYSem` (`bldRY_semI` produces it from `BldRYTies`): for `τ < m`, every `ρ`, `j < 3 nBlk`, `TLDwr .. τ ρ j = WbVf (BldA.Wn) (decide (TLBBv = 1)) (mT BldA.sg ..) (mE ..) (mP ..) wd τ ρ j` when `wd τ i = TQwe ..
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light Finset

theorem bldPS_nxWbV_congr {Wn r ρ M : ℕ} {sR sZ sR' sZ' : ℕ → Bool} {db : ℕ → ℕ} (hM : (r + 1) * Wn ≤ M)
    (hR : ∀ p < M, sR p = sR' p) (hZ : ∀ p < M, sZ p = sZ' p) :
    sr2lnkrtTuNxWbV Wn r ρ sR sZ db = sr2lnkrtTuNxWbV Wn r ρ sR' sZ' db := by
  unfold sr2lnkrtTuNxWbV
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have hp : r * Wn + i < M := by
    have : r * Wn + i < (r + 1) * Wn := by rw [Nat.add_mul, one_mul]; omega
    omega
  unfold sr2lnkrtTuNxWbB
  have hf : (range (r * Wn + i)).filter (fun q => sR q) = (range (r * Wn + i)).filter (fun q => sR' q) :=
    Finset.filter_congr (fun q hq => by rw [hR q (lt_trans (Finset.mem_range.1 hq) hp)])
  rw [hR _ hp, hZ _ hp, hf]

section Gen
variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv)

theorem bldPS_cell_pos {s g c k Wn : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) (hWn : Wn = Γ.nktW) :
    (3 * Z.bIx s g c + k + 1) * Wn ≤ Γ.nktNPos t := by
  obtain ⟨h1, _, _⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := Z) hs hg hc hk
  have hB : Z.nBlk t = t * sr2lnklG ent * Γ.Kc := rfl
  unfold Sr2lnklGeo.nktNPos
  rw [hWn]
  have : 3 * Z.bIx s g c + k + 1 ≤ t * sr2lnklG ent * Γ.Kc * 3 := by rw [hB] at h1; omega
  exact Nat.mul_le_mul_right _ this

/-- **WB cell** with masks controlled only below `nktNPos`. -/
theorem bldPS_wb_cell (x : Sr2lcEdge numR numJ nPv) {tr : ℕ → Bool × ℕ × ℕ × ℕ} {bb : ℕ → Bool}
    {T E Pm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ} {Wn τ ρ s g c k : ℕ} (hWn : Wn = Γ.nktW)
    (hTr : tr τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x)
    (hb : bb τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) s g c k)
    (hQm : ∀ p < Γ.nktNPos t, (if bb τ then E τ p else T τ p) =
      decide (p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1))
    (hPm : ∀ p < Γ.nktNPos t, Pm τ p = decide (p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1))
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuWbVf Wn bb T E Pm wd τ ρ (3 * Z.bIx s g c + k) =
      sr2lnkrtTuAsTLDwr Z t fp (Z.nBlk t) tr τ ρ (3 * Z.bIx s g c + k) := by
  set κ := (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1
  set l := (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1
  have e : sr2lnkrtTuWbVf Wn bb T E Pm wd τ ρ (3 * Z.bIx s g c + k) =
      sr2lnkrtTuWbVf Wn bb (fun _ p => decide (p ∈ Γ.nktTgt fp t κ)) (fun _ p => decide (p ∈ (sr2lnktYOf Z t fp).env κ))
        (fun _ p => decide (p ∈ Γ.nktTgt fp t l)) wd τ ρ (3 * Z.bIx s g c + k) := by
    unfold sr2lnkrtTuWbVf
    have hM := bldPS_cell_pos Z t hs hg hc hk hWn
    refine bldPS_nxWbV_congr hM (fun p hp => ?_) (fun p hp => ?_)
    · unfold sr2lnkrtTuWbIR
      have h1 := hQm p hp
      have h2 := hPm p hp
      rw [h1, h2]
      cases bb τ <;> simp [sr2lnktQ]
    · unfold sr2lnkrtTuWbIZ
      have h1 := hQm p hp
      have h2 := hPm p hp
      rw [h1, h2]
      cases bb τ <;> simp [sr2lnktQ]
  rw [e]
  exact sr2lnkrtTuAsTLF_wbVf_wr Z t fp π x hWn hTr hb hwd
    (fun p => by cases bb τ <;> simp [sr2lnktQ] <;> exact Iff.rfl) (fun p => by simp <;> exact Iff.rfl) hs hg hc hk

/-- **NB cell**. -/
theorem bldPS_nb_cell (x : Sr2lcEdge numR numJ nPv) {tr : ℕ → Bool × ℕ × ℕ × ℕ} {bb : ℕ → Bool}
    {T E Pm Rm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ} {Wn τ nm s g c k : ℕ} (hWn : Wn = Γ.nktW)
    (hTr : tr τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x)
    (hb : bb τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) s g c k)
    (hQm : ∀ p < Γ.nktNPos t, (if bb τ then E τ p else T τ p) =
      decide (p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1))
    (hPm : ∀ p < Γ.nktNPos t, Pm τ p = decide (p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1))
    (hRm : ∀ p < Γ.nktNPos t, Rm τ p = decide (p ∈ Γ.nktReal t))
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuNbVf Wn bb T E Pm Rm wd τ nm (3 * Z.bIx s g c + k) =
      sr2lnkrtTuAsTLDnr Z t fp (Z.nBlk t) tr τ nm (3 * Z.bIx s g c + k) := by
  set κ := (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1
  set l := (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1
  have e : sr2lnkrtTuNbVf Wn bb T E Pm Rm wd τ nm (3 * Z.bIx s g c + k) =
      sr2lnkrtTuNbVf Wn bb (fun _ p => decide (p ∈ Γ.nktTgt fp t κ)) (fun _ p => decide (p ∈ (sr2lnktYOf Z t fp).env κ))
        (fun _ p => decide (p ∈ Γ.nktTgt fp t l)) (fun _ p => decide (p ∈ Γ.nktReal t)) wd τ nm (3 * Z.bIx s g c + k) := by
    unfold sr2lnkrtTuNbVf
    have hM := bldPS_cell_pos Z t hs hg hc hk hWn
    refine bldPS_nxWbV_congr hM (fun p hp => ?_) (fun p hp => ?_)
    · unfold sr2lnkrtTuNbIR
      have h1 := hQm p hp
      have h2 := hPm p hp
      have h3 := hRm p hp
      rw [h1, h2, h3]
      cases bb τ <;> simp [sr2lnktQ]
    · unfold sr2lnkrtTuNbIZ
      have h1 := hQm p hp
      have h2 := hPm p hp
      rw [h1, h2]
      cases bb τ <;> simp [sr2lnktQ]
  rw [e]
  exact sr2lnkrtTuAsTLF_nbVf_nr Z t fp π x hWn hTr hb hwd
    (fun p => by cases bb τ <;> simp [sr2lnktQ] <;> exact Iff.rfl) (fun p => by simp <;> exact Iff.rfl) (fun p => by simp) hs hg hc hk

end Gen

section Sem
variable {SS : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK SS L}
  {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {pIn pOut nP t : ℕ} {rad : ℕ}
  {φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {h : Sr2lnkrtTuHv} {m : ℕ} {FI : Sr2lnkrexrF} {wm : ℕ}

theorem bldPS_sem_common (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m) :
    ∃ x, lst[qf τ]? = some x ∧
      sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ = sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x ∧
      decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x).1 ∧
      (∀ p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t,
        (if decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) then
          bldRX_mE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p
        else bldRX_mT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf) τ p) =
          decide (p ∈ sr2lnktQ (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) (decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1))
            (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x).2.2.1)) ∧
      (∀ p < (sr2lnkreΓ hk hL nc om η N es).nktNPos t,
        bldRX_mP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf) τ p =
          decide (p ∈ (sr2lnkreΓ hk hL nc om η N es).nktTgt ((sr2lnkreZ hk hL nc om η N es).fp t φ) t (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x).2.1)) := by
  obtain ⟨x, hxl, hxe, het⟩ := S.hrep τ hτ
  have hTr : sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ = sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x := by
    rw [← het]; exact sr2lnkrtTuAsASMT6_tr_etup (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F pIn pOut nP hxe
  have hb : decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1) = (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x).1 :=
    (bldRY_bv S hτ).trans (sr2lnkrtTuAsASMT6_bits (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf pIn pOut nP hxe het.symm 0).1
  refine ⟨x, hxl, hTr, hb, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨_, hsT, hsE, _⟩ := sr2lnkrtTuAsASMT6_bits (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf pIn pOut nP hxe het.symm p
    have dT := sr2lnkrtTuAsASMT6_dec_ind (bldRY_vT S hτ hp)
    have dE := sr2lnkrtTuAsASMT6_dec_ind (bldRY_vE S hτ hp)
    simp only [bldRX_mT, bldRX_mE]
    rw [dT, dE, hb, hsT, hsE]
    cases (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) π x).1 <;> simp [sr2lnktQ]
  · obtain ⟨_, _, _, hsP⟩ := sr2lnkrtTuAsASMT6_bits (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) inst π F lst qf pIn pOut nP hxe het.symm p
    have dP := sr2lnkrtTuAsASMT6_dec_ind (bldRY_vP S hτ hp)
    simp only [bldRX_mP]
    rw [dP, hsP]

theorem bldPS_GK_pos {j : ℕ} (hj : j < 3 * (sr2lnkreZ hk hL nc om η N es).nBlk t) :
    0 < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) ∧ 0 < (sr2lnkreΓ hk hL nc om η N es).Kc := by
  have hB : (sr2lnkreZ hk hL nc om η N es).nBlk t = t * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) * (sr2lnkreΓ hk hL nc om η N es).Kc := rfl
  have h0 : 0 < t * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) * (sr2lnkreΓ hk hL nc om η N es).Kc := by omega
  exact ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0), Nat.pos_of_mul_pos_left h0⟩

/-- **WB decoder tie in range** (instance level, under `BldRYSem`). -/
theorem bldPS_wb_sem (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m)
    {wd : ℕ → ℕ → ℕ} (hwd : ∀ i < 3 * (sr2lnkreZ hk hL nc om η N es).nBlk t, wd τ i = sr2lnkrtTuAsTQwe (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) π lst (qf τ) i)
    (ρ : ℕ) {j : ℕ} (hj : j < 3 * (sr2lnkreZ hk hL nc om η N es).nBlk t) :
    sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) ((sr2lnkreZ hk hL nc om η N es).nBlk t) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ) τ ρ j =
      sr2lnkrtTuWbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1))
        (bldRX_mT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf))
        wd τ ρ j := by
  obtain ⟨x, hxl, hTr, hb, hQm, hPm⟩ := bldPS_sem_common S hτ
  have hGK := bldPS_GK_pos hj
  have e3 : j = 3 * (j / 3) + j % 3 := by omega
  rw [e3]
  symm
  refine sr2lnkrtTuAsTLF_cells (sr2lnkreZ hk hL nc om η N es) t hGK.1 hGK.2
    (X := fun j => sr2lnkrtTuWbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1))
        (bldRX_mT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf))
        wd τ ρ j)
    (Y := fun j => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) ((sr2lnkreZ hk hL nc om η N es).nBlk t) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ) τ ρ j)
    ?_ (by omega) (Nat.mod_lt _ (by norm_num))
  intro s hs g hg c hc k hk3
  refine bldPS_wb_cell (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) π x (by unfold Sr2lnkrtTuAsBldA.Wn; exact S.hWn) hTr hb ?_ hQm hPm hs hg hc hk3
  intro s hs g hg c hc k hk3
  obtain ⟨h1, _, _⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := (sr2lnkreZ hk hL nc om η N es)) hs hg hc hk3
  rw [hwd _ (by omega)]
  exact sr2lnkrtTuAsTQ_we_blk (Z := (sr2lnkreZ hk hL nc om η N es)) (fp := ((sr2lnkreZ hk hL nc om η N es).fp t φ)) hxl hs hg hc hk3

/-- **NB decoder tie in range** (instance level, under `BldRYSem`). -/
theorem bldPS_nb_sem (S : BldRYSem hk hL nc om η N es inst π F lst qf pIn pOut nP t φ Λ ks dg h m FI wm) {τ : ℕ} (hτ : τ < m)
    {wd : ℕ → ℕ → ℕ} (hwd : ∀ i < 3 * (sr2lnkreZ hk hL nc om η N es).nBlk t, wd τ i = sr2lnkrtTuAsTQwe (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) π lst (qf τ) i)
    (ρ : ℕ) {j : ℕ} (hj : j < 3 * (sr2lnkreZ hk hL nc om η N es).nBlk t) :
    sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) ((sr2lnkreZ hk hL nc om η N es).nBlk t) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ) τ ρ j =
      sr2lnkrtTuNbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1))
        (bldRX_mT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf))
        (bldRX_mR (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2))
        wd τ ρ j := by
  obtain ⟨x, hxl, hTr, hb, hQm, hPm⟩ := bldPS_sem_common S hτ
  have hGK := bldPS_GK_pos hj
  have e3 : j = 3 * (j / 3) + j % 3 := by omega
  rw [e3]
  symm
  refine sr2lnkrtTuAsTLF_cells (sr2lnkreZ hk hL nc om η N es) t hGK.1 hGK.2
    (X := fun j => sr2lnkrtTuNbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) t π lst qf τ = 1))
        (bldRX_mT (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) t lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mE (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) t lst qf))
        (bldRX_mP (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks dg h (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) t π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) t π lst qf))
        (bldRX_mR (Sr2lnkrtTuAsBldA.sg L nc om) Λ ks h (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2))
        wd τ ρ j)
    (Y := fun j => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) ((sr2lnkreZ hk hL nc om η N es).nBlk t) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ)) inst π F τ) τ ρ j)
    ?_ (by omega) (Nat.mod_lt _ (by norm_num))
  intro s hs g hg c hc k hk3
  refine bldPS_nb_cell (sr2lnkreZ hk hL nc om η N es) t ((sr2lnkreZ hk hL nc om η N es).fp t φ) π x (by unfold Sr2lnkrtTuAsBldA.Wn; exact S.hWn) hTr hb ?_ hQm hPm
    (fun p hp => bldRY_Rv S hp) hs hg hc hk3
  intro s hs g hg c hc k hk3
  obtain ⟨h1, _, _⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := (sr2lnkreZ hk hL nc om η N es)) hs hg hc hk3
  rw [hwd _ (by omega)]
  exact sr2lnkrtTuAsTQ_we_blk (Z := (sr2lnkreZ hk hL nc om η N es)) (fp := ((sr2lnkreZ hk hL nc om η N es).fp t φ)) hxl hs hg hc hk3

end Sem

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {Dt : Sr2lnkrtTuAsASMBldBData} {U : I.EdgeData μ' CLS nE nT} {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
  {e : I.fam.nPv = I.PA}

theorem bldPS_dw_row {nw nn : ℕ} {qf : ℕ → ℕ} (hdw : Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf) (τ : ℕ) :
    ∀ i < 3 * I.split.nBlk I.steps, Dt.Q0d.dweV qf (qf τ * (I.shape nE).nW + i) =
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (qf τ) i := by
  intro i hi
  have hnW : (I.shape nE).nW = 3 * I.split.nBlk I.steps := rfl
  rw [hdw, hnW]
  show sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst
    ((qf τ * (3 * I.split.nBlk I.steps) + i) / (3 * I.split.nBlk I.steps)) ((qf τ * (3 * I.split.nBlk I.steps) + i) % (3 * I.split.nBlk I.steps)) = _
  have hp : 0 < 3 * I.split.nBlk I.steps := by omega
  have h1 : (qf τ * (3 * I.split.nBlk I.steps) + i) / (3 * I.split.nBlk I.steps) = qf τ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]
  have h2 : (qf τ * (3 * I.split.nBlk I.steps) + i) % (3 * I.split.nBlk I.steps) = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

theorem bldPS_trCast (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) (qf : ℕ → ℕ) :
    Dt.Q0d.wV qf = (fun τ ρ j => sr2lnkrtTuAsTLDwr I.split I.steps (I.split.fp I.steps I.φ) (I.split.nBlk I.steps)
      (fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ))
        I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ) τ ρ j) ∧
    Dt.Q0d.nV qf = (fun τ ρ j => sr2lnkrtTuAsTLDnr I.split I.steps (I.split.fp I.steps I.φ) (I.split.nBlk I.steps)
      (fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ))
        I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ) τ ρ j) := by
  have cc := (sr2lnkrtTuAsASMBldH_cast (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es) e I.φ
    I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.nP).2.2.2
  have hf := funext cc
  rw [hQc]
  show (fun τ ρ j => sr2lnkrtTuAsTLDwr _ _ _ _ (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) τ) τ ρ j) = _ ∧
    (fun τ ρ j => sr2lnkrtTuAsTLDnr _ _ _ _ (fun τ => sr2lnkrtTuAsASMBldH_tr hk hL nc om η I.N I.es I.φ I.inst (bldH_pi I e) (bldH_F I e) τ) τ ρ j) = _
  unfold bldH_pi bldH_F
  rw [hf]
  exact ⟨rfl, rfl⟩

/-- **WB in-range tie on the real run** (masks at any `bldRY_sg L nc om n`, e.g. `Rc.sg = fin2_sg I`). This is exactly the `hV` of
`bldPS_wb_weak` with `wV' := WbVf ..` of `BldRXKWbR.htie0`. Inputs: `BldRYTies I Dt` (as for `bldRY_hcr`), `hQc`, the donor table `hdw`. -/
theorem bldPS_wb_real (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf) (n : BldRYNum) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf), ∀ τ < (I.shape nE).nT, ∀ ρ, ∀ j < (I.shape nE).nW,
      Dt.Q0d.wV qf τ ρ j = sr2lnkrtTuWbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (Dt.Q0d.bv qf τ = 1))
        (bldRX_mT (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf))
        (bldRX_mE (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.κv qf))
        (bldRX_mP (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf))
        (fun τ i => Dt.Q0d.dweV qf (qf τ * (I.shape nE).nW + i)) τ ρ j := by
  intro qf hv τ hτ ρ j hj
  have Sm := bldRY_semI T U hv
  have hx : Dt.Q0d.xv qf = sr2lnkrtTuAsTLBXv I.split I.steps U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).1
  have hκ : Dt.Q0d.κv qf = sr2lnkrtTuAsTLBKv I.split I.steps U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.1
  have hb : Dt.Q0d.bv qf = sr2lnkrtTuAsTLBBv I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.1
  have hl : Dt.Q0d.lv qf = sr2lnkrtTuAsTLBLv I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.2.1
  have h1 : Dt.Q0d.k1 qf = sr2lnkrtTuAsTLBK1 I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.2.2
  rw [(bldPS_trCast hQc qf).1, hx, hκ, hb, hl, h1]
  exact bldPS_wb_sem Sm hτ (fun i hi => bldPS_dw_row (hdw qf) τ i hi) ρ hj

/-- **NB in-range tie on the real run**. -/
theorem bldPS_nb_real (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf) (n : BldRYNum) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf), ∀ τ < (I.shape nE).nT, ∀ ρ, ∀ j < (I.shape nE).nW,
      Dt.Q0d.nV qf τ ρ j = sr2lnkrtTuNbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (Dt.Q0d.bv qf τ = 1))
        (bldRX_mT (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf))
        (bldRX_mE (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.κv qf))
        (bldRX_mP (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf))
        (bldRX_mR (bldRY_sg L nc om n) Dt.Λ Dt.ks (rkH I nE CLS) (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
          (Sr2lnkrtTuAsBldA.wr L nc 2))
        (fun τ i => Dt.Q0d.dweV qf (qf τ * (I.shape nE).nW + i)) τ ρ j := by
  intro qf hv τ hτ ρ j hj
  have Sm := bldRY_semI T U hv
  have hx : Dt.Q0d.xv qf = sr2lnkrtTuAsTLBXv I.split I.steps U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).1
  have hκ : Dt.Q0d.κv qf = sr2lnkrtTuAsTLBKv I.split I.steps U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.1
  have hb : Dt.Q0d.bv qf = sr2lnkrtTuAsTLBBv I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.1
  have hl : Dt.Q0d.lv qf = sr2lnkrtTuAsTLBLv I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.2.1
  have h1 : Dt.Q0d.k1 qf = sr2lnkrtTuAsTLBK1 I.split I.steps (I.fam.pv I.π) U.lst qf := funext fun τ => (bldRY_dec hQc qf τ).2.2.2.2
  rw [(bldPS_trCast hQc qf).2, hx, hκ, hb, hl, h1]
  exact bldPS_nb_sem Sm hτ (fun i hi => bldPS_dw_row (hdw qf) τ i hi) ρ hj

/-- **Drop-in for the `rw [K.htie0]` step of `BldK_h16`** on the real run: the WB stage hypothesis for the real table `Dt.Q0d.wV qf`
from the one for the builder word `WbVf ..` (what `sr2lnkrtTuAsGXTLF_wbS` proves). -/
theorem bldPS_wb_IG_real (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf) (n : BldRYNum) {qf : ℕ → ℕ}
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab} {p nb tWb : ℕ}
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 (I.shape nE) (rkH I nE CLS) p Dt.Q0d.cr
      (sr2lnkrtTuWbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (Dt.Q0d.bv qf τ = 1))
        (bldRX_mT (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf))
        (bldRX_mE (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.κv qf))
        (bldRX_mP (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf))
        (fun τ i => Dt.Q0d.dweV qf (qf τ * (I.shape nE).nW + i))) nb tWb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 (I.shape nE) (rkH I nE CLS) p Dt.Q0d.cr (Dt.Q0d.wV qf) nb tWb) pre := by
  have htot : (I.shape nE).totW ≤ sr2lnkrtTuXpV Dt.Q0d.cr (fun _ => 1) (rkH I nE CLS).nT := by
    rw [hQc]; exact le_of_eq rfl
  exact bldPS_wb_weak rfl htot (fun τ hτ ρ _ f hf => bldPS_wb_real T hQc hdw n qf hv τ hτ ρ f hf) hG

/-- **Drop-in for the `rw [K.htie0]` step of `BldK_h17`** on the real run. -/
theorem bldPS_nb_IG_real (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf) (n : BldRYNum) {qf : ℕ → ℕ}
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab} {p nb tNb : ℕ}
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 (I.shape nE) (rkH I nE CLS) p Dt.Q0d.cn
      (sr2lnkrtTuNbVf (Sr2lnkrtTuAsBldA.Wn L nc) (fun τ => decide (Dt.Q0d.bv qf τ = 1))
        (bldRX_mT (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.xv qf) (Dt.Q0d.κv qf))
        (bldRX_mE (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.κv qf))
        (bldRX_mP (bldRY_sg L nc om n) Dt.Λ Dt.ks Dt.dg (rkH I nE CLS) (Dt.Q0d.lv qf) (Dt.Q0d.k1 qf))
        (bldRX_mR (bldRY_sg L nc om n) Dt.Λ Dt.ks (rkH I nE CLS) (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1)
          (Sr2lnkrtTuAsBldA.wr L nc 2))
        (fun τ i => Dt.Q0d.dweV qf (qf τ * (I.shape nE).nW + i))) nb tNb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 (I.shape nE) (rkH I nE CLS) p Dt.Q0d.cn (Dt.Q0d.nV qf) nb tNb) pre := by
  have htot : (I.shape nE).totN ≤ sr2lnkrtTuXpV Dt.Q0d.cn (fun _ => 1) (rkH I nE CLS).nT := by
    rw [hQc]; exact le_of_eq rfl
  exact bldPS_nb_weak rfl htot (fun τ hτ ρ _ f hf => bldPS_nb_real T hQc hdw n qf hv τ hτ ρ f hf) hG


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


/-! # BLDPS e: the Dw `hmem4 : NxDwH ..` on the real run, the concrete `Wm` (`ModSr2LayNestedKindRamTuAsASMBldPSe`)

## TABLE
| name | content | status |
|---|---|---|
| `bldPS_DwWm I` | the concrete Dw word bound `Wm := TbW + 2 PkX` (the plan's `Wm_pl`, Fin2b) | DEF |
Main approved weakening it in
TuNxD to `t + Kc + nT + nF + nB <= M` (all `sr2lnkrtTuNx_dw` uses); that is `bldPS_dw_bdWeak`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The word / `M` bounds of the Dw stage from atoms `<= Y`. -/
theorem bldPS_dw_arith {t Kc G nB nT nF X wm lA lT lF lH lV lWF lWO pA pT pF pV Y : ℕ}
    (hnB : t * G * Kc = nB) (hKc : 1 ≤ Kc) (hY : 1 ≤ Y) (ht : t ≤ Y) (hK : Kc ≤ Y) (hG : G ≤ Y)
    (hB : nB ≤ Y) (hT : nT ≤ Y) (hF : nF ≤ Y) (hX : X ≤ Y) (hw : wm ≤ Y) (h2 : 2 ^ wm ≤ Y)
    (hlA : lA ≤ 5 * Y) (hlT : lT ≤ 5 * Y) (hlF : lF ≤ 5 * Y) (hlH : lH ≤ 5 * Y) (hlV : lV ≤ 5 * Y)
    (hlWF : lWF ≤ 5 * Y) (hlWO : lWO ≤ 5 * Y)
    (hpA : pA ≤ Y) (hpT : pT ≤ Y) (hpF : pF ≤ Y) (hpV : pV ≤ Y) (hu : 2 ^ wm * pA ≤ Y) :
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X + lH) ≤ 4000 * Y ∧
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lF wm pA pF X + lH) ≤ 4000 * Y ∧
    sr2lnkrtEdDwB (t * G * Kc * 2) Kc G 2 lV wm t pV X ≤ 4000 * Y ∧
    sr2lnkrtEdDwB (t * G * Kc * 5) Kc G 5 lA wm t pA X ≤ 4000 * Y ∧
    pV + 2 ^ wm * pA + 2 ^ wm + wm + lWF + G + 2 ≤ 4000 * Y ∧
    pV + 2 ^ wm * pA + 2 ^ wm + wm + lWO + G + 2 ≤ 4000 * Y ∧
    t + Kc + nT + nF + nB ≤ 4000 * Y ∧ nT + nF + 2 * nB ≤ 4000 * Y ∧ 3 * nB + 8 ≤ 4000 * Y ∧
    X ≤ 4000 * Y ∧ 6 * G + 6 + (39 + G) ≤ 4000 * Y := by
  have hd : t * G ≤ nB := by
    rw [← hnB]; calc t * G = t * G * 1 := by ring
      _ ≤ t * G * Kc := Nat.mul_le_mul_left _ hKc
  unfold sr2lnkrtEdStM sr2lnkrtEdDwB sr2lnkrexrB
  rw [hnB]
  generalize 2 ^ wm * pA = u at *
  generalize 2 ^ wm = a at *
  generalize t * G = d at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The concrete Dw word bound `Wm := TbW + 2 PkX` (the plan's `Wm_pl`). -/
def bldPS_DwWm (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η I.N

/-- The atoms of the real run are `<= M0 = N^TSK`. -/
theorem bldPS_dw_atoms (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    1 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧ I.geo.Kc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    L.nb ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.split.nBlk I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.split.nTag I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.split.nFam I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    sr2lnkreWm L nc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    2 ^ sr2lnkreWm L nc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    2 ^ sr2lnkreWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤
      I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod +
      2 ^ sr2lnkreWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤
      2 * sr2lnkrfdPkX L nc η I.N ∧
    fin2_DmDw I ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have Ks := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have hDm := fin2n_DmDw_le (om := om) H hnc hη
  have hN2 : 2 ≤ I.N := fin2_N2 H hnc
  have hN1 : 1 ≤ I.N := by omega
  set a := I.N ^ sr2lnkrfdPkKa L nc η with ha
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ hN1
  have haX : a ≤ sr2lnkrfdPkX L nc η I.N := by
    unfold sr2lnkrfdPkX; rw [← ha]
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 8 := Nat.pow_le_pow_right ha1 (by norm_num)
  have hK0 : 1 ≤ I.N ^ sr2lnkreK0 L nc η := Nat.one_le_pow _ _ hN1
  have hXX : sr2lnkrfdPkX L nc η I.N ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η :=
    Nat.le_mul_of_pos_right _ hK0
  have hXD : sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η ≤ fin2_DmDw I := by
    unfold fin2_DmDw; exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hY : a ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by omega
  have hww : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := sr2lnkrfdWm_ge nc
  have h2w : 2 ^ sr2lnkreWm L nc ≤ 2 ^ sr2lnkrfdWm L nc := Nat.pow_le_pow_right (by decide) hww
  have hwl : sr2lnkrfdWm L nc < 2 ^ sr2lnkrfdWm L nc := Nat.lt_two_pow_self
  have hKwm := K.hwm
  have hXA := Ks.hXA
  have hu : 2 ^ sr2lnkreWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤
      sr2lnkrfdPkX L nc η I.N :=
    le_trans (Nat.mul_le_mul_right _ h2w) hXA
  have hfV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ a := K.fV
  have hfA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ a := K.fA
  have hfT : ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ a := K.fT
  have hfF : ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ a := K.fF
  have hKt : I.steps ≤ a := K.ht
  have hKK : I.geo.Kc ≤ a := K.hKc
  have hKb : L.nb ≤ a := K.hnb
  have hKB : I.split.nBlk I.steps ≤ a := K.hnB
  have hKT : I.split.nTag I.steps ≤ a := K.hnT
  have hKF : I.split.nFam I.steps ≤ a := K.hnF
  have hKwm' : 2 ^ sr2lnkrfdWm L nc ≤ a := hKwm
  refine ⟨Nat.one_le_pow _ _ hN1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDm⟩
  all_goals first
    | exact le_trans hKt hY | exact le_trans hKK hY | exact le_trans hKb hY | exact le_trans hKB hY
    | exact le_trans hKT hY | exact le_trans hKF hY | exact le_trans hXD hDm
    | exact le_trans (le_trans hfA haX) (le_trans hXX (le_trans hXD hDm))
    | exact le_trans (le_trans hfT haX) (le_trans hXX (le_trans hXD hDm))
    | exact le_trans (le_trans hfF haX) (le_trans hXX (le_trans hXD hDm))
    | exact le_trans (le_trans hfV haX) (le_trans hXX (le_trans hXD hDm))
    | exact le_trans hu (le_trans hXX (le_trans hXD hDm))
    | omega

variable (ℓ : ℕ)

/-- **The Dw-stage `W5B`** at the real tables and numerals. -/
theorem bldPS_dwW5B (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtEdW5B I.lim.word (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) ℓ) I.steps I.geo.Kc
      (fun g => I.geo.ks g) (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkreWm L nc)
      (I.lim.space + 4000 * I.Zfront) (fin2_DmDw I) (bldPS_DwWm I) (sr2lnkreTbR L nc) := by
  obtain ⟨hY1, ht, hK, hG, hB, hT, hF, hX, hw, h2, hpA, hpT, hpF, hpV, hu, hcw, hDm⟩ :=
    bldPS_dw_atoms (om := om) H hnc hη
  set Y := I.N ^ sr2lnkrtTuAsTSK L nc om η with hYdef
  have hKc1 : 1 ≤ I.geo.Kc := sr2lnkre_Kc_pos hk hL nc hnc om hη.le H.hNall.2.1 H.pre.dom
  have hZ : Y ≤ I.Zfront := sr2lnkrtTuAsB4_le hY1 le_rfl
  have hMW := H.front_word
  have hG' : I.split.nBlk I.steps = I.steps * L.nb * I.geo.Kc := by
    have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
    change I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc = _
    rw [hG]
  have hlA : (sr2lnkreFA L nc).wl.length = 5 * L.nb := by simp [sr2lnkreFA]
  have hlT : (sr2lnkreFT L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFT]
  have hlF : (sr2lnkreFF L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFF]
  have hlV : (sr2lnkreFV L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFV]
  have hlH : (sr2lnkreHY L nc).length = 2 * L.nb := by simp [sr2lnkreHY]
  have hlWF : (sr2lnkreWF L nc).length = L.nb := by simp [sr2lnkreWF]
  have hlWO : (sr2lnkreWO L nc).length = L.nb := by simp [sr2lnkreWO]
  have Ar := bldPS_dw_arith (t := I.steps) (Kc := I.geo.Kc) (G := L.nb) (nB := I.split.nBlk I.steps)
    (nT := I.split.nTag I.steps) (nF := I.split.nFam I.steps)
    (X := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (wm := sr2lnkreWm L nc)
    (lA := (sr2lnkreFA L nc).wl.length) (lT := (sr2lnkreFT L nc).wl.length) (lF := (sr2lnkreFF L nc).wl.length)
    (lH := (sr2lnkreHY L nc).length) (lV := (sr2lnkreFV L nc).wl.length) (lWF := (sr2lnkreWF L nc).length)
    (lWO := (sr2lnkreWO L nc).length)
    (pA := ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pT := ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pF := ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pV := ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod) (Y := Y)
    hG'.symm hKc1 hY1 ht hK hG hB hT hF hX hw h2 (by rw [hlA]; omega) (by rw [hlT]; omega) (by rw [hlF]; omega)
    (by rw [hlH]; omega) (by rw [hlV]; omega) (by rw [hlWF]; omega) (by rw [hlWO]; omega) hpA hpT hpF hpV hu
  obtain ⟨-, -, aBV, aBA, aBcF, aBcO, -, -, -, -, aGM⟩ := Ar
  have hW : ∀ x : ℕ, x ≤ 4000 * Y → (x : ℤ) ≤ I.lim.word := fun x hx =>
    le_trans (by exact_mod_cast (show x ≤ I.lim.space + 4000 * I.Zfront by omega)) hMW
  have hTb0 := fin2_TbK0 (om := om) H hnc
  have hTbK := sr2lnkrfdPc_tbK_le L nc om (fin2_DmDw I)
  have hM : sr2lnkreTbK L nc om (fin2_DmDw I) + bldPS_DwWm I ≤ I.lim.space + 4000 * I.Zfront := by
    have hb : (fin2_DmDw I + 1) * sr2lnkreTbK L nc om 0 ≤ (Y + 1) * Y :=
      Nat.mul_le_mul (by omega) (by omega)
    have hX2 : sr2lnkrfdPkX L nc η I.N ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by
      have := fin2_N2 H hnc; omega))) hX
    have hY2 : (Y + 1) * Y ≤ 2 * Y ^ 3 := by
      have : Y * Y ≤ Y ^ 3 := by
        calc Y * Y = Y * Y * 1 := by ring
          _ ≤ Y * Y * Y := Nat.mul_le_mul_left _ hY1
          _ = Y ^ 3 := by ring
      nlinarith
    have hZf : I.Zfront = 4 * Y ^ 3 := rfl
    unfold bldPS_DwWm
    omega
  have B5 := sr2lnkrfd_W5B' (L := L) nc om (W := I.lim.word) (Wm := bldPS_DwWm I) (t := I.steps) (Kc := I.geo.Kc)
    (X := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (M := I.lim.space + 4000 * I.Zfront)
    (Dm := fin2_DmDw I) (ks := fun g => I.geo.ks g) (wm := sr2lnkreWm L nc) le_rfl
    (by unfold bldPS_DwWm; omega) hM hMW
    (hW _ aBV) (hW _ aBA) (hW _ aBcF) (hW _ aBcO) hL.nb_pos
    (by unfold bldPS_DwWm; omega) (fin2n_fdD H hnc hη) (by show 6 * L.nb + 6 + (sr2lnkrmM L.nb + 32) ≤ _; unfold sr2lnkrmM; omega)
  exact ⟨B5.TB, B5.MW, B5.nkV, B5.nkA, B5.wV, B5.wA, B5.wF, B5.wO, B5.BV, B5.BA, B5.BcF, B5.BcO, B5.cwW, B5.fdD,
    B5.G1, B5.GM⟩

/-- The weakened `bd` (`t + Kc + nT + nF + nB <= M`, all the consumer `sr2lnkrtTuNx_dw` uses) holds on the real run. -/
theorem bldPS_dw_bdWeak (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.steps + I.geo.Kc + I.split.nTag I.steps + I.split.nFam I.steps + I.split.nBlk I.steps ≤
      I.lim.space + 4000 * I.Zfront := by
  obtain ⟨hY1, ht, hK, hG, hB, hT, hF, -⟩ := bldPS_dw_atoms (om := om) H hnc hη
  have hZ : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Zfront := sr2lnkrtTuAsB4_le hY1 le_rfl
  omega

/-- **The Dw `hmem4`** on the real run: `NxDwH` at every `Ext` of a class memory `μ1` (`BldLOCMf`), at
`Dm := fin2_DmDw I`, `dg := dig φ`, `Wm := bldPS_DwWm I`. All fields derived. -/
theorem bldPS_hmem4 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT)
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) :
    ∀ μ, Sr2lnkrtTuExt I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 μ →
      Sr2lnkrtTuNxDwH I.lim.word I.lim.space I.PB I.RPGBnd μ (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
        (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) ℓ)
        (sr2lnkrmM L.nb) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nTag I.steps) (I.split.nFam I.steps)
        (I.split.nBlk I.steps) (fun g => I.geo.ks g) (fun i => Sr2lnkdSplit.dig I.φ i)
        (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkreWm L nc) (I.lim.space + 4000 * I.Zfront)
        (fin2_DmDw I) (bldPS_DwWm I) (sr2lnkreTbR L nc) := by
  intro μ hx
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  obtain ⟨hY1, ht, hK, hG, hB, hT, hF, hX, hw, h2, hpA, hpT, hpF, hpV, hu, hcw, hDm⟩ :=
    bldPS_dw_atoms (om := om) H hnc hη
  set Y := I.N ^ sr2lnkrtTuAsTSK L nc om η with hYdef
  have hZ : Y ≤ I.Zfront := sr2lnkrtTuAsB4_le hY1 le_rfl
  have hMW := H.front_word
  have hW : ∀ x : ℕ, x ≤ 4000 * Y → (x : ℤ) ≤ I.lim.word := fun x hx =>
    le_trans (by exact_mod_cast (show x ≤ I.lim.space + 4000 * I.Zfront by omega)) hMW
  have hKc1 : 1 ≤ I.geo.Kc := sr2lnkre_Kc_pos hk hL nc hnc om hη.le H.hNall.2.1 H.pre.dom
  have hG' : I.split.nBlk I.steps = I.steps * L.nb * I.geo.Kc := by
    have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
    change I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc = _
    rw [hG]
  have hlA : (sr2lnkreFA L nc).wl.length = 5 * L.nb := by simp [sr2lnkreFA]
  have hlT : (sr2lnkreFT L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFT]
  have hlF : (sr2lnkreFF L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFF]
  have hlV : (sr2lnkreFV L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFV]
  have hlH : (sr2lnkreHY L nc).length = 2 * L.nb := by simp [sr2lnkreHY]
  have Ar := bldPS_dw_arith (t := I.steps) (Kc := I.geo.Kc) (G := L.nb) (nB := I.split.nBlk I.steps)
    (nT := I.split.nTag I.steps) (nF := I.split.nFam I.steps)
    (X := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (wm := sr2lnkreWm L nc)
    (lA := (sr2lnkreFA L nc).wl.length) (lT := (sr2lnkreFT L nc).wl.length) (lF := (sr2lnkreFF L nc).wl.length)
    (lH := (sr2lnkreHY L nc).length) (lV := (sr2lnkreFV L nc).wl.length) (lWF := 0) (lWO := 0)
    (pA := ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pT := ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pF := ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod)
    (pV := ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod) (Y := Y)
    hG'.symm hKc1 hY1 ht hK hG hB hT hF hX hw h2 (by rw [hlA]; omega) (by rw [hlT]; omega) (by rw [hlF]; omega)
    (by rw [hlH]; omega) (by rw [hlV]; omega) (by omega) (by omega) hpA hpT hpF hpV hu
  obtain ⟨aTx, aFx, -, -, -, -, -, ahb, ahb3, aXM, -⟩ := Ar
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  have hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB :=
    S0.hEge.trans (S0.hlay.2.le.trans (by unfold EDG; omega))
  have hkS := sr2lnkrtTuAsASMCpy_kS (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η)
    I.ps I.PB L.nb I.D I.lim.space rfl H.hlim
  have hnp := sr2lnkrtTuAsASMCpy_kOff_G L.nb
  have hcp : ∀ j < sr2lnkrmNp L.nb 0, μ (I.RPGPh + j) = I.mem μ' (I.PB + j) := by
    intro j hj
    rw [hx _ (Or.inr (by omega)) (Or.inr (by omega))]
    exact hMf.cp μ1 hm j hj
  have hnd := bldRM_nd (I := I)
  have hfr := H.hfr
  rw [hnd] at hfr
  have hPBt := hd.hPBt
  have hbE := hd.hbE
  have hEDG := hd.hEDGe
  have hlim := H.hlim
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  have hLay := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)
  have hSW := fin2_sw H
  refine
    { SW := hSW
      MW := hMW
      Pt := by rw [hcp (sr2lnkrmM L.nb + 2) (by unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega)]; exact hd.h2
      PK := by rw [hcp (sr2lnkrmM L.nb + 3) (by unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega)]; exact hd.h3
      PT := by rw [hcp (sr2lnkrmM L.nb + 9) (by unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega)]; exact hd.h9
      PF := by rw [hcp (sr2lnkrmM L.nb + 11) (by unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega)]; exact hd.h11
      PN := by rw [hcp (sr2lnkrmM L.nb + 14) (by unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega)]; exact hd.h14
      PS := by have h1 : I.RPGPh + (sr2lnkrmM L.nb + 32) + L.nb ≤ I.lim.space := hkS.1; omega
      Pout := le_of_eq hPh.symm
      bd := bldPS_dw_bdWeak (om := om) H hnc hη
      B := bldPS_dwW5B (om := om) ℓ H hnc hη
      hks := fun g hg => by
        change g < L.nb at hg
        change μ (I.RPGPh + (sr2lnkrmM L.nb + 32 + g)) = _
        rw [hcp (sr2lnkrmM L.nb + 32 + g) (by omega)]
        exact hd.hks g hg
      kS := hkS.1
      Kc0 := hKc1
      ksle := fun g hg => hd.hksle g hg
      SM := Nat.le_add_right _ _
      hnB := hG'
      hFR := Or.inl (by omega)
      hFS := by omega
      hdg := fun i hi => by
        have hi' : i < (sr2lcDigits I.φ).length := by
          rw [show (sr2lcDigits I.φ).length = I.fam.nd from List.length_ofFn, hnd]; exact hi
        have hlt : I.FR + i < I.PB := by omega
        have hFRC : I.FR + i < sr2lnkrtTuChAE I.B0 (I.shape nE) := by omega
        rw [hx _ (Or.inl hlt) (Or.inl (by omega)), hMf.ag μ1 hm _ hlt (Or.inl hFRC)]
        have e1 := hd.hmem (I.FR + i) (by omega) (by omega)
        rw [e1, H.hdig i hi']
        have hnd' : i < I.fam.nd := by rw [hnd]; exact hi
        unfold Sr2lnkdSplit.dig
        split_ifs with hh
        · simp [sr2lcDigits, List.getD_eq_getElem?_getD]
        · exact absurd hnd' hh
      hdD := fun i hi => by
        have hnd' : i < I.fam.nd := by rw [hnd]; exact hi
        refine fin2n_hdD H hnc hη _ ?_
        unfold Sr2lnkdSplit.dig
        split_ifs with hh
        · unfold sr2lcDigits; exact List.mem_ofFn.2 ⟨_, rfl⟩
        · exact absurd hnd' hh
      hb := by omega
      hb3 := by omega
      nkT := rfl
      wT := fun y hy => sr2lnkreFT_le nc hy
      wY := fun y hy => sr2lnkreHY_le nc hy
      WTx := hW _ aTx
      XM := by omega
      txT := fun a _ => sr2lnkre_txT hk hL nc om η I.N I.es _ a
      fxF := fun a _ => sr2lnkre_fxF hk hL nc om η I.N I.es _ a
      nkF := rfl
      wFF := fun y hy => sr2lnkreFF_le nc hy
      WFx := hW _ aFx }


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDPS f: the five stage records on the real run, at the slots of `BldKDMu` (`ModSr2LayNestedKindRamTuAsASMBldPSf`)

Slot parameters (`Fin2TopRes.mu` / `BldLOCKDXRes'.mu`, via `BldKDMu k15..k19`): `W S Zb := lim.word lim.space Zfront`,
`B0 P0 t Kc FR nF nB := B0 RPGPh steps geo.Kc FR nFam nBlk`, `PB D := PB RPGBnd`, `z := shape nE`, `Ds := Tl.Ds`, `lim P := I.lim I.P`,
`d + 1 := dp + 1`, `E := ChAE`, `μ0 := μ1`, `hb := hT`, `Q := Dt.Q0d`, `tau := U.tau`, `Λ ks dg Dm := Dt.*`, `ex` either `TP13Ex0 ..` or `TP13ExB ..`.

## TABLE
| name | slot | remaining premises | status |
|---|---|---|---|
| `bldPS_k15R` | `BldRXMu.k15` (`RQDweR`, `Dm` a FIELD) | `Tl hNe TF hAsp hAD GDes` (placement), `Mf hm hMf` (`BldLOCMf`, e.g. `bldLOC_Mf_rpg` / `bldLOC_hMf ..`), `hdw` (`Q.dweV = finishTm.dweV`), `hQ : Q.tDw = fin2_tDw` | CONSTRUCTED |
| `bldPS_k15K` | `BldKDMu.k15` (`KDDweR` at `Λ ks dg Dm`) | those of `k15R` and `hΛ : Λ = Λt`, `hks`, `hdg : dg = dig φ`, **`hDm : Dm = fin2_DmDw I`** | CONSTRUCTED; `hDm` FAILS on the real `Dt` (`Dt.Dm = fin2_Dm I`), see FINDING |
| `bldPS_k16`, `bldPS_k17` | `BldKDMu.k16/k17` (`RXKWbR/RXKNbR` at `Rc`, `Wn L nc`) | `T : BldRYTies I Dt`, `hQc`, `hdw`, `hsg : Rc.sg = fin2_sg I`, `hNn : Rc.Nn = nktNPos`, `hΛ : Dt.Λ = Λt`, `hDm : Dt.Dm = fin2_Dm I`, `hnb`, `hQ : tWb/tNb = fin2_tWb/tNb .. (bldPS_WmW L nc)`; NB also `Rc.wr_k Rc.w_k Rc.Wm sig_WnT` | CONSTRUCTED |
| `bldPS_k18`, `bldPS_k19` | `BldKDMu.k18/k19` (`RKMkxR/RKMktR` at `ent := sksEnt`, `Γ := geo`, `Y := split`, `FT FA := reFT reFA`) | placement `Tl hNe TF hAsp hAD GDes`, `hΛ : Λ = Λt`, `hks : ks = geo.ks` (k19), `hQ : Q.tMkx/tMkt = fin2_tMkx/tMkt` | CONSTRUCTED |

Remaining non-tie inputs: the placement data
`Tl hNe TF hAsp hAD GDes` (k15, k18, k19).

RESOLVED (BLDFIN2 edited KDa: `BldKDMu.k15` is now `RQDweR`, filled by `bldPS_k15R`; see PSg). Original
FINDING (`Dm` of the Dw stage): `BldKDMu.k15 : KDDweR .. Λ ks dg Dm` shares `Dm := Dt.Dm` with WB/NB/Mkx/Mkt, and on the real run
`Dt.Dm = fin2_Dm I = (sr2lcDigits φ).sum + 2^reWm 2^reWm` (`bldPS_run_ties`), while `Dt.Q0d.tDw = fin2_tDw I nE CLS` is the
Dw time at `Dm_pl = fin2_DmDw I` (FinA: the digit sum fails `W5B.fdD`). So `KDDweR.htie0` and `KDDweR.hmem4.B.fdD` at `Dm := Dt.Dm`
do not match the seed. `BldRXMu.k15 : RQDweR` (the target of `BldKDMu.toRX`) carries its own `Dm`, and `bldPS_k15R` fills it.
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

/-- The real `Dt.dg` (`(sr2lcDigits φ).getD i 0`) is `dig φ`. -/
theorem bldPS_dg_real (I : Sr2lnkrtTuAsASMCase A) :
    (fun i => (sr2lcDigits I.φ).getD i 0) = fun i => Sr2lnkdSplit.dig I.φ i := by
  funext i
  unfold Sr2lnkdSplit.dig
  split_ifs with h
  · simp [sr2lcDigits, List.getD_eq_getElem?_getD, h]
  · simp [sr2lcDigits, List.getD_eq_getElem?_getD, h]

variable {PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}

/-- **k15, RX form** (`BldRXMu.k15`): the Dw record at every `qf`, `Wm := bldPS_DwWm I`, `hmem4 := bldPS_hmem4`. -/
def bldPS_k15R (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) {nw nn : ℕ}
    (hdw : ∀ qf, Q.dweV qf = (finishTm U nw nn).dweV qf) (hQ : Q.tDw = fin2_tDw I nE CLS) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) tau qf →
      Sr2lnkrtTuAsASMBldRQDweR I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR I.PB I.RPGBnd (I.shape nE) Tl.Ds ex I.lim I.P (I.dp + 1)
        (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 I.hT (I.hT + 4 + 3 * 14) Q tau qf
        (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) :=
  fun qf _ => bldPS_KDw_run (om := om) H hnc hη S0 U Tl hNe TF hAsp hAD GDes (bldPS_DwWm I)
    (bldPS_hmem4 (om := om) _ B H hnc hη S0 μ1 hm hMf) (hdw qf) hQ

/-- **k15, KD form** (`BldKDMu.k15`), at `Dm = fin2_DmDw I` (see FINDING: the real `Dt.Dm` is `fin2_Dm I`). -/
def bldPS_k15K (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) {nw nn : ℕ}
    (hdw : ∀ qf, Q.dweV qf = (finishTm U nw nn).dweV qf) (hQ : Q.tDw = fin2_tDw I nE CLS)
    {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (hΛ : Λ = sr2lnkrtTuAsASMΛt L) (hks : ks = fun g => I.geo.ks g)
    (hdg : dg = fun i => Sr2lnkdSplit.dig I.φ i) (hDm : Dm = fin2_DmDw I) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) tau qf →
      Sr2lnkrtTuAsASMBldKDDweR I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR I.PB I.RPGBnd (I.shape nE) Tl.Ds ex I.lim I.P (I.dp + 1)
        (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 I.hT (I.hT + 4 + 3 * 14) Q tau qf
        (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW))
        Λ ks dg Dm := by
  subst hΛ hks hdg hDm
  intro qf hv
  let R := bldPS_k15R (ex := ex) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (nPv := nPv) (EDGE := EDGE) (POOL := POOL)
    (numR := numR) (om := om) B H hnc hη S0 U Tl hNe TF hAsp hAD GDes μ1 hm hMf hdw hQ qf hv
  exact ⟨R.M, R.N2, R.Tab, R.Meta, R.WF, R.WO, R.HY, R.FV, R.FA, R.FT, R.FF, R.mo, R.nT', R.X, R.wm, R.Wm, R.Rm,
    R.Pr, R.hX, R.hcells, R.hmem4, R.hval, R.htie0⟩

/-! ### WB / NB (`k16`, `k17`) -/

/-- **k16** (`BldKDMu.k16`): the WB record at the slot `Rc`, `Wn := Wn L nc`. -/
def bldPS_k16 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) {Dt : Sr2lnkrtTuAsASMBldBData} (T : BldRYTies I Dt)
    {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf)
    {Rc : Sr2lnkrtTuAsASMBldRMRec I.lim (bldRX_H I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
      (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR ex)
      (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm}
    (hsg : Rc.sg = fin2_sg I) (hNn : Rc.Nn = I.geo.nktNPos I.steps) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hDm : Dt.Dm = fin2_Dm I) (hnb : Dt.Q0d.nbW = finishNw (I.shape nE))
    (hQ : Dt.Q0d.tWb = fin2_tWb I nE CLS (bldPS_WmW L nc)) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf →
      Sr2lnkrtTuAsASMBldRXKWbR I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR
        (I.shape nE) ex I.lim Dt.Q0d U.tau qf Dt.Λ Dt.ks Dt.dg Dt.Dm Rc (Wn L nc) :=
  fun qf hv => bldPS_KWb (om := om) B H U hnc hη S0 Rc hNn hnb
    (fun qf' idx => by rw [hdw qf']; exact bldPS_dwe_le U nw nn qf' idx)
    (by rw [hsg]; exact bldPS_wb_real (om := om) T hQc hdw (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η)) qf hv)
    (bldPS_tieWb (h := rkH I nE CLS) hQ hsg hΛ T.hks hDm rfl hNn)

/-- **k17** (`BldKDMu.k17`): the NB record at the slot `Rc`, `Wn := Wn L nc`. -/
def bldPS_k17 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) {Dt : Sr2lnkrtTuAsASMBldBData} (T : BldRYTies I Dt)
    {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) {nw nn : ℕ}
    (hdw : ∀ qf, Dt.Q0d.dweV qf = (finishTm U nw nn).dweV qf)
    {Rc : Sr2lnkrtTuAsASMBldRMRec I.lim (bldRX_H I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
      (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR ex)
      (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm}
    (hsg : Rc.sg = fin2_sg I) (hNn : Rc.Nn = I.geo.nktNPos I.steps) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hDm : Dt.Dm = fin2_Dm I) (hnb : Dt.Q0d.nbN = finishNn (I.shape nE))
    (hw0 : Rc.wr0 = wr L nc 0) (hw1 : Rc.wr1 = wr L nc 1) (hw2 : Rc.wr2 = wr L nc 2)
    (he0 : Rc.w0 = sr2lnkrfdWm L nc) (he1 : Rc.w1 = sr2lnkrfdWm L nc) (he2 : Rc.w2 = sr2lnkrfdWm L nc)
    (hWm : Rc.Wm = bldWM_Wm L nc) (hWn : Rc.sg.sig_WnT = Wn L nc)
    (hQ : Dt.Q0d.tNb = fin2_tNb I nE CLS (bldPS_WmW L nc)) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf →
      Sr2lnkrtTuAsASMBldRXKNbR I.lim.word I.lim.space I.Zfront I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR
        (I.shape nE) ex I.lim Dt.Q0d U.tau qf Dt.Λ Dt.ks Dt.dg Dt.Dm Rc (Wn L nc) :=
  fun qf hv => bldPS_KNb (om := om) B H U hnc hη S0 Rc hNn hnb
    (fun qf' idx => by rw [hdw qf']; exact bldPS_dwe_le U nw nn qf' idx)
    (by rw [hsg, hw0, hw1, hw2]
        exact bldPS_nb_real (om := om) T hQc hdw (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η)) qf hv)
    (bldPS_tieNb (h := rkH I nE CLS) hQ hsg hΛ T.hks hDm rfl hNn hw0 hw1 hw2 he0 he1 he2 hWm hWn)

/-! ### Mkx / Mkt (`k18`, `k19`) -/

variable {μ0 : ℕ → ℤ}

/-- **k18** (`BldKDMu.k18`): the Mkx record at `ent Γ Y := sksEnt geo split`. -/
def bldPS_k18 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    {B0 P0 FR : ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (hΛ : Λ = sr2lnkrtTuAsASMΛt L)
    (hks : ks = fun g => I.geo.ks g) (hQ : Q.tMkx = fin2_tMkx (hk := hk) (hL := hL) (om := om) I) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) tau qf →
      Sr2lnkrtTuAsASMBldRKMkxR I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR I.PB I.RPGBnd (I.shape nE) Tl.Ds ex I.lim I.P (I.dp + 1)
        (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ0 I.hT (I.hT + 4 + 3 * 17) Q tau qf Λ ks dg Dm
        (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split := by
  subst hΛ hks
  exact fun qf hv => (bldPS_KMkx_run (om := om) (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H hnc hη Tl hNe TF hAsp hAD GDes
    (B0 := B0) (P0 := P0) (FR := FR) (ex := ex) (ks := fun g => I.geo.ks g) (PB := I.PB) (D' := I.RPGBnd) (lim := I.lim)
    (d := I.dp + 1) (E := sr2lnkrtTuChAE I.B0 (I.shape nE)) (μ0 := μ0) (hb := I.hT) (tau := tau) (qf := qf) (dg := dg)
    (Dm := Dm) hQ).toR rfl rfl rfl

/-- **k19** (`BldKDMu.k19`): the Mkt record at `ent Γ Y FT FA := sksEnt geo split reFT reFA`. -/
def bldPS_k19 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hNe : Ne' ≤ I.N)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    {B0 P0 FR : ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (hΛ : Λ = sr2lnkrtTuAsASMΛt L)
    (hks : ks = fun g => I.geo.ks g) (hQ : Q.tMkt = fin2_tMkt I) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) tau qf →
      Sr2lnkrtTuAsASMBldRKMktR I.lim.word I.lim.space I.Zfront B0 P0 I.steps I.geo.Kc FR (I.split.nFam I.steps)
        (I.split.nBlk I.steps) PV PA SL AO nPv EDGE POOL numR I.PB I.RPGBnd (I.shape nE) Tl.Ds ex I.lim I.P (I.dp + 1)
        (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ0 I.hT (I.hT + 4 + 3 * 18) Q tau qf Λ ks dg Dm
        (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) := by
  subst hΛ hks
  exact fun qf hv => (bldPS_KMkt_run (om := om) (r := r) (μ' := μ') (CLS := CLS) (nT := nT) H hnc hη Tl hNe TF hAsp hAD GDes
    (B0 := B0) (P0 := P0) (FR := FR) (ex := ex) (PB := I.PB) (D' := I.RPGBnd) (lim := I.lim)
    (d := I.dp + 1) (E := sr2lnkrtTuChAE I.B0 (I.shape nE)) (μ0 := μ0) (hb := I.hT) (tau := tau) (qf := qf) (dg := dg)
    (Dm := Dm) hQ).toR


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDPS g: the placement data and the two `mu` slots on the real run (`ModSr2LayNestedKindRamTuAsASMBldPSg`)

Real run (as in `Fin2TopIn`, at `WmW := bldPS_WmW L nc`): `J : Case (planB .. Ne)`, `Tl := tlC L nc om Ne`
(`D := design L nc om`, `Ne' := Neu L nc om Ne`), `U := S0.U`, `tm := finishTm U (finishNw z) (finishNn z)`,
`sz := fin2_seed .. sz0 nE CLS (bldPS_WmW L nc)`, `F0 := fin2_F0 ..`, `sz' := finishSize ..`, `F := finishData .. T0`,
`Dt := bldWM_Dt .. sz' F`, `hb := (fin2n_Hb .. T0).1` (any `T0`; `Fin2TopIn` uses `fin2k_T0 .. nb`).

## TABLE
| name | content | status |
|---|---|---|
| `bldPS_place` | placement data: `hNe : Neu <= J.N` (`neu_le`), `hAsp` (`planB_sp`, `rfl`), `hAD : planB.sp = design.sp` (`rfl`), `GDes` (`bldRZ_gdes`).
| `bldPS_XRes` | `BldKDXRes' pB B H U S0 Tl Dt hnc hη (Wn L nc)` with `hb := (fin2n_Hb ..).1` (so `.mu` is `Fin2TopRes.mu`) | CONSTRUCTED |
| `bldPS_XBRes` | `BldLOCKDXRes' (bldLOCMs ..) (bldLOC_hMf ..) pB B H U S0 Tl Dt hnc hη (Wn L nc) hb` (= `Fin2TopRes.XB`) | CONSTRUCTED |

Inputs of `bldPS_XRes`/`bldPS_XBRes`: `B H S0 TF hom sz0 F0' T0` only (all in scope in `Fin2TopAll`). `k15` is the RX-level
`RQDweR` slot (BLDFIN2's KDa edit) and is filled by `bldPS_k15R` (`Mf := RPGMfr` via `bldLOC_Mf_rpg`, resp. `bldLOCMs` via
`bldLOC_hMf`); `k16..k19` by `bldPS_k16..k19`, every tie `rfl`.
`des` (`Fin2TopRes.des : BldRKDes L nc Dt.Λ fx`) is BLDLN's and is not needed by these records.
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
  {A : Sr2lnkrtTuAsASMPlan QE m η} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- **The placement data of the real run.** -/
theorem bldPS_place (H : J.Ok) :
    Neu L nc om Ne ≤ J.N ∧
    (∀ nl, (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl) ∧
    (∀ nl, (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sp nl = (design L nc om).sp nl) ∧
    Sr2lnkrtTuAsASMBldGDes (design L nc om) (tlC L nc om Ne).Ds :=
  ⟨neu_le hset hF hnc hη Ce Ke Ne J H, fun _ => rfl, fun _ => rfl, bldRZ_gdes L nc om⟩

/-- **`BldKDXRes'` on the real run** (`hb := (fin2n_Hb ..).1`, `mu` from `k15` and `bldPS_k16..k19`). -/
def bldPS_XRes (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (TF : BldBTailFacts J (tlC L nc om Ne) r μ' CLS nE nT) (hom : Sr2lnkxOmOK L nc om)
    (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    let U := S0.U
    let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS (bldPS_WmW L nc)
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldKDXRes' (sr2lnkrtTuAsWP1pB J.hT) B H U S0 (tlC L nc om Ne) Dt hnc hη (Wn L nc) := by
  intro U tm sz F0 R sz' F Dt
  have T : BldRYTies J Dt := ⟨rfl, rfl, fun i _ => rfl, hom⟩
  obtain ⟨hNe, hAsp, hAD, GDes⟩ := bldPS_place hset hF hnc hη Ce Ke Ne H
  exact { hb := (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1, mu := fun μ1 hm =>
    { k15 := bldPS_k15R (om := om) B H hnc hη S0 U (tlC L nc om Ne) hNe TF hAsp hAD GDes μ1 hm (bldLOC_Mf_rpg nE)
        (nw := finishNw (J.shape nE)) (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl
      k16 := bldPS_k16 (om := om) B H U hnc hη S0 T (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
      k17 := bldPS_k17 (om := om) B H U hnc hη S0 T (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      k18 := bldPS_k18 (om := om) H hnc hη (tlC L nc om Ne) hNe TF hAsp hAD GDes rfl rfl rfl
      k19 := bldPS_k19 (om := om) H hnc hη (tlC L nc om Ne) hNe TF hAsp hAD GDes rfl rfl rfl } }

/-- **`BldLOCKDXRes'` on the real run** (the `XB` field of `Fin2TopRes`, at `hb := (fin2n_Hb ..).1`). -/
def bldPS_XBRes (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (TF : BldBTailFacts J (tlC L nc om Ne) r μ' CLS nE nT) (hom : Sr2lnkxOmOK L nc om)
    (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    let U := S0.U
    let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS (bldPS_WmW L nc)
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    let Mf := bldLOCMs J μ' nE (J.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS)
      (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d)
    BldLOCKDXRes' Mf (bldLOC_hMf B (J.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS)
        (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB J.hT) B H U S0 (tlC L nc om Ne) Dt hnc hη
      (Wn L nc) (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1 := by
  intro U tm sz F0 R sz' F Dt Mf
  have T : BldRYTies J Dt := ⟨rfl, rfl, fun i _ => rfl, hom⟩
  obtain ⟨hNe, hAsp, hAD, GDes⟩ := bldPS_place hset hF hnc hη Ce Ke Ne H
  exact { mu := fun μ1 hm =>
    { k15 := bldPS_k15R (om := om) B H hnc hη S0 U (tlC L nc om Ne) hNe TF hAsp hAD GDes μ1 hm
        (bldLOC_hMf B (J.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS)
          (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d))
        (nw := finishNw (J.shape nE)) (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl
      k16 := bldPS_k16 (om := om) B H U hnc hη S0 T (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
      k17 := bldPS_k17 (om := om) B H U hnc hη S0 T (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      k18 := bldPS_k18 (om := om) H hnc hη (tlC L nc om Ne) hNe TF hAsp hAD GDes rfl rfl rfl
      k19 := bldPS_k19 (om := om) H hnc hη (tlC L nc om Ne) hNe TF hAsp hAD GDes rfl rfl rfl } }


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 u: `Fin2TopRes` fully produced; the top `Fin2TopIn3 (= RR1 only) -> BldFinalResMY'` (`ModSr2LayNestedKindRamTuAsASMBldFin2u`)

| name | content |
|---|---|
| `fin2u_XRes` | `bldPS_XRes` (BldPSg) re-wired with `bldPS_place` projections instead of `obtain` (makes `.hb` reduce); producers unchanged |
| `Fin2TopIn3` | per run: `∃ sz0 F0'`, at `WmW := bldPS_WmW L nc`, `nb := (shape nE).nT`: `Nonempty RR1` (`BldR1SMWResNF`) |
| `fin2u_in` | `Fin2TopIn3 -> Fin2TopIn2`: `hWmW` = `bldPS_WmW_le`, `nb <= Zb` = `bldR1N_nT1`, `Fin2TopRes` = `bldLN_res` (`hdn` = `bldRTn_hdn`; `BldLNRest`: `Rg RgB` = `fin2s_Rg/RgB`, `mu` = `(fin2u_XRes ..).mu` (`bldPS_XRes` with projections), `XB` = `bldPS_XBRes`) |
| `fin2u_all`, `fin2u_top`, `fin2u_final` | `Fin2TopAll3 -> Fin2TopAll2 -> BldFinalResMY' -> Sr2lnkraTuHom` |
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
  {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- `bldPS_XRes` re-wired with `bldPS_place` PROJECTIONS (no `obtain`), so `.hb` reduces by `rfl` (the `obtain` form makes `(bldPS_XRes ..).hb = (fin2n_Hb ..).1` time out at `whnf`). Same producers `bldPS_k15R..k19`. -/
def fin2u_XRes (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (TF : BldBTailFacts J (tlC L nc om Ne) r μ' CLS nE nT) (hom : Sr2lnkxOmOK L nc om)
    (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    let U := S0.U
    let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS (bldPS_WmW L nc)
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldKDXRes' (sr2lnkrtTuAsWP1pB J.hT) B H U S0 (tlC L nc om Ne) Dt hnc hη (Wn L nc) := by
  intro U tm sz F0 R sz' F Dt
  exact { hb := (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1, mu := fun μ1 hm =>
    { k15 := bldPS_k15R (om := om) B H hnc hη S0 U (tlC L nc om Ne) (bldPS_place hset hF hnc hη Ce Ke Ne H).1 TF (bldPS_place hset hF hnc hη Ce Ke Ne H).2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.2 μ1 hm (bldLOC_Mf_rpg nE)
        (nw := finishNw (J.shape nE)) (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl
      k16 := bldPS_k16 (om := om) B H U hnc hη S0 (⟨rfl, rfl, fun i _ => rfl, hom⟩ : BldRYTies J Dt) (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
      k17 := bldPS_k17 (om := om) B H U hnc hη S0 (⟨rfl, rfl, fun i _ => rfl, hom⟩ : BldRYTies J Dt) (tm := tm) (sz := sz') rfl (nw := finishNw (J.shape nE))
        (nn := finishNn (J.shape nE)) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      k18 := bldPS_k18 (om := om) H hnc hη (tlC L nc om Ne) (bldPS_place hset hF hnc hη Ce Ke Ne H).1 TF (bldPS_place hset hF hnc hη Ce Ke Ne H).2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.2 rfl rfl rfl
      k19 := bldPS_k19 (om := om) H hnc hη (tlC L nc om Ne) (bldPS_place hset hF hnc hη Ce Ke Ne H).1 TF (bldPS_place hset hF hnc hη Ce Ke Ne H).2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.1 (bldPS_place hset hF hnc hη Ce Ke Ne H).2.2.2 rfl rfl rfl } }

/-- The per-run residual at `WmW := bldPS_WmW L nc`, `nb := (shape nE).nT`: only `RR1` (a `Prop`). -/
def Fin2TopIn3 (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) : Prop :=
  ∃ (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData),
      let U := S0.U
      let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
      let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS (bldPS_WmW L nc)
      let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
      let R := fin2_maskR B H U hnc hη tm sz F0 S0
      let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
      let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 (J.shape nE).nT
      let F := finishData B H U hnc hη tm sz' F0 T0
      let Dt := bldWM_Dt B H U hnc hη tm sz' F
      Nonempty (Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := J) (J.roG nE CLS)
        (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS) (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d)
        (fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS Dt.Q0d) B H U (tlC L nc om Ne) Dt hnc hη)

/-- `Fin2TopIn3 -> Fin2TopIn2` at one run (all of `Fin2TopRes` produced). -/
theorem fin2u_in (hNth : bldWM_Nth L nc om η ≤ J.N) (hom : Sr2lnkxOmOK L nc om)
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (TF : BldBTailFacts J (tlC L nc om Ne) r μ' CLS nE nT) :
    Fin2TopIn3 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0 →
    Fin2TopIn2 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0 := by
  rintro ⟨sz0, F0', RR⟩
  refine ⟨sz0, F0', bldPS_WmW L nc, (J.shape nE).nT, ?_⟩
  intro U tm sz F0 R sz' T0 F Dt
  exact ⟨bldPS_WmW_le (om := om) J H hnc hη, (Nat.le_succ _).trans (bldR1N_nT1 hset hF hη H S0.tight), RR,
    ⟨bldLN_res hset hF hnc hη Ce Ke Ne B H S0 (tlC L nc om Ne) tm sz' F0 T0 _ hNth (bldRTn_hdn B H U hnc hη tm sz' F0 T0)
      { Rg := fin2s_Rg B H U hnc hη (tlC L nc om Ne) tm sz F0' T0 S0
        mu := (fin2u_XRes hset hF hnc hη Ce Ke Ne B H S0 TF hom sz0 F0' T0).mu
        RgB := fin2s_RgB B H U hnc hη (tlC L nc om Ne) tm sz F0' T0 S0
        XB := bldPS_XBRes hset hF hnc hη Ce Ke Ne B H S0 TF hom sz0 F0' T0 }⟩⟩

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- The hypothesis of `fin2u_top`: `Fin2TopAll2` with conclusion `Fin2TopIn3` (only `RR1`). -/
def Fin2TopAll3 : Prop :=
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
      Fin2TopIn3 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0

theorem fin2u_all : Fin2TopAll3 → Fin2TopAll2 := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  exact fin2u_in hset hF hnc hη Ce Ke Ne
    ((le_max_left _ _).trans (hNth.trans ((Neu_ge L nc om Ne).trans (neu_le hset hF hnc hη Ce Ke Ne I H)))) hom B H S0 TF
    (R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed I H r μ' CLS nE nT B S0 TF hpos)

theorem fin2u_top : Fin2TopAll3 → BldFinalResMY' := fun R => fin2t_top (fin2u_all R)

theorem fin2u_final : Fin2TopAll3 → Sr2lnkraTuHom := fun R => fin2t_final (fin2u_all R)


end Sr2lnkrtTuAsBldA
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
# BLDR1 N c: the `Tf hsub hf` route of `RR1.b` with the strengthened `ASMR1Post` (`ModSr2LayNestedKindRamTuAsASMBldR1Nc`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

Route of `hf`: the chain-B `qf` equals `qfc` (REP cells of the premise and of `R1Post`, `bldR1N_qfc_eq`); the front tables are copied from `μ2`
through `ASMCFr` (all of `[OW, RCL)`, `bldR1N_finBd`); the four chain-B tables by `ASMS2_holdsB4` and `hB4`; the NU1 tables by `ASMS7_hfNU1`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldR1N_qfc_eq {tau : ℕ → ℕ} {nE nT : ℕ} {q : ℕ → ℕ} (hz : ∀ τ, nT ≤ τ → q τ = 0)
    (hc : ∀ τ < nT, (q τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau nE τ) : q = sr2lnkrtTuAsASMBldI_qfc tau nE nT := by
  funext τ
  unfold sr2lnkrtTuAsASMBldI_qfc
  by_cases h : τ < nT
  · rw [if_pos h, ← hc τ h, Int.toNat_natCast]
  · rw [if_neg h, hz τ (by omega)]

theorem bldR1N_finBd {B0 : ℕ} {z : Sr2lnkrtTuSz} (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ)
    (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ) :
    ∀ x ∈ sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX,
      sr2lnkrtTuLayOW B0 ≤ x.1 ∧ x.1 + x.2.1 ≤ sr2lnkrtTuLayRCL B0 z := by
  intro x hx
  simp only [sr2lnkrtTuChAFinTabs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [sr2lnkrtTuLayH, sr2lnkrtTuLayOW, sr2lnkrtTuLayON,
    sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk,
    sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1,
    sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT,
    sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuChAID, sr2lnkrtTuChACR,
    sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES]; omega)

theorem bldR1N_RCL_le (B0 : ℕ) (z : Sr2lnkrtTuSz) : sr2lnkrtTuLayRCL B0 z ≤ sr2lnkrtTuChAE B0 z := by
  obtain ⟨-, -, -, -, -, -, -, l7, l8, l9, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, lEnd⟩ := bldR1N_lay B0 z
  have : sr2lnkrtTuLayEnd B0 z ≤ sr2lnkrtTuChAE B0 z := by
    simp only [sr2lnkrtTuChAE]; omega
  omega

/-- **Front tables at `μ3`** from the strengthened `R1Post`. -/
theorem bldR1N_front {PB D B0 : ℕ} {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {μ1 μ2 μ3 : ℕ → ℤ}
    (hp : sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) tau Q μ1 μ2)
    (hC : sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3) (hEPB : sr2lnkrtTuChAE B0 z ≤ PB) :
    Sr2lnkrtTuChACHolds μ3 (sr2lnkrtTuChAFinTabs B0 z (Q.dweV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.wV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.nV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) (Q.xv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.κv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.bv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.lv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (fun τ => sr2lnkrtTuLayDWE B0 z + (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ * z.nW) (Q.k1 (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) Q.cr Q.cn Q.cj (Q.mkT (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.mkX (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT))) ∧
    (∀ τ < z.nT, μ2 (sr2lnkrtTuLayREP B0 z + τ) = ((sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT τ : ℕ) : ℤ)) ∧
    (∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) := by
  obtain ⟨qf, -, hz, hc, hA, hID, hH⟩ := hp
  have hq := bldR1N_qfc_eq hz hc
  subst hq
  refine ⟨fun x hx i hi => ?_, fun τ hτ => hA.hREP τ hτ, hID⟩
  have hb := bldR1N_finBd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x hx
  have hR := bldR1N_RCL_le B0 z
  rw [hC (x.1 + i) (by omega) (by omega) (Or.inl (by omega))]
  exact hH x hx i hi




/-- Block-decoded tables with the same offsets agree when their values agree on the live range. -/
theorem bldR1N_bqs_ext {off : ℕ → ℕ} (hmono : Monotone off) (h0 : off 0 = 0) {m dv : ℕ} {V1 V2 : ℕ → ℕ → ℕ → ℕ}
    (hV : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, V1 τ ρ f = V2 τ ρ f) :
    ∀ i < off m * dv, sr2lnkrtTuBqSVal off m dv V1 i = sr2lnkrtTuBqSVal off m dv V2 i := by
  intro i hi
  have hdv : 0 < dv := by
    rcases Nat.eq_zero_or_pos dv with h | h
    · subst h; simp at hi
    · exact h
  have hg : i / dv < off m := (Nat.div_lt_iff_lt_mul hdv).2 hi
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuDc_spec h0 hg
  obtain ⟨τ, ρ, f, hτ, hρ, hf, e⟩ : ∃ τ ρ f, τ < m ∧ ρ < off (τ + 1) - off τ ∧ f < dv ∧ i = (off τ + ρ) * dv + f := by
    refine ⟨_, i / dv - off (sr2lnkrtTuDcT off m (i / dv)), i % dv, h1, by omega, Nat.mod_lt _ hdv, ?_⟩
    have : off (sr2lnkrtTuDcT off m (i / dv)) + (i / dv - off (sr2lnkrtTuDcT off m (i / dv))) = i / dv := by omega
    rw [this]; exact (Nat.div_add_mod' i dv).symm
  subst e
  rw [sr2lnkrtTuBqS_val hmono hτ hρ hf V1, sr2lnkrtTuBqS_val hmono hτ hρ hf V2]
  exact hV τ hτ ρ hρ f hf

section Gen
variable {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {Tb : ℕ} {S0 : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S0 L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ} {hnc : 0 < nc} {hη : 0 ≤ η} {numI : ℕ} {w : ℕ} {inst : SrListInst numR numI numJ w} {h : Sr2lnkrtTuHv} {totW : ℕ} {totN : ℕ} {totJ : ℕ} {nb : ℕ} {nbO : ℕ} {doneIB : List Sr2lnkrtTuChATab} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {lst : List (Sr2lcEdge numR numJ nPv)} {φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)} {nE : ℕ} {nI : ℕ} {lamx : ℕ → ℕ} {dg : ℕ → ℕ} {FTl OTl : List ℕ}

/-- **GENERIC `hf`** of `R1SBk` (premise verbatim) at `Tf := doneIB`. The four chain-B tables of `doneIB` are
`S2B4Tabs B0 z h off' pj' rclD vofD invD jofD`; `tR tV tI tJ` are their value ties at `qfc`. -/
theorem bldR1N_hfG {μ1 μ2 : ℕ → ℤ} {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    {off' pj' : ℕ → ℕ} {rclD vofD : ℕ → ℕ → ℕ → ℕ} {invD : ℕ → ℕ} {jofD : ℕ → ℕ → ℕ}
    (hh : h = sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
    (hE : E = sr2lnkrtTuChAE B0 z) (hEPB : sr2lnkrtTuChAE B0 z ≤ PB)
    (hp : sr2lnkrtTuAsASMR1Post PB D B0 E z h tau Q μ1 μ2)
    (hsplit : ∀ x ∈ doneIB, x ∈ sr2lnkrtTuChAFinTabs B0 z (Q.dweV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.wV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.nV (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) (Q.xv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.κv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.bv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.lv (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (fun τ => sr2lnkrtTuLayDWE B0 z + (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ * z.nW) (Q.k1 (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) Q.cr Q.cn Q.cj (Q.mkT (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.mkX (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) ∨
      x ∈ sr2lnkrtTuAsASMS2B4Tabs B0 z h off' pj' rclD vofD invD jofD ∨ x ∈ sr2lnkrtTuAsNU1Tabs h pl)
    (hoff : off' = sr2lnkrtTuXpV Q.cr fun _ => 1) (hpj : pj' = sr2lnkrtTuXpV Q.cj fun _ => 1)
    (tR : ∀ τ < z.nT, ∀ ρ < sr2lnkrtTuXpV Q.cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV Q.cr (fun _ => 1) τ, ∀ f < z.nI,
      rclD τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (Q.mkX (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx) τ ρ f)
    (tV : ∀ τ < z.nT, ∀ ρ < sr2lnkrtTuXpV Q.cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV Q.cr (fun _ => 1) τ, ∀ f < z.nI,
      vofD τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1)) τ ρ f)
    (tI : ∀ x < z.nInv, invD x = (sr2lnkrtTuChBFrInv π nP) x)
    (tJ : ∀ τ < z.nT, ∀ ρ < sr2lnkrtTuXpV Q.cj (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV Q.cj (fun _ => 1) τ,
      jofD τ ρ = (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) τ ρ)
    (eID : pl.ID = sr2lnkrtTuChAID B0 z) (eCR : pl.CRa = sr2lnkrtTuChACR B0 z ∧ pl.nCR = z.nT)
    (eCJ : pl.CJa = sr2lnkrtTuChACJ B0 z ∧ pl.nCJ = z.nT)
    (eOJ : pl.OJa = sr2lnkrtTuLayOJ B0 z ∧ pl.nOJ = z.nT + 1) (eOW : pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1)
    (tcr : ∀ τ < z.nT, pl.cr τ = Q.cr τ) (tcj : ∀ τ < z.nT, pl.cj τ = Q.cj τ)
    (toj : ∀ τ ≤ z.nT, pl.oj τ = sr2lnkrtTuXpV Q.cj (fun _ => 1) τ) (tow : ∀ τ ≤ z.nT, pl.ow τ = sr2lnkrtTuXpV Q.cr (fun _ => 1) τ)
    (txv : ∀ τ < z.nT, pl.xv τ = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ) (tκ : ∀ τ < z.nT, pl.κv τ = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ)
    (tbb : ∀ τ < z.nT, (if pl.bb τ then 1 else 0 : ℕ) = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ)
    (tlv : ∀ τ < z.nT, pl.lv τ = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ)
    (tdw : ∀ τ < z.nT, pl.dw τ = sr2lnkrtTuLayDWE B0 z + (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ * z.nW)
    (tk1 : ∀ τ < z.nT, pl.k1 τ = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst (sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT) τ) :
    ∀ (μ3 : ℕ → ℤ), ((∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3 ∧ (∀ τ < h.nT, μ2 (h.REP + τ) = (qf τ : ℤ)))) → Sr2lnkrtTuChACHolds μ3 doneIB := by
  subst hh hE hoff hpj
  rintro μ3 ⟨qf, -, hz, hB, hC, hR⟩
  obtain ⟨hFin, hREP, hID⟩ := bldR1N_front hp hC hEPB
  have hq : qf = sr2lnkrtTuAsASMBldI_qfc tau z.nE z.nT := by
    funext τ
    by_cases hτ : τ < z.nT
    · have e := (hR τ hτ).symm.trans (hREP τ hτ)
      exact_mod_cast e
    · rw [hz τ (by omega)]
      simp [sr2lnkrtTuAsASMBldI_qfc, hτ]
  subst hq
  have hBB := sr2lnkrtTuAsASMS2_holdsB4 hB
  have hA := hB.A
  obtain ⟨-, hnT, hnI⟩ := hA.lay
  have eW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW := hA.offEnd
  have eJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ := hA.pjEnd
  intro x hx i hi
  rcases hsplit x hx with h1 | h1 | h1
  · exact hFin x h1 i hi
  · simp only [sr2lnkrtTuAsASMS2B4Tabs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · have e := hBB _ (List.mem_cons_self ..) i hi
      simp only at e
      rw [e]
      exact congrArg _ (bldR1N_bqs_ext hA.offMono hA.off0 tR i
        (by show i < sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT * z.nI; rw [eW, Nat.mul_comm]; exact hi)).symm
    · have e := hBB _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i hi
      simp only at e
      rw [e]
      exact congrArg _ (bldR1N_bqs_ext hA.offMono hA.off0 tV i
        (by show i < sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT * z.nI; rw [eW, Nat.mul_comm]; exact hi)).symm
    · have e := hBB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) i hi
      simp only at e
      rw [e, tI i hi]
    · have e := hBB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) i hi
      simp only at e
      rw [e]
      exact congrArg _ (bldR1N_bqs_ext (V1 := fun τ ρ _ => jofD τ ρ) (dv := 1) hA.pjMono hA.pj0
        (fun τ hτ ρ hρ f hf => tJ τ hτ ρ hρ) i (by show i < sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT * 1; rw [eJ, Nat.mul_one]; exact hi)).symm
  · exact sr2lnkrtTuAsASMS7_hfNU1 hB hC hID hEPB rfl eID eCR eCJ eOJ eOW tcr tcj toj tow txv tκ tbb tlv tdw tk1 x h1 i hi

/-- `hsub` at `Tf := doneIB`. -/
theorem bldR1N_hsubG : ∀ qf : ℕ → ℕ, ∀ x ∈ doneIB, x ∈ doneIB ∨ x ∈ (sr2lnkrtTuAsASMS2B4Tabs B0 z h (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx) (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1)) (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)))) :=
  fun _ x hx => Or.inl hx

end Gen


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
# BLDR1 N d: the concrete `RR1` instance of the `hf` route (`ModSr2LayNestedKindRamTuAsASMBldR1Nd`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

## TABLE
| name | statement | status |
|---|---|---|
| `bldR1N_hPV1` | MOVED to `BldR1Ni` (unchanged) | - |
| (`A`) | `Ok.frontAt` is at `frontHv` (`P := I.PB`, `numR := I.numR`), `RR1` needs `LayHv .. I.RPGPh .. (I.fullQ nE).numR`: the direct defeq times out; needs `(I.fullQ nE).numR = I.numR` + a `P`-transport of `B4At` | OPEN |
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


theorem bldR1N_qfcU (U : I.EdgeData μ' CLS nE nT) :
    sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT = U.qf := by
  have hn : (I.shape nE).nT = nT := U.nT_eq
  have hh : ∀ τ < (I.shape nE).nT, ∃ i < (I.shape nE).nE, U.tau i = τ := fun τ hτ => U.hhas τ (hn ▸ hτ)
  have T := (sr2lnkrtTuAsASMBldI_qfc_tfbv hh).2
  refine U.qf_unique (fun τ hτ => T τ (hn ▸ hτ)) (fun τ hτ => ?_)
  simp only [sr2lnkrtTuAsASMBldI_qfc, hn]
  rw [if_neg (by omega)]

theorem bldR1N_hoff {Q : Sr2lnkrtTuAsTLFDat} (hT : BldGQTie I Q) : I.bldBoff = sr2lnkrtTuXpV Q.cr (fun _ => 1) := by
  funext τ; rw [bldRM_XpV_one, hT.cr]; rfl

theorem bldR1N_hpj {Q : Sr2lnkrtTuAsTLFDat} (hT : BldGQTie I Q) : I.bldBpj = sr2lnkrtTuXpV Q.cj (fun _ => 1) := by
  funext τ; rw [bldRM_XpV_one, hT.cj]; rfl

theorem bldR1N_split (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    ∀ x ∈ I.roDoneP B H U Dt, x ∈ sr2lnkrtTuChAFinTabs I.B0 (I.shape nE) (Dt.Q0d.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.wV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.nV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) (Dt.Q0d.xv (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.κv (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.bv (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.lv (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (fun τ => sr2lnkrtTuLayDWE I.B0 (I.shape nE) + (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) τ * (I.shape nE).nW) (Dt.Q0d.k1 (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) Dt.Q0d.cr Dt.Q0d.cn Dt.Q0d.cj (Dt.Q0d.mkT (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) (Dt.Q0d.mkX (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) ∨
      x ∈ sr2lnkrtTuAsASMS2B4Tabs I.B0 (I.shape nE) (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv ∨
      x ∈ sr2lnkrtTuAsNU1Tabs (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) (bldRPpl B H U (bldMW_Dt0 U Dt)) := by
  intro x hx
  unfold roDoneP at hx
  rcases List.mem_append.1 hx with h | h
  · unfold roDone bldRM_done at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · left
        apply List.mem_of_mem_tail
        exact h
      · left
        rw [List.mem_singleton] at h
        subst h
        simp [sr2lnkrtTuChAFinTabs]
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem bldR1N_ties (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) {Q : Sr2lnkrtTuAsTLFDat} (hT : BldGQTie I Q)
    (e : I.fam.nPv = I.PA) {qf : ℕ → ℕ} (hq : qf = U.qf) :
    let pl := bldRPpl B H U Dt
    let z := I.shape nE
    pl.ID = sr2lnkrtTuChAID I.B0 z ∧ (pl.CRa = sr2lnkrtTuChACR I.B0 z ∧ pl.nCR = z.nT) ∧
    (pl.CJa = sr2lnkrtTuChACJ I.B0 z ∧ pl.nCJ = z.nT) ∧ (pl.OJa = sr2lnkrtTuLayOJ I.B0 z ∧ pl.nOJ = z.nT + 1) ∧
    (pl.OWa = sr2lnkrtTuLayOW I.B0 ∧ pl.nOW = z.nT + 1) ∧
    (∀ τ < nT, pl.cr τ = Q.cr τ) ∧ (∀ τ < nT, pl.cj τ = Q.cj τ) ∧
    (∀ τ ≤ nT, pl.oj τ = sr2lnkrtTuXpV Q.cj (fun _ => 1) τ) ∧ (∀ τ ≤ nT, pl.ow τ = sr2lnkrtTuXpV Q.cr (fun _ => 1) τ) ∧
    (∀ τ < nT, pl.xv τ = sr2lnkrtTuAsTLBXv I.split I.steps (bldH_lst I U e) qf τ) ∧
    (∀ τ < nT, pl.κv τ = sr2lnkrtTuAsTLBKv I.split I.steps (bldH_lst I U e) qf τ) ∧
    (∀ τ < nT, (if pl.bb τ then 1 else 0 : ℕ) = sr2lnkrtTuAsTLBBv I.split I.steps (bldH_pi I e) (bldH_lst I U e) qf τ) ∧
    (∀ τ < nT, pl.lv τ = sr2lnkrtTuAsTLBLv I.split I.steps (bldH_pi I e) (bldH_lst I U e) qf τ) ∧
    (∀ τ < nT, pl.dw τ = sr2lnkrtTuLayDWE I.B0 z + qf τ * z.nW) ∧
    (∀ τ < nT, pl.k1 τ = sr2lnkrtTuAsTLBK1 I.split I.steps (bldH_pi I e) (bldH_lst I U e) qf τ) := by
  intro pl z
  subst hq
  have hnT : I.label.nT = nT := U.nT_eq
  have hcr : ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z)).nT, Q.cr τ = I.label.cR τ := fun τ _ => by rw [hT.cr]
  have hcj : ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z)).nT, Q.cj τ = I.label.cJ τ := fun τ _ => by rw [hT.cj]
  have hcc := bldRM_ties_cc (Z := I.split) (t := I.steps) (fp := I.split.fp I.steps I.φ) (inst := I.inst)
    (π := I.fam.pv I.π) (F := I.fam.frame I.φ) (cfg := Dt.cfg) (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z))
    (z := z) (csr := B.csr1 H) (ξ := I.ξ) (B0 := I.B0) (pIn := 0) (pOut := L.np - 1) (nP := I.nP)
    (lst := U.lst) (qf := U.qf) (off := I.bldBoff) (pj := I.bldBpj) (ER := I.bldBER nE U.xq) (xq := U.xq)
    (a1q := Dt.a1q) (PHa := (I.fullQ nE).phA) (vofB := Dt.vofB) (rclB := Dt.rclB)
    (S0 := sr2lnkrtTuAsPL1S0 I.B0 z Dt.done0) hcr hcj
  have hnTz : (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z)).nT = nT := U.nT_eq
  have hoff : ∀ τ ≤ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z)).nT, I.bldBoff τ = sr2lnkrtTuXpV Q.cr (fun _ => 1) τ := fun τ _ => by
    rw [bldRM_XpV_one, hT.cr]; rfl
  have hpj : ∀ τ ≤ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z)).nT, I.bldBpj τ = sr2lnkrtTuXpV Q.cj (fun _ => 1) τ := fun τ _ => by
    rw [bldRM_XpV_one, hT.cj]; rfl
  have hof := bldRM_ties_off (Z := I.split) (t := I.steps) (fp := I.split.fp I.steps I.φ) (inst := I.inst)
    (π := I.fam.pv I.π) (F := I.fam.frame I.φ) (cfg := Dt.cfg) (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z))
    (z := z) (csr := B.csr1 H) (ξ := I.ξ) (B0 := I.B0) (pIn := 0) (pOut := L.np - 1) (nP := I.nP)
    (lst := U.lst) (qf := U.qf) (off := I.bldBoff) (pj := I.bldBpj) (ER := I.bldBER nE U.xq) (xq := U.xq)
    (a1q := Dt.a1q) (PHa := (I.fullQ nE).phA) (vofB := Dt.vofB) (rclB := Dt.rclB)
    (S0 := sr2lnkrtTuAsPL1S0 I.B0 z Dt.done0) hoff hpj
  have hcol := fun τ => bldRM_ties_cols (Z := I.split) (t := I.steps) (fp := I.split.fp I.steps I.φ) (inst := I.inst)
    (π := I.fam.pv I.π) (F := I.fam.frame I.φ) (cfg := Dt.cfg) (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z))
    (z := z) (csr := B.csr1 H) (ξ := I.ξ) (B0 := I.B0) (pIn := 0) (pOut := L.np - 1) (nP := I.nP)
    (lst := U.lst) (qf := U.qf) (off := I.bldBoff) (pj := I.bldBpj) (ER := I.bldBER nE U.xq) (xq := U.xq)
    (a1q := Dt.a1q) (PHa := (I.fullQ nE).phA) (vofB := Dt.vofB) (rclB := Dt.rclB)
    (S0 := sr2lnkrtTuAsPL1S0 I.B0 z Dt.done0) U.qf (τ := τ) rfl
  have hr : ∀ τ < nT, sr2lnkrtTuAsTLBRep I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst 0 (L.np - 1) I.nP U.qf τ :=
    fun τ hτ => sr2lnkrtTuAsASMT5_rep I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst 0 (L.np - 1) I.nP U.qf
      U.i_hLst.2.1 (fun τ hτ => U.i_hqf τ hτ) hτ
  have hbb := fun τ (hτ : τ < nT) => bldRM_tie_bb (pIn' := 0) (pOut' := 0) (nP' := 0) (Z := I.split) (t := I.steps) (fp := I.split.fp I.steps I.φ) (inst := I.inst)
    (π := I.fam.pv I.π) (F := I.fam.frame I.φ) (cfg := Dt.cfg) (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 z))
    (z := z) (csr := B.csr1 H) (ξ := I.ξ) (B0 := I.B0) (pIn := 0) (pOut := L.np - 1) (nP := I.nP)
    (lst := U.lst) (qf := U.qf) (off := I.bldBoff) (pj := I.bldBpj) (ER := I.bldBER nE U.xq) (xq := U.xq)
    (a1q := Dt.a1q) (PHa := (I.fullQ nE).phA) (vofB := Dt.vofB) (rclB := Dt.rclB)
    (S0 := sr2lnkrtTuAsPL1S0 I.B0 z Dt.done0) U.qf (τ := τ) rfl (hr τ hτ)
  have hcast := fun τ => bldRM_cast_cols I.split I.steps e U.lst (I.fam.pv I.π) U.qf τ
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun τ hτ => hcc.1 τ (by rw [hnTz]; exact hτ),
    fun τ hτ => hcc.2 τ (by rw [hnTz]; exact hτ), fun τ hτ => hof.1 τ (by rw [hnTz]; exact hτ),
    fun τ hτ => hof.2 τ (by rw [hnTz]; exact hτ), fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_,
    fun τ hτ => (hcol τ).2.2.2.2, fun τ hτ => ?_⟩
  · exact ((hcol τ).1).trans (hcast τ).1.symm
  · exact ((hcol τ).2.1).trans (hcast τ).2.1.symm
  · exact (hbb τ hτ).trans (hcast τ).2.2.2.2.symm
  · exact ((hcol τ).2.2.1).trans (hcast τ).2.2.1.symm
  · exact ((hcol τ).2.2.2.1).trans (hcast τ).2.2.2.1.symm

/-- `RR1.b.hN`. -/
theorem bldR1N_hN (H : I.Ok) : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ I.N := H.hNall.2.1


end
end Sr2lnkrtTuAsASMCase


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1 N e: the INV tie `tI` (`ModSr2LayNestedKindRamTuAsASMBldR1Ne`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/` (pre-option-(a) copy: `/tmp/asmBLDR1bak/optA/`).

## TABLE
| name | statement | status |
|---|---|---|
| `bldR1N_B4At_tr`, `bldR1N_fullQ_numR`, `bldR1N_A`, `bldR1N_A'` | MOVED to `BldR1Ni` (unchanged statements) | - |
| `bldR1N_rcl_ge`, `bldR1N_T5rclB_dead`, `bldR1N_tR_dead`, `bldR1N_T5vofB_dead`, `bldR1N_vof_pos`, `bldR1N_tV_dead` | REMOVED (historical; copy in `/tmp/asmBLDR1bak/optA/`) | OBSOLETE |

## HISTORICAL FINDING (resolved by option (a), 2026-12-25)
With the old choice `Dt.rclB/vofB := T5rclB/T5vofB lab nT` (zero at dead points: labels `g ≥ nLab τ` and padding rows `vOf = none`)
the chain-B ties `tR`/`tV` were false on the real run in general (the chain writes `bv*mkT + (1-bv)*lam + PA*RvC` and `RvC+1` on the whole
range). Main approved option (a): `bldRD_Dt` now sets `vofB/rclB := bldR1N_vofC/rclC` (the chain values, `BldR1Ni`), the T5 records only
ask `VofOK`/`RclOK` (agreement at live points + a global bound, `BldR1Nh`), and `tV`/`tR` hold by `rfl`/pointwise (`BldR1Nj`).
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

/-- **`tI`** at the BLDFIN choice `inv0 = finishInv0 I`. -/
theorem bldR1N_tI (e : I.fam.nPv = I.PA) {inv0 : ℕ → ℕ} (hinv : inv0 = I.finishInv0) (x : ℕ) :
    inv0 x = sr2lnkrtTuChBFrInv (bldH_pi I e) I.nP x := by
  subst hinv
  unfold finishInv0 sr2lnkrtTuChBFrInv bldH_pi bH_castPi
  simp only [Fin.coe_cast, e]

end
end Sr2lnkrtTuAsASMCase


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1 N f: `bldR1N_hf`, the `hf` of `RR1.b` at the real instance (`ModSr2LayNestedKindRamTuAsASMBldR1Nf`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

## TABLE
| name | statement | status |
|---|---|---|

`tR`, `tV`: at the real `Dt` (option (a), `bldRD_Dt` sets `vofB/rclB := bldR1N_vofC/rclC`) they hold by `rfl`/pointwise (`BldR1Nj`); `tJ`: `BldR1Ng` (`bldR1N_hfJ`).
The statement is generated from `bldR1N_hfG` by substituting the `R1SBk` binders with the `BldR1SMWResNF` instantiation (`R1Se` `b` field, `R1Sg`).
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


theorem bldR1N_hf (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hnc : 0 < nc) (hη : 0 < η) (lam : ℕ → ℕ) {μ1 μ2 : ℕ → ℤ}
    (hT : BldGQTie I Dt.Q0d) (hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB) (hinv : Dt.inv0 = I.finishInv0)
    (hp : sr2lnkrtTuAsASMR1Post (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) (I.shape nE)) (I.shape nE) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (U.tau) (Dt.Q0d) μ1 μ2)
    (tR : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      (Dt.rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) ((Dt.Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) lam) τ ρ f)
    (tV : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      (Dt.vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1)) τ ρ f)
    (tJ : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cj (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cj (fun _ => 1) τ,
      (Dt.jofv) τ ρ = (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP)) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))) τ ρ) :
    ∀ (μ3 : ℕ → ℤ), ((∃ qf : ℕ → ℕ, (∀ τ < (I.shape nE).nT, qf τ < (I.shape nE).nE ∧ (U.tau) (qf τ) = τ) ∧ (∀ τ, (I.shape nE).nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) (I.shape nE)) μ1 μ3 (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (I.shape nE) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) (sr2lnkrtTuXpV (Dt.Q0d).cn fun _ => 1) (sr2lnkrtTuXpV (Dt.Q0d).cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ => sr2lnkrtTuLayDWE (I.B0) (I.shape nE) + qf τ * (I.shape nE).nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) ((Dt.Q0d).mkT qf) ((Dt.Q0d).mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (Dt.Q0d).cr (Dt.Q0d).cn (Dt.Q0d).cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkT qf) ((Dt.Q0d).mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) lam)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1))
        (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP))
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP)) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr (I.PB) (I.B0) (I.shape nE) μ2 μ3 ∧ (∀ τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT, μ2 ((sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).REP + τ) = (qf τ : ℤ)))) → Sr2lnkrtTuChACHolds μ3 (I.roDoneP B H U Dt) := by
  have e := H.nPv_eq hnc hη.le
  have hn : (I.shape nE).nT = nT := U.nT_eq
  obtain ⟨eID, eCR, eCJ, eOJ, eOW, tcr, tcj, toj, tow, txv, tκ, tbb, tlv, tdw, tk1⟩ :=
    bldR1N_ties B H U (bldMW_Dt0 U Dt) hT e (bldR1N_qfcU U)
  exact bldR1N_hfG rfl rfl hEPB hp (bldR1N_split B H U Dt) (bldR1N_hoff hT) (bldR1N_hpj hT) tR tV
    (fun x _ => bldR1N_tI e hinv x) tJ eID eCR eCJ eOJ eOW
    (fun τ hτ => tcr τ (hn ▸ hτ)) (fun τ hτ => tcj τ (hn ▸ hτ)) (fun τ hτ => toj τ (hn ▸ hτ))
    (fun τ hτ => tow τ (hn ▸ hτ)) (fun τ hτ => txv τ (hn ▸ hτ)) (fun τ hτ => tκ τ (hn ▸ hτ))
    (fun τ hτ => tbb τ (hn ▸ hτ)) (fun τ hτ => tlv τ (hn ▸ hτ)) (fun τ hτ => tdw τ (hn ▸ hτ))
    (fun τ hτ => tk1 τ (hn ▸ hτ))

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
# BLDR1 N g: the JOF value tie `tJ` of `bldR1N_hf` (`ModSr2LayNestedKindRamTuAsASMBldR1Ng`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

## TABLE
| name | statement | status |
|---|---|---|
| `bldR1N_digAll`, `bldR1N_tr_cast`, `bldR1N_jOf_cast` | MOVED to `BldR1Ni` (unchanged statements) | - |

Route: `sr2lnkrtTuChBLab_jof` (`hSL` `rfl`, `hdp` at `τ < nT` via `bldR1N_jofSV_congr`) ← `sr2lnkrtTuChBLab_dp`
(`hnd` = `sr2lnkrtTuAsTLD_nr_blk`, `hxv/hκv` = `bldRM_cast_cols` + `sr2lnkrtTuAsTLB_lv` + `sr2lnkrtTuAsTLB_tr_eq` of the
`TLBRep` from `sr2lnkrtTuAsASMT5_rep` at the canonical `qfc`), then `bldR1N_jOf_cast` back to `I.label`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldR1N_jofSV_congr {inv0 : ℕ → ℕ} {npv : ℕ} {sl dp dp' : ℕ → ℕ → ℕ} {τ ρ f : ℕ} (h : dp τ ρ = dp' τ ρ) :
    sr2lnkrtTuJofSV inv0 npv sl dp τ ρ f = sr2lnkrtTuJofSV inv0 npv sl dp' τ ρ f := by
  unfold sr2lnkrtTuJofSV; rw [h]


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldR1N_tJ (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hnc : 0 < nc) (hη : 0 < η)
    (hjof : ∀ τ j, Dt.jofv τ j = (I.label.jOf τ j).elim 0 fun j => j.val + 1)
    (hdgA : ∀ i, Dt.dg i = (sr2lcDigits I.φ).getD i 0) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cj (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cj (fun _ => 1) τ,
      (Dt.jofv) τ ρ = (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP)) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))) τ ρ := by
  intro τ hτ ρ _
  have hn : (I.shape nE).nT = nT := U.nT_eq
  have hh : ∀ τ < (I.shape nE).nT, ∃ i < (I.shape nE).nE, U.tau i = τ := fun τ hτ => U.hhas τ (hn ▸ hτ)
  have hv := (sr2lnkrtTuAsASMBldI_qfc_tfbv hh).1
  have hrep := sr2lnkrtTuAsASMT5_rep I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) U.lst 0 (L.np - 1) I.nP
      (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
      U.i_hLst.2.1 (fun τ' hτ' => by
        obtain ⟨hq, ht⟩ := hv.1 τ' hτ'
        exact ⟨U.xq _, U.i_hxq _ (U.hlen.symm ▸ hq), ht⟩) hτ
  obtain ⟨x, hx, hTr⟩ := sr2lnkrtTuAsTLB_tr_eq hrep
  have hlv := sr2lnkrtTuAsTLB_lv (Z := I.split) (t := I.steps) (fp := I.split.fp I.steps I.φ) (π := I.fam.pv I.π) hx
  have cc := bldRM_cast_cols I.split I.steps (H.nPv_eq hnc hη.le) U.lst (I.fam.pv I.π)
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) τ
  have hTc := bldR1N_tr_cast I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst
    (H.nPv_eq hnc hη.le) (I.fam.pv I.π) (I.fam.frame I.φ) τ
  have hPA : 0 < I.PA := lt_of_le_of_lt (Nat.zero_le _) (H.nP_lt_PA hnc hη.le)
  have hAO : sr2lnktAO I.geo I.steps I.PA = 2 := by
    show I.PA / I.PA + 1 = 2; rw [Nat.div_self hPA]
  rw [hjof]
  unfold sr2lnkrtTuChBFrJofV
  have hG : L.nb = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := sr2lnkre_G nc η I.N I.es
  have hdg : ∀ i, Dt.dg i = Sr2lnkdSplit.dig I.φ i := fun i => (hdgA i).trans (bldR1N_digAll I.φ i)
  have hbsT := (bldRY_HF (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es)
    (Λ := sr2lnkrtTuAsASMΛt L) (ks := (sr2lnkreΓ hk hL nc om η I.N I.es).ks) rfl rfl).bsT I.steps
  have hTc : (fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ = sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ := hTc
  have hdp := sr2lnkrtTuChBLab_dp (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := I.N) (es := I.es)
    I.steps I.φ (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc) (Λ := sr2lnkrtTuAsASMΛt L)
    (ks := (sr2lnkreΓ hk hL nc om η I.N I.es).ks) rfl (fun _ _ => rfl) rfl
    (fun g hg q hq => by rw [sr2lnkreFA_w L nc hg hq]; rfl) hbsT
    (fun g hg => Sr2lnkrtTuAsBldA.WF_get hk hL nc om η I.N I.es hg) (fun g hg => Sr2lnkrtTuAsBldA.WO_get hk hL nc om η I.N I.es hg)
    (h := sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR)
    rfl rfl rfl rfl rfl rfl
    (xv := sr2lnkrtTuChB8Cl (I.shape nE).nT (sr2lnkrtTuAsTLBLv I.split I.steps (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)))
    (κv := sr2lnkrtTuChB8Cl (I.shape nE).nT (sr2lnkrtTuAsTLBK1 I.split I.steps (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)))
    (nd := fun τ ρ β k => sr2lnkrtTuAsTLDnr I.split I.steps (I.split.fp I.steps I.φ) (I.split.nBlk I.steps) (fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))
    hdg τ ρ ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ).2.1
    (sr2lnktF I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ).1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ).2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ).2.2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ).2.2.2 0 (ρ / (I.numJ / I.nP + 1) / 2))
    (by
      unfold sr2lnkrtTuChB8Cl; rw [if_pos hτ]
      exact cc.2.2.1.trans (hlv.1.trans (congrArg (I.split.tagIx I.steps) (congrArg (fun p => p.2.1) (hTr.symm.trans hTc.symm)))))
    (by
      unfold sr2lnkrtTuChB8Cl; rw [if_pos hτ]
      exact cc.2.2.2.1.trans (hlv.2.trans (congrArg (I.split.famIx I.steps) (congrArg (fun p => p.2.1) (hTr.symm.trans hTc.symm)))))
    (fun s hs g hg c hc k hk3 => sr2lnkrtTuAsTLD_nr_blk hs (hG ▸ hg) hc hk3)
  have hj := sr2lnkrtTuChBLab_jof I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) 0 (L.np - 1) I.nP (fun τ' j' => sr2lnktDP I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.2.2 (j' / sr2lvgSL I.numJ I.nP / sr2lnktAO I.geo I.steps I.PA) (j' / sr2lvgSL I.numJ I.nP % sr2lnktAO I.geo I.steps I.PA))
    (sr2lvgSL I.numJ I.nP) rfl (fun _ _ => rfl) τ ρ
  have hc := bldR1N_jOf_cast I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (H.nPv_eq hnc hη.le) (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP τ ρ
  refine Eq.symm ((bldR1N_jofSV_congr (dp' := (fun τ' j' => sr2lnktDP I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.2.1 ((fun τ => sr2lnktTr I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)) I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ').2.2.2 (j' / sr2lvgSL I.numJ I.nP / sr2lnktAO I.geo I.steps I.PA) (j' / sr2lvgSL I.numJ I.nP % sr2lnktAO I.geo I.steps I.PA))) (hdp.trans ?_)).trans (hj.trans ?_))
  · simp only [sr2lnktDP, hAO]; rfl
  · rw [show bldH_pi I (H.nPv_eq hnc hη.le) = bH_castPi (H.nPv_eq hnc hη.le) (I.fam.pv I.π) from rfl, show bldH_F I (H.nPv_eq hnc hη.le) = bH_castF (H.nPv_eq hnc hη.le) (I.fam.frame I.φ) from rfl, hc]
    rfl

/-- `bldR1N_hf` with `tJ` discharged by `bldR1N_tJ` (pins `hjof`, `hdgA`). -/
theorem bldR1N_hfJ (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hnc : 0 < nc) (hη : 0 < η) (lam : ℕ → ℕ) {μ1 μ2 : ℕ → ℤ}
    (hT : BldGQTie I Dt.Q0d) (hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB) (hinv : Dt.inv0 = I.finishInv0)
    (hp : sr2lnkrtTuAsASMR1Post (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) (I.shape nE)) (I.shape nE) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (U.tau) (Dt.Q0d) μ1 μ2)
    (tR : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      (Dt.rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) ((Dt.Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) lam) τ ρ f)
    (tV : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV (Dt.Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      (Dt.vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1)) τ ρ f)
    (hjof : ∀ τ j, Dt.jofv τ j = (I.label.jOf τ j).elim 0 fun j => j.val + 1)
    (hdgA : ∀ i, Dt.dg i = (sr2lcDigits I.φ).getD i 0) :
    ∀ (μ3 : ℕ → ℤ), ((∃ qf : ℕ → ℕ, (∀ τ < (I.shape nE).nT, qf τ < (I.shape nE).nE ∧ (U.tau) (qf τ) = τ) ∧ (∀ τ, (I.shape nE).nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) (I.shape nE)) μ1 μ3 (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (I.shape nE) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) (sr2lnkrtTuXpV (Dt.Q0d).cn fun _ => 1) (sr2lnkrtTuXpV (Dt.Q0d).cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ => sr2lnkrtTuLayDWE (I.B0) (I.shape nE) + qf τ * (I.shape nE).nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) ((Dt.Q0d).mkT qf) ((Dt.Q0d).mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (Dt.Q0d).cr (Dt.Q0d).cn (Dt.Q0d).cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkT qf) ((Dt.Q0d).mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1) lam)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) ((Dt.Q0d).mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV (Dt.Q0d).cr fun _ => 1))
        (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP))
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv (bldH_pi I (H.nPv_eq hnc hη.le)) (I.nP)) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks (Dt.dg) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr (I.PB) (I.B0) (I.shape nE) μ2 μ3 ∧ (∀ τ < (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).nT, μ2 ((sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR).REP + τ) = (qf τ : ℤ)))) → Sr2lnkrtTuChACHolds μ3 (I.roDoneP B H U Dt) :=
  bldR1N_hf B H U Dt hnc hη lam hT hEPB hinv hp tR tV (bldR1N_tJ H U Dt hnc hη hjof hdgA)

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
# BLDR1B a: the `RR1.b` fields `C B T1 hLamT hT1Z hexS hLS hLK hmkTq hT` (`ModSr2LayNestedKindRamTuAsASMBldR1Pa`)

Agent BLDR1B, 2026-12-25. Backups `/tmp/asmBLDR1Bbak/`.

## TABLE (field of `Sr2lnkrtTuAsBldR1SBk` at the instance of `BldR1SMWResNF` -> lemma / status)
Instance: `h := fin2k_h I nE` (= `LayHv B0 z RPGPh ..`), `ex := fin2k_ex I nE CLS`, `Zb := Zfront`, `S := space`, `E := ChAE B0 z`,
`Q := Dt.Q0d`, `TBr := fin2k_TBrI I nE CLS Dt.Q0d`, `lamx := bldR1S_lam I nE CLS`, `dg := Dt.dg`.
| field | lemma | inputs / status |
|---|---|---|
| `C` | `bldR1P_C` (`bldLOC_C` + `bldLOC_CA` at `E := ChAE`, header `fin2k_h`, any class `Mf` with `BldLOCMf` (real: `bldLOC_hMf`); `Dm` moved to `TSDm` by `bldR1P_ctx`) | pins `hΛ hksT hks hdgT hDm` (all `rfl`/`bldRD_hDm` at the real `Dt`) + ATOM `hD : ∀ i < nB (nTg + nF), Dt.dg i ≤ TSDm` |
| (`hD`) | `bldR1P_hD_of_rad` | reduces `hD` to `I.fam.rad ≤ TSDm + 1` (`TSDm = nTag t`, `sr2lnkre_nTag_prod`); NOT derivable here: `rad = sr2lnkwRad L nc` is a constant, `nTag t` is not bounded below |
| `B` | `bldR1P_B` | `sr2lnkrtTuAsB4_bnum A front_word` + 7 layout addresses `<= space`; input `A` = the `A` field (BLDR1) |
| `T1` | `:= I.PA` | choice |
| `hexS` | `bldR1P_hexS` | input `hO : np - 1 <= N` (`bldLN_hO hNth`) |
| `hLS` | `bldR1P_hLS` | `hte` (`bldR1S_hte`/`bldRO_ha'`: `hset hF`) |
| `hLK` | `bldR1P_hLK` | `hte`, `hcr : Q.cr = label.cR` (`BldGQTie`, `rfl` at the real `Dt`) |
| `hmkTq` | `bldR1P_hmkTq` (`sr2lnkretg_mk_lt`) | `hmk : Q.mkT qf = sr2lnktMk split steps` (`rfl` at the real `Dt`) |
| real run | file R1Pb: `bldR1P_rC rB rmkTq rexS rLS rLK` (+ `bldR1P_hte`) at `Dt := bldWM_Dt B H S0.U hnc hη (finishTm S0.U nw nn) sz F`, type-checked against `(R.b μ1 μ2 hm hp).*` | |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Move a context to a smaller layout end `E`, another header with the same `P t Kc FR nTg nF nB`, and another digit bound `Dm`. -/
theorem bldR1P_ctx {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D B0 E E' : ℕ} {μ : ℕ → ℤ} {h h' : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm Dm' : ℕ}
    (C : Sr2lnkrtTuCtx Λ W S PB D B0 E' μ h' ks dg Dm') (hE : E ≤ E') (hB : B0 ≤ E)
    (eP : h.P = h'.P) (et : h.t = h'.t) (eK : h.Kc = h'.Kc) (eF : h.FR = h'.FR) (eT : h.nTg = h'.nTg)
    (enF : h.nF = h'.nF) (enB : h.nB = h'.nB)
    (hD : ∀ i < h.nB * (h.nTg + h.nF), dg i ≤ Dm) :
    Sr2lnkrtTuCtx Λ W S PB D B0 E μ h ks dg Dm := by
  obtain ⟨R, F, hnB, extR, extF, lP, lt, lK, BE, EPB⟩ := C
  obtain ⟨hFR, hFS, hdg, -⟩ := F
  refine ⟨by rw [eP, eK]; exact R, ⟨by rw [eF, eT, enF, enB]; exact hFR, by rw [eF, eT, enF, enB]; exact hFS,
    by rw [eF, eT, enF, enB]; exact hdg, hD⟩, by rw [enB, et, eK]; exact hnB, ?_, ?_, lP, lt, lK, hB, hE.trans EPB⟩
  · rw [eP]; rcases extR with h1 | h1
    · exact Or.inl (hE.trans h1)
    · exact Or.inr h1
  · rw [eF, eT, enF, enB]; rcases extF with h1 | h1
    · exact Or.inl (hE.trans h1)
    · exact Or.inr h1

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- **`RR1.b.C`**: the chain-B context at `E := ChAE`, header `fin2k_h`, `Dm := TSDm`, any memory class `Mf` with `BldLOCMf` (ONE atom `hD`). -/
theorem bldR1P_C (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hks : Dt.ks = I.geo.ks)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hD : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i ≤ sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) :
    Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) I.lim.word I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks Dt.dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) := by
  have hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0 :=
    fun g hg => by rw [hks]; exact bldRB_hksT B H g hg
  have X := bldLOC_C H S0 Dt hΛ hksT μ1 hm hMf (h := fin2k_h I nE) rfl (bldLOC_CA B H Dt hΛ hksT hdgT hDm μ1 hm hMf)
  rw [hΛ, hks] at X
  exact bldR1P_ctx (h := fin2k_h I nE) X le_rfl X.BE rfl rfl rfl rfl rfl rfl rfl hD

/-- `hD` from the radix bound `rad <= TSDm + 1` (each frame digit is `< rad`). -/
theorem bldR1P_hD_of_rad (Dt : Sr2lnkrtTuAsASMBldBData)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hrad : I.fam.rad ≤ sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es) + 1) :
    ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i ≤ sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es) := by
  intro i hi
  rw [hdgT i hi]
  have hlt : ∀ x ∈ sr2lcDigits I.φ, x < I.fam.rad := by
    intro x hx
    unfold sr2lcDigits at hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact (I.φ j).isLt
  by_cases h : i < (sr2lcDigits I.φ).length
  · rw [List.getD_eq_getElem _ _ h]
    have := hlt _ (List.getElem_mem h)
    omega
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]; exact Nat.zero_le _

/-- `TSDm` is the tag count. -/
theorem bldR1P_TSDm : sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es) = I.split.nTag I.steps := by
  unfold sr2lnkrtTuAsTSDm
  exact (sr2lnkre_nTag_prod hk hL nc om η I.N I.es _).symm

/-- **`RR1.b.B`** from the `A` field (`B4At` at `M = N^TSK`). -/
theorem bldR1P_B (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (A : Sr2lnkrtTuAsB4At (I.N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWF L nc) (sr2lnkreWO L nc) (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA) :
    Sr2lnkrtTuBNum I.lim.word I.lim.space I.Zfront (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWF L nc) (sr2lnkreWO L nc) (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA := by
  have hl := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)
  have hE := S0.hEge
  have hLE := I.liveEnd_le
  have hPS := H.i_hPBsp
  have hfr := H.hfr
  rw [bldRM_nd (I := I)] at hfr
  have hp : I.TUP ≤ I.lim.space := (Nat.le_add_right _ _).trans H.i_hPBsp
  have hr : I.FR ≤ I.lim.space := ((Nat.le_add_right _ _).trans H.hfr).trans hp
  have hle : ∀ {x : ℕ}, x ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) → x ≤ I.lim.space := fun hx => by omega
  have hall : sr2lnkrtTuLayWB I.B0 (I.shape nE) ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧
      sr2lnkrtTuLayMKX I.B0 (I.shape nE) ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧
      sr2lnkrtTuLayMKT I.B0 (I.shape nE) ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧
      sr2lnkrtTuLayNB I.B0 (I.shape nE) ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL,
      sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB]
    generalize sr2lnkrtTuLayWB I.B0 (I.shape nE) = a
    generalize (I.shape nE).nW * (I.shape nE).totW = b
    generalize (I.shape nE).nW * (I.shape nE).totN = c
    generalize (I.shape nE).nI * (I.shape nE).totW = e
    omega
  exact sr2lnkrtTuAsB4_bnum A H.front_word hr (hle hall.1) (hle hl.1) (hle hall.2.1) (hle hall.2.2.1)
    (hle hall.2.2.2) (hle hl.2.1)

/-- **`RR1.b.hLamT`** at `T1 := I.PA`. -/
theorem bldR1P_hLamT : ∀ i, bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS i ≤ I.PA := by
  intro i
  have hrA : ∀ g c q, 0 < (sr2lnkreΓ hk hL nc om η I.N I.es).rA g c q := sr2lnklR_pos _ _
  exact (show sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η I.N I.es) (I.roG nE CLS).t (sr2lnkreZ hk hL nc om η I.N I.es) i < I.PA
    from sr2lnkl_enc_lt hrA _).le

/-- **`RR1.b.hT1Z`** at `T1 := I.PA`. -/
theorem bldR1P_hT1Z (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) : I.PA ≤ I.Zfront := by
  have F := H.frontAt (nE := 0) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  exact sr2lnkrtTuAsB4_le F.one F.zPA

/-- **`RR1.b.hmkTq`** at `T1 := I.PA` (the tag words `sr2lnktMk` are `< PA`). -/
theorem bldR1P_hmkTq (Q : Sr2lnkrtTuAsTLFDat) (hmk : ∀ qf, Q.mkT qf = sr2lnktMk I.split I.steps) (tau : ℕ → ℕ) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) tau qf → ∀ i < (fin2k_h I nE).nF * (fin2k_h I nE).nI,
      sr2lnkrtTuChB8Fl (fin2k_h I nE).nI (Q.mkT qf) i ≤ I.PA := by
  intro qf _ i _
  unfold sr2lnkrtTuChB8Fl
  rw [hmk qf]
  exact (sr2lnkretg_mk_lt _ _).le

/-- **`RR1.b.hexS`**: every B-call header ex slot is `<= space`. -/
theorem bldR1P_hexS (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hO : L.np - 1 ≤ I.N) :
    ∀ i < 64, fin2k_ex I nE CLS i ≤ I.lim.space := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hMZ : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Zfront := sr2lnkrtTuAsB4_le F.one le_rfl
  have hZY := I.front_le
  have hYS := H.wide_cells
  have hNM : I.N ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := H.small.1
  have hnI : I.split.nTag I.steps / I.split.nFam I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znI
  have hnP : I.nP ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znPJ
  have hE := B.nE_le H hnc hη
  have hc := S0.U.hCLS.trans S0.U.i_hEND
  have hEDG := B.i_hEDGPB
  have hPS := H.i_hPBsp
  have hEge := S0.hEge
  have hLE := I.liveEnd_le
  intro i _
  unfold fin2k_ex sr2lnkrtTuAsTP13ExB sr2lnkrtTuAsTP13Ex0
  split_ifs <;> omega

/-- **`RR1.b.hLS`**. -/
theorem bldR1P_hLS (H : I.Ok)
    (hte : sr2lnkrtTuChAE I.B0 (I.shape nE) + (I.roG nE CLS).nTg ≤ I.liveEnd) :
    fin2k_ex I nE CLS 37 + (fin2k_h I nE).nTg ≤ I.lim.space := by
  have hLE := I.liveEnd_le
  have hPS := H.i_hPBsp
  have e : fin2k_ex I nE CLS 37 = sr2lnkrtTuChAE I.B0 (I.shape nE) := rfl
  have e2 : (fin2k_h I nE).nTg = (I.roG nE CLS).nTg := rfl
  rw [e, e2]; omega

/-- **`RR1.b.hLK`**: the tag-word table `[ChAE, ChAE + nTg)` avoids the frame, the header and the RCL table. -/
theorem bldR1P_hLK (Q : Sr2lnkrtTuAsTLFDat) (hcr : Q.cr = I.label.cR)
    (hte : sr2lnkrtTuChAE I.B0 (I.shape nE) + (I.roG nE CLS).nTg ≤ I.liveEnd) :
    Sr2lnkrtTuKeep I.PB I.RPGBnd (sr2lnkrtTuLayRCL I.B0 (I.shape nE))
      ((fin2k_h I nE).nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) (fin2k_h I nE).nT) I.B0 sr2lnkrtTuLayK
      (fin2k_ex I nE CLS 37) (fin2k_h I nE).nTg := by
  have hLE := I.liveEnd_le
  have e : fin2k_ex I nE CLS 37 = sr2lnkrtTuChAE I.B0 (I.shape nE) := rfl
  have e2 : (fin2k_h I nE).nTg = (I.roG nE CLS).nTg := rfl
  have e3 : (fin2k_h I nE).nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) (fin2k_h I nE).nT = (I.shape nE).nI * (I.shape nE).totW := by
    rw [hcr]; rfl
  rw [e, e2, e3]
  have hm := sr2lnkrtTuLay_mono I.B0 (I.shape nE)
  have h1 : sr2lnkrtTuLayRCL I.B0 (I.shape nE) + (I.shape nE).nI * (I.shape nE).totW ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF; omega
  have h2 : I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    have := (sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)).1; exact this
  exact ⟨Or.inl (by omega), Or.inr h2, Or.inr h1⟩

/-- **`RR1.b.hT`** at `TBr := fin2k_TBrI`: the left side of the field IS `fin2k_TBrI` (`le_rfl`). -/
theorem bldR1P_hT (Q : Sr2lnkrtTuAsTLFDat) :
    fin2k_TBrI (hk := hk) (hL := hL) (om := om) I nE CLS Q ≤ fin2k_TBrI (hk := hk) (hL := hL) (om := om) I nE CLS Q := le_rfl

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1B b: the `RR1.b` fields of R1Pa on the real run `Dt := bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F` (`ModSr2LayNestedKindRamTuAsASMBldR1Pb`)

Agent BLDR1B, 2026-12-25. Backups `/tmp/asmBLDR1Bbak/`.

## TABLE (real run; `T1 := I.PA`)
| field | lemma | remaining input |
|---|---|---|
| `C` | `bldR1P_rC` | ATOM `hrad : I.fam.rad ≤ I.split.nTag I.steps + 1` (see R1Pa: not derivable) |
| `B` | `bldR1P_rB` | `A` (the `A` field, BLDR1) |
| `hLamT`, `hT1Z`, `hmkTq` | `bldR1P_hLamT`, `bldR1P_hT1Z`, `bldR1P_rmkTq` | none |
| `hexS` | `bldR1P_rexS` | `hNth : bldWM_Nth L nc om η ≤ I.N` (in `fin2u_in`) |
| `hLS`, `hLK` | `bldR1P_rLS`, `bldR1P_rLK` | `hset hF` (via `bldRO_ha'`) |
| `hT` | `bldR1P_hT` (`le_rfl`) | none |
| check | `bldR1P_check*` (examples): each lemma type is the type of the field of `(R.b μ1 μ2 hm hp)` for `R : BldR1SMWResNF .. (fin2k_TBrI ..) ..` | -- |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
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

/-- `hte` (`ChAE + nTg <= liveEnd`) from the label placement. -/
theorem bldR1P_hte (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkrtTuChAE I.B0 (I.shape nE) + (I.roG nE CLS).nTg ≤ I.liveEnd :=
  bldR1S_hte (g := I.roG nE CLS) (nl := fun _ => 0) (B0 := I.B0) (z := I.shape nE) (E := I.liveEnd) rfl
    (bldRO_ha' S0.tight H S0.U hset hF hnc hη (fun _ => 0))

/-- **`C`** on the real run, from the radix atom. -/
theorem bldR1P_rC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (hrad : I.fam.rad ≤ I.split.nTag I.steps + 1) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) (μ1 : ℕ → ℤ) (hm : bldLOCMs I μ' nE g lam nl μ1) :
    Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) I.lim.word I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks (bldWM_Dt B H S0.U hnc hη (finishTm S0.U nw nn) sz F).dg
      (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) :=
  bldR1P_C B H S0 (bldWM_Dt B H S0.U hnc hη (finishTm S0.U nw nn) sz F) rfl rfl (fun i _ => rfl)
    (fun i _ => bldRD_hDm B H S0.U hnc hη (finishTm S0.U nw nn) sz F i)
    (bldR1P_hD_of_rad _ (fun i _ => rfl) (by rw [bldR1P_TSDm]; exact hrad)) μ1 hm (bldLOC_hMf B g lam nl)

/-- **`B`** on the real run (input: the `A` field). -/
theorem bldR1P_rB (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (Ab : Sr2lnkrtTuAsB4At (I.N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWF L nc) (sr2lnkreWO L nc) (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA) :
    Sr2lnkrtTuBNum I.lim.word I.lim.space I.Zfront (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (fin2k_h I nE) (sr2lnkreΓ hk hL nc om η I.N I.es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWF L nc) (sr2lnkreWO L nc) (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA :=
  bldR1P_B H S0 Ab

/-- **`hmkTq`** on the real run. -/
theorem bldR1P_rmkTq (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ qf, sr2lnkrtTuAsTFBV (I.shape nE) S0.U.tau qf → ∀ i < (fin2k_h I nE).nF * (fin2k_h I nE).nI,
      sr2lnkrtTuChB8Fl (fin2k_h I nE).nI ((bldWM_Dt B H S0.U hnc hη (finishTm S0.U nw nn) sz F).Q0d.mkT qf) i ≤ I.PA :=
  bldR1P_hmkTq _ (fun _ => rfl) S0.U.tau

/-- **`hexS`** on the real run. -/
theorem bldR1P_rexS (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hNth : bldWM_Nth L nc om η ≤ I.N) :
    ∀ i < 64, fin2k_ex I nE CLS i ≤ I.lim.space :=
  bldR1P_hexS B H S0 hnc hη (bldLN_hO hNth)

/-- **`hLS`** on the real run. -/
theorem bldR1P_rLS (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    fin2k_ex I nE CLS 37 + (fin2k_h I nE).nTg ≤ I.lim.space :=
  bldR1P_hLS H (bldR1P_hte H S0 hset hF hnc hη)

/-- **`hLK`** on the real run. -/
theorem bldR1P_rLK (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuKeep I.PB I.RPGBnd (sr2lnkrtTuLayRCL I.B0 (I.shape nE))
      ((fin2k_h I nE).nI * sr2lnkrtTuXpV (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d.cr (fun _ => 1) (fin2k_h I nE).nT) I.B0 sr2lnkrtTuLayK
      (fin2k_ex I nE CLS 37) (fin2k_h I nE).nTg :=
  bldR1P_hLK _ rfl (bldR1P_hte H S0 hset hF hnc hη)

/-! ## Type checks against the fields of `R.b` (no new content) -/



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
# BLDR1B c: the radix atom `hrad` of `RR1.b.C` above an N-free threshold (`ModSr2LayNestedKindRamTuAsASMBldR1Pc`)

Agent BLDR1B, 2026-12-25. Backups `/tmp/asmBLDR1Bbak/`.

## TABLE
| name | statement | status |
|---|---|---|
| `bldR1P_Nrad L nc` | `2 ^ (bp * sr2lnkwRad L nc)` (`bp = sr2lnkBp L nc`; N-free) | def |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The N-free threshold for the radix atom. -/
def bldR1P_Nrad (L : Sr2LaySpec) (nc : ℕ) : ℕ := 2 ^ (sr2lnkBp L nc * sr2lnkwRad L nc)

/-- Every block type carries at least one tag bit. -/
theorem bldR1P_tagbits {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    {nc : ℕ} (hnc : 0 < nc) (j : Fin L.nb) : 1 ≤ sr2lnksTG L nc j + sr2lnksCH L nc j := by
  obtain ⟨e, -⟩ := sr2lnkw_tag_cnt hk hL nc j
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨_, _, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨_, _, _, _, _, _, hh, _⟩ := sr2lnk_rates_ok hr hb
  have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
  have hkh := H.env_kh
  have hs := sr2LSlack_pos
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hpos : (0 : ℚ) < ((sr2lnksTG L nc j + sr2lnksCH L nc j : ℕ) : ℚ) := by
    rw [e, hK]
    have : (0 : ℚ) < row.k := by linarith
    have : (0 : ℚ) < sr2lnkBp L nc := by exact_mod_cast hbp
    positivity
  have : 0 < sr2lnksTG L nc j + sr2lnksCH L nc j := by exact_mod_cast hpos
  omega

/-- **The radix is below the tag count above `Nrad`.** -/
theorem bldR1P_rad_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    {nc : ℕ} (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hdom : S.dom (es.map (srExchRate N)))
    (hR : bldR1P_Nrad L nc ≤ N) :
    sr2lnkwRad L nc ≤ (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag (sr2lnksT L nc η N es) := by
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  rw [sr2lnkw_nTag_eq]
  set t := sr2lnksT L nc η N es
  set E := t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksTG L nc j + sr2lnksCH L nc j)
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  obtain ⟨-, -, hcov⟩ := sr2lnks_group hL hnc hdom' hLr
  obtain ⟨hlam0, hlamsum⟩ := sr2lnkv_lam hL hdom'
  obtain ⟨hLr1, -⟩ := sr2lnkv_Lr_ge hk hL hη N
  -- `log2 N + 1 <= bp E`
  have h1 : ((Nat.log2 N : ℝ) + 1) ≤ ∑ j : Fin L.nb, ((t * sr2lnksKs L nc η N es j * sr2lnkBp L nc : ℕ) : ℝ) := by
    calc ((Nat.log2 N : ℝ) + 1) ≤ sr2lnksLr L η N := hLr1
      _ = ∑ j : Fin L.nb, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N := by
          rw [← Finset.sum_mul, hlamsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hcov j
  have h2 : ∑ j : Fin L.nb, t * sr2lnksKs L nc η N es j * sr2lnkBp L nc ≤ sr2lnkBp L nc * E := by
    simp only [E, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := bldR1P_tagbits hk hL hnc j
    calc t * sr2lnksKs L nc η N es j * sr2lnkBp L nc
        = sr2lnkBp L nc * (t * (sr2lnksKs L nc η N es j * 1)) := by ring
      _ ≤ sr2lnkBp L nc * (t * (sr2lnksKs L nc η N es j * (sr2lnksTG L nc j + sr2lnksCH L nc j))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this))
  have h3 : Nat.log2 N + 1 ≤ sr2lnkBp L nc * E := by
    have : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ ((sr2lnkBp L nc * E : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      calc ((Nat.log2 N : ℝ) + 1) ≤ _ := h1
        _ ≤ _ := by exact_mod_cast h2
    exact_mod_cast this
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lnkK L * sr2lnkBp L nc); omega
  have h4 : sr2lnkBp L nc * sr2lnkwRad L nc ≤ Nat.log2 N := (Nat.le_log2 hN0).mpr hR
  have h5 : sr2lnkwRad L nc < E := by
    by_contra hc
    have : sr2lnkBp L nc * E ≤ sr2lnkBp L nc * sr2lnkwRad L nc := Nat.mul_le_mul_left _ (by omega)
    omega
  exact (h5.trans (Nat.lt_two_pow_self (n := E))).le

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- **`hrad`** at the instance, above `Nrad`. -/
theorem bldR1P_hrad (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (hR : bldR1P_Nrad L nc ≤ I.N) :
    I.fam.rad ≤ I.split.nTag I.steps + 1 := by
  have e : I.fam.rad = sr2lnkwRad L nc := sr2lnkw_rad_eq
  rw [e]
  exact (bldR1P_rad_le hk hL hnc om hη.le H.hNall.2.1 H.pre.dom hR).trans (Nat.le_succ _)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 v: `RR1` (`BldR1SMWResNF`) on the real run, and `Fin2TopAll3` from the open inputs (`ModSr2LayNestedKindRamTuAsASMBldFin2v`)

| name | content |
|---|---|
| `fin2v_Dt` | the real-run `Dt := bldWM_Dt .. (finishTm S0.U nw nn) sz F` (abbrev) |
| `fin2v_RR1` | `BldR1SMWResNF ..` at `fin2v_Dt` from the pins `hinv hQ hjof hdgA` and the inputs `hrad tR tV`; fields: `hN` `bldR1N_hN`, `C` `bldR1P_rC`, `B` `bldR1P_rB`, `A` `bldR1N_A'`, `hPV1` `bldR1N_hPV1`, `hnP` `bldR1N_hnP`, `T1 := PA`, `hLamT hT1Z` `bldR1P_*`, `hexS hLS hLK hmkTq` `bldR1P_r*`, `hpool0` `bldR1N_hpool0`, `hT` `bldR1P_hT`, `Tf := doneIB`, `hsub` `bldR1N_hsubG`, `hf` `bldR1N_hfJ` |
| `Fin2VTies` | the open chain-B ties `tR ∧ tV` (verbatim from `bldR1N_hfJ`) |
| `fin2v_F0'`, `fin2v_sz'`, `fin2v_F` | witnesses (`sz0 := default`, `F0'.inv0 := finishInv0`) and the real-run `sz' F` |
| `fin2v_in3` | `hrad` + `Fin2VTies` at the witnesses -> `Fin2TopIn3` |
| `BldFinalResMY'N` | `BldFinalResMY'` with binder `max (max Nth NthKe) (bldR1P_Nrad L nc) <= Ne` |
| `Fin2VOpen`, `fin2v_MYN` | the open inputs (only `tR tV`, universally) and `Fin2VOpen -> BldFinalResMY'N` (`hrad` = `bldR1P_hrad`) |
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

/-- The real-run `Dt` (abbrev). -/
abbrev fin2v_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Sr2lnkrtTuAsASMBldBData :=
  bldWM_Dt B H S0.U hnc hη (finishTm S0.U nw nn) sz F

/-- **`RR1` on the real run** from the pins and the open inputs `hrad tR tV`. -/
def fin2v_RR1 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne')
    (hnc : 0 < nc) (hη : 0 < η) (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (nl : ℕ → ℕ)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hNth : bldWM_Nth L nc om η ≤ I.N)
    (hQ : BldGQTie I (fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d) (hinv : (fin2v_Dt B H S0 hnc hη nw nn sz F).inv0 = I.finishInv0)
    (hjof : ∀ τ j, (fin2v_Dt B H S0 hnc hη nw nn sz F).jofv τ j = (I.label.jOf τ j).elim 0 fun j => j.val + 1)
    (hdgA : ∀ i, (fin2v_Dt B H S0 hnc hη nw nn sz F).dg i = (sr2lcDigits I.φ).getD i 0)
    (hrad : I.fam.rad ≤ I.split.nTag I.steps + 1)
    (tR : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((fin2v_Dt B H S0 hnc hη nw nn sz F).rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((fin2v_Dt B H S0 hnc hη nw nn sz F).dg) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr fun _ => 1) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS)) τ ρ f)
    (tV : ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((fin2v_Dt B H S0 hnc hη nw nn sz F).vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((fin2v_Dt B H S0 hnc hη nw nn sz F).dg) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr fun _ => 1)) τ ρ f) :
    BldR1SMWResNF (I := I) (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) nl
      (fin2k_TBrI (hk := hk) (hL := hL) (om := om) I nE CLS (fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d)
      B H S0.U Tl (fin2v_Dt B H S0 hnc hη nw nn sz F) hnc hη :=
  ⟨fun μ1 μ2 hm hp =>
    { hN := bldR1N_hN H
      C := bldR1P_rC B H S0 hnc hη nw nn sz F hrad _ _ _ μ1 hm
      B := bldR1P_rB H S0 (bldR1N_A' H hnc hη)
      A := bldR1N_A' H hnc hη
      hPV1 := bldR1N_hPV1
      hnP := bldR1N_hnP S0.U
      T1 := I.PA
      hLamT := bldR1P_hLamT
      hT1Z := bldR1P_hT1Z H hnc hη
      hexS := bldR1P_rexS B H S0 hnc hη hNth
      hLS := bldR1P_rLS H S0 hset hF hnc hη
      hLK := bldR1P_rLK B H S0 hset hF hnc hη _ sz F
      hmkTq := bldR1P_rmkTq B H S0 hnc hη nw nn sz F
      hpool0 := bldR1N_hpool0 B H hnc hη.le _ _ _ (bldLOC_liveE I nE S0) μ1 hm
      hT := bldR1P_hT _
      Tf := _
      hsub := bldR1N_hsubG
      hf := bldR1N_hfJ B H S0.U (fin2v_Dt B H S0 hnc hη nw nn sz F) hnc hη _ hQ
        (S0.hEge.trans (S0.hlay.2.le.trans (by unfold EDG; omega))) hinv hp tR tV hjof hdgA }⟩


/-- The two open value ties of chain B (`tR`, `tV`, verbatim from `bldR1N_hfJ`; BLDR1 option (a) makes them `rfl`/pointwise). -/
def Fin2VTies (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Prop :=
  (∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((fin2v_Dt B H S0 hnc hη nw nn sz F).rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((fin2v_Dt B H S0 hnc hη nw nn sz F).dg) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr fun _ => 1) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS)) τ ρ f) ∧
  (∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((fin2v_Dt B H S0 hnc hη nw nn sz F).vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((fin2v_Dt B H S0 hnc hη nw nn sz F).dg) (((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I S0.U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (S0.U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((fin2v_Dt B H S0 hnc hη nw nn sz F).Q0d).cr fun _ => 1)) τ ρ f)

deriving instance Inhabited for Sr2lnkrexE

instance fin2v_instSz : Inhabited sr2lnkrtTuAsWP6cSz := ⟨by constructor <;> exact default⟩
instance fin2v_instCfg : Inhabited Sr2lnkrtTuAsNU1Cfg := ⟨by constructor <;> exact default⟩
instance fin2v_instQ : Inhabited Sr2lnkrtTuAsTLFDat := ⟨by constructor <;> exact default⟩
instance fin2v_instL : Inhabited Sr2lnkrexrL := ⟨by constructor <;> exact default⟩
instance fin2v_instB : Inhabited Sr2lnkrtTuAsASMBldBData := ⟨by constructor <;> exact default⟩

/-- The witness `F0'` (`inv0 := finishInv0`; the other fields are overwritten or unused). -/
def fin2v_F0' (I : Sr2lnkrtTuAsASMCase A) : Sr2lnkrtTuAsASMBldBData := { (default : Sr2lnkrtTuAsASMBldBData) with inv0 := I.finishInv0 }

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- The real-run `sz'` at the witnesses. -/
abbrev fin2v_sz' (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) : sr2lnkrtTuAsWP6cSz :=
  finishSize S0.U (bldWM_Dt B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
      (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc))
      (fin2_F0 B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
        (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc)) (fin2v_F0' J) S0))
    (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc))
    (fin2_maskR B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
      (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc))
      (fin2_F0 B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
        (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc)) (fin2v_F0' J) S0) S0)

/-- The real-run `F` at the witnesses. -/
abbrev fin2v_F (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) : Sr2lnkrtTuAsASMBldBData :=
  finishData B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
    (fin2v_sz' (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)
    (fin2_F0 B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
      (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc)) (fin2v_F0' J) S0)
    (fin2k_T0 (hk := hk) (hL := hL) (om := om) B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
      (fin2v_sz' (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)
      (fin2_F0 B H S0.U hnc hη (finishTm S0.U (finishNw (J.shape nE)) (finishNn (J.shape nE)))
        (fin2_seed (hk := hk) (hL := hL) (om := om) J default nE CLS (bldPS_WmW L nc)) (fin2v_F0' J) S0) (J.shape nE).nT)

/-- `Fin2TopIn3` from `hrad` and the ties at the witnesses (pins `hQ hinv hjof hdgA` by `rfl`). -/
theorem fin2v_in3 (hNth : bldWM_Nth L nc om η ≤ J.N) (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (hrad : J.fam.rad ≤ J.split.nTag J.steps + 1)
    (T : Fin2VTies (hk := hk) (hL := hL) (om := om) B H S0 hnc hη (finishNw (J.shape nE)) (finishNn (J.shape nE))
      (fin2v_sz' (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)
      (fin2v_F (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)) :
    Fin2TopIn3 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0 :=
  ⟨default, fin2v_F0' J, ⟨fin2v_RR1 B H S0 (tlC L nc om Ne) hnc hη _ _ _ _ _ hset hF hNth
    (bldG_Q0d_tie J _ _) rfl (fun _ _ => rfl) (fun _ => rfl) hrad T.1 T.2⟩⟩


end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- `BldFinalResMY'` with the extra threshold `bldR1P_Nrad L nc` in the `Ne` binder. -/
def BldFinalResMY'N : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η)) (bldR1P_Nrad L nc) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      ∃ (nb TBr : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
        (RR1 : Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := I) (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d) TBr B H S0.U
          (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη),
        Nonempty (BldFinalResAtMY' B H S0.U S0 (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη tm nb TBr)

/-- **The open inputs** (binders of `BldFinalResMY'N`): only the chain-B ties `tR tV` at the witnesses' real run. -/
def Fin2VOpen : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η)) (bldR1P_Nrad L nc) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      Fin2VTies (hk := hk) (hL := hL) (om := om) B H S0 hnc hη (finishNw (I.shape nE)) (finishNn (I.shape nE))
        (fin2v_sz' (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)
        (fin2v_F (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0)

/-- `Fin2VOpen -> BldFinalResMY'N` (per run: `hrad` = `bldR1P_hrad` at `Nrad <= Ne <= N`, then `fin2v_in3`, `fin2u_in`, `fin2t_in`, `fin2r_At`). -/
theorem fin2v_MYN : Fin2VOpen → BldFinalResMY'N := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hN3 hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  have T := R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hN3 hKe hCe hTed I H r μ' CLS nE nT B S0 TF hpos
  have hNI : Ne ≤ I.N := (Neu_ge L nc om Ne).trans (neu_le hset hF hnc hη Ce Ke Ne I H)
  have hNth : max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ I.N := (le_max_left _ _).trans (hN3.trans hNI)
  have hR : bldR1P_Nrad L nc ≤ I.N := (le_max_right _ _).trans (hN3.trans hNI)
  have X3 := fin2v_in3 hset hF hnc hη Ce Ke Ne ((le_max_left _ _).trans hNth) B H S0 (bldR1P_hrad H hnc hη hR) T
  have X2 := fin2u_in hset hF hnc hη Ce Ke Ne ((le_max_left _ _).trans hNth) hom B H S0 TF X3
  have X1 := fin2t_in hset hF hnc hη Ce Ke Ne hCe hTed hKe he hom ((le_max_right _ _).trans hNth) B H S0 X2
  obtain ⟨sz0, F0', WmW, nb, hWmW, hnb, hgap, hdn, hB, ⟨RR⟩, ⟨X⟩⟩ := X1
  exact ⟨nb, _, _, _, _, RR, ⟨fin2r_At hset hF hnc hη Ce Ke Ne B H S0 _ hom
    ((le_max_left _ _).trans hNth) sz0 F0' WmW nb hWmW hnb hgap hdn hB X⟩⟩


end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 w: `BuildKe` at the raised threshold (`+ bldR1P_Nrad`) from `BldFinalResMY'N` (`ModSr2LayNestedKindRamTuAsASMBldFin2w`)

| name | content |
|---|---|
| `fin2w_Ne` | `max Ne (max (max Nth NthKe) (bldR1P_Nrad L nc))` (the instance threshold; `sr2_final_buildKe2MX` used `max Ne (max Nth NthKe)`) |
| `fin2w_buildKe` | `BldFinalResMY'N -> BuildKe (2 <= ·)`: the body of `sr2_final_buildKe2MX` at `Neu (fin2w_Ne ..)`, with `bldNX_MY'_toMY` and `bldR1S_MY_toMX` inlined (both pointwise in `Ne`) |
| `fin2w_tu` | `Fin2VOpen -> Sr2lnkraTuHom` (`sr2lnkrtTuAsASM_of_positive2`, `fin2v_MYN`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase
open Light

/-- The raised instance threshold. -/
noncomputable abbrev fin2w_Ne (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Ne : ℕ) : ℕ :=
  max Ne (max (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η)) (bldR1P_Nrad L nc))

/-- **`BuildKe (2 <= ·)` from `BldFinalResMY'N`** (copy of `sr2_final_buildKe2MX` at `fin2w_Ne`, MY' -> MY -> MX inlined). -/
theorem fin2w_buildKe (R : BldFinalResMY'N) : BuildKe (2 ≤ ·) := by
  intro S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hKe hCe hTed
  have hTed2 : ∀ N es, fin2w_Ne L nc om η Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es) :=
    fun N es h hd => hTed N es ((le_max_left _ _).trans h) hd
  refine ⟨design L nc om, Neu L nc om (fin2w_Ne L nc om η Ne), (le_max_left _ _).trans (Neu_ge L nc om _), ?_⟩
  intro I H r μ' CLS nE nT B hpos
  have hN : Neu L nc om (fin2w_Ne L nc om η Ne) ≤ I.N := neu_le hset hF hnc hη Ce Ke (fin2w_Ne L nc om η Ne) I H
  have hNth : max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ I.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((Neu_ge L nc om _).trans hN))
  have hlk := helpers_lookup hset hF hnc hη Ce Ke (fin2w_Ne L nc om η Ne) I H
  have hlk2 := H.lookups
  have hplace : BldRZPlace I :=
    ⟨hlk.2.2.2, (sr2lnkrtTuAsWP1_place (Sr2lnkrtTuAsPrefill.prefix_at H.hin)).2.2.2.2.2.2.2.1,
      hlk.1, hlk.2.1, hlk.2.2.1, hlk2.1, hlk2.2.1, hlk2.2.2.1⟩
  obtain ⟨S0⟩ := bldB_start H B hpos hset har hF hnc hom hη he (desC L nc om _).hthr
  obtain ⟨TF⟩ := bldB_tailFacts (tlC L nc om _) H B S0.U S0.tight hset hF hnc hη hN
  obtain ⟨nb, TBr, tm, sz, F, RR, ⟨X'⟩⟩ := R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke
    (fin2w_Ne L nc om η Ne) (le_max_right _ _) hKe hCe hTed2 I H r μ' CLS nE nT B S0 TF hpos
  -- MY' -> MY (`bldNX_MY'_toMY`)
  have X := X'.toMY (tm0 := tm) (sz := sz) ⟨rfl, rfl, fun i _ => rfl, hom⟩ rfl rfl rfl
  -- MY -> MX (`bldR1S_MY_toMX`)
  have hNe : Neu L nc om (fin2w_Ne L nc om η Ne) ≤ I.N := hN
  have hksT : ∀ g < L.nb, (((bldWM_Dt B H S0.U hnc hη tm sz F).ks g : ℕ) : ℤ) =
      (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0 := fun g hg => by
    show ((I.geo.ks g : ℕ) : ℤ) = _
    exact bldRB_hksT B H g hg
  have hte := bldR1S_hte (g := I.roG nE CLS) (nl := bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d)
    (B0 := I.B0) (z := I.shape nE) (E := I.liveEnd) rfl
    (bldRO_ha' S0.tight H S0.U hset hF hnc hη (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d))
  have RR1 := RR.toMW (fun h ex B0 z => Classical.choice (bldR1S_prog hset hF hnc hη Ce Ke _ I H h ex B0 z)) hte
    S0 TF hNe X.hexB rfl hksT X.RgB
    (bldLOC2_toRPK tm sz rfl rfl hksT (fun i _ => rfl) (fun i _ => bldRD_hDm B H S0.U hnc hη tm sz F i) rfl X.htmT X.des X.tt
      (desC L nc om _) (fun _ => rfl) (bldRZ_gdes L nc om) TF hNe (X.XB.toX rfl) X.hwbB X.hnbB)
  have XM := X.toMX rfl
  -- the rest of `sr2_final_buildKe2MX`
  have hA := design_good (m := m) hset hF hnc hη Ce Ke (fin2w_Ne L nc om η Ne) hCe hTed2
  obtain ⟨sy, h1, h2, h3, h4⟩ := bldMW_sy' B H S0.U (tlC L nc om _) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη har S0 TF hset hF
    (neu_addr hset hF hnc hη Ce Ke _ I H)
    ((XM.toAt (bldR1S_hD hset hF hnc hη Ce Ke _ I H) rfl).toRI hpos TF hset hF hA hKe hNth (desC L nc om _) (fun _ => rfl) (bldRZ_gdes L nc om) hN (fun _ => rfl) hplace RR1)
  exact Sr2lnkrtTuAsASMCase.positive_of_cpyI sy h1 h2 h3 h4

/-- **`Sr2lnkraTuHom` from the open inputs** (only the chain-B ties `tR tV`). -/
theorem fin2w_tu : Fin2VOpen → Sr2lnkraTuHom :=
  fun R => sr2lnkrtTuAsASM_of_positive2 (fin2w_buildKe (fin2v_MYN R))


end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 x: the nested kind from the open chain-B ties (`ModSr2LayNestedKindRamTuAsASMBldFin2x`)

| name | content |
|---|---|
| `fin2v_kind` | `Fin2VOpen -> type_of% @sr2lnk_kind` (`sr2lnk_kind_of_tu_hom (fin2w_tu ..)`) |
-/
set_option autoImplicit false
namespace APSPResearch.Modular.SharedRows
open Sr2lnkrtTuAsBldA

/-- **The nested kind** from the open inputs `Fin2VOpen` (chain-B ties `tR tV` only). -/
theorem fin2v_kind : Fin2VOpen → stub_pi% @sr2lnk_kind.stmt :=
  fun R => sr2lnk_kind_of_tu_hom (fin2w_tu R)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1 N j: the chain-B ties `tV`, `tR` at the real `Dt` (option (a)) (`ModSr2LayNestedKindRamTuAsASMBldR1Nj`)

Agent BLDR1, 2026-12-25. Option (a): `bldRD_Dt` sets `vofB/rclB := bldR1N_vofC/rclC H U hnc hη` (`BldR1Ni`), the literal chain-B
values at the canonical `dg` (`bldRD_Dt1`), `mkX` (`bldH_canon`), `cr = label.cR` and `lamx := EnLamOf`. Hence on every
`bldWM_Dt .. tm sz F` (which does not override `dg Q0d vofB rclB`) `tV` holds by `rfl`, and `tR` holds by `rfl` once
`Q0d.mkT qfc = sr2lnktMk` (true at `finishTm`, whose `mkT := fun _ => sr2lnktMk I.split I.steps`).
-/
set_option autoImplicit false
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

theorem bldR1N_tV_WM (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((bldWM_Dt B H U hnc hη tm sz F).vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((bldWM_Dt B H U hnc hη tm sz F).dg) (((bldWM_Dt B H U hnc hη tm sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr fun _ => 1)) τ ρ f :=
  fun _ _ _ _ _ _ => rfl

theorem bldR1N_tR_WM (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (hmk : (bldWM_Dt B H U hnc hη tm sz F).Q0d.mkT (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT) = fun κ g => sr2lnktMk (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) κ g) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((bldWM_Dt B H U hnc hη tm sz F).rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((bldWM_Dt B H U hnc hη tm sz F).dg) (((bldWM_Dt B H U hnc hη tm sz F).Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (((bldWM_Dt B H U hnc hη tm sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη tm sz F).Q0d).cr fun _ => 1) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS)) τ ρ f := by
  intro τ _ ρ _ f _
  rw [hmk]
  rfl

theorem bldR1N_tV_fin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).vofB) τ ρ f = (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).dg) (((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr fun _ => 1)) τ ρ f :=
  fun _ _ _ _ _ _ => rfl

theorem bldR1N_tR_fin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) (nw nn : ℕ) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ τ < (I.shape nE).nT, ∀ ρ < sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr (fun _ => 1) τ, ∀ f < (I.shape nE).nI,
      ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).rclB) τ ρ f = (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkrtTuLayHv (I.B0) (I.shape nE) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) (I.PA) ((I.numJ) / (I.nP) + 1) 2 (I.PA) (I.EDG) (I.POOL) (I.fullQ nE).numR) (sr2lnkreΓ hk hL nc om η (I.N) (I.es)).ks ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).dg) (((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).mkT (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).mkX (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) (sr2lnkrtTuAsASMBldI_qfc (U.tau) (I.shape nE).nE (I.shape nE).nT)) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).nBlk (sr2lnksT L nc η (I.N) (I.es))) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ)) (sr2lnktYOf (sr2lnkreZ hk hL nc om η (I.N) (I.es)) (sr2lnksT L nc η (I.N) (I.es)) ((sr2lnkreZ hk hL nc om η (I.N) (I.es)).fp (sr2lnksT L nc η (I.N) (I.es)) (I.φ))) (I.inst) (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) τ).2.2.1).card) (sr2lnkrtTuXpV ((bldWM_Dt B H U hnc hη (finishTm U nw nn) sz F).Q0d).cr fun _ => 1) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS)) τ ρ f :=
  fun _ _ _ _ _ _ => rfl


theorem bldR1N_hjof_fin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    ∀ τ j, (bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)).jofv τ j =
      (I.label.jOf τ j).elim 0 fun j => j.val + 1 := fun _ _ => rfl

end
end Sr2lnkrtTuAsASMCase


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| item | role |
|---|---|
| `sr2lnk_kind_final` | `type_of% @sr2lnk_kind`, from `fin2v_kind` (BldFin2x) with the chain-B ties `tR`/`tV` by `bldR1N_tR_fin`/`bldR1N_tV_fin` (BldR1Nj, `rfl` on the real run) |
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Sr2lnkrtTuAsBldA Sr2lnkrtTuAsASMCase

theorem sr2lnk_kind_final : stub_pi% @sr2lnk_kind.stmt :=
  fin2v_kind (by
    intro S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hN hKe hCe hT I H r μ' CLS nE nT B S0 TF hpos
    exact ⟨bldR1N_tR_fin B H S0.U hnc hη _ _ _ _, bldR1N_tV_fin B H S0.U hnc hη _ _ _ _⟩)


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
# Hub2 piece callee: the accumulator computes `Sr2HubPiece2.val` (`ModSr2Hub2CallAccSem`)

Part of `sr2hb2_pieceLib`. If the records `0 … Lf.length − 1` list the masked full child
solutions without repetition, `rd c` is the read of the receiver cell of record `c`, and the
`PRE` range of record `c` lists the pools `pre v i d` of its solution (`hK`), then the count and
name sum that `sr2hcAcc_ends` adds at slot `q` are the two components of `pc.val q`
(`sr2hc_acc_eq_val`). `sr2hcIn_eq_card` turns a `PreMem` range into the count `hK`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Pool count of a `PRE` range listing the multiset `m`. -/
lemma sr2hcIn_eq_card {nP : ℕ} {μ : ℕ → ℤ} {PRE lo n base q : ℕ} {pv : ℕ → ℕ}
    (m : Multiset (Fin nP))
    (hseg : (((List.range n).map fun t => μ (PRE + lo + t) : List ℤ) : Multiset ℤ) =
      m.map fun a => (a.val : ℤ))
    (hpv : ∀ t < n, μ (PRE + lo + t) = (pv (lo + t) : ℤ)) :
    sr2hcIn pv base lo n q = (m.filter fun a => base + a.val = q).card := by
  classical
  have h1 : sr2hcIn pv base lo n q =
      ((List.range n).map fun t => μ (PRE + lo + t)).countP
        (fun x : ℤ => decide ((base : ℤ) + x = q)) := by
    unfold sr2hcIn
    rw [List.countP_map, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun t ht => ?_
    have := hpv t (List.mem_range.1 ht)
    simp only [Function.comp_apply, this]
    exact decide_eq_decide.2 (by constructor <;> intro h <;> omega)
  rw [h1, ← Multiset.coe_countP, hseg, Multiset.countP_map]
  congr 1
  refine Multiset.filter_congr fun a _ => ?_
  constructor <;> intro h <;> omega

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

open Classical in
/-- The tally read at the receiver cell of a child solution, if any (unique under `hridx`). -/
noncomputable def readOf (s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w) : Option (Fin E.R) :=
  if h : ∃ r : Fin E.R, E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j then
    some (Classical.choose h) else none

lemma readOf_spec (hu : ∀ r₁ r₂ : Fin E.R, E.readBlk r₁ = E.readBlk r₂ → E.readI r₁ = E.readI r₂ →
      r₁ = r₂) (s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w) (r : Fin E.R) :
    pc.readOf s = some r ↔ E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j := by
  classical
  unfold readOf
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · rintro hr; cases hr; exact hc
    · rintro ⟨h1, h2⟩
      exact congrArg some (hu _ _ (hc.1.trans h1.symm) (hc.2.trans h2.symm))
  · simp only [false_iff]
    rintro ⟨h1, h2⟩; exact h ⟨r, h1, h2⟩

/-- The read index at the receiver cell of a child solution is its `readOf` (`-1` if none). -/
lemma readIdx_readOf {N0 kThreshNum : ℕ} {planNeed : List ℕ → Need}
    (hE : E.Ok N0 kThreshNum planNeed) (s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w) :
    E.μ2 (E.READ_IDX + ((pc.vRMap s.v).val * E.x.n + (pc.iMap s.j).val)) =
      match (pc.readOf s).map Fin.val with | some r => (r : ℤ) | none => -1 := by
  have hu := sr2hp_reads_unique hE
  rcases h : pc.readOf s with _ | r
  · simp only [Option.map_none]
    rw [← add_assoc]
    refine hE.hridx_none _ _ fun r ⟨h1, h2⟩ => ?_
    have := (pc.readOf_spec hu s r).2 ⟨h1, h2⟩
    rw [h] at this; cases this
  · obtain ⟨h1, h2⟩ := (pc.readOf_spec hu s r).1 h
    simp only [Option.map_some]
    rw [← add_assoc, ← h1, ← h2]; exact hE.hridx r

/-- Pools of solution `s` landing at slot `q` under read `r`. -/
def cntAt (s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w) (r : Fin E.R) (q : Fin (E.R * nPools)) :
    ℕ :=
  ((pc.pre s.v s.i s.d).filter fun a => sr2hbSlot E nPools r a = q).card

/-- The debit pairs of solution × read. -/
abbrev sr2hcA : Finset (SrSol pc.R_rect pc.J_rect pc.I_slab E.w × Fin E.R) :=
  ((srListSolsMasked pc.child pc.childMask) ×ˢ (Finset.univ : Finset (Fin E.R))).filter
      fun sr => E.readBlk sr.2 = pc.vRMap sr.1.v ∧ E.readI sr.2 = pc.iMap sr.1.j

lemma deb_filter_eq (q : Fin (E.R * nPools)) :
    pc.deb.filter (fun x => x.1 = q) = (pc.sr2hcA).val.bind fun sr =>
      ((pc.pre sr.1.v sr.1.i sr.1.d).filter fun a => sr2hbSlot E nPools sr.2 a = q).map
        fun a => (sr2hbSlot E nPools sr.2 a, (pc.jMap sr.1.i).val) := by
  unfold deb
  rw [Multiset.filter_bind]
  refine Multiset.bind_congr fun sr _ => ?_
  rw [Multiset.filter_map]; rfl

lemma deb_card (q : Fin (E.R * nPools)) :
    (pc.deb.filter (fun x => x.1 = q)).card = ∑ sr ∈ pc.sr2hcA, pc.cntAt sr.1 sr.2 q := by
  rw [deb_filter_eq, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_map]
  rfl

lemma deb_sum (q : Fin (E.R * nPools)) :
    ((pc.deb.filter (fun x => x.1 = q)).map (·.2)).sum =
      ∑ sr ∈ pc.sr2hcA, pc.cntAt sr.1 sr.2 q * (pc.jMap sr.1.i).val := by
  rw [deb_filter_eq, Multiset.map_bind, Multiset.sum_bind]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul]
  rfl

/-- Weighted form over the records. -/
lemma sr2hc_weighted
    (hu : ∀ r₁ r₂ : Fin E.R, E.readBlk r₁ = E.readBlk r₂ → E.readI r₁ = E.readI r₂ → r₁ = r₂)
    (sols : List (SrSol pc.R_rect pc.J_rect pc.I_slab E.w)) (hnd : sols.Nodup)
    (hset : sols.toFinset = srListSolsMasked pc.child pc.childMask)
    (rd : ℕ → Option ℕ) (lo hi pv : ℕ → ℕ) (g : SrSol pc.R_rect pc.J_rect pc.I_slab E.w → ℕ)
    (gc : ℕ → ℕ)
    (hrd : ∀ c (hc : c < sols.length), rd c = (pc.readOf sols[c]).map Fin.val)
    (hK : ∀ c (hc : c < sols.length) (r : Fin E.R) (q : Fin (E.R * nPools)),
      sr2hcIn pv (r.val * nPools) (lo c) (hi c - lo c) q.val = pc.cntAt sols[c] r q)
    (hgc : ∀ c (hc : c < sols.length), gc c = g sols[c])
    (q : Fin (E.R * nPools)) :
    ∑ c ∈ Finset.range sols.length, gc c * sr2hcK rd lo hi pv nPools c q.val =
      ∑ sr ∈ pc.sr2hcA, pc.cntAt sr.1 sr.2 q * g sr.1 := by
  classical
  let φ : SrSol pc.R_rect pc.J_rect pc.I_slab E.w → ℕ := fun s =>
    match pc.readOf s with
    | some r => pc.cntAt s r q * g s
    | none => 0
  have hL : ∑ c ∈ Finset.range sols.length, gc c * sr2hcK rd lo hi pv nPools c q.val =
      (sols.map φ).sum := by
    refine sr2hps_sum_range_list φ sols _ fun c hc => ?_
    simp only [φ, sr2hcK, hrd c hc, hgc c hc]
    rcases pc.readOf sols[c] with _ | r
    · simp
    · simp only [Option.map_some]; rw [hK c hc r q, mul_comm]
  have hR : ∑ sr ∈ pc.sr2hcA, pc.cntAt sr.1 sr.2 q * g sr.1 =
      ∑ s ∈ srListSolsMasked pc.child pc.childMask, φ s := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [φ]
    rcases hs : pc.readOf s with _ | r0
    · refine Finset.sum_eq_zero fun r _ => ?_
      refine ite_eq_right_iff.2 fun hP => absurd hP ?_
      rintro ⟨hP, hP'⟩
      have := (pc.readOf_spec hu s r).2 ⟨hP, hP'⟩
      rw [hs] at this; cases this
    · have hiff : ∀ r : Fin E.R, (E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j) ↔
          r = r0 := fun r => by
        rw [← pc.readOf_spec hu s r, hs]
        exact ⟨fun h => (Option.some.inj h).symm, fun h => by rw [h]⟩
      simp only [hiff]
      rw [Finset.sum_eq_single r0 (fun b _ hb => by simp [hb]) (by simp)]
      simp
  rw [hL, hR, ← hset, List.sum_toFinset _ hnd]

/-- **The accumulator computes `pc.val`.** -/
theorem sr2hc_acc_eq_val
    (hu : ∀ r₁ r₂ : Fin E.R, E.readBlk r₁ = E.readBlk r₂ → E.readI r₁ = E.readI r₂ → r₁ = r₂)
    (sols : List (SrSol pc.R_rect pc.J_rect pc.I_slab E.w)) (hnd : sols.Nodup)
    (hset : sols.toFinset = srListSolsMasked pc.child pc.childMask)
    (rd : ℕ → Option ℕ) (lo hi pv jm : ℕ → ℕ)
    (hrd : ∀ c (hc : c < sols.length), rd c = (pc.readOf sols[c]).map Fin.val)
    (hK : ∀ c (hc : c < sols.length) (r : Fin E.R) (q : Fin (E.R * nPools)),
      sr2hcIn pv (r.val * nPools) (lo c) (hi c - lo c) q.val = pc.cntAt sols[c] r q)
    (hjm : ∀ c (hc : c < sols.length), jm c = (pc.jMap sols[c].i).val)
    (q : Fin (E.R * nPools)) :
    (sr2hcCnt rd lo hi pv nPools sols.length q.val : ℤ) = (pc.val q).1 ∧
      (sr2hcSum rd lo hi pv jm nPools sols.length q.val : ℤ) = (pc.val q).2 := by
  classical
  have hval : pc.val q = (((pc.deb.filter fun x => x.1 = q).card : ℤ),
      (((pc.deb.filter fun x => x.1 = q).map (·.2)).sum : ℤ) +
        ((pc.deb.filter fun x => x.1 = q).card : ℤ)) := by
    unfold val sr2hbDebVal; rw [sr2hp_slotVal_apply]
  have hcnt := pc.sr2hc_weighted hu sols hnd hset rd lo hi pv (fun _ => 1) (fun _ => 1) hrd hK
    (fun _ _ => rfl) q
  have hsum := pc.sr2hc_weighted hu sols hnd hset rd lo hi pv (fun s => (pc.jMap s.i).val + 1)
    (fun c => jm c + 1) hrd hK (fun c hc => by rw [hjm c hc]) q
  have hs2 : ((pc.deb.filter (fun x => x.1 = q)).map fun x => ((x.2 : ℕ) : ℤ)).sum =
      ((∑ sr ∈ pc.sr2hcA, pc.cntAt sr.1 sr.2 q * (pc.jMap sr.1.i).val : ℕ) : ℤ) := by
    rw [← deb_sum, Nat.cast_multiset_sum, Multiset.map_map]; rfl
  rw [hval, deb_card]
  simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def] at hs2 ⊢
  rw [hs2]
  unfold sr2hcCnt sr2hcSum
  simp only [one_mul, mul_one] at hcnt
  rw [hsum, hcnt]
  refine ⟨rfl, ?_⟩
  push_cast [mul_add, Finset.sum_add_distrib]
  simp only [mul_one]

end Sr2HubPiece2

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
# Hub2 piece callee: the final accumulation step (`ModSr2Hub2CallAccStep`)

Part of `sr2hb2_pieceLib`. Shared by both modes: once the masked full child solutions `Lf`
(duplicate-free) lie as position records `[v, i, q, j, l]` at `OUT ≥ SCR` (`q = pos s` an `E`
position of the solution's key in the cell `(v, i)` of the child CSR), and memory below `SCR`
is the piece call's entry memory `μp`, `call iAcc […] ;; ret 0` adds `pc.val` to `ACC_*`
(`Sr2HubPiece2.sr2hcS4_ends`).

* `sr2hcAcc_meets`: the accumulator as a call.
* `sr2hc_free_addr`: a cell that some frozen memory may not change arbitrarily (its value is
  constrained by `InMem`) lies outside the free tally region.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `t`-th five-word record of a flat list. -/
lemma sr2hc_flatMap5 {α : Type*} {f : α → List ℤ} (hf : ∀ x, (f x).length = 5) :
    ∀ (L : List α) (t r : ℕ) (ht : t < L.length), r < 5 →
      (L.flatMap f)[5 * t + r]? = (f L[t])[r]?
  | [], _, _, ht, _ => by simp at ht
  | x :: L, t, r, ht, hr => by
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hf]; exact hr)]
    | succ t =>
      rw [List.getElem?_append_right (by rw [hf]; omega), hf]
      rw [show 5 * (t + 1) + r - 5 = 5 * t + r by omega]
      exact sr2hc_flatMap5 hf L t r (by simp at ht; omega) hr

/-- The accumulator as a call. -/
theorem sr2hcAcc_meets {lim : Limits} {P : Program} {pr d : ℕ}
    {nSols SOLS VR_MAP I_MAP J_MAP PRE_OFF READ_IDX n nP ACC_CNT ACC_SUM PRE S : ℕ}
    {vv ii qq jj vr im jm lo hi pv : ℕ → ℕ} {rd : ℕ → Option ℕ} {μ : ℕ → ℤ}
    (hp : P[pr]? = some sr2hcAccBody)
    (hin : Sr2hcAccIn lim μ nSols SOLS VR_MAP I_MAP J_MAP PRE_OFF READ_IDX n nP ACC_CNT ACC_SUM PRE
      S vv ii qq jj vr im jm lo hi pv rd) :
    Meets lim P pr d
      [(nSols : ℤ), SOLS, VR_MAP, I_MAP, J_MAP, PRE_OFF, READ_IDX, n, nP, ACC_CNT, ACC_SUM, PRE] μ
      (∑ c ∈ Finset.range nSols, (120 + 40 * (hi c - lo c)) + 30) fun _ μ' =>
        (∀ q < S, μ' (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcCnt rd lo hi pv nP nSols q ∧
          μ' (ACC_SUM + q) = μ (ACC_SUM + q) + sr2hcSum rd lo hi pv jm nP nSols q) ∧
        (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2hcAccBody
  refine sr_next (∑ c ∈ Finset.range nSols, (120 + 40 * (hi c - lo c)) + 20)
    (sr2hcAcc_ends hin) (by omega) ?_
  rintro ⟨l, m⟩ hpost
  have := hin.hsw
  exact Ends.setLast hpost (by simp [Expr.Safe]; omega) (by light_time)

/-- A cell whose value some frozen memory cannot take freely lies outside the free tally
region. -/
lemma sr2hc_free_addr {E : Sr2PlanEnv} {AUX_END : ℕ} {img μp : ℕ → ℤ} {a : ℕ}
    (hp : sr2hbFrozen E AUX_END img μp) {P : (ℕ → ℤ) → Prop}
    (hP : ∀ μ, sr2hbFrozen E AUX_END img μ → P μ) (x : ℤ) (hx : ¬ P (Function.update μp a x)) :
    a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨ E.ctx.NPIECES_CELL ≤ a ∨ AUX_END ≤ a := by
  by_contra hne
  simp only [not_or, not_lt, not_le] at hne
  refine hx (hP _ fun b hb hcase => ?_)
  have : b ≠ a := by rintro rfl; omega
  rw [Function.update_of_ne this]; exact hp b hb hcase

/-- The lift's position of a solution key is its `E` position in the cell `(v, i)`. -/
lemma sr2hc_hpos {R J I w : ℕ} {inst : SrListInst R J I w} {μ μL : ℕ → ℤ}
    {csr : SrListCsr inst μ} {cOff : ℕ → ℕ} (h : Sr2hcCellOK csr cOff)
    (hag : ∀ q < csr.eOff R, μL (csr.E_D + q) = μ (csr.E_D + q))
    (s : SrSol R J I w) (hs : s.d ∈ inst.E s.v s.i) :
    csr.eOff s.v.val ≤ sr2hcPos μL csr.E_D cOff s ∧
      sr2hcPos μL csr.E_D cOff s < csr.eOff (s.v.val + 1) ∧
      csr.eI (sr2hcPos μL csr.E_D cOff s) = s.i ∧ csr.eD (sr2hcPos μL csr.E_D cOff s) = s.d := by
  obtain ⟨q, hq1, hq2, hqd⟩ := (h.mem s.v s.i s.d).1 hs
  have hlt := h.lt_tot s.v s.i
  have hex : ∃ q, cOff (s.v.val * J + s.i.val) ≤ q ∧ q < cOff (s.v.val * J + s.i.val + 1) ∧
      μL (csr.E_D + q) = (s.d.val : ℤ) :=
    ⟨q, hq1, hq2, by rw [hag q (by omega)]; exact hqd⟩
  obtain ⟨p1, p2, p3⟩ := sr2hcPos_spec hex
  set ps := sr2hcPos μL csr.E_D cOff s
  obtain ⟨r1, r2⟩ := h.row s.v s.i p1 p2
  have hpR : ps < csr.eOff R := by omega
  refine ⟨r1, r2, h.hcol s.v s.i ps p1 p2, ?_⟩
  have := (csr.he_mem ps hpR).2
  rw [← hag ps hpR, p3] at this
  exact ZMod.val_injective _ (by exact_mod_cast this.symm)

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- `CellMem` gives a cell-grouped CSR (offsets as in memory). -/
lemma cellOK_of_mem {μ : ℕ → ℤ} {csr : SrListCsr pc.child μ} (h : pc.CellMem μ csr) :
    ∃ cOff : ℕ → ℕ, Sr2hcCellOK csr cOff ∧
      (∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ)) ∧
      pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR := by
  obtain ⟨cOff, h1, h2, h3, h4, h5⟩ := h
  exact ⟨cOff, ⟨h1, h2, h4⟩, h3, h5⟩

end Sr2HubPiece2

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- Masked full solutions pay at most `Iw` pool visits. -/
lemma sols_pre_le_Iw :
    ∑ s ∈ srListSolsMasked pc.child pc.childMask, Multiset.card (pc.pre s.v s.i s.d) ≤ pc.Iw := by
  classical
  unfold Iw
  refine Finset.sum_le_sum_of_subset fun s hs => ?_
  rw [mem_srListSolsMasked] at hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  rw [← map_add, hs.2.2.2]

/-- The `E`-offset cells of a frozen-invariant CSR: under any other frozen memory that differs
only at `a`, if `a` is no offset cell, the offsets agree. -/
lemma eOff_agree {μ μ' : ℕ → ℤ} (csr : SrListCsr pc.child μ) (csr' : SrListCsr pc.child μ')
    (hE : csr'.E_OFF = csr.E_OFF) (hagree : ∀ v ≤ pc.R_rect, μ' (csr.E_OFF + v) = μ (csr.E_OFF + v)) :
    ∀ v ≤ pc.R_rect, csr'.eOff v = csr.eOff v := fun v hv => by
  have h1 := csr'.heOff_mem v hv
  have h2 := csr.heOff_mem v hv
  rw [hE, hagree v hv, h2] at h1
  exact_mod_cast h1.symm


/-- Under `InMem` for every frozen memory: the `E_OFF` cells, the `PRE_OFF` cells and the
`PRE` ranges of a CSR of a frozen memory `μp` are outside the free tally region. -/
lemma pre_free {AUX_END : ℕ} {img μp : ℕ → ℤ}
    (hmemAll : ∀ μ, sr2hbFrozen E AUX_END img μ → pc.InMem μ) (hp : sr2hbFrozen E AUX_END img μp)
    (csr : SrListCsr pc.child μp) (hcsr : pc.CsrOK μp csr) {preOff : ℕ → ℕ}
    (hpo : ∀ q ≤ csr.eOff pc.R_rect, μp (pc.PRE_OFF + q) = (preOff q : ℤ)) :
    (∀ v ≤ pc.R_rect, pc.E_OFF + v < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨
      E.ctx.NPIECES_CELL ≤ pc.E_OFF + v ∨ AUX_END ≤ pc.E_OFF + v) ∧
    (∀ q ≤ csr.eOff pc.R_rect, pc.PRE_OFF + q < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨
      E.ctx.NPIECES_CELL ≤ pc.PRE_OFF + q ∨ AUX_END ≤ pc.PRE_OFF + q) ∧
    (∀ (v : Fin pc.R_rect) (q t : ℕ), csr.eOff v.val ≤ q → q < csr.eOff (v.val + 1) →
      t < preOff (q + 1) - preOff q →
      pc.PRE + preOff q + t < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨
      E.ctx.NPIECES_CELL ≤ pc.PRE + preOff q + t ∨ AUX_END ≤ pc.PRE + preOff q + t) := by
  have hEO : csr.E_OFF = pc.E_OFF := hcsr.2.1
  -- an offset cell cannot hold `-1`
  have hoff : ∀ a, ∀ v ≤ pc.R_rect, a = pc.E_OFF + v → ¬ pc.InMem (Function.update μp a (-1)) := by
    intro a v hv ha hI
    obtain ⟨csr', hc'⟩ := InMem.csr pc hI
    have h1 := csr'.heOff_mem v hv
    rw [hc'.2.1, ← ha, Function.update_self] at h1
    omega
  -- otherwise the offsets agree
  have hagree : ∀ a, (∀ v ≤ pc.R_rect, a ≠ pc.E_OFF + v) →
      ∀ (hI : pc.InMem (Function.update μp a (-1))),
      ∀ (csr' : SrListCsr pc.child (Function.update μp a (-1))), pc.CsrOK _ csr' →
        ∀ v ≤ pc.R_rect, csr'.eOff v = csr.eOff v := by
    intro a ha _ csr' hc' v hv
    refine pc.eOff_agree csr csr' (hc'.2.1.trans hEO.symm) (fun v hv => ?_) v hv
    rw [hEO, Function.update_of_ne (Ne.symm (ha v hv))]
  -- `PRE_OFF` cells cannot hold `-1` either
  have hpoff : ∀ a, ∀ q ≤ csr.eOff pc.R_rect, a = pc.PRE_OFF + q →
      ¬ pc.InMem (Function.update μp a (-1)) := by
    intro a q hq ha hI
    by_cases hE : ∃ v ≤ pc.R_rect, a = pc.E_OFF + v
    · obtain ⟨v, hv, hav⟩ := hE; exact hoff a v hv hav hI
    push_neg at hE
    obtain ⟨csr', hc'⟩ := InMem.csr pc hI
    have hR := hagree a hE hI csr' hc' pc.R_rect le_rfl
    obtain ⟨pO', -, -, hm', -⟩ := hc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 := hm' q (by rw [hR]; exact hq)
    rw [← ha, Function.update_self] at h1
    omega
  refine ⟨fun v hv => sr2hc_free_addr hp hmemAll (-1) (hoff _ v hv rfl),
    fun q hq => sr2hc_free_addr hp hmemAll (-1) (hpoff _ q hq rfl), ?_⟩
  intro v q t hq1 hq2 ht
  refine sr2hc_free_addr hp hmemAll (-1) fun hI => ?_
  set a := pc.PRE + preOff q + t with ha
  by_cases hE : ∃ v ≤ pc.R_rect, a = pc.E_OFF + v
  · obtain ⟨v, hv, hav⟩ := hE; exact hoff a v hv hav hI
  by_cases hP : ∃ q' ≤ csr.eOff pc.R_rect, a = pc.PRE_OFF + q'
  · obtain ⟨q', hq', hav⟩ := hP; exact hpoff a q' hq' hav hI
  push_neg at hE hP
  obtain ⟨csr', hc'⟩ := InMem.csr pc hI
  have hR : ∀ v ≤ pc.R_rect, csr'.eOff v = csr.eOff v := hagree a hE hI csr' hc'
  obtain ⟨pO', -, -, hm', -, -, -, hmul'⟩ := hc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvR : v.val + 1 ≤ pc.R_rect := v.isLt
  have hqR : q + 1 ≤ csr.eOff pc.R_rect := le_trans hq2 (csr.eOff_mono_le hvR le_rfl)
  have hpo' : ∀ q' ≤ csr.eOff pc.R_rect, pO' q' = preOff q' := fun q' hq' => by
    have h1 := hm' q' (by rw [hR pc.R_rect le_rfl]; exact hq')
    rw [Function.update_of_ne (Ne.symm (hP q' hq')), hpo q' hq'] at h1
    exact_mod_cast h1.symm
  have hmv := hmul' v q (by rw [hR v.val (by omega)]; exact hq1)
    (by rw [hR (v.val + 1) hvR]; exact hq2)
  rw [hpo' q (by omega), hpo' (q + 1) hqR] at hmv
  have hin : (-1 : ℤ) ∈ (((List.range (preOff (q + 1) - preOff q)).map fun t =>
      Function.update μp a (-1) (pc.PRE + preOff q + t) : List ℤ) : Multiset ℤ) := by
    rw [Multiset.mem_coe, List.mem_map]
    exact ⟨t, List.mem_range.2 ht, by rw [← ha, Function.update_self]⟩
  rw [hmv, Multiset.mem_map] at hin
  obtain ⟨b, -, hb⟩ := hin
  omega


set_option maxHeartbeats 8000000 in
/-- **The accumulation step.** -/
theorem sr2hcS4_ends {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : E.Ok N0 kT planNeed)
    {Prog : Program} {iAcc d xF xO y : ℕ} (hp : Prog[iAcc]? = some sr2hcAccBody)
    (hd : d < E.lim.depth)
    {AUX_END : ℕ} {img : ℕ → ℤ} (hmemAll : ∀ μ, sr2hbFrozen E AUX_END img μ → pc.InMem μ)
    (hAUX : E.PLAN_SCR ≤ AUX_END) (hscr : AUX_END ≤ pc.SCR)
    {μent μp : ℕ → ℤ} {raw acc : Fin (E.R * nPools) → ℤ × ℤ}
    (hpm : Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw acc μp)
    (himg : ∀ a, a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) → img a = μent a)
    (hword : ∀ q, 0 ≤ (acc q).1 ∧ 0 ≤ (acc q).2 ∧ (acc q + pc.val q).1 ≤ E.lim.word ∧
      (acc q + pc.val q).2 ≤ E.lim.word)
    (hnP : 0 < nPools) (hnPB : nPools ≤ 2 ^ E.B)
    (hsw : (E.lim.space : ℤ) ≤ E.lim.word) (hw5 : (5 : ℤ) ≤ E.lim.word)
    (htab : pc.VR_MAP + pc.R_rect ≤ pc.SCR ∧ pc.I_MAP + pc.I_slab ≤ pc.SCR ∧
      pc.J_MAP + pc.J_rect ≤ pc.SCR)
    {loc μ : ℕ → ℤ} (hlow : ∀ a < pc.SCR, μ a = μp a)
    (csr : SrListCsr pc.child μp) (hcsr : pc.CsrOK μp csr)
    (pos : SrSol pc.R_rect pc.J_rect pc.I_slab E.w → ℕ)
    (hpos : ∀ s ∈ srListSolsMasked pc.child pc.childMask, csr.eOff s.v.val ≤ pos s ∧
      pos s < csr.eOff (s.v.val + 1) ∧ csr.eI (pos s) = s.i ∧ csr.eD (pos s) = s.d)
    (Lf : List (SrSol pc.R_rect pc.J_rect pc.I_slab E.w)) (hnd : Lf.Nodup)
    (hset : Lf.toFinset = srListSolsMasked pc.child pc.childMask)
    {OUT : ℕ} (hOUT : pc.SCR ≤ OUT) (hOsp : OUT + 5 * Lf.length ≤ E.lim.space)
    (hseg : Seg μ OUT (Lf.flatMap (sr2hcPW pos)))
    (hlF : loc xF = (Lf.length : ℤ)) (hlO : loc xO = (OUT : ℤ))
    (h9 : loc 9 = (pc.VR_MAP : ℤ)) (h10 : loc 10 = (pc.I_MAP : ℤ)) (h12 : loc 12 = (pc.J_MAP : ℤ))
    (h13 : loc 13 = (pc.PRE_OFF : ℤ)) (h14 : loc 14 = (pc.PRE : ℤ))
    (h18 : loc 18 = (E.READ_IDX : ℤ))
    (h29 : loc 29 = (E.x.n : ℤ)) (h31 : loc 31 = (nPools : ℤ))
    (h32 : loc 32 = (E.ctx.ACC_CNT : ℤ)) (h33 : loc 33 = (E.ctx.ACC_SUM : ℤ)) :
    Ends E.lim Prog d
      (.call iAcc [v xF, v xO, v 9, v 10, v 12, v 13, v 18, v 29, v 31, v 32, v 33, v 14] y ;;
        .set 0 (k 0)) ⟨loc, μ⟩ (120 * Lf.length + 40 * pc.Iw + 80)
      (fun σ => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) σ.mem) := by
  classical
  obtain ⟨haux, hra, hst, hout⟩ := hpm
  have hfrz : sr2hbFrozen E AUX_END img μp := fun a ha hcase => by
    rcases hcase with h | h
    · rw [hout a (by rw [hE.hout]; omega), himg a h]
    · exact haux a h ha
  have hIM := hmemAll μp hfrz
  obtain ⟨hVA, hIMap, -, hJMap, -⟩ := hIM
  have hl1 := hE.hl1; have hl2 := hE.hl2; have hl3 := hE.hl3; have hl4 := hE.hl4
  have hl5 := hE.hl5; have hl6 := hE.hl6; have hl7 := hE.hl7
  have hRn := hE.hRn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRI, hHF⟩ := hE.hcsrLay
  set X := E.x.n * E.x.n * 2 ^ E.B with hX
  have hS : E.R * nPools ≤ X := Nat.mul_le_mul hRn hnPB
  have hnn : E.x.n * E.x.n ≤ X := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hn2 : E.x.n ≤ E.x.n * E.x.n := Nat.le_mul_self _
  have hfz : ∀ a, (∀ μ, sr2hbFrozen E AUX_END img μ → μ a = μp a) →
      a < E.ctx.RAW_OUT - 3 * X ∨ E.ctx.NPIECES_CELL ≤ a ∨ AUX_END ≤ a :=
    fun a h => sr2pc_frozen_addr h
  have hVRf : ∀ r' : Fin pc.R_rect, ∀ μ, sr2hbFrozen E AUX_END img μ →
      μ (pc.VR_MAP + r'.val) = μp (pc.VR_MAP + r'.val) := fun r' μ hμ => by
    rw [(hmemAll μ hμ).1 r', hVA r']
  have hIf : ∀ i' : Fin pc.I_slab, ∀ μ, sr2hbFrozen E AUX_END img μ →
      μ (pc.I_MAP + i'.val) = μp (pc.I_MAP + i'.val) := fun i' μ hμ => by
    rw [(hmemAll μ hμ).2.1 i', hIMap i']
  have hJf : ∀ j' : Fin pc.J_rect, ∀ μ, sr2hbFrozen E AUX_END img μ →
      μ (pc.J_MAP + j'.val) = μp (pc.J_MAP + j'.val) := fun j' μ hμ => by
    rw [(hmemAll μ hμ).2.2.2.1 j', hJMap j']
  have hOUT_ne : ∀ a, (a < E.ctx.RAW_OUT - 3 * X ∨ E.ctx.NPIECES_CELL ≤ a ∨ AUX_END ≤ a) →
      sr2hcOut E.ctx.ACC_CNT E.ctx.ACC_SUM (E.R * nPools) a := by
    intro a ha; constructor <;> omega
  -- the pool preimages
  obtain ⟨preOff, hpo0, hpoM, hpoMem, hpoN, hPOs, hPs, hpoMul⟩ :=
    hcsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hfE, hfPO, hfP⟩ := pc.pre_free hmemAll hfrz csr hcsr hpoMem
  have hmonoP : ∀ {a b : ℕ}, a ≤ b → b ≤ csr.eOff pc.R_rect → preOff a ≤ preOff b :=
    fun hab hb => sr2hpr_mono_le hpoM hab hb
  have hLsub : ∀ s ∈ Lf, s ∈ srListSolsMasked pc.child pc.childMask := fun s hs => by
    rw [← hset]; exact List.mem_toFinset.2 hs
  have hposR : ∀ s ∈ Lf, pos s + 1 ≤ csr.eOff pc.R_rect := fun s hs => by
    have := (hpos s (hLsub s hs)).2.1
    have := csr.eOff_mono_le (show s.v.val + 1 ≤ pc.R_rect from s.v.isLt) le_rfl
    omega
  -- the multiset of a record
  have hms : ∀ s ∈ Lf, (((List.range (preOff (pos s + 1) - preOff (pos s))).map fun t =>
      μp (pc.PRE + preOff (pos s) + t) : List ℤ) : Multiset ℤ) =
        (pc.pre s.v s.i s.d).map fun a => (a.val : ℤ) := fun s hs => by
    obtain ⟨a1, a2, a3, a4⟩ := hpos s (hLsub s hs)
    have := hpoMul s.v (pos s) a1 a2
    rwa [a3, a4] at this
  have hval : ∀ s ∈ Lf, ∀ t < preOff (pos s + 1) - preOff (pos s),
      ∃ a : Fin nPools, a ∈ pc.pre s.v s.i s.d ∧ μp (pc.PRE + preOff (pos s) + t) = (a.val : ℤ) :=
    fun s hs t ht => by
      have hin : μp (pc.PRE + preOff (pos s) + t) ∈ (((List.range (preOff (pos s + 1) -
          preOff (pos s))).map fun t => μp (pc.PRE + preOff (pos s) + t) : List ℤ) : Multiset ℤ) :=
        Multiset.mem_coe.2 (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
      rw [hms s hs, Multiset.mem_map] at hin
      obtain ⟨a, ha, he⟩ := hin
      exact ⟨a, ha, he.symm⟩
  have hlen : ∀ s ∈ Lf, preOff (pos s + 1) - preOff (pos s) = Multiset.card (pc.pre s.v s.i s.d) :=
    fun s hs => by
      have := congrArg Multiset.card (hms s hs)
      simpa using this
  -- record data
  set nS := Lf.length with hnS
  let vv := sr2pcAt Lf fun s => s.v.val
  let ii := sr2pcAt Lf fun s => s.i.val
  let qq := sr2pcAt Lf pos
  let jj := sr2pcAt Lf fun s => s.j.val
  let vr := sr2pcAt Lf fun s => (pc.vRMap s.v).val
  let im := sr2pcAt Lf fun s => (pc.iMap s.j).val
  let jm := sr2pcAt Lf fun s => (pc.jMap s.i).val
  let lo : ℕ → ℕ := fun c => preOff (qq c)
  let hi : ℕ → ℕ := fun c => preOff (qq c + 1)
  let pv : ℕ → ℕ := fun t => (μp (pc.PRE + t)).toNat
  let rd : ℕ → Option ℕ := fun c => (Lf[c]?).bind fun s => (pc.readOf s).map Fin.val
  have hrd_eq : ∀ c (hc : c < nS), rd c = (pc.readOf Lf[c]).map Fin.val := fun c hc => by
    simp [rd, List.getElem?_eq_getElem hc]
  have hmemc : ∀ c (hc : c < nS), Lf[c] ∈ Lf := fun c hc => List.getElem_mem hc
  have hpvv : ∀ c (hc : c < nS), ∀ t < hi c - lo c,
      ∃ a : Fin nPools, a ∈ pc.pre Lf[c].v Lf[c].i Lf[c].d ∧
        μp (pc.PRE + (lo c + t)) = (pv (lo c + t) : ℤ) ∧ pv (lo c + t) = a.val := by
    intro c hc t ht
    simp only [lo, hi, qq, sr2pcAt_of_lt hc] at ht ⊢
    obtain ⟨a, ha, he⟩ := hval _ (hmemc c hc) t ht
    rw [← add_assoc, he]
    exact ⟨a, ha, by simp [pv, ← add_assoc, he], by simp [pv, ← add_assoc, he]⟩
  have hu := sr2hp_reads_unique hE
  have hK : ∀ c (hc : c < nS) (r : Fin E.R) (q : Fin (E.R * nPools)),
      sr2hcIn pv (r.val * nPools) (lo c) (hi c - lo c) q.val = pc.cntAt Lf[c] r q := by
    intro c hc r q
    have hseg' := hms _ (hmemc c hc)
    have e1 : lo c = preOff (pos Lf[c]) := by simp only [lo, qq, sr2pcAt_of_lt hc]
    have e2 : hi c = preOff (pos Lf[c] + 1) := by simp only [hi, qq, sr2pcAt_of_lt hc]
    rw [← e1, ← e2] at hseg'
    rw [sr2hcIn_eq_card (PRE := pc.PRE) _ hseg' fun t ht => by
      obtain ⟨a, -, he, -⟩ := hpvv c hc t ht; rw [add_assoc]; exact he]
    unfold cntAt
    congr 1
    refine Multiset.filter_congr fun a _ => ?_
    simp only [sr2hbSlot, Fin.ext_iff]
  obtain ⟨hcntv, hsumv⟩ : (∀ q : Fin (E.R * nPools),
      (sr2hcCnt rd lo hi pv nPools nS q.val : ℤ) = (pc.val q).1) ∧
      (∀ q : Fin (E.R * nPools),
      (sr2hcSum rd lo hi pv jm nPools nS q.val : ℤ) = (pc.val q).2) :=
    ⟨fun q => (pc.sr2hc_acc_eq_val hu Lf hnd hset rd lo hi pv jm hrd_eq hK
      (fun c hc => sr2pcAt_of_lt hc) q).1,
     fun q => (pc.sr2hc_acc_eq_val hu Lf hnd hset rd lo hi pv jm hrd_eq hK
      (fun c hc => sr2pcAt_of_lt hc) q).2⟩
  have hRIDX : ∀ c < nS, E.READ_IDX + (vr c * E.x.n + im c) < E.READ_IDX + E.x.n * E.x.n := by
    intro c hc
    simp only [vr, im, sr2pcAt_of_lt hc]
    have := sr2pl_idx_lt (pc.vRMap Lf[c].v).isLt (pc.iMap Lf[c].j).isLt
    omega
  have hqq : ∀ c (hc : c < nS), qq c + 1 ≤ csr.eOff pc.R_rect := fun c hc => by
    simp only [qq, sr2pcAt_of_lt hc]; exact hposR _ (hmemc c hc)
  have hhiN : ∀ c (hc : c < nS), lo c ≤ hi c ∧ hi c ≤ pc.nPre := fun c hc => by
    have := hqq c hc
    exact ⟨hmonoP (Nat.le_succ _) this, le_trans (hmonoP this le_rfl) hpoN⟩
  have hSCRsp : ∀ c < nS, pc.SCR + 1 ≤ E.lim.space := fun c hc => by omega
  -- the cost
  have hcost : ∑ c ∈ Finset.range nS, (hi c - lo c) ≤ pc.Iw := by
    have : ∑ c ∈ Finset.range nS, (hi c - lo c) =
        (Lf.map fun s => Multiset.card (pc.pre s.v s.i s.d)).sum :=
      sr2hps_sum_range_list _ Lf _ fun c hc => by
        simp only [lo, hi, qq, sr2pcAt_of_lt hc]; exact hlen _ (hmemc c hc)
    rw [this, ← List.sum_toFinset _ hnd, hset]
    exact pc.sols_pre_le_Iw
  have hin : Sr2hcAccIn E.lim μ nS OUT pc.VR_MAP pc.I_MAP pc.J_MAP pc.PRE_OFF E.READ_IDX E.x.n
      nPools E.ctx.ACC_CNT E.ctx.ACC_SUM pc.PRE (E.R * nPools) vv ii qq jj vr im jm lo hi pv rd := {
    hrec := fun c hc => by
      have hf : ∀ s, (sr2hcPW pos s).length = 5 := fun s => rfl
      have g : ∀ r (hr : r < 5) (z : ℤ), (sr2hcPW pos Lf[c])[r]? = some z →
          μ (OUT + (5 * c + r)) = z := fun r hr z hz =>
        Seg.getSome hseg ((sr2hc_flatMap5 hf Lf c r hc hr).trans hz)
      simp only [vv, ii, qq, jj, sr2pcAt_of_lt hc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using g 0 (by norm_num) _ rfl
      · simpa [add_assoc] using g 1 (by norm_num) _ rfl
      · simpa [add_assoc] using g 2 (by norm_num) _ rfl
      · simpa [add_assoc] using g 3 (by norm_num) _ rfl
    hvr := fun c hc => by
      simp only [vv, vr, sr2pcAt_of_lt hc]
      have := Lf[c].v.isLt
      rw [hlow _ (by omega)]; exact hVA Lf[c].v
    him := fun c hc => by
      simp only [jj, im, sr2pcAt_of_lt hc]
      have := Lf[c].j.isLt
      rw [hlow _ (by omega)]; exact hIMap Lf[c].j
    hjm := fun c hc => by
      simp only [ii, jm, sr2pcAt_of_lt hc]
      have := Lf[c].i.isLt
      rw [hlow _ (by omega)]; exact hJMap Lf[c].i
    hrd := fun c hc => by
      have hlt := hRIDX c hc
      rw [hlow _ (by omega), hst _ (by rw [hE.hstat]; omega), hrd_eq c hc]
      simp only [vr, im, sr2pcAt_of_lt hc]
      exact pc.readIdx_readOf hE Lf[c]
    hpo := fun c hc => by
      have := hqq c hc
      refine ⟨?_, ?_, (hhiN c hc).1⟩
      · rw [hlow _ (by omega)]; exact hpoMem _ (by omega)
      · rw [hlow _ (by omega)]; exact hpoMem _ this
    hpv := fun c hc t h1 h2 => by
      obtain ⟨a, -, he, -⟩ := hpvv c hc (t - lo c) (by omega)
      rw [show lo c + (t - lo c) = t by omega] at he
      have := (hhiN c hc).2
      rw [hlow _ (by omega)]; exact he
    hslot := fun c hc r hr => by
      rw [hrd_eq c hc] at hr
      obtain ⟨r0, -, rfl⟩ := Option.map_eq_some_iff.1 hr
      have h2 : r0.val < E.R * nPools := lt_of_lt_of_le r0.isLt (Nat.le_mul_of_pos_right _ hnP)
      have h3 : r0.val * nPools + nPools ≤ E.R * nPools := by
        have := Nat.mul_le_mul_right nPools (show r0.val + 1 ≤ E.R from r0.isLt)
        rw [Nat.succ_mul] at this; exact this
      refine ⟨h2, by omega, fun t h1 h4 => ?_⟩
      obtain ⟨a, -, -, he⟩ := hpvv c hc (t - lo c) (by omega)
      rw [show lo c + (t - lo c) = t by omega] at he
      have := a.isLt
      omega
    hjmw := fun c hc => by
      simp only [jm, sr2pcAt_of_lt hc]
      have := (pc.jMap Lf[c].i).isLt
      have := hRIDX c hc
      have : E.READ_IDX + E.x.n * E.x.n ≤ E.lim.space := by omega
      have : ((pc.jMap Lf[c].i).val + 1 : ℤ) ≤ (E.lim.space : ℤ) := by exact_mod_cast (by omega)
      push_cast; omega
    hsp := fun c hc => by
      have hRI2 := hRIDX c hc
      have hq := hqq c hc
      have hh := hhiN c hc
      simp only [vv, ii, jj, sr2pcAt_of_lt hc]
      have := Lf[c].v.isLt; have := Lf[c].i.isLt; have := Lf[c].j.isLt
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun t _ h2 => by omega⟩
    hdisj := fun c hc => by
      have hq := hqq c hc
      have hh := hhiN c hc
      have hRI2 := hRIDX c hc
      have e1 := hOUT_ne _ (hfz _ (hVRf Lf[c].v))
      have e3 := hOUT_ne _ (hfz _ (hIf Lf[c].j))
      have e4 := hOUT_ne _ (hfz _ (hJf Lf[c].i))
      have eP0 := hOUT_ne _ (hfPO (qq c) (by omega))
      have eP1 := hOUT_ne _ (hfPO (qq c + 1) hq)
      simp only [vv, ii, jj, sr2pcAt_of_lt hc]
      refine ⟨hOUT_ne _ (Or.inr (Or.inr (by omega))), hOUT_ne _ (Or.inr (Or.inr (by omega))),
        hOUT_ne _ (Or.inr (Or.inr (by omega))), hOUT_ne _ (Or.inr (Or.inr (by omega))),
        e1, e3, e4, ⟨by omega, by omega⟩, eP0, by simpa [add_assoc] using eP1, fun t h1 h2 => ?_⟩
      have hm := hmemc c hc
      have hpS := hpos _ (hLsub _ hm)
      have := hfP Lf[c].v (pos Lf[c]) (t - lo c) hpS.1 hpS.2.1 (by
        simp only [lo, hi, qq, sr2pcAt_of_lt hc] at h1 h2 ⊢; omega)
      simp only [lo, qq, sr2pcAt_of_lt hc] at h1 this
      rw [show pc.PRE + preOff (pos Lf[c]) + (t - preOff (pos Lf[c])) = pc.PRE + t by omega]
        at this
      exact hOUT_ne _ this
    hspA := ⟨by omega, by omega⟩
    hAA := Or.inl (by omega)
    hword := fun q hq => by
      obtain ⟨-, -, a1, a2⟩ := hra ⟨q, hq⟩
      obtain ⟨w1, w2, w3, w4⟩ := hword ⟨q, hq⟩
      rw [hlow _ (by omega), hlow _ (by omega), a1, a2, hcntv ⟨q, hq⟩, hsumv ⟨q, hq⟩]
      exact ⟨w1, w2, w3, w4⟩
    hsw := hsw
    hw5 := hw5 }
  have hM := sr2hcAcc_meets (P := Prog) (d := d + 1) hp hin
  have hsum : ∑ c ∈ Finset.range nS, (120 + 40 * (hi c - lo c)) = 120 * nS +
      40 * ∑ c ∈ Finset.range nS, (hi c - lo c) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm,
      Finset.mul_sum]
  refine Ends.callThen hM ?_ ⟨by simp [Expr.Safe], by
      simp [Expr.val, hlF, hlO, h9, h10, h12, h13, h14, h18, h29, h31, h32, h33]⟩ hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro r μ' ⟨hacc, hkeep⟩
  refine Ends.setLast ?_ (by simp [Expr.Safe]; omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  have hk : ∀ a < pc.SCR, (a < E.ctx.ACC_CNT ∨ E.ctx.ACC_SUM + E.R * nPools ≤ a) →
      μ' a = μp a := by
    intro a h ha
    rw [hkeep a (by omega) (by omega), hlow a h]
  refine ⟨fun a h1 h2 => ?_, fun q => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · show μ' a = img a
    rw [hk a (by omega) (Or.inr (by omega))]; exact haux a h1 h2
  · obtain ⟨b1, b2, b3, b4⟩ := hra q
    have hq := q.isLt
    obtain ⟨c1, c2⟩ := hacc q.val hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · show μ' _ = _; rw [hk _ (by omega) (Or.inl (by omega))]; exact b1
    · show μ' _ = _; rw [hk _ (by omega) (Or.inl (by omega))]; exact b2
    · show μ' _ = _
      rw [c1, hlow _ (by omega), b3, hcntv q]; rfl
    · show μ' _ = _
      rw [c2, hlow _ (by omega), b4, hsumv q]; rfl
  · show μ' a = E.μ2 a
    have := (hE.hstat a).1 ha
    rw [hk a (by omega) (Or.inl (by omega))]; exact hst a ha
  · show μ' a = μent a
    have : a < E.ctx.RAW_OUT - 3 * X := by rw [hE.hout] at ha; omega
    rw [hk a (by omega) (Or.inl (by omega))]; exact hout a ha

end Sr2HubPiece2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece callee, mode 0: scratch layout (`ModSr2HubPieceCallLay`)

Part of `sr2hb_pieceLib_done` (task (d)). The mode-0 driver works on the 36 descriptor words
(locals `0..35`, `Sr2HubPiece.descWords`) and first computes (locals `36..67`, `sr2pcS1`):
`RJ, RI, JI, Qr = 2^wRed, H = 2^s, QH, RJI`, then the scratch addresses from `SCR` on:

```
X (extractor out):  XT[JI] XEO[R+1] XEI[eOut] XED[eOut] XEC[RJ+1] XLO[RI+1] XLV[lOut] XRH[I] XRD[I]
Y (reduce/encode):  YT[JI] YEO[R+1] YEI[eOut] YED[eOut] SEEN[Qr] YLV[lOut]
child records:      SOLS[5·RJI]
down / lift:        DIV[QH] KEY[RJI] OFF[RJ+1] CUR[RJ] VAL[RJI] HEAD[Qr] NEXT[eOut] OUT[5·RJI]
child scratch:      FR = SCR + 64·(RJ + RI + JI + eOut + lOut + 2·QH + RJI + 1)   (`Ok.hneed`)
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)






end Sr2HubPiece

/-- The layout step: two powers, then the products and addresses (locals `36..67`). -/
def sr2pcS1 (iPow : ℕ) : Stmt :=
  .set 36 (v 1 *' v 3) ;;
  .set 37 (v 1 *' v 2) ;;
  .set 38 (v 3 *' v 2) ;;
  .call iPow [v 7] 39 ;;
  .call iPow [v 8] 40 ;;
  .set 41 (v 39 *' v 40) ;;
  .set 42 (v 36 *' v 2) ;;
  .set 43 (v 19) ;;
  .set 44 (v 43 +' v 38) ;;
  .set 45 (v 44 +' v 1 +' k 1) ;;
  .set 46 (v 45 +' v 21) ;;
  .set 47 (v 46 +' v 21) ;;
  .set 48 (v 47 +' v 36 +' k 1) ;;
  .set 49 (v 48 +' v 37 +' k 1) ;;
  .set 50 (v 49 +' v 22) ;;
  .set 51 (v 50 +' v 2) ;;
  .set 52 (v 51 +' v 2) ;;
  .set 53 (v 52 +' v 38) ;;
  .set 54 (v 53 +' v 1 +' k 1) ;;
  .set 55 (v 54 +' v 21) ;;
  .set 56 (v 55 +' v 21) ;;
  .set 57 (v 56 +' v 39) ;;
  .set 58 (v 57 +' v 22) ;;
  .set 59 (v 58 +' k 5 *' v 42) ;;
  .set 60 (v 59 +' v 41) ;;
  .set 61 (v 60 +' v 42) ;;
  .set 62 (v 61 +' v 36 +' k 1) ;;
  .set 63 (v 62 +' v 36) ;;
  .set 64 (v 63 +' v 42) ;;
  .set 65 (v 64 +' v 39) ;;
  .set 66 (v 65 +' v 21) ;;
  .set 67 (v 19 +' k 64 *' (v 36 +' v 37 +' v 38 +' v 21 +' v 22 +' k 2 *' v 41 +' v 42 +' k 1))

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)





end Sr2HubPiece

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
# Hub2 piece callee, mode 0: scratch layout (`ModSr2Hub2CallLay`)

Part of `sr2hb2_pieceLib`. Copy of `ModSr2HubPieceCallLay` for `Sr2HubPiece2`: the same 32
computed locals `36..67` (`sr2pcS1`, reused: descriptor words `1, 2, 3, 7, 8, 19, 21, 22` sit
at the same positions in `Sr2HubPiece2.descWords`). The `X` region is kept but unused (the
callee reads the child CSR in memory).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

def lRJ : ℕ := pc.R_rect * pc.J_rect
def lRI : ℕ := pc.R_rect * pc.I_slab
def lJI : ℕ := pc.J_rect * pc.I_slab
def lQr : ℕ := 2 ^ pc.wRed
def lH : ℕ := 2 ^ pc.s
def lQH : ℕ := pc.lQr * pc.lH
def lRJI : ℕ := pc.lRJ * pc.I_slab
def lXT : ℕ := pc.SCR
def lXEO : ℕ := pc.lXT + pc.lJI
def lXEI : ℕ := pc.lXEO + pc.R_rect + 1
def lXED : ℕ := pc.lXEI + pc.eOut
def lXEC : ℕ := pc.lXED + pc.eOut
def lXLO : ℕ := pc.lXEC + pc.lRJ + 1
def lXLV : ℕ := pc.lXLO + pc.lRI + 1
def lXRH : ℕ := pc.lXLV + pc.lOut
def lXRD : ℕ := pc.lXRH + pc.I_slab
def lYT : ℕ := pc.lXRD + pc.I_slab
def lYEO : ℕ := pc.lYT + pc.lJI
def lYEI : ℕ := pc.lYEO + pc.R_rect + 1
def lYED : ℕ := pc.lYEI + pc.eOut
def lSEEN : ℕ := pc.lYED + pc.eOut
def lYLV : ℕ := pc.lSEEN + pc.lQr
def lSOLS : ℕ := pc.lYLV + pc.lOut
def lDIV : ℕ := pc.lSOLS + 5 * pc.lRJI
def lKEY : ℕ := pc.lDIV + pc.lQH
def lOFF : ℕ := pc.lKEY + pc.lRJI
def lCUR : ℕ := pc.lOFF + pc.lRJ + 1
def lVAL : ℕ := pc.lCUR + pc.lRJ
def lHEAD : ℕ := pc.lVAL + pc.lRJI
def lNEXT : ℕ := pc.lHEAD + pc.lQr
def lOUT : ℕ := pc.lNEXT + pc.eOut
def lFR : ℕ := pc.SCR + 64 * (pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH +
  pc.lRJI + 1)

/-- The 32 computed locals `36..67`. -/
def lVals : List ℕ :=
  [pc.lRJ, pc.lRI, pc.lJI, pc.lQr, pc.lH, pc.lQH, pc.lRJI, pc.lXT, pc.lXEO, pc.lXEI, pc.lXED,
    pc.lXEC, pc.lXLO, pc.lXLV, pc.lXRH, pc.lXRD, pc.lYT, pc.lYEO, pc.lYEI, pc.lYED, pc.lSEEN,
    pc.lYLV, pc.lSOLS, pc.lDIV, pc.lKEY, pc.lOFF, pc.lCUR, pc.lVAL, pc.lHEAD, pc.lNEXT, pc.lOUT,
    pc.lFR]

/-- The locals after the layout step. -/
def L1 (POOL_IN : ℕ) : List ℤ := pc.descWords POOL_IN ++ pc.lVals.map (fun x : ℕ => (x : ℤ))

/-- The layout ends below the child scratch. -/
lemma lOUT_end (hJ : 0 < pc.J_rect) : pc.lOUT + 5 * pc.lRJI ≤ pc.lFR := by
  have h1 : pc.R_rect ≤ pc.lRJ := by
    unfold lRJ; exact Nat.le_mul_of_pos_right _ hJ
  have h2 : pc.I_slab ≤ pc.lJI := by
    unfold lJI; exact Nat.le_mul_of_pos_left _ hJ
  have h3 : pc.lQr ≤ pc.lQH := by
    unfold lQH; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  simp only [lOUT, lNEXT, lHEAD, lVAL, lCUR, lOFF, lKEY, lDIV, lSOLS, lYLV, lSEEN, lYED, lYEI,
    lYEO, lYT, lXRD, lXRH, lXLV, lXLO, lXEC, lXED, lXEI, lXEO, lXT, lFR]
  omega

lemma lQH_eq : pc.lQH = 2 ^ (pc.wRed + pc.s) := by
  unfold lQH lQr lH; rw [pow_add]

end Sr2HubPiece2


namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- Time of the layout step. -/
def S1steps : ℕ := 20 * pc.wRed + 20 * pc.s + 1200


set_option maxHeartbeats 4000000 in
/-- Every layout value is at most the child scratch base. -/
lemma lay_bounds (hJ : 0 < pc.J_rect) :
    pc.lRJ ≤ pc.lFR ∧
    pc.lRI ≤ pc.lFR ∧
    pc.lJI ≤ pc.lFR ∧
    pc.lQr ≤ pc.lFR ∧
    pc.lH ≤ pc.lFR ∧
    pc.lQH ≤ pc.lFR ∧
    pc.lRJI ≤ pc.lFR ∧
    pc.lXT ≤ pc.lFR ∧
    pc.lXEO ≤ pc.lFR ∧
    pc.lXEI ≤ pc.lFR ∧
    pc.lXED ≤ pc.lFR ∧
    pc.lXEC ≤ pc.lFR ∧
    pc.lXLO ≤ pc.lFR ∧
    pc.lXLV ≤ pc.lFR ∧
    pc.lXRH ≤ pc.lFR ∧
    pc.lXRD ≤ pc.lFR ∧
    pc.lYT ≤ pc.lFR ∧
    pc.lYEO ≤ pc.lFR ∧
    pc.lYEI ≤ pc.lFR ∧
    pc.lYED ≤ pc.lFR ∧
    pc.lSEEN ≤ pc.lFR ∧
    pc.lYLV ≤ pc.lFR ∧
    pc.lSOLS ≤ pc.lFR ∧
    pc.lDIV ≤ pc.lFR ∧
    pc.lKEY ≤ pc.lFR ∧
    pc.lOFF ≤ pc.lFR ∧
    pc.lCUR ≤ pc.lFR ∧
    pc.lVAL ≤ pc.lFR ∧
    pc.lHEAD ≤ pc.lFR ∧
    pc.lNEXT ≤ pc.lFR ∧
    pc.lOUT ≤ pc.lFR ∧
    5 * pc.lRJI ≤ pc.lFR ∧
    64 ≤ pc.lFR ∧
    pc.lRJ + pc.lRI ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI + pc.eOut ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut ≤ pc.lFR ∧
    2 * pc.lQH ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH + pc.lRJI ≤ pc.lFR ∧
    pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH + pc.lRJI + 1 ≤ pc.lFR ∧
    64 * (pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH + pc.lRJI + 1) ≤ pc.lFR := by
  have hFRu : pc.lFR = pc.SCR + 64 * (pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH +
    pc.lRJI + 1) := rfl
  have bOUT : pc.lOUT ≤ pc.lFR := le_trans (Nat.le_add_right _ _) (pc.lOUT_end hJ)
  have bNEXT : pc.lNEXT ≤ pc.lFR := le_trans (by unfold lOUT; omega) bOUT
  have bHEAD : pc.lHEAD ≤ pc.lFR := le_trans (by unfold lNEXT; omega) bNEXT
  have bVAL : pc.lVAL ≤ pc.lFR := le_trans (by unfold lHEAD; omega) bHEAD
  have bCUR : pc.lCUR ≤ pc.lFR := le_trans (by unfold lVAL; omega) bVAL
  have bOFF : pc.lOFF ≤ pc.lFR := le_trans (by unfold lCUR; omega) bCUR
  have bKEY : pc.lKEY ≤ pc.lFR := le_trans (by unfold lOFF; omega) bOFF
  have bDIV : pc.lDIV ≤ pc.lFR := le_trans (by unfold lKEY; omega) bKEY
  have bSOLS : pc.lSOLS ≤ pc.lFR := le_trans (by unfold lDIV; omega) bDIV
  have bYLV : pc.lYLV ≤ pc.lFR := le_trans (by unfold lSOLS; omega) bSOLS
  have bSEEN : pc.lSEEN ≤ pc.lFR := le_trans (by unfold lYLV; omega) bYLV
  have bYED : pc.lYED ≤ pc.lFR := le_trans (by unfold lSEEN; omega) bSEEN
  have bYEI : pc.lYEI ≤ pc.lFR := le_trans (by unfold lYED; omega) bYED
  have bYEO : pc.lYEO ≤ pc.lFR := le_trans (by unfold lYEI; omega) bYEI
  have bYT : pc.lYT ≤ pc.lFR := le_trans (by unfold lYEO; omega) bYEO
  have bXRD : pc.lXRD ≤ pc.lFR := le_trans (by unfold lYT; omega) bYT
  have bXRH : pc.lXRH ≤ pc.lFR := le_trans (by unfold lXRD; omega) bXRD
  have bXLV : pc.lXLV ≤ pc.lFR := le_trans (by unfold lXRH; omega) bXRH
  have bXLO : pc.lXLO ≤ pc.lFR := le_trans (by unfold lXLV; omega) bXLV
  have bXEC : pc.lXEC ≤ pc.lFR := le_trans (by unfold lXLO; omega) bXLO
  have bXED : pc.lXED ≤ pc.lFR := le_trans (by unfold lXEC; omega) bXEC
  have bXEI : pc.lXEI ≤ pc.lFR := le_trans (by unfold lXED; omega) bXED
  have bXEO : pc.lXEO ≤ pc.lFR := le_trans (by unfold lXEI; omega) bXEI
  have bXT : pc.lXT ≤ pc.lFR := le_trans (by unfold lXEO; omega) bXEO
  have h3 : pc.lQr ≤ pc.lQH := by unfold lQH; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h4 : pc.lH ≤ pc.lQH := by
    unfold lQH; exact Nat.le_mul_of_pos_left _ (show 0 < pc.lQr from Nat.two_pow_pos _)
  have b5 : 5 * pc.lRJI ≤ pc.lFR := le_trans (by unfold lDIV; omega) bDIV
  have bQH : pc.lQH ≤ pc.lFR := by rw [hFRu]; omega
  exact ⟨by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by omega, by omega, by rw [hFRu]; omega, by rw [hFRu]; omega, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD, bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, bDIV, bKEY, bOFF, bCUR, bVAL, bHEAD, bNEXT, bOUT, b5, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega, by rw [hFRu]; omega⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- **The layout step**: from the descriptor words, the locals become `pc.L1`. -/
theorem sr2pcS1_ends {lim : Limits} {P : Program} {d iPow : ℕ} (POOL_IN : ℕ)
    (htail : pc.tail = false) (hpP : P[iPow]? = some sr2pcPowBody) (hd : d < lim.depth)
    (hJ : 0 < pc.J_rect) (hFR : pc.lFR ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {μ : ℕ → ℤ} :
    Ends lim P d (sr2pcS1 iPow) ⟨frame (pc.descWords POOL_IN), μ⟩ pc.S1steps
      (fun σ => σ.loc = frame (pc.L1 POOL_IN) ∧ σ.mem = μ) := by
  have hB : ∀ x : ℕ, x ≤ pc.lFR → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast le_trans hx hFR) hsw
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD, bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, bDIV, bKEY, bOFF, bCUR, bVAL, bHEAD, bNEXT, bOUT, b5RJI, b64, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := pc.lay_bounds hJ
  clear hFR
  unfold sr2pcS1 S1steps
  simp only [Sr2HubPiece2.descWords, htail, Bool.false_eq_true, ite_false]
  refine Ends.setToThen ((pc.lRJ : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRJ)) (by light_time)
  refine Ends.setToThen ((pc.lRI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRI)) (by light_time)
  refine Ends.setToThen ((pc.lJI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bJI)) (by light_time)
  refine Ends.callToThen (sr2pcPow_meets (s := pc.wRed) (d := d + 1) hpP (hB _ bQr)) ?_
    (by simp [Expr.Safe]) hd (by light_time)
  rintro _ _ ⟨rfl, rfl⟩
  refine Ends.callToThen (sr2pcPow_meets (s := pc.s) (d := d + 1) hpP (hB _ bH)) ?_
    (by simp [Expr.Safe]) hd (by light_time)
  rintro _ _ ⟨rfl, rfl⟩
  refine Ends.setToThen ((pc.lQH : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp [lQr])) (sr_gv_var (by simp [lH])) (hB _ bQH)) (by light_time)
  refine Ends.setToThen ((pc.lRJI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRJI)) (by light_time)
  refine Ends.setToThen ((pc.lXT : ℕ) : ℤ) ?_ (sr_gv_var (by simp [lXT])) (by light_time)
  refine Ends.setToThen ((pc.lXEO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXEO)) (by light_time)
  refine Ends.setToThen ((pc.lXEI : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXEI))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXEI)) (by light_time)
  refine Ends.setToThen ((pc.lXED : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXED)) (by light_time)
  refine Ends.setToThen ((pc.lXEC : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXEC)) (by light_time)
  refine Ends.setToThen ((pc.lXLO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXLO))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXLO)) (by light_time)
  refine Ends.setToThen ((pc.lXLV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXLV))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXLV)) (by light_time)
  refine Ends.setToThen ((pc.lXRH : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXRH)) (by light_time)
  refine Ends.setToThen ((pc.lXRD : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXRD)) (by light_time)
  refine Ends.setToThen ((pc.lYT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYT)) (by light_time)
  refine Ends.setToThen ((pc.lYEO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYEO)) (by light_time)
  refine Ends.setToThen ((pc.lYEI : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bYEI))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bYEI)) (by light_time)
  refine Ends.setToThen ((pc.lYED : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYED)) (by light_time)
  refine Ends.setToThen ((pc.lSEEN : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bSEEN)) (by light_time)
  refine Ends.setToThen ((pc.lYLV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYLV)) (by light_time)
  refine Ends.setToThen ((pc.lSOLS : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bSOLS)) (by light_time)
  refine Ends.setToThen ((pc.lDIV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_mulN (sr_gv_const (c := 5) (hB 5 (by omega))) (sr_gv_var (by simp)) (hB _ b5RJI)) (hB _ bDIV)) (by light_time)
  refine Ends.setToThen ((pc.lKEY : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bKEY)) (by light_time)
  refine Ends.setToThen ((pc.lOFF : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bOFF)) (by light_time)
  refine Ends.setToThen ((pc.lCUR : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bCUR))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bCUR)) (by light_time)
  refine Ends.setToThen ((pc.lVAL : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bVAL)) (by light_time)
  refine Ends.setToThen ((pc.lHEAD : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bHEAD)) (by light_time)
  refine Ends.setToThen ((pc.lNEXT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bNEXT)) (by light_time)
  refine Ends.setToThen ((pc.lOUT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bOUT)) (by light_time)
  refine Ends.setTo ((pc.lFR : ℕ) : ℤ) ⟨?_, rfl⟩
    (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_mulN (sr_gv_const (c := 64) (hB 64 (by omega)))
      (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN
        (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ c1)) (sr_gv_var (by simp))
        (hB _ c2)) (sr_gv_var (by simp)) (hB _ c3)) (sr_gv_var (by simp))
        (hB _ c4)) (sr_gv_mulN (sr_gv_const (c := 2) (hB 2 (by omega))) (sr_gv_var (by simp))
        (hB _ c5)) (hB _ c6)) (sr_gv_var (by simp)) (hB _ c7))
        (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ c8)) (hB _ c9))
      (hB _ le_rfl)) (by light_time)
  simp [Sr2HubPiece2.L1, Sr2HubPiece2.lVals, Sr2HubPiece2.descWords, htail, lQr, lH]

end Sr2HubPiece2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Piece callee, mode 0: down and lift steps

`sr2pcD_ends` (divide the adapted solutions by `h = 2^s` in place at `lSOLS`) and `sr2pcL_ends`
(lift the merged solutions to the full-order masked child solutions at `lOUT`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Down arguments. -/
def sr2pcDArgs : List Expr := [v 58, v 69, v 40, v 39, v 59]


namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)







end Sr2HubPiece

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Piece callee, mode 0: the driver

`sr2pcM0Body` runs unpack, extract, reduce, encode, child, down, lift and accumulate.
`sr2pcM0_ends` composes the step lemmas; `M0steps_le` fits it in `pc.steps`.

Import chain: Math, Pow → Lay, Acc → M0 → M1 → M2 →
M3 → Drv:
* `ModSr2HubPieceCallMath`: child counts (`IwM_le_Iw`, `IwM_le_RJI`, `sols_le_RJI`,
  `childRed_eq`), `sr2pc_hL1`, `sr2pc_masked_adapt`.
* `ModSr2HubPieceCallPow`: `sr2pcPowBody` (2^s) and `sr2pcAcc_meets`.
* `ModSr2HubPieceCallLay`: the layout (`lRJ … lOUT`, `lFR` = the `Ok.hneed` free pointer),
  `lay_bounds`, `sr2pcS1_ends` (36 descriptor words become the 68 locals `pc.L1`).
* `ModSr2HubPieceCallAcc`: `sr2pcS4_ends` (acc call; Sr2PlanMem acc becomes acc + pc.val).
* `ModSr2HubPieceCallM0`: `sr2pcX_ends` (extract into the X region; `XF`, `XPost`, `RootAt`).
* `ModSr2HubPieceCallM1`: `XF_transport`, `sr2pcR_ends` (reduce-copy, `RPost`), `sr2pcE_ends`
  (encode, `EPost`).
* `ModSr2HubPieceCallM2`: `lFR_eq`, `lFR_le_space`, `totL_le_card`, `sr2pcC_ends` (child via
  `SrChildSolves2` on `P ++ []`, charged `stepsC N f e IwM`; driver depth `dr ≤ d + 5`).
* `ModSr2HubPieceCallM3`: `sr2pcD_ends` (down), `two_pow_word`, `lift_lay`, `sr2pcL_ends` (lift via
  `Sr2plChildIn`).
* This file: `sr2pcM0Body`, `sr2pcM0_ends` (the mode-0 driver at depth `dr`, `dr + 2 < depth`,
  from frame `descWords POOL_IN`, memory `μ` with `Sr2PlanMem … acc μ`, `InMem μ`; post
  `Sr2PlanMem … (acc + pc.val)`), `M0steps_le` (`M0steps + 400 ≤ steps` when not tail).

Remaining, in order:
1. **Tail (mode 1)**, `tail = true`, `J_rect = 1` (`Ok.hTailJ`), budget
   `locSteps + 1000 (R+1)(n+q+1)`. There is no child call, so `pc.val` must be produced directly:
   extract (`sr2pcX_ends` works unchanged; it needs only `Ok` fields), then for each row r' build a
   residue dictionary of E(r', 0) (size ≤ q; e.g. a table `D[x] := 1` for x in `E(r',0)` in scratch
   of size q, cleared after the row) and probe `T(0, i') − l` for the one `l ∈ L(r', i')` of each i'.
   Emit 5-word full solutions at `lOUT` (masked by `MASK_C`), then `sr2pcS4_ends`. The proof
   obligation is that the emitted list's toFinset = `srListSolsMasked pc.child pc.childMask`.
   `srDirectDictMasked` (ModSrListSolverDict) costs R·capA·I·log, which is too slow.
   Simplest option: reuse the M0 lift machinery. With `wRed = w`, `s` unused, run the lift on
   `Lm :=` all masked candidate pairs. Check the budget first.
2. **Entry** (procedure `o + entry`, args `[ptr]`, at depth `d + 2`): load the 36 words
   `M (v 0 +' k j)` and call a dispatcher `ite (v 0 == 0) M0 tail` at `d + 3` (callees at `d + 4`,
   akk at `d + 5`: `hd : dr + 2 < depth` with `dr = d + 3` needs `d + 5 < depth`, from `Ok.hdp`).
   The descriptor words at `ptr = RDESC_BASE + pc·96` come from `Placed.rdesc` plus the aux part
   of `Sr2PlanMem` (`sr2hbAux`: μ = img on `[NPIECES_CELL, AUX_END)`); check that the RDESC
   region lies there (`sr2pc_frozen_addr` in the Acc file shows the pattern). `InMem μp` comes from
   `Placed.pieceMem` once μp is shown frozen (`sr2hbFrozen`, from `Sr2PlanMem`'s aux).
   Time: 36 loads plus call overhead ≤ 400 (`M0steps_le`).
3. `code o ic` = [entry, dispatcher, srExtractRootTransposedCsrBody, sr2hprBody,
   sr2maEncodeBody, sr2maDownBody, sr2plLiftBody (o+k), akkBuildCsrBody, sr2hpAccBody,
   sr2pcPowBody, tail procs…]. Then `sr2hb_pieceLib_done`.

Pitfalls:
* omega in a big context can use more than 16 G (pqc exit 143) or time out. Prove layout
  inequalities in clean standalone lemmas (`lay_bounds` chain, `lift_lay` with `generalize`,
  `lYLV_room`). Never `simp only [all l-defs]` with many goals at once.
* `nlinarith` in a big context times out: factor it out (`two_pow_word`).
* After `rintro ⟨loc, m⟩ ⟨hloc, hm⟩`, use `subst m0` (keep μ), not `subst hm0`.
* Arg values: `simp only [hl _ (show (j : ℕ) < 68 by norm_num), …]` and then
  `simp [frame, L1, lVals, descWords, htail, l-defs…]`.
* `Sr2HubPiece.sr2pcXArgs` sits in the namespace (the others are top level).
-/

namespace APSPResearch.Modular.SharedRows

open Light



lemma sr2pc_hl_set {l L : List ℤ} (hl : ∀ j < 68, frame l j = frame L j) {x : ℕ} (hx : 68 ≤ x)
    (z : ℤ) : ∀ j < 68, frame (setLocal l x z) j = frame L j := fun j hj => by
  rw [frame_setLocal, if_neg (by omega)]; exact hl j hj

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)




end Sr2HubPiece

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Piece callee, tail mode: the candidate list (`ModSr2HubPieceCallTailSem`)

Part of `sr2hb_pieceLib_done` (task (d), tail mode, `J_rect = 1`). The generator
(`ModSr2HubPieceCallTailGen`) emits one record per child cell `t = r·I + i` whose receiver set
`L(r, i)` is nonempty and whose mask bit `childMask 0 i` is set. Here these records are the
candidate list `tLm` of the lift (`Sr2pcTIn`): duplicate-free, all candidates, and containing
every merged masked reduced solution (`tLm_spec`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

lemma sr2pcT_div_lt {t R I : ℕ} (h : t < R * I) : t / I < R := by
  have hI : 0 < I := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact (Nat.div_lt_iff_lt_mul hI).2 h

lemma sr2pcT_mod_lt {t R I : ℕ} (h : t < R * I) : t % I < I :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

lemma sr2pcT_divmod {v j I : ℕ} (hj : j < I) : (v * I + j) / I = v ∧ (v * I + j) % I = j := by
  have hI : 0 < I := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma sr2pcGenL_mem {lsF leF : ℕ → ℕ} {mk : ℕ → Bool} {I N t : ℕ} :
    t ∈ sr2pcGenL lsF leF mk I N ↔ t < N ∧ sr2pcGenCond lsF leF mk I t := by
  simp [sr2pcGenL]

lemma sr2pcGenL_nodup (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I N : ℕ) :
    (sr2pcGenL lsF leF mk I N).Nodup :=
  (List.nodup_range).filter _

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)








variable {μ : ℕ → ℤ}






end Sr2HubPiece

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
# Hub2 piece callee, mode 0: reduce-copy and encode (`ModSr2Hub2CallM1`)

Part of `sr2hb2_pieceLib`. The merged child CSR lies frozen in memory (`InMem`, descriptor words
`23 T_TAB, 17 E_COFF, 26 E_D, 27 L_OFF, 28 L_VAL`).
* `hprIn`: the reduce-copy input `Sr2hprIn` from `CsrOK` (cells from `CellMem`).
* `sr2hcR_ends`: reduce-copy into the `Y` region (the reduced CSR shares the frozen `L_OFF`).
* `sr2hcE_ends`: encode in place on the `Y` CSR.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Reduce-copy arguments (inputs from the frozen child CSR). -/
def sr2hcRArgs : List Expr :=
  [v 36, v 1, v 3, v 39, v 35, v 23, v 52, v 17, v 53, v 54, v 26, v 27, v 55, v 56, v 28, v 57,
    v 38, v 37]

/-- Encode arguments. -/
def sr2hcEArgs : List Expr :=
  [v 1, v 3, v 2, v 40, v 52, v 16, v 2, k 1, v 53, v 55, v 27, v 57]

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- `L` slices of the merged child have length `≤ 1`. -/
lemma hc_llen {μ : ℕ → ℤ} (csr : SrListCsr pc.child μ)
    (hLv : ∀ q < csr.lOff (pc.R_rect * pc.I_slab),
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) :
    ∀ idx < pc.R_rect * pc.I_slab, csr.lOff (idx + 1) ≤ csr.lOff idx + 1 := by
  intro idx hidx
  have hI : 0 < pc.I_slab := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
  have hv : idx / pc.I_slab < pc.R_rect := (Nat.div_lt_iff_lt_mul hI).2 hidx
  have hdm : idx / pc.I_slab * pc.I_slab + idx % pc.I_slab = idx := Nat.div_add_mod' idx pc.I_slab
  obtain ⟨h1, h2⟩ := sr2hc_hL1 csr pc.L_card_le_one hLv ⟨idx / pc.I_slab, hv⟩
    ⟨idx % pc.I_slab, Nat.mod_lt _ hI⟩
  simp only [hdm] at h1
  have := csr.hlOff_mono idx hidx
  omega

/-- **The reduce-copy input** from the frozen child CSR. -/
lemma hprIn {μ : ℕ → ℤ} (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr) {cOff : ℕ → ℕ}
    (hcell : Sr2hcCellOK csr cOff)
    (hcm : ∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ))
    (hmod : ∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ)) :
    Sr2hprIn pc.child pc.wRed μ pc.MOD_TAB pc.T_TAB pc.E_COFF pc.E_D pc.L_OFF pc.L_VAL cOff
      csr.lOff := by
  obtain ⟨e1, -, -, e4, e5, e6, hLv, -⟩ := hcsr
  exact {
    hT := fun i j => by rw [← e1]; exact csr.hT i j
    hc0 := by
      have := hcell.hrow 0 (Nat.zero_le _); rw [Nat.zero_mul] at this; rw [this, csr.heOff_zero]
    hcmono := hcell.hmono
    hcmem := hcm
    hEv := fun q hq => by rw [← e4]; exact sr2hc_ED_range csr (by rw [← hcell.tot]; exact hq)
    hEmem := fun v i d => by rw [← e4]; exact hcell.mem v i d
    hl0 := csr.hlOff_zero
    hlmono := csr.hlOff_mono
    hlmem := fun idx h => by rw [← e5]; exact csr.hlOff_mem idx h
    hllen := pc.hc_llen csr hLv
    hLv := fun q hq => by rw [← e6]; exact hLv q hq
    hLmem := fun v j l => by rw [← e6]; exact csr.hl_mem_iff v j l
    hmod := hmod }

/-- Time of the reduce step. -/
def Rsteps : ℕ :=
  20 * (pc.J_rect * pc.I_slab) + 20 * 2 ^ pc.wRed + 110 * (pc.R_rect * pc.J_rect) +
    80 * pc.eOut + 20 * pc.lOut + 200

/-- What the reduce step leaves. -/
def RPost (μ1 μ2 : ℕ → ℤ) : Prop :=
  (∃ csrR : SrListCsr (pc.child.reduce pc.hwRed) μ2,
    csrR.T_TAB = pc.lYT ∧ csrR.E_OFF = pc.lYEO ∧ csrR.E_I = pc.lYEI ∧ csrR.E_D = pc.lYED ∧
    csrR.L_OFF = pc.L_OFF ∧ csrR.L_VAL = pc.lYLV ∧ csrR.eOff pc.R_rect ≤ pc.eOut ∧
    csrR.lOff (pc.R_rect * pc.I_slab) ≤ pc.lOut ∧
    (∀ q < csrR.lOff (pc.R_rect * pc.I_slab),
      0 ≤ μ2 (pc.lYLV + q) ∧ μ2 (pc.lYLV + q) < ((2 ^ pc.wRed : ℕ) : ℤ))) ∧
  (∀ a, (a < pc.lYT ∨ pc.lSOLS ≤ a) → μ2 a = μ1 a)

set_option maxHeartbeats 4000000 in
/-- **The reduce step.** -/
theorem sr2hcR_ends {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} {P : Program} {d iR POOL_IN : ℕ}
    {l : List ℤ} {μ1 : ℕ → ℤ} (hok : pc.Ok N0c needC dd) (htail : pc.tail = false)
    (hpR : P[iR]? = some sr2hprBody) (hd : d < E.lim.depth)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    (hFR : pc.lFR ≤ E.lim.space) (hsw : (E.lim.space : ℤ) ≤ E.lim.word)
    (csr : SrListCsr pc.child μ1) (hcsr : pc.CsrOK μ1 csr) {cOff : ℕ → ℕ}
    (hcell : Sr2hcCellOK csr cOff)
    (hcm : ∀ idx ≤ pc.R_rect * pc.J_rect, μ1 (pc.E_COFF + idx) = (cOff idx : ℤ))
    (hcmS : pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR)
    (hmod : ∀ x < 2 ^ E.w, μ1 (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ)) :
    Ends E.lim P d (.call iR sr2hcRArgs 68) ⟨frame l, μ1⟩ pc.Rsteps
      (fun σ => (∃ r, σ.loc = frame (setLocal l 68 r)) ∧ pc.RPost μ1 σ.mem) := by
  have hin := pc.hprIn csr hcsr hcell hcm hmod
  have hcsr' := hcsr
  obtain ⟨e1, -, -, e4, e5, e6, -, heO, hlO, b1, -, -, b4, b5, b6, -⟩ := hcsr'
  have hJ := hok.hJ_pos
  have hMOD : pc.MOD_TAB + 2 ^ E.w ≤ pc.SCR := hok.htab.2.2.2.2.2
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD,
    bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, -⟩ := pc.lay_bounds hJ
  have hB : ∀ x : ℕ, x ≤ pc.lFR → ((x : ℕ) : ℤ) ≤ E.lim.word :=
    fun x hx => le_trans (by exact_mod_cast le_trans hx hFR) hsw
  have aXT : pc.lXT = pc.SCR := rfl
  have aXEO : pc.lXEO = pc.lXT + pc.lJI := rfl
  have aXEI : pc.lXEI = pc.lXEO + pc.R_rect + 1 := rfl
  have aXED : pc.lXED = pc.lXEI + pc.eOut := rfl
  have aXEC : pc.lXEC = pc.lXED + pc.eOut := rfl
  have aXLO : pc.lXLO = pc.lXEC + pc.lRJ + 1 := rfl
  have aXLV : pc.lXLV = pc.lXLO + pc.lRI + 1 := rfl
  have aXRH : pc.lXRH = pc.lXLV + pc.lOut := rfl
  have aXRD : pc.lXRD = pc.lXRH + pc.I_slab := rfl
  have aYT : pc.lYT = pc.lXRD + pc.I_slab := rfl
  have aYEO : pc.lYEO = pc.lYT + pc.lJI := rfl
  have aYEI : pc.lYEI = pc.lYEO + pc.R_rect + 1 := rfl
  have aYED : pc.lYED = pc.lYEI + pc.eOut := rfl
  have aSEEN : pc.lSEEN = pc.lYED + pc.eOut := rfl
  have aYLV : pc.lYLV = pc.lSEEN + pc.lQr := rfl
  have aSOLS : pc.lSOLS = pc.lYLV + pc.lOut := rfl
  have eRJ : pc.lRJ = pc.R_rect * pc.J_rect := rfl
  have eRI : pc.lRI = pc.R_rect * pc.I_slab := rfl
  have eJI : pc.lJI = pc.J_rect * pc.I_slab := rfl
  have eQr : pc.lQr = 2 ^ pc.wRed := rfl
  have htot : cOff (pc.R_rect * pc.J_rect) = csr.eOff pc.R_rect := hcell.tot
  have hlay : Sr2hprLay pc.R_rect pc.J_rect pc.I_slab E.w pc.wRed cOff csr.lOff pc.MOD_TAB
      pc.T_TAB pc.lYT pc.E_COFF pc.lYEO pc.lYEI pc.E_D pc.L_OFF pc.lYED pc.lSEEN pc.L_VAL pc.lYLV
      E.lim.space := by
    rw [e1] at b1; rw [e4] at b4; rw [e5] at b5; rw [e6] at b6
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  have hM := sr2hpr_meets (lim := E.lim) (P := P) (dd := d + 1) pc.hwRed hpR hin hlay hJ hsw
    (hB 1 (by omega))
  refine Ends.callTo hM ?_ ?_ hd ?_
  · rintro r μ2 ⟨csrR, f1, f2, f3, f4, f5, f6, f7, -, f9, f10, f11⟩
    refine ⟨⟨r, rfl⟩, ⟨csrR, f1, f2, f3, f4, f5, f6, by omega, by rw [f7]; exact hlO,
      fun q hq => f10 q (by rw [← f7]; exact hq)⟩, fun a ha => f11 a ?_⟩
    omega
  · refine ⟨by simp [sr2hcRArgs, Expr.Safe], ?_⟩
    simp only [sr2hcRArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (36 : ℕ) < 68 by norm_num), hl _ (show (1 : ℕ) < 68 by norm_num),
      hl _ (show (3 : ℕ) < 68 by norm_num), hl _ (show (39 : ℕ) < 68 by norm_num),
      hl _ (show (35 : ℕ) < 68 by norm_num), hl _ (show (23 : ℕ) < 68 by norm_num),
      hl _ (show (52 : ℕ) < 68 by norm_num), hl _ (show (17 : ℕ) < 68 by norm_num),
      hl _ (show (53 : ℕ) < 68 by norm_num), hl _ (show (54 : ℕ) < 68 by norm_num),
      hl _ (show (26 : ℕ) < 68 by norm_num), hl _ (show (27 : ℕ) < 68 by norm_num),
      hl _ (show (55 : ℕ) < 68 by norm_num), hl _ (show (56 : ℕ) < 68 by norm_num),
      hl _ (show (28 : ℕ) < 68 by norm_num), hl _ (show (57 : ℕ) < 68 by norm_num),
      hl _ (show (38 : ℕ) < 68 by norm_num), hl _ (show (37 : ℕ) < 68 by norm_num)]
    simp [frame, L1, lVals, descWords, htail, lRJ, lRI, lJI, lQr]
  · simp only [sr2hcRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold Rsteps sr2hprSteps
    rw [htot]
    omega

/-- Time of the encode step. -/
def Esteps : ℕ := sr2maTableSteps pc.J_rect pc.I_slab + 20 * pc.eOut + 20 * pc.lOut + 100

/-- What the encode step leaves: the adapted child CSR at the `Y` addresses. -/
def EPost (μ2 μ3 : ℕ → ℤ) : Prop :=
  (∃ csrA : SrListCsr (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s) μ3,
    csrA.T_TAB = pc.lYT ∧ csrA.E_OFF = pc.lYEO ∧ csrA.E_I = pc.lYEI ∧ csrA.E_D = pc.lYED ∧
    csrA.L_OFF = pc.L_OFF ∧ csrA.L_VAL = pc.lYLV ∧ csrA.eOff pc.R_rect ≤ pc.eOut ∧
    csrA.lOff (pc.R_rect * pc.I_slab) ≤ pc.lOut) ∧
  (∀ a, (a < pc.lYT ∨ pc.lSOLS ≤ a) → μ3 a = μ2 a)

set_option maxHeartbeats 4000000 in
/-- **The encode step** (in place on the `Y` CSR; the mask is `MASK_C`, row-major). -/
theorem sr2hcE_ends {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} {P : Program} {d iE POOL_IN : ℕ}
    {l : List ℤ} {μ1 μ2 : ℕ → ℤ} (hok : pc.Ok N0c needC dd) (htail : pc.tail = false)
    (hpE : P[iE]? = some sr2maEncodeBody) (hd : d < E.lim.depth)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    (hFR : pc.lFR ≤ E.lim.space) (hsw : (E.lim.space : ℤ) ≤ E.lim.word)
    (hJw : (pc.J_rect : ℤ) ≤ E.lim.word) (hR : pc.RPost μ1 μ2)
    (hLO : pc.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR)
    (hmask : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      μ2 (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0) :
    Ends E.lim P d (.call iE sr2hcEArgs 68) ⟨frame l, μ2⟩ pc.Esteps
      (fun σ => (∃ r, σ.loc = frame (setLocal l 68 r)) ∧ pc.EPost μ2 σ.mem) := by
  obtain ⟨⟨csrR, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩, -⟩ := hR
  have hJ := hok.hJ_pos
  have hMK : pc.MASK_C + pc.J_rect * pc.I_slab ≤ pc.SCR := hok.htab.2.2.2.2.1
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD,
    bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, -⟩ := pc.lay_bounds hJ
  have hB : ∀ x : ℕ, x ≤ pc.lFR → ((x : ℕ) : ℤ) ≤ E.lim.word :=
    fun x hx => le_trans (by exact_mod_cast le_trans hx hFR) hsw
  have aXT : pc.lXT = pc.SCR := rfl
  have aXEO : pc.lXEO = pc.lXT + pc.lJI := rfl
  have aXEI : pc.lXEI = pc.lXEO + pc.R_rect + 1 := rfl
  have aXED : pc.lXED = pc.lXEI + pc.eOut := rfl
  have aXEC : pc.lXEC = pc.lXED + pc.eOut := rfl
  have aXLO : pc.lXLO = pc.lXEC + pc.lRJ + 1 := rfl
  have aXLV : pc.lXLV = pc.lXLO + pc.lRI + 1 := rfl
  have aXRH : pc.lXRH = pc.lXLV + pc.lOut := rfl
  have aXRD : pc.lXRD = pc.lXRH + pc.I_slab := rfl
  have aYT : pc.lYT = pc.lXRD + pc.I_slab := rfl
  have aYEO : pc.lYEO = pc.lYT + pc.lJI := rfl
  have aYEI : pc.lYEI = pc.lYEO + pc.R_rect + 1 := rfl
  have aYED : pc.lYED = pc.lYEI + pc.eOut := rfl
  have aSEEN : pc.lSEEN = pc.lYED + pc.eOut := rfl
  have aYLV : pc.lYLV = pc.lSEEN + pc.lQr := rfl
  have aSOLS : pc.lSOLS = pc.lYLV + pc.lOut := rfl
  have eRJ : pc.lRJ = pc.R_rect * pc.J_rect := rfl
  have eRI : pc.lRI = pc.R_rect * pc.I_slab := rfl
  have eJI : pc.lJI = pc.J_rect * pc.I_slab := rfl
  have hcellM : ∀ i < pc.J_rect, ∀ j < pc.I_slab, pc.MASK_C + i * pc.I_slab + j * 1 < pc.SCR := by
    intro i hi j hj
    have := Nat.mul_le_mul_right pc.I_slab (show i + 1 ≤ pc.J_rect by omega)
    rw [Nat.succ_mul] at this; omega
  have hlay : Sr2maLay csrR pc.MASK_C pc.I_slab 1 E.lim.space := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun i hi j hj => ?_,
      fun i hi j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hcellM i hi j hj; omega
    · have := hcellM i hi j hj; omega
    all_goals (unfold sr2maDisj; omega)
  have hLv : ∀ q < csrR.lOff (pc.R_rect * pc.I_slab),
      0 ≤ μ2 (csrR.L_VAL + q) ∧ μ2 (csrR.L_VAL + q) < ((2 ^ pc.wRed : ℕ) : ℤ) := by
    intro q hq; rw [e6]; exact e9 q hq
  have hQH : ((2 ^ (pc.wRed + pc.s) : ℕ) : ℤ) ≤ E.lim.word := by
    rw [← pc.lQH_eq]; exact hB _ bQH
  have hM := sr2maEncode_meets (lim := E.lim) (P := P) (dd := d + 1) csrR hpE hok.hs hlay
    hLv hsw hQH hJw
  rw [sr2maMemMask_child hmask] at hM
  refine Ends.callTo hM ?_ ?_ hd ?_
  · rintro r μ3 ⟨-, ⟨csrA, f1, f2, f3, f4, f5, f6, f7, f8⟩, hfr⟩
    refine ⟨⟨r, rfl⟩, ⟨csrA, by rw [f1, e1], by rw [f2, e2], by rw [f3, e3], by rw [f4, e4],
      by rw [f5, e5], by rw [f6, e6], by rw [f7]; exact e7, by rw [f8]; exact e8⟩,
      fun a ha => hfr a ?_ ?_ ?_⟩
    · rw [e1]; omega
    · rw [e4]; omega
    · rw [e6]; omega
  · have h1w : (1 : ℤ) ≤ E.lim.word := hB 1 (by omega)
    refine ⟨by simp [sr2hcEArgs, Expr.Safe, h1w], ?_⟩
    simp only [sr2hcEArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (1 : ℕ) < 68 by norm_num), hl _ (show (3 : ℕ) < 68 by norm_num),
      hl _ (show (2 : ℕ) < 68 by norm_num), hl _ (show (40 : ℕ) < 68 by norm_num),
      hl _ (show (52 : ℕ) < 68 by norm_num), hl _ (show (16 : ℕ) < 68 by norm_num),
      hl _ (show (53 : ℕ) < 68 by norm_num), hl _ (show (55 : ℕ) < 68 by norm_num),
      hl _ (show (27 : ℕ) < 68 by norm_num), hl _ (show (57 : ℕ) < 68 by norm_num)]
    simp [frame, L1, lVals, descWords, htail, lH, e1, e2, e4, e5, e6]
  · simp only [sr2hcEArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold Esteps sr2maEncodeSteps
    omega

end Sr2HubPiece2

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
# Hub2 piece callee, mode 0: the child call and the down step (`ModSr2Hub2CallM2`)

Part of `sr2hb2_pieceLib`. Copies of `sr2pcC_ends`/`sr2pcD_ends` (`ModSr2HubPieceCall{M2,M3}`)
for `Sr2HubPiece2`: the adapted CSR's `L_OFF` is the frozen `pc.L_OFF` (word `27`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Child call arguments. -/
def sr2hcCArgs : List Expr :=
  [v 4, v 5, v 6, v 1, v 3, v 2, v 41, v 52, v 53, v 54, v 55, v 27, v 57, v 16, v 58, v 67]

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- The free pointer of `Ok.hneed` is `lFR`. -/
lemma lFR_eq : pc.lFR = pc.SCR + 64 * (pc.R_rect * pc.J_rect + pc.R_rect * pc.I_slab +
    pc.J_rect * pc.I_slab + pc.eOut + pc.lOut + 2 ^ (pc.wRed + pc.s + 1) +
    pc.R_rect * pc.J_rect * pc.I_slab + 1) := by
  have h := pc.lQH_eq
  have h2 : 2 ^ (pc.wRed + pc.s + 1) = 2 * pc.lQH := by rw [h, pow_succ]; ring
  rw [h2]; rfl

lemma lFR_le_space {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} (hok : pc.Ok N0c needC dd) :
    pc.lFR ≤ E.lim.space := by
  have := hok.hneed.cells
  rw [← pc.lFR_eq] at this; omega

/-- Room for the child's `L_VAL + |L| + 2^(w+1)` below `lFR`. -/
lemma lYLV_room (hJ : 0 < pc.J_rect) : pc.lYLV + pc.lOut + 2 * pc.lQH ≤ pc.lFR := by
  have hIJ : pc.I_slab ≤ pc.lJI := by unfold lJI; exact Nat.le_mul_of_pos_left _ hJ
  have hRJ : pc.R_rect ≤ pc.lRJ := by unfold lRJ; exact Nat.le_mul_of_pos_right _ hJ
  have h3 : pc.lQr ≤ pc.lQH := by unfold lQH; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  simp only [lYLV, lSEEN, lYED, lYEI, lYEO, lYT, lXRD, lXRH, lXLV, lXLO, lXEC, lXED, lXEI, lXEO,
    lXT, lFR]
  omega

lemma two_pow_word {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} (hok : pc.Ok N0c needC dd) :
    ((2 * 2 ^ E.w : ℕ) : ℤ) ≤ E.lim.word := by
  refine le_trans ?_ hok.hword
  have : 2 * 2 ^ E.w ≤ 2 ^ (E.w + pc.s + 2) := by
    rw [show E.w + pc.s + 2 = (E.w + 1) + (pc.s + 1) by ring, pow_add, pow_succ]
    have h1 : 1 ≤ 2 ^ (pc.s + 1) := Nat.one_le_two_pow
    have h := Nat.mul_le_mul_left (2 ^ E.w * 2) h1
    rw [mul_one] at h; omega
  exact_mod_cast (show 2 * 2 ^ E.w ≤ 2 ^ (E.w + pc.s + 2) + E.x.n * E.x.n * E.x.n + 1 by omega)

/-- What the child call leaves. -/
def CPost (μ3 μ4 : ℕ → ℤ) (r : ℤ) : Prop :=
  ∃ L : List (SrSol pc.R_rect pc.J_rect pc.I_slab (pc.wRed + pc.s)),
    L.Nodup ∧ (∀ u, u ∈ L ↔ u ∈ srListSols (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s)) ∧
    r = (L.length : ℤ) ∧ L.length = pc.IwM ∧ Seg μ4 pc.lSOLS (L.flatMap srSolWords) ∧
    (∀ a < pc.lFR, (a < pc.lSOLS ∨ pc.lSOLS + 5 * L.length ≤ a) → μ4 a = μ3 a)

set_option maxHeartbeats 4000000 in
/-- **The child call.** -/
theorem sr2hcC_ends {N0c : ℕ} {needC : List ℕ → Need} {stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ}
    {P : Program} {d dr ic POOL_IN : ℕ}
    {l : List ℤ} {μ2 μ3 : ℕ → ℤ} (hok : pc.Ok N0c needC d) (htail : pc.tail = false)
    (hC : SrChildSolves2 (fun _ => True) N0c P ic stepsC needC) (hd : dr < E.lim.depth)
    (hdr : dr ≤ d + 5)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    (hE : pc.EPost μ2 μ3) (hLO : pc.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR)
    (hmask : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      μ3 (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0) :
    Ends E.lim P dr (.call ic sr2hcCArgs 69) ⟨frame l, μ3⟩ (stepsC pc.N pc.f pc.e pc.IwM + 20)
      (fun σ => ∃ r, σ.loc = frame (setLocal l 69 r) ∧ pc.CPost μ3 σ.mem r) := by
  obtain ⟨⟨csrA, e1, e2, e3, e4, e5, e6, e7, e8⟩, -⟩ := hE
  have hJ := hok.hJ_pos
  have hMK : pc.MASK_C + pc.J_rect * pc.I_slab ≤ pc.SCR := hok.htab.2.2.2.2.1
  have hFR := pc.lFR_le_space hok
  obtain ⟨hN, hpre⟩ := hok.hchild htail
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD,
    bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, bDIV, -⟩ := pc.lay_bounds hJ
  have aXT : pc.lXT = pc.SCR := rfl
  have aXEO : pc.lXEO = pc.lXT + pc.lJI := rfl
  have aXEI : pc.lXEI = pc.lXEO + pc.R_rect + 1 := rfl
  have aXED : pc.lXED = pc.lXEI + pc.eOut := rfl
  have aXEC : pc.lXEC = pc.lXED + pc.eOut := rfl
  have aXLO : pc.lXLO = pc.lXEC + pc.lRJ + 1 := rfl
  have aXLV : pc.lXLV = pc.lXLO + pc.lRI + 1 := rfl
  have aXRH : pc.lXRH = pc.lXLV + pc.lOut := rfl
  have aXRD : pc.lXRD = pc.lXRH + pc.I_slab := rfl
  have aYT : pc.lYT = pc.lXRD + pc.I_slab := rfl
  have aYEO : pc.lYEO = pc.lYT + pc.lJI := rfl
  have aYEI : pc.lYEI = pc.lYEO + pc.R_rect + 1 := rfl
  have aYED : pc.lYED = pc.lYEI + pc.eOut := rfl
  have aSEEN : pc.lSEEN = pc.lYED + pc.eOut := rfl
  have aYLV : pc.lYLV = pc.lSEEN + pc.lQr := rfl
  have aSOLS : pc.lSOLS = pc.lYLV + pc.lOut := rfl
  have aDIV : pc.lDIV = pc.lSOLS + 5 * pc.lRJI := rfl
  have eRJ : pc.lRJ = pc.R_rect * pc.J_rect := rfl
  have eRI : pc.lRI = pc.R_rect * pc.I_slab := rfl
  have eJI : pc.lJI = pc.J_rect * pc.I_slab := rfl
  have eRJI : pc.lRJI = pc.R_rect * pc.J_rect * pc.I_slab := rfl
  have hFRu : pc.lFR = pc.SCR + 64 * (pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH +
    pc.lRJI + 1) := rfl
  have hQH2 : 2 ^ (pc.wRed + pc.s + 1) = 2 * pc.lQH := by rw [pc.lQH_eq, pow_succ]; ring
  have hcard : (srListSolsMasked (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s)
      pc.childMask).card = pc.IwM := by
    rw [sr2pc_masked_adapt hok.hs, sr2ma_card_eq hok.hs]; rfl
  have hIw := pc.IwM_le_RJI
  have hIJ : pc.I_slab ≤ pc.lJI := by rw [eJI]; exact Nat.le_mul_of_pos_left _ hJ
  have hRJ : pc.R_rect ≤ pc.lRJ := by rw [eRJ]; exact Nat.le_mul_of_pos_right _ hJ
  have h3 : pc.lQr ≤ pc.lQH := by unfold lQH; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hneed : (needC [pc.N, pc.R_rect, pc.J_rect, pc.I_slab, 2 ^ (pc.wRed + pc.s)]).Ok E.lim
      pc.lFR (dr + 1) := by
    refine hok.hneed.mono le_rfl (by rw [pc.lFR_eq]) (by omega)
  have hYL : pc.lYLV + csrA.lOff (pc.R_rect * pc.I_slab) + 2 * pc.lQH ≤ pc.lFR := by
    have := pc.lYLV_room hJ; omega
  have hspec := hC [] E.lim (dr + 1) pc.N pc.f pc.e pc.R_rect pc.J_rect pc.I_slab
    (pc.wRed + pc.s) _ pc.childMask pc.lYT pc.lYEO pc.lYEI pc.lYED pc.L_OFF pc.lYLV pc.MASK_C
    pc.lSOLS pc.lFR μ3 csrA trivial hN hpre e1 e2 e3 e4 e5 e6 hmask hneed
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hQH2]; exact le_trans hYL hFR) (by omega) (by rw [hcard]; omega)
    (fun a ha => by rw [hcard]; rcases ha with h | h | h | h | h | h | h <;> omega)
  rw [List.append_nil, pc.childRed_eq hok.hs] at hspec
  unfold SrChildListCallSpec at hspec
  refine Ends.callTo hspec ?_ ?_ hd ?_
  · rintro r μ4 ⟨L, hnd, hset, hr, hseg, hfr⟩
    have hmem : ∀ u, u ∈ L ↔ u ∈ srListSols (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask
        pc.s) := fun u => by
      rw [← sr2pc_masked_adapt hok.hs, ← hset, List.mem_toFinset]
    have hlen : L.length = pc.IwM := by
      rw [← hcard, ← hset, List.toFinset_card_of_nodup hnd]
    exact ⟨r, rfl, L, hnd, hmem, hr, hlen, hseg, hfr⟩
  · refine ⟨by simp [sr2hcCArgs, Expr.Safe], ?_⟩
    simp only [sr2hcCArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (4 : ℕ) < 68 by norm_num), hl _ (show (5 : ℕ) < 68 by norm_num),
      hl _ (show (6 : ℕ) < 68 by norm_num), hl _ (show (1 : ℕ) < 68 by norm_num),
      hl _ (show (3 : ℕ) < 68 by norm_num), hl _ (show (2 : ℕ) < 68 by norm_num),
      hl _ (show (41 : ℕ) < 68 by norm_num), hl _ (show (52 : ℕ) < 68 by norm_num),
      hl _ (show (53 : ℕ) < 68 by norm_num), hl _ (show (54 : ℕ) < 68 by norm_num),
      hl _ (show (55 : ℕ) < 68 by norm_num), hl _ (show (27 : ℕ) < 68 by norm_num),
      hl _ (show (57 : ℕ) < 68 by norm_num), hl _ (show (16 : ℕ) < 68 by norm_num),
      hl _ (show (58 : ℕ) < 68 by norm_num), hl _ (show (67 : ℕ) < 68 by norm_num)]
    simp [frame, L1, lVals, descWords, htail, pc.lQH_eq]
  · simp only [sr2hcCArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega

/-- Time of the down step. -/
def Dsteps : ℕ := 20 * 2 ^ pc.wRed + 40 * pc.IwM + 40

set_option maxHeartbeats 4000000 in
/-- **The down step.** -/
theorem sr2hcD_ends {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} {P : Program} {d iD POOL_IN : ℕ}
    {l : List ℤ} {μ4 : ℕ → ℤ} (hok : pc.Ok N0c needC dd) (htail : pc.tail = false)
    (hpD : P[iD]? = some sr2maDownBody) (hd : d < E.lim.depth)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    {L : List (SrSol pc.R_rect pc.J_rect pc.I_slab (pc.wRed + pc.s))}
    (hmem : ∀ u, u ∈ L ↔ u ∈ srListSols (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s))
    (hlen : L.length = pc.IwM) (hl69 : frame l 69 = (L.length : ℤ))
    (hseg : Seg μ4 pc.lSOLS (L.flatMap srSolWords)) :
    Ends E.lim P d (.call iD sr2pcDArgs 68) ⟨frame l, μ4⟩ pc.Dsteps
      (fun σ => (∃ r, σ.loc = frame (setLocal l 68 r)) ∧
        Seg σ.mem pc.lSOLS ((L.map (sr2maSolDown pc.s)).flatMap srSolWords) ∧
        ∀ a, (a < pc.lSOLS ∨ pc.lKEY ≤ a) → σ.mem a = μ4 a) := by
  have hJ := hok.hJ_pos
  have hFR := pc.lFR_le_space hok
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hok.hneed.space
  have hIw := pc.IwM_le_RJI
  have hend := pc.lOUT_end hJ
  have aDIV : pc.lDIV = pc.lSOLS + 5 * pc.lRJI := rfl
  have aKEY : pc.lKEY = pc.lDIV + pc.lQH := rfl
  have eRJI : pc.lRJI = pc.R_rect * pc.J_rect * pc.I_slab := rfl
  have hKO : pc.lKEY ≤ pc.lOUT := by
    simp only [lOUT, lNEXT, lHEAD, lVAL, lCUR, lOFF]; omega
  have hFRu : pc.lFR = pc.SCR + 64 * (pc.lRJ + pc.lRI + pc.lJI + pc.eOut + pc.lOut + 2 * pc.lQH +
    pc.lRJI + 1) := rfl
  have h5 : ((5 : ℕ) : ℤ) ≤ E.lim.word :=
    le_trans (by exact_mod_cast (by omega : 5 ≤ E.lim.space)) hsw
  have hM := sr2maDown_meets (lim := E.lim) (P := P) (dd := d + 1) (w := pc.wRed) (s := pc.s)
    (DIV := pc.lDIV) hpD hseg
    (fun u hu => sr2ma_sol_dvd hok.hs ((hmem u).1 hu)) (by omega)
    (by rw [← pc.lQH_eq]; omega) (Or.inl (by omega)) hsw (by exact_mod_cast h5)
  refine Ends.callTo hM ?_ ?_ hd ?_
  · rintro r μ5 ⟨-, hseg', hfr⟩
    refine ⟨⟨r, rfl⟩, hseg', fun a ha => hfr a ?_ ?_⟩
    · omega
    · rw [← pc.lQH_eq]; omega
  · refine ⟨by simp [sr2pcDArgs, Expr.Safe], ?_⟩
    simp only [sr2pcDArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (58 : ℕ) < 68 by norm_num), hl _ (show (40 : ℕ) < 68 by norm_num),
      hl _ (show (39 : ℕ) < 68 by norm_num), hl _ (show (59 : ℕ) < 68 by norm_num), hl69]
    simp [frame, L1, lVals, descWords, htail, lH, lQr]
  · simp only [sr2pcDArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold Dsteps sr2maDownSteps
    omega

end Sr2HubPiece2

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
# Hub2 piece callee: the lift step (`ModSr2Hub2CallM3`)

Part of `sr2hb2_pieceLib`. Shared by both modes: the position-record lift `sr2hcLiftBody` on a
candidate list `Lm` at `lSOLS` (the child's merged solutions in mode 0, the generator's
candidates in tail mode), reading the frozen child CSR (words `23, 27, 28, 17, 26`).
* `csrMove`: the frozen child CSR in any memory that agrees below `SCR`.
* `liftIn`: the lift input `Sr2pcTIn` from `CsrOK` + `CellMem`.
* `sr2hcL_ends`: the lift call; its records are `sr2hcPW (sr2hcPos μL E_D cOff)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Lift arguments (`Sr2plData.args` with the frozen child CSR). -/
def sr2hcLArgs : List Expr :=
  [v 58, v 69, v 3, v 2, v 36, v 23, v 27, v 28, v 17, v 26, v 35, v 30, v 39, v 60, v 61, v 62,
    v 63, v 64, v 65, v 66]

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- The placement part of `CsrOK`. -/
lemma csrOK_lay {μ : ℕ → ℤ} {csr : SrListCsr pc.child μ} (h : pc.CsrOK μ csr) :
    csr.T_TAB + pc.J_rect * pc.I_slab ≤ pc.SCR ∧ csr.E_OFF + pc.R_rect + 1 ≤ pc.SCR ∧
    csr.E_I + csr.eOff pc.R_rect ≤ pc.SCR ∧ csr.E_D + csr.eOff pc.R_rect ≤ pc.SCR ∧
    csr.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR ∧
    csr.L_VAL + csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.SCR := by
  obtain ⟨-, -, -, -, -, -, -, -, -, b1, b2, b3, b4, b5, b6, -⟩ := h
  exact ⟨b1, b2, b3, b4, b5, b6⟩

/-- The frozen child CSR, moved to a memory that agrees below `SCR`. -/
def csrMove {μ μL : ℕ → ℤ} (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr)
    (hlow : ∀ a < pc.SCR, μL a = μ a) : SrListCsr pc.child μL :=
  srListCsr_of_mem_eq csr
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).1; omega))
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).2.1; omega))
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).2.2.1; omega))
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).2.2.2.1; omega))
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).2.2.2.2.1; omega))
    (fun a _ h2 => hlow a (by have := (pc.csrOK_lay hcsr).2.2.2.2.2; omega))

/-- The lift's layout inside the piece layout (inputs below `SCR`). -/
lemma lift_lay (hJ : 0 < pc.J_rect) {n e t a1 a2 a3 a4 a5 a6 space : ℕ} (hn : n ≤ pc.lRJI)
    (he : e ≤ pc.eOut) (h1 : a1 + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR) (h2 : a2 + e ≤ pc.SCR)
    (h3 : a3 + 2 ^ E.w ≤ pc.SCR) (h4 : a4 + pc.J_rect * pc.I_slab ≤ pc.SCR)
    (h5 : a5 + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR) (h6 : a6 + t ≤ pc.SCR)
    (hFR : pc.lFR ≤ space) :
    pc.lSOLS + 5 * n ≤ pc.lKEY ∧ a1 + pc.R_rect * pc.J_rect + 1 ≤ pc.lKEY ∧
    a2 + e ≤ pc.lKEY ∧ a3 + 2 ^ E.w ≤ pc.lKEY ∧
    a4 + pc.J_rect * pc.I_slab ≤ pc.lKEY ∧ a5 + pc.R_rect * pc.I_slab + 1 ≤ pc.lKEY ∧
    a6 + t ≤ pc.lKEY ∧ pc.lKEY + n ≤ pc.lOFF ∧
    pc.lOFF + pc.R_rect * pc.J_rect + 1 ≤ pc.lCUR ∧ pc.lCUR + pc.R_rect * pc.J_rect ≤ pc.lVAL ∧
    pc.lVAL + n ≤ pc.lHEAD ∧ pc.lHEAD + 2 ^ pc.wRed ≤ pc.lNEXT ∧ pc.lNEXT + e ≤ pc.lOUT ∧
    pc.lOUT + 5 * n ≤ space := by
  have hend := pc.lOUT_end hJ
  have k1 : pc.SCR ≤ pc.lKEY := by
    simp only [lKEY, lDIV, lSOLS, lYLV, lSEEN, lYED, lYEI, lYEO, lYT, lXRD, lXRH, lXLV, lXLO,
      lXEC, lXED, lXEI, lXEO, lXT]; omega
  have k8 : pc.lSOLS + 5 * pc.lRJI ≤ pc.lKEY := by simp only [lKEY, lDIV]; omega
  have k9 : pc.lKEY + pc.lRJI ≤ pc.lOFF := by simp only [lOFF]; omega
  have k10 : pc.lOFF + pc.R_rect * pc.J_rect + 1 ≤ pc.lCUR := by simp only [lCUR, lRJ]; omega
  have k11 : pc.lCUR + pc.R_rect * pc.J_rect ≤ pc.lVAL := by simp only [lVAL, lRJ]; omega
  have k12 : pc.lVAL + pc.lRJI ≤ pc.lHEAD := by simp only [lHEAD]; omega
  have k13 : pc.lHEAD + 2 ^ pc.wRed ≤ pc.lNEXT := by simp only [lNEXT, lQr]; omega
  have k14 : pc.lNEXT + pc.eOut ≤ pc.lOUT := by simp only [lOUT]; omega
  generalize pc.lSOLS = b1 at *
  generalize pc.lKEY = b2 at *
  generalize pc.lOFF = b8 at *
  generalize pc.lCUR = b9 at *
  generalize pc.lVAL = b10 at *
  generalize pc.lHEAD = b11 at *
  generalize pc.lNEXT = b12 at *
  generalize pc.lOUT = b13 at *
  generalize pc.lFR = b15 at *
  generalize pc.lRJI = b16 at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- **The lift input** for a candidate list `Lm` at `lSOLS`. -/
lemma liftIn {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} (hok : pc.Ok N0c needC dd)
    {μ μL : ℕ → ℤ} (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr) {cOff : ℕ → ℕ}
    (hcell : Sr2hcCellOK csr cOff)
    (hcm : ∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ))
    (hcmS : pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR)
    (hmod : ∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ))
    (hlow : ∀ a < pc.SCR, μL a = μ a)
    (Lm : List (SrSol pc.R_rect pc.J_rect pc.I_slab pc.wRed)) (hnd : Lm.Nodup)
    (hcand : ∀ s ∈ Lm, Sr2pcTCand pc.child pc.childMask pc.hwRed s)
    (hcomp : ∀ s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask, s ∈ Lm)
    (hrec : ∀ t (ht : t < Lm.length), μL (pc.lSOLS + 5 * t) = ((Lm[t]).v.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 1) = ((Lm[t]).i.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 2) = ((Lm[t]).d.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 3) = ((Lm[t]).j.val : ℤ))
    (hLmn : Lm.length ≤ pc.lRJI) :
    Sr2pcTIn E.lim pc.child pc.childMask pc.hwRed μL (pc.csrMove csr hcsr hlow) Lm cOff pc.lSOLS
      pc.E_COFF pc.E_D pc.MOD_TAB (csr.eOff pc.R_rect) pc.lKEY pc.lOFF pc.lCUR pc.lVAL pc.lHEAD
      pc.lNEXT pc.lOUT := by
  have hcsr' := hcsr
  obtain ⟨e1, -, -, e4, e5, e6, hLv, heO, hlO, b1, -, -, b4, b5, b6, -⟩ := hcsr'
  have hJ := hok.hJ_pos
  have hFR := pc.lFR_le_space hok
  have hMOD : pc.MOD_TAB + 2 ^ E.w ≤ pc.SCR := hok.htab.2.2.2.2.2
  have htot : cOff (pc.R_rect * pc.J_rect) = csr.eOff pc.R_rect := hcell.tot
  have hcellL : Sr2hcCellOK (pc.csrMove csr hcsr hlow) cOff :=
    ⟨hcell.hrow, hcell.hmono, hcell.hcol⟩
  have hLvL : ∀ q < (pc.csrMove csr hcsr hlow).lOff (pc.R_rect * pc.I_slab),
      0 ≤ μL ((pc.csrMove csr hcsr hlow).L_VAL + q) ∧
        μL ((pc.csrMove csr hcsr hlow).L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ) := fun q hq => by
    change q < csr.lOff (pc.R_rect * pc.I_slab) at hq
    change 0 ≤ μL (csr.L_VAL + q) ∧ μL (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)
    rw [hlow _ (by omega)]; exact hLv q hq
  have hED : ∀ q < csr.eOff pc.R_rect,
      0 ≤ μL (pc.E_D + q) ∧ μL (pc.E_D + q) < ((2 ^ E.w : ℕ) : ℤ) := fun q hq => by
    rw [hlow _ (by rw [e4] at b4; omega), ← e4]; exact sr2hc_ED_range csr hq
  exact {
    hnd := hnd
    hcand := hcand
    hcomp := hcomp
    hrec := hrec
    hL1 := sr2hc_hL1 _ pc.L_card_le_one hLvL
    heco := fun c hc => by rw [hlow _ (by omega)]; exact hcm c hc
    hecoMono := hcell.hmono
    hecoTot := le_of_eq htot
    hED := hED
    hEcell := fun v i => by
      refine ⟨fun p₁ p₂ a1 a2 a3 a4 he => hcellL.nodup v i p₁ p₂ a1 a2 a3 a4 ?_, fun x => ?_⟩
      · change μL (csr.E_D + p₁) = μL (csr.E_D + p₂); rw [e4]; exact he
      · have := hcellL.mem v i x
        change _ ↔ ∃ q, _ ∧ _ ∧ μL (csr.E_D + q) = _ at this
        rw [e4] at this; exact this
    hmod := fun x hx => by rw [hlow _ (by omega)]; exact hmod x hx
    lay := by
      change pc.lSOLS + 5 * Lm.length ≤ pc.lKEY ∧ pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.lKEY ∧
        pc.E_D + csr.eOff pc.R_rect ≤ pc.lKEY ∧ pc.MOD_TAB + 2 ^ E.w ≤ pc.lKEY ∧
        csr.T_TAB + pc.J_rect * pc.I_slab ≤ pc.lKEY ∧
        csr.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.lKEY ∧
        csr.L_VAL + csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.lKEY ∧ pc.lKEY + Lm.length ≤ pc.lOFF ∧
        pc.lOFF + pc.R_rect * pc.J_rect + 1 ≤ pc.lCUR ∧ pc.lCUR + pc.R_rect * pc.J_rect ≤ pc.lVAL ∧
        pc.lVAL + Lm.length ≤ pc.lHEAD ∧ pc.lHEAD + 2 ^ pc.wRed ≤ pc.lNEXT ∧
        pc.lNEXT + csr.eOff pc.R_rect ≤ pc.lOUT ∧ pc.lOUT + 5 * Lm.length ≤ E.lim.space
      rw [e4] at b4
      exact pc.lift_lay hJ hLmn heO hcmS b4 hMOD b1 b5 b6 hFR
    hsw := hok.hneed.space
    hQw := pc.two_pow_word hok }

/-- Time of the lift step on `nL` candidates. -/
def Lsteps (nL : ℕ) : ℕ :=
  400 * (nL + pc.R_rect * pc.J_rect + 2 ^ pc.wRed + pc.eOut + pc.Iw + 1) + 30

set_option maxHeartbeats 8000000 in
/-- **The lift step** on a candidate list `Lm` at `lSOLS`. -/
theorem sr2hcL_ends {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} {P : Program}
    {d iL iCsr POOL_IN : ℕ} {l : List ℤ} {μ μL : ℕ → ℤ} (hok : pc.Ok N0c needC dd)
    (hq : E.x.q = 2 ^ E.w)
    (hpL : P[iL]? = some (sr2hcLiftBody iCsr)) (hpC : P[iCsr]? = some akkBuildCsrBody)
    (hd : d + 1 < E.lim.depth)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr) {cOff : ℕ → ℕ}
    (hcell : Sr2hcCellOK csr cOff)
    (hcm : ∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ))
    (hcmS : pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR)
    (hmod : ∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ))
    (hlow : ∀ a < pc.SCR, μL a = μ a)
    (Lm : List (SrSol pc.R_rect pc.J_rect pc.I_slab pc.wRed)) (hnd : Lm.Nodup)
    (hcand : ∀ s ∈ Lm, Sr2pcTCand pc.child pc.childMask pc.hwRed s)
    (hcomp : ∀ s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask, s ∈ Lm)
    (hrec : ∀ t (ht : t < Lm.length), μL (pc.lSOLS + 5 * t) = ((Lm[t]).v.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 1) = ((Lm[t]).i.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 2) = ((Lm[t]).d.val : ℤ) ∧
      μL (pc.lSOLS + 5 * t + 3) = ((Lm[t]).j.val : ℤ))
    (hLmn : Lm.length ≤ pc.lRJI) (hl69 : frame l 69 = (Lm.length : ℤ)) :
    Ends E.lim P d (.call iL sr2hcLArgs 70) ⟨frame l, μL⟩ (pc.Lsteps Lm.length)
      (fun σ => ∃ r, σ.loc = frame (setLocal l 70 r) ∧
        ∃ Lf : List (SrSol pc.R_rect pc.J_rect pc.I_slab E.w), Lf.Nodup ∧
          (∀ y, y ∈ Lf ↔ y ∈ srListSolsMasked pc.child pc.childMask) ∧ r = (Lf.length : ℤ) ∧
          Seg σ.mem pc.lOUT (Lf.flatMap (sr2hcPW (sr2hcPos μL pc.E_D cOff))) ∧
          ∀ a < pc.lKEY, σ.mem a = μL a) := by
  have hin := pc.liftIn hok csr hcsr hcell hcm hcmS hmod hlow Lm hnd hcand hcomp hrec hLmn
  have hcsr' := hcsr
  obtain ⟨e1, -, -, e4, e5, e6, -, heO, -⟩ := hcsr'
  have hM := sr2hcLift_sem (lim := E.lim) (P := P) (d := d + 1) hpL hpC hd hin
  refine Ends.callTo hM ?_ ?_ (by omega) ?_
  · rintro r μ6 ⟨Lf, f1, f2, f3, f4, f5⟩
    exact ⟨r, rfl, Lf, f1, f2, f3, f4, f5⟩
  · refine ⟨by simp [sr2hcLArgs, Expr.Safe], ?_⟩
    simp only [sr2hcLArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (58 : ℕ) < 68 by norm_num), hl _ (show (3 : ℕ) < 68 by norm_num),
      hl _ (show (2 : ℕ) < 68 by norm_num), hl _ (show (36 : ℕ) < 68 by norm_num),
      hl _ (show (23 : ℕ) < 68 by norm_num), hl _ (show (27 : ℕ) < 68 by norm_num),
      hl _ (show (28 : ℕ) < 68 by norm_num), hl _ (show (17 : ℕ) < 68 by norm_num),
      hl _ (show (26 : ℕ) < 68 by norm_num), hl _ (show (35 : ℕ) < 68 by norm_num),
      hl _ (show (30 : ℕ) < 68 by norm_num), hl _ (show (39 : ℕ) < 68 by norm_num),
      hl _ (show (60 : ℕ) < 68 by norm_num), hl _ (show (61 : ℕ) < 68 by norm_num),
      hl _ (show (62 : ℕ) < 68 by norm_num), hl _ (show (63 : ℕ) < 68 by norm_num),
      hl _ (show (64 : ℕ) < 68 by norm_num), hl _ (show (65 : ℕ) < 68 by norm_num),
      hl _ (show (66 : ℕ) < 68 by norm_num), hl69]
    simp [frame, L1, lVals, descWords, lRJ, lQr, Sr2plData.args, sr2plD, csrMove,
      srListCsr_of_mem_eq, e1, e5, e6, hq]
  · simp only [sr2hcLArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold Lsteps
    have := pc.red_le_Iw
    omega

end Sr2HubPiece2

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
# Hub2 piece callee, mode 0: the driver (`ModSr2Hub2CallDrv`)

Part of `sr2hb2_pieceLib`. `sr2hcM0Body` runs layout, reduce-copy (from the frozen child CSR),
encode, child, down, lift (position records) and accumulate (over `PRE`). `sr2hcM0_ends`
composes the step lemmas; `M0steps_le` fits it in `pc.steps` with `400` steps to spare.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Accumulation arguments (`sr2hcS4_ends`: count `70`, records at `lOUT = 66`). -/
def sr2hcAccArgs : List Expr :=
  [v 70, v 66, v 9, v 10, v 12, v 13, v 18, v 29, v 31, v 32, v 33, v 14]

/-- The mode-0 driver (frame: the 36 descriptor words). -/
def sr2hcM0Body (iPow iR iE ic iD iL iAcc : ℕ) : Stmt :=
  sr2pcS1 iPow ;; (.call iR sr2hcRArgs 68 ;; (.call iE sr2hcEArgs 68 ;; (.call ic sr2hcCArgs 69 ;;
    (.call iD sr2pcDArgs 68 ;; (.call iL sr2hcLArgs 70 ;;
    (.call iAcc sr2hcAccArgs 68 ;; .set 0 (k 0)))))))

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- Time of the accumulation step. -/
def Asteps : ℕ := 120 * (srListSolsMasked pc.child pc.childMask).card + 40 * pc.Iw + 80

/-- Time of the mode-0 driver. -/
def M0steps (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) : ℕ :=
  pc.S1steps + pc.Rsteps + pc.Esteps + (stepsC pc.N pc.f pc.e pc.IwM + 20) +
    pc.Dsteps + pc.Lsteps pc.IwM + pc.Asteps + 60

/-- The frozen inputs of a piece, unpacked from `InMem`. -/
lemma inMem_unpack {μ : ℕ → ℤ} (hIn : pc.InMem μ) :
    ∃ (csr : SrListCsr pc.child μ) (cOff : ℕ → ℕ), pc.CsrOK μ csr ∧ Sr2hcCellOK csr cOff ∧
      (∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ)) ∧
      pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR ∧
      (∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ)) ∧
      (∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
        μ (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0) := by
  obtain ⟨-, -, -, -, hMK, ⟨csr, hcsr⟩, hmod⟩ := hIn
  obtain ⟨cOff, hcell, hcm, hcmS⟩ := pc.cellOK_of_mem hcsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨csr, cOff, hcsr, hcell, hcm, hcmS, hmod, hMK⟩

/-- `J ≤ word`. -/
lemma J_word {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} (hok : pc.Ok N0c needC dd) :
    (pc.J_rect : ℤ) ≤ E.lim.word := by
  refine le_trans ?_ hok.hword
  have h1 : pc.J_rect ≤ E.x.n := hok.hJn
  have h2 : E.x.n ≤ E.x.n * E.x.n * E.x.n := by
    rcases Nat.eq_zero_or_pos E.x.n with h | h
    · rw [h]
    · have := Nat.mul_le_mul (Nat.mul_le_mul h h) (le_refl E.x.n)
      simpa using this
  have h3 : pc.J_rect ≤ 2 ^ (E.w + pc.s + 2) + E.x.n * E.x.n * E.x.n + 1 :=
    le_trans h1 (le_trans h2 (le_trans (Nat.le_add_left _ _) (Nat.le_succ _)))
  exact_mod_cast h3

/-- Positions of the lift records (for `sr2hcS4_ends`). -/
lemma hpos_of {μ μL : ℕ → ℤ} (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr) {cOff : ℕ → ℕ}
    (hcell : Sr2hcCellOK csr cOff) (hlow : ∀ a < pc.SCR, μL a = μ a) :
    ∀ s ∈ srListSolsMasked pc.child pc.childMask,
      csr.eOff s.v.val ≤ sr2hcPos μL pc.E_D cOff s ∧
      sr2hcPos μL pc.E_D cOff s < csr.eOff (s.v.val + 1) ∧
      csr.eI (sr2hcPos μL pc.E_D cOff s) = s.i ∧ csr.eD (sr2hcPos μL pc.E_D cOff s) = s.d := by
  intro s hs
  have e4 : csr.E_D = pc.E_D := hcsr.2.2.2.1
  have hb := (pc.csrOK_lay hcsr).2.2.2.1
  have hag : ∀ q < csr.eOff pc.R_rect, μL (csr.E_D + q) = μ (csr.E_D + q) :=
    fun q hq => hlow _ (by omega)
  rw [mem_srListSolsMasked] at hs
  have := sr2hc_hpos hcell hag s hs.2.1
  rwa [e4] at this

set_option maxHeartbeats 8000000 in
/-- **The mode-0 driver.** -/
theorem sr2hcM0_ends {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : E.Ok N0 kT planNeed)
    {N0c : ℕ} {needC : List ℕ → Need} {stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ} {d dr : ℕ}
    (hok : pc.Ok N0c needC d) (htail : pc.tail = false)
    {P : Program} {iPow iR iE ic iD iL iCsr iAcc POOL_IN : ℕ}
    (hpP : P[iPow]? = some sr2pcPowBody)
    (hpR : P[iR]? = some sr2hprBody) (hpE : P[iE]? = some sr2maEncodeBody)
    (hC : SrChildSolves2 (fun _ => True) N0c P ic stepsC needC)
    (hpD : P[iD]? = some sr2maDownBody) (hpL : P[iL]? = some (sr2hcLiftBody iCsr))
    (hpC : P[iCsr]? = some akkBuildCsrBody) (hpA : P[iAcc]? = some sr2hcAccBody)
    (hd : dr + 2 < E.lim.depth) (hdr : dr ≤ d + 5)
    {AUX_END : ℕ} {img : ℕ → ℤ} (hmemAll : ∀ μ, sr2hbFrozen E AUX_END img μ → pc.InMem μ)
    (hAUX : E.PLAN_SCR ≤ AUX_END) (hscr : AUX_END ≤ pc.SCR)
    {μent μ : ℕ → ℤ} {raw acc : Fin (E.R * nPools) → ℤ × ℤ}
    (hpm : Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw acc μ)
    (himg : ∀ a, a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) → img a = μent a)
    (hword : ∀ q, 0 ≤ (acc q).1 ∧ 0 ≤ (acc q).2 ∧ (acc q + pc.val q).1 ≤ E.lim.word ∧
      (acc q + pc.val q).2 ≤ E.lim.word)
    (hnP : 0 < nPools) (hnPB : nPools ≤ 2 ^ E.B) (hIn : pc.InMem μ) :
    Ends E.lim P dr (sr2hcM0Body iPow iR iE ic iD iL iAcc)
      ⟨frame (pc.descWords POOL_IN), μ⟩ (pc.M0steps stepsC)
      (fun σ => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) σ.mem) := by
  have hJ := hok.hJ_pos
  have hFR := pc.lFR_le_space hok
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hok.hneed.space
  have hq : E.x.q = 2 ^ E.w := hE.hq
  have htab := hok.htab
  have hJw := pc.J_word hok
  obtain ⟨csr, cOff, hcsr, hcell, hcm, hcmS, hmod0, hMK⟩ := pc.inMem_unpack hIn
  have hLO : pc.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR := by
    have := (pc.csrOK_lay hcsr).2.2.2.2.1; rw [hcsr.2.2.2.2.1] at this; exact this
  have hMOD : pc.MOD_TAB + 2 ^ E.w ≤ pc.SCR := htab.2.2.2.2.2
  have hMKb : pc.MASK_C + pc.J_rect * pc.I_slab ≤ pc.SCR := htab.2.2.2.2.1
  have hmaskAt : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      pc.MASK_C + j'.val * pc.I_slab + i'.val < pc.SCR := fun j' i' => by
    have := Nat.mul_le_mul_right pc.I_slab (show j'.val + 1 ≤ pc.J_rect from j'.isLt)
    rw [Nat.succ_mul] at this; have := i'.isLt; omega
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD,
    bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, bDIV, bKEY, bOFF, bCUR, bVAL, bHEAD, bNEXT, bOUT,
    -⟩ := pc.lay_bounds hJ
  have oXT : pc.SCR = pc.lXT := rfl
  have oYT : pc.lXT ≤ pc.lYT := by
    simp only [lYT, lXRD, lXRH, lXLV, lXLO, lXEC, lXED, lXEI, lXEO]; omega
  have oSOLS : pc.lYT ≤ pc.lSOLS := by
    simp only [lSOLS, lYLV, lSEEN, lYED, lYEI, lYEO]; omega
  have oKEY : pc.lSOLS ≤ pc.lKEY := by simp only [lKEY, lDIV]; omega
  have oOUT : pc.lKEY ≤ pc.lOUT := by simp only [lOUT, lNEXT, lHEAD, lVAL, lCUR, lOFF]; omega
  have oFR := pc.lOUT_end hJ
  have hsols := pc.sols_le_RJI
  have eRJI : pc.lRJI = pc.R_rect * pc.J_rect * pc.I_slab := rfl
  unfold sr2hcM0Body M0steps
  -- S1
  refine Ends.pieceThen (pc.sr2pcS1_ends (d := dr) POOL_IN htail hpP (by omega) hJ hFR hsw) ?_
    (by omega)
  rintro ⟨loc0, m0⟩ ⟨hloc0, hm0⟩
  dsimp only at hloc0 hm0; subst hloc0; subst m0
  have hl0 : ∀ j < 68, frame (pc.L1 POOL_IN) j = frame (pc.L1 POOL_IN) j := fun _ _ => rfl
  -- R
  refine Ends.pieceThen (pc.sr2hcR_ends (P := P) (d := dr) hok htail hpR (by omega) hl0 hFR hsw
    csr hcsr hcell hcm hcmS hmod0) ?_ (by omega)
  rintro ⟨loc2, μ2⟩ ⟨⟨r2, hloc2⟩, hR2⟩
  dsimp only at hloc2 hR2; subst hloc2
  have hl2 := sr2pc_hl_set hl0 (le_refl 68) r2
  have hfr2 := hR2.2
  have hmask2 : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      μ2 (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0 :=
    fun j' i' => by
      have := hmaskAt j' i'
      rw [hfr2 _ (Or.inl (by omega))]; exact hMK j' i'
  -- E
  refine Ends.pieceThen (pc.sr2hcE_ends (P := P) (d := dr) hok htail hpE (by omega) hl2 hFR hsw
    hJw hR2 hLO hmask2) ?_ (by omega)
  rintro ⟨loc3, μ3⟩ ⟨⟨r3, hloc3⟩, hE3⟩
  dsimp only at hloc3 hE3; subst hloc3
  have hl3 := sr2pc_hl_set hl2 (le_refl 68) r3
  have hfr3 := hE3.2
  have hmask3 : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      μ3 (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0 :=
    fun j' i' => by
      have := hmaskAt j' i'
      rw [hfr3 _ (Or.inl (by omega))]; exact hmask2 j' i'
  -- C
  refine Ends.pieceThen (pc.sr2hcC_ends (P := P) (dr := dr) hok htail hC (by omega)
    (by omega) hl3 hE3 hLO hmask3) ?_ (by omega)
  rintro ⟨loc4, μ4⟩ ⟨r4, hloc4, L, hnd, hmem, hr4, hlen, hseg4, hfr4⟩
  dsimp only at hloc4 hseg4 hfr4; subst hloc4
  have hl4 := sr2pc_hl_set hl3 (by norm_num : 68 ≤ 69) r4
  have hl69 : frame (setLocal (setLocal (setLocal (pc.L1 POOL_IN) 68 r2) 68 r3) 69 r4) 69 =
      (L.length : ℤ) := by rw [frame_setLocal, if_pos rfl, hr4]
  -- D
  refine Ends.pieceThen (pc.sr2hcD_ends (P := P) (d := dr) hok htail hpD (by omega) hl4 hmem hlen
    hl69 hseg4) ?_ (by omega)
  rintro ⟨loc5, μ5⟩ ⟨⟨r5, hloc5⟩, hseg5, hfr5⟩
  dsimp only at hloc5 hseg5 hfr5; subst hloc5
  have hl5 := sr2pc_hl_set hl4 (le_refl 68) r5
  have hIw := pc.IwM_le_RJI
  -- memory below `SCR` from `μ` to `μ5`
  have hlow5 : ∀ a < pc.SCR, μ5 a = μ a := fun a ha => by
    rw [hfr5 a (Or.inl (by omega)), hfr4 a (by omega) (Or.inl (by omega)),
      hfr3 a (Or.inl (by omega)), hfr2 a (Or.inl (by omega))]
  -- the merged candidates
  obtain ⟨hnd', hLm', hlen'⟩ := sr2ma_list_down hok.hs (pc.child.reduce pc.hwRed) pc.childMask
    hnd hmem
  have hLlen : (L.map (sr2maSolDown pc.s)).length = pc.IwM := by rw [hlen', hlen]
  have hl69' : frame (setLocal (setLocal (setLocal (setLocal (pc.L1 POOL_IN) 68 r2) 68 r3) 69 r4)
      68 r5) 69 = ((L.map (sr2maSolDown pc.s)).length : ℤ) := by
    rw [frame_setLocal, if_neg (by norm_num), hlen']; exact hl69
  have hpt := sr2maOut_seg_to_pointwise hseg5
  have hLs : pc.Lsteps (L.map (sr2maSolDown pc.s)).length = pc.Lsteps pc.IwM := by rw [hLlen]
  -- L
  refine Ends.pieceThen (pc.sr2hcL_ends (P := P) (d := dr) hok hq hpL hpC (by omega) hl5 csr hcsr
    hcell hcm hcmS hmod0 hlow5 (L.map (sr2maSolDown pc.s)) hnd'
    (fun s hs => sr2pcT_cand_of_sol ((hLm' s).1 hs) (pc.L_card_le_one _ _))
    (fun s hs => (hLm' s).2 hs)
    (fun t ht => by obtain ⟨a, b, c, e, -⟩ := hpt t ht; exact ⟨a, b, c, e⟩)
    (by rw [hLlen, eRJI]; exact hIw) hl69') ?_ (by rw [hLs]; omega)
  rintro ⟨loc6, μ6⟩ ⟨r6, hloc6, Lf, hndf, hmemf, hr6, hseg6, hfr6⟩
  dsimp only at hloc6 hseg6 hfr6; subst hloc6
  have hl6 := sr2pc_hl_set hl5 (by norm_num : 68 ≤ 70) r6
  have hset : Lf.toFinset = srListSolsMasked pc.child pc.childMask := by
    ext y; rw [List.mem_toFinset]; exact hmemf y
  have hLf : Lf.length = (srListSolsMasked pc.child pc.childMask).card := by
    rw [← hset, List.toFinset_card_of_nodup hndf]
  have hlow : ∀ a < pc.SCR, μ6 a = μ a := fun a ha => by
    rw [hfr6 a (by omega), hlow5 a ha]
  have h5w : (5 : ℤ) ≤ E.lim.word := by
    have : (5 : ℤ) ≤ (E.lim.space : ℤ) := by exact_mod_cast (show 5 ≤ E.lim.space by
      simp only [lFR] at hFR; omega)
    omega
  have hv : ∀ j < 68, frame (setLocal (setLocal (setLocal (setLocal (setLocal
      (pc.L1 POOL_IN) 68 r2) 68 r3) 69 r4) 68 r5) 70 r6) j = frame (pc.L1 POOL_IN) j := hl6
  refine (pc.sr2hcS4_ends (Prog := P) (d := dr) hE hpA (by omega) hmemAll hAUX hscr hpm himg hword
    hnP hnPB hsw h5w ⟨htab.1, htab.2.1, htab.2.2.2.1⟩ hlow csr hcsr _
    (pc.hpos_of csr hcsr hcell hlow5) Lf hndf hset (OUT := pc.lOUT) (by omega) (by rw [hLf]; omega)
    hseg6 (xF := 70) (xO := 66) (y := 68) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
    (fun σ h => h)
  · rw [frame_setLocal, if_pos rfl, hr6]
  on_goal 12 => unfold Asteps; rw [hLf]; omega
  all_goals (rw [hv] <;> simp [frame, L1, lVals, descWords, htail])

/-- The mode-0 driver fits the piece budget with `400` steps to spare (entry dispatch). -/
lemma M0steps_le (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (htail : pc.tail = false) (hs : 1 ≤ pc.s)
    (hJ : 0 < pc.J_rect) :
    pc.M0steps stepsC + 400 ≤ pc.steps stepsC := by
  unfold steps M0steps S1steps Rsteps Esteps Dsteps Lsteps Asteps locSteps sr2maTableSteps
  rw [htail]; simp only [Bool.false_eq_true, ite_false]
  have h1 : pc.wRed < 2 ^ pc.wRed := Nat.lt_two_pow_self
  have h2 : pc.s < 2 ^ pc.s := Nat.lt_two_pow_self
  have h3 : 2 ^ (pc.wRed + pc.s) = 2 ^ pc.wRed * 2 ^ pc.s := pow_add _ _ _
  have h4 : 2 ^ pc.wRed ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ pc.s ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ≤ 2 ^ (pc.wRed + pc.s) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 := pc.IwM_le_Iw
  have h8 : 40 * pc.J_rect * pc.I_slab = 40 * (pc.J_rect * pc.I_slab) := by ring
  rw [h8]
  clear h3
  generalize 2 ^ (pc.wRed + pc.s) = Q at *
  generalize 2 ^ pc.wRed = Qr at *
  generalize 2 ^ pc.s = H at *
  omega

end Sr2HubPiece2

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
# Hub2 piece callee, tail mode: the candidate list (`ModSr2Hub2CallTailSem`)

Part of `sr2hb2_pieceLib`. Copy of `ModSr2HubPieceCallTailSem` for `Sr2HubPiece2` (tail mode,
`J_rect = 1`): the generator's records are the candidate list `tLm` of the lift (`Sr2pcTIn`):
duplicate-free, all candidates, and containing every merged masked reduced solution
(`tLm_spec`). The generic helpers (`sr2pcT_div_lt`, `sr2pcGenL_mem`, ...) are reused.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- The receiver value of cell `t` (an element of `L(t / I, t % I)` when it is nonempty). -/
noncomputable def tE0 (t : ℕ) : ZMod (2 ^ E.w) :=
  if h : t < pc.R_rect * pc.I_slab then
    if hne : (pc.child.L ⟨t / pc.I_slab, sr2pcT_div_lt h⟩ ⟨t % pc.I_slab, sr2pcT_mod_lt h⟩).Nonempty
    then hne.choose else 0
  else 0

lemma tE0_mem {t : ℕ} (v : Fin pc.R_rect) (j : Fin pc.I_slab) (hvj : v.val * pc.I_slab + j.val = t)
    (hne : (pc.child.L v j).Nonempty) : pc.tE0 t ∈ pc.child.L v j := by
  have ht : t < pc.R_rect * pc.I_slab := hvj ▸ sr2pl_idx_lt v.isLt j.isLt
  obtain ⟨d1, d2⟩ := sr2pcT_divmod (v := v.val) j.isLt
  rw [hvj] at d1 d2
  have hv : (⟨t / pc.I_slab, sr2pcT_div_lt ht⟩ : Fin pc.R_rect) = v := Fin.ext d1
  have hj : (⟨t % pc.I_slab, sr2pcT_mod_lt ht⟩ : Fin pc.I_slab) = j := Fin.ext d2
  unfold tE0
  rw [dif_pos ht]
  have key : ∀ (v' : Fin pc.R_rect) (j' : Fin pc.I_slab), v' = v → j' = j →
      (if hne' : (pc.child.L v' j').Nonempty then hne'.choose else 0) ∈ pc.child.L v j := by
    rintro v' j' rfl rfl; rw [dif_pos hne]; exact hne.choose_spec
  exact key _ _ hv hj

/-- `T(0, i)` as a number (`0` out of range). -/
def tTv (hJ : 0 < pc.J_rect) (i : ℕ) : ℕ :=
  if h : i < pc.I_slab then (pc.child.T ⟨0, hJ⟩ ⟨i, h⟩).val else 0

/-- The mask bit of slab cell `i` (`false` out of range). -/
def tMk (hJ : 0 < pc.J_rect) (i : ℕ) : Bool :=
  if h : i < pc.I_slab then pc.childMask ⟨0, hJ⟩ ⟨i, h⟩ else false

/-- The candidate of cell `t`. -/
noncomputable def tSol (hJ : 0 < pc.J_rect) (t : ℕ) (h : t < pc.R_rect * pc.I_slab) :
    SrSol pc.R_rect pc.J_rect pc.I_slab pc.wRed :=
  ⟨⟨t / pc.I_slab, sr2pcT_div_lt h⟩, ⟨0, hJ⟩,
    reduceMod pc.hwRed (pc.child.T ⟨0, hJ⟩ ⟨t % pc.I_slab, sr2pcT_mod_lt h⟩ - pc.tE0 t),
    ⟨t % pc.I_slab, sr2pcT_mod_lt h⟩, reduceMod pc.hwRed (pc.tE0 t)⟩

/-- The candidate list of the generator's output (cells in increasing order). -/
noncomputable def tLm (hJ : 0 < pc.J_rect) (lsF leF : ℕ → ℕ) :
    List (SrSol pc.R_rect pc.J_rect pc.I_slab pc.wRed) :=
  (sr2pcGenL lsF leF (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab)).pmap (pc.tSol hJ)
    fun _ ht => (sr2pcGenL_mem.1 ht).1

lemma tSol_d (hJ : 0 < pc.J_rect) (t : ℕ) (h : t < pc.R_rect * pc.I_slab) :
    (pc.tSol hJ t h).d.val = sr2pcGenD (fun t => (pc.tE0 t).val) (pc.tTv hJ)
      (fun x => x % 2 ^ pc.wRed) pc.I_slab (2 ^ E.w) t := by
  unfold tSol sr2pcGenD tTv
  dsimp only
  rw [dif_pos (sr2pcT_mod_lt h), reduceMod_val, sr2plX_eq]

variable {μ : ℕ → ℤ}

/-- The cell test of the generator is nonemptiness of the receiver set. -/
lemma tcond_iff (csr : SrListCsr pc.child μ)
    (hL1 : ∀ (v : Fin pc.R_rect) (j : Fin pc.I_slab),
      csr.lOff (v.val * pc.I_slab + j.val + 1) - csr.lOff (v.val * pc.I_slab + j.val) =
        (pc.child.L v j).card ∧ (pc.child.L v j).card ≤ 1)
    {t : ℕ} (v : Fin pc.R_rect) (j : Fin pc.I_slab) (hvj : v.val * pc.I_slab + j.val = t) :
    csr.lOff t < csr.lOff (t + 1) ↔ (pc.child.L v j).Nonempty := by
  obtain ⟨h1, -⟩ := hL1 v j
  rw [hvj] at h1
  have hmono : csr.lOff t ≤ csr.lOff (t + 1) := by
    have := sr2pl_idx_lt v.isLt j.isLt
    exact csr.hlOff_mono _ (by omega)
  rw [← Finset.card_pos]; omega

/-- The receiver value in memory. -/
lemma te0_val (csr : SrListCsr pc.child μ)
    (hL1 : ∀ (v : Fin pc.R_rect) (j : Fin pc.I_slab),
      csr.lOff (v.val * pc.I_slab + j.val + 1) - csr.lOff (v.val * pc.I_slab + j.val) =
        (pc.child.L v j).card ∧ (pc.child.L v j).card ≤ 1)
    {t : ℕ} (v : Fin pc.R_rect) (j : Fin pc.I_slab) (hvj : v.val * pc.I_slab + j.val = t)
    (hlt : csr.lOff t < csr.lOff (t + 1)) :
    μ (csr.L_VAL + csr.lOff t) = ((pc.tE0 t).val : ℤ) ∧ pc.tE0 t ∈ pc.child.L v j := by
  have hne := (pc.tcond_iff csr hL1 v j hvj).1 hlt
  have hmem := pc.tE0_mem v j hvj hne
  obtain ⟨q, hq1, hq2, hq3⟩ := (csr.hl_mem_iff v j _).1 hmem
  obtain ⟨h1, h2⟩ := hL1 v j
  rw [hvj] at hq1 hq2 h1
  have : q = csr.lOff t := by omega
  subst this
  exact ⟨hq3, hmem⟩

set_option maxHeartbeats 1600000 in
/-- **The candidate list.** -/
theorem tLm_spec (hJ : 0 < pc.J_rect) (hJ1 : pc.J_rect = 1) (csr : SrListCsr pc.child μ)
    (hL1 : ∀ (v : Fin pc.R_rect) (j : Fin pc.I_slab),
      csr.lOff (v.val * pc.I_slab + j.val + 1) - csr.lOff (v.val * pc.I_slab + j.val) =
        (pc.child.L v j).card ∧ (pc.child.L v j).card ≤ 1) :
    (pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))).Nodup ∧
    (∀ s ∈ pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1)),
      Sr2pcTCand pc.child pc.childMask pc.hwRed s) ∧
    (∀ s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask,
      s ∈ pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))) := by
  set G := sr2pcGenL csr.lOff (fun t => csr.lOff (t + 1)) (pc.tMk hJ) pc.I_slab
    (pc.R_rect * pc.I_slab) with hG
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.pmap ?_ (sr2pcGenL_nodup _ _ _ _ _)
    intro a ha b hb he
    have hv := congrArg (fun s => s.v.val) he
    have hj := congrArg (fun s => s.j.val) he
    simp only [tSol] at hv hj
    have e1 := Nat.div_add_mod' a pc.I_slab
    have e2 := Nat.div_add_mod' b pc.I_slab
    rw [hv, hj] at e1
    omega
  · intro s hs
    obtain ⟨t, htG, rfl⟩ := List.mem_pmap.1 hs
    obtain ⟨ht, hlt, hmk⟩ := sr2pcGenL_mem.1 htG
    have hvj : t / pc.I_slab * pc.I_slab + t % pc.I_slab = t := Nat.div_add_mod' t pc.I_slab
    obtain ⟨-, hmem⟩ := pc.te0_val csr hL1 ⟨t / pc.I_slab, sr2pcT_div_lt ht⟩
      ⟨t % pc.I_slab, sr2pcT_mod_lt ht⟩ hvj hlt
    refine ⟨?_, pc.tE0 t, hmem, rfl, rfl⟩
    unfold tMk at hmk
    rw [dif_pos (sr2pcT_mod_lt ht)] at hmk
    exact hmk
  · intro s hs
    rw [mem_srListSolsMasked] at hs
    obtain ⟨hm, -, hl, hsum⟩ := hs
    set t := s.v.val * pc.I_slab + s.j.val with htdef
    have ht : t < pc.R_rect * pc.I_slab := sr2pl_idx_lt s.v.isLt s.j.isLt
    obtain ⟨d1, d2⟩ := sr2pcT_divmod (v := s.v.val) s.j.isLt
    rw [← htdef] at d1 d2
    have hi0 : s.i = ⟨0, hJ⟩ := Fin.ext (by have := s.i.isLt; omega)
    change s.l ∈ (pc.child.L s.v s.j).image (reduceMod pc.hwRed) at hl
    obtain ⟨e, he, hle⟩ := Finset.mem_image.1 hl
    have hne : (pc.child.L s.v s.j).Nonempty := ⟨e, he⟩
    have hlt := (pc.tcond_iff csr hL1 s.v s.j htdef.symm).2 hne
    have he0 := pc.tE0_mem s.v s.j htdef.symm hne
    have hee : pc.tE0 t = e := Finset.card_le_one.mp (hL1 s.v s.j).2 _ he0 _ he
    have htG : t ∈ G := by
      rw [hG, sr2pcGenL_mem]
      refine ⟨ht, hlt, ?_⟩
      unfold tMk
      rw [dif_pos (sr2pcT_mod_lt ht)]
      have hjj : (⟨t % pc.I_slab, sr2pcT_mod_lt ht⟩ : Fin pc.I_slab) = s.j := Fin.ext d2
      rw [hjj, ← hi0]; exact hm
    refine List.mem_pmap.2 ⟨t, htG, ?_⟩
    change s.d + s.l = reduceMod pc.hwRed (pc.child.T s.i s.j) at hsum
    have hjj : (⟨t % pc.I_slab, sr2pcT_mod_lt ht⟩ : Fin pc.I_slab) = s.j := Fin.ext d2
    have hvv : (⟨t / pc.I_slab, sr2pcT_div_lt ht⟩ : Fin pc.R_rect) = s.v := Fin.ext d1
    unfold tSol
    rw [hjj, hvv, hee, hle, ← hi0, map_sub, ← hsum]
    ext <;> simp [hi0, hle]

/-- The candidate records: `tLm[c]` is the candidate of the `c`-th generated cell. -/
lemma tLm_getElem (hJ : 0 < pc.J_rect) (lsF leF : ℕ → ℕ) {c : ℕ}
    (hc : c < (pc.tLm hJ lsF leF).length) :
    ∃ hc' : c < (sr2pcGenL lsF leF (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab)).length,
      ∃ ht : (sr2pcGenL lsF leF (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab))[c] <
        pc.R_rect * pc.I_slab,
      (pc.tLm hJ lsF leF)[c] = pc.tSol hJ _ ht := by
  have hc' : c < (sr2pcGenL lsF leF (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab)).length := by
    simpa [tLm] using hc
  exact ⟨hc', (sr2pcGenL_mem.1 (List.getElem_mem hc')).1, by simp [tLm, List.getElem_pmap]⟩

lemma tLm_length (hJ : 0 < pc.J_rect) (lsF leF : ℕ → ℕ) :
    (pc.tLm hJ lsF leF).length =
      (sr2pcGenL lsF leF (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab)).length := by
  simp [tLm]

end Sr2HubPiece2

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
# Hub2 piece callee, tail mode: the driver (`ModSr2Hub2CallTail`)

Part of `sr2hb2_pieceLib`. In tail mode (`pc.tail = true`, `J_rect = 1`) there is no child call.
`sr2hcTailBody` runs layout, the candidate generator on the frozen child CSR (words `27, 28, 23`),
the position-record lift on the candidates (`sr2hcL_ends`) and the accumulation;
`sr2hcTail_ends` composes the steps and `Tsteps_le` fits it in `pc.steps` with `400` to spare.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Generator arguments: `L_OFF, L_VAL, T_TAB, MASK_C, MOD_TAB, SOLS, R·I, I, q`. -/
def sr2hcGArgs : List Expr := [v 27, v 28, v 23, v 16, v 35, v 58, v 37, v 2, v 30]

/-- The tail-mode driver (frame: the 36 descriptor words). -/
def sr2hcTailBody (iPow iG iL iAcc : ℕ) : Stmt :=
  sr2pcS1 iPow ;; (.call iG sr2hcGArgs 69 ;; (.call iL sr2hcLArgs 70 ;;
    (.call iAcc sr2hcAccArgs 68 ;; .set 0 (k 0))))

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- **The layout step (tail mode).** -/
theorem sr2hcS1T_ends {lim : Limits} {P : Program} {d iPow : ℕ} (POOL_IN : ℕ)
    (htail : pc.tail = true) (hpP : P[iPow]? = some sr2pcPowBody) (hd : d < lim.depth)
    (hJ : 0 < pc.J_rect) (hFR : pc.lFR ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {μ : ℕ → ℤ} :
    Ends lim P d (sr2pcS1 iPow) ⟨frame (pc.descWords POOL_IN), μ⟩ pc.S1steps
      (fun σ => σ.loc = frame (pc.L1 POOL_IN) ∧ σ.mem = μ) := by
  have hB : ∀ x : ℕ, x ≤ pc.lFR → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast le_trans hx hFR) hsw
  obtain ⟨bRJ, bRI, bJI, bQr, bH, bQH, bRJI, bXT, bXEO, bXEI, bXED, bXEC, bXLO, bXLV, bXRH, bXRD, bYT, bYEO, bYEI, bYED, bSEEN, bYLV, bSOLS, bDIV, bKEY, bOFF, bCUR, bVAL, bHEAD, bNEXT, bOUT, b5RJI, b64, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := pc.lay_bounds hJ
  clear hFR
  unfold sr2pcS1 S1steps
  simp only [Sr2HubPiece2.descWords, htail, ↓reduceIte]
  refine Ends.setToThen ((pc.lRJ : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRJ)) (by light_time)
  refine Ends.setToThen ((pc.lRI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRI)) (by light_time)
  refine Ends.setToThen ((pc.lJI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bJI)) (by light_time)
  refine Ends.callToThen (sr2pcPow_meets (s := pc.wRed) (d := d + 1) hpP (hB _ bQr)) ?_
    (by simp [Expr.Safe]) hd (by light_time)
  rintro _ _ ⟨rfl, rfl⟩
  refine Ends.callToThen (sr2pcPow_meets (s := pc.s) (d := d + 1) hpP (hB _ bH)) ?_
    (by simp [Expr.Safe]) hd (by light_time)
  rintro _ _ ⟨rfl, rfl⟩
  refine Ends.setToThen ((pc.lQH : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp [lQr])) (sr_gv_var (by simp [lH])) (hB _ bQH)) (by light_time)
  refine Ends.setToThen ((pc.lRJI : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ bRJI)) (by light_time)
  refine Ends.setToThen ((pc.lXT : ℕ) : ℤ) ?_ (sr_gv_var (by simp [lXT])) (by light_time)
  refine Ends.setToThen ((pc.lXEO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXEO)) (by light_time)
  refine Ends.setToThen ((pc.lXEI : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXEI))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXEI)) (by light_time)
  refine Ends.setToThen ((pc.lXED : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXED)) (by light_time)
  refine Ends.setToThen ((pc.lXEC : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXEC)) (by light_time)
  refine Ends.setToThen ((pc.lXLO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXLO))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXLO)) (by light_time)
  refine Ends.setToThen ((pc.lXLV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bXLV))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bXLV)) (by light_time)
  refine Ends.setToThen ((pc.lXRH : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXRH)) (by light_time)
  refine Ends.setToThen ((pc.lXRD : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bXRD)) (by light_time)
  refine Ends.setToThen ((pc.lYT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYT)) (by light_time)
  refine Ends.setToThen ((pc.lYEO : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYEO)) (by light_time)
  refine Ends.setToThen ((pc.lYEI : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bYEI))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bYEI)) (by light_time)
  refine Ends.setToThen ((pc.lYED : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYED)) (by light_time)
  refine Ends.setToThen ((pc.lSEEN : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bSEEN)) (by light_time)
  refine Ends.setToThen ((pc.lYLV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bYLV)) (by light_time)
  refine Ends.setToThen ((pc.lSOLS : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bSOLS)) (by light_time)
  refine Ends.setToThen ((pc.lDIV : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_mulN (sr_gv_const (c := 5) (hB 5 (by omega))) (sr_gv_var (by simp)) (hB _ b5RJI)) (hB _ bDIV)) (by light_time)
  refine Ends.setToThen ((pc.lKEY : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bKEY)) (by light_time)
  refine Ends.setToThen ((pc.lOFF : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bOFF)) (by light_time)
  refine Ends.setToThen ((pc.lCUR : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ (le_trans (Nat.le_succ _) bCUR))) (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ bCUR)) (by light_time)
  refine Ends.setToThen ((pc.lVAL : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bVAL)) (by light_time)
  refine Ends.setToThen ((pc.lHEAD : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bHEAD)) (by light_time)
  refine Ends.setToThen ((pc.lNEXT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bNEXT)) (by light_time)
  refine Ends.setToThen ((pc.lOUT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [lQr])) (hB _ bOUT)) (by light_time)
  refine Ends.setTo ((pc.lFR : ℕ) : ℤ) ⟨?_, rfl⟩
    (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_mulN (sr_gv_const (c := 64) (hB 64 (by omega)))
      (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN
        (sr_gv_var (by simp)) (sr_gv_var (by simp)) (hB _ c1)) (sr_gv_var (by simp))
        (hB _ c2)) (sr_gv_var (by simp)) (hB _ c3)) (sr_gv_var (by simp))
        (hB _ c4)) (sr_gv_mulN (sr_gv_const (c := 2) (hB 2 (by omega))) (sr_gv_var (by simp))
        (hB _ c5)) (hB _ c6)) (sr_gv_var (by simp)) (hB _ c7))
        (sr_gv_const (c := 1) (hB 1 (by omega))) (hB _ c8)) (hB _ c9))
      (hB _ le_rfl)) (by light_time)
  simp [Sr2HubPiece2.L1, Sr2HubPiece2.lVals, Sr2HubPiece2.descWords, htail, lQr, lH]

/-- The generated cells. -/
noncomputable def tG {μ : ℕ → ℤ} (hJ : 0 < pc.J_rect) (csr : SrListCsr pc.child μ) : List ℕ :=
  sr2pcGenL csr.lOff (fun t => csr.lOff (t + 1)) (pc.tMk hJ) pc.I_slab (pc.R_rect * pc.I_slab)

/-- The value word of a generated cell. -/
noncomputable def tD (hJ : 0 < pc.J_rect) : ℕ → ℕ :=
  sr2pcGenD (fun t => (pc.tE0 t).val) (pc.tTv hJ) (fun x => x % 2 ^ pc.wRed) pc.I_slab (2 ^ E.w)

/-- Layout facts of the tail (one column). -/
lemma tail_lay (hJ1 : pc.J_rect = 1) (hFR : pc.lFR ≤ E.lim.space) :
    pc.SCR ≤ pc.lSOLS ∧ pc.lSOLS + 5 * (pc.R_rect * pc.I_slab) ≤ E.lim.space ∧
    pc.lSOLS + 5 * (pc.R_rect * pc.I_slab) ≤ pc.lKEY ∧ pc.I_slab ≤ E.lim.space ∧
    pc.lRJI = pc.R_rect * pc.I_slab := by
  have hJ : 0 < pc.J_rect := by omega
  have hend := pc.lOUT_end hJ
  have eRJI : pc.lRJI = pc.R_rect * pc.I_slab := by
    unfold lRJI lRJ; rw [hJ1, mul_one]
  have k4 : pc.SCR ≤ pc.lSOLS := by
    simp only [lSOLS, lYLV, lSEEN, lYED, lYEI, lYEO, lYT, lXRD, lXRH, lXLV, lXLO, lXEC, lXED,
      lXEI, lXEO, lXT]; omega
  have k5 : pc.lSOLS + 5 * pc.lRJI = pc.lDIV := rfl
  have k6 : pc.lDIV ≤ pc.lKEY := by simp only [lKEY]; omega
  have k7 : pc.lKEY ≤ pc.lOUT := by simp only [lOUT, lNEXT, lHEAD, lVAL, lCUR, lOFF]; omega
  have k8 : pc.I_slab ≤ pc.lFR := by
    have := (pc.lay_bounds hJ).2.2.1
    have h2 : pc.lJI = pc.I_slab := by unfold lJI; rw [hJ1, one_mul]
    omega
  rw [eRJI] at k5 hend
  exact ⟨k4, by omega, by omega, by omega, eRJI⟩

set_option maxHeartbeats 4000000 in
/-- **The generator call** (on the frozen child CSR). -/
theorem sr2hcGT_ends {N0c : ℕ} {needC : List ℕ → Need} {dd : ℕ} {P : Program} {d iG POOL_IN : ℕ}
    {l : List ℤ} {μ : ℕ → ℤ} (hok : pc.Ok N0c needC dd) (htail : pc.tail = true)
    (hq : E.x.q = 2 ^ E.w) (hpG : P[iG]? = some sr2pcGenBody) (hd : d < E.lim.depth)
    (hl : ∀ j < 68, frame l j = frame (pc.L1 POOL_IN) j)
    (csr : SrListCsr pc.child μ) (hcsr : pc.CsrOK μ csr)
    (hmask : ∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
      μ (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0)
    (hmod : ∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ)) :
    Ends E.lim P d (.call iG sr2hcGArgs 69) ⟨frame l, μ⟩
      (210 * (pc.R_rect * pc.I_slab) + 50) fun σ =>
        σ.loc = frame (setLocal l 69 ((pc.tG hok.hJ_pos csr).length : ℤ)) ∧
        sr2pcGenRec σ.mem pc.lSOLS pc.I_slab (pc.tD hok.hJ_pos) (pc.tG hok.hJ_pos csr) ∧
        ∀ a, (a < pc.lSOLS ∨ pc.lSOLS + 5 * (pc.R_rect * pc.I_slab) ≤ a) → σ.mem a = μ a := by
  have hJ := hok.hJ_pos
  have hJ1 := hok.hTailJ htail
  have hFR := pc.lFR_le_space hok
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hok.hneed.space
  obtain ⟨-, -, -, -, hMKb, hMOD⟩ := hok.htab
  obtain ⟨y1, y2, -, y4, -⟩ := pc.tail_lay hJ1 hFR
  have hQw := pc.two_pow_word hok
  have hcsr' := hcsr
  obtain ⟨c1, -, -, -, c5, c6, hLv, -⟩ := hcsr'
  obtain ⟨b1, -, -, -, b5, b6⟩ := pc.csrOK_lay hcsr
  have hL1 := sr2hc_hL1 csr pc.L_card_le_one hLv
  have hJI1 : pc.J_rect * pc.I_slab = pc.I_slab := by rw [hJ1, one_mul]
  have hMK' : pc.MASK_C + pc.I_slab ≤ pc.SCR := by omega
  have hT' : csr.T_TAB + pc.I_slab ≤ pc.SCR := by omega
  rw [c1] at hT'; rw [c5] at b5; rw [c6] at b6
  have hin : Sr2pcGenIn E.lim μ pc.L_OFF pc.L_VAL pc.T_TAB pc.MASK_C pc.MOD_TAB pc.lSOLS
      (pc.R_rect * pc.I_slab) pc.I_slab (2 ^ E.w) csr.lOff (fun t => csr.lOff (t + 1))
      (fun t => (pc.tE0 t).val) (pc.tTv hJ) (fun x => x % 2 ^ pc.wRed) (pc.tMk hJ) := {
    hls := fun t ht => by
      rw [← c5]
      exact ⟨csr.hlOff_mem t (by omega), by
        have := csr.hlOff_mem (t + 1) (by omega); rwa [← add_assoc] at this⟩
    hmk := fun i hi => by
      have := hmask ⟨0, hJ⟩ ⟨i, hi⟩
      simp only [zero_mul, add_zero] at this
      rw [this]; unfold tMk; rw [dif_pos hi]
    hev := fun t ht hlt _ => by
      have hvj : t / pc.I_slab * pc.I_slab + t % pc.I_slab = t := Nat.div_add_mod' t pc.I_slab
      obtain ⟨h1, -⟩ := pc.te0_val csr hL1 ⟨t / pc.I_slab, sr2pcT_div_lt ht⟩
        ⟨t % pc.I_slab, sr2pcT_mod_lt ht⟩ hvj hlt
      have hle : csr.lOff (t + 1) ≤ csr.lOff (pc.R_rect * pc.I_slab) :=
        sr2pl_lOff_le csr (by omega)
      refine ⟨by rw [← c6]; exact h1, ZMod.val_lt _, by omega⟩
    hT := fun i hi => by
      have := csr.hT ⟨0, hJ⟩ ⟨i, hi⟩
      simp only [zero_mul, add_zero] at this
      rw [← c1, this]; unfold tTv; rw [dif_pos hi]
      exact ⟨rfl, ZMod.val_lt _⟩
    hmd := fun x hx => hmod x hx
    lay := ⟨by omega, by omega, by omega, by omega, y2⟩
    hIN := y4
    hNI := fun h => Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at h; omega)
    hsw := hsw
    hQw := hQw }
  have hM := sr2pcGen_meets (P := P) (p := iG) (d := d + 1) hpG hin
  refine Ends.callTo hM ?_ ?_ hd ?_
  · rintro r μ2 ⟨hr, hrec, hfr⟩
    exact ⟨by rw [hr]; rfl, hrec, hfr⟩
  · refine ⟨by simp [sr2hcGArgs, Expr.Safe], ?_⟩
    simp only [sr2hcGArgs, List.map_cons, List.map_nil, Expr.val]
    simp only [hl _ (show (27 : ℕ) < 68 by norm_num), hl _ (show (28 : ℕ) < 68 by norm_num),
      hl _ (show (23 : ℕ) < 68 by norm_num), hl _ (show (16 : ℕ) < 68 by norm_num),
      hl _ (show (35 : ℕ) < 68 by norm_num), hl _ (show (58 : ℕ) < 68 by norm_num),
      hl _ (show (37 : ℕ) < 68 by norm_num), hl _ (show (2 : ℕ) < 68 by norm_num),
      hl _ (show (30 : ℕ) < 68 by norm_num)]
    simp [frame, L1, lVals, descWords, htail, lRI, hq]
  · simp only [sr2hcGArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega

/-- Time of the tail driver. -/
def Tsteps : ℕ :=
  pc.S1steps + (210 * (pc.R_rect * pc.I_slab) + 50) + pc.Lsteps (pc.R_rect * pc.I_slab) +
    pc.Asteps + 60

set_option maxHeartbeats 8000000 in
/-- **The tail driver.** -/
theorem sr2hcTail_ends {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : E.Ok N0 kT planNeed)
    {N0c : ℕ} {needC : List ℕ → Need} {d dr : ℕ}
    (hok : pc.Ok N0c needC d) (htail : pc.tail = true)
    {P : Program} {iPow iG iL iCsr iAcc POOL_IN : ℕ}
    (hpP : P[iPow]? = some sr2pcPowBody) (hpG : P[iG]? = some sr2pcGenBody)
    (hpL : P[iL]? = some (sr2hcLiftBody iCsr))
    (hpC : P[iCsr]? = some akkBuildCsrBody) (hpA : P[iAcc]? = some sr2hcAccBody)
    (hd : dr + 2 < E.lim.depth)
    {AUX_END : ℕ} {img : ℕ → ℤ} (hmemAll : ∀ μ, sr2hbFrozen E AUX_END img μ → pc.InMem μ)
    (hAUX : E.PLAN_SCR ≤ AUX_END) (hscr : AUX_END ≤ pc.SCR)
    {μent μ : ℕ → ℤ} {raw acc : Fin (E.R * nPools) → ℤ × ℤ}
    (hpm : Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw acc μ)
    (himg : ∀ a, a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) → img a = μent a)
    (hword : ∀ q, 0 ≤ (acc q).1 ∧ 0 ≤ (acc q).2 ∧ (acc q + pc.val q).1 ≤ E.lim.word ∧
      (acc q + pc.val q).2 ≤ E.lim.word)
    (hnP : 0 < nPools) (hnPB : nPools ≤ 2 ^ E.B) (hIn : pc.InMem μ) :
    Ends E.lim P dr (sr2hcTailBody iPow iG iL iAcc)
      ⟨frame (pc.descWords POOL_IN), μ⟩ pc.Tsteps
      (fun σ => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) σ.mem) := by
  have hJ := hok.hJ_pos
  have hJ1 := hok.hTailJ htail
  have hFR := pc.lFR_le_space hok
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hok.hneed.space
  have hq : E.x.q = 2 ^ E.w := hE.hq
  have htab := hok.htab
  obtain ⟨csr, cOff, hcsr, hcell, hcm, hcmS, hmod0, hMK⟩ := pc.inMem_unpack hIn
  have hLv := hcsr.2.2.2.2.2.2.1
  obtain ⟨y1, y2, y3, y4, y5⟩ := pc.tail_lay hJ1 hFR
  have oFR := pc.lOUT_end hJ
  have oKEY : pc.lKEY ≤ pc.lOUT := by simp only [lOUT, lNEXT, lHEAD, lVAL, lCUR, lOFF]; omega
  unfold sr2hcTailBody Tsteps
  -- S1
  refine Ends.pieceThen (pc.sr2hcS1T_ends (d := dr) POOL_IN htail hpP (by omega) hJ hFR hsw) ?_
    (by omega)
  rintro ⟨loc0, m0⟩ ⟨hloc0, hm0⟩
  dsimp only at hloc0 hm0; subst hloc0; subst m0
  have hl0 : ∀ j < 68, frame (pc.L1 POOL_IN) j = frame (pc.L1 POOL_IN) j := fun _ _ => rfl
  -- G
  refine Ends.pieceThen (pc.sr2hcGT_ends (P := P) (d := dr) hok htail hq hpG (by omega) hl0 csr
    hcsr hMK hmod0) ?_ (by omega)
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hrec2, hfr2⟩
  dsimp only at hloc2 hrec2 hfr2; subst hloc2
  have hl2 := sr2pc_hl_set hl0 (by norm_num : 68 ≤ 69) ((pc.tG hJ csr).length : ℤ)
  have hlow2 : ∀ a < pc.SCR, μ2 a = μ a := fun a ha => hfr2 a (Or.inl (by omega))
  -- the candidates
  have hLG := sr2hc_hL1 csr pc.L_card_le_one hLv
  obtain ⟨hnd, hcand, hcomp⟩ := pc.tLm_spec hJ hJ1 csr hLG
  have hlen : (pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))).length = (pc.tG hJ csr).length :=
    pc.tLm_length hJ _ _
  have hGle : (pc.tG hJ csr).length ≤ pc.R_rect * pc.I_slab := sr2pcGenL_length_le _ _ _ _ _
  have hl69 : frame (setLocal (pc.L1 POOL_IN) 69 ((pc.tG hJ csr).length : ℤ)) 69 =
      ((pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))).length : ℤ) := by
    rw [frame_setLocal, if_pos rfl, hlen]
  have hLs : pc.Lsteps (pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))).length ≤
      pc.Lsteps (pc.R_rect * pc.I_slab) := by
    unfold Lsteps; rw [hlen]; omega
  -- L
  refine Ends.pieceThen (pc.sr2hcL_ends (P := P) (d := dr) hok hq hpL hpC (by omega) hl2 csr hcsr
    hcell hcm hcmS hmod0 hlow2 (pc.tLm hJ csr.lOff (fun t => csr.lOff (t + 1))) hnd hcand hcomp
    (fun t ht => by
      obtain ⟨hc', ht', he⟩ := pc.tLm_getElem hJ csr.lOff (fun t => csr.lOff (t + 1)) ht
      obtain ⟨a0, a1, a2, a3⟩ := hrec2 t hc'
      rw [he]
      refine ⟨a0, a1, ?_, a3⟩
      rw [a2, pc.tSol_d hJ _ ht']; rfl)
    (by rw [hlen, y5]; exact hGle) hl69) ?_ (by omega)
  rintro ⟨loc3, μ3⟩ ⟨r3, hloc3, Lf, hndf, hmemf, hr3, hseg3, hfr3⟩
  dsimp only at hloc3 hseg3 hfr3; subst hloc3
  have hset : Lf.toFinset = srListSolsMasked pc.child pc.childMask := by
    ext y; rw [List.mem_toFinset]; exact hmemf y
  have hLf : Lf.length = (srListSolsMasked pc.child pc.childMask).card := by
    rw [← hset, List.toFinset_card_of_nodup hndf]
  have hsols := pc.sols_le_RJI
  have eRJI : pc.lRJI = pc.R_rect * pc.J_rect * pc.I_slab := rfl
  have hlow : ∀ a < pc.SCR, μ3 a = μ a := fun a ha => by
    rw [hfr3 a (by omega), hlow2 a ha]
  have h5w : (5 : ℤ) ≤ E.lim.word := by
    have : (5 : ℤ) ≤ (E.lim.space : ℤ) := by exact_mod_cast (show 5 ≤ E.lim.space by
      simp only [lFR] at hFR; omega)
    omega
  have hl3 := sr2pc_hl_set hl2 (by norm_num : 68 ≤ 70) r3
  have hv : ∀ j < 68, frame (setLocal (setLocal (pc.L1 POOL_IN) 69
      ((pc.tG hJ csr).length : ℤ)) 70 r3) j = frame (pc.L1 POOL_IN) j := hl3
  refine (pc.sr2hcS4_ends (Prog := P) (d := dr) hE hpA (by omega) hmemAll hAUX hscr hpm himg hword
    hnP hnPB hsw h5w ⟨htab.1, htab.2.1, htab.2.2.2.1⟩ hlow csr hcsr _
    (pc.hpos_of csr hcsr hcell hlow2) Lf hndf hset (OUT := pc.lOUT) (by omega) (by rw [hLf]; omega)
    hseg3 (xF := 70) (xO := 66) (y := 68) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
    (fun σ h => h)
  · rw [frame_setLocal, if_pos rfl, hr3]
  on_goal 12 => unfold Asteps; rw [hLf]; omega
  all_goals (rw [hv] <;> simp [frame, L1, lVals, descWords, htail])

/-- The tail driver fits the piece budget with `400` steps to spare (entry dispatch). -/
lemma Tsteps_le (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (htail : pc.tail = true) (hs : 1 ≤ pc.s) :
    pc.Tsteps + 400 ≤ pc.steps stepsC := by
  unfold steps Tsteps S1steps Lsteps Asteps locSteps
  rw [htail]; simp only [ite_true]
  have h1 : pc.wRed < 2 ^ pc.wRed := Nat.lt_two_pow_self
  have h2 : pc.s < 2 ^ pc.s := Nat.lt_two_pow_self
  have h4 : 2 ^ pc.wRed ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ pc.s ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ≤ 2 ^ (pc.wRed + pc.s) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (pc.wRed + pc.s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 1 ≤ (pc.R_rect + 1) * (E.x.n + E.x.q + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h8 : 1000 * (pc.R_rect + 1) * (E.x.n + E.x.q + 1) =
      1000 * ((pc.R_rect + 1) * (E.x.n + E.x.q + 1)) := by ring
  rw [h8]
  generalize (pc.R_rect + 1) * (E.x.n + E.x.q + 1) = Z at *
  generalize 2 ^ (pc.wRed + pc.s) = Q at *
  generalize 2 ^ pc.wRed = Qr at *
  generalize 2 ^ pc.s = H at *
  omega

end Sr2HubPiece2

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
# Piece callee: the entry (`ModSr2HubPieceCallEntry`)

Part of `sr2hb_pieceLib_done` (task (d)). The piece callee takes the descriptor pointer `ptr`,
loads the 36 descriptor words `M[ptr + j]` as the arguments of the mode driver, and dispatches on
the mode word `M[ptr]`: `0` runs the mode-0 driver `sr2pcM0Body`, otherwise the tail driver
`sr2pcTailBody` (`sr2pcEntry_meets`). The dispatch costs at most `151` steps, within the `400`
spare steps of `M0steps_le` / `Tsteps_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 36 descriptor loads `M[v 0 + j]`. -/
def sr2pcLoadArgs : List Expr := (List.range 36).map fun j => M (v 0 +' k j)

/-- The entry: dispatch on the mode word. -/
def sr2pcEntryBody (iM0 iT : ℕ) : Stmt :=
  .ite (M (v 0) =' k 0) (.call iM0 sr2pcLoadArgs 0) (.call iT sr2pcLoadArgs 0)

lemma sr2pcLoad_cost : (sr2pcLoadArgs.map Expr.cost).sum = 144 := by decide

lemma sr2pcLoad_vals {lim : Limits} {ptr : ℕ} {μ : ℕ → ℤ} {W : List ℤ} (hW : W.length = 36)
    (hmem : ∀ j < 36, μ (ptr + j) = W.getD j 0) (hsp : ptr + 36 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    (∀ e ∈ sr2pcLoadArgs, e.Safe lim ⟨frame [(ptr : ℤ)], μ⟩) ∧
      sr2pcLoadArgs.map (·.val ⟨frame [(ptr : ℤ)], μ⟩) = W := by
  constructor
  · intro e he
    simp only [sr2pcLoadArgs, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    have h1 : ((ptr + j : ℕ) : ℤ) < lim.space := by exact_mod_cast (show ptr + j < lim.space by omega)
    simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr]
    have hf : frame [(ptr : ℤ)] 0 = ptr := by simp [frame]
    rw [hf]
    push_cast at h1
    refine ⟨⟨trivial, by omega, ?_⟩, by omega, h1⟩
    rw [abs_of_nonneg (by omega)]; omega
  · apply List.ext_getElem (by simp [sr2pcLoadArgs, hW])
    intro i h1 h2
    have hi : i < 36 := by simpa [sr2pcLoadArgs] using h1
    simp only [sr2pcLoadArgs, List.getElem_map, List.getElem_range, Expr.val, Op.eval]
    have hf : frame [(ptr : ℤ)] 0 = ptr := by simp [frame]
    rw [hf, show ((ptr : ℤ) + (i : ℤ)).toNat = ptr + i by omega, hmem i hi,
      List.getD_eq_getElem]

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)



end Sr2HubPiece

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
# R5 piece library: the code list and `sr2hb_pieceLib_done` (`ModSr2HubPieceCallDone`)

`sr2pcCode o ic` places, from index `o`: the entry (`o`), the mode-0 driver (`o+1`), the tail
driver (`o+2`), `2^s` (`o+3`), the extractor (`o+4`), the reduce-copy (`o+5`), the mask encoder
(`o+6`), the down step (`o+7`), the lift driver (`o+8`), its counting sort (`o+9`), the
accumulator (`o+10`) and the tail candidate generator (`o+11`); the child solver is at `ic`.
The descriptor words at `ptr = RDESC_BASE + pc·96` are read from the frozen planner image
(`Placed.rdesc` and the aux part of `Sr2PlanMem`).
-/

namespace APSPResearch.Modular.SharedRows

open Light


lemma sr2pcDone_desc_lt {pcv nP n j : ℕ} (hpc : pcv < nP) (hnP : nP ≤ n * n) (hj : j < 36) :
    pcv * 96 + j + 1 ≤ 96 * (n * n) ∧ pcv * 96 + 36 ≤ 96 * (n * n) := by
  have h := Nat.mul_le_mul_right 96 (show pcv + 1 ≤ n * n by omega)
  rw [Nat.succ_mul] at h
  constructor <;> omega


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
# Hub2 piece library: the entry, the code list and `sr2hb2_pieceLib_done` (`ModSr2Hub2CallDone`)

`sr2hcCode o ic` places, from index `o`: the entry `sr2pcEntryBody` (`o`, dispatch on the mode
word), the mode-0 driver (`o+1`), the tail driver (`o+2`), `2^s` (`o+3`), the reduce-copy (`o+4`),
the mask encoder (`o+5`), the down step (`o+6`), the position-record lift (`o+7`), its counting
sort (`o+8`), the accumulator over `PRE` (`o+9`) and the tail candidate generator (`o+10`); the
child solver is at `ic`. The descriptor words at `ptr = RDESC_BASE + pc·96` are read from the
frozen planner image (`Placed.rdesc` and the aux part of `Sr2PlanMem`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The merged piece library placed at `o`, calling the child solver at `ic`. -/
def sr2hcCode (o ic : ℕ) : List Stmt :=
  [sr2pcEntryBody (o + 1) (o + 2),
    sr2hcM0Body (o + 3) (o + 4) (o + 5) ic (o + 6) (o + 7) (o + 9),
    sr2hcTailBody (o + 3) (o + 10) (o + 7) (o + 9),
    sr2pcPowBody, sr2hprBody, sr2maEncodeBody, sr2maDownBody, sr2hcLiftBody (o + 8),
    akkBuildCsrBody, sr2hcAccBody, sr2pcGenBody]

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

set_option maxHeartbeats 4000000 in
/-- **The merged piece callee entry.** -/
theorem sr2hcEntry_meets {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : E.Ok N0 kT planNeed)
    {N0c : ℕ} {needC : List ℕ → Need} {stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ} {d : ℕ}
    (hok : pc.Ok N0c needC d)
    {P : Program} {iEnt iM0 iT iPow iR iEnc ic iD iL iCsr iAcc iG POOL_IN : ℕ}
    (hpEnt : P[iEnt]? = some (sr2pcEntryBody iM0 iT))
    (hpM0 : P[iM0]? = some (sr2hcM0Body iPow iR iEnc ic iD iL iAcc))
    (hpT : P[iT]? = some (sr2hcTailBody iPow iG iL iAcc))
    (hpP : P[iPow]? = some sr2pcPowBody)
    (hpR : P[iR]? = some sr2hprBody) (hpEnc : P[iEnc]? = some sr2maEncodeBody)
    (hC : SrChildSolves2 (fun _ => True) N0c P ic stepsC needC)
    (hpD : P[iD]? = some sr2maDownBody) (hpL : P[iL]? = some (sr2hcLiftBody iCsr))
    (hpC : P[iCsr]? = some akkBuildCsrBody) (hpA : P[iAcc]? = some sr2hcAccBody)
    (hpG : P[iG]? = some sr2pcGenBody)
    {AUX_END : ℕ} {img : ℕ → ℤ} (hmemAll : ∀ μ, sr2hbFrozen E AUX_END img μ → pc.InMem μ)
    (hAUX : E.PLAN_SCR ≤ AUX_END) (hscr : AUX_END ≤ pc.SCR)
    {μent μ : ℕ → ℤ} {raw acc : Fin (E.R * nPools) → ℤ × ℤ}
    (hpm : Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw acc μ)
    (himg : ∀ a, a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) → img a = μent a)
    (hword : ∀ q, 0 ≤ (acc q).1 ∧ 0 ≤ (acc q).2 ∧ (acc q + pc.val q).1 ≤ E.lim.word ∧
      (acc q + pc.val q).2 ≤ E.lim.word)
    (hnP : 0 < nPools) (hnPB : nPools ≤ 2 ^ E.B)
    {ptr : ℕ} (hdesc : ∀ j < 36, μ (ptr + j) = (pc.descWords POOL_IN).getD j 0)
    (hptr : ptr + 36 ≤ pc.SCR) :
    Meets E.lim P iEnt (d + 2) [(ptr : ℤ)] μ (pc.steps stepsC)
      (fun _ μ' => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) μ') := by
  have hdp := hok.hdp
  have hFR := pc.lFR_le_space hok
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hok.hneed.space
  have hSF : pc.SCR ≤ pc.lFR := by simp only [lFR]; omega
  have hfrz : sr2hbFrozen E AUX_END img μ := fun a ha hcase => by
    rcases hcase with h | h
    · rw [hpm.2.2.2 a (by rw [hE.hout]; omega), himg a h]
    · exact hpm.1 a h ha
  have hIn := hmemAll μ hfrz
  have hargs := sr2pcLoad_vals (lim := E.lim) (pc.descWords_length POOL_IN) hdesc (by omega) hsw
  have hcost := sr2pcLoad_cost
  have h0 := hdesc 0 (by norm_num)
  simp only [add_zero, descWords, List.getD_cons_zero] at h0
  refine Meets.of_body hpEnt ?_
  unfold sr2pcEntryBody
  have hgv : SrGives E.lim ⟨frame [(ptr : ℤ)], μ⟩ (M (v 0)) (if pc.tail then 1 else 0) :=
    sr_gv_load (a := ptr) (sr_gv_var (by simp [frame])) (by omega) h0
  rcases htl : pc.tail
  · have hsteps := pc.M0steps_le stepsC htl hok.hs hok.hJ_pos
    have hM := Meets.of_body (p := iM0) (args := pc.descWords POOL_IN)
      (Q := fun _ μ' => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) μ')
      hpM0 (pc.sr2hcM0_ends hE hok htl hpP hpR hpEnc hC hpD hpL hpC hpA (by omega)
        (by omega : d + 3 ≤ d + 5) hmemAll hAUX hscr hpm himg hword hnP hnPB hIn)
    refine Ends.ite (pc.steps stepsC - 5) ⟨hgv.1, by simp [Expr.Safe]; omega⟩ ?_ ?_
      (by simp only [Cond.cost, Expr.cost]; omega)
    · intro _
      exact Ends.callLast hM (fun _ _ h => h) hargs (by omega) (by rw [hcost]; omega)
    · intro hc; exfalso; apply hc
      change (M (v 0)).val _ = (0 : ℕ)
      rw [hgv.2, htl]; rfl
  · have hsteps := pc.Tsteps_le stepsC htl hok.hs
    have hM := Meets.of_body (p := iT) (args := pc.descWords POOL_IN)
      (Q := fun _ μ' => Sr2PlanMem E nPools (sr2hbAux E AUX_END img) μent raw (acc + pc.val) μ')
      hpT (pc.sr2hcTail_ends (dr := d + 3) hE hok htl hpP hpG hpL hpC hpA (by omega) hmemAll hAUX
        hscr hpm himg hword hnP hnPB hIn)
    refine Ends.ite (pc.steps stepsC - 5) ⟨hgv.1, by simp [Expr.Safe]; omega⟩ ?_ ?_
      (by simp only [Cond.cost, Expr.cost]; omega)
    · intro hc; exfalso
      change (M (v 0)).val _ = (0 : ℕ) at hc
      rw [hgv.2, htl] at hc; norm_num at hc
    · intro _
      exact Ends.callLast hM (fun _ _ h => h) hargs (by omega) (by rw [hcost]; omega)

end Sr2HubPiece2

set_option maxHeartbeats 4000000 in
/-- **R5 merged piece library.** -/
theorem sr2hb2_pieceLib_done : stub_pi% @sr2hb2_pieceLib.stmt := by
  refine ⟨sr2hcCode, 0, ?_⟩
  intro Prog o ic N0c stepsC needC hAt hC N0 kT planNeed E hOk nPools p L μent d pc hPl hagree
    hpre hpOk raw acc μp hmem hword
  have hcode : ∀ k (hk : k < (sr2hcCode o ic).length),
      Prog[o + k]? = some ((sr2hcCode o ic)[k]'hk) := fun k hk => hAt k hk
  have hEnt := hcode 0 (by simp [sr2hcCode])
  have hM0 := hcode 1 (by simp [sr2hcCode])
  have hT := hcode 2 (by simp [sr2hcCode])
  have hPow := hcode 3 (by simp [sr2hcCode])
  have hR := hcode 4 (by simp [sr2hcCode])
  have hEnc := hcode 5 (by simp [sr2hcCode])
  have hD := hcode 6 (by simp [sr2hcCode])
  have hL := hcode 7 (by simp [sr2hcCode])
  have hCsr := hcode 8 (by simp [sr2hcCode])
  have hA := hcode 9 (by simp [sr2hcCode])
  have hG := hcode 10 (by simp [sr2hcCode])
  simp only [sr2hcCode, List.getElem_cons_succ, List.getElem_cons_zero] at hEnt hM0 hT hPow hR hEnc hD hL hCsr hA hG
  obtain ⟨-, hnP0, hnPB, -, -, -, -⟩ := hpre
  have hl4 := hOk.hl4; have hl5 := hOk.hl5; have hl6 := hOk.hl6
  have hAux := hPl.aux_end
  have hSCR := hPl.pieceScratch pc
  have hnp := hPl.nPieces_le
  have hpcl := pc.isLt
  have hdesc : ∀ j < 36, μp (E.ctx.RDESC_BASE + pc.val * srRootDebitFixedDescStride + j) =
      ((L.pieces pc).descWords L.POOL_IN).getD j 0 := by
    intro j hj
    obtain ⟨b1, -⟩ := sr2pcDone_desc_lt hpcl hnp hj
    unfold srRootDebitFixedDescStride
    rw [hmem.1 _ (by omega) (by omega)]
    have := hPl.rdesc pc ⟨j, by unfold srRootDebitFixedDescStride; omega⟩
    unfold srRootDebitFixedDescStride at this
    rw [this]; rfl
  have hptr : E.ctx.RDESC_BASE + pc.val * srRootDebitFixedDescStride + 36 ≤ (L.pieces pc).SCR := by
    obtain ⟨-, b2⟩ := sr2pcDone_desc_lt hpcl hnp (show 0 < 36 by norm_num)
    unfold srRootDebitFixedDescStride; omega
  exact (L.pieces pc).sr2hcEntry_meets hOk hpOk hEnt hM0 hT hPow hR hEnc hC hD hL hCsr hA hG
    (hPl.pieceMem pc) hAux hSCR hmem hagree hword hnP0 hnPB hdesc hptr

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
# Hub planner core, stage B: exact class numerators at the root (`ModSr2Hub2PlanQCoreBInt`)

Prefix `sr2h2qcB`. The QBInt argument (`sr2lakqb_valC_eq`) at the root layout with the constant
power `c = sr2h2qcBc p` (`u ≡ c`), `d = c.den`, `a_β = c.num`:

* `sr2h2qcBValCr`: the DP value `sr2lakqdV …` (the form the generic class RAM computes);
* `sr2h2qcB_valCr_eq`: `(ValCr : ℚ) = meanQ(cls_p, pre) · CDen`;
* `sr2h2qcB_valC_eq_r`: `ValC = ValCr`;
* **`sr2h2qcB_clsInt_done : type_of% @sr2h2qcB_clsInt`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The constant class power. -/
noncomputable def sr2h2qcBc (p : ℕ) : ℚ :=
  if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2

theorem sr2h2qcB_u_eq (p g : ℕ) : sr2h2qcBu p g = sr2h2qcBc p := rfl

section Val

variable (M n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- **The root class value** in DP form (`a_β = c.num`, `d = c.den`). -/
noncomputable def sr2h2qcBValCr (p : ℕ) (pre : List ℕ) : ℕ :=
  sr2lakqdV (sr2hrdLay M n) (fun _ => (sr2h2qcBc p).num) (sr2h2qcBc p).den
    (sr2lakqEmax (sr2hrdLay M n) (sr2h2qcBu p)) p (max 1 (sr2lattMuTot inst))
    (sr2lattMu (sr2hrdLay M n) inst π)
    (fun c β σ => sr2lakqbLaw (sr2hrdLay M n) (sr2lagTbOf (sr2hrdLay M n) c) pre β σ)

theorem sr2h2qcB_Sh_le (p : ℕ) :
    ∑ β ∈ range (sr2hrdLay M n).nB,
        sr2lakqdSh (sr2hrdLay M n) (fun _ => (sr2h2qcBc p).num) β ≤
      (sr2h2qcBc p).den * sr2lakqEmax (sr2hrdLay M n) (sr2h2qcBu p) := by
  unfold sr2lakqEmax
  rw [mul_sum]
  refine sum_le_sum fun β _ => ?_
  have hd : (0 : ℚ) < (sr2h2qcBc p).den := by exact_mod_cast (sr2h2qcBc p).den_pos
  have key : (((sr2h2qcBc p).num.natAbs : ℕ) : ℚ) ≤
      ((sr2h2qcBc p).den : ℚ) * (⌈|sr2h2qcBu p ((sr2hrdLay M n).blkTy β)|⌉₊ : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, sr2h2qcB_u_eq, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos hd, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd.le
  have key' : (sr2h2qcBc p).num.natAbs ≤
      (sr2h2qcBc p).den * ⌈|sr2h2qcBu p ((sr2hrdLay M n).blkTy β)|⌉₊ := by exact_mod_cast key
  calc sr2lakqdSh (sr2hrdLay M n) (fun _ => (sr2h2qcBc p).num) β
      = (sr2h2qcBc p).num.natAbs * sr2lakqdSp (sr2hrdLay M n) β := rfl
    _ ≤ ((sr2h2qcBc p).den * ⌈|sr2h2qcBu p ((sr2hrdLay M n).blkTy β)|⌉₊) *
          sr2lakqdSp (sr2hrdLay M n) β := Nat.mul_le_mul_right _ key'
    _ = _ := by unfold sr2lakqdSp; ring

variable (p : ℕ) (pre : List ℕ)

/-- **The root class value is exact.** -/
theorem sr2h2qcB_valCr_eq (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    ((sr2h2qcBValCr M n inst π p pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2h2qcBCls M n inst π p) pre * (sr2h2qcBCDen M n inst p : ℚ) := by
  set lay := sr2hrdLay M n with hlay
  have hJ : lay.JT ≤ lay.dX + lay.SP := Sr2hrmData.lay_JT sr2hrdD M n
  have hd : 0 < (sr2h2qcBc p).den := (sr2h2qcBc p).den_pos
  have hE := sr2h2qcB_Sh_le M n p
  have ha : ∀ β < lay.nB, (((fun _ : ℕ => (sr2h2qcBc p).num) β : ℤ) : ℚ) =
      if lay.blkTy β < lay.nTy then sr2h2qcBu p (lay.blkTy β) * ((sr2h2qcBc p).den : ℕ) else 0 :=
    fun β _ => by
      rw [if_pos (show lay.blkTy β < lay.nTy from Nat.one_pos), sr2h2qcB_u_eq, Rat.mul_den_eq_num]
  set Mx := max 1 (sr2lattMuTot inst) with hM
  have hMpos : (0 : ℚ) < Mx := by exact_mod_cast (show 0 < Mx by omega)
  unfold sr2h2qcBValCr sr2lakqdV sr2h2qcBCDen sr2lakqCDen sr2h2qcBCls sr2lattCls
  rw [← hlay, ← hM]
  push_cast
  rw [show (fun φ : Sr2lakDig lay => ∑ c ∈ range (sr2lagNTb lay),
      if sr2lattIn lay p c then sr2lattW lay inst π (sr2lagTbOf lay c) *
        sr2lattF (sr2h2qcBu p) φ (sr2lagTbOf lay c) else 0) =
      fun φ => ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
        sr2lattW lay inst π (sr2lagTbOf lay c) else 0) * sr2lattF (sr2h2qcBu p) φ (sr2lagTbOf lay c)
      from funext fun φ => sum_congr rfl fun c _ => by split_ifs <;> simp]
  rw [sr2lakqg_mean_sum, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  have hlab := sr2lakqb_tbOf_lab (mem_range.1 hc)
  rw [sr2lakqg_mean_smul]
  split_ifs with hin
  · have hcode := sr2lakqb_code lay pre (sr2lagTbOf lay c) (fun _ => (sr2h2qcBc p).num) hJ
      hlab.1 hlab.2 hlen hlt (sr2h2qcBu p) (sr2h2qcBc p).den (sr2lakqEmax lay (sr2h2qcBu p)) hd ha
      hE
    rw [show (fun β σ => sr2lakqbLaw lay (sr2lagTbOf lay c) pre β σ) =
      sr2lakqbLaw lay (sr2lagTbOf lay c) pre from rfl] at hcode
    rw [hcode]
    have hmean : sr2lakrMeanQ (fun φ : Sr2lakDig lay => 2 ^ sr2lakqEmax lay (sr2h2qcBu p) *
        sr2lattF (sr2h2qcBu p) φ (sr2lagTbOf lay c)) pre =
        2 ^ sr2lakqEmax lay (sr2h2qcBu p) *
          sr2lakrMeanQ (fun φ : Sr2lakDig lay => sr2lattF (sr2h2qcBu p) φ (sr2lagTbOf lay c)) pre :=
      sr2lakqg_mean_smul _ _ _
    rw [hmean]
    unfold sr2lattW
    rw [← hM]
    field_simp
    push_cast
    ring
  · ring

/-- `ValC = ValCr` (valid prefixes). -/
theorem sr2h2qcB_valC_eq_r (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    sr2h2qcBValC M n inst π p pre = sr2h2qcBValCr M n inst π p pre := by
  unfold sr2h2qcBValC sr2lakqA
  rw [← sr2h2qcB_valCr_eq M n inst π p pre hlen hlt, Nat.floor_natCast]

end Val

/-- **`sr2h2qcB_clsInt`**: the class numerators are exact. -/
theorem sr2h2qcB_clsInt_done : stub_pi% @sr2h2qcB_clsInt.stmt := by
  intro M n numR numI numJ w nP inst π p _hp pre hlen hlt
  rw [sr2h2qcB_valC_eq_r M n inst π p pre hlen hlt]
  exact sr2h2qcB_valCr_eq M n inst π p pre hlen hlt

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B: the potential (`ModSr2Hub2PlanQCoreBMath`)

Prefix `sr2h2qcB`. The rational potential `sr2h2qcBPq pre = Σ_{i<4} num_i/den_i` of the RAM value
`sr2h2qcBPeV = min ⌊Pq⌋ 5` is the conditional mean of one digit function `sr2h2qcBG`
(`sr2h2qcB_pq_eq`, from the exactness of the four numerators). Hence:

* `sr2h2qcB_step`: the greedy step `∃ d < rad, PeV (pre ++ [d]) ≤ PeV pre`;
* `sr2h2qcB_init`: `PeV [] ≤ 4` (each of the four means is within its allowance);
* `sr2h2qcB_final`: `PeV (digits φ) ≤ 4 → rg.pe ≤ rg.peB` (`potT ≤ G` pointwise: Burnside for
  test 3, tests 4/5 vanish).

The class exactness is `sr2h2qcB_clsInt_done` (ModSr2Hub2PlanQCoreBInt).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Linearity of the conditional mean -/

section Lin

variable {nd rad : ℕ}

theorem sr2h2qcB_mq_add (f g : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    sr2lakrMeanQ (fun φ => f φ + g φ) pre = sr2lakrMeanQ f pre + sr2lakrMeanQ g pre := by
  unfold sr2lakrMeanQ; rw [Finset.sum_add_distrib, add_div]

theorem sr2h2qcB_mq_mul (c : ℚ) (f : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    sr2lakrMeanQ (fun φ => c * f φ) pre = c * sr2lakrMeanQ f pre := by
  unfold sr2lakrMeanQ; rw [← Finset.mul_sum, mul_div_assoc]

theorem sr2h2qcB_mq_div (c : ℚ) (f : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    sr2lakrMeanQ (fun φ => f φ / c) pre = sr2lakrMeanQ f pre / c := by
  unfold sr2lakrMeanQ; rw [← Finset.sum_div, div_div, div_div, mul_comm]

theorem sr2h2qcB_mq_const (hrad : 0 < rad) (c : ℚ) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) : sr2lakrMeanQ (fun _ : Fin nd → Fin rad => c) pre = c := by
  unfold sr2lakrMeanQ
  have hne := sr2lce_ext_nonempty hrad pre hlen hlt
  have hc : ((sr2lceExt nd rad pre).card : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

/-- A nonnegative function of mean zero has conditional mean zero at every prefix. -/
theorem sr2h2qcB_mq_zero (f : (Fin nd → Fin rad) → ℚ) (h0 : ∀ φ, f φ = 0) (pre : List ℕ) :
    sr2lakrMeanQ f pre = 0 := by
  unfold sr2lakrMeanQ; simp [h0]

end Lin

/-! ## 2. The digit function and the potential -/

section Pot

variable (M n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- `NI · 2^{17 mF}` (as a rational). -/
noncomputable abbrev sr2h2qcBNP : ℚ :=
  (sr2lagNInvS (sr2hrdLay M n) nP : ℚ) * 2 ^ (17 * (sr2hrdLay M n).mF)

/-- **The digit function** whose conditional mean is the potential. -/
noncomputable def sr2h2qcBG (φ : Sr2lakDig (sr2hrdLay M n)) : ℚ :=
  sr2h2qcBCls M n inst π 0 φ / sr2hrdTh (sr2h2qcBCls M n inst π 0) +
  sr2h2qcBCls M n inst π 1 φ / sr2hrdTh (sr2h2qcBCls M n inst π 1) +
  9 * sr2ltpiT φ +
  ((17 : ℚ) ^ (sr2hrdLay M n).dX + sr2h2qcBNP M n (nP := nP) * (1 + sr2lateX φ)) /
    ((17 : ℚ) ^ (sr2hrdLay M n).dX + 2 * sr2h2qcBNP M n (nP := nP))

/-- **The rational potential** `Σ_{i<4} num_i / den_i`. -/
noncomputable def sr2h2qcBPq (pre : List ℕ) : ℚ :=
  ∑ i ∈ range 4, ((sr2h2qcBF M n inst π pre i).1 : ℚ) / (sr2h2qcBF M n inst π pre i).2

theorem sr2h2qcB_F_pos (pre : List ℕ) (i : ℕ) : 0 < (sr2h2qcBF M n inst π pre i).2 := by
  rcases i with _ | _ | _ | i
  · exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · show 0 < sr2lakqIDen _; unfold sr2lakqIDen; positivity
  · show 0 < (_ + _) * sr2lakqXDen _; unfold sr2lakqXDen; positivity

/-- `PeV = min ⌊Pq⌋ 5`. -/
theorem sr2h2qcB_peV_eq (pre : List ℕ) :
    sr2h2qcBPeV M n inst π pre = min ⌊sr2h2qcBPq M n inst π pre⌋₊ 5 := by
  unfold sr2h2qcBPeV sr2h2qcBPq
  rw [sr2lnkre_val_eq 1 5 _ (sr2h2qcB_F_pos M n inst π pre) 4, Nat.cast_one, one_mul]

theorem sr2h2qcB_cls_nonneg (p : ℕ) (φ : Sr2lakDig (sr2hrdLay M n)) :
    0 ≤ sr2h2qcBCls M n inst π p φ :=
  sr2lattCls_nonneg _ (sr2lattW_nonneg _ _ _) p φ

theorem sr2h2qcB_cden_pos (p : ℕ) : 0 < sr2h2qcBCDen M n inst p := by
  unfold sr2h2qcBCDen sr2lakqCDen
  refine Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity))
    (Finset.prod_pos fun β _ => ?_)
  unfold sr2lakqBDen
  have := sr2hrm_rad_pos (sr2hrdLay M n)
  positivity

variable {M n inst π}

/-- **Class fraction**: `A_p(pre) / max 1 A_p([]) = meanQ(cls_p, pre) / Th_p`. -/
theorem sr2h2qcB_cls_frac {p : ℕ} (hp : p < 2) {pre : List ℕ}
    (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n)) (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    ((sr2h2qcBValC M n inst π p pre : ℕ) : ℚ) / ((max 1 (sr2h2qcBValC M n inst π p []) : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2h2qcBCls M n inst π p) pre / sr2hrdTh (sr2h2qcBCls M n inst π p) := by
  have hI := sr2h2qcB_clsInt_done M n inst π p hp pre hlen hlt
  have hI0 := sr2h2qcB_clsInt_done M n inst π p hp [] (by simp) (by simp)
  have hD : (0 : ℚ) < sr2h2qcBCDen M n inst p := by exact_mod_cast sr2h2qcB_cden_pos M n inst p
  have hm : sr2lakrMeanQ (sr2h2qcBCls M n inst π p) [] = sr2hrdMean (sr2h2qcBCls M n inst π p) := by
    rw [sr2hrm_meanQ_nil]; rfl
  unfold sr2hrdTh
  by_cases h0 : sr2hrdMean (sr2h2qcBCls M n inst π p) = 0
  · rw [if_pos h0]
    have hz := sr2hrd_mean_zero (sr2h2qcB_cls_nonneg M n inst π p) h0
    have hq : sr2lakrMeanQ (sr2h2qcBCls M n inst π p) pre = 0 := sr2h2qcB_mq_zero _ hz pre
    rw [hq, zero_mul] at hI
    rw [hI, hq]; simp
  · rw [if_neg h0]
    rw [hm] at hI0
    have hpos : (0 : ℚ) < sr2hrdMean (sr2h2qcBCls M n inst π p) :=
      lt_of_le_of_ne (sr2hrd_mean_nonneg (sr2h2qcB_cls_nonneg M n inst π p)) (Ne.symm h0)
    have h1 : 1 ≤ sr2h2qcBValC M n inst π p [] := by
      have : (0 : ℚ) < (sr2h2qcBValC M n inst π p [] : ℚ) := by rw [hI0]; positivity
      exact_mod_cast this
    rw [max_eq_right h1, hI, hI0]
    field_simp

/-- **PI fraction**: `9·AI / 17^RHO = 9 · meanQ(PI, pre)`. -/
theorem sr2h2qcB_pi_frac {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    ((9 * sr2lakqiF (sr2hrdLay M n) pre : ℕ) : ℚ) / (sr2lakqIDen (sr2hrdLay M n) : ℚ) =
      9 * sr2lakrMeanQ (sr2ltpiT (lay := sr2hrdLay M n)) pre := by
  have h := sr2lakqi_eq pre hlen hlt
  have hD : (0 : ℚ) < sr2lakqIDen (sr2hrdLay M n) := by unfold sr2lakqIDen; positivity
  push_cast
  rw [← h]; field_simp

/-- **Test-3 fraction**: the estimator `(1 + K(1 + meanQ(X)))/θ₃` in integer form. -/
theorem sr2h2qcB_x_frac {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    ((17 ^ (sr2hrdLay M n).dX * sr2lakqXDen (sr2hrdLay M n) +
        sr2lagNInvS (sr2hrdLay M n) nP * 2 ^ (17 * (sr2hrdLay M n).mF) *
          (sr2lakqXDen (sr2hrdLay M n) + sr2lakqxF (sr2hrdLay M n) pre) : ℕ) : ℚ) /
      (((17 ^ (sr2hrdLay M n).dX + 2 * sr2lagNInvS (sr2hrdLay M n) nP *
          2 ^ (17 * (sr2hrdLay M n).mF)) * sr2lakqXDen (sr2hrdLay M n) : ℕ) : ℚ) =
      ((17 : ℚ) ^ (sr2hrdLay M n).dX + sr2h2qcBNP M n (nP := nP) *
          (1 + sr2lakrMeanQ (sr2lateX (lay := sr2hrdLay M n)) pre)) /
        ((17 : ℚ) ^ (sr2hrdLay M n).dX + 2 * sr2h2qcBNP M n (nP := nP)) := by
  have h := sr2lakqx_eq pre hlen hlt
  have hD : (0 : ℚ) < sr2lakqXDen (sr2hrdLay M n) := by unfold sr2lakqXDen; positivity
  have h17 : (0 : ℚ) < (17 : ℚ) ^ (sr2hrdLay M n).dX + 2 * sr2h2qcBNP M n (nP := nP) := by
    unfold sr2h2qcBNP; positivity
  push_cast
  rw [← h]
  unfold sr2h2qcBNP
  rw [div_eq_div_iff (by positivity) h17.ne']
  ring

/-- **The conditional mean of `G`**, by linearity (valid prefixes). -/
theorem sr2h2qcB_mqG {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    sr2lakrMeanQ (sr2h2qcBG M n inst π) pre =
      sr2lakrMeanQ (sr2h2qcBCls M n inst π 0) pre / sr2hrdTh (sr2h2qcBCls M n inst π 0) +
      sr2lakrMeanQ (sr2h2qcBCls M n inst π 1) pre / sr2hrdTh (sr2h2qcBCls M n inst π 1) +
      9 * sr2lakrMeanQ (sr2ltpiT (lay := sr2hrdLay M n)) pre +
      ((17 : ℚ) ^ (sr2hrdLay M n).dX + sr2h2qcBNP M n (nP := nP) *
          (1 + sr2lakrMeanQ (sr2lateX (lay := sr2hrdLay M n)) pre)) /
        ((17 : ℚ) ^ (sr2hrdLay M n).dX + 2 * sr2h2qcBNP M n (nP := nP)) := by
  have hrad := sr2hrm_rad_pos (sr2hrdLay M n)
  unfold sr2h2qcBG
  rw [sr2h2qcB_mq_add, sr2h2qcB_mq_add, sr2h2qcB_mq_add, sr2h2qcB_mq_div, sr2h2qcB_mq_div,
    sr2h2qcB_mq_mul, sr2h2qcB_mq_div, sr2h2qcB_mq_add, sr2h2qcB_mq_const hrad _ pre hlen hlt,
    sr2h2qcB_mq_mul, sr2h2qcB_mq_add, sr2h2qcB_mq_const hrad _ pre hlen hlt]

/-- **The potential is the conditional mean of `G`** (valid prefixes). -/
theorem sr2h2qcB_pq_eq {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    sr2h2qcBPq M n inst π pre = sr2lakrMeanQ (sr2h2qcBG M n inst π) pre := by
  rw [sr2h2qcB_mqG hlen hlt]
  unfold sr2h2qcBPq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [← sr2h2qcB_cls_frac (by norm_num) hlen hlt, ← sr2h2qcB_cls_frac (by norm_num) hlen hlt,
    ← sr2h2qcB_pi_frac hlen hlt, ← sr2h2qcB_x_frac hlen hlt]
  rfl

theorem sr2h2qcB_digits_lt {nd rad : ℕ} (φ : Fin nd → Fin rad) : ∀ x ∈ sr2lcDigits φ, x < rad := by
  intro x hx
  simp only [sr2lcDigits, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (φ i).isLt

/-! ## 3. The greedy step -/

/-- **Greedy step**: from a valid proper prefix some next digit does not increase `PeV`. -/
theorem sr2h2qcB_step {pre : List ℕ} (hlen : pre.length < sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) :
    ∃ d < sr2lagRad (sr2hrdLay M n),
      sr2h2qcBPeV M n inst π (pre ++ [d]) ≤ sr2h2qcBPeV M n inst π pre := by
  have hrad := sr2hrm_rad_pos (sr2hrdLay M n)
  have hs := sr2hrm_meanQ_split hrad (sr2h2qcBG M n inst π) pre hlen hlt
  have hsum : ∑ d ∈ range (sr2lagRad (sr2hrdLay M n)),
      sr2lakrMeanQ (sr2h2qcBG M n inst π) (pre ++ [d]) ≤
      ∑ _d ∈ range (sr2lagRad (sr2hrdLay M n)), sr2lakrMeanQ (sr2h2qcBG M n inst π) pre := by
    rw [hs, sum_const, card_range, nsmul_eq_mul]
  obtain ⟨d, hd, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hrad.ne') hsum
  have hd' := mem_range.1 hd
  refine ⟨d, hd', ?_⟩
  have hv : ∀ x ∈ pre ++ [d], x < sr2lagRad (sr2hrdLay M n) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hlt x hx
    · rw [List.mem_singleton.1 hx]; exact hd'
  have hl2 : (pre ++ [d]).length ≤ sr2lagND (sr2hrdLay M n) := by simp; omega
  rw [sr2h2qcB_peV_eq, sr2h2qcB_peV_eq, sr2h2qcB_pq_eq hl2 hv, sr2h2qcB_pq_eq hlen.le hlt]
  exact min_le_min (Nat.floor_le_floor hle) le_rfl

/-! ## 4. The initial bound -/

theorem sr2h2qcB_mean_eq {f : Sr2lakDig (sr2hrdLay M n) → ℚ} :
    sr2lakrMeanQ f [] = sr2hrdMean f := by
  rw [sr2hrm_meanQ_nil]; rfl

/-- `mean X ≤ 1` at the root layout. -/
theorem sr2h2qcB_meanX_le (hM : 10 ^ 98 ≤ M) :
    sr2lakrMeanQ (sr2lateX (lay := sr2hrdLay M n)) [] ≤ 1 := by
  have hbw : 600 ≤ sr2hrtBw M := by have := sr2hrt_bw_add M; omega
  have hpp := sr2hrno_phi_pow (sr2hrnq_h16 M n hbw)
  have hX := sr2late_X_mean (lay := sr2hrdLay M n)
  rw [sr2hrd_mean_cast] at hX
  rw [sr2h2qcB_mean_eq]
  have h1 : ((17 ^ (sr2hrdLay M n).dX - 1 : ℕ) : ℝ) ≤ (17 : ℝ) ^ (sr2hrdLay M n).dX := by
    have : 17 ^ (sr2hrdLay M n).dX - 1 ≤ 17 ^ (sr2hrdLay M n).dX := Nat.sub_le _ _
    exact_mod_cast this
  have h2 : ((sr2hrdMean (sr2lateX (lay := sr2hrdLay M n)) : ℚ) : ℝ) ≤ 1 := by
    rw [hX]
    exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg sr2lkmPhi_pos.le _)) hpp
  exact_mod_cast h2

theorem sr2h2qcB_cls_le (p : ℕ) :
    sr2lakrMeanQ (sr2h2qcBCls M n inst π p) [] / sr2hrdTh (sr2h2qcBCls M n inst π p) ≤ 1 := by
  rw [sr2h2qcB_mean_eq, div_le_one (sr2hrd_th_pos (sr2h2qcB_cls_nonneg M n inst π p))]
  exact sr2hrd_mean_le_th _

/-- **Initial bound** `PeV [] ≤ 4`. -/
theorem sr2h2qcB_init (hM : 10 ^ 98 ≤ M) : sr2h2qcBPeV M n inst π [] ≤ 4 := by
  rw [sr2h2qcB_peV_eq, sr2h2qcB_pq_eq (by simp) (by simp), sr2h2qcB_mqG (by simp) (by simp)]
  have h0 := sr2h2qcB_cls_le (M := M) (n := n) (inst := inst) (π := π) 0
  have h1 := sr2h2qcB_cls_le (M := M) (n := n) (inst := inst) (π := π) 1
  have hpi : 9 * sr2lakrMeanQ (sr2ltpiT (lay := sr2hrdLay M n)) [] ≤ 1 := by
    rw [sr2h2qcB_mean_eq]; have := sr2hrh_pi_mean hM n; linarith
  have hX := sr2h2qcB_meanX_le (n := n) hM
  have hNP : 0 ≤ sr2h2qcBNP M n (nP := nP) := by unfold sr2h2qcBNP; positivity
  have h17 : (0 : ℚ) < (17 : ℚ) ^ (sr2hrdLay M n).dX := by positivity
  have h3 : ((17 : ℚ) ^ (sr2hrdLay M n).dX + sr2h2qcBNP M n (nP := nP) *
      (1 + sr2lakrMeanQ (sr2lateX (lay := sr2hrdLay M n)) [])) /
      ((17 : ℚ) ^ (sr2hrdLay M n).dX + 2 * sr2h2qcBNP M n (nP := nP)) ≤ 1 := by
    rw [div_le_one (by linarith)]; nlinarith
  refine min_le_of_left_le (Nat.floor_le_of_le ?_)
  push_cast; linarith

end Pot

/-! ## 5. The conclusion at the selected digits -/

section Final

variable {M : ℕ} {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {srk : Fin E.x.n → ℕ}

/-- The root potential `potT` as its six terms. -/
theorem sr2h2qcB_potT_eq (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    sr2hrdD.potT M E nSub sub srk φ =
      sr2hrdCls M E sub 0 φ / sr2hrdTh (sr2hrdCls M E sub 0) +
      sr2hrdCls M E sub 1 φ / sr2hrdTh (sr2hrdCls M E sub 1) +
      sr2ltpiT φ / (1 / 9) + sr2hrdOut M E sub srk φ / sr2hrdTh3 M E nSub +
      sr2hrdTail M E sub srk φ / (1 / 9) + sr2hrdChild M E sub srk φ / (1 / 9) := by
  unfold Sr2hrmData.potT
  change (∑ i : Fin 6, ((sr2hrdT M E sub srk).get i).1 φ / ((sr2hrdT M E sub srk).get i).2) = _
  rw [Fin.sum_univ_six]
  rfl

/-- Burnside, rational form. -/
theorem sr2h2qcB_reps_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) :
    ((sr2lagRepsX φ).card : ℚ) * 17 ^ lay.dX ≤ 2 ^ (17 * lay.mF) * (1 + sr2lateX φ) := by
  have h := sr2hrno_reps_le φ
  have h' : ((((sr2lagRepsX φ).card : ℚ) * 17 ^ lay.dX : ℚ) : ℝ) ≤
      (((2 : ℚ) ^ (17 * lay.mF) * (1 + sr2lateX φ) : ℚ) : ℝ) := by push_cast; exact h
  exact_mod_cast h'

theorem sr2h2qcB_out_pt (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    sr2hrdOut M E sub srk φ ≤
      1 + (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) * ((sr2lagRepsX φ).card : ℚ) := by
  unfold sr2hrdOut
  split_ifs with hn
  · have e : ((sr2hrdDat M E sub srk hn φ).frame sub).nOut =
        max 1 (sr2lagNInvS (sr2hrdLay M E.x.n) nSub * (sr2lagRepsX φ).card) := rfl
    rw [e]
    have : max 1 (sr2lagNInvS (sr2hrdLay M E.x.n) nSub * (sr2lagRepsX φ).card) ≤
        1 + sr2lagNInvS (sr2hrdLay M E.x.n) nSub * (sr2lagRepsX φ).card := by omega
    exact_mod_cast this
  · positivity

/-- Test 3 against its estimator: `nOut / θ₃ ≤ (17^{dX} + NP(1 + X)) / (17^{dX} + 2 NP)`. -/
theorem sr2h2qcB_out_le (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    sr2hrdOut M E sub srk φ / sr2hrdTh3 M E nSub ≤
      ((17 : ℚ) ^ (sr2hrdLay M E.x.n).dX + sr2h2qcBNP M E.x.n (nP := nSub) * (1 + sr2lateX φ)) /
        ((17 : ℚ) ^ (sr2hrdLay M E.x.n).dX + 2 * sr2h2qcBNP M E.x.n (nP := nSub)) := by
  have hR := sr2h2qcB_reps_le φ
  have hOut := sr2h2qcB_out_pt sub srk φ
  have hQ : (0 : ℚ) < 17 ^ (sr2hrdLay M E.x.n).dX := by positivity
  have hP : (0 : ℚ) < 2 ^ (17 * (sr2hrdLay M E.x.n).mF) := by positivity
  have hNI : (0 : ℚ) ≤ (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) := by positivity
  generalize hX : sr2lateX φ = X at hR ⊢
  generalize hO : sr2hrdOut M E sub srk φ = O at hOut ⊢
  have hth : sr2hrdTh3 M E nSub = 1 + 2 * (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) *
      2 ^ (17 * (sr2hrdLay M E.x.n).mF) / 17 ^ (sr2hrdLay M E.x.n).dX := rfl
  have hnp : sr2h2qcBNP M E.x.n (nP := nSub) = (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) *
      2 ^ (17 * (sr2hrdLay M E.x.n).mF) := rfl
  rw [hth, hnp]
  generalize (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) = NI at hOut hNI ⊢
  generalize ((sr2lagRepsX φ).card : ℚ) = R at hR hOut
  generalize (2 : ℚ) ^ (17 * (sr2hrdLay M E.x.n).mF) = P at hR hP ⊢
  generalize (17 : ℚ) ^ (sr2hrdLay M E.x.n).dX = Q at hR hQ ⊢
  have hden : 0 < Q + 2 * (NI * P) := by positivity
  rw [show 1 + 2 * NI * P / Q = (Q + 2 * (NI * P)) / Q by field_simp, div_div_eq_mul_div,
    div_le_div_iff_of_pos_right hden]
  nlinarith [mul_le_mul_of_nonneg_right hOut hQ.le, mul_le_mul_of_nonneg_left hR hNI]

/-- **The conclusion**: `PeV (digits φ) ≤ 4` gives `rg.pe ≤ rg.peB`. -/
theorem sr2h2qcB_final (hM : 10 ^ 98 ≤ M) (hn : 0 < E.x.n) (hP : Sr2hrmPool E sub)
    (hL : 10 ^ 10 * M ≤ Nat.log2 E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n))
    (h : sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) sub (sr2lcDigits φ) ≤ 4) :
    (sr2hrdD.rg M E nSub sub srk hn).pe (sr2lcDigits φ) ≤
      (sr2hrdD.rg M E nSub sub srk hn).peB := by
  have hdl := sr2lce_digits_length φ
  have hq : ⌊sr2h2qcBPq M E.x.n (rootInstOfListInst E.x E.w) sub (sr2lcDigits φ)⌋₊ ≤ 4 := by
    rw [sr2h2qcB_peV_eq] at h
    by_contra hc
    have : min ⌊sr2h2qcBPq M E.x.n (rootInstOfListInst E.x E.w) sub (sr2lcDigits φ)⌋₊ 5 = 5 :=
      min_eq_right (by omega)
    omega
  rw [sr2h2qcB_pq_eq (le_of_eq hdl) (sr2h2qcB_digits_lt φ), sr2hrm_meanQ_full] at hq
  have hG : sr2hrdD.potT M E nSub sub srk φ ≤
      sr2h2qcBG M E.x.n (rootInstOfListInst E.x E.w) sub φ := by
    rw [sr2h2qcB_potT_eq, sr2hrl_tail_zero hM E sub srk hL φ, sr2hrj_child_zero M E sub srk hP φ]
    have h3 := sr2h2qcB_out_le sub srk φ
    unfold sr2h2qcBG
    have e0 : sr2hrdCls M E sub 0 = sr2h2qcBCls M E.x.n (rootInstOfListInst E.x E.w) sub 0 := rfl
    have e1 : sr2hrdCls M E sub 1 = sr2h2qcBCls M E.x.n (rootInstOfListInst E.x E.w) sub 1 := rfl
    rw [e0, e1]
    have : sr2ltpiT φ / (1 / 9) = 9 * sr2ltpiT φ := by ring
    rw [this]
    simp only [zero_div, add_zero]
    linarith
  show sr2hrdD.pe M E nSub sub srk (sr2lcDigits φ) ≤ sr2hrdD.Dn * sr2hrdD.nT M E nSub sub srk
  have hpe := sr2hrm_pe_full sr2hrdD M E nSub sub srk φ
  have hD : (sr2hrdD.Dn : ℚ) = 1 := by norm_num [sr2hrdD]
  have h6 : sr2hrdD.Dn * sr2hrdD.nT M E nSub sub srk = 6 := rfl
  rw [hD, one_mul] at hpe
  rw [h6]
  exact le_trans hpe.le (le_trans (Nat.floor_le_floor hG) (by omega))

end Final


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B: the math package (`ModSr2Hub2PlanQCoreBMathP`)

Prefix `sr2h2qcB`. **`sr2h2qcB_mathP : ∀ M ≥ 10^12, Sr2h2qcBMathP M`** with `N1 = 2^{10^10 M}`:
the greedy step (`sr2h2qcB_step`), the initial bound (`sr2h2qcB_init`), the conclusion
(`sr2h2qcB_final`, tests 4/5 vanish for `log₂ n ≥ 10^10 M`), the sizes (`sr2h2qcB_size`) and the
radix (`sr2h2qcB_rad`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **The math package of stage B.** -/
theorem sr2h2qcB_mathP : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBMathP M := by
  intro M hM
  refine ⟨2 ^ (10 ^ 10 * M), fun N0 planNeed E hN1 hOk nSub sub srk hn hP => ?_⟩
  have hnE : 2 ^ (10 ^ 10 * M) ≤ E.x.n := hN1.trans hOk.hN0
  have hL : 10 ^ 10 * M ≤ Nat.log2 E.x.n := (Nat.le_log2 (by omega)).2 hnE
  refine ⟨fun pre hlen hlt => sr2h2qcB_step hlen hlt, sr2h2qcB_init hM,
    fun φ h => sr2h2qcB_final hM hn hP hL φ h, sr2h2qcB_size M E.x.n (by omega) (by omega),
    sr2h2qcB_rad M E.x.n (by omega)⟩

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
# Projected visible kind RAM: the time of the param machine (`ModSr2LayVisKindProjRamTparM`)

Prefix `sr2lvkptm`. The machine `c.rest` (ModSr2LayVisKindProjRamPbRun) run from the block
`sr2lvkprvG A` takes at most `sr2lvkptmB c V` steps when every linear-form cell is at most `V`
(`Sr2lvkproBd c A V`): `sr2lvkptm_rest`. The bound is linear in `V`.
* P1 and the zero phase have constant time; P2 divides `ΣNs` by `K`;
* P3 (group `j`) divides `Ns_j` by `t` (both never written by P1 – P3);
* P4 has `pow2` of cells `3, 16, 17` and `log2`/`div` of cell `14` (never written before P4).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Generic facts -/

theorem sr2lvkptm_flat (f : ℕ → List Sr2lkriIns) (g0 : ℕ → ℤ) (b : ℕ) :
    ∀ n, (∀ j < n, sr2lkriTL 0 (f j) (sr2lkriRun 0 ((List.range j).flatMap f) g0) ≤ b) →
      sr2lkriTL 0 ((List.range n).flatMap f) g0 ≤ n * b
  | 0, _ => by simp [sr2lkriTL]
  | n + 1, h => by
    rw [sr2lvkprv_flat_succ, sr2lkriTL_append]
    have h1 := sr2lvkptm_flat f g0 b n (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [Nat.succ_mul]; omega

/-- A cell that no instruction writes keeps its value. -/
theorem sr2lvkptm_keep {x : ℕ} : ∀ (l : List Sr2lkriIns), (∀ i ∈ l, i.o ≠ x) →
    ∀ g : ℕ → ℤ, sr2lkriRun 0 l g x = g x
  | [], _, g => rfl
  | i :: t, h, g => by
    simp only [sr2lkriRun]
    rw [sr2lvkptm_keep t (fun i' hi' => h i' (by simp [hi'])) _]
    exact sr2lvkprv_step_ne (Ne.symm (h i (by simp))) g

theorem sr2lvkptm_flat_o {f : ℕ → List Sr2lkriIns} {P : ℕ → Prop} (hf : ∀ j, ∀ i ∈ f j, P i.o)
    (n : ℕ) : ∀ i ∈ (List.range n).flatMap f, P i.o := by
  intro i hi
  simp only [List.mem_flatMap] at hi
  obtain ⟨j, -, hj⟩ := hi
  exact hf j i hj

theorem sr2lvkptm_div_le (a b : ℕ) : srDivNatSteps a b ≤ 30 * a + 35 := by
  unfold srDivNatSteps
  have := Nat.div_le_self a b
  omega

/-! ## 2. The written cells -/

/-- Cells written by P1 and P2. -/
def Sr2lvkptmW12 (y : ℕ) : Prop :=
  y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 22 ∨ y = 26 ∨ y = 12 ∨
    (32 ≤ y ∧ ((y - 32) % 16 = 4 ∨ (y - 32) % 16 = 5))

/-- Cells written by P3. -/
def Sr2lvkptmW3 (y : ℕ) : Prop :=
  y = 18 ∨ y = 19 ∨ y = 20 ∨ y = 21 ∨ y = 27 ∨ y = 29 ∨
    (32 ≤ y ∧ 7 ≤ (y - 32) % 16 ∧ (y - 32) % 16 < 12)

theorem sr2lvkptm_o_P1 (j : ℕ) : ∀ i ∈ sr2lvkprqP1 j, Sr2lvkptmW12 i.o := by
  intro i hi
  simp only [sr2lvkprqP1, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold Sr2lvkptmW12
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.o, sr2lvkprqO, sr2lvkprpOffG, true_or, or_true] <;> omega

theorem sr2lvkptm_o_P2 (K : ℕ) : ∀ i ∈ sr2lvkprqP2 K, Sr2lvkptmW12 i.o := by
  intro i hi
  simp only [sr2lvkprqP2, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold Sr2lvkptmW12
  rcases hi with rfl | rfl <;> simp only [Sr2lkriIns.o, true_or, or_true]

theorem sr2lvkptm_o_P3 (B : ℕ) (cx : ℕ → ℕ → ℕ) (j : ℕ) :
    ∀ i ∈ sr2lvkprqP3 B cx j, Sr2lvkptmW3 i.o := by
  intro i hi
  simp only [sr2lvkprqP3, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold Sr2lvkptmW3
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    simp only [Sr2lkriIns.o, sr2lvkprqO, sr2lvkprpOffG, true_or, or_true] <;> omega

/-! ## 3. Phase times -/

theorem sr2lvkptm_T_P1 (j : ℕ) (g : ℕ → ℤ) : sr2lkriTL 0 (sr2lvkprqP1 j) g = 170 := by
  simp [sr2lvkprqP1, sr2lkriTL, Sr2lkriIns.T]

theorem sr2lvkptm_T_P2 (K : ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkprqP2 K) g ≤ 70 + 30 * (g 22).toNat := by
  simp only [sr2lvkprqP2, sr2lkriTL, Sr2lkriIns.T]
  unfold sr2lkriG
  simp only [Nat.zero_add]
  rw [sr2lvkprv_step_ne (by simp [Sr2lkriIns.o]) g]
  have := sr2lvkptm_div_le (g 22).toNat ((sr2lkriStep 0 (.cst 26 K) g) 26).toNat
  omega

theorem sr2lvkptm_T_P3 (B : ℕ) (cx : ℕ → ℕ → ℕ) (j : ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkprqP3 B cx j) g ≤
      310 + 30 * ((g (sr2lvkprqO j 6)).toNat + (g 12).toNat) := by
  simp only [sr2lvkprqP3, sr2lkriTL, Sr2lkriIns.T]
  unfold sr2lkriG
  simp only [Nat.zero_add]
  have := Nat.div_le_self ((g (sr2lvkprqO j 6)).toNat + (g 12).toNat - 1) (g 12).toNat
  unfold srDivNatSteps
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lvkptm_T_P4 (cap : ℕ) (tab : List ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkprqP4 cap tab) g ≤ 15 * tab.length + 800 +
      30 * ((g 3).toNat + 2 * (g 14).toNat + (g 16).toNat + (g 17).toNat) := by
  simp only [sr2lvkprqP4, sr2lkriTL, Sr2lkriIns.T]
  unfold sr2lkriG
  simp (disch := (simp only [Sr2lkriIns.o]; try omega)) only [Nat.zero_add, sr2lvkprv_step_ne,
    sr2lvkprv_s_addc, sr2lvkprv_s_log2]
  have h1 := sr2lvkptm_div_le (g 14).toNat (((g 14).toNat.log2 : ℤ) + ((1 : ℕ) : ℤ)).toNat
  have h2 : Nat.log2 (g 14).toNat ≤ (g 14).toNat := Nat.log2_le_self _
  unfold srLog2Steps
  omega

/-! ## 4. The machine -/

/-- **The time bound of the machine** (linear in `V`). -/
def sr2lvkptmB (c : Sr2lvkprvC) (V : ℕ) : ℕ :=
  170 * c.nb + 70 + 30 * (c.nb * V) + c.nb * (310 + 30 * (V + c.nb * V)) + 15 * c.tab.length +
    800 + 150 * V

theorem sr2lvkptm_keep123 (c : Sr2lvkprvC) {x : ℕ} (h12 : ¬ Sr2lvkptmW12 x)
    (h3 : ¬ Sr2lvkptmW3 x) : ∀ i ∈ (List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
      (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx), i.o ≠ x := by
  intro i hi he
  simp only [List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact h12 (he ▸ sr2lvkptm_flat_o (P := Sr2lvkptmW12) sr2lvkptm_o_P1 c.nb i hi)
  · exact h12 (he ▸ sr2lvkptm_o_P2 c.K i hi)
  · exact h3 (he ▸ sr2lvkptm_flat_o (P := Sr2lvkptmW3) (sr2lvkptm_o_P3 c.B c.cx) c.nb i hi)

set_option maxHeartbeats 2000000 in
/-- **The time of the machine** after the zero phase. -/
theorem sr2lvkptm_rest (c : Sr2lvkprvC) (A : ℕ → ℕ) {V : ℕ} (hK : 1 ≤ c.K)
    (h : Sr2lvkproBd c A V) : sr2lkriTL 0 c.rest (sr2lvkprvG A) ≤ sr2lvkptmB c V := by
  have hsN := (sr2lvkpro_sums h le_rfl).2.2.2.2
  have ht := sr2lvkpro_t h
  unfold Sr2lvkprvC.rest
  rw [sr2lkriTL_append, sr2lkriTL_append, sr2lkriTL_append]
  -- P1
  have T1 := sr2lvkptm_flat sr2lvkprqP1 (sr2lvkprvG A) 170 c.nb
    (fun j _ => (sr2lvkptm_T_P1 j _).le)
  obtain ⟨h1, -⟩ := sr2lvkprv_P1 c A
    (Wd := ((c.sF A c.nb + c.sO A c.nb + c.sN A c.nb : ℕ) : ℤ)) le_rfl c.nb le_rfl
  -- P2
  have T2 := sr2lvkptm_T_P2 c.K
    (sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1) (sr2lvkprvG A))
  rw [h1.c22, Int.toNat_natCast] at T2
  have e12 := (sr2lvkprv_P2 c A (Wd := ((c.sN A c.nb + c.K + 1 : ℕ) : ℤ)) hK h1 le_rfl).1.2.1
  -- P3
  have T3 := sr2lvkptm_flat (sr2lvkprqP3 c.B c.cx)
    (sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K) (sr2lvkprvG A))
    (310 + 30 * (V + c.nb * V)) c.nb (fun j hj => by
      refine (sr2lvkptm_T_P3 c.B c.cx j _).trans ?_
      have n3 : ∀ y, Sr2lvkptmW3 y → y ≠ sr2lvkprqO j 6 := fun y hy he => by
        subst he; unfold Sr2lvkptmW3 at hy; simp only [sr2lvkprqO, sr2lvkprpOffG] at hy; omega
      have k3 := fun g => sr2lvkptm_keep (x := sr2lvkprqO j 6)
        ((List.range j).flatMap (sr2lvkprqP3 c.B c.cx))
        (fun i hi => n3 _ (sr2lvkptm_flat_o (P := Sr2lvkptmW3) (sr2lvkptm_o_P3 c.B c.cx) j i hi)) g
      have k12 := fun g => sr2lvkptm_keep (x := 12)
        ((List.range j).flatMap (sr2lvkprqP3 c.B c.cx))
        (fun i hi he => by
          have := sr2lvkptm_flat_o (P := Sr2lvkptmW3) (sr2lvkptm_o_P3 c.B c.cx) j i hi
          rw [he] at this; unfold Sr2lvkptmW3 at this; omega) g
      have kA := sr2lvkptm_keep (x := sr2lvkprqO j 6)
        ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K)
        (fun i hi he => by
          simp only [List.mem_append] at hi
          rcases hi with hi | hi
          · have := sr2lvkptm_flat_o (P := Sr2lvkptmW12) sr2lvkptm_o_P1 c.nb i hi
            rw [he] at this; unfold Sr2lvkptmW12 at this
            simp only [sr2lvkprqO, sr2lvkprpOffG] at this; omega
          · have := sr2lvkptm_o_P2 c.K i hi
            rw [he] at this; unfold Sr2lvkptmW12 at this
            simp only [sr2lvkprqO, sr2lvkprpOffG] at this; omega) (sr2lvkprvG A)
      rw [k3, k12, kA, sr2lkriRun_append, e12, Int.toNat_natCast]
      have hG : sr2lvkprvG A (sr2lvkprqO j 6) = A (sr2lvkprpOffG j 6) :=
        sr2lvkprv_G_grp A (by omega)
      rw [hG, Int.toNat_natCast]
      have hA := h.2.2.2.2 j hj 6 (by omega)
      omega)
  -- P4
  have T4 := sr2lvkptm_T_P4 c.cap c.tab (sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++
    sr2lvkprqP2 c.K ++ (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) (sr2lvkprvG A))
  have lf : ∀ x, (x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17) →
      (sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
        (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) (sr2lvkprvG A) x).toNat = A x := by
    intro x hx
    rw [sr2lvkptm_keep _ (sr2lvkptm_keep123 c (by unfold Sr2lvkptmW12; omega)
      (by unfold Sr2lvkptmW3; omega)) _]
    unfold sr2lvkprvG
    simp only [show sr2lvkprqLF x = true from (sr2lvkprv_LF_iff x).mpr (by omega), ↓reduceIte,
      Int.toNat_natCast]
  rw [lf 3 (by omega), lf 14 (by omega), lf 16 (by omega), lf 17 (by omega)] at T4
  obtain ⟨b3, b14, b16, b17, -⟩ := h
  unfold sr2lvkptmB
  generalize c.nb * V = M at *
  generalize c.nb * (310 + 30 * (V + M)) = M3 at *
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
# Hub planner, piece materializer: the loop records are the piece's records
(`ModSr2Hub2PlanWRecM`)

Prefix `sr2h2w`. Math only.
* `sr2h2w_z_le`, `sr2h2w_sz_mono`: sorted rows of shape `[s, s % J, 0, k, …]` (`k < W`) have
  monotone sort keys `slot·W + key`;
* `Sr2h2wRD.row_ok`: every loop record has that shape;
* `Sr2h2wRD.recs_sum`: the records as a multiset, row by row and incidence by incidence.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Row shape and keys -/

/-- A record row of shape `[s, s % J, 0, k, _, _, _, _]` with `k < W`. -/
def Sr2h2wRowOK (J W : ℕ) (x : List ℤ) : Prop :=
  ∃ (s k : ℕ) (t : List ℤ), x = [(s : ℤ), ((s % J : ℕ) : ℤ), 0, (k : ℤ)] ++ t ∧ k < W ∧
    t.length = 4

theorem sr2h2w_z_le {J W : ℕ} {x y : List ℤ} (hx : Sr2h2wRowOK J W x) (hy : Sr2h2wRowOK J W y)
    (h : x ≤ y) : sr2lkrtZ (W : ℤ) x ≤ sr2lkrtZ (W : ℤ) y := by
  obtain ⟨s, k, t, rfl, hk, -⟩ := hx
  obtain ⟨s', k', t', rfl, hk', -⟩ := hy
  simp only [sr2lkrtZ, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [List.cons_append, List.nil_append] at h
  have hk1 : (k : ℤ) < W := by exact_mod_cast hk
  have hk2 : (k' : ℤ) < W := by exact_mod_cast hk'
  have h0 : (0 : ℤ) ≤ k := by positivity
  have h0' : (0 : ℤ) ≤ k' := by positivity
  rcases h.lt_or_eq with h | h
  · change List.Lex (· < ·) _ _ at h
    rcases sr2lkrt_lex_cons h with h1 | ⟨e1, h1⟩
    · have : (s : ℤ) + 1 ≤ s' := h1
      nlinarith
    have es : s = s' := by exact_mod_cast e1
    subst es
    rcases sr2lkrt_lex_cons h1 with h2 | ⟨_, h2⟩
    · exact absurd h2 (lt_irrefl _)
    rcases sr2lkrt_lex_cons h2 with h3 | ⟨_, h3⟩
    · exact absurd h3 (lt_irrefl _)
    rcases sr2lkrt_lex_cons h3 with h4 | ⟨h4, _⟩
    · linarith
    · rw [h4]
  · simp only [List.cons.injEq] at h
    rw [h.1, h.2.2.2.1]

/-- Sort key of row `i`. -/
def sr2h2wSZ (W : ℕ) (S : List (List ℤ)) (i : ℕ) : ℤ := sr2lkrtZ (W : ℤ) (S.getD i [])

/-- Pool of row `i`. -/
def sr2h2wSP (S : List (List ℤ)) (i : ℕ) : ℕ := ((S.getD i []).getD 7 0).toNat

/-- **Sorted rows of the right shape have monotone keys.** -/
theorem sr2h2w_sz_mono {J W : ℕ} {S : List (List ℤ)} (hS : S.Pairwise (· ≤ ·))
    (hok : ∀ x ∈ S, Sr2h2wRowOK J W x) : Sr2lkrtMono (sr2h2wSZ W S) S.length := by
  intro i j hij hj
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · have hi : i < S.length := by omega
    have hp := List.pairwise_iff_getElem.1 hS i j hi hj h
    unfold sr2h2wSZ
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact sr2h2w_z_le (hok _ (List.getElem_mem hi)) (hok _ (List.getElem_mem hj)) hp
  · exact le_rfl

/-- The `(key, pool)` sequence of `S` is `S` mapped. -/
theorem sr2h2w_szp_map (W : ℕ) (S : List (List ℤ)) :
    ((List.range S.length).map fun i => (sr2h2wSZ W S i, sr2h2wSP S i)) =
      S.map fun x => (sr2lkrtZ (W : ℤ) x, (x.getD 7 0).toNat) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < S.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, sr2h2wSZ, sr2h2wSP,
    List.getD_eq_getElem _ _ hi]

theorem sr2h2w_coe_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l.map fun a => ((f a : List β) : Multiset β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

theorem sr2h2w_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sr2h2w_coe_bind {α β : Type*} (l : List α) (f : α → Multiset β) :
    (l : Multiset α).bind f = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [← Multiset.cons_coe, Multiset.cons_bind, ih, List.map_cons, List.sum_cons]

/-! ## The records of the loop -/

namespace Sr2h2wRD

variable (D : Sr2h2wRD)

/-- Every record is a row `row r t` of a nonempty donor cell. -/
theorem mem_recs {R : ℕ} {x : List ℤ} (hx : x ∈ D.recs R) :
    ∃ r < R, ∃ u < D.off (r + 1) - D.off r, 0 ≤ D.dk (D.off r + u) ∧
      x = D.row r (D.off r + u) := by
  unfold recs pre rowRecs at hx
  simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.mem_flatMap,
    List.mem_range] at hx
  obtain ⟨r, hr, u, hu, hx⟩ := hx
  unfold recsOf at hx
  split_ifs at hx with h
  · simp only [List.mem_singleton] at hx
    exact ⟨r, hr, u, hu, h, hx⟩
  · simp at hx

theorem key_lt {t : ℕ} (h0 : 0 ≤ D.dk t) (h1 : D.dk t < D.W) (hs : D.sh t < D.W) :
    0 ≤ D.key t ∧ D.key t < D.W := by
  unfold key; split_ifs <;> constructor <;> push_cast <;> omega

theorem row_ok {r t : ℕ} (hj : D.jj t < D.J) (h0 : 0 ≤ D.dk t) (h1 : D.dk t < D.W)
    (hs : D.sh t < D.W) : Sr2h2wRowOK D.J D.W (D.row r t) := by
  obtain ⟨k0, k1⟩ := D.key_lt h0 h1 hs
  refine ⟨r * D.J + D.jj t, (D.key t).toNat, [D.vv t, D.col (D.jj t), D.dk t, D.pl t], ?_,
    by omega, rfl⟩
  have e : (r * D.J + D.jj t) % D.J = D.jj t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [row, e, Int.toNat_of_nonneg k0, List.cons_append, List.nil_append]

/-- The records, as a multiset, row by row. -/
theorem recs_sum {γ : Type*} (R : ℕ) (f : List ℤ → γ) :
    (((D.recs R).map f : List γ) : Multiset γ) =
      ∑ r ∈ range R, ∑ u ∈ range (D.off (r + 1) - D.off r),
        (((D.recsOf r (D.off r + u)).map f : List γ) : Multiset γ) := by
  unfold recs pre rowRecs
  simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.map_flatMap,
    sr2h2w_coe_flatMap, List.map_map, Function.comp_def]
  simp only [sr2h2w_sum_range]

end Sr2h2wRD

/-! ## The loop data read from a piece table -/

/-- The loop data of the piece table `a` and the donor table `DON` (row width `n`). -/
def sr2h2wTD (μ : ℕ → ℤ) (a : Sr2h2rTabAd) (DON n J W : ℕ) : Sr2h2wRD where
  J := J
  W := W
  off := a.incOff
  jj t := (μ (a.INC_J + t)).toNat
  vv t := (μ (a.INC_D + t)).toNat
  sh t := (μ (a.INC_SH + t)).toNat
  pl t := (μ (a.INC_POOL + t)).toNat
  col j := (μ (a.COLS + j)).toNat
  don v j := μ (DON + v * n + j)

/-- The `(key, pool)` image of a record row. -/
def sr2h2wF (W : ℕ) (x : List ℤ) : ℤ × ℕ := (sr2lkrtZ (W : ℤ) x, (x.getD 7 0).toNat)

theorem sr2h2w_key_val {w : ℕ} (l : ZMod (2 ^ w)) {s : ℕ} (hs : s < 2 ^ w) :
    (((l + (s : ZMod (2 ^ w))).val : ℕ) : ℤ) =
      if (l.val : ℤ) + s < ((2 ^ w : ℕ) : ℤ) then (l.val : ℤ) + s
      else (l.val : ℤ) + s - ((2 ^ w : ℕ) : ℤ) := by
  have hl := ZMod.val_lt l
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hs]
  by_cases h : l.val + s < 2 ^ w
  · rw [Nat.mod_eq_of_lt h, if_pos (by exact_mod_cast h)]; push_cast; ring
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      if_neg (by exact_mod_cast h), Nat.cast_sub (by omega)]
    push_cast; ring

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- **One incidence**: the loop's record (if any) is the incidence's record. -/
theorem sr2h2w_inc_eq {μ : ℕ → ℤ} {a : Sr2h2rTabAd} {DON : ℕ}
    (hdon : ∀ v j : Fin E.x.n,
      (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
        if 0 ≤ μ (DON + v.val * E.x.n + j.val) then {μ (DON + v.val * E.x.n + j.val)} else 0)
    (hcols : ∀ j' : Fin (G.pcs pc).cols.length, μ (a.COLS + j'.val) = (G.pcJ pc j').val)
    (r' : Fin (G.pcs pc).rows.length) (t : ℕ) (j' : Fin (G.pcs pc).cols.length) (x : G.Lay)
    (hc : ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).jj t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).vv t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).sh t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl t) =
      (j'.val, x.2.1.val, (G.pcSh pc x).val, (G.base.orig x.1.2).val)) :
    ((((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recsOf r'.val t).map
        (sr2h2wF (2 ^ E.w)) : List (ℤ × ℕ)) : Multiset (ℤ × ℕ)) =
      (G.sr2h2rIncRecs pc r' (j'.val, x.2.1.val, (G.pcSh pc x).val, (G.base.orig x.1.2).val)).map
        fun t => (sr2h2rRecZ E.w t, t.2.2) := by
  set D := sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w) with hD
  simp only [Prod.mk.injEq] at hc
  obtain ⟨e1, e2, e3, e4⟩ := hc
  have ecol : D.col j'.val = (G.pcJ pc j').val := by
    show (μ (a.COLS + j'.val)).toNat = _
    rw [hcols j', Int.toNat_natCast]
  have hdk : D.dk t = μ (DON + x.2.1.val * E.x.n + (G.pcJ pc j').val) := by
    show D.don (D.vv t) (D.col (D.jj t)) = _
    rw [e1, e2, ecol]; rfl
  have hd := hdon x.2.1 (G.pcJ pc j')
  rw [← hdk] at hd
  unfold sr2h2rIncRecs
  rw [dif_pos ⟨j'.isLt, x.2.1.isLt⟩]
  simp only [Fin.eta]
  unfold Sr2h2wRD.recsOf
  split_ifs with h0
  · rw [if_pos h0] at hd
    obtain ⟨l, hl, hlv⟩ := Multiset.map_eq_singleton.1 hd
    rw [hl]
    simp only [List.map_cons, List.map_nil, Multiset.map_singleton, Multiset.coe_singleton,
      Multiset.singleton_inj]
    have hs := ZMod.val_lt (G.pcSh pc x)
    have hk := sr2h2w_key_val l hs
    unfold sr2h2wF sr2h2rRecZ
    simp only [Sr2h2wRD.row, Sr2h2wRD.key, sr2lkrtZ, List.getD_cons_zero, List.getD_cons_succ,
      Int.toNat_natCast, Prod.mk.injEq]
    refine ⟨?_, e4⟩
    have eJ : D.J = (G.pcs pc).cols.length := rfl
    have eW : D.W = 2 ^ E.w := rfl
    rw [eJ, eW, e1, e3, ← hlv]
    rw [hk.symm.trans rfl] at *
    push_cast
    rw [hk]
  · rw [if_neg h0] at hd
    rw [Multiset.map_eq_zero.1 hd]
    simp

/-- **The loop's records are the piece's records** (as `(key, pool)` multisets). -/
theorem sr2h2w_recs_perm {μ : ℕ → ℤ} {a : Sr2h2rTabAd} {DON PT : ℕ}
    (hdon : ∀ v j : Fin E.x.n,
      (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
        if 0 ≤ μ (DON + v.val * E.x.n + j.val) then {μ (DON + v.val * E.x.n + j.val)} else 0)
    (hT : Sr2h2rTabAt G pc μ PT a) :
    ((((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
        (G.pcs pc).rows.length).map (sr2h2wF (2 ^ E.w)) : List (ℤ × ℕ)) : Multiset (ℤ × ℕ)) =
      (G.pcRecs pc).map fun t => (sr2h2rRecZ E.w t, t.2.2) := by
  set D := sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w) with hD
  rw [D.recs_sum, ← G.sr2h2r_incRecs pc, Multiset.map_bind, sr2h2r_univ_bind,
    ← Fin.sum_univ_eq_sum_range (fun r => ∑ u ∈ range (D.off (r + 1) - D.off r),
      (((D.recsOf r (D.off r + u)).map (sr2h2wF (2 ^ E.w)) : List (ℤ × ℕ)) : Multiset (ℤ × ℕ)))]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Multiset.map_bind, ← hT.hinc r', sr2h2w_coe_bind, List.map_map, sr2h2w_sum_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hm := hT.hinc r' ▸ (Multiset.mem_coe.2 (List.mem_map.2 ⟨u, List.mem_range.2
    (Finset.mem_range.1 hu), rfl⟩) : ((μ (a.INC_J + a.incOff r'.val + u)).toNat,
      (μ (a.INC_D + a.incOff r'.val + u)).toNat, (μ (a.INC_SH + a.incOff r'.val + u)).toNat,
      (μ (a.INC_POOL + a.incOff r'.val + u)).toNat) ∈ (((List.range (a.incOff (r'.val + 1) -
        a.incOff r'.val)).map fun u => ((μ (a.INC_J + a.incOff r'.val + u)).toNat,
          (μ (a.INC_D + a.incOff r'.val + u)).toNat, (μ (a.INC_SH + a.incOff r'.val + u)).toNat,
          (μ (a.INC_POOL + a.incOff r'.val + u)).toNat) : List (ℕ × ℕ × ℕ × ℕ)) :
        Multiset (ℕ × ℕ × ℕ × ℕ)))
  unfold sr2h2rIncM at hm
  obtain ⟨j', -, hj⟩ := Multiset.mem_bind.1 hm
  obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 hj
  simp only [Function.comp_apply]
  rw [← hx]
  refine G.sr2h2w_inc_eq pc hdon hT.hcols r' (a.incOff r'.val + u) j' x ?_
  rw [hx]
  simp only [hD, sr2h2wTD, add_assoc]

/-- An incidence of the table is an incidence of the piece. -/
theorem sr2h2w_inc_mem {μ : ℕ → ℤ} {a : Sr2h2rTabAd} {DON PT : ℕ} (hT : Sr2h2rTabAt G pc μ PT a)
    (r' : Fin (G.pcs pc).rows.length) {u : ℕ} (hu : u < a.incOff (r'.val + 1) - a.incOff r'.val) :
    ∃ (j' : Fin (G.pcs pc).cols.length) (x : G.Lay),
      x ∈ G.pcAct pc r' j' ∧
      ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).jj (a.incOff r'.val + u),
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).vv (a.incOff r'.val + u),
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).sh (a.incOff r'.val + u),
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl (a.incOff r'.val + u)) =
      (j'.val, x.2.1.val, (G.pcSh pc x).val, (G.base.orig x.1.2).val) := by
  have hm := hT.hinc r' ▸ (Multiset.mem_coe.2 (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩) :
    ((μ (a.INC_J + a.incOff r'.val + u)).toNat,
      (μ (a.INC_D + a.incOff r'.val + u)).toNat, (μ (a.INC_SH + a.incOff r'.val + u)).toNat,
      (μ (a.INC_POOL + a.incOff r'.val + u)).toNat) ∈ (((List.range (a.incOff (r'.val + 1) -
        a.incOff r'.val)).map fun u => ((μ (a.INC_J + a.incOff r'.val + u)).toNat,
          (μ (a.INC_D + a.incOff r'.val + u)).toNat, (μ (a.INC_SH + a.incOff r'.val + u)).toNat,
          (μ (a.INC_POOL + a.incOff r'.val + u)).toNat) : List (ℕ × ℕ × ℕ × ℕ)) :
        Multiset (ℕ × ℕ × ℕ × ℕ)))
  unfold sr2h2rIncM at hm
  obtain ⟨j', -, hj⟩ := Multiset.mem_bind.1 hm
  obtain ⟨x, hx1, hx⟩ := Multiset.mem_map.1 hj
  refine ⟨j', x, (List.mem_filter.1 (Multiset.mem_coe.1 hx1)).1, ?_⟩
  rw [hx]
  simp only [sr2h2wTD, add_assoc]

/-- The facts the record loop needs about one incidence. -/
theorem sr2h2w_inc_facts {μ : ℕ → ℤ} {a : Sr2h2rTabAd} {DON : ℕ}
    (hdon : ∀ v j : Fin E.x.n,
      (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
        if 0 ≤ μ (DON + v.val * E.x.n + j.val) then {μ (DON + v.val * E.x.n + j.val)} else 0)
    (hcols : ∀ j' : Fin (G.pcs pc).cols.length, μ (a.COLS + j'.val) = (G.pcJ pc j').val)
    {t : ℕ} (j' : Fin (G.pcs pc).cols.length) (x : G.Lay)
    (hc : ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).jj t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).vv t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).sh t,
        (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl t) =
      (j'.val, x.2.1.val, (G.pcSh pc x).val, (G.base.orig x.1.2).val)) :
    let D := sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)
    D.jj t < D.J ∧ D.vv t < E.x.n ∧ D.sh t < D.W ∧ D.pl t < nPools ∧
      D.col (D.jj t) < E.x.n ∧ (0 ≤ D.dk t → D.dk t < D.W) := by
  intro D
  simp only [Prod.mk.injEq] at hc
  obtain ⟨e1, e2, e3, e4⟩ := hc
  have ecol : D.col j'.val = (G.pcJ pc j').val := by
    show (μ (a.COLS + j'.val)).toNat = _
    rw [hcols j', Int.toNat_natCast]
  have hdk : D.dk t = μ (DON + x.2.1.val * E.x.n + (G.pcJ pc j').val) := by
    show D.don (D.vv t) (D.col (D.jj t)) = _
    rw [e1, e2, ecol]; rfl
  refine ⟨by rw [e1]; exact j'.isLt, by rw [e2]; exact x.2.1.isLt,
    by rw [e3]; exact ZMod.val_lt _, by rw [e4]; exact (G.base.orig x.1.2).isLt,
    by rw [e1, ecol]; exact (G.pcJ pc j').isLt, fun h0 => ?_⟩
  have hd := hdon x.2.1 (G.pcJ pc j')
  rw [← hdk, if_pos h0] at hd
  obtain ⟨l, -, hlv⟩ := Multiset.map_eq_singleton.1 hd
  rw [← hlv]
  show (l.val : ℤ) < ((2 ^ E.w : ℕ) : ℤ)
  exact_mod_cast ZMod.val_lt l

/-- **The sorted loop records give the sorted sequence of the piece's records.** -/
theorem sr2h2w_srt {μ : ℕ → ℤ} {a : Sr2h2rTabAd} {DON PT : ℕ}
    (hdon : ∀ v j : Fin E.x.n,
      (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
        if 0 ≤ μ (DON + v.val * E.x.n + j.val) then {μ (DON + v.val * E.x.n + j.val)} else 0)
    (hT : Sr2h2rTabAt G pc μ PT a) :
    G.Sr2h2rSrt pc (APSPResearch.Frontier.h2Q3NSorted
        ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
          (G.pcs pc).rows.length)).length
      (sr2h2wSZ (2 ^ E.w) (APSPResearch.Frontier.h2Q3NSorted
        ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
          (G.pcs pc).rows.length)))
      (sr2h2wSP (APSPResearch.Frontier.h2Q3NSorted
        ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
          (G.pcs pc).rows.length))) := by
  set D := sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w) with hD
  have hperm : (APSPResearch.Frontier.h2Q3NSorted (D.recs (G.pcs pc).rows.length)).Perm
      (D.recs (G.pcs pc).rows.length) := List.perm_insertionSort _ _
  refine ⟨?_, ?_⟩
  · refine sr2h2w_sz_mono (J := D.J) (List.pairwise_insertionSort _ _) fun x hx => ?_
    obtain ⟨r, hr, u, hu, h0, rfl⟩ := D.mem_recs (hperm.mem_iff.1 hx)
    obtain ⟨j', y, -, hc⟩ := G.sr2h2w_inc_mem pc (DON := DON) hT ⟨r, hr⟩ hu
    obtain ⟨f1, -, f3, -, -, f6⟩ := G.sr2h2w_inc_facts pc hdon hT.hcols j' y hc
    exact D.row_ok f1 h0 (f6 h0) f3
  · rw [sr2h2w_szp_map]
    exact (Multiset.coe_eq_coe.2 (hperm.map _)).trans (G.sr2h2w_recs_perm pc hdon hT)

end Sr2hp2Geo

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
# Hub planner, piece materializer: every cell read lies outside the work region (`ModSr2Hub2PlanWOut`)

Prefix `sr2h2w`. The stability hypothesis of `Sr2h2rPieceW` says `CtxAt ∧ TabAt` hold for every
memory that agrees with `μ` outside `[lo, hi)`. A cell whose value these facts pin (or constrain)
therefore cannot lie in `[lo, hi)`: change it to a bad value and the facts fail.
`sr2h2w_rd_out`: every cell the materializer reads lies outside `[lo, hi)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2w_junk {Q : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {lo hi : ℕ}
    (hst : ∀ μ' : ℕ → ℤ, (∀ y, (y < lo ∨ hi ≤ y) → μ' y = μ y) → Q μ') (x : ℕ) (z : ℤ)
    (hbad : ¬ Q (Function.update μ x z)) : x < lo ∨ hi ≤ x := by
  by_contra h
  push_neg at h
  exact hbad (hst _ fun y hy => Function.update_of_ne (by omega) _ _)

theorem sr2h2w_pin {Q : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {lo hi : ℕ}
    (hst : ∀ μ' : ℕ → ℤ, (∀ y, (y < lo ∨ hi ≤ y) → μ' y = μ y) → Q μ') (x : ℕ)
    (hpin : ∀ μ', Q μ' → μ' x = μ x) : x < lo ∨ hi ≤ x :=
  sr2h2w_junk hst x (μ x + 1) fun h => by
    have := hpin _ h
    rw [Function.update_self] at this
    omega

/-- A dense-form cell (`if 0 ≤ μ x then {μ x} else 0` is fixed). -/
theorem sr2h2w_pin_dense {Q : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {lo hi : ℕ}
    (hst : ∀ μ' : ℕ → ℤ, (∀ y, (y < lo ∨ hi ≤ y) → μ' y = μ y) → Q μ') (x : ℕ)
    (hpin : ∀ μ', Q μ' → ((if 0 ≤ μ' x then {μ' x} else 0 : Multiset ℤ)) =
      if 0 ≤ μ x then {μ x} else 0) : x < lo ∨ hi ≤ x := by
  by_cases h0 : 0 ≤ μ x
  · refine sr2h2w_junk hst x (μ x + 1) fun h => ?_
    have := hpin _ h
    rw [Function.update_self, if_pos (by omega), if_pos h0] at this
    have := Multiset.singleton_inj.1 this
    omega
  · refine sr2h2w_junk hst x 0 fun h => ?_
    have := hpin _ h
    rw [Function.update_self, if_pos le_rfl, if_neg h0] at this
    exact Multiset.singleton_ne_zero _ this

theorem sr2h2w_pin_nn {Q : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {lo hi : ℕ}
    (hst : ∀ μ' : ℕ → ℤ, (∀ y, (y < lo ∨ hi ≤ y) → μ' y = μ y) → Q μ') (x : ℕ)
    (hpin : ∀ μ', Q μ' → 0 ≤ μ' x) : x < lo ∨ hi ≤ x :=
  sr2h2w_junk hst x (-1) fun h => by
    have := hpin _ h
    rw [Function.update_self] at this
    omega

/-- **The cells the materializer reads.** -/
def Sr2h2wRd {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (a : Sr2h2rTabAd) (CB PT DENSE DON : ℕ) (x : ℕ) : Prop :=
  (∃ i ≤ 16, x = CB + i) ∨ (∃ i ≤ 16, x = PT + i) ∨
    (∃ r < (G.pcs pc).rows.length, x = a.ROWV + r) ∨
    (∃ j < (G.pcs pc).cols.length, x = a.COLS + j) ∨
    (∃ i < (G.pcs pc).slab.length, x = a.SLAB + i) ∨
    (∃ r ≤ (G.pcs pc).rows.length, x = a.INC_OFF + r) ∨
    (∃ t < a.incOff (G.pcs pc).rows.length,
      x = a.INC_J + t ∨ x = a.INC_D + t ∨ x = a.INC_SH + t ∨ x = a.INC_POOL + t) ∨
    (∃ v < E.x.n, ∃ i < E.x.n, x = DENSE + v * E.x.n + i ∨ x = DON + v * E.x.n + i) ∨
    x < E.ctx.TALLY_CTX

set_option maxHeartbeats 4000000 in
/-- **Every cell read lies outside `[lo, hi)`.** -/
theorem sr2h2w_rd_out {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
    {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT lo hi : ℕ} {a : Sr2h2rTabAd}
    (hst : ∀ μ' : ℕ → ℤ, (∀ y, (y < lo ∨ hi ≤ y) → μ' y = μ y) →
      Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN ∧ Sr2h2rTabAt G pc μ' PT a)
    {x : ℕ} (hx : Sr2h2wRd G pc a CB PT DENSE DON x) : x < lo ∨ hi ≤ x := by
  obtain ⟨hC, hT⟩ := hst μ fun _ _ => rfl
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨r, hr, rfl⟩ | ⟨t, ht, h4⟩ | ⟨v, hv, i, hi, h2⟩ | hx
  · refine sr2h2w_pin hst _ fun μ' ⟨hC', _⟩ => ?_
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hC.hwords
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := hC'.hwords
    interval_cases i
    · simp only [add_zero]; rw [a0, b0]
    · rw [a1, b1]
    · rw [a2, b2]
    · rw [a3, b3]
    · rw [a4, b4]
    · rw [a5, b5]
    · rw [a6, b6]
    · rw [a7, b7]
    · rw [a8, b8]
    · rw [a9, b9]
    · rw [a10, b10]
    · rw [a11, b11]
    · rw [a12, b12]
    · rw [a13, b13]
    · rw [a14, b14]
    · rw [a15, b15]
    · rw [a16, b16]
  · refine sr2h2w_pin hst _ fun μ' ⟨_, hT'⟩ => ?_
    obtain ⟨a9, a10, a11, a12, a13, a14, a15, a16⟩ := hT.hhdr
    obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16⟩ := hT'.hhdr
    interval_cases i
    · simp only [add_zero]; rw [hT.hR, hT'.hR]
    · rw [hT.hJ, hT'.hJ]
    · rw [hT.hI, hT'.hI]
    · rw [hT.htail, hT'.htail]
    · rw [hT.hN, hT'.hN]
    · rw [hT.hf, hT'.hf]
    · rw [hT.he, hT'.he]
    · rw [hT.hwRed, hT'.hwRed]
    · rw [hT.hs, hT'.hs]
    · rw [a9, b9]
    · rw [a10, b10]
    · rw [a11, b11]
    · rw [a12, b12]
    · rw [a13, b13]
    · rw [a14, b14]
    · rw [a15, b15]
    · rw [a16, b16]
  · exact sr2h2w_pin hst _ fun μ' ⟨_, hT'⟩ => by
      rw [hT'.hrowv ⟨r, hr⟩, hT.hrowv ⟨r, hr⟩]
  · exact sr2h2w_pin hst _ fun μ' ⟨_, hT'⟩ => by
      rw [hT'.hcols ⟨j, hj⟩, hT.hcols ⟨j, hj⟩]
  · exact sr2h2w_pin hst _ fun μ' ⟨_, hT'⟩ => by
      rw [hT'.hslab ⟨i, hi⟩, hT.hslab ⟨i, hi⟩]
  · exact sr2h2w_pin hst _ fun μ' ⟨_, hT'⟩ => by
      rw [hT'.hincOff r hr, hT.hincOff r hr]
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact sr2h2w_pin_nn hst _ fun μ' ⟨_, hT'⟩ => (hT'.hincNN t ht).1
    · exact sr2h2w_pin_nn hst _ fun μ' ⟨_, hT'⟩ => (hT'.hincNN t ht).2.1
    · exact sr2h2w_pin_nn hst _ fun μ' ⟨_, hT'⟩ => (hT'.hincNN t ht).2.2.1
    · exact sr2h2w_pin_nn hst _ fun μ' ⟨_, hT'⟩ => (hT'.hincNN t ht).2.2.2
  · rcases h2 with rfl | rfl
    · exact sr2h2w_pin_dense hst _ fun μ' ⟨hC', _⟩ => by
        rw [← hC'.hdense ⟨v, hv⟩ ⟨i, hi⟩, hC.hdense ⟨v, hv⟩ ⟨i, hi⟩]
    · exact sr2h2w_pin_dense hst _ fun μ' ⟨hC', _⟩ => by
        rw [← hC'.hdon ⟨v, hv⟩ ⟨i, hi⟩, hC.hdon ⟨v, hv⟩ ⟨i, hi⟩]
  · exact sr2h2w_pin hst _ fun μ' ⟨hC', _⟩ => by rw [hC'.hroot x hx, hC.hroot x hx]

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
Prefix `sr2h2w`. `Sr2h2wCx` bundles the hypotheses of `Sr2h2rPieceW` (one piece).
`Sr2h2wCx.recIn`: the record loop input `Sr2h2wRecIn` at the input memory, records at `REC`
inside the work region.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2h2wRD

variable (D : Sr2h2wRD)

theorem recs_len_le {R : ℕ} (hmono : ∀ r < R, D.off r ≤ D.off (r + 1)) :
    (D.recs R).length ≤ D.off R := by
  have h := congrArg Multiset.card (D.recs_sum R (fun _ => ()))
  simp only [Multiset.coe_card, List.length_map, Multiset.card_sum] at h
  rw [h]
  refine le_trans (sum_le_sum fun r _ => ?_) (sr2h2w_sum_len hmono)
  calc ∑ u ∈ range (D.off (r + 1) - D.off r), (D.recsOf r (D.off r + u)).length
      ≤ ∑ u ∈ range (D.off (r + 1) - D.off r), 1 :=
        sum_le_sum fun u _ => D.recsOf_len r (D.off r + u)
    _ = D.off (r + 1) - D.off r := by simp

end Sr2h2wRD

/-- The size of the work region. -/
abbrev sr2h2wSz {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (a : Sr2h2rTabAd) : ℕ :=
  sr2h2rPcSz (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length (G.pcs pc).cols.length
    (G.pcs pc).slab.length E.x.n

/-- **The hypotheses of the piece materializer.** -/
structure Sr2h2wCx (lim : Limits) {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) (μ : ℕ → ℤ) (CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ)
    (a : Sr2h2rTabAd) : Prop where
  hStd : Std lim
  hst : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ' x = μ x) →
    Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN ∧ Sr2h2rTabAt G pc μ' PT a
  hsp : Sr2h2rInSp E CB DENSE DON SCR nPools G pc PT a lim
  hJ : 0 < (G.pcs pc).cols.length
  hfree : FREE + sr2h2wSz G pc a ≤ SCR
  hscr : SCR ≤ lim.space
  hdesc : DESC + srRootDebitFixedDescStride ≤ FREE
  hmodt : MODT + (E.w + 1) * 2 ^ E.w ≤ FREE
  hword : (((2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ)) ≤ lim.word

namespace Sr2h2wCx

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}
  (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)

include X

theorem ctx : Sr2h2rCtxAt E μ CB DENSE DON MODT SCR nPools POOL_IN := (X.hst μ fun _ _ => rfl).1

theorem tab : Sr2h2rTabAt G pc μ PT a := (X.hst μ fun _ _ => rfl).2

/-- Every cell read lies outside the work region. -/
theorem out {x : ℕ} (hx : Sr2h2wRd G pc a CB PT DENSE DON x) :
    x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x :=
  sr2h2w_rd_out X.hst hx

/-- Every cell read lies below `SCR`. -/
theorem rd_lt {x : ℕ} (hx : Sr2h2wRd G pc a CB PT DENSE DON x) : x < SCR := by
  have hsp := X.hsp
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsp.htab
  have hR := a.incOff
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨r, hr, rfl⟩ | ⟨t, ht, h4⟩ | ⟨v, hv, i, hi, h2⟩ | hx
  · have := hsp.hCB; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h4 with rfl | rfl | rfl | rfl <;> omega
  · have hvn : v * E.x.n + i < E.x.n * E.x.n := by
      have : (v + 1) * E.x.n ≤ E.x.n * E.x.n := Nat.mul_le_mul_right _ hv
      rw [add_mul] at this; omega
    have := hsp.hDENSE; have := hsp.hDON
    rcases h2 with rfl | rfl <;> omega
  · have := hsp.hroot; omega

theorem sz_ge : a.incOff (G.pcs pc).rows.length + (G.pcs pc).rows.length * (G.pcs pc).cols.length +
    (G.pcs pc).rows.length * (G.pcs pc).slab.length +
    (G.pcs pc).cols.length * (G.pcs pc).slab.length + (G.pcs pc).rows.length +
    (G.pcs pc).cols.length + (G.pcs pc).slab.length + E.x.n + 1 ≤ sr2h2wSz G pc a := by
  unfold sr2h2wSz sr2h2rPcSz; omega

set_option maxHeartbeats 4000000 in
/-- **The record loop input** at the input memory. -/
theorem recIn {REC : ℕ} (h1 : FREE ≤ REC)
    (h2 : REC + 8 * a.incOff (G.pcs pc).rows.length ≤ FREE + sr2h2wSz G pc a) :
    Sr2h2wRecIn lim μ (G.pcs pc).rows.length a.INC_OFF a.INC_J a.INC_D a.INC_SH a.INC_POOL a.COLS
      DON E.x.n REC (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)) := by
  have hT := X.tab
  have hC := X.ctx
  have hsz := X.sz_ge
  have hfree := X.hfree
  have hscr := X.hscr
  have hword := X.hword
  have hpools := X.hsp.hpools
  have hlen := (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs_len_le
    (R := (G.pcs pc).rows.length) hT.hincMono
  have hlen' : (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).off
      (G.pcs pc).rows.length = a.incOff (G.pcs pc).rows.length := rfl
  rw [hlen'] at hlen
  refine ⟨fun r hr => hT.hincOff r hr, hT.hincMono, fun r hr u hu => ?_, fun j hj => ?_,
    fun v hv j hj => ?_, fun x hx => ?_, by omega, X.hStd.space_le, ?_,
    (by show (G.pcs pc).rows.length * (G.pcs pc).cols.length ≤ lim.space; omega),
    X.hStd.const_le, by omega⟩
  · obtain ⟨j', x, -, hc⟩ := G.sr2h2w_inc_mem pc (DON := DON) hT ⟨r, hr⟩ hu
    have hf := G.sr2h2w_inc_facts pc hC.hdon hT.hcols j' x hc
    have htop := sr2h2w_mono_top hT.hincMono (r + 1) hr
    have hu' : u < a.incOff (r + 1) - a.incOff r := hu
    have hnn := hT.hincNN (a.incOff r + u) (by omega)
    refine ⟨?_, ?_, ?_, ?_, hf.1, hf.2.1, hf.2.2.1, ?_⟩
    · show _ = ((μ (a.INC_J + (a.incOff r + u))).toNat : ℤ); rw [Int.toNat_of_nonneg hnn.1]; rfl
    · show _ = ((μ (a.INC_D + (a.incOff r + u))).toNat : ℤ); rw [Int.toNat_of_nonneg hnn.2.1]; rfl
    · show _ = ((μ (a.INC_SH + (a.incOff r + u))).toNat : ℤ); rw [Int.toNat_of_nonneg hnn.2.2.1]; rfl
    · show _ = ((μ (a.INC_POOL + (a.incOff r + u))).toNat : ℤ)
      rw [Int.toNat_of_nonneg hnn.2.2.2]; rfl
    · have h0 : (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl (a.incOff r + u) <
          nPools := hf.2.2.2.1
      have : (((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl
        (a.incOff r + u) : ℕ) : ℤ) < nPools := by exact_mod_cast h0
      show (((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).pl
        (a.incOff r + u) : ℕ) : ℤ) ≤ lim.word
      omega
  · have h := hT.hcols ⟨j, hj⟩
    refine ⟨?_, ?_⟩
    · show _ = ((μ (a.COLS + j)).toNat : ℤ); rw [h]; simp
    · show (μ (a.COLS + j)).toNat < E.x.n; rw [h]; simp
  · refine ⟨rfl, fun h0 => ?_⟩
    have hd := hC.hdon ⟨v, hv⟩ ⟨j, hj⟩
    simp only at hd h0 ⊢
    change 0 ≤ μ (DON + v * E.x.n + j) at h0
    rw [if_pos h0] at hd
    have hm : μ (DON + v * E.x.n + j) ∈
        (((rootInstOfListInst E.x E.w).L ⟨v, hv⟩ ⟨j, hj⟩).val.map fun z => (z.val : ℤ)) := by
      rw [hd]; exact Multiset.mem_singleton_self _
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 hm
    show μ (DON + v * E.x.n + j) < ((2 ^ E.w : ℕ) : ℤ)
    rw [← hz]; exact_mod_cast ZMod.val_lt z
  · have hrd : Sr2h2wRd G pc a CB PT DENSE DON x := by
      rcases hx with ⟨r, hr, rfl⟩ | ⟨t, ht, h4⟩ | ⟨j, hj, rfl⟩ | ⟨v, hv, j, hj, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, h4⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨v, hv, j, hj, Or.inr rfl⟩)))))))
    have ho := X.out hrd
    have hl := X.rd_lt hrd
    constructor <;> omega
  · have h3 : ((2 ^ (E.w + 1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
      (show 2 ^ (E.w + 1) ≤ 2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 by omega)) hword
    show 0 < 2 ^ E.w ∧ 2 * (((2 ^ E.w : ℕ)) : ℤ) ≤ lim.word
    refine ⟨by positivity, ?_⟩
    push_cast [pow_succ] at h3 ⊢; linarith

end Sr2h2wCx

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
# Hub planner, piece materializer: groups of the sorted records (`ModSr2Hub2PlanWGrp`)

Prefix `sr2h2w`. Math only. For slots `sl`, keys `kk < W` and sort keys `z i = sl i·W + kk i`
(monotone):
* `sr2h2w_st_iff`: the group pass's starts are the changes of `z`;
* `sr2h2w_gh_eq`: the slot counts of the group pass count distinct keys in a slot;
* `sr2h2w_pre_gh`: their prefix sums are `sr2h2rCOff`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section grp

variable {W m : ℕ} {sl kk : ℕ → ℕ} {z : ℕ → ℤ}

theorem sr2h2w_divmod {s k : ℕ} (hk : k < W) : (s * W + k) / W = s ∧ (s * W + k) % W = k := by
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hk
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem sr2h2w_pair_inj {s k s' k' : ℕ} (hk : k < W) (hk' : k' < W) :
    s * W + k = s' * W + k' ↔ s = s' ∧ k = k' := by
  constructor
  · intro h
    have a := sr2h2w_divmod (s := s) hk
    have b := sr2h2w_divmod (s := s') hk'
    rw [h] at a
    exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

variable (hz : ∀ i < m, z i = ((sl i * W + kk i : ℕ) : ℤ)) (hk : ∀ i < m, kk i < W)
include hz hk

theorem sr2h2w_st_iff : ∀ i < m, sr2lkrtSt sl kk i ↔ (i = 0 ∨ z (i - 1) ≠ z i) := by
  intro i hi
  unfold sr2lkrtSt
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · have h1 : i - 1 < m := by omega
    rw [hz _ h1, hz _ hi]
    have := sr2h2w_pair_inj (s := sl (i - 1)) (s' := sl i) (hk _ h1) (hk _ hi)
    constructor
    · rintro (h | h)
      · omega
      · right; intro e; exact (by tauto : ¬ (sl (i - 1) = sl i ∧ kk (i - 1) = kk i))
          (this.1 (by exact_mod_cast e))
    · rintro (h | h)
      · omega
      · right
        by_contra hc; push_neg at hc
        exact h (by rw [this.2 hc])

theorem sr2h2w_gh_eq (hzm : Sr2lkrtMono z m) (s : ℕ) :
    sr2lkrtGh sl kk s m = ((sr2lkrtD z m).filter fun u =>
      ((s * W : ℕ) : ℤ) ≤ u ∧ u < (((s + 1) * W : ℕ) : ℤ)).card := by
  rw [← sr2lkrt_start_card hzm _ (sr2h2w_st_iff hz hk)]
  unfold sr2lkrtGh sr2lkrtCnt
  congr 1
  refine filter_congr fun i hi => ?_
  rw [mem_range] at hi
  rw [hz i hi]
  have := hk i hi
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨h1, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have a : sl i * W + kk i < (s + 1) * W := by exact_mod_cast h3
    have b : s * W ≤ sl i * W + kk i := by exact_mod_cast h2
    have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) this
    have c1 : sl i < s + 1 := by
      by_contra hc; push_neg at hc
      have := Nat.mul_le_mul_right W hc; omega
    have c2 : s ≤ sl i := by
      by_contra hc; push_neg at hc
      have := Nat.mul_le_mul_right W (show sl i + 1 ≤ s from hc); rw [add_mul] at this; omega
    omega

theorem sr2h2w_pre_gh (hzm : Sr2lkrtMono z m) (c : ℕ) :
    sr2lkrtPre (fun s => sr2lkrtGh sl kk s m) c =
      ((sr2lkrtD z m).filter (· < ((c * W : ℕ) : ℤ))).card := by
  induction c with
  | zero =>
    simp only [sr2lkrtPre, Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero]
    symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu
    obtain ⟨j, hj, rfl⟩ := sr2lkrt_mem_D.1 hu
    rw [hz j hj]; exact not_lt.2 (by positivity)
  | succ s ih =>
    rw [sr2lkrtPre_succ, ih, sr2h2w_gh_eq hz hk hzm s]
    set D := sr2lkrtD z m
    rw [← card_filter_add_card_filter_not
      (s := D.filter (· < (((s + 1) * W : ℕ) : ℤ))) (fun u => u < ((s * W : ℕ) : ℤ)),
      filter_filter, filter_filter]
    have hle : ((s * W : ℕ) : ℤ) ≤ (((s + 1) * W : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right W (Nat.le_succ s)
    congr 2
    · refine filter_congr fun u _ => ?_
      constructor
      · intro h; exact ⟨lt_of_lt_of_le h hle, h⟩
      · exact fun h => h.2
    · refine filter_congr fun u _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, not_lt.2 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨not_lt.1 h2, h1⟩

end grp

/-! ## The sorted rows -/

/-- Slot (word 0) of row `i`. -/
def sr2h2wSl (S : List (List ℤ)) (i : ℕ) : ℕ := ((S.getD i []).getD 0 0).toNat

/-- Key (word 3) of row `i`. -/
def sr2h2wKk (S : List (List ℤ)) (i : ℕ) : ℕ := ((S.getD i []).getD 3 0).toNat

section rows

variable {J W : ℕ} {S : List (List ℤ)} (hok : ∀ x ∈ S, Sr2h2wRowOK J W x)
include hok

theorem sr2h2w_row_facts {i : ℕ} (hi : i < S.length) :
    (S.getD i []).getD 0 0 = sr2h2wSl S i ∧
      (S.getD i []).getD 1 0 = ((sr2h2wSl S i % J : ℕ) : ℤ) ∧
      (S.getD i []).getD 3 0 = sr2h2wKk S i ∧ sr2h2wKk S i < W ∧
      sr2h2wSZ W S i = ((sr2h2wSl S i * W + sr2h2wKk S i : ℕ) : ℤ) := by
  obtain ⟨s, k, t, hx, hk, -⟩ := hok _ (List.getElem_mem hi)
  have e : S.getD i [] = [(s : ℤ), ((s % J : ℕ) : ℤ), 0, (k : ℤ)] ++ t := by
    rw [List.getD_eq_getElem _ _ hi]; exact hx
  have es : sr2h2wSl S i = s := by unfold sr2h2wSl; rw [e]; simp
  have ek : sr2h2wKk S i = k := by unfold sr2h2wKk; rw [e]; simp
  rw [es, ek]
  refine ⟨by rw [e]; simp, by rw [e]; simp, by rw [e]; simp, hk, ?_⟩
  unfold sr2h2wSZ sr2lkrtZ; rw [e]; simp

theorem sr2h2w_z_eq : ∀ i < S.length,
    sr2h2wSZ W S i = ((sr2h2wSl S i * W + sr2h2wKk S i : ℕ) : ℤ) :=
  fun _ hi => (sr2h2w_row_facts hok hi).2.2.2.2

theorem sr2h2w_kk_lt : ∀ i < S.length, sr2h2wKk S i < W :=
  fun _ hi => (sr2h2w_row_facts hok hi).2.2.2.1

end rows

section eside

variable {w J : ℕ} {S : List (List ℤ)}
  (hzm : Sr2lkrtMono (sr2h2wSZ (2 ^ w) S) S.length)
  (hok : ∀ x ∈ S, Sr2h2wRowOK J (2 ^ w) x)
include hzm hok

/-- **Keys and group offsets** from the group pass. -/
theorem sr2h2w_keys {μ : ℕ → ℤ} {KEYS GOFF : ℕ}
    (hK : ∀ i < S.length, sr2lkrtSt (sr2h2wSl S) (sr2h2wKk S) i →
      μ (KEYS + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = sr2h2wKk S i ∧
      μ (GOFF + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = i)
    (hGm : μ (GOFF + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) S.length) = S.length) :
    sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) S.length =
        (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card ∧
      (∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card,
        μ (KEYS + g) = ((sr2h2rED w S.length (sr2h2wSZ (2 ^ w) S) g).val : ℤ)) ∧
      ∀ g ≤ (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card,
        μ (GOFF + g) = (sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) g : ℤ) := by
  have hz := sr2h2w_z_eq hok
  have hk := sr2h2w_kk_lt hok
  obtain ⟨hc, hg⟩ := sr2lkrt_groups hzm _ (sr2h2w_st_iff hz hk)
    (fun i => (sr2h2wKk S i : ℤ)) (fun g => μ (KEYS + g)) (fun g => μ (GOFF + g)) hK hGm
  refine ⟨hc, fun g hgc => ?_, fun g hgc => ?_⟩
  · obtain ⟨⟨i, hi, hzi, hKi⟩, -⟩ := hg g hgc
    rw [hKi]
    unfold sr2h2rED
    rw [ZMod.val_natCast, ← hzi, hz i hi, Int.toNat_natCast, Nat.mod_mod,
      (sr2h2w_divmod (s := sr2h2wSl S i) (hk i hi)).2]
  · rcases Nat.lt_or_eq_of_le hgc with hgc | rfl
    · rw [(hg g hgc).2.1]; unfold sr2h2rPreO; rw [if_pos hgc]
    · have := hGm; unfold sr2lkrtGc at this; rw [hc] at this; rw [this]; unfold sr2h2rPreO
      rw [if_neg (lt_irrefl _)]

/-- **The column of a group**: word 1 of its first record. -/
theorem sr2h2w_ei {μ : ℕ → ℤ} {REC GOFF : ℕ}
    (hseg : ∀ i < S.length, μ (REC + 1 + 8 * i) = (S.getD i []).getD 1 0)
    (hK : ∀ i < S.length, sr2lkrtSt (sr2h2wSl S) (sr2h2wKk S) i →
      μ (GOFF + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = i)
    (hGm : μ (GOFF + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) S.length) = S.length)
    (hgo : ∀ g ≤ (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card,
        μ (GOFF + g) = (sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) g : ℤ)) :
    ∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card,
      μ (REC + 1 + 8 * sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) g) =
        ((((sr2lkrtZl (sr2h2wSZ (2 ^ w) S) S.length g).toNat / 2 ^ w) % J : ℕ) : ℤ) := by
  have hz := sr2h2w_z_eq hok
  have hk := sr2h2w_kk_lt hok
  have hc := sr2lkrt_cnt_eq hzm _ (sr2h2w_st_iff hz hk) S.length le_rfl
  obtain ⟨-, hg⟩ := sr2lkrt_groups hzm _ (sr2h2w_st_iff hz hk)
    (fun i => (S.getD i []).getD 1 0)
    (fun g => μ (REC + 1 + 8 * sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) g)) (fun g => μ (GOFF + g))
    (fun i hi hs => by
      have e := hK i hi hs
      have hle : sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i ≤ (sr2lkrtD (sr2h2wSZ (2 ^ w) S) S.length).card := by
        rw [← hc]; exact sr2lkrt_gc_mono hi.le
      have e2 := hgo _ hle
      rw [e] at e2
      have e3 : sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) (sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = i := by
        exact_mod_cast e2.symm
      refine ⟨?_, e⟩
      show μ (REC + 1 + 8 * sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S)
        (sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i)) = _
      rw [e3, hseg i hi]) hGm
  intro g hgc
  obtain ⟨⟨i, hi, hzi, hKi⟩, -⟩ := hg g hgc
  rw [show μ (REC + 1 + 8 * sr2h2rPreO S.length (sr2h2wSZ (2 ^ w) S) g) =
    (S.getD i []).getD 1 0 from hKi,
    (sr2h2w_row_facts hok hi).2.1]
  rw [← hzi, hz i hi, Int.toNat_natCast, (sr2h2w_divmod (s := sr2h2wSl S i) (hk i hi)).1]

/-- **Slot offsets**: the prefix sums of the slot counts. -/
theorem sr2h2w_coff (c : ℕ) :
    sr2lkrtPre (fun s => sr2lkrtGh (sr2h2wSl S) (sr2h2wKk S) s S.length) c =
      sr2h2rCOff w S.length (sr2h2wSZ (2 ^ w) S) c := by
  rw [sr2h2w_pre_gh (sr2h2w_z_eq hok) (sr2h2w_kk_lt hok) hzm]
  rfl

end eside

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B top: the body (`ModSr2Hub2PlanQCoreBTopCode`)

Prefix `sr2h2qcbd`. Args `[TC, nPools, POOL_IN, BASE, RA]`; locals
`5 n, 6 L_OFF, 7 nSub, 8 SUB, 9 LAY, 10 MT, 11 FR, 12 nd, 13 rad, 14 SC, 15 junk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 14 dummy words of the greedy's first block. -/
def sr2h2qcbdZeros : List Expr := List.replicate 14 (k 0)

/-- **The stage body.** -/
def sr2h2qcbdBody (iLay iMass iSel : ℕ) : Stmt :=
  .set 5 (M (v 0 +' k 7)) ;;
  .set 6 (M (v 0 +' k 16)) ;;
  .set 7 (M (v 3 +' k 5)) ;;
  .set 8 (M (v 3 +' k 6)) ;;
  .set 9 (v 4 +' k 1) ;;
  .call iLay [v 5, v 7, v 9] 10 ;;
  .call iMass [v 5, v 7, v 5, v 5, v 6, v 8, v 9, v 10] 11 ;;
  .set 12 (M (v 9 +' k 16)) ;;
  .set 13 (M (v 9 +' k 17)) ;;
  .store (v 4) (v 11) ;;
  .set 14 (v 11 +' v 12) ;;
  .call iSel (sr2h2qcbdZeros ++ [v 12, v 13, v 11, v 14, v 9, v 10]) 15 ;;
  .set 0 (v 14)

/-- **The estimator adapter**: args `[14 dummies, len, FR, SC, LAY, MT]`; calls the potential
procedure with `[len, FR, LAY, MT, SC]`. -/
def sr2h2qcbdAdapter (iPe : ℕ) : Stmt :=
  .call iPe [v 14, v 15, v 17, v 18, v 16] 19 ;; .set 0 (v 19)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **S1b-2** from `sr2bd2_phase`, `sr2bd2_gcsr`, `sr2bd2_dem` (`ModSr2BandRound2Stubs`). -/
theorem sr2bd_round_of_cap_done : stub_pi% @sr2bd_round_of_cap.stmt :=
  fun har _ hset hF h => sr2bd2_round_of_parts har hset hF sr2bd2_phase_done sr2bd2_gcsr_done sr2bd2_dem_done h
end APSPResearch.Modular.SharedRows

end
end

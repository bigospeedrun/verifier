module

public import Submission.M129
public import Submission.M13
public import Submission.M131
public import Submission.M132
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M138
public import Submission.M141
public import Submission.M142
public import Submission.M143
public import Submission.M144
public import Submission.M145
public import Submission.M147
public import Submission.M15
public meta import Submission.M3
public import Submission.M50
public import Submission.M72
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
# `sr2lnkra_ed_done`: the call semantics bundle at the instance (`ModSr2LayNestedKindRamEdDn18j`)

Prefix `sr2lnkreDn18`. Agent EB2. `sr2lnkreDn18_SM`: `Sr2lnkreCallSem` at the instance with `FI := sr2lnkrpdFI L nc`,
`wm := sr2lnkreWm L nc`, `Wn := sr2lnkreDn18WnC L nc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section SM

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

set_option maxHeartbeats 4000000 in
theorem sr2lnkreDn18_SM {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {t Kc nT nF nB Wn PA nPv : ℕ} {ks dg pool : ℕ → ℕ} {FTl OTl : List ℕ} {PB D REC SIDE EX cap : ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hWn : Wn = sr2lnkreDn18WnC L nc)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hnPv : nPv = (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (hpool : ∀ j (hj : j < numJ), pool j = (π ⟨j, hj⟩).val)
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g)
    (hOTl : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g)
    (hBZ : ∀ c a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX (1 + L.nb) cap c a)
    (hom : Sr2lnkxOmOK L nc om) :
    Sr2lnkreCallSem hk hL nc om η N es inst π rd φ (sr2lnkrpdFI L nc) t Kc ks nT nF nB Wn (sr2lnkreWm L nc) PA
      nPv dg pool FTl OTl PB D REC SIDE EX cap := by
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om g
  refine ⟨ht, hKc, hks, hnT, hnF, hnB, ?_, hPA, hnPv, hdg, hpool, hFTl, hOTl, ?_, hZ, ?_, ?_, ?_, hBZ⟩
  · rw [hWn, sr2lnkreDn18_nktW_eq hk hL nc om η N es]
  · exact {
      G := sr2lnkre_G nc η N es
      nT := rfl
      nF := rfl
      nI := rfl
      wT := fun g hg q hq => by rw [sr2lnkreFT_w L nc hg hq]; rfl
      wF := fun g hg q hq => by rw [sr2lnkreFF_w L nc hg hq]; rfl
      wI := fun g hg q hq => by rw [sr2lnkrpdFI_w L nc hg hq]; rfl
      ks := fun _ _ => rfl
      mT := fun y hy => sr2lnkreFT_le nc hy
      mF := fun y hy => sr2lnkreFF_le nc hy
      mI := fun y hy => sr2lnkrpdFI_le L nc hy }
  · intro g
    show (sr2lnksPos L nc g).b ≤ (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f
    omega
  · intro g
    show (sr2lnksPos L nc g).oi ≤ (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of
    omega
  · exact sr2lnkte_two_inst L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hom hZ
      (sr2lnksT L nc η N es) φ

end SM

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
# Nested kind RAM, wEdges package: the concrete layout (`ModSr2LayNestedKindRamEdDn17a`)

Prefix `sr2lnkre` (new names `sr2lnkreEA`, files Dn17a, Dn17b, ...). Agent EA.

## CHANGES to existing files (backups in /tmp/eabak)
1. `sr2lnkreZs` no longer contains the address atoms `FR`, `DW` (they depend on the arbitrary `EDG`); `Sr2lnkreCallNum` has
   `hZM : 128 * Zs + FR ≤ M` and the new field `hZD : 128 * Zs + DW ≤ M` (`Zb = 128 * Zs`). Dn14c has `sr2lnkre_Zb_unfold`
   (with `+ FR`) and `sr2lnkre_ZbD_unfold` (with `+ DW`). `Sr2lnkreCallLay` likewise.
2. `Sr2lnkrtEdRdH.hVR / hVA` (Dn3): `max FR DW + ...` instead of `FR + DW + ...` (new copies `sr2lnkrtEdX_dFm / _Rm / _Am` in Dn17XD/XR/XA).
3. `hJ4 : 6 * Λ.G ≤ J` instead of `6 * Λ.G + 4 ≤ J` (the table `sr2lnkrfMeta` has exactly `6 G` sections, so `HT` forces `J ≤ 6 G`);
   copies `sr2lnkrtTuNx_tBw / _eBw / Wd_t0w / ...` in Dn17XT; `sr2lnkreTvZ_le_Zs` takes `(hJ4 : 6 Λ.G ≤ J) (hG : 1 ≤ Λ.G) (hWn)`.
4. `sr2lnkreCallNum_inst` (Dn16b): `hWn : 1 ≤ Wn` (the package program uses `Wn = sr2lnkreWn3 L nc`, not `nktW`).

## THE LAYOUT (all `ℕ`; inputs `EDG bnd np D nb nT nB nF PA Wn3 numR numJ`, `D = sr2lnkreD L nc om`, `nb = L.nb`)
`cap = numR*numJ*nT`, `k = cap + 1`, `fr = EDG + bnd + np`, `PB = EDG`, `C = EDG + D`, `TT = EDG + D + 19`,
`DW = TT + 2 nT`, `DL = DW + 3 nB`, `P = EDG + bnd`, `REC = fr + 16`, `GS = REC + 8k`, `WS = REC + 8k + k`,
`SIDE = REC + 8k + k + 8k`, `EX = SIDE + k*(1+nb)`, `w = 1 + nb`, `B = PA*nF*2^(Wn3*nB)`.
These are literally the arguments of `sr2lnkre_assemble` (Dn11g). Zone facts: `sr2lnkreEA_zones`.
NUMERICS: `J = 6 nb`, `HT = sr2lnkre_XTB`, `Rm = sr2lnkreTbR`, `wm = wmV = wf = wm0 = wm1 = we0 = we1 = wy = sr2lnkreWm`,
`Wn = sr2lnkreWn3`, `Wm = TbW + 2^wm + 1`, `X = sr2lnkrfdPkX * N^K0`, `Dm = X * 2^wm`, `M = lim.space`.
NEED: `sr2lnkreNeed nb (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η)` with `sr2lnkreEAK0 = K0 + 3 Ka + 2`.
-/

namespace APSPResearch.Modular.SharedRows

section Layout

/-- The record capacity. -/
def sr2lnkreEAcap (numR numJ nT : ℕ) : ℕ := numR * numJ * nT
/-- The start of the free zone (`P + np`). -/
def sr2lnkreEAfr (EDG bnd np : ℕ) : ℕ := EDG + bnd + np
def sr2lnkreEAREC (EDG bnd np : ℕ) : ℕ := EDG + bnd + (np + 16)
def sr2lnkreEAGS (EDG bnd np cap : ℕ) : ℕ := sr2lnkreEAREC EDG bnd np + 8 * (cap + 1)
def sr2lnkreEAWS (EDG bnd np cap : ℕ) : ℕ := sr2lnkreEAGS EDG bnd np cap + (cap + 1)
def sr2lnkreEASIDE (EDG bnd np cap : ℕ) : ℕ := sr2lnkreEAWS EDG bnd np cap + 8 * (cap + 1)
def sr2lnkreEAEX (EDG bnd np cap nb : ℕ) : ℕ := sr2lnkreEASIDE EDG bnd np cap + (cap + 1) * (1 + nb)
def sr2lnkreEATT (EDG D : ℕ) : ℕ := EDG + (D + 19)
def sr2lnkreEADW (EDG D nT : ℕ) : ℕ := sr2lnkreEATT EDG D + 2 * nT
def sr2lnkreEADL (EDG D nT nB : ℕ) : ℕ := sr2lnkreEADW EDG D nT + 3 * nB
/-- The key base `B`. -/
def sr2lnkreEAB (PA nF Wn3 nB : ℕ) : ℕ := PA * nF * 2 ^ (Wn3 * nB)

/-- **The zone arithmetic.** From the cells bound `fr + (39 + nb) (cap + 1) ≤ space` and `D + 19 + 2 nT + 3 nB + 8 ≤ bnd`:
the record zones `[REC, SIDE)`, `[SIDE, EX)`, `[EX, EX + 4k)` fit below `space`, the context / table / staging zone `[EDG, EDG+D+19+2nT+3nB+8)`
lies below `P`, and everything is in the order `PB < ... < P ≤ fr < REC`. -/
theorem sr2lnkreEA_zones {EDG bnd np D nT nB nb space cap : ℕ}
    (hcells : sr2lnkreEAfr EDG bnd np + ((39 + nb) + (39 + nb) * cap) ≤ space)
    (hbnd : D + 19 + 2 * nT + 3 * nB + 8 ≤ bnd) :
    sr2lnkreEAREC EDG bnd np + 8 * (cap + 1) ≤ sr2lnkreEASIDE EDG bnd np cap ∧
    sr2lnkreEASIDE EDG bnd np cap + (cap + 1) * (1 + nb) ≤ sr2lnkreEAEX EDG bnd np cap nb ∧
    sr2lnkreEAEX EDG bnd np cap nb + 4 * (cap + 1) ≤ space ∧
    sr2lnkreEADL EDG D nT nB + 8 ≤ EDG + bnd ∧ EDG + bnd + np + 16 ≤ sr2lnkreEAREC EDG bnd np + 16 ∧
    sr2lnkreEAfr EDG bnd np + 16 ≤ sr2lnkreEAREC EDG bnd np ∧
    sr2lnkreEAGS EDG bnd np cap + (cap + 1) ≤ sr2lnkreEAWS EDG bnd np cap + 8 * (cap + 1) ∧
    sr2lnkreEASIDE EDG bnd np cap ≤ space ∧ sr2lnkreEAREC EDG bnd np ≤ space := by
  have e1 : (39 + nb) + (39 + nb) * cap = 39 * (cap + 1) + (cap + 1) * nb := by ring
  have e2 : (cap + 1) * (1 + nb) = (cap + 1) + (cap + 1) * nb := by ring
  rw [e1] at hcells
  rw [e2]
  unfold sr2lnkreEAfr at hcells
  unfold sr2lnkreEAEX sr2lnkreEASIDE sr2lnkreEAWS sr2lnkreEAGS sr2lnkreEAREC sr2lnkreEADL sr2lnkreEADW
    sr2lnkreEATT sr2lnkreEAfr
  generalize (cap + 1) * nb = kn at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Layout

section Exponents

/-- The package exponent of the polynomial need: `nT nF PA nB ≤ N^K0e`. -/
noncomputable def sr2lnkreEAK0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkreK0 L nc η + 3 * sr2lnkrfdPkKa L nc η + 2

theorem sr2lnkreEAK0_ge (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : sr2lnkreK0 L nc η ≤ sr2lnkreEAK0 L nc η := by
  unfold sr2lnkreEAK0; omega

/-- The Ed-specific constants of the instance (table sums, list lengths, widths); package `N0` must satisfy `sr2lnkreEACst ≤ N`. -/
noncomputable def sr2lnkreEACst (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : ℕ :=
  sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om + sr2lnkreTbR L nc + L.np + 2 ^ sr2lnkreWm L nc + sr2lnkreWm L nc +
    2 ^ sr2lnkreWn3 L nc + sr2lnkreWn3 L nc + 7 * L.nb + (sr2lnkreHY L nc).length + (sr2lnkreWF L nc).length +
    (sr2lnkreWO L nc).length + (sr2lnkreWE0 L nc).length + (sr2lnkreWE1 L nc).length + (sr2lnkreFV L nc).wl.length +
    (sr2lnkreFA L nc).wl.length + (sr2lnkreFT L nc).wl.length + (sr2lnkreFF L nc).wl.length


/-- `E0`: every atom of `sr2lnkreZs` is `≤ 4 N^E0`; then `128 Zs ≤ polyBound` since `E0 + 8 ≤ 6 K0e + 3 Kw + 2`. -/
noncomputable def sr2lnkreEAE0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  17 * sr2lnkrfdPkKa L nc η + 6 * sr2lnkreK0 L nc η + 3 * sr2lnkreKw L nc η + 2

theorem sr2lnkreEAE0_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    sr2lnkreEAE0 L nc η + 8 ≤ 6 * sr2lnkreEAK0 L nc η + 3 * sr2lnkreKw L nc η + 2 := by
  unfold sr2lnkreEAE0 sr2lnkreEAK0; omega

end Exponents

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
# `sr2lnkra_ed_done`: the instance profile (`ModSr2LayNestedKindRamEdDn10b`)

Prefix `sr2lnkre`. `sr2lnkre_Sc_inst`: the scalar profile `Sr2lnkreSc` at `L0 = K1 (log₂ N + 1)` for the
instance values (`t = sr2lnksT`, `Kc = Γ.Kc`, `nB = Z.nBlk t`, `X = sr2lnkrpd2X`, radix families
`sr2lnkreFV/FA/FT/FF`), from numeric bounds on the program constants.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The radix products of the families are the instance sizes. -/
theorem sr2lnkre_prod_FA :
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod =
    (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) := by
  rw [(sr2lnkre_FA_H hk hL nc om η N es).bsA]; rfl

theorem sr2lnkre_prod_FV :
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod =
    (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) := by
  rw [sr2lnkretx_fam_bs (w := (sr2lnkreΓ hk hL nc om η N es).wV) (fun _ _ => rfl)
    (fun g hg q hq => sr2lnkre_FV_w hk hL nc om η N es g hg q hq), sr2lnkre_G nc η N es]
  rfl

/-- The profile constant. -/
noncomputable def sr2lnkreK1 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (K0 : ℕ) : ℕ :=
  K0 + sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) + sr2lnkvKt L η + L.nb * sr2lnkB L +
    2 * sr2lnkvKt L η * sr2lnkwC L nc + 1

theorem sr2lnkre_log_pow {N k : ℕ} (hN : 1 ≤ N) :
    Nat.log2 (N ^ k) ≤ k * (Nat.log2 N + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; decide
  have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have h2 : N ^ k < (2 ^ (Nat.log2 N + 1)) ^ k := Nat.pow_lt_pow_left h1 (by omega)
  rw [← pow_mul] at h2
  have := (Nat.log2_lt (n := N ^ k) (k := (Nat.log2 N + 1) * k) (by positivity)).2 h2
  nlinarith

theorem sr2lnkre_log_mono {x y : ℕ} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hy : y ≠ 0 := by omega
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

variable {nc}

/-- **Instance bounds** (`t`, `Kc`, sizes), from the domain only. -/
theorem sr2lnkre_inst_bds (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) ∧
    (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  exact ⟨htl, sr2lnkw_Kc_le L _ nc _ η N es om hks⟩

/-- **The constants of the program** are `≤ K0`. -/
structure Sr2lnkreCs (K0 : ℕ) (L : Sr2LaySpec) (nc : ℕ) (Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ)
    (wm wmV wf wm0 wm1 we0 we1 wy Rm Wn : ℕ) : Prop where
  tab : Tab.length ≤ K0
  mta : Meta.length ≤ K0
  wf' : WF.length ≤ K0
  wo : WO.length ≤ K0
  hy : HY.length ≤ K0
  w0 : WM0.length ≤ K0
  w1 : WM1.length ≤ K0
  e0 : WE0.length ≤ K0
  e1 : WE1.length ≤ K0
  ftl : FTl.length ≤ K0
  otl : OTl.length ≤ K0
  nkV : (sr2lnkreFV L nc).nk ≤ K0
  nkA : (sr2lnkreFA L nc).nk ≤ K0
  nkT : (sr2lnkreFT L nc).nk ≤ K0
  nkF : (sr2lnkreFF L nc).nk ≤ K0
  lV : (sr2lnkreFV L nc).wl.length ≤ K0
  lA : (sr2lnkreFA L nc).wl.length ≤ K0
  lT : (sr2lnkreFT L nc).wl.length ≤ K0
  lF : (sr2lnkreFF L nc).wl.length ≤ K0
  G : (sr2lnkreΛ L).G ≤ K0
  wm' : wm ≤ K0
  p2wm : 2 ^ wm ≤ K0
  wmV' : wmV ≤ K0
  wf'' : wf ≤ K0
  wm0' : wm0 ≤ K0
  wm1' : wm1 ≤ K0
  we0' : we0 ≤ K0
  we1' : we1 ≤ K0
  wy' : wy ≤ K0
  Rm' : Rm ≤ K0
  Wn' : Wn ≤ K0

set_option maxHeartbeats 4000000 in
/-- **The scalar profile of the instance** at `L0 = K1 (log₂ N + 1)`. -/
theorem sr2lnkre_Sc_inst (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn K0 : ℕ}
    {X : ℕ} (hXge : sr2lnkrpd2X L nc η N ≤ X)
    (hXlog : Nat.log2 X ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hWD : Nat.log2 (Wm + Dm) ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hDm : Nat.log2 Dm ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (C : Sr2lnkreCs K0 L nc Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl wm wmV wf wm0 wm1 we0 we1 wy Rm Wn) :
    Sr2lnkreSc (sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1)) Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
      (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))  X
      wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn := by
  obtain ⟨ht, hKc⟩ := sr2lnkre_inst_bds hk hL om hnc hη hN hdom
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  obtain ⟨dT, dF, dA⟩ := sr2lnkre_dims_nat hk hL hnc om hη hN hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  set a := Nat.log2 N + 1 with ha
  set K1 := sr2lnkreK1 L nc η K0 with hK1
  have ha1 : 1 ≤ a := by omega
  have hc : ∀ x, x ≤ K0 → x ≤ K1 * a := fun x hx => by
    have : K0 ≤ K1 := by rw [hK1]; unfold sr2lnkreK1; omega
    nlinarith
  have hX : Nat.log2 (sr2lnkrpd2X L nc η N) ≤ K1 * a := by
    refine (sr2lnkre_log_pow (k := 2 * sr2lnkvKt L η * sr2lnkwC L nc) (by omega)).trans ?_
    have : 2 * sr2lnkvKt L η * sr2lnkwC L nc ≤ K1 := by rw [hK1]; unfold sr2lnkreK1; omega
    exact Nat.mul_le_mul_right _ this
  have hpX : ∀ y, y ≤ sr2lnkrpd2X L nc η N → Nat.log2 y ≤ K1 * a :=
    fun y hy => (sr2lnkre_log_mono hy).trans hX
  have hPV : (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N :=
    (sr2lnkw_PV_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks _).trans
      (sr2lnkw_two_pow_le hN2 ht _)
  have hKt : sr2lnkvKt L η * a ≤ K1 * a := Nat.mul_le_mul_right _ (by rw [hK1]; unfold sr2lnkreK1; omega)
  have hnB : (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ K1 * a := by
    unfold Sr2lnkdSplit.nBlk
    rw [← sr2lnkre_G nc η N es]
    show _ * L.nb * _ ≤ _
    have h1 : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc ≤
        (sr2lnkvKt L η * a) * L.nb * (L.nb * sr2lnkB L) :=
      Nat.mul_le_mul (Nat.mul_le_mul ht le_rfl) hKc
    have h2 : sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤ K1 := by
      rw [hK1]; unfold sr2lnkreK1; omega
    calc _ ≤ _ := h1
      _ = (sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) * a := by ring
      _ ≤ K1 * a := Nat.mul_le_mul_right _ h2
  have h11 : 1 ≤ K1 := by rw [hK1]; unfold sr2lnkreK1; omega
  refine ⟨by nlinarith, hc _ C.tab, hc _ C.mta, hc _ C.wf', hc _ C.wo, hc _ C.hy, hc _ C.w0,
    hc _ C.w1, hc _ C.e0, hc _ C.e1, hc _ C.ftl, hc _ C.otl, hc _ C.nkV, hc _ C.nkA, hc _ C.nkT, hc _ C.nkF,
    hc _ C.lV, hc _ C.lA, hc _ C.lT, hc _ C.lF, hc _ C.G, ht.trans hKt, ?_, hnB, hXlog, hc _ C.wm', hc _ C.p2wm,
    hc _ C.wmV', hc _ C.wf'', hc _ C.wm0', hc _ C.wm1', hc _ C.we0', hc _ C.we1', hc _ C.wy', hWD,
    hDm, hc _ C.Rm', hc _ C.Wn', ?_, ?_, ?_, ?_⟩
  · exact hKc.trans (by
      have : L.nb * sr2lnkB L ≤ K1 := by rw [hK1]; unfold sr2lnkreK1; omega
      nlinarith)
  · rw [sr2lnkre_prod_FV hk hL nc om η N es]; exact hpX _ hPV
  · rw [sr2lnkre_prod_FA hk hL nc om η N es]; exact hpX _ dA
  · rw [← sr2lnkre_nTag_prod hk hL nc om η N es]; exact hpX _ dT
  · rw [← sr2lnkre_nFam_prod hk hL nc om η N es]; exact hpX _ dF

end Inst

/-- `log₂ N + 1 ≤ 2 (ln N + 1)`. -/
theorem sr2lnkre_log2_le {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 2 * (Real.log N + 1) := by
  have h1 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
  have h2 : (0 : ℝ) < 2 ^ Nat.log2 N := by positivity
  have h3 : Real.log ((2 : ℝ) ^ Nat.log2 N) ≤ Real.log N :=
    Real.log_le_log h2 (by exact_mod_cast h1)
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith

/-- **From `L0 = K1 (log₂ N + 1)` to the natural logarithm.** -/
theorem sr2lnkre_poly_real {K1 c m N x : ℕ} (hN : 1 ≤ N)
    (h : x ≤ c * (K1 * (Nat.log2 N + 1)) ^ m) :
    (x : ℝ) ≤ ((c * (2 * K1) ^ m : ℕ) : ℝ) * (Real.log N + 1) ^ m := by
  have h0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h1 := sr2lnkre_log2_le hN
  have h2 : ((K1 * (Nat.log2 N + 1) : ℕ) : ℝ) ≤ (2 * K1 : ℕ) * (Real.log N + 1) := by
    push_cast at h1 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) K1]
  have h3 : (x : ℝ) ≤ (c : ℝ) * ((K1 * (Nat.log2 N + 1) : ℕ) : ℝ) ^ m := by
    exact_mod_cast h
  calc (x : ℝ) ≤ (c : ℝ) * ((K1 * (Nat.log2 N + 1) : ℕ) : ℝ) ^ m := h3
    _ ≤ (c : ℝ) * (((2 * K1 : ℕ) : ℝ) * (Real.log N + 1)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) (Nat.cast_nonneg _)
    _ = _ := by push_cast; rw [mul_pow, mul_pow]; ring

section Times

set_option maxHeartbeats 4000000 in
/-- **Generic form**: from the profile at `L0 = K1 (log₂ N + 1)`, the three helper times are
`≤ cq Lg^14` (`Lg = ln N + 1`, `cq = 10^13 (2 K1)^14`); `TT1` with the factor `nT + 1`. -/
theorem sr2lnkre_times_gen {L0 K1 N nT w : ℕ} {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks : ℕ → ℕ}
    {nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn PA : ℕ}
    (S : Sr2lnkreSc L0 Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl FV FA FT FF Λ t Kc ks nB X wm wmV wf wm0 wm1
      we0 we1 wy Wm Dm Rm Wn)
    (hL0 : L0 = K1 * (Nat.log2 N + 1)) (hN1 : 1 ≤ N) (hPA : Nat.log2 PA ≤ L0)
    (hnT : Nat.log2 (2 * nT) ≤ L0) (hw : 12 + w ≤ L0) :
    ((sr2lnkrePqT Tab Meta WF WO HY FV FA FT FF Λ t Kc ks nB X wm Dm Rm PA : ℕ) : ℝ) ≤
      ((10 ^ 13 * (2 * K1) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14 ∧
    ((sr2lnkrtEdRvT (12 + w) (sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm) 1080
        (sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1
          we0 we1 wy Wm Dm Rm Wn) : ℕ) : ℝ) ≤ ((10 ^ 13 * (2 * K1) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14 ∧
    ((sr2lnkrtEdRvFT (2 * nT) 180 (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT + 80) : ℕ) : ℝ) ≤
      ((nT : ℝ) + 1) * (((10 ^ 13 * (2 * K1) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14) := by
  have h1 := S.hL
  have hpoly : ∀ x : ℕ, x ≤ 10 ^ 13 * L0 ^ 14 →
      (x : ℝ) ≤ ((10 ^ 13 * (2 * K1) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14 := by
    intro x hx
    exact sr2lnkre_poly_real hN1 (by rw [hL0] at hx; exact hx)
  have h13 : L0 ^ 13 ≤ L0 ^ 14 := Nat.pow_le_pow_right h1 (by norm_num)
  have hTp := sr2lnkre_Tp_le S hPA
  have hTr := sr2lnkre_TrX_le S
  have hTr2 := sr2lnkre_Tr_le (nW := 12 + w) h1 hw (le_trans (le_of_eq (Nat.add_comm _ _)) hTr)
  have hTv := sr2lnkre_TvX_le (nT := nT) S hnT
  have hT1 := sr2lnkre_TT1_le (nT := nT) h1 (le_trans (Nat.le_add_right _ _) hTv)
  refine ⟨hpoly _ (hTp.trans (Nat.mul_le_mul (by norm_num) h13)), hpoly _ hTr2, ?_⟩
  have e1 : (nT + 1) * (10 ^ 13 * L0 ^ 13) ≤ (nT + 1) * (10 ^ 13 * L0 ^ 14) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h13)
  have e2 := hpoly (10 ^ 13 * L0 ^ 14) le_rfl
  have e3 := (hT1.trans e1)
  have e4 : ((sr2lnkrtEdRvFT (2 * nT) 180 (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT + 80) : ℕ) : ℝ) ≤ (((nT + 1) * (10 ^ 13 * L0 ^ 14) : ℕ) : ℝ) :=
    Nat.cast_le.2 e3
  refine e4.trans ?_
  rw [Nat.cast_mul]
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast e2) (by positivity)

end Times

section Inst2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ} (om : Sr2lnkxOm L nc)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The helper times of the instance are polylog**: with `K1 = sr2lnkreK1 L nc η K0`,
`cq = 10^13 (2 K1)^14`, `Lg = ln N + 1`, `Tp = sr2lnkrePqT`, `Tr = sr2lnkrtEdRvT (12 + w) TF 1080 TV`
(`TF = sr2lnkreRxTF`, `TV = sr2lnkreRxTV`), `TT1 = sr2lnkrtEdRvFT (2 nT) 180 (TvT .. + 80)`;
all `≤ cq Lg^14`, `TT1 ≤ (nT + 1) cq Lg^14`. Hypotheses: program constants `≤ K0` (`Sr2lnkreCs`), `12 + w ≤ K0`. -/
theorem sr2lnkre_times_real (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn K0 w : ℕ}
    {X : ℕ} (hXge : sr2lnkrpd2X L nc η N ≤ X)
    (hXlog : Nat.log2 X ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hWD : Nat.log2 (Wm + Dm) ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hDm : Nat.log2 Dm ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (C : Sr2lnkreCs K0 L nc Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl wm wmV wf wm0 wm1 we0 we1 wy Rm Wn)
    (hw : 12 + w ≤ K0) :
    ((sr2lnkrePqT Tab Meta WF WO HY (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))  X wm Dm Rm ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) : ℕ) : ℝ) ≤
      ((10 ^ 13 * (2 * (sr2lnkreK1 L nc η K0)) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14 ∧
    ((sr2lnkrtEdRvT (12 + w) (sr2lnkreRxTF Tab Meta (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) FTl OTl (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))  X wm wmV wf Wm Dm Rm) 1080
        (sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) FTl OTl (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))  X wm wmV wf wm0 wm1
          we0 we1 wy Wm Dm Rm Wn) : ℕ) : ℝ) ≤ ((10 ^ 13 * (2 * (sr2lnkreK1 L nc η K0)) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14 ∧
    ((sr2lnkrtEdRvFT (2 * ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))) 180 (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT ((sr2lnksT L nc η N es) * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 5) ((sr2lnksT L nc η N es) * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length wm X
          ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
        (sr2lnkrtEdStFxT ((sr2lnksT L nc η N es) * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2) ((sr2lnksT L nc η N es) * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length wm X
          ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod HY.length) ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)) + 80) : ℕ) : ℝ) ≤
      ((((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)) : ℝ) + 1) * (((10 ^ 13 * (2 * (sr2lnkreK1 L nc η K0)) ^ 14 : ℕ) : ℝ) * (Real.log N + 1) ^ 14) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have S0 := sr2lnkre_Sc_inst hk hL om hnc hη hN hdom hXge hXlog hWD hDm C
  obtain ⟨dT, dF, dA⟩ := sr2lnkre_dims_nat hk hL hnc om hη hN hdom
  have hX := S0.X'
  have hlog : ∀ y, y ≤ sr2lnkrpd2X L nc η N → Nat.log2 y ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1) :=
    fun y hy => (sr2lnkre_log_mono (hy.trans hXge)).trans hX
  have hK0 : K0 ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1) := by
    have : K0 ≤ sr2lnkreK1 L nc η K0 := by unfold sr2lnkreK1; omega
    have ha : 1 ≤ Nat.log2 N + 1 := by omega
    nlinarith
  have hnT : Nat.log2 (2 * (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)) ≤
      sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1) := by
    have hk2 : 2 * (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) ≤
        N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc + 1) := by
      calc _ ≤ N * N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) := Nat.mul_le_mul hN2 dT
        _ = _ := by ring
    refine (sr2lnkre_log_mono hk2).trans ((sr2lnkre_log_pow hN1).trans ?_)
    have : 2 * sr2lnkvKt L η * sr2lnkwC L nc + 1 ≤ sr2lnkreK1 L nc η K0 := by
      unfold sr2lnkreK1; omega
    exact Nat.mul_le_mul_right _ this
  exact sr2lnkre_times_gen S0 rfl hN1 (hlog _ dA) hnT (le_trans hw hK0)

end Inst2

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
# `sr2lnkra_ed_done`: the program constants of the package and their size bounds (`ModSr2LayNestedKindRamEdDn18e`)

Prefix `sr2lnkreDn18`. Agent EB.

* `sr2lnkreDn18K0 L nc om η`: the profile bound `K0` of `Sr2lnkreCs` for the instance constants
  (`Tab = sr2lnkrfTab`, `Meta`, `WM0 = FTl = sr2lnkreWF`, `WM1 = OTl = sr2lnkreWO`, `WE0/WE1`, `HY`, `wm = .. = sr2lnkreWm`, `Rm = TbR`, `Wn = WnC`).
* `sr2lnkreDn18_Cs`: `Sr2lnkreCs (K0) L nc ..` (all the constants are `<= K0`).
* `sr2lnkreDn18X N = sr2lnkrfdPkX * N^K0e`, `sr2lnkreDn18Dm N = X N * 2^wm` (EA's layout values) and the four size facts
  `hXge hXlog hWD hDm` of `sr2lnkreDn18_cost`, for `N >= sr2lnkreDn20Cst`, `N >= 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Consts

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- `X` of the layout. -/
noncomputable def sr2lnkreDn18X (η : ℚ) (N : ℕ) : ℕ :=
  sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η

/-- `Dm` of the layout. -/
noncomputable def sr2lnkreDn18Dm (η : ℚ) (N : ℕ) : ℕ :=
  sr2lnkreDn18X L nc η N * 2 ^ sr2lnkreWm L nc

/-- The profile bound of the constants. -/
noncomputable def sr2lnkreDn18K0 (η : ℚ) : ℕ :=
  sr2lnkreEACst L nc om + (sr2lnkrfTab L nc om).length + (sr2lnkrfMeta L nc).length +
    (sr2lnkreFV L nc).nk + (sr2lnkreFA L nc).nk + (sr2lnkreFT L nc).nk + (sr2lnkreFF L nc).nk +
    sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η + 40 + L.nb + (sr2lnkreΛ L).G

theorem sr2lnkreDn18_Cs (η : ℚ) :
    Sr2lnkreCs (sr2lnkreDn18K0 L nc om η) L nc (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
      (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreWE0 L nc)
      (sr2lnkreWE1 L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWm L nc) (sr2lnkreTbR L nc) (sr2lnkreDn18WnC L nc) := by
  have e1 := sr2lnkreDn18WnC_le L nc
  have p1 : sr2lnkreWm L nc < 2 ^ sr2lnkreWm L nc := Nat.lt_two_pow_self
  have hT1 : (sr2lnkrfTab L nc om).length ≤ sr2lnkreTbK L nc om 0 := by unfold sr2lnkreTbK; omega
  have hT2 : (sr2lnkrfMeta L nc).length ≤ sr2lnkreTbK L nc om 0 := by unfold sr2lnkreTbK; omega
  have hK : sr2lnkreEACst L nc om ≤ sr2lnkreDn18K0 L nc om η := by unfold sr2lnkreDn18K0; omega
  have hn : (sr2lnkreΛ L).G ≤ sr2lnkreDn18K0 L nc om η := by unfold sr2lnkreDn18K0; omega
  have hE : sr2lnkreTbK L nc om 0 ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE2 : (sr2lnkreWF L nc).length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE3 : (sr2lnkreWO L nc).length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE4 : (sr2lnkreHY L nc).length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE5 : (sr2lnkreWE0 L nc).length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE6 : (sr2lnkreWE1 L nc).length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE7 : (sr2lnkreFV L nc).wl.length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE8 : (sr2lnkreFA L nc).wl.length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE9 : (sr2lnkreFT L nc).wl.length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE10 : (sr2lnkreFF L nc).wl.length ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE11 : sr2lnkreTbR L nc ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE12 : 2 ^ sr2lnkreWm L nc ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hE13 : sr2lnkreWm L nc ≤ sr2lnkreEACst L nc om := by unfold sr2lnkreEACst; generalize 2 ^ sr2lnkreWm L nc = a; generalize 2 ^ sr2lnkreWn3 L nc = b; omega
  have hD : sr2lnkreDn18K0 L nc om η = sr2lnkreEACst L nc om + (sr2lnkrfTab L nc om).length + (sr2lnkrfMeta L nc).length +
    (sr2lnkreFV L nc).nk + (sr2lnkreFA L nc).nk + (sr2lnkreFT L nc).nk + (sr2lnkreFF L nc).nk +
    sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η + 40 + L.nb + (sr2lnkreΛ L).G := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Consts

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
# `sr2lnkra_ed_done`: the time `T` and the `cost` field of the package (`ModSr2LayNestedKindRamEdDn18b`)

Prefix `sr2lnkreDn18`. Agent EB.

## PUBLISHED STATEMENTS
* `sr2lnkreDn18Tp / Tr / TT1`: the helper times of the instance (the exact terms of `sr2lnkre_times_real`).
* `sr2lnkreDn18T`: the time function of the package,
  `sr2lnkreEdT .. (sr2lnkreWn3 L nc) nBlk TT1 Tp Tr L.nb` (Dn11a).
* `sr2lnkreDn18_cost`: `cost` field (for one `η`) from `Sr2lnkreCs K0 ..` at every instance (the program
  constants `<= K0`, `Wn` may depend on `(N, es)`), `12 + (1 + L.nb) <= K0`.
-/

namespace APSPResearch.Modular.SharedRows

section Cost18

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ} (om : Sr2lnkxOm L nc)

/-- The prep time `Tp` of the instance. -/
@[irreducible] noncomputable def sr2lnkreDn18Tp (Tab Meta WF WO HY : List ℕ) (X : ℕ → ℕ) (wm Dm Rm : ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2lnkrePqT Tab Meta WF WO HY (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
    (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
    ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (X N) wm Dm Rm
    ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))

/-- The receiver time `Tr` of the instance. -/
@[irreducible] noncomputable def sr2lnkreDn18Tr (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ)
    (X : ℕ → ℕ) (wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtEdRvT (12 + (1 + L.nb))
    (sr2lnkreRxTF Tab Meta (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) FTl OTl
      (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (X N) wm wmV wf Wm Dm Rm)
    1080
    (sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) FTl OTl (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      (X N) wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn)

/-- The tag fill time `TT1` of the instance. -/
@[irreducible] noncomputable def sr2lnkreDn18TT1 (HY : List ℕ) (X : ℕ → ℕ) (wm : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkreTvTT1 HY (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
    (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
    ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)) (X N) wm
    (sr2lnkreΓ hk hL nc om η N es).ks

/-- **The time function of the package.** -/
noncomputable def sr2lnkreDn18T (Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ)
    (X : ℕ → ℕ) (wm wmV wf wm0 wm1 we0 we1 wy : ℕ) (Wm Dm : ℕ → ℕ) (Rm : ℕ) (Wn : ℕ → List ℕ → ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2lnkreEdT S L hk hL nc om η N es (sr2lnkreWn3 L nc)
    ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (sr2lnkreDn18TT1 hk hL om HY X wm η N es)
    (sr2lnkreDn18Tp hk hL om Tab Meta WF WO HY X wm (Dm N) Rm η N es)
    (sr2lnkreDn18Tr hk hL om Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl X wm wmV wf wm0 wm1 we0 we1 wy (Wm N) (Dm N) Rm
      (Wn N es) η N es) L.nb

set_option maxHeartbeats 8000000 in
/-- **The `cost` field.** -/
theorem sr2lnkreDn18_cost (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 < η)
    {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {wm wmV wf wm0 wm1 we0 we1 wy Rm K0 : ℕ} {Wm Dm : ℕ → ℕ} {X : ℕ → ℕ} {Wn : ℕ → List ℕ → ℕ}
    (hXge : ∀ (N : ℕ) (es : List ℕ), 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      sr2lnkrpd2X L nc η N ≤ X N)
    (hXlog : ∀ (N : ℕ) (es : List ℕ), 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      Nat.log2 (X N) ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hWD : ∀ (N : ℕ) (es : List ℕ), 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      Nat.log2 (Wm N + Dm N) ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hDm : ∀ (N : ℕ) (es : List ℕ), 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      Nat.log2 (Dm N) ≤ sr2lnkreK1 L nc η K0 * (Nat.log2 N + 1))
    (hC : ∀ (N : ℕ) (es : List ℕ), 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      Sr2lnkreCs K0 L nc Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl wm wmV wf wm0 wm1 we0 we1 wy Rm (Wn N es))
    (hw : 12 + (1 + L.nb) ≤ K0) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lnkreDn18T hk hL om Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl X wm wmV wf wm0 wm1 we0 we1 wy Wm
          Dm Rm Wn η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lnkraE S L η N es) := by
  set c0 : ℝ := ((10 ^ 13 * (2 * (sr2lnkreK1 L nc η K0)) ^ 14 : ℕ) : ℝ) with hc0
  have hc00 : 0 ≤ c0 := Nat.cast_nonneg _
  have hCk := sr2lnkwCk_nonneg L nc η
  set Kt := sr2lnkvKt L η with hKt
  set Cw := sr2lnkreCw L nc with hCw
  clear_value c0 Kt Cw
  refine sr2lnkre_cost_gen hk hL hset hF hnc om hη (fun _ _ => sr2lnkreWn3 L nc)
    (fun N es => (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (fun N es => sr2lnkreDn18TT1 hk hL om HY X wm η N es)
    (fun N es => sr2lnkreDn18Tp hk hL om Tab Meta WF WO HY X wm (Dm N) Rm η N es)
    (fun N es => sr2lnkreDn18Tr hk hL om Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl X wm wmV wf wm0 wm1 we0 we1 wy
      (Wm N) (Dm N) Rm (Wn N es) η N es) L.nb (2 ^ (sr2lnkK L * sr2lnkBp L nc)) 14
    (2 * c0 + L.nb + 1)
    (c0 * (sr2lnkwCk L nc η + 1) + 60 * (Kt * Cw) + 1000)
    (by have := Nat.cast_nonneg (α := ℝ) L.nb; linarith)
    (by have h1 : (0 : ℝ) ≤ (Kt : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (Cw : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hc00 (add_nonneg hCk zero_le_one), mul_nonneg h1 h2]) ?_ ?_
  · intro N es hN hdom
    obtain ⟨a1, a2, -⟩ := sr2lnkre_times_real hk hL om hnc hη.le hN hdom (hXge N es hN hdom) (hXlog N es hN hdom) (hWD N es hN hdom) (hDm N es hN hdom) (hC N es hN hdom) hw
    rw [← hc0] at a1 a2
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
    have hlg : (1 : ℝ) ≤ Real.log N + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1); linarith
    have hp1 : (1 : ℝ) ≤ (Real.log N + 1) ^ 14 := one_le_pow₀ hlg
    unfold sr2lnkreDn18Tp sr2lnkreDn18Tr
    push_cast
    have := Nat.cast_nonneg (α := ℝ) L.nb
    nlinarith [a1, a2]
  · intro N es hN hdom
    obtain ⟨-, -, a3⟩ := sr2lnkre_times_real hk hL om hnc hη.le hN hdom (hXge N es hN hdom) (hXlog N es hN hdom) (hWD N es hN hdom) (hDm N es hN hdom) (hC N es hN hdom) hw
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
    rw [← hc0] at a3
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlg : (1 : ℝ) ≤ Real.log N + 1 := by
      have := Real.log_nonneg hNR; linarith
    have hp1 : (1 : ℝ) ≤ (Real.log N + 1) ^ 14 := one_le_pow₀ hlg
    obtain ⟨e1, e2, e3, e4, e5⟩ := sr2lnkre_exps hset hF hη hdom
    have hE0 : (0 : ℚ) ≤ sr2lnkraE S L η N es := le_trans e1 e3
    have hP1 : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) :=
      Real.one_le_rpow hNR (by exact_mod_cast hE0)
    set P := (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) with hP
    set Lg := Real.log N + 1 with hLg
    have hnT := sr2lnkre_nTag_pow hk hL hset hF hnc om hη hN hdom
    obtain ⟨ht, hKc⟩ := sr2lnkre_inst_bds hk hL om hnc hη.le hN hdom
    have hnB := sr2lnkre_nBlk_le hk hL nc om η N es hKc
    rw [← hKt] at ht
    have hW3 := sr2lnkre_Wn3_log (L := L) (nc := nc) ht hnB
    rw [← hCw] at hW3
    have hl2 := sr2lnkre_log2_le hN1
    have hW3r : ((sr2lnkreWn3 L nc * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
        (Kt * Cw : ℕ) * (2 * Lg) := by
      have h1 : ((sr2lnkreWn3 L nc * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
          (((Kt * Cw : ℕ)) : ℝ) * ((Nat.log2 N : ℝ) + 1) := by exact_mod_cast hW3
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      linarith
    unfold sr2lnkreDn18TT1
    set nT := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)
    have a3' : ((sr2lnkreTvTT1 HY (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
        (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc nT (X N) wm
        (sr2lnkreΓ hk hL nc om η N es).ks : ℕ) : ℝ) ≤ ((nT : ℝ) + 1) * (c0 * Lg ^ 14) := a3
    have hnT' : ((nT : ℝ) + 1) ≤ (sr2lnkwCk L nc η + 1) * P := by exact_mod_cast hnT
    push_cast at hW3r ⊢
    have hKC : (0 : ℝ) ≤ (Kt : ℝ) * Cw := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq : ((nT : ℝ) + 1) * (c0 * Lg ^ 14) ≤ (sr2lnkwCk L nc η + 1) * P * (c0 * Lg ^ 14) :=
      mul_le_mul_of_nonneg_right hnT' (mul_nonneg hc00 (pow_nonneg (by linarith) 14))
    have hLP : Lg ≤ Lg ^ 14 := by
      calc Lg = Lg ^ 1 := (pow_one _).symm
        _ ≤ Lg ^ 14 := pow_le_pow_right₀ hlg (by norm_num)
    have hLPP : Lg ^ 14 ≤ Lg ^ 14 * P := le_mul_of_one_le_right (pow_nonneg (by linarith) 14) hP1
    have hLP2 : Lg ≤ Lg ^ 14 * P := hLP.trans hLPP
    have hz : (1000 : ℝ) ≤ 1000 * (Lg ^ 14 * P) := by
      nlinarith [mul_le_mul hp1 hP1 zero_le_one (pow_nonneg (by linarith) 14 : (0:ℝ) ≤ Lg ^ 14)]
    have h30 : (30 : ℝ) * (((Kt : ℝ) * Cw) * (2 * Lg)) ≤ 60 * (Kt * Cw) * (Lg ^ 14 * P) := by
      nlinarith [mul_le_mul_of_nonneg_left hLP2 hKC]
    nlinarith [a3', hq, hW3r, h30, hz]
  
end Cost18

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
# Nested kind RAM, wEdges package: the atom sum (`ModSr2LayNestedKindRamEdDn17b`)

Prefix `sr2lnkreEA`. Agent EA. `sr2lnkreEA_Zs_le`: if every atom of `sr2lnkreZs` is `≤ Y` then `Zs ≤ 64 Y` (56 atoms, `3 nB Wn` counts 3).
-/

namespace APSPResearch.Modular.SharedRows

section Atoms

/-- **The sum of the atoms from the atom bounds** (pure arithmetic). -/
theorem sr2lnkreEA_Zs_le {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {ks : ℕ → ℕ} {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA Y : ℕ}
    (h0 : nT ≤ Y)
    (h1 : nF ≤ Y)
    (h2 : nB ≤ Y)
    (h3 : Kc ≤ Y)
    (h4 : Λ.G ≤ Y)
    (h5 : X ≤ Y)
    (h6 : numR ≤ Y)
    (h7 : numJ ≤ Y)
    (h8 : nPv ≤ Y)
    (h9 : cap ≤ Y)
    (h10 : w ≤ Y)
    (h11 : B ≤ Y)
    (h12 : pO ≤ Y)
    (h13 : Wn ≤ Y)
    (h14 : Dm ≤ Y)
    (h15 : Wm ≤ Y)
    (h16 : J ≤ Y)
    (h17 : PA ≤ Y)
    (h18 : t ≤ Y)
    (h19 : t*Λ.G ≤ Y)
    (h20 : wm ≤ Y)
    (h21 : 2^wm ≤ Y)
    (h22 : wmV ≤ Y)
    (h23 : 2^wmV ≤ Y)
    (h24 : wf ≤ Y)
    (h25 : 2^wf ≤ Y)
    (h26 : wm0 ≤ Y)
    (h27 : 2^wm0 ≤ Y)
    (h28 : wm1 ≤ Y)
    (h29 : 2^wm1 ≤ Y)
    (h30 : we0 ≤ Y)
    (h31 : 2^we0 ≤ Y)
    (h32 : we1 ≤ Y)
    (h33 : 2^we1 ≤ Y)
    (h34 : wy ≤ Y)
    (h35 : 2^wy ≤ Y)
    (h36 : 2^Wn ≤ Y)
    (h37 : 3*nB*Wn ≤ Y)
    (h38 : 2^(3*nB*Wn) ≤ Y)
    (h39 : nB*(nT+nF) ≤ Y)
    (h40 : B*B*B ≤ Y)
    (h41 : WM0.length ≤ Y)
    (h42 : WM1.length ≤ Y)
    (h43 : WE0.length ≤ Y)
    (h44 : WE1.length ≤ Y)
    (h45 : HY.length ≤ Y)
    (h46 : FTl.length ≤ Y)
    (h47 : OTl.length ≤ Y)
    (h48 : FV.wl.length ≤ Y)
    (h49 : FA.wl.length ≤ Y)
    (h50 : FT.wl.length ≤ Y)
    (h51 : FF.wl.length ≤ Y)
    (h52 : (FV.bs Λ t Kc ks).prod ≤ Y)
    (h53 : (FA.bs Λ t Kc ks).prod ≤ Y)
    (h54 : (FT.bs Λ t Kc ks).prod ≤ Y)
    (h55 : (FF.bs Λ t Kc ks).prod ≤ Y) :
    sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1
      we0 we1 wy numR numJ nPv w cap PA ≤ 64 * Y := by
  unfold sr2lnkreZs
  generalize 3 * nB * Wn = c1 at *
  generalize t * Λ.G = c2 at *
  generalize nB * (nT + nF) = c3 at *
  generalize B * B * B = c4 at *
  generalize 2 ^ c1 = c5 at *
  omega

end Atoms

section Need

/-- `256 N^E ≤ N^(E+8)`. -/
theorem sr2lnkreEA_pow8 {N E : ℕ} (hN : 2 ≤ N) : 64 * (4 * N ^ E) ≤ N ^ (E + 8) := by
  have h : 2 ^ 8 ≤ N ^ 8 := Nat.pow_le_pow_left hN 8
  calc 64 * (4 * N ^ E) = 2 ^ 8 * N ^ E := by ring
    _ ≤ N ^ 8 * N ^ E := Nat.mul_le_mul_right _ h
    _ = N ^ (E + 8) := by ring


/-- **`hZM` and `hZD` from the need**: `fr + Zb ≤ lim.space`, hence `FR + Zb ≤ M` and `DW + Zb ≤ M` for `FR, DW ≤ fr`, `M := lim.space`. -/
theorem sr2lnkreEA_zb_fr {lim : Light.Limits} {fr dp N numR numI numJ w nb K0e Kw E0 : ℕ}
    {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR' numJ' nPv w' cap PA : ℕ}
    (hN : 2 ≤ N) (hE : E0 + 8 ≤ 6 * K0e + 3 * Kw + 2)
    (hZ : sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV
      wf wm0 wm1 we0 we1 wy numR' numJ' nPv w' cap PA ≤ 64 * (4 * N ^ E0))
    (hOk : (sr2lnkreNeed nb K0e Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) :
    fr + sr2lnkreZb WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV
      wf wm0 wm1 we0 we1 wy numR' numJ' nPv w' cap PA ≤ lim.space := by
  have hc := hOk.cells
  unfold sr2lnkreNeed sr2bd2Need at hc
  simp only at hc
  have h1 : 128 * sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X
      wm wmV wf wm0 wm1 we0 we1 wy numR' numJ' nPv w' cap PA ≤
      Light.polyBound (60 + 2 * nb) (6 * K0e + 3 * Kw + 2) [N, numR, numI, numJ, 2 ^ w] :=
    sr2lnkre_pb_ge_mul (hZ.trans (sr2lnkreEA_pow8 hN)) (by
      have := Nat.lt_two_pow_self (n := 60 + 2 * nb)
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (60 + 2 * nb) := Nat.pow_le_pow_right two_pos (by omega)) hE
  unfold sr2lnkreZb; omega

end Need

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
# `sr2lnkra_ed_done`: helper list H3 and its location lemma (`ModSr2LayNestedKindRamEdDn18m`)

Prefix `sr2lnkreDn18`. Agent EB3.
Built: Dn18m (this file: H3 `sr2lnkreDn18H`, `_at` location lemma,
`Dn18Wm`, `Dn18PT`). Dn18n (`sr2lnkreDn18_meets`) has exactly two sorries: `case hTT` and `case hPh`.
Done there: assemble call, `case hT` (time), `case hP` (contract post), size numerics, Need.Ok.mono,
and the `sr2lnkreDn20_callNum` call (HN). Dn18c now imports Dn18i (Dn11g also defines Sr2lnkrePost).
Suggest a separate lemma with layout values as
variables plus equations, X/Wn/M given explicitly.
`hZ` via `(Nat.mul_le_mul_left 128 (sr2lnkreTvZ_le_Zs ..)).trans (..HN.hZM)` hung >12 min; prove separately.
Lakefile has Dn18m, Dn18n.
.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section H3

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- **The helper list H3**: `sr2lnkreH` with index 0 replaced by the layout procedure `sr2lnkreDn18TA3Body` at the padded
`np' = np + 22 + nb` and `pO = L.np - 1`. -/
def sr2lnkreDn18H (η : ℚ) (nl hb np : ℕ) : List Stmt :=
  sr2lnkreDn18TA3Body (nl + 2) (hb + 1) (sr2lnkreD L nc om) (np + 22 + L.nb) (L.np - 1) (1 + L.nb)
    (sr2lnkreWn3 L nc) :: (sr2lnkreH L nc om η nl hb np).tail

theorem sr2lnkreDn18H_length (η : ℚ) (nl hb np : ℕ) : (sr2lnkreDn18H L nc om η nl hb np).length = 27 := by
  simp [sr2lnkreDn18H, sr2lnkreH]

/-- Locations of the helpers of H3. -/
structure Sr2lnkreDn18HAt (Q : Program) (nl hb np : ℕ) : Prop where
  hlog : Q[nl]? = some srLog2Body
  hdiv : Q[nl + 1]? = some srDivNatBody
  hpow : Q[nl + 2]? = some paPow2Body
  hTA : Q[hb]? = some (sr2lnkreDn18TA3Body (nl + 2) (hb + 1) (sr2lnkreD L nc om) (np + 22 + L.nb) (L.np - 1) (1 + L.nb)
    (sr2lnkreWn3 L nc))
  hB : Q[hb + 1]? = some (sr2lnkrtEdTopBBody (hb + 2) (hb + 6))
  hTT : Q[hb + 2]? = some (sr2lnkrtEdRvFBody (hb + 3))
  hTS : Q[hb + 3]? = some (sr2lnkrtEdRvSBody (hb + 4) (hb + 5))
  hTvA : Q[hb + 4]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdTvAE)
  hTv : Q[hb + 5]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreETv L nc))
  hP : Q[hb + 6]? = some (sr2lnkrtEdTopPBody (hb + 7) (hb + 11) (1 + L.nb))
  hR : Q[hb + 7]? = some (sr2lnkrtEdPlRBody (hb + 8))
  hJ : Q[hb + 8]? = some (sr2lnkrtEdPlJBody (hb + 9))
  hD : Q[hb + 9]? = some (sr2lnkrtEdPlDBody (hb + 15) (hb + 10))
  hX : Q[hb + 10]? = some (sr2lnkrtEdPlXBody (hb + 21))
  hTl : Q[hb + 11]? = some (sr2lnkrtEdTlBody (hb + 12) (hb + 13) (hb + 14))
  hsort : Q[hb + 12]? = some APSPResearch.Frontier.h2q3sSortBody
  hscan : Q[hb + 13]? = some (sr2lnkrtEdScProc 7 (nl + 1) (nl + 2) nl)
  hcls : Q[hb + 14]? = some (sr2lnkrtEdClProc 7 (nl + 1) (nl + 2) nl)
  hPrep : Q[hb + 15]? = some (sr2lnkrtEdRvQBody (hb + 16) (hb + 17))
  hE : Q[hb + 16]? = some (sr2lnkrexBody 4 3 (nl + 1) (nl + 2) nl sr2lnkrtEdEfE)
  hF : Q[hb + 17]? = some (sr2lnkrtEdRvFBody (hb + 18))
  hS : Q[hb + 18]? = some (sr2lnkrtEdRvSBody (hb + 19) (hb + 20))
  hA : Q[hb + 19]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdSgAE)
  hV : Q[hb + 20]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreESv L nc om))
  hRecv : Q[hb + 21]? = some (sr2lnkrtEdRvBody (hb + 24) (hb + 22))
  hFr : Q[hb + 22]? = some (sr2lnkrtEdRvFBody (hb + 23))
  hSr : Q[hb + 23]? = some (sr2lnkrtEdRvSBody (hb + 25) (hb + 26))
  hFlag : Q[hb + 24]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEFl L nc om))
  hAr : Q[hb + 25]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdRxAE)
  hVr : Q[hb + 26]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEV L nc om))


theorem sr2lnkreDn18H_at {Q : Program} {η : ℚ} {nl i hb np : ℕ} {body : Stmt}
    (h : Sr2lnkraAt Q nl i hb body (sr2lnkreDn18H L nc om η nl hb np)) : Sr2lnkreDn18HAt L nc om Q nl hb np := by
  obtain ⟨hlog, hdiv, hpow, _, hH⟩ := h
  have hl := sr2lnkreDn18H_length L nc om η nl hb np
  have g : ∀ j < 27, Q[hb + j]? = (sr2lnkreDn18H L nc om η nl hb np)[j]? := fun j hj => hH j (by omega)
  refine ⟨hlog, hdiv, hpow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 0 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 1 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 2 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 3 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 4 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 5 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 6 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 7 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 8 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 9 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 10 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 11 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 12 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 13 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 14 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 15 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 16 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 17 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 18 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 19 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 20 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 21 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 22 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 23 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 24 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 25 (by omega)
  · simpa [sr2lnkreDn18H, sr2lnkreH] using g 26 (by omega)

end H3


section PT

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ}
  (om : Sr2lnkxOm L nc)

/-- `Wm` of the layout (a function of `N` only): `TbW + 2 pkX`. -/
noncomputable def sr2lnkreDn18Wm (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N

/-- **The package time**: `sr2lnkreDn18T` at the instance constants. -/
noncomputable def sr2lnkreDn18PT (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkreDn18T hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
    (sr2lnkreHY L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc)
    (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
    (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
    (sr2lnkreWm L nc) (sr2lnkreDn18Wm L nc om η) (sr2lnkreDn18Dm L nc η) (sr2lnkreTbR L nc)
    (fun _ _ => sr2lnkreDn18WnC L nc) η N es

end PT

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
# Nested kind RAM, wEdges package: the 56 atom bounds, abstract (`ModSr2LayNestedKindRamEdDn20a`)

Prefix `sr2lnkreDn20`. Agent EA2.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkreDn20_Zs {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {ks : ℕ → ℕ} {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ}
    {N Ka K0 Kw : ℕ} (hN : 2 ≤ N)
    (hnT : nT ≤ N ^ Ka) (hnF : nF ≤ N ^ Ka) (hnB : nB ≤ N ^ Ka) (hKc : Kc ≤ N ^ Ka) (hG : Λ.G ≤ N ^ Ka)
    (ht : t ≤ N ^ Ka) (hpO : pO ≤ N)
    (hR : numR ≤ (N ^ Ka) ^ 8) (hJ : numJ ≤ (N ^ Ka) ^ 8) (hPv : nPv ≤ (N ^ Ka) ^ 8) (hPA : PA ≤ (N ^ Ka) ^ 8)
    (hX : X ≤ N ^ (8 * Ka + K0)) (hDm : Dm ≤ N ^ (9 * Ka + K0)) (hcap : cap ≤ N ^ (17 * Ka))
    (htG : t * Λ.G ≤ N ^ (2 * Ka)) (hB : B ≤ N ^ (2 * K0 + Kw)) (hWn : Wn ≤ N ^ Kw)
    (hp3 : 2 ^ (3 * nB * Wn) ≤ N ^ (3 * Kw)) (hnBW : 3 * nB * Wn ≤ 3 * N ^ (Ka + Kw))
    (hnBTF : nB * (nT + nF) ≤ 2 * N ^ (2 * Ka))
    (hw : w ≤ N) (hJN : J ≤ N) (hwm : wm ≤ N) (hpwm : 2 ^ wm ≤ N) (hpWn : 2 ^ Wn ≤ N) (hWm : Wm ≤ 3 * N ^ (8 * Ka))
    (hmV : wmV = wm) (hf : wf = wm) (hm0 : wm0 = wm) (hm1 : wm1 = wm) (he0 : we0 = wm) (he1 : we1 = wm)
    (hy : wy = wm)
    (l0 : WM0.length ≤ N) (l1 : WM1.length ≤ N) (l2 : WE0.length ≤ N) (l3 : WE1.length ≤ N) (l4 : HY.length ≤ N)
    (l5 : FTl.length ≤ N) (l6 : OTl.length ≤ N) (l7 : FV.wl.length ≤ N) (l8 : FA.wl.length ≤ N)
    (l9 : FT.wl.length ≤ N) (l10 : FF.wl.length ≤ N)
    (p0 : (FV.bs Λ t Kc ks).prod ≤ N ^ Ka) (p1 : (FA.bs Λ t Kc ks).prod ≤ N ^ Ka)
    (p2 : (FT.bs Λ t Kc ks).prod ≤ N ^ Ka) (p3 : (FF.bs Λ t Kc ks).prod ≤ N ^ Ka) :
    sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1
      we0 we1 wy numR numJ nPv w cap PA ≤ 64 * (4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2)) := by
  subst hmV hf hm0 hm1 he0 he1 hy
  have hN1 : 1 ≤ N := by omega
  have mono : ∀ {x e}, x ≤ N ^ e → e ≤ 17 * Ka + 6 * K0 + 3 * Kw + 2 → x ≤ 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) :=
    fun hx he => hx.trans ((Nat.pow_le_pow_right hN1 he).trans (by omega))
  have hNE : N ≤ N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ _ := Nat.pow_le_pow_right hN1 (by omega)
  have hOE : 1 ≤ N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := Nat.one_le_pow _ _ (by omega)
  have p8 : ∀ {x}, x ≤ (N ^ Ka) ^ 8 → x ≤ 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := by
    intro x hx
    rw [← pow_mul] at hx
    exact mono hx (by omega)
  have hB3 : B * B * B ≤ N ^ (6 * K0 + 3 * Kw) := by
    have : B * B * B ≤ N ^ (2 * K0 + Kw) * N ^ (2 * K0 + Kw) * N ^ (2 * K0 + Kw) :=
      Nat.mul_le_mul (Nat.mul_le_mul hB hB) hB
    calc B * B * B ≤ _ := this
      _ = N ^ (6 * K0 + 3 * Kw) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hnBW2 : 3 * nB * Wn ≤ 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := by
    have := Nat.pow_le_pow_right hN1 (show Ka + Kw ≤ 17 * Ka + 6 * K0 + 3 * Kw + 2 by omega)
    omega
  have hnBTF2 : nB * (nT + nF) ≤ 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := by
    have := Nat.pow_le_pow_right hN1 (show 2 * Ka ≤ 17 * Ka + 6 * K0 + 3 * Kw + 2 by omega)
    omega
  have hWm2 : Wm ≤ 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2) := by
    have := Nat.pow_le_pow_right hN1 (show 8 * Ka ≤ 17 * Ka + 6 * K0 + 3 * Kw + 2 by omega)
    omega
  refine sr2lnkreEA_Zs_le (Y := 4 * N ^ (17 * Ka + 6 * K0 + 3 * Kw + 2)) (mono hnT (by omega)) (mono hnF (by omega))
    (mono hnB (by omega)) (mono hKc (by omega)) (mono hG (by omega)) (mono hX (by omega)) (p8 hR) (p8 hJ) (p8 hPv)
    (mono hcap (by omega)) (by omega) (mono hB (by omega)) (by omega) (mono hWn (by omega))
    (mono hDm (by omega)) hWm2 (by omega) (p8 hPA) (mono ht (by omega)) (mono htG (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnBW2
    (mono hp3 (by omega)) hnBTF2 (mono hB3 (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (mono p0 (by omega))
    (mono p1 (by omega)) (mono p2 (by omega)) (mono p3 (by omega))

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
# Nested kind RAM, wEdges package: the atoms at the instance (`ModSr2LayNestedKindRamEdDn20c`)

Prefix `sr2lnkreDn20`. Agent EA2.
-/

namespace APSPResearch.Modular.SharedRows

noncomputable def sr2lnkreDn20Cst (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : ℕ :=
  sr2lnkreEACst L nc om + 39

section Atoms

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lnkreDn20_atoms (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom (es.map (srExchRate N)))
    {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA nP : ℕ}
    (hCst : sr2lnkreDn20Cst L nc om ≤ N)
    (hWM0 : WM0 = sr2lnkreWF L nc) (hWM1 : WM1 = sr2lnkreWO L nc)
    (hWE0 : WE0 = sr2lnkreWE0 L nc) (hWE1 : WE1 = sr2lnkreWE1 L nc) (hHY : HY = sr2lnkreHY L nc)
    (hFV : FV = sr2lnkreFV L nc) (hFA : FA = sr2lnkreFA L nc) (hFT : FT = sr2lnkreFT L nc)
    (hFF : FF = sr2lnkreFF L nc) (hΛ : Λ = sr2lnkreΛ L)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (ht : t = sr2lnksT L nc η N es)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hFTn : FTl.length = L.nb) (hOTn : OTl.length = L.nb)
    (hpO : pO = L.np - 1) (hJ : J = 6 * L.nb) (hw : w = 1 + L.nb)
    (hWn : Wn = sr2lnkreDn18WnC L nc) (hB : B = PA * nF * 2 ^ (sr2lnkreWn3 L nc * nB))
    (hX : X = sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η) (hDm : Dm = X * 2 ^ wm)
    (hWm : Wm = sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) (hcap : cap = numR * numJ * nT)
    (hm : wm = sr2lnkreWm L nc) (hmV : wmV = sr2lnkreWm L nc) (hf : wf = sr2lnkreWm L nc)
    (hm0 : wm0 = sr2lnkreWm L nc) (hm1 : wm1 = sr2lnkreWm L nc) (he0 : we0 = sr2lnkreWm L nc)
    (he1 : we1 = sr2lnkreWm L nc) (hy : wy = sr2lnkreWm L nc)
    (hSz : Sr2lnkrfdPkSz hk hL nc om η N es numR numJ nP nPv) :
    sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1
      we0 we1 wy numR numJ nPv w cap PA ≤ 64 * (4 * N ^ (sr2lnkreEAE0 L nc η)) := by
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hN hdom
  have hCst' := hCst
  unfold sr2lnkreDn20Cst sr2lnkreEACst at hCst'
  have hy1 := Nat.two_pow_pos (sr2lnkreWm L nc)
  have hz1 := Nat.two_pow_pos (sr2lnkreWn3 L nc)
  have hWN : sr2lnkreWn3 L nc ≤ N := by clear * - hCst' hz1 hy1; omega
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sr2lnkre_inst_bounds hk hL hnc om hη hN hdom hWN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hnb1 := hL.nb_pos
  have hKa1 : 1 ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  have hpkX : sr2lnkrfdPkX L nc η N = (N ^ sr2lnkrfdPkKa L nc η) ^ 8 := rfl
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hN hdom
  have hNE : ∀ {x e}, x ≤ N → 1 ≤ e → x ≤ N ^ e := fun hx he => hx.trans (by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ _ := Nat.pow_le_pow_right hN1 he)
  have hX' : X ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) := by
    rw [hX, hpkX, ← pow_mul, ← pow_add]; exact le_of_eq (by congr 1; ring)
  have hWnC := sr2lnkreDn18WnC_le L nc
  have hWn3 : sr2lnkreWn3 L nc = 3 * (sr2lnkreWm L nc + 1) := rfl
  have hWnb : Wn ≤ N ^ sr2lnkreKw L nc η := by rw [hWn]; exact (b6.trans' (by omega))
  have hpwm : 2 ^ wm ≤ N := by rw [hm]; omega
  have hNKa : N ≤ N ^ sr2lnkrfdPkKa L nc η := hNE le_rfl hKa1
  have hnTb : nT ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnT, ht]; exact hAt.hnT
  have hnFb : nF ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnF, ht]; exact hAt.hnF
  have hnBb : nB ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnB, ht]; exact hAt.hnB
  have htb : t ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [ht]; exact hAt.ht
  have hGb : Λ.G ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hΛ]; exact hAt.hnb
  have hnbN : 7 * L.nb ≤ N := by omega
  have hwmN : wm ≤ N := by rw [hm]; omega
  refine sr2lnkreDn20_Zs (N := N) (Ka := sr2lnkrfdPkKa L nc η) (K0 := sr2lnkreK0 L nc η) (Kw := sr2lnkreKw L nc η)
    hN2 hnTb hnFb hnBb (by rw [hKc]; exact hAt.hKc) hGb htb (by rw [hpO]; omega) hSz.hR hSz.hJ hSz.hPv ?_ hX' ?_ ?_ ?_ ?_
    hWnb ?_ ?_ ?_ (by rw [hw]; omega) (by rw [hJ]; omega) hwmN hpwm ?_ ?_ (hmV.trans hm.symm) (hf.trans hm.symm)
    (hm0.trans hm.symm) (hm1.trans hm.symm) (he0.trans hm.symm) (he1.trans hm.symm) (hy.trans hm.symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hPA, ht]; exact hSz.hPA
  · rw [hDm]
    calc X * 2 ^ wm ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) * N ^ sr2lnkrfdPkKa L nc η :=
          Nat.mul_le_mul hX' (hpwm.trans hNKa)
      _ = _ := by rw [← pow_add]; congr 1; omega
  · rw [hcap]
    calc numR * numJ * nT ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 * (N ^ sr2lnkrfdPkKa L nc η) ^ 8 * N ^ sr2lnkrfdPkKa L nc η :=
          Nat.mul_le_mul (Nat.mul_le_mul hSz.hR hSz.hJ) hnTb
      _ = N ^ (17 * sr2lnkrfdPkKa L nc η) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  · calc t * Λ.G ≤ N ^ sr2lnkrfdPkKa L nc η * N ^ sr2lnkrfdPkKa L nc η := Nat.mul_le_mul htb hGb
      _ = _ := by rw [← pow_add]; congr 1; omega
  · rw [hB]
    have hPAb : PA ≤ N ^ sr2lnkreK0 L nc η := by rw [hPA, ht]; exact b3
    have hnFb' : nF ≤ N ^ sr2lnkreK0 L nc η := by rw [hnF, ht]; exact b2
    have hnBb' : 2 ^ (sr2lnkreWn3 L nc * nB) ≤ N ^ sr2lnkreKw L nc η := by rw [hnB, ht]; exact b5
    calc PA * nF * 2 ^ (sr2lnkreWn3 L nc * nB) ≤ (N ^ sr2lnkreK0 L nc η * N ^ sr2lnkreK0 L nc η) * N ^ sr2lnkreKw L nc η :=
          Nat.mul_le_mul (Nat.mul_le_mul hPAb hnFb') hnBb'
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  · have hnBb' : 2 ^ (sr2lnkreWn3 L nc * nB) ≤ N ^ sr2lnkreKw L nc η := by rw [hnB, ht]; exact b5
    have h1 : 2 ^ (3 * nB * Wn) ≤ (2 ^ (sr2lnkreWn3 L nc * nB)) ^ 3 := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right two_pos ?_
      have : Wn ≤ sr2lnkreWn3 L nc := by rw [hWn]; omega
      nlinarith [Nat.zero_le nB]
    calc 2 ^ (3 * nB * Wn) ≤ _ := h1
      _ ≤ (N ^ sr2lnkreKw L nc η) ^ 3 := Nat.pow_le_pow_left hnBb' 3
      _ = _ := by rw [← pow_mul]; congr 1; omega
  · calc 3 * nB * Wn ≤ 3 * (N ^ sr2lnkrfdPkKa L nc η * N ^ sr2lnkreKw L nc η) := by
          have := Nat.mul_le_mul hnBb hWnb
          nlinarith
      _ = _ := by rw [← pow_add]
  · calc nB * (nT + nF) ≤ N ^ sr2lnkrfdPkKa L nc η * (N ^ sr2lnkrfdPkKa L nc η + N ^ sr2lnkrfdPkKa L nc η) :=
          Nat.mul_le_mul hnBb (Nat.add_le_add hnTb hnFb)
      _ = _ := by rw [← two_mul, ← mul_assoc, mul_comm _ 2, mul_assoc, ← pow_add]; ring_nf
  · rw [hWn]
    have h2 : 2 ^ sr2lnkreDn18WnC L nc ≤ 2 ^ sr2lnkreWn3 L nc := Nat.pow_le_pow_right two_pos (by clear * - hWnC hWn3; omega)
    clear * - h2 hCst' hy1 hz1; omega
  · have e4 : sr2lnkreTbW L nc om ≤ N := by clear * - hCst' hy1 hz1; omega
    have e5 : N ≤ N ^ (8 * sr2lnkrfdPkKa L nc η) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ _ := Nat.pow_le_pow_right hN1 (by omega)
    have e6 : sr2lnkrfdPkX L nc η N = N ^ (8 * sr2lnkrfdPkKa L nc η) := by rw [hpkX, ← pow_mul, mul_comm]
    rw [hWm, e6]; omega
  · rw [hWM0, sr2lnkreWF_length]; omega
  · rw [hWM1, sr2lnkreWO_length]; omega
  · rw [hWE0]; omega
  · rw [hWE1]; omega
  · rw [hHY]; omega
  · rw [hFTn]; omega
  · rw [hOTn]; omega
  · rw [hFV]; omega
  · rw [hFA]; omega
  · rw [hFT]; omega
  · rw [hFF]; omega
  · rw [hFV, hΛ, ht, hKc, hks]; exact hAt.fV
  · rw [hFA, hΛ, ht, hKc, hks]; exact hAt.fA
  · rw [hFT, hΛ, ht, hKc, hks]; exact hAt.fT
  · rw [hFF, hΛ, ht, hKc, hks]; exact hAt.fF

end Atoms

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
# Nested kind RAM, wEdges package: the table bound `HT` (`ModSr2LayNestedKindRamEdDn20b`)

Prefix `sr2lnkreDn20`. Agent EA2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section HT

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

theorem sr2lnkreDn20_TbK_eq (Dm : ℕ) :
    sr2lnkreTbK L nc om Dm = sr2lnkreTbK L nc om 0 + 96 * L.nb * Dm := by
  unfold sr2lnkreTbK
  have h : ∀ j ∈ Finset.range (6 * L.nb),
      (16 * (Dm + sr2lnkrfTR L nc (j / 6) (j % 6) + 2) + 3 * j + 2 + sr2lnkrfTOff L nc (j / 6) (j % 6) +
        sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6) + sr2lnkreTbW L nc om) =
      (16 * (0 + sr2lnkrfTR L nc (j / 6) (j % 6) + 2) + 3 * j + 2 + sr2lnkrfTOff L nc (j / 6) (j % 6) +
        sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6) + sr2lnkreTbW L nc om) +
      16 * Dm := fun j _ => by omega
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have : 6 * L.nb * (16 * Dm) = 96 * L.nb * Dm := by ring
  omega

/-- `x <= N^K`, `K <= k` give `fr + x <= lim.space` (from the cells of the need). -/
theorem sr2lnkreDn20_le_space {lim : Limits} {fr dp N numR numI numJ w s k K x : ℕ}
    (hOk : (sr2bd2Need s k [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) (hx : x ≤ N ^ K) (hK : K ≤ k) :
    fr + x ≤ lim.space := by
  have hc := hOk.cells
  unfold sr2bd2Need at hc
  simp only at hc
  have := sr2lnkre_pb_ge_pow (s := s) (numR := numR) (numI := numI) (numJ := numJ) (w := w) hx hK
  omega

theorem sr2lnkreDn20_TbM {lim : Limits} {fr dp N numR numI numJ w nb K0e Kw Ka K0 E0 Dm Wm : ℕ}
    (hN : 2 ≤ N) (hE : E0 + 8 ≤ 6 * K0e + 3 * Kw + 2) (hE1 : 10 * Ka + K0 ≤ E0) (hE2 : 1 ≤ E0)
    (hTb : sr2lnkreTbK L nc om 0 + Wm ≤ 3 * N ^ E0)
    (hnb : L.nb ≤ N ^ Ka) (hDm : Dm ≤ N ^ (9 * Ka + K0))
    (hOk : (sr2lnkreNeed nb K0e Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) :
    sr2lnkreTbK L nc om Dm + Wm ≤ lim.space := by
  rw [sr2lnkreDn20_TbK_eq]
  have hN1 : 1 ≤ N := by omega
  have h1 : L.nb * Dm ≤ N ^ (10 * Ka + K0) := by
    calc L.nb * Dm ≤ N ^ Ka * N ^ (9 * Ka + K0) := Nat.mul_le_mul hnb hDm
      _ = N ^ (10 * Ka + K0) := by rw [← pow_add]; congr 1; omega
  have h2 : N ^ (10 * Ka + K0) ≤ N ^ E0 := Nat.pow_le_pow_right hN1 hE1
  have h4 : sr2lnkreTbK L nc om 0 + 96 * L.nb * Dm + Wm ≤ 64 * (4 * N ^ E0) := by
    have : 96 * L.nb * Dm = 96 * (L.nb * Dm) := by ring
    omega
  have h5 := sr2lnkreEA_pow8 (N := N) (E := E0) hN
  unfold sr2lnkreNeed at hOk
  have := sr2lnkreDn20_le_space hOk (h4.trans h5) (K := E0 + 8) hE
  omega

theorem sr2lnkreDn20_HT {lim : Limits} {fr dp N numR numI numJ w nb K0e Kw Ka K0 E0 Dm Wm : ℕ}
    (hN : 2 ≤ N) (hE : E0 + 8 ≤ 6 * K0e + 3 * Kw + 2) (hE1 : 10 * Ka + K0 ≤ E0) (hE2 : 1 ≤ E0)
    (hWm0 : sr2lnkreTbW L nc om ≤ Wm) (hTb : sr2lnkreTbK L nc om 0 + Wm ≤ 3 * N ^ E0)
    (hnb : L.nb ≤ N ^ Ka) (hDm : Dm ≤ N ^ (9 * Ka + K0))
    (hOk : (sr2lnkreNeed nb K0e Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) :
    Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * L.nb) Dm Wm (sr2lnkreTbR L nc) lim.space :=
  sr2lnkre_XTB' nc om hWm0 (sr2lnkreDn20_TbM L nc om hN hE hE1 hE2 hTb hnb hDm hOk)

end HT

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
# Nested kind RAM, wEdges package: `Sr2lnkreCallNum` at the instance, all numerics (`ModSr2LayNestedKindRamEdDn20d`)

Prefix `sr2lnkreDn20`. Agent EA2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section CallNum

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lnkreDn20_ftl_eq {FTl : List ℕ} (hFTl : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g)
    (hFTn : FTl.length = L.nb) : FTl = sr2lnkreWF L nc := by
  apply List.ext_getElem (by rw [hFTn, sr2lnkreWF_length])
  intro i h1 h2
  have hi : i < L.nb := hFTn ▸ h1
  have e1 := hFTl i hi
  rw [List.getD_eq_getElem _ _ h1] at e1
  have e2 := sr2lnkreWF_get (L := L) nc hi
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2]; rfl

theorem sr2lnkreDn20_otl_eq {OTl : List ℕ} (hOTl : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g)
    (hOTn : OTl.length = L.nb) : OTl = sr2lnkreWO L nc := by
  apply List.ext_getElem (by rw [hOTn, sr2lnkreWO_length])
  intro i h1 h2
  have hi : i < L.nb := hOTn ▸ h1
  have e1 := hOTl i hi
  rw [List.getD_eq_getElem _ _ h1] at e1
  have e2 := sr2lnkreWO_get (L := L) nc hi
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2]; rfl


theorem sr2lnkreDn20_arith {EDG bnd np D nT nB nb cap space : ℕ}
    (hcells : sr2lnkreEAfr EDG bnd np + ((39 + nb) + (39 + nb) * cap) ≤ space)
    (hkS : sr2lnkreEAfr EDG bnd np + (39 + 2 * nb) ≤ space)
    (hbnd : D + 19 + 2 * nT + 3 * nB + 8 ≤ bnd) :
    EDG + D ≤ space ∧ cap ≤ space ∧ 12 + (1 + nb) ≤ space ∧ EDG + D + 2 ≤ sr2lnkreEAREC EDG bnd np ∧
    EDG + D + 6 ≤ space ∧ sr2lnkreEATT EDG D + 2 * nT ≤ space ∧ EDG + bnd + (7 + nb + 32) + nb ≤ space ∧
    sr2lnkreEADW EDG D nT ≤ sr2lnkreEAfr EDG bnd np ∧
    sr2lnkreEAREC EDG bnd np + 8 * (cap + 1) ≤ sr2lnkreEASIDE EDG bnd np cap ∧
    sr2lnkreEASIDE EDG bnd np cap + (cap + 1) * (1 + nb) ≤ sr2lnkreEAEX EDG bnd np cap nb ∧
    sr2lnkreEAEX EDG bnd np cap nb + 4 * (cap + 1) ≤ space := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := sr2lnkreEA_zones (cap := cap) (nb := nb) (D := D) (nT := nT)
    (nB := nB) hcells hbnd
  have hcap : cap ≤ (39 + nb) * cap := Nat.le_mul_of_pos_left _ (by omega)
  unfold sr2lnkreEAfr at hcells hkS
  simp only [sr2lnkreEAREC, sr2lnkreEATT, sr2lnkreEADW, sr2lnkreEADL, sr2lnkreEAfr] at *
  generalize (39 + nb) * cap = q at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact z1
  · exact z2
  · exact z3



set_option maxHeartbeats 4000000 in
theorem sr2lnkreDn20_deps (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)
    {mo Wn D : ℕ} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    (hmo : mo = sr2lnkrmM L.nb) (hTab : Tab = sr2lnkrfTab L nc om) (hMeta : Meta = sr2lnkrfMeta L nc)
    (hD : D = sr2lnkreD L nc om) (hWM0 : WM0 = sr2lnkreWF L nc) (hWM1 : WM1 = sr2lnkreWO L nc)
    (hWE0 : WE0 = sr2lnkreWE0 L nc) (hWE1 : WE1 = sr2lnkreWE1 L nc) (hHY : HY = sr2lnkreHY L nc)
    (hFV : FV = sr2lnkreFV L nc) (hFA : FA = sr2lnkreFA L nc) (hFT : FT = sr2lnkreFT L nc)
    (hFF : FF = sr2lnkreFF L nc) (hΛ : Λ = sr2lnkreΛ L) (hFTe : FTl = sr2lnkreWF L nc)
    (hOTe : OTl = sr2lnkreWO L nc) (hWn : Wn = sr2lnkreDn18WnC L nc) :
    7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D ∧
    7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ D ∧
    7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
          (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
            (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
          (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
          (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)) ≤ D := by
  rw [hmo, hTab, hMeta, hD, hWM0, hWM1, hWE0, hWE1, hHY, hFV, hFA, hFT, hFF, hΛ, hFTe, hOTe, hWn]
  have h1 := sr2lnkreD_geFl L nc om
  have h3 := sr2lnkreD_geV L nc om
  unfold sr2lnkreEFl at h1
  unfold sr2lnkreEV at h3
  exact ⟨h1, sr2lnkreD_geRxA L nc om, h3⟩

set_option maxHeartbeats 8000000 in
theorem sr2lnkreDn20_callNum (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom (es.map (srExchRate N)))
    {lim : Limits} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ} {TF TA TV : ℕ}
    {EDG bnd np nP numR' numI numJ' w' dp : ℕ}
    (hCst : sr2lnkreDn20Cst L nc om ≤ N)
    (hSz : Sr2lnkrfdPkSz hk hL nc om η N es numR numJ nP nPv)
    (hWM0 : WM0 = sr2lnkreWF L nc) (hWM1 : WM1 = sr2lnkreWO L nc)
    (hWE0 : WE0 = sr2lnkreWE0 L nc) (hWE1 : WE1 = sr2lnkreWE1 L nc) (hHY : HY = sr2lnkreHY L nc)
    (hFV : FV = sr2lnkreFV L nc) (hFA : FA = sr2lnkreFA L nc) (hFT : FT = sr2lnkreFT L nc)
    (hFF : FF = sr2lnkreFF L nc) (hΛ : Λ = sr2lnkreΛ L)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (ht : t = sr2lnksT L nc η N es)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g) (hFTn : FTl.length = L.nb)
    (hOTl : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g) (hOTn : OTl.length = L.nb)
    (hpO : pO = L.np - 1) (hJ : J = 6 * L.nb) (hw : w = 1 + L.nb)
    (hWn : Wn = sr2lnkreDn18WnC L nc) (hB : B = sr2lnkreEAB PA nF (sr2lnkreWn3 L nc) nB)
    (hX : X = sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η) (hDm : Dm = X * 2 ^ wm)
    (hWm : Wm = sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) (hRm : Rm = sr2lnkreTbR L nc) (hcap : cap = sr2lnkreEAcap numR numJ nT)
    (hm : wm = sr2lnkreWm L nc) (hmV : wmV = sr2lnkreWm L nc) (hf : wf = sr2lnkreWm L nc)
    (hm0 : wm0 = sr2lnkreWm L nc) (hm1 : wm1 = sr2lnkreWm L nc) (he0 : we0 = sr2lnkreWm L nc)
    (he1 : we1 = sr2lnkreWm L nc) (hy : wy = sr2lnkreWm L nc)
    (hmo : mo = sr2lnkrmM L.nb) (hTab : Tab = sr2lnkrfTab L nc om) (hMeta : Meta = sr2lnkrfMeta L nc)
    (hD : D = sr2lnkreD L nc om) (hM : M = lim.space)
    (hPB : PB = EDG) (hC : C = EDG + D) (hP : P = EDG + bnd) (hFR : FR ≤ sr2lnkreEAfr EDG bnd np)
    (hTT : TT = sr2lnkreEATT EDG D) (hDW : DW = sr2lnkreEADW EDG D nT)
    (hREC : REC = sr2lnkreEAREC EDG bnd np) (hSIDE : SIDE = sr2lnkreEASIDE EDG bnd np cap)
    (hEX : EX = sr2lnkreEAEX EDG bnd np cap L.nb)
    (hbnd : D + 19 + 2 * nT + 3 * nB + 8 ≤ bnd)
    (hOk : (sr2lnkreNeed L.nb (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η) [N, numR', numI, numJ', 2 ^ w']).Ok lim
      (sr2lnkreEAfr EDG bnd np) dp)
    (hTF : sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ TF)
    (hTA : 10 * 7 + 1000 + 10 ≤ TA)
    (hTV : sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy
        Wm Dm Rm Wn ≤ TV) :
    Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW TT pO B
      Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV := by
  have hZ := sr2lnkreDn20_atoms (FR := FR) (DW := DW) hk hL nc om hnc hη hN hdom hCst hWM0 hWM1 hWE0 hWE1 hHY hFV hFA hFT hFF hΛ hKc hks ht
    hnT hnF hnB hPA hFTn hOTn hpO hJ hw hWn hB hX hDm hWm hcap hm hmV hf hm0 hm1 he0
    he1 hy hSz
  have hFTe := sr2lnkreDn20_ftl_eq hk hL nc om hFTl hFTn
  have hOTe := sr2lnkreDn20_otl_eq hk hL nc om hOTl hOTn
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hN hdom
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hnb1 := hL.nb_pos
  have hKa1 : 1 ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  have hNKa : N ≤ N ^ sr2lnkrfdPkKa L nc η := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ _ := Nat.pow_le_pow_right hN1 hKa1
  have hpkX : sr2lnkrfdPkX L nc η N = (N ^ sr2lnkrfdPkKa L nc η) ^ 8 := rfl
  have hEE := sr2lnkreEAE0_le L nc η
  have hE0def : sr2lnkreEAE0 L nc η = 17 * sr2lnkrfdPkKa L nc η + 6 * sr2lnkreK0 L nc η + 3 * sr2lnkreKw L nc η + 2 := rfl
  have hCst' := hCst
  unfold sr2lnkreDn20Cst sr2lnkreEACst at hCst'
  have hy1 := Nat.two_pow_pos (sr2lnkreWm L nc)
  have hz1 := Nat.two_pow_pos (sr2lnkreWn3 L nc)
  have hnbN : 7 * L.nb ≤ N := by clear * - hCst' hy1 hz1; omega
  -- atom sizes
  have hnTb : nT ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnT, ht]; exact hAt.hnT
  have hnFb : nF ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnF, ht]; exact hAt.hnF
  have hnBb : nB ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnB, ht]; exact hAt.hnB
  have hpkA : N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η N := by
    rw [hpkX]; exact Nat.le_self_pow (by norm_num) _
  have hXge : sr2lnkrfdPkX L nc η N ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hXb : X ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) := by
    rw [hX, hpkX, ← pow_mul, ← pow_add]; exact le_of_eq (by congr 1; ring)
  have hwmN : 2 ^ wm ≤ N := by rw [hm]; clear * - hCst' hy1 hz1; omega
  have hcapb : cap ≤ N ^ (17 * sr2lnkrfdPkKa L nc η) := by
    rw [hcap]; unfold sr2lnkreEAcap
    calc numR * numJ * nT ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 * (N ^ sr2lnkrfdPkKa L nc η) ^ 8 * N ^ sr2lnkrfdPkKa L nc η :=
          Nat.mul_le_mul (Nat.mul_le_mul hSz.hR hSz.hJ) hnTb
      _ = N ^ (17 * sr2lnkrfdPkKa L nc η) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hDmb : Dm ≤ N ^ (9 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) := by
    rw [hDm]
    calc X * 2 ^ wm ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) * N ^ sr2lnkrfdPkKa L nc η :=
          Nat.mul_le_mul hXb (hwmN.trans (by
            calc N = N ^ 1 := (pow_one N).symm
              _ ≤ _ := Nat.pow_le_pow_right hN1 hKa1))
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hk4 : sr2lnkreEAE0 L nc η + 8 ≤ 6 * sr2lnkreEAK0 L nc η + 3 * sr2lnkreKw L nc η + 2 := hEE
  -- cells
  have hcells : sr2lnkreEAfr EDG bnd np + ((39 + L.nb) + (39 + L.nb) * cap) ≤ lim.space := by
    have h39 : 39 + L.nb ≤ N := by omega
    have h1 : (39 + L.nb) + (39 + L.nb) * cap ≤ N ^ (17 * sr2lnkrfdPkKa L nc η + 2) := by
      have e1 : (39 + L.nb) + (39 + L.nb) * cap = (39 + L.nb) * (cap + 1) := by ring
      rw [e1]
      calc (39 + L.nb) * (cap + 1) ≤ N * (2 * N ^ (17 * sr2lnkrfdPkKa L nc η)) := by
            refine Nat.mul_le_mul h39 ?_
            have : 1 ≤ N ^ (17 * sr2lnkrfdPkKa L nc η) := Nat.one_le_pow _ _ (by omega)
            omega
        _ ≤ N * (N * N ^ (17 * sr2lnkrfdPkKa L nc η)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN2)
        _ = N ^ (17 * sr2lnkrfdPkKa L nc η + 2) := by ring
    have := sr2lnkreDn20_le_space (fr := sr2lnkreEAfr EDG bnd np) hOk h1 (K := 17 * sr2lnkrfdPkKa L nc η + 2) (by omega)
    exact this
  have hkS' : sr2lnkreEAfr EDG bnd np + (39 + 2 * L.nb) ≤ lim.space := by
    have h1 : 39 + 2 * L.nb ≤ N ^ 1 := by rw [pow_one]; omega
    exact sr2lnkreDn20_le_space (fr := sr2lnkreEAfr EDG bnd np) hOk h1 (by omega)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := sr2lnkreEA_zones (cap := cap) (nb := L.nb) (D := D) (nT := nT) (nB := nB) hcells (by omega)
  have hzb := sr2lnkreEA_zb_fr (N := N) (E0 := sr2lnkreEAE0 L nc η) (K0e := sr2lnkreEAK0 L nc η) (Kw := sr2lnkreKw L nc η)
    hN2 hEE hZ hOk
  have hsw := hOk.space
  have hnF1 := sr2lnkre_nF_pos hk hL nc om η N es t
  have hPA1 := sr2lnkre_PA_pos hk hL nc om η N es t
  have hprodA := sr2lnkrfd_hv_prod_PA hk hL nc om (η := η) (N := N) (es := es)
  have hFAp : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod = PA := by rw [hprodA, hPA, ht]
  have hB1 : 1 ≤ B := by
    rw [hB]; unfold sr2lnkreEAB
    have : 1 ≤ PA * nF := Nat.mul_pos (by omega) (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hqA : (FA.bs Λ t Kc ks).prod = PA := by
    rw [hFA, hΛ, ht, hKc, hks]; exact hFAp
  have hPAb' : PA ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [← hqA, hFA, hΛ, ht, hKc, hks]; exact hAt.fA
  have hnFB : nF ≤ B := by
    rw [hB]; unfold sr2lnkreEAB
    have h1 : nF ≤ PA * nF := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hPAB : PA ≤ B := by
    rw [hB]; unfold sr2lnkreEAB
    have h1 : PA ≤ PA * nF := Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hHT : Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * L.nb) Dm Wm (sr2lnkreTbR L nc) lim.space := by
    refine sr2lnkreDn20_HT L nc om (Ka := sr2lnkrfdPkKa L nc η) (K0 := sr2lnkreK0 L nc η) (E0 := sr2lnkreEAE0 L nc η) hN2 hEE
      (by rw [hE0def]; omega) (by rw [hE0def]; omega) ?_ ?_ (by exact hAt.hnb) hDmb hOk
    · rw [hWm]; omega
    · have e5 : sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ N := by clear * - hCst' hy1 hz1; omega
      have e6 : sr2lnkrfdPkX L nc η N = N ^ (8 * sr2lnkrfdPkKa L nc η) := by rw [hpkX, ← pow_mul, mul_comm]
      have e3 : N ^ (8 * sr2lnkrfdPkKa L nc η) ≤ N ^ sr2lnkreEAE0 L nc η :=
        Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
      have e7 : N ≤ N ^ sr2lnkreEAE0 L nc η := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ _ := Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
      rw [hWm, e6]; clear * - e5 e3 e7; omega
  have hWn1 : 1 ≤ Wn := by rw [hWn]; exact sr2lnkreDn18WnC_pos L nc
  have hDe := sr2lnkreD_ge7 L nc om
  have hfr : sr2lnkreEAfr EDG bnd np = EDG + bnd + np := rfl
  have hcapW : cap ≤ lim.space := by
    have : cap ≤ (39 + L.nb) * cap := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hLay : Sr2lnkreCallLay lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW
      TT pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV := by
    have hWmo : 2 ^ wm ≤ Wm := by
      rw [hWm]; have a1 := hwmN.trans hNKa; have a2 := hpkA; clear * - a1 a2; omega
    have hMS : M = lim.space := hM
    have hnTX : nT ≤ X + 1 := by
      have : nT ≤ N ^ sr2lnkrfdPkKa L nc η := hnTb
      have := hpkA; have := hXge; omega
    have hDeps := sr2lnkreDn20_deps L nc om hmo hTab hMeta hD hWM0 hWM1 hWE0 hWE1 hHY hFV hFA hFT hFF hΛ hFTe hOTe hWn
    have hAr := sr2lnkreDn20_arith hcells hkS' hbnd
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hAr
    have hZb2 := hzb
    have hnFb2 := hnFb
    have hXT := hSz.hXT
    clear hZ hAt hSz
    subst PB C P TT DW REC SIDE EX
    refine ⟨?_, ?_, ?_, ?_, ?_, hsw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTF, hTA, hTV, ?_, ?_, ?_, ?_,
      hWmo.trans' (by rw [hm0, hm]), hWmo.trans' (by rw [hm1, hm]), hWmo.trans' (by rw [he0, hm]),
      hWmo.trans' (by rw [he1, hm]), ?_, hnTX, ?_, ?_, ?_, ?_, hnFB, hB1, le_of_eq hM.symm,
      by rw [hM]; exact hsw, ?_, ?_⟩
    · exact hDeps.1
    · exact hDeps.2.1
    · exact hDeps.2.2
    · rw [hD]; exact hDe
    · exact a1
    · exact (Nat.cast_le (α := ℤ)).2 a2 |>.trans hsw
    · exact (Nat.cast_le (α := ℤ)).2 (by rw [hw]; exact a3) |>.trans hsw
    · intro k hk; right; clear * -; omega
    · exact a4
    · exact a5
    · exact a9
    · rw [hw]; exact a10
    · exact a11
    · exact a6
    · intro i hi; right; unfold sr2lnkreEATT; omega
    · rw [hΛ]; show EDG + bnd + (sr2lnkrmM L.nb + 32) + L.nb ≤ _
      unfold sr2lnkrmM; exact a7
    · rw [hJ, hΛ]; exact le_rfl
    · rw [hJ, hTab, hMeta, hRm, hM]; exact hHT
    · clear * - hnFb hpkA hXge; omega
    · have h1 : (FT.bs Λ t Kc ks).prod ≤ sr2lnkrfdPkX L nc η N := by
        rw [hFT, hΛ, ht, hKc, hks]; exact hXT
      rw [hDm]
      calc _ ≤ X := h1.trans hXge
        _ ≤ X * 2 ^ wm := Nat.le_mul_of_pos_right _ (by positivity)
    · rw [hDm, hy, hm]
      have : nF ≤ X := (hnFb.trans hpkA).trans hXge
      exact Nat.mul_le_mul_right _ this
    · have hq : (FA.bs Λ t Kc ks).prod = PA := by
        rw [hFA, hΛ, ht, hKc, hks]; exact hFAp
      rw [hq]; exact hPAB
    · rw [hM]; exact (Nat.add_le_add_left hFR _).trans (by rw [add_comm]; exact hZb2)
    · rw [hM]; exact (Nat.add_le_add_left a8 _).trans (by rw [add_comm]; exact hZb2)
  exact sr2lnkreCallNum_inst hk hL nc om hnc hη hN hdom hWM0 hWM1 hWE0 hWE1 hHY hFV hFA hFT hFF hΛ hKc hks hWn1 hnB
    hFTl hFTn hOTl hOTn hm hmV hf hm0 hm1 he0 he1 hy hLay

end CallNum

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
# `sr2lnkra_ed_done`: `hTT` at the instance (`ModSr2LayNestedKindRamEdDn18o`)

Prefix `sr2lnkreDn18`. Agent EB4. 
Width defect repaired (Dn4dP `sr2lnkrePlH`, Dn16a `sr2lnkre_hcall`/`sr2lnkrePlH_inst`: instance width `wi` vs record width `w`).
`sr2lnkreDn18_hTT_inst`: `sr2lnkre_hTT` from the numeric bundle `HN : Sr2lnkreCallNum` with all layout values
VARIABLES (plus equations), so there is no heavy unification; `hZ` comes from `HN.hZM`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section HTTI

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 8000000 in
theorem sr2lnkreDn18_hTT_inst {lim : Limits} {Q : Program} {nl hb np dpt : ℕ} {FTl OTl : List ℕ}
    {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ} {ks : ℕ → ℕ}
    {J Dm Wm Rm Xv wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ} {TF TA TV : ℕ}
    {nW POOL LO DL nWD np1 T1 : ℕ} {μ : ℕ → ℤ}
    (HAt : Sr2lnkreDn18HAt L nc om Q nl hb np)
    (HN : Sr2lnkreCallNum lim (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks mo C P t Kc FR nT nF nB M DW TT pO B Wn J Dm Wm Rm Xv
      wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)
    (hmo : mo = sr2lnkrmM L.nb) (hm : wm = sr2lnkreWm L nc) (hM : M = lim.space)
    (hD : D = sr2lnkreD L nc om)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hseg : Seg μ P (sr2lnkrfPar L nc η nX ssX N es))
    (hC : PB + D ≤ C) (hTTe : TT = C + 19) (hTP : TT + 2 * nT ≤ P)
    (FRS : FR ≤ lim.space) (hnTX0 : nT ≤ Xv)
    (hXA0 : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Xv + 1)
    (hd : dpt + 3 < lim.depth)
    (hT1 : sr2lnkreTvTT1 (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t Kc nT Xv (sr2lnkreWm L nc) ks ≤ T1) :
    Meets lim Q (hb + 2) dpt [((2 * nT : ℕ) : ℤ), (0 : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        ((0 : ℕ) : ℤ), (C : ℤ)]
      (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
        nWD np1) μ)
      T1
      (sr2lnkreTvPost PB D TT (2 * nT)
        (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
          (sr2lnkreΛ L) t Kc ks r : ℤ))
        (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
          nWD np1) μ)) := by
  have hZp := sr2lnkreTvZ_le_Zs (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc) (WE0 := sr2lnkreWE0 L nc)
    (WE1 := sr2lnkreWE1 L nc) (HY := sr2lnkreHY L nc) (FTl := FTl) (OTl := OTl) (FV := sr2lnkreFV L nc)
    (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc) (FF := sr2lnkreFF L nc) (Λ := sr2lnkreΛ L) (ks := ks)
    (t := t) (Kc := Kc) (FR := FR) (nT := nT) (nF := nF) (nB := nB) (DW := DW) (pO := pO) (B := B) (Wn := Wn)
    (J := J) (Dm := Dm) (Wm := Wm) (X := Xv) (wm := wm) (wmV := wmV) (wf := wf) (wm0 := wm0) (wm1 := wm1)
    (we0 := we0) (we1 := we1) (wy := wy) (numR := numR) (numJ := numJ) (nPv := nPv) (w := w) (cap := cap)
    (PA := PA) HN.hJ4 HN.hG HN.hWn
  have hZb := HN.hZM
  unfold sr2lnkreZb at hZb
  have hZ : 128 * sr2lnkreTvZ nT nF nB Kc (sr2lnkreΛ L).G t Xv wm Wn
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreHY L nc).length ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ M :=
    le_trans (Nat.mul_le_mul_left 128 hZp) (le_trans (Nat.le_add_right _ FR) hZb)
  have hkS := HN.hkS
  have hkOff : (sr2lnkreΛ L).kOff = 39 + (sr2lnkreΛ L).G := by
    show sr2lnkrmM L.nb + 32 = 39 + L.nb
    simp [sr2lnkrmM]; omega
  rw [hkOff] at hkS
  have hG : (sr2lnkreΛ L).G = L.nb := rfl
  have hTs := HN.hTT
  have hsp := HN.hsp
  have hsw := HN.hsw
  have hDA := sr2lnkreD_geTvA L nc om
  have hDV := sr2lnkreD_geTv L nc om
  have hnb := hL.nb_pos
  subst hm hM hD hmo
  have hPS : P + (sr2lnkrmM L.nb + 14) < lim.space := by
    simp only [sr2lnkrmM, hG] at hkS ⊢; omega
  have hkS' : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ lim.space := by
    simp only [sr2lnkrmM, hG] at hkS ⊢; omega
  exact (sr2lnkre_hTT hk hL nc om hη hX hdom (lim := lim) (Q := Q) (dpt := dpt) (iTT := hb + 2) (iS := hb + 3)
    (iA := hb + 4) (iV := hb + 5) (iDiv := nl + 1) (iPow := nl + 2) (iLog := nl) (PB := PB)
    (D := sr2lnkreD L nc om) (C := C) (P := P) (FR := FR) (M := lim.space) (X := Xv) (Wn := Wn)
    (TT := TT) (μ := μ) (ks := ks) (nW := nW) (REC := REC) (SIDE := SIDE) (EX := EX) (w := w) (POOL := POOL)
    (LO := LO) (numJ := numJ) (numR := numR) (nPv := nPv) (B := B) (DW := DW) (DL := DL) (nWD := nWD)
    (np1 := np1) HAt.hTT HAt.hTS HAt.hTvA HAt.hTv HAt.hdiv HAt.hpow HAt.hlog ht hKc hnT hnF hnB hks hseg hsw hsw hC hTTe hTP hTs hPS FRS hkS' HN.Kc0 HN.hWn hnTX0 hXA0 hZ hDA hDV hsp hd).mono hT1 (fun _ _ h => h)

end HTTI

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
# `sr2lnkra_ed_done`: the numeric inputs of the staging bundle (`ModSr2LayNestedKindRamEdDn18q`)

Prefix `sr2lnkreDn18`. Agent EB4. `sr2lnkreDn18_svfacts`: `hcwW`, `hWm0`, `hTbM`, `hfdD` and `dg <= Dm` bound ingredient
(`prod FV`, `prod FA`) of `sr2lnkreDn18_SvH_inst`, from the layout equations (same ingredients as `sr2lnkreDn20_callNum`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section SvF

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2lnkreDn18_svfacts (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom (es.map (srExchRate N))) {lim : Limits}
    {t Kc : ℕ} {ks : ℕ → ℕ} {X Dm Wm wm : ℕ}
    {fr dp numR' numI numJ' w' : ℕ}
    (hCst : sr2lnkreDn20Cst L nc om ≤ N)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hX : X = sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η) (hDm : Dm = X * 2 ^ wm)
    (hWm : Wm = sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) (hm : wm = sr2lnkreWm L nc)
    (hSz : ∃ nP numR numJ nPv, Sr2lnkrfdPkSz hk hL nc om η N es numR numJ nP nPv)
    (hOk : (sr2lnkreNeed L.nb (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η) [N, numR', numI, numJ', 2 ^ w']).Ok lim fr dp) :
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Wm ∧
    sr2lnkreTbW L nc om ≤ Wm ∧
    sr2lnkreTbK L nc om Dm + Wm ≤ lim.space ∧
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Dm ∧
    sr2lnkrfdPkX L nc η N ≤ Dm := by
  obtain ⟨nP, numR, numJ, nPv, hSz⟩ := hSz
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hN hdom
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hKa1 : 1 ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  have hpkX : sr2lnkrfdPkX L nc η N = (N ^ sr2lnkrfdPkKa L nc η) ^ 8 := rfl
  have hEE := sr2lnkreEAE0_le L nc η
  have hE0def : sr2lnkreEAE0 L nc η = 17 * sr2lnkrfdPkKa L nc η + 6 * sr2lnkreK0 L nc η + 3 * sr2lnkreKw L nc η + 2 := rfl
  have hCst' := hCst
  unfold sr2lnkreDn20Cst sr2lnkreEACst at hCst'
  have hy1 := Nat.two_pow_pos (sr2lnkreWm L nc)
  have hz1 := Nat.two_pow_pos (sr2lnkreWn3 L nc)
  have hpkA : N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η N := by
    rw [hpkX]; exact Nat.le_self_pow (by norm_num) _
  have hXge : sr2lnkrfdPkX L nc η N ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hXb : X ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) := by
    rw [hX, hpkX, ← pow_mul, ← pow_add]; exact le_of_eq (by congr 1; ring)
  have hwmN : 2 ^ wm ≤ N := by rw [hm]; clear * - hCst' hy1 hz1; omega
  have hDmb : Dm ≤ N ^ (9 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) := by
    rw [hDm]
    calc X * 2 ^ wm ≤ N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η) * N ^ sr2lnkrfdPkKa L nc η :=
          Nat.mul_le_mul hXb (hwmN.trans (by
            calc N = N ^ 1 := (pow_one N).symm
              _ ≤ _ := Nat.pow_le_pow_right hN1 hKa1))
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hWm0 : sr2lnkreTbW L nc om ≤ Wm := by rw [hWm]; omega
  have hHT : Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * L.nb) Dm Wm (sr2lnkreTbR L nc) lim.space := by
    refine sr2lnkreDn20_HT L nc om (Ka := sr2lnkrfdPkKa L nc η) (K0 := sr2lnkreK0 L nc η) (E0 := sr2lnkreEAE0 L nc η) hN2 hEE
      (by rw [hE0def]; omega) (by rw [hE0def]; omega) hWm0 ?_ (by exact hAt.hnb) hDmb hOk
    have e5 : sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ N := by clear * - hCst' hy1 hz1; omega
    have e6 : sr2lnkrfdPkX L nc η N = N ^ (8 * sr2lnkrfdPkKa L nc η) := by rw [hpkX, ← pow_mul, mul_comm]
    have e3 : N ^ (8 * sr2lnkrfdPkKa L nc η) ≤ N ^ sr2lnkreEAE0 L nc η :=
      Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
    have e7 : N ≤ N ^ sr2lnkreEAE0 L nc η := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ _ := Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
    rw [hWm, e6]; clear * - e5 e3 e7; omega
  have hTbM : sr2lnkreTbK L nc om Dm + Wm ≤ lim.space :=
    sr2lnkreDn20_TbM L nc om hN2 hEE (by rw [hE0def]; omega) (by rw [hE0def]; omega) (by
      have e5 : sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ N := by clear * - hCst' hy1 hz1; omega
      have e6 : sr2lnkrfdPkX L nc η N = N ^ (8 * sr2lnkrfdPkKa L nc η) := by rw [hpkX, ← pow_mul, mul_comm]
      have e3 : N ^ (8 * sr2lnkrfdPkKa L nc η) ≤ N ^ sr2lnkreEAE0 L nc η :=
        Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
      have e7 : N ≤ N ^ sr2lnkreEAE0 L nc η := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ _ := Nat.pow_le_pow_right hN1 (by rw [hE0def]; omega)
      rw [hWm, e6]; clear * - e5 e3 e7; omega) (by exact hAt.hnb) hDmb hOk
  have hFV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ sr2lnkrfdPkX L nc η N := by
    rw [ht, hKc, hks]; exact hAt.fV.trans hpkA
  have hFA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ sr2lnkrfdPkX L nc η N := by
    rw [ht, hKc, hks]; exact hSz.hpA
  have hXA : 2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ sr2lnkrfdPkX L nc η N := by
    rw [hm, ht, hKc, hks]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by unfold sr2lnkrfdWm; omega))) hSz.hXA
  have hXD : X ≤ Dm := by
    rw [hDm]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine ⟨?_, hWm0, hTbM, hFA.trans (hXge.trans hXD), hXge.trans hXD⟩
  rw [hWm]; omega

end SvF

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
# `sr2lnkra_ed_done`: `hPh` at the instance (`ModSr2LayNestedKindRamEdDn18r`)

Prefix `sr2lnkreDn18`. Agent EB4. `sr2lnkreDn18_hPh_inst`: the phase call `iPh` from the numeric bundle `HN`, with all layout
values VARIABLES plus equations: staging bundle (Dn18l/Dn18q), `Sr2lnkreCallSem` (Dn18j, needs `hom`), read set (Dn18f), `hcells`
(Dn18a), `sr2lnkrePlH_inst` (Dn16a), `sr2lnkre_run_meets` (Dn6a), `sr2lnkreDn18_phase` (Dn18c).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section HPh

/-- The layout arithmetic of `hPh` (clean context so that `omega` is fast). -/
theorem sr2lnkreDn18_lay {PB D TT DW DL P REC SIDE EX GS WS PBt np' bnd nT nB nb nF FR OUTC LO nRJ POOL numJ cap Sp : ℕ}
    (hTTe : TT = PB + (D + 19)) (hDWe : DW = TT + 2 * nT) (hDLe : DL = DW + 3 * nB) (hPe : P = PB + bnd)
    (hbnd : D + 19 + 2 * nT + 3 * nB + 8 ≤ bnd) (hPBt : PBt = P + np') (hnp' : 61 + 3 * nb ≤ np')
    (hRECe : REC = PBt + 16) (hGS : GS = REC + 8 * (cap + 1)) (hWS : WS = GS + (cap + 1))
    (hSIDEe : SIDE = WS + 8 * (cap + 1)) (hO : OUTC < PB) (hFRo : FR + nB * (nT + nF) ≤ OUTC)
    (hLOo : LO + nRJ < OUTC) (hPoolB : POOL + numJ ≤ OUTC) (hspD : PB + D ≤ Sp) (hkS' : P ≤ Sp)
    (hRS : REC + 8 * (cap + 1) ≤ SIDE) (hSX : SIDE + (cap + 1) * (1 + nb) ≤ EX) (hXs : EX + 4 * (cap + 1) ≤ Sp)
    (ho1 : PB + 2 + (6 + nb) * cap ≤ P) :
    FR + nB * (nT + nF) ≤ PB ∧ LO + nRJ < PB ∧ POOL + numJ ≤ PB ∧ PB + D + 19 ≤ TT ∧ PB + D ≤ P ∧
    PB + D ≤ TT ∧ TT + 2 * nT ≤ DW ∧ DW + 3 * nB = DL ∧ DL + 8 ≤ P ∧ PB ≤ DW ∧
    FR + nB * (nT + nF) ≤ P ∧ LO + nRJ < P ∧ POOL + numJ ≤ P ∧ PB + D + 19 ≤ P ∧ TT + 2 * nT ≤ P ∧
    P + (61 + 3 * nb) ≤ REC ∧ REC ≤ SIDE ∧ SIDE ≤ EX ∧
    DW + (3 * nB + 8) ≤ Sp ∧ DL + 8 ≤ Sp ∧ DW ≤ Sp ∧ PB + D + 18 < Sp ∧ PB + D ≤ REC ∧
    FR + nB * (nT + nF) ≤ Sp ∧ POOL + 1 ≤ Sp ∧ POOL + numJ ≤ Sp ∧
    PB + 2 + (6 + nb) * cap ≤ PBt ∧ PBt + 16 ≤ REC ∧ REC + 8 * cap ≤ GS ∧ GS + cap ≤ WS ∧ WS + 8 * cap ≤ SIDE ∧
    SIDE + cap * (1 + nb) ≤ EX ∧ EX ≤ Sp ∧ TT = PB + D + 19 := by
  have h1 : (cap + 1) * (1 + nb) ≥ cap * (1 + nb) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ?_
  repeat' apply And.intro
  all_goals omega

theorem sr2lnkreDn18_Zs_atoms {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {ks : ℕ → ℕ} {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ} :
    numR ≤ sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
      wm1 we0 we1 wy numR numJ nPv w cap PA ∧
    numJ ≤ sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
      wm1 we0 we1 wy numR numJ nPv w cap PA ∧
    nPv ≤ sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
      wm1 we0 we1 wy numR numJ nPv w cap PA ∧
    nT ≤ sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
      wm1 we0 we1 wy numR numJ nPv w cap PA := by
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  unfold sr2lnkreZs
  generalize 3 * nB * Wn = c1 at *
  generalize t * Λ.G = c2 at *
  generalize nB * (nT + nF) = c3 at *
  generalize B * B * B = c4 at *
  generalize 2 ^ c1 = c5 at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2lnkreDn18_hPh_inst {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om) {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ wi nP : ℕ} {inst : SrListInst numR numI numJ wi} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) {POOL SLOTS OUTC : ℕ} {lim : Limits}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    {nX : ℕ} {ssX : List Sr2lvkdrLS} {Q : Program} {nl hb np dp : ℕ} {FTl OTl : List ℕ}
    {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ} {ks : ℕ → ℕ}
    {J Dm Wm Rm Xv wm wmV wf wm0 wm1 we0 we1 wy nPv REC SIDE EX w cap PB D PA : ℕ} {TF TA TV : ℕ}
    {bnd np' PBt GS WS Tp DL : ℕ} {len : ℕ} {Loc : (ℕ → ℤ) → ℕ → ℕ → Prop}
    (HAt : Sr2lnkreDn18HAt L nc om Q nl hb np)
    (HN : Sr2lnkreCallNum lim (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks mo C P t Kc FR nT nF nB M DW TT pO B Wn J Dm Wm Rm Xv
      wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)
    (hFTlE : FTl = sr2lnkreWF L nc) (hOTlE : OTl = sr2lnkreWO L nc)
    (hmo : mo = sr2lnkrmM L.nb) (hm : wm = sr2lnkreWm L nc) (hM : M = lim.space)
    (hD : D = sr2lnkreD L nc om) (hWn : Wn = sr2lnkreDn18WnC L nc)
    (hpO : pO = L.np - 1) (hw : w = 1 + L.nb) (hcap : cap = numR * numJ * nT)
    (hnPv : nPv = max nP PA) (hWmF : Wm = sr2lnkreDn18Wm L nc om η N) (hRm : Rm = sr2lnkreTbR L nc)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g)
    (hOTl : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g)
    -- layout
    (hC : C = PB + D) (hTTe : TT = PB + (D + 19)) (hDWe : DW = TT + 2 * nT) (hDLe : DL = DW + 3 * nB)
    (hPe : P = PB + bnd) (hbnd : D + 19 + 2 * nT + 3 * nB + 8 ≤ bnd)
    (hPBt : PBt = P + np') (hnp' : 61 + 3 * L.nb ≤ np') (hRECe : REC = PBt + 16)
    (hGS : GS = REC + 8 * (cap + 1)) (hWS : WS = GS + (cap + 1)) (hSIDEe : SIDE = WS + 8 * (cap + 1))
    (ho1 : PB + 2 + (6 + L.nb) * cap ≤ P)
    (hO : OUTC < PB) (hFRo : FR + nB * (nT + nF) ≤ OUTC)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hTp : sr2lnkrePqT (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreΛ L) t Kc ks nB Xv wm Dm Rm PA ≤ Tp)
    (hseg : Seg μ P (sr2lnkrfPar L nc η nX ssX N es))
    (hη : 0 < η) (hX : Sr2lnkrbXOk L.nb nX ssX) (hdom : S.dom (es.map (srExchRate N)))
    (hBKB : B = sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB))
    (hnT1 : 1 ≤ nT) (hPA1 : 1 ≤ PA) (hdp : dp + 20 < lim.depth) (h100 : (100 : ℤ) ≤ lim.word)
    (hkey3 : ((2 * (sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB)) ^ 3 : ℕ) : ℤ) ≤ lim.word)
    (hNP : (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤ sr2lnkreWn3 L nc * nB)
    (hnPX : nP ≤ Xv) (hRX' : numR ≤ Xv)
    (hradX : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad ≤ Dm)
    (hcwW : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Wm)
    (hWm0 : sr2lnkreTbW L nc om ≤ Wm) (hTbM : sr2lnkreTbK L nc om Dm + Wm ≤ lim.space)
    (hfdD : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Dm)
    (hlenE : len = (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnkreY hk hL nc om η N es φ) inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)).length)
    (hLoc : Loc = fun μ' CLS END =>
      Sr2lcEdgesLoc μ' PB CLS L.nb END inst
        ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
        ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
        ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
        (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
          fun c => (c.pop, c.sig))) :
    ∀ r μ2, sr2lnkreTvPost PB D TT (2 * nT)
      (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t Kc ks r : ℤ))
      (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB (12 + w) REC SIDE EX w P FR POOL csr.L_OFF numJ numR nPv B DW DL TT
        (3 * nB + 8) pO) μ) r μ2 →
      Meets lim Q (hb + 6) (dp + 3)
        [(C : ℤ), (REC : ℤ), (SIDE : ℤ), (PB : ℤ), (OUTC : ℤ), (PBt : ℤ), (GS : ℤ), (WS : ℤ), (numR : ℤ),
          (numJ : ℤ), (nT : ℤ)] μ2
        (sr2lnkrtEdTopPT numR numJ nT Tp (sr2lnkrtEdRvT (12 + w) TF TA TV) cap L.nb)
        (Sr2lnkrePost cap L.nb PB OUTC len Loc μ) := by
  intro r μ2 hRT
  have hnPv' : nPv = (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nPv := by
    rw [hnPv, hPA, ht]; rfl
  subst hM hBKB hC hw hpO hnPv' hcap hmo hRm hFTlE hOTlE hm hWn
  have hkOff : (sr2lnkreΛ L).kOff = 39 + (sr2lnkreΛ L).G := by
    show sr2lnkrmM L.nb + 32 = 39 + L.nb
    simp [sr2lnkrmM]; omega
  have hG : (sr2lnkreΛ L).G = L.nb := rfl
  have hPL' : (sr2lnkreΛ L).kOff + (sr2lnkreΛ L).G + sr2lnkrmM L.nb + 15 = 61 + 3 * L.nb := by
    rw [hkOff, hG]; simp [sr2lnkrmM]; omega
  have hspD := HN.hsp
  have hkS' : P ≤ lim.space := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) HN.hkS)
  have hroom := hpre.room
  have hLOo : csr.L_OFF + numR * numJ < OUTC :=
    hroom.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩)))))
  have hPoolB := hpre.pool_below
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, c1, c2, c3, c4, c5, c6, c7, c8,
    o1, o2, o3, o4, o5, o6, o7, hTTe'⟩ := sr2lnkreDn18_lay hTTe hDWe hDLe hPe hbnd hPBt hnp' hRECe hGS hWS hSIDEe hO
      hFRo hLOo hPoolB hspD hkS' HN.hRS HN.hSX HN.hXs ho1
  have hCT' : PB + D + 19 ≤ TT := a4
  have hCT : PB + D ≤ TT := a6
  obtain ⟨vals, hvals⟩ : ∃ vals, vals = sr2lnkrtEdTopBVals PB (12 + (1 + L.nb)) REC SIDE EX (1 + L.nb) P FR POOL
      csr.L_OFF numJ numR (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nPv (sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB)) DW DL TT (3 * nB + 8)
      (L.np - 1) := ⟨_, rfl⟩
  have hvl : vals.length = 19 := by rw [hvals]; simp [sr2lnkrtEdTopBVals]
  obtain ⟨tv, htv⟩ : ∃ tv : ℕ → ℤ, tv = fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc)
      (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t Kc ks r : ℤ) := ⟨_, rfl⟩
  rw [← hvals, ← htv] at hRT
  have hlo := sr2lnkreDn18_lo (EDG := PB) (D := D) (hTT := hTTe') (by
    rw [hvals] at hRT; exact hRT)
  obtain ⟨μ0, hμ0⟩ : ∃ μ0, μ0 = sr2lnkreDn18Mu0 (PB + D) TT (2 * nT) vals tv μ := ⟨_, rfl⟩
  have hrec : ∀ k < 19, μ0 (PB + D + k) = vals.getD k 0 := fun k hk => by
    rw [hμ0]; exact sr2lnkreDn18Mu0_rec hvl hCT' hk
  have hC0 : μ0 (PB + D) = PB := by
    have := hrec 0 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC1 : μ0 (PB + D + 1) = ((12 + (1 + L.nb) : ℕ) : ℤ) := by
    have := hrec 1 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC2 : μ0 (PB + D + 2) = REC := by
    have := hrec 2 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC3 : μ0 (PB + D + 3) = SIDE := by
    have := hrec 3 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC4 : μ0 (PB + D + 4) = EX := by
    have := hrec 4 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC5 : μ0 (PB + D + 5) = ((1 + L.nb : ℕ) : ℤ) := by
    have := hrec 5 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC6 : μ0 (PB + D + 6) = P := by
    have := hrec 6 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC7 : μ0 (PB + D + 7) = FR := by
    have := hrec 7 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC8 : μ0 (PB + D + 8) = POOL := by
    have := hrec 8 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC9 : μ0 (PB + D + 9) = csr.L_OFF := by
    have := hrec 9 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC10 : μ0 (PB + D + 10) = numJ := by
    have := hrec 10 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC11 : μ0 (PB + D + 11) = numR := by
    have := hrec 11 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC12 : μ0 (PB + D + 12) = (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℕ) : ℤ) := by
    have := hrec 12 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC13 : μ0 (PB + D + 13) = (sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB) : ℕ) := by
    have := hrec 13 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC14 : μ0 (PB + D + 14) = DW := by
    have := hrec 14 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC15 : μ0 (PB + D + 15) = DL := by
    have := hrec 15 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC16 : μ0 (PB + D + 16) = TT := by
    have := hrec 16 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC17 : μ0 (PB + D + 17) = 3 * (nB : ℤ) + 8 := by
    have := hrec 17 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hC18 : μ0 (PB + D + 18) = ((L.np - 1 : ℕ) : ℤ) := by
    have := hrec 18 (by norm_num); simpa [hvals, sr2lnkrtEdTopBVals] using this
  have hbel : ∀ a < PB + D, μ0 a = μ a := fun a ha => by
    rw [hμ0]; exact sr2lnkreDn18Mu0_below hCT ha
  have hndE : (sr2lcDigits φ).length = nB * (nT + nF) := by
    simp only [sr2lcDigits, List.length_ofFn]
    rw [hnB, hnT, hnF, ht]; rfl
  have hdgS : ∀ i < nB * (nT + nF), μ0 (FR + i) = ((Sr2lnkdSplit.dig φ i : ℕ) : ℤ) := by
    intro i hi
    rw [hbel _ (lt_of_lt_of_le (lt_of_lt_of_le (Nat.add_lt_add_left hi FR) hFRo) (le_trans hO.le (Nat.le_add_right _ _)))]
    have := hdig i (hndE ▸ hi)
    rw [this]
    have hi' : i < (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd := by
      have : i < (sr2lcDigits φ).length := hndE ▸ hi
      simpa [sr2lcDigits] using this
    simp [sr2lcDigits, Sr2lnkdSplit.dig, hi']
  obtain ⟨dg, hdgdef⟩ : ∃ dg : ℕ → ℕ, dg = Sr2lnkdSplit.dig φ := ⟨_, rfl⟩
  obtain ⟨pool, hpooldef⟩ : ∃ pool : ℕ → ℕ, pool = fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0 :=
    ⟨_, rfl⟩
  have hBZ := sr2lnkre_hBZ_layout (PB := PB) (D := D) (REC := REC) (SIDE := SIDE) (EX := EX) (w := 1 + L.nb)
    (cap := numR * numJ * nT) c5 HN.hRS HN.hSX
  have SM := sr2lnkreDn18_SM hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ (dg := dg) (pool := pool) ht hKc hks
    hnT hnF hnB rfl hPA rfl (fun i => by rw [hdgdef]) (fun j hj => by rw [hpooldef]; simp [hj]) hFTl hOTl hBZ hom
  have hseg0 : Seg μ0 P (sr2lnkrfPar L nc η nX ssX N es) := fun i h => by
    rw [hμ0, sr2lnkreDn18Mu0_above hvl hCT' (le_trans b5 (Nat.le_add_right _ _))]; exact hseg i h
  have hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm := fun i _ => by
    rw [hdgdef]; unfold Sr2lnkdSplit.dig; split_ifs with h
    · exact (Fin.is_lt _).le.trans hradX
    · exact Nat.zero_le _
  have SvH := sr2lnkreDn18_SvH_inst hk hL nc om hη hX hdom (dg := dg) (ν := μ0) (POOL := POOL) HN rfl rfl ht hKc hnT hnF
    hnB hks hPA hcwW hWm0 hseg0 hTTe' hnT1 hPA1 hC6 hC7 hC8 a5 c6 c7
    (Or.inl a1) (fun i hi => by rw [hdgdef]; exact hdgS i hi) hdD hTbM hfdD
  -- read set
  obtain ⟨Rs, hRs⟩ : ∃ Rs : ℕ → Prop, Rs = sr2lnkreDn18Rs (PB + D) P
      ((sr2lnkreΛ L).kOff + (sr2lnkreΛ L).G + sr2lnkrmM L.nb + 15) FR (nB * (nT + nF)) csr.L_OFF (numR * numJ) POOL
      numJ TT (2 * nT) := ⟨_, rfl⟩
  have hRsC : ∀ k < 19, Rs (PB + D + k) := fun k hk => by rw [hRs]; exact sr2lnkreDn18Rs_C k hk
  have hRsP : ∀ i < (sr2lnkreΛ L).kOff + (sr2lnkreΛ L).G + sr2lnkrmM L.nb + 15, Rs (P + i) := fun i hi => by
    rw [hRs]; exact sr2lnkreDn18Rs_P i hi
  have hRsF : ∀ i < nB * (nT + nF), Rs (FR + i) := fun i hi => by rw [hRs]; exact sr2lnkreDn18Rs_F i hi
  have hRsL : ∀ idx ≤ numR * numJ, Rs (csr.L_OFF + idx) := fun i hi => by rw [hRs]; exact sr2lnkreDn18Rs_L i hi
  have hRsO : ∀ j < numJ, Rs (POOL + j) := fun i hi => by rw [hRs]; exact sr2lnkreDn18Rs_O i hi
  have hRsT : ∀ i < 2 * nT, Rs (TT + i) := fun i hi => by rw [hRs]; exact sr2lnkreDn18Rs_T i hi
  have hRsB : ∀ a, Rs a → ¬ (PB ≤ a ∧ a < PB + D) := by
    rw [hRs]; exact sr2lnkreDn18Rs_B a1 a2 a3 le_rfl a4 a5 a6
  have hRsZ : ∀ a, Rs a → ¬ sr2lnkrtEdPqZd DW DL nB a := by
    rw [hRs]; exact sr2lnkreDn18Rs_Z a1 a2 a3 (Nat.le_add_right _ _) a4 a7 a8 a9 a10
  have hRsR : ∀ a, Rs a → ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX (1 + L.nb) (numR * numJ * nT) c a := by
    rw [hRs]; exact sr2lnkreDn18Rs_R b1 b2 b3 b4 b5 (by rw [hPL']; exact b6) b7 b8
  have htv' : tv = fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
      (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks r : ℤ) := by
    rw [htv, hKc, hks]
  have hcells : ∀ x < nT, Rs (TT + 2 * x) ∧ Rs (TT + 2 * x + 1) ∧
      μ0 (TT + 2 * x + 0) = ((sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) t (sr2lnkreZ hk hL nc om η N es) x : ℕ) : ℤ) ∧
      μ0 (TT + 2 * x + 1) = (((sr2lnkreZ hk hL nc om η N es).famIx t (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) t
        (sr2lnkreZ hk hL nc om η N es) x) : ℕ) : ℤ) := by
    intro x hx
    have := sr2lnkreDn18_hcells hk hL nc om η N es (Rs := Rs) (TT := TT) (nT := nT) (t := t)
      (M1 := sr2lnkrtEdCsM (PB + D) 0 vals μ) hnT hRsT x hx
    rw [hμ0, htv']
    exact this
  have hAtoms : numR ≤ lim.space ∧ numJ ≤ lim.space ∧
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nPv ≤ lim.space ∧ nT ≤ lim.space ∧
      numR + numJ + numJ ≤ lim.space := by
    obtain ⟨z1, z2, z3, z4⟩ := sr2lnkreDn18_Zs_atoms (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc)
      (WE0 := sr2lnkreWE0 L nc) (WE1 := sr2lnkreWE1 L nc) (HY := sr2lnkreHY L nc) (FTl := sr2lnkreWF L nc) (OTl := sr2lnkreWO L nc)
      (FV := sr2lnkreFV L nc) (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc) (FF := sr2lnkreFF L nc)
      (Λ := sr2lnkreΛ L) (ks := ks) (t := t) (Kc := Kc) (FR := FR) (nT := nT) (nF := nF) (nB := nB) (DW := DW)
      (B := sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB)) (Wn := sr2lnkreDn18WnC L nc) (J := J) (Dm := Dm) (Wm := Wm)
      (X := Xv) (wm := sr2lnkreWm L nc) (wmV := wmV) (wf := wf) (wm0 := wm0) (wm1 := wm1) (we0 := we0)
      (we1 := we1) (wy := wy) (numR := numR) (numJ := numJ)
      (nPv := (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nPv) (w := 1 + L.nb)
      (cap := numR * numJ * nT) (PA := PA) (pO := L.np - 1)
    have := HN.hZM
    unfold sr2lnkreZb at this
    clear * - this z1 z2 z3 z4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hRSn : numR + numJ + numJ ≤ lim.space := hAtoms.2.2.2.2
  have hPoolLt : ∀ j < numJ, POOL + j < PB := fun j hj =>
    lt_of_lt_of_le (Nat.add_lt_add_left hj _) a3
  have H := sr2lnkrePlH_inst (inst := inst) (μ0 := μ0) (Rs := Rs) (pool := pool) (lim := lim) (Pg := Q) (d := dp + 3 + 1) (iPrep := hb + 15) (iE := hb + 16)
    (iF := hb + 17) (iS := hb + 18) (iA := hb + 19) (iV := hb + 20) (iDiv := nl + 1) (iPow := nl + 2) (iLog := nl)
    (iRecv := hb + 21) (iFr := hb + 22) (iSr := hb + 23) (iAr := hb + 25) (iVr := hb + 26) (iFlag := hb + 24)
    (hp := HAt.hPrep) (hf := HAt.hF) (hs := HAt.hS) (hE := HAt.hE) (hA := HAt.hA) (hV := HAt.hV)
    (hdiv := HAt.hdiv) (hpow := HAt.hpow) (hlog := HAt.hlog) (hpR := HAt.hRecv) (hfR := HAt.hFr) (hsR := HAt.hSr)
    (hFlp := HAt.hFlag) (hAp := HAt.hAr) (hVp := HAt.hVr) (H := SvH)
    (hDE := by rw [hD]; exact sr2lnkreD_geEf L nc om) (hDA := by rw [hD]; exact sr2lnkreD_geSgA L nc om)
    (hDV := by rw [hD]; exact sr2lnkreD_geSv L nc om) (hsp := hspD) (hd := by clear * - hdp; omega)
    (hC0 := hC0) (hC1 := hC1) (hC2 := hC2) (hC3 := hC3) (hC4 := hC4) (hC5 := hC5) (h9 := hC9) (h10 := hC10)
    (hC11 := hC11) (hC12 := hC12) (hC13 := hC13) (h14 := hC14) (h15 := hC15) (hC16 := hC16) (h17 := hC17)
    (hC18 := hC18) (hCo := fun k _ => Or.inr (Nat.le_add_right _ _)) (hCS := c4) (hDW := c1) (hDL := c2)
    (hDd := Or.inl (le_of_eq a8))
    (hZB := fun a ha hb => by
      unfold sr2lnkrtEdPqZd at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> clear * - h1 hb a6 a7 a8 <;> omega)
    (hZR := fun a ha c hc => by
      unfold sr2lnkrtEdPqZd at ha
      obtain ⟨hc1, hc2 | hc2 | hc2⟩ := hc <;>
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> clear * - h2 hc2 a7 a8 a9 b6 b7 b8 <;> omega)
    (hDLo := fun i _ => Or.inr (by clear * - a6 a7 a8; omega))
    (hDWo := Or.inr (le_trans a6 (le_trans (Nat.le_add_right _ _) a7))) (hDWM := c3)
    (lo := csr.lOff)
    (hlo := fun idx h => by
      rw [hbel _ (lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left h _) hLOo) (le_trans hO.le (Nat.le_add_right _ _)))]
      exact csr.hlOff_mem idx h)
    (hloS := sr2lnkreDn18_lOff_le csr hroom) (hLOB := a2) (hne := sr2lnkreDn18_hne csr hroom)
    (hpool := fun j hj => by
      rw [hbel _ (lt_of_lt_of_le (hPoolLt j hj) (Nat.le_add_right _ _))]
      rw [hpooldef]; simp only [dif_pos hj]
      exact hpre.pool.1 ⟨j, hj⟩)
    (hpX := fun j hj => by
      rw [hpooldef]; simp only [dif_pos hj]
      exact (π ⟨j, hj⟩).isLt.le.trans hnPX)
    (hPj := c8) (hPo := fun j hj => Or.inl (hPoolLt j hj)) (hRX := Nat.le_succ_of_le hRX') (hRS := hRSn)
    (hRsC := hRsC) (hRsP := hRsP) (hRsF := hRsF) (hRsL := hRsL) (hRsO := hRsO) (hRsB := hRsB) (hRsZ := hRsZ)
    (hRsR := hRsR) (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := N) (es := es) (π := π)
    (rd := Sr2lcRd.ofCsr csr) (φ := φ)
    (rowR := sr2lnkreRowR hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ
      (sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB)))
    (rowS := sr2lnkreRowS hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) (rowX := fun _ => [])
    (rf := sr2lnkreRf hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ)
    (hnPv := rfl) (hTab := rfl) (hMeta := rfl) (hWF := rfl) (hWO := rfl) (hHY := rfl) (hWM0 := rfl)
    (hWM1 := rfl) (hWE0 := rfl) (hWE1 := rfl) (hFV := rfl) (hFA := rfl) (hFT := rfl) (hFF := rfl) (hΛ := rfl)
    (hLw := rfl) (hpO := rfl) (SM := SM) (HN := HN) (hcells := hcells) (hrf := HEq.rfl) (hrowR := HEq.rfl)
    (hrowS := HEq.rfl) (hrowX := rfl) (hTp := hTp)
  have toW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) HN.hsw
  have hNT : nT = sr2lnkreNT hk hL nc om η N es := by rw [hnT, ht]
  have hWd : ∀ a, ((PB ≤ a ∧ a < PB + D) ∨ sr2lnkrtEdPqZd DW DL nB a) →
      ¬ sr2lnkrtEdRwT REC SIDE EX (1 + L.nb) (numR * numJ * nT) a := by
    intro a ha hT
    unfold sr2lnkrtEdPqZd at ha
    unfold sr2lnkrtEdRwT at hT
    clear * - ha hT a5 a8 a9 b6 b7 b8
    omega
  have hWdE : ∀ a, ((PB ≤ a ∧ a < PB + D) ∨ sr2lnkrtEdPqZd DW DL nB a) → PB ≤ a := by
    intro a ha
    rcases ha with ha | ha
    · exact ha.1
    · unfold sr2lnkrtEdPqZd at ha
      clear * - ha a8 a10
      omega
  have h0 : sr2lnkrtEdPqG Rs μ0 μ2 := by
    rw [hμ0]
    obtain ⟨hr1, hr2⟩ := hRT
    exact sr2lnkre_fill_rd (Bk := fun a => PB ≤ a ∧ a < PB + D) hRsB hr1 hr2
  have hrun := sr2lnkreDn18_run_nT hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ (lim := lim) (Pg := Q)
    (p := hb + 6) (d := dp + 3) (iR := hb + 7) (iJ := hb + 8) (iD := hb + 9) (iPrep := hb + 15) (iX := hb + 10)
    (iRecv := hb + 21) (iTl := hb + 11) (iSort := hb + 12) (iScan := hb + 13) (iCls := hb + 14) (z := 7)
    (iDiv := nl + 1) (iPow := nl + 2) (iLog := nl)
    HAt.hP HAt.hR HAt.hJ HAt.hD HAt.hX HAt.hTl HAt.hsort HAt.hscan HAt.hcls HAt.hdiv HAt.hpow HAt.hlog (by norm_num)
    (C := PB + D) (EDG := PB) (OUTC := OUTC) (PBt := PBt) (GS := GS) (WS := WS)
    (W3 := sr2lnkreWn3 L nc * nB) (μ := μ2) hNT H hWd (fun a h => Or.inl h) hWdE h0 hNP
    ⟨HN.hsw, h100⟩ hkey3 (toW _ hAtoms.1) (toW _ hAtoms.2.1) (toW _ hAtoms.2.2.1) HN.hcw
    (toW _ hAtoms.2.2.2.1) (le_trans (by exact_mod_cast (by omega : 1 + L.nb ≤ 12 + (1 + L.nb))) HN.hnw)
    hO o1 o2 o3 o4 o5 o6 o7 (by clear * - hdp; omega)
  refine hrun.mono le_rfl (fun res μ' h => ?_)
  rw [hlenE, hLoc]
  exact sr2lnkreDn18_phase hlo h

end HPh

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
# `sr2lnkra_ed_done`: the `meets` field, skeleton (`ModSr2LayNestedKindRamEdDn18n`)

Prefix `sr2lnkreDn18`. Agent EB3.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the context record is stored (the literal of `sr2lnkreDn18_assemble`). -/
def sr2lnkreDn18M1 (EDG D bnd np nT nB nF PA numR numJ nP POOL FR LO pO nb Wn3 : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  sr2lnkrtEdCsM (EDG + D) 0 (sr2lnkrtEdTopBVals EDG (12 + (1 + nb)) (EDG + bnd + (np + 16))
    (EDG + bnd + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) +
      8 * (numR * numJ * nT + 1))
    (EDG + bnd + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) +
      8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) * (1 + nb)) (1 + nb)
    (EDG + bnd) FR POOL LO numJ numR (max nP PA) (PA * nF * 2 ^ (Wn3 * nB))
    (EDG + (D + 19) + 2 * nT) (EDG + (D + 19) + 2 * nT + 3 * nB) (EDG + (D + 19)) (3 * nB + 8) pO) μ

section Meets

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ} (om : Sr2lnkxOm L nc)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
theorem sr2lnkreDn18_meets (hom : Sr2lnkxOmOK L nc om) (hnc : 0 < nc) {m : ℕ} (har : Sr2Arity S m) {η : ℚ} (hη : 0 < η)
    {nX : ℕ} {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX)
    {Q : Program} {nl i hb : ℕ}
    (hAt : Sr2lnkraAt Q nl i hb (sr2lnkreEnt m hb (sr2lnkrmM L.nb))
      (sr2lnkreDn18H L nc om η nl hb (sr2lnkrmNp L.nb nX)))
    {c d : ℕ} (hc : sr2lnkreD L nc om + 40 + 9 * L.nb ≤ c) (hd : sr2lnkreEAK0 L nc η + 4 ≤ d)
    {N0 : ℕ} (hN0 : max (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (sr2lnkreDn20Cst L nc om) ≤ N0) :
    Sr2lnkraEdC S L hk hL nc om η Q i (sr2lnkrmNp L.nb nX) c d (sr2lnkraPar L nc η nX ssX)
      (sr2lnkreNeed (L.nb + 11) (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η))
      (sr2lnkreDn18PT hk hL om η) N0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN hpre hpe hDg hFR hO hseg hOk
  have hN' : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hCst : sr2lnkreDn20Cst L nc om ≤ N := (le_max_right _ _).trans (hN0.trans hN)
  have hdom := hpre.dom
  have hm : es.length = m := by simpa using har _ hdom
  have HAt := sr2lnkreDn18H_at L nc om hAt
  obtain ⟨t, ht⟩ : ∃ t, t = sr2lnksT L nc η N es := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = (sr2lnkreΓ hk hL nc om η N es).Kc := ⟨_, rfl⟩
  obtain ⟨ks, hks⟩ : ∃ ks, ks = (sr2lnkreΓ hk hL nc om η N es).ks := ⟨_, rfl⟩
  obtain ⟨nT, hnT⟩ : ∃ nT, nT = (sr2lnkreZ hk hL nc om η N es).nTag t := ⟨_, rfl⟩
  obtain ⟨nF, hnF⟩ : ∃ nF, nF = (sr2lnkreZ hk hL nc om η N es).nFam t := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ nB, nB = (sr2lnkreZ hk hL nc om η N es).nBlk t := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ PA, PA = (sr2lnkreΓ hk hL nc om η N es).PA t := ⟨_, rfl⟩
  obtain ⟨nPv, hnPv⟩ : ∃ nPv, nPv = max nP PA := ⟨_, rfl⟩
  have sz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN' hpre (nPv := nPv) (by rw [hnPv, hPA, ht])
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc :=
      Nat.mul_pos (sr2lnkK_pos L) (Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L)))
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN'
  have hN1 : 1 ≤ N := by omega
  have hCst' := hCst
  unfold sr2lnkreDn20Cst sr2lnkreEACst at hCst'
  have hy1 := Nat.two_pow_pos (sr2lnkreWm L nc)
  have hz1 := Nat.two_pow_pos (sr2lnkreWn3 L nc)
  have hWN : sr2lnkreWn3 L nc ≤ N := by clear * - hCst' hy1 hz1; omega
  have hpON : L.np - 1 ≤ N := by clear * - hCst' hy1 hz1; omega
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sr2lnkre_inst_bounds hk hL hnc om hη.le hN' hdom hWN
  have hmono : ∀ x, x ≤ N ^ sr2lnkreK0 L nc η → x ≤ N ^ sr2lnkreEAK0 L nc η := fun x hx =>
    hx.trans (Nat.pow_le_pow_right hN1 (sr2lnkreEAK0_ge L nc η))
  have hnTb : nT ≤ N ^ sr2lnkreEAK0 L nc η := by rw [hnT, ht]; exact hmono _ b1
  have hnFb : nF ≤ N ^ sr2lnkreEAK0 L nc η := by rw [hnF, ht]; exact hmono _ b2
  have hPAb : PA ≤ N ^ sr2lnkreEAK0 L nc η := by rw [hPA, ht]; exact hmono _ b3
  have hnBb : nB ≤ N ^ sr2lnkreEAK0 L nc η := by rw [hnB, ht]; exact hmono _ b4
  have hWb : 2 ^ (sr2lnkreWn3 L nc * nB) ≤ N ^ sr2lnkreKw L nc η := by rw [hnB, ht]; exact b5
  have hnT1 : 1 ≤ nT := by rw [hnT]; exact sr2lnkre_nTag_pos hk hL nc om η N es t
  have hnPA : nP ≤ PA := by
    have h := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hdom (sr2lnkq_Lr hk hL nc hη.le hN') om
      hpre.pool.2.2.2.2.2.1
    rw [hPA, ht]; exact h.le
  have hPs : sr2lkrwPs N numR numI numJ w = [N, numR, numI, numJ, 2 ^ w] := rfl
  rw [hPs] at hseg hOk ⊢
  set bnd := sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] with hbnd
  set np := sr2lnkrmNp L.nb nX with hnp
  have hOk' : (sr2lnkreNeed L.nb (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η) [N, numR, numI, numJ, 2 ^ w]).Ok lim
      (EDG + bnd + (np + 22 + L.nb)) dp := by
    refine hOk.mono ?_ ?_ ?_
    · simp only [sr2lnkreNeed, sr2bd2Need]; exact sr2lnkre_pb_mono (by omega) le_rfl
    · simp only [sr2lnkreNeed, sr2bd2Need]
      rw [sr2lnkre_pb_def, sr2lnkre_pb_def]
      have hM : 1 ≤ ((N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))) ^
          (6 * sr2lnkreEAK0 L nc η + 3 * sr2lnkreKw L nc η + 2) := Nat.one_le_pow _ _ (by positivity)
      generalize ((N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))) ^
          (6 * sr2lnkreEAK0 L nc η + 3 * sr2lnkreKw L nc η + 2) = Mk at hM ⊢
      have h2 : 22 + L.nb ≤ 2 ^ (60 + 2 * L.nb) := by
        have := Nat.lt_two_pow_self (n := 60 + 2 * L.nb)
        have h3 : 2 ^ 6 ≤ 2 ^ (60 + 2 * L.nb) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have e : 2 ^ (60 + 2 * (L.nb + 11)) = 2 ^ (60 + 2 * L.nb) * 2 ^ 22 := by rw [← pow_add]; congr 1
      rw [e]
      have : 2 ^ (60 + 2 * L.nb) * Mk + 2 ^ (60 + 2 * L.nb) * Mk ≤ 2 ^ (60 + 2 * L.nb) * 2 ^ 22 * Mk := by
        have : 2 ≤ 2 ^ 22 := by norm_num
        nlinarith [Nat.zero_le (2 ^ (60 + 2 * L.nb) * Mk)]
      nlinarith [Nat.mul_le_mul h2 hM]
    · simp only [sr2lnkreNeed, sr2bd2Need]; exact Nat.add_le_add_left (sr2lnkre_pb_mono (by omega) le_rfl) _
  have hnums := sr2lnkre_nums (lim := lim) (fr := EDG + bnd + (np + 22 + L.nb)) (dp := dp) (nb := L.nb) (nB := nB)
    hN2 hnTb hPAb hnFb hnPA hWb b6 hOk'
  obtain ⟨hlo, hcap⟩ := sr2lnkre_out_bnd (D := sr2lnkreD L nc om) (nb := L.nb) (nB := nB)
    (K0 := sr2lnkreEAK0 L nc η) (c := c) (d := d) (numR := numR) (numI := numI) (numJ := numJ) (w := w)
    hN2 hnTb hnBb hc hd
  rw [← hbnd] at hlo hcap
  have hcl := sr2lnkre_cells hk hL nc om hη hX hdom (P := EDG + bnd) (ν := μ) hseg
  obtain ⟨hcA, hcT, hcF, hcB⟩ := hcl
  have hpO : L.np - 1 ≤ lim.space := by
    have := sr2lnkreDn20_le_space (hOk := hOk') (x := N) (K := 1) (by rw [pow_one]) (by omega)
    omega
  have hnp' : sr2lnkrmM L.nb + 15 ≤ np + 22 + L.nb := by
    have := sr2lnkre_np_ge L.nb nX; rw [hnp]; omega
  obtain ⟨hnd, hset, hlen⟩ := sr2lnkre_enum hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ
  have hlen2 : (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnkreY hk hL nc om η N es φ) inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)).length ≤ numR * numJ * nT := by
    rw [hnT, ht]; exact sr2lnkre_trips_le inst _ _ hnd hset hlen
  have HN := sr2lnkreDn20_callNum hk hL nc om hnc hη.le hN' hdom (lim := lim)
    (Tab := sr2lnkrfTab L nc om) (Meta := sr2lnkrfMeta L nc) (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc)
    (WE0 := sr2lnkreWE0 L nc) (WE1 := sr2lnkreWE1 L nc) (HY := sr2lnkreHY L nc) (FTl := sr2lnkreWF L nc)
    (OTl := sr2lnkreWO L nc) (FV := sr2lnkreFV L nc) (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc)
    (FF := sr2lnkreFF L nc) (Λ := sr2lnkreΛ L) (ks := ks) (mo := sr2lnkrmM L.nb) (C := EDG + sr2lnkreD L nc om)
    (P := EDG + bnd) (t := t) (Kc := Kc) (FR := FR) (nT := nT) (nF := nF) (nB := nB)
    (M := lim.space) (DW := sr2lnkreEADW EDG (sr2lnkreD L nc om) nT)
    (TT := sr2lnkreEATT EDG (sr2lnkreD L nc om)) (pO := L.np - 1)
    (B := sr2lnkreEAB PA nF (sr2lnkreWn3 L nc) nB) (Wn := sr2lnkreDn18WnC L nc) (J := 6 * L.nb)
    (Dm := sr2lnkreDn18Dm L nc η N) (Wm := sr2lnkreDn18Wm L nc om η N) (Rm := sr2lnkreTbR L nc)
    (X := sr2lnkreDn18X L nc η N) (wm := sr2lnkreWm L nc) (wmV := sr2lnkreWm L nc) (wf := sr2lnkreWm L nc)
    (wm0 := sr2lnkreWm L nc) (wm1 := sr2lnkreWm L nc) (we0 := sr2lnkreWm L nc) (we1 := sr2lnkreWm L nc)
    (wy := sr2lnkreWm L nc) (numR := numR) (numJ := numJ) (nPv := nPv)
    (REC := sr2lnkreEAREC EDG bnd (np + 22 + L.nb))
    (SIDE := sr2lnkreEASIDE EDG bnd (np + 22 + L.nb) (numR * numJ * nT))
    (EX := sr2lnkreEAEX EDG bnd (np + 22 + L.nb) (numR * numJ * nT) L.nb) (w := 1 + L.nb)
    (cap := numR * numJ * nT) (PB := EDG) (D := sr2lnkreD L nc om) (PA := PA)
    (TF := sr2lnkreRxTF (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc) t Kc ks nB (sr2lnkreDn18X L nc η N)
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18Wm L nc om η N)
      (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc))
    (TA := 1080)
    (TV := sr2lnkreRxTV (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc) t Kc ks nB
      (sr2lnkreDn18X L nc η N) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18Wm L nc om η N)
      (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc) (sr2lnkreDn18WnC L nc))
    hCst sz rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hKc hks ht hnT hnF hnB hPA
    (fun g hg => by rw [sr2lnkreWF_get L nc hg]; rfl) (sr2lnkreWF_length nc)
    (fun g hg => by rw [sr2lnkreWO_get L nc hg]; rfl) (sr2lnkreWO_length nc)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (by unfold sr2lnkreEAfr; omega) rfl rfl rfl rfl rfl hlo hOk'
    le_rfl (by norm_num) le_rfl
  have hX0 : sr2lnkrfdPkX L nc η N ≤ sr2lnkreDn18X L nc η N :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hAtS := sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN' hdom
  have hnTX0 : nT ≤ sr2lnkreDn18X L nc η N := by
    have h1 : nT ≤ N ^ sr2lnkrfdPkKa L nc η := by rw [hnT, ht]; exact hAtS.hnT
    have h2 : N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η N :=
      Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans hX0)
  have hXA0 : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ sr2lnkreDn18X L nc η N + 1 := by
    rw [hKc, hks, ht]; exact (sz.hpA.trans hX0).trans (Nat.le_succ _)
  have hfrS : EDG + bnd + (np + 22 + L.nb) ≤ lim.space := by
    have := sr2lnkreDn20_le_space (hOk := hOk') (x := 0) (K := 0) (by simp) (by omega)
    omega
  have hFRS : FR ≤ lim.space := by omega
  have hkOff : (sr2lnkreΛ L).kOff = 39 + (sr2lnkreΛ L).G := by
    show sr2lnkrmM L.nb + 32 = 39 + L.nb
    simp [sr2lnkrmM]; omega
  obtain ⟨len, hlenE⟩ : ∃ len, len = (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnkreY hk hL nc om η N es φ) inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)).length := ⟨_, rfl⟩
  rw [← hlenE] at hlen2
  obtain ⟨Loc, hLoc⟩ : ∃ Loc : (ℕ → ℤ) → ℕ → ℕ → Prop, Loc = fun μ' CLS END =>
    Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
      (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
        fun c => (c.pop, c.sig)) := ⟨_, rfl⟩
  refine (sr2lnkreDn18_assemble (lim := lim) (Q := Q) (i := i) (iA := hb) (iPow := nl + 2) (iB := hb + 1)
    (iTT := hb + 2) (iPh := hb + 6) (dp := dp) (m := m) (M := sr2lnkrmM L.nb) (D := sr2lnkreD L nc om)
    (np := np + 22 + L.nb) (pO := L.np - 1) (Wn3 := sr2lnkreWn3 L nc) (nb := L.nb) hAt.2.2.2.1 HAt.hTA HAt.hpow
    HAt.hB csr (N := N) (POOL := POOL) (SLOTS := SLOTS) (FR := FR) (OUTC := OUTC) (EDG := EDG) (nT := nT)
    (nB := nB) (PA := PA) (nF := nF) (c := c) (d := d) (K0 := sr2lnkreEAK0 L nc η) (Kw := sr2lnkreKw L nc η)
    es hm hN2 hnTb hPAb hnFb hnPA hnBb hWb b6 hnT1 hnp' hpO hc hd hOk'
    (by rw [hnT, ht]; exact hcT) (by rw [hnB, ht]; exact hcB) (by rw [hPA, ht]; exact hcA)
    (by rw [hnF, ht]; exact hcF)
    (TT1 := sr2lnkreDn18TT1 hk hL om (sr2lnkreHY L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) η N es)
    (TP := sr2lnkrtEdTopPT numR numJ nT
      (sr2lnkreDn18Tp hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreHY L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) (sr2lnkreDn18Dm L nc η N)
        (sr2lnkreTbR L nc) η N es)
      (sr2lnkreDn18Tr hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
        (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
        (sr2lnkreDn18Wm L nc om η N) (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc)
        (sr2lnkreDn18WnC L nc) η N es)
      (numR * numJ * nT) L.nb)
    (RT := sr2lnkreTvPost EDG (sr2lnkreD L nc om) (EDG + (sr2lnkreD L nc om + 19)) (2 * nT)
      (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t Kc ks r : ℤ))
      (sr2lnkreDn18M1 EDG (sr2lnkreD L nc om) bnd (np + 22 + L.nb) nT nB nF PA numR numJ nP POOL FR csr.L_OFF (L.np - 1) L.nb
        (sr2lnkreWn3 L nc) μ))
    (R := Sr2lnkrePost (numR * numJ * nT) L.nb EDG OUTC len Loc μ) ?hTT ?hPh).mono ?hT ?hP
  case hT =>
    have hR := hpre.size.1
    have hJ := hpre.size.2.2.1
    unfold sr2lnkreDn18PT sr2lnkreDn18T sr2lnkreEdT
    refine le_trans (le_trans (sr2lnkreTot_le (sr2lnkreWn3 L nc) nB _ _ _ L.nb numR numJ nT hnT1)
      (le_of_eq (show _ = sr2lnkreTB (sr2lnkreWn3 L nc) nB _ _ _ L.nb numR numJ nT from rfl))) ?_
    subst ht
    subst hnB hnT
    exact sr2lnkreTB_mono hR hJ le_rfl le_rfl
  case hP =>
    intro res μ' h
    have := sr2lnkrePost_contract (hlen := hlen2) (hbnd := hcap) res μ' h
    rw [hLoc] at this
    exact this
  case hTT =>
    have hh := sr2lnkreDn18_hTT_inst hk hL nc om hη hX hdom (lim := lim) (Q := Q) (nl := nl) (hb := hb)
      (np := sr2lnkrmNp L.nb nX) (dpt := dp + 3) (FTl := sr2lnkreWF L nc) (OTl := sr2lnkreWO L nc)
      (nW := 12 + (1 + L.nb)) (POOL := POOL) (LO := csr.L_OFF) (DL := sr2lnkreEADL EDG (sr2lnkreD L nc om) nT nB)
      (nWD := 3 * nB + 8) (np1 := L.np - 1) (μ := μ)
      (T1 := sr2lnkreDn18TT1 hk hL om (sr2lnkreHY L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) η N es)
      HAt HN rfl rfl rfl rfl ht hKc hnT hnF hnB hks hseg
      (le_refl _) (Nat.add_assoc _ _ _).symm (by have := hlo; clear * - this; unfold sr2lnkreEATT; omega) hFRS hnTX0 hXA0
      (by have := hnums.depth; clear * - this; omega)
      (le_of_eq (by unfold sr2lnkreDn18TT1; rw [hKc, hks, hnT, ht]))
    rw [hnPv] at hh
    exact hh
  case hPh =>
    intro r μ2 hRT
    have hSvf := sr2lnkreDn18_svfacts hk hL nc om hnc hη.le hN' hdom (lim := lim) (t := t) (Kc := Kc) (ks := ks)
      (X := sr2lnkreDn18X L nc η N) (Dm := sr2lnkreDn18Dm L nc η N) (Wm := sr2lnkreDn18Wm L nc om η N)
      (wm := sr2lnkreWm L nc) hCst ht hKc hks rfl rfl rfl rfl ⟨nP, numR, numJ, nPv, sz⟩ hOk'
    obtain ⟨hcwW, hWm0, hTbM, hfdD, hpkDm⟩ := hSvf
    have hnd' : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd = nB * (nT + nF) := by
      rw [hnB, hnT, hnF, ht]; rfl
    have eKB : sr2lnkreKB hk hL nc om η N es (sr2lnkreWn3 L nc * nB) = PA * nF * 2 ^ (sr2lnkreWn3 L nc * nB) := by
      unfold sr2lnkreKB; rw [hPA, hnF, ht]
    have hNP : (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤ sr2lnkreWn3 L nc * nB := by
      have e : (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) =
          3 * nB * sr2lnkreDn18WnC L nc := by
        rw [hnB, ht, ← sr2lnkreDn18_nktW_eq hk hL nc om (η := η) (N := N) (es := es)]
        unfold Sr2lnkdSplit.nBlk Sr2lnklGeo.nktNPos; ring
      rw [e]
      have := sr2lnkreDn18WnC_le L nc
      unfold sr2lnkreWn3
      nlinarith [Nat.zero_le nB]
    have hTpE : sr2lnkrePqT (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t Kc ks nB (sr2lnkreDn18X L nc η N) (sr2lnkreWm L nc) (sr2lnkreDn18Dm L nc η N)
        (sr2lnkreTbR L nc) PA ≤ sr2lnkreDn18Tp hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
        (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc)
        (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc) η N es := by
      apply le_of_eq
      unfold sr2lnkreDn18Tp
      rw [hnB, hPA, ht, hKc, hks]
    have eTr : sr2lnkrtEdRvT (12 + (1 + L.nb)) (sr2lnkreRxTF (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
        (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        t Kc ks nB (sr2lnkreDn18X L nc η N)
        (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18Wm L nc om η N)
        (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc)) 1080
        (sr2lnkreRxTV (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
          (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc) t Kc ks nB
          (sr2lnkreDn18X L nc η N) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
          (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18Wm L nc om η N)
          (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc) (sr2lnkreDn18WnC L nc)) =
        sr2lnkreDn18Tr hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
          (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
          (sr2lnkreDn18Wm L nc om η N) (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc)
          (sr2lnkreDn18WnC L nc) η N es := by
      unfold sr2lnkreDn18Tr
      rw [hnB, ht, hKc, hks]
    have hh := sr2lnkreDn18_hPh_inst hk hL nc om hom csr π hpre φ (Q := Q) (nl := nl) (hb := hb) (np := sr2lnkrmNp L.nb nX)
      (dp := dp) (FTl := sr2lnkreWF L nc) (OTl := sr2lnkreWO L nc) (bnd := bnd) (np' := np + 22 + L.nb)
      (PBt := EDG + bnd + (np + 22 + L.nb)) (GS := sr2lnkreEAGS EDG bnd (np + 22 + L.nb) (numR * numJ * nT))
      (WS := sr2lnkreEAWS EDG bnd (np + 22 + L.nb) (numR * numJ * nT))
      (Tp := sr2lnkreDn18Tp hk hL om (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreHY L nc) (sr2lnkreDn18X L nc η) (sr2lnkreWm L nc) (sr2lnkreDn18Dm L nc η N) (sr2lnkreTbR L nc) η N es)
      (DL := sr2lnkreEADL EDG (sr2lnkreD L nc om) nT nB) (len := len) (Loc := Loc)
      HAt HN rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hnPv rfl rfl ht hKc hnT hnF hnB hks hPA
      (fun g hg => by rw [sr2lnkreWF_get L nc hg]; rfl) (fun g hg => by rw [sr2lnkreWO_get L nc hg]; rfl)
      rfl rfl rfl rfl rfl hlo rfl (by rw [hnp]; unfold sr2lnkrmNp sr2lnkrmX; omega)
      (by unfold sr2lnkreEAREC; omega) rfl rfl rfl (by clear * - hcap; omega) hO (by rw [← hnd']; exact hFR) hDg hTpE hseg hη hX hdom (by rw [eKB]; rfl) hnT1
      (by rw [hPA, ht]; exact sr2lnkre_PA_pos hk hL nc om η N es _) hnums.depth hnums.hundred
      (by rw [eKB]; exact hnums.key3) hNP (sz.hP.trans hX0) (sz.hR.trans hX0)
      (le_trans (by exact sz.hrad) hpkDm) hcwW hWm0 hTbM hfdD hlenE hLoc
    rw [hnPv] at hh
    exact (hh r μ2 hRT).mono (le_of_eq (by rw [eTr])) (fun _ _ h => h)

end Meets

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
# `sr2lnkra_ed_done`: the size facts of the cost field and the package (`ModSr2LayNestedKindRamEdDn18s`)

Prefix `sr2lnkreDn18`. Agent EB5.
`sr2lnkreDn18_sizes`: `hXge hXlog hWD hDm` of `sr2lnkreDn18_cost` for `N >= 2^(K Bp)` (constants are bounded by `N^const`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkreDn18_lg {x N a K1 : ℕ} (hN : 1 ≤ N) (h : x ≤ N ^ a) (ha : a ≤ K1) :
    Nat.log2 x ≤ K1 * (Nat.log2 N + 1) :=
  (sr2lnkre_log_mono h).trans ((sr2lnkre_log_pow hN).trans (Nat.mul_le_mul_right _ ha))

theorem sr2lnkreDn18_cle {N c : ℕ} (hN : 2 ≤ N) : c ≤ N ^ c :=
  (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hN c)

section Sizes

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)

theorem sr2lnkreDn18_Xeq (N : ℕ) :
    sr2lnkreDn18X L nc η N = N ^ (sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η) := by
  unfold sr2lnkreDn18X sr2lnkrfdPkX
  rw [← pow_mul, ← pow_add]

theorem sr2lnkreDn18_K0ge :
    sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η + sr2lnkreWm L nc + sr2lnkreTbW L nc om + 2 ≤
      sr2lnkreDn18K0 L nc om η := by
  have h1 := sr2lnkreDn18_Cs L nc om η
  unfold sr2lnkreDn18K0
  have hE : sr2lnkreWm L nc + sr2lnkreTbW L nc om ≤ sr2lnkreEACst L nc om := by
    unfold sr2lnkreEACst
    generalize 2 ^ sr2lnkreWm L nc = a
    generalize 2 ^ sr2lnkreWn3 L nc = b
    omega
  omega

variable {L nc om η}

theorem sr2lnkreDn18_Dm_le {N : ℕ} (hN : 2 ≤ N) :
    sr2lnkreDn18Dm L nc η N ≤ N ^ (sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η + sr2lnkreWm L nc) := by
  unfold sr2lnkreDn18Dm
  rw [sr2lnkreDn18_Xeq]
  calc _ ≤ N ^ (sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η) * N ^ sr2lnkreWm L nc :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hN _)
    _ = _ := (pow_add _ _ _).symm

theorem sr2lnkreDn18_WD_le {N : ℕ} (hN : 2 ≤ N) :
    sr2lnkreDn18Wm L nc om η N + sr2lnkreDn18Dm L nc η N ≤
      N ^ (sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η + sr2lnkreWm L nc + sr2lnkreTbW L nc om + 2) := by
  set a := sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η with ha
  set E := a + sr2lnkreWm L nc + sr2lnkreTbW L nc om with hE
  have hN1 : 1 ≤ N := by omega
  have d1 : sr2lnkreDn18Dm L nc η N ≤ N ^ E :=
    (sr2lnkreDn18_Dm_le hN).trans (Nat.pow_le_pow_right hN1 (by omega))
  have d2 : sr2lnkrfdPkX L nc η N ≤ N ^ E := by
    unfold sr2lnkrfdPkX
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hN1 (by omega)
  have d3 : sr2lnkreTbW L nc om ≤ N ^ E :=
    (sr2lnkreDn18_cle hN).trans (Nat.pow_le_pow_right hN1 (by omega))
  have d4 : 4 ≤ N ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  unfold sr2lnkreDn18Wm
  have : N ^ (E + 2) = N ^ E * N ^ 2 := pow_add _ _ _
  have e : a + sr2lnkreWm L nc + sr2lnkreTbW L nc om + 2 = E + 2 := by omega
  rw [e, this]
  nlinarith [Nat.zero_le (N ^ E)]

theorem sr2lnkreDn18_sizes (N : ℕ) (hN : 2 ≤ N) :
    sr2lnkrpd2X L nc η N ≤ sr2lnkreDn18X L nc η N ∧
    Nat.log2 (sr2lnkreDn18X L nc η N) ≤ sr2lnkreK1 L nc η (sr2lnkreDn18K0 L nc om η) * (Nat.log2 N + 1) ∧
    Nat.log2 (sr2lnkreDn18Wm L nc om η N + sr2lnkreDn18Dm L nc η N) ≤
      sr2lnkreK1 L nc η (sr2lnkreDn18K0 L nc om η) * (Nat.log2 N + 1) ∧
    Nat.log2 (sr2lnkreDn18Dm L nc η N) ≤ sr2lnkreK1 L nc η (sr2lnkreDn18K0 L nc om η) * (Nat.log2 N + 1) := by
  have hN1 : 1 ≤ N := by omega
  have hK := sr2lnkreDn18_K0ge L nc om η
  have hK1 : sr2lnkreDn18K0 L nc om η ≤ sr2lnkreK1 L nc η (sr2lnkreDn18K0 L nc om η) := by
    unfold sr2lnkreK1; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sr2lnkrpd2X
    rw [sr2lnkreDn18_Xeq]
    refine Nat.pow_le_pow_right hN1 ?_
    unfold sr2lnkreK0
    omega
  · exact sr2lnkreDn18_lg hN1 (le_of_eq (sr2lnkreDn18_Xeq L nc η N)) (by omega)
  · exact sr2lnkreDn18_lg hN1 (sr2lnkreDn18_WD_le hN) (by omega)
  · exact sr2lnkreDn18_lg hN1 (sr2lnkreDn18_Dm_le hN) (by omega)

end Sizes

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done_of`: the wEdges package (`ModSr2LayNestedKindRamEdDn18t`)

Prefix `sr2lnkreDn18`. Agent EB5.
Values: `body = sr2lnkreEnt m hb (sr2lnkrmM L.nb)`, `H = sr2lnkreDn18H`, `c0 = D + 40 + 9 nb`, `d0 = sr2lnkreEAK0 + 4`,
`need = sr2lnkreNeed (nb + 11) (sr2lnkreEAK0) (sr2lnkreKw)`, `N0 = max (2^(K Bp)) Dn20Cst`, `cost = sr2lnkreDn18_cost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Pkg

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

theorem sr2lnkra_ed_done_of (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om) :
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)) := by
  refine ⟨{
    body := fun _ _ hb _ => sr2lnkreEnt m hb (sr2lnkrmM L.nb)
    H := fun η nl hb np => sr2lnkreDn18H L nc om η nl hb np
    c0 := fun _ => sr2lnkreD L nc om + 40 + 9 * L.nb
    d0 := fun η => sr2lnkreEAK0 L nc η + 4
    T := fun η N es => sr2lnkreDn18PT hk hL om η N es
    need := fun η => sr2lnkreNeed (L.nb + 11) (sr2lnkreEAK0 L nc η) (sr2lnkreKw L nc η)
    hneed := fun η _ => sr2lnkreNeed_poly _ _ _
    N0 := fun _ => max (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (sr2lnkreDn20Cst L nc om)
    cost := fun η hη _ => ?_
    meets := fun η Q nl i hb nX ssX hη hηE hX hAt c d hc hd => ?_ }⟩
  · have hs := fun N (hN : 2 ≤ N) => sr2lnkreDn18_sizes (L := L) (nc := nc) (om := om) (η := η) N hN
    have h2 : ∀ N : ℕ, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → 2 ≤ N := fun N hN =>
      le_trans (by
        have : 1 ≤ sr2lnkK L * sr2lnkBp L nc :=
          Nat.mul_pos (sr2lnkK_pos L) (Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L)))
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
    exact sr2lnkreDn18_cost hk hL om hset hF hnc hη (K0 := sr2lnkreDn18K0 L nc om η)
      (X := sr2lnkreDn18X L nc η) (Wm := sr2lnkreDn18Wm L nc om η) (Dm := sr2lnkreDn18Dm L nc η)
      (Wn := fun _ _ => sr2lnkreDn18WnC L nc)
      (fun N es hN _ => (hs N (h2 N hN)).1) (fun N es hN _ => (hs N (h2 N hN)).2.1)
      (fun N es hN _ => (hs N (h2 N hN)).2.2.1) (fun N es hN _ => (hs N (h2 N hN)).2.2.2)
      (fun N es _ _ => sr2lnkreDn18_Cs L nc om η) (by unfold sr2lnkreDn18K0; omega)
  · exact sr2lnkreDn18_meets hk hL om hom hnc har hη hX hAt hc hd le_rfl

end Pkg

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
# `sr2lnkra_fr_done`, polylog bounds on the time pieces (`ModSr2LayNestedKindRamFrDonePkC2`)

Prefix `sr2lnkrfdPc`. `sr2lnkrfdPL P f` : `f N es ≤ C (log₂ N + 1)^K` whenever `P N es`. Closure lemmas
(`const`, `add`, `mul`, `log2`) and the atoms `t`, `Kc`, `nBlk`; then every time piece of `T`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- Polylog bound, uniform on the predicate `P`. -/
def sr2lnkrfdPL (P : ℕ → List ℕ → Prop) (f : ℕ → List ℕ → ℕ) : Prop :=
  ∃ (C K : ℕ), ∀ N es, P N es → f N es ≤ C * (Nat.log2 N + 1) ^ K

section PLc

variable {P : ℕ → List ℕ → Prop}

theorem sr2lnkrfdPL_const (c : ℕ) : sr2lnkrfdPL P (fun _ _ => c) :=
  ⟨c, 0, fun _ _ _ => by simp⟩

theorem sr2lnkrfdPL_add {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrfdPL P f) (hg : sr2lnkrfdPL P g) :
    sr2lnkrfdPL P (fun N es => f N es + g N es) := by
  obtain ⟨C1, K1, h1⟩ := hf
  obtain ⟨C2, K2, h2⟩ := hg
  refine ⟨C1 + C2, K1 + K2, fun N es hP => ?_⟩
  have hl : 1 ≤ Nat.log2 N + 1 := by omega
  have a1 : (Nat.log2 N + 1) ^ K1 ≤ (Nat.log2 N + 1) ^ (K1 + K2) := Nat.pow_le_pow_right hl (by omega)
  have a2 : (Nat.log2 N + 1) ^ K2 ≤ (Nat.log2 N + 1) ^ (K1 + K2) := Nat.pow_le_pow_right hl (by omega)
  have := h1 N es hP
  have := h2 N es hP
  have b1 := Nat.mul_le_mul_left C1 a1
  have b2 := Nat.mul_le_mul_left C2 a2
  show f N es + g N es ≤ _
  rw [Nat.add_mul]
  omega

theorem sr2lnkrfdPL_mul {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrfdPL P f) (hg : sr2lnkrfdPL P g) :
    sr2lnkrfdPL P (fun N es => f N es * g N es) := by
  obtain ⟨C1, K1, h1⟩ := hf
  obtain ⟨C2, K2, h2⟩ := hg
  refine ⟨C1 * C2, K1 + K2, fun N es hP => ?_⟩
  calc f N es * g N es ≤ (C1 * (Nat.log2 N + 1) ^ K1) * (C2 * (Nat.log2 N + 1) ^ K2) :=
        Nat.mul_le_mul (h1 N es hP) (h2 N es hP)
    _ = C1 * C2 * (Nat.log2 N + 1) ^ (K1 + K2) := by ring

theorem sr2lnkrfdPL_mono {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrfdPL P f)
    (h : ∀ N es, P N es → g N es ≤ f N es) : sr2lnkrfdPL P g := by
  obtain ⟨C, K, hh⟩ := hf
  exact ⟨C, K, fun N es hP => (h N es hP).trans (hh N es hP)⟩

theorem sr2lnkrfdPL_log2 {x : ℕ → List ℕ → ℕ} (Ka : ℕ)
    (h : ∀ N es, P N es → x N es ≤ (N ^ Ka) ^ 8) :
    sr2lnkrfdPL P (fun N es => Nat.log2 (x N es)) := by
  refine ⟨8 * Ka, 1, fun N es hP => ?_⟩
  have hx := h N es hP
  rcases Nat.eq_zero_or_pos (x N es) with h0 | h0
  · simp [h0]
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have h2 : (N ^ Ka) ^ 8 ≤ 2 ^ ((Nat.log2 N + 1) * (Ka * 8)) := by
      rw [← pow_mul, pow_mul 2]
      exact Nat.pow_le_pow_left h1.le _
    have h3 : x N es < 2 ^ ((Nat.log2 N + 1) * (Ka * 8) + 1) := by
      have : 2 ^ ((Nat.log2 N + 1) * (Ka * 8)) < 2 ^ ((Nat.log2 N + 1) * (Ka * 8) + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have := (Nat.log2_lt (by omega)).2 h3
    calc Nat.log2 (x N es) ≤ (Nat.log2 N + 1) * (Ka * 8) := by omega
      _ = 8 * Ka * (Nat.log2 N + 1) ^ 1 := by ring

end PLc

section PcA

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)

include hk hL

/-- The validity predicate of the cost bounds. -/
def sr2lnkrfdPcP (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (nc : ℕ) (N : ℕ) (es : List ℕ) : Prop :=
  2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N ∧ S0.dom (es.map (srExchRate N))

theorem sr2lnkrfdPcA_t (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnksT L nc η N es) := by
  refine ⟨sr2lnkvKt L η, 1, fun N es hP => ?_⟩
  have h := sr2lnkv_tlog hk hL nc hnc hη (show S0.dom (sr2lnksXs N es) from hP.2)
  have hM := sr2lnkM_pos L
  show sr2lnksT L nc η N es ≤ _
  simp only [pow_one]
  nlinarith

theorem sr2lnkrfdPcA_Kc (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => (sr2lnkreΓ hk hL nc om η N es).Kc) := by
  refine ⟨L.nb * sr2lnkB L, 0, fun N es hP => ?_⟩
  have hdom' : S0.dom (sr2lnksXs N es) := hP.2
  have hLr := sr2lnkq_Lr hk hL nc hη hP.1
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  have := sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hks
  simpa using this

theorem sr2lnkrfdPcA_nBlk (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc)
      (fun N es => (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) := by
  have h := sr2lnkrfdPL_mul (sr2lnkrfdPL_mul (sr2lnkrfdPcA_t hk hL nc η hnc hη) (sr2lnkrfdPL_const L.nb))
    (sr2lnkrfdPcA_Kc hk hL nc om η hnc hη)
  refine sr2lnkrfdPL_mono h fun N es hP => ?_
  show (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ _
  unfold Sr2lnkdSplit.nBlk
  rw [sr2lnks_G]

end PcA

section PcB

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)

include hk hL

/-- Side goals of the log atoms: every size is at most `X`. -/
theorem sr2lnkrfdPcB_x (hnc : 0 < nc) (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hP : sr2lnkrfdPcP S0 L nc N es) :
    sr2lnkrfdPkX L nc η N ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 ∧
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 ∧
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 ∧
    ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 ∧
    (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 := by
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hP.1 hP.2
  have hw : ∀ x, x ≤ N ^ sr2lnkrfdPkKa L nc η → x ≤ (N ^ sr2lnkrfdPkKa L nc η) ^ 8 :=
    fun x hx => hx.trans (Nat.le_self_pow (by norm_num) _)
  refine ⟨le_rfl, hw _ hAt.fV, hw _ hAt.fA, hw _ hAt.fJ, ?_⟩
  rw [← sr2lnkrfd_hv_prod_PA hk hL nc om]
  exact hw _ hAt.fA

theorem sr2lnkrfdPcB_TH (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTH hk hL nc om η N es
      (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N)
      (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N)) := by
  have hT := sr2lnkrfdPcA_t hk hL nc η hnc hη
  have hK := sr2lnkrfdPcA_Kc hk hL nc om η hnc hη
  have hB := sr2lnkrfdPcA_nBlk hk hL nc om η hnc hη
  simp only [sr2lnkrfdPcTH, sr2lnkrfdHeT, sr2lnkrfdPrT, sr2lnkrfdPvT, sr2lnkrtEdSgPVT, sr2lnkrexrTR, sr2lnkrexmLdT, srLog2Steps]
  repeat' first
    | with_reducible exact sr2lnkrfdPL_const _
    | with_reducible exact hT
    | with_reducible exact hK
    | with_reducible exact hB
    | with_reducible apply sr2lnkrfdPL_add
    | with_reducible apply sr2lnkrfdPL_mul
    | with_reducible refine sr2lnkrfdPL_log2 (sr2lnkrfdPkKa L nc η) (fun N es hP => ?_)
  all_goals
    have hx := sr2lnkrfdPcB_x hk hL nc om η hnc hη hP
    first | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2


theorem sr2lnkrfdPcB_TC (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTC hk hL nc om η N es (sr2lnkrfdPkX L nc η N)) := by
  have hT := sr2lnkrfdPcA_t hk hL nc η hnc hη
  have hK := sr2lnkrfdPcA_Kc hk hL nc om η hnc hη
  have hB := sr2lnkrfdPcA_nBlk hk hL nc om η hnc hη
  simp only [sr2lnkrfdPcTC, sr2lnkrtEdStTgT, srLog2Steps, sr2lnkrexmLdT, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrtEdDwFdT, sr2lnkrtEdSgPVT]
  repeat' first
    | with_reducible exact sr2lnkrfdPL_const _
    | with_reducible exact hT
    | with_reducible exact hK
    | with_reducible exact hB
    | with_reducible apply sr2lnkrfdPL_add
    | with_reducible apply sr2lnkrfdPL_mul
    | with_reducible refine sr2lnkrfdPL_log2 (sr2lnkrfdPkKa L nc η) (fun N es hP => ?_)
  all_goals
    have hx := sr2lnkrfdPcB_x hk hL nc om η hnc hη hP
    first | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2

theorem sr2lnkrfdPcB_TB (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTB hk hL nc om η N es (sr2lnkrfdPkX L nc η N) (2 ^ sr2lnkrfdWm L nc) (sr2lnkrfdPkX L nc η N)) := by
  have hT := sr2lnkrfdPcA_t hk hL nc η hnc hη
  have hK := sr2lnkrfdPcA_Kc hk hL nc om η hnc hη
  have hB := sr2lnkrfdPcA_nBlk hk hL nc om η hnc hη
  simp only [sr2lnkrfdPcTB, sr2lnkrfdBinTm, sr2lnkrfdBinT, sr2lnkrfdKT, sr2lnkrfWrBkT, sr2lnkrtEdStTxT, sr2lnkrtEdStFxT, sr2lnkrtEdStFvT, sr2lnkrfdBnoT, sr2lnkrfWrBnVT, sr2lnkrtEdW5T, sr2lnkrtEdW5TF, sr2lnkrtEdXTET, sr2lnkrfWrBnOvT, srLog2Steps, sr2lnkrexmLdT, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrtEdDwFdT, sr2lnkrtEdSgPVT]
  repeat' first
    | with_reducible exact sr2lnkrfdPL_const _
    | with_reducible exact hT
    | with_reducible exact hK
    | with_reducible exact hB
    | with_reducible apply sr2lnkrfdPL_add
    | with_reducible apply sr2lnkrfdPL_mul
    | with_reducible refine sr2lnkrfdPL_log2 (sr2lnkrfdPkKa L nc η) (fun N es hP => ?_)
  all_goals
    have hx := sr2lnkrfdPcB_x hk hL nc om η hnc hη hP
    first | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2

theorem sr2lnkrfdPcB_TR (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTR hk hL nc om η N es (sr2lnkrfdPkX L nc η N)) := by
  have hT := sr2lnkrfdPcA_t hk hL nc η hnc hη
  have hK := sr2lnkrfdPcA_Kc hk hL nc om η hnc hη
  have hB := sr2lnkrfdPcA_nBlk hk hL nc om η hnc hη
  simp only [sr2lnkrfdPcTR, sr2lnkrfdRowTm, sr2lnkrfWrRpT, sr2lnkrfdMcT, sr2lnkrfdMidT, sr2lnkrfdPcMidTm,  sr2lnkrfdBinTm, sr2lnkrfdBinT, sr2lnkrfdKT, sr2lnkrfWrBkT, sr2lnkrtEdStTxT, sr2lnkrtEdStFxT, sr2lnkrtEdStFvT, sr2lnkrfdBnoT, sr2lnkrfWrBnVT, sr2lnkrtEdW5T, sr2lnkrtEdW5TF, sr2lnkrtEdXTET, sr2lnkrfWrBnOvT, srLog2Steps, sr2lnkrexmLdT, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrtEdDwFdT, sr2lnkrtEdSgPVT]
  repeat' first
    | with_reducible exact sr2lnkrfdPL_const _
    | with_reducible exact hT
    | with_reducible exact hK
    | with_reducible exact hB
    | with_reducible apply sr2lnkrfdPL_add
    | with_reducible apply sr2lnkrfdPL_mul
    | with_reducible refine sr2lnkrfdPL_log2 (sr2lnkrfdPkKa L nc η) (fun N es hP => ?_)
  all_goals
    have hx := sr2lnkrfdPcB_x hk hL nc om η hnc hη hP
    first | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2


theorem sr2lnkrfdPcB_TM (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTM hk hL nc om η N es (sr2lnkrfdPkX L nc η N)) := by
  have hT := sr2lnkrfdPcA_t hk hL nc η hnc hη
  have hK := sr2lnkrfdPcA_Kc hk hL nc om η hnc hη
  have hB := sr2lnkrfdPcA_nBlk hk hL nc om η hnc hη
  simp only [sr2lnkrfdPcTM, sr2lnkrfdRowTm, sr2lnkrfWrRpT, sr2lnkrfdMcT, sr2lnkrfdMidT, sr2lnkrfdPcMidTm,  sr2lnkrfdBinTm, sr2lnkrfdBinT, sr2lnkrfdKT, sr2lnkrfWrBkT, sr2lnkrtEdStTxT, sr2lnkrtEdStFxT, sr2lnkrtEdStFvT, sr2lnkrfdBnoT, sr2lnkrfWrBnVT, sr2lnkrtEdW5T, sr2lnkrtEdW5TF, sr2lnkrtEdXTET, sr2lnkrfWrBnOvT, srLog2Steps, sr2lnkrexmLdT, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrtEdDwFdT, sr2lnkrtEdSgPVT]
  repeat' first
    | with_reducible exact sr2lnkrfdPL_const _
    | with_reducible exact hT
    | with_reducible exact hK
    | with_reducible exact hB
    | with_reducible apply sr2lnkrfdPL_add
    | with_reducible apply sr2lnkrfdPL_mul
    | with_reducible refine sr2lnkrfdPL_log2 (sr2lnkrfdPkKa L nc η) (fun N es hP => ?_)
  all_goals
    have hx := sr2lnkrfdPcB_x hk hL nc om η hnc hη hP
    first | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2


theorem sr2lnkrfdPcB_TPhi (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTΦ hk hL nc om η N es) := by
  have hc := sr2lnkrfdPL_const (P := sr2lnkrfdPcP S0 L nc)
    (∑ k ∈ range (L.nb * sr2lnkB L + 1), sr2lnkrfPhT L nc k)
  refine sr2lnkrfdPL_mono hc fun N es hP => ?_
  have hdom' : S0.dom (sr2lnksXs N es) := hP.2
  have hLr := sr2lnkq_Lr hk hL nc hη hP.1
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  have hKc := sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hks
  exact Finset.single_le_sum (f := fun k => sr2lnkrfPhT L nc k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hKc))

end PcB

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
# `sr2lnkra_fr_done`, package cost (`ModSr2LayNestedKindRamFrDonePkC4`)

Prefix `sr2lnkrfdPc`. Pure arithmetic and exponent lemmas of the cost bound
`T ≤ C (log N + 1)^K N^{F − d + kη η}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- Step A: the driver time with all six uniform times below `Q`. -/
theorem sr2lnkrfdPc_drBT_le {numR numJ nPv tH tC tB tR tM tΦ Q : ℕ}
    (hH : tH ≤ Q) (hC : tC ≤ Q) (hB : tB ≤ Q) (hR : tR ≤ Q) (hM : tM ≤ Q) (hF : tΦ ≤ Q) :
    sr2lnkrfWrDrBT numR numJ nPv tH tC tB tR tM tΦ + 200 ≤
      16 * (Q + 200) * (1 + numR * nPv + numR * numJ) := by
  unfold sr2lnkrfWrDrBT sr2lnkrfWrFlT
  have e1 : 1 * 12 * (tH + 200) + 30 ≤ 12 * (Q + 200) + 30 := by omega
  have e2 : numR * nPv * (tC + 200) ≤ numR * nPv * (Q + 200) := Nat.mul_le_mul_left _ (by omega)
  have e3 : numR * nPv * (tB + 200) ≤ numR * nPv * (Q + 200) := Nat.mul_le_mul_left _ (by omega)
  have e4 : numR * nPv * (tR + 200) ≤ numR * nPv * (Q + 200) := Nat.mul_le_mul_left _ (by omega)
  have e5 : numR * numJ * (tM + 200) ≤ numR * numJ * (Q + 200) := Nat.mul_le_mul_left _ (by omega)
  have : 16 * (Q + 200) * (1 + numR * nPv + numR * numJ) =
      16 * (Q + 200) + 16 * (numR * nPv * (Q + 200)) + 16 * (numR * numJ * (Q + 200)) := by ring
  rw [this]
  clear this
  generalize numR * nPv * (tC + 200) = a1 at *
  generalize numR * nPv * (tB + 200) = a2 at *
  generalize numR * nPv * (tR + 200) = a3 at *
  generalize numR * numJ * (tM + 200) = a4 at *
  generalize numR * nPv * (Q + 200) = b1 at *
  generalize numR * numJ * (Q + 200) = b2 at *
  linarith

section Exp

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec}

/-- Step B: the exponent comparison and the real bound of `1 + Rb·PA + Rb·Jb`. -/
theorem sr2lnkrfdPc_size_le (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
    (hset : Sr2StepSetup S0 L) {nc : ℕ} (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η)
    {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S0.dom (es.map (srExchRate N))) :
    (((1 + sr2lnkrfdPcRb S0 η N es * (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) +
        sr2lnkrfdPcRb S0 η N es * sr2lnkrfdPcJb S0 η N es : ℕ) : ℝ)) ≤
      (3 + sr2lnkwCg (sr2lnkwPr L) nc η) * (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hη0 : 0 ≤ η := hη.le
  have hPA := sr2lnkw_PA_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hdom
  rw [sr2lcPow, pow_zero, mul_one] at hPA
  obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  set st := S0.st (es.map (srExchRate N)) with hst
  have hkη : (sr2lnkwKeta L : ℚ) = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 +
      sr2lnkwKr L := by unfold sr2lnkwKeta; push_cast; ring
  have h0a : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
  have h0b : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
  have h0c : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _
  have h0d : (0 : ℚ) ≤ sr2lnkwKr L := Nat.cast_nonneg _
  have hq : (0 : ℚ) ≤ (sr2lnkwKeta L : ℚ) * η - (sr2lnkwKg (sr2lnkwPr L) : ℚ) * η - 2 * η := by
    have : (2 : ℚ) ≤ (sr2lnkwKeta L : ℚ) - sr2lnkwKg (sr2lnkwPr L) := by rw [hkη]; linarith
    nlinarith
  have hR0 : 0 ≤ st.R + η := by
    have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hB0 : 0 ≤ st.B - st.G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hwd : S0.d (es.map (srExchRate N)) ≤ S0.w (es.map (srExchRate N)) := by
    have := hinv.dk; have := hinv.k_pos; linarith
  have hE1 : (st.R + η) + (st.B - S0.w (es.map (srExchRate N)) + sr2LSlack / 4 +
      sr2lnkwKg (sr2lnkwPr L) * η) ≤ sr2lnkraE S0 L η N es := by
    unfold sr2lnkraE sr2fsF
    rw [← hst]
    have := hinv.A_gt; have := hinv.w_lt; have := hinv.d_pos
    nlinarith
  have hE2 : (st.R + η) + (st.B - st.G + η) ≤ sr2lnkraE S0 L η N es := by
    unfold sr2lnkraE sr2fsF
    rw [← hst]
    have := hinv.A_gt; have := hinv.w_lt; have := hinv.d_pos; have := hinv.G_nonneg
    have := hinv.dk; have := hinv.k_pos
    nlinarith
  have hE0 : (0 : ℚ) ≤ sr2lnkraE S0 L η N es := by linarith
  have pE0 : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ) :=
    Real.one_le_rpow hN1r (by exact_mod_cast hE0)
  have rRb : (sr2lnkrfdPcRb S0 η N es : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN1 hR0
  have rJb : (sr2lnkrfdPcJb S0 η N es : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN1 hB0
  have hC0 : 0 ≤ sr2lnkwCg (sr2lnkwPr L) nc η := sr2lnkwCg_nonneg _ nc η
  have hPA' : (((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lnkwCg (sr2lnkwPr L) nc η * (N : ℝ) ^ (((st.B - S0.w (es.map (srExchRate N)) +
        sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ) := hPA
  have p1 : (0 : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by positivity
  have p2 : (0 : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by positivity
  have p3 : (0 : ℝ) ≤ (N : ℝ) ^ (((st.B - S0.w (es.map (srExchRate N)) +
        sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ) := by positivity
  have m1 : (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (N : ℝ) ^ (((st.B - S0.w (es.map (srExchRate N)) +
        sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ) ≤
      (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hN1r ?_
    rw [← Rat.cast_add]; exact_mod_cast (by linarith : _ ≤ sr2lnkraE S0 L η N es)
  have m2 : (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) ≤
      (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hN1r ?_
    rw [← Rat.cast_add]; exact_mod_cast hE2
  set E := (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ)
  have b1 : ((sr2lnkrfdPcRb S0 η N es : ℝ)) * (((sr2lnkreΓ hk hL nc om η N es).PA
      (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤ sr2lnkwCg (sr2lnkwPr L) nc η * E := by
    calc _ ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (sr2lnkwCg (sr2lnkwPr L) nc η * (N : ℝ) ^
          (((st.B - S0.w (es.map (srExchRate N)) + sr2LSlack / 4 +
            sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ)) :=
          mul_le_mul rRb hPA' (Nat.cast_nonneg _) p1
      _ = sr2lnkwCg (sr2lnkwPr L) nc η * ((N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (N : ℝ) ^
          (((st.B - S0.w (es.map (srExchRate N)) + sr2LSlack / 4 +
            sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m1 hC0
  have b2 : ((sr2lnkrfdPcRb S0 η N es : ℝ)) * ((sr2lnkrfdPcJb S0 η N es : ℕ) : ℝ) ≤ E :=
    (mul_le_mul rRb rJb (Nat.cast_nonneg _) p1).trans m2
  push_cast
  nlinarith

end Exp


section Cost

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec}

/-- **The cost of the package time.** `hTR`, `hTM` : polylog bounds of the ROW and MID pieces. -/
theorem sr2lnkrfdPc_cost (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
    (hset : Sr2StepSetup S0 L) {nc : ℕ} (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η)
    (hTR : sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTR hk hL nc om η N es
      (sr2lnkrfdPkX L nc η N)))
    (hTM : sr2lnkrfdPL (sr2lnkrfdPcP S0 L nc) (fun N es => sr2lnkrfdPcTM hk hL nc om η N es
      (sr2lnkrfdPkX L nc η N))) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N1 ≤ N →
      S0.dom (es.map (srExchRate N)) →
      ((sr2lnkrfdPcT hk hL nc om η N es S0 : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lnkraE S0 L η N es) := by
  obtain ⟨CH, KH, hH⟩ := sr2lnkrfdPcB_TH hk hL nc om η hnc hη.le
  obtain ⟨CC, KC, hC⟩ := sr2lnkrfdPcB_TC hk hL nc om η hnc hη.le
  obtain ⟨CB, KB, hB⟩ := sr2lnkrfdPcB_TB hk hL nc om η hnc hη.le
  obtain ⟨CR, KR, hR⟩ := hTR
  obtain ⟨CM, KM, hM⟩ := hTM
  obtain ⟨CF, KF, hF⟩ := sr2lnkrfdPcB_TPhi hk hL nc om η hnc hη.le
  set Cq := CH + CC + CB + CR + CM + CF with hCq
  set Kq := KH + KC + KB + KR + KM + KF with hKq
  have hCg := sr2lnkwCg_nonneg (sr2lnkwPr L) nc η
  refine ⟨2 ^ (sr2lnkK L * sr2lnkBp L nc), 16 * ((Cq : ℝ) + 200) * (3 + sr2lnkwCg (sr2lnkwPr L) nc η) *
    4 ^ Kq, Kq, by positivity, fun N es hN hdom => ?_⟩
  have hP : sr2lnkrfdPcP S0 L nc N es := ⟨hN, hdom⟩
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  set ℓ := Nat.log2 N + 1 with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have pw : ∀ C K : ℕ, K ≤ Kq → C * ℓ ^ K ≤ C * ℓ ^ Kq := fun C K h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hℓ1 h)
  have qH : sr2lnkrfdPcTH hk hL nc om η N es (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N)
      (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) ≤ Cq * ℓ ^ Kq :=
    (hH N es hP).trans ((pw CH KH (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CH ≤ Cq)))
  have qC := (hC N es hP).trans ((pw CC KC (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CC ≤ Cq)))
  have qB := (hB N es hP).trans ((pw CB KB (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CB ≤ Cq)))
  have qR := (hR N es hP).trans ((pw CR KR (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CR ≤ Cq)))
  have qM := (hM N es hP).trans ((pw CM KM (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CM ≤ Cq)))
  have qF := (hF N es hP).trans ((pw CF KF (by omega)).trans (Nat.mul_le_mul_right _ (by omega : CF ≤ Cq)))
  have hA := sr2lnkrfdPc_drBT_le (numR := sr2lnkrfdPcRb S0 η N es) (numJ := sr2lnkrfdPcJb S0 η N es)
    (nPv := (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) qH qC qB qR qM qF
  have hT : sr2lnkrfdPcT hk hL nc om η N es S0 ≤
      16 * (Cq * ℓ ^ Kq + 200) * (1 + sr2lnkrfdPcRb S0 η N es *
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) +
        sr2lnkrfdPcRb S0 η N es * sr2lnkrfdPcJb S0 η N es) := hA
  have hS := sr2lnkrfdPc_size_le hk hL hset hnc om hη hN hdom
  have hl := sr2lvkdam_log2 hN1
  have hlr : ((ℓ : ℕ) : ℝ) ≤ 4 * (Real.log (N : ℝ) + 1) := by
    have : ((ℓ : ℕ) : ℝ) = ((Nat.log2 N : ℕ) : ℝ) + 1 := by rw [hℓ]; push_cast; ring
    linarith
  have hlpos : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  have hpow : ((ℓ : ℝ)) ^ Kq ≤ (4 : ℝ) ^ Kq * (Real.log (N : ℝ) + 1) ^ Kq := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlpos hlr _
  have hQ : ((Cq * ℓ ^ Kq + 200 : ℕ) : ℝ) ≤ ((Cq : ℝ) + 200) * (ℓ : ℝ) ^ Kq := by
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ Kq := one_le_pow₀ (by exact_mod_cast hℓ1)
    nlinarith
  have hTr : ((sr2lnkrfdPcT hk hL nc om η N es S0 : ℕ) : ℝ) ≤
      16 * (((Cq * ℓ ^ Kq + 200 : ℕ) : ℝ)) * (((1 + sr2lnkrfdPcRb S0 η N es *
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) +
        sr2lnkrfdPcRb S0 η N es * sr2lnkrfdPcJb S0 η N es : ℕ) : ℝ)) := by
    exact_mod_cast hT
  unfold sr2lcPow
  set E := (N : ℝ) ^ ((sr2lnkraE S0 L η N es : ℚ) : ℝ)
  have hlg : (0 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1); linarith
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hQ0 : (0 : ℝ) ≤ ((Cq * ℓ ^ Kq + 200 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((sr2lnkrfdPcT hk hL nc om η N es S0 : ℕ) : ℝ)
      ≤ 16 * (((Cq * ℓ ^ Kq + 200 : ℕ) : ℝ)) * (((1 + sr2lnkrfdPcRb S0 η N es *
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) +
        sr2lnkrfdPcRb S0 η N es * sr2lnkrfdPcJb S0 η N es : ℕ) : ℝ)) := hTr
    _ ≤ 16 * (((Cq : ℝ) + 200) * (ℓ : ℝ) ^ Kq) * ((3 + sr2lnkwCg (sr2lnkwPr L) nc η) * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num)) hS (by positivity) (by positivity)
    _ ≤ 16 * (((Cq : ℝ) + 200) * ((4 : ℝ) ^ Kq * (Real.log (N : ℝ) + 1) ^ Kq)) *
        ((3 + sr2lnkwCg (sr2lnkwPr L) nc η) * E) := by
        gcongr
    _ = _ := by ring

end Cost

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`, package assembly (`ModSr2LayNestedKindRamFrDonePkC5`)

Prefix `sr2lnkrfdPc`. Bridges F1's entry time `sr2lnkrfdPkTE` to my explicit polylog time
`sr2lnkrfdPcT` and assembles the package.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Pc5

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **`hT` of `sr2lnkrfd_pk_meets`**: the entry time is below `sr2lnkrfdPcT`, given the instance
size bounds (`numR ≤ N^{R+η}`, `numJ ≤ N^{B-G+η}`, `nPv ≤ PA`) and the box bounds `≤ X`. -/
theorem sr2lnkrfdPc_hT {numR numJ nPv nP : ℕ}
    (hR : numR ≤ sr2lnkrfdPcRb S0 η N es) (hJ : numJ ≤ sr2lnkrfdPcJb S0 η N es)
    (hP : nPv ≤ (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    (hRX : numR ≤ sr2lnkrfdPkX L nc η N) (hJX : numJ ≤ sr2lnkrfdPkX L nc η N)
    (hPX : nPv ≤ sr2lnkrfdPkX L nc η N) (hnP : nP ≤ sr2lnkrfdPkX L nc η N) :
    sr2lnkrfdPkTE hk hL nc om (η := η) (N := N) (es := es) numR numJ nPv nP ≤
      sr2lnkrfdPcT hk hL nc om η N es S0 := by
  unfold sr2lnkrfdPkTE sr2lnkrfdPcT
  have hq : numJ / nP ≤ sr2lnkrfdPkX L nc η N := (Nat.div_le_self _ _).trans hJX
  have hH : sr2lnkrfdPkTH hk hL nc om (η := η) (N := N) (es := es) numR nPv numJ nP ≤
      sr2lnkrfdPcTH hk hL nc om η N es (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N)
        (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) :=
    sr2lnkrfdPcTH_le hk hL nc om (η := η) (N := N) (es := es) hRX hPX hJX hnP hq
  have hM := sr2lnkrfdPcTM_le hk hL nc om (η := η) (N := N) (es := es) (X := sr2lnkrfdPkX L nc η N)
    le_rfl hJX hnP
  refine Nat.add_le_add_right (sr2lnkrfdPc_drBT_mono hR hJ hP hH le_rfl le_rfl le_rfl hM le_rfl) 200

end Pc5

section Pc5Done

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

theorem sr2lnkra_fr_done_of (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) :
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraFrC S L hk hL nc om)) := by
  refine ⟨{
    body := fun _ _ hb _ => sr2lnkrfdBody m hb
    H := fun _ nl hb np => sr2lnkrfdPkH L nc om nl hb np
    c0 := fun _ => sr2lnkrfdPkC0 L nc om
    d0 := fun η => sr2lnkrfdPkD0 L nc η
    T := fun η N es => sr2lnkrfdPcT hk hL nc om η N es S
    need := fun η => sr2lnkrfdPcNeed L nc om η
    hneed := fun η _ => sr2lnkrfdPc_need_poly L nc om η
    N0 := fun _ => 2 ^ (sr2lnkK L * sr2lnkBp L nc)
    cost := fun η hη _ => ?_
    meets := fun η Q nl i hb nX ssX hη hηE hX hAt c d hc hd => ?_ }⟩
  · exact sr2lnkrfdPc_cost hk hL hset hnc om hη
      (sr2lnkrfdPcB_TR hk hL nc om η hnc hη.le) (sr2lnkrfdPcB_TM hk hL nc om η hnc hη.le)
  · refine sr2lnkrfd_pk_meets hk hL nc om hnc har hη hX hAt hc hd _ _ _ le_rfl ?_ ?_
    · intro N es numR numJ nPv nP _ _ h1 h2 h3 h4 h5 h6 h7
      exact sr2lnkrfdPc_hT hk hL nc om h5 h6 h7 h1 h2 h3 h4
    · intro ps
      exact ⟨le_rfl, le_rfl⟩

end Pc5Done

theorem sr2lnkra_fr_done : stub_pi% @sr2lnkra_fr.stmt := by
  intro S L hk hL hset m har hF hlam hbd nc hnc om
  exact sr2lnkra_fr_done_of S L hk hL hset har hF hlam hbd nc hnc om

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the prologue, generic straight-line `set` blocks (`ModSr2LayNestedKindRamTuAsTD3a`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file; touches nothing.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The local variables read by an expression. -/
def sr2lnkrtTuAsTDPVars : Expr → List ℕ
  | .const _ => []
  | .var x => [x]
  | .op _ a b => sr2lnkrtTuAsTDPVars a ++ sr2lnkrtTuAsTDPVars b
  | .load a => sr2lnkrtTuAsTDPVars a

theorem sr2lnkrtTuAsTDP_val_congr {loc loc' μ : ℕ → ℤ} :
    ∀ {e : Expr}, (∀ x ∈ sr2lnkrtTuAsTDPVars e, loc x = loc' x) →
      e.val ⟨loc, μ⟩ = e.val ⟨loc', μ⟩
  | .const _, _ => rfl
  | .var x, h => by simpa [Expr.val] using h x (by simp [sr2lnkrtTuAsTDPVars])
  | .op o a b, h => by
    simp only [Expr.val]
    rw [sr2lnkrtTuAsTDP_val_congr (e := a) (fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx])),
      sr2lnkrtTuAsTDP_val_congr (e := b) (fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx]))]
  | .load a, h => by
    simp only [Expr.val]
    rw [sr2lnkrtTuAsTDP_val_congr (e := a) (fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx]))]

theorem sr2lnkrtTuAsTDP_safe_congr {lim : Limits} {loc loc' μ : ℕ → ℤ} :
    ∀ {e : Expr}, (∀ x ∈ sr2lnkrtTuAsTDPVars e, loc x = loc' x) →
      e.Safe lim ⟨loc', μ⟩ → e.Safe lim ⟨loc, μ⟩
  | .const _, _, hs => hs
  | .var _, _, _ => trivial
  | .op o a b, h, hs => by
    obtain ⟨h1, h2, h3⟩ := hs
    have ha : ∀ x ∈ sr2lnkrtTuAsTDPVars a, loc x = loc' x := fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx])
    have hb : ∀ x ∈ sr2lnkrtTuAsTDPVars b, loc x = loc' x := fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx])
    refine ⟨sr2lnkrtTuAsTDP_safe_congr ha h1, sr2lnkrtTuAsTDP_safe_congr hb h2, ?_⟩
    rw [sr2lnkrtTuAsTDP_val_congr ha, sr2lnkrtTuAsTDP_val_congr hb]; exact h3
  | .load a, h, hs => by
    obtain ⟨h1, h2⟩ := hs
    have ha : ∀ x ∈ sr2lnkrtTuAsTDPVars a, loc x = loc' x := fun x hx => h x (by simp [sr2lnkrtTuAsTDPVars, hx])
    refine ⟨sr2lnkrtTuAsTDP_safe_congr ha h1, ?_⟩
    rw [sr2lnkrtTuAsTDP_val_congr ha]; exact h2

/-- The block of assignments. -/
def sr2lnkrtTuAsTDPSets : List (ℕ × Expr) → Stmt
  | [] => .skip
  | (j, e) :: l => .set j e ;; sr2lnkrtTuAsTDPSets l

/-- Its time. -/
def sr2lnkrtTuAsTDPCost : List (ℕ × Expr) → ℕ
  | [] => 0
  | (_, e) :: l => e.cost + 1 + sr2lnkrtTuAsTDPCost l

/-- The obligations, at the target valuation. -/
def sr2lnkrtTuAsTDPOk (lim : Limits) (tgt μ : ℕ → ℤ) : List (ℕ × Expr) → List ℕ → Prop
  | [], _ => True
  | (j, e) :: l, known =>
    (∀ x ∈ sr2lnkrtTuAsTDPVars e, x ∈ known) ∧ e.Safe lim ⟨tgt, μ⟩ ∧ e.val ⟨tgt, μ⟩ = tgt j ∧
      sr2lnkrtTuAsTDPOk lim tgt μ l (j :: known)

theorem sr2lnkrtTuAsTD_sets {lim : Limits} {P : Program} {d : ℕ} {tgt μ : ℕ → ℤ} :
    ∀ (l : List (ℕ × Expr)) (known : List ℕ) (loc : ℕ → ℤ) (Q : State → Prop),
      (∀ x ∈ known, loc x = tgt x) → sr2lnkrtTuAsTDPOk lim tgt μ l known →
      (∀ loc' : ℕ → ℤ, (∀ x ∈ l.map Prod.fst ++ known, loc' x = tgt x) →
        (∀ i, i ∉ l.map Prod.fst → loc' i = loc i) → Q ⟨loc', μ⟩) →
      Ends lim P d (sr2lnkrtTuAsTDPSets l) ⟨loc, μ⟩ (sr2lnkrtTuAsTDPCost l) Q
  | [], known, loc, Q, hg, _, hQ => by
    exact Ends.skip (hQ loc (by simpa using hg) (fun _ _ => rfl))
  | (j, e) :: l, known, loc, Q, hg, ho, hQ => by
    obtain ⟨hv, hs, he, ho'⟩ := ho
    have hc : ∀ x ∈ sr2lnkrtTuAsTDPVars e, loc x = tgt x := fun x hx => hg x (hv x hx)
    have hv' : e.val ⟨loc, μ⟩ = tgt j := by
      rw [sr2lnkrtTuAsTDP_val_congr (loc' := tgt) hc]; exact he
    have hs' : e.Safe lim ⟨loc, μ⟩ := sr2lnkrtTuAsTDP_safe_congr (fun x hx => (hc x hx)) hs
    simp only [sr2lnkrtTuAsTDPSets, sr2lnkrtTuAsTDPCost]
    refine Ends.next (e.cost + 1) (Ends.set hs' le_rfl ?_) (by omega)
    have hT : e.cost + 1 + sr2lnkrtTuAsTDPCost l - (e.cost + 1) = sr2lnkrtTuAsTDPCost l := by omega
    rw [hT]
    refine sr2lnkrtTuAsTD_sets l (j :: known) _ Q ?_ ho' ?_
    · intro x hx
      by_cases hxj : x = j
      · subst hxj; simp [hv']
      · rw [Function.update_of_ne hxj]
        exact hg x (by simpa [hxj] using hx)
    · intro loc' h1 h2
      refine hQ loc' (fun x hx => h1 x (by simp at hx ⊢; tauto)) (fun i hi => ?_)
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [h2 i hi.2]
      simp [Function.update_of_ne hi.1]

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
# Nested kind RAM, wTups package: the prologue, layout addresses (`ModSr2LayNestedKindRamTuAsTD3b`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file; touches nothing.

`sr2lnkrtTuAsTDPLay b` : the `set` block computing every layout region start `sr2lnkrtTuLay* B0 z` (a bump allocation: only `+` and `*`,
NO division) from the input locals `b .. b+9 = B0, nT, nE, nW, totW, totN, totJ, nInv, nI, nMK`, into the locals `b+10 .. b+29`
= `OW ON OJ REP Cx Ck Cb Cl Cd Ck1 DWE WB NB MKT MKX RCL VOF INV JOF End`. (LY2: the WB cell also adds the scratch block `5*nT+2`.) Time `sr2lnkrtTuAsTDPLayT = 20 cells * (<= 12) = 240` (a constant).
**`sr2lnkrtTuAsTDP_lay`**: from locals agreeing with the inputs, the block ends in time `≤ 240` with the 20 locals equal to the
`sr2lnkrtTuLay*` values; memory unchanged, other locals unchanged. Word bound: ONLY `(sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word`
(every intermediate value is a region start `≤ End`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 30 values: 10 inputs, then the 20 region starts. -/
def sr2lnkrtTuAsTDPLayVals (B0 : ℕ) (z : Sr2lnkrtTuSz) : List ℤ :=
  [(B0 : ℤ), z.nT, z.nE, z.nW, z.totW, z.totN, z.totJ, z.nInv, z.nI, z.nMK,
   (sr2lnkrtTuLayOW B0 : ℕ), (sr2lnkrtTuLayON B0 z : ℕ), (sr2lnkrtTuLayOJ B0 z : ℕ),
   (sr2lnkrtTuLayREP B0 z : ℕ), (sr2lnkrtTuLayCx B0 z : ℕ), (sr2lnkrtTuLayCk B0 z : ℕ),
   (sr2lnkrtTuLayCb B0 z : ℕ), (sr2lnkrtTuLayCl B0 z : ℕ), (sr2lnkrtTuLayCd B0 z : ℕ),
   (sr2lnkrtTuLayCk1 B0 z : ℕ), (sr2lnkrtTuLayDWE B0 z : ℕ), (sr2lnkrtTuLayWB B0 z : ℕ),
   (sr2lnkrtTuLayNB B0 z : ℕ), (sr2lnkrtTuLayMKT B0 z : ℕ), (sr2lnkrtTuLayMKX B0 z : ℕ),
   (sr2lnkrtTuLayRCL B0 z : ℕ), (sr2lnkrtTuLayVOF B0 z : ℕ), (sr2lnkrtTuLayINV B0 z : ℕ),
   (sr2lnkrtTuLayJOF B0 z : ℕ), (sr2lnkrtTuLayEnd B0 z : ℕ)]

/-- The target valuation: local `b + i` holds value `i`. -/
def sr2lnkrtTuAsTDPLayTgt (b B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ → ℤ :=
  fun x => if b ≤ x then (sr2lnkrtTuAsTDPLayVals B0 z).getD (x - b) 0 else 0

/-- The assignments. -/
def sr2lnkrtTuAsTDPLay (b : ℕ) : List (ℕ × Expr) :=
  [(b + 10, v b +' k sr2lnkrtTuLayK),
   (b + 11, v (b + 10) +' (v (b + 1) +' k 1)),
   (b + 12, v (b + 11) +' (v (b + 1) +' k 1)),
   (b + 13, v (b + 12) +' (v (b + 1) +' k 1)),
   (b + 14, v (b + 13) +' v (b + 1)),
   (b + 15, v (b + 14) +' v (b + 1)),
   (b + 16, v (b + 15) +' v (b + 1)),
   (b + 17, v (b + 16) +' v (b + 1)),
   (b + 18, v (b + 17) +' v (b + 1)),
   (b + 19, v (b + 18) +' v (b + 1)),
   (b + 20, v (b + 19) +' v (b + 1)),
   (b + 21, v (b + 20) +' (v (b + 2) *' v (b + 3) +' (k 5 *' v (b + 1) +' k 2))),
   (b + 22, v (b + 21) +' v (b + 3) *' v (b + 4)),
   (b + 23, v (b + 22) +' v (b + 3) *' v (b + 5)),
   (b + 24, v (b + 23) +' v (b + 9)),
   (b + 25, v (b + 24) +' v (b + 9)),
   (b + 26, v (b + 25) +' v (b + 8) *' v (b + 4)),
   (b + 27, v (b + 26) +' v (b + 8) *' v (b + 4)),
   (b + 28, v (b + 27) +' v (b + 7)),
   (b + 29, v (b + 28) +' v (b + 6))]

theorem sr2lnkrtTuAsTDP_lay_cost (b : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDPLay b) ≤ 240 := by
  simp [sr2lnkrtTuAsTDPLay, sr2lnkrtTuAsTDPCost, Expr.cost]


theorem sr2lnkrtTuAsTDP_lay_key (b B0 : ℕ) (z : Sr2lnkrtTuSz) (i : ℕ) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := by
  simp [sr2lnkrtTuAsTDPLayTgt]

theorem sr2lnkrtTuAsTDP_lay_t0 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z b = (B0 : ℤ) := by
  have := sr2lnkrtTuAsTDP_lay_key b B0 z 0
  rw [Nat.add_zero] at this
  rw [this]; rfl

theorem sr2lnkrtTuAsTDP_lay_t1 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 1) = (z.nT : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t2 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 2) = (z.nE : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t3 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 3) = (z.nW : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t4 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 4) = (z.totW : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t5 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 5) = (z.totN : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t6 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 6) = (z.totJ : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t7 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 7) = (z.nInv : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t8 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 8) = (z.nI : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t9 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 9) = (z.nMK : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t10 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 10) = ((sr2lnkrtTuLayOW B0 : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t11 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 11) = ((sr2lnkrtTuLayON B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t12 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 12) = ((sr2lnkrtTuLayOJ B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t13 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 13) = ((sr2lnkrtTuLayREP B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t14 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 14) = ((sr2lnkrtTuLayCx B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t15 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 15) = ((sr2lnkrtTuLayCk B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t16 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 16) = ((sr2lnkrtTuLayCb B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t17 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 17) = ((sr2lnkrtTuLayCl B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t18 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 18) = ((sr2lnkrtTuLayCd B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t19 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 19) = ((sr2lnkrtTuLayCk1 B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t20 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 20) = ((sr2lnkrtTuLayDWE B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t21 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 21) = ((sr2lnkrtTuLayWB B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t22 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 22) = ((sr2lnkrtTuLayNB B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t23 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 23) = ((sr2lnkrtTuLayMKT B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t24 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 24) = ((sr2lnkrtTuLayMKX B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t25 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 25) = ((sr2lnkrtTuLayRCL B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t26 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 26) = ((sr2lnkrtTuLayVOF B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t27 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 27) = ((sr2lnkrtTuLayINV B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t28 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 28) = ((sr2lnkrtTuLayJOF B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl

theorem sr2lnkrtTuAsTDP_lay_t29 (b B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuAsTDPLayTgt b B0 z (b + 29) = ((sr2lnkrtTuLayEnd B0 z : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTDP_lay_key]; rfl


set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTDP_lay_ok {lim : Limits} {μ : ℕ → ℤ} (b B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hw : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDPLayTgt b B0 z) μ (sr2lnkrtTuAsTDPLay b)
      [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9] := by
  have eOW : sr2lnkrtTuLayOW B0 = B0 + sr2lnkrtTuLayK := rfl
  have eON : sr2lnkrtTuLayON B0 z = sr2lnkrtTuLayOW B0 + (z.nT + 1) := rfl
  have eOJ : sr2lnkrtTuLayOJ B0 z = sr2lnkrtTuLayON B0 z + (z.nT + 1) := rfl
  have eREP : sr2lnkrtTuLayREP B0 z = sr2lnkrtTuLayOJ B0 z + (z.nT + 1) := rfl
  have eCx : sr2lnkrtTuLayCx B0 z = sr2lnkrtTuLayREP B0 z + z.nT := rfl
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eDWE : sr2lnkrtTuLayDWE B0 z = sr2lnkrtTuLayCk1 B0 z + z.nT := rfl
  have eWB : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
  have eNB : sr2lnkrtTuLayNB B0 z = sr2lnkrtTuLayWB B0 z + z.nW * z.totW := rfl
  have eMKT : sr2lnkrtTuLayMKT B0 z = sr2lnkrtTuLayNB B0 z + z.nW * z.totN := rfl
  have eMKX : sr2lnkrtTuLayMKX B0 z = sr2lnkrtTuLayMKT B0 z + z.nMK := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have eVOF : sr2lnkrtTuLayVOF B0 z = sr2lnkrtTuLayRCL B0 z + z.nI * z.totW := rfl
  have eINV : sr2lnkrtTuLayINV B0 z = sr2lnkrtTuLayVOF B0 z + z.nI * z.totW := rfl
  have eJOF : sr2lnkrtTuLayJOF B0 z = sr2lnkrtTuLayINV B0 z + z.nInv := rfl
  have eEnd : sr2lnkrtTuLayEnd B0 z = sr2lnkrtTuLayJOF B0 z + z.totJ := rfl
  have hK : 5 < sr2lnkrtTuLayK := by unfold sr2lnkrtTuLayK; omega
  simp only [sr2lnkrtTuAsTDPLay, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe, Expr.val, Op.eval,
    sr2lnkrtTuAsTDP_lay_t0, sr2lnkrtTuAsTDP_lay_t1, sr2lnkrtTuAsTDP_lay_t2, sr2lnkrtTuAsTDP_lay_t3,
    sr2lnkrtTuAsTDP_lay_t4, sr2lnkrtTuAsTDP_lay_t5, sr2lnkrtTuAsTDP_lay_t6, sr2lnkrtTuAsTDP_lay_t7,
    sr2lnkrtTuAsTDP_lay_t8, sr2lnkrtTuAsTDP_lay_t9, sr2lnkrtTuAsTDP_lay_t10, sr2lnkrtTuAsTDP_lay_t11,
    sr2lnkrtTuAsTDP_lay_t12, sr2lnkrtTuAsTDP_lay_t13, sr2lnkrtTuAsTDP_lay_t14, sr2lnkrtTuAsTDP_lay_t15,
    sr2lnkrtTuAsTDP_lay_t16, sr2lnkrtTuAsTDP_lay_t17, sr2lnkrtTuAsTDP_lay_t18, sr2lnkrtTuAsTDP_lay_t19,
    sr2lnkrtTuAsTDP_lay_t20, sr2lnkrtTuAsTDP_lay_t21, sr2lnkrtTuAsTDP_lay_t22, sr2lnkrtTuAsTDP_lay_t23,
    sr2lnkrtTuAsTDP_lay_t24, sr2lnkrtTuAsTDP_lay_t25, sr2lnkrtTuAsTDP_lay_t26, sr2lnkrtTuAsTDP_lay_t27,
    sr2lnkrtTuAsTDP_lay_t28, sr2lnkrtTuAsTDP_lay_t29, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  generalize sr2lnkrtTuLayOW B0 = OW at *
  generalize sr2lnkrtTuLayON B0 z = ON at *
  generalize sr2lnkrtTuLayOJ B0 z = OJ at *
  generalize sr2lnkrtTuLayREP B0 z = REP at *
  generalize sr2lnkrtTuLayCx B0 z = Cx at *
  generalize sr2lnkrtTuLayCk B0 z = Ck at *
  generalize sr2lnkrtTuLayCb B0 z = Cb at *
  generalize sr2lnkrtTuLayCl B0 z = Cl at *
  generalize sr2lnkrtTuLayCd B0 z = Cd at *
  generalize sr2lnkrtTuLayCk1 B0 z = Ck1 at *
  generalize sr2lnkrtTuLayDWE B0 z = DWE at *
  generalize sr2lnkrtTuLayWB B0 z = WB at *
  generalize sr2lnkrtTuLayNB B0 z = NB at *
  generalize sr2lnkrtTuLayMKT B0 z = MKT at *
  generalize sr2lnkrtTuLayMKX B0 z = MKX at *
  generalize sr2lnkrtTuLayRCL B0 z = RCL at *
  generalize sr2lnkrtTuLayVOF B0 z = VOF at *
  generalize sr2lnkrtTuLayINV B0 z = INV at *
  generalize sr2lnkrtTuLayJOF B0 z = JOF at *
  generalize sr2lnkrtTuLayEnd B0 z = End at *
  generalize sr2lnkrtTuLayK = K at *
  simp only [abs_le, Nat.cast_add, ← Nat.cast_mul, Nat.cast_one, true_or, or_true, and_true, true_and] at *
  generalize 5 * z.nT = p0 at *
  generalize z.nE * z.nW = p1 at *
  generalize z.nW * z.totW = p2 at *
  generalize z.nW * z.totN = p3 at *
  generalize z.nI * z.totW = p4 at *
  repeat' apply And.intro
  all_goals (try omega)
  all_goals (simp only [false_or, or_imp, forall_and, forall_eq]; and_intros <;> simp)


/-- **The layout block.** Inputs: locals `b + i` (`i < 10`) hold the `i`-th value; afterwards locals `b + i`, `i < 30` hold the values
(`B0, nT, nE, nW, totW, totN, totJ, nInv, nI, nMK`, then the 20 `sr2lnkrtTuLay*` region starts); no other local changes, memory unchanged. -/
theorem sr2lnkrtTuAsTDP_lay {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (b B0 : ℕ)
    (z : Sr2lnkrtTuSz) (hw : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (hin : ∀ i < 10, loc (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ, (∀ i < 30, loc' (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) →
      (∀ i, (i < b ∨ b + 30 ≤ i) → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPLay b)) ⟨loc, μ⟩ 240 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDPLayTgt b B0 z) (μ := μ)
    (sr2lnkrtTuAsTDPLay b) [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9] loc Q
    ?_ (sr2lnkrtTuAsTDP_lay_ok b B0 z hw) ?_) (sr2lnkrtTuAsTDP_lay_cost b) fun _ h => h
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 10 ∧ x = b + i := by
      rcases hx with h | h | h | h | h | h | h | h | h | h <;> [exact ⟨0, by omega, by omega⟩;
        exact ⟨1, by omega, by omega⟩; exact ⟨2, by omega, by omega⟩; exact ⟨3, by omega, by omega⟩;
        exact ⟨4, by omega, by omega⟩; exact ⟨5, by omega, by omega⟩; exact ⟨6, by omega, by omega⟩;
        exact ⟨7, by omega, by omega⟩; exact ⟨8, by omega, by omega⟩; exact ⟨9, by omega, by omega⟩]
    rw [hin i hi, sr2lnkrtTuAsTDP_lay_key]
  · intro loc' h1 h2
    refine hQ loc' (fun i hi => ?_) (fun i hi => h2 i ?_)
    · rw [← sr2lnkrtTuAsTDP_lay_key]
      refine h1 (b + i) ?_
      simp only [sr2lnkrtTuAsTDPLay, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      interval_cases i <;> simp
    · simp only [sr2lnkrtTuAsTDPLay, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the prologue, the long-division procedure (`ModSr2LayNestedKindRamTuAsTD3c`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file.

`sr2lnkrtTuAsTDPDivE = sr2lnkrexmLdiv 3 (.v 0) (.v 1)`: the expression `x / y` (args `[x, y, PB]`, `na = 3`, `pb = 2`).
`sr2lnkrtTuAsTDPDivBody iDiv iPow iLog = sr2lnkrexBody 3 2 iDiv iPow iLog DivE` is a procedure of the package header.
**`sr2lnkrtTuAsTDP_div_meets`**: `Meets lim P p dp [x, y, PB] μ (40 + sr2lnkrexmLdT x y + ...) (r = x / y ∧ ∀ a < PB, μ' a = μ a)`,
for `1 ≤ y`, one word bound `16 (x + y + 2) + (space) ≤ word`-style (hypotheses `hW`, `hsw`), scratch `[PB, PB + 3 + Dep) ⊆ space`.
Time: `sr2lnkrexmLdT x y = 400 + log-steps + (log x + 2)(30 log x + 700)` = O((log x + 1)^2): polylog.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `x / y` as an expression on the arguments `[x, y, PB]`. -/
def sr2lnkrtTuAsTDPDivE : Sr2lnkrexE := sr2lnkrexmLdiv 3 (.v 0) (.v 1)

/-- The division procedure body. -/
def sr2lnkrtTuAsTDPDivBody (iDiv iPow iLog : ℕ) : Stmt :=
  sr2lnkrexBody 3 2 iDiv iPow iLog sr2lnkrtTuAsTDPDivE

/-- The scratch depth of the division expression. -/
def sr2lnkrtTuAsTDPDivD : ℕ := sr2lnkrexDep sr2lnkrtTuAsTDPDivE

theorem sr2lnkrtTuAsTDP_divG {W : ℤ} {S PB D x y : ℕ} {ν : ℕ → ℤ} (hy : 1 ≤ y)
    (hx : (x : ℤ) ≤ W) (hyW : (y : ℤ) ≤ W) (hPB : (PB : ℤ) ≤ W)
    (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuAsTDPDivE [x, y, PB] (x / y)
      (15 + 15 + sr2lnkrexmLdT x y) := by
  have ha : Sr2lnkrexG W S PB D ν (.v 0) [x, y, PB] x 15 := Sr2lnkrexG.vat (by simp) (by simp) hx
  have hb : Sr2lnkrexG W S PB D ν (.v 1) ([x, y, PB] ++ [x]) y 15 :=
    Sr2lnkrexG.vat (by simp) (by simp) hyW
  exact Sr2lnkrexG.ldiv (ℓ := 3) rfl ha hb hy hW


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the prologue, a call into a chosen local (`ModSr2LayNestedKindRamTuAsTD3f`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file.

`sr2lnkrtTuAsTDP_callThen`: `call p [v j0, ..] dst ;; s` from `Meets` of `p` at the values of the locals `js` (`js.map loc = args`); the result goes to local `dst`
(`TD2`'s chain writes only local 0; the prologue needs arbitrary destinations). Time `js.length + 2 + T + T'`.
`sr2lnkrtTuAsTDP_callLast`: the same at the end.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTDP_safe {lim : Limits} (js : List ℕ) (loc μ : ℕ → ℤ) :
    ∀ e ∈ js.map Expr.var, e.Safe lim ⟨loc, μ⟩ := by
  intro e he
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp [Expr.Safe]

theorem sr2lnkrtTuAsTDP_vals (js : List ℕ) (loc μ : ℕ → ℤ) :
    (js.map Expr.var).map (·.val ⟨loc, μ⟩) = js.map loc := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => by simp [Expr.val]

theorem sr2lnkrtTuAsTDP_cost (js : List ℕ) : ((js.map Expr.var).map Expr.cost).sum = js.length := by
  induction js with
  | nil => rfl
  | cons a l ih => simp [Expr.cost] at ih ⊢; omega

theorem sr2lnkrtTuAsTDP_callThen {lim : Limits} {P : Program} {d p T T' dst : ℕ} {js : List ℕ}
    {args : List ℤ} {loc μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {s : Stmt} {Q : State → Prop}
    (hm : Meets lim P p (d + 1) args μ T R) (hl : js.map loc = args) (hd : d < lim.depth)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc dst r, μ'⟩ T' Q) :
    Ends lim P d (.call p (js.map Expr.var) dst ;; s) ⟨loc, μ⟩ (js.length + 2 + T + T') Q := by
  refine Ends.callThen (args := js.map Expr.var) hm (fun r μ' hr => ?_)
    ⟨sr2lnkrtTuAsTDP_safe js loc μ, by rw [sr2lnkrtTuAsTDP_vals, hl]⟩ hd
    (by rw [sr2lnkrtTuAsTDP_cost]; omega)
  refine (h r μ' hr).mono ?_ fun _ h => h
  rw [sr2lnkrtTuAsTDP_cost]; omega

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
# Nested kind RAM, wTups package: the prologue, parameter-block reads (`ModSr2LayNestedKindRamTuAsTD3g`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file.

Generic target valuation `sr2lnkrtTuAsTDPTgt c vals` (local `c + i` holds `vals[i]`), and the first block of stage A: with locals `c+0..c+3 = P (param block base), numJ, nP, Scr`
the block `sr2lnkrtTuAsTDPRd c M` loads `t Kc nTg nF nB PA` from the param cells `P + (M+2)`, `P+(M+3)`, `P+(M+9)`, `P+(M+11)`, `P+(M+14)`, `P+3` (`M = sr2lnkrmM L.nb`)
into locals `c+4 .. c+9`, then `nW = 3 nB` (`c+10`) and `nPv = PA` (`c+11`; **requires `nP ≤ PA`**, so that `max nP PA = PA`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Local `c + i` holds `vals[i]`. -/
def sr2lnkrtTuAsTDPTgt (c : ℕ) (vals : List ℤ) : ℕ → ℤ :=
  fun x => if c ≤ x then vals.getD (x - c) 0 else 0

theorem sr2lnkrtTuAsTDP_tgt_key (c : ℕ) (vals : List ℤ) (i : ℕ) :
    sr2lnkrtTuAsTDPTgt c vals (c + i) = vals.getD i 0 := by
  simp [sr2lnkrtTuAsTDPTgt]

theorem sr2lnkrtTuAsTDP_tgt_key0 (c : ℕ) (vals : List ℤ) :
    sr2lnkrtTuAsTDPTgt c vals c = vals.getD 0 0 := by
  have := sr2lnkrtTuAsTDP_tgt_key c vals 0
  rwa [Nat.add_zero] at this

/-- The values of the first block: `P numJ nP Scr t Kc nTg nF nB PA nW nPv`. -/
def sr2lnkrtTuAsTDPRdVals (P numJ nP Scr t Kc nTg nF nB PA : ℕ) : List ℤ :=
  [(P : ℤ), numJ, nP, Scr, t, Kc, nTg, nF, nB, PA, ((3 * nB : ℕ) : ℤ), PA]

/-- The block. -/
def sr2lnkrtTuAsTDPRd (c M : ℕ) : List (ℕ × Expr) :=
  [(c + 4, .load (v c +' k (M + 2))), (c + 5, .load (v c +' k (M + 3))),
   (c + 6, .load (v c +' k (M + 9))), (c + 7, .load (v c +' k (M + 11))),
   (c + 8, .load (v c +' k (M + 14))), (c + 9, .load (v c +' k 3)),
   (c + 10, k 3 *' v (c + 8)), (c + 11, v (c + 9))]


theorem sr2lnkrtTuAsTDP_rd_cost (c M : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDPRd c M) ≤ 60 := by
  simp [sr2lnkrtTuAsTDPRd, sr2lnkrtTuAsTDPCost, Expr.cost]

theorem sr2lnkrtTuAsTDP_rd_ok {lim : Limits} {μ : ℕ → ℤ} (c M P numJ nP Scr t Kc nTg nF nB PA : ℕ)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hm : M ≥ 0) (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA)) μ
      (sr2lnkrtTuAsTDPRd c M) [c, c + 1, c + 2, c + 3] := by
  have key := sr2lnkrtTuAsTDP_tgt_key c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA)
  have key0 := sr2lnkrtTuAsTDP_tgt_key0 c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA)
  have g0 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) c = (P:ℤ) := by rw [key0]; rfl
  have g1 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 1) = (numJ:ℤ) := by rw [key]; rfl
  have g2 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 2) = (nP:ℤ) := by rw [key]; rfl
  have g3 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 3) = (Scr:ℤ) := by rw [key]; rfl
  have g4 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 4) = (t:ℤ) := by rw [key]; rfl
  have g5 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 5) = (Kc:ℤ) := by rw [key]; rfl
  have g6 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 6) = (nTg:ℤ) := by rw [key]; rfl
  have g7 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 7) = (nF:ℤ) := by rw [key]; rfl
  have g8 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 8) = (nB:ℤ) := by rw [key]; rfl
  have g9 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 9) = (PA:ℤ) := by rw [key]; rfl
  have g10 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 10) = ((3 * nB : ℕ) : ℤ) := by rw [key]; rfl
  have g11 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA) (c + 11) = (PA:ℤ) := by rw [key]; rfl
  have hPM : ∀ o : ℕ, o ≤ M + 14 → P + o < lim.space ∧ ((P + o : ℕ) : ℤ) ≤ lim.word ∧ (o : ℤ) ≤ lim.word := by
    intro o ho
    refine ⟨by omega, by omega, by omega⟩
  simp only [sr2lnkrtTuAsTDPRd, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe,
    Expr.val, Op.eval, Limits.Addr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, ← Nat.cast_add, Int.toNat_natCast]
  simp only [h2, h3, h9, h11, h14, hpa, true_or, or_true, true_and, and_true, false_or, abs_le,
    forall_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_zero, Nat.cast_one] at *
  omega


/-- **The read block.** Inputs: locals `c + i`, `i < 4` hold `P numJ nP Scr`; afterwards locals `c + i`, `i < 12` hold
`P numJ nP Scr t Kc nTg nF nB PA (3 nB) PA`; other locals and memory unchanged; time `≤ 60`. -/
theorem sr2lnkrtTuAsTDP_rd {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (c M P numJ nP Scr t Kc nTg nF nB PA : ℕ)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word)
    (hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ i < 12, loc' (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0) →
      (∀ i, (i < c ∨ c + 12 ≤ i) → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P' d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPRd c M)) ⟨loc, μ⟩ 60 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDPTgt c
    (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA)) (μ := μ)
    (sr2lnkrtTuAsTDPRd c M) [c, c + 1, c + 2, c + 3] loc Q ?_
    (sr2lnkrtTuAsTDP_rd_ok c M P numJ nP Scr t Kc nTg nF nB PA h2 h3 h9 h11 h14 hpa hs hw0 (Nat.zero_le _)
      hwt hwK hwT hwF hwB hwA) ?_) (sr2lnkrtTuAsTDP_rd_cost c M) fun _ h => h
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ x = c + i := by
      rcases hx with h | h | h | h <;> [exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩;
        exact ⟨2, by omega, by omega⟩; exact ⟨3, by omega, by omega⟩]
    rw [hin i hi, sr2lnkrtTuAsTDP_tgt_key]
  · intro loc' h1 h2
    refine hQ loc' (fun i hi => ?_) (fun i hi => h2 i ?_)
    · rw [← sr2lnkrtTuAsTDP_tgt_key]
      refine h1 (c + i) ?_
      simp only [sr2lnkrtTuAsTDPRd, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp only [sr2lnkrtTuAsTDPRd, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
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
# Nested kind RAM, wTups package: the prologue, derived scalar block (`ModSr2LayNestedKindRamTuAsTD3i`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file.

After the read block (3g: `c+0..c+11 = P numJ nP Scr t Kc nTg nF nB PA (3nB) nPv(=PA)`) and the divisions `c+12 = nI = nTg / nF`, `c+13 = numJ / nP`, this block sets
`c+14 SL = numJ/nP + 1`, `c+15 AO = 2` (`= nPv / PA + 1` since `nPv = PA`, `PA ≥ 1`), `c+16 nInv = SL * nPv`, `c+17 nMK = nF * nI`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 18 values `c + 0 .. c + 17`. -/
def sr2lnkrtTuAsTDPAVals (P numJ nP Scr t Kc nTg nF nB PA : ℕ) : List ℤ :=
  sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA ++
    [((nTg / nF : ℕ) : ℤ), ((numJ / nP : ℕ) : ℤ), ((numJ / nP + 1 : ℕ) : ℤ), 2,
     (((numJ / nP + 1) * PA : ℕ) : ℤ), ((nF * (nTg / nF) : ℕ) : ℤ)]

/-- The block. -/
def sr2lnkrtTuAsTDPDer (c : ℕ) : List (ℕ × Expr) :=
  [(c + 14, v (c + 13) +' k 1), (c + 15, k 2), (c + 16, v (c + 14) *' v (c + 11)),
   (c + 17, v (c + 7) *' v (c + 12))]

theorem sr2lnkrtTuAsTDP_der_cost (c : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDPDer c) ≤ 30 := by
  simp [sr2lnkrtTuAsTDPDer, sr2lnkrtTuAsTDPCost, Expr.cost]

theorem sr2lnkrtTuAsTDP_der_ok {lim : Limits} {μ : ℕ → ℤ} (c P numJ nP Scr t Kc nTg nF nB PA : ℕ)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA)) μ
      (sr2lnkrtTuAsTDPDer c) [c, c + 1, c + 2, c + 3, c + 4, c + 5, c + 6, c + 7, c + 8, c + 9, c + 10, c + 11, c + 12, c + 13] := by
  have key := sr2lnkrtTuAsTDP_tgt_key c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA)
  have g7 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 7) = (nF : ℤ) := by
    rw [key]; rfl
  have g11 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 11) = (PA : ℤ) := by
    rw [key]; rfl
  have g12 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 12) =
      ((nTg / nF : ℕ) : ℤ) := by rw [key]; rfl
  have g13 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 13) =
      ((numJ / nP : ℕ) : ℤ) := by rw [key]; rfl
  have g14 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 14) =
      ((numJ / nP + 1 : ℕ) : ℤ) := by rw [key]; rfl
  have g15 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 15) = 2 := by
    rw [key]; rfl
  have g16 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 16) =
      (((numJ / nP + 1) * PA : ℕ) : ℤ) := by rw [key]; rfl
  have g17 : sr2lnkrtTuAsTDPTgt c (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA) (c + 17) =
      ((nF * (nTg / nF) : ℕ) : ℤ) := by rw [key]; rfl
  simp only [sr2lnkrtTuAsTDPDer, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe, Expr.val, Op.eval,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    g7, g11, g12, g13, g14, g15, g16, g17]
  simp only [abs_le, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, true_and, and_true, List.append_nil, List.singleton_append, List.cons_append, List.nil_append, or_true, true_or, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp, false_implies, implies_true, g7, g11, g12, g13, g14, g15, g16, g17] at hw1 hw2 hw3 hw4 ⊢
  have p1 : (0 : ℤ) ≤ ((numJ / nP : ℕ) : ℤ) := by positivity
  have p2 : (0 : ℤ) ≤ (((numJ / nP : ℕ) : ℤ) + 1) * (PA : ℤ) := by positivity
  have p3 : (0 : ℤ) ≤ (nF : ℤ) * ((nTg / nF : ℕ) : ℤ) := by positivity
  omega


/-- **The derived block.** Locals `c + i`, `i < 14` hold the first 14 values of `sr2lnkrtTuAsTDPAVals`; afterwards the 18. -/
theorem sr2lnkrtTuAsTDP_der {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (c P numJ nP Scr t Kc nTg nF nB PA : ℕ)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word)
    (hin : ∀ i < 14, loc (c + i) = (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ i < 18, loc' (c + i) = (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0) →
      (∀ i, (i < c ∨ c + 18 ≤ i) → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P' d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPDer c)) ⟨loc, μ⟩ 30 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDPTgt c
    (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA)) (μ := μ)
    (sr2lnkrtTuAsTDPDer c) [c, c + 1, c + 2, c + 3, c + 4, c + 5, c + 6, c + 7, c + 8, c + 9, c + 10,
      c + 11, c + 12, c + 13] loc Q ?_
    (sr2lnkrtTuAsTDP_der_ok c P numJ nP Scr t Kc nTg nF nB PA hw1 hw2 hw3 hw4) ?_)
    (sr2lnkrtTuAsTDP_der_cost c) fun _ h => h
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 14 ∧ x = c + i := ⟨x - c, by omega, by omega⟩
    rw [hin i hi, sr2lnkrtTuAsTDP_tgt_key]
  · intro loc' h1 h2
    refine hQ loc' (fun i hi => ?_) (fun i hi => h2 i ?_)
    · rw [← sr2lnkrtTuAsTDP_tgt_key]
      refine h1 (c + i) ?_
      simp only [sr2lnkrtTuAsTDPDer, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp only [sr2lnkrtTuAsTDPDer, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the prologue, stage A composed (`ModSr2LayNestedKindRamTuAsTD3j`)

Prefix `sr2lnkrtTuAsTDP`. Agent TD3. New file.

`sr2lnkrtTuAsTDPStageA c M pdiv ppv` = read block (3g) ;; `c+12 := c6 / c7` (`nI = nTg / nF`) ;; `c+13 := c1 / c2` (`numJ / nP`) ;; derived block (3i) ;; `c+18 := PV` (call `ppv`).
Locals `c + 0 .. c + 3` are the inputs `P numJ nP Scr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 19 values of stage A. -/
def sr2lnkrtTuAsTDPA19 (P numJ nP Scr t Kc nTg nF nB PA PV : ℕ) : List ℤ :=
  sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA ++ [(PV : ℤ)]

theorem sr2lnkrtTuAsTDP_upd_inv {loc : ℕ → ℤ} {f : ℕ → ℤ} {c n : ℕ} (h : ∀ i < n, loc (c + i) = f i)
    (v : ℤ) (hv : v = f n) : ∀ i < n + 1, Function.update loc (c + n) v (c + i) = f i := by
  intro i hi
  by_cases hin : i = n
  · subst hin; simp [hv]
  · rw [Function.update_of_ne (by omega)]; exact h i (by omega)

theorem sr2lnkrtTuAsTDP_upd_frame {loc loc0 : ℕ → ℤ} {c n m : ℕ} (hn : n < m)
    (h : ∀ i, (i < c ∨ c + m ≤ i) → loc i = loc0 i) (v : ℤ) :
    ∀ i, (i < c ∨ c + m ≤ i) → Function.update loc (c + n) v i = loc0 i := by
  intro i hi
  rw [Function.update_of_ne (by omega)]; exact h i hi

/-- Stage A. -/
def sr2lnkrtTuAsTDPStageA (c M pdiv ppv : ℕ) : Stmt :=
  sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPRd c M) ;;
    (.call pdiv ([c + 6, c + 7, c + 3].map Expr.var) (c + 12) ;;
      (.call pdiv ([c + 1, c + 2, c + 3].map Expr.var) (c + 13) ;;
        (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPDer c) ;;
          (.call ppv ([c, c + 4, c + 3].map Expr.var) (c + 18) ;; .skip))))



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
# Nested kind RAM, wTups package: the embedded wEdges call and the runtime reads of `nE`, `nT` (`ModSr2LayNestedKindRamTuAsTD2b`)

Prefix `sr2lnkrtTuAsTDN`. Agent TD2. Design: `ModSr2LayNestedKindRamTuAsTD2a` (read its docstring).

* `sr2lnkrtTuAsTDN_nE`, `_nT`, `_nT_lab`: from the wEdges post `Sr2lcEdgesLoc` (any memory, e.g. the one after the call), `μ EDG = |sr2lcEdges|` and
  `μ CLS = cls.length` (`= lab.nT` when `cls = (tups).map _` and `tups.length = lab.nT`).
* `sr2lnkrtTuAsTDN_read_ends`: the 3-read prologue `jE := M[EDG]; jC := M[EDG-1]; jT := M[jC]` (all locals; `EDG` is the value of local `lE`).
* `Sr2lcPre.mono` (`sr2lnkrtTuAsTDN_pre_mono`): the Ed call needs `Sr2lcPre .. OUTC` where the Tu pre gives `.. TUP`, `TUP ≤ OUTC`.
* `sr2lnkrtTuAsTDN_edCall`: the embedded wEdges call as a `Meets`, from `Sr2lnkraEdC` (= `QE.meets`) and the Tu hypotheses
  (`TUP ≤ OUTC < EDG`, `EDG + bnd_ed = TUP + bnd_tu` so Ed's `Seg` is Tu's, `needTu ⊇ needEd`), args built from `OUTC EDG`.
* `sr2lnkrtTuAsTDN_bnd_room`: SIZE FACT (risk C): `bnd_ed cE dE + c1 * S^dE ≤ bnd_tu c d` when `c ≥ cE + c1`, `d ≥ dE`; so Tu's own layout
  plus output (`≤ c1 * S^dE`, `S = sr2lkrwSum Ps`) fits in `[TUP, EDG - 1)`. See the end of the docstring for what main/TD must provide.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. `Sr2lcPre` is monotone in `BASE` -/


/-! ## 2. `nE`, `nT` from the wEdges post -/




/-! ## 3. The prologue reads -/

/-- `jE := M[loc lE]; jC := M[loc lE - 1]; jT := M[loc jC]`. -/
def sr2lnkrtTuAsTDNRead (lE jE jC jT : ℕ) : Stmt :=
  .set jE (.load (.var lE)) ;;
    (.set jC (.load (.op .sub (.var lE) (.const 1))) ;; .set jT (.load (.var jC)))

theorem sr2lnkrtTuAsTDN_read_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {lE jE jC jT EDG CLS nE nT : ℕ} {Q : State → Prop}
    (hlE : loc lE = EDG) (h1 : 1 ≤ EDG) (hEs : EDG < lim.space) (hCs : CLS < lim.space)
    (hw1 : (1 : ℤ) ≤ lim.word) (hwE : (EDG : ℤ) ≤ lim.word)
    (hE : μ EDG = nE) (hC : μ (EDG - 1) = CLS) (hT : μ CLS = nT)
    (hjE : jE ≠ lE) (hjC : jC ≠ lE) (hjT : jT ≠ lE) (hjEC : jE ≠ jC) (hjET : jE ≠ jT)
    (hjCT : jC ≠ jT) (hwnE : (nE : ℤ) ≤ lim.word)
    (hwC : (CLS : ℤ) ≤ lim.word) (hwT : (nT : ℤ) ≤ lim.word)
    (hQ : ∀ loc' : ℕ → ℤ, loc' jE = nE → loc' jC = CLS → loc' jT = nT →
      (∀ i, i ≠ jE → i ≠ jC → i ≠ jT → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDNRead lE jE jC jT) ⟨loc, μ⟩ 11 Q := by
  have hEz : (0 : ℤ) ≤ EDG := by positivity
  have hsub : ((EDG : ℤ) - 1).toNat = EDG - 1 := by omega
  have hEn : ((EDG : ℤ)).toNat = EDG := by omega
  have hCn : ((CLS : ℤ)).toNat = CLS := by omega
  have hl1 : (Function.update loc jE (nE : ℤ)) lE = EDG := by
    rw [Function.update_of_ne (Ne.symm hjE)]; exact hlE
  have hl2 : (Function.update (Function.update loc jE (nE : ℤ)) jC (CLS : ℤ)) jC = CLS := by
    simp
  have hl2' : (Function.update (Function.update loc jE (nE : ℤ)) jC (CLS : ℤ)) lE = EDG := by
    rw [Function.update_of_ne (Ne.symm hjC), hl1]
  have hEsz : (EDG : ℤ) < lim.space := by exact_mod_cast hEs
  have hCsz : (CLS : ℤ) < lim.space := by exact_mod_cast hCs
  have habs : |(EDG : ℤ) - 1| ≤ lim.word := by
    rw [abs_of_nonneg (by omega)]; omega
  have hCz : (0 : ℤ) ≤ CLS := by positivity
  have hnEz : (0 : ℤ) ≤ nE := by positivity
  have hnTz : (0 : ℤ) ≤ nT := by positivity
  have v1 : Expr.val ⟨loc, μ⟩ (.load (.var lE)) = nE := by simp [Expr.val, hlE, hEn, hE]
  have v2 : Expr.val ⟨Function.update loc jE (nE : ℤ), μ⟩
      (.load (.op .sub (.var lE) (.const 1))) = CLS := by
    simp [Expr.val, Op.eval, hl1, hsub, hC]
  have v3 : Expr.val ⟨Function.update (Function.update loc jE (nE : ℤ)) jC (CLS : ℤ), μ⟩
      (.load (.var jC)) = nT := by simp [Expr.val, hl2, hCn, hT]
  unfold sr2lnkrtTuAsTDNRead
  refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
  · rw [v1]
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    · rw [v2]
      refine Ends.setLast ?_ ?_ (by simp [Expr.cost])
      · rw [v3]
        apply hQ
        · simp [Function.update, hjET, hjEC]
        · simp [Function.update, hjCT]
        · simp
        · intro i h1 h2 h3
          simp [Function.update, h1, h2, h3]
      · simp [Expr.Safe, Expr.val, Limits.Addr, hl2]
        exact hCs
    · simp [Expr.Safe, Expr.val, Limits.Addr, Op.eval, hl1]
      omega
  · simp [Expr.Safe, Expr.val, Limits.Addr, hlE]
    omega

/-! ## 4. The embedded wEdges call -/

section EdCall

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L}
  {nc : ℕ} {om : Sr2lnkxOm L nc}


end EdCall

/-! ## 5. Size fact (risk C) -/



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
# Nested kind RAM, wTups package: prologue glue, phase 1 (`ModSr2LayNestedKindRamTuAsTD5a`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD4. New file.

## Local frame (base `a`)
`a+0..a+18` = stage A (`sr2lnkrtTuAsTDPA19`: `P numJ nP Scr t Kc nTg nF nB PA 3nB nPv nI numJ/nP SL AO nInv nMK PV`), inputs `a+19 = EDG`, `a+23 = TUP`, `a+24 = N`;
`a+20 a+21 a+22` = outputs of the Ed reads `nE CLS nT` (`sr2lnkrtTuAsTDNRead (a+19) (a+20) (a+21) (a+22)`);
layout block `b = a+25`: `b+0..b+29` (`sr2lnkrtTuAsTDPLayVals`); slot block `s0 = a+55`: local `s0 + i` = AsTD4 slot `i` (`i < 30`).

## Phase 1 (`sr2lnkrtTuAsTDQS0`, one `set` block, then the layout block with PROVISIONAL totals 0)
`b+0 := TUP + (1 + 16 nT)`, `b+1 := nT`, `b+2 := nE`, `b+3 := nW`, `b+4..b+6 := 0` (`totW totN totJ`, unknown yet), `b+7 := nInv`, `b+8 := nI`, `b+9 := nMK`,
slots `0 N`, `1 nE`, `2 EDG`, `3 CLS`, `4 nI`, `12 pIn = 0`, `13 pOut = pO` (program constant `L.np - 1`), `29 nP`. Then `sr2lnkrtTuAsTDP_lay` with `z0 = {z with totW := 0, totN := 0, totJ := 0}`.
The first 11 region starts `OW ON OJ REP Cx Ck Cb Cl Cd Ck1 DWE` do not depend on the totals, so they are final after phase 1.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The target valuation of phase 1. -/
def sr2lnkrtTuAsTDQTgt (a : ℕ) (head : List ℤ) (lay slot : ℕ → ℤ) : ℕ → ℤ := fun x =>
  if x < a then 0 else if x < a + 25 then head.getD (x - a) 0
  else if x < a + 55 then lay (x - (a + 25)) else slot (x - (a + 55))

theorem sr2lnkrtTuAsTDQ_tA (a : ℕ) (head : List ℤ) (lay slot : ℕ → ℤ) (i : ℕ) (hi : i < 25) :
    sr2lnkrtTuAsTDQTgt a head lay slot (a + i) = head.getD i 0 := by
  unfold sr2lnkrtTuAsTDQTgt
  rw [if_neg (by omega), if_pos (by omega)]; simp

theorem sr2lnkrtTuAsTDQ_tL (a : ℕ) (head : List ℤ) (lay slot : ℕ → ℤ) (i : ℕ) (hi : i < 30) :
    sr2lnkrtTuAsTDQTgt a head lay slot (a + 25 + i) = lay i := by
  unfold sr2lnkrtTuAsTDQTgt
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem sr2lnkrtTuAsTDQ_tS (a : ℕ) (head : List ℤ) (lay slot : ℕ → ℤ) (i : ℕ) :
    sr2lnkrtTuAsTDQTgt a head lay slot (a + 55 + i) = slot i := by
  unfold sr2lnkrtTuAsTDQTgt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

/-- Values of the slot locals (indices without runtime source here are `0`, not asserted). -/
def sr2lnkrtTuAsTDQSlot (N nE EDG CLS nI nP pO : ℕ) (i : ℕ) : ℤ :=
  if i = 0 then N else if i = 1 then nE else if i = 2 then EDG else if i = 3 then CLS
  else if i = 4 then nI else if i = 12 then 0 else if i = 13 then (pO : ℤ)
  else if i = 29 then nP else 0

/-- The slot indices set by phase 1. -/
def sr2lnkrtTuAsTDQKnown : List ℕ := [0, 1, 2, 3, 4, 12, 13, 29]

/-- Head: the 25 locals `a..a+24` (only the used ones are nonzero). -/
def sr2lnkrtTuAsTDQHead (nP nW nI nInv nMK EDG nE CLS nT TUP N : ℕ) : List ℤ :=
  [0, 0, nP, 0, 0, 0, 0, 0, 0, 0, nW, 0, nI, 0, 0, 0, nInv, nMK, 0, EDG, nE, CLS, nT, TUP, N]

/-- The set block of phase 1. -/
def sr2lnkrtTuAsTDQS0 (a pO : ℕ) : List (ℕ × Expr) :=
  [(a + 25, v (a + 23) +' (k 1 +' k 16 *' v (a + 22))), (a + 25 + 1, v (a + 22)), (a + 25 + 2, v (a + 20)),
   (a + 25 + 3, v (a + 10)), (a + 25 + 4, k 0), (a + 25 + 5, k 0), (a + 25 + 6, k 0),
   (a + 25 + 7, v (a + 16)), (a + 25 + 8, v (a + 12)), (a + 25 + 9, v (a + 17)),
   (a + 55, v (a + 24)), (a + 55 + 1, v (a + 20)), (a + 55 + 2, v (a + 19)), (a + 55 + 3, v (a + 21)),
   (a + 55 + 4, v (a + 12)), (a + 55 + 12, k 0), (a + 55 + 13, k pO),
   (a + 55 + 29, v (a + 2))]

theorem sr2lnkrtTuAsTDQ_s0_cost (a pO : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQS0 a pO) ≤ 120 := by
  simp [sr2lnkrtTuAsTDQS0, sr2lnkrtTuAsTDPCost, Expr.cost]


/-- The layout values as a function (provisional `z`). -/
def sr2lnkrtTuAsTDQLay (B0 : ℕ) (z : Sr2lnkrtTuSz) (i : ℕ) : ℤ := (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0

theorem sr2lnkrtTuAsTDQ_s0_ok {lim : Limits} {μ : ℕ → ℤ} (a nP pO nW nI nInv nMK EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz) (hz1 : z.nT = nT) (hz2 : z.nE = nE) (hz3 : z.nW = nW) (hz4 : z.totW = 0)
    (hz5 : z.totN = 0) (hz6 : z.totJ = 0) (hz7 : z.nInv = nInv) (hz8 : z.nI = nI) (hz9 : z.nMK = nMK)
    (hB0 : B0 = TUP + 1 + 16 * nT) (hwB : (B0 : ℤ) ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) (hnP1 : 1 ≤ nP) (hnPw : (nP : ℤ) ≤ lim.word) (hpO : (pO : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDQTgt a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
      (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)) μ (sr2lnkrtTuAsTDQS0 a pO)
      [a + 2, a + 10, a + 12, a + 16, a + 17, a + 19, a + 20, a + 21, a + 22, a + 23, a + 24] := by
  have tA := sr2lnkrtTuAsTDQ_tA a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  have tL := sr2lnkrtTuAsTDQ_tL a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  have tS := sr2lnkrtTuAsTDQ_tS a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  generalize sr2lnkrtTuAsTDQTgt a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO) = tgt at *
  have a2 : tgt (a + 2) = nP := by rw [tA 2 (by norm_num)]; rfl
  have a10 : tgt (a + 10) = nW := by rw [tA 10 (by norm_num)]; rfl
  have a12 : tgt (a + 12) = nI := by rw [tA 12 (by norm_num)]; rfl
  have a16 : tgt (a + 16) = nInv := by rw [tA 16 (by norm_num)]; rfl
  have a17 : tgt (a + 17) = nMK := by rw [tA 17 (by norm_num)]; rfl
  have a19 : tgt (a + 19) = EDG := by rw [tA 19 (by norm_num)]; rfl
  have a20 : tgt (a + 20) = nE := by rw [tA 20 (by norm_num)]; rfl
  have a21 : tgt (a + 21) = CLS := by rw [tA 21 (by norm_num)]; rfl
  have a22 : tgt (a + 22) = nT := by rw [tA 22 (by norm_num)]; rfl
  have a23 : tgt (a + 23) = TUP := by rw [tA 23 (by norm_num)]; rfl
  have a24 : tgt (a + 24) = N := by rw [tA 24 (by norm_num)]; rfl
  have l0 : tgt (a + 25) = B0 := by
    have := tL 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl
  have l1 : tgt (a + 25 + 1) = nT := by rw [tL 1 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz1]
  have l2 : tgt (a + 25 + 2) = nE := by rw [tL 2 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz2]
  have l3 : tgt (a + 25 + 3) = nW := by rw [tL 3 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz3]
  have l4 : tgt (a + 25 + 4) = 0 := by rw [tL 4 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz4]
  have l5 : tgt (a + 25 + 5) = 0 := by rw [tL 5 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz5]
  have l6 : tgt (a + 25 + 6) = 0 := by rw [tL 6 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz6]
  have l7 : tgt (a + 25 + 7) = nInv := by rw [tL 7 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz7]
  have l8 : tgt (a + 25 + 8) = nI := by rw [tL 8 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz8]
  have l9 : tgt (a + 25 + 9) = nMK := by rw [tL 9 (by norm_num)]; simp [sr2lnkrtTuAsTDQLay, sr2lnkrtTuAsTDPLayVals, hz9]
  have s0 : tgt (a + 55) = N := by
    have := tS 0; rw [Nat.add_zero] at this; rw [this]; simp [sr2lnkrtTuAsTDQSlot]
  have s1 : tgt (a + 55 + 1) = nE := by rw [tS 1]; simp [sr2lnkrtTuAsTDQSlot]
  have s2 : tgt (a + 55 + 2) = EDG := by rw [tS 2]; simp [sr2lnkrtTuAsTDQSlot]
  have s3 : tgt (a + 55 + 3) = CLS := by rw [tS 3]; simp [sr2lnkrtTuAsTDQSlot]
  have s4 : tgt (a + 55 + 4) = nI := by rw [tS 4]; simp [sr2lnkrtTuAsTDQSlot]
  have s12 : tgt (a + 55 + 12) = 0 := by rw [tS 12]; simp [sr2lnkrtTuAsTDQSlot]
  have s13 : tgt (a + 55 + 13) = pO := by
    rw [tS 13]; simp [sr2lnkrtTuAsTDQSlot]
  have s29 : tgt (a + 55 + 29) = nP := by rw [tS 29]; simp [sr2lnkrtTuAsTDQSlot]
  clear tA tL tS
  simp only [sr2lnkrtTuAsTDQS0, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe, Expr.val, Op.eval,
    a2, a10, a12, a16, a17, a19, a20, a21, a22, a23, a24, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9,
    s0, s1, s2, s3, s4, s12, s13, s29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_append]
  simp only [add_right_inj, Nat.add_left_cancel_iff, true_or, or_true, true_and, and_true, forall_const, ne_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, abs_le, Nat.reduceEqDiff, false_or, or_false,
    forall_eq_or_imp, forall_eq, imp_self, implies_true, and_self, false_implies, implies_true, Nat.cast_zero, Nat.cast_ofNat]
  clear * - hwB hnPw hnP1 hB0 h16 hpO
  omega


/-- Phase 1b: the Ed reads, the set block, the layout block (provisional totals). -/
def sr2lnkrtTuAsTDQP1b (a pO : ℕ) : Stmt :=
  sr2lnkrtTuAsTDNRead (a + 19) (a + 20) (a + 21) (a + 22) ;;
    (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQS0 a pO) ;; sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPLay (a + 25)))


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
# Nested kind RAM, wTups package: prologue glue, phase 2 (`ModSr2LayNestedKindRamTuAsTD5b`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD4. New file. Between the OW/ON/OJ prefix-sum stages and the first stage that needs `totW totN totJ`
(or the layout addresses `WB ..`): `b+4 := M[OW + nT]`, `b+5 := M[ON + nT]`, `b+6 := M[OJ + nT]` (locals `b+10 b+11 b+12 = OW ON OJ`, `b+1 = nT`), then the layout block again
with the true totals. `sr2lnkrtTuAsTDQ_p2`: time `<= 280`.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The three total reads. -/
def sr2lnkrtTuAsTDQRd3 (b : ℕ) : List (ℕ × Expr) :=
  [(b + 4, .load (v (b + 10) +' v (b + 1))), (b + 5, .load (v (b + 11) +' v (b + 1))),
   (b + 6, .load (v (b + 12) +' v (b + 1)))]

/-- Phase 2. -/
def sr2lnkrtTuAsTDQP2 (b : ℕ) : Stmt :=
  sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQRd3 b) ;; sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDPLay b)

theorem sr2lnkrtTuAsTDQ_rd3_cost (b : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQRd3 b) ≤ 40 := by
  simp [sr2lnkrtTuAsTDQRd3, sr2lnkrtTuAsTDPCost, Expr.cost]

theorem sr2lnkrtTuAsTDQ_rd3_ok {lim : Limits} {μ : ℕ → ℤ} (b B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hsp : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space)
    (hmW : μ (sr2lnkrtTuLayOW B0 + z.nT) = z.totW) (hmN : μ (sr2lnkrtTuLayON B0 z + z.nT) = z.totN)
    (hmJ : μ (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ)
    (hwO : (sr2lnkrtTuLayOJ B0 z + z.nT : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDPLayTgt b B0 z) μ (sr2lnkrtTuAsTDQRd3 b)
      [b, b + 1, b + 2, b + 3, b + 7, b + 8, b + 9, b + 10, b + 11, b + 12] := by
  have e1 := sr2lnkrtTuAsTDP_lay_t1 b B0 z
  have e4 := sr2lnkrtTuAsTDP_lay_t4 b B0 z
  have e5 := sr2lnkrtTuAsTDP_lay_t5 b B0 z
  have e6 := sr2lnkrtTuAsTDP_lay_t6 b B0 z
  have e10 := sr2lnkrtTuAsTDP_lay_t10 b B0 z
  have e11 := sr2lnkrtTuAsTDP_lay_t11 b B0 z
  have e12 := sr2lnkrtTuAsTDP_lay_t12 b B0 z
  have hON : sr2lnkrtTuLayON B0 z = sr2lnkrtTuLayOW B0 + (z.nT + 1) := rfl
  have hOJ : sr2lnkrtTuLayOJ B0 z = sr2lnkrtTuLayON B0 z + (z.nT + 1) := rfl
  generalize sr2lnkrtTuAsTDPLayTgt b B0 z = tgt at *
  generalize sr2lnkrtTuLayOW B0 = OW at *
  generalize sr2lnkrtTuLayON B0 z = ON at *
  generalize sr2lnkrtTuLayOJ B0 z = OJ at *
  simp only [sr2lnkrtTuAsTDQRd3, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe, Expr.val, Op.eval,
    Limits.Addr, e1, e4, e5, e6, e10, e11, e12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  have c1 : ((OW : ℤ) + z.nT).toNat = OW + z.nT := by omega
  have c2 : ((ON : ℤ) + z.nT).toNat = ON + z.nT := by omega
  have c3 : ((OJ : ℤ) + z.nT).toNat = OJ + z.nT := by omega
  simp only [c1, c2, c3, hmW, hmN, hmJ]
  generalize z.nT = nT at *
  generalize z.totW = tW at *
  generalize z.totN = tN at *
  generalize z.totJ = tJ at *
  clear * - hsp hwO hON hOJ
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, abs_le, true_and, and_true, true_or, or_true, and_self]
  omega


/-- **Phase 2.** Locals `b+0..3, b+7..9` hold the layout inputs of the true `z` and `b+10..12 = OW ON OJ`; after the block, `b + i` (`i < 30`) hold
`sr2lnkrtTuAsTDPLayVals B0 z`; other locals and memory unchanged. -/
theorem sr2lnkrtTuAsTDQ_p2 {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} (b B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hw : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (hsp : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space)
    (hmW : μ (sr2lnkrtTuLayOW B0 + z.nT) = z.totW) (hmN : μ (sr2lnkrtTuLayON B0 z + z.nT) = z.totN)
    (hmJ : μ (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ)
    (hin : ∀ i < 10, (i < 4 ∨ 7 ≤ i) → loc (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (hOW : loc (b + 10) = sr2lnkrtTuLayOW B0) (hON : loc (b + 11) = sr2lnkrtTuLayON B0 z)
    (hOJ : loc (b + 12) = sr2lnkrtTuLayOJ B0 z) {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ, (∀ i < 30, loc' (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) →
      (∀ i, (i < b ∨ b + 30 ≤ i) → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDQP2 b) ⟨loc, μ⟩ 280 Q := by
  have hOJw : (sr2lnkrtTuLayOJ B0 z + z.nT : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    have e1 : sr2lnkrtTuLayEnd B0 z = sr2lnkrtTuLayJOF B0 z + z.totJ := rfl
    have e2 : sr2lnkrtTuLayJOF B0 z = sr2lnkrtTuLayINV B0 z + z.nInv := rfl
    have e3 : sr2lnkrtTuLayINV B0 z = sr2lnkrtTuLayVOF B0 z + z.nI * z.totW := rfl
    have e4 : sr2lnkrtTuLayVOF B0 z = sr2lnkrtTuLayRCL B0 z + z.nI * z.totW := rfl
    have e5 : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
    have e6 : sr2lnkrtTuLayMKX B0 z = sr2lnkrtTuLayMKT B0 z + z.nMK := rfl
    have e7 : sr2lnkrtTuLayMKT B0 z = sr2lnkrtTuLayNB B0 z + z.nW * z.totN := rfl
    have e8 : sr2lnkrtTuLayNB B0 z = sr2lnkrtTuLayWB B0 z + z.nW * z.totW := rfl
    have e9 : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
    have e10 : sr2lnkrtTuLayDWE B0 z = sr2lnkrtTuLayCk1 B0 z + z.nT := rfl
    have e11 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
    have e12 : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
    have e13 : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
    have e14 : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
    have e15 : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
    have e16 : sr2lnkrtTuLayCx B0 z = sr2lnkrtTuLayREP B0 z + z.nT := rfl
    have e17 : sr2lnkrtTuLayREP B0 z = sr2lnkrtTuLayOJ B0 z + (z.nT + 1) := rfl
    generalize z.nE * z.nW = p1 at *
    generalize z.nW * z.totW = p2 at *
    generalize z.nW * z.totN = p3 at *
    generalize z.nI * z.totW = p4 at *
    have : ((sr2lnkrtTuLayOJ B0 z + z.nT : ℕ) : ℤ) ≤ (sr2lnkrtTuLayEnd B0 z : ℕ) := by
      exact_mod_cast (by omega : sr2lnkrtTuLayOJ B0 z + z.nT ≤ sr2lnkrtTuLayEnd B0 z)
    exact_mod_cast this
  unfold sr2lnkrtTuAsTDQP2
  refine Ends.mono (T := 40 + 240) ?_ (by omega) fun _ h => h
  refine Ends.next (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQRd3 b))
    (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDPLayTgt b B0 z) (μ := μ) (sr2lnkrtTuAsTDQRd3 b)
      [b, b + 1, b + 2, b + 3, b + 7, b + 8, b + 9, b + 10, b + 11, b + 12] loc _ ?_
      (sr2lnkrtTuAsTDQ_rd3_ok b B0 z hsp hmW hmN hmJ hOJw) ?_)
    (by have := sr2lnkrtTuAsTDQ_rd3_cost b; omega)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sr2lnkrtTuAsTDP_lay_t0]; simpa [sr2lnkrtTuAsTDPLayVals] using hin 0 (by omega) (by omega)
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 1 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 2 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 3 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 7 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 8 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_key, hin 9 (by omega) (by omega)]
    · rw [sr2lnkrtTuAsTDP_lay_t10, hOW]
    · rw [sr2lnkrtTuAsTDP_lay_t11, hON]
    · rw [sr2lnkrtTuAsTDP_lay_t12, hOJ]
  · intro loc1 h1 hF1
    have hc3 := sr2lnkrtTuAsTDQ_rd3_cost b
    have hin' : ∀ i < 10, loc1 (b + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := by
      intro i hi
      rw [← sr2lnkrtTuAsTDP_lay_key]
      apply h1
      simp only [sr2lnkrtTuAsTDQRd3, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      omega
    refine Ends.mono (sr2lnkrtTuAsTDP_lay b B0 z hw hin' ?_) (by omega) (fun _ h => h)
    intro loc2 h2 hF2
    refine hQ loc2 h2 (fun i hi => ?_)
    rw [hF2 i hi, hF1 i]
    simp only [sr2lnkrtTuAsTDQRd3, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: prologue = stage A ;; phase 1b (`ModSr2LayNestedKindRamTuAsTD5c`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD4.
`sr2lnkrtTuAsTDQPro c M pdiv ppv pO` = `sr2lnkrtTuAsTDPStageA c M pdiv ppv ;; sr2lnkrtTuAsTDQP1b c pO` (local base `a = c`).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTDQPro (c M pdiv ppv pO : ℕ) : Stmt :=
  sr2lnkrtTuAsTDPStageA c M pdiv ppv ;; sr2lnkrtTuAsTDQP1b c pO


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
# Nested kind RAM, wTups package: prologue tail slots (`ModSr2LayNestedKindRamTuAsTD6a`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD5. New file.

## TD9 CHANGE 2: new field `nIc` (csr numI) in `Sr2lnkrtTuAsTDQTIn`, input local `c + 162`; slot 25 value, c+80, stLen use it (nI = nTg/nF only for slot 4); `hnI : 1 <= q.nIc`; known-input list gets `c + 162`.
## TD9 CHANGE: `ibA := nlA + nT + 1` (1-cell gap after NL slot, matches `sr2lnkrtTuAsNU2Shift`; set expr of c+140 too).

## Local frame (extends TD5a; slots follow TDM's AsTD4b: 41 TtOx=E_OFF, 42 nJOx=numR+1, 43 PScEI=M[E_OFF+numR], 44 PScPH=cZ+1, 45 PScLO=numR*numJ+3, 46 PScLV=M[L_OFF+numR*numJ])
INPUTS `c+125..c+132 = numR T_TAB E_OFF E_I E_D L_OFF L_VAL PH`; temps `c+133..c+150`; slot `i` is local `c+55+i` (slots up to 63 reserved: c+118). `sr2lnkrtTuAsTDQ_tail` (time <= 500) sets slots
`sr2lnkrtTuAsTDQTSlots = [5..11,14..28,41..46]` to `sr2lnkrtTuAsTDQTVal q i`. Hypotheses: `sigA <= word`, `EO+numR`, `LO+numRJ`, `DD`, `nGc`, `3 Wc <= word`, `1 <= nI`, the two loads (`< space`, cell values).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- Inputs of the tail block (math values). -/
structure Sr2lnkrtTuAsTDQTIn where
  numR : ℕ
  numJ : ℕ
  nI : ℕ
  nT : ℕ
  nE : ℕ
  Kc : ℕ
  PA : ℕ
  End : ℕ
  OJ : ℕ
  JOF : ℕ
  VOF : ℕ
  RCL : ℕ
  TS : ℕ
  EO : ℕ
  EI : ℕ
  ED : ℕ
  LO : ℕ
  LV : ℕ
  PH : ℕ
  psEIc : ℕ
  lvN : ℕ
  nGc : ℕ
  Wc : ℕ
  nTg : ℕ
  /-- TD9: the csr count `numI` (psST.c, slot 25, stLen); NOT `nI = Y.nInd = nTg/nF`. Input local `c + 162`. -/
  nIc : ℕ

namespace Sr2lnkrtTuAsTDQTIn

variable (q : Sr2lnkrtTuAsTDQTIn)

def numRJ : ℕ := q.numR * q.numJ
def cZ : ℕ := q.PA * q.numR
def lamB : ℕ := q.End + (5 * q.nT + 2)
def E0 : ℕ := q.lamB + q.nTg
def idA : ℕ := q.E0 + 12
def nlA : ℕ := q.idA + (q.nE + 1)
def ibA : ℕ := q.nlA + q.nT + 1
def sbA : ℕ := q.ibA + (q.nT + 1)
def eiA : ℕ := q.sbA + (q.nT + 1)
def edA : ℕ := q.eiA + q.psEIc
def oxA : ℕ := q.edA + q.psEIc
def stA : ℕ := q.oxA + (q.numR + 2)
def stLen : ℕ := (q.numJ + 1) * q.nIc
def phA : ℕ := q.stA + q.stLen
def loA : ℕ := q.phA + (q.cZ + 1)
def lvA : ℕ := q.loA + (q.numRJ + 3)
def sigA : ℕ := q.lvA + q.lvN
def Cr : ℕ := q.End + (q.nT + 1)
def Cj : ℕ := q.Cr + (q.nT + q.nT)
def DD : ℕ := 3 * q.Wc * q.Kc

end Sr2lnkrtTuAsTDQTIn

/-- Values by offset from `c`. -/
def sr2lnkrtTuAsTDQTVals (q : Sr2lnkrtTuAsTDQTIn) (k : ℕ) : ℤ :=
  if k = 1 then ((q.numJ : ℕ) : ℤ)
  else if k = 5 then ((q.Kc : ℕ) : ℤ)
  else if k = 6 then ((q.nTg : ℕ) : ℤ)
  else if k = 92 then ((q.lamB : ℕ) : ℤ)
  else if k = 9 then ((q.PA : ℕ) : ℤ)
  else if k = 12 then ((q.nI : ℕ) : ℤ)
  else if k = 162 then ((q.nIc : ℕ) : ℤ)
  else if k = 26 then ((q.nT : ℕ) : ℤ)
  else if k = 27 then ((q.nE : ℕ) : ℤ)
  else if k = 37 then ((q.OJ : ℕ) : ℤ)
  else if k = 50 then ((q.RCL : ℕ) : ℤ)
  else if k = 51 then ((q.VOF : ℕ) : ℤ)
  else if k = 53 then ((q.JOF : ℕ) : ℤ)
  else if k = 54 then ((q.End : ℕ) : ℤ)
  else if k = 125 then ((q.numR : ℕ) : ℤ)
  else if k = 126 then ((q.TS : ℕ) : ℤ)
  else if k = 127 then ((q.EO : ℕ) : ℤ)
  else if k = 128 then ((q.EI : ℕ) : ℤ)
  else if k = 129 then ((q.ED : ℕ) : ℤ)
  else if k = 130 then ((q.LO : ℕ) : ℤ)
  else if k = 131 then ((q.LV : ℕ) : ℤ)
  else if k = 132 then ((q.PH : ℕ) : ℤ)
  else if k = 133 then ((q.psEIc : ℕ) : ℤ)
  else if k = 134 then ((q.numRJ : ℕ) : ℤ)
  else if k = 135 then ((q.lvN : ℕ) : ℤ)
  else if k = 136 then ((q.cZ : ℕ) : ℤ)
  else if k = 137 then ((q.E0 : ℕ) : ℤ)
  else if k = 138 then ((q.idA : ℕ) : ℤ)
  else if k = 139 then ((q.nlA : ℕ) : ℤ)
  else if k = 140 then ((q.ibA : ℕ) : ℤ)
  else if k = 141 then ((q.sbA : ℕ) : ℤ)
  else if k = 142 then ((q.eiA : ℕ) : ℤ)
  else if k = 143 then ((q.edA : ℕ) : ℤ)
  else if k = 144 then ((q.oxA : ℕ) : ℤ)
  else if k = 145 then ((q.stA : ℕ) : ℤ)
  else if k = 146 then ((q.stLen : ℕ) : ℤ)
  else if k = 147 then ((q.phA : ℕ) : ℤ)
  else if k = 96 then ((q.EO : ℕ) : ℤ)
  else if k = 97 then ((q.numR + 1 : ℕ) : ℤ)
  else if k = 98 then ((q.psEIc : ℕ) : ℤ)
  else if k = 99 then ((q.cZ + 1 : ℕ) : ℤ)
  else if k = 100 then ((q.numRJ + 3 : ℕ) : ℤ)
  else if k = 101 then ((q.lvN : ℕ) : ℤ)
  else if k = 148 then ((q.loA : ℕ) : ℤ)
  else if k = 149 then ((q.lvA : ℕ) : ℤ)
  else if k = 150 then ((q.sigA : ℕ) : ℤ)
  else if k = 60 then ((q.nGc : ℕ) : ℤ)
  else if k = 61 then ((q.Cr : ℕ) : ℤ)
  else if k = 62 then ((q.Cj : ℕ) : ℤ)
  else if k = 63 then ((q.OJ : ℕ) : ℤ)
  else if k = 64 then ((q.sbA : ℕ) : ℤ)
  else if k = 65 then ((q.JOF : ℕ) : ℤ)
  else if k = 66 then ((q.sigA : ℕ) : ℤ)
  else if k = 69 then ((q.TS : ℕ) : ℤ)
  else if k = 70 then ((q.numJ : ℕ) : ℤ)
  else if k = 71 then ((q.EI : ℕ) : ℤ)
  else if k = 72 then ((q.ED : ℕ) : ℤ)
  else if k = 73 then ((q.PH : ℕ) : ℤ)
  else if k = 74 then ((q.LO : ℕ) : ℤ)
  else if k = 75 then ((q.LV : ℕ) : ℤ)
  else if k = 76 then ((q.cZ : ℕ) : ℤ)
  else if k = 77 then ((q.numRJ + 1 : ℕ) : ℤ)
  else if k = 78 then ((q.lvN : ℕ) : ℤ)
  else if k = 79 then ((q.DD : ℕ) : ℤ)
  else if k = 80 then ((q.nIc : ℕ) : ℤ)
  else if k = 81 then ((q.VOF : ℕ) : ℤ)
  else if k = 82 then ((q.RCL : ℕ) : ℤ)
  else if k = 83 then ((q.phA : ℕ) : ℤ)
  else 0

/-- The target valuation. -/
def sr2lnkrtTuAsTDQTTgt (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) : ℕ → ℤ := fun x =>
  if c ≤ x then sr2lnkrtTuAsTDQTVals q (x - c) else 0

theorem sr2lnkrtTuAsTDQT_key (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (k : ℕ) :
    sr2lnkrtTuAsTDQTTgt c q (c + k) = sr2lnkrtTuAsTDQTVals q k := by
  simp [sr2lnkrtTuAsTDQTTgt]

/-- The tail slot indices set by this block. -/
def sr2lnkrtTuAsTDQTSlots : List ℕ := [5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 37, 41, 42, 43, 44, 45, 46]

/-- The values of those slots. -/
def sr2lnkrtTuAsTDQTVal (q : Sr2lnkrtTuAsTDQTIn) (i : ℕ) : ℤ :=
  if i = 5 then q.nGc else if i = 6 then q.Cr else if i = 7 then q.Cj else if i = 8 then q.OJ
  else if i = 9 then q.sbA else if i = 10 then q.JOF else if i = 11 then q.sigA else if i = 14 then q.TS
  else if i = 15 then q.numJ else if i = 16 then q.EI else if i = 17 then q.ED else if i = 18 then q.PH
  else if i = 19 then q.LO else if i = 20 then q.LV else if i = 21 then q.cZ
  else if i = 22 then q.numRJ + 1 else if i = 23 then q.lvN else if i = 24 then q.DD
  else if i = 25 then q.nIc else if i = 26 then q.VOF else if i = 27 then q.RCL else if i = 28 then q.phA
  else if i = 37 then q.lamB else if i = 41 then q.EO else if i = 42 then q.numR + 1 else if i = 43 then q.psEIc
  else if i = 44 then q.cZ + 1 else if i = 45 then q.numRJ + 3 else if i = 46 then q.lvN
  else 0

/-- The assignments. -/
def sr2lnkrtTuAsTDQTSets (c : ℕ) (nGc Wc : ℕ) : List (ℕ × Expr) :=
  [(c + 133, Light.M (v (c + 127) +' v (c + 125))),
   (c + 134, v (c + 125) *' v (c + 1)),
   (c + 135, Light.M (v (c + 130) +' v (c + 134))),
   (c + 136, v (c + 9) *' v (c + 125)),
   (c + 92, v (c + 54) +' (k 5 *' v (c + 26) +' k 2)),
   (c + 137, v (c + 92) +' v (c + 6)),
   (c + 138, v (c + 137) +' k 12),
   (c + 139, v (c + 138) +' (v (c + 27) +' k 1)),
   (c + 140, v (c + 139) +' (v (c + 26) +' k 1)),
   (c + 141, v (c + 140) +' (v (c + 26) +' k 1)),
   (c + 142, v (c + 141) +' (v (c + 26) +' k 1)),
   (c + 143, v (c + 142) +' v (c + 133)),
   (c + 144, v (c + 143) +' v (c + 133)),
   (c + 145, v (c + 144) +' (v (c + 125) +' k 2)),
   (c + 146, (v (c + 1) +' k 1) *' v (c + 162)),
   (c + 147, v (c + 145) +' v (c + 146)),
   (c + 148, v (c + 147) +' (v (c + 136) +' k 1)),
   (c + 149, v (c + 148) +' (v (c + 134) +' k 3)),
   (c + 150, v (c + 149) +' v (c + 135)),
   (c + 60, k nGc),
   (c + 61, v (c + 54) +' (v (c + 26) +' k 1)),
   (c + 62, v (c + 61) +' (v (c + 26) +' v (c + 26))),
   (c + 63, v (c + 37)), (c + 64, v (c + 141)), (c + 65, v (c + 53)), (c + 66, v (c + 150)),
   (c + 69, v (c + 126)), (c + 70, v (c + 1)), (c + 71, v (c + 128)), (c + 72, v (c + 129)),
   (c + 73, v (c + 132)), (c + 74, v (c + 130)), (c + 75, v (c + 131)), (c + 76, v (c + 136)),
   (c + 77, v (c + 134) +' k 1), (c + 78, v (c + 135)), (c + 79, k (3 * Wc) *' v (c + 5)),
   (c + 80, v (c + 162)), (c + 81, v (c + 51)), (c + 82, v (c + 50)), (c + 83, v (c + 147)),
   (c + 96, v (c + 127)), (c + 97, v (c + 125) +' k 1), (c + 98, v (c + 133)), (c + 99, v (c + 136) +' k 1),
   (c + 100, v (c + 134) +' k 3), (c + 101, v (c + 135))]

theorem sr2lnkrtTuAsTDQT_cost (c nGc Wc : ℕ) :
    sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQTSets c nGc Wc) ≤ 500 := by
  simp [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDPCost, Expr.cost]

/-- The known (input) locals. -/
def sr2lnkrtTuAsTDQTKnown (c : ℕ) : List ℕ :=
  [c + 1, c + 5, c + 6, c + 9, c + 12, c + 26, c + 27, c + 37, c + 50, c + 51, c + 53, c + 54, c + 162, c + 125, c + 126,
   c + 127, c + 128, c + 129, c + 130, c + 131, c + 132]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTDQT_ok (lim : Limits) (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (μ : ℕ → ℤ)
    (hw : (q.sigA : ℤ) ≤ lim.word) (hw1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word) (hwD : (q.DD : ℤ) ≤ lim.word) (hnG : (q.nGc : ℤ) ≤ lim.word) (hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word)
    (hnI : (q.numJ : ℤ) + 1 ≤ lim.word) (hs1 : q.EO + q.numR < lim.space) (hs2 : q.LO + q.numRJ < lim.space)
    (hm1 : μ (q.EO + q.numR) = q.psEIc) (hm2 : μ (q.LO + q.numRJ) = q.lvN) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDQTTgt c q) μ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc)
      (sr2lnkrtTuAsTDQTKnown c) := by
  simp only [↓RamLib.litIte, sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe,
    Expr.val, Op.eval, sr2lnkrtTuAsTDQT_key, sr2lnkrtTuAsTDQTVals, List.cons_append, List.nil_append,
    List.forall_mem_cons, ↓RamLib.memAddLit, List.forall_mem_nil, List.not_mem_nil, false_implies, implies_true,
    or_false, Nat.reduceEqDiff,
    if_true, if_false, ite_true, ite_false, OfNat.ofNat_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, true_or, or_true, and_true, true_and]
  have hsig := hw
  have hwD' := hwD
  simp only [Sr2lnkrtTuAsTDQTIn.numRJ, Sr2lnkrtTuAsTDQTIn.cZ, Sr2lnkrtTuAsTDQTIn.E0, Sr2lnkrtTuAsTDQTIn.lamB, Sr2lnkrtTuAsTDQTIn.idA,
    Sr2lnkrtTuAsTDQTIn.nlA, Sr2lnkrtTuAsTDQTIn.ibA, Sr2lnkrtTuAsTDQTIn.sbA, Sr2lnkrtTuAsTDQTIn.eiA,
    Sr2lnkrtTuAsTDQTIn.edA, Sr2lnkrtTuAsTDQTIn.oxA, Sr2lnkrtTuAsTDQTIn.stA, Sr2lnkrtTuAsTDQTIn.stLen,
    Sr2lnkrtTuAsTDQTIn.phA, Sr2lnkrtTuAsTDQTIn.loA, Sr2lnkrtTuAsTDQTIn.lvA, Sr2lnkrtTuAsTDQTIn.sigA,
    Sr2lnkrtTuAsTDQTIn.Cr, Sr2lnkrtTuAsTDQTIn.Cj, Sr2lnkrtTuAsTDQTIn.DD] at *
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, abs_le, Limits.Addr] at *
  have e1 : ((q.EO : ℤ) + q.numR).toNat = q.EO + q.numR := by omega
  have e2 : ((q.LO : ℤ) + q.numR * q.numJ).toNat = q.LO + q.numR * q.numJ := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  rw [e1, e2]
  have p1 : 0 ≤ (q.numR : ℤ) * q.numJ := by positivity
  have p2 : 0 ≤ (q.PA : ℤ) * q.numR := by positivity
  have p3 : 0 ≤ ((q.numJ : ℤ) + 1) * q.nIc := by positivity
  have p4 : 0 ≤ 3 * (q.Wc : ℤ) * q.Kc := by positivity
  generalize (q.numR : ℤ) * q.numJ = a1 at *
  generalize (q.PA : ℤ) * q.numR = a2 at *
  generalize ((q.numJ : ℤ) + 1) * q.nIc = a3 at *
  generalize 3 * (q.Wc : ℤ) * q.Kc = a4 at *
  and_intros
  all_goals first | omega | exact hm1 | exact hm2 | trivial | (intro a ha; simp only [false_or, or_false] at ha ⊢; try omega)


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
# Nested kind RAM, wTups package: prologue second bump block, slots 47..53 and 37 (`ModSr2LayNestedKindRamTuAsTD7a`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD6. New file.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsTDQUIn where
  nTg : ℕ
  nI : ℕ
  nT : ℕ
  nE : ℕ
  nGc : ℕ
  sigA : ℕ
  ibA : ℕ
  FiIB : ℕ
  lamB : ℕ

namespace Sr2lnkrtTuAsTDQUIn

variable (q : Sr2lnkrtTuAsTDQUIn)

def ttA : ℕ := q.sigA + q.nGc * q.nT
def itmA : ℕ := q.ttA + 8 * q.nT
def egA : ℕ := q.itmA + 4 * q.FiIB
def erA : ℕ := q.egA + q.nE
def enA : ℕ := q.erA + q.nE
def ecA : ℕ := q.enA + q.nE
def hdSrA : ℕ := q.ecA + q.nE
def srA : ℕ := q.hdSrA + 14
def wsA : ℕ := q.srA + 8 * q.nE
def hdEtA : ℕ := q.wsA + 8 * q.nE
def etA : ℕ := q.hdEtA + 5
def hdGsA : ℕ := q.etA + 9 * q.nE
def gsA : ℕ := q.hdGsA + 4
def rzA : ℕ := q.gsA + q.nE
def endA : ℕ := q.lamB + q.nTg

end Sr2lnkrtTuAsTDQUIn

def sr2lnkrtTuAsTDQUVals (q : Sr2lnkrtTuAsTDQUIn) (k : ℕ) : ℤ :=
  if k = 6 then (q.nTg : ℤ) else if k = 12 then (q.nI : ℤ) else if k = 26 then (q.nT : ℤ)
  else if k = 27 then (q.nE : ℤ) else if k = 66 then (q.sigA : ℤ) else if k = 140 then (q.ibA : ℤ)
  else if k = 151 then (q.FiIB : ℤ) else if k = 152 then (q.ttA : ℤ) else if k = 153 then (q.itmA : ℤ)
  else if k = 102 then (q.egA : ℤ) else if k = 103 then (q.erA : ℤ) else if k = 104 then (q.enA : ℤ)
  else if k = 105 then (q.ecA : ℤ) else if k = 155 then (q.hdSrA : ℤ) else if k = 106 then (q.srA : ℤ)
  else if k = 157 then (q.wsA : ℤ) else if k = 158 then (q.hdEtA : ℤ) else if k = 159 then (q.etA : ℤ)
  else if k = 160 then (q.hdGsA : ℤ) else if k = 108 then (q.gsA : ℤ) else if k = 107 then (q.rzA : ℤ)
  else if k = 92 then (q.lamB : ℤ) else 0

def sr2lnkrtTuAsTDQUTgt (c : ℕ) (q : Sr2lnkrtTuAsTDQUIn) : ℕ → ℤ := fun x =>
  if c ≤ x then sr2lnkrtTuAsTDQUVals q (x - c) else 0

theorem sr2lnkrtTuAsTDQU_key (c : ℕ) (q : Sr2lnkrtTuAsTDQUIn) (k : ℕ) :
    sr2lnkrtTuAsTDQUTgt c q (c + k) = sr2lnkrtTuAsTDQUVals q k := by
  simp [sr2lnkrtTuAsTDQUTgt]

/-- The second set block. -/
def sr2lnkrtTuAsTDQUSets (c nGc : ℕ) : List (ℕ × Expr) :=
  [(c + 151, Light.M (v (c + 140) +' v (c + 26))),
   (c + 152, v (c + 66) +' (k nGc *' v (c + 26))),
   (c + 153, v (c + 152) +' (k 8 *' v (c + 26))),
   (c + 102, v (c + 153) +' (k 4 *' v (c + 151))),
   (c + 103, v (c + 102) +' v (c + 27)),
   (c + 104, v (c + 103) +' v (c + 27)),
   (c + 105, v (c + 104) +' v (c + 27)),
   (c + 155, v (c + 105) +' v (c + 27)),
   (c + 106, v (c + 155) +' k 14),
   (c + 157, v (c + 106) +' (k 8 *' v (c + 27))),
   (c + 158, v (c + 157) +' (k 8 *' v (c + 27))),
   (c + 159, v (c + 158) +' k 5),
   (c + 160, v (c + 159) +' (k 9 *' v (c + 27))),
   (c + 108, v (c + 160) +' k 4),
   (c + 107, v (c + 108) +' v (c + 27)),
   ]

theorem sr2lnkrtTuAsTDQU_cost (c nGc : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQUSets c nGc) ≤ 300 := by
  simp [sr2lnkrtTuAsTDQUSets, sr2lnkrtTuAsTDPCost, Expr.cost]

def sr2lnkrtTuAsTDQUKnown (c : ℕ) : List ℕ := [c + 6, c + 12, c + 26, c + 27, c + 66, c + 92, c + 140]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTDQU_ok (lim : Limits) (c : ℕ) (q : Sr2lnkrtTuAsTDQUIn) (μ : ℕ → ℤ)
    (hw : ((q.rzA + (q.nI * q.nE + 1) : ℕ) : ℤ) ≤ lim.word) (hnG : (q.nGc : ℤ) ≤ lim.word) (hs : q.ibA + q.nT < lim.space) (hwa : ((q.ibA + q.nT : ℕ) : ℤ) ≤ lim.word)
    (hm : μ (q.ibA + q.nT) = q.FiIB) (hib : q.ibA + q.nT ≤ q.sigA) :
    sr2lnkrtTuAsTDPOk lim (sr2lnkrtTuAsTDQUTgt c q) μ (sr2lnkrtTuAsTDQUSets c q.nGc)
      (sr2lnkrtTuAsTDQUKnown c) := by
  simp only [↓RamLib.litIte, sr2lnkrtTuAsTDQUSets, sr2lnkrtTuAsTDQUKnown, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, Expr.Safe,
    Expr.val, Op.eval, sr2lnkrtTuAsTDQU_key, sr2lnkrtTuAsTDQUVals, List.cons_append, List.nil_append,
    List.forall_mem_cons, ↓RamLib.memAddLit, List.forall_mem_nil, List.not_mem_nil, false_implies, implies_true,
    or_false, Nat.reduceEqDiff,
    if_true, if_false, ite_true, ite_false, OfNat.ofNat_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, true_or, or_true, and_true, true_and]
  simp only [Sr2lnkrtTuAsTDQUIn.ttA, Sr2lnkrtTuAsTDQUIn.itmA, Sr2lnkrtTuAsTDQUIn.egA, Sr2lnkrtTuAsTDQUIn.erA,
    Sr2lnkrtTuAsTDQUIn.enA, Sr2lnkrtTuAsTDQUIn.ecA, Sr2lnkrtTuAsTDQUIn.hdSrA, Sr2lnkrtTuAsTDQUIn.srA,
    Sr2lnkrtTuAsTDQUIn.wsA, Sr2lnkrtTuAsTDQUIn.hdEtA, Sr2lnkrtTuAsTDQUIn.etA, Sr2lnkrtTuAsTDQUIn.hdGsA,
    Sr2lnkrtTuAsTDQUIn.gsA, Sr2lnkrtTuAsTDQUIn.rzA, Sr2lnkrtTuAsTDQUIn.endA] at *
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, abs_le, Limits.Addr] at *
  have e1 : ((q.ibA : ℤ) + q.nT).toNat = q.ibA + q.nT := by omega
  rw [e1]
  have p1 : 0 ≤ (q.nGc : ℤ) * q.nT := by positivity
  have p2 : 0 ≤ (q.nI : ℤ) * q.nE := by positivity
  generalize (q.nGc : ℤ) * q.nT = a1 at *
  generalize (q.nI : ℤ) * q.nE = a2 at *
  and_intros
  all_goals first | omega | exact hm | trivial | (intro a ha; simp only [false_or, or_false] at ha ⊢; try omega)

/-- The slot indices set by the second block. -/
def sr2lnkrtTuAsTDQUSlots : List ℕ := [47, 48, 49, 50, 51, 52, 53]

/-- Their values. -/
def sr2lnkrtTuAsTDQUVal (q : Sr2lnkrtTuAsTDQUIn) (i : ℕ) : ℤ :=
  if i = 47 then q.egA else if i = 48 then q.erA else if i = 49 then q.enA
  else if i = 50 then q.ecA else if i = 51 then q.srA else if i = 52 then q.rzA else if i = 53 then q.gsA else 0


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
# Nested kind RAM, wTups package: the header `ex` function of the prologue slots (`ModSr2LayNestedKindRamTuAsTD7b`)

Prefix `sr2lnkrtTuAsTDQ`. Agent TD6. New file. Answers GL/main: the final header is `{h with ex := sr2lnkrtTuAsTDQEx ..}`.

`sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u : ℕ → ℕ` (`q : Sr2lnkrtTuAsTDQTIn`, `u : Sr2lnkrtTuAsTDQUIn`) = the natural value of header slot `35 + i`
= slot local `c + 55 + i` after the three blocks (phase 1 `QSlot`, tail `QTVal`, second block `QUVal`); `0` for the unused slots (those locals are never set; they start at `0`, `frame`).
Lemma **`sr2lnkrtTuAsTDQEx_cast`**: for `i` in the set slots, `(Ex i : ℤ)` is the slot value of the block that sets `i`; **`_zero`**: for the other `i`, `Ex i = 0`.
Bounds: **`sr2lnkrtTuAsTDQEx_le`**: `Ex i ≤ Zb` for all `i` from the word bounds on the scalars (hypotheses listed).
The call-argument locals of a stage are then `HvL {h with ex := Ex}` (words `3..34` from the layout/stage-A locals, words `35 + i` from `c + 55 + i`).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTDQEx (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (i : ℕ) : ℕ :=
  if i = 0 then N else if i = 1 then nE else if i = 2 then EDG else if i = 3 then CLS else if i = 4 then nI
  else if i = 13 then pO else if i = 29 then nP
  else if i = 5 then q.nGc else if i = 6 then q.Cr else if i = 7 then q.Cj else if i = 8 then q.OJ
  else if i = 9 then q.sbA else if i = 10 then q.JOF else if i = 11 then q.sigA else if i = 14 then q.TS
  else if i = 15 then q.numJ else if i = 16 then q.EI else if i = 17 then q.ED else if i = 18 then q.PH
  else if i = 19 then q.LO else if i = 20 then q.LV else if i = 21 then q.cZ
  else if i = 22 then q.numRJ + 1 else if i = 23 then q.lvN else if i = 24 then q.DD
  else if i = 25 then q.nIc else if i = 26 then q.VOF else if i = 27 then q.RCL else if i = 28 then q.phA
  else if i = 41 then q.EO else if i = 42 then q.numR + 1 else if i = 43 then q.psEIc
  else if i = 44 then q.cZ + 1 else if i = 45 then q.numRJ + 3 else if i = 46 then q.lvN
  else if i = 37 then q.lamB else if i = 47 then u.egA else if i = 48 then u.erA else if i = 49 then u.enA
  else if i = 50 then u.ecA else if i = 51 then u.srA else if i = 52 then u.rzA else if i = 53 then u.gsA
  else 0

/-- Phase 1 slots agree. -/
theorem sr2lnkrtTuAsTDQEx_cast1 (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (i : ℕ) (hi : i ∈ [0, 1, 2, 3, 4, 13, 29]) :
    ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) = sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sr2lnkrtTuAsTDQEx, sr2lnkrtTuAsTDQSlot]

/-- Tail slots agree (slot 25 `PSc = nI` uses `q.nI`). -/
theorem sr2lnkrtTuAsTDQEx_cast2 (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQTSlots) (h5 : i ≠ 5 ∨ True) :
    ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) = sr2lnkrtTuAsTDQTVal q i := by
  simp only [sr2lnkrtTuAsTDQTSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sr2lnkrtTuAsTDQEx, sr2lnkrtTuAsTDQTVal]

/-- Second-block slots agree. -/
theorem sr2lnkrtTuAsTDQEx_cast3 (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQUSlots) :
    ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) = sr2lnkrtTuAsTDQUVal u i := by
  simp only [sr2lnkrtTuAsTDQUSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sr2lnkrtTuAsTDQEx, sr2lnkrtTuAsTDQUVal]

/-- The never-set slots (`12` is set to `0` by phase 1; `30..36, 38..40, 54..63` are never set). -/
theorem sr2lnkrtTuAsTDQEx_zero (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (i : ℕ) (hi : i = 12 ∨ (30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i) :
    sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i = 0 := by
  simp only [sr2lnkrtTuAsTDQEx, if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 13 by omega), if_neg (show ¬ i = 29 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 8 by omega), if_neg (show ¬ i = 9 by omega), if_neg (show ¬ i = 10 by omega), if_neg (show ¬ i = 11 by omega), if_neg (show ¬ i = 14 by omega), if_neg (show ¬ i = 15 by omega), if_neg (show ¬ i = 16 by omega), if_neg (show ¬ i = 17 by omega), if_neg (show ¬ i = 18 by omega), if_neg (show ¬ i = 19 by omega), if_neg (show ¬ i = 20 by omega), if_neg (show ¬ i = 21 by omega), if_neg (show ¬ i = 22 by omega), if_neg (show ¬ i = 23 by omega), if_neg (show ¬ i = 24 by omega), if_neg (show ¬ i = 25 by omega), if_neg (show ¬ i = 26 by omega), if_neg (show ¬ i = 27 by omega), if_neg (show ¬ i = 28 by omega), if_neg (show ¬ i = 41 by omega), if_neg (show ¬ i = 42 by omega), if_neg (show ¬ i = 43 by omega), if_neg (show ¬ i = 44 by omega), if_neg (show ¬ i = 45 by omega), if_neg (show ¬ i = 46 by omega), if_neg (show ¬ i = 37 by omega), if_neg (show ¬ i = 47 by omega), if_neg (show ¬ i = 48 by omega), if_neg (show ¬ i = 49 by omega), if_neg (show ¬ i = 50 by omega), if_neg (show ¬ i = 51 by omega), if_neg (show ¬ i = 52 by omega), if_neg (show ¬ i = 53 by omega)]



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
# Nested kind RAM, wTups: the E records of one row item (`ModSr2LayNestedKindRamTuEm`)

Prefix `sr2lnkrtTuEm`.

An *item* is a live label of a child row: global row slot `s`, label `g`, instance row `v` and
read shift `sh < W`. Its E records are, for every read position `p ∈ [eOff v, eOff (v+1))`,
`[s, 0, 0, i·W + k, p, g, i, k]` with `i = eI p` and `k = (eD p + sh) mod W`.

**`sr2lnkrtTuEm_meets`**: `sr2lnkrtTuEmBody` (args `sr2lnkrtTuEmArgs REC lo hi EI ED sh g W s`)
writes the `hi − lo` records of positions `lo …` at `REC + 8c`. Time `sr2lnkrtTuEmT (hi − lo)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The E record of read `(i, d)` at position `p`. -/
def sr2lnkrtTuEmRec (W s g p i d sh : ℤ) : List ℤ :=
  [s, 0, 0, i * W + sr2lkrtNorm W (d + sh), p, g, i, sr2lkrtNorm W (d + sh)]

/-- Args `[REC, lo, hi, EI, ED, sh, g, W, s, 0, 0]`; locals `11` the position `p`, `12` the
label, `13` the key `k`, `15` the counter, `16` the class `i`, `17` the shifted key then
`i·W + k`, `18` the record address. -/
def sr2lnkrtTuEmBody : Stmt :=
  .set 12 (v 6) ;;
  Stmt.for 15 (v 2 -' v 1)
    (.set 11 (v 1 +' v 15) ;;
     .set 16 (M (v 3 +' v 11)) ;;
     .set 17 (M (v 4 +' v 11) +' v 5) ;;
     .ite (v 17 <' k 0) (.set 17 (v 17 +' v 7))
       (.ite (v 17 <' v 7) .skip (.set 17 (v 17 -' v 7))) ;;
     .set 13 (v 17) ;;
     .set 17 (v 16 *' v 7 +' v 13) ;;
     .set 18 (v 0 +' k 8 *' v 15) ;;
     .store (v 18 +' k 0) (v 8) ;; .store (v 18 +' k 1) (v 9) ;; .store (v 18 +' k 2) (v 10) ;;
     .store (v 18 +' k 3) (v 17) ;; .store (v 18 +' k 4) (v 11) ;;
     .store (v 18 +' k 5) (v 12) ;; .store (v 18 +' k 6) (v 16) ;;
     .store (v 18 +' k 7) (v 13)) ;;
  .set 0 (k 0)

/-- Time of `sr2lnkrtTuEmBody` for `n = hi − lo` records. -/
def sr2lnkrtTuEmT (n : ℕ) : ℕ := 140 * n + 40

/-- The arguments of `sr2lnkrtTuEmBody`. -/
def sr2lnkrtTuEmArgs (REC lo hi EI ED : ℕ) (sh g W s : ℤ) : List ℤ :=
  [(REC : ℤ), (lo : ℤ), (hi : ℤ), (EI : ℤ), (ED : ℤ), sh, g, W, s, 0, 0]

set_option maxHeartbeats 8000000 in
/-- **The E records of one item**: record `c < hi − lo` at `REC + 8c` is
`sr2lnkrtTuEmRec W s g (lo + c) (ei (lo + c)) (ed (lo + c)) sh`. -/
theorem sr2lnkrtTuEm_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lnkrtTuEmBody) {μ : ℕ → ℤ} {REC lo hi EI ED : ℕ}
    {W sh g s : ℤ} {ei ed : ℕ → ℤ}
    (hW : 0 < W) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlo : lo ≤ hi) (hEI : EI + hi ≤ REC) (hED : ED + hi ≤ REC)
    (hRs : REC + 8 * (hi - lo) ≤ lim.space)
    (hv : ∀ c < hi - lo, μ (EI + (lo + c)) = ei (lo + c) ∧ μ (ED + (lo + c)) = ed (lo + c) ∧
      0 ≤ ei (lo + c) ∧ 0 ≤ ed (lo + c) ∧ ed (lo + c) < W ∧ (ei (lo + c) + 1) * W ≤ lim.word)
    (hsh : 0 ≤ sh ∧ sh < W) (h2W : 2 * W ≤ lim.word) (hg : |g| ≤ lim.word) (hs : |s| ≤ lim.word) :
    Meets lim P p d (sr2lnkrtTuEmArgs REC lo hi EI ED sh g W s) μ
      (sr2lnkrtTuEmT (hi - lo)) fun r μ' => r = 0 ∧
        (∀ c < hi - lo, ∀ f < 8, μ' (REC + 8 * c + f) =
          (sr2lnkrtTuEmRec W s g ((lo + c : ℕ) : ℤ) (ei (lo + c)) (ed (lo + c)) sh).getD f 0) ∧
        (∀ x, x < REC ∨ REC + 8 * (hi - lo) ≤ x → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEmBody sr2lnkrtTuEmT
  set n := hi - lo with hn
  set A := sr2lnkrtTuEmArgs REC lo hi EI ED sh g W s ++ [0, g] with hA
  set R : ℕ → List ℤ := fun c =>
    sr2lnkrtTuEmRec W s g ((lo + c : ℕ) : ℤ) (ei (lo + c)) (ed (lo + c)) sh with hR
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hRECs : (REC : ℤ) + 8 * (n : ℤ) ≤ lim.space := by exact_mod_cast hRs
  have hhiR : (hi : ℤ) ≤ REC := by exact_mod_cast (show hi ≤ REC by omega)
  have hEIR : (EI : ℤ) + hi ≤ REC := by exact_mod_cast hEI
  have hEDR : (ED : ℤ) + hi ≤ REC := by exact_mod_cast hED
  have hnz : ((hi : ℤ) - (lo : ℤ)) = (n : ℤ) := by omega
  let I : ℕ → State → Prop := fun c σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 13, i ≠ 11 → loc i = A.getD i 0) ∧
    (∀ c' < c, ∀ f < 8, μc (REC + 8 * c' + f) = (R c').getD f 0) ∧
    (∀ x, x < REC ∨ REC + 8 * c ≤ x → μc x = μ x)
  have hF : ∀ i < 11, (frame (sr2lnkrtTuEmArgs REC lo hi EI ED sh g W s)) i = A.getD i 0 := by
    intro i hi
    simp only [frame, hA, sr2lnkrtTuEmArgs]
    interval_cases i <;> rfl
  refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
  swap
  · simp [Expr.Safe]
  have hdl : (v 6).val ⟨frame (sr2lnkrtTuEmArgs REC lo hi EI ED sh g W s), μ⟩ = g := by
    simp [Expr.val, frame, sr2lnkrtTuEmArgs]
  rw [hdl]
  refine Ends.next (130 * n + 20)
    (Ends.forVar I n (fun _ => 120) ?start ?round ?done ?bound
      (by omega) (by simp [Expr.cost, Finset.sum_const]; omega)) (by simp [Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi _ => ?_, fun c' hc' => absurd hc' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]
    by_cases h12 : i = 12
    · subst h12; simp [hA, sr2lnkrtTuEmArgs]
    · rw [if_neg h12]
      by_cases h11 : i = 11
      · subst h11; simp [frame, hA, sr2lnkrtTuEmArgs]
      · exact hF i (by omega)
  case bound =>
    rintro c σ hc - ⟨loc, μc, rfl, hl, -⟩
    have h1 := hl 1 (by norm_num) (by norm_num)
    have h2 := hl 2 (by norm_num) (by norm_num)
    simp only [hA, sr2lnkrtTuEmArgs] at h1 h2
    refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · simp [Expr.Safe, h1, h2, abs_le] <;> omega
    · simp [Expr.Safe, h1, h2, abs_le] <;> omega
    · simp [Expr.val, Op.eval, h1, h2] <;> omega
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hrec, hfr⟩
    refine Ends.setLast ⟨rfl, hrec, hfr⟩ (by simp [Expr.Safe]; omega) (by simp [Expr.cost]; omega)
  case round =>
    rintro c σ hc hc15 ⟨loc, μc, rfl, hl, hrec, hfr⟩
    replace hc15 : loc 15 = c := hc15
    obtain ⟨hei, hed, hei0, hed0, hedW, heiw⟩ := hv c (by omega)
    have g' : ∀ i, i < 13 → i ≠ 11 → loc i = A.getD i 0 := hl
    have l0 := g' 0 (by norm_num) (by norm_num); have l1 := g' 1 (by norm_num) (by norm_num); have l3 := g' 3 (by norm_num) (by norm_num)
    have l4 := g' 4 (by norm_num) (by norm_num); have l5 := g' 5 (by norm_num) (by norm_num)
    have l7 := g' 7 (by norm_num) (by norm_num); have l8 := g' 8 (by norm_num) (by norm_num); have l9 := g' 9 (by norm_num) (by norm_num)
    have l10 := g' 10 (by norm_num) (by norm_num); have l12 := g' 12 (by norm_num) (by norm_num)
    simp only [hA, sr2lnkrtTuEmArgs, List.getD_eq_getElem?_getD, List.getElem?_append_left,
      List.length_cons, List.length_nil] at l0 l1 l3 l4 l5 l7 l8 l9 l10 l12
    simp at l0 l1 l3 l4 l5 l7 l8 l9 l10 l12
    have hc' : (c : ℤ) < n := by exact_mod_cast hc
    have aI : μc (EI + (lo + c)) = ei (lo + c) := by rw [hfr _ (Or.inl (by omega))]; exact hei
    have aD : μc (ED + (lo + c)) = ed (lo + c) := by rw [hfr _ (Or.inl (by omega))]; exact hed
    have hiw : ei (lo + c) * W + W ≤ lim.word := by nlinarith
    have hiw' : ei (lo + c) * W ≤ lim.word := by nlinarith
    have hp0 : 0 ≤ ei (lo + c) * W := mul_nonneg hei0 hW.le
    -- p := lo + c
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, l1, hc15, abs_le]; omega
    have e11 : (v 1 +' v 15).val ⟨loc, μc⟩ = ((lo + c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, l1, hc15]
    rw [e11]
    -- i := EI[p]
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l3, Limits.Addr, abs_le]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    have e16 : (M (v 3 +' v 11)).val ⟨Function.update loc 11 ((lo + c : ℕ) : ℤ), μc⟩ =
        ei (lo + c) := by
      simp only [Expr.val, Op.eval, Function.update_apply, l3, if_true,
        show (3 : ℕ) ≠ 11 by norm_num, if_false]
      rw [show ((EI : ℤ) + ((lo + c : ℕ) : ℤ)).toNat = EI + (lo + c) by omega, aI]
    rw [e16]
    -- x := ED[p] + sh
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l4, l5, Limits.Addr, abs_le]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩
      · rw [show ((ED : ℤ) + ((lo : ℤ) + (c : ℤ))).toNat = ED + (lo + c) by omega, aD]; omega
      · rw [show ((ED : ℤ) + ((lo : ℤ) + (c : ℤ))).toNat = ED + (lo + c) by omega, aD]; omega
    have e17 : (M (v 4 +' v 11) +' v 5).val ⟨Function.update (Function.update loc 11
        ((lo + c : ℕ) : ℤ)) 16 (ei (lo + c)), μc⟩ = ed (lo + c) + sh := by
      simp only [Expr.val, Op.eval, Function.update_apply, l4, l5, if_true,
        show (4 : ℕ) ≠ 11 by norm_num, show (4 : ℕ) ≠ 16 by norm_num,
        show (5 : ℕ) ≠ 11 by norm_num, show (5 : ℕ) ≠ 16 by norm_num,
        show (11 : ℕ) ≠ 16 by norm_num, if_false]
      rw [show ((ED : ℤ) + ((lo + c : ℕ) : ℤ)).toNat = ED + (lo + c) by omega, aD]
    rw [e17]
    refine Ends.pieceThen (sr2lkrt_norm_ends (W := W) (x := ed (lo + c) + sh)
      (by simp [Function.update_apply, l7]) (by simp) hW (by omega) (by omega) h2W)
      (fun σ' hσ' => ?_) (by simp [Expr.cost])
    subst hσ'
    set kc := sr2lkrtNorm W (ed (lo + c) + sh) with hkc
    have hkr := sr2lkrt_norm_range (W := W) (x := ed (lo + c) + sh) (by omega) (by omega) hW
    -- k := x
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe]
    have e13 : (v 17).val ⟨Function.update (Function.update (Function.update (Function.update
        loc 11 ((lo + c : ℕ) : ℤ)) 16 (ei (lo + c))) 17 (ed (lo + c) + sh)) 17 kc, μc⟩ = kc := by
      simp [Expr.val]
    rw [e13]
    -- kk := i·W + k
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · have a1 : |ei (lo + c)| = ei (lo + c) := abs_of_nonneg hei0
      have a2 : |W| = W := abs_of_pos hW
      simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l7, abs_le, a1, a2]
      repeat' refine And.intro ?_ ?_
      all_goals first | trivial | nlinarith
    have e17' : (v 16 *' v 7 +' v 13).val ⟨Function.update (Function.update (Function.update
        (Function.update (Function.update loc 11 ((lo + c : ℕ) : ℤ)) 16 (ei (lo + c))) 17
        (ed (lo + c) + sh)) 17 kc) 13 kc, μc⟩ = ei (lo + c) * W + kc := by
      simp [Expr.val, Op.eval, Function.update_apply, l7]
    rw [e17']
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l0, hc15, abs_le]
      omega
    have e18 : (v 0 +' k 8 *' v 15).val ⟨Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update loc 11 ((lo + c : ℕ) : ℤ)) 16
        (ei (lo + c))) 17 (ed (lo + c) + sh)) 17 kc) 13 kc) 17 (ei (lo + c) * W + kc), μc⟩ =
        ((REC + 8 * c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, Function.update_apply, l0, hc15]
    rw [e18]
    refine (sr2lkrt_store8_ends (B := REC + 8 * c) (by simp) (by omega) hsw ?_).mono
      (by simp [Expr.cost]) fun σ' hσ' => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [Function.update_apply, l8, l9, l10, l12]
      simp [abs_le] at *
      repeat' refine And.intro ?_ ?_
      all_goals first | trivial | omega | nlinarith
    subst hσ'
    refine ⟨by simp [hc15], _, _, rfl, fun i hi hi11 => ?_, fun c' hc' f hf => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact hl i hi hi11
    · simp only [sr2lkrtUpd, List.length_cons, List.length_nil]
      by_cases hcc : c' = c
      · subst hcc
        rw [if_pos (by omega)]
        rw [show REC + 8 * c' + f - (REC + 8 * c') = f by omega]
        interval_cases f <;> simp [Function.update_apply, l8, l9, l10, l12, hR,
          sr2lnkrtTuEmRec, hkc]
      · rw [if_neg (by omega)]
        exact hrec c' (by omega) f hf
    · simp only [sr2lkrtUpd, List.length_cons, List.length_nil]
      rw [if_neg (by omega)]
      exact hfr x (by omega)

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
# Nested kind RAM, wTups: the E records of all row items (`ModSr2LayNestedKindRamTuEs`)

Prefix `sr2lnkrtTuEs`.

`sr2lnkrtTuEsBody iEm` (args `[nU, ITM, EOX, EI, ED, W, REC]`): for every item `u < nU` (4 words
`[s, g, vx, sh]` at `ITM + 4u`), the read range is `[lo, hi) = [EOX[vx], EOX[vx + 1])`, and
`sr2lnkrtTuEmBody` (procedure `iEm`) writes its records at `REC + 8·(S u + c)`, `S u` the
records of the items before `u` (`sr2lkrtS`). Returns `S nU` (**`sr2lnkrtTuEs_meets`**).

Use `EOX[x + 1] = eOff x`, `EOX[0] = 0`, and `vx = v + 1` for a live label, `vx = 0` for a dead
one (an empty range).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[nU, ITM, EOX, EI, ED, W, REC]`; locals `7 u, 8 cnt, 9 base, 10 vx, 11 lo, 12 hi,
13` (ignored). -/
def sr2lnkrtTuEsBody (iEm : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 7 (v 0)
    (.set 9 (v 1 +' k 4 *' v 7) ;;
     .set 10 (M (v 9 +' k 2)) ;;
     .set 11 (M (v 2 +' v 10)) ;;
     .set 12 (M (v 2 +' v 10 +' k 1)) ;;
     .call iEm [v 6 +' k 8 *' v 8, v 11, v 12, v 3, v 4, M (v 9 +' k 3), M (v 9 +' k 1), v 5,
       M (v 9), k 0, k 0] 13 ;;
     .set 8 (v 8 +' v 12 -' v 11)) ;;
  .set 0 (v 8)

/-- Time of `sr2lnkrtTuEsBody`. -/
def sr2lnkrtTuEsT (nU tot : ℕ) : ℕ := 450 * nU + 140 * tot + 20

/-- The record `c` of item `u`. -/
def sr2lnkrtTuEsRec (it : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (ei ed : ℕ → ℤ) (W : ℤ) (u c : ℕ) : List ℤ :=
  sr2lnkrtTuEmRec W (it u 0) (it u 1) ((lo u + c : ℕ) : ℤ) (ei (lo u + c)) (ed (lo u + c))
    (it u 3)

set_option maxHeartbeats 16000000 in
/-- **The E records of all items.** -/
theorem sr2lnkrtTuEs_meets {lim : Limits} {P : Program} {p iEm d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuEsBody iEm)) (hE : P[iEm]? = some sr2lnkrtTuEmBody)
    (hd : d + 1 < lim.depth) {μ : ℕ → ℤ} {nU ITM EOX EI ED REC : ℕ} {W : ℤ}
    (it : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (ei ed : ℕ → ℤ)
    (hW : 0 < W) (h2W : 2 * W ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hITM : ITM + 4 * nU ≤ REC)
    (hit : ∀ u < nU, ∀ f < 4, μ (ITM + 4 * u + f) = (it u f : ℤ) ∧ (it u f : ℤ) ≤ lim.word)
    (hsh : ∀ u < nU, (it u 3 : ℤ) < W)
    (hL : ∀ u < nU, μ (EOX + it u 2) = (lo u : ℤ) ∧ μ (EOX + it u 2 + 1) = (hi u : ℤ) ∧
      lo u ≤ hi u ∧ EOX + it u 2 + 1 < REC ∧ EI + hi u ≤ REC ∧ ED + hi u ≤ REC)
    (hv : ∀ u < nU, ∀ c < hi u - lo u,
      μ (EI + (lo u + c)) = ei (lo u + c) ∧ μ (ED + (lo u + c)) = ed (lo u + c) ∧
      0 ≤ ei (lo u + c) ∧ 0 ≤ ed (lo u + c) ∧ ed (lo u + c) < W ∧
      (ei (lo u + c) + 1) * W ≤ lim.word)
    (hRs : REC + 8 * sr2lkrtS (fun u => hi u - lo u) nU ≤ lim.space) :
    Meets lim P p d [(nU : ℤ), (ITM : ℤ), (EOX : ℤ), (EI : ℤ), (ED : ℤ), W, (REC : ℤ)] μ
      (sr2lnkrtTuEsT nU (sr2lkrtS (fun u => hi u - lo u) nU)) fun r μ' =>
      r = (sr2lkrtS (fun u => hi u - lo u) nU : ℤ) ∧
      (∀ u < nU, ∀ c < hi u - lo u, ∀ f < 8,
        μ' (REC + 8 * (sr2lkrtS (fun u => hi u - lo u) u + c) + f) =
          (sr2lnkrtTuEsRec it lo ei ed W u c).getD f 0) ∧
      (∀ x, x < REC ∨ REC + 8 * sr2lkrtS (fun u => hi u - lo u) nU ≤ x → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEsBody sr2lnkrtTuEsT
  set n : ℕ → ℕ := fun u => hi u - lo u with hn
  set A : List ℤ := [(nU : ℤ), (ITM : ℤ), (EOX : ℤ), (EI : ℤ), (ED : ℤ), W, (REC : ℤ)] with hA
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hRECs : (REC : ℤ) ≤ lim.space := by
    have : REC ≤ lim.space := by omega
    exact_mod_cast this
  have hSle : ∀ u ≤ nU, sr2lkrtS n u ≤ sr2lkrtS n nU := fun u hu => sr2lkrtS_mono n hu
  let I : ℕ → State → Prop := fun u σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 7, loc i = A.getD i 0) ∧ loc 8 = (sr2lkrtS n u : ℤ) ∧
    (∀ u' < u, ∀ c < n u', ∀ f < 8, μc (REC + 8 * (sr2lkrtS n u' + c) + f) =
      (sr2lnkrtTuEsRec it lo ei ed W u' c).getD f 0) ∧
    (∀ x, x < REC ∨ REC + 8 * sr2lkrtS n u ≤ x → μc x = μ x)
  refine Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost] <;> omega)
  refine Ends.next (430 * nU + 140 * sr2lkrtS n nU + 14)
    (Ends.forVar I nU (fun u => 400 + 140 * n u) ?start ?round ?done ?bound
      (by omega) (by simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, sr2lkrtS, ← Finset.mul_sum]; omega))
    (by simp [Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, by simp [sr2lkrtS], fun u' hu' => absurd hu' (by omega),
      fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [frame, hA]
  case bound =>
    rintro u σ hu - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num)
    simp only [hA] at h0
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, h0, abs_le] <;> omega
    · simp [Expr.val, h0]
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, h8, hrec, hfr⟩
    refine Ends.setLast ⟨by simp [Expr.val, h8], hrec, hfr⟩ (by
      simp [Expr.Safe, h8, abs_le] <;> omega) (by simp [Expr.cost] <;> omega)
  case round =>
    rintro u σ hu hu7 ⟨loc, μc, rfl, hl, h8, hrec, hfr⟩
    replace hu7 : loc 7 = u := hu7
    have hnu : n u = hi u - lo u := rfl
    have l1 := hl 1 (by norm_num); have l2 := hl 2 (by norm_num); have l3 := hl 3 (by norm_num)
    have l4 := hl 4 (by norm_num); have l5 := hl 5 (by norm_num); have l6 := hl 6 (by norm_num)
    simp only [hA, List.getD_eq_getElem?_getD] at l1 l2 l3 l4 l5 l6
    simp at l1 l2 l3 l4 l5 l6
    have hSq := hSle (u + 1) (by omega)
    rw [sr2lkrtS_succ] at hSq
    obtain ⟨hlo, hhi, hlh, hLa, hEIr, hEDr⟩ := hL u hu
    have ge : ∀ f < 4, μc (ITM + 4 * u + f) = (it u f : ℤ) ∧ (it u f : ℤ) ≤ lim.word := by
      intro f hf
      rw [hfr _ (Or.inl (by omega))]
      exact hit u hu f hf
    have hu' : (u : ℤ) < nU := by exact_mod_cast hu
    -- base := ITM + 4u
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost] <;> omega)
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, l1, hu7, abs_le]; omega
    have eb : (v 1 +' k 4 *' v 7).val ⟨loc, μc⟩ = ((ITM + 4 * u : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, l1, hu7]
    rw [eb]
    set lc1 := Function.update loc 9 ((ITM + 4 * u : ℕ) : ℤ) with hlc1
    have m9 : lc1 9 = ((ITM + 4 * u : ℕ) : ℤ) := by simp [hlc1]
    have rd : ∀ f < 4, ∀ lc : ℕ → ℤ, lc 9 = ((ITM + 4 * u : ℕ) : ℤ) →
        (M (v 9 +' k f)).val ⟨lc, μc⟩ = (it u f : ℤ) ∧ (M (v 9 +' k f)).Safe lim ⟨lc, μc⟩ := by
      intro f hf lc h9
      have hfz : (f : ℤ) < 4 := by exact_mod_cast hf
      have hv' : (v 9 +' k f).val ⟨lc, μc⟩ = ((ITM + 4 * u + f : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, h9]
      refine ⟨?_, ?_⟩
      · simp only [Expr.val, Op.eval, h9]
        rw [show (((ITM + 4 * u : ℕ) : ℤ) + (f : ℤ)).toNat = ITM + 4 * u + f by omega]
        exact (ge f hf).1
      refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
      · simp [Expr.Safe, abs_le]; omega
      · simp [Expr.Safe, Expr.val, h9, abs_le]; push_cast; omega
      · rw [hv']; simp only [Limits.Addr]; push_cast; constructor <;> omega
    have rd0 : (M (v 9)).val ⟨lc1, μc⟩ = (it u 0 : ℤ) ∧ (M (v 9)).Safe lim ⟨lc1, μc⟩ := by
      have hv' : (v 9).val ⟨lc1, μc⟩ = ((ITM + 4 * u + 0 : ℕ) : ℤ) := by simp [Expr.val, m9]
      refine ⟨?_, trivial, ?_⟩
      · simp only [Expr.val, m9]
        rw [show (((ITM + 4 * u : ℕ) : ℤ)).toNat = ITM + 4 * u + 0 by omega]
        exact (ge 0 (by omega)).1
      rw [hv']; simp only [Limits.Addr]; push_cast; constructor <;> omega
    have r2 := rd 2 (by norm_num) lc1 m9
    refine Ends.setThen ?_ r2.2 (by simp [Expr.cost] <;> omega)
    rw [r2.1]
    set lc2 := Function.update lc1 10 (it u 2 : ℤ) with hlc2
    have g2 : ∀ i, i < 7 → lc2 i = loc i := by
      intro i hi; simp only [hlc2, hlc1, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    have e10 : lc2 10 = (it u 2 : ℤ) := by simp [hlc2]
    have hLz : ((EOX + it u 2 : ℕ) : ℤ) + 1 < lim.space := by
      have : EOX + it u 2 + 1 < lim.space := by omega
      exact_mod_cast this
    have hLm : μc (EOX + it u 2) = lo u := by
      rw [hfr _ (Or.inl (by omega))]; exact hlo
    have hLm1 : μc (EOX + it u 2 + 1) = hi u := by
      rw [hfr _ (Or.inl (by omega))]; exact hhi
    have hEOXw : (EOX : ℤ) + (it u 2 : ℤ) + 1 < lim.space := by push_cast at hLz; omega
    -- lo := EOX[vx]
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost] <;> omega)
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, g2 2 (by norm_num), l2, e10, Limits.Addr, abs_le]
      repeat' refine And.intro ?_ ?_
      all_goals omega
    have v11 : (M (v 2 +' v 10)).val ⟨lc2, μc⟩ = lo u := by
      simp only [Expr.val, Op.eval, g2 2 (by norm_num), l2, e10]
      rw [show ((EOX : ℤ) + (it u 2 : ℤ)).toNat = EOX + it u 2 by omega, hLm]
    rw [v11]
    set lc3 := Function.update lc2 11 (lo u : ℤ) with hlc3
    have g3 : ∀ i, i < 7 → lc3 i = loc i := fun i hi => by
      simp only [hlc3, Function.update_apply]; rw [if_neg (by omega)]; exact g2 i hi
    have e10' : lc3 10 = (it u 2 : ℤ) := by simp [hlc3, e10]
    -- hi := EOX[vx + 1]
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost] <;> omega)
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, g3 2 (by norm_num), l2, e10', Limits.Addr, abs_le]
      repeat' refine And.intro ?_ ?_
      all_goals omega
    have v12 : (M (v 2 +' v 10 +' k 1)).val ⟨lc3, μc⟩ = hi u := by
      simp only [Expr.val, Op.eval, g3 2 (by norm_num), l2, e10', Nat.cast_one]
      rw [show ((EOX : ℤ) + (it u 2 : ℤ) + 1).toNat = EOX + it u 2 + 1 by omega, hLm1]
    rw [v12]
    set lc4 := Function.update lc3 12 (hi u : ℤ) with hlc4
    have g4 : ∀ i, i < 7 → lc4 i = loc i := fun i hi => by
      simp only [hlc4, Function.update_apply]; rw [if_neg (by omega)]; exact g3 i hi
    have f8 : lc4 8 = (sr2lkrtS n u : ℤ) := by simp [hlc4, hlc3, hlc2, hlc1, h8]
    have f9 : lc4 9 = ((ITM + 4 * u : ℕ) : ℤ) := by simp [hlc4, hlc3, hlc2, hlc1]
    have f11 : lc4 11 = (lo u : ℤ) := by simp [hlc4, hlc3]
    have f12 : lc4 12 = (hi u : ℤ) := by simp [hlc4]
    have r1 := rd 1 (by norm_num) lc4 f9
    have r3 := rd 3 (by norm_num) lc4 f9
    have r0 : (M (v 9)).val ⟨lc4, μc⟩ = (it u 0 : ℤ) ∧ (M (v 9)).Safe lim ⟨lc4, μc⟩ := by
      have hv' : (v 9).val ⟨lc4, μc⟩ = ((ITM + 4 * u + 0 : ℕ) : ℤ) := by simp [Expr.val, f9]
      refine ⟨?_, trivial, ?_⟩
      · simp only [Expr.val, f9]
        rw [show (((ITM + 4 * u : ℕ) : ℤ)).toNat = ITM + 4 * u + 0 by omega]
        exact (ge 0 (by omega)).1
      rw [hv']; simp only [Limits.Addr]; push_cast; constructor <;> omega
    have hSz : ((REC + 8 * sr2lkrtS n u : ℕ) : ℤ) ≤ lim.space := by
      have : REC + 8 * sr2lkrtS n u ≤ lim.space := by omega
      exact_mod_cast this
    have hcall := sr2lnkrtTuEm_meets (lim := lim) (P := P) (p := iEm) (d := d + 1) hE (μ := μc)
      (REC := REC + 8 * sr2lkrtS n u) (lo := lo u) (hi := hi u) (EI := EI) (ED := ED)
      (W := W) (sh := it u 3) (g := it u 1) (s := it u 0) (ei := ei) (ed := ed)
      hW hsw hlh (by omega) (by omega) (by omega)
      (fun c hc => by
        obtain ⟨a1, a2, a3⟩ := hv u hu c hc
        refine ⟨?_, ?_, a3⟩
        · rw [hfr _ (Or.inl (by omega))]; exact a1
        · rw [hfr _ (Or.inl (by omega))]; exact a2)
      ⟨Nat.cast_nonneg _, hsh u hu⟩ h2W
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (ge 1 (by omega)).2)
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (ge 0 (by omega)).2)
    refine Ends.callThen hcall (fun r μ' hR => ?_) ⟨?_, ?_⟩ (by omega) ?_
    rotate_left
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hS8 : (8 : ℤ) * (sr2lkrtS n u : ℤ) ≤ lim.space := by push_cast at hSz; omega
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · push_cast at hSz
        simp [Expr.Safe, Expr.val, Op.eval, f8, g4 6 (by norm_num), l6, abs_le]
        repeat' refine And.intro ?_ ?_
        all_goals omega
      all_goals first
        | trivial
        | exact r3.2 | exact r1.2 | exact r0.2
        | (simp [Expr.Safe]; omega)
    · simp only [List.map_cons, List.map_nil]
      rw [r3.1, r1.1, r0.1]
      simp only [sr2lnkrtTuEmArgs, Expr.val, Op.eval, g4 3 (by norm_num), g4 4 (by norm_num),
        g4 5 (by norm_num), g4 6 (by norm_num), l3, l4, l5, l6, f8, f11, f12]
      push_cast; ring_nf
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
        sr2lnkrtTuEmT]
      omega
    obtain ⟨-, hrec', hfr'⟩ := hR
    refine Ends.setLast ?_ ?_ (by simp [Expr.cost, sr2lnkrtTuEmT]; omega)
    · refine ⟨by simp [hlc4, hlc3, hlc2, hlc1, hu7], _, _, rfl, fun i hi => ?_, ?_,
        fun u' hu' c hc f hf => ?_, fun x hx => ?_⟩
      · simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
        rw [g4 i hi]; exact hl i hi
      · simp [Function.update_apply, Expr.val, Op.eval, f8, f11, f12, sr2lkrtS_succ, hn]
        push_cast [hlh]; ring
      · by_cases huu : u' = u
        · subst huu
          dsimp only
          have := hrec' c hc f hf
          rw [show REC + 8 * (sr2lkrtS n u' + c) + f = REC + 8 * sr2lkrtS n u' + 8 * c + f by
            ring]
          exact this
        · have hu'' : u' < u := by omega
          have hSq' : sr2lkrtS n u' + c + 1 ≤ sr2lkrtS n u := by
            have := sr2lkrtS_mono n (show u' + 1 ≤ u by omega)
            rw [sr2lkrtS_succ] at this; omega
          dsimp only
          rw [hfr' _ (Or.inl (by omega))]
          exact hrec u' hu'' c hc f hf
      · rw [sr2lkrtS_succ] at hx
        dsimp only
        rw [hfr' _ (by omega)]
        exact hfr x (by omega)
    · simp [Expr.Safe, Function.update_apply, f8, f11, f12, abs_le]
      constructor <;> push_cast <;> omega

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
# Nested kind RAM, wTups: the item pass output as a record segment (`ModSr2LayNestedKindRamTuEr`)

Prefix `sr2lnkrtTuEr`.

* `sr2lnkrtTuEr_seg` (generic): rows `R u c` of width 8 written at `REC + 8 (S u + c)` form the
  segment `((range nU).flatMap fun u => (range (n u)).map (R u)).flatten`.
* `sr2lnkrtTuErRow e = [s, 0, 0, i·W + k, p, g, i, k]`, the row of an E record `(s, i, k, p, g)`.
* **`sr2lnkrtTuEr_es_seg`**: after `sr2lnkrtTuEs_meets` on the instance arrays
  (`ei p = eI p`, `ed p = eD p`, `W = 2^w`, `lo/hi = sr2lnkrtTuElLo/Hi`), memory holds
  `Seg μ REC ((sr2lnkrtTuElList rd it nU).map sr2lnkrtTuErRow).flatten`, ready for the sort.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Rows written item by item form one segment.** -/
theorem sr2lnkrtTuEr_seg {μ : ℕ → ℤ} {REC : ℕ} (R : ℕ → ℕ → List ℤ) (hR : ∀ u c, (R u c).length = 8)
    (n : ℕ → ℕ) : ∀ nU : ℕ, (∀ u < nU, ∀ c < n u, ∀ f < 8,
      μ (REC + 8 * (sr2lkrtS n u + c) + f) = (R u c).getD f 0) →
    Seg μ REC ((List.range nU).flatMap fun u => (List.range (n u)).map (R u)).flatten
  | 0, _ => by intro i hi; simp at hi
  | nU + 1, h => by
    have e : ((List.range (nU + 1)).flatMap fun u => (List.range (n u)).map (R u)) =
        ((List.range nU).flatMap fun u => (List.range (n u)).map (R u)) ++
          (List.range (n nU)).map (R nU) := by
      simp [List.range_succ, List.flatMap_append]
    rw [e, List.flatten_append]
    refine sr2lkrt_seg_append (sr2lnkrtTuEr_seg R hR n nU fun u hu c hc f hf =>
      h u (by omega) c hc f hf) ?_
    have hlen : (((List.range nU).flatMap fun u => (List.range (n u)).map (R u)).flatten).length =
        8 * sr2lkrtS n nU := by
      clear e h
      induction nU with
      | zero => simp [sr2lkrtS]
      | succ m ih =>
        simp only [List.range_succ, List.flatMap_append, List.flatten_append, List.length_append,
          ih, sr2lkrtS_succ]
        simp [List.length_flatten]
        rw [show (List.length ∘ R m) = fun _ => 8 from funext fun c => hR m c]
        simp
        ring
    rw [hlen]
    refine sr2lkrt_seg_rows _ (fun c => hR nU c) _ fun c hc f hf => ?_
    rw [show REC + 8 * sr2lkrtS n nU + 8 * c + f = REC + 8 * (sr2lkrtS n nU + c) + f by ring]
    exact h nU (by omega) c hc f hf

variable {numI w : ℕ}

/-- The row of an E record `(s, i, k, p, g)`. -/
def sr2lnkrtTuErRow (w : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  [(e.1 : ℤ), 0, 0, ((e.2.1 * 2 ^ w + e.2.2.1 : ℕ) : ℤ)] ++
    [(e.2.2.2.1 : ℤ), (e.2.2.2.2 : ℤ), (e.2.1 : ℤ), (e.2.2.1 : ℤ)]

/-- The item pass's record is the row of the list record. -/
theorem sr2lnkrtTuEr_rec_eq (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (u c : ℕ)
    (hsh : it u 3 < 2 ^ w) :
    sr2lnkrtTuEsRec it (sr2lnkrtTuElLo rd it) (fun p => ((rd.eI p).val : ℤ))
        (fun p => ((rd.eD p).val : ℤ)) ((2 ^ w : ℕ) : ℤ) u c =
      sr2lnkrtTuErRow w (sr2lnkrtTuElRec rd it u c) := by
  have hk : sr2lkrtNorm ((2 ^ w : ℕ) : ℤ)
      (((rd.eD (sr2lnkrtTuElLo rd it u + c)).val : ℤ) + ((it u 3 : ℕ) : ℤ)) =
      (((rd.eD (sr2lnkrtTuElLo rd it u + c) + ((it u 3 : ℕ) : ZMod (2 ^ w))).val : ℕ) : ℤ) := by
    have := sr2lkrt_key_val (rd.eD (sr2lnkrtTuElLo rd it u + c)) 0 ((it u 3 : ℕ) : ZMod (2 ^ w))
    rw [sub_zero] at this
    rw [this, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hsh]
    simp
  simp only [sr2lnkrtTuEsRec, sr2lnkrtTuEmRec, sr2lnkrtTuErRow, sr2lnkrtTuElRec, hk]
  push_cast
  rfl

/-- **The item pass output is the record segment.** -/
theorem sr2lnkrtTuEr_es_seg {μ : ℕ → ℤ} {REC nU : ℕ} {rd : Sr2lcRd numI w} {it : ℕ → ℕ → ℕ}
    (hsh : ∀ u < nU, it u 3 < 2 ^ w)
    (h : ∀ u < nU, ∀ c < sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u, ∀ f < 8,
      μ (REC + 8 * (sr2lkrtS (fun u => sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u) u + c) +
          f) =
        (sr2lnkrtTuEsRec it (sr2lnkrtTuElLo rd it) (fun p => ((rd.eI p).val : ℤ))
          (fun p => ((rd.eD p).val : ℤ)) ((2 ^ w : ℕ) : ℤ) u c).getD f 0) :
    Seg μ REC ((sr2lnkrtTuElList rd it nU).map (sr2lnkrtTuErRow w)).flatten := by
  have e : (sr2lnkrtTuElList rd it nU).map (sr2lnkrtTuErRow w) =
      (List.range nU).flatMap fun u =>
        (List.range (sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u)).map
          (fun c => sr2lnkrtTuErRow w (sr2lnkrtTuElRec rd it u c)) := by
    simp only [sr2lnkrtTuElList, List.map_flatMap, List.map_map]
    rfl
  rw [e]
  refine sr2lnkrtTuEr_seg (fun u c => sr2lnkrtTuErRow w (sr2lnkrtTuElRec rd it u c))
    (fun u c => by simp [sr2lnkrtTuErRow]) _ nU ?_
  intro u hu c hc f hf
  rw [← sr2lnkrtTuEr_rec_eq rd it u c (hsh u hu)]
  exact h u hu c hc f hf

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
# Nested kind RAM, wTups chain A: a generic chain of table stages (`ModSr2LayNestedKindRamTuChAChain`)

Prefix `sr2lnkrtTuChAC`. Generic. A **stage** `Sr2lnkrtTuChAStg` = (procedure `p`, table `A`, length `n`, header `H`, header words `hv`,
table value `val`, time `T`); its call has the constant arguments `sr2lake3sStArgs A n H PB hv`. A **list of stages** is the `Stmt`
`sr2lnkrtTuChACStmt PB L` (the calls in order, then `set 0 0`).
**`Sr2lnkrtTuChAC_ok L done`** (recursive): each stage meets `Meets .. (KPost ..)` from every memory that agrees with the start memory outside
the layout (`Sr2lnkrtTuExt`) and holds the tables of `done`; it lies inside the layout and is disjoint from the tables of `done`
(from the header, from each other and from the expression block). **`sr2lnkrtTuChAC_tail`**: then the `Stmt` ends (`Sr2lnkrtTuChATail`)
with `Ext` and all tables of `done ++ L` in memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A stage of the chain. -/
structure Sr2lnkrtTuChAStg where
  p : ℕ
  A : ℕ
  n : ℕ
  H : ℕ
  hv : List ℕ
  val : ℕ → ℕ
  T : ℕ

/-- A table `(A, n, val)`. -/
abbrev Sr2lnkrtTuChATab := ℕ × ℕ × (ℕ → ℕ)

def sr2lnkrtTuChACTab (s : Sr2lnkrtTuChAStg) : Sr2lnkrtTuChATab := (s.A, s.n, s.val)

/-- The tables of `done` hold in `μ`. -/
def Sr2lnkrtTuChACHolds (μ : ℕ → ℤ) (done : List Sr2lnkrtTuChATab) : Prop :=
  ∀ t ∈ done, ∀ i < t.2.1, μ (t.1 + i) = (t.2.2 i : ℤ)

/-- The stage's calls then `set 0 0`. -/
def sr2lnkrtTuChACStmt (PB : ℕ) : List Sr2lnkrtTuChAStg → Stmt
  | [] => .set 0 (k 0)
  | s :: L => sr2lnkrtTuChASeqCall s.p (sr2lake3sStArgs s.A s.n s.H PB s.hv) ;; sr2lnkrtTuChACStmt PB L

/-- Total time. -/
def sr2lnkrtTuChACT (PB : ℕ) : List Sr2lnkrtTuChAStg → ℕ
  | [] => 2
  | s :: L => (sr2lake3sStArgs s.A s.n s.H PB s.hv).length + 2 + s.T + sr2lnkrtTuChACT PB L

/-- The stage `s` is disjoint from table `t` (header, own table, expression block). -/
def Sr2lnkrtTuChACDisj (PB D : ℕ) (s : Sr2lnkrtTuChAStg) (t : Sr2lnkrtTuChATab) : Prop :=
  (t.1 + t.2.1 ≤ s.H ∨ s.H + s.hv.length ≤ t.1) ∧ (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1) ∧
    (t.1 + t.2.1 ≤ PB ∨ PB + D ≤ t.1)

/-- **The hypotheses of a chain.** -/
def Sr2lnkrtTuChAC_ok (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (μ0 : ℕ → ℤ) :
    List Sr2lnkrtTuChAStg → List Sr2lnkrtTuChATab → Prop
  | [], _ => True
  | s :: L, done =>
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Meets lim P s.p (d + 1) (sr2lake3sStArgs s.A s.n s.H PB s.hv) μ s.T
        (sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ)) ∧
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs s.A s.n s.H PB s.hv) ∧
    (B0 ≤ s.A ∧ s.A + s.n ≤ E) ∧ (B0 ≤ s.H ∧ s.H + s.hv.length ≤ E) ∧
    (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D s t) ∧
    Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 L (sr2lnkrtTuChACTab s :: done)

theorem sr2lnkrtTuChAC_holds_step {PB D : ℕ} {s : Sr2lnkrtTuChAStg} {done : List Sr2lnkrtTuChATab}
    {μ μ' : ℕ → ℤ} {r : ℤ} (hd : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D s t)
    (hh : Sr2lnkrtTuChACHolds μ done) (hP : sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ') :
    Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuChACTab s :: done) := by
  intro t ht i hi
  rcases List.mem_cons.1 ht with rfl | ht
  · exact hP.2.1 i hi
  · obtain ⟨d1, d2, d3⟩ := hd t ht
    rw [hP.2.2.2 (t.1 + i) (by rcases d3 with h | h <;> [left; right] <;> omega)
      (by rcases d1 with h | h <;> [left; right] <;> omega)
      (by rcases d2 with h | h <;> [left; right] <;> omega)]
    exact hh t ht i hi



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
# Nested kind RAM, wTups chain A: the tables of the front chain and the post (`ModSr2LayNestedKindRamTuChAFin`)

Prefix `sr2lnkrtTuChAFin`. **`sr2lnkrtTuChAFinTabs`** = the tables the chain writes (in run order: REP, ID, ONES, the six columns, CR,
CN, CJ, OW, ON, OJ, DWE, WB, NB, MKX, MKT), each with its value function. **`sr2lnkrtTuChAFin_post`**: from `Sr2lnkrtTuChACHolds μ tabs`
and `Sr2lnkrtTuExt` the post `Sr2lnkrtTuChAPost` (`off = XpV cr ones` etc., `wd τ ρ β k = wV τ ρ (3β+k)`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The tables (a `Set` of `(A, n, val)`), as a list in run order. -/
def sr2lnkrtTuChAFinTabs (B0 : ℕ) (z : Sr2lnkrtTuSz) (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ)
    (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ) :
    List Sr2lnkrtTuChATab :=
  [(sr2lnkrtTuLayREP B0 z, z.nT, qf), (sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i),
   (sr2lnkrtTuChAONES B0 z, z.nT + 1, fun _ => 1),
   (sr2lnkrtTuLayCx B0 z, z.nT, xv), (sr2lnkrtTuLayCk B0 z, z.nT, κv), (sr2lnkrtTuLayCb B0 z, z.nT, bv),
   (sr2lnkrtTuLayCl B0 z, z.nT, lv), (sr2lnkrtTuLayCd B0 z, z.nT, dw), (sr2lnkrtTuLayCk1 B0 z, z.nT, k1),
   (sr2lnkrtTuChACR B0 z, z.nT, cr), (sr2lnkrtTuChACN B0 z, z.nT, cn), (sr2lnkrtTuChACJ B0 z, z.nT, cj),
   (sr2lnkrtTuLayOW B0, z.nT + 1, sr2lnkrtTuXpV cr fun _ => 1),
   (sr2lnkrtTuLayON B0 z, z.nT + 1, sr2lnkrtTuXpV cn fun _ => 1),
   (sr2lnkrtTuLayOJ B0 z, z.nT + 1, sr2lnkrtTuXpV cj fun _ => 1),
   (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV),
   (sr2lnkrtTuLayWB B0 z, z.nW * z.totW,
     sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cr fun _ => 1) z.nT z.nW wV),
   (sr2lnkrtTuLayNB B0 z, z.nW * z.totN,
     sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cn fun _ => 1) z.nT z.nW nV),
   (sr2lnkrtTuLayMKX B0 z, z.nMK, fun i => mkX (i / z.nI) (i % z.nI)),
   (sr2lnkrtTuLayMKT B0 z, z.nMK, fun i => mkT (i / z.nI) (i % z.nI))]

theorem sr2lnkrtTuChAFin_xp_step (x : ℕ → ℕ) (τ : ℕ) :
    sr2lnkrtTuXpV x (fun _ => 1) (τ + 1) = sr2lnkrtTuXpV x (fun _ => 1) τ + x τ := by
  simp [sr2lnkrtTuXpV, Finset.sum_range_succ]

theorem sr2lnkrtTuChAFin_cell {nI : ℕ} (f : ℕ → ℕ → ℕ) {κ g : ℕ} (hg : g < nI) :
    (fun i => f (i / nI) (i % nI)) (κ * nI + g) = f κ g := by
  have h0 : 0 < nI := by omega
  simp only
  rw [show κ * nI + g = g + nI * κ by ring, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt hg,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]; simp

theorem sr2lnkrtTuChAFin_idx {off : ℕ → ℕ} (hmono : Monotone off) {m dv τ ρ f : ℕ} (hτ : τ < m)
    (hρ : ρ < off (τ + 1) - off τ) (hf : f < dv) (_ : True) :
    (off τ + ρ) * dv + f < dv * off m := by
  have h1 : off (τ + 1) ≤ off m := hmono (by omega)
  have h2 : off τ + ρ + 1 ≤ off m := by omega
  calc (off τ + ρ) * dv + f < (off τ + ρ) * dv + dv := by omega
    _ = (off τ + ρ + 1) * dv := by ring
    _ ≤ off m * dv := Nat.mul_le_mul_right _ h2
    _ = dv * off m := by ring

/-- **The post of the front chain from the tables.** -/
theorem sr2lnkrtTuChAFin_post {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) (hE : E = sr2lnkrtTuChAE B0 z)
    (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ) (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (hH : Sr2lnkrtTuChACHolds μ (sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX))
    (hW : sr2lnkrtTuXpV cr (fun _ => 1) z.nT = z.totW) (hN : sr2lnkrtTuXpV cn (fun _ => 1) z.nT = z.totN)
    (hJ : sr2lnkrtTuXpV cj (fun _ => 1) z.nT = z.totJ) (hnW : z.nW = 3 * nB) (hMK : z.nMK = nF * z.nI) :
    Sr2lnkrtTuChAPost PB D B0 E μ0 μ (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      (sr2lnkrtTuXpV cr fun _ => 1) (sr2lnkrtTuXpV cn fun _ => 1) (sr2lnkrtTuXpV cj fun _ => 1)
      qf xv κv bv lv dw k1 mkT mkX (fun τ ρ β k => wV τ ρ (3 * β + k)) (fun τ ρ β k => nV τ ρ (3 * β + k))
      cr cn cj := by
  have hm : ∀ (A n : ℕ) (v : ℕ → ℕ), (A, n, v) ∈ sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX →
      ∀ i < n, μ (A + i) = (v i : ℤ) := fun A n v hmem i hi => hH _ hmem i hi
  have mm : ∀ (A n : ℕ) (v : ℕ → ℕ), (A, n, v) ∈ sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX →
      ∀ i < n, μ (A + i) = (v i : ℤ) := hm
  have c1 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuChACR B0 z) z.nT cr (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have c2 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuChACN B0 z) z.nT cn (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have c3 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuChACJ B0 z) z.nT cj (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have o1 := fun τ (hτ : τ ≤ z.nT) => mm (sr2lnkrtTuLayOW B0) (z.nT + 1) (sr2lnkrtTuXpV cr fun _ => 1)
    (by simp [sr2lnkrtTuChAFinTabs]) τ (by omega)
  have o2 := fun τ (hτ : τ ≤ z.nT) => mm (sr2lnkrtTuLayON B0 z) (z.nT + 1) (sr2lnkrtTuXpV cn fun _ => 1)
    (by simp [sr2lnkrtTuChAFinTabs]) τ (by omega)
  have o3 := fun τ (hτ : τ ≤ z.nT) => mm (sr2lnkrtTuLayOJ B0 z) (z.nT + 1) (sr2lnkrtTuXpV cj fun _ => 1)
    (by simp [sr2lnkrtTuChAFinTabs]) τ (by omega)
  have r0 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayREP B0 z) z.nT qf (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x1 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCx B0 z) z.nT xv (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x2 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCk B0 z) z.nT κv (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x3 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCb B0 z) z.nT bv (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x4 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCl B0 z) z.nT lv (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x5 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCd B0 z) z.nT dw (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  have x6 := fun τ (hτ : τ < z.nT) => mm (sr2lnkrtTuLayCk1 B0 z) z.nT k1 (by simp [sr2lnkrtTuChAFinTabs]) τ hτ
  refine
    { ext := hx, lay := ⟨hE, rfl, rfl⟩
      offMono := fun a b hab => sr2lnkrtTuXp_mono _ _ hab
      off0 := by simp [sr2lnkrtTuXpV]
      offEnd := hW
      noffMono := fun a b hab => sr2lnkrtTuXp_mono _ _ hab
      noff0 := by simp [sr2lnkrtTuXpV]
      noffEnd := hN
      pjMono := fun a b hab => sr2lnkrtTuXp_mono _ _ hab
      pj0 := by simp [sr2lnkrtTuXpV]
      pjEnd := hJ
      hCR := c1, hCN := c2, hCJ := c3
      offStep := fun τ _ => sr2lnkrtTuChAFin_xp_step cr τ
      noffStep := fun τ _ => sr2lnkrtTuChAFin_xp_step cn τ
      pjStep := fun τ _ => sr2lnkrtTuChAFin_xp_step cj τ
      hOW := o1, hON := o2, hOJ := o3, hREP := r0
      hCx := x1, hCk := x2, hCb := x3, hCl := x4, hCd := x5, hCk1 := x6
      hMKT := fun κ hκ g hg => ?_
      hMKX := fun κ hκ g hg => ?_
      hWB := fun τ hτ ρ hρ β hβ k hk => ?_
      hNB := fun τ hτ ρ hρ β hβ k hk => ?_ }
  · have hg' : g < z.nI := hg
    have hκ' : κ < nF := hκ
    have := mm (sr2lnkrtTuLayMKT B0 z) z.nMK (fun i => mkT (i / z.nI) (i % z.nI))
      (by simp [sr2lnkrtTuChAFinTabs]) (κ * z.nI + g)
      (by rw [hMK]; calc κ * z.nI + g < κ * z.nI + z.nI := by omega
            _ = (κ + 1) * z.nI := by ring
            _ ≤ nF * z.nI := Nat.mul_le_mul_right _ hκ')
    have e := sr2lnkrtTuChAFin_cell (nI := z.nI) mkT (κ := κ) hg'
    simp only at e
    rw [e] at this
    exact this
  · have hg' : g < z.nI := hg
    have hκ' : κ < nF := hκ
    have := mm (sr2lnkrtTuLayMKX B0 z) z.nMK (fun i => mkX (i / z.nI) (i % z.nI))
      (by simp [sr2lnkrtTuChAFinTabs]) (κ * z.nI + g)
      (by rw [hMK]; calc κ * z.nI + g < κ * z.nI + z.nI := by omega
            _ = (κ + 1) * z.nI := by ring
            _ ≤ nF * z.nI := Nat.mul_le_mul_right _ hκ')
    have e := sr2lnkrtTuChAFin_cell (nI := z.nI) mkX (κ := κ) hg'
    simp only at e
    rw [e] at this
    exact this
  · have hf : 3 * β + k < z.nW := by have : β < nB := hβ; rw [hnW]; omega
    have hτ' : τ < z.nT := hτ
    have hmono : Monotone (sr2lnkrtTuXpV cr fun _ => 1) := fun a b hab => sr2lnkrtTuXp_mono _ _ hab
    have hρ' : ρ < sr2lnkrtTuXpV cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cr (fun _ => 1) τ := hρ
    have hi := sr2lnkrtTuChAFin_idx hmono (m := z.nT) (dv := z.nW) hτ' hρ' hf trivial
    have := mm (sr2lnkrtTuLayWB B0 z) (z.nW * z.totW)
      (sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cr fun _ => 1) z.nT z.nW wV)
      (by simp [sr2lnkrtTuChAFinTabs]) _ (by simpa [hW] using hi)
    rw [sr2lnkrtTuBqS_val hmono hτ' hρ' hf] at this
    have e : (3 * nB) = z.nW := hnW.symm
    convert this using 2
    simp only [sr2lnkrtTuLayHv]
    rw [hnW]; ring
  · have hf : 3 * β + k < z.nW := by have : β < nB := hβ; rw [hnW]; omega
    have hτ' : τ < z.nT := hτ
    have hmono : Monotone (sr2lnkrtTuXpV cn fun _ => 1) := fun a b hab => sr2lnkrtTuXp_mono _ _ hab
    have hρ' : ρ < sr2lnkrtTuXpV cn (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cn (fun _ => 1) τ := hρ
    have hi := sr2lnkrtTuChAFin_idx hmono (m := z.nT) (dv := z.nW) hτ' hρ' hf trivial
    have := mm (sr2lnkrtTuLayNB B0 z) (z.nW * z.totN)
      (sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cn fun _ => 1) z.nT z.nW nV)
      (by simp [sr2lnkrtTuChAFinTabs]) _ (by simpa [hN] using hi)
    rw [sr2lnkrtTuBqS_val hmono hτ' hρ' hf] at this
    have e : (3 * nB) = z.nW := hnW.symm
    convert this using 2
    simp only [sr2lnkrtTuLayHv]
    rw [hnW]; ring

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
# Nested kind RAM, wTups chain A: the DWE fill (`ModSr2LayNestedKindRamTuChADw`)

Prefix `sr2lnkrtTuChADw`. Generic. Cell `i` of `DWE` (`i < nE * nW`): `q = i / nW`, `r = i % nW`, `v' = EDGE[5q+1]`,
`j = EDGE[5q+2]`, `a₁ = POOL[j]`, value `sr2lnkrtTuNxDwV … v' a₁ r`. The Ed donor-word expression pushes its own radix
layout (`Λ.lt = ℓ`, `Λ.lK = ℓ+1`, `ℓ` its environment length), so the stage uses the relabelled
`sr2lnkrtTuChADwΛ Λ ℓ` (same `G`, `kOff`, `lP`); every field of `Sr2lnkrtTuNxDwH` that is about `Λ`'s widths is unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexE

/-- The relabelled layout (`lt`, `lK` at the DWE expression's own pushed levels). -/
def sr2lnkrtTuChADwΛ (Λ : Sr2lnkrexrL) (ℓ : ℕ) : Sr2lnkrexrL := ⟨Λ.G, Λ.kOff, Λ.lP, ℓ, ℓ + 1⟩


/-- The donor-word time (`TW`, `TTx`, `TFx` as in `sr2lnkrtTuNx_dw`). -/
def sr2lnkrtTuChADwTD (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (Tab Meta WF WO HY : List ℕ)
    (t Kc : ℕ) (ks : ℕ → ℕ) (X wm Dm Rm nB : ℕ) : ℕ :=
  sr2lnkrtTuNxDwT
    (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
      WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
    (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
      (FA.bs Λ t Kc ks).prod)
    (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
      (FA.bs Λ t Kc ks).prod HY.length) nB

/-- Transfer of the `DwH` facts to another round memory. -/
theorem Sr2lnkrtTuNxDwH.xfer {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {Tab Meta WF WO HY : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ}
    {X wm M Dm Wm Rm : ℕ}
    (H : Sr2lnkrtTuNxDwH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo P t Kc FR nT nF nB ks dg X wm M Dm Wm Rm)
    {ν' : ℕ → ℤ}
    (e1 : ν' (P + (mo + 2)) = ν (P + (mo + 2))) (e2 : ν' (P + (mo + 3)) = ν (P + (mo + 3)))
    (e3 : ν' (P + (mo + 9)) = ν (P + (mo + 9))) (e4 : ν' (P + (mo + 11)) = ν (P + (mo + 11)))
    (e5 : ν' (P + (mo + 14)) = ν (P + (mo + 14)))
    (ek : ∀ g < Λ.G, ν' (P + (Λ.kOff + g)) = ν (P + (Λ.kOff + g)))
    (ef : ∀ i < nB * (nT + nF), ν' (FR + i) = ν (FR + i)) :
    Sr2lnkrtTuNxDwH W S PB D ν' Tab Meta WF WO HY FV FA FT FF Λ mo P t Kc FR nT nF nB ks dg X wm M Dm Wm Rm :=
  { H with
    Pt := by rw [e1]; exact H.Pt
    PK := by rw [e2]; exact H.PK
    PT := by rw [e3]; exact H.PT
    PF := by rw [e4]; exact H.PF
    PN := by rw [e5]; exact H.PN
    hks := fun g hg => by rw [ek g hg]; exact H.hks g hg
    hdg := fun i hi => by rw [ef i hi]; exact H.hdg i hi }

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


end Sr2lnkrexG

/-- The cells of the parameter copy and frame that the donor-word expression reads. -/
def Sr2lnkrtTuChADwCells (P mo kOff G FR N x : ℕ) : Prop :=
  x = P + (mo + 2) ∨ x = P + (mo + 3) ∨ x = P + (mo + 9) ∨ x = P + (mo + 11) ∨ x = P + (mo + 14) ∨
    (∃ g < G, x = P + (kOff + g)) ∨ ∃ i < N, x = FR + i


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
# Nested kind RAM, wTups: the data of the column stages (`ModSr2LayNestedKindRamTuChCol`)

Prefix `sr2lnkrtTuChCol`. Generic. The five column stages (`Cx Ck Cb Cl Ck1`) read, per tuple `i`, the representative
edge `qf i = μ (REP + i)` (written by the REP stage), then `jf = EDGE[5 qf + 2]`, `af = EDGE[5 qf + 4]`, `a1f = POOL[jf]`.
`Sr2lnkrtTuColSrc` = the start-memory facts about the edge table and the pool (cells outside the layout, below `PB`);
**`sr2lnkrtTuChCol_data`** turns them, the REP cells at the stage memory, and `Sr2lnkrtTuExt` into the eight
hypotheses `hμq hμj hμa hμ1 oq oj oa o1` of `sr2lnkrtTuInC_meets` for any stage `(A, H)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The start-memory facts about the edge table and the pool at the representative edges. -/
structure Sr2lnkrtTuColSrc (PB B0 E : ℕ) (μ0 : ℕ → ℤ) (h : Sr2lnkrtTuHv) (qf jf af a1f : ℕ → ℕ) : Prop where
  ej : ∀ i < h.nT, μ0 (h.EDGE + (qf i * 5 + 2)) = jf i
  ea : ∀ i < h.nT, μ0 (h.EDGE + (qf i * 5 + 4)) = af i
  e1 : ∀ i < h.nT, μ0 (h.POOL + jf i) = a1f i
  xj : ∀ i < h.nT, (h.EDGE + (qf i * 5 + 2) < B0 ∨ E ≤ h.EDGE + (qf i * 5 + 2)) ∧ h.EDGE + (qf i * 5 + 2) < PB
  xa : ∀ i < h.nT, (h.EDGE + (qf i * 5 + 4) < B0 ∨ E ≤ h.EDGE + (qf i * 5 + 4)) ∧ h.EDGE + (qf i * 5 + 4) < PB
  x1 : ∀ i < h.nT, (h.POOL + jf i < B0 ∨ E ≤ h.POOL + jf i) ∧ h.POOL + jf i < PB

theorem sr2lnkrtTuChCol_data {PB D B0 E H A : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {qf jf af a1f : ℕ → ℕ}
    (S : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E) (hAr : B0 ≤ A ∧ A + h.nT ≤ E)
    (hRP : h.REP + h.nT ≤ PB) (hRH : h.REP + h.nT ≤ H ∨ H + sr2lnkrtTuLayK ≤ h.REP)
    (hRA : h.REP + h.nT ≤ A ∨ A + h.nT ≤ h.REP)
    (hREP : ∀ i < h.nT, μ (h.REP + i) = qf i) :
    (∀ i < h.nT, μ (h.REP + i) = qf i) ∧ (∀ i < h.nT, μ (h.EDGE + (qf i * 5 + 2)) = jf i) ∧
    (∀ i < h.nT, μ (h.EDGE + (qf i * 5 + 4)) = af i) ∧ (∀ i < h.nT, μ (h.POOL + jf i) = a1f i) ∧
    (∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.REP + i)) ∧
    (∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.EDGE + (qf i * 5 + 2))) ∧
    (∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.EDGE + (qf i * 5 + 4))) ∧
    (∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.POOL + jf i)) := by
  have ext : ∀ x, (x < B0 ∨ E ≤ x) → x < PB → μ x = μ0 x := fun x h1 h2 => hx x (Or.inl h2) h1
  have ok : ∀ x, (x < B0 ∨ E ≤ x) → x < PB → Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT x := by
    intro x h1 h2
    refine ⟨h2, ?_, ?_⟩ <;> omega
  refine ⟨hREP, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [ext _ (S.xj i hi).1 (S.xj i hi).2]; exact S.ej i hi
  · rw [ext _ (S.xa i hi).1 (S.xa i hi).2]; exact S.ea i hi
  · rw [ext _ (S.x1 i hi).1 (S.x1 i hi).2]; exact S.e1 i hi
  · refine ⟨by omega, ?_, ?_⟩
    · rcases hRH with h1 | h1 <;> [left; right] <;> omega
    · rcases hRA with h1 | h1 <;> [left; right] <;> omega
  · exact ok _ (S.xj i hi).1 (S.xj i hi).2
  · exact ok _ (S.xa i hi).1 (S.xa i hi).2
  · exact ok _ (S.x1 i hi).1 (S.x1 i hi).2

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
# Nested kind RAM, wTups chain A: a prefix-sum stage at the layout (`ModSr2LayNestedKindRamTuChAPre`)

Prefix `sr2lnkrtTuChAPre`. **`sr2lnkrtTuChAPre_meets`**: the stage `sr2lake3sStBody fp 3` (header `[A, X, Y]` at `H`) around the
prefix-sum fill `sr2lnkrtTuXz_xp`: `A[i] = Σ_{j<i} x j * y j` for `i < n` (`n = nT + 1` for `OW`, `ON`, `OJ`; `X`, `Y` are
the column arrays of length `n - 1`, `Y` = ones for plain sums). The memory keeps `Sr2lnkrtTuExt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuChAPre_meets {lim : Limits} {P : Program} {p fp d q iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) (hEPB : E ≤ PB)
    {A n H X Y : ℕ} {xs ys : ℕ → ℕ}
    (hH : B0 ≤ H ∧ H + 3 ≤ E) (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + 2 < A ∨ A + n ≤ H)
    (hXr : X + n ≤ E ∧ (X + n ≤ A ∨ A + n ≤ X)) (hYr : Y + n ≤ E ∧ (Y + n ≤ A ∨ A + n ≤ Y))
    (hXH : X + n ≤ H ∨ H + 3 ≤ X) (hYH : Y + n ≤ H ∨ H + 3 ≤ Y)
    (hp : P[p]? = some (sr2lake3sStBody fp 3))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hμx : ∀ j, j + 1 < n → μ (X + j) = xs j ∧ (xs j : ℤ) ≤ lim.word)
    (hμy : ∀ j, j + 1 < n → μ (Y + j) = ys j ∧ (ys j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV xs ys n : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB [A, X, Y]) μ (sr2lnkrtTuXfT n 500 + 10 * 3 + 20)
      fun r μ' => r = 0 ∧ Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧
        (∀ i < n, μ' (A + i) = sr2lnkrtTuXpV xs ys i) ∧
        (∀ s < 3, μ' (H + s) = (([A, X, Y] : List ℕ).getD s 0 : ℤ)) ∧
        ∀ x', sr2lnkrtTuXzO PB D x' → (x' < H ∨ H + 3 ≤ x') → (x' < A ∨ A + n ≤ x') →
          μ' x' = μ x' := by
  have hPW : (PB : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show PB ≤ lim.space by omega)) hsw
  refine sr2lake3s_st_meets (hv := [A, X, Y]) hp (fun μ1 h1 h1o => ?_) (by simp; omega) hsw
    (by omega)
  have hhd : μ1 H = A ∧ μ1 (H + 1) = X ∧ μ1 (H + 2) = Y := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1 0 (by simp)
    · simpa using h1 1 (by simp)
    · simpa using h1 2 (by simp)
  have hk : ∀ y, (y < H ∨ H + 3 ≤ y) → μ1 y = μ y := fun y hy => h1o y (by simpa using hy)
  have hXP : X + n ≤ PB := by omega
  have hYP : Y + n ≤ PB := by omega
  have hX' : ∀ j, j + 1 < n → μ1 (X + j) = xs j ∧ (xs j : ℤ) ≤ lim.word := fun j hj => by
    rw [hk _ (by rcases hXH with h | h <;> [left; right] <;> omega)]; exact hμx j hj
  have hY' : ∀ j, j + 1 < n → μ1 (Y + j) = ys j ∧ (ys j : ℤ) ≤ lim.word := fun j hj => by
    rw [hk _ (by rcases hYH with h | h <;> [left; right] <;> omega)]; exact hμy j hj
  refine (sr2lnkrtTuXz_xp (D := D) hfp hq hdiv hpow hlog (by omega) hD hsp hsw (by omega)
    (by omega) hHA hhd hXr.2 hYr.2 hXP hYP hX' hY' hb).mono le_rfl ?_
  rintro r μ' ⟨hr, hA, hfr⟩
  refine ⟨hr, fun y hyO hye => ?_, hA, fun s hs => ?_, fun y hy h1' h2' => ?_⟩
  · rw [hfr y hyO (by omega), hk y (by omega)]; exact hx y hyO hye
  · rw [hfr (H + s) (Or.inl (by omega)) (by omega)]
    have := h1 s (by simpa using hs)
    simpa using this
  · rw [hfr y hy h2', hk y h1']

end APSPResearch.Modular.SharedRows
end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: the prefix-sum stage in `KPost` form (`ModSr2LayNestedKindRamTuChAPk`)

Prefix `sr2lnkrtTuChAPk`. **`sr2lnkrtTuChAPk_meets`**: `sr2lnkrtTuChAPre_meets` with the post `sr2lnkrtTuKPost`
(table `A`, `n` cells, value `sr2lnkrtTuXpV xs ys`, header `[A, X, Y]`), so it is a stage of the chain `ChAChain`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuChAPk_meets {lim : Limits} {P : Program} {p fp d q iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) (hEPB : E ≤ PB)
    {A n H X Y : ℕ} {xs ys : ℕ → ℕ}
    (hH : B0 ≤ H ∧ H + 3 ≤ E) (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + 2 < A ∨ A + n ≤ H)
    (hXr : X + n ≤ E ∧ (X + n ≤ A ∨ A + n ≤ X)) (hYr : Y + n ≤ E ∧ (Y + n ≤ A ∨ A + n ≤ Y))
    (hXH : X + n ≤ H ∨ H + 3 ≤ X) (hYH : Y + n ≤ H ∨ H + 3 ≤ Y)
    (hp : P[p]? = some (sr2lake3sStBody fp 3))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hμx : ∀ j, j + 1 < n → μ (X + j) = xs j ∧ (xs j : ℤ) ≤ lim.word)
    (hμy : ∀ j, j + 1 < n → μ (Y + j) = ys j ∧ (ys j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV xs ys n : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB [A, X, Y]) μ (sr2lnkrtTuXfT n 500 + 10 * 3 + 20)
      (sr2lnkrtTuKPost PB D A n H [A, X, Y] (sr2lnkrtTuXpV xs ys) μ) := by
  refine (sr2lnkrtTuChAPre_meets hx hEPB hH hAr hHA hXr hYr hXH hYH hp hfp hq hdiv hpow hlog hD hsp hsw
    hd hμx hμy hb).mono le_rfl ?_
  rintro r μ' ⟨hr, -, hc, hh, hf⟩
  refine ⟨hr, hc, fun s hs => ?_, fun x h1 h2 h3 => hf x h1 h2 h3⟩
  simpa using hh s (by simpa using hs)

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
# Nested kind RAM, wTups chain A: the concrete stage list, first stages (`ModSr2LayNestedKindRamTuChAS1`)

Prefix `sr2lnkrtTuChAS`. **`Sr2lnkrtTuChAStuff`** = the first five conjuncts of `Sr2lnkrtTuChAC_ok` for the stage `s`
(call meets, constant arguments, ranges, disjointness from `done`); **`sr2lnkrtTuChAS_ok_cons`** composes it with the rest.
**`Sr2lnkrtTuChAPr`** = the program record of a header-reading `KPm` stage (procedure `p` and its helpers).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The first five conjuncts of `Sr2lnkrtTuChAC_ok` for the stage `s`. -/
def Sr2lnkrtTuChAStuff (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (μ0 : ℕ → ℤ)
    (s : Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab) : Prop :=
  (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Meets lim P s.p (d + 1) (sr2lake3sStArgs s.A s.n s.H PB s.hv) μ s.T
        (sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ)) ∧
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs s.A s.n s.H PB s.hv) ∧
    (B0 ≤ s.A ∧ s.A + s.n ≤ E) ∧ (B0 ≤ s.H ∧ s.H + s.hv.length ≤ E) ∧
    (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D s t)

theorem sr2lnkrtTuChAS_ok_cons {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {s : Sr2lnkrtTuChAStg} {done : List Sr2lnkrtTuChATab} {L : List Sr2lnkrtTuChAStg}
    (h1 : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done)
    (h2 : Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 L (sr2lnkrtTuChACTab s :: done)) :
    Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (s :: L) done :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩

/-- The constant arguments are in range when the numbers are `≤ lim.space ≤ lim.word`. -/
theorem sr2lnkrtTuChAS_seqOk {W : ℤ} {A n H PB : ℕ} {hv : List ℕ} {M : ℕ} (hM : (M : ℤ) ≤ W)
    (h1 : A ≤ M) (h2 : n ≤ M) (h3 : H ≤ M) (h4 : PB ≤ M) (h5 : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuChASeqOk W (sr2lake3sStArgs A n H PB hv) := by
  intro z hz
  simp only [sr2lake3sStArgs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩
  · exact ⟨by positivity, le_trans (by exact_mod_cast h1) hM⟩
  · exact ⟨by positivity, le_trans (by exact_mod_cast h2) hM⟩
  · exact ⟨by positivity, le_trans (by exact_mod_cast h3) hM⟩
  · exact ⟨by positivity, le_trans (by exact_mod_cast h4) hM⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨by positivity, ?_⟩
    have := h5 i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this

/-- **The program record of a header-reading stage.** -/
def Sr2lnkrtTuChAPr (P : Program) (D hl p : ℕ) (body : Sr2lnkrexE) : Prop :=
  ∃ fp q iDiv iPow iLog, P[p]? = some (sr2lake3sStBody fp hl) ∧ P[fp]? = some (sr2lake3FillBody q) ∧
    P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hl body)) ∧
    P[iDiv]? = some srDivNatBody ∧ P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧
    3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hl body) ≤ D


/-- The column links of the layout (each column is `nT` cells). -/
theorem sr2lnkrtTuChAS_cols (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayCx B0 z + z.nT = sr2lnkrtTuLayCk B0 z ∧ sr2lnkrtTuLayCk B0 z + z.nT = sr2lnkrtTuLayCb B0 z ∧
    sr2lnkrtTuLayCb B0 z + z.nT = sr2lnkrtTuLayCl B0 z ∧ sr2lnkrtTuLayCl B0 z + z.nT = sr2lnkrtTuLayCd B0 z ∧
    sr2lnkrtTuLayCd B0 z + z.nT = sr2lnkrtTuLayCk1 B0 z := ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The ID stage** of the list. -/
theorem sr2lnkrtTuChAS_id {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {h : Sr2lnkrtTuHv} {p : ℕ} (hE : E = sr2lnkrtTuChAE B0 z) (hEPB : E ≤ PB) (hnT : h.nT = z.nT)
    (Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.v 2))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word) {qf : ℕ → ℕ}
    (hREP : sr2lnkrtTuLayREP B0 z + z.nT ≤ sr2lnkrtTuLayCx B0 z) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, sr2lnkrtTuChAID B0 z, z.nT + 1, B0, sr2lnkrtTuHvL h 0 0 0, fun i => i,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (z.nT + 1) (15 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩
      [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hID : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuChAID B0 z + (5 * z.nT + 2) := rfl
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length, (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ _ _ => ?_, ?_, ?_, ?_, ?_⟩
  · have := sr2lnkrtTuChAId_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (hv := sr2lnkrtTuHvL h 0 0 0)
      (μ := μ) (A := sr2lnkrtTuChAID B0 z) (n := z.nT + 1) (H := B0) (PB := PB)
      (by rw [hlen]; exact hp) hfp (by rw [hlen]; exact hq) hdiv hpow hlog
      (Or.inl (by omega)) (by omega) (by rw [hlen]; exact hD) hsp hsw (by omega) (by rw [hlen]; omega)
      (by rw [hlen]; left; omega) hvW'
    exact this
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · refine ⟨by omega, by omega⟩
  · refine ⟨le_rfl, by rw [hlen]; omega⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    refine ⟨Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- **The ONES stage** of the list. -/
theorem sr2lnkrtTuChAS_ones {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {h : Sr2lnkrtTuHv} {p : ℕ} (hE : E = sr2lnkrtTuChAE B0 z) (hEPB : E ≤ PB) (hnT : h.nT = z.nT)
    (Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.c 1))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word) {qf : ℕ → ℕ}
    (hREP : sr2lnkrtTuLayREP B0 z + z.nT ≤ sr2lnkrtTuLayCx B0 z) (h1 : (1 : ℤ) ≤ lim.word) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, sr2lnkrtTuChAONES B0 z, z.nT + 1, B0, sr2lnkrtTuHvL h 0 0 0, fun _ => 1,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (z.nT + 1) (10 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩
      [(sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i), (sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hID : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuChAID B0 z + (5 * z.nT + 2) := rfl
  have hON : sr2lnkrtTuChAONES B0 z = sr2lnkrtTuChAID B0 z + (z.nT + 1) + 3 * z.nT := by
    simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR]; ring
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length, (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ _ _ => ?_, ?_, ?_, ?_, ?_⟩
  · have := sr2lnkrtTuChAOnes_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (hv := sr2lnkrtTuHvL h 0 0 0)
      (μ := μ) (A := sr2lnkrtTuChAONES B0 z) (n := z.nT + 1) (H := B0) (PB := PB)
      (by rw [hlen]; exact hp) hfp (by rw [hlen]; exact hq) hdiv hpow hlog
      (Or.inl (by omega)) (by omega) (by rw [hlen]; exact hD) hsp hsw (by omega) (by rw [hlen]; omega)
      (by rw [hlen]; left; omega) hvW' h1
    exact this
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · refine ⟨by omega, by omega⟩
  · refine ⟨le_rfl, by rw [hlen]; omega⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [Sr2lnkrtTuChACDisj] <;> rw [hlen] <;>
      refine ⟨Or.inr (by omega), ?_, Or.inl (by omega)⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)




set_option maxHeartbeats 4000000 in
/-- **A prefix-sum stage** (OW, ON, OJ): `A[i] = Σ_{j<i} xs j * ys j` for `i ≤ nT`; the inputs `X` (`nX ≥ nT` cells) and `Y` are tables of `done`. -/
theorem sr2lnkrtTuChAS_pk {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {p fp q iDiv iPow iLog A X Y nX nY : ℕ} {xs ys : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hEPB : E ≤ PB) (hBE : B0 + 3 ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp 3)) (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hAr : B0 ≤ A ∧ A + (z.nT + 1) ≤ E) (hHA : B0 + 2 < A)
    (hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X))
    (hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y))
    (hXH : B0 + 3 ≤ X) (hYH : B0 + 3 ≤ Y)
    (hmx : (X, nX, xs) ∈ done) (hmy : (Y, nY, ys) ∈ done) (hnX : z.nT ≤ nX) (hnY : z.nT ≤ nY)
    (hxW : ∀ j, (xs j : ℤ) ≤ lim.word) (hyW : ∀ j, (ys j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV xs ys (z.nT + 1) : ℤ) ≤ lim.word)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ t) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ done := by
  have hv3 : ∀ s < ([A, X, Y] : List ℕ).length, ((([A, X, Y] : List ℕ).getD s 0 : ℕ) : ℤ) ≤ lim.word := by
    intro s hs
    have h1 : ((A : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : A ≤ lim.space)) hsw
    have h2 : ((X : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : X ≤ lim.space)) hsw
    have h3 : ((Y : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Y ≤ lim.space)) hsw
    simp only [List.length_cons, List.length_nil] at hs
    interval_cases s <;> simpa
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, hAr, ?_, hdis⟩
  · have hX : ∀ j, j + 1 < z.nT + 1 → μ (X + j) = xs j ∧ (xs j : ℤ) ≤ lim.word := fun j hj =>
      ⟨hh _ hmx j (by show j < nX; omega), hxW j⟩
    have hY : ∀ j, j + 1 < z.nT + 1 → μ (Y + j) = ys j ∧ (ys j : ℤ) ≤ lim.word := fun j hj =>
      ⟨hh _ hmy j (by show j < nY; omega), hyW j⟩
    have := sr2lnkrtTuChAPk_meets (lim := lim) (P := P) (p := p) (fp := fp) (d := d + 1) (q := q) (D := D)
      hx hEPB (A := A) (n := z.nT + 1) (H := B0) (X := X) (Y := Y) (xs := xs) (ys := ys) ⟨le_rfl, hBE⟩ hAr
      (Or.inl hHA) hXr hYr (Or.inr hXH) (Or.inr hYH) hp hfp hq hdiv hpow hlog hD hsp hsw (by omega) hX hY hb
    exact this
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hv3
  · refine ⟨le_rfl, by simp; omega⟩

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
# Nested kind RAM, wTups tail: the prefix store `PS` (`ModSr2LayNestedKindRamTuTlPs`)

Prefix `sr2lnkrtTuTlPs`. `PS[i] = i * c` for `i < n` (`n = 2`, `c = numI`: the one-block off table `[0, numI]`).
KPm stage, same shape as `sr2lnkrtTuChAId_meets`.
**Runtime constants (GA):** the multiplier `c` is read from the stage header `hv` (here the full header copy, `hv = HvL h ..`), word `sc`: body `.mul (.v 2) (.v (3 + sc))`;
hypotheses `hsc : sc < hv.length`, `hvc : hv.getD sc 0 = c` (intended `sc = SlEx 25` for `psST`, `SlEx 43..46` for `psEI psPH psLO psLV`; `psOX psID` have `c = 1`: `sc` a header word holding `1`, or
the old `.c 1` body in `sr2lnkrtTuTlPs1_meets`-style callers).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 1000000 in
theorem sr2lnkrtTuTlPs_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ} {c sc : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.v (3 + sc))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ}
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.v (3 + sc)))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hcW : (c : ℤ) ≤ lim.word) (hnc : n * c ≤ lim.space)
    (hsc : sc < hv.length) (hvc : hv.getD sc 0 = c) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (60 + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv (fun i => i * c) μ) := by
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog (fun i => i * c) hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν _
  have hiW : (i : ℤ) ≤ lim.word := by
    have : i ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  have hic : i * c ≤ n * c := Nat.mul_le_mul_right _ hi.le
  have hicW : ((i * c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (hic.trans hnc)) hsw
  exact (Sr2lnkrexG.mul (Sr2lnkrexG.vat (by simp) (by simp) hiW)
    (Sr2lnkrexG.vat (k := 3 + sc) (by simp; omega) (by
      rw [show 3 + sc = ([H, PB, i] : List ℕ).length + sc by simp, sr2lnkrexm_getD_app]; exact hvc) hcW) hicW).mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **Literal-multiplier PS stage** (`.c c`, `c` a program literal: the `psOX psID` stages with `c = 1`; the former `sr2lnkrtTuTlPs_meets`). -/
theorem sr2lnkrtTuTlPsC_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ} {c : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.c c)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ}
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.c c))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hcW : (c : ℤ) ≤ lim.word) (hnc : n * c ≤ lim.space) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (60 + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv (fun i => i * c) μ) := by
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog (fun i => i * c) hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν _
  have hiW : (i : ℤ) ≤ lim.word := by
    have : i ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  have hic : i * c ≤ n * c := Nat.mul_le_mul_right _ hi.le
  have hicW : ((i * c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (hic.trans hnc)) hsw
  exact (Sr2lnkrexG.mul (Sr2lnkrexG.vat (by simp) (by simp) hiW) (Sr2lnkrexG.c hcW) hicW).mono (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups tail: reading a header slot in a stage body (`ModSr2LayNestedKindRamTuTlSl`)

Prefix `sr2lnkrtTuTlSl`. Agent GA, runtime-constants refactor. A stage body that used to carry an instance constant `.c X` now reads the header
slot `s` of the `K`-word header copy that the stage keeps in its environment (word `s` at `3 + s`): `.v (3 + s)`.
* **`sr2lnkrtTuTlSl_G`**: `.v (3 + s)` has value `X` when `hvf s = X` (`hvf` = the header function of the Bq/Pf environment).
* **`sr2lnkrtTuTlLds_G`**: the lookup `M[X + i]`, `X` read from slot `s`, `i` variable `k` (replaces `sr2lnkrtTuTlLd_G`).
The slot index `s` is a parameter, the intended values are `sr2lnkrtTuSlEx i` (`= 35 + i`, `AsTD4`/`AsTD4b`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The header-slot read. -/
theorem sr2lnkrtTuTlSl_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {xs : List ℕ} {K s X : ℕ} {hvf : ℕ → ℕ}
    (hs : s < K) (hl : 3 + s < xs.length) (hhv : ∀ s < K, xs.getD (3 + s) 0 = hvf s) (hX : hvf s = X)
    (hXW : (X : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (.v (3 + s)) xs X 15 :=
  Sr2lnkrexG.vat hl ((hhv s hs).trans hX) hXW

/-- **Lookup `M[X + i]`, `X` = header slot `s`, `i` = variable `k`.** -/
theorem sr2lnkrtTuTlLds_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {xs : List ℕ} {s k B i y M : ℕ}
    (hsl : 3 + s < xs.length) (hB : xs.getD (3 + s) 0 = B)
    (hk : k < xs.length) (hv : xs.getD k 0 = i) (hiM : i + 1 ≤ M) (hBM : B + i + 1 ≤ M)
    (hMW : (M : ℤ) ≤ W) (hS : B + i < S) (hout : B + i < PB ∨ PB + D ≤ B + i)
    (hy : ν (B + i) = y) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.ld (.add (.v (3 + s)) (.v k))) xs y 100 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := k) (y := i) hk hv (hWn i (by omega))
  have gT := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 3 + s) (y := B) hsl hB (hWn B (by omega))
  have gs := Sr2lnkrexG.add gT gr (hWn _ (by omega))
  exact (Sr2lnkrexG.ldv gs hS hout hy hyW).mono (by omega)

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
# Nested kind RAM, wTups tail: a zero-padded copy stage (`ModSr2LayNestedKindRamTuTlCz`)

Prefix `sr2lnkrtTuTlCz`. `dst[ρ] = if ρ < nC then ld (Src + ρ) else 0` for `ρ < nI` (one Bq block, `dv = 1`, `off = [0, nI]`).
Uses: `PH'` (`nC = nCls`, `nI = nCls + 1`: `ψ cZ = 0` at `cZ = nCls`), `LOFF` (`L_OFF` plus two zero cells), `LVAL`.
Also **`sr2lnkrtTuTlLd_G`**: the generic lookup `ld (c B + v k)` (kept; the TT stage now uses `sr2lnkrtTuTlLds_G` of `TlSl`).
**Runtime constants (GA):** `Src` and `nC` are header slots `sSrc`, `sNC` (`.v (3 + s)`; intended `SlEx 18..20` / `21..23`): hypotheses
`hsS : sSrc < K`, `hvS : hvf sSrc = Src`, `hsN : sNC < K`, `hvN : hvf sNC = nC`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The value expression (level `6 + K` is `ρ`). -/
def sr2lnkrtTuTlCzE (K sSrc sNC : ℕ) : Sr2lnkrexE :=
  .lt (.v (6 + K)) (.v (3 + sNC)) (.ld (.add (.v (3 + sSrc)) (.v (6 + K)))) (.c 0)

theorem sr2lnkrtTuTlCz_rule {W : ℤ} {S PB D A n H K m dv Src nC nI M sSrc sNC : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ} (hsS : sSrc < K) (hvS : hvf sSrc = Src)
    (hsN : sNC < K) (hvN : hvf sNC = nC)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nC, Src + i < S)
    (hKeep : ∀ i < nC, Sr2lnkrtTuKeep PB D A n H K (Src + i) 1)
    (hμ : ∀ i < nC, μ (Src + i) = y i) (hyW : ∀ i, (y i : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ i < nC, Src + i + 1 ≤ M) (hnI : nI ≤ M) (hnC : nC ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlCzE K sSrc sNC) xs (if ρ < nC then y ρ else 0) 200 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, hf', -, hr'⟩ := hxs
  have hρI := hR τ hτ ρ hρ
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 6 + K) (y := ρ) (by omega) hr' (hWn ρ (by omega))
  have gc := sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsN)
    (by omega) hhv hvN (hWn nC hnC)
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 0)
    (hWn 0 (by omega))
  unfold sr2lnkrtTuTlCzE
  refine (Sr2lnkrexG.lt gr gc (vp := y ρ) (vq := 0) (tp := 100) (tq := 10) (fun h => ?_)
    (fun _ => g0)).mono (by omega)
  have hy : ν (Src + ρ) = y ρ := by
    rw [(hKeep ρ h).eq hk le_rfl (by omega), hμ ρ h]
  have hsl : xs.getD (3 + sSrc) 0 = Src := (hhv sSrc hsS).trans hvS
  exact sr2lnkrtTuTlLds_G (M := M) (s := sSrc) (by omega) hsl (by omega) hr' (by have := hM ρ h; omega) (hM ρ h) hMW (hS ρ h)
    (by obtain ⟨h3 | h3, -, -⟩ := hKeep ρ h <;> [left; right] <;> omega) hy (hyW _)

set_option maxHeartbeats 4000000 in
/-- **The zero-padded copy stage**: `InBq_meets` with the rule above. -/
theorem sr2lnkrtTuTlCz_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb Src nC nI M sSrc sNC : ℕ} {μ : ℕ → ℤ} {y : ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlCzE sr2lnkrtTuLayK sSrc sNC))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK sSrc sNC)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nC, Src + i < lim.space)
    (hKeep : ∀ i < nC, Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (Src + i) 1)
    (hμ : ∀ i < nC, μ (Src + i) = y i)
    (hyW : ∀ i, (y i : ℤ) ≤ lim.word) (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < nC, Src + i + 1 ≤ M) (hnI : nI ≤ M) (hnC : nC ≤ M)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA m dv sSrc = Src)
    (hsN : sNC < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h offA m dv sNC = nC) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 200))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv)
        (sr2lnkrtTuBqSVal off m dv fun _ ρ _ => if ρ < nC then y ρ else 0) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuTlCz_rule hsS hvS hsN hvN hR hS hKeep hμ hyW hMW hM hnI hnC)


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
# Nested kind RAM, wTups tail: the tuple table `TT` (`ModSr2LayNestedKindRamTuTlTT`)

Prefix `sr2lnkrtTuTlTT`. `TT[8τ + f]` (`Sr2lnkrtTuBeIn.tab`): `pop, cR, cJ, JOF τ, SIG τ, nSig, RB τ, SB τ`, as ONE Bq stage with
`m = nT`, `off = id`, `dv = 8`, value by `f` (a selector chain of lookups at `τ`, level `5 + K`):
`pop = if Cb[τ] = 0 then pIn else pOut`, `CR[τ]`, `CJ[τ]`, `JB + OJ[τ]`, `SG + τ * nG`, `nG`, `OW[τ]`, `SB[τ]`.
**Runtime constants (GA):** `pIn`, `pOut`, `nG` stay `.c` literals (functions of `(L, nc)`, TD4b); the six column bases `Cb Cr Cj Oj Ow Sb` and
`JB`, `SG` are header slots (`.v (3 + s)`; intended `Cb` = hdr 27, `Ow` = hdr 11, `Cr Cj Oj Sb JB SG` = `SlEx 6..11`): slot parameters
`sCb sCr sCj sOj sOw sSb sJB sSG` with `hsX : sX < K`, `hvX : hvf sX = X`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Facts about a per-tuple input table at `B`: readable, preserved by the stage, value `y`. -/
def Sr2lnkrtTuTlTab (W : ℤ) (S PB D A n H K M nT B : ℕ) (μ : ℕ → ℤ) (y : ℕ → ℕ) : Prop :=
  ∀ τ < nT, B + τ < S ∧ (B + τ < PB ∨ PB + D ≤ B + τ) ∧ Sr2lnkrtTuKeep PB D A n H K (B + τ) 1 ∧
    μ (B + τ) = y τ ∧ (y τ : ℤ) ≤ W ∧ B + τ + 1 ≤ M

/-- The lookup at `τ` (level `5 + K`). -/
def sr2lnkrtTuTlTTL (K sB : ℕ) : Sr2lnkrexE := .ld (.add (.v (3 + sB)) (.v (5 + K)))

/-- The selector chain. -/
def sr2lnkrtTuTlTTE (K pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb : ℕ) : Sr2lnkrexE :=
  .eq (.v (4 + K)) (.c 0) (.eq (sr2lnkrtTuTlTTL K sCb) (.c 0) (.c pIn) (.c pOut))
  (.eq (.v (4 + K)) (.c 1) (sr2lnkrtTuTlTTL K sCr)
  (.eq (.v (4 + K)) (.c 2) (sr2lnkrtTuTlTTL K sCj)
  (.eq (.v (4 + K)) (.c 3) (.add (.v (3 + sJB)) (sr2lnkrtTuTlTTL K sOj))
  (.eq (.v (4 + K)) (.c 4) (.add (.v (3 + sSG)) (.mul (.v (5 + K)) (.c nG)))
  (.eq (.v (4 + K)) (.c 5) (.c nG)
  (.eq (.v (4 + K)) (.c 6) (sr2lnkrtTuTlTTL K sOw) (sr2lnkrtTuTlTTL K sSb)))))))

/-- The table values. -/
def sr2lnkrtTuTlTTV (pIn pOut JB SG nG : ℕ) (cb cr cj oj ow sb : ℕ → ℕ) (τ f : ℕ) : ℕ :=
  if f = 0 then (if cb τ = 0 then pIn else pOut) else if f = 1 then cr τ else if f = 2 then cj τ
  else if f = 3 then JB + oj τ else if f = 4 then SG + τ * nG else if f = 5 then nG
  else if f = 6 then ow τ else sb τ

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuTlTT_rule {W : ℤ} {S PB D A n H K M nT m dv : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb : ℕ} {cb cr cj oj ow sb : ℕ → ℕ}
    {sCb sCr sCj sJB sOj sSG sOw sSb : ℕ}
    (hsCb : sCb < K) (hvCb : hvf sCb = Cb) (hsCr : sCr < K) (hvCr : hvf sCr = Cr)
    (hsCj : sCj < K) (hvCj : hvf sCj = Cj) (hsJB : sJB < K) (hvJB : hvf sJB = JB)
    (hsOj : sOj < K) (hvOj : hvf sOj = Oj) (hsSG : sSG < K) (hvSG : hvf sSG = SG)
    (hsOw : sOw < K) (hvOw : hvf sOw = Ow) (hsSb : sSb < K) (hvSb : hvf sSb = Sb)
    (hm : m ≤ nT) (hdv : dv ≤ 8)
    (tCb : Sr2lnkrtTuTlTab W S PB D A n H K M nT Cb μ cb) (tCr : Sr2lnkrtTuTlTab W S PB D A n H K M nT Cr μ cr)
    (tCj : Sr2lnkrtTuTlTab W S PB D A n H K M nT Cj μ cj) (tOj : Sr2lnkrtTuTlTab W S PB D A n H K M nT Oj μ oj)
    (tOw : Sr2lnkrtTuTlTab W S PB D A n H K M nT Ow μ ow) (tSb : Sr2lnkrtTuTlTab W S PB D A n H K M nT Sb μ sb)
    (hMW : (M : ℤ) ≤ W) (hnT : nT + 1 ≤ M) (hM8 : 8 ≤ M)
    (hc : (pIn : ℤ) ≤ W ∧ (pOut : ℤ) ≤ W ∧ (JB : ℤ) ≤ W ∧ (SG : ℤ) ≤ W ∧ (nG : ℤ) ≤ W)
    (hJ : ∀ τ < nT, (((JB + oj τ : ℕ)) : ℤ) ≤ W) (hSg : ∀ τ < nT, (((SG + τ * nG : ℕ)) : ℤ) ≤ W)
    (hτn : ∀ τ < nT, ((τ * nG : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlTTE K pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb) xs
        (sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ f) 600 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, hf', hτ', hr'⟩ := hxs
  have hτT : τ < nT := lt_of_lt_of_le hτ hm
  have hf8 : f < 8 := lt_of_lt_of_le hf hdv
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gf := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 4 + K) (y := f) (by omega) hf' (hWn f (by omega))
  have gτ := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 5 + K) (y := τ) (by omega) hτ' (hWn τ (by omega))
  have gcn : ∀ k : ℕ, k ≤ 7 → Sr2lnkrexG W S PB D ν (.c k) xs k 10 := fun k hk' =>
    Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := k) (hWn k (by omega))
  have lk : ∀ {B sB : ℕ} {y : ℕ → ℕ}, sB < K → hvf sB = B → Sr2lnkrtTuTlTab W S PB D A n H K M nT B μ y →
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlTTL K sB) xs (y τ) 100 := by
    intro B sB y hsB hvB t
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := t τ hτT
    have hy : ν (B + τ) = y τ := by rw [a3.eq hk le_rfl (by omega), a4]
    exact sr2lnkrtTuTlLds_G (M := M) (s := sB) (by omega) ((hhv sB hsB).trans hvB) (by omega) hτ' (by omega) a6 hMW a1 a2 hy a5
  have ls : ∀ {B sB : ℕ}, sB < K → hvf sB = B → (B : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v (3 + sB)) xs B 15 := fun hsB hvB hB =>
    sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsB) (by omega) hhv hvB hB
  have cst : ∀ k : ℕ, k ≤ M → Sr2lnkrexG W S PB D ν (.c k) xs k 10 := fun k hk' =>
    Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := k) (hWn k hk')
  unfold sr2lnkrtTuTlTTE sr2lnkrtTuTlTTV
  have cInt : ∀ k : ℕ, (k : ℤ) ≤ W → Sr2lnkrexG W S PB D ν (.c k) xs k 10 := fun k hk' =>
    Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := k) hk'
  have g0 := cst 0 (by omega)
  have e1 : ∀ k : ℕ, k ≤ 6 → ∀ {p q : Sr2lnkrexE} {vp vq : ℕ} (tp tq : ℕ),
      (f = k → Sr2lnkrexG W S PB D ν p xs vp tp) → (¬ f = k → Sr2lnkrexG W S PB D ν q xs vq tq) →
      Sr2lnkrexG W S PB D ν (.eq (.v (4 + K)) (.c k) p q) xs (if f = k then vp else vq)
        (15 + 10 + 12 + max tp tq) := fun k hk' p q vp vq tp tq hp hq =>
    Sr2lnkrexG.eq gf (cst k (by omega)) hp hq
  refine (e1 0 (by omega) 140 (15 + 10 + 12 + max 100 (15 + 10 + 12 + max 100 (15 + 10 + 12 + max 100
    (15 + 10 + 12 + max 140 (15 + 10 + 12 + max 140 (15 + 10 + 12 + max 10 (15 + 10 + 12 + max 100 100)))))))
    (fun _ => ?_) (fun h0 => ?_)).mono (by omega)
  · refine (Sr2lnkrexG.eq (lk hsCb hvCb tCb) g0 (vp := pIn) (vq := pOut) (tp := 10) (tq := 10)
      (fun _ => cInt _ hc.1) (fun _ => cInt _ hc.2.1)).mono (by omega)
  refine (e1 1 (by omega) 100 (15 + 10 + 12 + max 100 (15 + 10 + 12 + max 140 (15 + 10 + 12 + max 140
    (15 + 10 + 12 + max 10 (15 + 10 + 12 + max 100 100)))))
    (fun _ => lk hsCr hvCr tCr) (fun h1 => ?_)).mono (by omega)
  refine (e1 2 (by omega) 100 (15 + 10 + 12 + max 140 (15 + 10 + 12 + max 140
    (15 + 10 + 12 + max 10 (15 + 10 + 12 + max 100 100))))
    (fun _ => lk hsCj hvCj tCj) (fun h2 => ?_)).mono (by omega)
  refine (e1 3 (by omega) 140 (15 + 10 + 12 + max 140 (15 + 10 + 12 + max 10 (15 + 10 + 12 + max 100 100)))
    (fun _ => ?_) (fun h3 => ?_)).mono (by omega)
  · exact (Sr2lnkrexG.add (ls hsJB hvJB hc.2.2.1) (lk hsOj hvOj tOj) (hJ τ hτT)).mono (by omega)
  refine (e1 4 (by omega) 140 (15 + 10 + 12 + max 10 (15 + 10 + 12 + max 100 100))
    (fun _ => ?_) (fun h4 => ?_)).mono (by omega)
  · exact (Sr2lnkrexG.add (ls hsSG hvSG hc.2.2.2.1)
      (Sr2lnkrexG.mul gτ (cInt _ hc.2.2.2.2) (hτn τ hτT)) (hSg τ hτT)).mono (by omega)
  refine (e1 5 (by omega) 10 (15 + 10 + 12 + max 100 100) (fun _ => cInt _ hc.2.2.2.2)
    (fun h5 => ?_)).mono (by omega)
  refine (e1 6 (by omega) 100 100 (fun _ => lk hsOw hvOw tOw) (fun h6 => lk hsSb hvSb tSb)).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The TT stage**: `InBq_meets` with the rule above (`m = nT`, `off = id`, `dv = 8`). -/
theorem sr2lnkrtTuTlTT_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb M nT : ℕ} {μ : ℕ → ℤ} (off : ℕ → ℕ)
    {pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb : ℕ} {cb cr cj oj ow sb : ℕ → ℕ}
    {sCb sCr sCj sJB sOj sSG sOw sSb : ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hm' : m ≤ nT) (hdv8 : dv ≤ 8)
    (tCb : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Cb μ cb)
    (tCr : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Cr μ cr)
    (tCj : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Cj μ cj)
    (tOj : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Oj μ oj)
    (tOw : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Ow μ ow)
    (tSb : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Sb μ sb)
    (hMW : (M : ℤ) ≤ lim.word) (hnT : nT + 1 ≤ M) (hM8 : 8 ≤ M)
    (hc : (pIn : ℤ) ≤ lim.word ∧ (pOut : ℤ) ≤ lim.word ∧ (JB : ℤ) ≤ lim.word ∧ (SG : ℤ) ≤ lim.word ∧
      (nG : ℤ) ≤ lim.word)
    (hJ : ∀ τ < nT, (((JB + oj τ : ℕ)) : ℤ) ≤ lim.word)
    (hSg : ∀ τ < nT, (((SG + τ * nG : ℕ)) : ℤ) ≤ lim.word)
    (hτn : ∀ τ < nT, ((τ * nG : ℕ) : ℤ) ≤ lim.word)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h offA m dv sCb = Cb)
    (hsCr : sCr < sr2lnkrtTuLayK) (hvCr : sr2lnkrtTuHvf h offA m dv sCr = Cr)
    (hsCj : sCj < sr2lnkrtTuLayK) (hvCj : sr2lnkrtTuHvf h offA m dv sCj = Cj)
    (hsJB : sJB < sr2lnkrtTuLayK) (hvJB : sr2lnkrtTuHvf h offA m dv sJB = JB)
    (hsOj : sOj < sr2lnkrtTuLayK) (hvOj : sr2lnkrtTuHvf h offA m dv sOj = Oj)
    (hsSG : sSG < sr2lnkrtTuLayK) (hvSG : sr2lnkrtTuHvf h offA m dv sSG = SG)
    (hsOw : sOw < sr2lnkrtTuLayK) (hvOw : sr2lnkrtTuHvf h offA m dv sOw = Ow)
    (hsSb : sSb < sr2lnkrtTuLayK) (hvSb : sr2lnkrtTuHvf h offA m dv sSb = Sb) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 600))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv)
        (sr2lnkrtTuBqSVal off m dv fun τ _ f => sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ f) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuTlTT_rule hsCb hvCb hsCr hvCr hsCj hvCj hsJB hvJB hsOj hvOj hsSG hvSG hsOw hvOw hsSb hvSb hm' hdv8 tCb tCr tCj tOj tOw tSb hMW hnT hM8 hc hJ hSg hτn)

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
# Nested kind RAM, wTups tail: the label count column `NL` (`ModSr2LayNestedKindRamTuTlNl`)

Prefix `sr2lnkrtTuTlNl`. `NL[τ] = if Cb[τ] = 0 then 1 else nI` (`nLab`), one Bq stage with `m = nT`, `off = id`, `dv = 1`.
**Runtime constants (GA):** `Cb` (header slot 27) and `nI` (`SlEx 4`) are slot parameters `sCb`, `snI`: `hsCb : sCb < K`, `hvCb : hvf sCb = Cb`, `hsI : snI < K`, `hvI : hvf snI = nI`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuTlNlE (K sCb snI : ℕ) : Sr2lnkrexE :=
  .eq (sr2lnkrtTuTlTTL K sCb) (.c 0) (.c 1) (.v (3 + snI))

def sr2lnkrtTuTlNlV (nI : ℕ) (cb : ℕ → ℕ) (τ : ℕ) : ℕ := if cb τ = 0 then 1 else nI

theorem sr2lnkrtTuTlNl_rule {W : ℤ} {S PB D A n H K M nT m dv : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {Cb nI sCb snI : ℕ} {cb : ℕ → ℕ}
    (hsCb : sCb < K) (hvCb : hvf sCb = Cb) (hsI : snI < K) (hvI : hvf snI = nI)
    (hm : m ≤ nT)
    (tCb : Sr2lnkrtTuTlTab W S PB D A n H K M nT Cb μ cb)
    (hMW : (M : ℤ) ≤ W) (hnT : nT + 1 ≤ M) (hnI : nI ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlNlE K sCb snI) xs (sr2lnkrtTuTlNlV nI cb τ) 200 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, hf', hτ', hr'⟩ := hxs
  have hτT : τ < nT := lt_of_lt_of_le hτ hm
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have lk : Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlTTL K sCb) xs (cb τ) 100 := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tCb τ hτT
    have hy : ν (Cb + τ) = cb τ := by rw [a3.eq hk le_rfl (by omega), a4]
    exact sr2lnkrtTuTlLds_G (M := M) (s := sCb) (by omega) ((hhv sCb hsCb).trans hvCb) (by omega) hτ' (by omega) a6 hMW a1 a2 hy a5
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 0)
    (hWn 0 (by omega))
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 1)
    (hWn 1 (by omega))
  have gI := sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsI)
    (by omega) hhv hvI (hWn nI hnI)
  unfold sr2lnkrtTuTlNlE sr2lnkrtTuTlNlV
  exact (Sr2lnkrexG.eq lk g0 (vp := 1) (vq := nI) (tp := 10) (tq := 15) (fun _ => g1) (fun _ => gI)).mono
    (by omega)

set_option maxHeartbeats 4000000 in
/-- **The NL stage** (`m = nT`, `off = id`, `dv = 1`). -/
theorem sr2lnkrtTuTlNl_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb M nT : ℕ} {μ : ℕ → ℤ} (off : ℕ → ℕ) {Cb nI sCb snI : ℕ} {cb : ℕ → ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hm' : m ≤ nT)
    (tCb : Sr2lnkrtTuTlTab lim.word lim.space PB D A n H sr2lnkrtTuLayK M nT Cb μ cb)
    (hMW : (M : ℤ) ≤ lim.word) (hnT : nT + 1 ≤ M) (hnI : nI ≤ M)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h offA m dv sCb = Cb)
    (hsI : snI < sr2lnkrtTuLayK) (hvI : sr2lnkrtTuHvf h offA m dv snI = nI) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 200))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv)
        (sr2lnkrtTuBqSVal off m dv fun τ _ _ => sr2lnkrtTuTlNlV nI cb τ) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuTlNl_rule hsCb hvCb hsI hvI hm' tCb hMW hnT hnI)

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
# Nested kind RAM, wTups tail: the padded `T` table `sT` (`ModSr2LayNestedKindRamTuTlST`)

Prefix `sr2lnkrtTuTlST`. `sT[i * (nJ + 1) + c] = if c = 0 then 0 else T[i * nJ + c - 1]` (`Sr2lnkrtTuBeIn.hsT`),
as a block-decode rule: ONE block (`τ = 0`, rows `ρ = i < numI`, `dv = nJ + 1`, word `f = c`), so the prefix table
`off` is `[0, numI]` (any monotone table with `off 1 - off 0 ≤ numI` works).
**Runtime constants (GA):** `Tt`, `nJ` are header slots `sTt`, `snJ` (`.v (3 + s)`; intended `SlEx 14`/`15` for `sT`, `SlEx 41`/`42` for `EOX`):
hypotheses `hsT : sTt < K`, `hvT : hvf sTt = Tt`, `hsJ : snJ < K`, `hvJ : hvf snJ = nJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The value expression: `if f = 0 then 0 else ld (Tt + ρ * nJ + (f - 1))` (levels `4 + K`, `6 + K`). -/
def sr2lnkrtTuTlSTE (K sTt snJ : ℕ) : Sr2lnkrexE :=
  .eq (.v (4 + K)) (.c 0) (.c 0)
    (.ld (.add (.v (3 + sTt)) (.add (.mul (.v (6 + K)) (.v (3 + snJ))) (.sub (.v (4 + K)) (.c 1)))))

theorem sr2lnkrtTuTlST_rule {W : ℤ} {S PB D A n H K m dv Tt nJ nI M sTt snJ : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ → ℕ} (hsT : sTt < K) (hvT : hvf sTt = Tt)
    (hsJ : snJ < K) (hvJ : hvf snJ = nJ)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nI, ∀ j < nJ, Tt + (i * nJ + j) < S)
    (hKeep : ∀ i < nI, ∀ j < nJ, Sr2lnkrtTuKeep PB D A n H K (Tt + (i * nJ + j)) 1)
    (hμ : ∀ i < nI, ∀ j < nJ, μ (Tt + (i * nJ + j)) = y i j)
    (hyW : ∀ i j, (y i j : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W) (hnJ : nJ ≤ M)
    (hM : ∀ i < nI, ∀ j < nJ, Tt + (i * nJ + j) + 1 ≤ M)
    (hnI : nI * nJ + nI ≤ M) (hdvM : dv ≤ M) (hdv : dv ≤ nJ + 1) (hnIM : nI ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlSTE K sTt snJ) xs (if f = 0 then 0 else y ρ (f - 1)) 300 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, hf', -, hr'⟩ := hxs
  have hρI := hR τ hτ ρ hρ
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gf := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 4 + K) (y := f) (by omega) hf' (hWn f (by omega))
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 0)
    (hWn 0 (by omega))
  unfold sr2lnkrtTuTlSTE
  refine (Sr2lnkrexG.eq gf g0 (vp := 0) (vq := y ρ (f - 1)) (tp := 10) (tq := 200) (fun _ => g0)
    (fun hne => ?_)).mono (by omega)
  have gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 6 + K) (y := ρ) (by omega) hr' (hWn ρ (by omega))
  have gnJ := sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsJ)
    (by omega) hhv hvJ (hWn nJ hnJ)
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 1)
    (hWn 1 (by omega))
  have hjn : f - 1 < nJ := by
    have : f < dv := hf
    omega
  have hρJ : ρ * nJ + nJ ≤ nI * nJ := by
    have := Nat.mul_le_mul_right nJ (Nat.succ_le_of_lt hρI); rw [Nat.succ_mul] at this; exact this
  have gT := sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsT)
    (by omega) hhv hvT (hWn Tt (by have := hM ρ hρI (f - 1) hjn; omega))
  have gm := Sr2lnkrexG.mul gr gnJ (hWn _ (by omega))
  have gs := Sr2lnkrexG.sub gf g1
  have ga := Sr2lnkrexG.add gm gs (hWn _ (by omega))
  have gt := Sr2lnkrexG.add gT ga (hWn _ (by have := hM ρ hρI (f - 1) hjn; omega))
  have hy : ν (Tt + (ρ * nJ + (f - 1))) = y ρ (f - 1) := by
    rw [(hKeep ρ hρI (f - 1) hjn).eq hk le_rfl (by omega), hμ ρ hρI (f - 1) hjn]
  have := Sr2lnkrexG.ldv gt (by have := hS ρ hρI (f - 1) hjn; omega)
    (by obtain ⟨h3 | h3, -, -⟩ := hKeep ρ hρI (f - 1) hjn <;> [left; right] <;> omega) hy (hyW _ _)
  exact this.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The `sT` stage**: `InBq_meets` with the rule above (`V τ ρ f = if f = 0 then 0 else y ρ (f - 1)`). -/
theorem sr2lnkrtTuTlST_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb Tt nJ nI M sTt snJ : ℕ} {μ : ℕ → ℤ} {y : ℕ → ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlSTE sr2lnkrtTuLayK sTt snJ))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK sTt snJ)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nI, ∀ j < nJ, Tt + (i * nJ + j) < lim.space)
    (hKeep : ∀ i < nI, ∀ j < nJ, Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (Tt + (i * nJ + j)) 1)
    (hμ : ∀ i < nI, ∀ j < nJ, μ (Tt + (i * nJ + j)) = y i j)
    (hyW : ∀ i j, (y i j : ℤ) ≤ lim.word) (hMW : (M : ℤ) ≤ lim.word) (hnJ : nJ ≤ M)
    (hM : ∀ i < nI, ∀ j < nJ, Tt + (i * nJ + j) + 1 ≤ M) (hnI : nI * nJ + nI ≤ M)
    (hdvM : dv ≤ M) (hdv : dv ≤ nJ + 1) (hnIM : nI ≤ M)
    (hsT : sTt < sr2lnkrtTuLayK) (hvT : sr2lnkrtTuHvf h offA m dv sTt = Tt)
    (hsJ : snJ < sr2lnkrtTuLayK) (hvJ : sr2lnkrtTuHvf h offA m dv snJ = nJ) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 300))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv)
        (sr2lnkrtTuBqSVal off m dv fun _ ρ f => if f = 0 then 0 else y ρ (f - 1)) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuTlST_rule hsT hvT hsJ hvJ hR hS hKeep hμ hyW hMW hnJ hM hnI hdvM hdv hnIM)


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
# Nested kind RAM, wTups assembly, group G1: Stuff lemmas of PS NL IB SB sT EOX (`ModSr2LayNestedKindRamTuAsG1`)

Prefix `sr2lnkrtTuAsG1`. Generic `Sr2lnkrtTuChAStuff` lemmas (no concrete placements). Common hypothesis shape:
`hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)` (`K` = header length), `E ≤ PB`, `PB ≤ lim.space`.

* `sr2lnkrtTuAsG1_stuff` (generic reduction): from the stage `Meets` (for every `μ` with `Ext` and `Holds done`), `hAr : B0 ≤ A ∧ A + n ≤ E`,
  `hHE : B0 + hv.length ≤ E`, `hEPB : E ≤ PB`, `hPS : PB ≤ lim.space`, `hsw : (lim.space:ℤ) ≤ lim.word`, `hvW` (header words `≤ lim.word`), `hdone`,
  to `Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, B0, hv, val, T⟩ done`.
* `sr2lnkrtTuAsG1_tab`: `Sr2lnkrtTuTlTab` of a table `(B, nB, y) ∈ done` (`nT ≤ nB`).
* `sr2lnkrtTuAsG1_ps` (PS, `val i = i * c`, `T = KT hv.length n (60 + 80 hv.length)`): hypotheses = those of `sr2lnkrtTuTlPs_meets`
  (`hp hfp hq hdiv hpow hlog`, `hD`, `hsp`, `hsw`, `hd : d + 3 < lim.depth`, `hvW`, `hcW`, `hnc : n * c ≤ lim.space`, `hsc : sc < hv.length`, `hvc : hv.getD sc 0 = c` (GC1: slot `sc`; body `.v (3 + sc)`)) + `hAr hHE hEPB hPS hdone`.
* `sr2lnkrtTuAsG1_pk` (IB, SB: `A`, `X = CR`, `Y = NL` resp. `CJ`; `n = z.nT + 1`): as `sr2lnkrtTuChAS_pk` but the disjointness / header-clearance come from `hdone`
  (K = 3) and the tables `(X, nX, xs) (Y, nY, ys) ∈ done`; `sr2lnkrtTuAsG1_ib`, `_sb` = the same lemma (aliases).
  Exact hypotheses: `hEPB : E ≤ PB`, `hBE : B0 + 3 ≤ E`, `hp..hlog` as `sr2lnkrtTuChAS_pk`, `hD hsp hsw`, `hd : d + 3 < lim.depth`,
  `hAr : B0 + 3 ≤ A ∧ A + (z.nT+1) ≤ E`, `hXr hYr` (`X + (z.nT+1) ≤ E ∧ (X + (z.nT+1) ≤ A ∨ A + (z.nT+1) ≤ X)`, same for `Y`; NL has `nT + 1` reserved cells),
  `hmx hmy hnX hnY hxW hyW hb`, `hdone` (K = 3, `A + (z.nT + 1)`). Stage: `⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, XfT (z.nT+1) 500 + 10*3 + 20⟩`.
  Composition note: NL table has `n = dv * off m = nT` cells, enough for `hnY : z.nT ≤ nY`; `ys j` is the NL value `sr2lnkrtTuTlNlV nI cbf`-form (`BqSVal`), `xs` the CR table.
No composition gap found.
Other lemmas (NL, sT, EOX) are in `ModSr2LayNestedKindRamTuAsG1Bq`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsG1_stuff {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {p A n : ℕ} {hv : List ℕ} {val : ℕ → ℕ} {T : ℕ} {done : List Sr2lnkrtTuChATab}
    (hm : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Meets lim P p (d + 1) (sr2lake3sStArgs A n B0 PB hv) μ T (sr2lnkrtTuKPost PB D A n B0 hv val μ))
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHE : B0 + hv.length ≤ E) (hEPB : E ≤ PB) (hPS : PB ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hdone : ∀ t ∈ done, B0 + hv.length ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, B0, hv, val, T⟩ done := by
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨hm, ?_, hAr, ⟨le_rfl, hHE⟩, ?_⟩
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    refine ⟨Or.inr h1, ?_, Or.inl (by omega)⟩
    exact h3

theorem sr2lnkrtTuAsG1_tab {W : ℤ} {S PB D A n H K M nT B nB E : ℕ} {μ : ℕ → ℤ} {y : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab} (hh : Sr2lnkrtTuChACHolds μ done) (hmem : (B, nB, y) ∈ done)
    (hnT : nT ≤ nB) (hHB : H + K ≤ B) (hBE : B + nB ≤ E) (hBA : B + nB ≤ A ∨ A + n ≤ B)
    (hE : E ≤ PB) (hPS : PB ≤ S) (hy : ∀ τ, (y τ : ℤ) ≤ W) (hM : B + nB + 1 ≤ M) :
    Sr2lnkrtTuTlTab W S PB D A n H K M nT B μ y := by
  intro τ hτ
  refine ⟨by omega, Or.inl (by omega), ⟨Or.inl (by omega), Or.inr (by omega), ?_⟩,
    hh _ hmem τ (by show τ < nB; omega), hy τ, by omega⟩
  rcases hBA with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

set_option maxHeartbeats 4000000 in
/-- **The PS stage** (`val i = i * c`). -/
theorem sr2lnkrtTuAsG1_ps {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {p fp q iDiv iPow iLog A n c sc : ℕ} {hv : List ℕ} {done : List Sr2lnkrtTuChATab}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length)) (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.v (3 + sc))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.v (3 + sc)))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hcW : (c : ℤ) ≤ lim.word) (hnc : n * c ≤ lim.space)
    (hsc : sc < hv.length) (hvc : hv.getD sc 0 = c)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHE : B0 + hv.length ≤ E) (hHA : B0 + hv.length ≤ A)
    (hEPB : E ≤ PB) (hPS : PB ≤ lim.space)
    (hdone : ∀ t ∈ done, B0 + hv.length ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, hv, fun i => i * c, sr2lnkrtTuKT hv.length n (60 + 80 * hv.length)⟩ done := by
  refine sr2lnkrtTuAsG1_stuff (fun μ _ _ => ?_) hAr hHE hEPB hPS hsw hvW hdone
  exact sr2lnkrtTuTlPs_meets (lim := lim) (P := P) (p := p) (d := d + 1) hp hfp hq hdiv hpow hlog
    (Or.inl (by omega)) (by omega) hD hsp hsw hd (by omega) (Or.inl hHA) hvW hcW hnc hsc hvc

set_option maxHeartbeats 4000000 in
/-- **The PS stage with a literal multiplier** (`.c c`, `psOX psID` with `c = 1`; GC1). -/
theorem sr2lnkrtTuAsG1_psC {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {p fp q iDiv iPow iLog A n c : ℕ} {hv : List ℕ} {done : List Sr2lnkrtTuChATab}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length)) (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.c c)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.mul (.v 2) (.c c))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hcW : (c : ℤ) ≤ lim.word) (hnc : n * c ≤ lim.space)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHE : B0 + hv.length ≤ E) (hHA : B0 + hv.length ≤ A)
    (hEPB : E ≤ PB) (hPS : PB ≤ lim.space)
    (hdone : ∀ t ∈ done, B0 + hv.length ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, hv, fun i => i * c, sr2lnkrtTuKT hv.length n (60 + 80 * hv.length)⟩ done := by
  refine sr2lnkrtTuAsG1_stuff (fun μ _ _ => ?_) hAr hHE hEPB hPS hsw hvW hdone
  exact sr2lnkrtTuTlPsC_meets (lim := lim) (P := P) (p := p) (d := d + 1) hp hfp hq hdiv hpow hlog
    (Or.inl (by omega)) (by omega) hD hsp hsw hd (by omega) (Or.inl hHA) hvW hcW hnc

set_option maxHeartbeats 4000000 in
/-- **A prefix stage IB/SB** (`A`, `X`, `Y` tables of `done`, `n = z.nT + 1`). -/
theorem sr2lnkrtTuAsG1_pk {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {p fp q iDiv iPow iLog A X Y nX nY : ℕ} {xs ys : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hEPB : E ≤ PB) (hBE : B0 + 3 ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp 3)) (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hAr : B0 + 3 ≤ A ∧ A + (z.nT + 1) ≤ E)
    (hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X))
    (hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y))
    (hmx : (X, nX, xs) ∈ done) (hmy : (Y, nY, ys) ∈ done) (hnX : z.nT ≤ nX) (hnY : z.nT ≤ nY)
    (hxW : ∀ j, (xs j : ℤ) ≤ lim.word) (hyW : ∀ j, (ys j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV xs ys (z.nT + 1) : ℤ) ≤ lim.word)
    (hdone : ∀ t ∈ done, B0 + 3 ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + (z.nT + 1) ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ done := by
  have hX := hdone _ hmx
  have hY := hdone _ hmy
  refine sr2lnkrtTuChAS_pk (z := z) hEPB hBE hp hfp hq hdiv hpow hlog hD hsp hsw hd ⟨by omega, hAr.2⟩ (by omega)
    hXr hYr (by simp only at hX; omega) (by simp only at hY; omega) hmx hmy hnX hnY hxW hyW hb ?_
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hdone t ht
  simp only [Sr2lnkrtTuChACDisj, List.length_cons, List.length_nil]
  refine ⟨Or.inr (by omega), ?_, Or.inl (by omega)⟩
  exact h3

alias sr2lnkrtTuAsG1_ib := sr2lnkrtTuAsG1_pk
alias sr2lnkrtTuAsG1_sb := sr2lnkrtTuAsG1_pk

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
# Nested kind RAM, wTups assembly, group G1: the Bq stages NL, sT, EOX (`ModSr2LayNestedKindRamTuAsG1Bq`)

Prefix `sr2lnkrtTuAsG1`. Common hypotheses: `C : Sr2lnkrtTuCtx ..`, `hKE : B0 + LayK ≤ E`, `hAr : B0 + LayK ≤ A ∧ A + n ≤ E`,
`hdone : ∀ t ∈ done, B0 + LayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)`; the off table: `(offA, no, ov) ∈ done`, `m < no`,
`∀ c ≤ m, ov c = off c`. Procedure/side facts as in `sr2lnkrtTuTlNl_meets` / `sr2lnkrtTuTlST_meets`, `hd : d + 3 < lim.depth`.
* `sr2lnkrtTuAsG1_nl`: stage `⟨p, A, n, B0, HvL h offA m dv, BqSVal off m dv (fun τ _ _ => TlNlV nI cbf τ), KT LayK n (BqT LayK nb m 200)⟩`,
  column `(Cb, nCb, cbf) ∈ done`, `nT ≤ nCb`, `hm' : m ≤ nT`, `hcbW`, `hMc : Cb + nCb + 1 ≤ M`.
* `sr2lnkrtTuAsG1_st` (sT; EOX is the instance `nI = 1`, `nJ = nX`, `Tt = E_OFF`, `m = 1`, `dv = nJ + 1`, `n = (nJ + 1) * nI`):
  stage `⟨p, A, n, B0, HvL h offA m dv, BqSVal off m dv (fun _ ρ f => if f = 0 then 0 else y ρ (f-1)), KT LayK n (BqT LayK nb m 300)⟩`;
  the T table `(Tt, nTt, tv) ∈ done`, `nI * nJ ≤ nTt`, `∀ i < nI, ∀ j < nJ, tv (i*nJ+j) = y i j`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The off table cells `offA + c` for `c ≤ m`. -/
theorem sr2lnkrtTuAsG1_off {B0 E A n K offA m no : ℕ} {μ : ℕ → ℤ} {off ov : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab} (hh : Sr2lnkrtTuChACHolds μ done) (hmem : (offA, no, ov) ∈ done)
    (hno : m < no) (hov : ∀ c ≤ m, ov c = off c)
    (hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    (∀ c ≤ m, μ (offA + c) = (off c : ℤ)) ∧ (B0 ≤ offA ∧ offA + m < E) ∧
      (offA + m < B0 ∨ B0 + K ≤ offA) ∧ (offA + m < A ∨ A + n ≤ offA) := by
  obtain ⟨h1, h2, h3⟩ := hdone _ hmem
  simp only at h1 h2 h3
  refine ⟨fun c hc => ?_, ⟨by omega, by omega⟩, Or.inr h1, ?_⟩
  · rw [hh _ hmem c (by show c < no; omega)]
    show (ov c : ℤ) = _
    rw [hov c hc]
  · rcases h3 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h

set_option maxHeartbeats 4000000 in
/-- **The NL stage.** -/
theorem sr2lnkrtTuAsG1_nl {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {p fp q iDiv iPow iLog : ℕ} {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {A n offA m dv nb M nT nI Cb nCb no sCb snI : ℕ} {off ov cbf : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hKE : B0 + sr2lnkrtTuLayK ≤ E) (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hmemO : (offA, no, ov) ∈ done) (hno : m < no) (hov : ∀ c ≤ m, ov c = off c)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hm' : m ≤ nT) (hmemC : (Cb, nCb, cbf) ∈ done) (hnT : nT ≤ nCb) (hcbW : ∀ τ, (cbf τ : ℤ) ≤ lim.word)
    (hMc : Cb + nCb + 1 ≤ M) (hMW : (M : ℤ) ≤ lim.word) (hnT1 : nT + 1 ≤ M) (hnI : nI ≤ M)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h offA m dv sCb = Cb)
    (hsI : snI < sr2lnkrtTuLayK) (hvI : sr2lnkrtTuHvf h offA m dv snI = nI)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, sr2lnkrtTuHvL h offA m dv,
        sr2lnkrtTuBqSVal off m dv (fun τ _ _ => sr2lnkrtTuTlNlV nI cbf τ),
        sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 200)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h offA m dv
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h offA m dv s hs
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h offA m dv).length, (((sr2lnkrtTuHvL h offA m dv).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  refine sr2lnkrtTuAsG1_stuff (fun μ hx hh => ?_) ⟨by omega, hAr.2⟩ (by rw [hlen]; exact hKE) hEPB
    (by omega) hsw hvW' (by rw [hlen]; exact hdone)
  obtain ⟨hOμ, hOr, hOH, hOA⟩ := sr2lnkrtTuAsG1_off (B0 := B0) (E := E) (A := A) (n := n) (K := sr2lnkrtTuLayK)
    hh hmemO hno hov hdone
  obtain ⟨c1, c2, c3⟩ := hdone _ hmemC
  simp only at c1 c2 c3
  exact sr2lnkrtTuTlNl_meets (lim := lim) (P := P) (p := p) (d := d + 1) (fp := fp) (q := q) C off
    ⟨le_rfl, hKE⟩ ⟨by omega, hAr.2⟩ (Or.inl (by omega)) hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp
    hsw hd hvW hOμ hOr hOH hOA hW hm'
    (sr2lnkrtTuAsG1_tab hh hmemC hnT c1 c2 c3 hEPB (by omega) hcbW hMc) hMW hnT1 hnI hsCb hvCb hsI hvI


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
# Nested kind RAM, wTups tail: a copy stage (`ModSr2LayNestedKindRamTuTlCp`)

Prefix `sr2lnkrtTuTlCp`. `dst[ρ] = src[ρ]` for `ρ < nI` as a one-block Bq stage (`m = 1`, `dv = 1`, `off = [0, nI]`):
used for `EI` and `ED` (copies of the input arrays `E_I`, `E_D`; `Sr2lnkrtTuBeIn.hv`).
**Runtime constants (GA):** the source base `Src` is no longer a `.c` of the body: it is read from header slot `sSrc` (`.v (3 + sSrc)`,
intended `sr2lnkrtTuSlEx 16` / `17`); hypotheses `hsS : sSrc < K`, `hvS : hvf sSrc = Src` (meets: `sr2lnkrtTuHvf h offA m dv sSrc = Src`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The value expression `ld (Src + ρ)` (level `6 + K`), `Src` = header slot `sSrc`. -/
def sr2lnkrtTuTlCpE (K sSrc : ℕ) : Sr2lnkrexE := .ld (.add (.v (3 + sSrc)) (.v (6 + K)))

theorem sr2lnkrtTuTlCp_rule {W : ℤ} {S PB D A n H K m dv Src nI M sSrc : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ} (hsS : sSrc < K) (hvS : hvf sSrc = Src)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nI, Src + i < S)
    (hKeep : ∀ i < nI, Sr2lnkrtTuKeep PB D A n H K (Src + i) 1)
    (hμ : ∀ i < nI, μ (Src + i) = y i) (hyW : ∀ i, (y i : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ i < nI, Src + i + 1 ≤ M) (hnIM : nI ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlCpE K sSrc) xs (y ρ) 100 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, hf', -, hr'⟩ := hxs
  have hρI := hR τ hτ ρ hρ
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs)
    (k := 6 + K) (y := ρ) (by omega) hr' (hWn ρ (by omega))
  have gT := sr2lnkrtTuTlSl_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (hs := hsS)
    (by omega) hhv hvS (hWn Src (by have := hM ρ hρI; omega))
  have gs := Sr2lnkrexG.add gT gr (hWn _ (by have := hM ρ hρI; omega))
  have hy : ν (Src + ρ) = y ρ := by
    rw [(hKeep ρ hρI).eq hk le_rfl (by omega), hμ ρ hρI]
  have := Sr2lnkrexG.ldv gs (hS ρ hρI)
    (by obtain ⟨h3 | h3, -, -⟩ := hKeep ρ hρI <;> [left; right] <;> omega) hy (hyW _)
  exact this.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The `copy stage**: `InBq_meets` with the rule above (`V τ ρ f = if f = 0 then 0 else y ρ (f - 1)`). -/
theorem sr2lnkrtTuTlCp_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb Src nI M sSrc : ℕ} {μ : ℕ → ℤ} {y : ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlCpE sr2lnkrtTuLayK sSrc))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK sSrc)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nI, Src + i < lim.space)
    (hKeep : ∀ i < nI, Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (Src + i) 1)
    (hμ : ∀ i < nI, μ (Src + i) = y i)
    (hyW : ∀ i, (y i : ℤ) ≤ lim.word) (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < nI, Src + i + 1 ≤ M) (hnIM : nI ≤ M)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA m dv sSrc = Src) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 100))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv)
        (sr2lnkrtTuBqSVal off m dv fun _ ρ _ => y ρ) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuTlCp_rule hsS hvS hR hS hKeep hμ hyW hMW hM hnIM)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups tail: the header stores and the RPB zero fill (`ModSr2LayNestedKindRamTuTlHd`)

Prefix `sr2lnkrtTuTlHd`. Both are `sr2lnkrtTuXz_meets` (expression fill, env `[H, PB, i]`, frame `sr2lnkrtTuXzO PB D`):
* **`sr2lnkrtTuTlHd_meets`**: the header store. Expression `sr2lnkrtTuTlHdE 0 hd` (a constant selector on `i`): cell `A + i = hd.getD i 0` for `i < hd.length`. Used to write the
  14 / 5 / 4 / ... word headers of the `Xf / Xs / Sort` stages (`sr2lnkrtTuSrHd`, the `Et` header `[REC, R0, nLm, cZ, DUMJ]`, the `Gs` headers) into memory at their header address;
* **`sr2lnkrtTuTlRz_meets`**: the RPB zero fill (`val i = 0`, expression `c 0`), table `[R0, R0 + nLm * nE + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The constant selector: `HdE k [a_0, a_1, ..]` is `a_{i - k}` at `i = v 2` (levels: the third environment slot). -/
def sr2lnkrtTuTlHdE : ℕ → List ℕ → Sr2lnkrexE
  | _, [] => .c 0
  | k, a :: l => .eq (.v 2) (.c k) (.c a) (sr2lnkrtTuTlHdE (k + 1) l)




set_option maxHeartbeats 2000000 in
/-- **The RPB zero fill**: `[R0, R0 + n)` is set to `0`. -/
theorem sr2lnkrtTuTlRz_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ}
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hdp : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lnkrtTuXfT n 10) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = 0) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + n ≤ x) → μ' x = μ x := by
  refine sr2lnkrtTuXz_meets hp hq hdiv hpow hlog (fun _ => 0) hAO hAS hD hsp hsw hdp ?_
  intro i hi ν _ _
  exact Sr2lnkrexG.c (by have : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw; simpa using this)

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
# Nested kind RAM, wTups tail: Stuff lemmas of group G2 (`ModSr2LayNestedKindRamTuAsG2a`)

Prefix `sr2lnkrtTuAsG2`. Stuff lemmas (`Sr2lnkrtTuChAStuff`) for the tail stages EI/ED (copy), PH'/LOFF/LVAL (zero-padded copy),
header store, RPB zero fill. Each is generic; all addresses and numeric bounds are hypotheses.

Common: `sr2lnkrtTuAsG2Pr P D hl p e` = the program record (`P[p] = StBody fp hl`, `P[fp] = FillBody q`, `P[q] = Body 3 1 iDiv iPow iLog e`,
helpers, `3 + dep e ≤ D`). `hdone : ∀ t ∈ done, B0 + LayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)`.
The header is at `B0` (`H = B0`, header words `HvL h offA m dv`, length `LayK = 35`).

## Statements

* **`sr2lnkrtTuAsG2_cp`** (EI, ED): conclusion
  `Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, B0, HvL h offA m dv, BqSVal off m dv (fun _ ρ _ => y ρ), KT LayK n (BqT LayK nb m 100)⟩ done`.
  Hypotheses: `C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm`; `Pr : AsG2Pr P D LayK p (BqE LayK (CpE LayK Src))`;
  `hA : B0 + LayK ≤ A ∧ A + n ≤ E`; `hdone` (above); offset table `hmem : (offA, m + 1, offv) ∈ done`, `hoffv : ∀ c ≤ m, offv c = off c`;
  `hmono : Monotone off`, `h0 : off 0 = 0`, `hn : n = dv * off m`, `hnb : n ≤ nb`, `hdv1 : 1 ≤ dv`, `hdvn : dv ≤ nb`, `hm : off m ≤ nb`;
  `hD`-free (inside `Pr`); `hsp : PB + D ≤ lim.space`, `hsw`, `hd : d + 3 < lim.depth`, `hvW` (header words `≤ word`), `hW` (`space + 16 (2 nb + m + 8) ≤ word`);
  rule data: `hR : ∀ τ < m, ∀ ρ < off (τ+1) - off τ, ρ < nI`, `hS : ∀ i < nI, Src + i < lim.space`,
  `hKeep : ∀ i < nI, Sr2lnkrtTuKeep PB D A n B0 LayK (Src + i) 1`, source cells in the START memory
  `hSrcO : ∀ i < nI, Src + i < B0 ∨ E ≤ Src + i`, `hμ0 : ∀ i < nI, μ0 (Src + i) = y i`, `hyW`, `hMW : (M : ℤ) ≤ word`, `hM : ∀ i < nI, Src + i + 1 ≤ M`, `hnIM : nI ≤ M`.
  Cells: `sr2lnkrtTuAsG2_val1` : `BqSVal off 1 1 (fun _ ρ _ => V ρ) i = V i` for `i < nI` with monotone `off`, `off 0 = 0`, `off 1 = nI` (use `V := y` for cp, `V ρ := if ρ < nC then y ρ else 0` for cz; then `m = 1, dv = 1, n = nI`).
* **`sr2lnkrtTuAsG2_cz`** (PH', LOFF, LVAL): same, with `Pr ... (BqE LayK (CzE LayK Src nC))`, value `if ρ < nC then y ρ else 0`, time `BqT LayK nb m 200`;
  source hypotheses only for `i < nC`; extra `hnI : nI ≤ M`, `hnC : nC ≤ M`. 
* **`sr2lnkrtTuAsG2_hd`** (header store; in `ModSr2LayNestedKindRamTuAsG2b`): stage record `⟨p, A, hd.length, B0, [], fun i => hd.getD i 0, XfT hd.length (HdT hd)⟩`.
* **`sr2lnkrtTuAsG2_rz`** (RPB zero fill): record `⟨p, A, n, B0, [], fun _ => 0, XfT n 10⟩`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Program record of a stage `p = StBody fp hl` with body expression `e`. -/
def sr2lnkrtTuAsG2Pr (P : Program) (D hl p : ℕ) (e : Sr2lnkrexE) : Prop :=
  ∃ fp q iDiv iPow iLog, P[p]? = some (sr2lake3sStBody fp hl) ∧ P[fp]? = some (sr2lake3FillBody q) ∧
    P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧
    P[iDiv]? = some srDivNatBody ∧ P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧
    3 + sr2lnkrexDep e ≤ D

/-- Common ranges and disjointness of a header-at-`B0` stage. -/
theorem sr2lnkrtTuAsG2_common {lim : Limits} {PB D B0 E A n : ℕ} {hv : List ℕ} {done : List Sr2lnkrtTuChATab}
    {val : ℕ → ℕ} {p T : ℕ} (hEPB : E ≤ PB) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlen : hv.length = sr2lnkrtTuLayK) (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word) :
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs A n B0 PB hv) ∧ (B0 ≤ A ∧ A + n ≤ E) ∧
      (B0 ≤ B0 ∧ B0 + hv.length ≤ E) ∧
      (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, n, B0, hv, val, T⟩ t) := by
  refine ⟨sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW,
    ⟨by omega, hA.2⟩, ⟨le_rfl, by omega⟩, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hdone t ht
  simp only [Sr2lnkrtTuChACDisj]
  exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

set_option maxHeartbeats 8000000 in
/-- **The copy stage** (EI, ED). -/
theorem sr2lnkrtTuAsG2_cp {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {p A n offA m dv nb Src nI M sSrc : ℕ} {off offv y : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p
      (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK sSrc)))
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hmem : (offA, m + 1, offv) ∈ done) (hoffv : ∀ c ≤ m, offv c = off c)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nI, Src + i < lim.space)
    (hKeep : ∀ i < nI, Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK (Src + i) 1)
    (hSrcO : ∀ i < nI, Src + i < B0 ∨ E ≤ Src + i) (hμ0 : ∀ i < nI, μ0 (Src + i) = y i)
    (hyW : ∀ i, (y i : ℤ) ≤ lim.word) (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < nI, Src + i + 1 ≤ M) (hnIM : nI ≤ M)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA m dv sSrc = Src) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, sr2lnkrtTuHvL h offA m dv, sr2lnkrtTuBqSVal off m dv (fun _ ρ _ => y ρ),
        sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 100)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h offA m dv
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h offA m dv).length, (((sr2lnkrtTuHvL h offA m dv).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h offA m dv s hs]; exact hvW s hs
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sr2lnkrtTuAsG2_common (done := done) (val := sr2lnkrtTuBqSVal off m dv (fun _ ρ _ => y ρ))
    (p := p) (T := sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 100))
    hEPB hsp hsw hlen hA hdone hvW'
  obtain ⟨o1, o2, o3⟩ := hdone _ hmem
  dsimp only at o1 o2 o3
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, hs1, hs2, hs3, hs4⟩
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  have hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ) := fun c hc => by
    rw [← hoffv c hc]; exact hh _ hmem c (by show c < m + 1; omega)
  have hμ : ∀ i < nI, μ (Src + i) = y i := fun i hi => by
    rw [hx _ (by have := (hKeep i hi).1; unfold sr2lnkrtTuXzO; omega) (by have := hSrcO i hi; omega)]
    exact hμ0 i hi
  exact sr2lnkrtTuTlCp_meets (lim := lim) (P := P) (p := p) (d := d + 1) (fp := fp) (q := q) (D := D) C
    (H := B0) (off := off) ⟨le_rfl, by omega⟩ ⟨by omega, hA.2⟩ (Or.inl hA.1) (by rw [hlen]; exact hp) hfp
    hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw
    (by omega) hvW hOffμ ⟨by omega, by omega⟩ (Or.inr (by omega)) (by omega) hW hR hS hKeep hμ hyW hMW hM hnIM hsS hvS

set_option maxHeartbeats 8000000 in
/-- **The zero-padded copy stage** (PH', LOFF, LVAL). -/
theorem sr2lnkrtTuAsG2_cz {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {p A n offA m dv nb Src nC nI M sSrc sNC : ℕ} {off offv y : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p
      (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK sSrc sNC)))
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hmem : (offA, m + 1, offv) ∈ done) (hoffv : ∀ c ≤ m, offv c = off c)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv1 : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ < nI)
    (hS : ∀ i < nC, Src + i < lim.space)
    (hKeep : ∀ i < nC, Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK (Src + i) 1)
    (hSrcO : ∀ i < nC, Src + i < B0 ∨ E ≤ Src + i) (hμ0 : ∀ i < nC, μ0 (Src + i) = y i)
    (hyW : ∀ i, (y i : ℤ) ≤ lim.word) (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < nC, Src + i + 1 ≤ M) (hnI : nI ≤ M) (hnC : nC ≤ M)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA m dv sSrc = Src)
    (hsN : sNC < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h offA m dv sNC = nC) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, sr2lnkrtTuHvL h offA m dv,
        sr2lnkrtTuBqSVal off m dv (fun _ ρ _ => if ρ < nC then y ρ else 0),
        sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 200)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h offA m dv
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h offA m dv).length, (((sr2lnkrtTuHvL h offA m dv).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h offA m dv s hs]; exact hvW s hs
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sr2lnkrtTuAsG2_common (done := done)
    (val := sr2lnkrtTuBqSVal off m dv (fun _ ρ _ => if ρ < nC then y ρ else 0))
    (p := p) (T := sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m 200))
    hEPB hsp hsw hlen hA hdone hvW'
  obtain ⟨o1, o2, o3⟩ := hdone _ hmem
  dsimp only at o1 o2 o3
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, hs1, hs2, hs3, hs4⟩
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  have hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ) := fun c hc => by
    rw [← hoffv c hc]; exact hh _ hmem c (by show c < m + 1; omega)
  have hμ : ∀ i < nC, μ (Src + i) = y i := fun i hi => by
    rw [hx _ (by have := (hKeep i hi).1; unfold sr2lnkrtTuXzO; omega) (by have := hSrcO i hi; omega)]
    exact hμ0 i hi
  exact sr2lnkrtTuTlCz_meets (lim := lim) (P := P) (p := p) (d := d + 1) (fp := fp) (q := q) (D := D) C
    (H := B0) (off := off) ⟨le_rfl, by omega⟩ ⟨by omega, hA.2⟩ (Or.inl hA.1) (by rw [hlen]; exact hp) hfp
    hq hdiv hpow hlog hmono h0 hn hnb hdv1 hdvn hm hD hsp hsw
    (by omega) hvW hOffμ ⟨by omega, by omega⟩ (Or.inr (by omega)) (by omega) hW hR hS hKeep hμ hyW hMW hM hnI hnC hsS hvS hsN hvN

/-- Table cells of a one-block stage (`m = 1`, `dv = 1`, `off = [0, nI]`): the table value. -/
theorem sr2lnkrtTuAsG2_val1 {off : ℕ → ℕ} {nI i : ℕ} (hmono : Monotone off) (h0 : off 0 = 0) (h1 : off 1 = nI)
    (hi : i < nI) (V : ℕ → ℕ) :
    sr2lnkrtTuBqSVal off 1 1 (fun _ ρ _ => V ρ) i = V i := by
  have e := sr2lnkrtTuBqS_val (off := off) hmono (m := 1) (dv := 1) (τ := 0) (ρ := i) (f := 0)
    (by omega) (by rw [h0, show (0 : ℕ) + 1 = 1 from rfl, h1]; omega) (by omega)
    (fun _ ρ _ => V ρ)
  rwa [h0, Nat.zero_add, Nat.mul_one, Nat.add_zero] at e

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
# Nested kind RAM, wTups tail: Stuff lemmas of group G2, header store and RPB zero fill (`ModSr2LayNestedKindRamTuAsG2b`)

Prefix `sr2lnkrtTuAsG2`. Both stages have no header (`hv = []`, `H = B0`), so `KPost` reduces to
`r = 0 ∧ cells ∧ True ∧ frame outside the table`.
* **`sr2lnkrtTuAsG2_hd`**: record `⟨p, A, hd.length, B0, [], fun i => hd.getD i 0, XfT hd.length (HdT hd)⟩`; hypotheses: `hp : P[p]? = some (FillBody q)`,
  `hq : P[q]? = some (Body 3 1 iDiv iPow iLog (HdE 0 hd))`, helpers, `hD`, `hAr : B0 ≤ A ∧ A + hd.length ≤ E`, `hdone`
  (`∀ t ∈ done, B0 + LayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + hd.length ≤ t.1)`), `hEPB : E ≤ PB`, `hsp hsw`, `hd : d + 2 < lim.depth`,
  `hW : ∀ a ∈ hd, (a : ℤ) ≤ lim.word`, `hsE : PB ≤ lim.space`-free (from `hsp`).
* **`sr2lnkrtTuAsG2_rz`**: record `⟨p, A, n, B0, [], fun _ => 0, XfT n 10⟩`, `hq : ... (.c 0)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsG2_nil_args (A n H PB : ℕ) :
    sr2lake3sStArgs A n H PB [] = [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] := by
  simp [sr2lake3sStArgs]

theorem sr2lnkrtTuAsG2_nil {lim : Limits} {PB D B0 E A n : ℕ} {done : List Sr2lnkrtTuChATab}
    {val : ℕ → ℕ} {p T : ℕ} (hEPB : E ≤ PB) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hA : B0 ≤ A ∧ A + n ≤ E)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs A n B0 PB []) ∧ (B0 ≤ A ∧ A + n ≤ E) ∧
      (B0 ≤ B0 ∧ B0 + ([] : List ℕ).length ≤ E) ∧
      (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, n, B0, [], val, T⟩ t) := by
  refine ⟨sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega)
    (by intro s hs; simp at hs), hA, ⟨le_rfl, by simp; omega⟩, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hdone t ht
  simp only [Sr2lnkrtTuChACDisj]
  exact ⟨Or.inr (by simp; omega), h3, Or.inl (by omega)⟩


set_option maxHeartbeats 4000000 in
/-- **The RPB zero fill stage.** -/
theorem sr2lnkrtTuAsG2_rz {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {p q iDiv iPow iLog A n : ℕ} {done : List Sr2lnkrtTuChATab}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hEPB : E ≤ PB) (hAr : B0 ≤ A ∧ A + n ≤ E)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, [], fun _ => 0, sr2lnkrtTuXfT n 10⟩ done := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sr2lnkrtTuAsG2_nil (done := done) (val := fun _ => 0) (p := p)
    (T := sr2lnkrtTuXfT n 10) hEPB hsp hsw hAr hdone
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, hs1, hs2, hs3, hs4⟩
  have := sr2lnkrtTuTlRz_meets (lim := lim) (P := P) (p := p) (d := d + 1) (q := q) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) (D := D) hp hq hdiv hpow hlog (μ := μ) (A := A) (n := n) (H := B0) (PB := PB)
    (Or.inl (by omega)) (by omega) hD hsp hsw (by omega)
  rw [sr2lnkrtTuAsG2_nil_args]
  refine Meets.mono this le_rfl ?_
  rintro r μ' ⟨h1, h2, h3⟩
  refine ⟨h1, fun i hi => by simpa using h2 i hi, by simp, fun x hx1 _ hx2 => h3 x hx1 hx2⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the runtime-constant SLOT TABLE (`ModSr2LayNestedKindRamTuAsTD4`)

Prefix `sr2lnkrtTuAsTD4`. Agent TDL, 2026-12-23. **SINGLE SOURCE OF TRUTH for the extra header slots. Add names HERE only.**

## Interface (applied in `ModSr2LayNestedKindRamTuLay`)
* `sr2lnkrtTuLayK = 99 = 35 + 64`; `Sr2lnkrtTuHv.ex : ℕ → ℕ := fun _ => 0` (new LAST field; every old construction `where`/`with` still works);
  `sr2lnkrtTuHvf h off m dv (35 + i) = h.ex i` for `i < 64` (0 above), `sr2lnkrtTuHvL` has length 99.
  Lemmas: `sr2lnkrtTuSlEx i = 35 + i`, `sr2lnkrtTuHvf_ex`, `sr2lnkrtTuHvL_ex` (getD), `sr2lnkrtTuHvL_len`, `_getD`, `_fun` (unchanged statements).
* A body reads extra slot `i` as `.v (3 + sr2lnkrtTuSlEx i)` = `sr2lnkrtTuAsTD4V i`, rule `Sr2lnkrexG.vat` (needs `hv (35+i) ≤ W`, the existing `hhdr`).
* `sr2lnkrtTuLayK0 = 35` is the number of old slots, `sr2lnkrtTuLayExN = 64`.

## The table (slot `i` = header slot `35 + i`; `M = 41` used, 23 reserved)
Legend: SRC = runtime source. P = closed arithmetic in the param block / csr counts / `lim` (prologue `set`); E = read from the Ed post cells
(`nE = M[EDG]`, `nT = M[M[EDG-1]]`, `CLS = M[EDG-1]`; `EDG = lim - bnd_ed`); S = earlier stage output cell (`OW[nT]` ...); L = layout address = `B0 + (sum of lengths)`, `B0 = TUP + 1 + 16 nT`,
lengths polynomial in the sizes (`sr2lnkrtTuLay*`; beyond `LayEnd` the bump allocation of the tail regions, computed by the prologue after `nT nE totW totN totJ` are known).
`.c X` used in: file / constructor.

| i | name | meaning, value (lab/instance function) | used in (`.c X`) | SRC |
|---|------|------------------------------------------|------------------|-----|
| 0 | `N`    | the position-count bound `N` of the block-decode `lett` (the `N` of `ChACrB/CnB/CjB`, `TlSgB`, `TlErB`, `TlEnB`) | ChACr, TlSg, TlEr | P (closed arithmetic; same value as the front-stage `N` arg) |
| 1 | `nE`   | number of edges `\|sr2lcEdges\|` | front bodies (via call arg), Sg/Ed | E `M[EDG]` |
| 2 | `EDG`  | base of the wEdges output (`EDGE`, = `lim - bnd_ed`) | `.c` of edge-table base in Ed/Eg/Er bodies | P (`lim`, `bnd_ed`) |
| 3 | `CLS`  | class table base `= M[EDG-1]` | front stages reading CLS | E |
| 4 | `nI`   | `numI` (labels per tuple) | TlNlE `.c nI`, TlItE `.c nI` | P (csr count `numI`) |
| 5 | `nG`   | `Λ.G`-type group count of the SIG/TT stages | TlSg `.c nG`, TlTT `.c nG` | P (param block `G`) |
| 6 | `Cr`   | base of the CR column | TlTT `.c Cr` | L (`LayCr`, tail region) |
| 7 | `Cj`   | base of the CJ column | TlTT `.c Cj` | L |
| 8 | `Oj`   | base of `OJ` (`sr2lnkrtTuLayOJ`) | TlTT `.c Oj` | L |
| 9 | `Sb`   | base of the SB table | TlTT `.c Sb` | L |
| 10 | `JB`  | base of `JOF` (`sr2lnkrtTuLayJOF`) | TlTT `.c JB` | L |
| 11 | `SG`  | base of the SIG table | TlTT `.c SG` | L |
| 12 | `pIn` | TT value "inside" (param pointer `pIn`) | TlTT `.c pIn` | P (closed, from `np`) |
| 13 | `pOut`| TT value "outside" (`np - 1`) | TlTT `.c pOut` | P |
| 14 | `Tt`  | base of the TT table | TlST `.c Tt` | L |
| 15 | `nJ`  | row width of TT-derived table in `TlSTE` | TlST `.c nJ`, TlEn `.c nJ` | P (closed) |
| 16 | `SrcEI` | source base of the `Cp` stage EI | TlCp `.c Src` | L |
| 17 | `SrcED` | source base of the `Cp` stage ED | TlCp | L |
| 18 | `SrcPH` | source base of the `Cz` stage PH' | TlCz `.c Src` | L |
| 19 | `SrcLO` | source base of `Cz` LOFF | TlCz | L |
| 20 | `SrcLV` | source base of `Cz` LVAL | TlCz | L |
| 21 | `nCPH`  | count `nC` of Cz PH' | TlCz `.c nC` | P/E |
| 22 | `nCLO`  | count `nC` of Cz LOFF | TlCz | P/E |
| 23 | `nCLV`  | count `nC` of Cz LVAL | TlCz | P/E |
| 24 | `DD`  | divisor of the SIG body | TlSg `.c DD` | P |
| 25 | `PSc` | the multiplier `c` of the PS stage (`i * c`) | TlPs, AsHTS.ps | P |
| 26 | `VOF` | base of the VOF table | TlItE2 `.c VOF` | L (`LayVOF`) |
| 27 | `RCL` | base of the RCL table | TlItE3 `.c RCL` | L (`LayRCL`) |
| 28 | `PH`  | base of PH' | TlItE3 `.c PH` | L |
| 29 | `nP`  | `np` (param block length) | TlEnB `.c nP` | P |
| 30 | `TabB`  | base of the memory copy of `Tab` | `.tab Tab` of the Fx/Bx bodies (if not uniform, see below) | Hd/Cp stage |
| 31 | `MetaB` | `Meta` | same | same |
| 32 | `WFB` | `WF` | same | same |
| 33 | `WOB` | `WO` | same | same |
| 34 | `HYB` | `HY` (TlEg, NxEb) | same | same |
| 35 | `FTlB`| `FTl` (DpIE) | same | same |
| 36 | `OTlB`| `OTl` | same | same |
| 37 | `LamB`| `Lam` (ChB1 `.tab Lam`) | same | same |
| 38 | `HDB` | base of the `hdl` list of the `Hd` stages | TlHd | same |
| 39 | `Wn`  | NOT NEEDED: equals header slot `nW` (`3 + SlnW`) | Wb6/Nb6/NxW `.c Wn` | existing slot |
| 40 | `Ow`  | NOT NEEDED: equals header slot `O` (`3 + SlO`) | TlTT `.c Ow` | existing slot |
| 41.. 63 | reserved | | | |

Values that EQUAL an existing header slot and need NO extra slot: `Cb` (hdr `Cb` slot 27, TlNl/TlTT `.c Cb`), `Ow` (hdr `O`), `Wn` (hdr `nW`), `REP`, `EDGE` is a hdr slot too (22; it equals `EDG`, so extra `EDG` slot 2 is only a convenience).
(Indices 39, 40 are kept as unused placeholders: do not reuse.)

## Open items (NOT decidable by reading the stage bodies)
1. LIST constants (`Tab Meta WF WO HY FTl OTl Lam hdl`): if they depend only on `η` (family structure) and not on `(N, es, inst)` they may stay as `.tab` literals (uniform program);
   if they depend on `t, G, Kc, ks` they must be runtime tables (slots 30..38 = bases; `.tab L e` -> `.ld (.add (.v (3+35+i)) e)`, tables filled by a `Cp`-style stage). Owners of the radial/family tables must decide: `sr2lnkrtEdStTxE`-family (`Tab Meta WF WO HY`) are shared with the Ed package.
2. The `e2 e3` of `TS.itm` and the `e` of `TS.ed` (TlEg/TlEd/TlEr bodies) contain further `.c`s not yet listed (EG/ER/EN/EC stages: `TlEg` takes `HY`, `TlEr` takes `N`, `TlEn` `N nP nJ`): covered by slots 0, 15, 29, 34 above; any new one: append at 41+.
3. `mo, sW, sE, sPl, sFR` of `AsQFB` are SLOT INDICES / the Ed-param offset (closed constant of `η`), not instance values: no slot.
4. Exact `L`-sources of slots 6..11, 16..20, 26..28 are the bump-allocated tail regions: TD3 (prologue) computes them; names/indices here are fixed.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Body expression reading extra slot `i`. -/
def sr2lnkrtTuAsTD4V (i : ℕ) : Sr2lnkrexE := .v (3 + sr2lnkrtTuSlEx i)

abbrev sr2lnkrtTuAsTD4_N : ℕ := 0
abbrev sr2lnkrtTuAsTD4_nE : ℕ := 1
abbrev sr2lnkrtTuAsTD4_EDG : ℕ := 2
abbrev sr2lnkrtTuAsTD4_CLS : ℕ := 3
abbrev sr2lnkrtTuAsTD4_nI : ℕ := 4
abbrev sr2lnkrtTuAsTD4_nG : ℕ := 5
abbrev sr2lnkrtTuAsTD4_Cr : ℕ := 6
abbrev sr2lnkrtTuAsTD4_Cj : ℕ := 7
abbrev sr2lnkrtTuAsTD4_Oj : ℕ := 8
abbrev sr2lnkrtTuAsTD4_Sb : ℕ := 9
abbrev sr2lnkrtTuAsTD4_JB : ℕ := 10
abbrev sr2lnkrtTuAsTD4_SG : ℕ := 11
abbrev sr2lnkrtTuAsTD4_pIn : ℕ := 12
abbrev sr2lnkrtTuAsTD4_pOut : ℕ := 13
abbrev sr2lnkrtTuAsTD4_Tt : ℕ := 14
abbrev sr2lnkrtTuAsTD4_nJ : ℕ := 15
abbrev sr2lnkrtTuAsTD4_SrcEI : ℕ := 16
abbrev sr2lnkrtTuAsTD4_SrcED : ℕ := 17
abbrev sr2lnkrtTuAsTD4_SrcPH : ℕ := 18
abbrev sr2lnkrtTuAsTD4_SrcLO : ℕ := 19
abbrev sr2lnkrtTuAsTD4_SrcLV : ℕ := 20
abbrev sr2lnkrtTuAsTD4_nCPH : ℕ := 21
abbrev sr2lnkrtTuAsTD4_nCLO : ℕ := 22
abbrev sr2lnkrtTuAsTD4_nCLV : ℕ := 23
abbrev sr2lnkrtTuAsTD4_DD : ℕ := 24
abbrev sr2lnkrtTuAsTD4_PSc : ℕ := 25
abbrev sr2lnkrtTuAsTD4_VOF : ℕ := 26
abbrev sr2lnkrtTuAsTD4_RCL : ℕ := 27
abbrev sr2lnkrtTuAsTD4_PH : ℕ := 28
abbrev sr2lnkrtTuAsTD4_nP : ℕ := 29
abbrev sr2lnkrtTuAsTD4_TabB : ℕ := 30
abbrev sr2lnkrtTuAsTD4_MetaB : ℕ := 31
abbrev sr2lnkrtTuAsTD4_WFB : ℕ := 32
abbrev sr2lnkrtTuAsTD4_WOB : ℕ := 33
abbrev sr2lnkrtTuAsTD4_HYB : ℕ := 34
abbrev sr2lnkrtTuAsTD4_FTlB : ℕ := 35
abbrev sr2lnkrtTuAsTD4_OTlB : ℕ := 36
abbrev sr2lnkrtTuAsTD4_LamB : ℕ := 37
abbrev sr2lnkrtTuAsTD4_HDB : ℕ := 38

/-- Number of used slots (indices `< sr2lnkrtTuAsTD4_M`; 39, 40 are unused placeholders). -/
abbrev sr2lnkrtTuAsTD4_M : ℕ := 41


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
# Nested kind RAM, wTups front end: the per-tuple counts `cR`, `cJ`, `nLab` (`ModSr2LayNestedKindRamTuNxC`)

Prefix `sr2lnkrtTuNx`.
A tuple is read through any of its edges `x` (`lab.etup x = τ`, the representative `REP[τ]`):
**`sr2lnkrtTuNx_tr_etup`**: `sr2lnktTr … (lab.etup x) = sr2lnktEdgeT … x` for every edge.
* `sr2lnkrtTuNxCrE`: `2^{|S|} · (numR / PV + 1)` (**`Sr2lnkrexG.sr2lnkrtTuNx_cr`**; `S = RS`,
  bridge **`sr2lnkrtTuNx_cR_eq`**);
* `sr2lnkrtTuNxCjE`: `(numJ / nP + 1) · ((nPv / PA + 1) · 2^{|S|})` (**`_cj`**; `S = NS`,
  bridge **`sr2lnkrtTuNx_cJ_eq`**);
* `sr2lnkrtTuNxNlE`: `b ? nInd : 1` (**`_nl`**, bridge **`sr2lnkrtTuNx_nLab_eq`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **`cR`**: `2^{|S|} · (numR / PV + 1)` (levels `lm, lnR, lPV`). -/
def sr2lnkrtTuNxCrE (ℓ lm lnR lPV : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuNxCt ℓ lm eS)
    (mul (pow2 (v ℓ)) (add (sr2lnkrexmLdiv (ℓ + 1) (v lnR) (v lPV)) (c 1)))



/-- Word bound of `cR`/`cJ` (`Cb ≥ |S|`, inputs `≤ X`, divisors in `[1, Y]`). -/
def sr2lnkrtTuNxCB (m Cb X Y : ℕ) : ℕ := 16 * (X + Y + 2) + (X + 1) * ((X + 1) * 2 ^ Cb) +
  2 ^ Cb + Cb + m + 4

/-- Time of `cR`/`cJ`. -/
def sr2lnkrtTuNxCT (m tS Cb X Y : ℕ) : ℕ :=
  sr2lnkrtTuNxCtT m tS + 2 * sr2lnkrexmLdT X Y + 30 * Cb + 400

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The `cR` rule.** -/
theorem sr2lnkrtTuNx_cr {env : List ℕ} {ℓ lm lnR lPV m numR PV tS Cb X Y : ℕ}
    {eS : ℕ → ℕ → Sr2lnkrexE} (s : ℕ → Bool) (hℓ : env.length = ℓ) (hlm : lm < ℓ)
    (hlR : lnR < ℓ) (hlP : lPV < ℓ) (vm : env.getD lm 0 = m) (vR : env.getD lnR 0 = numR)
    (vP : env.getD lPV 0 = PV)
    (hS : Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if s p then 1 else 0) tS)
    (hCb : ((range m).filter fun p => s p).card ≤ Cb) (hX : numR ≤ X) (hP1 : 1 ≤ PV)
    (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxCB m Cb X Y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxCrE ℓ lm lnR lPV eS) env
      (2 ^ ((range m).filter fun p => s p).card * (numR / PV + 1))
      (sr2lnkrtTuNxCT m tS Cb X Y) := by
  set ct := ((range m).filter fun p => s p).card with hct
  have h2c : 2 ^ ct ≤ 2 ^ Cb := Nat.pow_le_pow_right (by norm_num) hCb
  have hWn : ∀ y : ℕ, y ≤ sr2lnkrtTuNxCB m Cb X Y → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  unfold sr2lnkrtTuNxCB at hWn
  have hq : numR / PV ≤ X := (Nat.div_le_self _ _).trans hX
  have m1 : 2 ^ ct * (numR / PV + 1) ≤ (X + 1) * ((X + 1) * 2 ^ Cb) := by
    have h1 : 2 ^ ct * (numR / PV + 1) ≤ 2 ^ Cb * (X + 1) := Nat.mul_le_mul h2c (by omega)
    have h2 : 2 ^ Cb ≤ (X + 1) * 2 ^ Cb := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (X + 1) * 2 ^ Cb ≤ (X + 1) * ((X + 1) * 2 ^ Cb) := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_comm (2 ^ Cb)] at h1; omega
  have hK1 : 1 ≤ 2 ^ Cb := Nat.one_le_two_pow
  generalize hBB : (X + 1) * ((X + 1) * 2 ^ Cb) = BB at hWn m1
  generalize hKK : 2 ^ Cb = KK at hWn hK1 h2c
  have hm1 : (m : ℤ) + 1 ≤ W := by have := hWn (m + 1) (by omega); exact_mod_cast this
  have g1 := sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) s hℓ hlm vm hm1
    (hS.two hℓ)
  have gc := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [ct]
    (i := 0) (k := ℓ) (y := ct) (by omega) (by simp) rfl (hWn ct (by omega))
  have gd := sr2lnkrtTuNx_dv (S := S) (PB := PB) (D := D) (ν := ν) (z := ct) hℓ hlR hlP vR vP
    hX hP1 hY (hWn _ (by omega))
  have gw := pow2 gc (hWn _ (by omega))
  have g1c := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [ct]) (n := 1)
    (hWn 1 (by omega))
  have ga := add gd g1c (hWn _ (by omega))
  have gm := mul gw ga (hWn _ (by omega))
  refine (lett g1 gm).mono ?_
  unfold sr2lnkrtTuNxCT
  omega



end Sr2lnkrexG

/-! ## Bridges -/

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)





end Lab

end APSPResearch.Modular.SharedRows

end
end

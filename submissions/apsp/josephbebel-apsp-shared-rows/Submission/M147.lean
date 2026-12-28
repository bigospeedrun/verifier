module

public import Submission.M10
public import Submission.M11
public import Submission.M128
public import Submission.M129
public import Submission.M130
public import Submission.M131
public import Submission.M134
public import Submission.M135
public import Submission.M138
public import Submission.M139
public import Submission.M140
public import Submission.M144
public meta import Submission.M3
public import Submission.M35
public import Submission.M72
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
# Dense visible kind RAM: the frame from a stored geometry, setup (`ModSr2LayVisKindDenseRamFw`)

Prefix `sr2lvkdfw`. Generic in the geometry `g : Sr2lvgPar` (dense and projected kinds). The
frame procedure (ModSr2LayVisKindDenseRamFwTop) reads the geometry block `Sr2lkrlParAt` at `PG`
and writes `sr2lvgFrame g ent t π` at `OUT`. Its scratch from `SCR` (`sr2lvkdfwL*`):

    POW = SCR (2Wb+3 words: 2^b) | ID (Wb words: s) | DQ (19, the BIN/ROW/PCL descriptor)
    | DM = DQ+19 (11, the MT descriptor) | PHI = DQ+30 (1 word: 1) | BT = DQ+31 (numR·nP)
    | RT = BT + numR·nP | PT = BT + 2numR·nP | MT = BT + 3numR·nP (SL·nP)
    | MD = MT + SL·nP (numR·numJ) | AB = MD + numR·numJ (2Wb+4 words of point scratch).

This file: the setup procedure `sr2lvkdfwSBody` (power table, identity table, descriptors, `Φ`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Layout -/

/-- The identity table. -/
def sr2lvkdfwID (SCR Wb : ℕ) : ℕ := SCR + (2 * Wb + 3)
/-- The BIN/ROW/PCL descriptor. -/
def sr2lvkdfwDQ (SCR Wb : ℕ) : ℕ := SCR + 3 * Wb + 3
/-- The tables start. -/
def sr2lvkdfwBT (SCR Wb : ℕ) : ℕ := SCR + 3 * Wb + 34
/-- The point scratch. -/
def sr2lvkdfwAB (SCR Wb numR numJ nP SL : ℕ) : ℕ :=
  sr2lvkdfwBT SCR Wb + 3 * (numR * nP) + SL * nP + numR * numJ
/-- The whole scratch extent. -/
def sr2lvkdfwLen (Wb numR numJ nP SL : ℕ) : ℕ :=
  3 * Wb + 34 + 3 * (numR * nP) + SL * nP + numR * numJ + 2 * Wb + 4

/-- An update above a cell does not change it. -/
theorem sr2lvkdfw_upd_lo {f : ℕ → ℤ} {a x : ℕ} {z : ℤ} (h : x < a) :
    Function.update f a z x = f x := Function.update_of_ne (by ram_ne) _ _

/-! ## 2. Setup -/

/-- Args `[PG, PA, numR, numJ, nP, Wb, SCR, SL]`. Locals `8 nK, 9 NF, 10 FF, 11 NO, 12 FO,
13 SFT, 14 SOT, 15 RFT, 16 ROT, 17 junk, 18 ID, 19 DQ, 21 BT, 22 numR·nP, 23 MT, 24 AB`. -/
def sr2lvkdfwSBody (iPow iAllI : ℕ) : Stmt :=
  .set 8 (M (v 0)) ;;
  .set 9 (M (v 0 +' k 1)) ;;
  .set 10 (M (v 0 +' k 2)) ;;
  .set 11 (M (v 0 +' k 3)) ;;
  .set 12 (M (v 0 +' k 4)) ;;
  .set 13 (M (v 0 +' k 5)) ;;
  .set 14 (M (v 0 +' k 6)) ;;
  .set 15 (M (v 0 +' k 7)) ;;
  .set 16 (M (v 0 +' k 8)) ;;
  .set 18 (v 6 +' k 2 *' v 5 +' k 3) ;;
  .set 19 (v 18 +' v 5) ;;
  .set 21 (v 19 +' k 31) ;;
  .set 22 (v 2 *' v 4) ;;
  .set 23 (v 21 +' k 3 *' v 22) ;;
  .set 24 (v 23 +' v 7 *' v 4 +' v 2 *' v 3) ;;
  .call iPow [v 6, k 2 *' v 5 +' k 3] 17 ;;
  .call iAllI [k 1, v 5, v 18, v 5, k 0, k 0, k 0, k 0] 17 ;;
  .store (v 19) (v 4) ;;
  .store (v 19 +' k 1) (v 8) ;;
  .store (v 19 +' k 2) (v 9) ;;
  .store (v 19 +' k 3) (v 10) ;;
  .store (v 19 +' k 4) (v 11) ;;
  .store (v 19 +' k 5) (v 12) ;;
  .store (v 19 +' k 6) (v 9 -' v 10) ;;
  .store (v 19 +' k 7) (v 11 -' v 12) ;;
  .store (v 19 +' k 8) (v 13) ;;
  .store (v 19 +' k 9) (v 14) ;;
  .store (v 19 +' k 10) (v 15) ;;
  .store (v 19 +' k 11) (v 16) ;;
  .store (v 19 +' k 12) (v 6) ;;
  .store (v 19 +' k 13) (v 18) ;;
  .store (v 19 +' k 14) (v 5) ;;
  .store (v 19 +' k 15) (v 24) ;;
  .store (v 19 +' k 16) (v 21) ;;
  .store (v 19 +' k 17) (v 21 +' v 22) ;;
  .store (v 19 +' k 18) (v 21 +' k 2 *' v 22) ;;
  .store (v 19 +' k 19) (v 4) ;;
  .store (v 19 +' k 20) (v 3) ;;
  .store (v 19 +' k 21) (v 7) ;;
  .store (v 19 +' k 22) (v 8) ;;
  .store (v 19 +' k 23) (v 10) ;;
  .store (v 19 +' k 24) (v 12) ;;
  .store (v 19 +' k 25) (v 1) ;;
  .store (v 19 +' k 26) (v 6) ;;
  .store (v 19 +' k 27) (v 5) ;;
  .store (v 19 +' k 28) (v 24) ;;
  .store (v 19 +' k 29) (v 23) ;;
  .store (v 19 +' k 30) (k 1) ;;
  .set 0 (k 0)

/-- Time of the setup. -/
def sr2lvkdfwST (Wb : ℕ) : ℕ := sr2lkrePowT (2 * Wb + 3) + sr2lnkrfAllT 1 Wb 20 + 300

/-- What the setup leaves. -/
def Sr2lvkdfwSet (μ : ℕ → ℤ) (g : Sr2lvgPar) (PA numR numJ nP Wb SCR SL SFT SOT RFT ROT : ℕ) :
    Prop :=
  (∀ b < 2 * Wb + 3, μ (SCR + b) = ((2 ^ b : ℕ) : ℤ)) ∧
  (∀ s < Wb, μ (sr2lvkdfwID SCR Wb + s) = (s : ℤ)) ∧
  Seg μ (sr2lvkdfwDQ SCR Wb) (sr2lvkdfqDesc g nP SFT SOT RFT ROT SCR (sr2lvkdfwID SCR Wb) Wb
    (sr2lvkdfwAB SCR Wb numR numJ nP SL) (sr2lvkdfwBT SCR Wb)
    (sr2lvkdfwBT SCR Wb + numR * nP) (sr2lvkdfwBT SCR Wb + 2 * (numR * nP))) ∧
  Seg μ (sr2lvkdfwDQ SCR Wb + 19) (sr2lvkdfmDesc g nP numJ SL PA SCR Wb
    (sr2lvkdfwAB SCR Wb numR numJ nP SL) (sr2lvkdfwBT SCR Wb + 3 * (numR * nP))) ∧
  μ (sr2lvkdfwDQ SCR Wb + 30) = 1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The setup meets** its contract. -/
theorem sr2lvkdfwS_meets {lim : Limits} {P : Program} {p d iPow iAllI iRowI iFi : ℕ}
    (hp : P[p]? = some (sr2lvkdfwSBody iPow iAllI)) (hpow : P[iPow]? = some sr2lkrePowBody)
    (hall : P[iAllI]? = some (sr2lnkrfAllBody iRowI))
    (hrow : P[iRowI]? = some (sr2lnkrfRowBody iFi)) (hfi : P[iFi]? = some sr2lvkdfiBody)
    (hd : d + 4 < lim.depth) {μ : ℕ → ℤ} {g : Sr2lvgPar}
    {PG PA numR numJ nP Wb SCR SL SFT SOT RFT ROT : ℕ}
    (h0 : μ PG = (g.nK : ℤ)) (h1 : μ (PG + 1) = (g.NF : ℤ)) (h2 : μ (PG + 2) = (g.FF : ℤ))
    (h3 : μ (PG + 3) = (g.NO : ℤ)) (h4 : μ (PG + 4) = (g.FO : ℤ))
    (h5 : μ (PG + 5) = (SFT : ℤ)) (h6 : μ (PG + 6) = (SOT : ℤ)) (h7 : μ (PG + 7) = (RFT : ℤ))
    (h8 : μ (PG + 8) = (ROT : ℤ))
    (hFF : g.FF ≤ g.NF) (hFO : g.FO ≤ g.NO) (hwb : g.nK + g.NF + g.NO ≤ Wb)
    (hT : SFT ≤ lim.space ∧ SOT ≤ lim.space ∧ RFT ≤ lim.space ∧ ROT ≤ lim.space)
    (hPA : PA ≤ lim.space) (hPG : PG + 9 ≤ lim.space)
    (hv : numJ ≤ lim.space ∧ nP ≤ lim.space ∧ SL ≤ lim.space)
    (hsp : SCR + sr2lvkdfwLen Wb numR numJ nP SL ≤ lim.space)
    (hw : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(PG : ℤ), (PA : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ), (SCR : ℤ),
        (SL : ℤ)] μ (sr2lvkdfwST Wb)
      fun _ μ' => Sr2lvkdfwSet μ' g PA numR numJ nP Wb SCR SL SFT SOT RFT ROT ∧
        ∀ a < SCR, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdfwSBody sr2lvkdfwST
  unfold sr2lvkdfwLen at hsp
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT
  obtain ⟨hv1, hv2, hv3⟩ := hv
  have hv1z : (numJ : ℤ) ≤ lim.space := by exact_mod_cast hv1
  have hv2z : (nP : ℤ) ≤ lim.space := by exact_mod_cast hv2
  have hv3z : (SL : ℤ) ≤ lim.space := by exact_mod_cast hv3
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  obtain ⟨nRP, hnRP⟩ : ∃ x, x = numR * nP := ⟨_, rfl⟩
  obtain ⟨nSL, hnSL⟩ : ∃ x, x = SL * nP := ⟨_, rfl⟩
  obtain ⟨nRJ, hnRJ⟩ : ∃ x, x = numR * numJ := ⟨_, rfl⟩
  rw [← hnRP, ← hnSL, ← hnRJ] at hsp
  obtain ⟨ID, hID⟩ : ∃ x, x = sr2lvkdfwID SCR Wb := ⟨_, rfl⟩
  obtain ⟨DQ, hDQ⟩ : ∃ x, x = sr2lvkdfwDQ SCR Wb := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ x, x = sr2lvkdfwBT SCR Wb := ⟨_, rfl⟩
  obtain ⟨AB, hAB⟩ : ∃ x, x = sr2lvkdfwAB SCR Wb numR numJ nP SL := ⟨_, rfl⟩
  have eID : ID = SCR + (2 * Wb + 3) := hID
  have eDQ : DQ = ID + Wb := by rw [hDQ, eID]; unfold sr2lvkdfwDQ; omega
  have eBT : BT = DQ + 31 := by rw [hBT, hDQ]; unfold sr2lvkdfwBT sr2lvkdfwDQ; omega
  have eAB : AB = BT + 3 * nRP + nSL + nRJ := by
    rw [hAB, hBT, hnRP, hnSL, hnRJ]; rfl

  have hIDz : (ID : ℤ) = SCR + 2 * Wb + 3 := by rw [eID]; push_cast; ring
  have hDQz : (DQ : ℤ) = ID + Wb := by rw [eDQ]; push_cast; ring
  have hBTz : (BT : ℤ) = DQ + 31 := by rw [eBT]; push_cast; ring
  have hRPz : ((numR : ℤ) * nP) = (nRP : ℤ) := by rw [hnRP]; push_cast; ring
  have hSLz : ((SL : ℤ) * nP) = (nSL : ℤ) := by rw [hnSL]; push_cast; ring
  have hRJz : ((numR : ℤ) * numJ) = (nRJ : ℤ) := by rw [hnRJ]; push_cast; ring
  obtain ⟨MT, hMT⟩ : ∃ x, x = BT + 3 * nRP := ⟨_, rfl⟩
  have hMTz : (MT : ℤ) = BT + 3 * nRP := by rw [hMT]; push_cast; ring
  have hABz : (AB : ℤ) = MT + nSL + nRJ := by rw [eAB, hMT]; push_cast; ring
  have hspz : ((SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 ≤ lim.space by omega)
  push_cast at hspz
  have hnK : g.nK ≤ Wb := by omega
  have hNF : g.NF ≤ Wb := by omega
  have hNO : g.NO ≤ Wb := by omega
  have l0 : μ ((PG : ℤ)).toNat = (g.nK : ℤ) := by simpa using h0
  have l1 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 1) (b := PG + 1) (by push_cast; ring) h1
  have l2 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 2) (b := PG + 2) (by push_cast; ring) h2
  have l3 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 3) (b := PG + 3) (by push_cast; ring) h3
  have l4 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 4) (b := PG + 4) (by push_cast; ring) h4
  have l5 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 5) (b := PG + 5) (by push_cast; ring) h5
  have l6 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 6) (b := PG + 6) (by push_cast; ring) h6
  have l7 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 7) (b := PG + 7) (by push_cast; ring) h7
  have l8 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 8) (b := PG + 8) (by push_cast; ring) h8
  ram_light_begin
  ram_light_set (g.nK : ℤ) using l0
  ram_light_set (g.NF : ℤ) using l1
  ram_light_set (g.FF : ℤ) using l2
  ram_light_set (g.NO : ℤ) using l3
  ram_light_set (g.FO : ℤ) using l4
  ram_light_set (SFT : ℤ) using l5
  ram_light_set (SOT : ℤ) using l6
  ram_light_set (RFT : ℤ) using l7
  ram_light_set (ROT : ℤ) using l8
  ram_light_set (ID : ℤ) using hIDz
  ram_light_set (DQ : ℤ) using hDQz
  ram_light_set (BT : ℤ) using hBTz
  ram_light_set (nRP : ℤ) using hRPz
  ram_light_set (MT : ℤ) using hMTz
  ram_light_set (AB : ℤ) using hSLz, hRJz, hABz
  -- the power table
  have hPow := sr2lkrePow_meets (lim := lim) (d := d + 1) (μ := μ) hpow (POW := SCR)
    (n := 2 * Wb + 3) (by omega) hw
  ram_light_call hPow with r1 μ1 ⟨-, hP1, hP2⟩
  -- the identity table
  have hI := sr2lnkrfAll_meets (lim := lim) (P := P) (pA := iAllI) (pR := iRowI) (q := iFi)
    (dp := d + 1) (m := 1) (T := fun _ => ID) (nV := 1) (nA := Wb) (SCR := DQ)
    (f := fun _ _ a => (a : ℤ)) (μ0 := μ1) (x0 := (ID : ℤ)) (x1 := (Wb : ℤ)) (x2 := 0)
    (x3 := 0) (x4 := 0) (x5 := 0) (bq := 20) hall hrow (fun _ _ => by omega)
    (fun k hk k' hk' hne => by omega)
    (sr2lvkdfi_hq (lim := lim) (dp := d + 1) hfi (by omega) (by omega) (by linarith))
    (by omega) (by linarith) (by push_cast; linarith)
  ram_light_call hI with r2 μ2 ⟨hI1, hI2⟩
  have hIDv : ∀ s < Wb, μ2 (ID + s) = (s : ℤ) := fun s hs => by
    have := hI1 0 (by norm_num) 0 (by norm_num) s hs (by omega)
    simpa using this
  have hkeep2 : ∀ a < DQ, (a < ID ∨ ID + Wb ≤ a) → μ2 a = μ1 a := fun a ha hout =>
    hI2 a ha fun k hk => by simpa using hout
  -- the descriptors
  have hSFTz : (SFT : ℤ) ≤ lim.space := by exact_mod_cast hT1
  have hSOTz : (SOT : ℤ) ≤ lim.space := by exact_mod_cast hT2
  have hRFTz : (RFT : ℤ) ≤ lim.space := by exact_mod_cast hT3
  have hROTz : (ROT : ℤ) ≤ lim.space := by exact_mod_cast hT4
  have hPAz : (PA : ℤ) ≤ lim.space := by exact_mod_cast hPA
  have hWbz : (Wb : ℤ) ≤ lim.space := by linarith
  have hnKz : (g.nK : ℤ) ≤ Wb := by exact_mod_cast hnK
  have hNFz : (g.NF : ℤ) ≤ Wb := by exact_mod_cast hNF
  have hNOz : (g.NO : ℤ) ≤ Wb := by exact_mod_cast hNO
  have hFFz : (g.FF : ℤ) ≤ g.NF := by exact_mod_cast hFF
  have hFOz : (g.FO : ℤ) ≤ g.NO := by exact_mod_cast hFO
  have hRPs : (nRP : ℤ) ≤ lim.space := by linarith
  ram_light_store (DQ + 0) (nP : ℤ)
  ram_light_store (DQ + 1) (g.nK : ℤ)
  ram_light_store (DQ + 2) (g.NF : ℤ)
  ram_light_store (DQ + 3) (g.FF : ℤ)
  ram_light_store (DQ + 4) (g.NO : ℤ)
  ram_light_store (DQ + 5) (g.FO : ℤ)
  ram_light_store (DQ + 6) ((g.NF : ℤ) - g.FF)
  ram_light_store (DQ + 7) ((g.NO : ℤ) - g.FO)
  ram_light_store (DQ + 8) (SFT : ℤ)
  ram_light_store (DQ + 9) (SOT : ℤ)
  ram_light_store (DQ + 10) (RFT : ℤ)
  ram_light_store (DQ + 11) (ROT : ℤ)
  ram_light_store (DQ + 12) (SCR : ℤ)
  ram_light_store (DQ + 13) (ID : ℤ)
  ram_light_store (DQ + 14) (Wb : ℤ)
  ram_light_store (DQ + 15) (AB : ℤ)
  ram_light_store (DQ + 16) (BT : ℤ)
  ram_light_store (DQ + 17) ((BT : ℤ) + nRP)
  ram_light_store (DQ + 18) ((BT : ℤ) + 2 * nRP)
  ram_light_store (DQ + 19) (nP : ℤ)
  ram_light_store (DQ + 20) (numJ : ℤ)
  ram_light_store (DQ + 21) (SL : ℤ)
  ram_light_store (DQ + 22) (g.nK : ℤ)
  ram_light_store (DQ + 23) (g.FF : ℤ)
  ram_light_store (DQ + 24) (g.FO : ℤ)
  ram_light_store (DQ + 25) (PA : ℤ)
  ram_light_store (DQ + 26) (SCR : ℤ)
  ram_light_store (DQ + 27) (Wb : ℤ)
  ram_light_store (DQ + 28) (AB : ℤ)
  ram_light_store (DQ + 29) (MT : ℤ)
  ram_light_store (DQ + 30) (1 : ℤ)
  ram_light_set (0 : ℤ)
  have hMF : ((g.NF - g.FF : ℕ) : ℤ) = (g.NF : ℤ) - g.FF := Nat.cast_sub hFF
  have hMO : ((g.NO - g.FO : ℕ) : ℤ) = (g.NO : ℤ) - g.FO := Nat.cast_sub hFO
  have hlow : ∀ a < DQ, ∀ μ3 : ℕ → ℤ, (∀ x < DQ, μ3 x = μ2 x) → μ3 a = μ2 a := fun a ha μ3 h => h a ha
  refine ⟨⟨fun b hb => ?_, fun s hs => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩, fun a ha => ?_⟩
  · simp (disch := ram_ne) only [sr2lvkdfw_upd_lo]
    rw [hkeep2 _ (by omega) (Or.inl (by omega))]; exact hP1 b hb
  · rw [← hID]; simp (disch := ram_ne) only [sr2lvkdfw_upd_lo]
    exact hIDv s hs
  · rw [← hDQ]
    simp only [sr2lvkdfqDesc, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update_apply, sr2lvkdfqDesc, Sr2lvgPar.MF, Sr2lvgPar.MO,
      hMF, hMO, ← hID, ← hBT, ← hAB, hnRP] <;> push_cast <;> ring
  · rw [← hDQ]
    simp only [sr2lvkdfmDesc, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update_apply, sr2lvkdfmDesc, ← hAB, ← hBT, hnRP, hMT]
  · rw [← hDQ]; simp [Function.update_apply]
  · simp (disch := ram_ne) only [sr2lvkdfw_upd_lo]
    rw [hkeep2 _ (by omega) (Or.inl (by omega)), hP2 _ (Or.inl ha)]
  ram_time? []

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
# Dense visible kind RAM: the frame tables from a stored geometry (`ModSr2LayVisKindDenseRamFwL`)

Prefix `sr2lvkdfw`. Generic in `g`. After the setup (`sr2lvkdfwS_meets`), the loop procedure
`sr2lvkdfwLBody` (args `[numR, numJ, nP, SL, SCR, Wb]`) runs the three point loops: BIN/ROW/PCL
(`sr2lvkdfq_hq`), MT (`sr2lvkdfm_hq`) and MID (`sr2lvkdfc_hq`), in the layout of
ModSr2LayVisKindDenseRamFw (`BT = sr2lvkdfwBT SCR Wb`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[numR, numJ, nP, SL, SCR, Wb]`. Locals `6 DQ, 7 BT, 8 numR·nP, 9 MT, 10 MD, 11 junk`. -/
def sr2lvkdfwLBody (iAllQ iAllM iAllC : ℕ) : Stmt :=
  .set 6 (v 4 +' k 3 *' v 5 +' k 3) ;;
  .set 7 (v 6 +' k 31) ;;
  .set 8 (v 0 *' v 2) ;;
  .set 9 (v 7 +' k 3 *' v 8) ;;
  .set 10 (v 9 +' v 3 *' v 2) ;;
  .call iAllQ [v 0, v 2, v 6, k 0, k 0, k 0, k 0, k 0] 11 ;;
  .call iAllM [v 3, v 2, v 6 +' k 19, k 0, k 0, k 0, k 0, k 0] 11 ;;
  .call iAllC [v 0, v 1, v 9, v 10, v 1, k 0, k 0, k 0] 11 ;;
  .set 0 (k 0)

/-- Time of the loops. -/
def sr2lvkdfwLT (numR numJ nP SL Wb : ℕ) : ℕ :=
  sr2lnkrfAllT numR nP (sr2lvkdfqT' Wb) + sr2lnkrfAllT SL nP (sr2lvkdfmT Wb) +
    sr2lnkrfAllT numR numJ 20 + 100

/-- What the loops leave: the tables. -/
def Sr2lvkdfwTabs (μ : ℕ → ℤ) (g : Sr2lvgPar) (pa : ℕ → ℕ) (numR numJ nP SL BT : ℕ) : Prop :=
  (∀ v < numR, ∀ a < nP, μ (BT + v * nP + a) = (g.binN v a : ℤ) ∧
    μ (BT + numR * nP + v * nP + a) = (g.rowN v a : ℤ) ∧
    μ (BT + 2 * (numR * nP) + v * nP + a) = ((v * nP + a : ℕ) : ℤ)) ∧
  ∀ v < numR, ∀ j < numJ, μ (BT + 3 * (numR * nP) + SL * nP + v * numJ + j) =
    (g.midN SL (j / nP) (pa j) : ℤ)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The loops meet** their contract. -/
theorem sr2lvkdfwL_meets {lim : Limits} {P : Program}
    {p d iAllQ iRowQ iQ iPt iBits iLow iPass iAllM iRowM iM iAllC iRowC iC : ℕ}
    (hp : P[p]? = some (sr2lvkdfwLBody iAllQ iAllM iAllC))
    (hAQ : P[iAllQ]? = some (sr2lnkrfAllBody iRowQ))
    (hRQ : P[iRowQ]? = some (sr2lnkrfRowBody iQ)) (hQ : P[iQ]? = some (sr2lvkdfqBody iPt))
    (hpt : P[iPt]? = some (sr2lvkdfpBody iBits iLow iPass))
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hps : P[iPass]? = some sr2lkrePassBody)
    (hAM : P[iAllM]? = some (sr2lnkrfAllBody iRowM))
    (hRM : P[iRowM]? = some (sr2lnkrfRowBody iM)) (hM : P[iM]? = some (sr2lvkdfmBody iBits iLow))
    (hAC : P[iAllC]? = some (sr2lnkrfAllBody iRowC))
    (hRC : P[iRowC]? = some (sr2lnkrfRowBody iC)) (hC : P[iC]? = some sr2lvkdfcBody)
    (hd : d + 6 < lim.depth) {μ : ℕ → ℤ} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb Wb SFT SOT RFT ROT SIGT SCR PA numR numJ nP SL : ℕ} {pa : ℕ → ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT SCR)
    (hRd : ∀ μ'' : ℕ → ℤ, (∀ x < sr2lvkdfwBT SCR Wb, μ'' x = μ x) →
      Sr2lvkdfpRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT SCR (sr2lvkdfwID SCR Wb))
    (hset : Sr2lvkdfwSet μ g PA numR numJ nP Wb SCR SL SFT SOT RFT ROT)
    (hpa : ∀ j < numJ, μ (PA + j) = (pa j : ℤ)) (hpaW : ∀ j < numJ, pa j < 2 ^ Wb)
    (hPA : PA + numJ ≤ SCR) (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hP0 : 0 < nP)
    (hSL : SL = numJ / nP + 1)
    (hsp : SCR + sr2lvkdfwLen Wb numR numJ nP SL ≤ lim.space)
    (hMw : ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (SL : ℤ), (SCR : ℤ), (Wb : ℤ)] μ
      (sr2lvkdfwLT numR numJ nP SL Wb)
      fun _ μ' => Sr2lvkdfwTabs μ' g pa numR numJ nP SL (sr2lvkdfwBT SCR Wb) ∧
        ∀ x < sr2lvkdfwBT SCR Wb, μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdfwLBody sr2lvkdfwLT
  unfold sr2lvkdfwLen at hsp
  obtain ⟨hP1, hI1, hDQs, hDMs, -⟩ := hset
  have hok := G.ok
  have hwb := G.wb
  have hword := G.word
  obtain ⟨hFF, hFO⟩ := sr2lvkdfp_FF_le hok
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hp2 : (1 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by linarith
  have hw22 : ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have : 2 ^ (2 * Wb + 2) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) := Nat.le_mul_of_pos_left _ (by omega)
    have : ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast this
    linarith
  obtain ⟨nRP, hnRP⟩ : ∃ x, x = numR * nP := ⟨_, rfl⟩
  obtain ⟨nSL, hnSL⟩ : ∃ x, x = SL * nP := ⟨_, rfl⟩
  obtain ⟨nRJ, hnRJ⟩ : ∃ x, x = numR * numJ := ⟨_, rfl⟩
  rw [← hnRP, ← hnSL, ← hnRJ] at hsp
  obtain ⟨DQ, hDQ⟩ : ∃ x, x = sr2lvkdfwDQ SCR Wb := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ x, x = sr2lvkdfwBT SCR Wb := ⟨_, rfl⟩
  obtain ⟨MT, hMT⟩ : ∃ x, x = BT + 3 * nRP := ⟨_, rfl⟩
  obtain ⟨MD, hMD⟩ : ∃ x, x = MT + nSL := ⟨_, rfl⟩
  obtain ⟨AB, hAB⟩ : ∃ x, x = MD + nRJ := ⟨_, rfl⟩
  have eDQ : DQ = SCR + 3 * Wb + 3 := hDQ
  have eBT : BT = DQ + 31 := by rw [hBT, hDQ]; unfold sr2lvkdfwBT sr2lvkdfwDQ; omega
  have eID : sr2lvkdfwID SCR Wb = SCR + (2 * Wb + 3) := rfl
  have eAB : sr2lvkdfwAB SCR Wb numR numJ nP SL = AB := by
    rw [hAB, hMD, hMT, hBT, hnRP, hnSL, hnRJ]; rfl
  rw [← hBT]
  rw [eAB, ← hBT, ← hnRP] at hDQs
  rw [eAB, ← hBT, ← hnRP, ← hMT] at hDMs
  rw [← hDQ] at hDQs hDMs
  rw [eID] at hDQs
  have hRd' : ∀ μ'' : ℕ → ℤ, (∀ x < BT, μ'' x = μ x) →
      Sr2lvkdfpRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT SCR (SCR + (2 * Wb + 3)) := by
    intro μ'' h; rw [← eID]; exact hRd μ'' (by rw [← hBT]; exact h)
  have hDQz : (DQ : ℤ) = SCR + 3 * Wb + 3 := by rw [eDQ]; push_cast; ring
  have hBTz : (BT : ℤ) = DQ + 31 := by rw [eBT]; push_cast; ring
  have hRPz : ((numR : ℤ) * nP) = (nRP : ℤ) := by rw [hnRP]; push_cast; ring
  have hMTz : (MT : ℤ) = BT + 3 * nRP := by rw [hMT]; push_cast; ring
  have hMDz : (MD : ℤ) = MT + SL * nP := by rw [hMD, hnSL]; push_cast; ring
  have hspz : ((SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 ≤ lim.space by omega)
  push_cast at hspz
  have hSLz : (SL : ℤ) * nP = nSL := by rw [hnSL]; push_cast; ring
  have hnJs : numJ < nSL := by
    rw [hnSL, hSL]
    have := Nat.lt_div_mul_add (a := numJ) hP0
    nlinarith
  have hnPs : nP ≤ nRP ∨ numR = 0 := by
    rcases Nat.eq_zero_or_pos numR with h | h
    · exact Or.inr h
    · exact Or.inl (by rw [hnRP]; exact Nat.le_mul_of_pos_left _ h)
  have hnP_le : nP ≤ nSL := by
    rw [hnSL]; exact Nat.le_mul_of_pos_left _ (by rw [hSL]; exact Nat.succ_pos _)
  have hnRw : (numR : ℤ) ≤ lim.word := by
    have : numR ≤ 2 ^ (2 * Wb + 2) := hnR.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (numR : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast this
    linarith
  have hnPw : (nP : ℤ) ≤ lim.word := by
    have : nP ≤ 2 ^ (2 * Wb + 2) := hnP.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (nP : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast this
    linarith
  have hnJw : (numJ : ℤ) ≤ lim.space := by
    have : (numJ : ℤ) ≤ nSL := by exact_mod_cast hnJs.le
    linarith
  have hSLw : (SL : ℤ) ≤ lim.word := by
    have h1 : SL ≤ SL * 2 ^ (g.FO + g.nK) := Nat.le_mul_of_pos_right _ (by positivity)
    have : (SL : ℤ) ≤ ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) := by exact_mod_cast h1
    linarith
  light_set (DQ : ℤ) using hDQz
  light_set (BT : ℤ) using hBTz
  light_set (nRP : ℤ) using hRPz
  light_set (MT : ℤ) using hMTz
  light_set (MD : ℤ) using hMDz
  -- loop 1: BIN, ROW, PCL
  have hL1 := sr2lnkrfAll_meets (lim := lim) (P := P) (pA := iAllQ) (pR := iRowQ) (q := iQ)
    (dp := d + 1) (m := 3) (T := sr2lvkdfqT BT (BT + nRP) (BT + 2 * nRP)) (nV := numR)
    (nA := nP) (SCR := AB) (f := sr2lvkdfqF g nP) (μ0 := μ) (x0 := (DQ : ℤ)) (x1 := 0)
    (x2 := 0) (x3 := 0) (x4 := 0) (x5 := 0) (bq := sr2lvkdfqT' Wb) hAQ hRQ
    (fun k hk => by
      unfold sr2lvkdfqT; rw [← hnRP]; split_ifs <;> omega)
    (fun k hk k' hk' hne => by
      unfold sr2lvkdfqT; rw [← hnRP]; split_ifs <;> omega)
    (sr2lvkdfq_hq (lim := lim) (dp := d + 1) hQ hpt hb hl hps (by omega) G
      (numR := numR) (nP := nP) (AB := AB) (BINT := BT) (ROWT := BT + nRP)
      (PCLT := BT + 2 * nRP) (D := DQ) (SCR := AB) (μ0 := μ)
      (fun μ'' h => hRd' μ'' fun x hx => h x (by omega) fun k hk => by
        unfold sr2lvkdfqT; split_ifs <;> omega)
      hDQs (by omega)
      (fun k hk i hi => by unfold sr2lvkdfqT; rw [← hnRP]; split_ifs <;> omega)
      hnR hnP (by omega) le_rfl (by omega) (by omega)
      (by rw [← hnRP]; omega) (by rw [← hnRP]; omega) (by rw [← hnRP]; omega)
      (by rw [← hnRP]; omega) (by rw [← hnRP]; omega) (by rw [← hnRP]; omega))
    (by omega) hnPw hnRw
  light_call hL1 with r1 μ1 ⟨hD1, hO1⟩
  rw [← hnRP] at hD1
  have hk1 : ∀ x < BT, μ1 x = μ x := fun x hx =>
    hO1 x (by omega) fun k hk => by unfold sr2lvkdfqT; split_ifs <;> omega
  -- loop 2: MT
  have hpaW' : ∀ j < numJ, μ1 (PA + j) = (pa j : ℤ) := fun j hj => by
    rw [hk1 _ (by omega)]; exact hpa j hj
  have hpow1 : ∀ b < 2 * Wb + 3, μ1 (SCR + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => by
    rw [hk1 _ (by omega)]; exact hP1 b hb
  have hDM1 : Seg μ1 (DQ + 19) (sr2lvkdfmDesc g nP numJ SL PA SCR Wb AB MT) := fun i hi => by
    have : i < 11 := by simpa [sr2lvkdfmDesc] using hi
    rw [hk1 _ (by omega)]; exact hDMs i hi
  have hL2 := sr2lnkrfAll_meets (lim := lim) (P := P) (pA := iAllM) (pR := iRowM) (q := iM)
    (dp := d + 1) (m := 1) (T := fun _ => MT) (nV := SL) (nA := nP) (SCR := AB)
    (f := sr2lvkdfmF g nP numJ SL pa) (μ0 := μ1) (x0 := ((DQ + 19 : ℕ) : ℤ)) (x1 := 0)
    (x2 := 0) (x3 := 0) (x4 := 0) (x5 := 0) (bq := sr2lvkdfmT Wb) hAM hRM
    (fun k hk => by rw [← hnSL]; omega) (fun k hk k' hk' hne => by omega)
    (sr2lvkdfm_hq (lim := lim) (dp := d + 1) hM hb hl (by omega) (g := g) (nP := nP)
      (numJ := numJ) (SL := SL) (POOL := PA) (POW := SCR) (Wb := Wb) (AB := AB) (MT := MT)
      (D := DQ + 19) (SCR := AB) (pa := pa) (μ0 := μ1) hpow1 hpaW' hpaW
      (by omega) hDM1 (by omega) (fun k hk i hi => Or.inl (by omega)) (by omega)
      (Or.inl (by omega)) (by omega) (Or.inl (by omega)) le_rfl (by omega)
      (by rw [← hnSL]; omega) hw22 hMw)
    (by omega) hnPw hSLw
  light_call hL2 using hSLz with r2 μ2 ⟨hD2, hO2⟩
  rw [← hnSL] at hD2
  have hk2 : ∀ x < AB, (x < MT ∨ MT + nSL ≤ x) → μ2 x = μ1 x := fun x hx h =>
    hO2 x hx fun k hk => by show x < MT ∨ MT + SL * nP ≤ x; rw [← hnSL]; exact h
  -- loop 3: MID
  set mt : ℕ → ℤ := fun j => sr2lvkdfmF g nP numJ SL pa 0 (j / nP) (j % nP) with hmt
  have hmtv : ∀ j < numJ, mt j = (g.midN SL (j / nP) (pa j) : ℤ) := fun j hj => by
    simp only [hmt, sr2lvkdfmF, Nat.div_add_mod' j nP, hj, ite_true]
  have hmt2 : ∀ j < numJ, μ2 (MT + j) = mt j := fun j hj => by
    have hs : j / nP < SL := by rw [hSL]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
    have := hD2 0 (by norm_num) (j / nP) hs (j % nP) (Nat.mod_lt _ hP0)
      (by rw [Nat.div_add_mod' j nP]; omega)
    rw [show MT + j / nP * nP + j % nP = MT + j by rw [Nat.add_assoc, Nat.div_add_mod' j nP]]
      at this
    exact this
  have hmtw : ∀ j < numJ, |mt j| ≤ lim.word := fun j hj => by
    rw [hmtv j hj, abs_of_nonneg (by positivity)]
    have hs : j / nP < SL := by rw [hSL]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
    have h1 := g.midN_lt (SL := SL) (a := pa j) hs
    have : ((g.midN SL (j / nP) (pa j) : ℕ) : ℤ) ≤ ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) := by
      exact_mod_cast h1.le
    linarith
  have hL3 := sr2lnkrfAll_meets (lim := lim) (P := P) (pA := iAllC) (pR := iRowC) (q := iC)
    (dp := d + 1) (m := 1) (T := fun _ => MD) (nV := numR) (nA := numJ) (SCR := AB)
    (f := fun _ _ j => mt j) (μ0 := μ2) (x0 := (MT : ℤ)) (x1 := (MD : ℤ)) (x2 := (numJ : ℤ))
    (x3 := 0) (x4 := 0) (x5 := 0) (bq := 20) hAC hRC
    (fun k hk => by rw [← hnRJ]; omega) (fun k hk k' hk' hne => by omega)
    (sr2lvkdfc_hq (lim := lim) (dp := d + 1) hC (numR := numR) (numJ := numJ) (MT := MT)
      (MID := MD) (SCR := AB) (mt := mt) (μ0 := μ2) hmt2 hmtw (by omega)
      (Or.inl (by omega)) (by rw [← hnRJ]; omega) (by omega) hsw)
    (by omega) (by linarith) hnRw
  light_call hL3 with r3 μ3 ⟨hD3, hO3⟩
  rw [← hnRJ] at hD3
  have hk3 : ∀ x < AB, (x < MD ∨ MD + nRJ ≤ x) → μ3 x = μ2 x := fun x hx h =>
    hO3 x hx fun k hk => by show x < MD ∨ MD + numR * numJ ≤ x; rw [← hnRJ]; exact h
  light_set (0 : ℤ)
  show Sr2lvkdfwTabs μ3 g pa numR numJ nP SL BT ∧ ∀ x < BT, μ3 x = μ x
  unfold Sr2lvkdfwTabs
  rw [← hnRP, ← hnSL, ← hMT, ← hMD]
  refine ⟨⟨fun v hv a ha => ?_, fun v hv j hj => ?_⟩, fun x hx => ?_⟩
  · have hI : v * nP + a < nRP := by rw [hnRP]; nlinarith
    have e := fun k hk => hD1 k hk v hv a ha hI
    refine ⟨?_, ?_, ?_⟩
    · rw [hk3 _ (by omega) (Or.inl (by omega)), hk2 _ (by omega) (Or.inl (by omega))]
      simpa [sr2lvkdfqT, sr2lvkdfqF] using e 0 (by norm_num)
    · rw [hk3 _ (by omega) (Or.inl (by omega)), hk2 _ (by omega) (Or.inl (by omega))]
      simpa [sr2lvkdfqT, sr2lvkdfqF, Nat.add_assoc] using e 1 (by norm_num)
    · rw [hk3 _ (by omega) (Or.inl (by omega)), hk2 _ (by omega) (Or.inl (by omega))]
      simpa [sr2lvkdfqT, sr2lvkdfqF, Nat.add_assoc] using e 2 (by norm_num)
  · have hI : v * numJ + j < nRJ := by rw [hnRJ]; nlinarith
    have e := hD3 0 (by norm_num) v hv j hj hI
    rw [e]; exact hmtv j hj
  · rw [hk3 _ (by omega) (Or.inl (by omega)), hk2 _ (by omega) (Or.inl (by omega)), hk1 x hx]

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
# Dense visible kind RAM: the frame header and writer (`ModSr2LayVisKindDenseRamFwH`)

Prefix `sr2lvkdfw`. Generic in `g`. `sr2lvkdfwHBody` (args `[PG, numR, numJ, nP, Wb, ie, t, SCR,
OUT, SL]`) computes the header constants of `sr2lvgFrame g ent t π` from the geometry header at
`PG` and the power table at `SCR` (`nBin = 2^NF (nP / 2^{nK+FF+FO} + 1)`,
`nRow = 2^NO (numR / 2^{MF+MO} + 1)`, `nMid = SL · 2^{FO+nK}`, `nCls = numR·nP`, `nOut = nBin`)
and calls the generic frame writer `sr2lkrfwBody` on the tables of `sr2lvkdfwL_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[PG, numR, numJ, nP, Wb, ie, t, SCR, OUT, SL]`. Locals `10 nK, 11 NF, 12 FF, 13 NO,
14 FO, 15 nBin, 16 nRow, 17 nMid, 18 DQ, 19 BT, 20 numR·nP`. -/
def sr2lvkdfwHBody (iDiv iW : ℕ) : Stmt :=
  .set 10 (M (v 0)) ;;
  .set 11 (M (v 0 +' k 1)) ;;
  .set 12 (M (v 0 +' k 2)) ;;
  .set 13 (M (v 0 +' k 3)) ;;
  .set 14 (M (v 0 +' k 4)) ;;
  .call iDiv [v 3, M (v 7 +' v 10 +' v 12 +' v 14)] 15 ;;
  .set 15 (M (v 7 +' v 11) *' (v 15 +' k 1)) ;;
  .call iDiv [v 1, M (v 7 +' (v 11 -' v 12) +' (v 13 -' v 14))] 16 ;;
  .set 16 (M (v 7 +' v 13) *' (v 16 +' k 1)) ;;
  .set 17 (v 9 *' M (v 7 +' v 14 +' v 10)) ;;
  .set 18 (v 7 +' k 3 *' v 4 +' k 3) ;;
  .set 19 (v 18 +' k 31) ;;
  .set 20 (v 1 *' v 3) ;;
  .call iW [v 5, v 6, v 15, v 16, v 17, v 20, v 15, v 1, v 3, v 2, v 19, v 19 +' v 20,
    v 19 +' k 3 *' v 20 +' v 9 *' v 3, v 19 +' k 2 *' v 20, v 18 +' k 30, k 1, v 8] 0

/-- Time of the header and writer. -/
def sr2lvkdfwHT (numR numJ nP : ℕ) : ℕ :=
  srDivNatSteps nP 1 + srDivNatSteps numR 1 + sr2lkrfwT (numR * nP) (numR * numJ) 1 + 200

/-- The pool map as a function on `ℕ`. -/
def sr2lvkdfwPa {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

theorem sr2lvkdfw_div_le (a b : ℕ) : srDivNatSteps a b ≤ srDivNatSteps a 1 := by
  unfold srDivNatSteps
  have := Nat.div_le_self a b
  simp only [Nat.div_one]; omega

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The header and writer meet** their contract. -/
theorem sr2lvkdfwH_meets {lim : Limits} {P : Program} {p d iDiv iW iC : ℕ}
    (hp : P[p]? = some (sr2lvkdfwHBody iDiv iW)) (hdv : P[iDiv]? = some srDivNatBody)
    (hW : P[iW]? = some (sr2lkrfwBody iC)) (hC : P[iC]? = some sr2lkrfcBody)
    (hd : d + 3 < lim.depth) {μ : ℕ → ℤ} {g : Sr2lvgPar} {PG numR numJ nP Wb ie t SCR OUT : ℕ}
    {π : Fin numJ → Fin nP} {menu : List (List IncFactor × ℕ)} {ent : List IncFactor × ℕ}
    (hie : menu[ie]? = some ent)
    (h0 : μ PG = (g.nK : ℤ)) (h1 : μ (PG + 1) = (g.NF : ℤ)) (h2 : μ (PG + 2) = (g.FF : ℤ))
    (h3 : μ (PG + 3) = (g.NO : ℤ)) (h4 : μ (PG + 4) = (g.FO : ℤ))
    (hFF : g.FF ≤ g.NF) (hFO : g.FO ≤ g.NO) (hwb : g.nK + g.NF + g.NO ≤ Wb)
    (hpow : ∀ b < 2 * Wb + 3, μ (SCR + b) = ((2 ^ b : ℕ) : ℤ))
    (hphi : μ (sr2lvkdfwDQ SCR Wb + 30) = 1)
    (htab : Sr2lvkdfwTabs μ g (sr2lvkdfwPa π) numR numJ nP (sr2lvgSL numJ nP)
      (sr2lvkdfwBT SCR Wb))
    (hnR : numR ≤ 2 ^ Wb) (hnJ : numJ ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hP0 : 0 < nP)
    (hPG : PG + 5 ≤ lim.space) (hie' : ie ≤ lim.space) (ht : t ≤ lim.space)
    (hEND : sr2lkrfwEnd OUT numR numJ nP 1 ≤ SCR)
    (hsp : SCR + sr2lvkdfwLen Wb numR numJ nP (sr2lvgSL numJ nP) ≤ lim.space)
    (hw : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(PG : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ), (ie : ℤ), (t : ℤ),
        (SCR : ℤ), (OUT : ℤ), (sr2lvgSL numJ nP : ℤ)] μ (sr2lvkdfwHT numR numJ nP)
      fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP 1 : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP 1) menu
          (sr2lvgFrame g ent t (numR := numR) π) ∧
        ∀ a, (a < OUT ∨ sr2lkrfwEnd OUT numR numJ nP 1 ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdfwHBody sr2lvkdfwHT
  unfold sr2lvkdfwLen at hsp
  obtain ⟨hT1, hT2⟩ := htab
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hpw : ∀ x ≤ 2 * Wb + 3, ((2 ^ x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : ((2 ^ x : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hx
    linarith
  have hsw : (lim.space : ℤ) ≤ lim.word := by have := hpw 0 (by omega); push_cast at this; linarith
  obtain ⟨SL, hSL⟩ : ∃ x, x = sr2lvgSL numJ nP := ⟨_, rfl⟩
  rw [← hSL] at hT2 hsp ⊢
  have hSLv : SL = numJ / nP + 1 := hSL
  have hSLle : SL ≤ 2 ^ Wb + 1 := by
    rw [hSLv]; have := Nat.div_le_self numJ nP; omega
  obtain ⟨nRP, hnRP⟩ : ∃ x, x = numR * nP := ⟨_, rfl⟩
  obtain ⟨nSL, hnSL⟩ : ∃ x, x = SL * nP := ⟨_, rfl⟩
  obtain ⟨nRJ, hnRJ⟩ : ∃ x, x = numR * numJ := ⟨_, rfl⟩
  rw [← hnRP, ← hnSL, ← hnRJ] at hsp
  rw [← hnRP] at hT1 hT2
  rw [← hnSL] at hT2
  obtain ⟨DQ, hDQ⟩ : ∃ x, x = sr2lvkdfwDQ SCR Wb := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ x, x = sr2lvkdfwBT SCR Wb := ⟨_, rfl⟩
  rw [← hDQ] at hphi
  rw [← hBT] at hT1 hT2
  have eDQ : DQ = SCR + 3 * Wb + 3 := hDQ
  have eBT : BT = DQ + 31 := by rw [hBT, hDQ]; unfold sr2lvkdfwBT sr2lvkdfwDQ; omega
  have hEND' := hEND
  unfold sr2lkrfwEnd at hEND'
  rw [← hnRP, ← hnRJ] at hEND'
  -- powers
  obtain ⟨x1, hx1⟩ : ∃ x, x = g.nK + g.FF + g.FO := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = (g.NF - g.FF) + (g.NO - g.FO) := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = g.FO + g.nK := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ x, x = 2 ^ x1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ x, x = 2 ^ x2 := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ x, x = 2 ^ g.NF := ⟨_, rfl⟩
  obtain ⟨PO, hPO⟩ : ∃ x, x = 2 ^ g.NO := ⟨_, rfl⟩
  obtain ⟨PM, hPM⟩ : ∃ x, x = 2 ^ x3 := ⟨_, rfl⟩
  have hWle : ∀ x ≤ Wb, 2 ^ x ≤ 2 ^ Wb := fun x hx => Nat.pow_le_pow_right (by norm_num) hx
  have bQ1 : Q1 ≤ 2 ^ Wb := hQ1 ▸ hWle _ (by omega)
  have bQ2 : Q2 ≤ 2 ^ Wb := hQ2 ▸ hWle _ (by omega)
  have bPF : PF ≤ 2 ^ Wb := hPF ▸ hWle _ (by omega)
  have bPO : PO ≤ 2 ^ Wb := hPO ▸ hWle _ (by omega)
  have bPM : PM ≤ 2 ^ Wb := hPM ▸ hWle _ (by omega)
  have pQ1 : 1 ≤ Q1 := hQ1 ▸ Nat.one_le_two_pow
  have pQ2 : 1 ≤ Q2 := hQ2 ▸ Nat.one_le_two_pow
  have e2W : 2 ^ (2 * Wb + 3) = 2 ^ Wb * 2 ^ Wb * 8 := by
    rw [show 2 * Wb + 3 = Wb + Wb + 3 by ring, pow_add, pow_add]; norm_num
  have hWW : (((2 ^ Wb * 2 ^ Wb * 8 : ℕ)) : ℤ) + lim.space ≤ lim.word := by rw [← e2W]; exact hw
  have hW1 : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  obtain ⟨M, hM⟩ : ∃ x, x = 2 ^ Wb := ⟨_, rfl⟩
  rw [← hM] at bQ1 bQ2 bPF bPO bPM hnR hnJ hnP hSLle hW1
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_left _ (by omega)
  have hWW' : ((M * M * 8 : ℕ) : ℤ) + lim.space ≤ lim.word := by rw [hM]; exact hWW
  push_cast at hWW'
  have hMz : (M : ℤ) ≤ M * M := by exact_mod_cast hMM
  have ld : ∀ x < 2 * Wb + 3, ∀ (a : ℤ), a = ((SCR + x : ℕ) : ℤ) → μ a.toNat = ((2 ^ x : ℕ) : ℤ) :=
    fun x hx a ha => by rw [ha, Int.toNat_natCast]; exact hpow x hx
  have l0 : μ ((PG : ℤ)).toNat = (g.nK : ℤ) := by simpa using h0
  have l1 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 1) (b := PG + 1) (by push_cast; ring) h1
  have l2 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 2) (b := PG + 2) (by push_cast; ring) h2
  have l3 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 3) (b := PG + 3) (by push_cast; ring) h3
  have l4 := sr2lvkdfp_ld (μ := μ) (a := (PG : ℤ) + 4) (b := PG + 4) (by push_cast; ring) h4
  have m1 : μ ((SCR : ℤ) + g.nK + g.FF + g.FO).toNat = (Q1 : ℤ) := by
    rw [hQ1]; exact ld x1 (by omega) _ (by rw [hx1]; push_cast; ring)
  have m2 : μ ((SCR : ℤ) + g.NF).toNat = (PF : ℤ) := by
    rw [hPF]; exact ld g.NF (by omega) _ (by push_cast; ring)
  have m3 : μ ((SCR : ℤ) + ((g.NF : ℤ) - g.FF) + ((g.NO : ℤ) - g.FO)).toNat = (Q2 : ℤ) := by
    rw [hQ2]; exact ld x2 (by omega) _ (by rw [hx2]; push_cast [Nat.cast_sub hFF, Nat.cast_sub hFO]; ring)
  have m4 : μ ((SCR : ℤ) + g.NO).toNat = (PO : ℤ) := by
    rw [hPO]; exact ld g.NO (by omega) _ (by push_cast; ring)
  have m5 : μ ((SCR : ℤ) + g.FO + g.nK).toNat = (PM : ℤ) := by
    rw [hPM]; exact ld x3 (by omega) _ (by rw [hx3]; push_cast; ring)
  have n1 : μ (SCR + (g.nK + g.FF + g.FO)) = (Q1 : ℤ) := by rw [hQ1, ← hx1]; exact hpow _ (by omega)
  have n1' : μ (SCR + g.nK + g.FF + g.FO) = (Q1 : ℤ) := by rw [← n1]; ring_nf
  have n2 : μ (SCR + g.NF) = (PF : ℤ) := by rw [hPF]; exact hpow _ (by omega)
  have n3 : μ (SCR + (g.NF - g.FF + (g.NO - g.FO))) = (Q2 : ℤ) := by
    rw [hQ2, ← hx2]; exact hpow _ (by omega)
  have n4 : μ (SCR + g.NO) = (PO : ℤ) := by rw [hPO]; exact hpow _ (by omega)
  have n5 : μ (SCR + (g.FO + g.nK)) = (PM : ℤ) := by rw [hPM, ← hx3]; exact hpow _ (by omega)
  have n5' : μ (SCR + g.FO + g.nK) = (PM : ℤ) := by rw [← n5]; ring_nf
  have bz : ∀ a b : ℕ, a ≤ M → b ≤ M → (a : ℤ) ≤ M ∧ (b : ℤ) ≤ M := fun a b h1 h2 =>
    ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hQ1z := bz Q1 PF bQ1 bPF
  have hQ2z := bz Q2 PO bQ2 bPO
  have hPMz := bz PM nP bPM hnP
  have hnRz := bz numR numJ hnR hnJ
  have hSLz : (SL : ℤ) ≤ M + 1 := by exact_mod_cast hSLle
  light_set (g.nK : ℤ) using l0
  light_set (g.NF : ℤ) using l1
  light_set (g.FF : ℤ) using l2
  light_set (g.NO : ℤ) using l3
  light_set (g.FO : ℤ) using l4
  have hD1 := srDivNat_meets (lim := lim) (P := P) (d := d + 1) (a := nP) (b := Q1) (μ := μ) hdv
    pQ1 (by push_cast; linarith)
  have tq1 := sr2lvkdfw_div_le nP Q1
  light_call hD1 using m1, n1, n1', tq1 with r1 μ1 ⟨rfl, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ x, x = nP / Q1 := ⟨_, rfl⟩
  rw [← hq1]
  have bq1 : q1 ≤ M := by rw [hq1]; exact (Nat.div_le_self _ _).trans hnP
  obtain ⟨nBin, hnBin⟩ : ∃ x, x = PF * (q1 + 1) := ⟨_, rfl⟩
  have hnBz : (nBin : ℤ) = PF * ((q1 : ℤ) + 1) := by rw [hnBin]; push_cast; ring
  have bnB : nBin ≤ M * M + M := by
    rw [hnBin]; nlinarith
  have bnBz : (nBin : ℤ) ≤ M * M + M := by exact_mod_cast bnB
  have bnBz' : (PF : ℤ) * ((q1 : ℤ) + 1) ≤ M * M + M := by rw [← hnBz]; exact bnBz
  light_set (nBin : ℤ) using m2, n2, hnBz
  have hD2 := srDivNat_meets (lim := lim) (P := P) (d := d + 1) (a := numR) (b := Q2) (μ := μ1)
    hdv pQ2 (by push_cast; linarith)
  have tq2 := sr2lvkdfw_div_le numR Q2
  light_call hD2 using m3, n3, tq2 with r2 μ2 ⟨rfl, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ x, x = numR / Q2 := ⟨_, rfl⟩
  rw [← hq2]
  have bq2 : q2 ≤ M := by rw [hq2]; exact (Nat.div_le_self _ _).trans hnR
  obtain ⟨nRow, hnRow⟩ : ∃ x, x = PO * (q2 + 1) := ⟨_, rfl⟩
  have hnRowz : (nRow : ℤ) = PO * ((q2 : ℤ) + 1) := by rw [hnRow]; push_cast; ring
  have bnR : nRow ≤ M * M + M := by rw [hnRow]; nlinarith
  have bnRz : (nRow : ℤ) ≤ M * M + M := by exact_mod_cast bnR
  have bnRz' : (PO : ℤ) * ((q2 : ℤ) + 1) ≤ M * M + M := by rw [← hnRowz]; exact bnRz
  light_set (nRow : ℤ) using m4, n4, hnRowz
  obtain ⟨nMid, hnMid⟩ : ∃ x, x = SL * PM := ⟨_, rfl⟩
  have hnMz : (nMid : ℤ) = SL * PM := by rw [hnMid]; push_cast; ring
  have bnM : nMid ≤ M * M + M := by rw [hnMid]; nlinarith
  have bnMz : (nMid : ℤ) ≤ M * M + M := by exact_mod_cast bnM
  have bnMz' : (SL : ℤ) * PM ≤ M * M + M := by rw [← hnMz]; exact bnMz
  light_set (nMid : ℤ) using m5, n5, n5', hnMz
  have hDQz : (DQ : ℤ) = SCR + 3 * Wb + 3 := by rw [eDQ]; push_cast; ring
  have hBTz : (BT : ℤ) = DQ + 31 := by rw [eBT]; push_cast; ring
  have hRPz : ((numR : ℤ) * nP) = (nRP : ℤ) := by rw [hnRP]; push_cast; ring
  have hspz : ((SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show SCR + 3 * Wb + 34 + 3 * nRP + nSL + nRJ + 2 * Wb + 4 ≤ lim.space by omega)
  push_cast at hspz
  light_set (DQ : ℤ) using hDQz
  light_set (BT : ℤ) using hBTz
  light_set (nRP : ℤ) using hRPz
  -- the frame
  set F : Sr2lcFrame numR numJ nP := sr2lvgFrame g ent t (numR := numR) π with hF
  have eFt : F.t = t := rfl
  have eFB : F.nBin = nBin := by
    rw [hnBin, hPF, hq1, hQ1, hx1]; rfl
  have eFR : F.nRow = nRow := by
    rw [hnRow, hPO, hq2, hQ2, hx2]; rfl
  have eFM : F.nMid = nMid := by
    rw [hnMid, hPM, hx3, hSL]; rfl
  have eFC : F.nCls = nRP := by rw [hnRP]; rfl
  have eFO : F.nOut = nBin := eFB
  have eFΦ : F.Φ.length = 1 := rfl
  have hWr := sr2lkrfw_meets (lim := lim) (P := P) (d := d + 1) (μ := μ2) (menu := menu) (F := F)
    (ie := ie) (BINI := BT) (ROWI := BT + nRP) (MIDI := BT + 3 * nRP + nSL)
    (PCLI := BT + 2 * nRP) (PHII := DQ + 30) (OUT := OUT) hW hC hie
    (fun v a => by
      exact (hT1 v.val v.isLt a.val a.isLt).1)
    (fun v a => by
      exact (hT1 v.val v.isLt a.val a.isLt).2.1)
    (fun v a => by
      exact (hT1 v.val v.isLt a.val a.isLt).2.2)
    (fun v j => by
      have := hT2 v.val v.isLt j.val j.isLt
      simp only [sr2lvkdfwPa, dif_pos j.isLt, Fin.eta] at this
      rw [this, hSL]; rfl)
    (fun i hi => by
      have : i = 0 := by simpa [hF, sr2lvgFrame, sr2lvfFrame] using hi
      subst this; simpa [hF, sr2lvgFrame, sr2lvfFrame] using hphi)
    (by rw [eFΦ]; unfold sr2lkrfwEnd; omega) hsw (by omega)
    (by omega) (by omega) (by omega) (by omega) (by rw [eFΦ]; omega)
    (Or.inr (by rw [eFΦ]; unfold sr2lkrfwEnd; omega))
    (Or.inr (by rw [eFΦ]; unfold sr2lkrfwEnd; omega))
    (Or.inr (by rw [eFΦ]; unfold sr2lkrfwEnd; omega))
    (Or.inr (by rw [eFΦ]; unfold sr2lkrfwEnd; omega))
    (Or.inr (by rw [eFΦ]; unfold sr2lkrfwEnd; omega))
  rw [eFt, eFB, eFR, eFM, eFC, eFO, eFΦ] at hWr
  have tW : sr2lkrfwT (numR * nP) (numR * numJ) 1 = sr2lkrfwT nRP nRJ 1 := by rw [hnRP, hnRJ]
  light_call hWr using tW, hnBz, hnRowz, hnMz, hRPz with r3 μ3 ⟨hr3, hloc, hkeep⟩
  refine ⟨hr3, hloc, hkeep⟩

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
# Dense visible kind RAM: the frame from a stored geometry, top (`ModSr2LayVisKindDenseRamFwTop`)

Prefix `sr2lvkdfw`. Generic in the geometry `g : Sr2lvgPar` (dense and projected kinds).

* The library block `sr2lvkdfwLib b iDiv iBits iLow iPass` (20 procedures at `b … b+19`; entry
  `b`). External: `srDivNatBody` at `iDiv`, the edge-lib `sr2lkreBitsBody`, `sr2lkreLowBody`,
  `sr2lkrePassBody` at `iBits`, `iLow`, `iPass`.
* **`sr2lvkdfw_meets`**: args `[PG, PA, numR, numJ, nP, Wb, ie, t, SCR, OUT]`. With the geometry
  block `Sr2lkrlParLoc μ PG PGE g sigOf nb` (table addresses `h5 … h9`, `PGE ≤ SCR`), the pool map
  at `PA`, `menu[ie]? = some ent`, and scratch `[SCR, SCR + sr2lvkdfwLen …)`, it writes
  `sr2lvgFrame g ent t π` at `OUT` (`Sr2lcFrameLoc`), returns `END = sr2lkrfwEnd OUT numR numJ nP 1`
  (`≤ SCR`), and keeps every cell below `SCR` outside `[OUT, END)`.
* `sr2lvkdfw_restrict`: a procedure proved under `{lim with space := S}` meets its contract
  under `lim` and keeps the cells from `S` on. (Need.Ok gives only `space ≤ word`; lemmas that
  need `X + space ≤ word` are run under a restricted space `S` with `X + S ≤ word`.)
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Restricted space.** -/
theorem sr2lvkdfw_restrict {lim : Limits} {P : Program} {p d S T : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    Meets lim P p d vals μ T fun r μ' => R r μ' ∧ ∀ a, S ≤ a → μ' a = μ a := by
  obtain ⟨body, hb, σ', c, he, hc, hR, hk⟩ := Frontier.Meets.space_frame hS h
  exact ⟨body, hb, σ', c, he, hc, hR, hk⟩

/-- The top frame procedure. Args `[PG, PA, numR, numJ, nP, Wb, ie, t, SCR, OUT]`; locals
`10 SL, 11 junk`. -/
def sr2lvkdfwBody (iDiv iS iL iH : ℕ) : Stmt :=
  .call iDiv [v 3, v 4] 10 ;;
  .set 10 (v 10 +' k 1) ;;
  .call iS [v 0, v 1, v 2, v 3, v 4, v 5, v 8, v 10] 11 ;;
  .call iL [v 2, v 3, v 4, v 10, v 8, v 5] 11 ;;
  .call iH [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10] 0

/-- The library block. -/
def sr2lvkdfwLib (b iDiv iBits iLow iPass : ℕ) : List Stmt :=
  [sr2lvkdfwBody iDiv (b + 1) (b + 2) (b + 3),
   sr2lvkdfwSBody (b + 4) (b + 5),
   sr2lvkdfwLBody (b + 8) (b + 12) (b + 15),
   sr2lvkdfwHBody iDiv (b + 18),
   sr2lkrePowBody,
   sr2lnkrfAllBody (b + 6), sr2lnkrfRowBody (b + 7), sr2lvkdfiBody,
   sr2lnkrfAllBody (b + 9), sr2lnkrfRowBody (b + 10), sr2lvkdfqBody (b + 11),
   sr2lvkdfpBody iBits iLow iPass,
   sr2lnkrfAllBody (b + 13), sr2lnkrfRowBody (b + 14), sr2lvkdfmBody iBits iLow,
   sr2lnkrfAllBody (b + 16), sr2lnkrfRowBody (b + 17), sr2lvkdfcBody,
   sr2lkrfwBody (b + 19), sr2lkrfcBody]


/-- Time of the frame procedure. -/
def sr2lvkdfwT (numR numJ nP Wb : ℕ) : ℕ :=
  srDivNatSteps numJ 1 + sr2lvkdfwST Wb + sr2lvkdfwLT numR numJ nP (numJ / nP + 1) Wb +
    sr2lvkdfwHT numR numJ nP + 100

theorem sr2lvkdfw_pow_mono {a b : ℕ} (h : a ≤ b) : ((2 ^ a : ℕ) : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The frame procedure meets** its contract. -/
theorem sr2lvkdfw_meets {lim : Limits} {P : Program} {b d iDiv iBits iLow iPass : ℕ}
    (hL : ∀ i < 20, P[b + i]? = (sr2lvkdfwLib b iDiv iBits iLow iPass)[i]?)
    (hdv : P[iDiv]? = some srDivNatBody)
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hps : P[iPass]? = some sr2lkrePassBody) (hd : d + 8 < lim.depth)
    {μ : ℕ → ℤ} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb PG PGE SFT SOT RFT ROT SIGT PA numR numJ nP Wb ie t SCR OUT : ℕ}
    {π : Fin numJ → Fin nP} {menu : List (List IncFactor × ℕ)} {ent : List IncFactor × ℕ}
    (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hPS : PGE ≤ SCR) (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb)
    (hword : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hie : menu[ie]? = some ent) (hie' : ie ≤ lim.space) (ht : t ≤ lim.space)
    (hpa : ∀ j : Fin numJ, μ (PA + j.val) = ((π j).val : ℤ)) (hPA : PA + numJ ≤ SCR)
    (hnR : numR ≤ 2 ^ Wb) (hnJ : numJ ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hP0 : 0 < nP)
    (hEND : sr2lkrfwEnd OUT numR numJ nP 1 ≤ SCR)
    (hsp : SCR + sr2lvkdfwLen Wb numR numJ nP (sr2lvgSL numJ nP) ≤ lim.space) :
    Meets lim P b d [(PG : ℤ), (PA : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ), (ie : ℤ),
        (t : ℤ), (SCR : ℤ), (OUT : ℤ)] μ (sr2lvkdfwT numR numJ nP Wb)
      fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP 1 : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP 1) menu
          (sr2lvgFrame g ent t (numR := numR) π) ∧
        ∀ a < SCR, (a < OUT ∨ sr2lkrfwEnd OUT numR numJ nP 1 ≤ a) → μ' a = μ a := by
  have g0 : ∀ i (hi : i < 20), P[b + i]? = some ((sr2lvkdfwLib b iDiv iBits iLow iPass)[i]'(by simp [sr2lvkdfwLib]; omega)) :=
    fun i hi => by rw [hL i hi, List.getElem?_eq_getElem]
  have p0 : P[b]? = some (sr2lvkdfwBody iDiv (b + 1) (b + 2) (b + 3)) := g0 0 (by norm_num)
  have p1 := g0 1 (by norm_num); have p2 := g0 2 (by norm_num); have p3 := g0 3 (by norm_num)
  have p4 := g0 4 (by norm_num); have p5 := g0 5 (by norm_num); have p6 := g0 6 (by norm_num)
  have p7 := g0 7 (by norm_num); have p8 := g0 8 (by norm_num); have p9 := g0 9 (by norm_num)
  have p10 := g0 10 (by norm_num); have p11 := g0 11 (by norm_num)
  have p12 := g0 12 (by norm_num); have p13 := g0 13 (by norm_num)
  have p14 := g0 14 (by norm_num); have p15 := g0 15 (by norm_num)
  have p16 := g0 16 (by norm_num); have p17 := g0 17 (by norm_num)
  have p18 := g0 18 (by norm_num); have p19 := g0 19 (by norm_num)
  simp only [sr2lvkdfwLib, List.getElem_cons_succ, List.getElem_cons_zero] at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
  refine Meets.of_body p0 ?_
  unfold sr2lvkdfwBody sr2lvkdfwT
  obtain ⟨hFF, hFO⟩ := sr2lvkdfp_FF_le hok
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hP22 : 2 * 2 ^ (2 * Wb + 2) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hw3 : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have e : 2 ^ (2 * Wb + 3) = 2 * 2 ^ (2 * Wb + 2) := by rw [pow_succ]; ring
    have : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      rw [e]; exact_mod_cast hP22
    linarith
  have hW1 : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  have hWz : ((2 ^ Wb : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have := sr2lvkdfw_pow_mono (show Wb ≤ 2 * Wb + 3 by omega); linarith
  obtain ⟨SL, hSL⟩ : ∃ x, x = sr2lvgSL numJ nP := ⟨_, rfl⟩
  have hSLv : SL = numJ / nP + 1 := hSL
  rw [← hSL] at hsp
  rw [← hSLv]
  have hSLle : SL ≤ 2 ^ Wb + 1 := by rw [hSLv]; have := Nat.div_le_self numJ nP; omega
  unfold sr2lvkdfwLen at hsp
  -- SL
  have hD := srDivNat_meets (lim := lim) (P := P) (d := d + 1) (a := numJ) (b := nP) (μ := μ) hdv
    hP0 (by
      have e : numJ + nP + 1 ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) := by
        have h1 := Nat.pow_le_pow_right (n := 2) (by norm_num) (show Wb + 2 ≤ 2 * Wb + 2 by omega)
        have h3 : 2 ^ (Wb + 2) = 4 * 2 ^ Wb := by rw [pow_add]; ring
        have h2 : 2 ^ (2 * Wb + 2) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have e' : ((numJ + nP + 1 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
        exact_mod_cast e
      have : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
      have hw' := hword
      push_cast at e' hw' ⊢; linarith)
  have tq := sr2lvkdfw_div_le numJ nP
  have hSLz : ((numJ / nP : ℕ) : ℤ) + 1 = (SL : ℤ) := by rw [hSLv]; push_cast; ring
  light_call hD using tq with r0 μ0 ⟨rfl, rfl⟩
  light_set (SL : ℤ) using hSLz
  -- facts
  obtain ⟨hTF, hTO, hRF, hRO, hTS⟩ := hTB
  obtain ⟨SFT', SOT', RFT', ROT', SIGT', w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, -, -⟩ := hPL.at
  rw [h5, Nat.cast_inj] at w5
  rw [h6, Nat.cast_inj] at w6
  rw [h7, Nat.cast_inj] at w7
  rw [h8, Nat.cast_inj] at w8
  rw [h9, Nat.cast_inj] at w9
  subst w5 w6 w7 w8 w9
  have hnT : 1 ≤ 2 ^ g.nK := Nat.one_le_two_pow
  have hNFs : g.NF ≤ 2 ^ g.nK * g.NF := Nat.le_mul_of_pos_left _ hnT
  have hNOs : g.NO ≤ 2 ^ g.nK * g.NO := Nat.le_mul_of_pos_left _ hnT
  have hnJs : numJ < SL * nP := by
    rw [hSLv]; have := Nat.lt_div_mul_add (a := numJ) hP0; nlinarith
  have hnPs : nP ≤ SL * nP := Nat.le_mul_of_pos_left _ (by rw [hSLv]; exact Nat.succ_pos _)
  have hSLs : SL ≤ SL * nP := Nat.le_mul_of_pos_right _ hP0
  -- setup
  have hS := sr2lvkdfwS_meets (lim := lim) (d := d + 1) (μ := μ0) (g := g) (PG := PG) (PA := PA)
    (numR := numR) (numJ := numJ) (nP := nP) (Wb := Wb) (SCR := SCR) (SL := SL) p1 p4 p5 p6 p7
    (by omega) w0 w1 w2 w3 w4 h5 h6 h7 h8 hFF hFO hwb ⟨by omega, by omega, by omega, by omega⟩
    (by omega) (by omega) ⟨by omega, by omega, by omega⟩ (by unfold sr2lvkdfwLen; omega) hw3
  light_call hS with r1 μ1 ⟨hset, hk1⟩
  -- the tables
  have hRd : ∀ μ'' : ℕ → ℤ, (∀ x < sr2lvkdfwBT SCR Wb, μ'' x = μ1 x) →
      Sr2lvkdfpRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT SCR (sr2lvkdfwID SCR Wb) := by
    intro μ'' h''
    have hBT : SCR ≤ sr2lvkdfwBT SCR Wb := by unfold sr2lvkdfwBT; omega
    have hIDl : sr2lvkdfwID SCR Wb + Wb ≤ sr2lvkdfwBT SCR Wb := by
      unfold sr2lvkdfwID sr2lvkdfwBT; omega
    obtain ⟨tF, tO, tS⟩ := sr2lkre_parAt_fix hPL h5 h6 h7 h8 h9 h11 (μ'' := μ'')
      fun a h1 h2 => by rw [h'' a (by omega), hk1 a (by omega)]
    refine ⟨⟨tF, tO, fun b hb => ?_, fun l₁ hl₁ l₂ hl₂ => ⟨(tS l₁ hl₁ l₂ hl₂).1, fun r hr => ?_⟩⟩,
      fun s hs => ?_⟩
    · rw [h'' _ (by unfold sr2lvkdfwBT; omega)]; exact hset.1 b hb
    · have hr' : r < (sigOf l₁ l₂).length := by rw [(tS l₁ hl₁ l₂ hl₂).1]; exact hr
      rw [(tS l₁ hl₁ l₂ hl₂).2 r hr', List.getD_eq_getElem _ _ hr']
    · rw [h'' _ (by omega)]; exact hset.2.1 s hs
  have G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT SCR :=
    ⟨hok, hwb, by omega, by omega, by omega, by omega, by omega, by omega, hword⟩
  have hpa1 : ∀ j < numJ, μ1 (PA + j) = (sr2lvkdfwPa π j : ℤ) := fun j hj => by
    rw [hk1 _ (by omega)]; simp only [sr2lvkdfwPa, dif_pos hj]; exact hpa ⟨j, hj⟩
  have hpaW : ∀ j < numJ, sr2lvkdfwPa π j < 2 ^ Wb := fun j hj => by
    simp only [sr2lvkdfwPa, dif_pos hj]; exact lt_of_lt_of_le (π ⟨j, hj⟩).isLt hnP
  have hMw : ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have h1 : 2 ^ (g.FO + g.nK) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : SL * 2 ^ (g.FO + g.nK) ≤ (2 ^ Wb + 1) * 2 ^ Wb := Nat.mul_le_mul hSLle h1
    have h3 : (2 ^ Wb + 1) * 2 ^ Wb ≤ 2 ^ (2 * Wb + 3) := by
      rw [show 2 * Wb + 3 = Wb + Wb + 3 by ring, pow_add, pow_add]; nlinarith
    have : ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) := by
      exact_mod_cast h2.trans h3
    linarith
  have hLm := sr2lvkdfwL_meets (lim := lim) (d := d + 1) (μ := μ1) (sigOf := sigOf) p2 p8 p9 p10
    p11 hb hl hps p12 p13 p14 p15 p16 p17 (by omega) G hRd hset hpa1 hpaW hPA hnR hnP hP0
    hSLv (by unfold sr2lvkdfwLen; omega) hMw
  light_call hLm using hSLv with r2 μ2 ⟨htab, hk2⟩
  -- header and writer
  have hBT : SCR ≤ sr2lvkdfwBT SCR Wb := by unfold sr2lvkdfwBT; omega
  have k21 : ∀ a < SCR, μ2 a = μ0 a := fun a ha => by rw [hk2 a (by omega), hk1 a ha]
  have hH := sr2lvkdfwH_meets (lim := lim) (d := d + 1) (μ := μ2) (π := π) (menu := menu)
    (ent := ent) (g := g) (PG := PG) (numR := numR) (numJ := numJ) (nP := nP) (Wb := Wb)
    (ie := ie) (t := t) (SCR := SCR) (OUT := OUT) p3 hdv p18 p19 (by omega) hie
    (by rw [k21 _ (by omega)]; exact w0) (by rw [k21 _ (by omega)]; exact w1)
    (by rw [k21 _ (by omega)]; exact w2) (by rw [k21 _ (by omega)]; exact w3)
    (by rw [k21 _ (by omega)]; exact w4) hFF hFO hwb
    (fun b hb => by rw [hk2 _ (by unfold sr2lvkdfwBT; omega)]; exact hset.1 b hb)
    (by rw [hk2 _ (by unfold sr2lvkdfwBT sr2lvkdfwDQ; omega)]; exact hset.2.2.2.2)
    (by rw [← hSL]; exact htab) hnR hnJ hnP hP0 (by omega) hie' ht hEND
    (by rw [← hSL]; unfold sr2lvkdfwLen; omega) hw3
  rw [← hSL] at hH
  light_call hH with r3 μ3 ⟨hr3, hloc, hk3⟩
  exact ⟨hr3, hloc, fun a ha hout => (hk3 a hout).trans (k21 a ha)⟩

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
# Dense visible kind RAM: the G-procedure facts from the param block (`ModSr2LayVisKindDenseRamPa`)

Prefix `sr2lvkdpa`. With the param block `sr2lvkdqPar L W η N es` stored at `PB` (a `Seg`), the
cells are those of `sr2lvkdxG` (`sr2lvkdpa_get`), and `sr2lvkdx_vals` turns them into the family
quantities: `sr2lvkdpa_at : Sr2lvkdgpAt μ PB (sr2lvkdGeoOf L W N es)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A cell of the stored param block. -/
theorem sr2lvkdpa_get {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
    {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} (hS : Seg μ PB (sr2lvkdqPar L W η N es)) {x : ℕ}
    (hx : x < sr2lvkdqNp L.nb) : μ (PB + x) = sr2lvkdxG L W η N es x := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (sr2lvkdy_par_get L W η N es x hx)
  rw [hS x hi, he]; rfl

/-- **The stored param block as family quantities.** -/
theorem sr2lvkdpa_vals {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {μ : ℕ → ℤ} {PB : ℕ}
    (hS : Seg μ PB (sr2lvkdqPar L W η N es)) :
    Sr2lvkdxVals S L W η N es (fun x => μ (PB + x)) := by
  have V := sr2lvkdx_vals hL W hη hdom
  have g : ∀ x, x < sr2lvkdqNp L.nb → μ (PB + x) = sr2lvkdxG L W η N es x :=
    fun x hx => sr2lvkdpa_get hS hx
  have hE : sr2lvkdqE L.nb = 10 + 5 * L.nb := rfl
  have hNp : sr2lvkdqNp L.nb = 26 + 8 * L.nb := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, V.ks_le⟩
  all_goals first
    | (obtain ⟨ie, h1, h2⟩ := V.ie
       exact ⟨ie, by rw [g _ (by rw [hE, hNp]; omega)]; exact h1, h2⟩)
    | (rw [g _ (by have := j.isLt; rw [hNp]; omega)])
    | (rw [g _ (by have := j.isLt; rw [hE, hNp]; omega)])
    | (rw [g _ (by rw [hE, hNp]; omega)])
    | (rw [g _ (by rw [hNp]; omega)])
  exacts [V.nd, V.rad, V.si, V.n, V.nK, V.mF j, V.fF j, V.mO j, V.fO j, V.ns j, V.bt, V.nf, V.ff,
    V.no, V.fo, V.t, V.nc, V.pH, V.pL, V.nT, V.offF j, V.offO j, V.ks j]

/-- **(a) The G-procedure hypothesis** from the stored param block. -/
theorem sr2lvkdpa_at {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {μ : ℕ → ℤ} {PB : ℕ}
    (hS : Seg μ PB (sr2lvkdqPar L W η N es)) :
    Sr2lvkdgpAt μ PB (sr2lvkdGeoOf L W N es) := by
  have V := sr2lvkdpa_vals hL W hη hdom hS
  have hE : sr2lvkdtE L.nb = sr2lvkdqE L.nb := rfl
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun j => ?_,
    fun j => ?_⟩, V.nK, ?_, ?_, ?_⟩
  · have := V.mF j; rw [show 10 + 5 * j.val = 10 + j.val * 5 by ring] at this; exact this
  · have := V.fF j; rw [show 10 + 5 * j.val + 1 = 11 + j.val * 5 by ring] at this; exact this
  · have := V.mO j; rw [show 10 + 5 * j.val + 2 = 12 + j.val * 5 by ring] at this; exact this
  · have := V.fO j; rw [show 10 + 5 * j.val + 3 = 13 + j.val * 5 by ring] at this; exact this
  · rw [hE]; exact V.bt
  · rw [hE]; exact V.nf
  · rw [hE]; exact V.no
  · rw [hE]; exact V.nc
  · have := V.offF j; rw [hE, show sr2lvkdqE L.nb + 16 + j.val * 3 =
      sr2lvkdqE L.nb + 16 + 3 * j.val by ring]; exact this
  · have := V.offO j; rw [hE, show sr2lvkdqE L.nb + 17 + j.val * 3 =
      sr2lvkdqE L.nb + 16 + 3 * j.val + 1 by ring]; exact this
  · rw [hE]; exact V.ff
  · rw [hE]; exact V.fo
  · rw [hE]; exact V.nT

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
# Dense visible kind RAM: the wFrame core (`ModSr2LayVisKindDenseRamWf`)

Prefix `sr2lvkdwf`. The dense frame core `sr2lvkdwfBody` (args `[PB, FR, OUT, POOL, numR, numJ,
nP]`): with the param block at `PB` and the frame digits at `FR`, it runs the G procedure at
`PG = PB + sr2lvkdtLen nb` (the tag reader reaches 2 cells past the param block), reads `ie`, `t`,
computes `Wb = nK + Bt + log₂(numR + numJ + nP) + 1` and runs the generic frame procedure
`sr2lvkdfw_meets` with scratch from the end of the geometry block.

* `sr2lvkdwfGLib nb b iDiv`: the 11 procedures of the G procedure (entry `b`).
* **`sr2lvkdwf_meets`**: writes `sr2lvgFrame (G.par (sr2lveWordN φ)) ent t π` at `OUT` (the dense
  family's `frame φ`), returns its end, keeps every cell below `OUT`. Word and space bounds are
  explicit hypotheses (to be met under restricted limits, `sr2lvkdfw_restrict`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The G-procedure block. -/
def sr2lvkdwfGLib (nb b iDiv : ℕ) : List Stmt :=
  [sr2lvkdgpBody nb (b + 1) (b + 2) (b + 3), sr2lvkdptBody, sr2lvkdtlBody nb (b + 4) (b + 5),
   sr2lvkdslBody (b + 9), sr2lvkdtBody nb (b + 6), sr2lvkdrkBody,
   sr2lvkdhsBody iDiv (b + 7) (b + 8), sr2lvkdhrBody, sr2lvkdeBody, sr2lvkdsgBody nb (b + 10),
   sr2lvkdctBody]

/-- `Wb`. -/
def sr2lvkdwfWb {nb : ℕ} (G : Sr2lvkdGeo nb) (numR numJ nP : ℕ) : ℕ :=
  G.nK + G.Bt + Nat.log2 (numR + numJ + nP) + 1

/-- The core. Args `[PB, FR, OUT, POOL, numR, numJ, nP]`; locals `7 PG, 8 SCR, 9 ie, 10 t,
11 Wb`. -/
def sr2lvkdwfBody (nb iGp iLog iFw : ℕ) : Stmt :=
  .set 7 (v 0 +' k (sr2lvkdtLen nb)) ;;
  .call iGp [v 0, v 1, v 7] 8 ;;
  .set 9 (M (v 0 +' k (sr2lvkdtE nb + 6))) ;;
  .set 10 (M (v 0 +' k (sr2lvkdtE nb + 5))) ;;
  .call iLog [v 4 +' v 5 +' v 6] 11 ;;
  .set 11 (M (v 0 +' k 4) +' M (v 0 +' k (sr2lvkdtE nb)) +' v 11 +' k 1) ;;
  .call iFw [v 7, v 3, v 4, v 5, v 6, v 11, v 9, v 10, v 8, v 2] 0

/-- Time of the core. -/
def sr2lvkdwfT {nb : ℕ} (G : Sr2lvkdGeo nb) (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdgpT G + srLog2Steps (numR + numJ + nP) +
    sr2lvkdfwT numR numJ nP (sr2lvkdwfWb G numR numJ nP) + 100

/-- The scratch extent of the core above `PB`. -/
def sr2lvkdwfLen {nb : ℕ} (G : Sr2lvkdGeo nb) (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdtLen nb + sr2lvkdgpLen G +
    sr2lvkdfwLen (sr2lvkdwfWb G numR numJ nP) numR numJ nP (sr2lvgSL numJ nP)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The dense frame core meets** its contract. -/
theorem sr2lvkdwf_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    {lim : Limits} {P : Program} {p d bG bF iDiv iLog iBits iLow iPass : ℕ}
    (hp : P[p]? = some (sr2lvkdwfBody L.nb bG iLog bF))
    (hG : ∀ i < 11, P[bG + i]? = (sr2lvkdwfGLib L.nb bG iDiv)[i]?)
    (hF : ∀ i < 20, P[bF + i]? = (sr2lvkdfwLib bF iDiv iBits iLow iPass)[i]?)
    (hdv : P[iDiv]? = some srDivNatBody) (hlg : P[iLog]? = some srLog2Body)
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hps : P[iPass]? = some sr2lkrePassBody) (hd : d + 10 < lim.depth)
    {μ : ℕ → ℤ} {PB FR OUT POOL numR numJ nP : ℕ}
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    {π : Fin numJ → Fin nP}
    (hseg : Seg μ PB (sr2lvkdqPar L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ OUT)
    (hpa : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPO : POOL + numJ ≤ OUT)
    (hP0 : 0 < nP) (hEND : sr2lkrfwEnd OUT numR numJ nP 1 ≤ PB)
    (hsp : PB + sr2lvkdwfLen (sr2lvkdGeoOf L W N es) numR numJ nP ≤ lim.space)
    (hie : (sr2lvkdMenu L W).length ≤ lim.space)
    (ht : sr2lvkdT L W η N es ≤ lim.space)
    (hwG : (lim.space : ℤ) + 2 * 2 ^ ((sr2lvkdGeoOf L W N es).Bt + 1) +
      ((sr2lvkdGeoOf L W N es).nc + 1) * (sr2lvkdGeoOf L W N es).Bt +
      ((sr2lvkdGeoOf L W N es).nc + 1) + 1 ≤ lim.word)
    (hwF : (((2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 3) *
      2 ^ (2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2) : ℕ) : ℤ) +
      (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (OUT : ℤ), (POOL : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ)] μ
      (sr2lvkdwfT (sr2lvkdGeoOf L W N es) numR numJ nP)
      fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP 1 : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP 1) (sr2lvkdMenu L W)
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π) ∧
        ∀ a < OUT, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdwfBody sr2lvkdwfT
  have gG : ∀ i (hi : i < 11), P[bG + i]? = some ((sr2lvkdwfGLib L.nb bG iDiv)[i]'(by simp [sr2lvkdwfGLib]; omega)) :=
    fun i hi => by rw [hG i hi, List.getElem?_eq_getElem]
  have q0 : P[bG]? = some (sr2lvkdgpBody L.nb (bG + 1) (bG + 2) (bG + 3)) := gG 0 (by norm_num)
  have q1 := gG 1 (by norm_num); have q2 := gG 2 (by norm_num); have q3 := gG 3 (by norm_num)
  have q4 := gG 4 (by norm_num); have q5 := gG 5 (by norm_num); have q6 := gG 6 (by norm_num)
  have q7 := gG 7 (by norm_num); have q8 := gG 8 (by norm_num); have q9 := gG 9 (by norm_num)
  have q10 := gG 10 (by norm_num)
  simp only [sr2lvkdwfGLib, List.getElem_cons_succ, List.getElem_cons_zero] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  have V := sr2lvkdpa_vals hL W hη hdom hseg
  have hgeo := sr2lvkdpa_at hL W hη hdom hseg
  have hnb := hL.nb_pos
  have hbits := sr2lvkdbt_bits φ hdig
  set X := sr2lveWordN φ with hX
  unfold sr2lvkdwfLen at hsp
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hwF
  have hEO : OUT ≤ sr2lkrfwEnd OUT numR numJ nP 1 := by unfold sr2lkrfwEnd; omega
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkdtLen L.nb := ⟨_, rfl⟩
  have hPGz : (PG : ℤ) = PB + ((sr2lvkdtLen L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← hPG] at hsp
  have hspz : ((PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) + sr2lvkdfwLen (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numJ nP
      (sr2lvgSL numJ nP) : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) + sr2lvkdfwLen (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR
      numJ nP (sr2lvgSL numJ nP) ≤ lim.space by omega)
  have hPGs : (PG : ℤ) ≤ lim.space := by
    exact_mod_cast (show PG ≤ lim.space by omega)
  light_set (PG : ℤ) using hPGz
  -- the geometry
  have hnn : (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT ≤ (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb := Nat.le_mul_of_pos_right _ hnb
  have hLen : sr2lvkdgpLen (sr2lvkdGeoOf L W N es) = 11 + sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb +
      ((sr2lvkdGeoOf L W N es).Bt + 1) * ((sr2lvkdGeoOf L W N es).Bt + 1) := rfl
  have hGp := sr2lvkdgp_meets (lim := lim) (P := P) (d := d + 1) q0 q1 q2 q3 q4 q5 q6 hdv q7 q8
    q9 q10 (by omega) (μ := μ) (G := sr2lvkdGeoOf L W N es) (X := X) (PB := PB) (FR := FR) (PG := PG) hgeo
    hbits (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)
    (by omega) (by rw [hLen] at hsp; omega) hwG
  light_call hGp with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  obtain ⟨t5, t6, t7, t8, t9⟩ := hTabs
  have hk1' : ∀ a < PG, μ1 a = μ a := fun a ha => hk1 a (Or.inl ha)
  -- ie, t
  obtain ⟨ie, hie1, hie2⟩ := V.ie
  have hie3 : ie < (sr2lvkdMenu L W).length := (List.getElem?_eq_some_iff.mp hie2).1
  have hE : sr2lvkdqE L.nb = sr2lvkdtE L.nb := rfl
  have hEl : sr2lvkdtE L.nb + 18 ≤ sr2lvkdtLen L.nb := by unfold sr2lvkdtLen; omega
  have ie1 : μ1 (PB + (sr2lvkdtE L.nb + 6)) = (ie : ℤ) := by
    rw [hk1' _ (by omega)]; exact hie1
  have ie2 := sr2lvkdfp_ld (μ := μ1) (a := (PB : ℤ) + (((sr2lvkdtE L.nb : ℕ) : ℤ) + 6))
    (b := PB + (sr2lvkdtE L.nb + 6)) (by push_cast; ring) ie1
  have t1 : μ1 (PB + (sr2lvkdtE L.nb + 5)) = (sr2lvkdT L W η N es : ℤ) := by
    rw [hk1' _ (by omega)]; exact V.t
  have t2 := sr2lvkdfp_ld (μ := μ1) (a := (PB : ℤ) + (((sr2lvkdtE L.nb : ℕ) : ℤ) + 5))
    (b := PB + (sr2lvkdtE L.nb + 5)) (by push_cast; ring) t1
  have hiez : (ie : ℤ) ≤ lim.space := by exact_mod_cast (show ie ≤ lim.space by omega)
  have htz : (sr2lvkdT L W η N es : ℤ) ≤ lim.space := by exact_mod_cast ht
  light_set (ie : ℤ) using ie2, ie1
  light_set (sr2lvkdT L W η N es : ℤ) using t2, t1
  -- Wb
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + numJ + nP := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP := ⟨_, rfl⟩
  rw [← hWb] at hwF hsp
  have eWb : Wb = (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt + Nat.log2 n0 + 1 := by rw [hWb, hn0]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWW : ((2 ^ Wb : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have h1 : 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : ((2 ^ Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast h1
    linarith
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have e2 : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans e2
    linarith
  have hLg := srLog2_meets (lim := lim) (P := P) (d := d + 1) (n := n0) (μ := μ1) hlg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + numJ + nP) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  rw [← hn0]
  light_call hLg using hn0e with r2 μ2 ⟨rfl, rfl⟩
  have nK1 : μ2 (PB + 4) = ((sr2lvkdGeoOf L W N es).nK : ℤ) := by rw [hk1' _ (by omega)]; exact V.nK
  have nK2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + 4) (b := PB + 4) (by push_cast; ring) nK1
  have bt1 : μ2 (PB + sr2lvkdtE L.nb) = ((sr2lvkdGeoOf L W N es).Bt : ℤ) := by rw [hk1' _ (by omega)]; exact V.bt
  have bt2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + ((sr2lvkdtE L.nb : ℕ) : ℤ))
    (b := PB + sr2lvkdtE L.nb) (by push_cast; ring) bt1
  have hWbz : (Wb : ℤ) = ((sr2lvkdGeoOf L W N es).nK : ℤ) + (sr2lvkdGeoOf L W N es).Bt + (Nat.log2 n0 : ℤ) + 1 := by rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.space + 2 ^ Wb := by
    have : Wb < 2 ^ Wb := Nat.lt_two_pow_self
    have : (Wb : ℤ) ≤ ((2 ^ Wb : ℕ) : ℤ) := by exact_mod_cast this.le
    push_cast at this; linarith
  have hWW' : (2 : ℤ) ^ Wb + lim.space ≤ lim.word := by push_cast at hWW; exact hWW
  light_set (Wb : ℤ) using nK2, nK1, bt2, bt1, hWbz
  -- the frame
  have hgK : 2 ^ ((sr2lvkdGeoOf L W N es).par X).nK = (sr2lvkdGeoOf L W N es).nT := rfl
  have hgF : ((sr2lvkdGeoOf L W N es).par X).NF = (sr2lvkdGeoOf L W N es).NF := rfl
  have hgO : ((sr2lvkdGeoOf L W N es).par X).NO = (sr2lvkdGeoOf L W N es).NO := rfl
  have hgk : ((sr2lvkdGeoOf L W N es).par X).nK = (sr2lvkdGeoOf L W N es).nK := rfl
  have hTT : sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO = 2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF) + 2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO) := rfl
  have hBt : (sr2lvkdGeoOf L W N es).Bt = (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO := rfl
  rw [hLen, hTT] at hsp
  have hnR : numR ≤ 2 ^ Wb := by omega
  have hnJ : numJ ≤ 2 ^ Wb := by omega
  have hnP : nP ≤ 2 ^ Wb := by omega
  have hFw := sr2lvkdfw_meets (lim := lim) (P := P) (b := bF) (d := d + 1) hF hdv hb hl hps
    (by omega) (μ := μ2) (g := (sr2lvkdGeoOf L W N es).par X) (sigOf := fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (X l₁) (X l₂))
    (nb := L.nb) (PG := PG) (PGE := PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es)) (SFT := PG + 11)
    (SOT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF) (RFT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO)
    (ROT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF)
    (SIGT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO)
    (PA := POOL) (numR := numR) (numJ := numJ) (nP := nP) (Wb := Wb) (ie := ie)
    (t := sr2lvkdT L W η N es) (SCR := PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es)) (OUT := OUT) (π := π)
    (menu := sr2lvkdMenu L W) (ent := sr2lvkdEnt L W η N es) hPL t5 t6 t7 t8 t9
    (by rw [hLen]; omega)
    (by rw [hgK, hgF, hgO, hLen, hTT]; omega) le_rfl ((sr2lvkdGeoOf L W N es).par_ok X)
    (by rw [hgk, hgF, hgO, eWb, hBt]; omega) hwF hie2 (by omega) ht
    (fun j => by rw [hk1' _ (by omega)]; exact hpa j) (by omega) hnR hnJ hnP hP0
    (by omega) (by rw [hLen, hTT]; omega)
  rw [← hWb]
  light_call hFw with r3 μ3 ⟨hr3, hloc, hk3⟩
  exact ⟨hr3, hloc, fun a ha =>
    (hk3 a (by rw [hLen]; omega) (Or.inl ha)).trans (hk1' a (by omega))⟩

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
# Dense visible kind RAM: the wFrame bounds (`ModSr2LayVisKindDenseRamWfB`)

Prefix `sr2lvkdwb`. Instance-uniform bounds for the dense frame core `sr2lvkdwf_meets`:
* `sr2lvkdwb_T_le`: the core time is at most `sr2lvkdwbT G A B` for `numR ≤ A`, `numJ ≤ B`,
  `nP ≤ B + 1` (monotone closed form);
* `sr2lvkdwb_t_le`: `t ≤ nb · cT · (log₂ N + 1)`;
* `sr2lvkdwb_cells`: the scratch extent, the menu length, `t` and the word excesses of the core sum
  to at most `polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) ps` (`ps = [N, numR, numI, numJ, 2^w]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkdwb_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

/-! ## 1. Time -/

/-- A monotone closed form of the generic frame time (`numR ≤ A`, `numJ ≤ B`, `nP ≤ B + 1`).
The MID loop over `SL × nP` is bounded by `SL · nP ≤ numJ + nP ≤ 2B + 1` (dense assembler, 2026-12-23;
the earlier `(B + 1)(B + 1)` would cost `N^{2(B−G)}`). -/
def sr2lvkdwbFwT (A B Wb : ℕ) : ℕ :=
  srDivNatSteps B 1 + sr2lvkdfwST Wb +
    (sr2lnkrfAllT A (B + 1) (sr2lvkdfqT' Wb) +
        ((2 * B + 1) * (sr2lvkdfmT Wb + 18) + 26 * (B + 1) + 8) + sr2lnkrfAllT A B 20 + 100) +
    (srDivNatSteps (B + 1) 1 + srDivNatSteps A 1 + sr2lkrfwT (A * (B + 1)) (A * B) 1 + 200) + 100

theorem sr2lvkdwb_fwT_le {numR numJ nP Wb A B Wb' : ℕ} (hR : numR ≤ A) (hJ : numJ ≤ B)
    (hP : nP ≤ B + 1) (hW : Wb ≤ Wb') :
    sr2lvkdfwT numR numJ nP Wb ≤ sr2lvkdwbFwT A B Wb' := by
  have hSL : numJ / nP + 1 ≤ B + 1 := by have := Nat.div_le_self numJ nP; omega
  have hmid : sr2lnkrfAllT (numJ / nP + 1) nP (sr2lvkdfmT Wb) ≤
      (2 * B + 1) * (sr2lvkdfmT Wb' + 18) + 26 * (B + 1) + 8 := by
    have h1 : (numJ / nP + 1) * nP ≤ 2 * B + 1 := by
      have := Nat.div_mul_le_self numJ nP; rw [add_mul, one_mul]; omega
    have hf : sr2lvkdfmT Wb + 18 ≤ sr2lvkdfmT Wb' + 18 := by unfold sr2lvkdfmT; omega
    unfold sr2lnkrfAllT sr2lnkrfRowT
    have e : (numJ / nP + 1) * (nP * (sr2lvkdfmT Wb + 18) + 8 + 18) + 8 =
        (numJ / nP + 1) * nP * (sr2lvkdfmT Wb + 18) + 26 * (numJ / nP + 1) + 8 := by ring
    rw [e]
    have := Nat.mul_le_mul h1 hf
    omega
  have hq : sr2lnkrfAllT numR nP (sr2lvkdfqT' Wb) ≤ sr2lnkrfAllT A (B + 1) (sr2lvkdfqT' Wb') := by
    unfold sr2lnkrfAllT sr2lnkrfRowT sr2lvkdfqT' sr2lvkdfpT; gcongr
  have h20 : sr2lnkrfAllT numR numJ 20 ≤ sr2lnkrfAllT A B 20 := by
    unfold sr2lnkrfAllT sr2lnkrfRowT; gcongr
  have hST : sr2lvkdfwST Wb ≤ sr2lvkdfwST Wb' := by
    unfold sr2lvkdfwST sr2lnkrfAllT sr2lnkrfRowT sr2lkrePowT; gcongr
  have hfw : sr2lkrfwT (numR * nP) (numR * numJ) 1 ≤ sr2lkrfwT (A * (B + 1)) (A * B) 1 := by
    unfold sr2lkrfwT; gcongr
  unfold sr2lvkdfwT sr2lvkdwbFwT sr2lvkdfwLT sr2lvkdfwHT
  simp only [srDivNatSteps, Nat.div_one]
  omega

/-- The closed-form core time. -/
def sr2lvkdwbT {nb : ℕ} (G : Sr2lvkdGeo nb) (A B : ℕ) : ℕ :=
  sr2lvkdgpT G + srLog2Steps (A + B + (B + 1)) +
    sr2lvkdwbFwT A B (G.nK + G.Bt + Nat.log2 (A + B + (B + 1)) + 1) + 100

theorem sr2lvkdwb_T_le {nb : ℕ} (G : Sr2lvkdGeo nb) {numR numJ nP A B : ℕ} (hR : numR ≤ A)
    (hJ : numJ ≤ B) (hP : nP ≤ B + 1) :
    sr2lvkdwfT G numR numJ nP ≤ sr2lvkdwbT G A B := by
  have hn : numR + numJ + nP ≤ A + B + (B + 1) := by omega
  have hl := sr2lvkdwb_log2_mono hn
  unfold sr2lvkdwfT sr2lvkdwbT
  have h1 : srLog2Steps (numR + numJ + nP) ≤ srLog2Steps (A + B + (B + 1)) := by
    unfold srLog2Steps; omega
  have h2 := sr2lvkdwb_fwT_le (Wb := sr2lvkdwfWb G numR numJ nP)
    (Wb' := G.nK + G.Bt + Nat.log2 (A + B + (B + 1)) + 1) hR hJ hP
    (by unfold sr2lvkdwfWb; omega)
  omega

/-! ## 2. The repetitions `t` -/

/-- The constant of `t`. -/
noncomputable def sr2lvkdwbCT (L : Sr2LaySpec) (η : ℚ) : ℕ :=
  ⌈1 + η / sr2LSlack⌉₊ + ⌈(2 * (L.nb : ℚ) + 4) / sr2LSlack⌉₊ + 1

theorem sr2lvkdwb_t_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) :
    sr2lvkdT L W η N es ≤ L.nb * (sr2lvkdwbCT L η * (Nat.log2 N + 1)) := by
  have hl0 := hL.lam_nonneg _ hdom
  have hl1 : ∀ j, L.lam (sr2lvkdXs N es) j ≤ 1 := fun j => by
    have hs := hL.lam_sum _ hdom
    have := Finset.single_le_sum (f := fun j => L.lam (sr2lvkdXs N es) j)
      (fun i _ => hl0 i) (Finset.mem_univ j)
    linarith
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  set q : ℚ := (Nat.log2 N : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack with hq
  have hq0 : 0 ≤ q := by
    have : 0 ≤ η / sr2LSlack := div_nonneg hη hσ.le
    have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := div_nonneg (by positivity) hσ.le
    have : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
    nlinarith
  have hqle : q ≤ ((sr2lvkdwbCT L η * (Nat.log2 N + 1) : ℕ) : ℚ) := by
    have a1 := Nat.le_ceil (1 + η / sr2LSlack)
    have a2 := Nat.le_ceil ((2 * (L.nb : ℚ) + 4) / sr2LSlack)
    have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ ⌈1 + η / sr2LSlack⌉₊ := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ ⌈(2 * (L.nb : ℚ) + 4) / sr2LSlack⌉₊ := Nat.cast_nonneg _
    unfold sr2lvkdwbCT
    push_cast
    rw [hq]
    nlinarith
  have hLr : sr2lvkdLr L η N = ((q : ℚ) : ℝ) := rfl
  have hNs : ∀ j, sr2lvkdNs L W η N es j ≤ sr2lvkdwbCT L η * (Nat.log2 N + 1) := fun j => by
    unfold sr2lvkdNs sr2lnkNs
    rw [Nat.ceil_le, hLr]
    have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hql : (q : ℝ) ≤ ((sr2lvkdwbCT L η * (Nat.log2 N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hqle
    have hl0' : (0 : ℝ) ≤ ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) := by exact_mod_cast hl0 j
    have hl1' : ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hl1 j
    have hlq : ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * (q : ℝ) ≤ q := by nlinarith
    refine le_trans ?_ hql
    rcases Nat.eq_zero_or_pos (sr2lvkdM L W) with h0 | h0
    · rw [h0]; simp; first | exact hq0' | exact hq0
    · have h1 : (1 : ℝ) ≤ (sr2lvkdM L W : ℝ) := by exact_mod_cast h0
      exact (div_le_self (by positivity) h1).trans hlq
  unfold sr2lvkdT sr2itRep
  refine (Nat.div_le_self _ _).trans ?_
  calc ∑ j, sr2lvkdNs L W η N es j ≤ ∑ _j : Fin L.nb, sr2lvkdwbCT L η * (Nat.log2 N + 1) :=
        Finset.sum_le_sum fun j _ => hNs j
    _ = _ := by simp

/-! ## 3. Cells -/

/-- The word excess of the G procedure. -/
def sr2lvkdwbXG {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  2 * 2 ^ (G.Bt + 1) + (G.nc + 1) * G.Bt + G.nc + 2

/-- The word excess of the frame procedure. -/
def sr2lvkdwbXF (Wb : ℕ) : ℕ := (2 * Wb + 3) * 2 ^ (2 * Wb + 2)

/-- Everything the core needs above `PB`: scratch, menu, `t`, word excesses. -/
noncomputable def sr2lvkdwbX (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdwfLen (sr2lvkdGeoOf L W N es) numR numJ nP + (sr2lvkdMenu L W).length +
    sr2lvkdT L W η N es + sr2lvkdwbXG (sr2lvkdGeoOf L W N es) +
    sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)

/-- The exponent of the cell bound. -/
noncomputable def sr2lvkdwbS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  21000 + 10 * L.nb + (sr2lvkdMenu L W).length + L.nb * sr2lvkdwbCT L η

/-- The degree of the cell bound. -/
noncomputable def sr2lvkdwbK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  4 * (sr2lvkdszK L + sr2lvkdszB L W + 1)

theorem sr2lvkdwb_pow_log (N c : ℕ) : 2 ^ (c * Nat.log2 N) ≤ (N + 1) ^ c := by
  rw [mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · exact (Nat.log2_self_le (by omega)).trans (Nat.le_succ N)

theorem sr2lvkdwb_log2_le (N : ℕ) : Nat.log2 N ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · exact (Nat.lt_two_pow_self).le.trans (Nat.log2_self_le (by omega))

set_option maxHeartbeats 4000000 in
/-- **The cell bound.** -/
theorem sr2lvkdwb_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP0 : 0 < nP)
    (hP1 : nP ≤ numJ + 1) :
    sr2lvkdwbX L W η N es numR numJ nP ≤
      polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] := by
  set G := sr2lvkdGeoOf L W N es with hG
  set U := ([N, numR, numI, numJ, 2 ^ w].map (· + 1)).prod with hU
  have hUe : U = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by
    rw [hU]; simp
  have p1 : 1 ≤ numI + 1 := by omega
  have p2 : 1 ≤ 2 ^ w + 1 := Nat.le_add_left 1 _
  have p3 : 1 ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p4 : 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hUN : N + 1 ≤ U := by rw [hUe]; exact Nat.le_mul_of_pos_right _ p4
  have hUR : numR + 1 ≤ U := by
    rw [hUe]; exact (Nat.le_mul_of_pos_right _ p3).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hUJ : numJ + 1 ≤ U := by
    rw [hUe]
    calc numJ + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_right _ p2
      _ ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ U := by omega
  set cK := sr2lvkdszK L
  set cB := sr2lvkdszB L W
  set A := U ^ (cK + cB + 1) with hA
  have hUA : U ≤ A := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ A := Nat.pow_le_pow_right hU1 (by omega)
  -- the geometry
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := sr2lvkdsz_Bt hL W hdom
  have hnT : G.nT ≤ U ^ cK := by
    have : G.nT = 2 ^ G.nK := rfl
    rw [this]
    exact (Nat.pow_le_pow_right (by norm_num) hK).trans
      ((sr2lvkdwb_pow_log N cK).trans (Nat.pow_le_pow_left hUN cK))
  have h2B : 2 ^ G.Bt ≤ U ^ cB :=
    (Nat.pow_le_pow_right (by norm_num) hB).trans
      ((sr2lvkdwb_pow_log N cB).trans (Nat.pow_le_pow_left hUN cB))
  have hKA : U ^ cK ≤ A := Nat.pow_le_pow_right hU1 (by omega)
  have hBA : U ^ cB ≤ A := Nat.pow_le_pow_right hU1 (by omega)
  have hnTA : G.nT ≤ A := hnT.trans hKA
  have h2BA : 2 ^ G.Bt ≤ A := h2B.trans hBA
  have hBtA : G.Bt ≤ A := (Nat.lt_two_pow_self).le.trans h2BA
  have hnc : G.nc ≤ A := (sr2lvkdsz_nc L W N es).trans
    ((sr2lvkdwb_log2_le N).trans (by omega))
  have hBt : G.Bt = G.NF + G.NO := rfl
  -- Wb
  set n0 := numR + numJ + nP with hn0
  have hn01 : n0 ≠ 0 := by omega
  have hn0U : n0 ≤ 3 * U := by omega
  have hl2 : 2 ^ (Nat.log2 n0 + 1) ≤ 6 * U := by
    rw [pow_succ]; have := Nat.log2_self_le hn01; omega
  set Wb := sr2lvkdwfWb G numR numJ nP with hWb
  have eWb : Wb = G.nK + G.Bt + (Nat.log2 n0 + 1) := by
    rw [hWb]; unfold sr2lvkdwfWb; rw [← hn0]; omega
  have h2W : 2 ^ Wb ≤ 6 * A := by
    rw [eWb, pow_add, pow_add]
    have e : A = U ^ cK * U ^ cB * U := by rw [hA, pow_add, pow_add, pow_one]
    have : 2 ^ G.nK * 2 ^ G.Bt * 2 ^ (Nat.log2 n0 + 1) ≤ U ^ cK * U ^ cB * (6 * U) :=
      Nat.mul_le_mul (Nat.mul_le_mul hnT h2B) hl2
    rw [e]; nlinarith
  have hWA : Wb ≤ 6 * A := (Nat.lt_two_pow_self).le.trans h2W
  have hXF : sr2lvkdwbXF Wb ≤ 20736 * A ^ 4 := by
    unfold sr2lvkdwbXF
    have e1 : 2 * Wb + 3 ≤ 2 ^ (2 * Wb + 2) := by
      have := Nat.lt_two_pow_self (n := 2 * Wb + 2); omega
    have e2 : 2 ^ (2 * Wb + 2) = 4 * (2 ^ Wb) ^ 2 := by rw [pow_add, pow_mul']; ring
    calc (2 * Wb + 3) * 2 ^ (2 * Wb + 2) ≤ 2 ^ (2 * Wb + 2) * 2 ^ (2 * Wb + 2) :=
          Nat.mul_le_mul_right _ e1
      _ = 16 * (2 ^ Wb) ^ 4 := by rw [e2]; ring
      _ ≤ 16 * (6 * A) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2W 4)
      _ = 20736 * A ^ 4 := by ring
  -- t
  have ht := sr2lvkdwb_t_le hL W hη hdom
  have hlN : Nat.log2 N + 1 ≤ A := by have := sr2lvkdwb_log2_le N; omega
  -- the bound
  have hA1 : 1 ≤ A := hU1.trans hUA
  have hA4 : A ≤ A ^ 4 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
  have hA24 : A * A ≤ A ^ 4 := by
    calc A * A = A ^ 2 := (pow_two A).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
  have hPB : polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] =
      2 ^ sr2lvkdwbS L W η * A ^ 4 := by
    show 2 ^ sr2lvkdwbS L W η * U ^ (4 * (cK + cB + 1)) = 2 ^ sr2lvkdwbS L W η * A ^ 4
    rw [hA, ← pow_mul, mul_comm (cK + cB + 1) 4]
  rw [hPB]
  have hS2 : sr2lvkdwbS L W η ≤ 2 ^ sr2lvkdwbS L W η := (Nat.lt_two_pow_self).le
  set P4 := A ^ 4
  have hSL : (numJ / nP + 1) * nP ≤ numJ + nP := by
    rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self numJ nP; omega
  have m1 : G.nT * G.NF + G.nT * G.NO ≤ P4 := by
    rw [← Nat.mul_add, ← hBt]; exact (Nat.mul_le_mul hnTA hBtA).trans hA24
  have m2 : G.nT * G.nT * L.nb ≤ L.nb * P4 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hnTA hnTA).trans hA24)
  have m3 : (G.Bt + 1) * (G.Bt + 1) ≤ 4 * P4 := by
    have : (G.Bt + 1) * (G.Bt + 1) ≤ (2 * A) * (2 * A) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have m4 : numR * nP ≤ P4 := (Nat.mul_le_mul (show numR ≤ A by omega) (show nP ≤ A by omega)).trans hA24
  have m5 : numR * numJ ≤ P4 := (Nat.mul_le_mul (show numR ≤ A by omega) (show numJ ≤ A by omega)).trans hA24
  have m6 : (G.nc + 1) * G.Bt ≤ 2 * P4 := by
    have : (G.nc + 1) * G.Bt ≤ (2 * A) * A := Nat.mul_le_mul (by omega) hBtA
    nlinarith
  have m7 : sr2lvkdT L W η N es ≤ L.nb * sr2lvkdwbCT L η * P4 := by
    refine ht.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hlN.trans hA4))
  have m8 : 2 ^ (G.Bt + 1) ≤ 2 * P4 := by rw [pow_succ]; omega
  have hX : sr2lvkdwbX L W η N es numR numJ nP ≤ sr2lvkdwbS L W η * P4 := by
    unfold sr2lvkdwbX sr2lvkdwfLen sr2lvkdgpLen sr2lvkdwbXG sr2lvkdfwLen sr2lvkdtLen sr2lvkdtE
      sr2lvkdtlTT
    rw [← hG, ← hWb]
    unfold sr2lvkdwbS sr2lvgSL
    have hM : (sr2lvkdMenu L W).length ≤ (sr2lvkdMenu L W).length * P4 :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hnb : L.nb ≤ L.nb * P4 := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  exact hX.trans (Nat.mul_le_mul_right _ hS2)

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
# Dense visible kind RAM: the wFrame consumer (`ModSr2LayVisKindDenseRamWfC`)

Prefix `sr2lvkdwc`. The dense `wFrame` consumer in the `Sr2lkrwParts` shape, for an arbitrary
program `Q` holding the code block `sr2lvkdwcCode nb m b iDiv iLog` (36 procedures, entry `b`) and
`srDivNat`, `srLog2` at `iDiv`, `iLog`:
* the body calls the core `sr2lvkdwf_meets` with `PB = OUT + bnd` (the param block), under the
  space restricted to `PB + X` (`sr2lvkdfw_restrict`; X = scratch, menu, `t`), so that all the
  word bounds come from the cells of the need;
* need `sr2lvkdwcNeed L W η` (`PolyNeedN`), time `sr2lvkdwcT S L W η` (via `Sr2lcPre.size`),
  output bound `c ≥ 20`, `d ≥ 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The consumer body: args `sr2lcArgs ++ [FR, OUT] ++ es ++ [PB]`. -/
def sr2lvkdwcBody (m iCore : ℕ) : Stmt :=
  .call iCore [v (16 + m), v 14, v 15, v 12, v 1, v 3, v 11] 0

/-- The code block (entry `b`). -/
def sr2lvkdwcCode (nb m b iDiv iLog : ℕ) : List Stmt :=
  [sr2lvkdwcBody m (b + 1), sr2lvkdwfBody nb (b + 2) iLog (b + 13)] ++
    sr2lvkdwfGLib nb (b + 2) iDiv ++ sr2lvkdfwLib (b + 13) iDiv (b + 33) (b + 34) (b + 35) ++
    [sr2lkreBitsBody, sr2lkreLowBody, sr2lkrePassBody]

theorem sr2lvkdwc_code_len (nb m b iDiv iLog : ℕ) : (sr2lvkdwcCode nb m b iDiv iLog).length = 36 := by
  simp [sr2lvkdwcCode, sr2lvkdwfGLib, sr2lvkdfwLib]

/-- The need. -/
noncomputable def sr2lvkdwcNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) ps, 12⟩

theorem sr2lvkdwc_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    PolyNeedN (sr2lvkdwcNeed L W η) := by
  refine ⟨sr2lvkdwbS L W η, sr2lvkdwbK L W, fun ps => ⟨Nat.zero_le _, le_rfl, ?_⟩⟩
  show 12 ≤ polyBound _ _ ps
  have h1 : 1 ≤ (ps.map (· + 1)).prod ^ sr2lvkdwbK L W := by
    have := Light.one_le_polyBound 0 (sr2lvkdwbK L W) ps; simpa [polyBound] using this
  have h2 : 12 ≤ 2 ^ sr2lvkdwbS L W η := by
    have : 21000 ≤ sr2lvkdwbS L W η := by unfold sr2lvkdwbS; omega
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ _ by omega))
  unfold polyBound
  nlinarith

/-- The time. -/
noncomputable def sr2lvkdwcT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdwbT (sr2lvkdGeoOf L W N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) + 100

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The dense wFrame consumer meets** its contract. -/
theorem sr2lvkdwc_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {Q : Program} {b iDiv iLog c d : ℕ}
    (hQ : ∀ i < 36, Q[b + i]? = (sr2lvkdwcCode L.nb m b iDiv iLog)[i]?)
    (hdv : Q[iDiv]? = some srDivNatBody) (hlg : Q[iLog]? = some srLog2Body)
    (hc : 20 ≤ c) (hd : 2 ≤ d)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ OUT)
    (hseg : Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es))
    (hneed : (sr2lvkdwcNeed L W η (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)])
      μ (sr2lvkdwcT S L W η N es)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
        END ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcFrameLoc μ' OUT END (sr2lvkdMenu L W)
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π) ∧
        ∀ a < OUT, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  set bnd := sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) with hbnd
  set PB := OUT + bnd with hPB
  obtain ⟨hpa, -, -, hP0, hP1, -⟩ := hpre.pool
  have hPO := hpre.pool_below
  -- sizes
  obtain ⟨hsR, -, hsJ, -, -⟩ := hpre.size
  have hT := sr2lvkdwb_T_le (sr2lvkdGeoOf L W N es) hsR hsJ (show nP ≤ _ + 1 by omega)
  -- the restricted space
  set X := sr2lvkdwfLen (sr2lvkdGeoOf L W N es) numR numJ nP + (sr2lvkdMenu L W).length + sr2lvkdT L W η N es with hX
  have hcells := sr2lvkdwb_cells hL W hη.le hdom (numR := numR) (numI := numI) (numJ := numJ) (w := w) (nP := nP) hP0 hP1
  have hok := hneed.cells
  have hsw := hneed.space
  have hdep := hneed.depth
  simp only [sr2lvkdwcNeed] at hok hdep
  unfold sr2lvkdwbX at hcells
  set C := polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w]
  have hSp : PB + X ≤ lim.space := by omega
  have hXG : ((PB + X + sr2lvkdwbXG (sr2lvkdGeoOf L W N es) + sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) : ℕ) : ℤ) ≤
      lim.word := le_trans (by exact_mod_cast (show PB + X + sr2lvkdwbXG (sr2lvkdGeoOf L W N es) +
        sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) ≤ lim.space by omega)) hsw
  -- the output bound
  have hEND : sr2lkrfwEnd OUT numR numJ nP 1 ≤ PB := by
    have hsum : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = N + numR + numI + numJ + 2 ^ w + 1 := by
      simp [sr2lkrwSum]
    obtain ⟨T, hT⟩ : ∃ T, T = sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
    rw [← hT] at hsum
    have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hT1 : 1 ≤ T := by omega
    have hT2 : T * T ≤ T ^ d := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hT1 hd
    have e1 : numR * nP ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
    have e2 : numR * numJ ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
    have e3 : 1 ≤ T * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e4 : 20 * T ^ d ≤ c * T ^ d := Nat.mul_le_mul_right _ hc
    unfold sr2lkrfwEnd
    rw [hPB, hbnd]; unfold sr2lkrwBnd
    rw [← hT]
    omega
  have hEO : OUT ≤ sr2lkrfwEnd OUT numR numJ nP 1 := by unfold sr2lkrfwEnd; omega
  -- run under the restricted limits
  have hrun : Meets { lim with space := PB + X } Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)])
      μ (sr2lvkdwfT (sr2lvkdGeoOf L W N es) numR numJ nP + 100)
      (fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP 1 : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP 1) (sr2lvkdMenu L W)
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π) ∧
        ∀ a < OUT, μ' a = μ a) := by
    have gQ : ∀ i (hi : i < 36), Q[b + i]? = some ((sr2lvkdwcCode L.nb m b iDiv iLog)[i]'(by
        rw [sr2lvkdwc_code_len]; exact hi)) :=
      fun i hi => by rw [hQ i hi, List.getElem?_eq_getElem]
    have q0 : Q[b]? = some (sr2lvkdwcBody m (b + 1)) := gQ 0 (by norm_num)
    have q1 : Q[b + 1]? = some (sr2lvkdwfBody L.nb (b + 2) iLog (b + 13)) := gQ 1 (by norm_num)
    have hc : sr2lvkdwcCode L.nb m b iDiv iLog =
        [sr2lvkdwcBody m (b + 1), sr2lvkdwfBody L.nb (b + 2) iLog (b + 13)] ++
          (sr2lvkdwfGLib L.nb (b + 2) iDiv ++ (sr2lvkdfwLib (b + 13) iDiv (b + 33) (b + 34) (b + 35) ++
            [sr2lkreBitsBody, sr2lkreLowBody, sr2lkrePassBody])) := by
      simp [sr2lvkdwcCode, List.append_assoc]
    have qG : ∀ i < 11, Q[b + 2 + i]? = (sr2lvkdwfGLib L.nb (b + 2) iDiv)[i]? := fun i hi => by
      rw [show b + 2 + i = b + (2 + i) by omega, hQ _ (by omega), hc,
        List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [sr2lvkdwfGLib]; omega)]
      congr 1; simp
    have qF : ∀ i < 20, Q[b + 13 + i]? = (sr2lvkdfwLib (b + 13) iDiv (b + 33) (b + 34) (b + 35))[i]? :=
      fun i hi => by
        rw [show b + 13 + i = b + (13 + i) by omega, hQ _ (by omega), hc,
          List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp [sr2lvkdwfGLib]; omega),
          List.getElem?_append_left (by simp [sr2lvkdwfGLib, sr2lvkdfwLib]; omega)]
        congr 1; simp [sr2lvkdwfGLib]; omega
    have qb : Q[b + 33]? = some sr2lkreBitsBody := by
      rw [hQ 33 (by norm_num)]; simp [sr2lvkdwcCode, sr2lvkdwfGLib, sr2lvkdfwLib]
    have ql : Q[b + 34]? = some sr2lkreLowBody := by
      rw [hQ 34 (by norm_num)]; simp [sr2lvkdwcCode, sr2lvkdwfGLib, sr2lvkdfwLib]
    have qp : Q[b + 35]? = some sr2lkrePassBody := by
      rw [hQ 35 (by norm_num)]; simp [sr2lvkdwcCode, sr2lvkdwfGLib, sr2lvkdfwLib]
    have hcore := sr2lvkdwf_meets hL W hη hdom (lim := { lim with space := PB + X }) (d := dp + 1)
      (iDiv := iDiv) q1 qG qF hdv hlg qb ql qp (by simp only; omega) (μ := μ) (PB := PB)
      (FR := FR) (OUT := OUT) (POOL := POOL) (numR := numR) (numJ := numJ) (nP := nP) φ (π := π)
      hseg hdig hFR hpa (by omega) hP0 hEND (by simp only; omega) (by simp only; omega)
      (by simp only; omega)
      (by
        simp only
        have := hXG; unfold sr2lvkdwbXG at this; push_cast at this ⊢
        have : (0 : ℤ) ≤ ((sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast at this; linarith)
      (by
        simp only
        have := hXG; unfold sr2lvkdwbXF at this; push_cast at this ⊢
        have : (0 : ℤ) ≤ ((sr2lvkdwbXG (sr2lvkdGeoOf L W N es) : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast at this; linarith)
    refine Meets.of_body q0 ?_
    set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
    have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
    have hF : frame vals 14 = (FR : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
      simp
    have hO : frame vals 15 = (OUT : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
      simp
    have hP : frame vals (16 + m) = (PB : ℤ) := by
      simp only [frame, List.getD_eq_getElem?_getD]
      rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
      simp [h14, hm, show 16 + m - (14 + (m + 1 + 1)) = 0 by omega]
    have hR : frame vals 1 = (numR : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hJ : frame vals 3 = (numJ : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hN : frame vals 11 = (nP : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hPl : frame vals 12 = (POOL : ℤ) := by
      simp only [hvals, frame, List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    unfold sr2lvkdwcBody
    have hdl : ({ lim with space := PB + X } : Limits).depth = lim.depth := rfl
    have hF' : vals[14]?.getD 0 = (FR : ℤ) := by
      have := hF; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hO' : vals[15]?.getD 0 = (OUT : ℤ) := by
      have := hO; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hR' : vals[1]?.getD 0 = (numR : ℤ) := by
      have := hR; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hJ' : vals[3]?.getD 0 = (numJ : ℤ) := by
      have := hJ; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hN' : vals[11]?.getD 0 = (nP : ℤ) := by
      have := hN; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hPl' : vals[12]?.getD 0 = (POOL : ℤ) := by
      have := hPl; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hP' : vals[16 + m]?.getD 0 = (PB : ℤ) := by
      have := hP; simp only [frame, List.getD_eq_getElem?_getD] at this; exact this
    have hRn : numR ≤ numR * nP := Nat.le_mul_of_pos_right _ hP0
    have hEnd' : OUT + 12 + 3 * (numR * nP) + numR * numJ + 1 = sr2lkrfwEnd OUT numR numJ nP 1 := rfl
    light_call hcore using hP, hF, hO, hPl, hR, hJ, hN, hP', hF', hO', hPl', hR', hJ', hN' with r μ' ⟨hr, hloc, hk⟩
    exact ⟨hr, hloc, hk⟩
  have hres := sr2lvkdfw_restrict hSp hrun
  have hres' := hres.mono_time (show sr2lvkdwfT (sr2lvkdGeoOf L W N es) numR numJ nP + 100 ≤ sr2lvkdwcT S L W η N es by
    unfold sr2lvkdwcT sr2lvkdXs; omega)
  obtain ⟨body, hb, σ', c', he, hc', ⟨h1, h2, h3⟩, -⟩ := hres'
  exact ⟨body, hb, σ', c', he, hc', _, h1, hEO, hEND, h2, h3⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkdam`. The assembly of `sr2lvkd_ram` (ModSr2LayVisKindDenseRamAsm) builds one
`Sr2lkrwParts` per `0 < η ≤ 1` from
* the λ program (`Sr2LamImpl`, unpacked by `sr2lvkdk_lam`);
* the param procedure and `dims` (ModSr2LayVisKindDenseRamProg: program `sr2lvkdkP L W η m Pl il Cs`,
  `log2 = nl`, `div = nl + 1`, `pow2 = nl + 2`, `iPar = nl + 3`, `iDm = nl + 4`, `nl = Pl.length`);
* the wFrame consumer `sr2lvkdwc_meets` (ModSr2LayVisKindDenseRamWfC, proved; code
  `sr2lvkdwcCode L.nb m (nl + 6) (nl + 1) nl`, 36 procedures);
* three **packages** (below): pe, wEdges, wTups.

**The program layout** (fixed): `Cs = pe :: (FC ++ (EC ++ TC))`, so
`iPe = nl + 5` (the pe body), the frame code at `bF = nl + 6` (36 procedures), the edge code at
`bE = nl + 42`, the tups code at `bT = bE + |EC|`. The entry of a code block is its first procedure.

**A package** gives its code `code η nl b : List Stmt` (placed at `b, b+1, …`; `nl` locates
`srLog2Body`, `srDivNatBody`, `paPow2Body` at `nl, nl+1, nl+2`). The pe package gives a single
body `body η nl` (at `nl + 5`). Its `meets` gives the field contract (`Sr2lkrwParts.pe/wEdges/wTups`
with `P ++ R` replaced by **any** program `Q` with `Sr2lvkdamAt Q nl b code`), for every output bound
`c (Σps+1)^d` with `c ≥ c0 η`, `d ≥ d0 η`, at the dense param block `sr2lvkdqPar L W η` (length
`sr2lvkdqNp L.nb`; the consumer need sits at `PB + sr2lvkdqNp L.nb`).
**Word pitfall:** `Need.Ok` gives only `space ≤ word`; put every word bound into `need.cells` and run
under the restricted space (`sr2lvkdfw_restrict`).

Stubs (owners):
* `sr2lvkdam_tu` (wTups adapter owner a87ab452e7e1dd9b1);
* `sr2lvkdam_frcost` (the cost of the proved wFrame consumer) and `sr2lvkdam_tpar` (the param
  procedure is polylogarithmic): dense assembler, ModSr2LayVisKindDenseRamCost*.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shape of a field contract: `(η, Q, index, c, d, needC, T, N0)`. -/
abbrev Sr2lvkdamField :=
  ℚ → Program → ℕ → ℕ → ℕ → (List ℕ → Need) → (ℕ → List ℕ → ℕ) → ℕ → Prop

section Contracts

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- **The `pe` contract** (the `pe` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lvkdamPeC : Sr2lvkdamField := fun η Q iPe c d needC Tpe N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
    pre.length ≤ (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
    (∀ x ∈ pre, x < (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad) →
    Sr2lcDigitsAt μ FR pre →
    FR + (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
    Seg μ (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp →
    Meets lim Q iPe dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tpe N es)
      (fun res μ' =>
        res = ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
        ∀ a < BASE, μ' a = μ a)

/-- **The `wEdges` contract** (the `wEdges` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lvkdamEdC : Sr2lvkdamField := fun η Q iEd c d needC Ted N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
    (φ : Fin (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
    (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC →
    OUTC < EDG →
    Seg μ (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp →
    Meets lim Q iEd dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ted N es)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
          ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ
            sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a))

/-- **The `wTups` contract** (the `wTups` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lvkdamTuC : Sr2lvkdamField := fun η Q iTu c d needC Ttu N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
    (φ : Fin (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (ξ : ℕ → ZMod (2 ^ w)),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
    Sr2lcPhasesAt μ PH
      ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp →
    Meets lim Q iTu dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ttu N es)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2TupMemLoc μ' TUP TEND
          ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
        ∀ a < TUP, μ' a = μ a)

end Contracts

/-- The cost exponent `F − d + kη η` of the dense kind (`kη = sr2lvkdKeta L W`). -/
noncomputable def sr2lvkdamE (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + sr2lvkdKeta L W * η

/-- **The located code facts** of a package at `(nl, b)`: the three library procedures at
`nl, nl+1, nl+2` and the code at `b, b+1, …`. -/
def Sr2lvkdamAt (Q : Program) (nl b : ℕ) (code : List Stmt) : Prop :=
  Q[nl]? = some srLog2Body ∧ Q[nl + 1]? = some srDivNatBody ∧ Q[nl + 2]? = some paPow2Body ∧
    ∀ j < code.length, Q[b + j]? = code[j]?

/-- **A consumer package** (wEdges or wTups) for the field contract `F`. -/
structure Sr2lvkdamPkg (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (F : Sr2lvkdamField) where
  /-- The code at `(η, nl, b)`, placed at `b, b + 1, …` (entry `b`). -/
  code : ℚ → ℕ → ℕ → List Stmt
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  /-- Size threshold at `η` (the contract is claimed for `N0 η ≤ N`; `0` if none). -/
  N0 : ℚ → ℕ
  /-- `T ≤ N^{F − d + kη η}` up to polylog. -/
  cost : ∀ η : ℚ, 0 < η → η ≤ 1 → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es)
  meets : ∀ (η : ℚ) (Q : Program) (nl b : ℕ), 0 < η → η ≤ 1 →
    Sr2lvkdamAt Q nl b (code η nl b) →
    ∀ c d : ℕ, c0 η ≤ c → d0 η ≤ d → F η Q b c d (need η) (T η) (N0 η)

/-- **The pe package**: a single body `body η nl` (at `nl + 5`). -/
structure Sr2lvkdamPe (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) where
  body : ℚ → ℕ → Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  /-- The least output-bound constant (the pe uses `[BASE, BASE + bnd)` as its work block). -/
  c0 : ℚ → ℕ
  N0 : ℚ → ℕ
  /-- `nd · rad · (T + 1) ≤ N^{F − d + kη η}` up to polylog. -/
  cost : ∀ η : ℚ, 0 < η → η ≤ 1 → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
      (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lvkdFam S L W η N es inst π rd).nd * (sr2lvkdFam S L W η N es inst π rd).rad *
          (T η N es + 1) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2lvkdamE S L W η N es)
  meets : ∀ (η : ℚ) (Q : Program) (nl i : ℕ), 0 < η → η ≤ 1 →
    Sr2lvkdamAt Q nl i [body η nl] →
    ∀ c d : ℕ, c0 η ≤ c → Sr2lvkdamPeC S L W η Q i c d (need η) (T η) (N0 η)

section Stubs

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
def sr2lvkdam_pe.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    Nonempty (Sr2lvkdamPe S L W)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkdam_ed.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    Nonempty (Sr2lvkdamPkg S L W (Sr2lvkdamEdC S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkdam_tu.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    Nonempty (Sr2lvkdamPkg S L W (Sr2lvkdamTuC S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkdam_frcost.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (η : ℚ) (hη : 0 < η) (hη1 : η ≤ 1) (_ :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lvkdwcT S L W η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkdam_tpar.stmt (hL : Sr2LaySpecOK S L) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (hη : 0 < η) (hη1 : η ≤ 1) (m CL KL : ℕ) (_ :
    ∃ A : ℕ, ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) →
      sr2lvkdqTpar L W η m CL KL N es ≤ A * (Nat.log2 N + es.sum + 2) ^ (KL + 1)) :
    Prop := True

end Stubs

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
# Dense visible kind RAM: the parts from the packages (`ModSr2LayVisKindDenseRamAsm`)

Prefix `sr2lvkdam`. From the λ program (`Sr2lvkdkLam`), the pe package `Sr2lvkdamPe`, the proved
wFrame consumer `sr2lvkdwc_meets` and the two consumer packages `Sr2lvkdamPkg`
(ModSr2LayVisKindDenseRamAsmStubs), `sr2lvkdamParts` builds, for every `0 < η ≤ 1`, the parts
`Sr2lkrwParts S L (sr2lvkdMenu L W) η (sr2lvkdFam S L W η)`:

* program `sr2lvkdkP L W η m Pl il Cs` with `Cs = pe :: (FC ++ (EC ++ TC))`;
* `iPar = nl + 3`, `iDm = nl + 4`, `iPe = nl + 5`, `iFr = nl + 6`, `iEd = nl + 42`,
  `iTu = nl + 42 + |EC|`;
* `c = 20 + Σ c0`, `d = 2 + Σ d0`, `needC` the componentwise sum of the four needs.

The cost is in ModSr2LayVisKindDenseRamAsmCost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Needs -/

/-- The sum of two needs. -/
def sr2lvkdamAdd (a b : Need) : Need := ⟨a.word + b.word, a.cells + b.cells, a.depth + b.depth⟩

theorem sr2lvkdam_ok_left {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lvkdamAdd a b).Ok lim fr dp) : a.Ok lim fr dp :=
  h.mono (by simp [sr2lvkdamAdd]) (by simp [sr2lvkdamAdd]) (by simp [sr2lvkdamAdd])

theorem sr2lvkdam_ok_right {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lvkdamAdd a b).Ok lim fr dp) : b.Ok lim fr dp :=
  h.mono (by simp [sr2lvkdamAdd]) (by simp [sr2lvkdamAdd]) (by simp [sr2lvkdamAdd])

theorem sr2lvkdam_pb_le {s k s' k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  have hU1 : 1 ≤ (ps.map (· + 1)).prod := by
    have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  unfold polyBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right hU1 hk)

theorem sr2lvkdam_poly_add {f g : List ℕ → Need} (hf : PolyNeedN f) (hg : PolyNeedN g) :
    PolyNeedN fun ps => sr2lvkdamAdd (f ps) (g ps) := by
  obtain ⟨s1, k1, h1⟩ := hf
  obtain ⟨s2, k2, h2⟩ := hg
  refine ⟨s1 + s2 + 1, k1 + k2, fun ps => ?_⟩
  have e1 := sr2lvkdam_pb_le (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
  have e2 := sr2lvkdam_pb_le (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
  have e4 : polyBound (s1 + s2 + 1) (k1 + k2) ps = 2 * polyBound (s1 + s2) (k1 + k2) ps := by
    unfold polyBound; rw [pow_succ]; ring
  obtain ⟨a1, a2, a3⟩ := h1 ps
  obtain ⟨b1, b2, b3⟩ := h2 ps
  simp only [sr2lvkdamAdd]
  refine ⟨by omega, by omega, by omega⟩

/-! ## 2. The inputs -/

/-- **The components** of the dense parts. -/
structure Sr2lvkdamIn (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m : ℕ) where
  Pl : Program
  il : ℕ
  CL : ℕ
  KL : ℕ
  needL : List ℕ → Need
  hpl : PolyNeedN needL
  hlam : Sr2lvkdkLam S L m Pl il CL KL needL
  QP : Sr2lvkdamPe S L W
  QE : Sr2lvkdamPkg S L W (Sr2lvkdamEdC S L W)
  QT : Sr2lvkdamPkg S L W (Sr2lvkdamTuC S L W)

namespace Sr2lvkdamIn

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {m : ℕ}
  (I : Sr2lvkdamIn S L W m)

def nl : ℕ := I.Pl.length
def bE : ℕ := I.nl + 42
/-- The frame code (36 procedures at `nl + 6`). -/
def FC : List Stmt := sr2lvkdwcCode L.nb m (I.nl + 6) (I.nl + 1) I.nl
def EC (η : ℚ) : List Stmt := I.QE.code η I.nl I.bE
def bT (η : ℚ) : ℕ := I.bE + (I.EC η).length
def TC (η : ℚ) : List Stmt := I.QT.code η I.nl (I.bT η)

/-- The consumer codes. -/
def Cs (η : ℚ) : Program := I.QP.body η I.nl :: (I.FC ++ (I.EC η ++ I.TC η))

/-- The program of the parts. -/
noncomputable def P (η : ℚ) : Program := sr2lvkdkP L W η m I.Pl I.il (I.Cs η)

/-- The consumer need. -/
noncomputable def needC (η : ℚ) (ps : List ℕ) : Need :=
  sr2lvkdamAdd (sr2lvkdamAdd (I.QP.need η ps) (sr2lvkdwcNeed L W η ps))
    (sr2lvkdamAdd (I.QE.need η ps) (I.QT.need η ps))

/-- The output-bound constants. -/
def c (η : ℚ) : ℕ := 20 + I.QP.c0 η + I.QE.c0 η + I.QT.c0 η
def d (η : ℚ) : ℕ := 2 + I.QE.d0 η + I.QT.d0 η

theorem fc_len : (I.FC (m := m)).length = 36 := sr2lvkdwc_code_len _ _ _ _ _

theorem get_cs (η : ℚ) (R : Program) (i : ℕ) (hi : i < (I.Cs η).length) :
    (I.P η ++ R)[I.nl + 5 + i]? = (I.Cs η)[i]? :=
  sr2lvkdk_get_cs L W η m I.Pl I.il (I.Cs η) R i hi

theorem get_lib (η : ℚ) (R : Program) :
    (I.P η ++ R)[I.nl]? = some srLog2Body ∧ (I.P η ++ R)[I.nl + 1]? = some srDivNatBody ∧
      (I.P η ++ R)[I.nl + 2]? = some paPow2Body := by
  have g := sr2lvkdk_get L W η m I.Pl I.il (I.Cs η) R
  refine ⟨?_, ?_, ?_⟩
  · have := g 0 (by norm_num); rw [Nat.add_zero] at this; unfold P nl; rw [this]; rfl
  · have := g 1 (by norm_num); unfold P nl; rw [this]; rfl
  · have := g 2 (by norm_num); unfold P nl; rw [this]; rfl

theorem get_pe (η : ℚ) (R : Program) :
    (I.P η ++ R)[I.nl + 5]? = some (I.QP.body η I.nl) := by
  have := I.get_cs η R 0 (by simp [Cs])
  rw [Nat.add_zero] at this; rw [this]; rfl

theorem get_fr (η : ℚ) (R : Program) :
    ∀ i < 36, (I.P η ++ R)[I.nl + 6 + i]? = (I.FC (m := m))[i]? := by
  intro i hi
  have h := I.get_cs η R (1 + i) (by simp [Cs, fc_len]; omega)
  rw [show I.nl + 5 + (1 + i) = I.nl + 6 + i by omega] at h
  rw [h]; unfold Cs
  rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [fc_len]; exact hi)]

theorem get_ed (η : ℚ) (R : Program) :
    ∀ j < (I.EC η).length, (I.P η ++ R)[I.bE + j]? = (I.EC η)[j]? := by
  intro j hj
  have h := I.get_cs η R (37 + j) (by simp [Cs, fc_len]; omega)
  rw [show I.nl + 5 + (37 + j) = I.bE + j by unfold bE; omega] at h
  rw [h]; unfold Cs
  rw [show 37 + j = (36 + j) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [fc_len]; omega), fc_len,
    show 36 + j - 36 = j by omega, List.getElem?_append_left hj]

theorem get_tu (η : ℚ) (R : Program) :
    ∀ j < (I.TC η).length, (I.P η ++ R)[I.bT η + j]? = (I.TC η)[j]? := by
  intro j hj
  have h := I.get_cs η R (37 + (I.EC η).length + j) (by simp [Cs, fc_len]; omega)
  rw [show I.nl + 5 + (37 + (I.EC η).length + j) = I.bT η + j by unfold bT bE; omega] at h
  rw [h]; unfold Cs
  rw [show 37 + (I.EC η).length + j = (36 + ((I.EC η).length + j)) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by rw [fc_len]; omega), fc_len,
    show 36 + ((I.EC η).length + j) - 36 = (I.EC η).length + j by omega,
    List.getElem?_append_right (by omega), show (I.EC η).length + j - (I.EC η).length = j by omega]

theorem atP (η : ℚ) (R : Program) :
    Sr2lvkdamAt (I.P η ++ R) I.nl (I.nl + 5) [I.QP.body η I.nl] := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  refine ⟨l0, l1, l2, fun j hj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hj
  obtain rfl : j = 0 := by omega
  rw [Nat.add_zero, I.get_pe η R]; rfl

theorem atE (η : ℚ) (R : Program) : Sr2lvkdamAt (I.P η ++ R) I.nl I.bE (I.EC η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  exact ⟨l0, l1, l2, I.get_ed η R⟩

theorem atT (η : ℚ) (R : Program) : Sr2lvkdamAt (I.P η ++ R) I.nl (I.bT η) (I.TC η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  exact ⟨l0, l1, l2, I.get_tu η R⟩

theorem bnd_ge (η : ℚ) (N numR numI numJ w : ℕ) :
    4 ≤ sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lkrwBnd
  have h1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ I.d η :=
    Nat.one_le_pow _ _ (by unfold sr2lkrwSum; simp)
  have h4 : 4 ≤ I.c η := by unfold c; omega
  calc 4 ≤ I.c η := h4
    _ = I.c η * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h1

end Sr2lvkdamIn

/-! ## 3. The parts -/

/-- **The parts of the dense kind** at `0 < η ≤ 1`. -/
noncomputable def sr2lvkdamParts {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} {m : ℕ} (har : Sr2Arity S m) (I : Sr2lvkdamIn S L W m) (η : ℚ)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Sr2lkrwParts S L (sr2lvkdMenu L W) η (sr2lvkdFam S L W η) where
  P := I.P η
  iPar := I.nl + 3
  iDm := I.nl + 4
  iPe := I.nl + 5
  iFr := I.nl + 6
  iEd := I.bE
  iTu := I.bT η
  N0 := max (I.QP.N0 η) (max (I.QE.N0 η) (I.QT.N0 η))
  np := sr2lvkdqNp L.nb
  parOf := sr2lvkdqPar L W η
  c := I.c η
  d := I.d η
  needP := sr2lvkdqNeed L W η I.KL I.needL (sr2lvkdyVeng L W η)
  needC := I.needC η
  hneedP := sr2lvkdn_need_poly L W hη.le I.KL I.hpl
  hneedC := sr2lvkdam_poly_add
    (sr2lvkdam_poly_add (I.QP.hneed η hη) (sr2lvkdwc_need_poly L W η))
    (sr2lvkdam_poly_add (I.QE.hneed η hη) (I.QT.hneed η hη))
  Tpar := sr2lvkdqTpar L W η m I.CL I.KL
  Tdm _ _ := 40
  Tpe := I.QP.T η
  Tfr := sr2lvkdwcT S L W η
  Ted := I.QE.T η
  Ttu := I.QT.T η
  par := fun R lim dp N es μ PB hdom hneed =>
    sr2lvkdk_par hL W hη.le har I.hlam (I.Cs η) R lim dp N es μ PB hdom hneed
  dims := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT _hN0 hpre hseg
      hneed =>
    sr2lvkdk_dims hL W hη har I.Pl I.il (I.Cs η) R
      (fun N numR numI numJ w => sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w))
      (I.bnd_ge η) (I.needC η) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT hpre
      hseg hneed
  pe := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hN0 hpre hlen
      hrad hdig hFR hseg hneed =>
    I.QP.meets η (I.P η ++ R) I.nl (I.nl + 5) hη hη1 (I.atP η R) (I.c η) (I.d η)
      (by unfold Sr2lvkdamIn.c; omega) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS
      FR BASE pre (le_trans (le_max_left _ _) hN0) hpre hlen hrad hdig hFR hseg
      (sr2lvkdam_ok_left (sr2lvkdam_ok_left hneed))
  wFrame := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ _hN0 hpre
      _hgood hdig hFR hseg hneed =>
    sr2lvkdwc_meets hL W hη har (Q := I.P η ++ R) (b := I.nl + 6) (iDiv := I.nl + 1)
      (iLog := I.nl) (I.get_fr η R) (I.get_lib η R).2.1 (I.get_lib η R).1
      (by unfold Sr2lvkdamIn.c; omega) (by unfold Sr2lvkdamIn.d; omega) lim dp N es numR numI
      numJ w nP inst μ csr π POOL SLOTS FR OUT φ hpre hdig hFR hseg
      (sr2lvkdam_ok_right (sr2lvkdam_ok_left hneed))
  wEdges := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0 hpre
      hgood hdig hFR hlt hseg hneed =>
    I.QE.meets η (I.P η ++ R) I.nl I.bE hη hη1 (I.atE η R) (I.c η) (I.d η)
      (by unfold Sr2lvkdamIn.c; omega) (by unfold Sr2lvkdamIn.d; omega) lim dp N es numR numI
      numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0) hpre hgood hdig hFR hlt
      hseg (sr2lvkdam_ok_left (sr2lvkdam_ok_right hneed))
  wTups := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ hN0 hpre
      hgood hdig hFR hph hPH hseg hneed =>
    I.QT.meets η (I.P η ++ R) I.nl (I.bT η) hη hη1 (I.atT η R) (I.c η) (I.d η)
      (by unfold Sr2lvkdamIn.c; omega) (by unfold Sr2lvkdamIn.d; omega) lim dp N es numR numI
      numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0) hpre hgood hdig hFR hph
      hPH hseg (sr2lvkdam_ok_right (sr2lvkdam_ok_right hneed))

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
# Dense visible kind RAM: the cost of the parts (`ModSr2LayVisKindDenseRamAsmCost`)

Prefix `sr2lvkdam`. **`sr2lvkdam_parts_cost`**: the `cost` field of `Sr2lvkpRam` for the kind
procedures `(sr2lvkdamParts hL har I η hη hη1).kindRam m har`. The pe term
`nd · rad · (Tpar + Tpe + c + 1)` is at most `nd · rad · (Tpe + 1) · (Tpar + c + 40)`. The first
factor is the pe package's `cost`; the second is polylogarithmic (`sr2lvkdam_tpar`). The consumer
terms are their packages' `cost` (the frame: `sr2lvkdam_frcost`) plus polylog terms, using
`F − d ≥ 0` (`sr2sc_Fd_nonneg`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. `sr2lcPow` algebra (local copies) -/

theorem sr2lvkdam_pmul {N : ℕ} (hN : 1 ≤ N) (C1 C2 : ℝ) (K1 K2 : ℕ) (r1 r2 : ℚ) :
    sr2lcPow C1 K1 N r1 * sr2lcPow C2 K2 N r2 = sr2lcPow (C1 * C2) (K1 + K2) N (r1 + r2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold sr2lcPow
  rw [Rat.cast_add, Real.rpow_add hN0, pow_add]
  ring

theorem sr2lvkdam_ple {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {K K' : ℕ}
    (hK : K ≤ K') {r r' : ℚ} (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 := sr2lcPow_mono hC K hN hr
  refine h1.trans ?_
  unfold sr2lcPow
  have hp : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hx hK
  have hq : 0 ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) := by positivity
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have := mul_le_mul hCC hp hp0 (hC.trans hCC)
  exact mul_le_mul_of_nonneg_right this hq

theorem sr2lvkdam_pnonneg {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) (r : ℚ) :
    0 ≤ sr2lcPow C K N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  unfold sr2lcPow; positivity

/-- `log₂ N + 1 ≤ 4 (log N + 1)`. -/
theorem sr2lvkdam_log2 {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have h := sr2so_log2_le hN
  have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

/-- A polylog bound `u ≤ a (log₂ N + 1)` raised to `K`. -/
theorem sr2lvkdam_polylog {N : ℕ} (hN : 1 ≤ N) {u a : ℕ} (hu : u ≤ a * (Nat.log2 N + 1))
    (c K : ℕ) : ((c * u ^ K : ℕ) : ℝ) ≤ sr2lcPow ((c : ℝ) * (4 * a) ^ K) K N 0 := by
  have hl := sr2lvkdam_log2 hN
  have hu' : (u : ℝ) ≤ (4 * a) * (Real.log (N : ℝ) + 1) := by
    have : (u : ℝ) ≤ (a : ℝ) * ((Nat.log2 N : ℕ) + 1) := by exact_mod_cast hu
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  unfold sr2lcPow
  simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' K) (by positivity)

/-! ## 2. The param procedure is polylogarithmic -/


/-! ## 3. The cost of the parts -/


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
# Nested kind RAM, pe cost: the digit count (`ModSr2LayNestedKindRamPeCost1`)

Prefix `sr2lnkrpc`. `nd · rad ≤ c (log₂ N + 1) · nTag` (`nFam ≤ nTag`, `nBlk = t G Kc`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrpc_nFam_le_nTag {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : Z.nFam t ≤ Z.nTag t := by
  unfold Sr2lnkdSplit.nFam Sr2lnkdSplit.nTag sr2lnklBs
  rw [List.prod_ofFn, List.prod_ofFn]
  refine Finset.prod_le_prod' fun i _ => ?_
  show sr2lnklR _ _ _ _ _ ≤ sr2lnklR _ _ _ _ _
  unfold sr2lnklR
  split
  · refine Nat.pow_le_pow_right two_pos ?_
    dsimp only
    split <;> exact Nat.sub_le _ _
  · exact le_rfl


theorem sr2lnkrpc_nF_nI_le {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) (t : ℕ) :
    Z.nFam t * sr2lnktNI Z t ≤ Z.nTag t := by
  unfold Sr2lnkdSplit.nFam Sr2lnkdSplit.nTag sr2lnktNI sr2lnklBs
  rw [List.prod_ofFn, List.prod_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  show sr2lnklR _ _ _ _ _ * sr2lnklR _ _ _ _ _ ≤ sr2lnklR _ _ _ _ _
  unfold sr2lnklR
  split
  · rw [← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    dsimp only [sr2lnktWI, Sr2lnkdSplit.rT]
    split
    · have := (hZ (↑i / 2 / Γ.Kc % sr2lnklG ent)).1; omega
    · have := (hZ (↑i / 2 / Γ.Kc % sr2lnklG ent)).2; omega
  · simp

theorem sr2lnkrpc_nd_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lnkdNd L n nc hcap om η N es * sr2lnkdRadOf L n nc hcap om η N es ≤
      (2 * sr2lnkvKt L η * L.nb * (L.nb * sr2lnkB L) * sr2lnkwRad L nc) *
        ((Nat.log2 N + 1) * (sr2lnkdSplitOf L n nc hcap η N es om).nTag (sr2lnksT L nc η N es)) := by
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom'
    have hM := sr2lnkM_pos L
    nlinarith
  set Y := sr2lnkdSplitOf L n nc hcap η N es om
  set t := sr2lnksT L nc η N es
  have hKc := sr2lnkw_Kc_le L n nc hcap η N es om hks
  rw [sr2lnkw_rad_eq]
  show Y.nBlk t * (Y.nTag t + Y.nFam t) * _ ≤ _
  unfold Sr2lnkdSplit.nBlk
  rw [sr2lnks_G]
  have hF := sr2lnkrpc_nFam_le_nTag Y t
  have h1 : t * L.nb * (sr2lnksGeo L n nc hcap η N es om).Kc ≤
      (sr2lnkvKt L η * (Nat.log2 N + 1)) * L.nb * (L.nb * sr2lnkB L) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ htl) hKc
  have h2 : Y.nTag t + Y.nFam t ≤ 2 * Y.nTag t := by omega
  calc t * L.nb * (sr2lnksGeo L n nc hcap η N es om).Kc * (Y.nTag t + Y.nFam t) *
        sr2lnkwRad L nc
      ≤ ((sr2lnkvKt L η * (Nat.log2 N + 1)) * L.nb * (L.nb * sr2lnkB L)) * (2 * Y.nTag t) *
        sr2lnkwRad L nc :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM pe: the instance-free time shape (`ModSr2LayNestedKindRamPeCost0`)

Prefix `sr2lnkrpt`.
The pe time at an instance
is `sr2lnkrptTS` at that instance's scalars (`sr2lnkrptTS_eq`); the package time `T η N es` is
`10 * (18 + m) + sr2lnkrptTS (scalars replaced by their bounds) + 10`, where the bounds are
* `G = G' = L.nb`, `np = L.np`, `K = sr2lnkesK L`, constants `CH = CF = sr2lnkrpd2CH L nc`, `TL` = length of
  the cell table, `lT lF lI lA wm` the family lengths and `sr2lnkreWm L nc` (constants of `(L, nc)`);
* `t ≤ sr2lnkvKt L η * (log2 N + 1)`, `Kc ≤ L.nb * sr2lnkB L`;
* `nF nI nT` EXACT (`Y.nFam t`, `sr2lnktNI Y t`, `Y.nTag t` of `Y = sr2lnkreZ hk hL nc om η N es`, `t = sr2lnksT L nc η N es`); `pBF pBI pBA ≤ X = sr2lnkrpd2X L nc η N`;
* `Pc ≤ t * sr2lnkwC L nc`-type bound (`sr2lnkrptPcB`);
* `nR ≤ SA = srExpSizeExact N (R + η)`, `nJ ≤ SB = srExpSizeExact N (B - G + η)`;
* `QM = t * G * Kc * Bq` (`Bq = sr2lnkrpd2Bq L nc`), `E = sr2lnkrpd2Ew L * (log2 N + 1)`.
So `cost` is: `nd * rad * (T + 1) ≤ N^c` with `T` polynomial in these.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The time of the tag code of the pe at scalars. -/
def sr2lnkrptTX (G t Kc lT lF lI wm pBF pBI X : ℕ) : ℕ :=
  sr2lnkretxT (t * G * Kc * 2) lT lF lI wm pBF pBI X

def sr2lnkrptTP (G G' t Kc lF lI wm pBF pBI X CH TL : ℕ) : ℕ :=
  sr2lnkrekyTB t G Kc (sr2lnkreceTE (sr2lnkretxTv (t * G * Kc * 2) lF lI wm pBF pBI X) G' CH TL)

def sr2lnkrptTM (G t Kc lT lA wm pBA X nR nJ : ℕ) : ℕ :=
  sr2lnkremsT nR nJ (sr2lnkrefkT (t * G * Kc) lT lA wm pBA X)

def sr2lnkrptTQ (G G' t Kc lF wm pBF X CF : ℕ) : ℕ :=
  sr2lnkrekyTB t G Kc (Sr2lnkrexG.sr2lnkreqbTQ G' CF (sr2lnkrexeTDL X pBF (t * G * Kc * 2) lF wm))

def sr2lnkrptTO (G G' t Kc lF lI wm pBF pBI X CH CF TL : ℕ) : ℕ :=
  sr2lnkrekyTB t G Kc (sr2lnkrecxTE (sr2lnkretxTv (t * G * Kc * 2) lF lI wm pBF pBI X)
    (sr2lnkrexeTDL X pBF (t * G * Kc * 2) lF wm) G' CH CF TL)

/-- **The instance-free pe time** (the pair-level time, then the chain). -/
def sr2lnkrptTS (G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K : ℕ) : ℕ :=
  sr2lnkrpdTg G Kc t nT nF Pc
    (sr2lnkrefrT (np * K) (np * K + 1)
      (sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT
        (sr2lnkreaiT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X)
          (sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL) (sr2lnkrptTM G t Kc lT lA wm pBA X nR nJ) E)
        (sr2lnkreaoT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X) (sr2lnkrptTQ G G' t Kc lF wm pBF X CF)
          (sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL) (sr2lnkrptTM G t Kc lT lA wm pBA X nR nJ) QM E))
        (np * K))
      (sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT
        (sr2lnkreaiT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X)
          (sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL) (sr2lnkrptTM G t Kc lT lA wm pBA X nR nJ) E)
        (sr2lnkreaoT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X) (sr2lnkrptTQ G G' t Kc lF wm pBF X CF)
          (sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL) (sr2lnkrptTM G t Kc lT lA wm pBA X nR nJ) QM E))
        (np * K)))


theorem sr2lnkrptmLd_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    sr2lnkrexmLdT a b ≤ sr2lnkrexmLdT a' b' := by
  have h1 := sr2lnkrexm_log2_mono ha
  have h2 := sr2lnkrexm_log2_mono hb
  unfold sr2lnkrexmLdT srLog2Steps
  gcongr

set_option maxHeartbeats 4000000 in
theorem sr2lnkrptTS_mono {G G' Kc t t' Kc' nF nF' nI nI' nT nT' Pc Pc' pBF pBF' pBI pBI' pBA pBA' X X'
    CH CF TL lT lF lI lA wm nR nR' nJ nJ' QM QM' E np K : ℕ} (ht : t ≤ t') (hKc : Kc ≤ Kc')
    (hnF : nF ≤ nF') (hnI : nI ≤ nI') (hnT : nT ≤ nT') (hPc : Pc ≤ Pc') (hBF : pBF ≤ pBF')
    (hBI : pBI ≤ pBI') (hBA : pBA ≤ pBA') (hX : X ≤ X') (hR : nR ≤ nR') (hJ : nJ ≤ nJ')
    (hQ : QM ≤ QM') :
    sr2lnkrptTS G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K ≤
    sr2lnkrptTS G G' t' Kc' nF' nI' nT' Pc' pBF' pBI' pBA' X' CH CF TL lT lF lI lA wm nR' nJ' QM' E np K := by
  have hL := @sr2lnkrptmLd_mono
  simp only [sr2lnkrptTS, sr2lnkrptTX, sr2lnkrptTP, sr2lnkrptTM, sr2lnkrptTQ, sr2lnkrptTO,
    sr2lnkrpdTg, sr2lnkrpdTc, sr2lnkrefrT, sr2lnkreprT, Sr2lnkrexG.sr2lnkreaaT, sr2lnkreaiT,
    sr2lnkreaiT3, sr2lnkreaiT2, sr2lnkreaiT1, sr2lnkreaoT, sr2lnkreaoT3, sr2lnkreaoT1,
    sr2lnkrekyTB, sr2lnkretxT, sr2lnkretxTv, sr2lnkrexeTDL, sr2lnkreceTE, sr2lnkreceTD,
    sr2lnkrecxTE, sr2lnkrecxTD, Sr2lnkrexG.sr2lnkreqbTQ, sr2lnkremsT, sr2lnkrefkT, sr2lnkren0TE,
    Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexrTR]
  gcongr
  all_goals (try (apply hL <;> first | assumption | exact le_rfl))


/-- The length of the cell table (a constant of `(L, nc)`). -/
def sr2lnkrptTL (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  (sr2lnkrtbRs L.np (sr2lnkesK L) L.nb (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)).prod

/-- **The instance-free pe time bound `T η N es`** of the package (published shape). All size
bounds are the proved ones: `t ≤ Kt (log N + 1)`, `Kc ≤ nb B`, radix products `≤ X`, `Pc, QM ≤
nb t Kc Bq`, `E ≤ Ew (log N + 1)`, `numR ≤ SA`, `numJ ≤ SB`. -/
noncomputable def sr2lnkrptT {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  10 * (18 + es.length) +
    sr2lnkrptTS L.nb L.nb (sr2lnkvKt L η * (Nat.log2 N + 1)) (L.nb * sr2lnkB L)
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      (sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      (L.nb * (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc)
      (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N)
      (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) (sr2lnkrptTL L nc)
      (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length
      (sr2lnkreFA L nc).wl.length (sr2lnkreWm L nc)
      (srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
      (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
      (L.nb * (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc)
      (sr2lnkrpd2Ew L * (Nat.log2 N + 1)) L.np (sr2lnkesK L) + 10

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
# Nested kind RAM, pe cost: the shape of the time (`ModSr2LayNestedKindRamPeCost5`)

Prefix `sr2lnkrpc`. `sr2lnkrptTS ≤ c Λ^D (1 + nF nI² + nF² nI + nF nI nR nJ)` when the polylog
scalars are `≤ Λ`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrpc_aiT_le {nF nI TX TP TM E W0 : ℕ} (hF : 1 ≤ nF) (hI : 1 ≤ nI)
    (hW : TX + TP + E + 1 ≤ W0) :
    sr2lnkreaiT nF nI TX TP TM E ≤ 3500 * W0 * (nF * nI * nI) + 400 * (nF * nI * (TM + 1)) := by
  unfold sr2lnkreaiT sr2lnkreaiT3 sr2lnkreaiT2 sr2lnkreaiT1 sr2lnkrewnT
  have h1 : 1 ≤ nF * nI := Nat.mul_pos hF hI
  have h2 : 1 ≤ nF * nI * nI := Nat.mul_pos h1 hI
  nlinarith [Nat.zero_le (nF * nI * nI * W0), Nat.zero_le (nF * nI * TM), Nat.zero_le (nF * nI * nI * TX),
    Nat.zero_le (nF * nI * nI * TP), Nat.zero_le (nF * nI * nI * E), Nat.mul_le_mul_left (nF * nI * nI) hW]

theorem sr2lnkrpc_aoT_le {nF nI TX TQ TP TM QM E W1 : ℕ} (hF : 1 ≤ nF) (hI : 1 ≤ nI)
    (hW : TX + TQ + TP + QM + E + 1 ≤ W1) :
    sr2lnkreaoT nF nI TX TQ TP TM QM E ≤ 12000 * W1 * (nF * nF * nI) + 400 * (nF * nI * (TM + 1)) := by
  unfold sr2lnkreaoT sr2lnkreaoT3 sr2lnkreaoT1 sr2lnkrewnT
  have h1 : 1 ≤ nF * nI := Nat.mul_pos hF hI
  have h2 : 1 ≤ nF * nF * nI := Nat.mul_pos (Nat.mul_pos hF hF) hI
  nlinarith [Nat.zero_le (nF * nF * nI * W1), Nat.zero_le (nF * nI * TM),
    Nat.mul_le_mul_left (nF * nF * nI) hW, Nat.zero_le (nF * nF * nI * TX),
    Nat.zero_le (nF * nF * nI * TQ), Nat.zero_le (nF * nF * nI * TP),
    Nat.zero_le (nF * nF * nI * QM), Nat.zero_le (nF * nF * nI * E)]

theorem sr2lnkrpc_msT_le {nR nJ TT : ℕ} (hR : 1 ≤ nR) (hJ : 1 ≤ nJ) :
    sr2lnkremsT nR nJ TT ≤ 800 * (TT + 1) * (nR * nJ) := by
  unfold sr2lnkremsT
  have h1 : 1 ≤ nR * nJ := Nat.mul_pos hR hJ
  nlinarith [Nat.mul_le_mul_left nJ hR, Nat.zero_le (nJ * TT), Nat.zero_le (TT * (nR * nJ))]

theorem sr2lnkrpc_frT_le {n cap A : ℕ} :
    sr2lnkrefrT n cap A A ≤ 1000 * (n + 1) * (n + 1) * (A + cap + 1) := by
  unfold sr2lnkrefrT
  nlinarith [Nat.zero_le (n * n * A), Nat.zero_le (n * A), Nat.zero_le (n * n), Nat.zero_le (n * cap),
    Nat.zero_le (n * n * cap), Nat.zero_le (A * cap)]

set_option maxHeartbeats 4000000 in
/-- **The shape of the time**: with `S = 1 + nF nI² + nF² nI + nF nI nR nJ`,
`TS ≤ 10^12 Λ³ S` when the polylog parts are `≤ Λ`. -/
theorem sr2lnkrpc_TS_le {G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K Λ : ℕ}
    (hΛ : 1 ≤ Λ) (hF : 1 ≤ nF) (hI : 1 ≤ nI) (hR : 1 ≤ nR) (hJ : 1 ≤ nJ)
    (hTX : sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X ≤ Λ)
    (hTP : sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL ≤ Λ)
    (hTQ : sr2lnkrptTQ G G' t Kc lF wm pBF X CF ≤ Λ)
    (hTO : sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL ≤ Λ)
    (hFK : sr2lnkrefkT (t * G * Kc) lT lA wm pBA X ≤ Λ)
    (hE : E ≤ Λ) (hQ : QM ≤ Λ) (hPc : Pc ≤ Λ) (hnK : np * K ≤ Λ)
    (hLd : sr2lnkrexmLdT nT nF ≤ Λ)
    (hKy : sr2lnkrekyTB t G Kc (15 + 15 * (G + 1)) ≤ Λ) :
    sr2lnkrptTS G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K ≤
      10 ^ 12 * Λ ^ 3 * (1 + nF * nI * nI + nF * nF * nI + nF * nI * (nR * nJ)) := by
  unfold sr2lnkrptTS sr2lnkrpdTg sr2lnkrpdTc
  set TM := sr2lnkrptTM G t Kc lT lA wm pBA X nR nJ with hTMd
  set S := 1 + nF * nI * nI + nF * nF * nI + nF * nI * (nR * nJ) with hS
  have hRJ : 1 ≤ nR * nJ := Nat.mul_pos hR hJ
  have hm1 : 1 ≤ nF * nI := Nat.mul_pos hF hI
  have hTM : TM ≤ 800 * (Λ + 1) * (nR * nJ) := by
    have := sr2lnkrpc_msT_le (TT := sr2lnkrefkT (t * G * Kc) lT lA wm pBA X) hR hJ
    refine this.trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hTM1 : nF * nI * (TM + 1) ≤ 1700 * Λ * (nF * nI * (nR * nJ)) := by
    have h1 : TM + 1 ≤ 1700 * Λ * (nR * nJ) := by nlinarith [Nat.mul_le_mul_left (nR * nJ) hΛ]
    calc nF * nI * (TM + 1) ≤ nF * nI * (1700 * Λ * (nR * nJ)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hAI := sr2lnkrpc_aiT_le (nF := nF) (nI := nI)
    (TX := sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X) (TP := sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL)
    (TM := TM) (E := E) (W0 := 4 * Λ) hF hI (by omega)
  have hAO := sr2lnkrpc_aoT_le (nF := nF) (nI := nI)
    (TX := sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X) (TQ := sr2lnkrptTQ G G' t Kc lF wm pBF X CF)
    (TP := sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL) (TM := TM) (QM := QM) (E := E)
    (W1 := 6 * Λ) hF hI (by omega)
  set AI := sr2lnkreaiT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X)
    (sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL) TM E with hAId
  set AO := sr2lnkreaoT nF nI (sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X)
    (sr2lnkrptTQ G G' t Kc lF wm pBF X CF) (sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL) TM QM E
    with hAOd
  have hSa : nF * nI * nI ≤ S := by omega
  have hSb : nF * nF * nI ≤ S := by omega
  have hSm : nF * nI * (nR * nJ) ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hAI' : AI ≤ 700000 * Λ * S := by
    nlinarith [Nat.mul_le_mul_left Λ hSa, Nat.mul_le_mul_left Λ hSm]
  have hAO' : AO ≤ 700000 * Λ * S := by
    nlinarith [Nat.mul_le_mul_left Λ hSb, Nat.mul_le_mul_left Λ hSm]
  have hA : sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT AI AO) (np * K) ≤ 3000000 * Λ * S := by
    unfold sr2lnkreprT Sr2lnkrexG.sr2lnkreaaT
    nlinarith [Nat.mul_le_mul_left Λ hS1]
  have hfr := sr2lnkrpc_frT_le (n := np * K) (cap := np * K + 1)
    (A := sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT AI AO) (np * K))
  have hfr2 : sr2lnkrefrT (np * K) (np * K + 1) (sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT AI AO) (np * K))
      (sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT AI AO) (np * K)) ≤ 10 ^ 11 * Λ ^ 3 * S := by
    refine hfr.trans ?_
    have h1 : np * K + 1 ≤ 2 * Λ := by omega
    have h2 : (sr2lnkreprT (Sr2lnkrexG.sr2lnkreaaT AI AO) (np * K)) + (np * K + 1) + 1 ≤
        3000004 * Λ * S := by nlinarith [Nat.mul_le_mul_left Λ hS1]
    calc 1000 * (np * K + 1) * (np * K + 1) * (_ + (np * K + 1) + 1)
        ≤ 1000 * (2 * Λ) * (2 * Λ) * (3000004 * Λ * S) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1) h2
      _ ≤ _ := by nlinarith [Nat.zero_le (Λ ^ 3 * S)]
  have hΛ3 : Λ ≤ Λ ^ 3 := Nat.le_self_pow (by norm_num) Λ
  have hΛS : Λ ≤ Λ ^ 3 * S := hΛ3.trans (Nat.le_mul_of_pos_right _ hS1)
  have hΛS1 : 1 ≤ Λ ^ 3 * S := hΛ.trans hΛS
  linarith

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
# Nested kind RAM, pe cost: the polylog parts (`ModSr2LayNestedKindRamPeCost6`)

Prefix `sr2lnkrpc`. Each polylog part of `sr2lnkrptTS` is `≤ c L0^k` when its scalars are
`≤ L0` and its big values `X, pBF, pBI, pBA` have `log₂ ≤ L0`.
-/

namespace APSPResearch.Modular.SharedRows

/-- A value with `log₂ x ≤ L0` is below `2^(L0+1)`. -/
theorem sr2lnkrpc_le_pow {x L0 : ℕ} (hx : Nat.log2 x ≤ L0) : x ≤ 2 ^ (L0 + 1) :=
  (Nat.lt_log2_self (n := x)).le.trans (Nat.pow_le_pow_right two_pos (by omega))


theorem sr2lnkrpc_mLd_pow2 (a b : ℕ) :
    sr2lnkrexmLdT (2 ^ a) (2 ^ b) = 400 + (30 * a + 35) + (30 * b + 35) + (a + 2) * (30 * a + 700) := by
  unfold sr2lnkrexmLdT srLog2Steps
  rw [Nat.log2_two_pow, Nat.log2_two_pow]

theorem sr2lnkrpc_TX_le {G t Kc lT lF lI wm pBF pBI X L0 : ℕ} (hG : G ≤ L0) (ht : t ≤ L0)
    (hKc : Kc ≤ L0) (hlT : lT ≤ L0) (hlF : lF ≤ L0) (hlI : lI ≤ L0) (hwm : wm ≤ L0)
    (hX : Nat.log2 X ≤ L0) (hB : Nat.log2 pBF ≤ L0) (hB2 : Nat.log2 pBI ≤ L0) :
    sr2lnkrptTX G t Kc lT lF lI wm pBF pBI X ≤
      sr2lnkrptTX L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) := by
  have hmL := @sr2lnkrptmLd_mono
  have hXb := sr2lnkrpc_le_pow hX
  have hBb := sr2lnkrpc_le_pow hB
  have hB2b := sr2lnkrpc_le_pow hB2
  have hwb : 2 ^ wm ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hwm
  unfold sr2lnkrptTX sr2lnkretxT sr2lnkretxTv sr2lnkrexeTDL sr2lnkren0TE Sr2lnkrexG.sr2lnkrexrTS
    sr2lnkrexrTR
  gcongr
  all_goals (first | exact hmL hXb hBb | exact hmL hXb hB2b | exact hmL hXb hwb)


theorem sr2lnkrpc_TX_poly {L0 : ℕ} (hL : 1 ≤ L0) :
    sr2lnkrptTX L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) ≤
      10 ^ 9 * L0 ^ 9 := by
  unfold sr2lnkrptTX sr2lnkretxT sr2lnkretxTv sr2lnkrexeTDL sr2lnkren0TE Sr2lnkrexG.sr2lnkrexrTS
    sr2lnkrexrTR
  simp only [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 9 → L0 ^ k ≤ L0 ^ 9 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 9 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num),
    hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num)]



theorem sr2lnkrpc_TP_le {G G' t Kc lF lI wm pBF pBI X CH TL L0 : ℕ} (hG : G ≤ L0) (hG' : G' ≤ L0)
    (ht : t ≤ L0) (hKc : Kc ≤ L0) (hlF : lF ≤ L0) (hlI : lI ≤ L0) (hwm : wm ≤ L0) (hCH : CH ≤ L0)
    (hTL : TL ≤ L0) (hX : Nat.log2 X ≤ L0) (hB : Nat.log2 pBF ≤ L0) (hB2 : Nat.log2 pBI ≤ L0) :
    sr2lnkrptTP G G' t Kc lF lI wm pBF pBI X CH TL ≤
      sr2lnkrptTP L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 L0 := by
  have hmL := @sr2lnkrptmLd_mono
  have hXb := sr2lnkrpc_le_pow hX
  have hBb := sr2lnkrpc_le_pow hB
  have hB2b := sr2lnkrpc_le_pow hB2
  have hwb : 2 ^ wm ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hwm
  unfold sr2lnkrptTP sr2lnkrekyTB sr2lnkreceTE sr2lnkreceTD sr2lnkretxTv sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  gcongr
  all_goals (first | exact hmL hXb hBb | exact hmL hXb hB2b | exact hmL hXb hwb)

theorem sr2lnkrpc_TP_poly {L0 : ℕ} (hL : 1 ≤ L0) :
    sr2lnkrptTP L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 L0 ≤
      10 ^ 12 * L0 ^ 16 := by
  unfold sr2lnkrptTP sr2lnkrekyTB sr2lnkreceTE sr2lnkreceTD sr2lnkretxTv sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  simp only [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num),
    hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num),
    hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num),
    hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

theorem sr2lnkrpc_TQ_le {G G' t Kc lF wm pBF X CF L0 : ℕ} (hG : G ≤ L0) (hG' : G' ≤ L0)
    (ht : t ≤ L0) (hKc : Kc ≤ L0) (hlF : lF ≤ L0) (hwm : wm ≤ L0) (hCF : CF ≤ L0)
    (hX : Nat.log2 X ≤ L0) (hB : Nat.log2 pBF ≤ L0) :
    sr2lnkrptTQ G G' t Kc lF wm pBF X CF ≤
      sr2lnkrptTQ L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 := by
  have hmL := @sr2lnkrptmLd_mono
  have hXb := sr2lnkrpc_le_pow hX
  have hBb := sr2lnkrpc_le_pow hB
  have hwb : 2 ^ wm ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hwm
  unfold sr2lnkrptTQ sr2lnkrekyTB Sr2lnkrexG.sr2lnkreqbTQ sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  gcongr
  all_goals (first | exact hmL hXb hBb | exact hmL hXb hwb)

theorem sr2lnkrpc_TQ_poly {L0 : ℕ} (hL : 1 ≤ L0) :
    sr2lnkrptTQ L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 ≤ 10 ^ 12 * L0 ^ 16 := by
  unfold sr2lnkrptTQ sr2lnkrekyTB Sr2lnkrexG.sr2lnkreqbTQ sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  simp only [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

theorem sr2lnkrpc_TO_le {G G' t Kc lF lI wm pBF pBI X CH CF TL L0 : ℕ} (hG : G ≤ L0) (hG' : G' ≤ L0)
    (ht : t ≤ L0) (hKc : Kc ≤ L0) (hlF : lF ≤ L0) (hlI : lI ≤ L0) (hwm : wm ≤ L0) (hCH : CH ≤ L0)
    (hCF : CF ≤ L0) (hTL : TL ≤ L0) (hX : Nat.log2 X ≤ L0) (hB : Nat.log2 pBF ≤ L0)
    (hB2 : Nat.log2 pBI ≤ L0) :
    sr2lnkrptTO G G' t Kc lF lI wm pBF pBI X CH CF TL ≤
      sr2lnkrptTO L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 L0 L0 := by
  have hmL := @sr2lnkrptmLd_mono
  have hXb := sr2lnkrpc_le_pow hX
  have hBb := sr2lnkrpc_le_pow hB
  have hB2b := sr2lnkrpc_le_pow hB2
  have hwb : 2 ^ wm ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hwm
  unfold sr2lnkrptTO sr2lnkrekyTB sr2lnkrecxTE sr2lnkrecxTD sr2lnkretxTv sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  gcongr
  all_goals (first | exact hmL hXb hBb | exact hmL hXb hB2b | exact hmL hXb hwb)

theorem sr2lnkrpc_TO_poly {L0 : ℕ} (hL : 1 ≤ L0) :
    sr2lnkrptTO L0 L0 L0 L0 L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) L0 L0 L0 ≤
      10 ^ 12 * L0 ^ 16 := by
  unfold sr2lnkrptTO sr2lnkrekyTB sr2lnkrecxTE sr2lnkrecxTD sr2lnkretxTv sr2lnkrexeTDL
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  simp only [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

theorem sr2lnkrpc_FK_le {G t Kc lT lA wm pBA X L0 : ℕ} (hG : G ≤ L0) (ht : t ≤ L0) (hKc : Kc ≤ L0)
    (hlT : lT ≤ L0) (hlA : lA ≤ L0) (hwm : wm ≤ L0) (hX : Nat.log2 X ≤ L0)
    (hB : Nat.log2 pBA ≤ L0) :
    sr2lnkrefkT (t * G * Kc) lT lA wm pBA X ≤
      sr2lnkrefkT (L0 * L0 * L0) L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) := by
  have hmL := @sr2lnkrptmLd_mono
  have hXb := sr2lnkrpc_le_pow hX
  have hBb := sr2lnkrpc_le_pow hB
  have hwb : 2 ^ wm ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hwm
  unfold sr2lnkrefkT sr2lnkren0TE sr2lnkrexeTDL Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  gcongr
  all_goals (first | exact hmL hXb hBb | exact hmL hXb hwb)

theorem sr2lnkrpc_FK_poly {L0 : ℕ} (hL : 1 ≤ L0) :
    sr2lnkrefkT (L0 * L0 * L0) L0 L0 L0 (2 ^ (L0 + 1)) (2 ^ (L0 + 1)) ≤ 10 ^ 12 * L0 ^ 16 := by
  unfold sr2lnkrefkT sr2lnkren0TE sr2lnkrexeTDL Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  simp only [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

theorem sr2lnkrpc_Ky_poly {G t Kc L0 : ℕ} (hL : 1 ≤ L0) (hG : G ≤ L0) (ht : t ≤ L0) (hKc : Kc ≤ L0) :
    sr2lnkrekyTB t G Kc (15 + 15 * (G + 1)) ≤ 10 ^ 12 * L0 ^ 16 := by
  have : sr2lnkrekyTB t G Kc (15 + 15 * (G + 1)) ≤ sr2lnkrekyTB L0 L0 L0 (15 + 15 * (L0 + 1)) := by
    unfold sr2lnkrekyTB; gcongr
  refine this.trans ?_
  unfold sr2lnkrekyTB
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

theorem sr2lnkrpc_Ld_poly {a b L0 : ℕ} (hL : 1 ≤ L0) (ha : Nat.log2 a ≤ L0) (hb : Nat.log2 b ≤ L0) :
    sr2lnkrexmLdT a b ≤ 10 ^ 12 * L0 ^ 16 := by
  refine (sr2lnkrptmLd_mono (sr2lnkrpc_le_pow ha) (sr2lnkrpc_le_pow hb)).trans ?_
  rw [sr2lnkrpc_mLd_pow2]
  ring_nf
  have hp : ∀ k, k ≤ 16 → L0 ^ k ≤ L0 ^ 16 := fun k hk => Nat.pow_le_pow_right hL hk
  have h0 : 1 ≤ L0 ^ 16 := Nat.one_le_pow _ _ hL
  linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]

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
# Nested kind RAM, pe cost: the time at scalars (`ModSr2LayNestedKindRamPeCost7`)

Prefix `sr2lnkrpc`. `sr2lnkrpc_TS_poly`: if all polylog scalars are `≤ L0` and the values have
`log₂ ≤ L0`, then `TS ≤ 10^48 L0^48 (1 + nF nI² + nF² nI + nF nI nR nJ)`.
-/

namespace APSPResearch.Modular.SharedRows

set_option maxHeartbeats 4000000 in
theorem sr2lnkrpc_TS_poly {G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K L0 : ℕ}
    (hL : 1 ≤ L0) (hF : 1 ≤ nF) (hI : 1 ≤ nI) (hR : 1 ≤ nR) (hJ : 1 ≤ nJ)
    (hG : G ≤ L0) (hG' : G' ≤ L0) (ht : t ≤ L0) (hKc : Kc ≤ L0) (hPc : Pc ≤ L0) (hlT : lT ≤ L0)
    (hlF : lF ≤ L0) (hlI : lI ≤ L0) (hlA : lA ≤ L0) (hwm : wm ≤ L0) (hCH : CH ≤ L0) (hCF : CF ≤ L0)
    (hTL : TL ≤ L0) (hQ : QM ≤ L0) (hE : E ≤ L0) (hnK : np * K ≤ L0)
    (hX : Nat.log2 X ≤ L0) (hBF : Nat.log2 pBF ≤ L0) (hBI : Nat.log2 pBI ≤ L0)
    (hBA : Nat.log2 pBA ≤ L0) (hnT : Nat.log2 nT ≤ L0) (hnF : Nat.log2 nF ≤ L0) :
    sr2lnkrptTS G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K ≤
      10 ^ 12 * (10 ^ 12 * L0 ^ 16) ^ 3 *
        (1 + nF * nI * nI + nF * nF * nI + nF * nI * (nR * nJ)) := by
  have hΛ0 : 1 ≤ 10 ^ 12 * L0 ^ 16 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL1 : L0 ≤ 10 ^ 12 * L0 ^ 16 := by
    have := Nat.le_self_pow (n := 16) (by norm_num) L0
    nlinarith
  have hΛ9 : 10 ^ 9 * L0 ^ 9 ≤ 10 ^ 12 * L0 ^ 16 := by
    have : L0 ^ 9 ≤ L0 ^ 16 := Nat.pow_le_pow_right hL (by norm_num)
    nlinarith
  refine sr2lnkrpc_TS_le (Λ := 10 ^ 12 * L0 ^ 16) hΛ0 hF hI hR hJ ?_ ?_ ?_ ?_ ?_
    (hE.trans hL1) (hQ.trans hL1) (hPc.trans hL1) (hnK.trans hL1) ?_ ?_
  · exact (sr2lnkrpc_TX_le hG ht hKc hlT hlF hlI hwm hX hBF hBI).trans
      ((sr2lnkrpc_TX_poly hL).trans hΛ9)
  · exact (sr2lnkrpc_TP_le hG hG' ht hKc hlF hlI hwm hCH hTL hX hBF hBI).trans
      (sr2lnkrpc_TP_poly hL)
  · exact (sr2lnkrpc_TQ_le hG hG' ht hKc hlF hwm hCF hX hBF).trans (sr2lnkrpc_TQ_poly hL)
  · exact (sr2lnkrpc_TO_le hG hG' ht hKc hlF hlI hwm hCH hCF hTL hX hBF hBI).trans
      (sr2lnkrpc_TO_poly hL)
  · exact (sr2lnkrpc_FK_le hG ht hKc hlT hlA hwm hX hBA).trans (sr2lnkrpc_FK_poly hL)
  · exact sr2lnkrpc_Ld_poly hL hnT hnF
  · exact sr2lnkrpc_Ky_poly hL hG ht hKc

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
# Nested kind RAM, pe cost: the margins (`ModSr2LayNestedKindRamPeCost2`)

Prefix `sr2lnkrpc`. Pure arithmetic: the `Kk η` slack is at most `σ/8`
(`sr2lnkrpc_Kk_eta`), and the exponent margins from `Sr2StateInv`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrpc_Ks_cast (L : Sr2LaySpec) : ((sr2lnkEmaxKs L : ℚ) : ℝ) = sr2lnkwKs L := by
  unfold sr2lnkEmaxKs sr2lnkwKs
  push_cast
  rfl

/-- `Kk · η ≤ σ/8` for `0 ≤ η ≤ sr2lnkEmax L`. -/
theorem sr2lnkrpc_Kk_eta {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2lnkEmax L) :
    ((sr2lnkwKk L : ℕ) : ℚ) * η ≤ sr2LSlack / 8 := by
  have hδ0 := sr2lnksDel_pos hk hL
  have hδs := sr2lnksDel_le_slack L
  have hσ0 := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  have hKs0 := sr2lnkEmaxKs_nonneg L
  -- work in ℚ
  have hKk : ((sr2lnkwKk L : ℕ) : ℝ) ≤ (sr2lnkwKs L + 1) / ((sr2lnksDel L : ℚ) : ℝ) + 1 := by
    unfold sr2lnkwKk
    exact (Nat.ceil_lt_add_one (by
      have : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hδ0
      have : 0 ≤ sr2lnkwKs L := by rw [← sr2lnkrpc_Ks_cast]; exact_mod_cast hKs0
      positivity)).le
  have hKq : ((sr2lnkwKk L : ℕ) : ℚ) ≤ (sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1 := by
    have h2 : (((sr2lnkwKk L : ℕ) : ℚ) : ℝ) ≤ (((sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1 : ℚ) : ℝ) := by
      push_cast
      rw [sr2lnkrpc_Ks_cast]
      simpa using hKk
    exact_mod_cast h2
  have hE : η ≤ sr2LSlack * sr2lnksDel L / (16 * (sr2lnkEmaxKs L + 2)) := hηm
  have hpos : 0 < 16 * (sr2lnkEmaxKs L + 2) := by positivity
  have hE' : η * (16 * (sr2lnkEmaxKs L + 2)) ≤ sr2LSlack * sr2lnksDel L := by
    rwa [le_div_iff₀ hpos] at hE
  set K := sr2lnkEmaxKs L
  set δ := sr2lnksDel L
  set σ := sr2LSlack
  have h1 : ((sr2lnkwKk L : ℕ) : ℚ) * η ≤ ((K + 1) / δ + 1) * η :=
    mul_le_mul_of_nonneg_right hKq hη
  have h2 : (K + 1) / δ * η ≤ σ / 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
    nlinarith
  have h3 : η ≤ σ / 32 := by nlinarith
  calc ((sr2lnkwKk L : ℕ) : ℚ) * η ≤ ((K + 1) / δ + 1) * η := h1
    _ = (K + 1) / δ * η + η := by ring
    _ ≤ σ / 8 := by linarith

/-- **The margins** at a state `s` with the slack `x = σ/4 + Kk η ≤ σ/2`, `0 ≤ η ≤ σ/8`:
`e = k + x`. -/
theorem sr2lnkrpc_margins {σ : ℚ} {s : Sr2Lists} {parent w d k t x η : ℚ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 1000) (h : Sr2StateInv σ s parent w d k t) (ht : 0 ≤ t)
    (hx0 : 0 ≤ x) (hx : x ≤ σ / 2) (hη0 : 0 ≤ η) (hη : η ≤ σ / 8) :
    4 * (k + x) ≤ sr2fsF s - d ∧
      2 * (k + x) + s.R + (s.B - s.G) + 2 * η ≤ sr2fsF s - d := by
  have := h.dk
  have := h.k_pos
  have := h.d_pos
  have := h.w_lt
  have := h.A_gt
  have := h.B_gt
  have := h.RG
  have := h.AG
  have := h.G_lt
  have := h.G_nonneg
  unfold sr2fsF
  constructor <;> linarith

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
# Nested kind RAM, pe cost: the combination (`ModSr2LayNestedKindRamPeCost3`)

Prefix `sr2lnkrpc`. `sr2lcPow` algebra and `sr2lnkrpc_comb`:
`ND ≤ Cd L^Kd N^e`, `T ≤ P(a) + P(b)`, `e + a, e + b ≤ E` give `ND (T + 1) ≤ pow … E`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrpc_pmul {N : ℕ} (hN : 1 ≤ N) (C1 C2 : ℝ) (K1 K2 : ℕ) (r1 r2 : ℚ) :
    sr2lcPow C1 K1 N r1 * sr2lcPow C2 K2 N r2 = sr2lcPow (C1 * C2) (K1 + K2) N (r1 + r2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold sr2lcPow
  rw [Rat.cast_add, Real.rpow_add hN0, pow_add]
  ring

theorem sr2lnkrpc_ple {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {K K' : ℕ}
    (hK : K ≤ K') {r r' : ℚ} (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 := sr2lcPow_mono hC K hN hr
  refine h1.trans ?_
  unfold sr2lcPow
  have hp : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hx hK
  have hq : 0 ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) := by positivity
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have := mul_le_mul hCC hp hp0 (hC.trans hCC)
  exact mul_le_mul_of_nonneg_right this hq

theorem sr2lnkrpc_pnn {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) (r : ℚ) :
    0 ≤ sr2lcPow C K N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  unfold sr2lcPow; positivity

theorem sr2lnkrpc_comb {N : ℕ} (hN : 1 ≤ N) {ND Tr Cd C1 C2 : ℝ} {Kd K1 K2 : ℕ} {e a b E : ℚ}
    (hTr0 : 0 ≤ Tr) (hCd : 0 ≤ Cd) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hND : ND ≤ sr2lcPow Cd Kd N e)
    (hT : Tr ≤ sr2lcPow C1 K1 N a + sr2lcPow C2 K2 N b)
    (h1 : e + a ≤ E) (h2 : e + b ≤ E) (h3 : e ≤ E) :
    ND * (Tr + 1) ≤ sr2lcPow (Cd * C1 + Cd * C2 + Cd) (Kd + K1 + K2) N E := by
  have hpd := sr2lnkrpc_pnn hN hCd Kd e
  have h10 : sr2lcPow 1 0 N 0 = 1 := by unfold sr2lcPow; simp
  have hT1 : Tr + 1 ≤ sr2lcPow C1 K1 N a + sr2lcPow C2 K2 N b + sr2lcPow 1 0 N 0 := by
    linarith
  have hm : ND * (Tr + 1) ≤ sr2lcPow Cd Kd N e *
      (sr2lcPow C1 K1 N a + sr2lcPow C2 K2 N b + sr2lcPow 1 0 N 0) :=
    mul_le_mul hND hT1 (by linarith) hpd
  refine hm.trans ?_
  rw [mul_add, mul_add, sr2lnkrpc_pmul hN, sr2lnkrpc_pmul hN, sr2lnkrpc_pmul hN]
  have e1 := sr2lnkrpc_ple hN (mul_nonneg hCd hC1) (le_refl (Cd * C1))
    (show Kd + K1 ≤ Kd + K1 + K2 by omega) h1
  have e2 := sr2lnkrpc_ple hN (mul_nonneg hCd hC2) (le_refl (Cd * C2))
    (show Kd + K2 ≤ Kd + K1 + K2 by omega) h2
  have e3 := sr2lnkrpc_ple hN (mul_nonneg hCd zero_le_one) (le_refl (Cd * 1))
    (show Kd + 0 ≤ Kd + K1 + K2 by omega) (show e + 0 ≤ E by linarith)
  have hs : sr2lcPow (Cd * C1 + Cd * C2 + Cd) (Kd + K1 + K2) N E =
      sr2lcPow (Cd * C1) (Kd + K1 + K2) N E + sr2lcPow (Cd * C2) (Kd + K1 + K2) N E +
        sr2lcPow (Cd * 1) (Kd + K1 + K2) N E := by
    unfold sr2lcPow; ring
  rw [hs]
  linarith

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
# Nested kind RAM, pe cost: the `cost` field (`ModSr2LayNestedKindRamPeCost4`)

Prefix `sr2lnkrpc`. **`sr2lnkrpc_cost_of`**: for any instance-free `T` with
`T ≤ P(2e) + P(e + (R + η) + (B − G + η))` (`P = sr2lcPow C K N`, `e = k + σ/4 + Kk η`
at `es.map (srExchRate N)`), the `cost` field of `Sr2lnkraPe` holds.
-/

namespace APSPResearch.Modular.SharedRows

/-- The shape of the time bound `cost_of` needs: `e = k + σ/4 + Kk η`. -/
noncomputable def sr2lnkrpcE (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lnkwKk L * η

/-- Hypothesis on the time `T`. -/
def Sr2lnkrpcTime (S : Sr2NodeSpec) (L : Sr2LaySpec) (T : ℚ → ℕ → List ℕ → ℕ) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (2 * sr2lnkrpcE L η N es) +
        sr2lcPow C K N (sr2lnkrpcE L η N es + ((S.st (es.map (srExchRate N))).R + η) +
          ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))

set_option maxHeartbeats 1000000 in
theorem sr2lnkrpc_cost_of {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {nc : ℕ} (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (T : ℚ → ℕ → List ℕ → ℕ) (hT : Sr2lnkrpcTime S L T) :
    ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
      (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
          (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad * (T η N es + 1) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2lnkraE S L η N es) := by
  intro η hη hηm
  obtain ⟨N2, C2, K2, hC2, h2⟩ := hT η hη hηm
  set cd : ℕ := 2 * sr2lnkvKt L η * L.nb * (L.nb * sr2lnkB L) * sr2lnkwRad L nc
  set Ck := sr2lnkwCk L nc η
  set Cd : ℝ := 4 * (cd : ℝ) * Ck
  have hCk := sr2lnkwCk_nonneg L nc η
  have hCd : 0 ≤ Cd := by positivity
  refine ⟨max N2 (2 ^ (sr2lnkK L * sr2lnkBp L nc)), Cd * C2 + Cd * C2 + Cd, 1 + K2 + K2,
    by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN2 : N2 ≤ N := le_trans (le_max_left _ _) hN
  have hNb : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := le_trans (le_max_right _ _) hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hNb
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLg : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hNR; linarith
  -- nd * rad
  have hnd := sr2lnkrpc_nd_le hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hNb om hdom
  have hnT := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hNb om hdom
  have hlog : ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
    have h := sr2so_log2_le hN1
    have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  set e := sr2lnkrpcE L η N es with he
  set Y := (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
    (sr2lnksT L nc η N es)
  have hnT' : (Y : ℝ) ≤ sr2lcPow Ck 0 N e := hnT
  have hND : (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
      (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad : ℕ) : ℝ) ≤ sr2lcPow Cd 1 N e := by
    have h1 : (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
      (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad : ℕ) : ℝ) ≤
        (cd : ℝ) * (((Nat.log2 N : ℕ) : ℝ) + 1) * (Y : ℝ) := by
      have h' : (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
          (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad ≤ cd * ((Nat.log2 N + 1) * Y) := hnd
      have h'' := (Nat.cast_le (α := ℝ)).mpr h'
      push_cast at h'' ⊢
      linarith
    refine h1.trans ?_
    have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ (cd : ℝ) := Nat.cast_nonneg _
    have : (cd : ℝ) * (((Nat.log2 N : ℕ) : ℝ) + 1) * (Y : ℝ) ≤
        (cd : ℝ) * (4 * (Real.log (N : ℝ) + 1)) * sr2lcPow Ck 0 N e :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hc0) hnT' hY0 (by positivity)
    refine this.trans (le_of_eq ?_)
    unfold sr2lcPow; simp only [Cd, pow_one, pow_zero]; ring
  have hTb := h2 N es hN2 hdom
  obtain ⟨parent, t, ht0, hinv⟩ := hset _ hdom
  have hKe := sr2lnkrpc_Kk_eta hk hL hη.le hηm
  have hδs := sr2lnksDel_le_slack L
  have hσ0 := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hδ0 := sr2lnksDel_pos hk hL
  have hηs : η ≤ sr2LSlack / 8 := by
    have := sr2lnkEmax_le L hδ0.le
    have h3 : sr2LSlack * sr2lnksDel L ≤ sr2LSlack * sr2LSlack := by nlinarith
    have h4 : sr2LSlack * sr2LSlack ≤ sr2LSlack * (1 / 1000) := by nlinarith
    linarith
  have hKk0 : (0 : ℚ) ≤ (sr2lnkwKk L : ℚ) * η := by positivity
  have hm := sr2lnkrpc_margins (x := sr2LSlack / 4 + sr2lnkwKk L * η) hσ0 hσ1 hinv ht0
    (by linarith) (by linarith) hη.le hηs
  have hk0 := hinv.k_pos
  have hKeta : (0 : ℚ) ≤ sr2lnkwKeta L * η := by positivity
  have hEdef : sr2lnkraE S L η N es = sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lnkwKeta L * η := rfl
  have hee : e = L.k (es.map (srExchRate N)) + (sr2LSlack / 4 + sr2lnkwKk L * η) := by
    rw [he, sr2lnkrpcE]; ring
  have hcomb := sr2lnkrpc_comb (N := N) hN1 (Tr := (T η N es : ℝ)) (Cd := Cd) (C1 := C2)
    (C2 := C2) (Kd := 1) (K1 := K2) (K2 := K2) (e := e)
    (a := 2 * e) (b := e + ((S.st (es.map (srExchRate N))).R + η) +
      ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
    (E := sr2lnkraE S L η N es) (Nat.cast_nonneg _) hCd hC2 hC2 hND hTb
    (by rw [hEdef, hee]; obtain ⟨m1, -⟩ := hm; linarith)
    (by rw [hEdef, hee]; obtain ⟨-, m2⟩ := hm; linarith)
    (by rw [hEdef, hee]; obtain ⟨m1, -⟩ := hm; linarith)
  push_cast at hcomb ⊢
  exact hcomb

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
# Nested kind RAM, pe cost: instance facts (`ModSr2LayNestedKindRamPeCost8`)

Prefix `sr2lnkrpc`. The size facts about the exact scalars of `sr2lnkrptT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrpc_log2_le {x a : ℕ} (h : x ≤ 2 ^ a) : Nat.log2 x ≤ a := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have : x < 2 ^ (a + 1) := lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := (Nat.log2_lt (by omega)).mpr this
    omega

theorem sr2lnkrpc_log2_pow {N k : ℕ} : Nat.log2 (N ^ k) ≤ k * (Nat.log2 N + 1) := by
  apply sr2lnkrpc_log2_le
  calc N ^ k ≤ (2 ^ (Nat.log2 N + 1)) ^ k :=
        Nat.pow_le_pow_left (Nat.lt_log2_self (n := N)).le k
    _ = 2 ^ (k * (Nat.log2 N + 1)) := by rw [← pow_mul]; ring_nf

theorem sr2lnkrpc_prod_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- `nFam ≥ 1`. -/
theorem sr2lnkrpc_nFam_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ Z.nFam t := by
  unfold Sr2lnkdSplit.nFam
  refine sr2lnkrpc_prod_pos fun x hx => ?_
  unfold sr2lnklBs at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sr2lnklR_pos _ _ _ _ _

theorem sr2lnkrpc_nI_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ sr2lnktNI Z t := by
  unfold sr2lnktNI
  refine sr2lnkrpc_prod_pos fun x hx => ?_
  unfold sr2lnklBs at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sr2lnklR_pos _ _ _ _ _


set_option maxHeartbeats 4000000 in
/-- **The time at an instance, in naturals.** -/
theorem sr2lnkrpc_Tnat {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 ≤ η)
    : ∃ (c4 : ℕ) (N1 : ℕ), ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      sr2lnkrptT hk hL nc om η N es ≤ c4 * (Nat.log2 N + 1) ^ 48 *
        (1 + (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) *
            (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
          (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) *
            (srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
              srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)))
      + 10 * (18 + es.length) + 10 := by
  obtain ⟨cc, hcc1, hcc2, hcc3, hcc4, hcc5, hcc6, hcc7, hcc8, hcc9, hcc10, hcc11, hcc12, hcc13, hcc14,
      hcc15⟩ : ∃ cc : ℕ, 1 ≤ cc ∧ L.nb ≤ cc ∧ sr2lnkvKt L η ≤ cc ∧ L.nb * sr2lnkB L ≤ cc ∧
      L.nb * sr2lnkvKt L η * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc ≤ cc ∧
      (sr2lnkreFT L nc).wl.length ≤ cc ∧ (sr2lnkreFF L nc).wl.length ≤ cc ∧
      (sr2lnkrpdFI L nc).wl.length ≤ cc ∧ (sr2lnkreFA L nc).wl.length ≤ cc ∧
      sr2lnkreWm L nc ≤ cc ∧ sr2lnkrpd2CH L nc ≤ cc ∧ sr2lnkrptTL L nc ≤ cc ∧
      sr2lnkrpd2Ew L ≤ cc ∧ L.np * sr2lnkesK L ≤ cc ∧
      2 * sr2lnkvKt L η * sr2lnkwC L nc + sr2lnkvKt L η * sr2lnkwC L nc ≤ cc :=
    ⟨1 + L.nb + sr2lnkvKt L η + L.nb * sr2lnkB L +
      L.nb * sr2lnkvKt L η * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc +
      (sr2lnkreFT L nc).wl.length + (sr2lnkreFF L nc).wl.length + (sr2lnkrpdFI L nc).wl.length +
      (sr2lnkreFA L nc).wl.length + sr2lnkreWm L nc + sr2lnkrpd2CH L nc + sr2lnkrptTL L nc +
      sr2lnkrpd2Ew L + L.np * sr2lnkesK L +
      (2 * sr2lnkvKt L η * sr2lnkwC L nc + sr2lnkvKt L η * sr2lnkwC L nc),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨10 ^ 48 * cc ^ 48 * 2, max 2 (2 ^ (sr2lnkK L * sr2lnkBp L nc)), fun N es hN hdom => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNb : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := le_trans (le_max_right _ _) hN
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hNb
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  set l := Nat.log2 N + 1 with hl
  have hl1 : 1 ≤ l := by omega
  set Kt := sr2lnkvKt L η with hKt
  set Cw := sr2lnkwC L nc with hCw
  set Zs := sr2lnkreZ hk hL nc om η N es with hZs
  set ti := sr2lnksT L nc η N es with hti
  have htl : ti ≤ Kt * l := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom'
    have hM := sr2lnkM_pos L
    nlinarith
  have hZ : ∀ g, Zs.hi g ≤ (sr2lnkreΓ hk hL nc om η N es).tg g ∧
      Zs.yi g ≤ (sr2lnkreΓ hk hL nc om η N es).ch g :=
    fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g
  have hFI := sr2lnkrpc_nF_nI_le Zs hZ ti
  have hF1 := sr2lnkrpc_nFam_pos Zs ti
  have hI1 := sr2lnkrpc_nI_pos Zs ti
  have hFT := sr2lnkrpc_nFam_le_nTag Zs ti
  have hTg : Zs.nTag ti ≤ 2 ^ (ti * Cw) := sr2lnkw_nTag_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks ti
  have hlgT : Nat.log2 (Zs.nTag ti) ≤ cc * l := by
    have h1 := sr2lnkrpc_log2_le hTg
    have h2 : ti * Cw ≤ Kt * l * Cw := Nat.mul_le_mul_right _ htl
    have h3 : Kt * Cw * l ≤ cc * l := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hlgF : Nat.log2 (Zs.nFam ti) ≤ cc * l :=
    (sr2lnkrexm_log2_mono hFT).trans hlgT
  have hlgX : Nat.log2 (sr2lnkrpd2X L nc η N) ≤ cc * l := by
    have h1 := sr2lnkrpc_log2_pow (N := N) (k := 2 * Kt * Cw)
    have h3 : 2 * Kt * Cw * l ≤ cc * l := Nat.mul_le_mul_right _ (by omega)
    unfold sr2lnkrpd2X
    exact h1.trans h3
  have hSA : 1 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) :=
    srExpSizeExact_pos N _
  have hSB : 1 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η) := srExpSizeExact_pos N _
  set SA := srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) with hSAd
  set SB := srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η) with hSBd
  have hc : ∀ x : ℕ, x ≤ cc → x ≤ cc * l := fun x hx => hx.trans (Nat.le_mul_of_pos_right _ hl1)
  have hKl : Kt * l ≤ cc * l := Nat.mul_le_mul_right _ hcc3
  have hPcl : L.nb * (Kt * l) * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc ≤ cc * l := by
    have : L.nb * (Kt * l) * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc =
        (L.nb * Kt * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc) * l := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hcc5
  have hEl : sr2lnkrpd2Ew L * l ≤ cc * l := Nat.mul_le_mul_right _ hcc13
  have hTS := sr2lnkrpc_TS_poly (L0 := cc * l) (nF := Zs.nFam ti) (nI := sr2lnktNI Zs ti)
    (nT := Zs.nTag ti) (nR := SA) (nJ := SB) (by nlinarith) hF1 hI1 hSA hSB (hc _ hcc2) (hc _ hcc2)
    hKl (hc _ hcc4) hPcl (hc _ hcc6) (hc _ hcc7) (hc _ hcc8) (hc _ hcc9) (hc _ hcc10) (hc _ hcc11) (hc _ hcc11)
    (hc _ hcc12) hPcl hEl (hc _ hcc14) hlgX hlgX hlgX hlgX hlgT hlgF
  unfold sr2lnkrptT
  have hnI : sr2lnktNI Zs ti ≤ Zs.nTag ti := le_trans (Nat.le_mul_of_pos_left _ hF1) hFI
  have hnF : Zs.nFam ti ≤ Zs.nTag ti := hFT
  have hS : 1 + Zs.nFam ti * sr2lnktNI Zs ti * sr2lnktNI Zs ti + Zs.nFam ti * Zs.nFam ti * sr2lnktNI Zs ti +
      Zs.nFam ti * sr2lnktNI Zs ti * (SA * SB) ≤
      2 * (1 + Zs.nTag ti * Zs.nTag ti + Zs.nTag ti * (SA * SB)) := by
    have a1 : Zs.nFam ti * sr2lnktNI Zs ti * sr2lnktNI Zs ti ≤ Zs.nTag ti * Zs.nTag ti :=
      Nat.mul_le_mul hFI hnI
    have a2 : Zs.nFam ti * Zs.nFam ti * sr2lnktNI Zs ti ≤ Zs.nTag ti * Zs.nTag ti := by
      calc Zs.nFam ti * Zs.nFam ti * sr2lnktNI Zs ti = Zs.nFam ti * (Zs.nFam ti * sr2lnktNI Zs ti) := by ring
        _ ≤ Zs.nTag ti * Zs.nTag ti := Nat.mul_le_mul hnF hFI
    have a3 : Zs.nFam ti * sr2lnktNI Zs ti * (SA * SB) ≤ Zs.nTag ti * (SA * SB) :=
      Nat.mul_le_mul_right _ hFI
    have hY1 : 1 ≤ 2 * 1 := by norm_num
    omega
  -- `generalize`: `ring` would otherwise see through `l := Nat.log2 N + 1` and expand `(Nat.log2 N + 1) ^ 48`.
  have hpw : 10 ^ 12 * (10 ^ 12 * (cc * l) ^ 16) ^ 3 = 10 ^ 48 * cc ^ 48 * l ^ 48 := by
    generalize l = x; ring
  rw [hpw] at hTS
  have h1 := Nat.mul_le_mul_left (10 ^ 48 * cc ^ 48 * l ^ 48) hS
  have h2 : 10 ^ 48 * cc ^ 48 * l ^ 48 * (2 * (1 + Zs.nTag ti * Zs.nTag ti + Zs.nTag ti * (SA * SB))) =
      10 ^ 48 * cc ^ 48 * 2 * l ^ 48 * (1 + Zs.nTag ti * Zs.nTag ti + Zs.nTag ti * (SA * SB)) := by
    generalize l = x; ring
  rw [h2] at h1
  linarith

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
# Nested kind RAM, pe cost: `Sr2lnkrpcTime` for `sr2lnkrptT` (`ModSr2LayNestedKindRamPeCost9`)

Prefix `sr2lnkrpc`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrpc_log2_local {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have h := sr2so_log2_le hN
  have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

set_option maxHeartbeats 4000000 in
theorem sr2lnkrpc_time {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) {nc : ℕ}
    (hnc : 0 < nc) (om : Sr2lnkxOm L nc) :
    Sr2lnkrpcTime S L (fun η N es => sr2lnkrptT hk hL nc om η N es) := by
  intro η hη hηm
  obtain ⟨c4, N1, h⟩ := sr2lnkrpc_Tnat hk hL hnc om hη.le
  set Ck := sr2lnkwCk L nc η with hCk
  have hCk0 := sr2lnkwCk_nonneg L nc η
  set c5 : ℝ := (c4 : ℝ) * 4 ^ 48 with hc5
  have hc50 : 0 ≤ c5 := by positivity
  refine ⟨max N1 (2 ^ (sr2lnkK L * sr2lnkBp L nc)),
    c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck, 48, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNb : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 1 ≤ N := le_trans Nat.one_le_two_pow hNb
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN0 : (0 : ℝ) < N := by linarith
  have hT := h N es hN1 hdom
  have hlen : es.length = m := by simpa using har _ hdom
  obtain ⟨parent, t, ht0, hinv⟩ := hset _ hdom
  have hnT := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hNb om hdom
  set Y := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) with hY
  set SA := srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) with hSA
  set SB := srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)
    with hSB
  set e := sr2lnkrpcE L η N es with he
  have hk0 := hinv.k_pos
  have hσ0 := sr2LSlack_pos
  have hKk0 : (0 : ℚ) ≤ (sr2lnkwKk L : ℚ) * η := by positivity
  have he0 : 0 ≤ e := by rw [he, sr2lnkrpcE]; linarith
  have hRη : 0 ≤ (S.st (es.map (srExchRate N))).R + η := by
    have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; have := hinv.G_nonneg; linarith
  have hBη : 0 ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  obtain ⟨-, hSAr⟩ := sr2lnkw_size hNpos hRη
  obtain ⟨-, hSBr⟩ := sr2lnkw_size hNpos hBη
  have hSA' : (SA : ℝ) ≤ (N : ℝ) ^ (((S.st (es.map (srExchRate N))).R + η : ℚ) : ℝ) := hSAr
  have hSB' : (SB : ℝ) ≤ (N : ℝ) ^ (((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η : ℚ) : ℝ) := hSBr
  have hY' : (Y : ℝ) ≤ Ck * (N : ℝ) ^ ((e : ℚ) : ℝ) := by
    have := hnT
    unfold sr2lcPow at this
    rw [he, sr2lnkrpcE]
    push_cast
    simpa using this
  set Lg := Real.log (N : ℝ) + 1 with hLg
  have hLg1 : 1 ≤ Lg := by have := Real.log_nonneg hNR; linarith
  have hl : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 4 * Lg := by
    have := sr2lnkrpc_log2_local hNpos
    push_cast; linarith
  have hTR : ((sr2lnkrptT hk hL nc om η N es : ℕ) : ℝ) ≤ (c4 : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) ^ 48 *
      (1 + (Y : ℝ) * Y + (Y : ℝ) * ((SA : ℝ) * SB)) + 10 * (18 + m) + 10 := by
    have := hT
    rw [hlen] at this
    exact_mod_cast this
  set a : ℝ := (N : ℝ) ^ ((e : ℚ) : ℝ) with ha
  set A : ℝ := (N : ℝ) ^ (((S.st (es.map (srExchRate N))).R + η : ℚ) : ℝ) with hA
  set Bb : ℝ := (N : ℝ) ^ (((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η : ℚ) : ℝ) with hBb
  have ha1 : 1 ≤ a := Real.one_le_rpow hNR (by exact_mod_cast he0)
  have hA0 : 0 ≤ A := Real.rpow_nonneg hN0.le _
  have hB0 : 0 ≤ Bb := Real.rpow_nonneg hN0.le _
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hSA0 : (0 : ℝ) ≤ SA := Nat.cast_nonneg _
  have hSB0 : (0 : ℝ) ≤ SB := Nat.cast_nonneg _
  have hp2 : (N : ℝ) ^ (((2 * e : ℚ)) : ℝ) = a * a := by
    rw [ha, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hp3 : (N : ℝ) ^ (((e + ((S.st (es.map (srExchRate N))).R + η) +
      ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) : ℚ)) : ℝ) =
      a * A * Bb := by
    rw [ha, hA, hBb, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; push_cast; ring_nf
  -- From here on only the names are used. Clearing the values keeps `ring`/`nlinarith`/`linarith`
  -- from seeing through them (`Lg ^ 48 = (log N + 1) ^ 48` would be expanded binomially).
  have hCk0' : 0 ≤ Ck := hCk0
  have hCa : 0 ≤ Ck * a := mul_nonneg hCk0' (by linarith)
  clear_value a A Bb Lg c5 Ck Y SA SB e
  have hl48 : ((Nat.log2 N + 1 : ℕ) : ℝ) ^ 48 ≤ 4 ^ 48 * Lg ^ 48 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hl 48
  have hu1 : 1 ≤ Lg ^ 48 := one_le_pow₀ hLg1
  have hc4 : 0 ≤ (c4 : ℝ) := Nat.cast_nonneg _
  have hYY : (Y : ℝ) * Y ≤ Ck ^ 2 * (a * a) := by
    calc (Y : ℝ) * Y ≤ (Ck * a) * (Ck * a) := mul_le_mul hY' hY' hY0 hCa
      _ = _ := by ring
  have hYS : (Y : ℝ) * ((SA : ℝ) * SB) ≤ Ck * (a * A * Bb) := by
    calc (Y : ℝ) * ((SA : ℝ) * SB) ≤ (Ck * a) * (A * Bb) :=
          mul_le_mul hY' (mul_le_mul hSA' hSB' hSB0 hA0) (mul_nonneg hSA0 hSB0) hCa
      _ = _ := by ring
  have hmain : (c4 : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) ^ 48 *
      (1 + (Y : ℝ) * Y + (Y : ℝ) * ((SA : ℝ) * SB)) ≤
      c5 * Lg ^ 48 * (1 + Ck ^ 2 * (a * a) + Ck * (a * A * Bb)) := by
    have h1 : (c4 : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) ^ 48 ≤ c5 * Lg ^ 48 := by
      rw [hc5]; nlinarith [mul_le_mul_of_nonneg_left hl48 hc4]
    have h2 : (1 + (Y : ℝ) * Y + (Y : ℝ) * ((SA : ℝ) * SB)) ≤
        1 + Ck ^ 2 * (a * a) + Ck * (a * A * Bb) := by linarith
    exact mul_le_mul h1 h2 (by positivity) (mul_nonneg hc50 (by positivity))
  unfold sr2lcPow
  rw [hp2, hp3, ← hLg]
  have haa : 1 ≤ a * a := by nlinarith
  have hAB : 0 ≤ a * A * Bb := mul_nonneg (mul_nonneg (by linarith) hA0) hB0
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hCk2 : 0 ≤ Ck ^ 2 := by positivity
  have haaL : 0 ≤ Lg ^ 48 * (a * a) := by positivity
  have h190 : (10 : ℝ) * (18 + m) + 10 ≤ (190 + 10 * m) * (Lg ^ 48 * (a * a)) := by
    have h := mul_le_mul hu1 haa (by norm_num) (by positivity)
    have h' : (1 : ℝ) ≤ Lg ^ 48 * (a * a) := by simpa using h
    have : (0 : ℝ) ≤ 190 + 10 * m := by positivity
    have := mul_le_mul_of_nonneg_left h' this
    linarith
  have hc5' : 0 ≤ c5 := hc50
  have hLgp : 0 ≤ Lg ^ 48 := by positivity
  have hq1 : c5 * Lg ^ 48 ≤ c5 * (Lg ^ 48 * (a * a)) := by
    apply mul_le_mul_of_nonneg_left _ hc5'
    have h := mul_le_mul_of_nonneg_left haa hLgp
    linarith
  have hexp : c5 * Lg ^ 48 * (1 + Ck ^ 2 * (a * a) + Ck * (a * A * Bb)) =
      c5 * Lg ^ 48 + c5 * Ck ^ 2 * (Lg ^ 48 * (a * a)) + c5 * Ck * (Lg ^ 48 * (a * A * Bb)) := by ring
  have hX2 : 0 ≤ Lg ^ 48 * (a * A * Bb) := mul_nonneg hLgp hAB
  have t1 : 0 ≤ c5 * Ck ^ 2 * (Lg ^ 48 * (a * a)) := mul_nonneg (mul_nonneg hc50 hCk2) haaL
  have t2 : 0 ≤ c5 * Ck * (Lg ^ 48 * (a * A * Bb)) := mul_nonneg (mul_nonneg hc50 hCk0') hX2
  have hgoal : (c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck) * Lg ^ 48 * (a * a) +
      (c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck) * Lg ^ 48 * (a * A * Bb) =
      c5 * (Lg ^ 48 * (a * a)) + c5 * Ck ^ 2 * (Lg ^ 48 * (a * a)) + (190 + 10 * m) * (Lg ^ 48 * (a * a))
        + c5 * Ck * (Lg ^ 48 * (a * a)) +
      ((c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck) * (Lg ^ 48 * (a * A * Bb))) := by ring
  have t3 : 0 ≤ c5 * Ck * (Lg ^ 48 * (a * a)) := mul_nonneg (mul_nonneg hc50 hCk0') haaL
  have hCX : c5 * Ck * (Lg ^ 48 * (a * A * Bb)) ≤
      (c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck) * (Lg ^ 48 * (a * A * Bb)) := by
    have : 0 ≤ (c5 * (1 + Ck ^ 2) + 190 + 10 * m) * (Lg ^ 48 * (a * A * Bb)) := by
      have := mul_nonneg hc50 (add_nonneg zero_le_one hCk2)
      exact mul_nonneg (by linarith) hX2
    linarith [show (c5 * (1 + Ck ^ 2) + 190 + 10 * m + c5 * Ck) * (Lg ^ 48 * (a * A * Bb)) =
      (c5 * (1 + Ck ^ 2) + 190 + 10 * m) * (Lg ^ 48 * (a * A * Bb)) +
        c5 * Ck * (Lg ^ 48 * (a * A * Bb)) by ring]
  linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, pe cost: the `cost` field (`ModSr2LayNestedKindRamPeCost10`)

Prefix `sr2lnkrpc`. **`sr2lnkrpc_cost`**: the `cost` field of `Sr2lnkraPe` for
`T := fun η N es => sr2lnkrptT hk hL nc om η N es`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrpc_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) {nc : ℕ}
    (hnc : 0 < nc) (om : Sr2lnkxOm L nc) :
    ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
      (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
          (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad *
          (sr2lnkrptT hk hL nc om η N es + 1) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2lnkraE S L η N es) :=
  sr2lnkrpc_cost_of hk hL hset hnc om (fun η N es => sr2lnkrptT hk hL nc om η N es)
    (sr2lnkrpc_time hk hL hset har hnc om)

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
# Nested kind RAM pe: the need (`ModSr2LayNestedKindRamPeDone2A`)

Prefix `sr2lnkrpe2`.
* `sr2lnkrpe2Need L nc η S K ps := ⟨polyBound (S + A) (K + e) ps, polyBound (S + A) (K + e) ps, 1⟩`
  (word = cells; `A, e` the constants of `sr2lnkrx_veng_pb`).
* `sr2lnkrpe2_need_poly : PolyNeedN (sr2lnkrpe2Need L nc η S K)`.
* `sr2lnkrpe2_hveng : sr2lnkrxVeng L nc η (ps.getD 0 0) ≤ (sr2lnkrpe2Need L nc η S K ps).word`.
* `sr2lnkrpe2_cells_ge : polyBound S K ps ≤ (sr2lnkrpe2Need L nc η S K ps).cells`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The machine-word constants. -/
noncomputable def sr2lnkrpe2A (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  Classical.choose (sr2lnkrx_veng_pb L nc η)

noncomputable def sr2lnkrpe2e (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  Classical.choose (Classical.choose_spec (sr2lnkrx_veng_pb L nc η))

theorem sr2lnkrpe2_veng (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) :
    sr2lnkrxVeng L nc η N ≤ sr2lnkrpe2A L nc η * (N + 1) ^ sr2lnkrpe2e L nc η :=
  Classical.choose_spec (Classical.choose_spec (sr2lnkrx_veng_pb L nc η)) N

/-- **The need of the nested pe.** -/
noncomputable def sr2lnkrpe2Need (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (S K : ℕ) (ps : List ℕ) : Need :=
  ⟨polyBound (S + sr2lnkrpe2A L nc η) (K + sr2lnkrpe2e L nc η) ps,
    polyBound (S + sr2lnkrpe2A L nc η) (K + sr2lnkrpe2e L nc η) ps, 1⟩

theorem sr2lnkrpe2_need_poly (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (S K : ℕ) :
    PolyNeedN (sr2lnkrpe2Need L nc η S K) :=
  ⟨S + sr2lnkrpe2A L nc η, K + sr2lnkrpe2e L nc η, fun ps =>
    ⟨le_rfl, le_rfl, Light.one_le_polyBound _ _ ps⟩⟩

theorem sr2lnkrpe2_pb_mono {s s' k k' : ℕ} (ps : List ℕ) (hs : s ≤ s') (hk : k ≤ k') :
    polyBound s k ps ≤ polyBound s' k' ps := by
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hs) (Nat.pow_le_pow_right h1 hk)

theorem sr2lnkrpe2_cells_ge (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (S K : ℕ) (ps : List ℕ) :
    polyBound S K ps ≤ (sr2lnkrpe2Need L nc η S K ps).cells :=
  sr2lnkrpe2_pb_mono ps (by omega) (by omega)

theorem sr2lnkrpe2_hveng (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (S K : ℕ) (ps : List ℕ) :
    sr2lnkrxVeng L nc η (ps.getD 0 0) ≤ (sr2lnkrpe2Need L nc η S K ps).word := by
  set A := sr2lnkrpe2A L nc η
  set e := sr2lnkrpe2e L nc η
  have h1 := sr2lnkrpe2_veng L nc η (ps.getD 0 0)
  have hp : (ps.getD 0 0 + 1) ^ e ≤ (ps.map (· + 1)).prod ^ e :=
    Nat.pow_le_pow_left (sr2lvkdn_getD_le_prod ps 0) e
  have hP1 : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
  have h2 : A ≤ 2 ^ (S + A) := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : (ps.map (· + 1)).prod ^ e ≤ (ps.map (· + 1)).prod ^ (K + e) :=
    Nat.pow_le_pow_right hP1 (by omega)
  unfold sr2lnkrpe2Need polyBound
  exact h1.trans (Nat.mul_le_mul h2 (hp.trans h3))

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
# Nested kind RAM pe: instance size bounds and the time bound (`ModSr2LayNestedKindRamPeNdA`)

Prefix `sr2lnkrpa`. The instance quantities of the pe time and words are bounded by the
instance-free scalars of `sr2lnkrptT`.
-/

set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Finset

section Nd

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)



theorem sr2lnkrpa_sum3 (G t Kc Bq : ℕ) (ks : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hk : ∀ j < G, ks j ≤ Kc) (hf : ∀ j < G, ∀ s < t, ∀ c < ks j, f j s c ≤ Bq) :
    ∑ j ∈ range G, ∑ s ∈ range t, ∑ c ∈ range (ks j), f j s c ≤ G * t * Kc * Bq := by
  calc ∑ j ∈ range G, ∑ s ∈ range t, ∑ c ∈ range (ks j), f j s c
      ≤ ∑ j ∈ range G, ∑ s ∈ range t, (ks j * Bq) := by
        refine sum_le_sum fun j hj => sum_le_sum fun s hs => ?_
        have := sum_le_card_nsmul (range (ks j)) (f j s) Bq
          (fun c hc => hf j (mem_range.1 hj) s (mem_range.1 hs) c (mem_range.1 hc))
        simpa using this
    _ ≤ ∑ j ∈ range G, ∑ s ∈ range t, (Kc * Bq) :=
        sum_le_sum fun j hj => sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hk j (mem_range.1 hj))
    _ = G * t * Kc * Bq := by simp [sum_const]; ring

variable (hnc : 0 < nc) {η} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
  {es : List ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)

include hk hL om hnc hη hN hpre

theorem sr2lnkrpa_N2 : 2 ≤ N := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  exact le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN

theorem sr2lnkrpa_t : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have h := sr2lnkv_tlog hk hL nc hnc hη hdom
  have hM := sr2lnkM_pos L
  nlinarith

theorem sr2lnkrpa_ks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  exact (sr2lnks_group hL hnc hdom hLr).2.1

theorem sr2lnkrpa_Kc :
    (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L :=
  sr2lnkw_Kc_le L _ nc _ η N es om (sr2lnkrpa_ks hk hL nc om hnc hη hN hpre)

theorem sr2lnkrpa_BT : (sr2lnkretxBT (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)).prod ≤
    sr2lnkrpd2X L nc η N := sr2lnkrpd2_nTag_le_X hk hL nc om hnc hη hN hpre

theorem sr2lnkrpa_BF : (sr2lnkretxBF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)).prod ≤
    sr2lnkrpd2X L nc η N := sr2lnkrpd2_hFX hk hL nc om hnc hη hN hpre

theorem sr2lnkrpa_BI : (sr2lnkretxBI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)).prod ≤
    sr2lnkrpd2X L nc η N := sr2lnkrpd2_hIX hk hL nc om hnc hη hN hpre

theorem sr2lnkrpa_BA :
    (sr2lnkrefkBA (Γ := sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)).prod ≤
      sr2lnkrpd2X L nc η N := by
  have hN2 := sr2lnkrpa_N2 hk hL nc om hnc hη hN hpre
  have htl := sr2lnkrpa_t hk hL nc om hnc hη hN hpre
  exact (sr2lnkw_PA_le (sr2lnkrpa_ks hk hL nc om hnc hη hN hpre) _).trans
    (sr2lnkw_two_pow_le hN2 htl _)

/-- `Pc ≤ nb t Kc Bq`. -/
theorem sr2lnkrpa_Pc :
    sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤
      L.nb * sr2lnksT L nc η N es * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc := by
  unfold sr2lnkbrPc
  rw [sr2lnks_G]
  refine le_trans (sr2lnkrpa_sum3 L.nb _ (L.nb * sr2lnkB L) (sr2lnkrpd2Bq L nc)
    (sr2lnkreΓ hk hL nc om η N es).ks _ ?_ ?_) le_rfl
  · intro j hj
    exact ((sr2lnkreΓ hk hL nc om η N es).ks_le j).trans (sr2lnkrpa_Kc hk hL nc om hnc hη hN hpre)
  · intro j hj s hs c hc
    have := sr2lnkrpd2_hBq hk hL nc om η N es j (by rw [sr2lnks_G]; exact hj)
    omega


theorem sr2lnkrpa_QM (κ' : ℕ) :
    sr2lnkreaQBF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ' ≤
      L.nb * sr2lnksT L nc η N es * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc := by
  unfold sr2lnkreaQBF
  rw [sr2lnks_G]
  refine sr2lnkrpa_sum3 L.nb _ (L.nb * sr2lnkB L) (sr2lnkrpd2Bq L nc)
    (sr2lnkreΓ hk hL nc om η N es).ks _ ?_ ?_
  · intro j hj
    exact ((sr2lnkreΓ hk hL nc om η N es).ks_le j).trans (sr2lnkrpa_Kc hk hL nc om hnc hη hN hpre)
  · intro j hj s hs c hc
    have := sr2lnkrpd2_hBq hk hL nc om η N es j (by rw [sr2lnks_G]; exact hj)
    have hq : sr2lnkreoQt (sr2lnkreZ hk hL nc om η N es) j
        (sr2lnkreoF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ' s j c) ≤
        (sr2lnkreΓ hk hL nc om η N es).oT j + (sr2lnkreΓ hk hL nc om η N es).oS j := by
      rw [sr2lnkrpd2_Qt_gen]
      unfold sr2lnkrpd2Qt
      exact (Finset.card_le_univ _).trans (by simp)
    exact le_trans (Nat.add_le_add (le_refl _) hq) this

theorem sr2lnkrpa_SA : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) :=
  hpre.size.1

theorem sr2lnkrpa_SB :
    numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) :=
  hpre.size.2.2.1


/-- The chosen `QM` (the bound of `aQBF`). -/
noncomputable def sr2lnkrpaQM (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  L.nb * (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc

theorem sr2lnkrpa_QM' (κ' : ℕ) :
    sr2lnkreaQBF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ' ≤ sr2lnkrpaQM L nc η N :=
  (sr2lnkrpa_QM hk hL nc om hnc hη hN hpre κ').trans (by
    unfold sr2lnkrpaQM
    have := sr2lnkrpa_t hk hL nc om hnc hη hN hpre
    gcongr)

theorem sr2lnkrpa_Pc' :
    sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤ sr2lnkrpaQM L nc η N :=
  (sr2lnkrpa_Pc hk hL nc om hnc hη hN hpre).trans (by
    unfold sr2lnkrpaQM
    have := sr2lnkrpa_t hk hL nc om hnc hη hN hpre
    gcongr)

omit hk hL om hnc hη hN hpre in
theorem sr2lnkrpa_Geq (G' : ℕ) (h : G' = L.nb) (G t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K : ℕ) :
    sr2lnkrptTS G G' t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K =
    sr2lnkrptTS G L.nb t Kc nF nI nT Pc pBF pBI pBA X CH CF TL lT lF lI lA wm nR nJ QM E np K := by
  subst h; rfl

local notation "ZZ" => sr2lnkreZ hk hL nc om η N es
local notation "ΓΓ" => sr2lnkreΓ hk hL nc om η N es
local notation "tt" => sr2lnksT L nc η N es

/-- **The pe time at the instance is at most the instance-free time (without the `10 na + 10`).** -/
theorem sr2lnkrpa_time (ℓ : ℕ) (T : List ℕ) (hTL : T.length = sr2lnkrptTL L nc) :
    sr2lnkrpdTg (sr2lnkrpdΛ L ℓ).G (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      (sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es))
      (sr2lnkrefrT (L.np * sr2lnkesK L) (L.np * sr2lnkesK L + 1)
        (sr2lnkreprT (sr2lnkreprTA (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) (sr2lnksT L nc η N es)
          (sr2lnkrpd2X L nc η N) (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) T numR numJ
          (sr2lnkrpaQM L nc η N) (sr2lnkrpd2Ew L * (Nat.log2 N + 1))) (L.np * sr2lnkesK L))
        (sr2lnkreprT (sr2lnkreprTA (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) (sr2lnksT L nc η N es)
          (sr2lnkrpd2X L nc η N) (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) T numR numJ
          (sr2lnkrpaQM L nc η N) (sr2lnkrpd2Ew L * (Nat.log2 N + 1))) (L.np * sr2lnkesK L))) ≤
    sr2lnkrptTS L.nb L.nb (sr2lnkvKt L η * (Nat.log2 N + 1)) (L.nb * sr2lnkB L)
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      (sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      (sr2lnkrpaQM L nc η N)
      (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N) (sr2lnkrpd2X L nc η N)
      (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) (sr2lnkrptTL L nc)
      (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length
      (sr2lnkreFA L nc).wl.length (sr2lnkreWm L nc)
      (srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
      (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
      (sr2lnkrpaQM L nc η N)
      (sr2lnkrpd2Ew L * (Nat.log2 N + 1)) L.np (sr2lnkesK L) := by
  have e1 := sr2lnkrpa_Geq (L := L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
    (sr2lnks_G _ _ _ _ _ _)
  have ht := sr2lnkrpa_t hk hL nc om hnc hη hN hpre
  have hm := sr2lnkrptTS_mono (G := L.nb) (G' := L.nb) (t := tt) (t' := sr2lnkvKt L η * (Nat.log2 N + 1))
    (Kc := (ΓΓ).Kc) (Kc' := L.nb * sr2lnkB L) (nF := (ZZ).nFam tt) (nF' := (ZZ).nFam tt)
    (nI := sr2lnktNI ZZ tt) (nI' := sr2lnktNI ZZ tt) (nT := (ZZ).nTag tt) (nT' := (ZZ).nTag tt)
    (Pc := sr2lnkbrPc ΓΓ tt) (Pc' := sr2lnkrpaQM L nc η N)
    (pBF := (sr2lnkretxBF ZZ tt).prod) (pBF' := sr2lnkrpd2X L nc η N)
    (pBI := (sr2lnkretxBI ZZ tt).prod) (pBI' := sr2lnkrpd2X L nc η N)
    (pBA := (sr2lnkrefkBA (Γ := ΓΓ) tt).prod) (pBA' := sr2lnkrpd2X L nc η N)
    (X := sr2lnkrpd2X L nc η N) (X' := sr2lnkrpd2X L nc η N)
    (CH := sr2lnkrpd2CH L nc) (CF := sr2lnkrpd2CH L nc) (TL := T.length)
    (lT := (sr2lnkreFT L nc).wl.length) (lF := (sr2lnkreFF L nc).wl.length)
    (lI := (sr2lnkrpdFI L nc).wl.length) (lA := (sr2lnkreFA L nc).wl.length) (wm := sr2lnkreWm L nc)
    (nR := numR) (nR' := srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (nJ := numJ) (nJ' := srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
    (QM := sr2lnkrpaQM L nc η N) (QM' := sr2lnkrpaQM L nc η N)
    (E := sr2lnkrpd2Ew L * (Nat.log2 N + 1)) (np := L.np) (K := sr2lnkesK L)
    ht (sr2lnkrpa_Kc hk hL nc om hnc hη hN hpre) le_rfl le_rfl le_rfl
    (sr2lnkrpa_Pc' hk hL nc om hnc hη hN hpre)
    (sr2lnkrpa_BF hk hL nc om hnc hη hN hpre) (sr2lnkrpa_BI hk hL nc om hnc hη hN hpre)
    (sr2lnkrpa_BA hk hL nc om hnc hη hN hpre) le_rfl (sr2lnkrpa_SA hk hL nc om hnc hη hN hpre)
    (sr2lnkrpa_SB hk hL nc om hnc hη hN hpre) le_rfl
  rw [hTL] at hm
  refine le_trans ?_ hm
  rw [← hTL]
  exact le_of_eq (Eq.trans (by rfl) (e1 ..))

end Nd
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
# Shared-rows 2.8532298: kind RAM library, constant tables (`ModSr2LayKindRamLibConst`)

Family-agnostic (prefix `sr2lkrc`). A kind's RAM needs constant tables of its block types (e.g.
the projected cell tables `sr2lvkpTab`, the balanced permutations `sr2lvkpfSigma`, the W12
records): fixed finite lists of naturals, possibly defined by `Classical.choose`. The program
`sr2lkrcBody l` (args `[A]`) stores `l` at `A`, one straight-line store per entry, in
`5 · |l|` steps (`sr2lkrc_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Stores `l` at `A + o, A + o + 1, …` (`A` in local `0`). -/
def sr2lkrcCB : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | o, x :: t => .store (v 0 +' k o) (k x) ;; sr2lkrcCB (o + 1) t

/-- The constant-table procedure: args `[A]`. -/
def sr2lkrcBody (l : List ℕ) : Stmt := sr2lkrcCB 0 l

theorem sr2lkrc_ends {lim : Limits} {P : Program} {dp : ℕ} (A : ℕ) :
    ∀ (l : List ℕ) (o : ℕ) (loc μ : ℕ → ℤ), loc 0 = (A : ℤ) →
      A + o + l.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      (∀ x ∈ l, (x : ℤ) ≤ lim.word) →
      Ends lim P dp (sr2lkrcCB o l) ⟨loc, μ⟩ (5 * l.length) (fun σ => σ.loc = loc ∧
        (∀ i (h : i < l.length), σ.mem (A + o + i) = (l[i] : ℤ)) ∧
        ∀ a, (a < A + o ∨ A + o + l.length ≤ a) → σ.mem a = μ a)
  | [], o, loc, μ, _, _, _, _ =>
    Ends.skip ⟨rfl, fun i h => absurd h (by simp), fun _ _ => rfl⟩
  | x :: t, o, loc, μ, h0, hsp, hsw, hw => by
    simp only [List.length_cons] at hsp
    have ha : (v 0 +' k o).val ⟨loc, μ⟩ = ((A + o : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h0]
    refine Ends.storeThen ?_ ⟨⟨trivial, by simpa using (show ((o : ℕ) : ℤ) ≤ lim.word by
        exact le_trans (by exact_mod_cast (show o ≤ lim.space by omega)) hsw), by
        show |(v 0 +' k o).val ⟨loc, μ⟩| ≤ lim.word
        rw [ha, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (show A + o ≤ lim.space by omega)) hsw⟩,
      hw x (by simp), by rw [ha]; exact ⟨by positivity, by exact_mod_cast (by omega)⟩⟩
      (by simp [Expr.cost])
    rw [ha, Int.toNat_natCast]
    have ih := sr2lkrc_ends (lim := lim) (P := P) (dp := dp) A t (o + 1) loc (Function.update μ (A + o) ((k x).val ⟨loc, μ⟩)) h0
      (by omega) hsw (fun y hy => hw y (by simp [hy]))
    refine ih.mono (by simp [Expr.cost]; omega) fun σ ⟨hl, hs, hk⟩ => ⟨hl, fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · rw [hk _ (Or.inl (by omega))]
        simp [Expr.val]
      · have := hs i (by simpa using hi)
        rw [show A + o + (i + 1) = A + (o + 1) + i by omega, this]
        simp
    · intro a ha'
      simp only [List.length_cons] at ha'
      have hne : a ≠ A + o := by omega
      have hk' := hk a (by omega)
      rw [hk', Function.update_of_ne hne]

/-- **The constant-table procedure meets** its specification. -/
theorem sr2lkrc_meets {lim : Limits} {P : Program} {p dp : ℕ} {l : List ℕ}
    (hp : P[p]? = some (sr2lkrcBody l)) {A : ℕ} {μ : ℕ → ℤ}
    (hsp : A + l.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ∀ x ∈ l, (x : ℤ) ≤ lim.word) :
    Meets lim P p dp [(A : ℤ)] μ (5 * l.length)
      (fun _ μ' => Seg μ' A (l.map fun x : ℕ => (x : ℤ)) ∧
        ∀ a, (a < A ∨ A + l.length ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  refine (sr2lkrc_ends A l 0 (frame [(A : ℤ)]) μ (by simp [frame]) (by simpa using hsp) hsw
    hw).mono le_rfl fun σ ⟨_, hs, hk⟩ => ⟨fun i hi => ?_, fun a ha => hk a (by simpa using ha)⟩
  have := hs i (by simpa using hi)
  simpa using this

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
# Projected visible kind RAM: the scratch setup of the G procedure (`ModSr2LayVisKindProjRamGpPre`)

Prefix `sr2lvkpgt`. `sr2lvkpgtBody`, args `[PB, CD, DD, PT, POW, W, Wt]`, on the contiguous
scratch `CD | DD | PT | POW` (`DD = CD + |cl|`, `PT = DD + sr2lvkpraLen nb`, `POW = PT + Wt·Wt`):
1. the constant list `cl` at `CD` (`sr2lkrcBody cl`);
2. the dense-layout descriptor at `DD` (`sr2lvkpraBody nb`);
3. the Pascal table at `PT` (`sr2lvkdptBody`, `W = ST = Wt`);
4. the power table at `POW` (`sr2lkrePowBody`, `W` entries).
(`sr2lvkpgt_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The setup procedure. Locals: `7 junk`. -/
def sr2lvkpgtBody (iConst iDd iPas iPow : ℕ) : Stmt :=
  .call iConst [v 1] 7 ;; (.call iDd [v 0, v 1, v 2] 7 ;; (.call iPas [v 6, v 6, v 3] 7 ;;
  (.call iPow [v 4, v 5] 7 ;; .set 0 (k 0))))

/-- Time of the setup procedure. -/
def sr2lvkpgtT (CDL nb Wt W : ℕ) : ℕ :=
  5 * CDL + sr2lvkpraT nb + sr2lvkdptT Wt Wt + sr2lkrePowT W + 100

set_option maxHeartbeats 8000000 in
/-- **The setup procedure meets** its contract. -/
theorem sr2lvkpgt_meets {lim : Limits} {P : Program} {p d nb iConst iDd iPas iPow : ℕ}
    (hp : P[p]? = some (sr2lvkpgtBody iConst iDd iPas iPow)) {cl : List ℕ}
    (hpK : P[iConst]? = some (sr2lkrcBody cl)) (hpD : P[iDd]? = some (sr2lvkpraBody nb))
    (hpP : P[iPas]? = some sr2lvkdptBody) (hpW : P[iPow]? = some sr2lkrePowBody)
    (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {t PB CD DD PT POW W Wt : ℕ}
    (hin : ∀ μ' : ℕ → ℤ, (∀ a, PB ≤ a → a < PB + (32 + 16 * nb) → μ' a = μ a) →
      Seg μ' CD (cl.map fun x : ℕ => (x : ℤ)) → Sr2lvkpraIn μ' PB CD G D t)
    (hCL : 8 * nb ≤ cl.length)
    (hDD : DD = CD + cl.length) (hPT : PT = DD + sr2lvkpraLen nb) (hPOW : POW = PT + Wt * Wt)
    (hPB : PB + (32 + 16 * nb) ≤ CD ∨ POW + W ≤ PB)
    (hsp : POW + W ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hB : G.Bt ≤ lim.space) (hnc : G.nc ≤ lim.space) (ht : t ≤ lim.space)
    (hR : D.p0 nb ≤ lim.space) (hncl : ∀ g < nb, D.ncl g ≤ lim.space)
    (hw : ∀ x ∈ cl, (x : ℤ) ≤ lim.word) (hword : (lim.space : ℤ) ≤ lim.word)
    (hwP : (lim.space : ℤ) + 2 ^ Wt ≤ lim.word)
    (hwW : ((2 ^ W : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (CD : ℤ), (DD : ℤ), (PT : ℤ), (POW : ℤ), (W : ℤ), (Wt : ℤ)] μ
      (sr2lvkpgtT cl.length nb Wt W)
      fun res μ' => res = 0 ∧ Seg μ' CD (cl.map fun x : ℕ => (x : ℤ)) ∧
        Sr2lvkpraIn μ' PB CD G D t ∧ Sr2lvkdtAt μ' DD G ∧ Sr2lvkpraExt μ' DD nb D t ∧
        (∀ s < Wt, ∀ κ < Wt, μ' (PT + s * Wt + κ) = (s.choose κ : ℤ)) ∧
        (∀ b < W, μ' (POW + b) = ((2 ^ b : ℕ) : ℤ)) ∧
        ∀ a, a < CD ∨ POW + W ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpgtBody sr2lvkpgtT
  have hLn : sr2lvkdtLen nb ≤ sr2lvkpraLen nb := by unfold sr2lvkpraLen; omega
  -- 1. constants
  have hK := sr2lkrc_meets (lim := lim) (dp := d + 1) (μ := μ) hpK (A := CD) (by omega) hword hw
  light_call hK using hCL with r1 μ1 ⟨hK1, hK2⟩
  have hin1 : Sr2lvkpraIn μ1 PB CD G D t := by
    refine hin μ1 (fun a h1 h2 => ?_) hK1
    apply hK2
    omega
  -- 2. the dense-layout descriptor
  have hDm := sr2lvkpra_meets (lim := lim) (d := d + 1) (μ := μ1) hpD (DD := DD) hin1
    (by omega) (Or.inr (by omega)) (by omega) hspP (by omega) hB hnc ht hR hncl hword
  light_call hDm using hCL with r2 μ2 ⟨-, hD1, hD2, hD3⟩
  -- 3. Pascal
  have hPs := sr2lvkdpt_meets (lim := lim) (d := d + 1) (μ := μ2) hpP (W := Wt) (ST := Wt)
    (PT := PT) (by omega) hwP
  light_call hPs using hCL with r3 μ3 ⟨-, hP1, hP2⟩
  -- 4. powers
  have hPw := sr2lkrePow_meets (lim := lim) (d := d + 1) (μ := μ3) hpW (POW := POW) (n := W)
    (by omega) hwW
  light_call hPw using hCL with r4 μ4 ⟨-, hW1, hW2⟩
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost]; omega)
  dsimp only
  have hu : ∀ a, a < DD ∨ POW + W ≤ a → μ4 a = μ1 a := fun a ha => by
    rw [hW2 a (by omega), hP2 a (by omega), hD3 a (by omega)]
  have hseg : Seg μ4 CD (cl.map fun x : ℕ => (x : ℤ)) := fun i hi => by
    have : i < cl.length := by simpa using hi
    rw [hu _ (by omega)]; exact hK1 i hi
  have hin4 : Sr2lvkpraIn μ4 PB CD G D t := by
    refine hin μ4 (fun a h1 h2 => ?_) hseg
    rw [hu a (by omega)]
    apply hK2
    omega
  refine ⟨by simp, hseg, hin4,
    hD1.congr fun a h1 h2 => by rw [hW2 a (by omega), hP2 a (by omega)],
    hD2.congr fun a h1 h2 => by rw [hW2 a (by omega), hP2 a (by omega)],
    fun s hs κ hκ => ?_, hW1, fun a ha => by rw [hu a (by omega), hK2 a (by omega)]⟩
  have := Nat.mul_le_mul_right Wt (show s + 1 ≤ Wt by omega)
  rw [Nat.add_mul, one_mul] at this
  rw [hW2 _ (by omega)]; exact hP1 s hs κ hκ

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
# Shared-rows 2.8532298: the lexicographic cell layout (`ModSr2LayVisKindProjCells`)

Generic (prefix `sr2lvkpc`). The cells `(s, g, c)` (`s < t`, `g < H` projected, `c < kk g`) of the
projected omitted sections are laid out lexicographically: for per-group widths `x`, cell
`(s, g, c)` starts at `off x s g c = s · rep x + Σ_{g' < g} grp x g' + c · x g`
(`sr2lvkpOff`, `sr2lvkpRepW` in ModSr2LayVisKindProjFam are these by `rfl`).

* `sr2lvkpc_off_lt`: lexicographically earlier cells end before later ones start;
* `sr2lvkpc_off_end`: every cell ends by `t · rep x`;
* `sr2lvkpc_tile`: the cells tile `[0, t · rep x)`;
* `sr2lvkpc_count`: `off x q = Σ_{q' <lex q} x g'`, and `sr2lvkpc_total`: `Σ_q x g = t · rep x`;
* `sr2lvkpc_rank`: in `D ∪ ⋃_q (T_q + NOd + off L q)` (`D ⊆ [0, NOd)`, `T_q ⊆ [0, L g)`, all
  `|T_q| = f g`), the slot `NOd + off L q + i`, `i ∈ T_q`, has rank `|D| + off f q + rank_{T_q} i`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Layout

variable (t H : ℕ) (P : ℕ → Bool) (kk : ℕ → ℕ)

/-- Width of group `g` in one repetition. -/
def sr2lvkpcGrp (x : ℕ → ℕ) (g : ℕ) : ℕ := if P g then kk g * x g else 0

/-- Width of one repetition. -/
def sr2lvkpcRep (x : ℕ → ℕ) : ℕ := ∑ g ∈ range H, sr2lvkpcGrp P kk x g

/-- Start of cell `(s, g, c)`. -/
def sr2lvkpcOff (x : ℕ → ℕ) (s g c : ℕ) : ℕ :=
  s * sr2lvkpcRep H P kk x + (∑ g' ∈ range g, sr2lvkpcGrp P kk x g') + c * x g

/-- `(s, g, c)` is a cell. -/
def Sr2lvkpcIs (q : ℕ × ℕ × ℕ) : Prop := q.1 < t ∧ q.2.1 < H ∧ P q.2.1 = true ∧ q.2.2 < kk q.2.1

/-- The cells (as `Sr2lvkpfCells.cells`). -/
def sr2lvkpcCells : Finset (ℕ × ℕ × ℕ) :=
  ((range t ×ˢ range H).filter fun p => P p.2 = true).biUnion fun p =>
    (range (kk p.2)).image fun c => (p.1, p.2, c)

theorem sr2lvkpc_mem {q : ℕ × ℕ × ℕ} : q ∈ sr2lvkpcCells t H P kk ↔ Sr2lvkpcIs t H P kk q := by
  obtain ⟨s, g, c⟩ := q
  simp only [sr2lvkpcCells, mem_biUnion, mem_filter, mem_product, mem_range, mem_image,
    Prod.mk.injEq, Sr2lvkpcIs]
  constructor
  · rintro ⟨⟨s', g'⟩, ⟨⟨h1, h2⟩, h3⟩, c', h4, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨s, g⟩, ⟨⟨h1, h2⟩, h3⟩, c, h4, rfl, rfl, rfl⟩

end Layout

/-- Lexicographic order on cells. -/
def sr2lvkpcLex (q' q : ℕ × ℕ × ℕ) : Prop :=
  q'.1 < q.1 ∨ (q'.1 = q.1 ∧ (q'.2.1 < q.2.1 ∨ (q'.2.1 = q.2.1 ∧ q'.2.2 < q.2.2)))

instance (q' q : ℕ × ℕ × ℕ) : Decidable (sr2lvkpcLex q' q) := by
  unfold sr2lvkpcLex; infer_instance

theorem sr2lvkpc_lex_total {q q' : ℕ × ℕ × ℕ} (h : q ≠ q') :
    sr2lvkpcLex q q' ∨ sr2lvkpcLex q' q := by
  obtain ⟨s, g, c⟩ := q
  obtain ⟨s', g', c'⟩ := q'
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  unfold sr2lvkpcLex
  simp only
  omega


section Lemmas

variable {t H : ℕ} {P : ℕ → Bool} {kk : ℕ → ℕ} (x : ℕ → ℕ)

theorem sr2lvkpc_pre_le {g g' : ℕ} (h : g ≤ g') :
    ∑ i ∈ range g, sr2lvkpcGrp P kk x i ≤ ∑ i ∈ range g', sr2lvkpcGrp P kk x i :=
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem sr2lvkpc_pre_succ {g : ℕ} (hP : P g = true) :
    ∑ i ∈ range (g + 1), sr2lvkpcGrp P kk x i =
      ∑ i ∈ range g, sr2lvkpcGrp P kk x i + kk g * x g := by
  rw [sum_range_succ]; simp [sr2lvkpcGrp, hP]

/-- A cell ends within its group. -/
theorem sr2lvkpc_cell_grp {g c : ℕ} (hP : P g = true) (hc : c < kk g) :
    ∑ i ∈ range g, sr2lvkpcGrp P kk x i + c * x g + x g ≤
      ∑ i ∈ range (g + 1), sr2lvkpcGrp P kk x i := by
  rw [sr2lvkpc_pre_succ x hP]
  have : c * x g + x g ≤ kk g * x g := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  omega

/-- **Earlier cells end before later ones start.** -/
theorem sr2lvkpc_off_lt {q' q : ℕ × ℕ × ℕ} (h' : Sr2lvkpcIs t H P kk q')
    (h : Sr2lvkpcIs t H P kk q) (hl : sr2lvkpcLex q' q) :
    sr2lvkpcOff H P kk x q'.1 q'.2.1 q'.2.2 + x q'.2.1 ≤ sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 := by
  obtain ⟨s', g', c'⟩ := q'
  obtain ⟨s, g, c⟩ := q
  obtain ⟨-, hg', hP', hc'⟩ := h'
  obtain ⟨-, hg, hP, hc⟩ := h
  simp only [sr2lvkpcOff, sr2lvkpcLex] at *
  have e1 := sr2lvkpc_cell_grp (kk := kk) x hP' hc'
  rcases hl with hs | ⟨rfl, hg | ⟨rfl, hcc⟩⟩
  · have e2 := sr2lvkpc_pre_le (P := P) (kk := kk) x (show g' + 1 ≤ H by omega)
    have e3 : s' * sr2lvkpcRep H P kk x + sr2lvkpcRep H P kk x ≤ s * sr2lvkpcRep H P kk x := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
    unfold sr2lvkpcRep at e3 ⊢
    omega
  · have e2 := sr2lvkpc_pre_le (P := P) (kk := kk) x (show g' + 1 ≤ g by omega)
    omega
  · have : c' * x g' + x g' ≤ c * x g' := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcc
    omega

/-- **Every cell ends by `t · rep x`.** -/
theorem sr2lvkpc_off_end {q : ℕ × ℕ × ℕ} (h : Sr2lvkpcIs t H P kk q) :
    sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 + x q.2.1 ≤ t * sr2lvkpcRep H P kk x := by
  obtain ⟨s, g, c⟩ := q
  simp only [Sr2lvkpcIs] at h
  obtain ⟨hs, hg, hP, hc⟩ := h
  simp only [sr2lvkpcOff]
  have e1 := sr2lvkpc_cell_grp (kk := kk) x hP hc
  have e2 := sr2lvkpc_pre_le (P := P) (kk := kk) x (show g + 1 ≤ H by omega)
  have e3 : s * sr2lvkpcRep H P kk x + sr2lvkpcRep H P kk x ≤ t * sr2lvkpcRep H P kk x := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
  unfold sr2lvkpcRep at e3 ⊢
  omega

/-- A prefix-sum position. -/
theorem sr2lvkpc_prefix (f : ℕ → ℕ) : ∀ (n r : ℕ), r < ∑ i ∈ range n, f i →
    ∃ g < n, ∑ i ∈ range g, f i ≤ r ∧ r < ∑ i ∈ range g, f i + f g
  | 0, r, h => by simp at h
  | n + 1, r, h => by
    by_cases hr : r < ∑ i ∈ range n, f i
    · obtain ⟨g, hg, h1, h2⟩ := sr2lvkpc_prefix f n r hr
      exact ⟨g, by omega, h1, h2⟩
    · rw [sum_range_succ] at h
      exact ⟨n, by omega, by omega, h⟩

/-- **The cells tile `[0, t · rep x)`.** -/
theorem sr2lvkpc_tile {r : ℕ} (hr : r < t * sr2lvkpcRep H P kk x) :
    ∃ q, Sr2lvkpcIs t H P kk q ∧ ∃ i < x q.2.1, r = sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 + i := by
  set R := sr2lvkpcRep H P kk x with hR
  have hRp : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0, mul_zero] at hr; omega
    · exact h0
  have hs : r / R < t := (Nat.div_lt_iff_lt_mul hRp).2 hr
  have hr1 : r % R < ∑ i ∈ range H, sr2lvkpcGrp P kk x i := Nat.mod_lt _ hRp
  obtain ⟨g, hg, h1, h2⟩ := sr2lvkpc_prefix _ H _ hr1
  have hP : P g = true := by
    by_contra hP
    have : sr2lvkpcGrp P kk x g = 0 := by simp [sr2lvkpcGrp, hP]
    omega
  have hgw : sr2lvkpcGrp P kk x g = kk g * x g := by simp [sr2lvkpcGrp, hP]
  rw [hgw] at h2
  set u := r % R - ∑ i ∈ range g, sr2lvkpcGrp P kk x i with hu
  have hu' : u < kk g * x g := by omega
  have hx : 0 < x g := by
    rcases Nat.eq_zero_or_pos (x g) with h0 | h0
    · rw [h0, mul_zero] at hu'; omega
    · exact h0
  refine ⟨(r / R, g, u / x g), ⟨hs, hg, hP, (Nat.div_lt_iff_lt_mul hx).2 hu'⟩, u % x g,
    Nat.mod_lt _ hx, ?_⟩
  simp only [sr2lvkpcOff, ← hR]
  have e1 := Nat.div_add_mod r R
  have e2 := Nat.div_add_mod u (x g)
  have e3 : r / R * R = R * (r / R) := Nat.mul_comm _ _
  have e4 : u / x g * x g = x g * (u / x g) := Nat.mul_comm _ _
  omega

/-- Cells' intervals are pairwise disjoint. -/
theorem sr2lvkpc_disj {q q' : ℕ × ℕ × ℕ} (h : Sr2lvkpcIs t H P kk q)
    (h' : Sr2lvkpcIs t H P kk q') (hne : q ≠ q') :
    Disjoint (Ico (sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2)
        (sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 + x q.2.1))
      (Ico (sr2lvkpcOff H P kk x q'.1 q'.2.1 q'.2.2)
        (sr2lvkpcOff H P kk x q'.1 q'.2.1 q'.2.2 + x q'.2.1)) := by
  rw [disjoint_left]
  intro r hr hr'
  simp only [mem_Ico] at hr hr'
  rcases sr2lvkpc_lex_total hne with hl | hl
  · have := sr2lvkpc_off_lt x h h' hl; omega
  · have := sr2lvkpc_off_lt x h' h hl; omega

/-- A union of cell intervals has the sum of their widths as size. -/
theorem sr2lvkpc_card_union (S : Finset (ℕ × ℕ × ℕ)) (hS : ∀ q ∈ S, Sr2lvkpcIs t H P kk q) :
    (S.biUnion fun q => Ico (sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2)
        (sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 + x q.2.1)).card = ∑ q ∈ S, x q.2.1 := by
  rw [card_biUnion]
  · exact sum_congr rfl fun q _ => by rw [Nat.card_Ico]; omega
  · intro q hq q' hq' hne
    exact sr2lvkpc_disj x (hS q hq) (hS q' hq') hne

/-- **Offsets count the earlier cells.** -/
theorem sr2lvkpc_count {q : ℕ × ℕ × ℕ} (h : Sr2lvkpcIs t H P kk q) :
    ∑ q' ∈ (sr2lvkpcCells t H P kk).filter (sr2lvkpcLex · q), x q'.2.1 =
      sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2 := by
  have hS : ∀ q' ∈ (sr2lvkpcCells t H P kk).filter (sr2lvkpcLex · q),
      Sr2lvkpcIs t H P kk q' := fun q' hq' => (sr2lvkpc_mem t H P kk).1 (mem_filter.1 hq').1
  rw [← sr2lvkpc_card_union x _ hS]
  conv_rhs => rw [← card_range (sr2lvkpcOff H P kk x q.1 q.2.1 q.2.2)]
  congr 1
  ext r
  simp only [mem_biUnion, mem_filter, mem_Ico, mem_range]
  constructor
  · rintro ⟨q', ⟨hq', hl⟩, h1, h2⟩
    have := sr2lvkpc_off_lt x ((sr2lvkpc_mem t H P kk).1 hq') h hl
    omega
  · intro hr
    have hend := sr2lvkpc_off_end x h
    obtain ⟨q', hq', i, hi, rfl⟩ := sr2lvkpc_tile (t := t) (H := H) (P := P) (kk := kk) x
      (show r < _ by omega)
    refine ⟨q', ⟨(sr2lvkpc_mem t H P kk).2 hq', ?_⟩, by omega, by omega⟩
    by_cases he : q' = q
    · subst he; omega
    rcases sr2lvkpc_lex_total he with hl | hl
    · exact hl
    · have := sr2lvkpc_off_lt x h hq' hl; omega

/-- **The cells' widths add up to `t · rep x`.** -/
theorem sr2lvkpc_total :
    ∑ q ∈ sr2lvkpcCells t H P kk, x q.2.1 = t * sr2lvkpcRep H P kk x := by
  have hS : ∀ q ∈ sr2lvkpcCells t H P kk, Sr2lvkpcIs t H P kk q :=
    fun q hq => (sr2lvkpc_mem t H P kk).1 hq
  rw [← sr2lvkpc_card_union x _ hS]
  conv_rhs => rw [← card_range (t * sr2lvkpcRep H P kk x)]
  congr 1
  ext r
  simp only [mem_biUnion, mem_Ico, mem_range]
  constructor
  · rintro ⟨q', hq', h1, h2⟩
    have := sr2lvkpc_off_end x (hS q' hq')
    omega
  · intro hr
    obtain ⟨q', hq', i, hi, rfl⟩ := sr2lvkpc_tile x hr
    exact ⟨q', (sr2lvkpc_mem t H P kk).2 hq', by omega, by omega⟩

end Lemmas

/-! ## Ranks in the projected omitted set -/

section Rank

variable {t H : ℕ} {P : ℕ → Bool} {kk : ℕ → ℕ} (Lw f : ℕ → ℕ) (NOd : ℕ)
  (T : ℕ × ℕ × ℕ → Finset ℕ)

/-- The projected part `⋃_q (T q + NOd + off Lw q)`. -/
def sr2lvkpcU : Finset ℕ :=
  (sr2lvkpcCells t H P kk).biUnion fun q =>
    (T q).image (· + (NOd + sr2lvkpcOff H P kk Lw q.1 q.2.1 q.2.2))

variable {Lw f NOd T}

theorem sr2lvkpc_U_mem (_hT : ∀ q, Sr2lvkpcIs t H P kk q → T q ⊆ range (Lw q.2.1)) {y : ℕ} :
    y ∈ sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T ↔
      ∃ q, Sr2lvkpcIs t H P kk q ∧ ∃ i ∈ T q, y = i + (NOd + sr2lvkpcOff H P kk Lw q.1 q.2.1 q.2.2) := by
  simp only [sr2lvkpcU, mem_biUnion, mem_image, sr2lvkpc_mem]
  constructor
  · rintro ⟨q, hq, i, hi, rfl⟩; exact ⟨q, hq, i, hi, rfl⟩
  · rintro ⟨q, hq, i, hi, rfl⟩; exact ⟨q, hq, i, hi, rfl⟩

theorem sr2lvkpc_U_range (hT : ∀ q, Sr2lvkpcIs t H P kk q → T q ⊆ range (Lw q.2.1)) :
    ∀ y ∈ sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T,
      NOd ≤ y ∧ y < NOd + t * sr2lvkpcRep H P kk Lw := by
  intro y hy
  obtain ⟨q, hq, i, hi, rfl⟩ := (sr2lvkpc_U_mem hT).1 hy
  have := mem_range.1 (hT q hq hi)
  have := sr2lvkpc_off_end Lw hq
  omega

theorem sr2lvkpc_U_card (hT : ∀ q, Sr2lvkpcIs t H P kk q → T q ⊆ range (Lw q.2.1))
    (hc : ∀ q, Sr2lvkpcIs t H P kk q → (T q).card = f q.2.1) :
    (sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T).card =
      t * sr2lvkpcRep H P kk f := by
  unfold sr2lvkpcU
  rw [card_biUnion, ← sr2lvkpc_total f]
  · refine sum_congr rfl fun q hq => ?_
    rw [card_image_of_injective _ (add_left_injective _), hc q ((sr2lvkpc_mem t H P kk).1 hq)]
  · intro q hq q' hq' hne
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    simp only [mem_image] at hy hy'
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨i', hi', he⟩ := hy'
    have h1 := (sr2lvkpc_mem t H P kk).1 hq
    have h2 := (sr2lvkpc_mem t H P kk).1 hq'
    have := mem_range.1 (hT q h1 hi)
    have := mem_range.1 (hT q' h2 hi')
    rcases sr2lvkpc_lex_total hne with hl | hl
    · have := sr2lvkpc_off_lt Lw h1 h2 hl; omega
    · have := sr2lvkpc_off_lt Lw h2 h1 hl; omega

/-- **Rank lemma.** -/
theorem sr2lvkpc_rank (hT : ∀ q, Sr2lvkpcIs t H P kk q → T q ⊆ range (Lw q.2.1))
    (hc : ∀ q, Sr2lvkpcIs t H P kk q → (T q).card = f q.2.1) {D : Finset ℕ}
    (hD : D ⊆ range NOd) {q : ℕ × ℕ × ℕ} (hq : Sr2lvkpcIs t H P kk q) {i : ℕ} (hi : i ∈ T q) :
    sr2lvgRank (D ∪ sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T)
        (i + (NOd + sr2lvkpcOff H P kk Lw q.1 q.2.1 q.2.2)) =
      D.card + sr2lvkpcOff H P kk f q.1 q.2.1 q.2.2 + sr2lvgRank (T q) i := by
  classical
  set y := i + (NOd + sr2lvkpcOff H P kk Lw q.1 q.2.1 q.2.2) with hy
  set E := (sr2lvkpcCells t H P kk).filter (sr2lvkpcLex · q) with hEdef
  have hE : ∀ q' ∈ E, Sr2lvkpcIs t H P kk q' := fun q' hq' =>
    (sr2lvkpc_mem t H P kk).1 (mem_filter.1 hq').1
  have hsplit : (D ∪ sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T).filter (· < y) =
      D ∪ ((E.biUnion fun q' => (T q').image
          (· + (NOd + sr2lvkpcOff H P kk Lw q'.1 q'.2.1 q'.2.2))) ∪
        ((T q).filter (· < i)).image (· + (NOd + sr2lvkpcOff H P kk Lw q.1 q.2.1 q.2.2))) := by
    ext z
    simp only [hEdef, mem_filter, mem_union, mem_biUnion, mem_image, mem_filter]
    rw [sr2lvkpc_U_mem hT]
    have hiL := mem_range.1 (hT q hq hi)
    constructor
    · rintro ⟨hz | ⟨q', hq', i', hi', rfl⟩, hzy⟩
      · exact Or.inl hz
      · right
        have hiL' := mem_range.1 (hT q' hq' hi')
        by_cases he : q' = q
        · subst he
          exact Or.inr ⟨i', ⟨hi', by omega⟩, rfl⟩
        rcases sr2lvkpc_lex_total he with hl | hl
        · exact Or.inl ⟨q', ⟨(sr2lvkpc_mem t H P kk).2 hq', hl⟩, i', hi', rfl⟩
        · have := sr2lvkpc_off_lt Lw hq hq' hl; omega
    · rintro (hz | ⟨q', ⟨hq', hl⟩, i', hi', rfl⟩ | ⟨i', ⟨hi', hlt⟩, rfl⟩)
      · exact ⟨Or.inl hz, by have := mem_range.1 (hD hz); omega⟩
      · have h' := (sr2lvkpc_mem t H P kk).1 hq'
        have hiL' := mem_range.1 (hT q' h' hi')
        have := sr2lvkpc_off_lt Lw h' hq hl
        exact ⟨Or.inr ⟨q', h', i', hi', rfl⟩, by omega⟩
      · exact ⟨Or.inr ⟨q, hq, i', hi', rfl⟩, by omega⟩
  unfold sr2lvgRank
  rw [hsplit, card_union_of_disjoint, card_union_of_disjoint, card_biUnion]
  · have e1 : ∀ q' ∈ E, ((T q').image
        (· + (NOd + sr2lvkpcOff H P kk Lw q'.1 q'.2.1 q'.2.2))).card = f q'.2.1 :=
      fun q' hq' => by
        rw [card_image_of_injective _ (add_left_injective _), hc q' (hE q' hq')]
    rw [sum_congr rfl e1, card_image_of_injective _ (add_left_injective _),
      sr2lvkpc_count f hq]
    omega
  · intro a ha b hb hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    simp only [mem_image] at hz hz'
    obtain ⟨i₁, hi₁, rfl⟩ := hz
    obtain ⟨i₂, hi₂, he⟩ := hz'
    have h1 := hE a ha
    have h2 := hE b hb
    have := mem_range.1 (hT a h1 hi₁)
    have := mem_range.1 (hT b h2 hi₂)
    rcases sr2lvkpc_lex_total hne with hl | hl
    · have := sr2lvkpc_off_lt Lw h1 h2 hl; omega
    · have := sr2lvkpc_off_lt Lw h2 h1 hl; omega
  · rw [disjoint_left]
    intro z hz hz'
    simp only [mem_biUnion, mem_image, mem_filter] at hz hz'
    obtain ⟨q', hq', i', hi', rfl⟩ := hz
    obtain ⟨i₂, ⟨hi₂, -⟩, he⟩ := hz'
    have h' := hE q' hq'
    have := mem_range.1 (hT q' h' hi')
    have := sr2lvkpc_off_lt Lw h' hq (mem_filter.1 hq').2
    omega
  · rw [disjoint_left]
    intro z hz hz'
    have := mem_range.1 (hD hz)
    simp only [mem_union, mem_biUnion, mem_image, mem_filter] at hz'
    rcases hz' with ⟨q', -, i', -, rfl⟩ | ⟨i', -, rfl⟩ <;> omega

end Rank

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
# Shared-rows 2.8532298: the projected geometry of an instance (`ModSr2LayVisKindProjInst`)

Steps 1–2 of `sr2lvkp_math` on an instance (prefix `sr2lvkpi`): the cell layout of
`sr2lvkpCellsOf` is the lexicographic layout of ModSr2LayVisKindProjCells (by `rfl`), so
* `sr2lvkpi_par_ok`: the full geometry `sr2lvkpPar` is valid (`Sr2lvgPar.OK`);
* `sr2lvkpi_rank`: a cell slot's rank in the omitted forbidden set is `ro + rank in the cell`;
* `sr2lvkpi_same`: at the projected base, the dense frame of `sr2lvkpPar` and the sparse frame
  `sr2lvkpFrameOf` have the same keys and classes (`Sr2lvkpxSame`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The cell layout of an instance is lexicographic. -/
theorem sr2lvkpi_oc (s g c : ℕ) :
    (sr2lvkpCellsOf L W η N es).oc s g c = sr2lvkpcOff L.nb (sr2lvkpIsP L W)
      (sr2lvkpKk L W η N es) (sr2lvkpCellsOf L W η N es).Lc s g c := rfl

theorem sr2lvkpi_ro (s g c : ℕ) :
    (sr2lvkpCellsOf L W η N es).ro s g c = (sr2lvkpGd L W N es).FO + sr2lvkpcOff L.nb
      (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpFc L W) s g c := rfl

theorem sr2lvkpi_ko (s g c : ℕ) :
    (sr2lvkpCellsOf L W η N es).ko s g c = sr2lvkpNKr L W η N es + sr2lvkpcOff L.nb
      (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpYc L W) s g c := rfl

theorem sr2lvkpi_so (s g c : ℕ) :
    (sr2lvkpCellsOf L W η N es).so s g c = (sr2lvkpGd L W N es).Bt + sr2lvkpcOff L.nb
      (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c := rfl


theorem sr2lvkpi_projSO (l X : ℕ) :
    (sr2lvkpCellsOf L W η N es).projSO (sr2lvkpT L W η N es) L.nb (sr2lvkpKk L W η N es)
        (sr2lvkpGd L W N es).NO l X =
      sr2lvkpcU (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
        (kk := sr2lvkpKk L W η N es) (sr2lvkpCellsOf L W η N es).Lc (sr2lvkpGd L W N es).NO
        (fun q => (sr2lvkpCellsOf L W η N es).cellSet l X q.1 q.2.1 q.2.2) := rfl

/-- Cell tables: `fc`-subsets of the cell's `LA + LB` slots. -/
theorem sr2lvkpi_cellSet (l X s g c : ℕ) :
    (sr2lvkpCellsOf L W η N es).cellSet l X s g c ⊆ range ((sr2lvkpCellsOf L W η N es).Lc g) ∧
      ((sr2lvkpCellsOf L W η N es).cellSet l X s g c).card = sr2lvkpFc L W g := by
  obtain ⟨h1, h2⟩ := sr2lvkpl_tab_ok L W g ((sr2lvkpCellsOf L W η N es).chunk l s g c)
    ((sr2lvkpCellsOf L W η N es).str X s g c)
  have hac : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := min_le_left _ _
  have hfc : sr2lvkpFc L W g = (sr2lvkpLAB L W g).2.1 + sr2lvkpAc L W g := rfl
  refine ⟨fun y hy => ?_, h2⟩
  have := mem_range.1 (h1 hy)
  show y ∈ range ((sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)
  exact mem_range.2 (by omega)

/-- **The full bit geometry is valid.** -/
theorem sr2lvkpi_par_ok (word : ℕ → ℕ) : (sr2lvkpPar L W η N es word).OK := by
  intro l
  obtain ⟨hF1, hF2, hO1, hO2⟩ := (sr2lvkpGd L W N es).par_ok word l
  have hT : ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) q →
      (sr2lvkpCellsOf L W η N es).cellSet l (word l) q.1 q.2.1 q.2.2 ⊆
        range ((sr2lvkpCellsOf L W η N es).Lc q.2.1) :=
    fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1
  have hc : ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) q →
      ((sr2lvkpCellsOf L W η N es).cellSet l (word l) q.1 q.2.1 q.2.2).card =
        sr2lvkpFc L W q.2.1 :=
    fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).2
  have hU := sr2lvkpc_U_range (NOd := (sr2lvkpGd L W N es).NO) hT
  have hNO : (sr2lvkpPar L W η N es word).NO = (sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es *
      sr2lvkpcRep L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpCellsOf L W η N es).Lc :=
    rfl
  have hFO : (sr2lvkpPar L W η N es word).FO = (sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es *
      sr2lvkpcRep L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpFc L W) := rfl
  refine ⟨hF1, hF2, ?_, ?_⟩
  · show (sr2lvkpGd L W N es).SO (word l) ∪ _ ⊆ _
    rw [sr2lvkpi_projSO]
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · have := mem_range.1 (hO1 hy)
      exact mem_range.2 (by simp only [Sr2lvkdGeo.par] at this; rw [hNO]; omega)
    · have := hU y hy
      exact mem_range.2 (by rw [hNO]; omega)
  · show ((sr2lvkpGd L W N es).SO (word l) ∪ _).card = _
    rw [sr2lvkpi_projSO, card_union_of_disjoint, sr2lvkpc_U_card hT hc, hFO]
    · change ((sr2lvkpGd L W N es).SO (word l)).card = (sr2lvkpGd L W N es).FO at hO2
      rw [hO2]
    · rw [disjoint_left]
      intro y hy hy'
      have h1 : y < (sr2lvkpGd L W N es).NO := mem_range.1 (hO1 hy)
      have := hU y hy'
      omega

/-- **Rank lemma**: a cell slot's rank in the omitted forbidden set. -/
theorem sr2lvkpi_rank (word : ℕ → ℕ) (l : ℕ) {s g c i : ℕ}
    (hq : Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (s, g, c))
    (hi : i ∈ (sr2lvkpCellsOf L W η N es).cellSet l (word l) s g c) :
    sr2lvgRank ((sr2lvkpPar L W η N es word).SO l)
        ((sr2lvkpGd L W N es).NO + (sr2lvkpCellsOf L W η N es).oc s g c + i) =
      (sr2lvkpCellsOf L W η N es).ro s g c +
        sr2lvgRank ((sr2lvkpCellsOf L W η N es).cellSet l (word l) s g c) i := by
  obtain ⟨-, -, hO1, hO2⟩ := (sr2lvkpGd L W N es).par_ok word l
  simp only [Sr2lvkdGeo.par] at hO1 hO2
  show sr2lvgRank ((sr2lvkpGd L W N es).SO (word l) ∪ _) _ = _
  rw [sr2lvkpi_projSO, sr2lvkpi_ro,
    show (sr2lvkpGd L W N es).NO + (sr2lvkpCellsOf L W η N es).oc s g c + i =
      i + ((sr2lvkpGd L W N es).NO + sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
        (sr2lvkpCellsOf L W η N es).Lc (s, g, c).1 (s, g, c).2.1 (s, g, c).2.2) by
      rw [sr2lvkpi_oc]; ring,
    sr2lvkpc_rank (f := sr2lvkpFc L W)
      (T := fun q => (sr2lvkpCellsOf L W η N es).cellSet l (word l) q.1 q.2.1 q.2.2) (fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1)
      (fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).2) hO1 hq hi, hO2]

/-- **Step 1: same keys.** At the projected base, the dense frame of the full geometry and the
sparse frame of the digits have the same keys and classes. -/
theorem sr2lvkpi_same (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    Sr2lvkpxSame (sr2lvgFrame (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
        (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es) (numR := numR) π)
      (sr2lvkpFrameOf L W η N es π φ) := by
  set d := sr2lvkpDat L W η N es (sr2lvkpWord L W η N es φ) with hd
  have hloc := sr2lvkpl_locOK L W η N es hW hBig
  have hlen := sr2lvkpl_us_len L W η N es
  have hNO : d.par.NO = (sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es *
      sr2lvkpcRep L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpCellsOf L W η N es).Lc :=
    rfl
  refine sr2lvkpm_same L W η N es π φ _ _ _ fun P Q =>
    sr2lvkpk_key d π hloc ?_ ?_ ?_ ?_ P Q
  · intro g _ hP
    obtain ⟨rA, rB, -, -⟩ := sr2lvkpl_rec_P (sr2lvkpCellsOf L W η N es) (g := g) hP
    show 2 ^ ((sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g) ≤
      (sr2lvkpfRec (sr2lvkpCellsOf L W η N es) g).A * (sr2lvkpfRec (sr2lvkpCellsOf L W η N es) g).B
    rw [rA, rB, pow_add]
  · show (sr2lvkpGd L W N es).NO ≤ d.par.NO
    rw [hNO]; omega
  · intro s hs g hg hP c hc
    rw [hlen] at hg
    have := sr2lvkpc_off_end (sr2lvkpCellsOf L W η N es).Lc
      (show Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
        (s, g, c) from ⟨hs, hg, hP, hc⟩)
    show (sr2lvkpGd L W N es).NO + (sr2lvkpCellsOf L W η N es).oc s g c +
      (sr2lvkpCellsOf L W η N es).Lc g ≤ d.par.NO
    rw [hNO, sr2lvkpi_oc]
    simp only at this
    omega
  · intro i h1 h2
    change (sr2lvkpGd L W N es).NO ≤ i at h1
    rw [hNO] at h2
    obtain ⟨⟨s, g, c⟩, ⟨hs, hg, hP, hc⟩, i', hi', he⟩ :=
      sr2lvkpc_tile (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
        (kk := sr2lvkpKk L W η N es) (sr2lvkpCellsOf L W η N es).Lc
        (show i - (sr2lvkpGd L W N es).NO < _ by omega)
    refine ⟨s, hs, g, by rw [hlen]; exact hg, hP, c, hc, i', hi', ?_⟩
    show i = (sr2lvkpGd L W N es).NO + (sr2lvkpCellsOf L W η N es).oc s g c + i'
    rw [sr2lvkpi_oc]
    simp only at he
    omega

end Inst

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the projected visible kind, RAM and math halves
(`ModSr2LayVisKindProjRamStubs`)

The projected visible route `sr2lvkp_data` is split (ModSr2LayVisKindProjSplit) at the dense menu
`sr2lvkpMenu L W` and the projected family `sr2lvkpFam S L W` (ModSr2LayVisKindProjFam), with
slack multiplier `sr2lvkpKη`:

  What the RAM computes (all instance-independent tables are program constants):
  - `dims`: `nd = 2^{nK} · Bt`, `rad = 2`, `si`, `nPv = nP`.
  - `pe`: `sr2lvkpePeC nT Bt 1 A wt T` (ModSr2LayVisKindProjEst) at a digit prefix; `T` and `wt`
    are casts of rationals (`sr2lvkpTq` = `Π_j Π_{cells} 2^{−⌊u σ_c⌋}`, dyadic per-cell factors `sr2lvkpCF`;
    `sr2lvkpWq` integer), so `pe = ⌊conditional mean⌋` is a rational computation; the conditional
    mean of a pair test depends on at most two partially fixed tag words (`Bt = O(log N)` bits
    each), so it is a sum of `poly(N)` rational terms. The tables `sr2lvkpTab` (one per block
    type) are constants.
  - `wFrame`: the affine frame `sr2lakfFrame` (ModSr2LayAffineKindFamFrame) of the point data
    `Sr2lvkpfDat.pts` and the W12 records `sr2lvkpfRec` (constants per block type: the balanced
    prefix permutation and incidence lists).
  - `wEdges`, `wTups`: the dense labelling `sr2lvlLab` of the full geometry `sr2lvkpPar`
    (crossings `sr2lvkpSig`), as in the dense route.
* `sr2lvkp_menu_ok`: the menu restriction.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lvkp_ram.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    Nonempty (Sr2lvkpRam S L (sr2lvkpMenu L W) (sr2lvkpFam S L W) (sr2lvkpKη L W)
      (sr2LSlack ^ 2 / 16))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkp_math.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    ∃ M : Sr2lvkpMath S L (sr2lvkpMenu L W) (sr2lvkpFam S L W),
      M.kη = sr2lvkpKη L W ∧ M.ηmax = sr2LSlack ^ 2 / 16) :
    Prop := True

/-- **The menu restriction**: every factor of the dense menu is a scaled block template. -/
theorem sr2lvkp_menu_ok (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ∀ s ∈ sr2lvkpMenu L W, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f := by
  intro s hs f hf
  unfold sr2lvkpMenu sr2itMenu at hs
  obtain ⟨ks, -, rfl⟩ := List.mem_map.mp hs
  simp only [sr2itFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  refine Or.inl ⟨i, ks i, ?_⟩
  unfold sr2lvkdTy sr2lvcFactor
  split <;> simp [sr2itScale]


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
# Shared-rows 2.8532298: projected visible kind RAM, the param block (`ModSr2LayVisKindProjRamPar`)

Prefix `sr2lvkprp`.

* `sr2lvkprpLamPost`: the postcondition of the `Sr2LamImpl` program at `LAM`, with the bridges
  `sr2lvkprp_lamPost_tab` (table bounds for `sr2lkrh_ends`, `U = (N+2)^K`) and
  `sr2lvkprp_lamPost_lf` (`Sr2lvkdpbLf`: the table read back by `sr2lkrhLf` holds `λ`).
* **The param block** `sr2lvkpRamPar S L W η N es` (`sr2lvkprpNp nb = 32 + 16 nb` words):
  header (offsets `0 … 22`)

      0 nd = 2^nK·Bt   1 rad = 2   2 si   3 nK   4 Bt   5 NFd   6 FFd   7 NOd   8 FOd
      9 NO (par)   10 FO (par)   11 nKr   12 t   13 ie (menu index)   14 n = log₂N   15 nc
      16 2^{⌈(R+B−k)(n+1)⌉}   17 2^{⌈(B−k)(n+1)⌉}   18–21 RepW of (LA+LB, fc, yc, ac)   22 ΣNs

  (`23 … 31` scratch for the tail), then per group `g < nb` at `32 + 16 g` (`sr2lvkprpOffG`):

      0 mF  1 fF  2 mO  3 fO (of `sr2lvkpGd`)  4 offF  5 offO  6 Ns  7 kk
      8–11 prefix sums `Σ_{g'<g} [isP g'] kk g' · x g'` for x = LA+LB, fc, yc, ac

  `sr2lvkpRamPar_get`: the entries; `sr2lvkpRamPar_dims`: entries `0, 1, 2` are `nd, 2, si`.
* Linear-form specs (`Sr2lvkdrLS`, computed by the head `sr2lkrh_ends`): the section widths of
  `sr2lvkpGd` (`sr2lvkprpGeoS`, projected omitted widths have coefficient `0`) and the copies
  `sr2lvkpNs` (`sr2lvkprpNsS`), with their bridges `sr2lvkprp_geo_val`, `sr2lvkprp_Ns_val`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. The λ table -/




/-! ## 2. The layout -/

/-- Words of the param block. -/
def sr2lvkprpNp (nb : ℕ) : ℕ := 32 + 16 * nb

/-- Offset of entry `r < 16` of group `g`. -/
def sr2lvkprpOffG (g r : ℕ) : ℕ := 32 + 16 * g + r

/-- `Σ_{g' < g} [isP g'] kk g' · x g'` (prefix of `sr2lvkpRepW`). -/
noncomputable def sr2lvkprpPre (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ → ℕ) (g : ℕ) : ℕ :=
  ∑ g' ∈ range g, if sr2lvkpIsP L W g' then sr2lvkpKk L W η N es g' * x g' else 0

/-- The four per-cell widths whose repetition widths and prefixes the block holds. -/
noncomputable def sr2lvkprpX (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ → ℕ → ℕ
  | 0 => fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1
  | 1 => sr2lvkpFc L W
  | 2 => sr2lvkpYc L W
  | _ => sr2lvkpAc L W

/-- The menu index of the instance's entry (any index with `menu[ie]? = some ent` serves
`Sr2lcFrameAt`). -/
noncomputable def sr2lvkprpIe (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ := by
  classical
  exact (sr2lvkpMenu L W).idxOf (sr2lvkpEnt L W η N es)

/-- The header (offsets `0 … 22`). -/
noncomputable def sr2lvkprpHdr (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : List ℤ :=
  let Gd := sr2lvkpGd L W N es
  let g := sr2lvkpPar L W η N es fun _ => 0
  let H := sr2lvkdHist S η N es
  let xs := sr2lvkdXs N es
  [((2 ^ Gd.nK * sr2lvkpBt L W η N es : ℕ) : ℤ), 2, (sr2lvkdSi η H.1 H.2.1 H.2.2 : ℤ),
    (Gd.nK : ℤ), (sr2lvkpBt L W η N es : ℤ), (Gd.NF : ℤ), (Gd.FF : ℤ), (Gd.NO : ℤ), (Gd.FO : ℤ),
    (g.NO : ℤ), (g.FO : ℤ), (sr2lvkpNKr L W η N es : ℤ), (sr2lvkpT L W η N es : ℤ),
    (sr2lvkprpIe L W η N es : ℤ), (Nat.log2 N : ℤ), (Gd.nc : ℤ),
    (sr2lvkdPw N ((S.st xs).R + (S.st xs).B - L.k xs) : ℤ),
    (sr2lvkdPw N ((S.st xs).B - L.k xs) : ℤ),
    (sr2lvkpRepW L W η N es (sr2lvkprpX L W 0) : ℤ), (sr2lvkpRepW L W η N es (sr2lvkprpX L W 1) : ℤ),
    (sr2lvkpRepW L W η N es (sr2lvkprpX L W 2) : ℤ), (sr2lvkpRepW L W η N es (sr2lvkprpX L W 3) : ℤ),
    ((∑ j, sr2lvkpNs L W η N es j : ℕ) : ℤ)]

/-- The entries of group `g` (empty outside `nb`). -/
noncomputable def sr2lvkprpGrp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ) : List ℤ :=
  if h : g < L.nb then
    let Gd := sr2lvkpGd L W N es
    let j : Fin L.nb := ⟨g, h⟩
    [(Gd.mF j : ℤ), (Gd.fF j : ℤ), (Gd.mO j : ℤ), (Gd.fO j : ℤ), (Gd.offF j : ℤ),
      (Gd.offO j : ℤ), (sr2lvkpNs L W η N es j : ℤ), (sr2lvkpKk L W η N es g : ℤ),
      (sr2lvkprpPre L W η N es (sr2lvkprpX L W 0) g : ℤ),
      (sr2lvkprpPre L W η N es (sr2lvkprpX L W 1) g : ℤ),
      (sr2lvkprpPre L W η N es (sr2lvkprpX L W 2) g : ℤ),
      (sr2lvkprpPre L W η N es (sr2lvkprpX L W 3) g : ℤ)]
  else []

/-- Entry `i` of the param block. -/
noncomputable def sr2lvkprpF (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) (i : ℕ) : ℤ :=
  if i < 32 then (sr2lvkprpHdr S L W η N es).getD i 0
  else (sr2lvkprpGrp L W η N es ((i - 32) / 16)).getD ((i - 32) % 16) 0

/-- **The param block** of the projected visible kind. -/
noncomputable def sr2lvkpRamPar (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : List ℤ :=
  List.ofFn fun i : Fin (sr2lvkprpNp L.nb) => sr2lvkprpF S L W η N es i

theorem sr2lvkpRamPar_length (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : (sr2lvkpRamPar S L W η N es).length = sr2lvkprpNp L.nb := by
  simp [sr2lvkpRamPar]

/-- Reading the block from memory. -/
theorem sr2lvkpRamPar_get {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {η : ℚ} {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ}
    (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) {i : ℕ} (hi : i < sr2lvkprpNp L.nb) :
    μ (PB + i) = sr2lvkprpF S L W η N es i := by
  have := h i (by rw [sr2lvkpRamPar_length]; exact hi)
  simpa [sr2lvkpRamPar] using this


/-- Header entry `i < 23`. -/
theorem sr2lvkprpF_hdr (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) {i : ℕ} (hi : i < 32) :
    sr2lvkprpF S L W η N es i = (sr2lvkprpHdr S L W η N es).getD i 0 := by
  simp [sr2lvkprpF, hi]

/-- Group entry `r < 12` of group `g < nb`. -/
theorem sr2lvkprpF_grp (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) (g r : ℕ) (hr : r < 16) :
    sr2lvkprpF S L W η N es (sr2lvkprpOffG g r) = (sr2lvkprpGrp L W η N es g).getD r 0 := by
  have h1 : ¬ sr2lvkprpOffG g r < 32 := by unfold sr2lvkprpOffG; omega
  have h2 : (sr2lvkprpOffG g r - 32) / 16 = g := by unfold sr2lvkprpOffG; omega
  have h3 : (sr2lvkprpOffG g r - 32) % 16 = r := by unfold sr2lvkprpOffG; omega
  simp only [sr2lvkprpF, h1, ite_false, h2, h3]

/-- **The `dims` entries**: `nd, rad, si` of the family at offsets `0, 1, 2`. -/
theorem sr2lvkpRamPar_dims (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    sr2lvkprpF S L W η N es 0 = ((sr2lvkpFam S L W η N es inst π rd).nd : ℤ) ∧
    sr2lvkprpF S L W η N es 1 = ((sr2lvkpFam S L W η N es inst π rd).rad : ℤ) ∧
    sr2lvkprpF S L W η N es 2 = ((sr2lvkpFam S L W η N es inst π rd).si : ℤ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sr2lvkprpF, sr2lvkprpHdr, sr2lvkpFam, sr2lvkpFamAt]

/-! ## 3. Linear-form specs -/

/-- Section coefficient (`0 = mF, 1 = fF, 2 = mO, 3 = fO`), zero for the omitted sections of a
projected block. -/
noncomputable def sr2lvkprpCoef (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb)
    (r : ℕ) : ℚ :=
  if sr2lvkpIsP L W j.val = true ∧ 2 ≤ r then 0 else sr2lvkdpbCoef L W j r

/-- The section width spec: `⌊λ_j · coef · n⌋₊` at `32 + 16 j + r`. -/
noncomputable def sr2lvkprpGeoS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb)
    (r : ℕ) : Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbInd L.nb j (sr2lvkprpCoef L W j r)), 1, 0, false, sr2lvkprpOffG j r⟩

theorem sr2lvkprp_geo_key (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) (j : Fin L.nb) (r : ℕ) :
    (sr2lvkprpGeoS L W j r).val lf (Nat.log2 N) =
      ⌊L.lam (sr2lvkdXs N es) j * sr2lvkprpCoef L W j r * (Nat.log2 N : ℚ)⌋₊ := by
  rw [sr2lvkdpb_val_form _ _ rfl (by simp [sr2lvkprpGeoS]) (by simp [sr2lvkprpGeoS]) lf
    (L.lam (sr2lvkdXs N es)) hlf, sr2lvkdpb_ind_sum]
  simp only [sr2lvkprpGeoS, Bool.false_eq_true, ite_false, one_mul, add_zero]
  congr 1; ring

/-- **The section widths of `sr2lvkpGd`** from their specs. -/
theorem sr2lvkprp_geo_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) (j : Fin L.nb) :
    (sr2lvkprpGeoS L W j 0).val lf (Nat.log2 N) = (sr2lvkpGd L W N es).mF j ∧
    (sr2lvkprpGeoS L W j 1).val lf (Nat.log2 N) = (sr2lvkpGd L W N es).fF j ∧
    (sr2lvkprpGeoS L W j 2).val lf (Nat.log2 N) = (sr2lvkpGd L W N es).mO j ∧
    (sr2lvkprpGeoS L W j 3).val lf (Nat.log2 N) = (sr2lvkpGd L W N es).fO j := by
  simp only [sr2lvkprp_geo_key L W N es lf hlf, sr2lvkprpCoef, sr2lvkpGd, sr2lvkdGeoOf]
  by_cases hP : sr2lvkpIsP L W j.val = true <;>
    simp [hP, sr2lvkdpbCoef]

/-- Copy coefficient `c_j/M` (`c_j = A − X` for projected blocks, `1` otherwise). -/
noncomputable def sr2lvkprpNsC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : ℚ :=
  (if sr2lvkpIsP L W j.val then (L.blk j).s.A - (L.blk j).s.X else 1) / (sr2lvkpMB L W : ℚ)

/-- The copies spec: `⌈λ_j c_j/M · (n (1 + η/σ) + (2nb+4)/σ)⌉₊` at `32 + 16 j + 6`. -/
noncomputable def sr2lvkprpNsS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (j : Fin L.nb) : Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbInd L.nb j (sr2lvkprpNsC L W j)), 1 + η / sr2LSlack,
    (2 * L.nb + 4) / sr2LSlack, true, sr2lvkprpOffG j 6⟩

/-- **The copies** from their spec. -/
theorem sr2lvkprp_Ns_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (N : ℕ) (es : List ℕ) (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) (j : Fin L.nb) :
    (sr2lvkprpNsS L W η j).val lf (Nat.log2 N) = sr2lvkpNs L W η N es j := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  rw [sr2lvkdpb_val_form _ _ rfl (by simp only [sr2lvkprpNsS]; positivity)
    (by simp only [sr2lvkprpNsS]; positivity) lf (L.lam (sr2lvkdXs N es)) hlf, sr2lvkdpb_ind_sum]
  simp only [sr2lvkprpNsS, ite_true, sr2lvkpNs, sr2lnkNs, sr2lvkdLr, sr2lvkpLam, sr2lvkprpNsC]
  rw [← sr2lvkdpb_natCeil_cast]
  congr 1
  push_cast
  ring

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
# Projected visible kind RAM: the tag procedure computes the projected omitted row
(`ModSr2LayVisKindProjRamCellsBr`)

Prefix `sr2lvkprj`. The cell data `sr2lvkprjD L W η N es toff` of an instance (flags, copies,
chunk/string/slot widths, the constant tables `sr2lvkpTab` as 0/1 rows at offsets `toff`), its
prefix sums as the param-block entries (`sr2lvkprj_p0/_p2/_p3`, `= sr2lvkprpPre`; at `nb` the
repetition widths `sr2lvkpRepW`), and **`sr2lvkprj_row`**: the slots the tag procedure
(`sr2lvkprb_tag_meets`) writes for tag `l` with word `X = word l` are the omitted membership row
`[NOd + x ∈ SO l]` (`x < t · RepW`) of the full geometry `sr2lvkpPar`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Br

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The cell data of an instance; `toff g` is the offset of group `g`'s table in the constant
block. -/
noncomputable def sr2lvkprjD (toff : ℕ → ℕ) : Sr2lvkprbD where
  P g := if sr2lvkpIsP L W g then 1 else 0
  kk := sr2lvkpKk L W η N es
  yc := sr2lvkpYc L W
  ac := sr2lvkpAc L W
  Lc := sr2lvkprpX L W 0
  toff := toff
  T g ch st i := sr2lkrlMem (sr2lvkpTab L W g ch st) i

theorem sr2lvkprj_n (toff : ℕ → ℕ) (x : ℕ → ℕ) (g : ℕ) :
    (sr2lvkprjD L W η N es toff).ncl g * x g =
      sr2lvkpcGrp (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) x g := by
  simp only [Sr2lvkprbD.ncl, sr2lvkprjD, sr2lvkpcGrp]
  split_ifs <;> simp

theorem sr2lvkprj_pre (toff : ℕ → ℕ) (x : ℕ → ℕ) (g : ℕ) :
    sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g * x g) g =
      sr2lvkprpPre L W η N es x g := by
  unfold sr2lvkprbPre sr2lvkprpPre
  exact sum_congr rfl fun g' _ => sr2lvkprj_n L W η N es toff x g'

theorem sr2lvkprj_p0 (toff : ℕ → ℕ) (g : ℕ) :
    (sr2lvkprjD L W η N es toff).p0 g = sr2lvkprpPre L W η N es (sr2lvkprpX L W 0) g :=
  sr2lvkprj_pre L W η N es toff _ g

theorem sr2lvkprj_p2 (toff : ℕ → ℕ) (g : ℕ) :
    (sr2lvkprjD L W η N es toff).p2 g = sr2lvkprpPre L W η N es (sr2lvkprpX L W 2) g :=
  sr2lvkprj_pre L W η N es toff _ g

theorem sr2lvkprj_p3 (toff : ℕ → ℕ) (g : ℕ) :
    (sr2lvkprjD L W η N es toff).p3 g = sr2lvkprpPre L W η N es (sr2lvkprpX L W 3) g :=
  sr2lvkprj_pre L W η N es toff _ g

/-- The prefix at `nb` is the repetition width. -/
theorem sr2lvkprj_pre_nb (x : ℕ → ℕ) :
    sr2lvkprpPre L W η N es x L.nb = sr2lvkpRepW L W η N es x := rfl

/-- A cell's slot offset in the lexicographic layout. -/
theorem sr2lvkprj_off (toff : ℕ → ℕ) (x : ℕ → ℕ) (s g c : ℕ) :
    s * sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g * x g) L.nb +
        sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g * x g) g + c * x g =
      sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) x s g c := by
  rw [sr2lvkprj_pre, sr2lvkprj_pre]
  rfl

/-- **The tag procedure's row is the projected omitted row.** For a cell `(s, g, c)` of the
layout (`c < n g`) and `i < Lc g`, the value the tag procedure writes is the membership of
`NOd + oc + i` in the omitted forbidden set of tag `l` (word `word l`). -/
theorem sr2lvkprj_cell (toff : ℕ → ℕ) (word : ℕ → ℕ) (l : ℕ) {s g c i : ℕ}
    (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb) (hc : c < (sr2lvkprjD L W η N es toff).ncl g)
    (hi : i < sr2lvkprpX L W 0 g) :
    sr2lvkprbV ((sr2lvkprjD L W η N es toff).T g)
        (l / 2 ^ (sr2lvkpNKr L W η N es + s * (sr2lvkprjD L W η N es toff).p2 L.nb) /
          2 ^ (sr2lvkprjD L W η N es toff).p2 g)
        (word l / 2 ^ ((sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO +
          s * (sr2lvkprjD L W η N es toff).p3 L.nb) / 2 ^ (sr2lvkprjD L W η N es toff).p3 g)
        (sr2lvkpYc L W g) (sr2lvkpAc L W g) c i =
      sr2lkrlMem ((sr2lvkpPar L W η N es word).SO l)
        ((sr2lvkpGd L W N es).NO + (s * (sr2lvkprjD L W η N es toff).p0 L.nb +
          (sr2lvkprjD L W η N es toff).p0 g + c * sr2lvkprpX L W 0 g + i)) := by
  set D := sr2lvkprjD L W η N es toff with hD
  set C := sr2lvkpCellsOf L W η N es with hC
  have hP : sr2lvkpIsP L W g = true := by
    by_contra h
    have : D.ncl g = 0 := by simp [hD, Sr2lvkprbD.ncl, sr2lvkprjD, h]
    omega
  have hck : c < sr2lvkpKk L W η N es g := by
    simpa [hD, Sr2lvkprbD.ncl, sr2lvkprjD, hP] using hc
  have hq : Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
      (s, g, c) := ⟨hs, hg, hP, hck⟩
  -- the value: chunk and string of the cell
  rw [sr2lvkprh_V]
  have q0 : ∀ g, D.p0 g = sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g *
      sr2lvkprpX L W 0 g) g := fun _ => rfl
  have q2 : ∀ g, D.p2 g = sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g *
      sr2lvkpYc L W g) g := fun _ => rfl
  have q3 : ∀ g, D.p3 g = sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g *
      sr2lvkpAc L W g) g := fun _ => rfl
  have hko : sr2lvkpNKr L W η N es + D.p2 L.nb * 0 + s * D.p2 L.nb + D.p2 g + c * sr2lvkpYc L W g =
      C.ko s g c := by
    rw [sr2lvkpi_ko, ← sr2lvkprj_off L W η N es toff (sr2lvkpYc L W) s g c, q2, q2]
    ring
  have hso : (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO + s * D.p3 L.nb + D.p3 g +
      c * sr2lvkpAc L W g = C.so s g c := by
    rw [sr2lvkpi_so, ← sr2lvkprj_off L W η N es toff (sr2lvkpAc L W) s g c, q3, q3]
    show _ = (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO + _
    ring
  have hoc : s * D.p0 L.nb + D.p0 g + c * sr2lvkprpX L W 0 g = C.oc s g c := by
    rw [sr2lvkpi_oc, show (sr2lvkpCellsOf L W η N es).Lc = sr2lvkprpX L W 0 from rfl,
      ← sr2lvkprj_off L W η N es toff (sr2lvkprpX L W 0) s g c, q0, q0]
  have e1 : l / 2 ^ (sr2lvkpNKr L W η N es + s * D.p2 L.nb + D.p2 g + c * sr2lvkpYc L W g) %
      2 ^ sr2lvkpYc L W g = C.chunk l s g c := by
    simp only [Sr2lvkpfCells.chunk, ← hko, mul_zero, add_zero]
    rfl
  have e2 : word l / 2 ^ ((sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO + s * D.p3 L.nb +
      D.p3 g + c * sr2lvkpAc L W g) % 2 ^ sr2lvkpAc L W g = C.str (word l) s g c := by
    simp only [Sr2lvkpfCells.str, ← hso]
    rfl
  rw [e1, e2]
  -- membership in the omitted set
  change sr2lkrlMem (C.cellSet l (word l) s g c) i = _
  rw [hoc]
  obtain ⟨-, -, hO1, -⟩ := (sr2lvkpGd L W N es).par_ok word l
  simp only [Sr2lvkdGeo.par] at hO1
  have hT : ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) q →
      C.cellSet l (word l) q.1 q.2.1 q.2.2 ⊆ range (C.Lc q.2.1) :=
    fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1
  have hmem : i ∈ C.cellSet l (word l) s g c ↔
      (sr2lvkpGd L W N es).NO + (C.oc s g c + i) ∈ (sr2lvkpPar L W η N es word).SO l := by
    show _ ↔ _ ∈ (sr2lvkpGd L W N es).SO (word l) ∪ _
    rw [sr2lvkpi_projSO, mem_union]
    constructor
    · intro h
      refine Or.inr ((sr2lvkpc_U_mem hT).2 ⟨(s, g, c), hq, i, h, ?_⟩)
      rw [sr2lvkpi_oc]; ring
    · rintro (h | h)
      · have := mem_range.1 (hO1 h); omega
      · obtain ⟨q, hq', i', hi', e⟩ := (sr2lvkpc_U_mem hT).1 h
        have hi'L := mem_range.1 (hT q hq' hi')
        have hocq : ∀ a b d, sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) C.Lc a b d =
            C.oc a b d := fun _ _ _ => rfl
        simp only [hocq] at e
        have hne : (s, g, c) = q := by
          by_contra hne
          have hd := sr2lvkpc_disj (x := C.Lc) hq hq' hne
          rw [disjoint_left] at hd
          refine hd (a := C.oc s g c + i) ?_ ?_
          · rw [mem_Ico, hocq]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
          · rw [mem_Ico, hocq]
            constructor <;> omega
        subst hne
        have : i = i' := by dsimp only at e; omega
        rw [this]; exact hi'
  simp only [sr2lkrlMem]
  by_cases h : i ∈ C.cellSet l (word l) s g c
  · rw [if_pos h, if_pos (hmem.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hmem.2 h'))]

/-- **The whole projected omitted row**: the tag procedure's post (`sr2lvkprb_tag_meets` at
`D = sr2lvkprjD`, `X = word l`, `NFd, NOd` the dense widths) gives `OUT + x = [NOd + x ∈ SO l]`
for every `x < t · RepW`. -/
theorem sr2lvkprj_row (toff : ℕ → ℕ) (word : ℕ → ℕ) (l : ℕ) {μ' : ℕ → ℤ} {OUT : ℕ}
    (h : ∀ s < sr2lvkpT L W η N es, ∀ g < L.nb, ∀ c < (sr2lvkprjD L W η N es toff).ncl g,
      ∀ i < (sr2lvkprjD L W η N es toff).Lc g,
        μ' (OUT + s * (sr2lvkprjD L W η N es toff).p0 L.nb + (sr2lvkprjD L W η N es toff).p0 g +
          c * (sr2lvkprjD L W η N es toff).Lc g + i) =
        sr2lvkprbV ((sr2lvkprjD L W η N es toff).T g)
          (l / 2 ^ (sr2lvkpNKr L W η N es + s * (sr2lvkprjD L W η N es toff).p2 L.nb) /
            2 ^ (sr2lvkprjD L W η N es toff).p2 g)
          (word l / 2 ^ ((sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO +
            s * (sr2lvkprjD L W η N es toff).p3 L.nb) / 2 ^ (sr2lvkprjD L W η N es toff).p3 g)
          ((sr2lvkprjD L W η N es toff).yc g) ((sr2lvkprjD L W η N es toff).ac g) c i) :
    ∀ x < sr2lvkpT L W η N es * (sr2lvkprjD L W η N es toff).p0 L.nb,
      μ' (OUT + x) = sr2lkrlMem ((sr2lvkpPar L W η N es word).SO l) ((sr2lvkpGd L W N es).NO + x) := by
  intro x hx
  obtain ⟨s, g, c, i, hs, hg, hc, hi, rfl⟩ := sr2lvkprh_decode _ hx
  have e := h s hs g hg c hc i hi
  rw [show OUT + (s * (sr2lvkprjD L W η N es toff).p0 L.nb + (sr2lvkprjD L W η N es toff).p0 g +
      c * (sr2lvkprjD L W η N es toff).Lc g + i) = OUT + s * (sr2lvkprjD L W η N es toff).p0 L.nb +
      (sr2lvkprjD L W η N es toff).p0 g + c * (sr2lvkprjD L W η N es toff).Lc g + i by ring, e]
  exact sr2lvkprj_cell L W η N es toff word l hs hg hc hi

end Br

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
# Projected visible kind RAM: the crossing counts as row counts (`ModSr2LayVisKindProjRamSigMath`)

Prefix `sr2lvkpri`. The pair procedure counts, for block `j` and repetition `s`, the slots of the
projected cell range `[NOd + s·RW0 + p0 j, + ncl j·Lc j)` of the SO row that lie in `SO l₁` but
not in `SO l₂` (`sr2lvkdctC` of the row sets `sr2lvkpriRow`). Here:
* `sr2lvkpri_cnt_blocks`: a count over `K` consecutive blocks of width `L` is the sum of the
  per-block counts;
* `sr2lvkpri_mem`: a slot of a projected cell is in `SO l` iff its local index is in the cell set;
* **`sr2lvkpri_sigP`**: the sum over repetitions of the row counts is the projected part of
  `sr2lvkpSigJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The local row set of a slot range `[base, base + n)` of a set `S`. -/
def sr2lvkpriRow (S : Finset ℕ) (base n : ℕ) : Finset ℕ :=
  (range n).filter fun i => base + i ∈ S

theorem sr2lvkpri_cnt_add (S₁ S₂ : Finset ℕ) (m n : ℕ) :
    sr2lvkdctC S₁ S₂ (m + n) =
      sr2lvkdctC S₁ S₂ m + ((range n).filter fun i => m + i ∈ S₁ ∧ m + i ∉ S₂).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, sr2lvkdct_succ, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]; ring
    · rfl

/-- **A count over consecutive blocks** is the sum of the block counts. -/
theorem sr2lvkpri_cnt_blocks {S₁ S₂ : Finset ℕ} {A B : ℕ → Finset ℕ} {L : ℕ} (K : ℕ)
    (hA : ∀ c < K, A c ⊆ range L)
    (h₁ : ∀ c < K, ∀ i < L, (c * L + i ∈ S₁ ↔ i ∈ A c))
    (h₂ : ∀ c < K, ∀ i < L, (c * L + i ∈ S₂ ↔ i ∈ B c)) :
    sr2lvkdctC S₁ S₂ (K * L) = ∑ c ∈ range K, (A c \ B c).card := by
  induction K with
  | zero => simp [sr2lvkdctC]
  | succ K ih =>
    rw [Nat.succ_mul, sr2lvkpri_cnt_add,
      ih (fun c hc => hA c (by omega)) (fun c hc => h₁ c (by omega))
        (fun c hc => h₂ c (by omega)), sum_range_succ]
    congr 1
    congr 1
    ext i
    simp only [mem_filter, mem_range, mem_sdiff]
    constructor
    · rintro ⟨hi, h1, h2⟩
      exact ⟨(h₁ K (by omega) i hi).1 h1, fun h => h2 ((h₂ K (by omega) i hi).2 h)⟩
    · rintro ⟨h1, h2⟩
      have hi : i < L := mem_range.1 (hA K (by omega) h1)
      exact ⟨hi, (h₁ K (by omega) i hi).2 h1, fun h => h2 ((h₂ K (by omega) i hi).1 h)⟩

section Fam

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **Slot membership of a projected cell.** -/
theorem sr2lvkpri_mem (toff : ℕ → ℕ) (word : ℕ → ℕ) (l : ℕ) {s g c i : ℕ}
    (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb) (hc : c < (sr2lvkprjD L W η N es toff).ncl g)
    (hi : i < sr2lvkprpX L W 0 g) :
    (sr2lvkpGd L W N es).NO + (s * (sr2lvkprjD L W η N es toff).p0 L.nb +
        (sr2lvkprjD L W η N es toff).p0 g + c * sr2lvkprpX L W 0 g + i) ∈
        (sr2lvkpPar L W η N es word).SO l ↔
      i ∈ (sr2lvkpCellsOf L W η N es).cellSet l (word l) s g c := by
  set D := sr2lvkprjD L W η N es toff with hD
  set C := sr2lvkpCellsOf L W η N es with hC
  have hP : sr2lvkpIsP L W g = true := by
    by_contra h
    have : D.ncl g = 0 := by simp [hD, Sr2lvkprbD.ncl, sr2lvkprjD, h]
    omega
  have hck : c < sr2lvkpKk L W η N es g := by
    simpa [hD, Sr2lvkprbD.ncl, sr2lvkprjD, hP] using hc
  have hq : Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
      (s, g, c) := ⟨hs, hg, hP, hck⟩
  have q0 : ∀ g, D.p0 g = sr2lvkprbPre (fun g => (sr2lvkprjD L W η N es toff).ncl g *
      sr2lvkprpX L W 0 g) g := fun _ => rfl
  have hoc : s * D.p0 L.nb + D.p0 g + c * sr2lvkprpX L W 0 g = C.oc s g c := by
    rw [sr2lvkpi_oc, show (sr2lvkpCellsOf L W η N es).Lc = sr2lvkprpX L W 0 from rfl,
      ← sr2lvkprj_off L W η N es toff (sr2lvkprpX L W 0) s g c, q0, q0]
  rw [hoc]
  obtain ⟨-, -, hO1, -⟩ := (sr2lvkpGd L W N es).par_ok word l
  simp only [Sr2lvkdGeo.par] at hO1
  have hT : ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) q →
      C.cellSet l (word l) q.1 q.2.1 q.2.2 ⊆ range (C.Lc q.2.1) :=
    fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1
  show _ ∈ (sr2lvkpGd L W N es).SO (word l) ∪ _ ↔ _
  rw [sr2lvkpi_projSO, mem_union]
  constructor
  · rintro (h | h)
    · have := mem_range.1 (hO1 h); omega
    · obtain ⟨q, hq', i', hi', e⟩ := (sr2lvkpc_U_mem hT).1 h
      have hi'L := mem_range.1 (hT q hq' hi')
      have hocq : ∀ a b d, sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) C.Lc a b d =
          C.oc a b d := fun _ _ _ => rfl
      simp only [hocq] at e
      have hne : (s, g, c) = q := by
        by_contra hne
        have hd := sr2lvkpc_disj (x := C.Lc) hq hq' hne
        rw [disjoint_left] at hd
        refine hd (a := C.oc s g c + i) ?_ ?_
        · rw [mem_Ico, hocq]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
        · rw [mem_Ico, hocq]
          constructor <;> omega
      subst hne
      have : i = i' := by dsimp only at e; omega
      rw [this]; exact hi'
  · intro h
    refine Or.inr ((sr2lvkpc_U_mem hT).2 ⟨(s, g, c), hq, i, h, ?_⟩)
    rw [sr2lvkpi_oc]; ring

/-- **The projected part of the crossing count** as row counts. -/
theorem sr2lvkpri_sigP (toff : ℕ → ℕ) (word : ℕ → ℕ) (l₁ l₂ : ℕ) (j : Fin L.nb) :
    ∑ s ∈ range (sr2lvkpT L W η N es),
      sr2lvkdctC
        (sr2lvkpriRow ((sr2lvkpPar L W η N es word).SO l₁) ((sr2lvkpGd L W N es).NO +
          (s * (sr2lvkprjD L W η N es toff).p0 L.nb + (sr2lvkprjD L W η N es toff).p0 j))
          ((sr2lvkprjD L W η N es toff).ncl j * (sr2lvkprjD L W η N es toff).Lc j))
        (sr2lvkpriRow ((sr2lvkpPar L W η N es word).SO l₂) ((sr2lvkpGd L W N es).NO +
          (s * (sr2lvkprjD L W η N es toff).p0 L.nb + (sr2lvkprjD L W η N es toff).p0 j))
          ((sr2lvkprjD L W η N es toff).ncl j * (sr2lvkprjD L W η N es toff).Lc j))
        ((sr2lvkprjD L W η N es toff).ncl j * (sr2lvkprjD L W η N es toff).Lc j) =
      if sr2lvkpIsP L W j.val then
        ∑ s ∈ range (sr2lvkpT L W η N es), ∑ c ∈ range (sr2lvkpKk L W η N es j.val),
          ((sr2lvkpCellsOf L W η N es).cellSet l₁ (word l₁) s j.val c \
            (sr2lvkpCellsOf L W η N es).cellSet l₂ (word l₂) s j.val c).card
      else 0 := by
  set D := sr2lvkprjD L W η N es toff with hD
  have hLc : D.Lc j = sr2lvkprpX L W 0 j := rfl
  have hnc : D.ncl j = if sr2lvkpIsP L W j.val then sr2lvkpKk L W η N es j.val else 0 := by
    simp only [hD, Sr2lvkprbD.ncl, sr2lvkprjD]; split_ifs <;> simp
  have key : ∀ s ∈ range (sr2lvkpT L W η N es),
      sr2lvkdctC
        (sr2lvkpriRow ((sr2lvkpPar L W η N es word).SO l₁) ((sr2lvkpGd L W N es).NO +
          (s * D.p0 L.nb + D.p0 j)) (D.ncl j * D.Lc j))
        (sr2lvkpriRow ((sr2lvkpPar L W η N es word).SO l₂) ((sr2lvkpGd L W N es).NO +
          (s * D.p0 L.nb + D.p0 j)) (D.ncl j * D.Lc j)) (D.ncl j * D.Lc j) =
      ∑ c ∈ range (D.ncl j), ((sr2lvkpCellsOf L W η N es).cellSet l₁ (word l₁) s j.val c \
          (sr2lvkpCellsOf L W η N es).cellSet l₂ (word l₂) s j.val c).card := by
    intro s hs
    have hs' := mem_range.1 hs
    refine sr2lvkpri_cnt_blocks (D.ncl j)
      (fun c _ => (sr2lvkpi_cellSet L W η N es _ _ _ _ _).1) (fun c hc i hi => ?_)
      (fun c hc i hi => ?_)
    · have hlt := sr2lvkprb_mul_lt (w := D.Lc j) hc hi
      have hlt' : c * D.Lc j + i < D.ncl j * D.Lc j := hlt
      simp only [sr2lvkpriRow, mem_filter, mem_range, hlt', true_and]
      rw [← sr2lvkpri_mem L W η N es toff word l₁ hs' j.isLt hc (by rw [← hLc]; exact hi)]
      rw [← hLc]; apply iff_of_eq; congr 1; ring
    · have hlt := sr2lvkprb_mul_lt (w := D.Lc j) hc hi
      have hlt' : c * D.Lc j + i < D.ncl j * D.Lc j := hlt
      simp only [sr2lvkpriRow, mem_filter, mem_range, hlt', true_and]
      rw [← sr2lvkpri_mem L W η N es toff word l₂ hs' j.isLt hc (by rw [← hLc]; exact hi)]
      rw [← hLc]; apply iff_of_eq; congr 1; ring
  rw [sum_congr rfl key, hnc]
  split_ifs <;> simp

end Fam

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
# Projected visible kind RAM: the crossing counts of a tag pair (`ModSr2LayVisKindProjRamSig`)

Prefix `sr2lvkprs`.
* `sr2lvkprsSumBody iCnt` (args `[A, B, n, R, T]`): `Σ_{s < T}` of the count of the rows
  `A + s·R`, `B + s·R` of width `n` (`sr2lvkprs_sum_meets`).
* `sr2lvkprsPairBody nb iCnt iSum` (args `[DD, SFT, SOT, l₁, l₂, SIGT, nT]`): reads the dense
  descriptor `Sr2lvkdtAt DD G` and its extension `Sr2lvkpraExt` (`t, RW0, p0 g, ncl g·Lc g`),
  and with the rows of `l₁, l₂` (full SO stride `NO = NOd + t·RW0`) writes
  `SIGT[(l₁·nT + l₂)·nb + j] = G.sigJ X₁ X₂ j + sr2lvkprsP …` (`sr2lvkprs_pair_meets`): the dense
  F and O counts, plus the projected row counts per repetition.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The repetition sum -/

/-- Args `[A, B, n, R, T]`; locals `5 s, 6 acc, 7 c`. -/
def sr2lvkprsSumBody (iCnt : ℕ) : Stmt :=
  .set 6 (k 0) ;;
  (Stmt.for 5 (v 4) (.call iCnt [v 0 +' v 5 *' v 3, v 1 +' v 5 *' v 3, v 2] 7 ;;
    .set 6 (v 6 +' v 7)) ;; .set 0 (v 6))

/-- Time of the sum. -/
def sr2lvkprsSumT (n T : ℕ) : ℕ := T * (sr2lvkdctT n + 40) + 20

set_option maxHeartbeats 8000000 in
/-- **The repetition sum meets** its contract. -/
theorem sr2lvkprs_sum_meets {lim : Limits} {P : Program} {p d iCnt : ℕ}
    (hp : P[p]? = some (sr2lvkprsSumBody iCnt)) (hpC : P[iCnt]? = some sr2lvkdctBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {A B n R T : ℕ} {F₁ F₂ : ℕ → Finset ℕ}
    (hA : ∀ s < T, ∀ i < n, μ (A + s * R + i) = sr2lvkdeB (i ∈ F₁ s))
    (hB : ∀ s < T, ∀ i < n, μ (B + s * R + i) = sr2lvkdeB (i ∈ F₂ s))
    (hspA : ∀ s < T, A + s * R + n ≤ lim.space) (hspB : ∀ s < T, B + s * R + n ≤ lim.space)
    (hTn : T * n ≤ lim.space) (hT : T ≤ lim.space) (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (B : ℤ), (n : ℤ), (R : ℤ), (T : ℤ)] μ (sr2lvkprsSumT n T)
      fun res μ' => μ' = μ ∧
        res = ((∑ s ∈ range T, sr2lvkdctC (F₁ s) (F₂ s) n : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprsSumBody sr2lvkprsSumT
  have hS0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsum : ∀ s ≤ T, ∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n ≤ s * n := fun s hs => by
    calc ∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n ≤ ∑ _s' ∈ range s, n :=
          sum_le_sum fun s' _ => sr2lvkdct_le _ _ _
      _ = s * n := by simp
  let I : ℕ → State → Prop := fun s σ => ∃ z7 : ℤ,
    σ = ⟨frame [(A : ℤ), (B : ℤ), (n : ℤ), (R : ℤ), (T : ℤ), (s : ℤ),
      ((∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n : ℕ) : ℤ), z7], μ⟩
  light_set (0 : ℤ)
  refine Ends.next (T * (sr2lvkdctT n + 40) + 6) (Ends.for I T (sr2lvkdctT n + 30) ?start ?round
    ?done ?bound (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro s σ hs - ⟨z7, rfl⟩
    simp [frame]
  case done =>
    rintro σ - ⟨z7, rfl⟩
    refine Ends.setLast ?_ (by
      have := hsum T le_rfl
      have : ((∑ s' ∈ range T, sr2lvkdctC (F₁ s') (F₂ s') n : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show _ ≤ lim.space by omega)
      simp <;> linarith) (by simp [Expr.cost])
    refine ⟨rfl, ?_⟩ <;> simp
  case round =>
    rintro s σ hs - ⟨z7, rfl⟩
    have hC := sr2lvkdct_meets (lim := lim) (d := d + 1) (μ := μ) hpC (A := A + s * R)
      (B := B + s * R) (n := n) (S₁ := F₁ s) (S₂ := F₂ s) (hA s hs) (hB s hs) (hspA s hs)
      (hspB s hs) hword
    have z1 : ((A + s * R : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show A + s * R ≤ lim.space by have := hspA s hs; omega)
    have z2 : ((B + s * R : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show B + s * R ≤ lim.space by have := hspB s hs; omega)
    push_cast at z1 z2
    have z3 : (0 : ℤ) ≤ (s : ℤ) * R := by positivity
    light_call hC using sr2lvkdctT with r1 μ1 ⟨rfl, rfl⟩
    have h1 := hsum (s + 1) hs
    rw [sum_range_succ] at h1
    have hTn' : (s + 1) * n ≤ T * n := Nat.mul_le_mul_right _ hs
    have hz : ((∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n : ℕ) : ℤ) +
        ((sr2lvkdctC (F₁ s) (F₂ s) n : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show _ ≤ lim.space by omega)
    have hz0 : (0 : ℤ) ≤ ((∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n : ℕ) : ℤ) +
        ((sr2lvkdctC (F₁ s) (F₂ s) n : ℕ) : ℤ) := by positivity
    have hz1 : (0 : ℤ) ≤ ((sr2lvkdctC (F₁ s) (F₂ s) n : ℕ) : ℤ) := by positivity
    push_cast at hz hz0 hz1
    light_set (((∑ s' ∈ range s, sr2lvkdctC (F₁ s') (F₂ s') n : ℕ) : ℤ) +
      ((sr2lvkdctC (F₁ s) (F₂ s) n : ℕ) : ℤ)) using hz, hz0, hz1
    refine ⟨by simp, (sr2lvkdctC (F₁ s) (F₂ s) n : ℤ), ?_⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    simp only [setLocal, sum_range_succ]
    push_cast
    rfl

/-! ## 2. The pair procedure -/

/-- The projected part of the crossing count of block `j` from the rows: per repetition `s`, the
count of the cell range `[NOd + s·RW0 + p0 j, + w j)` of the two SO sets. -/
def sr2lvkprsP (S₁ S₂ : Finset ℕ) (NOd RW0 t : ℕ) (p0 w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ s ∈ range t, sr2lvkdctC (sr2lvkpriRow S₁ (NOd + (s * RW0 + p0 j)) (w j))
    (sr2lvkpriRow S₂ (NOd + (s * RW0 + p0 j)) (w j)) (w j)

/-- The loop body. Locals: `0 DD, 1 SFT, 2 SOT, 3 l₁, 4 l₂, 5 SIGT, 6 nT, 7 j, 8 NF, 9 NO,
10 cF, 11 cO, 12 offF, 13 offO, 14 wF, 15 wO, 16 BASE, 17 NOd, 18 t, 19 RW0, 20 cP, 21 p0 j,
22 w j`. -/
def sr2lvkprsRound (nb iCnt iSum : ℕ) : Stmt :=
  .set 12 (.load (v 0 +' k (sr2lvkdtE nb + 16) +' v 7 *' k 3)) ;;
  (.set 13 (.load (v 0 +' k (sr2lvkdtE nb + 17) +' v 7 *' k 3)) ;;
  (.set 14 (.load (v 0 +' k 10 +' v 7 *' k 5) +' .load (v 0 +' k 11 +' v 7 *' k 5)) ;;
  (.set 15 (.load (v 0 +' k 12 +' v 7 *' k 5) +' .load (v 0 +' k 13 +' v 7 *' k 5)) ;;
  (.set 21 (.load (v 0 +' k (sr2lvkdtLen nb + 2) +' v 7 *' k 2)) ;;
  (.set 22 (.load (v 0 +' k (sr2lvkdtLen nb + 3) +' v 7 *' k 2)) ;;
  (.call iCnt [v 1 +' v 3 *' v 8 +' v 12, v 1 +' v 4 *' v 8 +' v 12, v 14] 10 ;;
  (.call iCnt [v 2 +' v 3 *' v 9 +' v 13, v 2 +' v 4 *' v 9 +' v 13, v 15] 11 ;;
  (.call iSum [v 2 +' v 3 *' v 9 +' v 17 +' v 21, v 2 +' v 4 *' v 9 +' v 17 +' v 21, v 22, v 19,
    v 18] 20 ;;
  .store (v 16 +' v 7) (v 10 +' v 11 +' v 20)))))))))

/-- The pair procedure. -/
def sr2lvkprsPairBody (nb iCnt iSum : ℕ) : Stmt :=
  .set 8 (.load (v 0 +' k (sr2lvkdtE nb + 1))) ;;
  (.set 17 (.load (v 0 +' k (sr2lvkdtE nb + 3))) ;;
  (.set 18 (.load (v 0 +' k (sr2lvkdtLen nb))) ;;
  (.set 19 (.load (v 0 +' k (sr2lvkdtLen nb + 1))) ;;
  (.set 9 (v 17 +' v 18 *' v 19) ;;
  (.set 16 (v 5 +' (v 3 *' v 6 +' v 4) *' k nb) ;;
  (Stmt.for 7 (k nb) (sr2lvkprsRound nb iCnt iSum) ;; .set 0 (k 0)))))))

/-- Time of the pair procedure. -/
def sr2lvkprsPairT (nb Bt w t : ℕ) : ℕ := nb * (26 * Bt + sr2lvkprsSumT w t + 300) + 60

/-- The memory after `j` blocks. -/
def sr2lvkprsM (μ : ℕ → ℤ) (BASE : ℕ) (V : ℕ → ℤ) (j : ℕ) (a : ℕ) : ℤ :=
  if BASE ≤ a ∧ a < BASE + j then V (a - BASE) else μ a

set_option maxHeartbeats 16000000 in
/-- **The pair procedure meets** its contract. -/
theorem sr2lvkprs_pair_meets {lim : Limits} {P : Program} {p d nb iCnt iSum : ℕ}
    (hp : P[p]? = some (sr2lvkprsPairBody nb iCnt iSum)) (hpC : P[iCnt]? = some sr2lvkdctBody)
    (hpS : P[iSum]? = some (sr2lvkprsSumBody iCnt)) (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {t DD SFT SOT l₁ l₂ SIGT nT X₁ X₂ : ℕ}
    {S₁ S₂ : Finset ℕ}
    (hgeo : Sr2lvkdtAt μ DD G) (hext : Sr2lvkpraExt μ DD nb D t) (hl₁ : l₁ < nT) (hl₂ : l₂ < nT)
    (hF₁ : ∀ s < G.NF, μ (SFT + l₁ * G.NF + s) = sr2lvkdeB (s ∈ G.SF X₁))
    (hF₂ : ∀ s < G.NF, μ (SFT + l₂ * G.NF + s) = sr2lvkdeB (s ∈ G.SF X₂))
    (hO₁ : ∀ s < G.NO + t * D.p0 nb,
      μ (SOT + l₁ * (G.NO + t * D.p0 nb) + s) = sr2lvkdeB (s ∈ S₁))
    (hO₂ : ∀ s < G.NO + t * D.p0 nb,
      μ (SOT + l₂ * (G.NO + t * D.p0 nb) + s) = sr2lvkdeB (s ∈ S₂))
    (hd₁ : ∀ s < G.NO, (s ∈ S₁ ↔ s ∈ G.SO X₁)) (hd₂ : ∀ s < G.NO, (s ∈ S₂ ↔ s ∈ G.SO X₂))
    (hW : ∀ a, SIGT + (l₁ * nT + l₂) * nb ≤ a → a < SIGT + (l₁ * nT + l₂) * nb + nb →
      (a < DD ∨ DD + sr2lvkpraLen nb ≤ a) ∧ (a < SFT ∨ SFT + nT * G.NF ≤ a) ∧
        (a < SOT ∨ SOT + nT * (G.NO + t * D.p0 nb) ≤ a))
    (hspF : SFT + nT * G.NF ≤ lim.space)
    (hspO : SOT + nT * (G.NO + t * D.p0 nb) + D.p0 nb ≤ lim.space)
    (hspS : SIGT + (l₁ * nT + l₂) * nb + nb ≤ lim.space)
    (hspD : DD + sr2lvkpraLen nb ≤ lim.space) (hll : l₁ * nT + l₂ ≤ lim.space)
    (hNN : G.NF + (G.NO + t * D.p0 nb) ≤ lim.space) (ht : t ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(DD : ℤ), (SFT : ℤ), (SOT : ℤ), (l₁ : ℤ), (l₂ : ℤ), (SIGT : ℤ), (nT : ℤ)] μ
      (sr2lvkprsPairT nb G.Bt (D.p0 nb) t)
      fun res μ' => res = 0 ∧
        (∀ j : Fin nb, μ' (SIGT + (l₁ * nT + l₂) * nb + j) =
          ((G.sigJ X₁ X₂ j + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0
            (fun g => D.ncl g * D.Lc g) j.val : ℕ) : ℤ)) ∧
        ∀ a, a < SIGT + (l₁ * nT + l₂) * nb ∨ SIGT + (l₁ * nT + l₂) * nb + nb ≤ a →
          μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprsPairBody sr2lvkprsPairT
  obtain ⟨BASE, hBASE⟩ : ∃ B, B = SIGT + (l₁ * nT + l₂) * nb := ⟨_, rfl⟩
  obtain ⟨NO, hNO⟩ : ∃ x, x = G.NO + t * D.p0 nb := ⟨_, rfl⟩
  rw [← hBASE] at hW hspS ⊢
  simp only [← hNO] at hO₁ hO₂ hW hspO hNN
  have hBz : (BASE : ℤ) = SIGT + ((l₁ : ℤ) * nT + l₂) * nb := by rw [hBASE]; push_cast; ring
  have hLen : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hLn : sr2lvkpraLen nb = sr2lvkdtLen nb + 2 + 2 * nb := rfl
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnbW : nb ≤ lim.space := by omega
  have hNOd : G.NO ≤ NO := by omega
  have hr₁F := sr2lvkdtl_mul G.NF hl₁
  have hr₂F := sr2lvkdtl_mul G.NF hl₂
  have hr₁O := sr2lvkdtl_mul NO hl₁
  have hr₂O := sr2lvkdtl_mul NO hl₂
  let V : ℕ → ℤ := fun j' => (sr2lvkdtN (fun j : Fin nb => G.sigJ X₁ X₂ j + sr2lvkprsP S₁ S₂
    G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val) j' : ℤ)
  have hMout : ∀ j ≤ nb, ∀ a, (a < BASE ∨ BASE + nb ≤ a) → sr2lvkprsM μ BASE V j a = μ a := by
    intro j hj a ha; simp only [sr2lvkprsM]; rw [if_neg (by omega)]
  have hMin : ∀ j ≤ nb, ∀ a, (DD ≤ a ∧ a < DD + sr2lvkpraLen nb) ∨ (SFT ≤ a ∧ a < SFT + nT * G.NF) ∨
      (SOT ≤ a ∧ a < SOT + nT * NO) → sr2lvkprsM μ BASE V j a = μ a := by
    intro j hj a ha
    refine hMout j hj a ?_
    by_contra hc
    have := hW a (by omega) (by omega)
    omega
  have l1 := sr2lvkdt_ld (μ := μ) (a := (DD : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hgeo.nf
  have l2 := sr2lvkdt_ld (μ := μ) (a := (DD : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 3))
    (by push_cast; ring) hgeo.no
  have l3 := sr2lvkdt_ld (μ := μ) (a := (DD : ℤ) + ((sr2lvkdtLen nb : ℕ) : ℤ))
    (by push_cast; ring) hext.t
  have l4 := sr2lvkdt_ld (μ := μ) (a := (DD : ℤ) + (((sr2lvkdtLen nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hext.rw0
  have l3' := hext.t
  have l4' := hext.rw0
  have hDz : ((DD + sr2lvkpraLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspD
  rw [hLn, hLen, hE] at hDz
  push_cast at hDz
  have hNOz : (NO : ℤ) = (G.NO : ℤ) + (t : ℤ) * (D.p0 nb : ℤ) := by rw [hNO]; push_cast; ring
  have hNOs : (NO : ℤ) ≤ lim.space := by exact_mod_cast (show NO ≤ lim.space by omega)
  have htp0 : (0 : ℤ) ≤ (t : ℤ) * (D.p0 nb : ℤ) := by positivity
  have hNFz : (G.NF : ℤ) ≤ lim.space := by exact_mod_cast (show G.NF ≤ lim.space by omega)
  have hNdz : (G.NO : ℤ) ≤ lim.space := by exact_mod_cast (show G.NO ≤ lim.space by omega)
  have htz : (t : ℤ) ≤ lim.space := by exact_mod_cast ht
  have hRz : (D.p0 nb : ℤ) ≤ lim.space := by exact_mod_cast hR0
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  have hLz : ((sr2lvkdtLen nb : ℕ) : ℤ) = 10 + 5 * nb + 18 + nb * 3 := by
    rw [hLen, hE]; push_cast; ring
  light_set (G.NF : ℤ) using l1
  light_set (G.NO : ℤ) using l2
  light_set (t : ℤ) using l3, htz, l3'
  light_set (D.p0 nb : ℤ) using l4, hRz, l4'
  light_set (NO : ℤ) using hNOz, hNOs, htp0
  have hBsp : (BASE : ℤ) + nb ≤ lim.space := by exact_mod_cast hspS
  have hlnb : (0 : ℤ) ≤ ((l₁ : ℤ) * nT + l₂) * nb := by positivity
  have hl1nT : (0 : ℤ) ≤ (l₁ : ℤ) * nT := by positivity
  have hllz : (l₁ : ℤ) * nT + l₂ ≤ lim.space := by exact_mod_cast hll
  light_set (BASE : ℤ) using hBz
  let I : ℕ → State → Prop := fun j σ => ∃ z10 z11 z12 z13 z14 z15 z20 z21 z22 : ℤ,
    σ = ⟨frame [(DD : ℤ), (SFT : ℤ), (SOT : ℤ), (l₁ : ℤ), (l₂ : ℤ), (SIGT : ℤ), (nT : ℤ),
      (j : ℤ), (G.NF : ℤ), (NO : ℤ), z10, z11, z12, z13, z14, z15, (BASE : ℤ), (G.NO : ℤ),
      (t : ℤ), (D.p0 nb : ℤ), z20, z21, z22], sr2lvkprsM μ BASE V j⟩
  refine Ends.next (nb * (26 * G.Bt + sr2lvkprsSumT (D.p0 nb) t + 300) + 6)
    (Ends.for I nb (26 * G.Bt + sr2lvkprsSumT (D.p0 nb) t + 290) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      funext i
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | _ | _ | _ | _ | i <;> simp [frame]
    · funext a; simp only [sr2lvkprsM]; rw [if_neg (by omega)]
  case bound =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, z20, z21, z22, rfl⟩
    simp [frame]; omega
  case done =>
    rintro σ - ⟨z10, z11, z12, z13, z14, z15, z20, z21, z22, rfl⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun j => ?_, fun a ha => hMout nb le_rfl a ha⟩
    simp only [sr2lvkprsM]
    rw [if_pos (by have := j.isLt; omega), show BASE + j.val - BASE = j.val by omega]
    simp [V, sr2lvkdtN, j.isLt]
  case round =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, z20, z21, z22, rfl⟩
    set jF : Fin nb := ⟨j, hj⟩ with hjF
    have hwF := sr2lvkdt_wF_le G jF
    have hwO := sr2lvkdt_wO_le G jF
    have hwFd : G.wF jF = G.mF jF + G.fF jF := rfl
    have hwOd : G.wO jF = G.mO jF + G.fO jF := rfl
    have e0 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) j
    have q0 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show j + 1 ≤ nb by omega)
    change D.p0 (j + 1) = D.p0 j + D.ncl j * D.Lc j at e0
    change D.p0 (j + 1) ≤ D.p0 nb at q0
    have hgj : Sr2lvkdtAt (sr2lvkprsM μ BASE V j) DD G :=
      hgeo.congr fun a h1 h2 => hMin j hj.le a (Or.inl ⟨h1, by omega⟩)
    have hej : Sr2lvkpraExt (sr2lvkprsM μ BASE V j) DD nb D t :=
      hext.congr fun a h1 h2 => hMin j hj.le a (Or.inl ⟨by omega, h2⟩)
    have m1 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j) (a := (DD : ℤ) + 10 + (j : ℤ) * 5)
      (b := DD + (10 + jF.val * 5)) (by push_cast; ring) (hgj.mF jF)
    have m2 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j) (a := (DD : ℤ) + 11 + (j : ℤ) * 5)
      (b := DD + (11 + jF.val * 5)) (by push_cast; ring) (hgj.fF jF)
    have m3 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j) (a := (DD : ℤ) + 12 + (j : ℤ) * 5)
      (b := DD + (12 + jF.val * 5)) (by push_cast; ring) (hgj.mO jF)
    have m4 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j) (a := (DD : ℤ) + 13 + (j : ℤ) * 5)
      (b := DD + (13 + jF.val * 5)) (by push_cast; ring) (hgj.fO jF)
    have m5 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j)
      (a := (DD : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 16) + (j : ℤ) * 3)
      (b := DD + (sr2lvkdtE nb + 16 + jF.val * 3)) (by push_cast; ring) (hgj.offF jF)
    have m6 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j)
      (a := (DD : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 17) + (j : ℤ) * 3)
      (b := DD + (sr2lvkdtE nb + 17 + jF.val * 3)) (by push_cast; ring) (hgj.offO jF)
    have m7 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j)
      (a := (DD : ℤ) + (((sr2lvkdtLen nb : ℕ) : ℤ) + 2) + (j : ℤ) * 2)
      (b := DD + (sr2lvkdtLen nb + 2 + j * 2)) (by push_cast; ring) (hej.p0 j hj)
    have m8 := sr2lvkdt_ld (μ := sr2lvkprsM μ BASE V j)
      (a := (DD : ℤ) + (((sr2lvkdtLen nb : ℕ) : ℤ) + 3) + (j : ℤ) * 2)
      (b := DD + (sr2lvkdtLen nb + 3 + j * 2)) (by push_cast; ring) (hej.w j hj)
    have m7' := hej.p0 j hj
    have m8' := hej.w j hj
    have hjz : (j : ℤ) < nb := by exact_mod_cast hj
    light_set (G.offF jF : ℤ) using m5
    light_set (G.offO jF : ℤ) using m6
    light_set ((G.mF jF : ℤ) + G.fF jF) using m1, m2
    light_set ((G.mO jF : ℤ) + G.fO jF) using m3, m4
    have hp0j : (D.p0 j : ℤ) ≤ lim.space := by exact_mod_cast (show D.p0 j ≤ lim.space by omega)
    have hwjz : ((D.ncl j * D.Lc j : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show D.ncl j * D.Lc j ≤ lim.space by omega)
    light_set (D.p0 j : ℤ) using m7, m7', hp0j
    light_set ((D.ncl j * D.Lc j : ℕ) : ℤ) using m8, m8', hwjz
    have hC1 := sr2lvkdct_meets (lim := lim) (d := d + 1) (μ := sr2lvkprsM μ BASE V j) hpC
      (A := SFT + l₁ * G.NF + G.offF jF) (B := SFT + l₂ * G.NF + G.offF jF) (n := G.wF jF)
      (S₁ := G.secF X₁ jF) (S₂ := G.secF X₂ jF)
      (fun t' ht' => by
        rw [hMin j hj.le _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), add_assoc,
          hF₁ _ (by omega), sr2lvkdsg_secF G X₁ jF ht'])
      (fun t' ht' => by
        rw [hMin j hj.le _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), add_assoc,
          hF₂ _ (by omega), sr2lvkdsg_secF G X₂ jF ht'])
      (by omega) (by omega) hword
    light_call hC1 using sr2lvkdctT with r1 μ1 ⟨rfl, rfl⟩
    have hO₁' : ∀ t' < G.wO jF, sr2lvkdeB (G.offO jF + t' ∈ S₁) =
        sr2lvkdeB (G.offO jF + t' ∈ G.SO X₁) := fun t' ht' => by
      simp only [sr2lvkdeB, hd₁ _ (show G.offO jF + t' < G.NO by omega)]
    have hO₂' : ∀ t' < G.wO jF, sr2lvkdeB (G.offO jF + t' ∈ S₂) =
        sr2lvkdeB (G.offO jF + t' ∈ G.SO X₂) := fun t' ht' => by
      simp only [sr2lvkdeB, hd₂ _ (show G.offO jF + t' < G.NO by omega)]
    have hC2 := sr2lvkdct_meets (lim := lim) (d := d + 1) (μ := sr2lvkprsM μ BASE V j) hpC
      (A := SOT + l₁ * NO + G.offO jF) (B := SOT + l₂ * NO + G.offO jF) (n := G.wO jF)
      (S₁ := G.secO X₁ jF) (S₂ := G.secO X₂ jF)
      (fun t' ht' => by
        rw [hMin j hj.le _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), add_assoc,
          hO₁ _ (by omega), hO₁' t' ht', sr2lvkdsg_secO G X₁ jF ht'])
      (fun t' ht' => by
        rw [hMin j hj.le _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), add_assoc,
          hO₂ _ (by omega), hO₂' t' ht', sr2lvkdsg_secO G X₂ jF ht'])
      (by omega) (by omega) hword
    light_call hC2 using sr2lvkdctT with r2 μ2 ⟨rfl, rfl⟩
    -- the projected rows
    have hwj : D.p0 j + D.ncl j * D.Lc j ≤ D.p0 nb := by omega
    have hrowA : ∀ (S : Finset ℕ) (l : ℕ), l < nT →
        (∀ s < NO, μ (SOT + l * NO + s) = sr2lvkdeB (s ∈ S)) →
        ∀ s < t, ∀ i < D.ncl j * D.Lc j,
          sr2lvkprsM μ BASE V j (SOT + l * NO + G.NO + D.p0 j + s * D.p0 nb + i) =
            sr2lvkdeB (i ∈ sr2lvkpriRow S (G.NO + (s * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j)) := by
      intro S l hl hS s hs i hi
      have hsl : s * D.p0 nb + D.p0 nb ≤ t * D.p0 nb := sr2lvkprb_mul_le hs
      have hlO := sr2lvkdtl_mul NO hl
      rw [hMin j hj.le _ (Or.inr (Or.inr ⟨by omega, by omega⟩)),
        show SOT + l * NO + G.NO + D.p0 j + s * D.p0 nb + i =
          SOT + l * NO + (G.NO + (s * D.p0 nb + D.p0 j) + i) by ring, hS _ (by omega)]
      simp only [sr2lvkdeB, sr2lvkpriRow, mem_filter, mem_range, hi, true_and]
    have hSm := sr2lvkprs_sum_meets (lim := lim) (d := d + 1) (μ := sr2lvkprsM μ BASE V j) hpS
      hpC (by omega) (A := SOT + l₁ * NO + G.NO + D.p0 j) (B := SOT + l₂ * NO + G.NO + D.p0 j)
      (n := D.ncl j * D.Lc j) (R := D.p0 nb) (T := t)
      (F₁ := fun s => sr2lvkpriRow S₁ (G.NO + (s * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
      (F₂ := fun s => sr2lvkpriRow S₂ (G.NO + (s * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
      (hrowA S₁ l₁ hl₁ hO₁) (hrowA S₂ l₂ hl₂ hO₂)
      (fun s hs => by have := sr2lvkprb_mul_le (w := D.p0 nb) hs; omega)
      (fun s hs => by have := sr2lvkprb_mul_le (w := D.p0 nb) hs; omega)
      (by have := Nat.mul_le_mul_left t (show D.ncl j * D.Lc j ≤ D.p0 nb by omega); omega)
      ht hword
    have hSmT : sr2lvkprsSumT (D.ncl j * D.Lc j) t ≤ sr2lvkprsSumT (D.p0 nb) t := by
      unfold sr2lvkprsSumT sr2lvkdctT
      have := Nat.mul_le_mul_left t (show D.ncl j * D.Lc j * 26 + 10 + 40 ≤
        D.p0 nb * 26 + 10 + 40 by omega)
      omega
    have hct : sr2lvkdctT (G.wF jF) + sr2lvkdctT (G.wO jF) ≤ 26 * G.Bt + 20 := by
      unfold sr2lvkdctT; omega
    have hAz1 : (SOT : ℤ) + (l₁ : ℤ) * NO + G.NO + D.p0 j ≤ lim.space := by
      exact_mod_cast (show SOT + l₁ * NO + G.NO + D.p0 j ≤ lim.space by
        omega)
    have hAz2 : (SOT : ℤ) + (l₂ : ℤ) * NO + G.NO + D.p0 j ≤ lim.space := by
      exact_mod_cast (show SOT + l₂ * NO + G.NO + D.p0 j ≤ lim.space by
        omega)
    light_call hSm using hSmT, hct, hAz1, hAz2, l2, m7' with r3 μ3 ⟨rfl, rfl⟩
    -- the value
    have hsigF := sr2lvkdct_card (G.secF_mem X₁ jF).1 (S₂ := G.secF X₂ jF)
    have hsigO := sr2lvkdct_card (G.secO_mem X₁ jF).1 (S₂ := G.secO X₂ jF)
    have hc1 := sr2lvkdct_le (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF)
    have hc2 := sr2lvkdct_le (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF)
    have hPle : sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j ≤
        t * D.p0 nb := by
      unfold sr2lvkprsP
      calc _ ≤ ∑ _s ∈ range t, D.ncl j * D.Lc j := sum_le_sum fun s _ => sr2lvkdct_le _ _ _
        _ = t * (D.ncl j * D.Lc j) := by simp
        _ ≤ t * D.p0 nb := Nat.mul_le_mul_left _ (by omega)
    have hval : sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) +
        sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) +
        sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j =
        G.sigJ X₁ X₂ jF + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j := by
      rw [hsigF, hsigO]; simp [Sr2lvkdGeo.sigJ]
    have hCs : G.sigJ X₁ X₂ jF +
        sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j ≤ lim.space := by
      rw [← hval]; omega
    have hCsz : (((G.sigJ X₁ X₂ jF + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0
        (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ)) ≤ lim.space := by exact_mod_cast hCs
    have hvz : ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℕ) : ℤ) +
        ((sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℕ) : ℤ) +
        ((sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ) =
        ((G.sigJ X₁ X₂ jF + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0
          (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ) := by
      rw [← hval]; push_cast; ring
    have hBj : BASE + j < lim.space := by omega
    have hpz : ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℕ) : ℤ) +
        ((sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show _ ≤ lim.space by omega)
    have hv1 : ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℕ) : ℤ) +
        ((sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℕ) : ℤ) +
        ((sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ) ≤
          lim.space := by rw [hvz]; exact hCsz
    have hv2 : (0 : ℤ) ≤ ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℕ) : ℤ) :=
      by positivity
    have hv3 : (0 : ℤ) ≤ ((sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℕ) : ℤ) :=
      by positivity
    have hv4 : (0 : ℤ) ≤
        ((sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ) :=
      by positivity
    have hv5 := hCsz
    have hv6 : (0 : ℤ) ≤ (((G.sigJ X₁ X₂ jF + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0
        (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ)) := by positivity
    have hv7 : (0 : ℤ) ≤ ∑ x ∈ range t,
        ((sr2lvkdctC (sr2lvkpriRow S₁ (G.NO + (x * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
          (sr2lvkpriRow S₂ (G.NO + (x * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
          (D.ncl j * D.Lc j) : ℕ) : ℤ) := sum_nonneg fun _ _ => by positivity
    have hv8 : ((sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ) =
        ∑ x ∈ range t,
        ((sr2lvkdctC (sr2lvkpriRow S₁ (G.NO + (x * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
          (sr2lvkpriRow S₂ (G.NO + (x * D.p0 nb + D.p0 j)) (D.ncl j * D.Lc j))
          (D.ncl j * D.Lc j) : ℕ) : ℤ) := by
      unfold sr2lvkprsP; push_cast; rfl
    push_cast at hv5
    light_store (BASE + j) (((G.sigJ X₁ X₂ jF + sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0
        (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ)) using hSmT, hct, hvz, hv1, hv2, hv3, hv4, hBj,
        hv5, hv7, hv8
    refine ⟨by simp, (sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℤ),
      (sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℤ), (G.offF jF : ℤ), (G.offO jF : ℤ),
      (G.mF jF : ℤ) + G.fF jF, (G.mO jF : ℤ) + G.fO jF,
      ((sr2lvkprsP S₁ S₂ G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j : ℕ) : ℤ),
      (D.p0 j : ℤ), ((D.ncl j * D.Lc j : ℕ) : ℤ), ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rw [hv8]
    · funext a
      simp only [Function.update_apply, sr2lvkprsM]
      by_cases ha : a = BASE + j
      · subst ha
        rw [if_pos rfl, if_pos (by omega), show BASE + j - BASE = j by omega]
        simp [V, sr2lvkdtN, hj, hjF]
      · rw [if_neg ha]
        by_cases h1 : BASE ≤ a ∧ a < BASE + j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]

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
# Projected visible kind RAM: all signature rows (`ModSr2LayVisKindProjRamSigs`)

Prefix `sr2lvkprl`. The dense all-pairs loop `sr2lvkdslBody iPair`, run with the projected
pair procedure (`sr2lvkprsPairBody`): `SIGT[(l₁·nT + l₂)·nb + j] = G.sigJ (X l₁) (X l₂) j +
sr2lvkprsP (S l₁) (S l₂) …` (`sr2lvkprl_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Time of the projected all-pairs procedure. -/
def sr2lvkprlT (nb Bt R t nT : ℕ) : ℕ := nT * nT * (sr2lvkprsPairT nb Bt R t + 40) + 30

set_option maxHeartbeats 8000000 in
/-- **The all-pairs procedure meets** its contract. -/
theorem sr2lvkprl_meets {lim : Limits} {P : Program} {p d nb iPair iCnt iSum : ℕ}
    (hp : P[p]? = some (sr2lvkdslBody iPair))
    (hpP : P[iPair]? = some (sr2lvkprsPairBody nb iCnt iSum)) (hpC : P[iCnt]? = some sr2lvkdctBody)
    (hpS : P[iSum]? = some (sr2lvkprsSumBody iCnt)) (hd : d + 2 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {t : ℕ} {X : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {PB SFT SOT SIGT nT : ℕ}
    (hgeo : Sr2lvkdtAt μ PB G) (hext : Sr2lvkpraExt μ PB nb D t)
    (hF : ∀ l < nT, ∀ s < G.NF, μ (SFT + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s)
    (hO : ∀ l < nT, ∀ s < G.NO + t * D.p0 nb,
      μ (SOT + l * (G.NO + t * D.p0 nb) + s) = sr2lkrlMem (S l) s)
    (hdS : ∀ l < nT, ∀ s < G.NO, (s ∈ S l ↔ s ∈ G.SO (X l)))
    (hSP : Sr2lvkdtDisj SIGT (nT * nT * nb) PB (sr2lvkpraLen nb))
    (hSF : Sr2lvkdtDisj SIGT (nT * nT * nb) SFT (nT * G.NF))
    (hSO : Sr2lvkdtDisj SIGT (nT * nT * nb) SOT (nT * (G.NO + t * D.p0 nb)))
    (hspF : SFT + nT * G.NF ≤ lim.space)
    (hspO : SOT + nT * (G.NO + t * D.p0 nb) + D.p0 nb ≤ lim.space)
    (hspS : SIGT + nT * nT * nb ≤ lim.space)
    (hspP : PB + sr2lvkpraLen nb ≤ lim.space) (hnn : nT * nT ≤ lim.space)
    (hNN : G.NF + (G.NO + t * D.p0 nb) ≤ lim.space) (ht : t ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (SFT : ℤ), (SOT : ℤ), (SIGT : ℤ), (nT : ℤ)] μ
      (sr2lvkprlT nb G.Bt (D.p0 nb) t nT)
      fun res μ' => res = 0 ∧
        (∀ l₁ < nT, ∀ l₂ < nT, ∀ j : Fin nb,
          μ' (SIGT + (l₁ * nT + l₂) * nb + j) = ((G.sigJ (X l₁) (X l₂) j +
            sr2lvkprsP (S l₁) (S l₂) G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val
              : ℕ) : ℤ)) ∧
        ∀ a, a < SIGT ∨ SIGT + nT * nT * nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdslBody sr2lvkprlT
  unfold Sr2lvkdtDisj at hSP hSF hSO
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnnz : ((nT : ℤ) * nT) ≤ lim.space := by exact_mod_cast hnn
  have hnT0 : (0 : ℤ) ≤ (nT : ℤ) * nT := by positivity
  light_set ((nT : ℤ) * nT)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  let I : ℕ → State → Prop := fun i σ => ∃ μ' : ℕ → ℤ, ∃ z9 : ℤ,
    σ = ⟨frame [(PB : ℤ), (SFT : ℤ), (SOT : ℤ), (SIGT : ℤ), (nT : ℤ), (i : ℤ),
      ((i / nT : ℕ) : ℤ), ((i % nT : ℕ) : ℤ), (nT : ℤ) * nT, z9], μ'⟩ ∧
      (∀ i' < i, ∀ j : Fin nb, μ' (SIGT + i' * nb + j) =
        ((G.sigJ (X (i' / nT)) (X (i' % nT)) j + sr2lvkprsP (S (i' / nT)) (S (i' % nT)) G.NO
          (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val : ℕ) : ℤ)) ∧
      ∀ a, a < SIGT ∨ SIGT + i * nb ≤ a → μ' a = μ a
  refine Ends.next (nT * nT * (sr2lvkprsPairT nb G.Bt (D.p0 nb) t + 40) + 10)
    (Ends.for I (nT * nT) (sr2lvkprsPairT nb G.Bt (D.p0 nb) t + 32) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro i σ hi - ⟨μ', z9, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z9, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun l₁ hl₁ l₂ hl₂ j => ?_, hG2⟩
    have hlt : l₁ * nT + l₂ < nT * nT := by
      have := sr2lvkdsl_mul nT hl₁; omega
    have e := hG1 _ hlt j
    have hq : (l₁ * nT + l₂) / nT = l₁ ∧ (l₁ * nT + l₂) % nT = l₂ :=
      (Nat.div_mod_unique (by omega)).2 ⟨by ring, hl₂⟩
    rw [hq.1, hq.2] at e
    exact e
  case round =>
    rintro i σ hi - ⟨μ', z9, rfl, hG1, hG2⟩
    have hnT : 0 < nT := by
      rcases Nat.eq_zero_or_pos nT with h | h
      · subst h; simp at hi
      · exact h
    have hl₁ : i / nT < nT := Nat.div_lt_of_lt_mul hi
    have hl₂ : i % nT < nT := Nat.mod_lt _ hnT
    have hdm : i / nT * nT + i % nT = i := Nat.div_add_mod' i nT
    have hinb := sr2lvkdsl_mul nb hi
    have hgeo' : Sr2lvkdtAt μ' PB G :=
      hgeo.congr fun a h1 h2 => hG2 a (by
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        have : sr2lvkdtLen nb ≤ sr2lvkpraLen nb := by unfold sr2lvkpraLen; omega
        omega)
    have hext' : Sr2lvkpraExt μ' PB nb D t :=
      hext.congr fun a h1 h2 => hG2 a (by
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        omega)
    have hFr := fun l hl s hs => (hG2 (SFT + l * G.NF + s) (by
        have := sr2lvkdsl_mul G.NF hl
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        omega)).trans (hF l hl s hs)
    have hOr := fun l hl s hs => (hG2 (SOT + l * (G.NO + t * D.p0 nb) + s) (by
        have := sr2lvkdsl_mul (G.NO + t * D.p0 nb) hl
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        omega)).trans (hO l hl s hs)
    have hPair := sr2lvkprs_pair_meets (lim := lim) (d := d + 1) (μ := μ') hpP hpC hpS (by omega)
      (G := G) (D := D) (t := t) (DD := PB) (SFT := SFT) (SOT := SOT) (l₁ := i / nT)
      (l₂ := i % nT) (SIGT := SIGT) (nT := nT) (X₁ := X (i / nT)) (X₂ := X (i % nT))
      (S₁ := S (i / nT)) (S₂ := S (i % nT)) hgeo' hext' hl₁ hl₂
      (fun s hs => (hFr _ hl₁ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hFr _ hl₂ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hOr _ hl₁ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hOr _ hl₂ s hs).trans (sr2lvkdsl_B _ _).symm)
      (hdS _ hl₁) (hdS _ hl₂)
      (fun a h1 h2 => by
        rw [hdm] at h1 h2
        have : i * nb + nb ≤ nT * nT * nb := hinb
        refine ⟨by omega, by omega, by omega⟩)
      hspF hspO (by rw [hdm]; omega) hspP (by rw [hdm]; omega) hNN ht hR0 hword
    rw [hdm] at hPair
    light_call hPair using sr2lvkprsPairT with r1 μ1 ⟨-, hP1, hP2⟩
    have hmem : (∀ i' < i + 1, ∀ j : Fin nb, μ1 (SIGT + i' * nb + j) =
        ((G.sigJ (X (i' / nT)) (X (i' % nT)) j + sr2lvkprsP (S (i' / nT)) (S (i' % nT)) G.NO
          (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val : ℕ) : ℤ)) ∧
        ∀ a, a < SIGT ∨ SIGT + (i + 1) * nb ≤ a → μ1 a = μ a := by
      refine ⟨fun i' hi' j => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
        · have := sr2lvkdsl_mul nb h
          have hj := j.isLt
          rw [hP2 _ (by omega)]; exact hG1 i' h j
        · exact hP1 j
      · rw [Nat.add_mul, one_mul] at ha
        rw [hP2 a (by omega), hG2 a (by omega)]
    obtain ⟨hst1, hst2⟩ := sr2lvkdsl_step (i := i) hnT
    have hnT1 : nT ≤ nT * nT := Nat.le_mul_of_pos_left _ hnT
    have hqz : ((i / nT : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i / nT + 1 ≤ lim.space by omega)
    have hrz : ((i % nT : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i % nT + 1 ≤ lim.space by omega)
    have c1 : ((i / nT : ℕ) : ℤ) = (i : ℤ) / (nT : ℤ) := Int.natCast_div i nT
    have c2 : ((i % nT : ℕ) : ℤ) = (i : ℤ) % (nT : ℤ) := Int.natCast_mod i nT
    have y0 : (0 : ℤ) ≤ (i : ℤ) / (nT : ℤ) := by rw [← c1]; positivity
    have y1 : (i : ℤ) / (nT : ℤ) + 1 ≤ lim.space := by rw [← c1]; exact hqz
    have y2 : (0 : ℤ) ≤ (i : ℤ) % (nT : ℤ) := by rw [← c2]; positivity
    have y3 : (i : ℤ) % (nT : ℤ) + 1 ≤ lim.space := by rw [← c2]; exact hrz
    light_if f1 f2 : i % nT + 1 = nT
    · obtain ⟨e1, e2⟩ := hst1 f1
      have x1 : ((i + 1 : ℕ) : ℤ) / (nT : ℤ) = ((i / nT : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_div, e1]; push_cast; ring
      have x2 : ((i + 1 : ℕ) : ℤ) % (nT : ℤ) = 0 := by
        rw [← Int.natCast_mod, e2]; rfl
      have x1' : ((i : ℤ) + 1) / (nT : ℤ) = ((i / nT : ℕ) : ℤ) + 1 := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (nT : ℤ) = 0 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (nT : ℤ) = (i : ℤ) / (nT : ℤ) + 1 := by rw [x1', c1]
      light_set (0 : ℤ) using x1, x2, x1', x2', hqz, y0, y1, y4
      light_set (((i / nT : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hqz, y0, y1, y4
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl
    · obtain ⟨e1, e2⟩ := hst2 f2
      have x1 : ((i + 1 : ℕ) : ℤ) / (nT : ℤ) = ((i / nT : ℕ) : ℤ) := by
        rw [← Int.natCast_div, e1]
      have x2 : ((i + 1 : ℕ) : ℤ) % (nT : ℤ) = ((i % nT : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_mod, e2]; push_cast; ring
      have x1' : ((i : ℤ) + 1) / (nT : ℤ) = ((i / nT : ℕ) : ℤ) := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (nT : ℤ) = ((i % nT : ℕ) : ℤ) + 1 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (nT : ℤ) = (i : ℤ) / (nT : ℤ) := by rw [x1', c1]
      have y5 : ((i : ℤ) + 1) % (nT : ℤ) = (i : ℤ) % (nT : ℤ) + 1 := by rw [x2', c2]
      light_set (((i % nT : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hrz, y0, y1, y2, y3, y4, y5
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl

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
# Projected visible kind RAM: the core of the G procedure (`ModSr2LayVisKindProjRamGc`)

Prefix `sr2lvkpgc`. `sr2lvkpgcBody`, args `[PB, FR, T0, LB, SIGT, CD, DD, PT, POW, W, Wt, nT,
SOT]`, on the contiguous block `T0 | LB | SIGT | CD | DD | PT | POW | END = POW + W`:
1. the scratch setup `sr2lvkpgt` (constants at `CD`, dense descriptor at `DD`, Pascal at `PT`,
   powers at `POW`);
2. all tags `sr2lvkpre` (tables `SFT = T0, SOT, RFT, ROT`, bit scratch `LB`);
3. all pairs `sr2lvkprl` (`SIGT`).
The post (`sr2lvkpgc_meets`): the rows, ranks and pair values, memory outside `[T0, END)` kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The core. Locals: `13 junk`. -/
def sr2lvkpgcBody (iSet iTags iSigs : ℕ) : Stmt :=
  .call iSet [v 0, v 5, v 6, v 7, v 8, v 9, v 10] 13 ;;
  (.call iTags [v 0, v 6, v 5, v 1, v 7, v 10, v 8, v 3, v 2, v 11] 13 ;;
  (.call iSigs [v 6, v 2, v 12, v 4, v 11] 13 ;; .set 0 (k 0)))

/-- Time of the core. -/
def sr2lvkpgcT (CDL nb Gbt nc t Ym Am Lm Km W NF NO nT Wt R0 : ℕ) : ℕ :=
  sr2lvkpgtT CDL nb Wt W + sr2lvkpreT nb Gbt (nc + 1) t Ym Am Lm Km W NF NO nT +
    sr2lvkprlT nb Gbt R0 t nT + 50

set_option maxHeartbeats 16000000 in
/-- **The core meets** its contract. -/
theorem sr2lvkpgc_meets {lim : Limits} {P : Program}
    {p d nb iSet iConst iDd iPas iPow iTags iOne iTag iBits iPtag iRank iSec iDiv iHor iCell iRep
      iGrp iCpy iSigs iPair iCnt iSum : ℕ}
    (hp : P[p]? = some (sr2lvkpgcBody iSet iTags iSigs)) {cl : List ℕ}
    (hpSet : P[iSet]? = some (sr2lvkpgtBody iConst iDd iPas iPow))
    (hpK : P[iConst]? = some (sr2lkrcBody cl)) (hpD : P[iDd]? = some (sr2lvkpraBody nb))
    (hpPas : P[iPas]? = some sr2lvkdptBody) (hpW : P[iPow]? = some sr2lkrePowBody)
    (hpTags : P[iTags]? = some (sr2lvkpreBody iOne))
    (hpO : P[iOne]? = some (sr2lvkpreOneBody iTag iBits iPtag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpB : P[iBits]? = some sr2lkreBitsBody)
    (hpP : P[iPtag]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpDv : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpRe : P[iRep]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy))
    (hpCp : P[iCpy]? = some sr2lvkprbCpyBody)
    (hpSigs : P[iSigs]? = some (sr2lvkdslBody iPair))
    (hpPr : P[iPair]? = some (sr2lvkprsPairBody nb iCnt iSum))
    (hpN : P[iCnt]? = some sr2lvkdctBody) (hpSm : P[iSum]? = some (sr2lvkprsSumBody iCnt))
    (hd : d + 5 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {X : ℕ → ℕ} {SO : ℕ → Finset ℕ}
    {t nKr nT Ym Am Lm Km PB FR T0 LB SIGT CD DD PT POW W Wt SOT : ℕ}
    (hin : ∀ μ' : ℕ → ℤ, (∀ a, PB ≤ a → a < PB + (32 + 16 * nb) → μ' a = μ a) →
      Seg μ' CD (cl.map fun x : ℕ => (x : ℤ)) → Sr2lvkpraIn μ' PB CD G D t)
    (h4 : μ (PB + 4) = ((G.Bt + t * D.p3 nb : ℕ) : ℤ)) (h5 : μ (PB + 5) = (G.NF : ℤ))
    (h7 : μ (PB + 7) = (G.NO : ℤ)) (h9 : μ (PB + 9) = ((G.NO + t * D.p0 nb : ℕ) : ℤ))
    (h11 : μ (PB + 11) = (nKr : ℤ)) (h12 : μ (PB + 12) = (t : ℤ))
    (h18 : μ (PB + 18) = (D.p0 nb : ℤ)) (h20 : μ (PB + 20) = (D.p2 nb : ℤ))
    (h21 : μ (PB + 21) = (D.p3 nb : ℤ))
    (hbits : ∀ l < nT, ∀ q < G.Bt + t * D.p3 nb,
      μ (FR + l * (G.Bt + t * D.p3 nb) + q) = ((X l / 2 ^ q % 2 : ℕ) : ℤ))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ cl.length)
    (hCL : 8 * nb ≤ cl.length)
    (hdense : ∀ l < nT, ∀ s < G.NO, (s ∈ SO l ↔ s ∈ G.SO (X l)))
    (hrow : ∀ l < nT, ∀ (μ' : ℕ → ℤ) (OUT : ℕ),
      (∀ s < t, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
        μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
            (X l / 2 ^ (G.NF + G.NO + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) →
      ∀ x < t * D.p0 nb, μ' (OUT + x) = sr2lkrlMem (SO l) (G.NO + x))
    (hW : W = nKr + t * D.p2 nb) (hWt : Wt = G.Bt + 1) (hSOT : SOT = T0 + nT * G.NF)
    (hLB : LB = T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb)) (hSIGT : SIGT = LB + W)
    (hCD : CD = SIGT + nT * nT * nb) (hDD : DD = CD + cl.length)
    (hPT : PT = DD + sr2lvkpraLen nb) (hPOW : POW = PT + Wt * Wt)
    (hrP : PB + (32 + 16 * nb) ≤ T0 ∨ POW + W ≤ PB)
    (hrF : FR + nT * (G.Bt + t * D.p3 nb) ≤ T0 ∨ POW + W ≤ FR)
    (hsp : POW + W + D.p0 nb ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspF : FR + nT * (G.Bt + t * D.p3 nb) ≤ lim.space)
    (hnT1 : 1 ≤ nT) (hnn : nT * nT ≤ lim.space) (hnTW : nT ≤ 2 ^ W)
    (hKm : Km ≤ lim.space) (ht : t ≤ lim.space) (hnc : G.nc ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hR2 : D.p2 nb ≤ lim.space) (hR3 : D.p3 nb ≤ lim.space)
    (hncl : ∀ g < nb, D.ncl g ≤ lim.space) (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hw : ∀ x ∈ cl, (x : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤ lim.word)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word)
    (hwB : ((2 ^ W : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (T0 : ℤ), (LB : ℤ), (SIGT : ℤ), (CD : ℤ), (DD : ℤ),
      (PT : ℤ), (POW : ℤ), (W : ℤ), (Wt : ℤ), (nT : ℤ), (SOT : ℤ)] μ
      (sr2lvkpgcT cl.length nb G.Bt G.nc t Ym Am Lm Km W G.NF (G.NO + t * D.p0 nb) nT Wt
        (D.p0 nb))
      fun res μ' => res = 0 ∧
        (∀ l < nT, ∀ s < G.NF, μ' (T0 + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s ∧
          μ' (T0 + nT * G.NF + nT * (G.NO + t * D.p0 nb) + l * G.NF + s) =
            sr2lkrlRk (G.SF (X l)) G.NF s) ∧
        (∀ l < nT, ∀ s < G.NO + t * D.p0 nb,
          μ' (T0 + nT * G.NF + l * (G.NO + t * D.p0 nb) + s) = sr2lkrlMem (SO l) s ∧
          μ' (T0 + nT * G.NF + nT * (G.NO + t * D.p0 nb) + nT * G.NF +
              l * (G.NO + t * D.p0 nb) + s) = sr2lkrlRk (SO l) (G.NO + t * D.p0 nb) s) ∧
        (∀ l₁ < nT, ∀ l₂ < nT, ∀ j : Fin nb,
          μ' (SIGT + (l₁ * nT + l₂) * nb + j) = ((G.sigJ (X l₁) (X l₂) j +
            sr2lvkprsP (SO l₁) (SO l₂) G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val
              : ℕ) : ℤ)) ∧
        ∀ a, a < T0 ∨ POW + W ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpgcBody sr2lvkpgcT
  obtain ⟨NO, hNO⟩ : ∃ x, x = G.NO + t * D.p0 nb := ⟨_, rfl⟩
  simp only [← hNO] at h9 hLB ⊢
  have hTTd : sr2lvkdtlTT nT G.NF NO = 2 * (nT * G.NF) + 2 * (nT * NO) := rfl
  rw [hTTd] at hLB
  replace hsp : POW + W ≤ lim.space ∧ POW + W + D.p0 nb ≤ lim.space := ⟨by omega, hsp⟩
  obtain ⟨hsp, hspR⟩ := hsp
  have hLn : sr2lvkdtLen nb ≤ sr2lvkpraLen nb := by unfold sr2lvkpraLen; omega
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  have hWW : Wt ≤ Wt * Wt := Nat.le_mul_of_pos_left _ (by omega)
  have hBsp : G.Bt ≤ lim.space := by omega
  have hNF1 : G.NF ≤ nT * G.NF := Nat.le_mul_of_pos_left _ hnT1
  have hNO1 : NO ≤ nT * NO := Nat.le_mul_of_pos_left _ hnT1
  have hnT2 : nT ≤ nT * nT := Nat.le_mul_of_pos_left _ hnT1
  have hNOd : G.NO ≤ NO := by omega
  have z0 : (PB : ℤ) ≤ lim.space := by exact_mod_cast (show PB ≤ lim.space by omega)
  have z1 : (FR : ℤ) ≤ lim.space := by exact_mod_cast (show FR ≤ lim.space by omega)
  have z2 : (T0 : ℤ) ≤ lim.space := by exact_mod_cast (show T0 ≤ lim.space by omega)
  have z3 : (LB : ℤ) ≤ lim.space := by exact_mod_cast (show LB ≤ lim.space by omega)
  have z4 : (SIGT : ℤ) ≤ lim.space := by exact_mod_cast (show SIGT ≤ lim.space by omega)
  have z5 : (CD : ℤ) ≤ lim.space := by exact_mod_cast (show CD ≤ lim.space by omega)
  have z6 : (DD : ℤ) ≤ lim.space := by exact_mod_cast (show DD ≤ lim.space by omega)
  have z7 : (PT : ℤ) ≤ lim.space := by exact_mod_cast (show PT ≤ lim.space by omega)
  have z8 : (POW : ℤ) ≤ lim.space := by exact_mod_cast (show POW ≤ lim.space by omega)
  have z9 : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
  have z10 : (Wt : ℤ) ≤ lim.space := by exact_mod_cast (show Wt ≤ lim.space by omega)
  have z11 : (nT : ℤ) ≤ lim.space := by exact_mod_cast (show nT ≤ lim.space by omega)
  have z12 : (SOT : ℤ) ≤ lim.space := by exact_mod_cast (show SOT ≤ lim.space by omega)
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  -- 1. setup
  have hSt := sr2lvkpgt_meets (lim := lim) (d := d + 1) (μ := μ) hpSet hpK hpD hpPas hpW
    (by omega) (G := G) (D := D) (t := t) (PB := PB) (CD := CD) (DD := DD) (PT := PT)
    (POW := POW) (W := W) (Wt := Wt) hin hCL hDD hPT hPOW (by omega) hsp hspP hBsp hnc ht hR0
    hncl hw hsw (by linarith) hwB
  light_call hSt with r1 μ1 ⟨-, hC1, hIn1, hDt1, hEx1, hPas1, hPow1, hfr1⟩
  -- 2. tags
  have hk1 : ∀ a, a < T0 ∨ POW + W ≤ a → μ1 a = μ a := fun a ha => hfr1 a (by omega)
  have hTg := sr2lvkpre_meets (lim := lim) (d := d + 1) (μ := μ1) hpTags hpO hpT hpB hpP hpR
    hpS hpDv hpH hpC hpRe hpG hpCp (by omega) (G := G) (D := D) (X := X) (SO := SO) (t := t)
    (nKr := nKr) (nT := nT) (Ym := Ym) (Am := Am) (Lm := Lm) (Km := Km) (CDL := cl.length)
    (Wt := Wt) (PB := PB) (DD := DD) (CD := CD) (FR := FR) (PT := PT) (ST := Wt) (POW := POW)
    (T0 := T0) hDt1 hIn1.cat
    (by rw [hk1 _ (by omega)]; exact h4) (by rw [hk1 _ (by omega)]; exact h5)
    (by rw [hk1 _ (by omega)]; exact h7) (by rw [hk1 _ (by omega), ← hNO]; exact h9)
    (by rw [hk1 _ (by omega)]; exact h11) (by rw [hk1 _ (by omega)]; exact h12)
    (by rw [hk1 _ (by omega)]; exact h18) (by rw [hk1 _ (by omega)]; exact h20)
    (by rw [hk1 _ (by omega)]; exact h21)
    (fun l hl q hq => by
      have := sr2lvkdtl_mul (G.Bt + t * D.p3 nb) hl
      rw [hk1 _ (by omega)]; exact hbits l hl q hq)
    hPas1 (by omega) (by omega) (fun b hb => hPow1 b (by omega)) (by rw [← hW]; exact hnTW)
    hT hbd htsz hCL hdense hrow
    (by right; rw [← hNO, ← hW, hTTd]; omega) (by rw [← hNO, ← hW, hTTd]; omega)
    (by right; rw [← hNO, ← hW, hTTd]; omega) (by rw [← hNO, ← hW, hTTd]; omega)
    (by right; rw [← hNO, ← hW, hTTd]; omega) (by right; rw [← hNO, ← hW, hTTd]; omega)
    (by rw [← hNO, ← hW, hTTd]; omega) (by omega) hspP (by omega) hspF (by omega)
    (by rw [← hW]; omega) (by omega) hKm ht hR0 hR2 hR3 hPP hword hwY hwA (by rw [← hW]; exact hwB)
  simp only [← hNO, ← hW, hTTd, ← hLB] at hTg
  light_call hTg with r2 μ2 ⟨-, hTF, hTO, hfr2⟩
  -- 3. signatures
  have hk2 : ∀ a, a < T0 ∨ LB + W ≤ a → μ2 a = μ1 a := fun a ha =>
    hfr2 a (by omega) (by omega)
  have hSg := sr2lvkprl_meets (lim := lim) (d := d + 1) (μ := μ2) hpSigs hpPr hpN hpSm
    (by omega) (G := G) (D := D) (t := t) (X := X) (S := SO) (PB := DD) (SFT := T0) (SOT := SOT)
    (SIGT := SIGT) (nT := nT)
    (hDt1.congr fun a h1 h2 => hk2 a (by omega))
    (hEx1.congr fun a h1 h2 => hk2 a (by omega))
    (fun l hl s hs => (hTF l hl s hs).1)
    (fun l hl s hs => by rw [hSOT, ← hNO]; exact (hTO l hl s (by omega)).1)
    hdense
    (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
    (by unfold Sr2lvkdtDisj; rw [← hNO]; omega)
    (by omega) (by rw [← hNO]; omega) (by omega) (by omega) hnn (by rw [← hNO]; omega) ht hR0
    (by linarith)
  light_call hSg with r3 μ3 ⟨-, hS1, hfr3⟩
  refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost]; omega)
  dsimp only
  refine ⟨by simp, fun l hl s hs => ?_, fun l hl s hs => ?_, hS1, fun a ha => ?_⟩
  · have := sr2lvkdtl_mul G.NF hl
    rw [hfr3 _ (by omega), hfr3 _ (by omega)]
    exact hTF l hl s hs
  · have := sr2lvkdtl_mul NO hl
    rw [hfr3 _ (by omega), hfr3 _ (by omega)]
    exact hTO l hl s hs
  · rw [hfr3 a (by omega), hfr2 a (by omega) (by omega), hfr1 a (by omega)]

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
# Projected visible kind RAM: the G procedure (`ModSr2LayVisKindProjRamGp`)

Prefix `sr2lvkpgp`. `sr2lvkpgpBody nb CDL iP2 iCore`, args `[PB, FR, PG]`. Reads the projected
param block at `PB`, the tag digits at `FR` (`FR + l·Bt + q` = bit `q` of tag `l`), and writes
the bit geometry `Sr2lkrlParAt` at `PG`:
`PG | header 11 | T0 = PG + 11: SFT, SOT, RFT, ROT (sr2lvkdtlTT) | LB (W) | SIGT (nT²·nb) |
CD (CDL) | DD (sr2lvkpraLen nb) | PT (Wt²) | POW (W) | END`.
Returns `END` (`sr2lvkpgp_meets`), generic over the dense part `G`, the cell data `D` and the
full omitted sets `SO`. The geometry is `sr2lvkpgpG G NO FO X SO`, the pair values
`sr2lvkpgpSig`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stored geometry. -/
def sr2lvkpgpG {nb : ℕ} (G : Sr2lvkdGeo nb) (NO FO : ℕ) (X : ℕ → ℕ) (SO : ℕ → Finset ℕ) :
    Sr2lvgPar :=
  ⟨G.nK, G.NF, G.FF, NO, FO, fun l => G.SF (X l), SO⟩

/-- The stored pair values. -/
def sr2lvkpgpSig {nb : ℕ} (G : Sr2lvkdGeo nb) (D : Sr2lvkprbD) (t : ℕ) (X : ℕ → ℕ)
    (SO : ℕ → Finset ℕ) (l₁ l₂ : ℕ) : List ℕ :=
  List.ofFn fun j : Fin nb => G.sigJ (X l₁) (X l₂) j +
    sr2lvkprsP (SO l₁) (SO l₂) G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val

/-- The extent of the block. -/
def sr2lvkpgpLen (nb nT NF NO W CDL Wt : ℕ) : ℕ :=
  11 + sr2lvkdtlTT nT NF NO + W + nT * nT * nb + CDL + sr2lvkpraLen nb + Wt * Wt + W

/-- The explicit table addresses. -/
def Sr2lvkpgpTabs (μ : ℕ → ℤ) (PG nT NF NO W : ℕ) : Prop :=
  μ (PG + 5) = ((PG + 11 : ℕ) : ℤ) ∧ μ (PG + 6) = ((PG + 11 + nT * NF : ℕ) : ℤ) ∧
    μ (PG + 7) = ((PG + 11 + nT * NF + nT * NO : ℕ) : ℤ) ∧
    μ (PG + 8) = ((PG + 11 + nT * NF + nT * NO + nT * NF : ℕ) : ℤ) ∧
    μ (PG + 9) = ((PG + 11 + sr2lvkdtlTT nT NF NO + W : ℕ) : ℤ)

/-- **The stored geometry** from the header and the tables. -/
theorem sr2lvkpgp_at {nb : ℕ} {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {X : ℕ → ℕ}
    {SO : ℕ → Finset ℕ} {t nT NO FO PG T0 SIGT : ℕ} (hnT : nT = 2 ^ G.nK)
    (h0 : μ PG = (G.nK : ℤ)) (h1 : μ (PG + 1) = (G.NF : ℤ)) (h2 : μ (PG + 2) = (G.FF : ℤ))
    (h3 : μ (PG + 3) = (NO : ℤ)) (h4 : μ (PG + 4) = (FO : ℤ))
    (h5 : μ (PG + 5) = (T0 : ℤ)) (h6 : μ (PG + 6) = ((T0 + nT * G.NF : ℕ) : ℤ))
    (h7 : μ (PG + 7) = ((T0 + nT * G.NF + nT * NO : ℕ) : ℤ))
    (h8 : μ (PG + 8) = ((T0 + nT * G.NF + nT * NO + nT * G.NF : ℕ) : ℤ))
    (h9 : μ (PG + 9) = (SIGT : ℤ)) (h10 : μ (PG + 10) = (nb : ℤ))
    (hF : ∀ l < nT, ∀ s < G.NF, μ (T0 + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s ∧
      μ (T0 + nT * G.NF + nT * NO + l * G.NF + s) = sr2lkrlRk (G.SF (X l)) G.NF s)
    (hO : ∀ l < nT, ∀ s < NO, μ (T0 + nT * G.NF + l * NO + s) = sr2lkrlMem (SO l) s ∧
      μ (T0 + nT * G.NF + nT * NO + nT * G.NF + l * NO + s) = sr2lkrlRk (SO l) NO s)
    (hS : ∀ l₁ < nT, ∀ l₂ < nT, ∀ j : Fin nb,
      μ (SIGT + (l₁ * nT + l₂) * nb + j) = ((G.sigJ (X l₁) (X l₂) j +
        sr2lvkprsP (SO l₁) (SO l₂) G.NO (D.p0 nb) t D.p0 (fun g => D.ncl g * D.Lc g) j.val
          : ℕ) : ℤ)) :
    Sr2lkrlParAt μ PG (sr2lvkpgpG G NO FO X SO) (sr2lvkpgpSig G D t X SO) nb := by
  subst hnT
  refine ⟨T0, T0 + 2 ^ G.nK * G.NF, T0 + 2 ^ G.nK * G.NF + 2 ^ G.nK * NO,
    T0 + 2 ^ G.nK * G.NF + 2 ^ G.nK * NO + 2 ^ G.nK * G.NF, SIGT,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun l hl s hs => hF l hl s hs,
    fun l hl s hs => hO l hl s hs, fun l₁ hl₁ l₂ hl₂ => ⟨by simp [sr2lvkpgpSig], fun r hr => ?_⟩⟩
  have hr' : r < nb := by simpa [sr2lvkpgpSig] using hr
  have e := hS l₁ hl₁ l₂ hl₂ ⟨r, hr'⟩
  simp only [sr2lvkpgpG, sr2lvkpgpSig, List.getElem_ofFn]
  exact e

/-- The G procedure. Locals: `0 PB, 1 FR, 2 PG, 3 nK, 4 NF, 5 FF, 6 NO, 7 FO, 8 nT, 9 Wt, 10 W,
11 T0, 12 SOT, 13 LB, 14 SIGT, 15 CD, 16 DD, 17 PT, 18 POW, 19 junk`. -/
def sr2lvkpgpBody (nb CDL iP2 iCore : ℕ) : Stmt :=
  .set 3 (.load (v 0 +' k 3)) ;;
  (.set 4 (.load (v 0 +' k 5)) ;;
  (.set 5 (.load (v 0 +' k 6)) ;;
  (.set 6 (.load (v 0 +' k 9)) ;;
  (.set 7 (.load (v 0 +' k 10)) ;;
  (.call iP2 [v 3] 8 ;;
  (.set 9 (.load (v 0 +' k 5) +' .load (v 0 +' k 7) +' k 1) ;;
  (.set 10 (.load (v 0 +' k 11) +' .load (v 0 +' k 12) *' .load (v 0 +' k 20)) ;;
  (.set 11 (v 2 +' k 11) ;;
  (.set 12 (v 11 +' v 8 *' v 4) ;;
  (.set 13 (v 12 +' v 8 *' v 6 +' v 8 *' v 4 +' v 8 *' v 6) ;;
  (.set 14 (v 13 +' v 10) ;;
  (.set 15 (v 14 +' v 8 *' v 8 *' k nb) ;;
  (.set 16 (v 15 +' k CDL) ;;
  (.set 17 (v 16 +' k (sr2lvkpraLen nb)) ;;
  (.set 18 (v 17 +' v 9 *' v 9) ;;
  (.call iCore [v 0, v 1, v 11, v 13, v 14, v 15, v 16, v 17, v 18, v 10, v 9, v 8, v 12] 19 ;;
  (.store (v 2) (v 3) ;;
  (.store (v 2 +' k 1) (v 4) ;;
  (.store (v 2 +' k 2) (v 5) ;;
  (.store (v 2 +' k 3) (v 6) ;;
  (.store (v 2 +' k 4) (v 7) ;;
  (.store (v 2 +' k 5) (v 11) ;;
  (.store (v 2 +' k 6) (v 12) ;;
  (.store (v 2 +' k 7) (v 12 +' v 8 *' v 6) ;;
  (.store (v 2 +' k 8) (v 12 +' v 8 *' v 6 +' v 8 *' v 4) ;;
  (.store (v 2 +' k 9) (v 14) ;;
  (.store (v 2 +' k 10) (k nb) ;;
  .set 0 (v 18 +' v 10))))))))))))))))))))))))))))

/-- Time of the G procedure. -/
def sr2lvkpgpT (nK CDL nb Gbt nc t Ym Am Lm Km W NF NO nT Wt R0 : ℕ) : ℕ :=
  30 * nK + sr2lvkpgcT CDL nb Gbt nc t Ym Am Lm Km W NF NO nT Wt R0 + 300

set_option maxHeartbeats 16000000 in
/-- **The G procedure meets** its contract. -/
theorem sr2lvkpgp_meets {lim : Limits} {P : Program}
    {p d nb iP2 iCore iSet iConst iDd iPas iPow iTags iOne iTag iBits iPtag iRank iSec iDiv iHor
      iCell iRep iGrp iCpy iSigs iPair iCnt iSum : ℕ} {cl : List ℕ}
    (hp : P[p]? = some (sr2lvkpgpBody nb cl.length iP2 iCore))
    (hpP2 : P[iP2]? = some paPow2Body)
    (hpCore : P[iCore]? = some (sr2lvkpgcBody iSet iTags iSigs))
    (hpSet : P[iSet]? = some (sr2lvkpgtBody iConst iDd iPas iPow))
    (hpK : P[iConst]? = some (sr2lkrcBody cl)) (hpD : P[iDd]? = some (sr2lvkpraBody nb))
    (hpPas : P[iPas]? = some sr2lvkdptBody) (hpW : P[iPow]? = some sr2lkrePowBody)
    (hpTags : P[iTags]? = some (sr2lvkpreBody iOne))
    (hpO : P[iOne]? = some (sr2lvkpreOneBody iTag iBits iPtag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpB : P[iBits]? = some sr2lkreBitsBody)
    (hpP : P[iPtag]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpDv : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpRe : P[iRep]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy))
    (hpCp : P[iCpy]? = some sr2lvkprbCpyBody)
    (hpSigs : P[iSigs]? = some (sr2lvkdslBody iPair))
    (hpPr : P[iPair]? = some (sr2lvkprsPairBody nb iCnt iSum))
    (hpN : P[iCnt]? = some sr2lvkdctBody) (hpSm : P[iSum]? = some (sr2lvkprsSumBody iCnt))
    (hd : d + 6 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {X : ℕ → ℕ} {SO : ℕ → Finset ℕ}
    {t nKr nT FO Ym Am Lm Km PB FR PG : ℕ}
    (hin : ∀ μ' : ℕ → ℤ, (∀ a, PB ≤ a → a < PB + (32 + 16 * nb) → μ' a = μ a) →
      Seg μ' (PG + 11 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) +
        nT * nT * nb) (cl.map fun x : ℕ => (x : ℤ)) →
      Sr2lvkpraIn μ' PB (PG + 11 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) +
        (nKr + t * D.p2 nb) + nT * nT * nb) G D t)
    (h3 : μ (PB + 3) = (G.nK : ℤ))
    (h4 : μ (PB + 4) = ((G.Bt + t * D.p3 nb : ℕ) : ℤ)) (h5 : μ (PB + 5) = (G.NF : ℤ))
    (h6 : μ (PB + 6) = (G.FF : ℤ))
    (h7 : μ (PB + 7) = (G.NO : ℤ)) (h9 : μ (PB + 9) = ((G.NO + t * D.p0 nb : ℕ) : ℤ))
    (h10 : μ (PB + 10) = (FO : ℤ))
    (h11 : μ (PB + 11) = (nKr : ℤ)) (h12 : μ (PB + 12) = (t : ℤ))
    (h18 : μ (PB + 18) = (D.p0 nb : ℤ)) (h20 : μ (PB + 20) = (D.p2 nb : ℤ))
    (h21 : μ (PB + 21) = (D.p3 nb : ℤ))
    (hnT : nT = 2 ^ G.nK)
    (hbits : ∀ l < nT, ∀ q < G.Bt + t * D.p3 nb,
      μ (FR + l * (G.Bt + t * D.p3 nb) + q) = ((X l / 2 ^ q % 2 : ℕ) : ℤ))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ cl.length)
    (hCL : 8 * nb ≤ cl.length)
    (hdense : ∀ l < nT, ∀ s < G.NO, (s ∈ SO l ↔ s ∈ G.SO (X l)))
    (hrow : ∀ l < nT, ∀ (μ' : ℕ → ℤ) (OUT : ℕ),
      (∀ s < t, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
        μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
            (X l / 2 ^ (G.NF + G.NO + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) →
      ∀ x < t * D.p0 nb, μ' (OUT + x) = sr2lkrlMem (SO l) (G.NO + x))
    (hrP : PB + (32 + 16 * nb) ≤ PG ∨
      PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb) (nKr + t * D.p2 nb) cl.length
        (G.Bt + 1) ≤ PB)
    (hrF : FR + nT * (G.Bt + t * D.p3 nb) ≤ PG ∨
      PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb) (nKr + t * D.p2 nb) cl.length
        (G.Bt + 1) ≤ FR)
    (hsp : PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb) (nKr + t * D.p2 nb) cl.length
        (G.Bt + 1) + D.p0 nb ≤ lim.space)
    (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspF : FR + nT * (G.Bt + t * D.p3 nb) ≤ lim.space)
    (hnn : nT * nT ≤ lim.space) (hnTW : nT ≤ 2 ^ (nKr + t * D.p2 nb))
    (hFO : FO ≤ lim.space)
    (hKm : Km ≤ lim.space) (ht : t ≤ lim.space) (hnc : G.nc ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hR2 : D.p2 nb ≤ lim.space) (hR3 : D.p3 nb ≤ lim.space)
    (hncl : ∀ g < nb, D.ncl g ≤ lim.space) (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hw : ∀ x ∈ cl, (x : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) + 2 * 2 ^ (G.Bt + 1) + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤
      lim.word)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word)
    (hwB : ((2 ^ (nKr + t * D.p2 nb) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hwK : ((2 ^ G.nK + G.nK + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (PG : ℤ)] μ
      (sr2lvkpgpT G.nK cl.length nb G.Bt G.nc t Ym Am Lm Km (nKr + t * D.p2 nb) G.NF
        (G.NO + t * D.p0 nb) nT (G.Bt + 1) (D.p0 nb))
      fun res μ' => res = ((PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb)
          (nKr + t * D.p2 nb) cl.length (G.Bt + 1) : ℕ) : ℤ) ∧
        Sr2lkrlParLoc μ' PG (PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb)
          (nKr + t * D.p2 nb) cl.length (G.Bt + 1))
          (sr2lvkpgpG G (G.NO + t * D.p0 nb) FO X SO) (sr2lvkpgpSig G D t X SO) nb ∧
        (∀ a, a < PG ∨ PG + sr2lvkpgpLen nb nT G.NF (G.NO + t * D.p0 nb)
          (nKr + t * D.p2 nb) cl.length (G.Bt + 1) ≤ a → μ' a = μ a) ∧
        Sr2lvkpgpTabs μ' PG nT G.NF (G.NO + t * D.p0 nb) (nKr + t * D.p2 nb) := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpgpBody sr2lvkpgpT
  obtain ⟨NO, hNO⟩ : ∃ x, x = G.NO + t * D.p0 nb := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x, x = nKr + t * D.p2 nb := ⟨_, rfl⟩
  obtain ⟨CDL, hCDL⟩ : ∃ x, x = cl.length := ⟨_, rfl⟩
  obtain ⟨Wt, hWt⟩ : ∃ x, x = G.Bt + 1 := ⟨_, rfl⟩
  simp only [← hNO] at hin h9 hrP hrF hsp ⊢
  simp only [← hW] at hin hrP hrF hsp hnTW hwB ⊢
  simp only [← hCDL] at hrP hrF hsp htsz hCL ⊢
  simp only [← hWt] at hrP hrF hsp hword ⊢
  have hLen : sr2lvkpgpLen nb nT G.NF NO W CDL Wt =
      11 + (2 * (nT * G.NF) + 2 * (nT * NO)) + W + nT * nT * nb + CDL + sr2lvkpraLen nb +
        Wt * Wt + W := rfl
  rw [hLen] at hrP hrF hsp ⊢
  have hTTd : sr2lvkdtlTT nT G.NF NO = 2 * (nT * G.NF) + 2 * (nT * NO) := rfl
  rw [hTTd] at hin
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hnT1 : 1 ≤ nT := by rw [hnT]; exact Nat.one_le_two_pow
  have hnK : G.nK < nT := by rw [hnT]; exact Nat.lt_two_pow_self
  have hFF : G.FF ≤ G.NF := Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
  have hNF1 : G.NF ≤ nT * G.NF := Nat.le_mul_of_pos_left _ hnT1
  have hNO1 : NO ≤ nT * NO := Nat.le_mul_of_pos_left _ hnT1
  have hnT2 : nT ≤ nT * nT := Nat.le_mul_of_pos_left _ hnT1
  have hWW : Wt ≤ Wt * Wt := Nat.le_mul_of_pos_left _ (by omega)
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  obtain ⟨T0, hT0⟩ : ∃ x, x = PG + 11 := ⟨_, rfl⟩
  obtain ⟨SOT, hSOT⟩ : ∃ x, x = T0 + nT * G.NF := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ x, x = T0 + (2 * (nT * G.NF) + 2 * (nT * NO)) := ⟨_, rfl⟩
  obtain ⟨SIGT, hSIGT⟩ : ∃ x, x = LB + W := ⟨_, rfl⟩
  obtain ⟨CD, hCD⟩ : ∃ x, x = SIGT + nT * nT * nb := ⟨_, rfl⟩
  obtain ⟨DD, hDD⟩ : ∃ x, x = CD + CDL := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ x, x = DD + sr2lvkpraLen nb := ⟨_, rfl⟩
  obtain ⟨POW, hPOW⟩ : ∃ x, x = PT + Wt * Wt := ⟨_, rfl⟩
  have hCDe : PG + 11 + (2 * (nT * G.NF) + 2 * (nT * NO)) + W + nT * nT * nb = CD := by omega
  rw [hCDe] at hin
  have hPBz : ((PB + (32 + 16 * nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  push_cast at hPBz
  have zE : ((POW + W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show POW + W ≤ lim.space by omega)
  have zPG : (PG : ℤ) + 11 ≤ lim.space := by
    exact_mod_cast (show PG + 11 ≤ lim.space by omega)
  have zT0 : (T0 : ℤ) = PG + 11 := by rw [hT0]; push_cast; ring
  have zSOT : (SOT : ℤ) = T0 + (nT : ℤ) * G.NF := by rw [hSOT]; push_cast; ring
  have zLB : (LB : ℤ) = SOT + (nT : ℤ) * NO + (nT : ℤ) * G.NF + (nT : ℤ) * NO := by
    rw [hLB, hSOT]; push_cast; ring
  have zSIGT : (SIGT : ℤ) = LB + W := by rw [hSIGT]; push_cast; ring
  have zCD : (CD : ℤ) = SIGT + (nT : ℤ) * nT * nb := by rw [hCD]; push_cast; ring
  have zDD : (DD : ℤ) = CD + CDL := by rw [hDD]; push_cast; ring
  have zPT : (PT : ℤ) = DD + (sr2lvkpraLen nb : ℕ) := by rw [hPT]; push_cast; ring
  have zPOW : (POW : ℤ) = PT + (Wt : ℤ) * Wt := by rw [hPOW]; push_cast; ring
  have zW : (W : ℤ) = nKr + t * D.p2 nb := by rw [hW]; push_cast; ring
  have zWt : (Wt : ℤ) = G.NF + G.NO + 1 := by rw [hWt, hBt]; push_cast; ring
  have b1 : (nKr : ℤ) + t * D.p2 nb ≤ lim.space := by rw [← zW]; push_cast at zE; linarith
  have b2 : (G.nK : ℤ) ≤ lim.space := by exact_mod_cast (show G.nK ≤ lim.space by omega)
  have b3 : (G.NF : ℤ) ≤ lim.space := by exact_mod_cast (show G.NF ≤ lim.space by omega)
  have b4 : (G.FF : ℤ) ≤ lim.space := by exact_mod_cast (show G.FF ≤ lim.space by omega)
  have b5 : (NO : ℤ) ≤ lim.space := by exact_mod_cast (show NO ≤ lim.space by omega)
  have b6 : (FO : ℤ) ≤ lim.space := by exact_mod_cast hFO
  have b7 : (nT : ℤ) ≤ lim.space := by exact_mod_cast (show nT ≤ lim.space by omega)
  have b8 : (G.NF : ℤ) + G.NO + 1 ≤ lim.space := by
    exact_mod_cast (show G.NF + G.NO + 1 ≤ lim.space by omega)
  have b9 : (T0 : ℤ) ≤ lim.space := by exact_mod_cast (show T0 ≤ lim.space by omega)
  have b10 : (SOT : ℤ) ≤ lim.space := by exact_mod_cast (show SOT ≤ lim.space by omega)
  have b11 : (LB : ℤ) ≤ lim.space := by exact_mod_cast (show LB ≤ lim.space by omega)
  have b12 : (SIGT : ℤ) ≤ lim.space := by exact_mod_cast (show SIGT ≤ lim.space by omega)
  have b13 : (CD : ℤ) ≤ lim.space := by exact_mod_cast (show CD ≤ lim.space by omega)
  have b14 : (DD : ℤ) ≤ lim.space := by exact_mod_cast (show DD ≤ lim.space by omega)
  have b15 : (PT : ℤ) ≤ lim.space := by exact_mod_cast (show PT ≤ lim.space by omega)
  have b16 : (POW : ℤ) ≤ lim.space := by exact_mod_cast (show POW ≤ lim.space by omega)
  have b17 : ((POW + W : ℕ) : ℤ) ≤ lim.space := zE
  have b18 : (SOT : ℤ) + (nT : ℤ) * NO ≤ lim.space := by
    exact_mod_cast (show SOT + nT * NO ≤ lim.space by omega)
  have b19 : (SOT : ℤ) + (nT : ℤ) * NO + (nT : ℤ) * G.NF ≤ lim.space := by
    exact_mod_cast (show SOT + nT * NO + nT * G.NF ≤ lim.space by omega)
  push_cast at b17
  have l3 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 3) (by push_cast; ring) h3
  have l5 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 5) (by push_cast; ring) h5
  have l6 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 6) (by push_cast; ring) h6
  have l7 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 7) (by push_cast; ring) h7
  have l9 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 9) (by push_cast; ring) h9
  have l10 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 10) (by push_cast; ring) h10
  have l11 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 11) (by push_cast; ring) h11
  have l12 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 12) (by push_cast; ring) h12
  have l20 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 20) (by push_cast; ring) h20
  ram_light_begin
  ram_light_set (G.nK : ℤ) using l3
  ram_light_set (G.NF : ℤ) using l5
  ram_light_set (G.FF : ℤ) using l6
  ram_light_set (NO : ℤ) using l9
  ram_light_set (FO : ℤ) using l10
  have hP2 := paPow2_meets (lim := lim) (d := d + 1) (p := iP2) (P := P) hpP2 μ (e := G.nK) hwK
  ram_light_call hP2 with r0 μ0 ⟨rfl, hm0⟩
  subst μ0
  rw [← hnT]
  ram_light_set (Wt : ℤ) using l5, l7, zWt
  ram_light_set (W : ℤ) using l11, l12, l20, zW
  ram_light_set (T0 : ℤ) using zT0
  ram_light_set (SOT : ℤ) using zSOT
  ram_light_set (LB : ℤ) using zLB
  ram_light_set (SIGT : ℤ) using zSIGT
  ram_light_set (CD : ℤ) using zCD
  ram_light_set (DD : ℤ) using zDD
  ram_light_set (PT : ℤ) using zPT
  ram_light_set (POW : ℤ) using zPOW
  -- the core
  have hCo := sr2lvkpgc_meets (lim := lim) (d := d + 1) (μ := μ) hpCore hpSet hpK hpD hpPas hpW
    hpTags hpO hpT hpB hpP hpR hpS hpDv hpH hpC hpRe hpG hpCp hpSigs hpPr hpN hpSm (by omega)
    (G := G) (D := D) (X := X) (SO := SO) (t := t) (nKr := nKr) (nT := nT) (Ym := Ym) (Am := Am)
    (Lm := Lm) (Km := Km) (PB := PB) (FR := FR) (T0 := T0) (LB := LB) (SIGT := SIGT) (CD := CD)
    (DD := DD) (PT := PT) (POW := POW) (W := W) (Wt := Wt) (SOT := SOT)
    hin h4 h5 h7 (by rw [h9, hNO]) h11 h12 h18 h20 h21 hbits hT hbd (by subst hCDL; exact htsz)
    (by subst hCDL; exact hCL) hdense hrow hW hWt hSOT (by rw [hLB, hNO]; rfl)
    hSIGT hCD (by subst hCDL; exact hDD) hPT hPOW (by omega) (by omega) (by omega) hspP hspF hnT1
    hnn hnTW hKm ht hnc hR0 hR2 hR3 hncl hPP hw hword
    hwY hwA hwB
  simp only [← hNO, ← hCDL] at hCo
  ram_light_call hCo with r1 μ1 ⟨-, hCF, hCO, hCS, hfr1⟩
  -- the header
  ram_light_store PG (G.nK : ℤ)
  ram_light_store (PG + 1) (G.NF : ℤ)
  ram_light_store (PG + 2) (G.FF : ℤ)
  ram_light_store (PG + 3) (NO : ℤ)
  ram_light_store (PG + 4) (FO : ℤ)
  ram_light_store (PG + 5) (T0 : ℤ)
  ram_light_store (PG + 6) (SOT : ℤ)
  ram_light_store (PG + 7) ((SOT : ℤ) + nT * NO) using b18
  ram_light_store (PG + 8) ((SOT : ℤ) + nT * NO + nT * G.NF) using b19
  ram_light_store (PG + 9) (SIGT : ℤ)
  ram_light_store (PG + 10) (nb : ℤ)
  ram_light_set ((POW : ℤ) + W)
  dsimp only
  generalize hMd : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ1 PG (G.nK : ℤ)) (PG + 1) (G.NF : ℤ)) (PG + 2) (G.FF : ℤ))
    (PG + 3) (NO : ℤ)) (PG + 4) (FO : ℤ)) (PG + 5) (T0 : ℤ)) (PG + 6) (SOT : ℤ))
    (PG + 7) ((SOT : ℤ) + nT * NO)) (PG + 8) ((SOT : ℤ) + nT * NO + nT * G.NF)) (PG + 9) (SIGT : ℤ))
    (PG + 10) (nb : ℤ) = M
  have hMU : ∀ a, a < PG ∨ PG + 11 ≤ a → M a = μ1 a := fun a ha => by
    rw [← hMd]; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  have hMv : M PG = G.nK ∧ M (PG + 1) = G.NF ∧ M (PG + 2) = G.FF ∧ M (PG + 3) = NO ∧
      M (PG + 4) = FO ∧ M (PG + 5) = T0 ∧ M (PG + 6) = SOT ∧ M (PG + 7) = (SOT : ℤ) + nT * NO ∧
      M (PG + 8) = (SOT : ℤ) + nT * NO + nT * G.NF ∧ M (PG + 9) = SIGT ∧ M (PG + 10) = nb := by
    rw [← hMd]; simp [Function.update_apply]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hMv
  have hLE : PG + 11 + (2 * (nT * G.NF) + 2 * (nT * NO)) + W + nT * nT * nb ≤
      PG + (11 + (2 * (nT * G.NF) + 2 * (nT * NO)) + W + nT * nT * nb + CDL + sr2lvkpraLen nb +
        Wt * Wt + W) := by omega
  refine ⟨?_, fun μ'' hk => ?_, fun a ha => ?_, ?_⟩
  · simp only [frame, setLocal]
    simp
    rw [hPOW, hPT, hDD, hCD, hSIGT, hLB, hT0]; push_cast; ring
  · have hk' : ∀ a, PG + 11 ≤ a → a < SIGT + nT * nT * nb → μ'' a = μ1 a := fun a h1 h2 => by
      rw [hk a (by omega) (by omega), hMU a (by omega)]
    have hh : ∀ i, i < 11 → μ'' (PG + i) = M (PG + i) := fun i hi => hk _ (by omega) (by omega)
    refine sr2lvkpgp_at (T0 := T0) (SIGT := SIGT) hnT ((hk _ le_rfl (by omega)).trans m0)
      ((hh 1 (by omega)).trans m1) ((hh 2 (by omega)).trans m2) ((hh 3 (by omega)).trans m3)
      ((hh 4 (by omega)).trans m4) ((hh 5 (by omega)).trans m5)
      ((hh 6 (by omega)).trans (by rw [m6, hSOT]))
      ((hh 7 (by omega)).trans (by rw [m7, hSOT]; push_cast; ring))
      ((hh 8 (by omega)).trans (by rw [m8, hSOT]; push_cast; ring))
      ((hh 9 (by omega)).trans m9) ((hh 10 (by omega)).trans m10)
      (fun l hl s hs => ?_) (fun l hl s hs => ?_) (fun l₁ hl₁ l₂ hl₂ j => ?_)
    · have := sr2lvkdtl_mul G.NF hl
      exact ⟨(hk' _ (by omega) (by omega)).trans (hCF l hl s hs).1,
        (hk' _ (by omega) (by omega)).trans (hCF l hl s hs).2⟩
    · have := sr2lvkdtl_mul NO hl
      exact ⟨(hk' _ (by omega) (by omega)).trans (hCO l hl s hs).1,
        (hk' _ (by omega) (by omega)).trans (hCO l hl s hs).2⟩
    · have h1 := sr2lvkdtl_mul nT hl₁
      have h2 : l₁ * nT + l₂ < nT * nT := by omega
      have h3 := sr2lvkdtl_mul nb h2
      have := j.isLt
      exact (hk' _ (by omega) (by omega)).trans (hCS l₁ hl₁ l₂ hl₂ j)
  · rw [hMU a (by omega), hfr1 a (by omega)]
  · unfold Sr2lvkpgpTabs
    refine ⟨by rw [m5, hT0], by rw [m6, hSOT, hT0], by rw [m7, hSOT, hT0]; push_cast; ring,
      by rw [m8, hSOT, hT0]; push_cast; ring, ?_⟩
    rw [m9, hSIGT, hLB, hT0]; unfold sr2lvkdtlTT; push_cast; ring
  ram_time? []

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM: bridges for the G procedure (`ModSr2LayVisKindProjRamGpBr`)

Prefix `sr2lvkpgq`.
* `sr2lvkpgq_dense`: below `Gd.NO` the omitted rows of `sr2lvkpPar` are the dense rows.
* `sr2lvkpgq_sig`: the pair value written by `sr2lvkprs_pair_meets` is `sr2lvkpSigJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lvkpgq_proj_ge (C : Sr2lvkpfCells) {t H : ℕ} {kk : ℕ → ℕ} {NOd l X x : ℕ}
    (hx : x ∈ C.projSO t H kk NOd l X) : NOd ≤ x := by
  simp only [Sr2lvkpfCells.projSO, mem_biUnion, mem_image] at hx
  obtain ⟨q, -, i, -, rfl⟩ := hx
  omega

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- Below `Gd.NO` the omitted rows are dense. -/
theorem sr2lvkpgq_dense (word : ℕ → ℕ) (l s : ℕ) (hs : s < (sr2lvkpGd L W N es).NO) :
    s ∈ (sr2lvkpPar L W η N es word).SO l ↔ s ∈ (sr2lvkpGd L W N es).SO (word l) := by
  simp only [sr2lvkpPar, mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (sr2lvkpgq_proj_ge _ h) (by omega)
  · exact Or.inl

/-- **The pair value is `sr2lvkpSigJ`.** -/
theorem sr2lvkpgq_sig (toff : ℕ → ℕ) (word : ℕ → ℕ) (l₁ l₂ : ℕ) (j : Fin L.nb) :
    (sr2lvkpGd L W N es).sigJ (word l₁) (word l₂) j +
      sr2lvkprsP ((sr2lvkpPar L W η N es word).SO l₁) ((sr2lvkpPar L W η N es word).SO l₂)
        (sr2lvkpGd L W N es).NO ((sr2lvkprjD L W η N es toff).p0 L.nb) (sr2lvkpT L W η N es)
        (sr2lvkprjD L W η N es toff).p0
        (fun g => (sr2lvkprjD L W η N es toff).ncl g * (sr2lvkprjD L W η N es toff).Lc g) j.val =
      sr2lvkpSigJ L W η N es l₁ (word l₁) l₂ (word l₂) j := by
  unfold sr2lvkprsP sr2lvkpSigJ
  rw [sr2lvkpri_sigP L W η N es toff word l₁ l₂ j]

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
# Projected visible kind RAM: the constant cell block (`ModSr2LayVisKindProjRamCd`)

Prefix `sr2lvkpru`. The constant list `sr2lvkpruList L W` (stored by `sr2lkrcBody`): the
descriptor `CD + 8g + (0…6)` = `P, yc, ac, Lc, 2^yc, 2^ac, toff` of every group `g < nb`, then the
0/1 table of every group at `CD + toff g` (`toff = sr2lvkpruOff`). `sr2lvkpru_at` turns
`Seg μ CD list` into the `CD` fields of `Sr2lvkprbAt` for `D = sr2lvkprjD … (sr2lvkpruOff L W)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- Table size of group `g`. -/
noncomputable def sr2lvkpruSz (g : ℕ) : ℕ :=
  2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g * sr2lvkprpX L W 0 g

/-- Table offset of group `g` (relative to `CD`). -/
noncomputable def sr2lvkpruOff (g : ℕ) : ℕ :=
  8 * L.nb + ∑ g' ∈ range g, sr2lvkpruSz L W g'

/-- The group of a table slot. -/
noncomputable def sr2lvkpruG (x : ℕ) : ℕ :=
  #((range L.nb).filter fun g => sr2lvkpruOff L W g ≤ x) - 1

/-- A descriptor entry. -/
noncomputable def sr2lvkpruDesc (g r : ℕ) : ℕ :=
  match r with
  | 0 => if sr2lvkpIsP L W g then 1 else 0
  | 1 => sr2lvkpYc L W g
  | 2 => sr2lvkpAc L W g
  | 3 => sr2lvkprpX L W 0 g
  | 4 => 2 ^ sr2lvkpYc L W g
  | 5 => 2 ^ sr2lvkpAc L W g
  | 6 => sr2lvkpruOff L W g
  | _ => 0

/-- A table entry of group `g` at relative slot `y`. -/
noncomputable def sr2lvkpruTabV (g y : ℕ) : ℕ :=
  if y % sr2lvkprpX L W 0 g ∈ sr2lvkpTab L W g (y / sr2lvkprpX L W 0 g / 2 ^ sr2lvkpAc L W g)
      (y / sr2lvkprpX L W 0 g % 2 ^ sr2lvkpAc L W g) then 1 else 0

/-- The value at slot `x`. -/
noncomputable def sr2lvkpruV (x : ℕ) : ℕ :=
  if x < 8 * L.nb then sr2lvkpruDesc L W (x / 8) (x % 8)
  else sr2lvkpruTabV L W (sr2lvkpruG L W x) (x - sr2lvkpruOff L W (sr2lvkpruG L W x))

/-- The constant list. -/
noncomputable def sr2lvkpruList : List ℕ :=
  (List.range (sr2lvkpruOff L W L.nb)).map (sr2lvkpruV L W)

theorem sr2lvkpru_len : (sr2lvkpruList L W).length = sr2lvkpruOff L W L.nb := by
  simp [sr2lvkpruList]

theorem sr2lvkpru_off_succ (g : ℕ) :
    sr2lvkpruOff L W (g + 1) = sr2lvkpruOff L W g + sr2lvkpruSz L W g := by
  simp only [sr2lvkpruOff, sum_range_succ]; ring

theorem sr2lvkpru_off_mono {a b : ℕ} (h : a ≤ b) : sr2lvkpruOff L W a ≤ sr2lvkpruOff L W b := by
  unfold sr2lvkpruOff
  have := sum_le_sum_of_subset (f := sr2lvkpruSz L W) (range_subset_range.2 h)
  omega

/-- The group of a slot inside group `g`'s table. -/
theorem sr2lvkpru_G {g x : ℕ} (hg : g < L.nb) (h1 : sr2lvkpruOff L W g ≤ x)
    (h2 : x < sr2lvkpruOff L W g + sr2lvkpruSz L W g) : sr2lvkpruG L W x = g := by
  unfold sr2lvkpruG
  have : (range L.nb).filter (fun g' => sr2lvkpruOff L W g' ≤ x) = range (g + 1) := by
    ext g'
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      have := sr2lvkpru_off_mono L W (show g + 1 ≤ g' by omega)
      rw [sr2lvkpru_off_succ] at this
      omega
    · intro h
      exact ⟨by omega, (sr2lvkpru_off_mono L W (show g' ≤ g by omega)).trans h1⟩
  rw [this, card_range]; rfl

theorem sr2lvkpru_off_ge (g : ℕ) : 8 * L.nb ≤ sr2lvkpruOff L W g := by
  unfold sr2lvkpruOff; omega

/-- The value at a descriptor slot. -/
theorem sr2lvkpru_V_desc {g r : ℕ} (hg : g < L.nb) (hr : r < 8) :
    sr2lvkpruV L W (r + g * 8) = sr2lvkpruDesc L W g r := by
  unfold sr2lvkpruV
  rw [if_pos (by omega)]
  congr 1 <;> omega

/-- The value at a table slot. -/
theorem sr2lvkpru_V_tab {g ch st i : ℕ} (hg : g < L.nb) (hch : ch < 2 ^ sr2lvkpYc L W g)
    (hst : st < 2 ^ sr2lvkpAc L W g) (hi : i < sr2lvkprpX L W 0 g) :
    sr2lvkpruV L W (sr2lvkpruOff L W g + (ch * 2 ^ sr2lvkpAc L W g + st) *
        sr2lvkprpX L W 0 g + i) = if i ∈ sr2lvkpTab L W g ch st then 1 else 0 := by
  set A := 2 ^ sr2lvkpAc L W g with hA
  set Lc := sr2lvkprpX L W 0 g with hLc
  have hA0 : 0 < A := by positivity
  have hc : ch * A + st < 2 ^ sr2lvkpYc L W g * A := by
    have := Nat.mul_le_mul_right A (show ch + 1 ≤ 2 ^ sr2lvkpYc L W g by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hy : (ch * A + st) * Lc + i < sr2lvkpruSz L W g := by
    unfold sr2lvkpruSz
    rw [← hA, ← hLc]
    have := Nat.mul_le_mul_right Lc (show ch * A + st + 1 ≤ 2 ^ sr2lvkpYc L W g * A by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hG := sr2lvkpru_G L W hg (x := sr2lvkpruOff L W g + (ch * A + st) * Lc + i) (by omega)
    (by omega)
  unfold sr2lvkpruV
  have := sr2lvkpru_off_ge L W g
  rw [if_neg (by omega), hG, show sr2lvkpruOff L W g + (ch * A + st) * Lc + i -
    sr2lvkpruOff L W g = (ch * A + st) * Lc + i by omega]
  unfold sr2lvkpruTabV
  rw [← hA, ← hLc]
  have hL0 : 0 < Lc := by omega
  have e1 : ((ch * A + st) * Lc + i) % Lc = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have e2 : ((ch * A + st) * Lc + i) / Lc = ch * A + st := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL0, Nat.div_eq_of_lt hi, zero_add]
  have e3 : (ch * A + st) / A = ch := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA0, Nat.div_eq_of_lt hst, zero_add]
  have e4 : (ch * A + st) % A = st := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hst]
  rw [e1, e2, e3, e4]

/-- **The constant block fields.** From `Seg μ CD list`, the `CD` part of `Sr2lvkprbAt`. -/
theorem sr2lvkpru_at (η : ℚ) (N : ℕ) (es : List ℕ) {μ : ℕ → ℤ} {CD : ℕ}
    (h : ∀ x < sr2lvkpruOff L W L.nb, μ (CD + x) = (sr2lvkpruV L W x : ℤ)) :
    let D := sr2lvkprjD L W η N es (sr2lvkpruOff L W)
    (∀ g < L.nb, μ (CD + (0 + g * 8)) = (D.P g : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (1 + g * 8)) = (D.yc g : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (2 + g * 8)) = (D.ac g : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (3 + g * 8)) = (D.Lc g : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (4 + g * 8)) = ((2 ^ D.yc g : ℕ) : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (5 + g * 8)) = ((2 ^ D.ac g : ℕ) : ℤ)) ∧
    (∀ g < L.nb, μ (CD + (6 + g * 8)) = (D.toff g : ℤ)) ∧
    (∀ g < L.nb, ∀ ch < 2 ^ D.yc g, ∀ st < 2 ^ D.ac g, ∀ i < D.Lc g,
      μ (CD + D.toff g + (ch * 2 ^ D.ac g + st) * D.Lc g + i) = D.T g ch st i) := by
  intro D
  have hd : ∀ g < L.nb, ∀ r < 8, μ (CD + (r + g * 8)) = (sr2lvkpruDesc L W g r : ℤ) :=
    fun g hg r hr => by
      have := sr2lvkpru_off_ge L W 0
      have := sr2lvkpru_off_mono L W (Nat.zero_le L.nb)
      rw [h _ (by omega), sr2lvkpru_V_desc L W hg hr]
  refine ⟨fun g hg => (hd g hg 0 (by omega)).trans ?_, fun g hg => hd g hg 1 (by omega),
    fun g hg => hd g hg 2 (by omega), fun g hg => hd g hg 3 (by omega),
    fun g hg => hd g hg 4 (by omega), fun g hg => hd g hg 5 (by omega),
    fun g hg => hd g hg 6 (by omega), fun g hg ch hch st hst i hi => ?_⟩
  · simp only [sr2lvkpruDesc, D, sr2lvkprjD]; try (split_ifs <;> simp)
  · have hsz : (ch * 2 ^ D.ac g + st) * D.Lc g + i < sr2lvkpruSz L W g := by
      unfold sr2lvkpruSz
      have := Nat.mul_le_mul_right (2 ^ D.ac g) (show ch + 1 ≤ 2 ^ D.yc g by omega)
      have := Nat.mul_le_mul_right (D.Lc g)
        (show ch * 2 ^ D.ac g + st + 1 ≤ 2 ^ D.yc g * 2 ^ D.ac g by
          rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this
      change _ < 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g
      omega
    have hlt := sr2lvkpru_off_mono L W (show g + 1 ≤ L.nb by omega)
    rw [sr2lvkpru_off_succ] at hlt
    change μ (CD + sr2lvkpruOff L W g + (ch * 2 ^ D.ac g + st) * D.Lc g + i) = _
    rw [add_assoc, add_assoc, h _ (by omega), ← add_assoc]
    erw [sr2lvkpru_V_tab L W hg hch hst hi]
    simp only [D, sr2lvkprjD, sr2lkrlMem]
    split_ifs <;> simp

/-- Every entry is at most `Off nb + Σ (2^yc + 2^ac)`. -/
noncomputable def sr2lvkpruMax : ℕ :=
  sr2lvkpruOff L W L.nb + ∑ g ∈ range L.nb, (2 ^ sr2lvkpYc L W g + 2 ^ sr2lvkpAc L W g)

theorem sr2lvkpru_le : ∀ x ∈ sr2lvkpruList L W, x ≤ sr2lvkpruMax L W := by
  intro x hx
  simp only [sr2lvkpruList, List.mem_map, List.mem_range] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  unfold sr2lvkpruV
  split_ifs with h
  · have hg : y / 8 < L.nb := by omega
    have hS := single_le_sum (f := fun g => 2 ^ sr2lvkpYc L W g + 2 ^ sr2lvkpAc L W g)
      (fun _ _ => Nat.zero_le _) (mem_range.2 hg)
    have hO := sr2lvkpru_off_mono L W (show y / 8 + 1 ≤ L.nb by omega)
    rw [sr2lvkpru_off_succ] at hO
    have hL : sr2lvkprpX L W 0 (y / 8) ≤ sr2lvkpruSz L W (y / 8) := by
      unfold sr2lvkpruSz
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hy1 : sr2lvkpYc L W (y / 8) < 2 ^ sr2lvkpYc L W (y / 8) := Nat.lt_two_pow_self
    have hy2 : sr2lvkpAc L W (y / 8) < 2 ^ sr2lvkpAc L W (y / 8) := Nat.lt_two_pow_self
    unfold sr2lvkpruMax
    unfold sr2lvkpruDesc
    split <;> (try split_ifs) <;> omega
  · unfold sr2lvkpruTabV sr2lvkpruMax; split_ifs <;> omega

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
# Projected visible kind RAM: the G procedure on an instance (`ModSr2LayVisKindProjRamGi`)

Prefix `sr2lvkpgi`. The generic G procedure `sr2lvkpgp_meets` at the instance data: dense part
`Gd = sr2lvkpGd`, cell data `sr2lvkprjD … (sr2lvkpruOff L W)`, constant list `sr2lvkpruList L W`,
tag words `sr2lvkpWord φ`. From the stored param block `sr2lvkpRamPar` and the digits it writes
`Sr2lkrlParLoc` of the full geometry `sr2lvkpPar … word` with the pair values `sr2lvkpSig`
(`sr2lvkpgi_meets`). The space and word bounds are bundled in `Sr2lvkpgiLim`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The instance cell data. -/
noncomputable abbrev sr2lvkpgiD : Sr2lvkprbD := sr2lvkprjD L W η N es (sr2lvkpruOff L W)

/-- The full omitted width. -/
noncomputable def sr2lvkpgiNO : ℕ :=
  (sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb

/-- The bit-scratch width. -/
noncomputable def sr2lvkpgiW : ℕ :=
  sr2lvkpNKr L W η N es + sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p2 L.nb

/-- Uniform bounds on the cell widths. -/
noncomputable def sr2lvkpgiYm : ℕ := ∑ g ∈ range L.nb, sr2lvkpYc L W g
noncomputable def sr2lvkpgiAm : ℕ := ∑ g ∈ range L.nb, sr2lvkpAc L W g
noncomputable def sr2lvkpgiLm : ℕ := ∑ g ∈ range L.nb, sr2lvkprpX L W 0 g
noncomputable def sr2lvkpgiKm : ℕ := ∑ g ∈ range L.nb, (sr2lvkpgiD L W η N es).ncl g

/-- The extent of the G block. -/
noncomputable def sr2lvkpgiLen : ℕ :=
  sr2lvkpgpLen L.nb (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
    (sr2lvkpgiNO L W η N es) (sr2lvkpgiW L W η N es) (sr2lvkpruList L W).length
    ((sr2lvkpGd L W N es).Bt + 1)

/-- Time of the G procedure on the instance. -/
noncomputable def sr2lvkpgiT : ℕ :=
  sr2lvkpgpT (sr2lvkpGd L W N es).nK (sr2lvkpruList L W).length L.nb (sr2lvkpGd L W N es).Bt
    (sr2lvkpGd L W N es).nc (sr2lvkpT L W η N es) (sr2lvkpgiYm L W) (sr2lvkpgiAm L W)
    (sr2lvkpgiLm L W) (sr2lvkpgiKm L W η N es) (sr2lvkpgiW L W η N es)
    (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) (2 ^ (sr2lvkpGd L W N es).nK)
    ((sr2lvkpGd L W N es).Bt + 1) ((sr2lvkpgiD L W η N es).p0 L.nb)

theorem sr2lvkpgi_p0 : (sr2lvkpgiD L W η N es).p0 L.nb = sr2lvkpRepW L W η N es (sr2lvkprpX L W 0) :=
  sr2lvkprj_p0 L W η N es _ L.nb

theorem sr2lvkpgi_p2 : (sr2lvkpgiD L W η N es).p2 L.nb = sr2lvkpRepW L W η N es (sr2lvkprpX L W 2) :=
  sr2lvkprj_p2 L W η N es _ L.nb

theorem sr2lvkpgi_p3 : (sr2lvkpgiD L W η N es).p3 L.nb = sr2lvkpRepW L W η N es (sr2lvkprpX L W 3) :=
  sr2lvkprj_p3 L W η N es _ L.nb

theorem sr2lvkpgi_bt : sr2lvkpBt L W η N es =
    (sr2lvkpGd L W N es).Bt + sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p3 L.nb := by
  rw [sr2lvkpgi_p3]; rfl

/-- The stored geometry is the full geometry. -/
theorem sr2lvkpgi_par (word : ℕ → ℕ) :
    sr2lvkpgpG (sr2lvkpGd L W N es) (sr2lvkpgiNO L W η N es)
      (sr2lvkpPar L W η N es fun _ => 0).FO word (sr2lvkpPar L W η N es word).SO =
      sr2lvkpPar L W η N es word := by
  unfold sr2lvkpgpG sr2lvkpgiNO
  rw [sr2lvkpgi_p0]
  rfl

/-- The stored pair values are the crossing counts. -/
theorem sr2lvkpgi_sig (word : ℕ → ℕ) :
    sr2lvkpgpSig (sr2lvkpGd L W N es) (sr2lvkpgiD L W η N es) (sr2lvkpT L W η N es) word
      (sr2lvkpPar L W η N es word).SO =
      fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂) := by
  funext l₁ l₂
  unfold sr2lvkpgpSig sr2lvkpSig
  congr 1
  funext j
  exact sr2lvkpgq_sig L W η N es (sr2lvkpruOff L W) word l₁ l₂ j

/-- The tag count fits the bit scratch. -/
theorem sr2lvkpgi_nTW : 2 ^ (sr2lvkpGd L W N es).nK ≤ 2 ^ sr2lvkpgiW L W η N es := by
  apply Nat.pow_le_pow_right (by norm_num)
  unfold sr2lvkpgiW sr2lvkpNKr sr2lvkpChunkBits
  rw [sr2lvkpgi_p2]
  have : sr2lvkprpX L W 2 = sr2lvkpYc L W := rfl
  rw [this]
  omega

end Inst

/-- The space and word bounds of the instance G procedure. -/
structure Sr2lvkpgiLim (lim : Limits) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (PB FR PG : ℕ) : Prop where
  rP : PB + (32 + 16 * L.nb) ≤ PG ∨ PG + sr2lvkpgiLen L W η N es ≤ PB
  rF : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ PG ∨
    PG + sr2lvkpgiLen L W η N es ≤ FR
  sp : PG + sr2lvkpgiLen L W η N es + (sr2lvkpgiD L W η N es).p0 L.nb ≤ lim.space
  spP : PB + (32 + 16 * L.nb) ≤ lim.space
  spF : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ lim.space
  nn : 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK ≤ lim.space
  FO : (sr2lvkpPar L W η N es fun _ => 0).FO ≤ lim.space
  Km : sr2lvkpgiKm L W η N es ≤ lim.space
  t : sr2lvkpT L W η N es ≤ lim.space
  nc : (sr2lvkpGd L W N es).nc ≤ lim.space
  R0 : (sr2lvkpgiD L W η N es).p0 L.nb ≤ lim.space
  R2 : (sr2lvkpgiD L W η N es).p2 L.nb ≤ lim.space
  R3 : (sr2lvkpgiD L W η N es).p3 L.nb ≤ lim.space
  PP : 2 ^ sr2lvkpgiYm L W * 2 ^ sr2lvkpgiAm L W ≤ lim.space
  wc : (sr2lvkpruMax L W : ℤ) ≤ lim.word
  word : (lim.space : ℤ) + 2 * 2 ^ ((sr2lvkpGd L W N es).Bt + 1) +
    ((sr2lvkpGd L W N es).nc + 1) * (sr2lvkpGd L W N es).Bt + ((sr2lvkpGd L W N es).nc + 1) + 1 ≤
      lim.word
  wY : (lim.space : ℤ) + 2 * 2 ^ sr2lvkpgiYm L W ≤ lim.word
  wA : (lim.space : ℤ) + 2 * 2 ^ sr2lvkpgiAm L W ≤ lim.word
  wB : ((2 ^ sr2lvkpgiW L W η N es : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word
  wK : ((2 ^ (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).nK + 1 : ℕ) : ℤ) ≤ lim.word

/-- A header cell of the stored param block. -/
theorem sr2lvkpgi_hdr {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} (hS : Seg μ PB (sr2lvkpRamPar S L W η N es))
    {i : ℕ} (hi : i < 32) : μ (PB + i) = (sr2lvkprpHdr S L W η N es).getD i 0 := by
  rw [sr2lvkpRamPar_get hS (by unfold sr2lvkprpNp; omega), sr2lvkprpF_hdr _ _ _ _ _ _ hi]

/-- A group cell of the stored param block. -/
theorem sr2lvkpgi_grp {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} (hS : Seg μ PB (sr2lvkpRamPar S L W η N es))
    {g r : ℕ} (hg : g < L.nb) (hr : r < 16) :
    μ (PB + (32 + g * 16 + r)) = (sr2lvkprpGrp L W η N es g).getD r 0 := by
  have e : 32 + g * 16 + r = sr2lvkprpOffG g r := by unfold sr2lvkprpOffG; ring
  rw [e, sr2lvkpRamPar_get hS (by unfold sr2lvkprpOffG sr2lvkprpNp; omega),
    sr2lvkprpF_grp _ _ _ _ _ _ g r hr]

/-- **The param-block reads** of the setup (`Sr2lvkpraIn`) from the stored block and the
constants. -/
theorem sr2lvkpgi_in {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB CD : ℕ} (hS : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hC : Seg μ CD ((sr2lvkpruList L W).map fun x : ℕ => (x : ℤ))) :
    Sr2lvkpraIn μ PB CD (sr2lvkpGd L W N es) (sr2lvkpgiD L W η N es) (sr2lvkpT L W η N es) := by
  have hc : ∀ x < sr2lvkpruOff L W L.nb, μ (CD + x) = (sr2lvkpruV L W x : ℤ) := fun x hx => by
    have hx' : x < ((sr2lvkpruList L W).map fun x : ℕ => (x : ℤ)).length := by
      simpa [sr2lvkpru_len] using hx
    rw [hC x hx']
    simp [sr2lvkpruList]
  obtain ⟨cP, cY, cA, cL, cPY, cPA, cT, cTab⟩ := sr2lvkpru_at L W η N es hc
  have G : ∀ (j : Fin L.nb) (r : ℕ), r < 16 → μ (PB + (32 + j.val * 16 + r)) =
      (sr2lvkprpGrp L W η N es j.val).getD r 0 := fun j r hr => sr2lvkpgi_grp hS j.isLt hr
  have G' : ∀ g < L.nb, ∀ r < 16, μ (PB + (32 + g * 16 + r)) =
      (sr2lvkprpGrp L W η N es g).getD r 0 := fun g hg r hr => sr2lvkpgi_grp hS hg hr
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_,
    ?_, ?_, ?_, ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, cP, cY, cA, cL,
    cPY, cPA, cT, cTab⟩⟩
  · have := G j 0 (by omega); simp only [add_zero] at this
    rw [show 32 + j.val * 16 = 32 + j.val * 16 by rfl, this]; simp [sr2lvkprpGrp, j.isLt]
  · rw [show 33 + j.val * 16 = 32 + j.val * 16 + 1 by ring, G j 1 (by omega)]
    simp [sr2lvkprpGrp, j.isLt]
  · rw [show 34 + j.val * 16 = 32 + j.val * 16 + 2 by ring, G j 2 (by omega)]
    simp [sr2lvkprpGrp, j.isLt]
  · rw [show 35 + j.val * 16 = 32 + j.val * 16 + 3 by ring, G j 3 (by omega)]
    simp [sr2lvkprpGrp, j.isLt]
  · rw [show 36 + j.val * 16 = 32 + j.val * 16 + 4 by ring, G j 4 (by omega)]
    simp [sr2lvkprpGrp, j.isLt]
  · rw [show 37 + j.val * 16 = 32 + j.val * 16 + 5 by ring, G j 5 (by omega)]
    simp [sr2lvkprpGrp, j.isLt]
  · rw [sr2lvkpgi_hdr hS (by omega)]; rfl
  · rw [sr2lvkpgi_hdr hS (by omega)]; rfl
  · rw [sr2lvkpgi_hdr hS (by omega)]; rfl
  · rw [sr2lvkpgi_hdr hS (by omega)]; rfl
  · rw [sr2lvkpgi_hdr hS (by omega), sr2lvkpgi_p0]; rfl
  · rw [show 39 + g * 16 = 32 + g * 16 + 7 by ring, G' g hg 7 (by omega)]
    simp [sr2lvkprpGrp, hg, sr2lvkprjD]
  · rw [show 40 + g * 16 = 32 + g * 16 + 8 by ring, G' g hg 8 (by omega), sr2lvkprj_p0]
    simp [sr2lvkprpGrp, hg]
  · rw [show 42 + g * 16 = 32 + g * 16 + 10 by ring, G' g hg 10 (by omega), sr2lvkprj_p2]
    simp [sr2lvkprpGrp, hg]
  · rw [show 43 + g * 16 = 32 + g * 16 + 11 by ring, G' g hg 11 (by omega), sr2lvkprj_p3]
    simp [sr2lvkprpGrp, hg]

set_option maxHeartbeats 8000000 in
/-- **The G procedure on an instance** writes the full projected geometry. -/
theorem sr2lvkpgi_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {lim : Limits} {P : Program}
    {p d iP2 iCore iSet iConst iDd iPas iPow iTags iOne iTag iBits iPtag iRank iSec iDiv iHor
      iCell iRep iGrp iCpy iSigs iPair iCnt iSum : ℕ}
    (hp : P[p]? = some (sr2lvkpgpBody L.nb (sr2lvkpruList L W).length iP2 iCore))
    (hpP2 : P[iP2]? = some paPow2Body)
    (hpCore : P[iCore]? = some (sr2lvkpgcBody iSet iTags iSigs))
    (hpSet : P[iSet]? = some (sr2lvkpgtBody iConst iDd iPas iPow))
    (hpK : P[iConst]? = some (sr2lkrcBody (sr2lvkpruList L W)))
    (hpD : P[iDd]? = some (sr2lvkpraBody L.nb))
    (hpPas : P[iPas]? = some sr2lvkdptBody) (hpW : P[iPow]? = some sr2lkrePowBody)
    (hpTags : P[iTags]? = some (sr2lvkpreBody iOne))
    (hpO : P[iOne]? = some (sr2lvkpreOneBody iTag iBits iPtag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody L.nb iSec)) (hpB : P[iBits]? = some sr2lkreBitsBody)
    (hpP : P[iPtag]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpDv : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpRe : P[iRep]? = some (sr2lvkprbRepBody L.nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy))
    (hpCp : P[iCpy]? = some sr2lvkprbCpyBody)
    (hpSigs : P[iSigs]? = some (sr2lvkdslBody iPair))
    (hpPr : P[iPair]? = some (sr2lvkprsPairBody L.nb iCnt iSum))
    (hpN : P[iCnt]? = some sr2lvkdctBody) (hpSm : P[iSum]? = some (sr2lvkprsSumBody iCnt))
    (hd : d + 6 < lim.depth) {μ : ℕ → ℤ} {PB FR PG : ℕ}
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hS : Seg μ PB (sr2lvkpRamPar S L W η N es)) (hDg : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlim : Sr2lvkpgiLim lim L W η N es PB FR PG) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (PG : ℤ)] μ (sr2lvkpgiT L W η N es)
      fun res μ' => res = ((PG + sr2lvkpgiLen L W η N es : ℕ) : ℤ) ∧
        Sr2lkrlParLoc μ' PG (PG + sr2lvkpgiLen L W η N es)
          (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
          (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
            (sr2lvkpWord L W η N es φ l₂)) L.nb ∧
        (∀ a, a < PG ∨ PG + sr2lvkpgiLen L W η N es ≤ a → μ' a = μ a) ∧
        Sr2lvkpgpTabs μ' PG (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
          (sr2lvkpgiNO L W η N es) (sr2lvkpgiW L W η N es) := by
  have hBt := sr2lvkpgi_bt L W η N es
  have hseg : ∀ μ' : ℕ → ℤ, (∀ a, PB ≤ a → a < PB + (32 + 16 * L.nb) → μ' a = μ a) →
      Seg μ' PB (sr2lvkpRamPar S L W η N es) := fun μ' hk i hi => by
    have hi' : i < 32 + 16 * L.nb := by
      rw [sr2lvkpRamPar_length] at hi; unfold sr2lvkprpNp at hi; exact hi
    rw [hk _ (by omega) (by omega)]; exact hS i hi
  have h := sr2lvkpgp_meets (lim := lim) (d := d) (cl := sr2lvkpruList L W) hp hpP2 hpCore hpSet
    hpK hpD hpPas hpW hpTags hpO hpT hpB hpP hpR hpS hpDv hpH hpC hpRe hpG hpCp hpSigs hpPr hpN
    hpSm hd (μ := μ) (G := sr2lvkpGd L W N es) (D := sr2lvkpgiD L W η N es)
    (X := sr2lvkpWord L W η N es φ) (SO := (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)).SO)
    (t := sr2lvkpT L W η N es) (nKr := sr2lvkpNKr L W η N es)
    (nT := 2 ^ (sr2lvkpGd L W N es).nK) (FO := (sr2lvkpPar L W η N es fun _ => 0).FO)
    (Ym := sr2lvkpgiYm L W) (Am := sr2lvkpgiAm L W) (Lm := sr2lvkpgiLm L W)
    (Km := sr2lvkpgiKm L W η N es) (PB := PB) (FR := FR) (PG := PG)
    (fun μ' hk hC => sr2lvkpgi_in (hseg μ' hk) hC)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega), ← hBt]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega), sr2lvkpgi_p0]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega)]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega), sr2lvkpgi_p0]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega), sr2lvkpgi_p2]; rfl)
    (by rw [sr2lvkpgi_hdr hS (by omega), sr2lvkpgi_p3]; rfl)
    rfl
    (fun l hl q hq => by
      rw [← hBt]; exact sr2lvkdbt_bits φ hDg l hl q (by rw [hBt]; exact hq))
    (fun g ch st i => by
      simp only [sr2lvkpgiD, sr2lvkprjD, sr2lkrlMem]; split_ifs <;> norm_num)
    (fun g hg => ⟨single_le_sum (f := fun g => sr2lvkpYc L W g) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hg),
      single_le_sum (f := fun g => sr2lvkpAc L W g) (fun _ _ => Nat.zero_le _) (mem_range.2 hg),
      single_le_sum (f := fun g => sr2lvkprpX L W 0 g) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hg),
      single_le_sum (f := fun g => (sr2lvkpgiD L W η N es).ncl g) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hg)⟩)
    (fun g hg => by
      have := sr2lvkpru_off_mono L W (show g + 1 ≤ L.nb by omega)
      rw [sr2lvkpru_off_succ] at this
      rw [sr2lvkpru_len]; exact this)
    (by rw [sr2lvkpru_len]; exact sr2lvkpru_off_ge L W L.nb)
    (fun l _ s hs => sr2lvkpgq_dense L W η N es _ l s hs)
    (fun l _ μ' OUT h => sr2lvkprj_row L W η N es (sr2lvkpruOff L W) _ l h)
    hlim.rP (by rw [← hBt]; exact hlim.rF) hlim.sp hlim.spP (by rw [← hBt]; exact hlim.spF)
    hlim.nn (sr2lvkpgi_nTW L W η N es) hlim.FO hlim.Km hlim.t hlim.nc hlim.R0 hlim.R2 hlim.R3
    (fun g hg => le_trans (single_le_sum (f := fun g => (sr2lvkpgiD L W η N es).ncl g)
      (fun _ _ => Nat.zero_le _) (mem_range.2 hg)) hlim.Km) hlim.PP
    (fun x hx => le_trans (by exact_mod_cast sr2lvkpru_le L W x hx) hlim.wc)
    hlim.word hlim.wY hlim.wA hlim.wB hlim.wK
  refine h.mono le_rfl fun r μ' ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩
  rw [← sr2lvkpgi_par L W η N es, ← sr2lvkpgi_sig L W η N es]
  exact h2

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
# Shared-rows 2.8532298: projected visible kind RAM, the param procedure (`ModSr2LayVisKindProjRamPb`)

Prefix `sr2lvkprq`. The param procedure of the projected visible kind (args `[N, PB] ++ es`),
on the layout of `sr2lvkpRamPar` (ModSr2LayVisKindProjRamPar, `np = 32 + 16 nb`):

    head (ModSr2LayKindRamLibHead: λ table, n, the linear forms `sr2lvkprqSs`) ;
    the block machine (ModSr2LayKindRamLibIns) on `sr2lvkprqL`: zero the other cells, then
      P1 (per group): offF, offO, NFd, FFd, NOd, FOd, ΣNs;
      P2: K, t = ΣNs / K;
      P3 (per group): kk = ⌈Ns / t⌉, the prefixes of the four repetition widths, the menu key;
      P4: menu index, CB = t·RepW(yc) (at 11), NO, FO, Bt, nd, rad, nc, powers, tile index,
          clear the scratch `23 … 29` ;
    fix: cell 11 := nK ∸ CB (`sr2lvkprqFixS`).

**Linear-form cells** (`sr2lvkprqLF`): `3 nK`, `14 n`, `16, 17` (Pw exponents), `23 – 25` (raw
tile indices), group cells `r ∈ {0, 1, 2, 3, 6}` (mF fF mO fO Ns).

The block is a deterministic function of `(N, es)`: `sr2lvkprqPar = Fix (run of sr2lvkprqL on
sr2lvkprqG0)` (`sr2lvkprq_par_meets`, given the safety `sr2lvkprqOk` of the run at `sr2lvkprqG0`).
Its values (= `sr2lvkprpF`) are proved in ModSr2LayVisKindProjRamPbRun.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Linear forms -/

/-- The linear-form cells of the block. -/
def sr2lvkprqLF (x : ℕ) : Bool :=
  decide (x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨
    (32 ≤ x ∧ ((x - 32) % 16 < 4 ∨ (x - 32) % 16 = 6)))

/-- The linear-form cells below `np`. -/
def sr2lvkprqLFs (nb : ℕ) : List ℕ := (List.range (sr2lvkprpNp nb)).filter sr2lvkprqLF

/-- The other cells below `np`. -/
def sr2lvkprqZs (nb : ℕ) : List ℕ := (List.range (sr2lvkprpNp nb)).filter fun x => !sr2lvkprqLF x

/-- The linear form stored at offset `x` (offset field not yet set). -/
noncomputable def sr2lvkprqSp0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (x : ℕ) :
    Sr2lvkdrLS :=
  if x = 3 then sr2lvkdpbKS L
  else if x = 14 then sr2lvkdqNS L
  else if x = 16 then sr2lvkdpbPwS L true
  else if x = 17 then sr2lvkdpbPwS L false
  else if x = 23 then sr2lvkdpbSiS (fun j => (L.blk j).s.R) η (sr2lvkdStep η) 0
  else if x = 24 then sr2lvkdpbSiS (fun j => (L.blk j).s.A - (L.blk j).s.X) η (sr2lvkdStep η) 0
  else if x = 25 then sr2lvkdpbSiS (fun j => (L.blk j).s.B - (L.blk j).s.G) η (sr2lvkdStep η) 0
  else if h : (x - 32) / 16 < L.nb then
    (if (x - 32) % 16 = 6 then sr2lvkprpNsS L W η ⟨(x - 32) / 16, h⟩
      else sr2lvkprpGeoS L W ⟨(x - 32) / 16, h⟩ ((x - 32) % 16))
  else sr2lvkdqNS L

/-- The linear form stored at offset `x`. -/
noncomputable def sr2lvkprqSp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (x : ℕ) :
    Sr2lvkdrLS :=
  { sr2lvkprqSp0 L W η x with o := x }

/-- The linear forms of the head. -/
noncomputable def sr2lvkprqSs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lvkdrLS :=
  (sr2lvkprqLFs L.nb).map (sr2lvkprqSp L W η)

theorem sr2lvkprq_ss_nodup (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ((sr2lvkprqSs L W η).map (·.o)).Nodup := by
  have : (sr2lvkprqSs L W η).map (·.o) = sr2lvkprqLFs L.nb := by
    simp [sr2lvkprqSs, sr2lvkprqSp, Function.comp_def]
  rw [this]
  exact List.nodup_range.filter _

theorem sr2lvkprq_mem_LFs {nb x : ℕ} : x ∈ sr2lvkprqLFs nb ↔ x < sr2lvkprpNp nb ∧ sr2lvkprqLF x = true := by
  simp [sr2lvkprqLFs]

theorem sr2lvkprq_mem_Zs {nb x : ℕ} : x ∈ sr2lvkprqZs nb ↔ x < sr2lvkprpNp nb ∧ sr2lvkprqLF x = false := by
  simp [sr2lvkprqZs]

theorem sr2lvkprq_ss_mem {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {s : Sr2lvkdrLS}
    (hs : s ∈ sr2lvkprqSs L W η) :
    ∃ x, x < sr2lvkprpNp L.nb ∧ sr2lvkprqLF x = true ∧ s = sr2lvkprqSp L W η x := by
  simp only [sr2lvkprqSs, List.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  exact ⟨x, (sr2lvkprq_mem_LFs.mp hx).1, (sr2lvkprq_mem_LFs.mp hx).2, rfl⟩

/-- Shape of every linear form: `nb` coefficients, `p, q ≥ 0`. -/
theorem sr2lvkprq_sp0_shape (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (x : ℕ) : (sr2lvkprqSp0 L W η x).c.length = L.nb ∧ 0 ≤ (sr2lvkprqSp0 L W η x).p ∧
      0 ≤ (sr2lvkprqSp0 L W η x).q := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  unfold sr2lvkprqSp0
  split_ifs <;>
    simp only [sr2lvkdqNS, sr2lvkdpbKS, sr2lvkdpbPwS, sr2lvkdpbSiS, sr2lvkprpNsS, sr2lvkprpGeoS,
      List.length_ofFn] <;>
    exact ⟨by trivial, by positivity, by positivity⟩

theorem sr2lvkprq_sp_shape (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (x : ℕ) : (sr2lvkprqSp L W η x).c.length = L.nb ∧ 0 ≤ (sr2lvkprqSp L W η x).p ∧
      0 ≤ (sr2lvkprqSp L W η x).q ∧ (sr2lvkprqSp L W η x).o = x :=
  ⟨(sr2lvkprq_sp0_shape L W hη x).1, (sr2lvkprq_sp0_shape L W hη x).2.1,
    (sr2lvkprq_sp0_shape L W hη x).2.2, rfl⟩

/-- The block cells after the head and the zero phase (a function of `N, es` only). -/
noncomputable def sr2lvkprqG0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ) : ℤ :=
  if sr2lvkprqLF x = true then
    ((sr2lvkprqSp L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ)
  else 0

/-! ## 2. The machine program -/

/-- Zero phase: every cell below `np` that is not a linear form. -/
def sr2lvkprqZ (nb : ℕ) : List Sr2lkriIns := (sr2lvkprqZs nb).map fun x => .cst x 0

/-- Group cell `r` of group `g`. -/
abbrev sr2lvkprqO (g r : ℕ) : ℕ := sr2lvkprpOffG g r

/-- P1, group `g`: offsets, `NF FF NO FO` (at `5 6 7 8`), `ΣNs` (at `22`). -/
def sr2lvkprqP1 (g : ℕ) : List Sr2lkriIns :=
  [.addc (sr2lvkprqO g 4) 5 0, .add 5 5 (sr2lvkprqO g 0), .add 5 5 (sr2lvkprqO g 1),
    .add 6 6 (sr2lvkprqO g 1),
    .addc (sr2lvkprqO g 5) 7 0, .add 7 7 (sr2lvkprqO g 2), .add 7 7 (sr2lvkprqO g 3),
    .add 8 8 (sr2lvkprqO g 3), .add 22 22 (sr2lvkprqO g 6)]

/-- P2: `K` (at `26`), `t = ΣNs / K` (at `12`). -/
def sr2lvkprqP2 (K : ℕ) : List Sr2lkriIns := [.cst 26 K, .div 12 22 26]

/-- P3, group `g`: copies `kk`, the prefixes (stored before adding; running sums at `18 … 21`,
per-cell widths `cx x g`, zero for unprojected groups), the menu key (at `27`). -/
def sr2lvkprqP3 (B : ℕ) (cx : ℕ → ℕ → ℕ) (g : ℕ) : List Sr2lkriIns :=
  [.cdiv (sr2lvkprqO g 7) (sr2lvkprqO g 6) 12,
    .addc (sr2lvkprqO g 8) 18 0, .addc (sr2lvkprqO g 9) 19 0, .addc (sr2lvkprqO g 10) 20 0,
    .addc (sr2lvkprqO g 11) 21 0,
    .mulc 29 (sr2lvkprqO g 7) (cx 0 g), .add 18 18 29,
    .mulc 29 (sr2lvkprqO g 7) (cx 1 g), .add 19 19 29,
    .mulc 29 (sr2lvkprqO g 7) (cx 2 g), .add 20 20 29,
    .mulc 29 (sr2lvkprqO g 7) (cx 3 g), .add 21 21 29,
    .mulc 29 (sr2lvkprqO g 7) ((B + 1) ^ g), .add 27 27 29]

/-- P4: menu index, `CB` (at `11`), `NO, FO, Bt, nd, rad, nc`, powers, tile index, clear the
scratch. -/
def sr2lvkprqP4 (cap : ℕ) (tab : List ℕ) : List Sr2lkriIns :=
  [.tab 13 27 tab, .mul 11 12 20,
    .mul 29 12 18, .add 9 7 29, .mul 29 12 19, .add 10 8 29,
    .mul 29 12 21, .add 4 5 7, .add 4 4 29,
    .pow2 29 3, .mul 0 29 4, .cst 1 2,
    .log2 28 14, .addc 28 28 1, .div 15 14 28,
    .pow2 16 16, .pow2 17 17,
    .minc 23 23 cap, .minc 24 24 cap, .minc 25 25 cap,
    .mulc 2 23 (cap + 1), .add 2 2 24, .mulc 2 2 (cap + 1), .add 2 2 25,
    .cst 23 0, .cst 24 0, .cst 25 0, .cst 26 0, .cst 27 0, .cst 28 0, .cst 29 0]

/-- The per-cell width `x` of group `g` in the repetitions (`0` for unprojected groups). -/
noncomputable def sr2lvkprqC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (x g : ℕ) : ℕ :=
  if sr2lvkpIsP L W g then sr2lvkprpX L W x g else 0

/-- **The menu-index table**: key `↦` index of the entry with the key's digits as copies. -/
noncomputable def sr2lvkprqTab (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : List ℕ := by
  classical
  exact (List.range ((sr2lvkdB L W + 1) ^ L.nb)).map fun key =>
    (sr2lvkpMenu L W).idxOf
      (sr2itFactors (sr2lvkdTy L W) (sr2lvkdqDig L.nb (sr2lvkdB L W) key), sr2lvkpMB L W)

/-- The machine program after the zero phase. -/
noncomputable def sr2lvkprqRest (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lkriIns :=
  (List.range L.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 (sr2lvkdK L W) ++
    (List.range L.nb).flatMap (sr2lvkprqP3 (sr2lvkdB L W) (sr2lvkprqC L W)) ++
    sr2lvkprqP4 (sr2lvkdCap η) (sr2lvkprqTab L W)

/-- The machine program. -/
noncomputable def sr2lvkprqL (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lkriIns :=
  sr2lvkprqZ L.nb ++ sr2lvkprqRest L W η

/-- The fix-up: `nKr = nK ∸ CB` at `11`. -/
def sr2lvkprqFix (g : ℕ → ℤ) : ℕ → ℤ :=
  Function.update g 11 ((((g 3).toNat - (g 11).toNat : ℕ)) : ℤ)

/-- The statement of the fix-up (`PB` in local `1`). -/
def sr2lvkprqFixS : Stmt :=
  .ite (sr2lkriL 1 3 <' sr2lkriL 1 11) (.store (sr2lkriA 1 11) (k 0))
    (.store (sr2lkriA 1 11) (sr2lkriL 1 3 -' sr2lkriL 1 11))

/-- The block after the machine (at `0`). -/
noncomputable def sr2lvkprqRun (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ → ℤ :=
  sr2lvkprqFix (sr2lkriRun 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es))

/-- **The param block** as computed. -/
noncomputable def sr2lvkprqPar (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : List ℤ :=
  List.ofFn fun i : Fin (sr2lvkprpNp L.nb) => sr2lvkprqRun L W η N es i

theorem sr2lvkprqPar_length (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : (sr2lvkprqPar L W η N es).length = sr2lvkprpNp L.nb := by
  simp [sr2lvkprqPar]

/-- The safety of the machine and the fix-up at the block `g`. -/
def sr2lvkprqOk (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (Wd : ℤ) (g : ℕ → ℤ) : Prop :=
  sr2lkriOkL Wd 0 (sr2lvkprqL L W η) g ∧ 0 ≤ sr2lkriRun 0 (sr2lvkprqL L W η) g 11 ∧
    sr2lkriRun 0 (sr2lvkprqL L W η) g 3 ≤ Wd

/-! ## 3. Offsets -/

theorem sr2lvkprq_offs_P1 {nb g : ℕ} (hg : g < nb) :
    ∀ i ∈ sr2lvkprqP1 g, ∀ x ∈ i.offs, x < sr2lvkprpNp nb := by
  intro i hi x hx
  simp only [sr2lvkprqP1, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkprpNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkprqO,
      sr2lvkprpOffG] at hx <;>
    omega

theorem sr2lvkprq_offs_P2 (nb K : ℕ) : ∀ i ∈ sr2lvkprqP2 K, ∀ x ∈ i.offs, x < sr2lvkprpNp nb := by
  intro i hi x hx
  simp only [sr2lvkprqP2, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkprpNp
  rcases hi with rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    omega

theorem sr2lvkprq_offs_P3 {nb g B : ℕ} {cx : ℕ → ℕ → ℕ} (hg : g < nb) :
    ∀ i ∈ sr2lvkprqP3 B cx g, ∀ x ∈ i.offs, x < sr2lvkprpNp nb := by
  intro i hi x hx
  simp only [sr2lvkprqP3, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkprpNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkprqO,
      sr2lvkprpOffG] at hx <;>
    omega

theorem sr2lvkprq_offs_P4 (nb cap : ℕ) (tab : List ℕ) :
    ∀ i ∈ sr2lvkprqP4 cap tab, ∀ x ∈ i.offs, x < sr2lvkprpNp nb := by
  intro i hi x hx
  simp only [sr2lvkprqP4, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkprpNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    omega

theorem sr2lvkprq_offs_Z (nb : ℕ) : ∀ i ∈ sr2lvkprqZ nb, ∀ x ∈ i.offs, x < sr2lvkprpNp nb := by
  intro i hi x hx
  simp only [sr2lvkprqZ, List.mem_map] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact (sr2lvkprq_mem_Zs.mp hy).1

theorem sr2lvkprq_offs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ∀ i ∈ sr2lvkprqL L W η, ∀ x ∈ i.offs, x < sr2lvkprpNp L.nb := by
  intro i hi
  simp only [sr2lvkprqL, sr2lvkprqRest, List.mem_append, List.mem_flatMap, List.mem_range] at hi
  rcases hi with hi | (((⟨j, hj, hi⟩ | hi) | ⟨j, hj, hi⟩) | hi)
  · exact sr2lvkprq_offs_Z _ i hi
  · exact sr2lvkprq_offs_P1 hj i hi
  · exact sr2lvkprq_offs_P2 _ _ i hi
  · exact sr2lvkprq_offs_P3 hj i hi
  · exact sr2lvkprq_offs_P4 _ _ _ i hi

/-! ## 4. The zero phase -/

/-- After the zero phase, a block agrees with `G0` once its linear-form cells do. -/
theorem sr2lvkprq_runZ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ → ℤ)
    (hg : ∀ x < sr2lvkprpNp L.nb, sr2lvkprqLF x = true → g x = sr2lvkprqG0 L W η N es x) :
    ∀ x < sr2lvkprpNp L.nb, sr2lkriRun 0 (sr2lvkprqZ L.nb) g x =
      sr2lkriRun 0 (sr2lvkprqZ L.nb) (sr2lvkprqG0 L W η N es) x := by
  intro x hx
  unfold sr2lvkprqZ
  rw [sr2lvkdq_runZ_aux, sr2lvkdq_runZ_aux]
  split_ifs with h
  · rfl
  · rw [sr2lvkprq_mem_Zs] at h
    exact hg x hx (by
      cases hc : sr2lvkprqLF x
      · exact absurd ⟨hx, hc⟩ h
      · rfl)

theorem sr2lvkprq_okZ (W : ℤ) (hW : 0 ≤ W) (nb : ℕ) (g : ℕ → ℤ) :
    sr2lkriOkL W 0 (sr2lvkprqZ nb) g := by
  unfold sr2lvkprqZ
  induction sr2lvkprqZs nb generalizing g with
  | nil => trivial
  | cons a t ih => exact ⟨show ((0 : ℕ) : ℤ) ≤ W by simpa using hW, ih _⟩

theorem sr2lvkprq_TZ (nb : ℕ) (g g' : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkprqZ nb) g = sr2lkriTL 0 (sr2lvkprqZ nb) g' := by
  unfold sr2lvkprqZ
  induction sr2lvkprqZs nb generalizing g g' with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sr2lkriTL, Sr2lkriIns.T]
    rw [ih]

/-! ## 5. The fix-up -/

lemma sr2lvkprq_fix_ends {lim : Limits} {P : Program} {dp : ℕ} {loc μ : ℕ → ℤ} {PB : ℕ}
    (hl : loc 1 = PB) (hsp : PB + 12 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h11 : 0 ≤ μ (PB + 11)) (h3 : μ (PB + 3) ≤ lim.word) :
    Ends lim P dp sr2lvkprqFixS ⟨loc, μ⟩ 60
      (fun σ => σ.mem = Function.update μ (PB + 11)
        ((((μ (PB + 3)).toNat - (μ (PB + 11)).toNat : ℕ)) : ℤ)) := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have g3 := sr2lkri_gL (μ := μ) hl (a := 3) (by omega) hsw
  have g11 := sr2lkri_gL (μ := μ) hl (a := 11) (by omega) hsw
  refine Ends.ite 30 ⟨g3.1, g11.1⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost, sr2lkriL, sr2lkriA, Expr.cost]; omega)
  · simp only [Cond.Holds] at hc; rw [g3.2, g11.2] at hc
    refine sr2lkri_store hl (by omega) hsw (sr2lvkdr_gconst (c := 0) (by simpa using hw0))
      (by simp [Expr.cost]) ?_
    show Function.update μ (PB + 11) ((0 : ℕ) : ℤ) = _
    congr 2
    omega
  · simp only [Cond.Holds] at hc; rw [g3.2, g11.2] at hc
    refine sr2lkri_store hl (by omega) hsw (sr2lvkdr_gsub g3 g11 (by rw [abs_le]; constructor <;> omega))
      (by simp only [sr2lkriL, sr2lkriA, Expr.cost]; omega) ?_
    show Function.update μ (PB + 11) _ = _
    congr 1
    omega

/-! ## 6. The procedure -/

/-- **The param body** (args `[N, PB] ++ es`, `m` parameters). -/
noncomputable def sr2lvkprqBody (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (m iLam iLog iDiv iPow : ℕ) : Stmt :=
  sr2lkrhHead m (sr2lvkprpNp L.nb) iLam iLog iDiv (sr2lvkprqSs L W η) ;;
    (sr2lkriS 1 (m + 8) iDiv iPow iLog (sr2lvkprqL L W η) ;; sr2lvkprqFixS)

/-- Word bound of the linear forms. -/
noncomputable def sr2lvkprqWl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (U : ℕ) : ℕ :=
  ((sr2lvkprqSs L W η).map fun s => s.W U).sum

/-- **The need of the param procedure**: the λ program's need at `PB + np`, the words of the
linear forms and of the machine (`Veng`). -/
noncomputable def sr2lvkprqNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (KL : ℕ)
    (needL : List ℕ → Need) (Veng : ℕ → ℕ) (ps : List ℕ) : Need :=
  ⟨(needL [ps.getD 0 0]).word + sr2lvkprqWl L W η (sr2lvkdqU KL (ps.getD 0 0)) +
      Veng (ps.getD 0 0) + 2 * ps.getD 0 0 + 2,
    sr2lvkprpNp L.nb + 2 * L.nb + (needL [ps.getD 0 0]).cells, (needL [ps.getD 0 0]).depth + 1⟩

/-- The time of the param procedure. -/
noncomputable def sr2lvkprqT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m CL KL : ℕ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  CL * (Nat.log2 N + es.sum + 2) ^ KL + srLog2Steps N +
    sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkprqSs L W η) + m + 60 +
    sr2lkriTL 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es) + 60

theorem sr2lvkprq_linT_congr (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ} (hlf : Sr2lvkdpbLf L N es lf) :
    sr2lvkdrLinT lf (Nat.log2 N) (sr2lvkprqSs L W η) =
      sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkprqSs L W η) := by
  unfold sr2lvkdrLinT
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨x, -, -, rfl⟩ := sr2lvkprq_ss_mem hs
  obtain ⟨h1, h2, h3, -⟩ := sr2lvkprq_sp_shape L W hη x
  rw [sr2lvkdq_val_congr L N es _ h2 h3 h1.le hlf (sr2lvkdq_lf0 L N es)]

set_option maxHeartbeats 1600000 in
/-- **The param procedure meets** its contract, given the safety of the machine run at
`G0` under the word bound `Veng N`. -/
theorem sr2lvkprq_par_meets (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need} {Veng : ℕ → ℕ}
    (hp : P[p]? = some (sr2lvkprqBody L W η m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (hok : ∀ (N : ℕ) (es : List ℕ) (Wd : ℤ), S.dom (es.map (srExchRate N)) → (Veng N : ℤ) ≤ Wd →
      sr2lvkprqOk L W η Wd (sr2lvkprqG0 L W η N es))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkprqNeed L W η KL needL Veng [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkprqT L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkprqPar L W η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hdom
  obtain ⟨hw, hc, hsw, hdp⟩ := hneed
  simp only [sr2lvkprqNeed, List.getD_cons_zero] at hw hc hdp
  set np := sr2lvkprpNp L.nb with hnp
  have hnp12 : 12 ≤ np := by rw [hnp]; unfold sr2lvkprpNp; omega
  set U := sr2lvkdqU KL N with hU
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hnU : Nat.log2 N ≤ U := by
    have h1 : Nat.log2 N ≤ N := (Nat.log2_le_self N)
    have h2 : N + 2 ≤ U := by
      calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
        _ ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hwl : ((sr2lvkprqWl L W η U : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  have hss : ∀ s ∈ sr2lvkprqSs L W η, s.c.length ≤ L.nb ∧ ((s.W U : ℕ) : ℤ) ≤ lim.word ∧
      s.o < np := by
    intro s hs
    refine ⟨?_, le_trans ?_ hwl, ?_⟩
    · obtain ⟨x, -, -, rfl⟩ := sr2lvkprq_ss_mem hs
      exact (sr2lvkprq_sp_shape L W hη x).1.le
    · exact_mod_cast List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.W U) hs)
    · obtain ⟨x, hx, -, rfl⟩ := sr2lvkprq_ss_mem hs
      rw [(sr2lvkprq_sp_shape L W hη x).2.2.2]; exact hx
  refine Meets.of_body hp ?_
  unfold sr2lvkprqBody
  refine Ends.pieceThen (sr2lkrh_ends (nb := L.nb) (U := U) hlog hdiv hm (sr2lvkprqSs L W η)
    (hlam lim (dp + 1) N es (PB + np) μ hm hdom ⟨le_trans (by push_cast; omega) hw, by omega, hsw,
      by omega⟩)
    (fun μ' h => sr2lvkdq_lamPost_tab h)
    (fun μ' h => (sr2lvkprq_linT_congr L W hη (sr2lvkdq_lamPost_lf h)).le) hss hU1 hnU
    (by omega) hsw (le_trans (by push_cast; omega) hw) (by omega))
    (fun σ h => ?_) (by unfold sr2lvkprqT; omega)
  obtain ⟨μ₁, hR, hkeep, hmem, hloc, -, -⟩ := h
  obtain ⟨loc, μ₂⟩ := σ
  simp only at hmem hloc
  subst hmem
  have hl1 : loc 1 = (PB : ℤ) := by rw [hloc 1 (by omega)]; simp [frame]
  have hlf := sr2lvkdq_lamPost_lf hR
  -- the block after the head, at its linear-form cells
  set g := sr2lkriG PB (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁
    (sr2lvkprqSs L W η)) with hg
  have hgL : ∀ x < np, sr2lvkprqLF x = true → g x = sr2lvkprqG0 L W η N es x := by
    intro x hx hLF
    have hmemx : sr2lvkprqSp L W η x ∈ sr2lvkprqSs L W η := by
      simp only [sr2lvkprqSs, List.mem_map]
      exact ⟨x, sr2lvkprq_mem_LFs.mpr ⟨hx, hLF⟩, rfl⟩
    have := sr2lvkdrLinMem_mem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) _ μ₁
      (sr2lvkprq_ss_nodup L W η) _ hmemx
    rw [(sr2lvkprq_sp_shape L W hη x).2.2.2] at this
    simp only [hg, this, sr2lvkprqG0, hLF, if_true]
    obtain ⟨h1, h2, h3', -⟩ := sr2lvkprq_sp_shape L W hη x
    rw [sr2lvkdq_val_congr L N es _ h2 h3' h1.le hlf (sr2lvkdq_lf0 L N es)]
  -- the machine
  have hZ := sr2lvkprq_runZ L W η N es g hgL
  have hoffs := sr2lvkprq_offs L W η
  have hoffR : ∀ i ∈ sr2lvkprqRest L W η, ∀ x ∈ i.offs, x < np := fun i hi =>
    hoffs i (List.mem_append_right _ hi)
  have hcong := sr2lkri_congr lim.word (sr2lvkprqRest L W η) hoffR hZ
  obtain ⟨hokG, hok11, hok3⟩ := hok N es lim.word hdom (le_trans (by push_cast; omega) hw)
  unfold sr2lvkprqL at hokG hok11 hok3
  rw [sr2lkriOkL_append] at hokG
  rw [sr2lkriRun_append] at hok11 hok3
  have hsp : PB + np ≤ lim.space := by omega
  have hpz : (1 : ℕ) ≠ m + 8 := by omega
  have hOk : sr2lkriOkL lim.word PB (sr2lvkprqL L W η)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkprqSs L W η)) := by
    rw [sr2lkriOkL_shift, ← hg]
    unfold sr2lvkprqL
    rw [sr2lkriOkL_append]
    exact ⟨sr2lvkprq_okZ _ (le_trans (by positivity) hsw) _ _, hcong.1.mpr hokG.2⟩
  -- the run seen from `PB` equals the run at `G0` below `np`
  have hrun : ∀ x < np, sr2lkriRun PB (sr2lvkprqL L W η)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkprqSs L W η)) (PB + x) =
      sr2lkriRun 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es) x := by
    intro x hx
    have e1 := congrFun (sr2lkriRun_shift PB (sr2lvkprqL L W η)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkprqSs L W η))) x
    simp only [sr2lkriG] at e1
    rw [e1]
    show sr2lkriRun 0 (sr2lvkprqL L W η) g x = _
    unfold sr2lvkprqL
    rw [sr2lkriRun_append, sr2lkriRun_append]
    exact hcong.2.2 x hx
  have hTeq : sr2lkriTL PB (sr2lvkprqL L W η)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkprqSs L W η)) =
      sr2lkriTL 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es) := by
    rw [sr2lkriTL_shift, ← hg]
    unfold sr2lvkprqL
    rw [sr2lkriTL_append, sr2lkriTL_append, hcong.2.1, sr2lvkprq_TZ L.nb g]
  refine Ends.pieceThen (sr2lkri_ends hdiv hpow hlog hpz hsp hsw (by omega) (sr2lvkprqL L W η)
    loc _ hoffs hl1 hOk) (fun σ hσ => ?_) (by rw [hTeq]; unfold sr2lvkprqT; omega)
  obtain ⟨loc', μ'⟩ := σ
  obtain ⟨hm', hl'⟩ := hσ
  simp only at hm' hl'
  subst hm'
  have hl1' : loc' 1 = (PB : ℤ) := by rw [hl' 1 (by omega), hl1]
  refine (sr2lvkprq_fix_ends hl1' (by omega) hsw ?_ ?_).mono (by rw [hTeq]; unfold sr2lvkprqT; omega)
    fun σ hσ => ⟨fun i hi => ?_, fun a ha => ?_⟩
  · rw [hrun 11 (by omega)]; unfold sr2lvkprqL; rw [sr2lkriRun_append]; exact hok11
  · rw [hrun 3 (by omega)]; unfold sr2lvkprqL; rw [sr2lkriRun_append]; exact hok3
  · rw [sr2lvkprqPar_length] at hi
    rw [hσ]
    simp only [sr2lvkprqPar, List.getElem_ofFn, sr2lvkprqRun, sr2lvkprqFix]
    by_cases h11 : i = 11
    · subst h11
      rw [Function.update_self, Function.update_self, hrun 3 (by omega), hrun 11 (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h11, hrun i hi]
  · rw [hσ, Function.update_of_ne (by omega), sr2lkriRun_keep PB _ _ a (fun i _ => by omega),
      sr2lvkdrLinMem_not_mem PB _ _ _ μ₁ a (fun s _ => by omega)]
    exact hkeep a (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: projected visible kind RAM, math of the param tail
(`ModSr2LayVisKindProjRamTail`)

Prefix `sr2lvkprt`.
Here: the
block quantities as `range` sums, the forms the loops meet.
* `sr2lvkprt_offF`, `sr2lvkprt_offO`: `G.offF j = Σ_{i < j} wF i` over `range j`;
  `sr2lvkprt_NF`, `sr2lvkprt_NO`, `sr2lvkprt_FF`, `sr2lvkprt_FO`: totals over `range nb`.
* `sr2lvkprt_pre_nb`: the prefix at `nb` is the repetition width.
* `sr2lvkprt_pre_succ`: one step of the prefix loop.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A per-block function on `ℕ` (`0` outside `nb`). -/
def sr2lvkprtN {nb : ℕ} (f : Fin nb → ℕ) (i : ℕ) : ℕ := if h : i < nb then f ⟨i, h⟩ else 0

/-- Sums over the blocks below `j` as `range` sums. -/
theorem sr2lvkprt_sum_lt {nb : ℕ} (f : Fin nb → ℕ) (j : Fin nb) :
    ∑ i ∈ univ.filter (· < j), f i = ∑ i ∈ range j.val, sr2lvkprtN f i := by
  have hmap : (univ.filter (· < j)).map Fin.valEmbedding = range j.val := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, by simpa [Fin.lt_def] using hx, rfl⟩
  rw [← hmap, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkprtN, i.isLt]

/-- Sums over all blocks as `range` sums. -/
theorem sr2lvkprt_sum_all {nb : ℕ} (f : Fin nb → ℕ) :
    ∑ i, f i = ∑ i ∈ range nb, sr2lvkprtN f i := by
  rw [Finset.sum_range (sr2lvkprtN f)]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkprtN, i.isLt]

theorem sr2lvkprt_offF {nb : ℕ} (G : Sr2lvkdGeo nb) (j : Fin nb) :
    G.offF j = ∑ i ∈ range j.val, sr2lvkprtN G.wF i := sr2lvkprt_sum_lt _ j

theorem sr2lvkprt_offO {nb : ℕ} (G : Sr2lvkdGeo nb) (j : Fin nb) :
    G.offO j = ∑ i ∈ range j.val, sr2lvkprtN G.wO i := sr2lvkprt_sum_lt _ j

theorem sr2lvkprt_NF {nb : ℕ} (G : Sr2lvkdGeo nb) :
    G.NF = ∑ i ∈ range nb, sr2lvkprtN G.wF i := sr2lvkprt_sum_all _

theorem sr2lvkprt_NO {nb : ℕ} (G : Sr2lvkdGeo nb) :
    G.NO = ∑ i ∈ range nb, sr2lvkprtN G.wO i := sr2lvkprt_sum_all _

theorem sr2lvkprt_FF {nb : ℕ} (G : Sr2lvkdGeo nb) :
    G.FF = ∑ i ∈ range nb, sr2lvkprtN G.fF i := sr2lvkprt_sum_all _

theorem sr2lvkprt_FO {nb : ℕ} (G : Sr2lvkdGeo nb) :
    G.FO = ∑ i ∈ range nb, sr2lvkprtN G.fO i := sr2lvkprt_sum_all _


/-- The prefix at `nb` is the repetition width. -/
theorem sr2lvkprt_pre_nb (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ → ℕ) :
    sr2lvkprpPre L W η N es x L.nb = sr2lvkpRepW L W η N es x := rfl


/-- The copies of a group from the repetitions (`sr2itCopies`, `t = 0 ↦ 0`). -/
theorem sr2lvkprt_kk (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ) (h : g < L.nb) :
    sr2lvkpKk L W η N es g =
      (sr2lvkpNs L W η N es ⟨g, h⟩ + sr2lvkpT L W η N es - 1) / sr2lvkpT L W η N es := by
  simp [sr2lvkpKk, h, sr2lvkpKs, sr2itCopies]

/-- The repetitions from the copies (`sr2itRep`). -/
theorem sr2lvkprt_t (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    sr2lvkpT L W η N es = (∑ j, sr2lvkpNs L W η N es j) / sr2lvkdK L W := rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM: the G procedure as a relocatable library (`ModSr2LayVisKindProjRamGl`)

Prefix `sr2lvkpgl`. `sr2lvkpglLib L W b` is the list of the 25 procedures of the instance G
procedure (`sr2lvkpgi_meets`, ModSr2LayVisKindProjRamGi) with all call indices relative to `b`
(entry `b`). **`sr2lvkpgl_meets`**: any program holding the library at `b` runs the G procedure at
`b` (args `[PB, FR, PG]`), with the post of `sr2lvkpgi_meets`. For the consumers wFrame, wEdges,
wTups, which all start by putting the full projected geometry at `PG = PB + np`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The G library** (entry `b`, 25 procedures). -/
noncomputable def sr2lvkpglLib (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (b : ℕ) :
    List Stmt :=
  [sr2lvkpgpBody L.nb (sr2lvkpruList L W).length (b + 1) (b + 2),
   paPow2Body,
   sr2lvkpgcBody (b + 3) (b + 8) (b + 21),
   sr2lvkpgtBody (b + 4) (b + 5) (b + 6) (b + 7),
   sr2lkrcBody (sr2lvkpruList L W),
   sr2lvkpraBody L.nb,
   sr2lvkdptBody,
   sr2lkrePowBody,
   sr2lvkpreBody (b + 9),
   sr2lvkpreOneBody (b + 10) (b + 11) (b + 12) (b + 13),
   sr2lvkdtBody L.nb (b + 14),
   sr2lkreBitsBody,
   sr2lvkprbTagBody (b + 18),
   sr2lvkdrkBody,
   sr2lvkdhsBody (b + 15) (b + 16) (b + 17),
   srDivNatBody,
   sr2lvkdhrBody,
   sr2lvkdeBody,
   sr2lvkprbRepBody L.nb (b + 19),
   sr2lvkprbGrpBody (b + 16) (b + 20),
   sr2lvkprbCpyBody,
   sr2lvkdslBody (b + 22),
   sr2lvkprsPairBody L.nb (b + 23) (b + 24),
   sr2lvkdctBody,
   sr2lvkprsSumBody (b + 23)]

theorem sr2lvkpgl_length (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (b : ℕ) :
    (sr2lvkpglLib L W b).length = 25 := rfl

set_option maxHeartbeats 4000000 in
/-- **The G procedure from the library.** -/
theorem sr2lvkpgl_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {lim : Limits} {P : Program} {b d : ℕ}
    (hP : ∀ i < 25, P[b + i]? = (sr2lvkpglLib L W b)[i]?)
    (hd : d + 6 < lim.depth) {μ : ℕ → ℤ} {PB FR PG : ℕ}
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hS : Seg μ PB (sr2lvkpRamPar S L W η N es)) (hDg : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlim : Sr2lvkpgiLim lim L W η N es PB FR PG) :
    Meets lim P b d [(PB : ℤ), (FR : ℤ), (PG : ℤ)] μ (sr2lvkpgiT L W η N es)
      fun res μ' => res = ((PG + sr2lvkpgiLen L W η N es : ℕ) : ℤ) ∧
        Sr2lkrlParLoc μ' PG (PG + sr2lvkpgiLen L W η N es)
          (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
          (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
            (sr2lvkpWord L W η N es φ l₂)) L.nb ∧
        (∀ a, a < PG ∨ PG + sr2lvkpgiLen L W η N es ≤ a → μ' a = μ a) ∧
        Sr2lvkpgpTabs μ' PG (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
          (sr2lvkpgiNO L W η N es) (sr2lvkpgiW L W η N es) := by
  have g : ∀ i (hi : i < 25), P[b + i]? = some ((sr2lvkpglLib L W b)[i]'(by
      rw [sr2lvkpgl_length]; exact hi)) :=
    fun i hi => by rw [hP i hi, List.getElem?_eq_getElem]
  have g0 : P[b]? = some (sr2lvkpgpBody L.nb (sr2lvkpruList L W).length (b + 1) (b + 2)) :=
    g 0 (by norm_num)
  exact sr2lvkpgi_meets g0 (g 1 (by norm_num))
    (g 2 (by norm_num)) (g 3 (by norm_num)) (g 4 (by norm_num)) (g 5 (by norm_num))
    (g 6 (by norm_num)) (g 7 (by norm_num)) (g 8 (by norm_num)) (g 9 (by norm_num))
    (g 10 (by norm_num)) (g 11 (by norm_num)) (g 12 (by norm_num)) (g 13 (by norm_num))
    (g 14 (by norm_num)) (g 15 (by norm_num)) (g 16 (by norm_num)) (g 17 (by norm_num))
    (g 18 (by norm_num)) (g 19 (by norm_num)) (g 20 (by norm_num)) (g 21 (by norm_num))
    (g 22 (by norm_num)) (g 23 (by norm_num)) (g 24 (by norm_num)) hd φ hS hDg hlim

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: the ID and ONES fills (`ModSr2LayNestedKindRamTuChAId`)

Prefix `sr2lnkrtTuChAId`. Generic in the header list `hv`. **`sr2lnkrtTuChAId_meets`**: `ID[i] = i`;
**`sr2lnkrtTuChAOnes_meets`**: `ONES[i] = 1` (header-reading stage `sr2lnkrtTuKPm_meets` with the bodies `v 2` and `c 1`).
Both feed the prefix sums (`ChAPre`, `X = ID or CR`, `Y = ONES`) and the CR/CN/CJ stages (`off = ID`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 1000000 in
theorem sr2lnkrtTuChAId_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hv.length (.v 2))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ}
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.v 2)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (15 + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv (fun i => i) μ) := by
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog (fun i => i) hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν _
  have hiW : (i : ℤ) ≤ lim.word := by
    have : i ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  exact Sr2lnkrexG.vat (by simp) (by simp) hiW

set_option maxHeartbeats 1000000 in
theorem sr2lnkrtTuChAOnes_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hv.length (.c 1))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ}
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length (.c 1)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (10 + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv (fun _ => 1) μ) := by
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog (fun _ => 1) hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν _
  exact Sr2lnkrexG.c (by simpa using h1)

end APSPResearch.Modular.SharedRows

end
end

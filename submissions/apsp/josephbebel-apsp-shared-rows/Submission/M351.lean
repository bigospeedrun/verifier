module

public import Submission.M10
public import Submission.M119
public import Submission.M131
public import Submission.M140
public import Submission.M142
public import Submission.M152
public import Submission.M160
public import Submission.M164
public import Submission.M165
public import Submission.M167
public import Submission.M169
public import Submission.M170
public import Submission.M186
public import Submission.M188
public import Submission.M346
public import Submission.M35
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
# W16(a) affine kind RAM, E0 pe: the value link (`ModSr2LayAffineKindRamE0PVal`)

Prefix `sr2lake0pv`.  At the input
`sr2lake0pvIn` read from the recipe layout (header, `M = max 1 μ_tot`, `z±`, `ns_j`), with the
exponent tables `sr2lake0pvL L n p` (`l_p[j] = ⌈|u_p j|⌉₊ · 17 (nF_j + nO_j)`) and `ck_p =
sr2lake0pmCk L n p`:

* `sr2lake0pv_BD`: `Π_β BDen β = rad^{E1} · 17^{E2}` (any layout);
* `sr2lake0pv_Lin`: `Σ_j l_p[j] ns_j = sr2lakqEmax lay u_p`;
* **`sr2lake0pv_Q`**, **`sr2lake0pv_P`**: `sr2lake0prQ/P = sr2lake0pmQ/P` of the denominators
  `sr2lake0pmDC`, `XDen`, `KDen`, `IDen` (and the numerators `A_c 2^{z⁻_p}`, `A_X`, `A_K`, `A_PI`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Any layout -/

section Any

variable (lay : Sr2lakLay)

theorem sr2lake0pv_tot (f : Sr2lakTy → ℕ) : lay.tot f = ∑ β ∈ range lay.nB, f (lay.ty β) := rfl

/-- `Π_β BDen β = rad^{2 (mF + mO + 2 nB)} · 17^{mF + JT + RHO}`. -/
theorem sr2lake0pv_BD :
    ∏ β ∈ range lay.nB, sr2lakqBDen lay β =
      sr2lagRad lay ^ (lay.mF + lay.mO + (lay.nB + lay.nB) + (lay.mF + lay.mO + (lay.nB + lay.nB))) *
        17 ^ (lay.mF + lay.JT + lay.RHO) := by
  unfold sr2lakqBDen
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  congr 2
  · simp only [Sr2lakLay.mF, Sr2lakLay.mO, sr2lake0pv_tot, mul_add, sum_add_distrib, ← mul_sum,
      sum_const, card_range, smul_eq_mul]
    ring
  · simp only [Sr2lakLay.mF, Sr2lakLay.JT, Sr2lakLay.RHO, sr2lake0pv_tot, ← sum_add_distrib]

/-- The derived denominators of any input with the layout's header values. -/
theorem sr2lake0pv_dens (x : Sr2lake0prIn) (hmF : x.mF = lay.mF) (hmO : x.mO = lay.mO)
    (hR : x.RHO = lay.RHO) (hnB : x.nB = lay.nB) (hJ : x.JT = lay.JT)
    (hrad : x.rad = sr2lagRad lay) :
    sr2lake0prDI x = sr2lakqIDen lay ∧ sr2lake0prDX x = sr2lakqXDen lay ∧
      sr2lake0prDK x = sr2lakqKDen lay ∧ sr2lake0prBD x = ∏ β ∈ range lay.nB, sr2lakqBDen lay β := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sr2lake0prDI sr2lakqIDen; rw [prod_const, card_range, hR]
  · unfold sr2lake0prDX sr2lakqXDen; rw [prod_const, card_range, hmF]
  · unfold sr2lake0prDK sr2lakqKDen sr2lake0prDI; rw [prod_const, card_range, hR, hmO]
  · unfold sr2lake0prBD sr2lake0prE1 sr2lake0prE2
    rw [prod_const, card_range, prod_const, card_range, sr2lake0pv_BD, hmF, hmO, hnB, hJ, hR, hrad]

end Any

/-! ## 2. The recipe layout -/

/-- The exponent table `l_p[j] = ⌈|u_p j|⌉₊ · 17 (nF_j + nO_j)`. -/
noncomputable def sr2lake0pvF (L : Sr2LaySpec) (n p k : ℕ) : ℕ :=
  ⌈|sr2laktrU L p k|⌉₊ * (17 * ((sr2lakTys L n k).nF + (sr2lakTys L n k).nO))

noncomputable def sr2lake0pvL (L : Sr2LaySpec) (n p : ℕ) : List ℕ :=
  List.ofFn fun j : Fin L.nb => sr2lake0pvF L n p j.val

theorem sr2lake0pvL_length (L : Sr2LaySpec) (n p : ℕ) : (sr2lake0pvL L n p).length = L.nb := by
  simp [sr2lake0pvL]

theorem sr2lake0pvL_getD (L : Sr2LaySpec) (n p : ℕ) {j : ℕ} (hj : j < L.nb) :
    (sr2lake0pvL L n p).getD j 0 = sr2lake0pvF L n p j := by
  simp [sr2lake0pvL, List.getD_eq_getElem?_getD, hj]

/-- **`Σ_j l_p[j] ns_j = Emax`.** -/
theorem sr2lake0pv_Lin (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) :
    sr2lake0prLin (sr2lake0pvL L n p) (sr2lakrflNs L n η N es) L.nb =
      sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p) := by
  unfold sr2lakqEmax
  have h := sr2lakzg_blk_sum L n η N es (sr2lake0pvF L n p)
  have e : ∀ β, ⌈|sr2laktrU L p ((sr2lakLay L n η N es).blkTy β)|⌉₊ *
      (17 * (((sr2lakLay L n η N es).ty β).nF + ((sr2lakLay L n η N es).ty β).nO)) =
      sr2lake0pvF L n p ((sr2lakLay L n η N es).blkTy β) := fun β => rfl
  simp only [e]
  rw [h, sr2lake0prLin, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sr2lake0pvL_getD L n p j.isLt, mul_comm]
  simp [sr2lakrflNs, j.isLt]

/-- The input read from the recipe layout, the mass total, the param block and the tests. -/
noncomputable def sr2lake0pvIn (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (a0 a1 ax ak ai LAY MT PARB M : ℕ) : Sr2lake0prIn where
  a0 := a0
  a1 := a1
  ax := ax
  ak := ak
  ai := ai
  LAY := LAY
  MT := MT
  PARB := PARB
  nB := (sr2lakLay L n η N es).nB
  mF := (sr2lakLay L n η N es).mF
  mO := (sr2lakLay L n η N es).mO
  RHO := (sr2lakLay L n η N es).RHO
  rad := sr2lagRad (sr2lakLay L n η N es)
  labS := (sr2lakLay L n η N es).labS
  labT := (sr2lakLay L n η N es).labT
  JT := (sr2lakLay L n η N es).JT
  M := M
  zp0 := sr2lake0Zp L n η N es 0
  zm0 := sr2lake0Zm L n η N es 0
  zp1 := sr2lake0Zp L n η N es 1
  zm1 := sr2lake0Zm L n η N es 1
  ns := sr2lakrflNs L n η N es

section Link

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (a0 a1 ax ak ai LAY MT PARB M : ℕ)

theorem sr2lake0pv_D (p : ℕ) (hp : p < 2) :
    (if p = 0 then
      sr2lake0prD0 L.nb (sr2lake0pvL L n 0) (sr2lake0pmCk L n 0)
        (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M)
    else sr2lake0prD1 L.nb (sr2lake0pvL L n 1) (sr2lake0pmCk L n 1)
        (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M)) =
      sr2lake0pmDC L n η N es M p := by
  obtain ⟨-, -, -, hBD⟩ := sr2lake0pv_dens (sr2lakLay L n η N es)
    (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M) rfl rfl rfl rfl rfl rfl
  interval_cases p
  · simp only [ite_true]
    unfold sr2lake0prD0 sr2lake0pmDC sr2lakqCDen
    rw [hBD]
    simp only [sr2lake0pvIn]
    rw [sr2lake0pv_Lin]
  · simp only [one_ne_zero, ite_false]
    unfold sr2lake0prD1 sr2lake0pmDC sr2lakqCDen
    rw [hBD]
    simp only [sr2lake0pvIn]
    rw [sr2lake0pv_Lin]

/-- **The value link for `Q`.** -/
theorem sr2lake0pv_Q :
    sr2lake0prQ L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1) (sr2lake0pmCk L n 0)
        (sr2lake0pmCk L n 1) (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M) =
      sr2lake0pmQ (sr2lake0pmDC L n η N es M 0) (sr2lake0pmDC L n η N es M 1)
        (sr2lakqXDen (sr2lakLay L n η N es)) (sr2lakqKDen (sr2lakLay L n η N es))
        (sr2lakqIDen (sr2lakLay L n η N es)) := by
  obtain ⟨hI, hX, hK, -⟩ := sr2lake0pv_dens (sr2lakLay L n η N es)
    (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M) rfl rfl rfl rfl rfl rfl
  have h0 := sr2lake0pv_D L n η N es a0 a1 ax ak ai LAY MT PARB M 0 (by norm_num)
  have h1 := sr2lake0pv_D L n η N es a0 a1 ax ak ai LAY MT PARB M 1 (by norm_num)
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  unfold sr2lake0prQ
  rw [h0, h1, hI, hX, hK]

/-- **The value link for `P`.** -/
theorem sr2lake0pv_P :
    sr2lake0prP L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1) (sr2lake0pmCk L n 0)
        (sr2lake0pmCk L n 1) (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M) =
      sr2lake0pmP (a0 * 2 ^ sr2lake0Zm L n η N es 0) (a1 * 2 ^ sr2lake0Zm L n η N es 1) ax ak ai
        (sr2lake0pmDC L n η N es M 0) (sr2lake0pmDC L n η N es M 1)
        (sr2lakqXDen (sr2lakLay L n η N es)) (sr2lakqKDen (sr2lakLay L n η N es))
        (sr2lakqIDen (sr2lakLay L n η N es)) := by
  obtain ⟨hI, hX, hK, -⟩ := sr2lake0pv_dens (sr2lakLay L n η N es)
    (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB M) rfl rfl rfl rfl rfl rfl
  have h0 := sr2lake0pv_D L n η N es a0 a1 ax ak ai LAY MT PARB M 0 (by norm_num)
  have h1 := sr2lake0pv_D L n η N es a0 a1 ax ak ai LAY MT PARB M 1 (by norm_num)
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  unfold sr2lake0prP
  rw [h0, h1, hI, hX, hK]
  rfl

end Link

/-! ## 3. The memory facts -/

section Mem

open Light

theorem sr2lake0pv_seg_left {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h : Seg μ a (l₁ ++ l₂)) :
    Seg μ a l₁ := fun i hi => by
  rw [h i (by simp; omega), List.getElem_append_left hi]

theorem sr2lake0pv_seg_right {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h : Seg μ a (l₁ ++ l₂))
    {i : ℕ} (hi : i < l₂.length) : μ (a + (l₁.length + i)) = l₂[i] := by
  rw [h _ (by simp; omega), List.getElem_append_right (by omega)]
  simp

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) {η : ℚ} (N : ℕ) (es : List ℕ) (a0 a1 ax ak ai LAY MT PARB : ℕ)

include hk hL in
/-- **The memory facts** of the fraction expressions, from the layout record at `LAY`, the mass
table at `MT` and the param block at `PARB`. -/
theorem sr2lake0pv_mem (hη : 0 ≤ η) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) {ν : ℕ → ℤ}
    (hlay : Seg ν LAY (sr2lakqLay (sr2lakLay L n η N es)))
    (hmt : Seg ν MT (sr2lakqMass (sr2lakLay L n η N es) inst π))
    (hpar : Seg ν PARB (sr2lake0Par L n η N es)) :
    Sr2lake0prMem (sr2lakrmNp L.nb) L.nb
      (sr2lake0pvIn L n η N es a0 a1 ax ak ai LAY MT PARB (max 1 (sr2lattMuTot inst))) ν := by
  have hdr : ∀ i, i < 28 → ν (LAY + i) =
      (((sr2lakqHdr (sr2lakLay L n η N es)).getD i 0 : ℕ) : ℤ) := fun i hi =>
    sr2lakqep_hdr hlay hi
  have hpl : (sr2lakrvPar L n η N es).length = sr2lakrmNp L.nb := sr2lakrv_par_length _ _ _ _ _
  have hZ : ∀ i (hi : i < 4), ν (PARB + (sr2lakrmNp L.nb + i)) =
      (sr2lake0Z L n η N es)[i]'(by simp [sr2lake0Z]; omega) := fun i hi => by
    have h := sr2lake0pv_seg_right (l₁ := sr2lakrvPar L n η N es) hpar
      (i := i) (by simp [sr2lake0Z]; omega)
    rw [hpl] at h
    exact h
  have hpar0 : Seg ν PARB (sr2lakrvPar L n η N es) := sr2lake0pv_seg_left hpar
  refine
    { nB := by have h := hdr 0 (by norm_num); simp [sr2lakqHdr] at h; exact h
      mF := by have h := hdr 8 (by norm_num); simp [sr2lakqHdr] at h; exact h
      mO := by have h := hdr 9 (by norm_num); simp [sr2lakqHdr] at h; exact h
      RHO := by have h := hdr 10 (by norm_num); simp [sr2lakqHdr] at h; exact h
      rad := by have h := hdr 17 (by norm_num); simp [sr2lakqHdr] at h; exact h
      labS := by have h := hdr 18 (by norm_num); simp [sr2lakqHdr] at h; exact h
      labT := by have h := hdr 19 (by norm_num); simp [sr2lakqHdr] at h; exact h
      JT := by have h := hdr 27 (by norm_num); simp [sr2lakqHdr] at h; exact h
      M := ?_
      zp0 := by have h := hZ 0 (by norm_num); simp [sr2lake0Z] at h; exact h
      zm0 := by have h := hZ 1 (by norm_num); simp [sr2lake0Z] at h; exact h
      zp1 := by have h := hZ 2 (by norm_num); simp [sr2lake0Z] at h; exact h
      zm1 := by have h := hZ 3 (by norm_num); simp [sr2lake0Z] at h; exact h
      ns := fun j hj => sr2lakrfle_ns hk hL n hη hpar0 hj }
  have hlen : (sr2lakqMass (sr2lakLay L n η N es) inst π).length =
      (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1 := by simp [sr2lakqMass]
  have h := hmt ((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT) (by omega)
  show ν (MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT) = _
  rw [h]
  simp [sr2lakqMass, sr2lake0pvIn]

end Mem

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, E0 pe: the result (`ModSr2LayAffineKindRamE0PRes`)

Prefix `sr2lake0px`. At the input `sr2lake0pxIn` (the five test values, the record, mass table
and param block addresses, `M = max 1 μ_tot`) the fraction expressions give `Q = sr2lake0pxQ`
and `8 P = 8 sr2lake0pxP`, and for a valid prefix:

* **`sr2lake0px_val`**: `(fam …).pe pre = 8 P / Q` (the int contracts `sr2lakq*_int`);
* **`sr2lake0px_Q_pos`**: `0 < Q`;
* **`sr2lake0px_lt`**: `8 P < Q · 2^E` and `size (8 P / Q) ≤ E` (`sr2lake0pb_pe_lt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Defs

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ) (LAY MT PARB : ℕ)

/-- The input of the fraction expressions. -/
noncomputable def sr2lake0pxIn : Sr2lake0prIn :=
  sr2lake0pvIn L n η N es (sr2lakqValC L n 0 η N es numR numI numJ w nP inst π pre)
    (sr2lakqValC L n 1 η N es numR numI numJ w nP inst π pre)
    (sr2lakqValX L n η N es numR numI numJ w nP inst π pre)
    (sr2lakqValK L n η N es numR numI numJ w nP inst π pre)
    (sr2lakqValI L n η N es numR numI numJ w nP inst π pre) LAY MT PARB (max 1 (sr2lattMuTot inst))

/-- `Q` at an input. -/
noncomputable def sr2lake0pxQ (x : Sr2lake0prIn) : ℕ :=
  sr2lake0prQ L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1) (sr2lake0pmCk L n 0)
    (sr2lake0pmCk L n 1) x

/-- `P` at an input. -/
noncomputable def sr2lake0pxP (x : Sr2lake0prIn) : ℕ :=
  sr2lake0prP L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1) (sr2lake0pmCk L n 0)
    (sr2lake0pmCk L n 1) x

end Defs

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ) (LAY MT PARB : ℕ)

/-- `Q > 0`. -/
theorem sr2lake0px_Q_pos :
    0 < sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) := by
  unfold sr2lake0pxQ sr2lake0pxIn
  rw [sr2lake0pv_Q]
  have hM : 0 < max 1 (sr2lattMuTot inst) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0 := sr2lake0pm_DC_pos L n η N es hM 0
  have h1 := sr2lake0pm_DC_pos L n η N es hM 1
  have hX : 0 < sr2lakqXDen (sr2lakLay L n η N es) := by unfold sr2lakqXDen; positivity
  have hK : 0 < sr2lakqKDen (sr2lakLay L n η N es) := by unfold sr2lakqKDen; positivity
  have hI : 0 < sr2lakqIDen (sr2lakLay L n η N es) := by unfold sr2lakqIDen; positivity
  unfold sr2lake0pmQ
  positivity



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
# W16(a) affine kind RAM, E0 pe: the prefix and the tests, instantiated (`ModSr2LayAffineKindRamE0PPre`)

Prefix `sr2lake0pa`.

* **`sr2lake0pa_pre`**: `sr2lake0pe_pre` with the record writer `QL` and the mass writer `QM`
  (the CSR moved to the new memory by `sr2lcmPreMove`);
* **`sr2lake0pa_test`**: a test procedure (`Sr2lakqProc`) at every memory that agrees below `SC`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A segment below `SC` is kept by a memory that agrees below `SC`. -/
theorem sr2lake0pa_seg {μ μ' : ℕ → ℤ} {a SC : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hl : a + l.length ≤ SC) (hk : ∀ b < SC, μ' b = μ b) : Seg μ' a l := fun i hi => by
  rw [hk _ (by omega)]; exact h i hi

/-- Digits below `SC` are kept likewise. -/
theorem sr2lake0pa_dig {μ μ' : ℕ → ℤ} {FR SC : ℕ} {pre : List ℕ} (h : Sr2lcDigitsAt μ FR pre)
    (hl : FR + pre.length ≤ SC) (hk : ∀ b < SC, μ' b = μ b) : Sr2lcDigitsAt μ' FR pre :=
  fun s hs => by rw [hk _ (by omega)]; exact h s hs

/-- The family's digit count and radix. -/
theorem sr2lake0pa_fam (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).nd =
        sr2lagND (sr2lakLay L n η N es) ∧
      (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).rad =
        sr2lagRad (sr2lakLay L n η N es) := by
  unfold sr2lakFam
  split <;> exact ⟨rfl, rfl⟩

/-- The header entries `labS`, `labT` of the record. -/
theorem sr2lake0pa_lab {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay)) :
    ν (LAY + 18) = lay.labS ∧ ν (LAY + 19) = lay.labT := by
  have h18 := sr2lakqep_hdr h (i := 18) (by norm_num)
  have h19 := sr2lakqep_hdr h (i := 19) (by norm_num)
  simp [sr2lakqHdr] at h18 h19
  exact ⟨h18, h19⟩

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}

section Pre

variable {lim : Limits} {P : Program} {dp m : ℕ} {o : Sr2lake0pcO} {η : ℚ}

set_option maxHeartbeats 1000000 in
/-- **The prefix, instantiated.** -/
theorem sr2lake0pa_pre (QL : Sr2lake0LayW S L n) (QM : Sr2lake0Mass S L n)
    (hcL : ∀ j < (QL.code η o.oL).length, P[o.oL + j]? = (QL.code η o.oL)[j]?)
    (hcM : ∀ j < (QM.code η o.oM).length, P[o.oM + j]? = (QM.code η o.oM)[j]?)
    {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {loc μ : ℕ → ℤ} {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP}
    {POOL SLOTS BASE PARB LAY MT : ℕ}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (hpv : loc (17 + m) = PARB) (h0 : loc 0 = N)
    (hA : (List.range 14).map loc = sr2lcArgs csr N nP POOL SLOTS)
    (hη : 0 < η) (hBP : BASE ≤ PARB) (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    (hLAY : LAY = PARB + sr2lake0Np L) (hMT : MT = LAY + (28 + 18 * (2 + L.nb)) + 36 * N)
    (hnB : (sr2lakLay L n η N es).nB ≤ 2 + L.nb + 2 * N)
    (hokL : (QL.need η [N]).Ok lim MT (dp + 1))
    (hokM : (QM.need η (sr2lkrwPs N numR numI numJ w)).Ok lim MT (dp + 1))
    (hsp : MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Ends lim P dp (sr2lake0pcPre m (sr2lake0Np L) L.nb o) ⟨loc, μ⟩
      (QL.T η N es + QM.T η N es + 60) fun σ =>
        Seg σ.mem LAY (sr2lakqLay (sr2lakLay L n η N es)) ∧
        Seg σ.mem MT (sr2lakqMass (sr2lakLay L n η N es) inst π) ∧
        (∀ a < LAY, σ.mem a = μ a) ∧ (∀ i < 18 + m, σ.loc i = loc i) ∧ σ.loc (18 + m) = LAY ∧
        σ.loc (18 + m + 1) = MT ∧
        σ.loc (18 + m + 2) = ((MT + (sr2lakLay L n η N es).labS *
          (sr2lakLay L n η N es).labT + 1 : ℕ) : ℤ) := by
  set lay := sr2lakLay L n η N es with hlay
  have hlen : (sr2lakqLay lay).length = 28 + 18 * lay.nB := sr2lakrfl_lay_len lay
  have hrec : LAY + (sr2lakqLay lay).length ≤ MT := by rw [hlen, hMT]; omega
  have hnp : PARB + sr2lakrmNp L.nb ≤ LAY := by rw [hLAY]; unfold sr2lake0Np; omega
  have hparL : Seg μ PARB (sr2lakrvPar L n η N es) := sr2lake0pv_seg_left hseg
  have hS1 := sr2lalb_labS_pos lay
  have hT1 := sr2lalb_labT_pos lay
  have hpre := sr2lake0pe_pre (m := m) (np := sr2lake0Np L) (nb := L.nb) (o := o) (d := dp)
    (lS := lay.labS) (lT := lay.labT) (A14 := sr2lcArgs csr N nP POOL SLOTS) (TM := QM.T η N es)
    (RL := fun μ1 => Seg μ1 LAY (sr2lakqLay lay) ∧ ∀ a < LAY, μ1 a = μ a)
    (RM := fun μ1 μ2 => Seg μ2 MT (sr2lakqMass lay inst π) ∧ ∀ a < MT, μ2 a = μ1 a)
    hpv h0 hA hLAY hMT hsp (by rw [hMT] at hsp; omega) hsw hd hS1 hT1
    (QL.meets η P o.oL hcL lim (dp + 1) N es μ PARB LAY MT hη hPre.dom hparL hnp hrec hokL)
    ?_ ?_
  · refine hpre.mono le_rfl fun σ ⟨μ1, ⟨hs1, hk1⟩, ⟨hs2, hk2⟩, hloc, h1, h2, h3⟩ => ?_
    refine ⟨sr2lake0pa_seg hs1 hrec hk2, hs2, fun a ha => (hk2 a (by omega)).trans (hk1 a ha),
      hloc, h1, h2, h3⟩
  · rintro μ1 ⟨hs1, hk1⟩
    have hkB : ∀ a < BASE, μ1 a = μ a := fun a ha => hk1 a (by omega)
    exact QM.meets η P o.oM hcM lim (dp + 1) N es numR numI numJ w nP inst μ1
      (sr2lcmPreMove hPre hkB) π POOL SLOTS LAY MT hη (sr2lcmPreMove_pre hPre hkB (by omega))
      hs1 hrec hokM
  · rintro μ1 μ2 ⟨hs1, -⟩ ⟨-, hk2⟩
    exact sr2lake0pa_lab (sr2lake0pa_seg hs1 hrec hk2)

end Pre

section Test

variable {lim : Limits} {P : Program} {dp : ℕ} {η : ℚ}

/-- **A test, instantiated**, at every memory that agrees with `μ₂` below `SC`. -/
theorem sr2lake0pa_test {val : Sr2lakqVal} (Q : Sr2lakqProc S L n val) {q : ℕ}
    (hc : ∀ j < (Q.code η q).length, P[q + j]? = (Q.code η q)[j]?)
    {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {μ2 : ℕ → ℤ} {FR LAY MT SC : ℕ} {pre : List ℕ}
    (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es))
    (hdg : Sr2lcDigitsAt μ2 FR pre) (hfr : FR + pre.length ≤ SC)
    (hs1 : Seg μ2 LAY (sr2lakqLay (sr2lakLay L n η N es)))
    (hl1 : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC)
    (hs2 : Seg μ2 MT (sr2lakqMass (sr2lakLay L n η N es) inst π))
    (hl2 : MT + (sr2lakqMass (sr2lakLay L n η N es) inst π).length ≤ SC)
    (hok : (Q.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1)) :
    ∀ μ', (∀ a < SC, μ' a = μ2 a) →
      Meets lim P q (dp + 1) [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ'
        (Q.T η N es) fun r μ'' =>
          r = (val η N es numR numI numJ w nP inst π pre : ℤ) ∧ ∀ a < SC, μ'' a = μ' a :=
  fun μ' hk => Q.meets η P q hc lim (dp + 1) N es numR numI numJ w nP inst π pre μ' FR LAY MT SC
    hη hdom hlen hlt (sr2lake0pa_dig hdg hfr hk) hfr (sr2lake0pa_seg hs1 hl1 hk) hl1
    (sr2lake0pa_seg hs2 hl2 hk) hl2 hok

end Test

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
# W16(a) affine kind RAM, E0 pe: the main `Meets` (`ModSr2LayAffineKindRamE0PMain`)

Prefix `sr2lake0pa`. **`sr2lake0pa_meets`**: the pe procedure meets its contract, under explicit
limit hypotheses (the sub-needs at `MT` and `SC`, the expression block `SC + D ≤ space`, the
word facts `Sr2lake0paW`). The time is the sum of the sub-times, the two expression times
`sr2lake0pgT` and `a1sKQT E` (`E = sr2lake0pbE`, the size bound of `pe`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `Q` expression of the recipe. -/
noncomputable def sr2lake0paEQ (L : Sr2LaySpec) (n : ℕ) : Sr2lnkrexE :=
  sr2lake0prEQ (sr2lakrmNp L.nb) L.nb (sr2lake0pmCk L n 0) (sr2lake0pmCk L n 1)
    (sr2lake0pvL L n 0) (sr2lake0pvL L n 1)

/-- The `8 P` expression of the recipe. -/
noncomputable def sr2lake0paEP (L : Sr2LaySpec) (n : ℕ) : Sr2lnkrexE :=
  sr2lake0prEP (sr2lakrmNp L.nb) L.nb (sr2lake0pmCk L n 0) (sr2lake0pmCk L n 1)
    (sr2lake0pvL L n 0) (sr2lake0pvL L n 1)

/-- The word facts of the expressions (at the input `x`, exponent `E`). -/
structure Sr2lake0paW (W : ℤ) (L : Sr2LaySpec) (n : ℕ) (x : Sr2lake0prIn) (E : ℕ) : Prop where
  wQ : ((2 * sr2lake0pxQ L n x + 1 : ℕ) : ℤ) ≤ W
  wP : ((2 * (sr2lake0pxQ L n x * 2 ^ E) + 2 : ℕ) : ℤ) ≤ W
  wz : ((2 ^ x.zm0 + x.zm0 + 2 ^ x.zm1 + x.zm1 + 1 : ℕ) : ℤ) ≤ W
  wc : ((17 * 2 ^ 17 + sr2lake0pmCk L n 0 + sr2lake0pmCk L n 1 + L.nb + 8 +
    (sr2lake0pvL L n 0).sum + (sr2lake0pvL L n 1).sum : ℕ) : ℤ) ≤ W
  wld : ((x.nB + x.mF + x.mO + x.RHO + x.rad + x.labS + x.labT + x.JT + x.M + x.zp0 + x.zm0 +
    x.zp1 + x.zm1 + ∑ j ∈ Finset.range L.nb, x.ns j : ℕ) : ℤ) ≤ W

theorem sr2lake0pa_ck_pos (L : Sr2LaySpec) (n p : ℕ) : 1 ≤ sr2lake0pmCk L n p := by
  unfold sr2lake0pmCk
  have : 0 < (if p = 0 then 4 else 2 : ℕ) := by split_ifs <;> norm_num
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}


/-- The code of the pe procedure. -/
noncomputable def sr2lake0paCode (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) (m : ℕ) (η : ℚ) (base : ℕ) : List Stmt :=
  sr2lake0pcCode m (sr2lake0Np L) L.nb base (sr2lake0paEQ L n) (sr2lake0paEP L n) (QL.code η)
    (QM.code η) ((QC 0 (by norm_num)).code η) ((QC 1 (by norm_num)).code η) (QX.code η)
    (QK.code η) (QI.code η)

/-- The locals of the main frame. -/
theorem sr2lake0pa_locs {A : List ℤ} (hA : A.length = 14) (len FR BASE PARB : ℤ) (es : List ℤ) :
    frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) 0 = frame A 0 ∧
    (List.range 14).map (frame (A ++ [len, FR, BASE] ++ es ++ [PARB])) = A ∧
    frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) 14 = len ∧
    frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) 15 = FR ∧
    frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) (17 + es.length) = PARB := by
  have e1 : ∀ i < 14, frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) i = frame A i := fun i hi => by
    rw [List.append_assoc, List.append_assoc, sr2lake0pf_frame_lt _ _ (by omega)]
  have e2 : ∀ i, frame (A ++ [len, FR, BASE] ++ es ++ [PARB]) (14 + i) =
      frame ([len, FR, BASE] ++ es ++ [PARB]) i := fun i => by
    rw [List.append_assoc, List.append_assoc, ← hA, sr2lake0pf_frame_app, List.append_assoc]
  refine ⟨e1 0 (by norm_num), ?_, by simpa using e2 0, by simpa using e2 1, ?_⟩
  · apply List.ext_getElem (by simp [hA])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [e1 i (by simpa using h1)]
    simp [frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · have := e2 (3 + es.length)
    rw [show 14 + (3 + es.length) = 17 + es.length by omega] at this
    rw [this]
    have h3 := sr2lake0pf_frame_app ([len, FR, BASE] ++ es) [PARB] 0
    simp only [List.length_append, List.length_cons, List.length_nil, add_zero] at h3
    rw [show 3 + es.length = es.length + (0 + 1 + 1 + 1) by omega, List.append_assoc] at *
    simpa [frame] using h3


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
# W16(a) affine kind RAM, wEdges: body run, helper lemmas (`ModSr2LayAffineKindRamEdDoneF`)

Prefix `sr2lake8`. Small lemmas for `sr2lake8_body_meets` (ModSr2LayAffineKindRamEdDoneFB):
* `sr2lake8_cls_end`: the class table of `Sr2lcEdgesLoc μ S C nb END ...` lies inside `[S, END)`;
* the layout-record fields at `LAY + 0, 1, 2, 18, 19`;
* `sr2lake8EB`, the runtime edge bound.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The runtime edge bound `numR · numJ · (labS · labT · 17^dX · 17^dZ)`. -/
def sr2lake8EB (numR numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  numR * numJ * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ)

/-- A cell of the class table is determined by `Sr2lcEdgesAt`. -/
theorem sr2lake8_cls_det {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {etup : Sr2lcEdge numR numJ nP → ℕ}
    {cls : List (ℕ × List ℕ)} {μ1 μ2 : ℕ → ℤ} {S C nb a : ℕ}
    (h1 : Sr2lcEdgesAt μ1 S C nb inst π F etup cls) (h2 : Sr2lcEdgesAt μ2 S C nb inst π F etup cls)
    (ha : C ≤ a) (hb : a < C + 1 + (1 + nb) * cls.length) : μ1 a = μ2 a := by
  obtain ⟨l1, -, -, -, -, c1, d1⟩ := h1
  obtain ⟨l2, -, -, -, -, c2, d2⟩ := h2
  by_cases h0 : a = C
  · subst h0; rw [c1, c2]
  · set q := a - C - 1 with hq
    have hnb : 0 < 1 + nb := by omega
    have hτ : q / (1 + nb) < cls.length := by
      rw [Nat.div_lt_iff_lt_mul hnb]
      have : (1 + nb) * cls.length = cls.length * (1 + nb) := Nat.mul_comm _ _
      omega
    have hd := Nat.div_add_mod q (1 + nb)
    have hr : q % (1 + nb) < 1 + nb := Nat.mod_lt _ hnb
    obtain ⟨p1, s1, t1⟩ := d1 _ hτ
    obtain ⟨p2, s2, t2⟩ := d2 _ hτ
    by_cases hr0 : q % (1 + nb) = 0
    · have : a = C + 1 + (1 + nb) * (q / (1 + nb)) := by omega
      rw [this, p1, p2]
    · have hrl : q % (1 + nb) - 1 < (cls[q / (1 + nb)]).2.length := by omega
      have : a = C + 1 + (1 + nb) * (q / (1 + nb)) + 1 + (q % (1 + nb) - 1) := by omega
      rw [this, t1 _ hrl, t2 _ (by omega)]

/-- The class table lies inside the stored region. -/
theorem sr2lake8_cls_end {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {etup : Sr2lcEdge numR numJ nP → ℕ}
    {cls : List (ℕ × List ℕ)} {μ : ℕ → ℤ} {S C nb END : ℕ}
    (h : Sr2lcEdgesLoc μ S C nb END inst π F etup cls) (hCS : C ≤ END) :
    C + 1 + (1 + nb) * cls.length ≤ END := by
  by_contra hc
  have h1 := h μ (fun _ _ _ => rfl)
  have h2 := h (Function.update μ END (μ END + 1)) (fun a _ ha => by
    rw [Function.update_of_ne (by omega)])
  have := sr2lake8_cls_det h1 h2 (a := END) hCS (by omega)
  rw [Function.update_self] at this
  omega

/-- The header of a stored frame (12 words) lies inside `[OUT, END)`. -/
theorem sr2lake8_hdr_in {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) : OUT + 12 ≤ END := by
  by_contra hc
  have h1 := h μ (fun _ _ _ => rfl)
  have h2 := h (Function.update μ (OUT + 11) (μ (OUT + 11) + 1)) (fun a _ ha2 => by
    rw [Function.update_of_ne (by omega)])
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e1, -⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e2, -⟩ := h2
  rw [Function.update_self] at e2
  omega

/-- REL transports along memories that agree below the end of REL. -/
theorem sr2lake8_rel_cong {μ μ' : ℕ → ℤ} {REL : ℕ} {lay : Sr2lakLay} {φ : Sr2lakDig lay}
    (h : Sr2lake4RelAt μ REL φ) (hag : ∀ a < sr2lake4RelEnd lay REL, μ' a = μ a) :
    Sr2lake4RelAt μ' REL φ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
  · have hm : (c + 1) * sr2lake4WT lay ≤ sr2lagNTb lay * sr2lake4WT lay :=
      Nat.mul_le_mul_right _ hc
    rw [hag _ (by unfold sr2lake4RelEnd; rw [Nat.add_mul] at hm; omega)]
    exact h1 c hc k hk
  · rw [hag _ (by unfold sr2lake4RelEnd; omega)]
    exact h2 k hk

/-- Layout record fields. -/
theorem sr2lake8_seg_fields {μ : ℕ → ℤ} {LAY : ℕ} {lay : Sr2lakLay}
    (h : Seg μ LAY (sr2lakqLay lay)) :
    μ LAY = (lay.nB : ℤ) ∧ μ (LAY + 1) = (lay.dX : ℤ) ∧ μ (LAY + 2) = (lay.dZ : ℤ) ∧
      μ (LAY + 18) = (lay.labS : ℤ) ∧ μ (LAY + 19) = (lay.labT : ℤ) := by
  have e : ∀ i, i < 28 → i < (sr2lakqLay lay).length := fun i hi => by
    simp [sr2lakqLay, sr2lakqHdr]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h 0 (e 0 (by norm_num)); simp only [Nat.add_zero] at this
    rw [this]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 1 (e 1 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 2 (e 2 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 18 (e 18 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 19 (e 19 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]

/-- The record has `28 + 18 nB` words. -/
theorem sr2lake8_lay_len (lay : Sr2lakLay) : (sr2lakqLay lay).length = 28 + 18 * lay.nB := by
  simp [sr2lakqLay, sr2lakqHdr, sr2lakqBlk, List.length_flatMap]
  omega

end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section

attribute [local simp] RamLib.toNat_add_ofNat RamLib.toNat_add_one

/-!
# W16(a) affine kind RAM, wEdges: the body run (`ModSr2LayAffineKindRamEdDoneFB`)

Prefix `sr2lake8`. `sr2lake8_body_meets`: the body `sr2lake8Body x` meets the wEdges post, given the
callees as call facts (frame, layout writer, points, REL, core; copy and power by their lemmas).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of the body, additive in the five callee times. -/
def sr2lake8T (x : Sr2lake8Ix) (TFr TLay TPt TRl TCo dX dZ EB NC : ℕ) : ℕ :=
  TFr + TLay + TPt + TRl + TCo + (dX * 75 + 100) + (dZ * 75 + 100) +
    sr2crCopySteps x.np + sr2crCopySteps (1 + 5 * EB) + sr2crCopySteps (1 + (1 + x.nTy) * NC) +
    12 * (x.dF + x.dL) + 2 * x.m + 2000

theorem sr2lake8_es_args (m : ℕ) (es : List ℕ) (hm : es.length = m) (σ : State)
    (h : ∀ i < m, σ.loc (17 + i) = (es.getD i 0 : ℤ)) :
    ((List.range m).map fun i => (v (17 + i) : Expr)).map (fun e => e.val σ) =
      es.map (fun e : ℕ => (e : ℤ)) := by
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [Expr.val, h i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < es.length)]

theorem sr2lake8_es_cost (m : ℕ) :
    (((List.range m).map fun i => (v (17 + i) : Expr)).map Expr.cost).sum = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp [Expr.cost]

set_option hygiene false in
local macro "s8side" : tactic => `(tactic| (simp (disch := ram_ne) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
  Function.update_of_ne, abs_le, -abs_mul, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, Limits.Addr,
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB] <;> omega))

set_option hygiene false in
local macro "s8setm " z:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| refine Ends.setValThen $z ?_ (by simp (disch := ram_ne) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
    Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB, $hs,*] <;> omega)
    (by light_time [sr2crCopySteps, sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost]))

set_option hygiene false in
local macro "s8set " z:term:max : tactic =>
  `(tactic| refine Ends.setValThen $z ?_ (by s8side) (by light_time [sr2crCopySteps, sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost]))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sr2lake8_body_meets {lim : Limits} {P : Program} {p d : ℕ} {x : Sr2lake8Ix}
    (hp : P[p]? = some (sr2lake8Body x)) (hcp : P[x.iCp]? = some sr2crCopyBody)
    {iDiv iPow iLog : ℕ}
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog sr2lake6P17E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR OUTC EDG : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {menu : List (List IncFactor × ℕ)} {lay : Sr2lakLay} (hnTy : lay.nTy = x.nTy)
    {φ : Sr2lakDig lay} {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    {bnd PB PA LAY SC PT RL O Bd EB NC WB TFr TLay TPt TRl TCo : ℕ}
    (hPB : EDG + bnd = PB) (hPA : PB + x.np = PA)
    (hLAY : PA + sr2lkrwBnd x.cF x.dF (sr2lkrwPs N numR numI numJ w) = LAY)
    (hSC : LAY + sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w) = SC)
    (hSCb : (sr2lakqLay lay).length ≤ sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w))
    (hPT : LAY + (sr2lakqLay lay).length = PT)
    (hRL : sr2lakptEnd2 PT numR nP numJ lay.nB lay.dX lay.dZ = RL)
    (hO : sr2lake4RelEnd lay RL = O) (hEB : sr2lake8EB numR numJ lay = EB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hEBc : (sr2lcEdges inst π F).card ≤ EB) (hNC : cls.length ≤ NC)
    (hbnd : 1 + 5 * EB + (1 + (1 + x.nTy) * NC) ≤ bnd)
    (hOUTC : OUTC < EDG) (hnp : LAY + x.np ≤ lim.space)
    (hSCw : (SC : ℤ) ≤ lim.word) (h4np : 4 ≤ x.np)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hsp : O + Bd ≤ lim.space) (hsp17 : O + sr2lake6P17D ≤ lim.space)
    (hWB : O + Bd + EB + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + x.np + x.nTy + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWF : (((x.cF + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dF + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWL : (((x.cL + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dL + 1) : ℕ) : ℤ) ≤ lim.word)
    (hFr : ∀ μ1 : ℕ → ℤ, (∀ a < LAY, μ1 a = μ a) → (∀ i < x.np, μ1 (LAY + i) = μ (PB + i)) →
      Meets lim P x.iFr (d + 1)
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PA : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(LAY : ℤ)])
        μ1 TFr
        (fun r μ' => ∃ END : ℕ, r = (END : ℤ) ∧ PA ≤ END ∧ END ≤ LAY ∧
          Sr2lcFrameLoc μ' PA END menu F ∧ ∀ a < PA, μ' a = μ1 a))
    (hLay : ∀ μ2 : ℕ → ℤ, (∀ a < PA, μ2 a = μ a) →
      Meets lim P x.iLay (d + 1) [((PB + 4 : ℕ) : ℤ), (LAY : ℤ), (SC : ℤ)] μ2 TLay
        (fun _ μ' => Seg μ' LAY (sr2lakqLay lay) ∧ ∀ a < LAY, μ' a = μ2 a))
    (hPts : ∀ μ4 : ℕ → ℤ, (∀ a < PA, μ4 a = μ a) → Seg μ4 LAY (sr2lakqLay lay) →
      Meets lim P x.iPts (d + 1) (sr2lakptArgs numR nP numJ POOL FR LAY PT) μ4 TPt
        (fun r μ' => r = (RL : ℤ) ∧ Sr2lakptAt μ' PT lay φ numR π ∧ ∀ a < PT, μ' a = μ4 a))
    (hRel : ∀ μ4 μ5 : ℕ → ℤ, (∀ a < PA, μ4 a = μ a) → Seg μ4 LAY (sr2lakqLay lay) →
      (∀ a < PT, μ5 a = μ4 a) → Sr2lakptAt μ5 PT lay φ numR π →
      Meets lim P x.iRel (d + 1) (sr2lake4RelArgs FR LAY RL) μ5 TRl
        (fun r μ' => r = (O : ℤ) ∧ Sr2lake4RelAt μ' RL φ ∧ ∀ a < RL, μ' a = μ5 a))
    (hCore : ∀ (μ4 μ5 μ6 : ℕ → ℤ) (BIN ROW END : ℕ), (∀ a < PA, μ4 a = μ a) →
      Seg μ4 LAY (sr2lakqLay lay) → (∀ a < PT, μ5 a = μ4 a) → Sr2lakptAt μ5 PT lay φ numR π →
      (∀ a < RL, μ6 a = μ5 a) → Sr2lake4RelAt μ6 RL φ →
      μ6 (PA + 5) = (BIN : ℤ) → μ6 (PA + 6) = (ROW : ℤ) → PA ≤ END → END ≤ LAY →
      Sr2lcFrameLoc μ6 PA END menu F →
      Meets lim P x.iCore (d + 1)
        (sr2lake6CoreArgs numR numJ nP BIN ROW (csr.L_OFF) POOL LAY lay.nTy
          (sr2lakptCXP PT numR nP numJ lay.nB) (sr2lakptCKP PT numR nP numJ lay.nB lay.dX)
          RL OUTC O EB) μ6 TCo
        (fun res μ' => ∃ CLS END' : ℕ, res = (END' : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧
          O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END' ∧ END' ≤ O + Bd ∧
          Sr2lcEdgesLoc μ' O CLS lay.nTy END' inst π F etup cls ∧
          ∀ a < O, a ≠ OUTC → μ' a = μ6 a)) :
    Meets lim P p d
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) μ
      (sr2lake8T x TFr TLay TPt TRl TCo lay.dX lay.dZ EB NC)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + bnd ∧
        Sr2lcEdgesLoc μ' EDG CLS lay.nTy END inst π F etup cls ∧
        ∀ a < EDG, a ≠ OUTC → μ' a = μ a) := by
  have hf0 : frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) 0 = N := by
    simp [frame, sr2lcArgs, sr2stCsrArgs, List.getD_cons_zero, List.getD_cons_succ]
  have hf9 : frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) 9 = csr.L_OFF := by
    simp [frame, sr2lcArgs, sr2stCsrArgs, List.getD_cons_zero, List.getD_cons_succ]
  have hf16 : frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) 16 = EDG := by
    simp [frame, sr2lcArgs, sr2stCsrArgs, List.getD_cons_zero, List.getD_cons_succ]
  have hAlen : (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)]).length = 17 := by
    simp [sr2lcArgs, sr2stCsrArgs]
  have hfR : ∀ i, frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) (17 + i) =
      (es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).getD i 0 := by
    intro i
    rw [List.append_assoc, frame, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      hAlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have hfPB : frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) (17 + x.m) = PB := by
    rw [hfR, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hm])]
    simp [hm]
  have hfes : ∀ i < x.m, frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) (17 + i) = (es.getD i 0 : ℤ) := by
    intro i hi
    rw [hfR, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hm]; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < es.length)]
  have hfv : ∀ i < 17, frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) i =
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)]).getD i 0 := by
    intro i hi
    rw [List.append_assoc, frame, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  refine Meets.of_body hp ?_
  unfold sr2lake8Body sr2lake8T sr2crCopySteps
  dsimp only
  generalize frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) = loc0 at hfv hfPB hfes ⊢
  have h0 : loc0 0 = N := by rw [hfv 0 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h1 : loc0 1 = numR := by rw [hfv 1 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h2 : loc0 2 = numI := by rw [hfv 2 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h3 : loc0 3 = numJ := by rw [hfv 3 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h4 : loc0 4 = ((2 ^ w : ℕ) : ℤ) := by rw [hfv 4 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h5 : loc0 5 = csr.T_TAB := by rw [hfv 5 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h6 : loc0 6 = csr.E_OFF := by rw [hfv 6 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h7 : loc0 7 = csr.E_I := by rw [hfv 7 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h8 : loc0 8 = csr.E_D := by rw [hfv 8 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h10 : loc0 10 = csr.L_VAL := by rw [hfv 10 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h13 : loc0 13 = SLOTS := by rw [hfv 13 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h9 : loc0 9 = csr.L_OFF := by rw [hfv 9 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h11 : loc0 11 = nP := by rw [hfv 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h12 : loc0 12 = POOL := by rw [hfv 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h14 : loc0 14 = FR := by rw [hfv 14 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h15 : loc0 15 = OUTC := by rw [hfv 15 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h16 : loc0 16 = EDG := by rw [hfv 16 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  obtain ⟨pX, hpX⟩ : ∃ p, 17 ^ lay.dX = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, 17 ^ lay.dZ = p := ⟨_, rfl⟩
  rw [hpX, hpZ] at hWB
  have hPAz : (PB : ℤ) + x.np = PA := by omega
  have hOle : RL ≤ O := by rw [← hO]; unfold sr2lake4RelEnd; omega
  have hRLle : PT ≤ RL := by rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; omega
  have hPAL : PA ≤ LAY := by omega
  have hLP : LAY ≤ PT := by omega
  have hPBA : PB ≤ PA := by omega
  have hOW : (O : ℤ) ≤ lim.word := by
    have : (O : ℤ) ≤ WB := by exact_mod_cast (by omega : O ≤ WB)
    omega
  have hPAO : PA ≤ O := by omega
  have hPAw : (PA : ℤ) ≤ lim.word := by
    have : (PA : ℤ) ≤ O := by exact_mod_cast hPAO
    omega
  have hPolyF : ∀ (loc : ℕ → ℤ) (μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) →
      (sr2lkrwPolyE x.cF x.dF).Gives lim ⟨loc, μm⟩
        ((sr2lkrwBnd x.cF x.dF (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ) := by
    intro loc μm hl
    have hh : ∀ i < 5, (⟨loc, μm⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
      intro i hi
      show loc i = _
      rw [hl i hi]
      interval_cases i <;> simp [h0, h1, h2, h3, h4]
    exact ⟨sr2lkrwPolyE_safe hh _ _ hWF, sr2lkrwPolyE_val hh _ _⟩
  have hPolyL : ∀ (loc : ℕ → ℤ) (μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) →
      (sr2lkrwPolyE x.cL x.dL).Gives lim ⟨loc, μm⟩
        ((sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ) := by
    intro loc μm hl
    have hh : ∀ i < 5, (⟨loc, μm⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
      intro i hi
      show loc i = _
      rw [hl i hi]
      interval_cases i <;> simp [h0, h1, h2, h3, h4]
    exact ⟨sr2lkrwPolyE_safe hh _ _ hWL, sr2lkrwPolyE_val hh _ _⟩
  generalize sr2lkrwBnd x.cF x.dF (sr2lkrwPs N numR numI numJ w) = bF at hPolyF hLAY
  generalize sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w) = bL at hPolyL hSC hSCb
  have hLAYz : (PA : ℤ) + bF = LAY := by omega
  have hSCz : (LAY : ℤ) + bL = SC := by omega
  have hdd : d < lim.depth := by omega
  ram_start (18 + x.m)
  ram_set (PA : ℤ) using hfPB
  ram_set_by (bF : ℤ) (hPolyF _ _ (fun i hi =>
    RamLib.updOff_lt (RamLib.lt_add_of_lt _ (Nat.lt_trans hi (by decide))) _))
  ram_set (LAY : ℤ)
  have hlen := sr2lake8_lay_len lay
  have hPTz : (LAY : ℤ) + 28 + 18 * lay.nB = PT := by omega
  have hLw : (LAY : ℤ) ≤ lim.word := by
    have : (LAY : ℤ) ≤ O := by exact_mod_cast (by omega : LAY ≤ O)
    omega
  have hPTw : (PT : ℤ) ≤ lim.word := by
    have : (PT : ℤ) ≤ O := by exact_mod_cast (by omega : PT ≤ O)
    omega
  have hRLw : (RL : ℤ) ≤ lim.word := by
    have : (RL : ℤ) ≤ O := by exact_mod_cast hOle
    omega
  have hEBw : (EB : ℤ) ≤ lim.word := by
    have : (EB : ℤ) ≤ WB := by exact_mod_cast (by omega : EB ≤ WB)
    omega
  have hAdd : ∀ (loc μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) → loc (18 + x.m + 2) = LAY →
      (v (18 + x.m + 2) +' sr2lkrwPolyE x.cL x.dL).Gives lim ⟨loc, μm⟩ (SC : ℤ) := by
    intro loc μm hl hb
    have hp := hPolyL loc μm hl
    refine ⟨⟨trivial, hp.1, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval]
      show |loc (18 + x.m + 2) + _| ≤ _
      rw [hb, hp.2, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval]
      show loc (18 + x.m + 2) + _ = _
      rw [hb, hp.2]; omega
  have hEBe : numR * numJ * lay.labS * lay.labT * pX * pZ = EB := by
    rw [← hEB]; unfold sr2lake8EB; rw [hpX, hpZ]; ring
  have hpXpos : 1 ≤ pX := by rw [← hpX]; exact Nat.one_le_pow _ _ (by norm_num)
  have hpZpos : 1 ≤ pZ := by rw [← hpZ]; exact Nat.one_le_pow _ _ (by norm_num)
  have hEBg : ∀ (loc μm : ℕ → ℤ), loc 1 = numR → loc 3 = numJ → loc (18 + x.m + 9) = lay.labS →
      loc (18 + x.m + 10) = lay.labT → loc (18 + x.m + 16) = pX → loc (18 + x.m + 17) = pZ →
      (v 1 *' v 3 *' v (18 + x.m + 9) *' v (18 + x.m + 10) *' v (18 + x.m + 16) *'
        v (18 + x.m + 17)).Gives lim ⟨loc, μm⟩ (EB : ℤ) := by
    intro loc μm l1 l3 l9 l10 l16 l17
    have n1 : numR * numJ ≤ numR * numJ * lay.labS := Nat.le_mul_of_pos_right _ hlabS
    have n2 : numR * numJ * lay.labS ≤ numR * numJ * lay.labS * lay.labT :=
      Nat.le_mul_of_pos_right _ hlabT
    have n3 : numR * numJ * lay.labS * lay.labT ≤ numR * numJ * lay.labS * lay.labT * pX :=
      Nat.le_mul_of_pos_right _ hpXpos
    have n4 : numR * numJ * lay.labS * lay.labT * pX ≤ EB := by
      rw [← hEBe]; exact Nat.le_mul_of_pos_right _ hpZpos
    have z1 : ((numR * numJ : ℕ) : ℤ) ≤ EB := by exact_mod_cast (by omega : numR * numJ ≤ EB)
    have z2 : ((numR * numJ * lay.labS : ℕ) : ℤ) ≤ EB := by
      exact_mod_cast (by omega : numR * numJ * lay.labS ≤ EB)
    have z3 : ((numR * numJ * lay.labS * lay.labT : ℕ) : ℤ) ≤ EB := by
      exact_mod_cast (by omega : numR * numJ * lay.labS * lay.labT ≤ EB)
    have z4 : ((numR * numJ * lay.labS * lay.labT * pX : ℕ) : ℤ) ≤ EB := by exact_mod_cast n4
    have z5 : ((numR * numJ * lay.labS * lay.labT * pX * pZ : ℕ) : ℤ) = EB := by exact_mod_cast hEBe
    push_cast at z1 z2 z3 z4 z5
    have p1 : (0 : ℤ) ≤ (numR : ℤ) * numJ := by positivity
    have p2 : (0 : ℤ) ≤ (numR : ℤ) * numJ * lay.labS := by positivity
    have p3 : (0 : ℤ) ≤ (numR : ℤ) * numJ * lay.labS * lay.labT := by positivity
    have p4 : (0 : ℤ) ≤ (numR : ℤ) * numJ * lay.labS * lay.labT * pX := by positivity
    simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, l1, l3, l9, l10, l16, l17, true_and, and_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, z5⟩ <;> rw [abs_le] <;> constructor <;> omega
  obtain ⟨A1, hA1⟩ : ∃ A, numR * nP = A := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, numR * numJ = A := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A, A1 * lay.nB = A := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A, A1 * lay.dX = A := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ A, A1 * lay.dZ = A := ⟨_, rfl⟩
  have zA1 : (numR : ℤ) * (nP : ℤ) = (A1 : ℤ) := by rw [← hA1]; push_cast; ring
  have zA2 : (numR : ℤ) * (numJ : ℤ) = (A2 : ℤ) := by rw [← hA2]; push_cast; ring
  have zA3 : (numR : ℤ) * (nP : ℤ) * (lay.nB : ℤ) = (A3 : ℤ) := by
    rw [← hA3, ← hA1]; push_cast; ring
  have zA4 : (numR : ℤ) * (nP : ℤ) * (lay.dX : ℤ) = (A4 : ℤ) := by
    rw [← hA4, ← hA1]; push_cast; ring
  have hCXP : sr2lakptCXP PT numR nP numJ lay.nB = PT + 3 + 2 * A1 + A2 + 2 * A3 := by
    unfold sr2lakptCXP sr2lakptEnd; rw [hA1, hA2, hA3]
  have hCKP : sr2lakptCKP PT numR nP numJ lay.nB lay.dX = PT + 3 + 2 * A1 + A2 + 2 * A3 + A4 := by
    unfold sr2lakptCKP sr2lakptEnd; rw [hA1, hA2, hA3, hA4]
  have hRLv : RL = PT + 3 + 2 * A1 + A2 + 2 * A3 + A4 + A5 := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; rw [hA1, hA2, hA3, hA4, hA5]
  have zCXP : ((sr2lakptCXP PT numR nP numJ lay.nB : ℕ) : ℤ) = PT + 3 + 2 * A1 + A2 + 2 * A3 := by
    rw [hCXP]; push_cast; ring
  have zCKP : ((sr2lakptCKP PT numR nP numJ lay.nB lay.dX : ℕ) : ℤ) =
      PT + 3 + 2 * A1 + A2 + 2 * A3 + A4 := by
    rw [hCKP]; push_cast; ring
  have hCKPw : ((sr2lakptCKP PT numR nP numJ lay.nB lay.dX : ℕ) : ℤ) ≤ lim.word := by
    have : (sr2lakptCKP PT numR nP numJ lay.nB lay.dX : ℤ) ≤ O := by
      exact_mod_cast (by omega : sr2lakptCKP PT numR nP numJ lay.nB lay.dX ≤ O)
    omega
  have hs1 : PB + x.np ≤ lim.space := by omega
  have hs2 : LAY + x.np ≤ lim.space := by omega
  have hs3 : PB + x.np ≤ LAY := by omega
  ram_call (sr2crCopy_meets hcp (SRC := PB) (DST := LAY) (n := x.np) (μ := μ)
    hs1 hs2 (Or.inl hs3) hsw) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
  intro r μ1 hR
  obtain ⟨-, rfl⟩ := hR
  have hfr := hFr (wrote μ LAY (fun t => μ (PB + t)) x.np) (fun a ha => wrote_rest (Or.inl ha))
    (fun i hi => wrote_done hi)
  have hesL : ∀ (loc μm : ℕ → ℤ), (∀ i < x.m, loc (17 + i) = loc0 (17 + i)) →
      ((List.range x.m).map fun i => (v (17 + i) : Expr)).map
        (fun e => e.val (⟨loc, μm⟩ : State)) = es.map (fun e : ℕ => (e : ℤ)) := by
    intro loc μm hl
    refine sr2lake8_es_args x.m es hm ⟨loc, μm⟩ (fun i hi => ?_)
    show loc (17 + i) = _
    rw [hl i hi, hfes i hi]
  ram_apply RamLib.Ends.offCall _ hfr hdd
  swap
  · intro r M2 hR
    obtain ⟨END, rfl, hPE, hEL, hLoc, hk2⟩ := hR
    have hEND := sr2lake8_hdr_in hLoc
    have hkM2 : ∀ a < PA, M2 a = μ a := fun a ha => by
      rw [hk2 a ha, wrote_rest (Or.inl (by omega))]
    ram_set_by (SC : ℤ) (hAdd _ _ (fun i hi =>
      RamLib.updOff_lt (RamLib.lt_add_of_lt _ (Nat.lt_trans hi (by decide))) _) (by ram_read []))
    ram_call ((hLay M2 hkM2)) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M3 hR
    obtain ⟨hseg, hk3⟩ := hR
    have hfld := sr2lake8_seg_fields hseg
    have f0 : M3 (LAY : ℤ).toNat = lay.nB := by rw [Int.toNat_natCast]; exact hfld.1
    have f1 : M3 ((LAY : ℤ) + 1).toNat = lay.dX := by
      rw [show ((LAY : ℤ) + 1).toNat = LAY + 1 by omega]; exact hfld.2.1
    have f2 : M3 ((LAY : ℤ) + 2).toNat = lay.dZ := by
      rw [show ((LAY : ℤ) + 2).toNat = LAY + 2 by omega]; exact hfld.2.2.1
    have f3 : M3 ((LAY : ℤ) + 18).toNat = lay.labS := by
      rw [show ((LAY : ℤ) + 18).toNat = LAY + 18 by omega]; exact hfld.2.2.2.1
    have f4 : M3 ((LAY : ℤ) + 19).toNat = lay.labT := by
      rw [show ((LAY : ℤ) + 19).toNat = LAY + 19 by omega]; exact hfld.2.2.2.2
    ram_set (lay.nB : ℤ) using f0, hfld.1, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (lay.dX : ℤ) using f1, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (lay.dZ : ℤ) using f2, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (lay.labS : ℤ) using f3, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (lay.labT : ℤ) using f4, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (PT : ℤ) using hPTz, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    have hag3 : ∀ a < PA, M3 a = μ a := fun a ha => by rw [hk3 a (by omega), hkM2 a ha]
    ram_call ((hPts M3 hag3 hseg)) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M4 hR
    obtain ⟨rfl, hpt, hk4⟩ := hR
    ram_call ((hRel M3 M4 hag3 hseg hk4 hpt)) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M5 hR
    obtain ⟨rfl, hrel, hk5⟩ := hR
    have hFA : Sr2lcFrameAt M5 PA menu F := hLoc M5 (fun a h1 h2 => by
      rw [hk5 a (by omega), hk4 a (by omega), hk3 a (by omega)])
    obtain ⟨BIN, ROW, hB5, hR5, -, -⟩ := sr2h2qdb_frame_tabs hFA
    have g5 : M5 ((PA : ℤ) + 5).toNat = BIN := by
      rw [show ((PA : ℤ) + 5).toNat = PA + 5 by omega]; exact hB5
    have g6 : M5 ((PA : ℤ) + 6).toNat = ROW := by
      rw [show ((PA : ℤ) + 6).toNat = PA + 6 by omega]; exact hR5
    ram_set (BIN : ℤ) using g5, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (ROW : ℤ) using g6, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    have hW1 : ((17 ^ lay.dX + lay.dX + 20 : ℕ) : ℤ) ≤ lim.word := by
      rw [hpX]; have : pX + lay.dX + 20 ≤ WB := by omega
      exact le_trans (by exact_mod_cast this) hWn
    have hW2 : ((17 ^ lay.dZ + lay.dZ + 20 : ℕ) : ℤ) ≤ lim.word := by
      rw [hpZ]; have : pZ + lay.dZ + 20 ≤ WB := by omega
      exact le_trans (by exact_mod_cast this) hWn
    have hP1 := sr2lake6_p17 (lim := lim) (P := P) (dp := d + 1) (p := x.iP17) (iDiv := iDiv)
      (iPow := iPow) (iLog := iLog) hp17 hdiv hpow hlog (d := lay.dX) (PB := O) (μ := M5)
      hsp17 hsw hW1 (by omega)
    ram_call (hP1) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M6 hR
    obtain ⟨hr6, hk6⟩ := hR
    rw [hpX] at hr6
    subst hr6
    have hP2 := sr2lake6_p17 (lim := lim) (P := P) (dp := d + 1) (p := x.iP17) (iDiv := iDiv)
      (iPow := iPow) (iLog := iLog) hp17 hdiv hpow hlog (d := lay.dZ) (PB := O) (μ := M6)
      hsp17 hsw hW2 (by omega)
    ram_call (hP2) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M7 hR
    obtain ⟨hr7, hk7⟩ := hR
    rw [hpZ] at hr7
    subst hr7
    ram_set_by (EB : ℤ) (hEBg _ _ (by ram_read [h1]) (by ram_read [h3]) (by ram_read [])
      (by ram_read []) (by ram_read []) (by ram_read []))
    ram_set ((sr2lakptCXP PT numR nP numJ lay.nB : ℕ) : ℤ) using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set ((sr2lakptCKP PT numR nP numJ lay.nB lay.dX : ℕ) : ℤ) using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    have hag7 : ∀ a < RL, M7 a = M4 a := fun a ha => by
      rw [hk7 a (by omega), hk6 a (by omega), hk5 a ha]
    have hrel7 : Sr2lake4RelAt M7 RL φ := sr2lake8_rel_cong hrel (fun a ha => by
      rw [hO] at ha; rw [hk7 a ha, hk6 a ha])
    have hcoreF := hCore M3 M4 M7 BIN ROW END hag3 hseg hk4 hpt hag7 hrel7
      (by rw [hk7 _ (by omega), hk6 _ (by omega)]; exact hB5)
      (by rw [hk7 _ (by omega), hk6 _ (by omega)]; exact hR5) hPE hEL
      (fun μ'' hag => hLoc μ'' (fun a h1 h2 => by
        rw [hag a h1 h2, hk7 a (by omega), hk6 a (by omega), hk5 a (by omega), hk4 a (by omega),
          hk3 a (by omega)]))
    ram_call (hcoreF) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M8 hR
    obtain ⟨CLS, END', rfl, hcl8, hOC, hCE, hEb, hloc8, hk8⟩ := hR
    rw [hnTy] at hloc8
    obtain ⟨lst, hnd, hfs, h0e, hq, hc0, hcτ⟩ := hloc8 M8 (fun _ _ _ => rfl)
    have hlc : lst.length = (sr2lcEdges inst π F).card := by
      rw [← List.toFinset_card_of_nodup hnd, hfs]
    have hcls := sr2lake8_cls_end hloc8 hCE
    have hmul : (1 + x.nTy) * cls.length ≤ (1 + x.nTy) * NC := Nat.mul_le_mul_left _ hNC
    have hlcz : (lst.length : ℤ) = ((sr2lcEdges inst π F).card : ℤ) := by exact_mod_cast hlc
    have hm0 : (0 : ℤ) ≤ (1 + (x.nTy : ℤ)) * cls.length := by positivity
    have hm1 : (1 + (x.nTy : ℤ)) * cls.length ≤ O := by
      have : (1 + x.nTy) * cls.length ≤ O := by omega
      exact_mod_cast this
    have hsumz : (EDG : ℤ) + 1 + 5 * lst.length + 1 + (1 + (x.nTy : ℤ)) * cls.length ≤ O := by
      have : EDG + 1 + 5 * lst.length + 1 + (1 + x.nTy) * cls.length ≤ O := by omega
      exact_mod_cast this
    ram_set (lst.length : ℤ) using h0e, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (CLS : ℤ) using hcl8, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set (cls.length : ℤ) using hc0, sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    ram_set ((EDG + 1 + 5 * lst.length : ℕ) : ℤ) using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    have hcp1 := (sr2crCopy_meets hcp (d := d + 1) (SRC := O) (DST := EDG) (n := 1 + 5 * lst.length)
      (μ := M8) (by omega) (by omega) (Or.inr (by omega)) hsw).mono_time
      (show sr2crCopySteps (1 + 5 * lst.length) ≤ sr2crCopySteps (1 + 5 * EB) by
        unfold sr2crCopySteps; omega)
    ram_call (hcp1) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M9 hR
    obtain ⟨-, rfl⟩ := hR
    have hcp2 := (sr2crCopy_meets hcp (d := d + 1) (SRC := CLS) (DST := EDG + 1 + 5 * lst.length)
      (n := 1 + (1 + x.nTy) * cls.length) (μ := wrote M8 EDG (fun t => M8 (O + t)) (1 + 5 * lst.length))
      (by omega) (by omega) (Or.inr (by omega)) hsw).mono_time
      (show sr2crCopySteps (1 + (1 + x.nTy) * cls.length) ≤ sr2crCopySteps (1 + (1 + x.nTy) * NC) by
        unfold sr2crCopySteps; omega)
    ram_call (hcp2) hdd using sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB
    intro r M10 hR
    obtain ⟨-, rfl⟩ := hR
    ram_apply RamLib.Ends.offStore OUTC (((EDG + 1 + 5 * lst.length : ℕ) : ℤ))
    · ram_side [sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB]
    · ram_side [sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB]
    · omega
    ram_apply RamLib.Ends.offSetAnyLast 0 ((((EDG + 1 + 5 * lst.length) + 1 + (1 + x.nTy) * cls.length : ℕ) : ℤ))
    · ram_side [sr2lakptArgs, sr2lake4RelArgs, sr2lake6CoreArgs, hnTy, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB]
    dsimp only
    refine ⟨EDG + 1 + 5 * lst.length, EDG + 1 + 5 * lst.length + 1 + (1 + x.nTy) * cls.length,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp (disch := ram_ne) [Expr.val, Function.update_of_ne, h15]
    · omega
    · omega
    · omega
    · rw [hnTy]
      try simp (disch := ram_ne) only [Expr.val, Function.update_of_ne, Function.update_self, h15,
        Int.toNat_natCast]
      intro μ'' hag
      set μs : ℕ → ℤ := fun a => if O ≤ a ∧ a < END' then M8 a else μ'' a with hμs
      have hEA : Sr2lcEdgesAt μs O CLS x.nTy inst π F etup cls :=
        hloc8 μs (fun a h1 h2 => by simp [hμs, h1, h2])
      have hnE : μs O = (lst.length : ℤ) := by
        obtain ⟨l', hn', hf', h0', -⟩ := hEA
        have : l'.length = lst.length := by
          rw [← List.toFinset_card_of_nodup hn', hf', hlc]
        rw [h0', this]
      have hcp' : ∀ i < 1 + 5 * lst.length, μ'' (EDG + i) = μs (O + i) := by
        intro i hi
        rw [hag (EDG + i) (by omega) (by omega), Function.update_of_ne (by ram_ne),
          wrote_rest (Or.inl (by omega)), wrote_done hi]
        simp only [hμs]; rw [if_pos (by omega)]
      have hcl' : ∀ i < 1 + (1 + x.nTy) * cls.length,
          μ'' (EDG + 1 + 5 * lst.length + i) = μs (CLS + i) := by
        intro i hi
        rw [hag _ (by omega) (by omega), Function.update_of_ne (by ram_ne), wrote_done hi]
        beta_reduce
        rw [wrote_rest (Or.inr (by omega))]
        simp only [hμs]; rw [if_pos (by omega)]
      exact sr2lake8_copy2 hEA hnE hcp' hcl'
    · intro a ha hne
      try simp (disch := ram_ne) only [Expr.val, Function.update_of_ne, Function.update_self, h15,
        Int.toNat_natCast]
      rw [wrote_rest (Or.inl (by omega)), wrote_rest (Or.inl (by omega)),
        hk8 a (by omega) hne, hk7 a (by omega), hk6 a (by omega), hk5 a (by omega),
        hk4 a (by omega), hk3 a (by omega), hkM2 a (by omega)]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at he
    rcases he with ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | ⟨i, -, rfl⟩) | rfl <;>
      trivial
  · rw [List.map_append, List.map_append, hesL _ _ (fun i hi => RamLib.updOff_lt (by omega) _)]
    simp (disch := ram_disch_lite) [sr2lcArgs, sr2stCsrArgs, Expr.val, RamLib.updOff_off, RamLib.updOff_base, RamLib.updOff_lt, RamLib.reduceOffGet, h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14, h15, h16] <;> omega
  ram_time [sr2crCopySteps, sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost]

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
# W16(a) affine wEdges: the family bridges (`ModSr2LayAffineKindRamEdDoneG7`)

Prefix `sr2lake8`. For the family `sr2lake2Fam S L n η N es inst π rd` (`rc = sr2laktrRc S L n`):
* `sr2lake8_fam_pos`: with `0 < numR`, `0 < numJ`, at each digit vector `φ` there is `φ'` with the
  same digits whose affine frame is the family frame, and the core's tables (labelling at the
  rows `⟨0, _⟩`) are the family's edge/class tables.
* `sr2lake8_fam_deg`: otherwise the family frame is the same affine frame, `etup = 0`, no tuples.
-/

namespace APSPResearch.Modular.SharedRows

section Fam

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w)

/-- The affine frame of the layout at digits `φ'`. -/
noncomputable def sr2lake8AffF (numR : ℕ) (φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es)) :
    Sr2lcFrame numR numJ nP :=
  sr2lakfFrame (sr2lagEnt ((sr2laktrRc S L n).lay η N es) ((sr2laktrRc S L n).M η N es) φ')
    ((sr2laktrRc S L n).lay η N es).t (sr2lagLoc' ((sr2laktrRc S L n).lay η N es) φ')
    (sr2lagPts ((sr2laktrRc S L n).lay η N es) φ' π) π

theorem sr2lake8_fam_pos (hR : 0 < numR) (hJ : 0 < numJ)
    (φ : Fin (sr2lake2Fam S L n η N es inst π rd).nd → Fin (sr2lake2Fam S L n η N es inst π rd).rad) :
    ∃ φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es), sr2lcDigits φ' = sr2lcDigits φ ∧
      (∀ (μ : ℕ → ℤ) (OUT END : ℕ) menu,
        Sr2lcFrameLoc μ OUT END menu ((sr2lake2Fam S L n η N es inst π rd).frame φ) ↔
          Sr2lcFrameLoc μ OUT END menu (sr2lake8AffF S L n η N es π numR φ')) ∧
      ∀ (μ : ℕ → ℤ) (EDG CLS nb END : ℕ),
        Sr2lcEdgesLoc μ EDG CLS nb END inst π (sr2lake8AffF S L n η N es π numR φ')
          (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).etup (sr2lake4Cls φ') →
        Sr2lcEdgesLoc μ EDG CLS nb END inst ((sr2lake2Fam S L n η N es inst π rd).pv π)
          ((sr2lake2Fam S L n η N es inst π rd).frame φ)
          ((sr2lake2Fam S L n η N es inst π rd).etup φ)
          (((sr2lake2Fam S L n η N es inst π rd).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) := by
  revert φ
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd = F
  rw [sr2lakFam_pos _ η N es inst π rd hR hJ] at hF
  subst hF
  intro φ
  refine ⟨φ, rfl, fun _ _ _ _ => Iff.rfl, fun μ EDG CLS nb END h => ?_⟩
  rw [sr2lakFamOf_pv]
  have hb := sr2lake6_cls_bridge φ inst π (sr2lake8AffF S L n η N es π numR φ) rd sr2lcξ0 ⟨0, hR⟩ ⟨0, hJ⟩
  exact hb ▸ h


theorem sr2lake8_fam_deg (hd : ¬ (0 < numR ∧ 0 < numJ))
    (φ : Fin (sr2lake2Fam S L n η N es inst π rd).nd → Fin (sr2lake2Fam S L n η N es inst π rd).rad) :
    ∃ φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es), sr2lcDigits φ' = sr2lcDigits φ ∧
      (∀ (μ : ℕ → ℤ) (OUT END : ℕ) menu,
        Sr2lcFrameLoc μ OUT END menu ((sr2lake2Fam S L n η N es inst π rd).frame φ) ↔
          Sr2lcFrameLoc μ OUT END menu (sr2lake8AffF S L n η N es π numR φ')) ∧
      ∀ (μ : ℕ → ℤ) (EDG CLS nb END : ℕ), μ EDG = 0 → μ CLS = 0 → EDG < END → CLS < END →
        EDG ≤ CLS →
        Sr2lcEdgesLoc μ EDG CLS nb END inst ((sr2lake2Fam S L n η N es inst π rd).pv π)
          ((sr2lake2Fam S L n η N es inst π rd).frame φ)
          ((sr2lake2Fam S L n η N es inst π rd).etup φ)
          (((sr2lake2Fam S L n η N es inst π rd).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) := by
  have hdeg : numR = 0 ∨ numJ = 0 := by omega
  revert φ
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd = F
  rw [sr2lakFam_deg _ η N es inst π rd hd] at hF
  subst hF
  intro φ
  refine ⟨φ, rfl, fun _ _ _ _ => Iff.rfl, fun μ EDG CLS nb END h0 h1 hE hC hED => ?_⟩
  exact sr2lake8_deg_post inst _ _ hdeg μ h0 h1 hE hC hED

end Fam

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
# W16(a) affine kind RAM, wEdges: the frame call fact (`ModSr2LayAffineKindRamEdDoneH2`)

Prefix `sr2lake9`. `sr2lake9_callFr`: the `hFr` hypothesis of `sr2lake8_body_meets`, from the
wFrame contract `Sr2lakrfWFrame` (the memory `μ1` of the call agrees with `μ` below `LAY`, and the
parameter block is copied to `LAY`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_callFr {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P R : Program}
    {iFr np cF dF : ℕ} {parOf : ℕ → List ℕ → List ℤ} {needF : List ℕ → Need}
    {TF : ℕ → List ℕ → ℕ} (hFrC : Sr2lakrfWFrame S L n η P iFr np cF dF parOf needF TF)
    {lim : Limits} {d N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS FR OUTC PB PA LAY : ℕ}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC)
    (hOA : OUTC ≤ PA) (hPA : PB + np = PA)
    (hLAY : PA + sr2lkrwBnd cF dF (sr2lkrwPs N numR numI numJ w) = LAY)
    (hseg : Seg μ PB (parOf N es)) (hlenp : (parOf N es).length ≤ np)
    (hok : (needF (sr2lkrwPs N numR numI numJ w)).Ok lim (LAY + np) d) :
    ∀ μ1 : ℕ → ℤ, (∀ a < LAY, μ1 a = μ a) → (∀ i < np, μ1 (LAY + i) = μ (PB + i)) →
      Meets lim (P ++ R) iFr d
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PA : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
          [(LAY : ℤ)]) μ1 (TF N es)
        (fun r μ' => ∃ END : ℕ, r = (END : ℤ) ∧ PA ≤ END ∧ END ≤ LAY ∧
          Sr2lcFrameLoc μ' PA END (sr2lakMenu L n)
            ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
          ∀ a < PA, μ' a = μ1 a) := by
  subst hLAY
  intro μ1 h1 h2
  have hb : ∀ a < OUTC, μ1 a = μ a := fun a ha => h1 a (by omega)
  have hPre1 := sr2lcmPreMove_pre hPre hb hOA
  have hseg1 : Seg μ1 (PA + sr2lkrwBnd cF dF (sr2lkrwPs N numR numI numJ w)) (parOf N es) := by
    intro i hi
    rw [h2 i (by omega)]
    exact hseg i hi
  have hok1 : (needF (sr2lkrwPs N numR numI numJ w)).Ok lim
      (PA + sr2lkrwBnd cF dF (sr2lkrwPs N numR numI numJ w) + np) d := by
    exact hok
  have hdig1 : Sr2lcDigitsAt μ1 FR (sr2lcDigits φ) := fun s hs => by
    rw [hb (FR + s) (by
      have : s < (sr2lcDigits φ).length := hs
      simp [sr2lcDigits] at this
      omega)]
    exact hdig s hs
  exact hFrC R lim d N es numR numI numJ w nP inst μ1 (sr2lcmPreMove hPre hb) π POOL SLOTS FR PA
    φ hPre1 hpe hdig1 (le_trans hFR hOA) hseg1 hok1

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
# W16(a) affine kind RAM, wEdges: the layout-writer call fact (`ModSr2LayAffineKindRamEdDoneH3`)

Prefix `sr2lake9`. `sr2lake9_callLay`: the `hLay` hypothesis of `sr2lake8_body_meets`, from
`Sr2lake0LayW.meets` (the original parameter block at `PB` lies below `PA`, so it is intact).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_callLay {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (QL : Sr2lake0LayW S L n)
    {η : ℚ} {P : Program} {base : ℕ}
    (hcode : ∀ j < (QL.code η base).length, P[base + j]? = (QL.code η base)[j]?)
    {lim : Limits} {d N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB PA LAY SC : ℕ} (hη : 0 < η)
    (hdom : S.dom (es.map (srExchRate N))) (hseg : Seg μ PB (sr2lake0Par L n η N es))
    (hPA : PB + sr2lake0Np L = PA) (hAL : PA ≤ LAY)
    (hSC : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC)
    (hok : (QL.need η [N]).Ok lim SC d) :
    ∀ μ2 : ℕ → ℤ, (∀ a < PA, μ2 a = μ a) →
      Meets lim P base d [((PB + 4 : ℕ) : ℤ), (LAY : ℤ), (SC : ℤ)] μ2 (QL.T η N es)
        (fun _ μ' => Seg μ' LAY (sr2lakqLay (sr2lakLay L n η N es)) ∧ ∀ a < LAY, μ' a = μ2 a) := by
  intro μ2 h2
  have hs2 : Seg μ2 PB (sr2lakrvPar L n η N es) := by
    intro i hi
    have hl : (sr2lakrvPar L n η N es).length ≤ sr2lake0Np L := by
      have := sr2lake0Par_length L n η N es
      simp only [sr2lake0Par, List.length_append] at this
      omega
    rw [h2 (PB + i) (by omega)]
    have := hseg i (by simp only [sr2lake0Par, List.length_append]; omega)
    rw [this]
    simp [sr2lake0Par, List.getElem_append_left hi]
  have hrm : PB + sr2lakrmNp L.nb ≤ LAY := by
    have : sr2lake0Np L = sr2lakrmNp L.nb + 4 := rfl
    omega
  exact QL.meets η P base hcode lim d N es μ2 PB LAY SC hη hdom hs2 hrm hSC hok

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
# W16(a) affine kind RAM, wEdges: the point-data call fact (`ModSr2LayAffineKindRamEdDoneH4`)

Prefix `sr2lake9`. `sr2lake9_callPts`: the `hPts` hypothesis of `sr2lake8_body_meets`, from
`Sr2lakptCoreSpec X` at `T = sr2lakptSk L.nb (sr2lakTys L n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A run in the first `S` cells is a run in the whole memory (same word and depth limits). -/
theorem sr2lake9_meets_space {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {P : Program} {p d : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets { lim with space := S } P p d vals μ T Q) : Meets lim P p d vals μ T Q := by
  obtain ⟨body, hb, σ', c, he, hc, hq⟩ := h
  exact ⟨body, hb, σ', c, APSPResearch.Frontier.Exec.of_space_le hS he, hc, hq⟩

theorem sr2lake9_callPts {X : Sr2lakptExt} (hX : Sr2lakptCoreSpec X) {L : Sr2LaySpec} {n : ℕ}
    {η : ℚ} {N : ℕ} {es : List ℕ} {P R : Program} {b : ℕ}
    (hcode : Sr2lakptCode (sr2lakptCCode X (sr2lakptSk L.nb (sr2lakTys L n))) P b)
    {lim : Limits} {d : ℕ} (hstd : Std lim) (hd : d + 1 + 12 ≤ lim.depth)
    (hty : ∀ β < (sr2lakLay L n η N es).nB,
      (sr2lakLay L n η N es).blkTy β < (sr2lakLay L n η N es).nTy)
    (hJT : (sr2lakLay L n η N es).JT ≤ (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).SP)
    {numJ nP : ℕ} (π : Fin numJ → Fin nP) {numR : ℕ} {μ : ℕ → ℤ} {POOL FR LAY PT PA : ℕ}
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + sr2lagND (sr2lakLay L n η N es) ≤ PA)
    (hLAY : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ PT)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPO : POOL + numJ ≤ PA)
    (hFRL : FR + sr2lagND (sr2lakLay L n η N es) ≤ PT)
    (hcw : PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
      sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ lim.space)
    (hPT : POOL + numJ ≤ PT) :
    ∀ μ4 : ℕ → ℤ, (∀ a < PA, μ4 a = μ a) → Seg μ4 LAY (sr2lakqLay (sr2lakLay L n η N es)) →
      Meets lim (P ++ R) b (d + 1) (sr2lakptArgs numR nP numJ POOL FR LAY PT) μ4
        (sr2lakptCTime X numR nP numJ (sr2lakLay L n η N es))
        (fun r μ' => r = (sr2lakptEnd2 PT numR nP numJ (sr2lakLay L n η N es).nB
            (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ : ℤ) ∧
          Sr2lakptAt μ' PT (sr2lakLay L n η N es) φ numR π ∧ ∀ a < PT, μ' a = μ4 a) := by
  intro μ4 h4 hseg
  have hsp : PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) ≤ lim.space := by omega
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hcwz : ((PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
      sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hcw) hsw
  have hstd' : Std { lim with space := PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) } :=
    ⟨by push_cast at hcwz ⊢; have := Nat.cast_nonneg (α := ℤ) (sr2lakptCWord X numR nP numJ
        (sr2lakLay L n η N es)); show _ ≤ lim.word; linarith, hc100⟩
  refine sr2lake9_meets_space hsp ?_
  refine hX (sr2lakptSk L.nb (sr2lakTys L n)) (sr2lakLay L n η N es) ⟨rfl, rfl⟩ P b hcode R
    { lim with space := PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) } (d + 1) φ π numR μ4 POOL FR LAY PT hstd' hd ?_ hFRL hseg hLAY ?_ hPT hty hJT le_rfl (by push_cast at hcwz ⊢; show _ ≤ lim.word; linarith)
  · intro s hs
    have hs' : s < (sr2lcDigits φ).length := hs
    have : (sr2lcDigits φ).length = sr2lagND (sr2lakLay L n η N es) := by simp [sr2lcDigits]
    rw [h4 (FR + s) (by omega)]
    exact hdig s hs
  · intro j
    rw [h4 (POOL + j.val) (by have := j.isLt; omega)]
    exact hpool j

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
# W16(a) affine kind RAM, wEdges: the REL call fact (`ModSr2LayAffineKindRamEdDoneH5`)

Prefix `sr2lake9`. `sr2lake9_callRel`: the `hRel` hypothesis of `sr2lake8_body_meets`, from
`Sr2lake4RelSpec` (the memory `μ5` agrees with `μ` below `OUTC`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_callRel {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ}
    {code : ℕ → List Stmt} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ}
    (hR : Sr2lake4RelSpec S L n η code need T) {P R : Program} {b : ℕ}
    (hcode : Sr2lakptCode code P b) {lim : Limits} {d N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS OUTC FR LAY PA PT RL : ℕ}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hOA : OUTC ≤ PA) (hAP : PA ≤ PT) (hPR : PT ≤ RL)
    (hFR : FR + sr2lagND (sr2lakLay L n η N es) ≤ OUTC)
    (hLAY : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ PT)
    (hok : (need [N, numR, numI, numJ, 2 ^ w]).Ok lim RL d) :
    ∀ μ4 μ5 : ℕ → ℤ, (∀ a < PA, μ4 a = μ a) → Seg μ4 LAY (sr2lakqLay (sr2lakLay L n η N es)) →
      (∀ a < PT, μ5 a = μ4 a) →
      Meets lim (P ++ R) b d (sr2lake4RelArgs FR LAY RL) μ5 (T N es)
        (fun r μ' => r = (sr2lake4RelEnd (sr2lakLay L n η N es) RL : ℤ) ∧
          Sr2lake4RelAt μ' RL φ ∧ ∀ a < RL, μ' a = μ5 a) := by
  intro μ4 μ5 h4 hseg h5
  have hb : ∀ a < OUTC, μ5 a = μ a := fun a ha => by rw [h5 a (by omega), h4 a (by omega)]
  have hPre5 := sr2lcmPreMove_pre hPre hb le_rfl
  have hdig5 : Sr2lcDigitsAt μ5 FR (sr2lcDigits φ) := fun s hs => by
    have : (sr2lcDigits φ).length = sr2lagND (sr2lakLay L n η N es) := by simp [sr2lcDigits]
    rw [hb (FR + s) (by omega)]
    exact hdig s hs
  have hseg5 : Seg μ5 LAY (sr2lakqLay (sr2lakLay L n η N es)) := fun i hi => by
    rw [h5 (LAY + i) (by omega)]; exact hseg i hi
  have hFR' : FR + sr2lagND ((sr2laktrRc S L n).lay η N es) ≤ RL := le_trans hFR (by omega)
  have hL' : LAY + (sr2lakqLay ((sr2laktrRc S L n).lay η N es)).length ≤ RL :=
    le_trans hLAY (by omega)
  exact hR P b hcode R lim d N es numR numI numJ w nP inst μ5 (sr2lcmPreMove hPre hb) π POOL SLOTS
    OUTC FR LAY RL φ hPre5 (by omega) hdig5 hFR' hseg5 hL' hok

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
# W16(a) affine kind RAM, wEdges: the top wrapper (`ModSr2LayAffineKindRamEdDoneH1`)

Prefix `sr2lake9`. `sr2lake9Wrap m iBody`: if `numR * numJ = 0` store `0` at `EDG` and `EDG + 1`,
set `[OUTC] := EDG + 1` and return `EDG + 2`; otherwise call the body (index `iBody`) with the same
`18 + m` arguments. `sr2lake9_wrap_meets`: the wrapper meets any post `Q` that holds for the body
call (positive case) and for the degenerate memory (degenerate case).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The top wrapper: locals `1 = numR`, `3 = numJ`, `15 = OUTC`, `16 = EDG`. -/
def sr2lake9Wrap (m iBody : ℕ) : Stmt :=
  .ite (.eq (v 1 *' v 3) (k 0))
    (.store (v 16) (k 0) ;; .store (v 16 +' k 1) (k 0) ;; .store (v 15) (v 16 +' k 1) ;;
      .set 0 (v 16 +' k 2))
    (.call iBody ((List.range (18 + m)).map fun i => (v i : Expr)) 0)

theorem sr2lake9_args_val (n : ℕ) (vals : List ℤ) (hlen : vals.length = n) (σ : State)
    (hσ : σ.loc = frame vals) :
    ((List.range n).map fun i => (v i : Expr)).map (fun e => e.val σ) = vals := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [Expr.val, hσ, frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem sr2lake9_args_cost (n : ℕ) :
    (((List.range n).map fun i => (v i : Expr)).map Expr.cost).sum = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp [Expr.cost]

theorem sr2lake9_wrap_meets {lim : Limits} {P : Program} {p d iBody m : ℕ}
    (hp : P[p]? = some (sr2lake9Wrap m iBody)) {vals : List ℤ} (hlen : vals.length = 18 + m)
    {μ : ℕ → ℤ} {Tb T : ℕ} {Q : ℤ → (ℕ → ℤ) → Prop} {EDG OUTC : ℕ}
    (hE : vals.getD 16 0 = (EDG : ℤ)) (hO : vals.getD 15 0 = (OUTC : ℤ)) (hOE : OUTC < EDG)
    (hsp : EDG + 2 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hprod : |vals.getD 1 0 * vals.getD 3 0| ≤ lim.word)
    (hpos : vals.getD 1 0 * vals.getD 3 0 ≠ 0 → Meets lim P iBody (d + 1) vals μ Tb Q)
    (hdeg : vals.getD 1 0 * vals.getD 3 0 = 0 →
      Q ((EDG : ℤ) + 2) (Function.update (Function.update (Function.update μ EDG 0) (EDG + 1) 0)
        OUTC ((EDG : ℤ) + 1)))
    (hT : Tb + (18 + m) + 40 ≤ T) : Meets lim P p d vals μ T Q := by
  refine Meets.of_body hp ?_
  have hw2 : ((EDG : ℤ) + 2) ≤ lim.word := by
    have : ((EDG + 2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have := Nat.cast_nonneg (α := ℤ) lim.space; linarith
  have hE0 : (0 : ℤ) ≤ EDG := Nat.cast_nonneg _
  unfold sr2lake9Wrap
  have hv1 : frame vals 16 = (EDG : ℤ) := hE
  have hv2 : frame vals 15 = (OUTC : ℤ) := hO
  have hv1' : vals[16]?.getD 0 = (EDG : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hE
  have hv2' : vals[15]?.getD 0 = (OUTC : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hO
  have hv3 : frame vals 1 * frame vals 3 = vals.getD 1 0 * vals.getD 3 0 := rfl
  have hfr : ∀ i, (frame vals i) = vals.getD i 0 := fun i => rfl
  have hv1 : frame vals 16 = (EDG : ℤ) := hE
  have hv2 : frame vals 15 = (OUTC : ℤ) := hO
  have hv1' : vals[16]?.getD 0 = (EDG : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hE
  have hv2' : vals[15]?.getD 0 = (OUTC : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hO
  refine Ends.ite (T - 6) ?_ ?_ ?_ ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val]
    refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · simpa [Op.eval, hfr] using hprod
    · simpa using hw0
  · intro hc
    have hc' : vals.getD 1 0 * vals.getD 3 0 = 0 := by
      simpa [Cond.Holds, Expr.val, Op.eval, hfr] using hc
    have hEa : EDG < lim.space := by omega
    have hEb : EDG + 1 < lim.space := by omega
    light_store EDG 0 using hv1, hv1'
    light_store (EDG + 1) 0 using hv1, hv1'
    light_store OUTC ((EDG : ℤ) + 1) using hv1, hv2, hv1', hv2'
    light_set ((EDG : ℤ) + 2) using hv1, hv1'
    have h0 : frame (setLocal vals 0 ((EDG : ℤ) + 2)) 0 = (EDG : ℤ) + 2 := by
      cases vals with
      | nil => simp [frame]
      | cons a l => simp [frame]
    show Q (frame (setLocal vals 0 ((EDG : ℤ) + 2)) 0) _
    rw [h0]
    exact hdeg hc'
  · intro hc
    have hc' : vals.getD 1 0 * vals.getD 3 0 ≠ 0 := by
      simpa [Cond.Holds, Expr.val, Op.eval, hfr] using hc
    obtain ⟨body, hb, hbe⟩ := hpos hc'
    refine Ends.callLast (Q := fun σ' => Q (σ'.loc 0) σ'.mem) (T' := Tb) ⟨body, hb, hbe⟩ ?_ ?_ ?_ ?_
    · intro r μ' hR; simpa using hR
    · refine ⟨fun e he => ?_, ?_⟩
      · simp only [List.mem_map] at he
        obtain ⟨i, -, rfl⟩ := he
        trivial
      · exact sr2lake9_args_val _ vals hlen _ rfl
    · exact hd
    · rw [sr2lake9_args_cost]; omega
  · simp [Cond.cost, Expr.cost]; omega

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
# W16(a) affine wEdges: assembling `Sr2lake2Cost` (`ModSr2LayAffineKindRamEdDoneG10`)

Prefix `sr2lake8`. Combinators for the cost field: `sr2lake8_cost_add` (a sum of two costs),
`sr2lake8_cost_of_le` (monotone), `sr2lake8_cost_const` (a constant, using `0 ≤ F − d`), and
`sr2lake8_pow_mulpow` (`x · y^c` with `x` within `sr2lcPow` and `y` polylog).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake8_pow_mono_K {C : ℝ} (hC : 0 ≤ C) {K K' : ℕ} (h : K ≤ K') {N : ℕ} (hN : 1 ≤ N)
    (r : ℚ) : sr2lcPow C K N r ≤ sr2lcPow C K' N r := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hl h
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) h2


theorem sr2lake8_pow_mulpow {x y c K m N : ℕ} {C B : ℝ} {r : ℚ}
    (hx : (x : ℝ) ≤ sr2lcPow C K N r) (hy : (y : ℝ) ≤ B * (Real.log (N : ℝ) + 1) ^ m)
    (hN : 1 ≤ N) : ((x * y ^ c : ℕ) : ℝ) ≤ sr2lcPow (C * B ^ c) (K + m * c) N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hyc : (y : ℝ) ^ c ≤ (B * (Real.log (N : ℝ) + 1) ^ m) ^ c := pow_le_pow_left₀ hy0 hy c
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hP : 0 ≤ sr2lcPow C K N r := le_trans hx0 hx
  push_cast
  have hF : (x : ℝ) * (y : ℝ) ^ c ≤ sr2lcPow C K N r * (B * (Real.log (N : ℝ) + 1) ^ m) ^ c :=
    mul_le_mul hx hyc (by positivity) hP
  refine hF.trans (le_of_eq ?_)
  unfold sr2lcPow
  rw [mul_pow, ← pow_mul]
  rw [pow_add]
  ring


section Cost

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}

theorem sr2lake8_cost_add {T1 T2 : ℚ → ℕ → List ℕ → ℕ} (h1 : Sr2lake2Cost S L n T1)
    (h2 : Sr2lake2Cost S L n T2) :
    Sr2lake2Cost S L n (fun η N es => T1 η N es + T2 η N es) := by
  intro η hη hηm
  obtain ⟨N1, C1, K1, hC1, h1⟩ := h1 η hη hηm
  obtain ⟨N2, C2, K2, hC2, h2⟩ := h2 η hη hηm
  refine ⟨max N1 (max N2 1), C1 + C2, max K1 K2, add_nonneg hC1 hC2, fun N es hN hdom => ?_⟩
  have hN' : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have a1 := h1 N es (le_trans (le_max_left _ _) hN) hdom
  have a2 := h2 N es (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) hdom
  push_cast
  rw [sr2lake8_pow_add]
  exact add_le_add (a1.trans (sr2lake8_pow_mono_K hC1 (le_max_left _ _) hN' _))
    (a2.trans (sr2lake8_pow_mono_K hC2 (le_max_right _ _) hN' _))

theorem sr2lake8_cost_mono {T1 T2 : ℚ → ℕ → List ℕ → ℕ} (h1 : Sr2lake2Cost S L n T1)
    (h : ∀ η N es, T2 η N es ≤ T1 η N es) : Sr2lake2Cost S L n T2 := by
  intro η hη hηm
  obtain ⟨N1, C1, K1, hC1, h1⟩ := h1 η hη hηm
  exact ⟨N1, C1, K1, hC1, fun N es hN hdom =>
    (Nat.cast_le.2 (h η N es)).trans (h1 N es hN hdom)⟩

end Cost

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
# W16(a) affine wEdges: cost field pieces (`ModSr2LayAffineKindRamEdDoneG11`)

Prefix `sr2lake8`. `sr2lake8_r_nonneg` (`0 ≤ F − d + kη η`), `sr2lake8_cost_const` (a constant is a
cost) and `sr2lake8_cost_Tc` (the core time at the caps is a cost, from `sr2lake8_Tc_pow`).
-/

namespace APSPResearch.Modular.SharedRows

section Cost

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

theorem sr2lake8_r_nonneg (hset : Sr2StepSetup S L) {xs : List ℚ} (hdom : S.dom xs) (η : ℚ)
    (hη : 0 < η) :
    0 ≤ sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η := by
  obtain ⟨parent, t, -, hinv⟩ := hset xs hdom
  have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h4 := hinv.B_gt
  have h5 := hinv.RXG; have h6 := hinv.X_le; have h7 := hinv.G_lt; have h9 := hinv.X_nonneg
  have h10 := hinv.d_pos; have h11 := hinv.k_pos
  have hσ := sr2LSlack_pos
  have hK : (0 : ℚ) ≤ sr2lakKη L n * η := by positivity
  have hFe : sr2fsF (S.st xs) = (S.st xs).R + (S.st xs).A + (S.st xs).B := rfl
  rw [hFe]
  linarith

theorem sr2lake8_cost_const (hset : Sr2StepSetup S L) (c : ℕ) :
    Sr2lake2Cost S L n (fun _ _ _ => c) := by
  intro η hη hηm
  refine ⟨1, c, 0, Nat.cast_nonneg _, fun N es hN hdom => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  unfold sr2lcPow
  simp only [pow_zero, mul_one]
  have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  nlinarith

include hk hL in
theorem sr2lake8_cost_Tc (CW CEt : ℕ) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    Sr2lake2Cost S L n (fun η N es => sr2lake8Tc CW CEt S L n η N es) := by
  intro η hη hηm
  obtain ⟨N0, C, hC, h⟩ := sr2lake8_Tc_pow hk hL n CW CEt hset hF hbig hbw hη hηm
  exact ⟨max N0 1, C, 3, hC, fun N es hN hdom =>
    h N es (le_trans (le_max_right _ _) hN) (le_trans (le_max_left _ _) hN) hdom⟩

end Cost

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section Defs
variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ) (LAY MT PARB : ℕ)
end Defs
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ) (LAY MT PARB : ℕ)
/-- **The value**: `pe pre = 8 P / Q`. -/
theorem sr2lake0px_val (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N))) (rd : Sr2lcRd numI w)
    (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).pe pre =
      8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) /
        sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) := by
  rw [sr2lake0pm_fam_pe, sr2lake0pm_pe L n η N es inst π rd pre
    (fun p hp => sr2lakqc_int_done S L n η N es hη hdom p hp inst π pre hlen hlt)
    (sr2lakqx_int_done S L n η N es hη hdom inst π pre hlen hlt)
    (sr2lakqk_int_done S L n η N es hη hdom inst π pre hlen hlt)
    (sr2lakqi_int_done S L n η N es hη hdom inst π pre hlen hlt)]
  unfold sr2lake0pxP sr2lake0pxQ sr2lake0pxIn
  rw [sr2lake0pv_Q, sr2lake0pv_P]
  rfl
include hk hL in
/-- **The bound**: `8 P < Q · 2^E` and `size (8 P / Q) ≤ E`. -/
theorem sr2lake0px_lt (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N))) (rd : Sr2lcRd numI w)
    (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) <
        sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) *
          2 ^ sr2lake0pbE L n η N es ∧
      Nat.size (8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) /
        sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)) ≤
          sr2lake0pbE L n η N es := by
  have hv := sr2lake0px_val (S := S) n inst π pre LAY MT PARB hη hdom rd hlen hlt
  have hb := sr2lake0pb_pe_lt hk hL n η N es inst π rd pre
  rw [← sr2lake0pm_fam_pe S, hv] at hb
  have hQ := sr2lake0px_Q_pos (L := L) n inst π pre LAY MT PARB (η := η) (N := N) (es := es)
  refine ⟨?_, Nat.size_le.2 hb⟩
  have := Nat.lt_mul_div_succ (8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)) hQ
  exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ hb)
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
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}
/-- The hypotheses `Sr2lake0pgOK` at the recipe input. -/
theorem sr2lake0pa_ok (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) {η : ℚ} (hη : 0 < η)
    {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) {lim : Limits}
    {PARB LAY MT SC : ℕ} (hLAY : LAY = PARB + sr2lake0Np L) (hMT : LAY + 28 ≤ MT)
    (hSC : SC = MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1)
    (hsp : SC ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : Sr2lake0paW lim.word L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)
      (sr2lake0pbE L n η N es)) :
    Sr2lake0pgOK lim.word lim.space SC (sr2lakrmNp L.nb) L.nb (sr2lake0pmCk L n 0)
      (sr2lake0pmCk L n 1) (sr2lake0pvL L n 0) (sr2lake0pvL L n 1)
      (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) ∧
    ((2 * (8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)) + 2 : ℕ) : ℤ) ≤
      lim.word := by
  have hlt8 := (sr2lake0px_lt hk hL n inst π pre LAY MT PARB hη hdom rd hlen hlt).1
  have hS := sr2lalb_labS_pos (sr2lakLay L n η N es)
  have hT := sr2lalb_labT_pos (sr2lakLay L n η N es)
  have hnp : sr2lake0Np L = sr2lakrmNp L.nb + 4 := rfl
  have hnp2 : L.nb ≤ sr2lakrmNp L.nb := by unfold sr2lakrmNp; omega
  have hrad : 2 ≤ sr2lagRad (sr2lakLay L n η N es) := by
    unfold sr2lagRad; have := Nat.factorial_pos (sr2lakLay L n η N es).nmax; omega
  set PP := sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) with hPP
  set QQ := sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) with hQQ
  have hP2 : ((2 * (8 * PP) + 2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show 2 * (8 * PP) + 2 ≤ 2 * (QQ * 2 ^ sr2lake0pbE L n η N es) + 2
      by omega)) hW.wP
  refine ⟨⟨?_, ?_, ?_, ?_, hsp, hsw, ?_, hS, hT, hrad, sr2lake0pa_ck_pos L n 0,
    sr2lake0pa_ck_pos L n 1, sr2lake0pvL_length L n 0, sr2lake0pvL_length L n 1, hW.wQ,
    le_trans (by exact_mod_cast (show 8 * PP ≤ 2 * (8 * PP) + 2 by omega)) hP2, hW.wz, hW.wc, hW.wld⟩, hP2⟩
  · show LAY + 28 ≤ SC; omega
  · show MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT < SC; omega
  · show PARB + _ + 4 ≤ SC; omega
  · show PARB + 4 + L.nb ≤ SC; omega
  · show 1 ≤ max 1 _; exact le_max_left _ _
set_option maxHeartbeats 4000000 in
/-- **The main `Meets`** of the pe procedure. -/
theorem sr2lake0pa_meets (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) {m : ℕ} {η : ℚ} {P : Program} {base : ℕ}
    (hcode : ∀ j < (sr2lake0paCode QC QX QK QI QL QM m η base).length,
      P[base + j]? = (sr2lake0paCode QC QX QK QI QL QM m η base)[j]?)
    {lim : Limits} {dp N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS FR BASE PARB : ℕ} {pre : List ℕ} {LAY MT SC D : ℕ}
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hbw : 1 ≤ sr2lakBw L n) (hm : es.length = m)
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) (hdg : Sr2lcDigitsAt μ FR pre)
    (hFR : FR + sr2lagND (sr2lakLay L n η N es) ≤ BASE) (hBP : BASE ≤ PARB)
    (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    (hLAY : LAY = PARB + sr2lake0Np L) (hMT : MT = LAY + (28 + 18 * (2 + L.nb)) + 36 * N)
    (hSC : SC = MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1)
    (hokL : (QL.need η [N]).Ok lim MT (dp + 1))
    (hokM : (QM.need η (sr2lkrwPs N numR numI numJ w)).Ok lim MT (dp + 1))
    (hok0 : ((QC 0 (by norm_num)).need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1))
    (hok1 : ((QC 1 (by norm_num)).need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1))
    (hokX : (QX.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1))
    (hokK : (QK.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1))
    (hokI : (QI.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1))
    (hDQ : 9 + sr2lnkrexDep (sr2lake0paEQ L n) ≤ D)
    (hDP : 9 + sr2lnkrexDep (sr2lake0paEP L n) ≤ D)
    (hsp : SC + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hdep : dp + 2 < lim.depth)
    (hW : Sr2lake0paW lim.word L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)
      (sr2lake0pbE L n η N es)) :
    Meets lim P base dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]) μ
      (QL.T η N es + QM.T η N es + 60 + ((QC 0 (by norm_num)).T η N es +
        (QC 1 (by norm_num)).T η N es + QX.T η N es + QK.T η N es + QI.T η N es + 35 +
        (100 + (1000 + sr2lake0pgT L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1)
          (sr2lake0pxIn L n η N es inst π pre LAY MT PARB)) +
         (100 + (200 + sr2lake0pgT L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1)
          (sr2lake0pxIn L n η N es inst π pre LAY MT PARB))) +
         a1sKQT (sr2lake0pbE L n η N es) + 40)))
      (fun res μ' => res = ((sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
        (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧ ∀ a < BASE, μ' a = μ a) := by
  have hF := sr2lake0pf_facts hcode
  have hnB : (sr2lakLay L n η N es).nB ≤ 2 + L.nb + 2 * N := by
    have := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hPre.dom
    have := Nat.log2_le_self N
    omega
  obtain ⟨l0, lA, l14, l15, lP⟩ := sr2lake0pa_locs (A := sr2lcArgs csr N nP POOL SLOTS) rfl
    (pre.length : ℤ) FR BASE PARB (es.map fun e : ℕ => (e : ℤ))
  rw [List.length_map, hm] at lP
  have hS1 := sr2lalb_labS_pos (sr2lakLay L n η N es)
  have hT1 := sr2lalb_labT_pos (sr2lakLay L n η N es)
  have hrecl : (sr2lakqLay (sr2lakLay L n η N es)).length = 28 + 18 * (sr2lakLay L n η N es).nB := sr2lakrfl_lay_len (sr2lakLay L n η N es)
  have hmasl : (sr2lakqMass (sr2lakLay L n η N es) inst π).length = (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1 := by simp [sr2lakqMass]
  have hparl : (sr2lake0Par L n η N es).length = sr2lake0Np L := sr2lake0Par_length L n η N es
  refine Meets.of_body hF.main ?_
  refine Ends.seq _ _ ((sr2lake0pa_pre (m := m) QL QM hF.cL hF.cM hPre lP (l0.trans rfl) lA hη
    hBP hseg hLAY hMT hnB hokL hokM (by omega) hsw (by omega)).mono le_rfl ?_) le_rfl
  rintro ⟨loc1, μ2⟩ ⟨hs1, hs2, hkμ, hloc, h1, h2, h3⟩
  dsimp only at hs1 hs2 hkμ hloc h1 h2 h3
  have hl1 : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC := by omega
  have hl2 : MT + (sr2lakqMass (sr2lakLay L n η N es) inst π).length ≤ SC := by omega
  have hfr : FR + pre.length ≤ SC := by omega
  have hdg2 : Sr2lcDigitsAt μ2 FR pre := sr2lake0pa_dig hdg (show FR + pre.length ≤ LAY by omega)
    hkμ
  have hTL : Sr2lake0peTL m loc1 (pre.length : ℤ) (FR : ℤ) (LAY : ℤ) (MT : ℤ) SC :=
    ⟨by rw [hloc 14 (by omega)]; exact l14, by rw [hloc 15 (by omega)]; exact l15, h1, h2,
      by rw [h3, hSC]⟩
  refine Ends.seq _ _ ((sr2lake0pe_tests (m := m) (SC := SC)
    (I := fun μ' => ∀ a < SC, μ' a = μ2 a) (fun μ' μ'' h1 h2 a ha => (h2 a ha).trans (h1 a ha))
    (fun _ _ => rfl) (by omega) hTL
    (sr2lake0pa_test (QC 0 (by norm_num)) hF.c0 hη hPre.dom hlen hlt hdg2 hfr hs1 hl1 hs2 hl2 hok0)
    (sr2lake0pa_test (QC 1 (by norm_num)) hF.c1 hη hPre.dom hlen hlt hdg2 hfr hs1 hl1 hs2 hl2 hok1)
    (sr2lake0pa_test QX hF.cX hη hPre.dom hlen hlt hdg2 hfr hs1 hl1 hs2 hl2 hokX)
    (sr2lake0pa_test QK hF.cK hη hPre.dom hlen hlt hdg2 hfr hs1 hl1 hs2 hl2 hokK)
    (sr2lake0pa_test QI hF.cI hη hPre.dom hlen hlt hdg2 hfr hs1 hl1 hs2 hl2 hokI)).mono le_rfl
    ?_) le_rfl
  rintro ⟨loc5, μ5⟩ ⟨hI5, hloc5, e3, e4, e5, e6, e7⟩
  dsimp only at hI5 hloc5 e3 e4 e5 e6 e7
  have hseg5 : Seg μ5 LAY (sr2lakqLay (sr2lakLay L n η N es)) := sr2lake0pa_seg hs1 hl1 hI5
  have hmas5 : Seg μ5 MT (sr2lakqMass (sr2lakLay L n η N es) inst π) := sr2lake0pa_seg hs2 hl2 hI5
  have hpar5 : Seg μ5 PARB (sr2lake0Par L n η N es) :=
    sr2lake0pa_seg (sr2lake0pa_seg hseg (show PARB + _ ≤ LAY by omega) hkμ)
      (show PARB + _ ≤ SC by omega) hI5
  have hmem := sr2lake0pv_mem hk hL n N es
    (sr2lakqValC L n 0 η N es numR numI numJ w nP inst π pre)
    (sr2lakqValC L n 1 η N es numR numI numJ w nP inst π pre)
    (sr2lakqValX L n η N es numR numI numJ w nP inst π pre)
    (sr2lakqValK L n η N es numR numI numJ w nP inst π pre)
    (sr2lakqValI L n η N es numR numI numJ w nP inst π pre) LAY MT PARB hη.le inst π hseg5 hmas5
    hpar5
  obtain ⟨hok, hw⟩ := sr2lake0pa_ok hk hL hη hPre.dom inst π (Sr2lcRd.ofCsr csr) hlen hlt hLAY
    (by omega) hSC (by omega) hsw hW
  have hsz := (sr2lake0px_lt hk hL n inst π pre LAY MT PARB hη hPre.dom (Sr2lcRd.ofCsr csr) hlen
    hlt).2
  refine (sr2lake0pa_tail (m := m) (base := base)
    (x := sr2lake0pxIn L n η N es inst π pre LAY MT PARB) (by omega) e3 e4 e5 e6 e7
    (by rw [hloc5 _ (by omega)]; exact h1) (by rw [hloc5 _ (by omega)]; exact h2)
    (by rw [hloc5 _ (by omega), hloc _ (by omega)]; exact lP)
    (by rw [hloc5 _ (by omega), h3, hSC]) hF.eQ hF.eP hF.div hF.pow hF.log hF.kq hDQ hDP hsp hsw
    hmem hok hw).mono ?_ ?_
  · have : a1sKQT (Nat.size (8 * sr2lake0pxP L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) /
        sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB))) ≤
        a1sKQT (sr2lake0pbE L n η N es) := by
      unfold a1sKQT; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    unfold sr2lake0pxP sr2lake0pxQ at this
    omega
  · rintro σ ⟨h0', hk'⟩
    refine ⟨?_, fun a ha => (hk' a (by omega)).trans ((hI5 a (by omega)).trans
      (hkμ a (by omega)))⟩
    rw [h0', sr2lake0px_val (S := S) n inst π pre LAY MT PARB hη hPre.dom _ hlen hlt]
    rfl
end APSPResearch.Modular.SharedRows

end
end

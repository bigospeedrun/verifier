module

public import Mathlib
public import Submission.M110
public import Submission.M116
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M134
public import Submission.M165
public meta import Submission.M3
public import Submission.M40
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
# W16(a) affine kind, piece D: key classes (`ModSr2LayAffineKindOKKey`)

Prefix `sr2lakok`. At a digit vector `φ`:
* `sr2lakok_point_eq`: a point is determined by its invariant fields (`US, OvS, UT, OvT`), its
  labels and its common words `U, V` (the frames are bijections: the own description's relative
  map is the identity, `sr2lalr_relF/relO` + `sr2lalr_srcF_own/srcO_own`, then
  `sr2lal_pool_eq/row_eq`);
* `sr2lakok_canon_eq`: hence by its invariant fields, canonical keys `CA, CB`, labels and
  canonical transporters `CX, CK` (`sr2lalr_tupleMap`);
* `sr2lakok_class_card`: if equal bin and row give equal invariant fields and canonical keys
  (piece B: `sr2lalk_binrow` + `sr2lalk_names` + `sr2lalk_key`), every key class has at most
  `labS · labT · 17^dX · 17^dZ` points;
* `sr2lakok_keycls`: the `keycls` field of any family whose good frames have this property,
  given the layout fact `labS · labT · 17^{dX + dZ} ≤ sr2lcPow C0 K0 N (k + σ/4 + η)` (piece C).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Point

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **A point is determined by its invariant fields, labels and common words.** -/
theorem sr2lakok_point_eq {v a v' a' : ℕ} (hus : sr2lagUS lay a = sr2lagUS lay a')
    (hovs : sr2lagOvS lay a = sr2lagOvS lay a') (hut : sr2lagUT lay v = sr2lagUT lay v')
    (hovt : sr2lagOvT lay v = sr2lagOvT lay v') (hls : sr2lagLabS lay a = sr2lagLabS lay a')
    (hlt : sr2lagLabT lay v = sr2lagLabT lay v') (hU : sr2lagU φ v a = sr2lagU φ v' a')
    (hV : sr2lagV φ v a = sr2lagV φ v' a') : v = v' ∧ a = a' := by
  set τ0 : Sr2lagTb := ⟨sr2lagLabS lay a', sr2lagLabT lay v', sr2lagLabS lay a,
    sr2lagLabT lay v, 0, 0⟩
  have hu : sr2lagU φ v a = (sr2lagAct φ).F 0 (sr2lagU φ v' a') := by
    rw [(sr2lagAct φ).F_zero]; exact hU
  have hv : sr2lagV φ v a = (sr2lagAct φ).O 0 0 (sr2lagV φ v' a') := by
    rw [(sr2lagAct φ).O_zero]; exact hV
  have hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ, i < 17 →
      sr2lagPhysF lay v a β p (i : ZMod 17) = sr2lagPhysF lay v' a' β p (i : ZMod 17) := by
    intro β hβ p hp i hi
    rw [sr2lalr_relF φ τ0 hu rfl rfl (sr2lalr_vec_zero _) hβ hp,
      sr2lalr_srcF_own φ τ0 hls.symm rfl hp hi]
  have hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ, i < 17 →
      sr2lagPhysO lay v a β p (i : ZMod 17) = sr2lagPhysO lay v' a' β p (i : ZMod 17) := by
    intro β hβ p hp i hi
    rw [sr2lalr_relO φ τ0 hv rfl rfl rfl rfl (sr2lalr_vec_zero _) (sr2lalr_vec_zero _) hβ hp,
      sr2lalr_srcO_own φ τ0 hls.symm hlt.symm rfl rfl hp hi]
  exact ⟨sr2lal_row_eq lay hut hovt hlt (fun β hβ p hp i hi _ => hF β hβ p hp i hi)
      (fun β hβ p hp i hi _ => hO β hβ p hp i hi),
    sr2lal_pool_eq lay hus hovs hls (fun β hβ p hp i hi _ => hF β hβ p hp i hi)
      (fun β hβ p hp i hi _ => hO β hβ p hp i hi)⟩

/-- **A point is determined by its invariant fields, canonical keys, labels and canonical
transporters.** -/
theorem sr2lakok_canon_eq {v a v' a' : ℕ} (hus : sr2lagUS lay a = sr2lagUS lay a')
    (hovs : sr2lagOvS lay a = sr2lagOvS lay a') (hut : sr2lagUT lay v = sr2lagUT lay v')
    (hovt : sr2lagOvT lay v = sr2lagOvT lay v') (hls : sr2lagLabS lay a = sr2lagLabS lay a')
    (hlt : sr2lagLabT lay v = sr2lagLabT lay v')
    (hA : sr2lagCA φ (sr2lagU φ v a) = sr2lagCA φ (sr2lagU φ v' a'))
    (hB : sr2lagCB φ (sr2lagU φ v a) (sr2lagV φ v a) = sr2lagCB φ (sr2lagU φ v' a') (sr2lagV φ v' a'))
    (hX : sr2lagCX φ (sr2lagU φ v a) = sr2lagCX φ (sr2lagU φ v' a'))
    (hK : sr2lagCK φ (sr2lagU φ v a) (sr2lagV φ v a) = sr2lagCK φ (sr2lagU φ v' a') (sr2lagV φ v' a')) :
    v = v' ∧ a = a' := by
  obtain ⟨h1, h2⟩ := sr2lalr_tupleMap φ hA hB
  rw [hX, sub_self, (sr2lagAct φ).F_zero] at h1
  rw [hX, hK, sub_self, sub_self, (sr2lagAct φ).O_zero] at h2
  exact sr2lakok_point_eq φ hus hovs hut hovt hls hlt h1.symm h2.symm

end Point

/-! ## Counting a key class -/

section Count

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}

/-- The class signature of a point: labels and canonical transporters. -/
def sr2lakokSig (P : Fin numR × Fin nP) :
    Fin lay.labS × Fin lay.labT × (Fin lay.dX → ZMod 17) × (Fin lay.dZ → ZMod 17) :=
  (⟨sr2lagLabS lay P.2.val, Nat.mod_lt _ (sr2lalb_labS_pos lay)⟩,
    ⟨sr2lagLabT lay P.1.val, Nat.mod_lt _ (sr2lalb_labT_pos lay)⟩,
    sr2lagCX φ (sr2lagU φ P.1.val P.2.val),
    sr2lagCK φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val))

/-- **Key classes are small**: any set of points with pairwise equal invariant fields and
canonical keys has at most `labS · labT · 17^dX · 17^dZ` elements. -/
theorem sr2lakok_class_card (C : Finset (Fin numR × Fin nP))
    (hC : ∀ P ∈ C, ∀ Q ∈ C, sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧
      sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA φ (sr2lagU φ P.1.val P.2.val) = sr2lagCA φ (sr2lagU φ Q.1.val Q.2.val) ∧
      sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val) =
        sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val)) :
    C.card ≤ lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := by
  have hinj : Set.InjOn (sr2lakokSig φ) (C : Set (Fin numR × Fin nP)) := by
    intro P hP Q hQ he
    simp only [sr2lakokSig, Prod.mk.injEq] at he
    obtain ⟨hls, hlt, hX, hK⟩ := he
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC P hP Q hQ
    obtain ⟨hv, ha⟩ := sr2lakok_canon_eq φ h1 h2 h3 h4 (congrArg Fin.val hls) (congrArg Fin.val hlt)
      h5 h6 hX hK
    exact Prod.ext (Fin.ext hv) (Fin.ext ha)
  calc C.card ≤ (univ : Finset (Fin lay.labS × Fin lay.labT × (Fin lay.dX → ZMod 17) ×
        (Fin lay.dZ → ZMod 17))).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := by
        simp [Fintype.card_prod, ZMod.card, mul_assoc]

end Count

/-- **The `keycls` field** of a family whose good frames identify, within a bin-and-row class,
the invariant fields and canonical keys of the geometry at `φ' φ`. -/
theorem sr2lakok_keycls {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ}
    {numR numJ w nP : ℕ} (fam : Sr2lcFam numR numJ w nP) {lay : Sr2lakLay}
    (φ' : (Fin fam.nd → Fin fam.rad) → Sr2lakDig lay)
    (hkey : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ P Q : Fin numR × Fin fam.nPv,
      (fam.frame φ).bin P = (fam.frame φ).bin Q → (fam.frame φ).row P = (fam.frame φ).row Q →
      sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧
      sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA (φ' φ) (sr2lagU (φ' φ) P.1.val P.2.val) =
        sr2lagCA (φ' φ) (sr2lagU (φ' φ) Q.1.val Q.2.val) ∧
      sr2lagCB (φ' φ) (sr2lagU (φ' φ) P.1.val P.2.val) (sr2lagV (φ' φ) P.1.val P.2.val) =
        sr2lagCB (φ' φ) (sr2lagU (φ' φ) Q.1.val Q.2.val) (sr2lagV (φ' φ) Q.1.val Q.2.val))
    (hK : ((lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η)) :
    Sr2lakoKeycls L N es η C0 K0 fam := by
  intro φ hφ D
  refine le_trans ?_ hK
  exact_mod_cast sr2lakok_class_card (nP := fam.nPv) (φ' φ) _ fun P hP Q hQ => by
    simp only [mem_filter, mem_univ, true_and] at hP hQ
    exact hkey φ hφ P Q (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm)

/-! ## The geometry frame -/

section Geo

variable {lay : Sr2lakLay} (M : ℕ) (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
  (π : Fin numJ → Fin nP)

/-- **Equal bin and row in the geometry frame** give equal invariant fields and canonical keys
(piece B's `sr2lalk_binrow`, `sr2lalk_names`, `sr2lalk_key`; the hypotheses are piece A's
`sr2lag_locOK`, `sr2lag_y_lt`, `sr2lag_cov` and the rank bound). -/
theorem sr2lakok_geo_key
    (hloc : Sr2lakLocOK (sr2lagEnt lay M φ) (sr2lagLoc' lay φ))
    (hy : ∀ P : Fin numR × Fin nP, ∀ s < lay.t, ∀ g < (sr2lnkfUs (sr2lagEnt lay M φ)).length,
      ∀ c < (sr2lagLoc' lay φ).kk g,
      (sr2lagPts lay φ π).y P s g c < ((sr2lagLoc' lay φ).R g).A * ((sr2lagLoc' lay φ).R g).B)
    (hcov : ∀ β < lay.nB, ∃ s < lay.t, ∃ g < (sr2lnkfUs (sr2lagEnt lay M φ)).length,
      ∃ c < sr2lagKK φ g, sr2lagSlotBlk φ s g c = some β)
    (hrk : ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr lay)
    (P Q : Fin numR × Fin nP)
    (hbin : (sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).bin P =
      (sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).bin Q)
    (hrow : (sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).row P =
      (sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).row Q) :
    sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧ sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA φ (sr2lagU φ P.1.val P.2.val) = sr2lagCA φ (sr2lagU φ Q.1.val Q.2.val) ∧
      sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val) =
        sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val) := by
  obtain ⟨ho, hr, hyy⟩ := sr2lalk_binrow hloc hy hbin hrow
  exact sr2lalk_key φ π hrk ho hr (sr2lalk_names φ π hcov hyy)

end Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece D: assembly of the math half (`ModSr2LayAffineKindDone`)

Prefix `sr2lakd`. For any geometry map `geo : Sr2lakGeoMap` (in particular
`sr2lagGeoMap (sr2lakRecipe S L n)` once piece C defines the recipe):

* `Sr2lakdPos …  fd`: the per-instance obligations of a positive family datum
  (`0 < numR`, `0 < numJ`) at good digits:
  - `frame` (piece A: from `sr2lakFamOf_frameOK` with `Sr2lakLocOK`/`Sr2lakPtsOK`);
  - `lab` (piece B: `Sr2lvtLabOK ∧ Sr2lvtRpOK`);
  - `child` (`Sr2lakoChild`, from `sr2lakoc_labChild` with the crossing bounds of the geometry);
* `Sr2lakdDeg … d`: the degenerate datum's obligations (at good digits: entry on the menu,
  `numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t`, `Sr2lakLocOK`; sizes, keycls, `pe_step/init/word`).
* `sr2lakd_famOK`: either bundle gives `Sr2lcFamOK` of `sr2lakFam geo η N es inst π rd`.
* `sr2lakd_math`: `Sr2lakMath S L n geo` from the tiles (piece C) and the bundles for every
  instance with the tally preconditions, uniformly in `N ≥ N0` (with `1 ≤ C0`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Bundles

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ)) (N : ℕ)
  (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

/-- **Obligations of a positive family datum** on one instance (slack `η`, constants
`C0, K0`). -/
structure Sr2lakdPos (fd : Sr2lakFD numR numJ w nP) : Prop where
  rad_pos : 0 < fd.rad
  frame : ∀ φ, fd.pe (sr2lcDigits φ) ≤ fd.peB → Sr2lcFrameOK menu inst π ((fd.dat φ).frame π)
  lab : ∀ φ, fd.pe (sr2lcDigits φ) ≤ fd.peB →
    Sr2lvtLabOK inst π ((fd.dat φ).frame π) (fd.dat φ).lab ∧
      Sr2lvtRpOK inst π ((fd.dat φ).frame π) (fd.dat φ).lab
  child : ∀ φ, fd.pe (sr2lcDigits φ) ≤ fd.peB → Sr2lakoChild S L N es K0 (fd.dat φ).lab
  size : Sr2lakoSizeOK S L N es η C0 K0 inst π rd (sr2lakFamOf fd inst π rd)
  keycls : Sr2lakoKeycls L N es η C0 K0 (sr2lakFamOf fd inst π rd)
  pe : Sr2lakoPeOK S L N es η C0 K0 (sr2lakFamOf fd inst π rd)

/-- **Obligations of a degenerate datum** on one instance: at good digits the frame inputs
(entry on the menu, `numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t`, `Sr2lakLocOK`); sizes, keycls,
and the estimator fields `pe_step, pe_init, pe_word`. -/
structure Sr2lakdDeg (d : Sr2lakDeg numR numJ nP) : Prop where
  rad_pos : 0 < d.rad
  frame : ∀ φ, d.pe (sr2lcDigits φ) ≤ d.peB → Sr2lakoDegFr menu numI d φ
  size : Sr2lakoSizeOK S L N es η C0 K0 inst π rd (sr2lakDegFam (w := w) d π)
  keycls : Sr2lakoKeycls L N es η C0 K0 (sr2lakDegFam (w := w) d π)
  pe_step : ∀ pre : List ℕ, pre.length < d.nd → (∀ x ∈ pre, x < d.rad) →
    ∃ x < d.rad, d.pe (pre ++ [x]) ≤ d.pe pre
  pe_init : d.pe [] ≤ d.peB
  pe_word : ∀ pre : List ℕ, d.pe pre ≤ N ^ K0

/-- **The per-instance obligations of a geometry map**: the positive bundle when
`0 < numR ∧ 0 < numJ`, the degenerate bundle otherwise. -/
def Sr2lakdInst (geo : Sr2lakGeoMap) (ηg : ℚ) : Prop :=
  (∀ (hR : 0 < numR) (hJ : 0 < numJ),
    Sr2lakdPos S L menu N es η C0 K0 inst π rd (geo.fd ηg N es inst π rd hR hJ)) ∧
  (¬ (0 < numR ∧ 0 < numJ) → Sr2lakdDeg S L menu N es η C0 K0 inst π rd (geo.deg ηg N es inst π rd))

end Bundles

/-- **`Sr2lcFamOK` of the affine family** at one instance. -/
theorem sr2lakd_famOK {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)}
    {N : ℕ} {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
    (geo : Sr2lakGeoMap) (ηg : ℚ) (hN : 1 ≤ N) (hη : 0 ≤ η) (hC : 1 ≤ C0)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (h : Sr2lakdInst S L menu N es η C0 K0 inst π rd geo ηg) :
    Sr2lcFamOK S L menu N es η C0 K0 inst π rd (sr2lakFam geo ηg N es inst π rd) := by
  by_cases hp : 0 < numR ∧ 0 < numJ
  · rw [sr2lakFam_pos geo ηg N es inst π rd hp.1 hp.2, sr2lakFamOf_eq]
    have P := h.1 hp.1 hp.2
    exact sr2lako_famOK P.rad_pos hN hη hC hmono P.frame P.lab P.child P.size P.keycls P.pe
  · rw [sr2lakFam_deg geo ηg N es inst π rd hp]
    have D := h.2 hp
    exact sr2lako_famOK_deg _ hp (by linarith) hN D.rad_pos D.frame D.size D.keycls D.pe_step
      D.pe_init D.pe_word

/-- **The math half** `Sr2lakMath S L n geo` from the tiles and the per-instance obligations. -/
noncomputable def sr2lakd_math (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (geo : Sr2lakGeoMap)
    (kη : ℕ) (tiles : ℚ → List (ℚ × ℚ × ℚ))
    (tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2)
    (tile_at : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      (tiles η)[(sr2lakFam geo η N es inst π rd).si]? = some (sr2lakFam geo η N es inst π rd).tile)
    (ηm : ℚ) (hηm : 0 < ηm)
    (hinst : ∀ η : ℚ, 0 < η → η ≤ ηm → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lakdInst S L (sr2lakMenu L n) N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr) geo η) :
    Sr2lakMath S L n geo where
  kη := kη
  tiles := tiles
  tiles_pos := tiles_pos
  ηmax := ηm
  ηmax_pos := hηm
  famOK η hη hle := by
    obtain ⟨N0, C0, K0, hN0, hC0, h⟩ := hinst η hη hle
    refine ⟨N0, C0, K0, hN0, by linarith, fun lim N es numR numI numJ w nP inst μ csr π POOL
      SLOTS BASE hN hpre => ?_⟩
    exact sr2lakd_famOK geo η (by omega) (by positivity) hC0
      (fun v hv => csr.heOff_mono v hv)
      (h lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre)
  tile_at := tile_at

/-- **The conclusion of `sr2la_kind`** from the math obligations and the RAM half. -/
theorem sr2lakd_kind {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m) (n : ℕ)
    (geo : Sr2lakGeoMap) (kη : ℕ) (tiles : ℚ → List (ℚ × ℚ × ℚ))
    (tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2)
    (tile_at : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      (tiles η)[(sr2lakFam geo η N es inst π rd).si]? = some (sr2lakFam geo η N es inst π rd).tile)
    (ηm : ℚ) (hηm : 0 < ηm)
    (hinst : ∀ η : ℚ, 0 < η → η ≤ ηm → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lakdInst S L (sr2lakMenu L n) N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr) geo η)
    (R : Sr2lakRam S L n geo kη ηm) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2laMenuFactor L f :=
  sr2lak_kind_of_parts har (sr2lakd_math S L n geo kη tiles tiles_pos tile_at ηm hηm hinst) R

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece D: the child and keycls bundle fields of a recipe
(`ModSr2LayAffineKindOKGeo`)

Prefix `sr2lakog`. For any recipe `rc` and its geometry map `sr2lagGeoMap rc`:
* `sr2lakog_child`: the `child` field of `Sr2lakdPos` from the layout facts of `rc.lay η N es`
  (`nTy = L.nb`, `FT + OT ≤ K0 (log₂ N + 1)` and the two exchange-rate bounds);
* `sr2lakog_keycls`, `sr2lakog_keycls_deg`: the `keycls` fields of `Sr2lakdPos`/`Sr2lakdDeg` from
  the frame hypotheses at good digits (`Sr2lakLocOK`, `y_lt`, `cov` — piece A — and the rank bound
  `RankB < RKr`) and the layout fact `labS · labT · 17^dX · 17^dZ ≤ sr2lcPow C0 K0 N (k + σ/4 + η)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The frame hypotheses at a digit vector** (same fields as piece B's `Sr2lalHyp` at
`ent = sr2lagEnt lay M φ`, `t = lay.t`). -/
structure Sr2lakogHyp (lay : Sr2lakLay) (M : ℕ) (φ : Sr2lakDig lay) (numR : ℕ) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) : Prop where
  loc : Sr2lakLocOK (sr2lagEnt lay M φ) (sr2lagLoc' lay φ)
  y_lt : ∀ P : Fin numR × Fin nP, ∀ s < lay.t, ∀ g < (sr2lnkfUs (sr2lagEnt lay M φ)).length,
    ∀ c < (sr2lagLoc' lay φ).kk g,
    (sr2lagPts lay φ π).y P s g c < ((sr2lagLoc' lay φ).R g).A * ((sr2lagLoc' lay φ).R g).B
  cov : ∀ β < lay.nB, ∃ s < lay.t, ∃ g < (sr2lnkfUs (sr2lagEnt lay M φ)).length,
    ∃ c < sr2lagKK φ g, sr2lagSlotBlk φ s g c = some β
  rk : ∀ P : Fin numR × Fin nP,
    sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
      sr2lagRKr lay

/-- **The frame hypotheses from admissibility** (piece A's `sr2lag_locOK`, `sr2lag_y_lt`,
`sr2lag_cov`) and the rank bound. -/
theorem sr2lakog_hyp {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hrk : ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr lay) :
    Sr2lakogHyp lay M φ numR π :=
  have H := sr2lal_hyp φ π hok hrk
  ⟨H.loc, H.y_lt, H.cov, H.rk⟩

section Recipe

variable (rc : Sr2lagRecipe) {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ}
  {η ηs : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
  {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}

/-- **The `child` field** of the positive bundle. -/
theorem sr2lakog_child (hL : Sr2LaySpecOK S L) (hk : L.kind = .affine)
    (hdom : S.dom (es.map (srExchRate N))) (hR : 0 < numR) (hJ : 0 < numJ)
    (hnTy : (rc.lay η N es).nTy = L.nb)
    (hK : (rc.lay η N es).FT + (rc.lay η N es).OT ≤ K0 * (Nat.log2 N + 1))
    (hRt : srExchRate N ((rc.lay η N es).FT + (rc.lay η N es).OT) ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack)
    (hGs : srExchRate N ((rc.lay η N es).FS + (rc.lay η N es).OS) ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack) :
    ∀ φ, ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
      Sr2lakoChild S L N es K0 (((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).lab :=
  fun φ _ => sr2lakos_labChild hL hk hdom K0 (lay := rc.lay η N es) φ π ⟨0, hR⟩ ⟨0, hJ⟩ hnTy hK
    hRt hGs

/-- **The `keycls` field** of the positive bundle. -/
theorem sr2lakog_keycls (hR : 0 < numR) (hJ : 0 < numJ)
    (hH : ∀ φ, ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
      Sr2lakogHyp (rc.lay η N es) (rc.M η N es) φ numR π)
    (hK : (((rc.lay η N es).labS * (rc.lay η N es).labT * 17 ^ (rc.lay η N es).dX *
        17 ^ (rc.lay η N es).dZ : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + ηs)) :
    Sr2lakoKeycls L N es ηs C0 K0
      (sr2lakFamOf ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) inst π rd) :=
  by
  have hfr : ∀ φ : Sr2lakDig (rc.lay η N es),
      (sr2lakFamOf ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) inst π rd).frame φ =
        sr2lakfFrame (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ) (rc.lay η N es).t
          (sr2lagLoc' (rc.lay η N es) φ) (sr2lagPts (rc.lay η N es) φ π) π := fun φ => rfl
  refine sr2lakok_keycls (lay := rc.lay η N es) _ (fun φ => φ) (fun φ hφ P Q hb hr => ?_) hK
  erw [hfr φ] at hb hr
  have h := hH φ hφ
  exact sr2lakok_geo_key (rc.M η N es) φ π h.loc h.y_lt h.cov h.rk P Q hb hr

/-- **The `keycls` field** of the degenerate bundle, whose frame at `φ` is the geometry frame at
`φ` (same digits and estimator as the positive family). -/
theorem sr2lakog_keycls_deg
    (hH : ∀ φ : Sr2lakDig (rc.lay η N es),
      ((sr2lagGeoMap rc).deg η N es inst π rd).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).deg η N es inst π rd).peB →
      Sr2lakogHyp (rc.lay η N es) (rc.M η N es) φ numR π)
    (hK : (((rc.lay η N es).labS * (rc.lay η N es).labT * 17 ^ (rc.lay η N es).dX *
        17 ^ (rc.lay η N es).dZ : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + ηs)) :
    Sr2lakoKeycls L N es ηs C0 K0
      (sr2lakDegFam (w := w) ((sr2lagGeoMap rc).deg η N es inst π rd) π) := by
  have hfr : ∀ φ : Sr2lakDig (rc.lay η N es),
      (sr2lakDegFam (w := w) ((sr2lagGeoMap rc).deg η N es inst π rd) π).frame φ =
        sr2lakfFrame (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ) (rc.lay η N es).t
          (sr2lagLoc' (rc.lay η N es) φ) (sr2lagPts (rc.lay η N es) φ π) π := fun φ => rfl
  refine sr2lakok_keycls (lay := rc.lay η N es) _ (fun φ => φ) (fun φ hφ P Q hb hr => ?_) hK
  erw [hfr φ] at hb hr
  have h := hH φ hφ
  exact sr2lakok_geo_key (rc.M η N es) φ π h.loc h.y_lt h.cov h.rk P Q hb hr

/-- **The `lab` field** of the positive bundle (piece B's `sr2lal_labOK_dat`; `hdec` is
`Sr2lcPre.pool.2.1`). -/
theorem sr2lakog_lab (hR : 0 < numR) (hJ : 0 < numJ) (hok : Sr2lagLayOK (rc.lay η N es) (rc.M η N es))
    (hrk : ∀ φ : Sr2lakDig (rc.lay η N es),
      ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB → ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr (rc.lay η N es))
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂) :
    ∀ φ, ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
      Sr2lvtLabOK inst π ((((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).frame π)
          (((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).lab ∧
        Sr2lvtRpOK inst π ((((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).frame π)
          (((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).lab :=
  fun φ hφ => sr2lal_labOK_dat (lay := rc.lay η N es) (M := rc.M η N es) φ π inst ⟨0, hR⟩ ⟨0, hJ⟩
    hok (hrk φ hφ) hdec

/-- **The `frame` field** of the positive bundle (piece A's `sr2lag_locOK`, `sr2lag_ptsOK`; the
entry and the three size bounds at good digits are the remaining inputs). -/
theorem sr2lakog_frame {menu : List (List IncFactor × ℕ)} (hR : 0 < numR) (hJ : 0 < numJ)
    (hok : Sr2lagLayOK (rc.lay η N es) (rc.M η N es))
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hsz : ∀ φ : Sr2lakDig (rc.lay η N es),
      ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
      sr2lagEnt (rc.lay η N es) (rc.M η N es) φ ∈ menu ∧
      numI ≤ (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).BC ^ (rc.lay η N es).t ∧
      (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nRP ≤ (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AC ^ (rc.lay η N es).t ∧
      (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nMP ≤ (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AB ^ (rc.lay η N es).t) :
    ∀ φ, ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
      Sr2lcFrameOK menu inst π ((((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).dat φ).frame π) :=
  fun φ hφ =>
    have h := hsz φ hφ
    sr2lakFamOf_frameOK ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) inst π rd φ h.1 h.2.1
      h.2.2.1 h.2.2.2 (sr2lag_locOK hok φ) (sr2lag_ptsOK hok φ inst π hdec)

end Recipe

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
# W16(a) affine kind, piece D: the estimator fields (`ModSr2LayAffineKindOKPe`)

For a rational-potential estimator `pe := sr2lakoePe Dn f = sr2lceInt Dn (↑f)`, `peB := pe []`
on any digit space (prefix `sr2lakoe`); `sr2lagPe Dn T` (ModSr2LayAffineKindGeoMap) is
`sr2lakoePe Dn (sr2lagPot T)` by definition:
* `sr2lakoe_step`, `sr2lakoe_init`: `pe_step`, `pe_init`;
* `sr2lakoe_word`: `pe_word` from a pointwise bound `Dn · Σ T_i/θ_i ≤ N^K0`;
* `sr2lakoe_peOK`: the bundle `Sr2lakoPeOK` for a rectangle family with this estimator.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A conditional mean of a function bounded by `M ≥ 0` is at most `M`. -/
theorem sr2lakoe_mean_le {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ φ, f φ ≤ M) (pre : List ℕ) : sr2lceMean f pre ≤ M := by
  unfold sr2lceMean
  rcases Nat.eq_zero_or_pos (sr2lceExt nd rad pre).card with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact hM
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    calc ∑ φ ∈ sr2lceExt nd rad pre, f φ ≤ ∑ _φ ∈ sr2lceExt nd rad pre, M :=
          sum_le_sum fun φ _ => hf φ
      _ = M * ((sr2lceExt nd rad pre).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

section Est

variable {nd rad : ℕ} (Dn : ℕ) (f : (Fin nd → Fin rad) → ℚ)

/-- The rational-potential estimator `⌊Dn · mean f⌋` (`sr2lagPe Dn T` is this at
`f = sr2lagPot T`, by definition). -/
noncomputable abbrev sr2lakoePe : List ℕ → ℕ := sr2lceInt Dn fun φ => ((f φ : ℚ) : ℝ)

theorem sr2lakoe_step (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length < nd)
    (hlt : ∀ x ∈ pre, x < rad) :
    ∃ d < rad, sr2lakoePe Dn f (pre ++ [d]) ≤ sr2lakoePe Dn f pre :=
  sr2lceInt_step hrad Dn _ pre hlen hlt

/-- **`pe_word`** from a pointwise bound on the scaled potential. -/
theorem sr2lakoe_word {B : ℕ} (hpot : ∀ φ, 0 ≤ f φ ∧ (Dn : ℚ) * f φ ≤ B)
    (pre : List ℕ) : sr2lakoePe Dn f pre ≤ B := by
  unfold sr2lakoePe sr2lceInt
  rcases Nat.eq_zero_or_pos Dn with hD | hD
  · subst hD; simp
  have hDr : (0 : ℝ) < Dn := by exact_mod_cast hD
  have hm : sr2lceMean (fun φ => ((f φ : ℚ) : ℝ)) pre ≤ (B : ℝ) / Dn := by
    refine sr2lakoe_mean_le _ (by positivity) (fun φ => ?_) pre
    rw [le_div_iff₀ hDr, mul_comm]
    exact_mod_cast (hpot φ).2
  apply Nat.floor_le_of_le
  calc (Dn : ℝ) * sr2lceMean _ pre ≤ (Dn : ℝ) * ((B : ℝ) / Dn) :=
        mul_le_mul_of_nonneg_left hm hDr.le
    _ = B := by field_simp

/-- **`pe_final`** from the final test bounds (e.g. `sr2lagPe_final`: `T_i φ ≤ θ_i (Σ μ + 1/Dn)`
at good digits) and a **moment link**: every moment `(p, α)` is at most `κ · T_i φ` for some
test `i`, with `κ θ_i (Σ μ + 1/Dn)` within the budget. -/
theorem sr2lakoe_final {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {η : ℚ}
    {C0 : ℝ} {K0 : ℕ} {numR numJ w nP : ℕ} {ιt : Type*} (T : ιt → (Fin nd → Fin rad) → ℝ)
    (θ : ιt → ℝ) (Mu : ℝ)
    (hfin : ∀ φ, sr2lakoePe Dn f (sr2lcDigits φ) ≤ sr2lakoePe Dn f [] → ∀ i, T i φ ≤ θ i * Mu)
    (tups : (Fin nd → Fin rad) → List (Sr2Tup numR numJ w nP))
    (hlink : ∀ φ, sr2lakoePe Dn f (sr2lcDigits φ) ≤ sr2lakoePe Dn f [] →
      ∀ p < L.np, ∀ α < L.na p, ∃ i : ιt, ∃ κ : ℝ, 0 ≤ κ ∧
      sr2lcMoment S L N es (tups φ) p α ≤ κ * T i φ ∧
      κ * θ i * Mu ≤ sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
          L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η))
    (φ : Fin nd → Fin rad) (h : sr2lakoePe Dn f (sr2lcDigits φ) ≤ sr2lakoePe Dn f []) :
    ∀ p < L.np, ∀ α < L.na p, sr2lcMoment S L N es (tups φ) p α ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η) := by
  intro p hp α hα
  obtain ⟨i, κ, hκ, h1, h2⟩ := hlink φ h p hp α hα
  calc sr2lcMoment S L N es (tups φ) p α ≤ κ * T i φ := h1
    _ ≤ κ * (θ i * Mu) := mul_le_mul_of_nonneg_left (hfin φ h i) hκ
    _ = κ * θ i * Mu := by ring
    _ ≤ _ := h2

/-- **The estimator bundle** of a rectangle family with the rational-potential estimator. -/
theorem sr2lakoe_peOK {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {η : ℚ}
    {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
    (F : (Fin nd → Fin rad) → Sr2lcFrame numR numJ nP)
    (lab : (Fin nd → Fin rad) → Sr2lvtLab numR numJ nP)
    (si : ℕ) (tile : ℚ × ℚ × ℚ) (hrad : 0 < rad)
    (hpot : ∀ φ, 0 ≤ f φ ∧ (Dn : ℚ) * f φ ≤ (N ^ K0 : ℕ))
    {ιt : Type*} (T : ιt → (Fin nd → Fin rad) → ℝ) (θ : ιt → ℝ) (Mu : ℝ)
    (hfin : ∀ φ, sr2lakoePe Dn f (sr2lcDigits φ) ≤ sr2lakoePe Dn f [] → ∀ i, T i φ ≤ θ i * Mu)
    (hlink : ∀ φ, sr2lakoePe Dn f (sr2lcDigits φ) ≤ sr2lakoePe Dn f [] →
      ∀ p < L.np, ∀ α < L.na p, ∃ i : ιt, ∃ κ : ℝ, 0 ≤ κ ∧
      sr2lcMoment S L N es (sr2lvtTups inst π (F φ) rd sr2lcξ0 (lab φ)) p α ≤ κ * T i φ ∧
      κ * θ i * Mu ≤ sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
          L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η)) :
    Sr2lakoPeOK S L N es η C0 K0
      (sr2lakoFam nd rad F lab (sr2lakoePe Dn f) (sr2lakoePe Dn f []) si tile inst π rd) where
  pe_step pre hlen hlt := sr2lakoe_step Dn f hrad pre hlen hlt
  pe_init := le_rfl
  pe_word pre := sr2lakoe_word Dn f hpot pre
  pe_final φ h := sr2lakoe_final Dn f T θ Mu hfin
    (fun φ => sr2lvtTups inst π (F φ) rd sr2lcξ0 (lab φ)) hlink φ h

end Est

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2lc_core` (`ModSr2LayCoreStubs`) splits into
* the **math** (`ModSr2LayCoreMain`, proved): from the raw RAM post `Sr2lcmPost` (a good frame
  index `φ`, phases `ξ` that are good for the class tests, the tuple system `tups φ ξ` in memory,
  buckets `own + sr2lcFor`), the `Sr2TupOK` assembly, the bucket conversion through
  `FamOK.exact_*`, and the cost; and
* the **RAM** (`sr2lcm_ram`, below): the program of the core at the kind slack `η`, with the
  kind's family `K.fam η`. Its steps (a)–(e) are:
  (a) the greedy frame loop over `K.ram.pe` (math: `sr2lcSel_*`);
  (b) the `wFrame` and `wEdges` calls;
  (c) the phase greedy, producing `Sr2lcPhaseGood` (math: `sr2lc_phase_mean`);
  (d) one product per outer bin (`srCyclicMenuCall_ends`), then the bucket writes
      (math: `sr2lc_runsum`, and own = `sr2stCnt`);
  (e) the `wTups` call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Raw post of the core RAM** at kind slack `η`, on a tally call with tuple space at `TUP`:
the result is `TEND`; a good frame index `φ` and phases `ξ` good for the class tests; the tuple
system `tups φ ξ` in `[TUP, TEND)`; the buckets hold `own + foreign` with the foreign records of
`sr2lcFor` at the frame `φ` (on the pool box, queried at the real pool), and the marks are at most `word`; memory below `TUP` outside the buckets is unchanged. -/
def Sr2lcmPost {S : Sr2NodeSpec} {L : Sr2LaySpec} (K : Sr2lcKindData S L) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (BUCKETS TUP cells : ℕ) (word : ℤ)
    (res : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ (TEND : ℕ) (φ : Fin (K.fam η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (K.fam η N es inst π (Sr2lcRd.ofCsr csr)).rad) (ξ : ℕ → ZMod (2 ^ w)),
    (K.fam η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (K.fam η N es inst π (Sr2lcRd.ofCsr csr)).peB ∧
    Sr2lcPhaseGood inst ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
      (Sr2lcRd.ofCsr csr) ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
      (((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) ξ
      (2 * (((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
        fun c => (c.pop, c.sig)).dedup.length * (w + 1)) ∧
    res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ TUP + cells ∧
    Sr2TupMemLoc μ' TUP TEND ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
    (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
      ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
        ((sr2stCnt inst π v (csr.eI p) (csr.eD p) a +
          (sr2lcFor inst ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ξ v (csr.eI p) (csr.eD p)
            ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).box a)).card : ℕ) : ℤ)
        ((sr2stSum inst π v (csr.eI p) (csr.eD p) a +
          ∑ q ∈ sr2lcFor inst ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ξ v (csr.eI p) (csr.eD p)
            ((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).box a), q.2.1.val : ℕ) : ℤ)) ∧
    (∀ p < csr.eOff numR, ∀ a : Fin nP,
      μ' (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ word ∧
        μ' (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ word) ∧
    ∀ a < TUP, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a

set_option linter.unusedVariables false in
def sr2lcm_ram.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} (K : Sr2lcKindData S L)
    (hS : ∃ W : ℚ, ∀ xs, S.dom xs → 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧
      S.w xs ≤ W)
    (hIP : IncProdRate K.menu) (η : ℚ) (hη : 0 < η) (hηm : η ≤ K.ηmax) (ε : ℝ) (hε : 0 < ε) (_ :
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ) (need : List ℕ → Need) (C : ℝ)
      (Kc : ℕ), 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS TUP : ℕ),
        N0 ≤ N → Sr2TallyPre S η N es inst μ csr lim π POOL SLOTS BUCKETS TUP →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim TUP dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (TUP : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun res μ' => Sr2lcmPost K η N es inst csr π BUCKETS TUP
            (need [N, numR, numI, numJ, 2 ^ w]).cells lim.word res μ')) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤
          sr2stBudget S C Kc (((K.kη * η : ℚ) : ℝ) + ε) N (es.map (srExchRate N)))) :
    Prop := True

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
# Shared-rows 2.8532298: generic layout core, frame selection (`ModSr2LayCoreSel`)

The greedy pessimistic-estimator argument behind the core's frame selection: from every prefix
some digit does not increase `pe`, so a full digit string with `pe ≤ peB` exists (the greedy
choice of a non-increasing digit finds one), and it meets every moment bound.
-/

namespace APSPResearch.Modular.SharedRows

/-- Prefixes of every length `k ≤ nd` with valid digits and estimator at most `peB`. -/
theorem sr2lcSel_prefix {nd rad : ℕ} {pe : List ℕ → ℕ} {peB : ℕ}
    (hstep : ∀ pre : List ℕ, pre.length < nd → (∀ x ∈ pre, x < rad) →
      ∃ d < rad, pe (pre ++ [d]) ≤ pe pre)
    (hinit : pe [] ≤ peB) :
    ∀ k ≤ nd, ∃ pre : List ℕ, pre.length = k ∧ (∀ x ∈ pre, x < rad) ∧ pe pre ≤ peB := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, by simp, hinit⟩
  | succ k ih =>
    intro hk
    obtain ⟨pre, hlen, hdig, hpe⟩ := ih (by omega)
    obtain ⟨d, hd, hpe'⟩ := hstep pre (by omega) hdig
    refine ⟨pre ++ [d], by simp [hlen], ?_, le_trans hpe' hpe⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hdig x hx
    · simp at hx; omega

/-- **Frame selection**: a frame index whose estimator is at most the threshold. -/
theorem sr2lcSel_exists {nd rad : ℕ} {pe : List ℕ → ℕ} {peB : ℕ}
    (hstep : ∀ pre : List ℕ, pre.length < nd → (∀ x ∈ pre, x < rad) →
      ∃ d < rad, pe (pre ++ [d]) ≤ pe pre)
    (hinit : pe [] ≤ peB) :
    ∃ φ : Fin nd → Fin rad, pe (sr2lcDigits φ) ≤ peB := by
  obtain ⟨pre, hlen, hdig, hpe⟩ := sr2lcSel_prefix hstep hinit nd le_rfl
  let φ : Fin nd → Fin rad := fun s => ⟨pre[s.val]'(by omega), hdig _ (List.getElem_mem _)⟩
  have hφ : sr2lcDigits φ = pre := by
    unfold sr2lcDigits
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2; simp [φ]
  exact ⟨φ, hφ ▸ hpe⟩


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
# Shared-rows 2.8532298: generic layout core, assembly (`ModSr2LayCoreMain`)

* Slacks: the input inflation is `η`, the kind delivers `kη · η`, and both are widened to
  `η₂ = (kη + 1) η` (`sr2lcm_famOK_mono`, `sr2lcm_pre_mono`). The phase bound then gives `4 η₂`,
  so the output slack is `ηt = 4 η₂ ≤ ε/2`.
* Moments: `pe_final` holds at the phases `ξ0`. The moment sum depends only on the tuple shapes,
  and the shapes do not depend on the phases (`sr2lcm_moment_shape`).
* Buckets: `FamOK.exact_*` turns `sr2lcFor` into `sr2stFCnt` and `sr2stFSum`.
* Cost: the RAM runs within `F − d + kη η + ε/2 ≤ F − d + ε`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Monotonicity in the slack -/

/-- `srExpSizeExact` is monotone in the exponent, also for negative exponents. -/
theorem sr2lcm_size_mono (n : ℕ) {a b : ℚ} (hab : a ≤ b) :
    srExpSizeExact n a ≤ srExpSizeExact n b := by
  rcases le_or_gt 0 a with ha | ha
  · exact srExpSizeExact_mono n ha hab
  · unfold srExpSizeExact
    have h0 : srDyadicExpExact (Nat.log2 n) a = 0 := by
      unfold srDyadicExpExact
      have : a.num.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_lt (Rat.num_neg.mpr ha))
      simp [this]
    rw [h0]
    exact Nat.one_le_two_pow

theorem sr2lcm_pow_mono {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) {r r' : ℚ}
    (h : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C K N r' := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hr : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast h)
  have : 0 ≤ C * (Real.log (N : ℝ) + 1) ^ K := by positivity
  exact mul_le_mul_of_nonneg_left hr this

theorem sr2lcm_omega_nonneg {numR numJ w nP : ℕ} (N : ℕ) (cs : Sr2Lists)
    (c : Sr2Tup numR numJ w nP) : 0 ≤ sr2stOmega N cs c := by
  unfold sr2stOmega; positivity

/-- A family checked at slack `η₁` is checked at any larger slack. -/
theorem sr2lcm_famOK_mono {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)}
    {N : ℕ} {es : List ℕ} {η₁ η₂ : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
    {fam : Sr2lcFam numR numJ w nP} (h12 : η₁ ≤ η₂) (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (h : Sr2lcFamOK S L menu N es η₁ C0 K0 inst π rd fam) :
    Sr2lcFamOK S L menu N es η₂ C0 K0 inst π rd fam where
  rad_pos := h.rad_pos
  frame := h.frame
  price φ hφ := (h.price φ hφ).trans (sr2lcm_pow_mono hC0 _ hN (by linarith))
  tlog := h.tlog
  tsz := h.tsz
  hist := by
    obtain ⟨a, b, c, d⟩ := h.hist
    exact ⟨a, b, c, d.trans (sr2lcm_pow_mono hC0 _ hN (by linarith))⟩
  isize φ hφ := (h.isize φ hφ).trans (sr2lcm_pow_mono hC0 _ hN (by linarith))
  keycls φ hφ D := (h.keycls φ hφ D).trans (sr2lcm_pow_mono hC0 _ hN (by linarith))
  shape := h.shape
  exact_cnt := h.exact_cnt
  exact_sum := h.exact_sum
  etup_lt := h.etup_lt
  inc := h.inc
  cand φ hφ τ hτ := (h.cand φ hφ τ hτ).trans
    (mul_le_mul_of_nonneg_right (sr2lcm_pow_mono hC0 _ hN (by linarith)) (sr2lcm_omega_nonneg _ _ _))
  work φ hφ := (h.work φ hφ).trans (sr2lcm_pow_mono hC0 _ hN (by linarith))
  pop_lt := h.pop_lt
  sig_len := h.sig_len
  sig_le := h.sig_le
  child_R := h.child_R
  child_G := h.child_G
  pre_ne := h.pre_ne
  sizes φ hφ ξ c hc := by
    obtain ⟨h1, h2, h3⟩ := h.sizes φ hφ ξ c hc
    exact ⟨h1.trans (sr2lcm_size_mono _ (by linarith)),
      h2.trans (sr2lcm_size_mono _ (by linarith)), h3.trans (sr2lcm_size_mono _ (by linarith))⟩
  epre_lt := h.epre_lt
  pe_step := h.pe_step
  pe_init := h.pe_init
  pe_word := h.pe_word
  sz := h.sz
  pe_final φ hφ p hp α hα := (h.pe_final φ hφ p hp α hα).trans
    (sr2lcm_pow_mono hC0 _ hN (by linarith))

/-- The kind preconditions at slack `η₁` hold at any larger slack. -/
theorem sr2lcm_pre_mono {S : Sr2NodeSpec} {η₁ η₂ : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (h12 : η₁ ≤ η₂) (h : Sr2lcPre S η₁ N es inst μ csr lim π POOL SLOTS BASE) :
    Sr2lcPre S η₂ N es inst μ csr lim π POOL SLOTS BASE where
  dom := h.dom
  size := by
    obtain ⟨a, b, c, d, e⟩ := h.size
    exact ⟨a.trans (sr2lcm_size_mono _ (by linarith)), b.trans (sr2lcm_size_mono _ (by linarith)),
      c.trans (sr2lcm_size_mono _ (by linarith)), d.trans (sr2lcm_size_mono _ (by linarith)),
      e.trans (sr2lcm_size_mono _ (by linarith))⟩
  ord := h.ord
  pool := by
    obtain ⟨a, b, c, d, e, f, g, k⟩ := h.pool
    exact ⟨a, b, c, d, e, f.trans (sr2lcm_size_mono _ (by linarith)), g,
      k.trans (sr2lcm_size_mono _ (by linarith))⟩
  room := h.room
  pool_below := h.pool_below

/-! ## 2. Moments depend only on the shapes -/

/-- The moment sum through the shapes. -/
theorem sr2lcm_moment_eq (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) (p α : ℕ) :
    sr2lcMoment S L N es sys p α =
      (((sys.map sr2lcShape).filter fun s => s.1 = p).map fun s =>
        ((N : ℝ) ^ (((sr2stChild S L N es s.2.1 s.1 false).R : ℚ) : ℝ) + (s.2.2.1 : ℝ) +
            (s.2.2.2.2.2.2 : ℝ) / (N : ℝ) ^ (((sr2stChild S L N es s.2.1 s.1 false).B : ℚ) : ℝ)) *
          (N : ℝ) ^ ((((sr2stChild S L N es s.2.1 s.1 false).A +
            (sr2stChild S L N es s.2.1 s.1 false).B : ℚ)) : ℝ) *
          (N : ℝ) ^ (-((L.usig N p α s.2.1 : ℚ) : ℝ))).sum := by
  induction sys with
  | nil => rfl
  | cons c t ih =>
    unfold sr2lcMoment at ih ⊢
    by_cases hc : c.pop = p
    · simp only [List.filter_cons, List.map_cons, hc, decide_true, ite_true, List.sum_cons,
        sr2lcShape] at ih ⊢
      rw [ih]
      subst hc
      rfl
    · simp only [List.filter_cons, List.map_cons, hc, decide_false, sr2lcShape] at ih ⊢
      simpa using ih

theorem sr2lcm_moment_shape (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numJ w nP : ℕ} {sys₁ sys₂ : List (Sr2Tup numR numJ w nP)}
    (h : sys₁.map sr2lcShape = sys₂.map sr2lcShape) (p α : ℕ) :
    sr2lcMoment S L N es sys₁ p α = sr2lcMoment S L N es sys₂ p α := by
  rw [sr2lcm_moment_eq, sr2lcm_moment_eq, h]

/-! ## 3. Cost -/

theorem sr2lcm_budget_mono {S : Sr2NodeSpec} {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {e e' : ℝ}
    (he : e ≤ e') {N : ℕ} (hN : 1 ≤ N) (xs : List ℚ) :
    sr2stBudget S C K e N xs ≤ sr2stBudget S C K e' N xs := by
  unfold sr2stBudget
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hr := Real.rpow_le_rpow_of_exponent_le hN1
    (by linarith : ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) + e ≤
      ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) + e')
  have : 0 ≤ C * (Real.log (N : ℝ) + 1) ^ K := by positivity
  exact mul_le_mul_of_nonneg_left hr this

/-! ## 4. The core -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `Sr2lcFamOK` is monotone in the constants (`ModSr2LayAffineKindOKMono`)

Prefix `sr2lakom`. Kind-agnostic: a family checked with constants `(C0, K0)` is checked with any
larger `(C1, K1)` (`C0 ≥ 0`, `N ≥ 1`). Use it to combine pieces proved with different constants
(take the maxima).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakom_pow_le {C0 C1 : ℝ} {K0 K1 N : ℕ} (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1)
    (hN : 1 ≤ N) (r : ℚ) : sr2lcPow C0 K0 N r ≤ sr2lcPow C1 K1 N r := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hy : 0 ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  have hp : (Real.log (N : ℝ) + 1) ^ K0 ≤ (Real.log (N : ℝ) + 1) ^ K1 := pow_le_pow_right₀ hx hK
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K0 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul hC hp hp0 (hC0.trans hC)) hy


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece C: the largest slack (`ModSr2LayAffineKindRecipeEta`)

Prefix `sr2lake`. The affine layout has `⌈λ_j Lr / b_w⌉` blocks of type `j` with
`Lr = (log₂ N + 1)(1 + η/δ)` (forced by `numI ≤ BC^t` at instance sizes `N^{A+η}`), so its
crossing rates exceed the ledger's `mix + σ` once `η/δ · mix(tgt) > σ`. The affine kind is
therefore checked only for `η ≤ sr2lakEmax L = σ δ / (8 (1 + Σ_j (|tgt_j| + |cross_j|)))`
(`KindData.ηmax`, main-approved).
-/

namespace APSPResearch.Modular.SharedRows

/-- `δ` if positive, else `1` (so that `sr2lakEmax` is positive unconditionally). -/
noncomputable def sr2lakeDel (L : Sr2LaySpec) : ℚ := if 0 < sr2lnksDel L then sr2lnksDel L else 1

theorem sr2lakeDel_pos (L : Sr2LaySpec) : 0 < sr2lakeDel L := by
  unfold sr2lakeDel; split_ifs with h
  · exact h
  · exact one_pos

/-- The sum of the crossing-rate magnitudes. -/
noncomputable def sr2lakeRs (L : Sr2LaySpec) : ℚ :=
  ∑ j, (|sr2lakoTgt (L.blk j)| + |sr2stCrossCap (L.blk j)|)

theorem sr2lakeRs_nonneg (L : Sr2LaySpec) : 0 ≤ sr2lakeRs L :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **The largest slack of the affine kind.** -/
noncomputable def sr2lakEmax (L : Sr2LaySpec) : ℚ :=
  sr2LSlack * sr2lakeDel L / (8 * (1 + sr2lakeRs L))

theorem sr2lakEmax_pos (L : Sr2LaySpec) : 0 < sr2lakEmax L := by
  unfold sr2lakEmax
  have := sr2lakeDel_pos L
  have := sr2lakeRs_nonneg L
  have := sr2LSlack_pos
  positivity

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
# W16(a) affine kind: assembly over a recipe (`ModSr2LayAffineKindAsm`)

Prefix `sr2laka`. For any geometry recipe `rc : Sr2lagRecipe` this file reduces the conclusion of
`sr2la_kind` to narrowly stated facts about `rc`, the tiles and the RAM half.

* `Sr2lakaLayF`: the **layout facts** at `(η, N, es)` (piece C): `Sr2lagLayOK`, `nTy = L.nb`,
  `FT + OT ≤ K0 (log₂ N + 1)`, the two exchange-rate bounds, and the keycls rate
  `labS · labT · 17^dX · 17^dZ ≤ sr2lcPow C0 K0 N (k + σ/4 + ηs)`.
* `Sr2lakaPosC` / `Sr2lakaDegC`: per instance, the **size facts** (piece C): the entry on the menu
  and the frame sizes `numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t` (at good digits), and
  `Sr2lakoSizeOK` of the family.
* `Sr2lakaPosT` / `Sr2lakaDegT`: per instance, the **estimator facts**: `Sr2lakaGoodX` (P-injectivity
  and few fixed-orbit representatives) at good digits, and `Sr2lakoPeOK` (resp. the word bound).
  `sr2laka_posT_of_tests` / `sr2laka_degT_of_tests` derive them for the test list `sr2lateTests`
  from the test-mean bounds, `Mu < 1`, the pointwise word bound, the representative bound and
  (positive case) the budget `hbud`.
* `sr2laka_inst`: these give `Sr2lakdInst` (all of `frame, lab, child, keycls` and the degenerate
  `loc, keycls` are proved here from piece A/B/D's bridges).
* `sr2laka_kind_of_recipe`: the conclusion of `sr2la_kind` from the facts (two independent sets of
  constants, merged by monotonicity), the tiles and the RAM half.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. The fact bundles -/

/-- **Good digits** (GoodX): the pure projection is injective and the fixed-orbit representatives
are few, `#RepsX · 17^dX ≤ 2 · 2^{17 mF}` (the size fields `price, isize, work` need the latter). -/
def Sr2lakaGoodX {lay : Sr2lakLay} (φ : Sr2lakDig lay) : Prop :=
  sr2lagPInj φ ∧ ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF)

section Facts

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
  (rc : Sr2lagRecipe) (η : ℚ) (N : ℕ) (es : List ℕ) (ηs : ℚ) (C0 : ℝ) (K0 : ℕ)

/-- **Layout facts** of a recipe at `(η, N, es)` (slack `ηs`, constants `C0, K0`). -/
structure Sr2lakaLayF : Prop where
  ok : Sr2lagLayOK (rc.lay η N es) (rc.M η N es)
  nTy : (rc.lay η N es).nTy = L.nb
  cross : (rc.lay η N es).FT + (rc.lay η N es).OT ≤ K0 * (Nat.log2 N + 1)
  rateT : srExchRate N ((rc.lay η N es).FT + (rc.lay η N es).OT) ≤
    L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack
  rateS : srExchRate N ((rc.lay η N es).FS + (rc.lay η N es).OS) ≤
    L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack
  key : (((rc.lay η N es).labS * (rc.lay η N es).labT * 17 ^ (rc.lay η N es).dX *
      17 ^ (rc.lay η N es).dZ : ℕ) : ℝ) ≤
    sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + ηs)

variable {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w)

/-- **Size facts of a positive instance** (piece C). -/
structure Sr2lakaPosC (hR : 0 < numR) (hJ : 0 < numJ) : Prop where
  sz : ∀ φ : Sr2lakDig (rc.lay η N es),
    ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
      ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB →
    sr2lagEnt (rc.lay η N es) (rc.M η N es) φ ∈ menu ∧
    numI ≤ (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
      (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).BC ^ (rc.lay η N es).t ∧
    (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nRP ≤
      (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AC ^ (rc.lay η N es).t ∧
    (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nMP ≤
      (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AB ^ (rc.lay η N es).t
  size : Sr2lakoSizeOK S L N es ηs C0 K0 inst π rd
    (sr2lakFamOf ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) inst π rd)

/-- **P-injectivity and few fixed-orbit representatives at good digits** (from the estimator's
threshold tests). -/
def Sr2lakaGoodInj (hR : 0 < numR) (hJ : 0 < numJ) : Prop :=
  ∀ φ : Sr2lakDig (rc.lay η N es),
    ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
      ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB → Sr2lakaGoodX φ

/-- **`Sr2lakaGoodInj` for the degenerate datum** (same digits and estimator). -/
def Sr2lakaGoodInjD : Prop :=
  ∀ φ : Sr2lakDig (rc.lay η N es),
    ((sr2lagGeoMap rc).deg η N es inst π rd).pe (sr2lcDigits φ) ≤
      ((sr2lagGeoMap rc).deg η N es inst π rd).peB → Sr2lakaGoodX φ

structure Sr2lakaPosT (hR : 0 < numR) (hJ : 0 < numJ) : Prop where
  pinj : Sr2lakaGoodInj rc η N es inst π rd hR hJ
  pe : Sr2lakoPeOK S L N es ηs C0 K0
    (sr2lakFamOf ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) inst π rd)

/-- **Size facts of a degenerate instance** (piece C; at good digits, like `Sr2lakaPosC`). -/
structure Sr2lakaDegC : Prop where
  sz : ∀ φ : Sr2lakDig (rc.lay η N es),
    ((sr2lagGeoMap rc).deg η N es inst π rd).pe (sr2lcDigits φ) ≤
      ((sr2lagGeoMap rc).deg η N es inst π rd).peB →
    sr2lagEnt (rc.lay η N es) (rc.M η N es) φ ∈ menu ∧
    numI ≤ (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
      (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).BC ^ (rc.lay η N es).t ∧
    (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nRP ≤
      (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AC ^ (rc.lay η N es).t ∧
    (sr2lagPts (numR := numR) (rc.lay η N es) φ π).nMP ≤
      (incMixDims (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).1
        (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ).2).AB ^ (rc.lay η N es).t
  size : Sr2lakoSizeOK S L N es ηs C0 K0 inst π rd
    (sr2lakDegFam (w := w) ((sr2lagGeoMap rc).deg η N es inst π rd) π)

/-- **Estimator facts of a degenerate instance**: good digits are good (`Sr2lakaGoodInjD`), and
the estimator's word bound (`pe_step`, `pe_init` hold for any rational-potential estimator). -/
structure Sr2lakaDegT : Prop where
  pinj : Sr2lakaGoodInjD rc η N es inst π rd
  pe_word : ∀ pre : List ℕ, ((sr2lagGeoMap rc).deg η N es inst π rd).pe pre ≤ N ^ K0

end Facts

/-! ## 2. The per-instance obligations -/

/-- **`Sr2lakdInst` of `sr2lagGeoMap rc`** from the layout, size and estimator facts. -/
theorem sr2laka_inst {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)}
    {rc : Sr2lagRecipe} {η : ℚ} {N : ℕ} {es : List ℕ} {ηs : ℚ} {C0 : ℝ} {K0 : ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {rd : Sr2lcRd numI w}
    (hL : Sr2LaySpecOK S L) (hk : L.kind = .affine) (hdom : S.dom (es.map (srExchRate N)))
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hLay : Sr2lakaLayF L rc η N es ηs C0 K0)
    (hpos : ∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaPosC S L menu rc η N es ηs C0 K0 inst π rd hR hJ ∧
        Sr2lakaPosT S L rc η N es ηs C0 K0 inst π rd hR hJ)
    (hdeg : ¬ (0 < numR ∧ 0 < numJ) → Sr2lakaDegC S L menu rc η N es ηs C0 K0 inst π rd ∧
      Sr2lakaDegT rc η N es K0 inst π rd) :
    Sr2lakdInst S L menu N es ηs C0 K0 inst π rd (sr2lagGeoMap rc) η := by
  refine ⟨fun hR hJ => ?_, fun hn => ?_⟩
  · obtain ⟨Pc, Pt⟩ := hpos hR hJ
    have hrk : ∀ φ : Sr2lakDig (rc.lay η N es),
        ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).pe (sr2lcDigits φ) ≤
          ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ).peB → ∀ P : Fin numR × Fin nP,
        sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
          sr2lagRKr (rc.lay η N es) :=
      fun φ hφ _ => sr2lag_rankB_lt hLay.ok φ (Pt.pinj φ hφ).1 _ _
    exact
      { rad_pos := lt_trans one_pos (sr2lag_one_lt_rad _)
        frame := sr2lakog_frame rc hR hJ hLay.ok hdec Pc.sz
        lab := sr2lakog_lab rc hR hJ hLay.ok hrk hdec
        child := sr2lakog_child rc hL hk hdom hR hJ hLay.nTy hLay.cross hLay.rateT hLay.rateS
        size := Pc.size
        keycls := sr2lakog_keycls rc hR hJ (fun φ hφ => sr2lakog_hyp hLay.ok φ π (hrk φ hφ))
          hLay.key
        pe := Pt.pe }
  · obtain ⟨D, Dt⟩ := hdeg hn
    have hH : ∀ φ : Sr2lakDig (rc.lay η N es),
        ((sr2lagGeoMap rc).deg η N es inst π rd).pe (sr2lcDigits φ) ≤
          ((sr2lagGeoMap rc).deg η N es inst π rd).peB →
        Sr2lakogHyp (rc.lay η N es) (rc.M η N es) φ numR π :=
      fun φ hφ => sr2lakog_hyp hLay.ok φ π fun _ =>
        sr2lag_rankB_lt hLay.ok φ (Dt.pinj φ hφ).1 _ _
    exact
      { rad_pos := lt_trans one_pos (sr2lag_one_lt_rad _)
        frame := fun φ hφ =>
          have h := D.sz φ hφ
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sr2lag_locOK hLay.ok φ⟩
        size := D.size
        keycls := sr2lakog_keycls_deg rc hH hLay.key
        pe_step := fun pre hlen hlt =>
          sr2lakoe_step (rc.Dn η N es) (sr2lagPot (rc.tests η N es inst π rd))
            (lt_trans one_pos (sr2lag_one_lt_rad _)) pre hlen hlt
        pe_init := le_rfl
        pe_word := Dt.pe_word }

/-! ## 3. Monotonicity in the constants -/

section Mono

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)}
  {rc : Sr2lagRecipe} {η : ℚ} {N : ℕ} {es : List ℕ} {ηs : ℚ} {C0 C1 : ℝ} {K0 K1 : ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
  {rd : Sr2lcRd numI w}

theorem sr2laka_sizeOK_mono {fam : Sr2lcFam numR numJ w nP} (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (hC : C0 ≤ C1) (hK : K0 ≤ K1) (h : Sr2lakoSizeOK S L N es ηs C0 K0 inst π rd fam) :
    Sr2lakoSizeOK S L N es ηs C1 K1 inst π rd fam := by
  have P := fun r => sr2lakom_pow_le hC0 hC hK hN r
  have hNK : N ^ K0 ≤ N ^ K1 := Nat.pow_le_pow_right hN hK
  have hL : ∀ a, a ≤ K0 * (Nat.log2 N + 1) → a ≤ K1 * (Nat.log2 N + 1) :=
    fun a ha => ha.trans (Nat.mul_le_mul_right _ hK)
  exact
    { price := fun φ hφ => (h.price φ hφ).trans (P _)
      tlog := fun φ hφ => hL _ (h.tlog φ hφ)
      tsz := fun φ hφ => ⟨hL _ (h.tsz φ hφ).1, (h.tsz φ hφ).2.trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hK))⟩
      hist := ⟨h.hist.1, h.hist.2.1, h.hist.2.2.1, h.hist.2.2.2.trans (P _)⟩
      isize := fun φ hφ => (h.isize φ hφ).trans (P _)
      work := fun φ hφ => (h.work φ hφ).trans (P _)
      sizes := h.sizes
      sz := ⟨h.sz.1.trans hNK, h.sz.2.1.trans hNK, fun φ hφ =>
        ⟨(h.sz.2.2.1 φ hφ).1.trans hNK, (h.sz.2.2.1 φ hφ).2.1.trans hNK, (h.sz.2.2.1 φ hφ).2.2⟩,
        h.sz.2.2.2.trans hNK⟩ }

theorem sr2laka_peOK_mono {fam : Sr2lcFam numR numJ w nP} (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (hC : C0 ≤ C1) (hK : K0 ≤ K1) (h : Sr2lakoPeOK S L N es ηs C0 K0 fam) :
    Sr2lakoPeOK S L N es ηs C1 K1 fam where
  pe_step := h.pe_step
  pe_init := h.pe_init
  pe_word pre := (h.pe_word pre).trans (Nat.pow_le_pow_right hN hK)
  pe_final φ hφ p hp α hα := (h.pe_final φ hφ p hp α hα).trans (sr2lakom_pow_le hC0 hC hK hN _)

theorem sr2laka_layF_mono (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1)
    (h : Sr2lakaLayF L rc η N es ηs C0 K0) : Sr2lakaLayF L rc η N es ηs C1 K1 where
  ok := h.ok
  nTy := h.nTy
  cross := h.cross.trans (Nat.mul_le_mul_right _ hK)
  rateT := h.rateT
  rateS := h.rateS
  key := h.key.trans (sr2lakom_pow_le hC0 hC hK hN _)

theorem sr2laka_posC_mono (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1)
    {hR : 0 < numR} {hJ : 0 < numJ}
    (h : Sr2lakaPosC S L menu rc η N es ηs C0 K0 inst π rd hR hJ) :
    Sr2lakaPosC S L menu rc η N es ηs C1 K1 inst π rd hR hJ :=
  ⟨h.sz, sr2laka_sizeOK_mono hN hC0 hC hK h.size⟩

theorem sr2laka_posT_mono (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1)
    {hR : 0 < numR} {hJ : 0 < numJ}
    (h : Sr2lakaPosT S L rc η N es ηs C0 K0 inst π rd hR hJ) :
    Sr2lakaPosT S L rc η N es ηs C1 K1 inst π rd hR hJ :=
  ⟨h.pinj, sr2laka_peOK_mono hN hC0 hC hK h.pe⟩

theorem sr2laka_degC_mono (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1)
    (h : Sr2lakaDegC S L menu rc η N es ηs C0 K0 inst π rd) :
    Sr2lakaDegC S L menu rc η N es ηs C1 K1 inst π rd :=
  ⟨h.sz, sr2laka_sizeOK_mono hN hC0 hC hK h.size⟩

theorem sr2laka_degT_mono (hN : 1 ≤ N) (hK : K0 ≤ K1) (h : Sr2lakaDegT rc η N es K0 inst π rd) :
    Sr2lakaDegT rc η N es K1 inst π rd :=
  ⟨h.pinj, fun pre => (h.pe_word pre).trans (Nat.pow_le_pow_right hN hK)⟩

end Mono

/-! ## 4. Tiles -/

theorem sr2laka_si_tile (rc : Sr2lagRecipe) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) :
    (sr2lakFam (sr2lagGeoMap rc) η N es inst π rd).si = rc.si η N es ∧
      (sr2lakFam (sr2lagGeoMap rc) η N es inst π rd).tile = rc.tile η N es := by
  unfold sr2lakFam
  split_ifs <;> exact ⟨rfl, rfl⟩

/-! ## 5. The kind from a recipe -/

/-- **The conclusion of `sr2la_kind` from a recipe.** `hC` (piece C: layout and size facts) and
`hT` (estimator facts; may assume `Sr2lagLayOK` and `nTy = L.nb`) come with independent constants,
merged by monotonicity. The positive size facts of `hC` may assume P-injectivity at good digits. -/
theorem sr2laka_kind_of_recipe {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (n : ℕ) (rc : Sr2lagRecipe) (kη : ℕ)
    (tiles : ℚ → List (ℚ × ℚ × ℚ))
    (tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2)
    (htile : ∀ η N es, (tiles η)[rc.si η N es]? = some (rc.tile η N es))
    (hC : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lakaLayF L rc η N es (kη * η) C0 K0 ∧
        (∀ (hR : 0 < numR) (hJ : 0 < numJ), Sr2lakaGoodInj rc η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
          Sr2lakaPosC S L (sr2lakMenu L n) rc η N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr) hR hJ) ∧
        (¬ (0 < numR ∧ 0 < numJ) → Sr2lakaGoodInjD rc η N es inst π (Sr2lcRd.ofCsr csr) →
          Sr2lakaDegC S L (sr2lakMenu L n) rc η N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)))
    (hT : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lagLayOK (rc.lay η N es) (rc.M η N es) → (rc.lay η N es).nTy = L.nb →
        (∀ (hR : 0 < numR) (hJ : 0 < numJ),
          Sr2lakaPosT S L rc η N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr) hR hJ) ∧
        (¬ (0 < numR ∧ 0 < numJ) → Sr2lakaDegT rc η N es K0 inst π (Sr2lcRd.ofCsr csr)))
    (R : Sr2lakRam S L n (sr2lagGeoMap rc) kη (sr2lakEmax L)) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2laMenuFactor L f := by
  refine sr2lakd_kind har n (sr2lagGeoMap rc) kη tiles tiles_pos (fun η N es _ _ _ _ _ inst π rd => ?_)
    (sr2lakEmax L) (sr2lakEmax_pos L) (fun η hη hle => ?_) R
  · obtain ⟨h1, h2⟩ := sr2laka_si_tile rc η N es inst π rd
    rw [h1, h2]; exact htile η N es
  · obtain ⟨N1, C1, K1, hN1, hC1, h1⟩ := hC η hη hle
    obtain ⟨N2, C2, K2, hN2, hC2, h2⟩ := hT η hη hle
    refine ⟨max N1 N2, max C1 C2, max K1 K2, le_max_of_le_left hN1, le_max_of_le_left hC1,
      fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
    have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
    have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
    have hNp : 1 ≤ N := le_trans hN1 hN1'
    obtain ⟨hLay, hPos, hDeg⟩ := h1 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE
      hN1' hpre
    obtain ⟨hPT, hDT⟩ := h2 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN2' hpre
      hLay.ok hLay.nTy
    have m1 := fun {X : Prop} (f : 0 ≤ C1 → C1 ≤ max C1 C2 → K1 ≤ max K1 K2 → X) =>
      f (by linarith) (le_max_left _ _) (le_max_left _ _)
    exact sr2laka_inst hL hk hpre.dom hpre.pool.2.1
      (m1 (sr2laka_layF_mono hNp · · · hLay))
      (fun hR hJ => ⟨m1 (sr2laka_posC_mono hNp · · · (hPos hR hJ (hPT hR hJ).pinj)),
        sr2laka_posT_mono hNp (by linarith) (le_max_right _ _) (le_max_right _ _) (hPT hR hJ)⟩)
      (fun h => ⟨m1 (sr2laka_degC_mono hNp · · · (hDeg h (hDT h).pinj)),
        sr2laka_degT_mono hNp (le_max_right _ _) (hDT h)⟩)

/-! ## 6. Estimator facts from the affine test list -/

/-- The final test level `Mu = Σ_j mb_j / θ_j + 1/Dn` of `sr2late_fin`. -/
noncomputable def sr2lakaMu (lay : Sr2lakLay) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ)
    (mb : Fin 5 → ℝ) (Dn : ℕ) : ℝ :=
  (∑ j : Fin 5, mb j / (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get
    (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁).symm j)).2 : ℝ)) + 1 / Dn

/-- **Good digits from the final test bounds**: the PI test (index 4, allowance 1) gives
P-injectivity when `Mu < 1`; the representative bound `hX` is supplied. -/
theorem sr2laka_goodX_of_fin {lay : Sr2lakLay} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {u₀ u₁ : ℕ → ℚ} {θ₀ θ₁ : ℚ}
    {Mu : ℝ} (hMu : Mu < 1) {φ : Sr2lakDig lay}
    (hfin : ∀ i : Fin (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length,
      ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
        (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) * Mu)
    (hX : ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF)) :
    Sr2lakaGoodX φ := by
  refine ⟨?_, hX⟩
  have h4 : ((sr2ltpiT φ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * Mu :=
    hfin ⟨4, by rw [sr2lateTests_len]; norm_num⟩
  have : ((sr2ltpiT φ : ℚ) : ℝ) < 1 := by
    calc ((sr2ltpiT φ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * Mu := h4
      _ < 1 := by simpa using hMu
  exact sr2late_pinj φ (by exact_mod_cast this)

/-- **`Sr2lakaPosT` for the affine test list**: from `0 < Dn`, positive allowances, test-mean
bounds `mb`, `Mu < 1`, the pointwise word bound and the budget. -/
theorem sr2laka_posT_of_tests {S : Sr2NodeSpec} {L : Sr2LaySpec} {rc : Sr2lagRecipe} {η : ℚ}
    {N : ℕ} {es : List ℕ} {ηs : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
    (hR : 0 < numR) (hJ : 0 < numJ)
    (hok : Sr2lagLayOK (rc.lay η N es) (rc.M η N es)) (hnb : L.nb = (rc.lay η N es).nTy)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hN : 2 ≤ N) (hnp : L.np ≤ 2) (u₀ u₁ : ℕ → ℚ) (hu₀ : ∀ g, 0 ≤ u₀ g) (hu₁ : ∀ g, 0 ≤ u₁ g)
    (hu : ∀ p < L.np, ∀ α < L.na p, ∀ j : Fin L.nb,
      (L.alt j p α).u = (if p = 0 then u₀ else u₁) j.val)
    {θ₀ θ₁ : ℚ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (htests : rc.tests η N es inst π rd = sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁)
    (hD : 0 < rc.Dn η N es) (mb : Fin 5 → ℝ) (hmb : ∀ i, 0 ≤ mb i)
    (hmean : ∀ i : Fin 5, (∑ φ, ((((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get
      (Fin.cast (sr2lateTests_len (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).symm i)).1 φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig (rc.lay η N es)) : ℝ) ≤ mb i)
    (hMu : sr2lakaMu (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es) < 1)
    (hpot : ∀ φ, 0 ≤ sr2lagPot (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) φ ∧
      (rc.Dn η N es : ℚ) * sr2lagPot (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) φ ≤
        (N ^ K0 : ℕ))
    (hbud : ∀ p < L.np, ∀ α < L.na p,
      sr2latlKap S L N es p (rc.lay η N es) inst * (((if p = 0 then θ₀ else θ₁ : ℚ)) : ℝ) *
          sr2lakaMu (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es) ≤
        sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
          L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + ηs))
    (hX : ∀ φ : Sr2lakDig (rc.lay η N es),
      sr2lagPe (rc.Dn η N es) (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) (sr2lcDigits φ) ≤
        sr2lagPe (rc.Dn η N es) (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) [] →
      (∀ i : Fin (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).length,
        ((((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
          (((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) *
            sr2lakaMu (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es)) →
      ((sr2lagRepsX φ).card : ℝ) * 17 ^ (rc.lay η N es).dX ≤ 2 * 2 ^ (17 * (rc.lay η N es).mF)) :
    Sr2lakaPosT S L rc η N es ηs C0 K0 inst π rd hR hJ := by
  set lay := rc.lay η N es
  set T := sr2lateTests lay inst π u₀ u₁ θ₀ θ₁ with hTdef
  set Mu := sr2lakaMu lay inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es)
  have hfin : ∀ φ : Sr2lakDig lay,
      sr2lagPe (rc.Dn η N es) T (sr2lcDigits φ) ≤ sr2lagPe (rc.Dn η N es) T [] →
      ∀ i : Fin T.length, ((((T.get i).1 φ : ℚ) : ℝ)) ≤ (((T.get i).2 : ℚ) : ℝ) * Mu :=
    fun φ h => sr2late_fin lay inst π hD u₀ u₁ hθ₀ hθ₁ mb hmb hmean φ h
  have hfd : ((sr2lagGeoMap rc).fd η N es inst π rd hR hJ) =
      sr2lagFD lay (rc.M η N es) π ⟨0, hR⟩ ⟨0, hJ⟩ (rc.Dn η N es) T (rc.si η N es)
        (rc.tile η N es) := by
    show sr2lagFD lay (rc.M η N es) π ⟨0, hR⟩ ⟨0, hJ⟩ (rc.Dn η N es)
      (rc.tests η N es inst π rd) (rc.si η N es) (rc.tile η N es) = _
    rw [htests]
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [hfd] at hφ
    exact sr2laka_goodX_of_fin hMu (hfin φ hφ) (hX φ hφ (hfin φ hφ))
  · rw [hfd, sr2lakFamOf_eq]
    exact sr2lakoe_peOK (rc.Dn η N es) (sr2lagPot T) _ _ _ _
      (lt_trans one_pos (sr2lag_one_lt_rad lay)) hpot
      (fun i φ => ((((T.get i).1 φ : ℚ) : ℝ))) (fun i => (((T.get i).2 : ℚ) : ℝ)) Mu hfin
      (fun φ h => sr2late_hlink inst π rd ⟨0, hR⟩ ⟨0, hJ⟩ hok hdec hN hnb hnp u₀ u₁ hu₀ hu₁ hu
        θ₀ θ₁ Mu φ (hfin φ h) hMu _ hbud)

/-- **`Sr2lakaDegT` for the affine test list** (degenerate instances: same estimator; only the
test-mean bounds, `Mu < 1`, the pointwise word bound and the representative bound are used). -/
theorem sr2laka_degT_of_tests {rc : Sr2lagRecipe} {η : ℚ} {N : ℕ} {es : List ℕ} {K0 : ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {rd : Sr2lcRd numI w} (u₀ u₁ : ℕ → ℚ) {θ₀ θ₁ : ℚ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (htests : rc.tests η N es inst π rd = sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁)
    (hD : 0 < rc.Dn η N es) (mb : Fin 5 → ℝ) (hmb : ∀ i, 0 ≤ mb i)
    (hmean : ∀ i : Fin 5, (∑ φ, ((((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get
      (Fin.cast (sr2lateTests_len (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).symm i)).1 φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig (rc.lay η N es)) : ℝ) ≤ mb i)
    (hMu : sr2lakaMu (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es) < 1)
    (hpot : ∀ φ, 0 ≤ sr2lagPot (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) φ ∧
      (rc.Dn η N es : ℚ) * sr2lagPot (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) φ ≤
        (N ^ K0 : ℕ))
    (hX : ∀ φ : Sr2lakDig (rc.lay η N es),
      sr2lagPe (rc.Dn η N es) (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) (sr2lcDigits φ) ≤
        sr2lagPe (rc.Dn η N es) (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁) [] →
      (∀ i : Fin (sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).length,
        ((((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
          (((sr2lateTests (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) *
            sr2lakaMu (rc.lay η N es) inst π u₀ u₁ θ₀ θ₁ mb (rc.Dn η N es)) →
      ((sr2lagRepsX φ).card : ℝ) * 17 ^ (rc.lay η N es).dX ≤ 2 * 2 ^ (17 * (rc.lay η N es).mF)) :
    Sr2lakaDegT rc η N es K0 inst π rd := by
  refine ⟨fun φ hφ => ?_, fun pre => ?_⟩
  · have hφ' : sr2lagPe (rc.Dn η N es) (rc.tests η N es inst π rd) (sr2lcDigits φ) ≤
        sr2lagPe (rc.Dn η N es) (rc.tests η N es inst π rd) [] := hφ
    rw [htests] at hφ'
    have hfin := sr2late_fin (rc.lay η N es) inst π hD u₀ u₁ hθ₀ hθ₁ mb hmb hmean φ hφ'
    exact sr2laka_goodX_of_fin hMu hfin (hX φ hφ' hfin)
  · show sr2lagPe (rc.Dn η N es) (rc.tests η N es inst π rd) pre ≤ N ^ K0
    rw [htests]
    exact sr2lakoe_word (rc.Dn η N es) _ hpot pre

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
# W16(a) affine kind, piece C: the spare capacity holds eventually (`ModSr2LayAffineKindRecipeBig`)

Prefix `sr2lakrb`. The spare template length is `g = b′ − b_w = ⌊n/D⌋ M Q` (`sr2lakrb_g`), linear in
`n`, so `g r ≥ 4` eventually and `2^{g m_U}` eventually beats the linear `2 max(16, ⌈b′ c⌉)`.

* `sr2lakrb_big_ev : ∀ᶠ n in atTop, Sr2lakBig L n`;
* `sr2lakrb_big : ∃ n0, ∀ n ≥ n0, Sr2lakBig L n`.
-/

/-
* ModSr2LayAffineKindRecipeEta (sr2lake): `sr2lakEmax`, the ηmax interface (main-approved).
* ModSr2LayAffineKindRecipeRates (sr2lakrt): cross/rateT/rateS (`sr2lakrt_rates`), totals, core.
* ModSr2LayAffineKindRecipeKey (sr2lakrk), NEW:
  - `sr2lakrk_blk`: per block (8 ≤ bw σ) 2^{ap+rl} 17^{sp} ≤ 2^{W y}, tp + rt = W t,
    17^{dX_j} ≤ 2^{W f}, 17^{dZ_j} ≤ 2^{W z} (no loss in rl's truncated subtraction);
  - `sr2lakrk_key`: the keycls field `key` of Sr2lakaRates (C = 4·2^{bw Σ k}, any K);
  - `sr2lakrk_powG`/`sr2lakrk_pow`: 2^{Σ ns_j bw g_j} ≤ sr2lcPow (…) K N (mix g + (η/δ) mix g);
  - `sr2lakrk_cost_pos`, `sr2lakrk_D_two` (2 ≤ D: the D = 1 worry is void),
    `sr2lakrk_bw_big` (∃ n0, ∀ n ≥ n0, 8 ≤ bw σ), `sr2lakrk_bw_ge` (bw ≥ B eventually);
  - `sr2lakrk_Kη_full`, `sr2lakrk_Kη`: (16 + Σ_j (|R_j| + |gains_j|)) η/δ + 9η ≤ kη η.
  Nobody
  outside the Recipe* files unfolds it.
* ModSr2LayAffineKindRecipeCAsm (sr2lakrca), NEW: `Sr2lakrcaSizeObl` (PosC/DegC half only) and
  `sr2lakrca_C hk hL : (∃ n0, ∀ n ≥ n0, ∀ Dn T, Sr2lakrcaSizeObl S L n Dn T) → conclusion of
  sr2lakas_C`.
* ModSr2LayAffineKindRecipeR4 (sr2lakr4), NEW, built: X, K (given 8(1+cs_β) ≤ 2^8), PI test
  means ≤ 1/8 (`sr2lakr4_X`, `sr2lakr4_K`, `sr2lakr4_PI`), from colF_free and rho_z.
  ModSr2LayAffineKindRecipeCDone: `sr2lakas_C_done : type_of% @sr2lakas_C` (built). Main wires
  sr2lakas_Csz into Assembly in place of sr2lakas_C.

Remaining, in order:
1.
   Pointers: sr2lagEnt (GeoMap), sr2lakMenu_mem (Menu: groupings with ≤ nb·H groups of ≤ B
   copies), nested analogs sr2lnks_ent_mem (NestedKindFamSize) and sr2lnkh_hist (NestedKindHist);
   lift +η size bounds to +σ/4+η with sr2lcSizes_slack / sr2lcSize_slack_le (LayCoreDefs).
2. The plain recipe sr2lakRecipe (main's item): T := sr2lateTests lay inst π u₀ u₁
   (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁). Bq₀, Bq₁ from sr2lbq_hBq0/1
   (ModSr2LayAffineKindTestsBqFin): rational Bq_p ≤ sr2lcPow (c·2^Dc) 0 N (−gain + sr2lbqEe);
   pass Y := sr2lbqYty L p to sr2lsok_main_OK/pure_OK (hY: sr2lbq_Ypos); c(bw) ≤ σ/4 is
   sr2lbq_cbw (BqCb, needs B0 ≤ bw: `sr2lakrk_bw_ge`); the η part via sr2lbq_sumG_le (BqGn) and
   `sr2lakrk_Kη_full`. hST/hCR: `sr2lakrk_ST`/`sr2lakrk_CR`; X/K/PI: sr2lakr4_*.

Pitfalls:
* Sr2lagRecOK mentions τ; use sr2lakro_recOK_R. Fields of sr2lakTyR are the base's (rfl), e.g.
  `(sr2lakTy L n j).uT = W R − W t − fT − oT` holds by `rw [hty]; rfl`.
* W q = ⌊bw q⌋ is EXACT on every ledger rate (sr2lakro_W / sr2lakrk_W); the only losses are the
  log₁₇ floors and the clog in rl.
* `rw [← sr2lakrt_tot]` needs the function given explicitly (`sr2lakrt_tot L n η N es (fun τ => …)`).
* gcongr may close side goals itself; don't follow it with fixed bullets.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

theorem sr2lakrb_g (L : Sr2LaySpec) (n : ℕ) :
    (sr2lakBp L n : ℚ) - sr2lakBw L n = ((n / sr2lakD L * (sr2lakM L * sr2lakQ L) : ℕ) : ℚ) := by
  unfold sr2lakBw sr2lakBp sr2lakNw
  push_cast [Nat.cast_sub (Nat.div_le_self _ _)]
  ring

section Spec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lakrb_bigJ (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw)
    (hd : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense = false) :
    ∀ᶠ n in Filter.atTop,
      (4 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) *
        ((sr2LEvalO a pw.1 pw.2).target + (sr2LEvalO a pw.1 pw.2).source - a.rho) ∧
      2 * max 16 ⌈(sr2lakBp L n : ℚ) * ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy +
          (sr2LEvalO a pw.1 pw.2).target + a.vt)⌉₊ ≤
        2 ^ ⌊((sr2lakBp L n : ℚ) - sr2lakBw L n) *
          ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy)⌋₊ := by
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨-, -, -, eACU, -, -⟩ := sr2lakst_ex_rates hk hL 1 j
  unfold sr2lakstE at eACU
  rw [hr] at eACU
  simp only [hd, Bool.false_eq_true, if_false, sr2laGate] at eACU
  have hbp1 : (0 : ℚ) < sr2lakBp L 1 := by exact_mod_cast sr2lakBp_pos L one_pos
  generalize hOt : (sr2LEvalO a pw.1 pw.2).target = Ot at eACU ⊢
  generalize hOs : (sr2LEvalO a pw.1 pw.2).source = Os at eACU ⊢
  have hsrc : sr2LSlack ≤ Os - a.rho - a.vt := hOs ▸ hAff.colO_src
  have hOtv : 0 ≤ Ot + a.vt := by
    have h0 : (0 : ℚ) ≤ (sr2lakstEx L 1 j).ACU := Nat.cast_nonneg _
    rw [eACU] at h0
    by_contra hc
    have := mul_neg_of_pos_of_neg hbp1 (show Ot + Os - a.rho - (Os - a.rho - a.vt) < 0 by linarith)
    linarith
  have hxf := hAff.xf_pos
  have hvy := hAff.vy_pos
  have hrz := hAff.rho_z
  have hz := hAff.z_pos
  have hvt := hAff.vt_pos
  -- constants
  obtain ⟨D, hD⟩ : ∃ D, D = sr2lakD L := ⟨_, rfl⟩
  obtain ⟨MQ, hMQ⟩ : ∃ MQ, MQ = sr2lakM L * sr2lakQ L := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ sr2lakD_pos L
  have hMQ0 : 0 < MQ := hMQ ▸ Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L)
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈1 / sr2LSlack⌉₊ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact Nat.ceil_pos.2 (by positivity)
  have hKσ : 1 / (K : ℚ) ≤ sr2LSlack := by
    rw [div_le_iff₀ (by exact_mod_cast hK0)]
    have : 1 / sr2LSlack ≤ (K : ℚ) := hK ▸ Nat.le_ceil _
    rw [div_le_iff₀ hσ] at this
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = ⌈(MQ : ℚ) * (Os + a.xf + a.vy + Ot + a.vt)⌉₊ := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := sr2lnkn_exp_beats (2 * (16 + D * K * C))
  obtain ⟨N4, hN4⟩ : ∃ N4, N4 = ⌈4 / sr2LSlack⌉₊ := ⟨_, rfl⟩
  rw [Filter.eventually_atTop]
  refine ⟨(K * L0 + N4) * D, fun n hn => ?_⟩
  have hnD : K * L0 + N4 ≤ n / D := (Nat.le_div_iff_mul_le hD0).2 hn
  have hg : (sr2lakBp L n : ℚ) - sr2lakBw L n = ((n / D * MQ : ℕ) : ℚ) := by
    rw [sr2lakrb_g, hD, hMQ]
  rw [hg]
  have hgD : ((n / D : ℕ) : ℚ) ≤ ((n / D * MQ : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ hMQ0
  have hnD0 : (0 : ℚ) ≤ ((n / D : ℕ) : ℚ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · -- orb
    have h4 : 4 / sr2LSlack ≤ ((n / D : ℕ) : ℚ) := by
      have : 4 / sr2LSlack ≤ (N4 : ℚ) := hN4 ▸ Nat.le_ceil _
      exact this.trans (by exact_mod_cast (Nat.le_add_left _ _).trans hnD)
    have hr' : sr2LSlack ≤ Ot + Os - a.rho := by linarith
    calc (4 : ℚ) = 4 / sr2LSlack * sr2LSlack := by field_simp
      _ ≤ ((n / D * MQ : ℕ) : ℚ) * (Ot + Os - a.rho) :=
          mul_le_mul (h4.trans hgD) hr' hσ.le (Nat.cast_nonneg _)
  · -- key
    have hbp : (sr2lakBp L n : ℚ) = (n : ℚ) * MQ := by
      rw [hMQ]; unfold sr2lakBp; push_cast; ring
    have hceil : ⌈(sr2lakBp L n : ℚ) * (Os + a.xf + a.vy + Ot + a.vt)⌉₊ ≤ n * C := by
      apply Nat.ceil_le.2
      rw [hbp, mul_assoc]
      push_cast
      have : (MQ : ℚ) * (Os + a.xf + a.vy + Ot + a.vt) ≤ C := hC ▸ Nat.le_ceil _
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = n / D / K := ⟨_, rfl⟩
    have hℓL : L0 ≤ ℓ := by
      rw [hℓ]; exact (Nat.le_div_iff_mul_le hK0).2 (by nlinarith)
    have hfl : ℓ ≤ ⌊((n / D * MQ : ℕ) : ℚ) * (Os + a.xf + a.vy)⌋₊ := by
      apply Nat.le_floor
      have h1 : (ℓ : ℚ) ≤ ((n / D : ℕ) : ℚ) / K := hℓ ▸ Nat.cast_div_le
      have h2 : ((n / D : ℕ) : ℚ) / K ≤ ((n / D : ℕ) : ℚ) * sr2LSlack := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hKσ hnD0
      have h3 : ((n / D : ℕ) : ℚ) * sr2LSlack ≤ ((n / D * MQ : ℕ) : ℚ) * (Os + a.xf + a.vy) :=
        mul_le_mul hgD (by linarith) hσ.le (Nat.cast_nonneg _)
      linarith
    have hnlt : n < D * K * (ℓ + 1) := by
      have e1 := Nat.lt_mul_div_succ n hD0
      have e2 := Nat.lt_mul_div_succ (n / D) hK0
      rw [← hℓ] at e2
      have : n / D + 1 ≤ K * (ℓ + 1) := e2
      calc n < D * (n / D + 1) := e1
        _ ≤ D * (K * (ℓ + 1)) := Nat.mul_le_mul_left _ this
        _ = D * K * (ℓ + 1) := by ring
    have hB := hL0 ℓ hℓL
    calc 2 * max 16 ⌈(sr2lakBp L n : ℚ) * (Os + a.xf + a.vy + Ot + a.vt)⌉₊
        ≤ 2 * (16 + n * C) := Nat.mul_le_mul_left 2 (max_le (by omega) (by omega))
      _ ≤ 2 * (16 + D * K * (ℓ + 1) * C) := by
          have := Nat.mul_le_mul_right C hnlt.le; omega
      _ ≤ 2 * (16 + D * K * C) * (ℓ + 1) := by nlinarith
      _ ≤ 2 ^ ℓ := hB
      _ ≤ _ := Nat.pow_le_pow_right two_pos hfl

include hk hL in
/-- **The spare capacity holds for all large `n`.** -/
theorem sr2lakrb_big_ev : ∀ᶠ n in Filter.atTop, Sr2lakBig L n := by
  have h : ∀ j : Fin L.nb, ∀ᶠ n in Filter.atTop, ∀ a pw, (L.blk j).lrec = .affine a pw →
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense = false →
      (4 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) *
          ((sr2LEvalO a pw.1 pw.2).target + (sr2LEvalO a pw.1 pw.2).source - a.rho) ∧
        2 * max 16 ⌈(sr2lakBp L n : ℚ) * ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy +
            (sr2LEvalO a pw.1 pw.2).target + a.vt)⌉₊ ≤
          2 ^ ⌊((sr2lakBp L n : ℚ) - sr2lakBw L n) *
            ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy)⌋₊ := by
    intro j
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    cases hd : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense
    · filter_upwards [sr2lakrb_bigJ hk hL j hr hd] with n hn
      intro a' pw' hr' _
      rw [hr] at hr'
      cases hr'
      exact hn
    · exact Filter.Eventually.of_forall fun n a' pw' hr' hd' => by
        rw [hr] at hr'; cases hr'; rw [hd] at hd'; cases hd'
  filter_upwards [Filter.eventually_all.2 h] with n hn
  exact fun j => hn j

include hk hL in
theorem sr2lakrb_big : ∃ n0, ∀ n ≥ n0, Sr2lakBig L n :=
  Filter.eventually_atTop.1 (sr2lakrb_big_ev hk hL)

end Spec

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind: assembly at the concrete recipe (`ModSr2LayAffineKindAsmRc`)

Prefix `sr2laka`. Specializes `sr2laka_kind_of_recipe` (ModSr2LayAffineKindAsm) to the recipe
`sr2lakRecipeOf S L n Dn T` (piece C), the nested tile grid `sr2lnkhTl` and the slack multiplier
`sr2lakKη L n`. Proved here: the tiles (`sr2lnkh_pos`, `sr2laka_rc_tile`), `Sr2lagLayOK` from
`Sr2lakBig L n` (`sr2lakrc_layOK`), `nTy = L.nb` (`rfl`).

Remaining obligations, stated as Props:
* `Sr2lakaCObl S L n Dn T` (piece C): per `0 < η ≤ sr2lakEmax L`, constants `N0, C0, K0` such that every
  instance with `Sr2lcPre` has the layout rates `Sr2lakaRates` (crossings `≤ K0 (log₂ N + 1)`, the
  two exchange-rate bounds, the keycls rate at `k + σ/4 + kη η`), the positive size facts
  `Sr2lakaPosC` (may assume `Sr2lakaGoodInj`: P-injectivity and few fixed-orbit representatives
  at good digits) and the degenerate ones `Sr2lakaDegC` (may assume `Sr2lakaGoodInjD`);
* `Sr2lakaTObl S L n Dn T` (tests): `Sr2lakaPosT` (GoodX at good digits and `Sr2lakoPeOK`) and,
  for degenerate instances, `Sr2lakaDegT` (GoodX at good digits and the word bound), assuming
  `Sr2lagLayOK` and `nTy = L.nb`; `sr2laka_posT_of_tests` / `sr2laka_degT_of_tests` derive them
  for `T = sr2lateTests …`;
* the RAM half `Sr2lakRam S L n (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) (sr2lakKη L n)
  (sr2lakEmax L)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **Layout rate facts** of a layout (piece C). -/
structure Sr2lakaRates (L : Sr2LaySpec) (lay : Sr2lakLay) (N : ℕ) (es : List ℕ) (ηs : ℚ)
    (C0 : ℝ) (K0 : ℕ) : Prop where
  cross : lay.FT + lay.OT ≤ K0 * (Nat.log2 N + 1)
  rateT : srExchRate N (lay.FT + lay.OT) ≤
    L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack
  rateS : srExchRate N (lay.FS + lay.OS) ≤
    L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack
  key : ((lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ : ℕ) : ℝ) ≤
    sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + ηs)

/-- **Piece C's obligation** for the recipe `sr2lakRecipeOf S L n Dn T`. -/
def Sr2lakaCObl (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ)
    (T : Sr2lakTestsT L n) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lakaRates L (sr2lakLay L n η N es) N es (sr2lakKη L n * η) C0 K0 ∧
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakaPosC S L (sr2lakMenu L n) (sr2lakRecipeOf S L n Dn T) η N es (sr2lakKη L n * η)
          C0 K0 inst π (Sr2lcRd.ofCsr csr) hR hJ) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakaDegC S L (sr2lakMenu L n) (sr2lakRecipeOf S L n Dn T) η N es (sr2lakKη L n * η)
          C0 K0 inst π (Sr2lcRd.ofCsr csr))

/-- **The estimator obligation** for the recipe `sr2lakRecipeOf S L n Dn T`. -/
def Sr2lakaTObl (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ)
    (T : Sr2lakTestsT L n) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L) → (sr2lakLay L n η N es).nTy = L.nb →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaPosT S L (sr2lakRecipeOf S L n Dn T) η N es (sr2lakKη L n * η) C0 K0 inst π
          (Sr2lcRd.ofCsr csr) hR hJ) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaDegT (sr2lakRecipeOf S L n Dn T) η N es K0 inst π (Sr2lcRd.ofCsr csr))

/-- The recipe's tile is the nested grid entry at its index. -/
theorem sr2laka_rc_tile (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ)
    (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lnkhTl η)[(sr2lakRecipeOf S L n Dn T).si η N es]? =
      some ((sr2lakRecipeOf S L n Dn T).tile η N es) := by
  have h : sr2lakSi S η N es < (sr2lnkhTl η).length := sr2lnkh_si_lt S η N es 0 0 0
  show (sr2lnkhTl η)[sr2lakSi S η N es]? =
    some ((sr2lnkhTl η).getD (sr2lakSi S η N es) (1, 1, 1))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **The conclusion of `sr2la_kind`** from the obligations at the concrete recipe. -/
theorem sr2laka_kind_of_obl {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (n : ℕ) (hBig : Sr2lakBig L n)
    (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n)
    (hC : Sr2lakaCObl S L n Dn T) (hT : Sr2lakaTObl S L n Dn T)
    (R : Sr2lakRam S L n (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) (sr2lakKη L n)
      (sr2lakEmax L)) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2laMenuFactor L f := by
  refine sr2laka_kind_of_recipe hk hL har n (sr2lakRecipeOf S L n Dn T) (sr2lakKη L n) sr2lnkhTl
    sr2lnkh_pos (sr2laka_rc_tile S L n Dn T) (fun η hη hle => ?_) hT R
  obtain ⟨N0, C0, K0, hN0, hC0, h⟩ := hC η hη hle
  refine ⟨N0, C0, K0, hN0, hC0, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE
    hN hpre => ?_⟩
  obtain ⟨hR, hP, hD⟩ := h lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  exact ⟨⟨sr2lakrc_layOK hk hL n hBig η N es, rfl, hR.cross, hR.rateT, hR.rateS, hR.key⟩, hP, hD⟩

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
# Affine per-tuple moments: two frames on one block (`ModSr2LayAffineKindMomTupFr`)

Prefix `sr2ltf`. One block section with `n` slots of mask types `d : Fin n → κ`. A frame is a
slot order `π` (common site `q` ↦ slot `π q`) and orientations `g_q`. Between a receiver frame
`(πR, gR)` and a donor frame `(πD, gD)` (with any per-site shift `e_q`), the crossing count at
site `q` is `srSiteExch (msk (d (πD q))) (msk (d (πR q))) h_q` with `h_q = gR_q⁻¹ ∘ (+e_q) ∘ gD_q`.

* `sr2ltf_sep_le` (**distinct frames**): for a fixed receiver frame, any per-site bijections
  `L_q` (`h_q = L_q (gD q)`), the mean over a uniform donor frame is at most the separated
  score bound of `sr2lkm_sep_section_le` (the score `D`).
* `sr2ltfComp`, `sr2ltf_conj_shift` (**common frame**): `g⁻¹ ∘ (+e) ∘ g` is the shift by
  `a⁻¹ e`, so the common-frame crossing is the form of `sr2lkt_blk_mean_le` (factor `G(e)`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Affine maps of `ZMod 17` -/

/-- Composition `g₂ ∘ g₁` of affine maps. -/
def sr2ltfComp (g₂ g₁ : SrAff17) : SrAff17 := (g₂.1 * g₁.1, (g₂.1 : ZMod 17) * g₁.2 + g₂.2)

/-- Inverse affine map. -/
def sr2ltfInv (g : SrAff17) : SrAff17 := (g.1⁻¹, -(((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * g.2))

theorem sr2ltf_comp_apply (g₂ g₁ : SrAff17) (j : ZMod 17) :
    srAff17Apply (sr2ltfComp g₂ g₁) j = srAff17Apply g₂ (srAff17Apply g₁ j) := by
  simp only [srAff17Apply, sr2ltfComp, Units.val_mul]; ring

theorem sr2ltf_inv_apply (g : SrAff17) (j : ZMod 17) :
    srAff17Apply (sr2ltfInv g) j = ((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (j - g.2) := by
  simp only [srAff17Apply, sr2ltfInv]; ring

/-- **The relative map of two frames** at one site: `gR⁻¹ ∘ (+e) ∘ gD`. -/
def sr2ltfRel (gR : SrAff17) (e : ZMod 17) (gD : SrAff17) : SrAff17 :=
  sr2ltfComp (sr2ltfInv gR) (sr2ltfComp (srShift17Aff e) gD)

theorem sr2ltf_rel_apply (gR : SrAff17) (e : ZMod 17) (gD : SrAff17) (j : ZMod 17) :
    srAff17Apply (sr2ltfRel gR e gD) j =
      ((gR.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (srAff17Apply gD j + e - gR.2) := by
  simp only [sr2ltfRel, sr2ltf_comp_apply, sr2ltf_inv_apply, srAff17Apply_shift]

theorem sr2ltf_comp_assoc (g₃ g₂ g₁ : SrAff17) :
    sr2ltfComp (sr2ltfComp g₃ g₂) g₁ = sr2ltfComp g₃ (sr2ltfComp g₂ g₁) := by
  refine Prod.ext (mul_assoc _ _ _) ?_
  simp only [sr2ltfComp, Units.val_mul]; ring

/-- Left composition with a fixed affine map is a bijection. -/
def sr2ltfLeft (h : SrAff17) : SrAff17 ≃ SrAff17 where
  toFun g := sr2ltfComp h g
  invFun g := sr2ltfComp (sr2ltfInv h) g
  left_inv g := by
    refine Prod.ext ?_ ?_
    · show h.1⁻¹ * (h.1 * g.1) = g.1
      exact inv_mul_cancel_left _ _
    · show ((h.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((h.1 : ZMod 17) * g.2 + h.2) +
          -(((h.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * h.2) = g.2
      rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]; ring
  right_inv g := by
    refine Prod.ext ?_ ?_
    · show h.1 * (h.1⁻¹ * g.1) = g.1
      exact mul_inv_cancel_left _ _
    · show (h.1 : ZMod 17) * (((h.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * g.2 +
          -(((h.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * h.2)) + h.2 = g.2
      rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, mul_neg, ← mul_assoc, Units.mul_inv,
        one_mul]; ring

/-- The relative map is a bijection in the donor orientation. -/
def sr2ltfRelE (gR : SrAff17) (e : ZMod 17) : SrAff17 ≃ SrAff17 :=
  sr2ltfLeft (sr2ltfComp (sr2ltfInv gR) (srShift17Aff e))

theorem sr2ltfRelE_apply (gR : SrAff17) (e : ZMod 17) (gD : SrAff17) :
    sr2ltfRelE gR e gD = sr2ltfRel gR e gD :=
  sr2ltf_comp_assoc _ _ _

/-- **Common frame**: `g⁻¹ ∘ (+e) ∘ g` is the shift by `a⁻¹ e`. -/
theorem sr2ltf_conj_shift (g : SrAff17) (e : ZMod 17) :
    sr2ltfRel g e g = srShift17Aff (((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * e) := by
  refine Prod.ext ?_ ?_
  · show g.1⁻¹ * (1 * g.1) = 1
    rw [one_mul, inv_mul_cancel]
  · show ((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (((1 : (ZMod 17)ˣ) : ZMod 17) * g.2 + e) +
        -(((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * g.2) = ((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * e
    rw [Units.val_one]; ring

/-! ## Distinct frames -/

section Sep

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Distinct frames on one block**: for a fixed receiver order `πR` and per-site bijections
`L_q` of the donor orientation, the mean over a uniform donor frame of
`2^{-u · crossing}` is at most the separated score bound. -/
theorem sr2ltf_sep_le (msk : κ → ℕ) (hmsk : ∀ i, msk i < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u)
    (d : Fin n → κ) (Y : κ → ℝ) (hY : ∀ j, 0 < Y j) (πR : Equiv.Perm (Fin n))
    (L : Fin n → SrAff17 ≃ SrAff17) :
    (∑ πD : Equiv.Perm (Fin n), ∑ gD : Fin n → SrAff17,
        ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ q, srSiteExch (msk (d (πD q))) (msk (d (πR q))) (L q (gD q)))) /
        ((n.factorial : ℝ) * (272 : ℝ) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card κ *
        ∏ i, ((∑ j, sr2lkmThSep msk u i j * ((sr2lkmCnt d j : ℝ) / (n : ℝ)) * Y j) /
          Y i) ^ sr2lkmCnt d i := by
  have h := sr2lkm_sep_section_le msk hmsk hu d Y hY
  simp only [Fintype.card_fin] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight πR)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv ((Equiv.piCongrRight L).trans (Equiv.arrowCongr πR (Equiv.refl _)))
    _ _ fun gD => ?_
  congr 1
  conv_rhs => rw [← Equiv.sum_comp πR]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Equiv.arrowCongr_apply, Equiv.Perm.mul_apply]

end Sep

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
# Affine per-tuple moments: the fixed crossing bridge (`ModSr2LayAffineKindMomTupBr`)

Prefix `sr2ltbr`. The crossing count of the fixed section of a base tuple, as a sum of site
exchanges of the two fixed frames (`sr2ltbr_crF_eq`):

`|sr2lagCrF φ τb| = Σ_{β < nB} Σ_{q < nF_β} srSiteExch (mask (πD q)) (mask (πR q)) (Rel (gR q) (e q) (gD q))`

with `πR, gR` (`πD, gD`) the fixed frame of the receiver (donor) source label at block `β`,
`e q = (E Δx)_{off β + q}` and `Rel gR e gD = gR⁻¹ ∘ (+e) ∘ gD` (`sr2ltfRel`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Lists -/

theorem sr2ltbr_list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

/-- Filtering indices of a list is filtering the list. -/
theorem sr2ltbr_filter_idx {α : Type*} (L : List α) (d : α) (C : α → Bool) :
    ((List.range L.length).filter fun k => C (L.getD k d)).length = (L.filter C).length := by
  have hL : (List.range L.length).map (fun k => L.getD k d) = L := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  conv_rhs => rw [← hL]
  rw [List.filter_map, List.length_map]
  rfl

/-! ## Slot permutations -/

/-- The slot permutation list. -/
def sr2ltbrPL (n d : ℕ) : List ℕ := (List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n)

theorem sr2ltbr_PL_perm (n d : ℕ) : (sr2ltbrPL n d).Perm (List.range n) := by
  unfold sr2ltbrPL
  rcases Nat.lt_or_ge (d % Nat.factorial n) (List.permutations (List.range n)).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.mem_permutations.mp (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]

theorem sr2ltbr_PL_nodup (n d : ℕ) : (sr2ltbrPL n d).Nodup :=
  (sr2ltbr_PL_perm n d).nodup_iff.mpr (List.nodup_range)

theorem sr2ltbr_PL_length (n d : ℕ) : (sr2ltbrPL n d).length = n := by
  rw [(sr2ltbr_PL_perm n d).length_eq, List.length_range]

theorem sr2ltbr_PL_lt (n d : ℕ) {x : ℕ} (hx : x ∈ sr2ltbrPL n d) : x < n :=
  List.mem_range.mp ((sr2ltbr_PL_perm n d).subset hx)

theorem sr2ltbr_perm_eq (n d q : ℕ) (hq : q < n) :
    sr2lagPerm n d q = (sr2ltbrPL n d)[q]'(by rw [sr2ltbr_PL_length]; exact hq) := by
  unfold sr2lagPerm
  exact List.getD_eq_getElem _ _ _

theorem sr2ltbr_perm_lt (n d q : ℕ) (hq : q < n) : sr2lagPerm n d q < n := by
  rw [sr2ltbr_perm_eq n d q hq]; exact sr2ltbr_PL_lt n d (List.getElem_mem _)

theorem sr2ltbr_permInv_perm (n d q : ℕ) (hq : q < n) :
    sr2lagPermInv n d (sr2lagPerm n d q) = q := by
  rw [sr2ltbr_perm_eq n d q hq]
  exact (sr2ltbr_PL_nodup n d).idxOf_getElem q _

/-- **Reindexing by a slot permutation**: `Σ_{p<n} f p (PermInv p) = Σ_{q<n} f (Perm q) q`. -/
theorem sr2ltbr_sum_perm (n d : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ range n, f p (sr2lagPermInv n d p) = ∑ q ∈ range n, f (sr2lagPerm n d q) q := by
  symm
  refine Finset.sum_nbij (fun q => sr2lagPerm n d q) (fun q hq => mem_range.mpr
    (sr2ltbr_perm_lt n d q (mem_range.mp hq))) ?_ ?_ ?_
  · intro q₁ h₁ q₂ h₂ h
    have := congrArg (sr2lagPermInv n d) h
    simp only at this
    rwa [sr2ltbr_permInv_perm n d q₁ (mem_range.mp h₁),
      sr2ltbr_permInv_perm n d q₂ (mem_range.mp h₂)] at this
  · intro p hp
    have hp' := mem_range.mp (Finset.mem_coe.mp hp)
    have hmem : p ∈ sr2ltbrPL n d := (sr2ltbr_PL_perm n d).symm.subset (List.mem_range.mpr hp')
    obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hmem
    rw [sr2ltbr_PL_length] at hq
    refine ⟨q, Finset.mem_coe.mpr (mem_range.mpr hq), ?_⟩
    simp only
    rw [sr2ltbr_perm_eq n d q hq, hqe]
  · intro q hq
    rw [sr2ltbr_permInv_perm n d q (mem_range.mp hq)]

/-! ## One site -/

theorem sr2ltbr_rel_eq_iff (gR : SrAff17) (e : ZMod 17) (gD : SrAff17) (x j : ZMod 17) :
    srAff17Apply (sr2ltfRel gR e gD) x = j ↔
      x = sr2lagAffInv gD (srAff17Apply gR j - e) := by
  rw [sr2ltf_rel_apply]
  unfold sr2lagAffInv srAff17Apply
  constructor
  · intro h
    rw [← h, ← mul_assoc, Units.mul_inv, one_mul,
      show (gD.1 : ZMod 17) * x + gD.2 + e - gR.2 + gR.2 - e - gD.2 = (gD.1 : ZMod 17) * x by ring,
      ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul,
      show (gR.1 : ZMod 17) * j + gR.2 - e - gD.2 + gD.2 + e - gR.2 = (gR.1 : ZMod 17) * j by ring,
      ← mul_assoc, Units.inv_mul, one_mul]

/-- **One site**: the exchange of the relative map counts the receiver target bits whose donor
bit is a source. -/
theorem sr2ltbr_site_eq (SD SR : ℕ) (gR : SrAff17) (e : ZMod 17) (gD : SrAff17) :
    srSiteExch SD SR (sr2ltfRel gR e gD) =
      ((range 17).filter fun i => !SR.testBit i &&
        SD.testBit (sr2lagAffInv gD (srAff17Apply gR (i : ZMod 17) - e)).val).card := by
  unfold srSiteExch
  have hset : (srMaskSet17 SD).image (srAff17Apply (sr2ltfRel gR e gD)) \ srMaskSet17 SR =
      univ.filter fun j : ZMod 17 => !SR.testBit j.val &&
        SD.testBit (sr2lagAffInv gD (srAff17Apply gR j - e)).val := by
    ext j
    simp only [mem_sdiff, mem_image, srMaskSet17, mem_filter, mem_univ, true_and, Bool.and_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨⟨x, hx, hxj⟩, hj⟩
      rw [sr2ltbr_rel_eq_iff] at hxj
      exact ⟨by simpa using hj, hxj ▸ hx⟩
    · rintro ⟨hj, hx⟩
      exact ⟨⟨_, hx, (sr2ltbr_rel_eq_iff _ _ _ _ _).mpr rfl⟩, by simp [hj]⟩
  rw [hset]
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt j, ?_⟩
    rwa [ZMod.natCast_zmod_val]
  · intro j₁ _ j₂ _ h; exact ZMod.val_injective _ h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    refine ⟨(i : ZMod 17), ?_, ZMod.val_natCast_of_lt hi.1⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt hi.1]
    exact hi.2

/-! ## Counting over the position list -/

theorem sr2ltbr_len_filter_range (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((range n).filter fun i => f i = true).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : f k = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem sr2ltbr_list_sum_getD (L : List ℕ) (f : ℕ → ℕ) :
    (L.map f).sum = ∑ p ∈ range L.length, f (L.getD p 0) := by
  have hL : (List.range L.length).map (fun k => L.getD k 0) = L := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  conv_lhs => rw [← hL]
  rw [List.map_map, ← sr2ltbr_list_sum_range]
  rfl

theorem sr2ltbr_pop_eq (r : ℕ) : Sr2lakTy.pop r = ((range 17).filter fun i => r.testBit i = true).card := by
  unfold Sr2lakTy.pop srMaskSet17
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt j, hj⟩
  · intro j₁ _ j₂ _ h; exact ZMod.val_injective _ h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    refine ⟨(i : ZMod 17), ?_, ZMod.val_natCast_of_lt hi.1⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt hi.1]
    exact hi.2

theorem sr2ltbr_tgt_card (r : ℕ) :
    ((List.range 17).filter fun i => r.testBit i == false).length = 17 - Sr2lakTy.pop r := by
  rw [sr2ltbr_len_filter_range, sr2ltbr_pop_eq]
  have h := Finset.card_filter_add_card_filter_not (s := range 17) (fun i => r.testBit i = true)
  rw [card_range] at h
  have e : ((range 17).filter fun i => (r.testBit i == false) = true) =
      (range 17).filter fun i => ¬ (r.testBit i = true) := by
    apply Finset.filter_congr; intro i _; simp
  rw [e]; omega

variable (lay : Sr2lakLay)

/-- The receiver fixed target positions: `FT` of them. -/
theorem sr2ltbr_posFT_length : (sr2lagPos lay true false).length = lay.FT := by
  unfold sr2lagPos Sr2lakLay.FT Sr2lakLay.tot Sr2lakLay.off
  rw [List.length_flatMap, sr2ltbr_list_sum_range]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [ite_true]
  rw [List.length_flatMap, sr2ltbr_list_sum_range]
  simp only [List.length_map, sr2ltbr_tgt_card]
  unfold Sr2lakTy.fT Sr2lakTy.fS Sr2lakTy.nF
  rw [sr2ltbr_list_sum_getD, Finset.sum_tsub_distrib]
  · simp [mul_comm]
  · intro p _
    rw [sr2ltbr_pop_eq]
    exact (Finset.card_filter_le _ _).trans (by simp)

variable {lay} (φ : Sr2lakDig lay)

/-- The hidden fixed shift `(E Δx)` at block `β`, common site `q`. -/
def sr2ltbrE (τ : Sr2lagTb) (β q : ℕ) : ZMod 17 :=
  ∑ i : Fin lay.dX, sr2lagE φ (lay.off (·.nF) β + q) i * sr2lagVec lay.dX τ.dx i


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
# Affine per-tuple moments: frame digits are uniform (`ModSr2LayAffineKindMomTupFD`)

Prefix `sr2ltfd`. A frame digit `d < R` gives the slot permutation `sr2lagPerm n d` (entry
`d % n!` of `List.permutations (List.range n)`) and the orientation `sr2lagAff d`.
* `sr2ltfdPerm n i`: the `i`-th permutation list as an `Equiv.Perm (Fin n)`;
  `sr2ltfd_perm_bij`: `i ↦ sr2ltfdPerm n i` is a bijection `Fin n! ≃ Perm (Fin n)`;
  `sr2ltfd_perm_sum`: `Σ_{d<R} f (sr2lagPerm n d) = (R/n!) Σ_π f (π extended by the identity)`
  for `n! ∣ R`.
* `sr2ltfd_aff_sum`: `Σ_{d<R} f (sr2lagAff d) = (R/272) Σ_g f g` for `272 ∣ R`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Residue sums -/

/-- `Σ_{d<R} f (d % r) = (R/r) Σ_{i<r} f i` for `r ∣ R`. -/
theorem sr2ltfd_mod_sum {R r : ℕ} (hr : 0 < r) (hrR : r ∣ R) (f : ℕ → ℝ) :
    ∑ d : Fin R, f (d.val % r) = ((R / r : ℕ) : ℝ) * ∑ i : Fin r, f i.val := by
  rw [← Finset.sum_fiberwise (univ : Finset (Fin R)) (fun d => (⟨d.val % r, Nat.mod_lt _ hr⟩ : Fin r))
    (fun d => f (d.val % r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun d hd => by
    rw [show d.val % r = i.val from congrArg Fin.val (Finset.mem_filter.mp hd).2], sum_const,
    nsmul_eq_mul]
  congr 2
  rw [← sr2ltd_mod_card hr hrR i]
  congr 1
  ext d; simp [Fin.ext_iff]

/-! ## Permutations -/

theorem sr2ltfd_PL_lt (n i q : ℕ) (hq : q < n) :
    (sr2ltbrPL n i)[q]'(by rw [sr2ltbr_PL_length]; exact hq) < n :=
  sr2ltbr_PL_lt n i (List.getElem_mem _)

/-- The function of the `i`-th permutation list on `Fin n`. -/
def sr2ltfdFn (n i : ℕ) (q : Fin n) : Fin n := ⟨(sr2ltbrPL n i)[q.val]'(by
  rw [sr2ltbr_PL_length]; exact q.isLt), sr2ltfd_PL_lt n i q.val q.isLt⟩

theorem sr2ltfdFn_inj (n i : ℕ) : Function.Injective (sr2ltfdFn n i) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [sr2ltfdFn] at h'
  exact Fin.ext ((sr2ltbr_PL_nodup n i).getElem_inj_iff.mp h')

/-- The `i`-th permutation. -/
noncomputable def sr2ltfdPerm (n i : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (sr2ltfdFn n i) (Finite.injective_iff_bijective.mp (sr2ltfdFn_inj n i))

theorem sr2ltfd_perm_apply (n i : ℕ) (q : Fin n) :
    ((sr2ltfdPerm n i q : Fin n) : ℕ) = sr2lagPerm n i q.val := by
  rw [sr2ltbr_perm_eq n i q.val q.isLt]
  rfl

/-- The `i`-th permutation list, for `i < n!`. -/
theorem sr2ltfd_PL_eq (n i : ℕ) (hi : i < n.factorial) :
    sr2ltbrPL n i = (List.permutations (List.range n))[i]'(by
      rw [List.length_permutations, List.length_range]; exact hi) := by
  unfold sr2ltbrPL
  rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem]

theorem sr2ltfd_perm_inj (n : ℕ) :
    Function.Injective fun i : Fin n.factorial => sr2ltfdPerm n i.val := by
  intro a b h
  have hl : sr2ltbrPL n a.val = sr2ltbrPL n b.val := by
    apply List.ext_getElem (by rw [sr2ltbr_PL_length, sr2ltbr_PL_length])
    intro q h1 h2
    rw [sr2ltbr_PL_length] at h1
    have := congrArg (fun π : Equiv.Perm (Fin n) => ((π ⟨q, h1⟩ : Fin n) : ℕ)) h
    simpa [sr2ltfdPerm, sr2ltfdFn] using this
  rw [sr2ltfd_PL_eq n a.val a.isLt, sr2ltfd_PL_eq n b.val b.isLt] at hl
  have hnd : (List.permutations (List.range n)).Nodup := List.nodup_permutations _ List.nodup_range
  exact Fin.ext (hnd.getElem_inj_iff.mp hl)

/-- **The permutation index is a bijection** `Fin n! → Perm (Fin n)`. -/
theorem sr2ltfd_perm_bij (n : ℕ) :
    Function.Bijective fun i : Fin n.factorial => sr2ltfdPerm n i.val :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sr2ltfd_perm_inj n, by rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]⟩

/-- A permutation of `Fin n` extended by the identity. -/
def sr2ltfdExt {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) : ℕ :=
  if h : q < n then (π ⟨q, h⟩ : ℕ) else q

theorem sr2ltfd_perm_ext (n i : ℕ) : sr2lagPerm n i = sr2ltfdExt (sr2ltfdPerm n i) := by
  funext q
  unfold sr2ltfdExt
  split_ifs with hq
  · exact (sr2ltfd_perm_apply n i ⟨q, hq⟩).symm
  · unfold sr2lagPerm
    rw [List.getD_eq_default]
    have := sr2ltbr_PL_length n i
    unfold sr2ltbrPL at this
    omega

/-- **Uniform slot permutation**: `Σ_{d<R} f (sr2lagPerm n d) = (R/n!) Σ_π f (ext π)`. -/
theorem sr2ltfd_perm_sum {R : ℕ} (n : ℕ) (hR : n.factorial ∣ R) (f : (ℕ → ℕ) → ℝ) :
    ∑ d : Fin R, f (sr2lagPerm n d.val) =
      ((R / n.factorial : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (sr2ltfdExt π) := by
  have hmod : ∀ d : ℕ, sr2lagPerm n d = sr2lagPerm n (d % n.factorial) := by
    intro d; funext q; unfold sr2lagPerm; rw [Nat.mod_mod]
  rw [Finset.sum_congr rfl fun d _ => congrArg f (hmod d.val),
    sr2ltfd_mod_sum (Nat.factorial_pos n) hR (fun i => f (sr2lagPerm n i))]
  congr 1
  simp_rw [sr2ltfd_perm_ext]
  exact Fintype.sum_bijective _ (sr2ltfd_perm_bij n) _ _ fun i => rfl

/-! ## Orientations -/

theorem sr2ltfd_aff_mod (d : ℕ) : sr2lagAff d = sr2lagAff (d % 272) := by
  unfold sr2lagAff
  have h1 : d % 272 % 16 = d % 16 := by omega
  have h2 : d % 272 / 16 % 17 = d / 16 % 17 := by omega
  congr 1
  · exact Units.ext (by simp [ZMod.coe_unitOfCoprime, h1])
  · rw [h2]

theorem sr2ltfd_aff_inj : Function.Injective fun d : Fin 272 => sr2lagAff d.val := by
  intro a b h
  simp only [sr2lagAff, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg (fun u : (ZMod 17)ˣ => ((u : ZMod 17)).val) h1
  simp only [ZMod.coe_unitOfCoprime] at e1
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1
  have e2 := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))] at e2
  have ha := a.isLt; have hb := b.isLt
  exact Fin.ext (by omega)

/-- **Uniform orientation**: `Σ_{d<R} f (sr2lagAff d) = (R/272) Σ_g f g`. -/
theorem sr2ltfd_aff_sum {R : ℕ} (hR : 272 ∣ R) (f : SrAff17 → ℝ) :
    ∑ d : Fin R, f (sr2lagAff d.val) = ((R / 272 : ℕ) : ℝ) * ∑ g : SrAff17, f g := by
  rw [Finset.sum_congr rfl fun d _ => congrArg f (sr2ltfd_aff_mod d.val), sr2ltfd_mod_sum (by norm_num) hR (fun i => f (sr2lagAff i))]
  congr 1
  have hbij : Function.Bijective fun d : Fin 272 => sr2lagAff d.val :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨sr2ltfd_aff_inj, by
      rw [Fintype.card_fin, Fintype.card_prod, ZMod.card_units 17, ZMod.card]⟩
  exact Fintype.sum_bijective _ hbij _ _ fun i => rfl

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
# Affine section means: generic digit splitting (`ModSr2LayAffineKindMomSecDig`)

Prefix `sr2lsec`. Generic tools for the section means over uniform digits `φ : Fin N → Fin R`:
* `sr2lsecSet lo b φ`: replace the digits `[lo, lo+m)` by `b`; `sr2lsec_split`:
  `(Σ_φ H φ) · R^m = Σ_φ Σ_b H (sr2lsecSet lo b φ)` (average over a block of digits);
* `sr2lsec_indep`: functions of complementary digit sets are independent;
* `sr2lsec_sum_blocks`: block-major sums of products factor (any value type);
* `sr2lsec_frame_sum`: a frame block (one permutation digit, `n` orientation digits) is uniform:
  `Σ_b Π_q f (Perm (b 0)) q (Aff (b (q+1))) = (R/n!) (R/272)^n Σ_π Σ_g Π_q f (ext π) q (g q)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

section Split

variable {N R : ℕ}

/-- Replace the digits `[lo, lo + m)` of `φ` by `b`. -/
def sr2lsecSet {m : ℕ} (lo : ℕ) (b : Fin m → Fin R) (φ : Fin N → Fin R) : Fin N → Fin R :=
  fun i => if h : lo ≤ i.val ∧ i.val - lo < m then b ⟨i.val - lo, h.2⟩ else φ i

theorem sr2lsecSet_in {m : ℕ} (lo : ℕ) (b : Fin m → Fin R) (φ : Fin N → Fin R) (k : Fin m)
    (h : lo + k.val < N) : sr2lsecSet lo b φ ⟨lo + k.val, h⟩ = b k := by
  unfold sr2lsecSet
  rw [dif_pos ⟨by simp, by simp⟩]
  congr 1; ext; simp

theorem sr2lsecSet_out {m : ℕ} (lo : ℕ) (b : Fin m → Fin R) (φ : Fin N → Fin R) (i : Fin N)
    (h : i.val < lo ∨ lo + m ≤ i.val) : sr2lsecSet lo b φ i = φ i := by
  unfold sr2lsecSet
  rw [dif_neg (by omega)]

/-- **Averaging over a block of digits.** -/
theorem sr2lsec_split {m : ℕ} (lo : ℕ) (hm : lo + m ≤ N) (H : (Fin N → Fin R) → ℝ) :
    (∑ φ, H φ) * (R : ℝ) ^ m = ∑ φ, ∑ b : Fin m → Fin R, H (sr2lsecSet lo b φ) := by
  classical
  set p : Fin N → Prop := fun i => lo ≤ i.val ∧ i.val - lo < m with hp
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Fin R)
  let eA : Fin m ≃ {i // p i} :=
    { toFun := fun k => ⟨⟨lo + k.val, by omega⟩, by simp [hp]⟩
      invFun := fun i => ⟨i.1.val - lo, i.2.2⟩
      left_inv := fun k => by ext; simp
      right_inv := fun i => by
        have := i.2.1
        ext; simp; omega }
  have hset : ∀ (b : Fin m → Fin R) φ,
      sr2lsecSet lo b φ = e.symm (fun i => b (eA.symm i), (e φ).2) := by
    intro b φ; funext i
    simp only [sr2lsecSet, e, Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.piEquivPiSubtypeProd_apply]
    by_cases hi : p i
    · rw [dif_pos hi, dif_pos hi]; rfl
    · rw [dif_neg hi, dif_neg hi]
  simp_rw [hset]
  have hR : ∑ φ, ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), (e φ).2)) =
      ∑ x : ({i // p i} → Fin R) × ({i // ¬ p i} → Fin R),
        ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), x.2)) :=
    Equiv.sum_comp e (fun x => ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), x.2)))
  rw [hR, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hL : ∑ φ, H φ = ∑ c : {i // ¬ p i} → Fin R, ∑ b : Fin m → Fin R,
      H (e.symm (fun i => b (eA.symm i), c)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Fintype.sum_equiv (Equiv.arrowCongr eA (Equiv.refl _)) _ _ fun b => by
      congr 2).symm
  rw [hL, mul_comm]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, ← Fintype.card_congr eA, Fintype.card_fin]
  push_cast; rfl

/-- **Independence of complementary digit sets.** -/
theorem sr2lsec_indep {α : Type*} [Fintype α] [DecidableEq α] (p : Fin N → Prop) [DecidablePred p]
    (f g : (Fin N → α) → ℝ) (hf : ∀ φ ψ, (∀ i, p i → φ i = ψ i) → f φ = f ψ)
    (hg : ∀ φ ψ, (∀ i, ¬ p i → φ i = ψ i) → g φ = g ψ) :
    (∑ φ, f φ * g φ) * (Fintype.card (Fin N → α) : ℝ) = (∑ φ, f φ) * (∑ φ, g φ) := by
  set mix : (Fin N → α) → (Fin N → α) → (Fin N → α) := fun φ ψ i => if p i then φ i else ψ i
  have hinv : Function.Involutive (fun x : (Fin N → α) × (Fin N → α) => (mix x.1 x.2, mix x.2 x.1)) := by
    intro x
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases h : p i <;> simp [mix, h]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h1 : ∀ x : (Fin N → α) × (Fin N → α), f x.1 * g x.2 =
      (fun y : (Fin N → α) × (Fin N → α) => f y.1 * g y.1) (mix x.1 x.2, mix x.2 x.1) := by
    intro x
    simp only
    rw [hf x.1 (mix x.1 x.2) fun i h => by simp [mix, h],
      hg x.2 (mix x.1 x.2) fun i h => by simp [mix, h]]
  rw [show (univ ×ˢ univ : Finset ((Fin N → α) × (Fin N → α))) = univ from rfl,
    Finset.sum_congr rfl fun x _ => h1 x,
    show (∑ x : (Fin N → α) × (Fin N → α), (fun y : (Fin N → α) × (Fin N → α) => f y.1 * g y.1)
        (mix x.1 x.2, mix x.2 x.1)) = ∑ y : (Fin N → α) × (Fin N → α), f y.1 * g y.1 from
      Equiv.sum_comp (hinv.toPerm _) (fun y : (Fin N → α) × (Fin N → α) => f y.1 * g y.1),
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => by ring

end Split

/-! ## Block-major sums -/

/-- **Sums over block-split vectors factor** (any value type). -/
theorem sr2lsec_sum_blocks {α : Type*} [Fintype α] (nb : ℕ) (n : ℕ → ℕ)
    (g : (β : Fin nb) → (Fin (n β) → α) → ℝ) :
    ∑ y : Fin (sr2lthkOff n nb) → α, ∏ β : Fin nb, g β (fun r => y (sr2lthkE nb n ⟨β, r⟩)) =
      ∏ β : Fin nb, ∑ p : Fin (n β) → α, g β p := by
  classical
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.piCurry (fun (β : Fin nb) (_ : Fin (n β)) => α)).symm.trans
    (Equiv.arrowCongr (sr2lthkE nb n) (Equiv.refl _))) _ _ fun F => ?_
  refine Finset.prod_congr rfl fun β _ => ?_
  congr 1
  funext r
  simp [Equiv.arrowCongr_apply]
  rfl

/-! ## One frame block -/

/-- **A frame block is uniform**: one permutation digit and `n` orientation digits. -/
theorem sr2lsec_frame_sum {R : ℕ} (W n : ℕ) (hW : W = n + 1) (hn : n.factorial ∣ R)
    (h272 : 272 ∣ R) (f : (ℕ → ℕ) → Fin n → SrAff17 → ℝ) :
    ∑ b : Fin W → Fin R, ∏ q : Fin n,
        f (sr2lagPerm n (b ⟨0, by omega⟩).val) q (sr2lagAff (b ⟨q.val + 1, by omega⟩).val) =
      ((R / n.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ n *
        ∑ π : Equiv.Perm (Fin n), ∑ g : Fin n → SrAff17, ∏ q, f (sr2ltfdExt π) q (g q) := by
  subst hW
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)), Fintype.sum_prod_type]
  have hin : ∀ d : Fin R, ∑ c : Fin n → Fin R, ∏ q : Fin n,
      f (sr2lagPerm n ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨0, by omega⟩).val) q
        (sr2lagAff ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨q.val + 1, by omega⟩).val) =
      ((R / 272 : ℕ) : ℝ) ^ n * ∏ q : Fin n, ∑ g : SrAff17, f (sr2lagPerm n d.val) q g := by
    intro d
    have e1 : ∀ c : Fin n → Fin R, ∏ q : Fin n,
        f (sr2lagPerm n ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨0, by omega⟩).val) q
          (sr2lagAff ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨q.val + 1, by omega⟩).val) =
        ∏ q : Fin n, f (sr2lagPerm n d.val) q (sr2lagAff (c q).val) := by
      intro c
      refine Finset.prod_congr rfl fun q _ => ?_
      have h0 : ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨0, by omega⟩) = d := by
        simp [Fin.consEquiv]
      have hq : ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin R)) (d, c) ⟨q.val + 1, by omega⟩) = c q := by
        have : (⟨q.val + 1, by omega⟩ : Fin (n + 1)) = q.succ := Fin.ext rfl
        rw [this]; simp [Fin.consEquiv]
      rw [h0, hq]
    simp_rw [e1]
    rw [← Fintype.prod_sum (fun q (d' : Fin R) => f (sr2lagPerm n d.val) q (sr2lagAff d'.val))]
    simp_rw [sr2ltfd_aff_sum h272]
    rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hin]
  rw [← Finset.mul_sum, sr2ltfd_perm_sum n hn (fun P => ∏ q : Fin n, ∑ g : SrAff17, f P q g)]
  simp_rw [Fintype.prod_sum]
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
# Affine section means: the fixed section (`ModSr2LayAffineKindMomSecF`)

Prefix `sr2lsec`. Per base tuple `τ`, the mean over uniform digits of the per-block weight
`WF = Π_{β<nB} (2^{-uB β})^{cF_β}`, where `cF_β = sr2lsecCF φ τ β` counts the fixed crossings in
block `β` (`Σ_β cF_β = |sr2lagCrF φ τ|`, `sr2lsec_crF_len`). The powers `uB β ≥ 0` are per block;
for type powers use `uB β = u (blkTy β)`.

* `sr2lsec_F_sep_le` (**different sources** `lsD ≠ lsR`):
  `MeanF ≤ Π_{β<nB} sr2lsecSepB (fM β) (uB β) (Y β)`, the separated score with the explicit
  per-block loss `(nF_β + 1)^{|fM_β.toFinset|}`.
* `sr2lsec_F_joint_le` (**equal sources**, `vec Δx ≠ 0`): `MeanF ≤ Π_β Π_{q<nF_β} θJ(fM_β q)`.
* `sr2lsec_CF_zero` (**equal sources**, `vec Δx = 0`): every `cF_β = 0`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Bounds -/

/-- Separated site factor on raw masks (receiver mask `i`, donor mask `j`). -/
noncomputable def sr2lsecTh (u : ℚ) (i j : ℕ) : ℝ :=
  ((srThetaNums 17 i (srMaskBits 17 j) false [srPowTable 17 (srFactorNum u)]).headD 0 : ℝ) /
    (srScale : ℝ)

/-- Multiplicity of mask `i` among the slots `L`. -/
def sr2lsecCnt (L : List ℕ) (i : ℕ) : ℕ := (univ.filter fun p : Fin L.length => L.getD p.val 0 = i).card

/-- **Separated block bound** (score `D`), including the loss `(n+1)^{#distinct masks}`. -/
noncomputable def sr2lsecSepB (L : List ℕ) (u : ℚ) (Y : ℕ → ℝ) : ℝ :=
  ((L.length + 1 : ℕ) : ℝ) ^ L.toFinset.card *
    ∏ i ∈ L.toFinset, ((∑ j ∈ L.toFinset, sr2lsecTh u i j * ((sr2lsecCnt L j : ℝ) / (L.length : ℝ)) *
      Y j) / Y i) ^ sr2lsecCnt L i

/-- **Joint block bound** (score `O`): `Π_q θJ(mask q)`. -/
noncomputable def sr2lsecJoB (L : List ℕ) (u : ℚ) : ℝ :=
  ∏ q : Fin L.length, ((sr2lktThQ (L.getD q.val 0) u : ℚ) : ℝ)

/-! ## One block, generic -/

section Block

variable (L : List ℕ)

theorem sr2lsec_getD_mem (p : Fin L.length) : L.getD p.val 0 ∈ L.toFinset := by
  rw [List.getD_eq_getElem _ _ p.isLt, List.mem_toFinset]; exact List.getElem_mem _

/-- The mask type of a slot, in the distinct masks. -/
def sr2lsecD (p : Fin L.length) : ↥L.toFinset := ⟨L.getD p.val 0, sr2lsec_getD_mem L p⟩

theorem sr2lsec_ext_getD (π : Equiv.Perm (Fin L.length)) (q : Fin L.length) :
    L.getD (sr2ltfdExt π q.val) 0 = ((sr2lsecD L (π q) : ↥L.toFinset) : ℕ) := by
  unfold sr2ltfdExt sr2lsecD; rw [dif_pos q.isLt]

theorem sr2lsec_sepB_eq (u : ℚ) (Y : ℕ → ℝ) :
    ((L.length + 1 : ℕ) : ℝ) ^ Fintype.card ↥L.toFinset *
        ∏ i : ↥L.toFinset, ((∑ j : ↥L.toFinset, sr2lkmThSep (fun x : ↥L.toFinset => x.val) u i j *
          ((sr2lkmCnt (sr2lsecD L) j : ℝ) / (L.length : ℝ)) * Y j.val) / Y i.val) ^
          sr2lkmCnt (sr2lsecD L) i =
      sr2lsecSepB L u Y := by
  have hc : ∀ j : ↥L.toFinset, sr2lkmCnt (sr2lsecD L) j = sr2lsecCnt L j.val := by
    intro j
    unfold sr2lkmCnt sr2lsecCnt
    congr 1
    apply Finset.filter_congr
    intro p _
    simp [sr2lsecD, Subtype.ext_iff]
  unfold sr2lsecSepB
  rw [Fintype.card_coe]
  congr 1
  rw [← Finset.prod_coe_sort L.toFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hc i]
  congr 2
  rw [← Finset.sum_coe_sort L.toFinset (fun j => sr2lsecTh u i.val j *
    ((sr2lsecCnt L j : ℝ) / (L.length : ℝ)) * Y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j]; rfl

variable {L}

/-- **Different frames, one block**: the donor frame digits average to at most `R^W · SepB`. -/
theorem sr2lsec_blk_sep_le {R W : ℕ} (hW : W = L.length + 1) (hn : L.length.factorial ∣ R)
    (h272 : 272 ∣ R) (hmsk : ∀ m ∈ L, m < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u) (Y : ℕ → ℝ)
    (hY : ∀ j, 0 < Y j) (πR : Equiv.Perm (Fin L.length)) (mR : Fin L.length → ℕ)
    (hmR : ∀ q, mR q = L.getD (πR q).val 0) (gR : Fin L.length → SrAff17)
    (e : Fin L.length → ZMod 17) :
    ∑ b : Fin W → Fin R, ∏ q : Fin L.length, ((2 : ℝ) ^ (-(u : ℝ))) ^
        srSiteExch (L.getD (sr2lagPerm L.length (b ⟨0, by omega⟩).val q.val) 0) (mR q)
          (sr2ltfRel (gR q) (e q) (sr2lagAff (b ⟨q.val + 1, by omega⟩).val)) ≤
      (R : ℝ) ^ W * sr2lsecSepB L u Y := by
  have hfs := sr2lsec_frame_sum (R := R) W L.length hW hn h272
    (fun P q g => ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (L.getD (P q.val) 0) (mR q)
      (sr2ltfRel (gR q) (e q) g))
  rw [hfs]
  have hsep := sr2ltf_sep_le (fun x : ↥L.toFinset => x.val)
    (fun i => hmsk _ (List.mem_toFinset.mp i.2)) hu (sr2lsecD L) (fun j => Y j.val)
    (fun j => hY _) πR (fun q => sr2ltfRelE (gR q) (e q))
  rw [sr2lsec_sepB_eq] at hsep
  have hfact : (0 : ℝ) < (L.length.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h272' : (0 : ℝ) < (272 : ℝ) ^ L.length := by positivity
  rw [div_le_iff₀ (mul_pos hfact h272')] at hsep
  have hterm : ∑ π : Equiv.Perm (Fin L.length), ∑ g : Fin L.length → SrAff17, ∏ q : Fin L.length,
      ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (L.getD (sr2ltfdExt π q.val) 0) (mR q)
        (sr2ltfRel (gR q) (e q) (g q)) =
      ∑ πD : Equiv.Perm (Fin L.length), ∑ gD : Fin L.length → SrAff17,
        ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ q, srSiteExch ((sr2lsecD L (πD q) : ↥L.toFinset) : ℕ)
          ((sr2lsecD L (πR q) : ↥L.toFinset) : ℕ) (sr2ltfRelE (gR q) (e q) (gD q))) := by
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun g _ => ?_
    rw [sr2lkm_pow_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [sr2lsec_ext_getD, hmR q, sr2ltfRelE_apply]
    rfl
  rw [hterm]
  have hR : ((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length *
      ((L.length.factorial : ℝ) * (272 : ℝ) ^ L.length) = (R : ℝ) ^ W := by
    subst hW
    have e1 : ((R / L.length.factorial : ℕ) : ℝ) * (L.length.factorial : ℝ) = R := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hn]
    have e2 : ((R / 272 : ℕ) : ℝ) * 272 = R := by
      rw [show (272 : ℝ) = ((272 : ℕ) : ℝ) by norm_num, ← Nat.cast_mul, Nat.div_mul_cancel h272]
    calc ((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length *
          ((L.length.factorial : ℝ) * (272 : ℝ) ^ L.length) =
        (((R / L.length.factorial : ℕ) : ℝ) * (L.length.factorial : ℝ)) *
          (((R / 272 : ℕ) : ℝ) * 272) ^ L.length := by ring
      _ = (R : ℝ) ^ (L.length + 1) := by rw [e1, e2]; ring
  rw [← hR, mul_assoc (((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Common frame, one block**: the common frame digits average to at most `R^W · G(e)`. -/
theorem sr2lsec_blk_joint_le {R W : ℕ} (hW : W = L.length + 1) (hn : L.length.factorial ∣ R)
    (h272 : 272 ∣ R) (hmsk : ∀ m ∈ L, m < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u)
    (e : Fin L.length → ZMod 17) :
    ∑ b : Fin W → Fin R, ∏ q : Fin L.length, ((2 : ℝ) ^ (-(u : ℝ))) ^
        srSiteExch (L.getD (sr2lagPerm L.length (b ⟨0, by omega⟩).val q.val) 0)
          (L.getD (sr2lagPerm L.length (b ⟨0, by omega⟩).val q.val) 0)
          (sr2ltfRel (sr2lagAff (b ⟨q.val + 1, by omega⟩).val) (e q)
            (sr2lagAff (b ⟨q.val + 1, by omega⟩).val)) ≤
      (R : ℝ) ^ W * ((sr2lktG (fun q : Fin L.length => L.getD q.val 0) u e : ℚ) : ℝ) := by
  have hfs := sr2lsec_frame_sum (R := R) W L.length hW hn h272
    (fun P q g => ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (L.getD (P q.val) 0) (L.getD (P q.val) 0)
      (sr2ltfRel g (e q) g))
  rw [hfs]
  have hm : ∀ q : Fin L.length, (fun q : Fin L.length => L.getD q.val 0) q < 2 ^ 17 := fun q =>
    hmsk _ (List.mem_toFinset.mp (sr2lsec_getD_mem L q))
  have hblk := sr2lkt_blk_mean_le (fun q : Fin L.length => L.getD q.val 0) hm hu e
  have hfact : (0 : ℝ) < (L.length.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h272' : (0 : ℝ) < (272 : ℝ) ^ L.length := by positivity
  rw [div_le_iff₀ (mul_pos hfact h272')] at hblk
  have hterm : ∑ π : Equiv.Perm (Fin L.length), ∑ g : Fin L.length → SrAff17, ∏ q : Fin L.length,
      ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (L.getD (sr2ltfdExt π q.val) 0)
        (L.getD (sr2ltfdExt π q.val) 0) (sr2ltfRel (g q) (e q) (g q)) =
      ∑ π : Equiv.Perm (Fin L.length), ∑ g : Fin L.length → SrAff17, ((2 : ℝ) ^ (-(u : ℝ))) ^
        (∑ q, srSiteExch ((fun q : Fin L.length => L.getD q.val 0) (π q))
          ((fun q : Fin L.length => L.getD q.val 0) (π q))
          (srShift17Aff ((((g q).1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * e q))) := by
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun g _ => ?_
    rw [sr2lkm_pow_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [sr2lsec_ext_getD, sr2ltf_conj_shift]
    rfl
  rw [hterm]
  have hR : ((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length *
      ((L.length.factorial : ℝ) * (272 : ℝ) ^ L.length) = (R : ℝ) ^ W := by
    subst hW
    have e1 : ((R / L.length.factorial : ℕ) : ℝ) * (L.length.factorial : ℝ) = R := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hn]
    have e2 : ((R / 272 : ℕ) : ℝ) * 272 = R := by
      rw [show (272 : ℝ) = ((272 : ℕ) : ℝ) by norm_num, ← Nat.cast_mul, Nat.div_mul_cancel h272]
    calc ((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length *
          ((L.length.factorial : ℝ) * (272 : ℝ) ^ L.length) =
        (((R / L.length.factorial : ℕ) : ℝ) * (L.length.factorial : ℝ)) *
          (((R / 272 : ℕ) : ℝ) * 272) ^ L.length := by ring
      _ = (R : ℝ) ^ (L.length + 1) := by rw [e1, e2]; ring
  rw [← hR, mul_assoc (((R / L.length.factorial : ℕ) : ℝ) * ((R / 272 : ℕ) : ℝ) ^ L.length)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Block

/-! ## The layout -/

section Layout

theorem sr2lsec_le_foldr_max (L : List ℕ) {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem sr2lsec_nF_le (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) : (lay.ty β).nF ≤ lay.nmax := by
  refine le_trans (le_max_left _ (lay.ty β).nO) (sr2lsec_le_foldr_max _ ?_)
  exact List.mem_map.mpr ⟨β, List.mem_range.mpr hβ, rfl⟩

theorem sr2lsec_nO_le (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) : (lay.ty β).nO ≤ lay.nmax := by
  refine le_trans (le_max_right (lay.ty β).nF _) (sr2lsec_le_foldr_max _ ?_)
  exact List.mem_map.mpr ⟨β, List.mem_range.mpr hβ, rfl⟩

theorem sr2lsec_factF_dvd (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) :
    (lay.ty β).fM.length.factorial ∣ sr2lagRad lay :=
  Dvd.dvd.mul_left (Nat.factorial_dvd_factorial (sr2lsec_nF_le lay hβ)) 272

theorem sr2lsec_factO_dvd (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) :
    (lay.ty β).oM.length.factorial ∣ sr2lagRad lay :=
  Dvd.dvd.mul_left (Nat.factorial_dvd_factorial (sr2lsec_nO_le lay hβ)) 272

theorem sr2lsec_272_dvd (lay : Sr2lakLay) : 272 ∣ sr2lagRad lay := Dvd.intro _ rfl

/-- First fixed-frame digit of source label `ls`. -/
def sr2lsecLoF (lay : Sr2lakLay) (ls : ℕ) : ℕ := sr2lagOffFF lay + ls * sr2lagFFW lay

theorem sr2lsec_loF_le (lay : Sr2lakLay) {ls : ℕ} (hls : ls < lay.labS) :
    sr2lsecLoF lay ls + sr2lthkOff (sr2lagFW lay) lay.nB ≤ sr2lagND lay := by
  have h := Nat.mul_le_mul_right (sr2lagFFW lay) (show ls + 1 ≤ lay.labS by omega)
  rw [add_mul, one_mul] at h
  have hF : sr2lthkOff (sr2lagFW lay) lay.nB = sr2lagFFW lay := rfl
  rw [hF]
  unfold sr2lsecLoF sr2lagND sr2lagOffOF
  omega

theorem sr2lsec_FFix_eq (lay : Sr2lakLay) (ls β j : ℕ) :
    sr2lagFFix lay ls β + j = sr2lsecLoF lay ls + (sr2lthkOff (sr2lagFW lay) β + j) := by
  unfold sr2lagFFix sr2lsecLoF sr2lthkOff; ring

theorem sr2lsec_FFix_out (lay : Sr2lakLay) {ls ls' β j : ℕ} (hne : ls' ≠ ls) (hβ : β < lay.nB)
    (hj : j < sr2lagFW lay β) :
    sr2lagFFix lay ls' β + j < sr2lsecLoF lay ls ∨
      sr2lsecLoF lay ls + sr2lthkOff (sr2lagFW lay) lay.nB ≤ sr2lagFFix lay ls' β + j := by
  rw [sr2lsec_FFix_eq]
  have hx := sr2lthk_off_lt (sr2lagFW lay) hβ hj
  have hF : sr2lthkOff (sr2lagFW lay) lay.nB = sr2lagFFW lay := rfl
  rw [hF] at hx ⊢
  unfold sr2lsecLoF
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' := Nat.mul_le_mul_right (sr2lagFFW lay) (show ls' + 1 ≤ ls by omega)
    rw [add_mul, one_mul] at h'
    left; omega
  · have h' := Nat.mul_le_mul_right (sr2lagFFW lay) (show ls + 1 ≤ ls' by omega)
    rw [add_mul, one_mul] at h'
    right; omega

variable {lay : Sr2lakLay}

theorem sr2lsec_D_in {m lo : ℕ} (b : Fin m → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay) (k : Fin m)
    (h : lo + k.val < sr2lagND lay) :
    sr2lagD (sr2lsecSet lo b φ : Sr2lakDig lay) (lo + k.val) = (b k).val := by
  unfold sr2lagD; rw [dif_pos h, sr2lsecSet_in]

theorem sr2lsec_D_out {m lo : ℕ} (b : Fin m → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay) {i : ℕ}
    (h : i < lo ∨ lo + m ≤ i) : sr2lagD (sr2lsecSet lo b φ : Sr2lakDig lay) i = sr2lagD φ i := by
  unfold sr2lagD
  split_ifs with hi
  · rw [sr2lsecSet_out]; exact h
  · rfl

/-- Frame digits of `ls` at block `β`, offset `j`, after replacing `ls`'s frame digits by `b`. -/
theorem sr2lsec_D_FFix_in {ls : ℕ} (hls : ls < lay.labS)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (j : Fin (sr2lagFW lay β)) :
    sr2lagD (sr2lsecSet (sr2lsecLoF lay ls) b φ : Sr2lakDig lay) (sr2lagFFix lay ls β + j) =
      (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, j⟩)).val := by
  have hv : (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, j⟩).val = sr2lthkOff (sr2lagFW lay) β.val + j.val :=
    rfl
  rw [sr2lsec_FFix_eq, ← hv]
  refine sr2lsec_D_in b φ _ ?_
  have := (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, j⟩).isLt
  have := sr2lsec_loF_le lay hls
  omega

theorem sr2lsec_FW_pos (lay : Sr2lakLay) (β : ℕ) : 0 < sr2lagFW lay β := by
  unfold sr2lagFW; omega

theorem sr2lsec_FW_succ (lay : Sr2lakLay) (β : ℕ) {q : ℕ} (hq : q < (lay.ty β).fM.length) :
    q + 1 < sr2lagFW lay β := by
  unfold sr2lagFW Sr2lakTy.nF; omega

theorem sr2lsec_FW_eq (lay : Sr2lakLay) (β : ℕ) : sr2lagFW lay β = (lay.ty β).fM.length + 1 := by
  unfold sr2lagFW Sr2lakTy.nF; omega

theorem sr2lsec_FSlot_set {ls : ℕ} (hls : ls < lay.labS)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (q : ℕ) :
    sr2lagFSlot (sr2lsecSet (sr2lsecLoF lay ls) b φ : Sr2lakDig lay) ls β q =
      sr2lagPerm (lay.ty β).fM.length
        (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, ⟨0, sr2lsec_FW_pos lay β⟩⟩)).val q := by
  unfold sr2lagFSlot
  have h := sr2lsec_D_FFix_in hls b φ β ⟨0, sr2lsec_FW_pos lay β⟩
  simp only [add_zero] at h
  rw [h]; rfl

theorem sr2lsec_FOri_set {ls : ℕ} (hls : ls < lay.labS)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (q : ℕ) (hq : q < (lay.ty β).fM.length) :
    sr2lagFOri (sr2lsecSet (sr2lsecLoF lay ls) b φ : Sr2lakDig lay) ls β q =
      sr2lagAff (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, ⟨q + 1, sr2lsec_FW_succ lay β hq⟩⟩)).val := by
  unfold sr2lagFOri
  have h := sr2lsec_D_FFix_in hls b φ β ⟨q + 1, sr2lsec_FW_succ lay β hq⟩
  rw [show sr2lagFFix lay ls β + 1 + q = sr2lagFFix lay ls β + (q + 1) by ring]
  exact congrArg sr2lagAff h

theorem sr2lsec_FSlot_other {ls ls' : ℕ} (hne : ls' ≠ ls)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {β : ℕ} (hβ : β < lay.nB) (q : ℕ) :
    sr2lagFSlot (sr2lsecSet (sr2lsecLoF lay ls) b φ : Sr2lakDig lay) ls' β q = sr2lagFSlot φ ls' β q := by
  unfold sr2lagFSlot
  have h := sr2lsec_D_out (lay := lay) b φ (sr2lsec_FFix_out lay hne hβ (sr2lsec_FW_pos lay β))
  simp only [add_zero] at h
  rw [h]

theorem sr2lsec_FOri_other {ls ls' : ℕ} (hne : ls' ≠ ls)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {β : ℕ} (hβ : β < lay.nB) {q : ℕ} (hq : q < (lay.ty β).fM.length) :
    sr2lagFOri (sr2lsecSet (sr2lsecLoF lay ls) b φ : Sr2lakDig lay) ls' β q = sr2lagFOri φ ls' β q := by
  unfold sr2lagFOri
  have h := sr2lsec_D_out (lay := lay) b φ (sr2lsec_FFix_out lay hne hβ (sr2lsec_FW_succ lay β hq))
  rw [show sr2lagFFix lay ls' β + 1 + q = sr2lagFFix lay ls' β + (q + 1) by ring, h]

theorem sr2lsec_mF_le (lay : Sr2lakLay) : lay.mF * lay.dX ≤ sr2lagOffFF lay := by
  unfold sr2lagOffFF sr2lagOffT sr2lagOffP; omega

theorem sr2lsec_brE_set {m lo : ℕ} (hlo : sr2lagOffFF lay ≤ lo) (b : Fin m → Fin (sr2lagRad lay))
    (φ : Sr2lakDig lay) (τ : Sr2lagTb) {β q : ℕ} (hβ : β < lay.nB) (hq : q < (lay.ty β).nF) :
    sr2ltbrE (sr2lsecSet lo b φ : Sr2lakDig lay) τ β q = sr2ltbrE φ τ β q := by
  unfold sr2ltbrE sr2lagE sr2lagF17
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : lay.off (·.nF) β + q < lay.mF := sr2lthk_off_lt (fun i => (lay.ty i).nF) hβ hq
  have hlt : (lay.off (·.nF) β + q) * lay.dX + i.val < lay.mF * lay.dX := by
    have := i.isLt
    calc (lay.off (·.nF) β + q) * lay.dX + i.val < (lay.off (·.nF) β + q) * lay.dX + lay.dX := by omega
      _ = (lay.off (·.nF) β + q + 1) * lay.dX := by ring
      _ ≤ lay.mF * lay.dX := Nat.mul_le_mul_right _ hs
  have := sr2lsec_mF_le lay
  rw [sr2lsec_D_out b φ (Or.inl (by omega))]

/-! ## Crossing counts and means -/

/-- **Per-block fixed crossing count** (the bridge's block term). -/
def sr2lsecCF (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β : ℕ) : ℕ :=
  ∑ q ∈ range (lay.ty β).nF, srSiteExch ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsD β q) 0)
    ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsR β q) 0)
    (sr2ltfRel (sr2lagFOri φ τ.lsR β q) (sr2ltbrE φ τ β q) (sr2lagFOri φ τ.lsD β q))


/-- **Fixed weight** with per-block powers. -/
noncomputable def sr2lsecWF (uB : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : ℝ :=
  ∏ β ∈ range lay.nB, ((2 : ℝ) ^ (-(uB β : ℝ))) ^ sr2lsecCF φ τ β

variable (lay) in
/-- **Fixed section mean** over uniform digits. -/
noncomputable def sr2lsecMeanF (uB : ℕ → ℚ) (τ : Sr2lagTb) : ℝ :=
  (∑ φ : Sr2lakDig lay, sr2lsecWF uB φ τ) / (Fintype.card (Sr2lakDig lay) : ℝ)


/-- With equal sources and `Δx = 0` nothing crosses. -/
theorem sr2lsec_CF_zero (φ : Sr2lakDig lay) (τ : Sr2lagTb) (hs : τ.lsD = τ.lsR)
    (hx : sr2lagVec lay.dX τ.dx = 0) (β : ℕ) : sr2lsecCF φ τ β = 0 := by
  unfold sr2lsecCF
  refine Finset.sum_eq_zero fun q _ => ?_
  have hE : sr2ltbrE φ τ β q = 0 := by
    unfold sr2ltbrE; rw [hx]; simp
  rw [hs, hE, sr2ltf_conj_shift, mul_zero]
  exact sr2lkt_exch_zero _

/-- The fixed block term after replacing the source frame digits. -/
theorem sr2lsec_CF_set_sep (τ : Sr2lagTb) (hls : τ.lsD < lay.labS) (hne : τ.lsR ≠ τ.lsD)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) :
    sr2lsecCF (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ β =
      ∑ q : Fin (lay.ty β).fM.length, srSiteExch ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
          (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, ⟨0, sr2lsec_FW_pos lay β⟩⟩)).val q.val) 0)
        ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsR β q) 0)
        (sr2ltfRel (sr2lagFOri φ τ.lsR β q) (sr2ltbrE φ τ β q)
          (sr2lagAff (b (sr2lthkE lay.nB (sr2lagFW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩⟩)).val)) := by
  unfold sr2lsecCF
  rw [show (lay.ty β).nF = (lay.ty β).fM.length from rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlo : sr2lagOffFF lay ≤ sr2lsecLoF lay τ.lsD := by unfold sr2lsecLoF; omega
  rw [sr2lsec_FSlot_set hls, sr2lsec_FSlot_other hne b φ β.isLt, sr2lsec_FOri_other hne b φ β.isLt q.isLt,
    sr2lsec_FOri_set hls b φ β q q.isLt, sr2lsec_brE_set hlo b φ τ β.isLt q.isLt]

theorem sr2lsec_CF_set_joint (τ : Sr2lagTb) (hls : τ.lsD < lay.labS) (hs : τ.lsR = τ.lsD)
    (b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) :
    sr2lsecCF (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ β =
      ∑ q : Fin (lay.ty β).fM.length, srSiteExch ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
          (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, ⟨0, sr2lsec_FW_pos lay β⟩⟩)).val q.val) 0)
        ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
          (b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, ⟨0, sr2lsec_FW_pos lay β⟩⟩)).val q.val) 0)
        (sr2ltfRel (sr2lagAff (b (sr2lthkE lay.nB (sr2lagFW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩⟩)).val) (sr2ltbrE φ τ β q)
          (sr2lagAff (b (sr2lthkE lay.nB (sr2lagFW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩⟩)).val)) := by
  unfold sr2lsecCF
  rw [show (lay.ty β).nF = (lay.ty β).fM.length from rfl, ← Fin.sum_univ_eq_sum_range, hs]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlo : sr2lagOffFF lay ≤ sr2lsecLoF lay τ.lsD := by unfold sr2lsecLoF; omega
  rw [sr2lsec_FSlot_set hls, sr2lsec_FOri_set hls b φ β q q.isLt,
    sr2lsec_brE_set hlo b φ τ β.isLt q.isLt]

theorem sr2lsec_card_pos (lay : Sr2lakLay) : (0 : ℝ) < (Fintype.card (Sr2lakDig lay) : ℝ) := by
  have : Nonempty (Sr2lakDig lay) := ⟨fun _ => ⟨0, sr2ltk_rad_pos lay⟩⟩
  exact_mod_cast Fintype.card_pos

/-- Divide out a digit block average. -/
theorem sr2lsec_mean_le_of {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (B c : ℝ) (hc : 0 < c)
    (hcard : (0 : ℝ) < (Fintype.card Ω : ℝ)) (hsum : (∑ φ, W φ) * c ≤ (Fintype.card Ω : ℝ) * c * B) :
    (∑ φ, W φ) / (Fintype.card Ω : ℝ) ≤ B := by
  rw [div_le_iff₀ hcard]
  have h2 : (∑ φ, W φ) * c ≤ (B * (Fintype.card Ω : ℝ)) * c := by
    rw [show B * (Fintype.card Ω : ℝ) * c = (Fintype.card Ω : ℝ) * c * B by ring]; exact hsum
  exact le_of_mul_le_mul_right h2 hc

/-- **Fixed section, different sources.** -/
theorem sr2lsec_F_sep_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j)
    (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17) (τ : Sr2lagTb) (hD : τ.lsD < lay.labS)
    (hne : τ.lsD ≠ τ.lsR) :
    sr2lsecMeanF lay uB τ ≤ ∏ β ∈ range lay.nB, sr2lsecSepB (lay.ty β).fM (uB β) (Y β) := by
  have hsplit := sr2lsec_split (N := sr2lagND lay) (R := sr2lagRad lay)
    (m := sr2lthkOff (sr2lagFW lay) lay.nB) (sr2lsecLoF lay τ.lsD) (sr2lsec_loF_le lay hD)
    (fun φ => sr2lsecWF uB φ τ)
  have hφ : ∀ φ : Sr2lakDig lay, ∑ b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay),
      sr2lsecWF uB (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ ≤
      (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) *
        ∏ β ∈ range lay.nB, sr2lsecSepB (lay.ty β).fM (uB β) (Y β) := by
    intro φ
    set h : (β : Fin lay.nB) → (Fin (sr2lagFW lay β) → Fin (sr2lagRad lay)) → ℝ := fun β c =>
      ∏ q : Fin (lay.ty β).fM.length, ((2 : ℝ) ^ (-(uB β : ℝ))) ^
        srSiteExch ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
            (c ⟨0, sr2lsec_FW_pos lay β⟩).val q.val) 0)
          ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsR β q) 0)
          (sr2ltfRel (sr2lagFOri φ τ.lsR β q) (sr2ltbrE φ τ β q)
            (sr2lagAff (c ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩).val)) with hh
    have hW : ∀ b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay),
        sr2lsecWF uB (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ =
          ∏ β : Fin lay.nB, h β (fun j => b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, j⟩)) := by
      intro b
      unfold sr2lsecWF
      rw [← Fin.prod_univ_eq_prod_range (fun β => ((2 : ℝ) ^ (-(uB β : ℝ))) ^
        sr2lsecCF (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ β)]
      refine Finset.prod_congr rfl fun β _ => ?_
      rw [sr2lsec_CF_set_sep τ hD (Ne.symm hne) b φ β, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl fun b _ => hW b, sr2lsec_sum_blocks lay.nB (sr2lagFW lay) h]
    have hpow : (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) =
        ∏ β : Fin lay.nB, (sr2lagRad lay : ℝ) ^ (sr2lagFW lay β) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      exact (Fin.sum_univ_eq_sum_range (sr2lagFW lay) lay.nB).symm
    rw [hpow, ← Fin.prod_univ_eq_prod_range (fun β => sr2lsecSepB (lay.ty β).fM (uB β) (Y β)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun β _ => Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => by positivity) fun β _ => ?_
    refine sr2lsec_blk_sep_le (sr2lsec_FW_eq lay β) (sr2lsec_factF_dvd lay β.isLt)
      (sr2lsec_272_dvd lay) (hmsk β β.isLt) (huB β) (Y β) (hY β)
      (sr2ltfdPerm _ (sr2lagD φ (sr2lagFFix lay τ.lsR β))) _ (fun q => ?_) _ _
    unfold sr2lagFSlot
    rw [sr2ltfd_perm_apply]
    rfl
  unfold sr2lsecMeanF
  refine sr2lsec_mean_le_of _ _ ((sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB))
    (by have := sr2ltk_rad_pos lay; positivity) (sr2lsec_card_pos lay) ?_
  rw [hsplit]
  calc _ ≤ ∑ _φ : Sr2lakDig lay, (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) *
        ∏ β ∈ range lay.nB, sr2lsecSepB (lay.ty β).fM (uB β) (Y β) :=
        Finset.sum_le_sum fun φ _ => hφ φ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Fixed slot counts. -/
def sr2lsecNF (lay : Sr2lakLay) (i : ℕ) : ℕ := (lay.ty i).fM.length

theorem sr2lsec_brE_mat (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β : Fin lay.nB) (q : Fin (sr2lsecNF lay β)) :
    sr2ltbrE φ τ β q = srMat17Hom (sr2ltkEM lay fun k => (((φ (sr2ltkIE lay k)).val % 17 : ℕ) : ZMod 17))
      (sr2lagVec lay.dX τ.dx) (sr2lthkE lay.nB (sr2lsecNF lay) ⟨β, q⟩) := by
  rw [← sr2ltk_PF_eq]
  rfl

/-- **The `E` mean**: at `Δx ≠ 0` the hidden fixed shifts are uniform, independent over blocks. -/
theorem sr2lsec_E_mean (τ : Sr2lagTb) (hx : sr2lagVec lay.dX τ.dx ≠ 0)
    (g : (β : Fin lay.nB) → (Fin (sr2lsecNF lay β) → ZMod 17) → ℝ) :
    (∑ φ : Sr2lakDig lay, ∏ β : Fin lay.nB, g β (fun q => sr2ltbrE φ τ β q)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) =
      (∏ β : Fin lay.nB, ∑ p : Fin (sr2lsecNF lay β) → ZMod 17, g β p) / (17 : ℝ) ^ lay.mF := by
  set H' : (Fin lay.mF → ZMod 17) → ℝ := fun y => ∏ β : Fin lay.nB,
    g β (fun q => y (sr2lthkE lay.nB (sr2lsecNF lay) ⟨β, q⟩)) with hH'
  have e1 : ∀ φ : Sr2lakDig lay, ∏ β : Fin lay.nB, g β (fun q => sr2ltbrE φ τ β q) =
      (fun v => H' (srMat17Hom (sr2ltkEM lay v) (sr2lagVec lay.dX τ.dx)))
        (fun k => (((φ (sr2ltkIE lay k)).val % 17 : ℕ) : ZMod 17)) := by
    intro φ
    refine Finset.prod_congr rfl fun β _ => ?_
    congr 1
    funext q
    exact sr2lsec_brE_mat φ τ β q
  simp_rw [e1]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) (sr2ltkIE lay)
    (sr2ltkIE_inj lay) (fun v => H' (srMat17Hom (sr2ltkEM lay v) (sr2lagVec lay.dX τ.dx)))]
  unfold sr2ltkEM
  rw [sr2ltk_flat_mean (m := lay.mF) (d := lay.dX) (fun M => H' (srMat17Hom M (sr2lagVec lay.dX τ.dx)))]
  have h := sr2lkm_mat_mean_eq (m := lay.mF) (sr2lagVec lay.dX τ.dx) hx 0 H'
  simp only [Pi.zero_apply, add_zero] at h
  refine h.trans ?_
  congr 1
  exact sr2lthk_sum_blocks lay.nB (sr2lsecNF lay) g

theorem sr2lsec_pow_mF (lay : Sr2lakLay) :
    (17 : ℝ) ^ lay.mF = ∏ β : Fin lay.nB, (17 : ℝ) ^ (sr2lsecNF lay β) := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (sr2lsecNF lay) lay.nB).symm

/-- **Fixed section, equal sources, `Δx ≠ 0`.** -/
theorem sr2lsec_F_joint_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β)
    (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17) (τ : Sr2lagTb) (hD : τ.lsD < lay.labS)
    (hs : τ.lsD = τ.lsR) (hx : sr2lagVec lay.dX τ.dx ≠ 0) :
    sr2lsecMeanF lay uB τ ≤ ∏ β ∈ range lay.nB, sr2lsecJoB (lay.ty β).fM (uB β) := by
  set g : (β : Fin lay.nB) → (Fin (sr2lsecNF lay β) → ZMod 17) → ℝ := fun β y =>
    ((sr2lktG (fun q : Fin (lay.ty β).fM.length => (lay.ty β).fM.getD q.val 0) (uB β) y : ℚ) : ℝ)
    with hg
  have hsplit := sr2lsec_split (N := sr2lagND lay) (R := sr2lagRad lay)
    (m := sr2lthkOff (sr2lagFW lay) lay.nB) (sr2lsecLoF lay τ.lsD) (sr2lsec_loF_le lay hD)
    (fun φ => sr2lsecWF uB φ τ)
  have hφ : ∀ φ : Sr2lakDig lay, ∑ b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay),
      sr2lsecWF uB (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ ≤
      (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) *
        ∏ β : Fin lay.nB, g β (fun q => sr2ltbrE φ τ β q) := by
    intro φ
    set h : (β : Fin lay.nB) → (Fin (sr2lagFW lay β) → Fin (sr2lagRad lay)) → ℝ := fun β c =>
      ∏ q : Fin (lay.ty β).fM.length, ((2 : ℝ) ^ (-(uB β : ℝ))) ^
        srSiteExch ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
            (c ⟨0, sr2lsec_FW_pos lay β⟩).val q.val) 0)
          ((lay.ty β).fM.getD (sr2lagPerm (lay.ty β).fM.length
            (c ⟨0, sr2lsec_FW_pos lay β⟩).val q.val) 0)
          (sr2ltfRel (sr2lagAff (c ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩).val) (sr2ltbrE φ τ β q)
            (sr2lagAff (c ⟨q.val + 1, sr2lsec_FW_succ lay β q.isLt⟩).val)) with hh
    have hW : ∀ b : Fin (sr2lthkOff (sr2lagFW lay) lay.nB) → Fin (sr2lagRad lay),
        sr2lsecWF uB (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ =
          ∏ β : Fin lay.nB, h β (fun j => b (sr2lthkE lay.nB (sr2lagFW lay) ⟨β, j⟩)) := by
      intro b
      unfold sr2lsecWF
      rw [← Fin.prod_univ_eq_prod_range (fun β => ((2 : ℝ) ^ (-(uB β : ℝ))) ^
        sr2lsecCF (sr2lsecSet (sr2lsecLoF lay τ.lsD) b φ : Sr2lakDig lay) τ β)]
      refine Finset.prod_congr rfl fun β _ => ?_
      rw [sr2lsec_CF_set_joint τ hD hs.symm b φ β, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl fun b _ => hW b, sr2lsec_sum_blocks lay.nB (sr2lagFW lay) h]
    have hpow : (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) =
        ∏ β : Fin lay.nB, (sr2lagRad lay : ℝ) ^ (sr2lagFW lay β) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      exact (Fin.sum_univ_eq_sum_range (sr2lagFW lay) lay.nB).symm
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun β _ => Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => by positivity) fun β _ => ?_
    exact sr2lsec_blk_joint_le (sr2lsec_FW_eq lay β) (sr2lsec_factF_dvd lay β.isLt)
      (sr2lsec_272_dvd lay) (hmsk β β.isLt) (huB β) (fun q => sr2ltbrE φ τ β q)
  have hmean := sr2lsec_E_mean τ hx g
  have hG : ∀ β : Fin lay.nB, ∑ p : Fin (sr2lsecNF lay β) → ZMod 17, g β p =
      (17 : ℝ) ^ (sr2lsecNF lay β) * sr2lsecJoB (lay.ty β).fM (uB β) := by
    intro β
    show ∑ x : Fin (lay.ty β).fM.length → ZMod 17,
        ((sr2lktG (fun q : Fin (lay.ty β).fM.length => (lay.ty β).fM.getD q.val 0) (uB β) x : ℚ) : ℝ) =
      (17 : ℝ) ^ (lay.ty β).fM.length * sr2lsecJoB (lay.ty β).fM (uB β)
    rw [← Rat.cast_sum, sr2lkt_G_unif_sum]
    unfold sr2lsecJoB
    push_cast
    rfl
  simp_rw [hG] at hmean
  rw [Finset.prod_mul_distrib, ← sr2lsec_pow_mF,
    mul_div_cancel_left₀ _ (by positivity : (17 : ℝ) ^ lay.mF ≠ 0),
    Fin.prod_univ_eq_prod_range (fun β => sr2lsecJoB (lay.ty β).fM (uB β))] at hmean
  rw [← hmean]
  unfold sr2lsecMeanF
  have hc := sr2lsec_card_pos lay
  rw [div_le_div_iff_of_pos_right hc]
  have hRp : (0 : ℝ) < (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagFW lay) lay.nB) := by
    have := sr2ltk_rad_pos lay; positivity
  refine le_of_mul_le_mul_right ?_ hRp
  rw [hsplit, Finset.sum_mul]
  exact Finset.sum_le_sum fun φ _ => by rw [mul_comm _ ((sr2lagRad lay : ℝ) ^ _)]; exact hφ φ

end Layout

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine section means: the omitted crossing bridge (`ModSr2LayAffineKindMomSecOBr`)

Prefix `sr2lsec`. The omitted analogue of `sr2ltbr_crF_eq`:

`|sr2lagCrO φ τ| = Σ_{β<nB} cO_β`, `cO_β = Σ_{q<nO_β} srSiteExch (oM (OSlot κD q)) (oM (OSlot κR q))
  (Rel (OOri κR q) (eO q) (OOri κD q))`

with the keys `κR = Kap lsR ltR β`, `κD = Kap lsD ltD β` and the site shift
`eO = Vis(lsR, ltR) + OH(Δx, Δk) − Vis(lsD, ltD)` (`sr2lsecEO`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable (lay : Sr2lakLay)

theorem sr2lsec_posOT_length : (sr2lagPos lay false false).length = lay.OT := by
  unfold sr2lagPos Sr2lakLay.OT Sr2lakLay.tot Sr2lakLay.off
  rw [List.length_flatMap, sr2ltbr_list_sum_range]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  rw [List.length_flatMap, sr2ltbr_list_sum_range]
  simp only [List.length_map, sr2ltbr_tgt_card]
  unfold Sr2lakTy.oT Sr2lakTy.oS Sr2lakTy.nO
  rw [sr2ltbr_list_sum_getD, Finset.sum_tsub_distrib]
  · simp [mul_comm]
  · intro p _
    rw [sr2ltbr_pop_eq]
    exact (Finset.card_filter_le _ _).trans (by simp)

variable {lay} (φ : Sr2lakDig lay)

/-- **The omitted site shift** of a base tuple at block `β`, common site `q`. -/
def sr2lsecEO (τ : Sr2lagTb) (β q : ℕ) : ZMod 17 :=
  sr2lagVis φ τ.lsR τ.ltR β q + sr2lagOH φ (sr2lagVec lay.dX τ.dx) (sr2lagVec lay.dZ τ.dk) β q -
    sr2lagVis φ τ.lsD τ.ltD β q

/-- **Per-block omitted crossing count.** -/
def sr2lsecCO (τ : Sr2lagTb) (β : ℕ) : ℕ :=
  ∑ q ∈ range (lay.ty β).nO,
    srSiteExch ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) q) 0)
      ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) q) 0)
      (sr2ltfRel (sr2lagOOri φ β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) q) (sr2lsecEO φ τ β q)
        (sr2lagOOri φ β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) q))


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
# Affine section means: the omitted section, frame step (`ModSr2LayAffineKindMomSecO`)

Prefix `sr2lsec`. Per base tuple `τ`, the omitted weight `WO = Π_β (2^{-uB β})^{cO_β}`.
Per block `β` the receiver and donor keys `κR, κD` (`sr2lagKap`) either differ (distinct omitted
frames: separated bound `sr2lsecSepB oM_β`) or agree (common frame: `G_β(eO_β)`, the shift
`eO = Vis_R + OH(Δx, Δk) − Vis_D`). `sr2lsec_O_frame_le`:

  `MeanO ≤ E_φ Π_β (κR = κD ? G_β(eO_β φ) : SepB_β)`.

The omitted frame digits of the donor keys are averaged out with an injective digit map
(`sr2lsecSetI`, `sr2lsec_splitI`). The shifts read only `P`, `T` digits (`sr2lsec_EO_congr`,
under `JT ≤ dX + SP`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Averaging over an injective family of digits -/

section SplitI

variable {N R m : ℕ}

/-- Replace the digits `ι k` of `φ` by `b k`. -/
noncomputable def sr2lsecSetI (ι : Fin m → Fin N) (hι : Function.Injective ι) (b : Fin m → Fin R)
    (φ : Fin N → Fin R) : Fin N → Fin R :=
  fun i => if h : i ∈ Set.range ι then b ((Equiv.ofInjective ι hι).symm ⟨i, h⟩) else φ i

theorem sr2lsecSetI_in (ι : Fin m → Fin N) (hι : Function.Injective ι) (b : Fin m → Fin R)
    (φ : Fin N → Fin R) (k : Fin m) : sr2lsecSetI ι hι b φ (ι k) = b k := by
  unfold sr2lsecSetI
  rw [dif_pos ⟨k, rfl⟩]
  congr 1
  exact Equiv.ofInjective_symm_apply hι k

theorem sr2lsecSetI_out (ι : Fin m → Fin N) (hι : Function.Injective ι) (b : Fin m → Fin R)
    (φ : Fin N → Fin R) (i : Fin N) (h : ∀ k, ι k ≠ i) : sr2lsecSetI ι hι b φ i = φ i := by
  unfold sr2lsecSetI
  rw [dif_neg]
  rintro ⟨k, hk⟩; exact h k hk

/-- **Averaging over an injective family of digits.** -/
theorem sr2lsec_splitI (ι : Fin m → Fin N) (hι : Function.Injective ι) (H : (Fin N → Fin R) → ℝ) :
    (∑ φ, H φ) * (R : ℝ) ^ m = ∑ φ, ∑ b : Fin m → Fin R, H (sr2lsecSetI ι hι b φ) := by
  classical
  set p : Fin N → Prop := fun i => i ∈ Set.range ι with hp
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Fin R)
  let eA : Fin m ≃ {i // p i} := Equiv.ofInjective ι hι
  have hset : ∀ (b : Fin m → Fin R) φ,
      sr2lsecSetI ι hι b φ = e.symm (fun i => b (eA.symm i), (e φ).2) := by
    intro b φ; funext i
    simp only [sr2lsecSetI, e, Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.piEquivPiSubtypeProd_apply]
    by_cases hi : p i
    · rw [dif_pos (show i ∈ Set.range ι from hi)]
    · rw [dif_neg (show i ∉ Set.range ι from hi)]
  simp_rw [hset]
  have hR : ∑ φ, ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), (e φ).2)) =
      ∑ x : ({i // p i} → Fin R) × ({i // ¬ p i} → Fin R),
        ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), x.2)) :=
    Equiv.sum_comp e (fun x => ∑ b : Fin m → Fin R, H (e.symm (fun i => b (eA.symm i), x.2)))
  rw [hR, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hL : ∑ φ, H φ = ∑ c : {i // ¬ p i} → Fin R, ∑ b : Fin m → Fin R,
      H (e.symm (fun i => b (eA.symm i), c)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Fintype.sum_equiv (Equiv.arrowCongr eA (Equiv.refl _)) _ _ fun b => by
      congr 2).symm
  rw [hL, mul_comm]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, ← Fintype.card_congr eA, Fintype.card_fin]
  push_cast; rfl

end SplitI

/-! ## Omitted frame digits -/

section Frames

variable (lay : Sr2lakLay)

theorem sr2lsec_bits_lt (n : ℕ) (f : ℕ → Bool) :
    ∑ i ∈ range n, (if f i then 2 ^ i else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    split_ifs <;> omega

theorem sr2lsec_bits_inj (n : ℕ) (f g : ℕ → Bool)
    (h : ∑ i ∈ range n, (if f i then 2 ^ i else 0) = ∑ i ∈ range n, (if g i then 2 ^ i else 0)) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ] at h
    have hf := sr2lsec_bits_lt k f
    have hg := sr2lsec_bits_lt k g
    have hk : f k = g k := by
      by_contra hne
      cases hfk : f k <;> cases hgk : g k <;>
        simp only [hfk, hgk, Bool.false_eq_true, ↓reduceIte, add_zero, not_true_eq_false] at h hne <;>
        omega
    rw [hk] at h
    have h' := Nat.add_right_cancel h
    intro i hi
    rcases Nat.lt_or_ge i k with hik | hik
    · exact ih h' i hik
    · have : i = k := by omega
      subst this; exact hk

theorem sr2lsec_kap_lt (ls lt β : ℕ) :
    sr2lagKap (lay := lay) ls lt β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := by
  unfold sr2lagKap sr2lagAPblk sr2lagTPblk
  have h1 := sr2lsec_bits_lt (lay.ty β).ap fun i => sr2lagAPb lay ls (lay.off (·.ap) β + i)
  have h2 := sr2lsec_bits_lt (lay.ty β).tp fun i => sr2lagTPb lay lt (lay.off (·.tp) β + i)
  rw [pow_add]
  calc _ < (∑ i ∈ range (lay.ty β).ap, if sr2lagAPb lay ls (lay.off (·.ap) β + i) then 2 ^ i else 0) *
        2 ^ (lay.ty β).tp + 2 ^ (lay.ty β).tp := by omega
    _ = ((∑ i ∈ range (lay.ty β).ap, if sr2lagAPb lay ls (lay.off (·.ap) β + i) then 2 ^ i else 0) + 1) *
        2 ^ (lay.ty β).tp := by ring
    _ ≤ 2 ^ (lay.ty β).ap * 2 ^ (lay.ty β).tp := Nat.mul_le_mul_right _ h1

/-- Equal keys have equal `a_proj` and `t_proj` bits. -/
theorem sr2lsec_kap_eq (ls lt ls' lt' β : ℕ)
    (h : sr2lagKap (lay := lay) ls lt β = sr2lagKap (lay := lay) ls' lt' β) :
    (∀ i < (lay.ty β).ap, sr2lagAPb lay ls (lay.off (·.ap) β + i) =
      sr2lagAPb lay ls' (lay.off (·.ap) β + i)) ∧
    (∀ i < (lay.ty β).tp, sr2lagTPb lay lt (lay.off (·.tp) β + i) =
      sr2lagTPb lay lt' (lay.off (·.tp) β + i)) := by
  unfold sr2lagKap at h
  set T := 2 ^ (lay.ty β).tp with hT
  have t1 : sr2lagTPblk lay lt β < T := sr2lsec_bits_lt _ _
  have t2 : sr2lagTPblk lay lt' β < T := sr2lsec_bits_lt _ _
  have hpos : 0 < T := by positivity
  have key : ∀ A t, t < T → (A * T + t) / T = A ∧ (A * T + t) % T = t := fun A t ht =>
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ht, zero_add],
     by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]⟩
  have hd : sr2lagAPblk lay ls β = sr2lagAPblk lay ls' β := by
    rw [← (key (sr2lagAPblk lay ls β) _ t1).1, ← (key (sr2lagAPblk lay ls' β) _ t2).1, h]
  have hm : sr2lagTPblk lay lt β = sr2lagTPblk lay lt' β := by
    rw [← (key (sr2lagAPblk lay ls β) _ t1).2, ← (key (sr2lagAPblk lay ls' β) _ t2).2, h]
  unfold sr2lagAPblk at hd
  unfold sr2lagTPblk at hm
  exact ⟨sr2lsec_bits_inj _ _ _ hd, sr2lsec_bits_inj _ _ _ hm⟩

theorem sr2lsec_OFoff_succ (β : ℕ) :
    sr2lagOFoff lay (β + 1) = sr2lagOFoff lay β +
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β := by
  unfold sr2lagOFoff; rw [sum_range_succ]

theorem sr2lsec_OFoff_mono {β β' : ℕ} (h : β ≤ β') : sr2lagOFoff lay β ≤ sr2lagOFoff lay β' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- The omitted frame digits of block `β`, key `κ`, lie in the block's region. -/
theorem sr2lsec_OFix_region {β κ j : ℕ} (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hj : j < sr2lagOW lay β) :
    sr2lagOffOF lay + sr2lagOFoff lay β ≤ sr2lagOFix lay β κ + j ∧
      sr2lagOFix lay β κ + j < sr2lagOffOF lay + sr2lagOFoff lay (β + 1) := by
  rw [sr2lsec_OFoff_succ]
  unfold sr2lagOFix
  have h := Nat.mul_le_mul_right (sr2lagOW lay β) (show κ + 1 ≤ 2 ^ ((lay.ty β).ap + (lay.ty β).tp) by omega)
  rw [add_mul, one_mul] at h
  constructor <;> omega

theorem sr2lsec_OFix_lt {β κ j : ℕ} (hβ : β < lay.nB) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hj : j < sr2lagOW lay β) : sr2lagOFix lay β κ + j < sr2lagND lay := by
  have h1 := (sr2lsec_OFix_region lay hκ hj).2
  have h2 := sr2lsec_OFoff_mono lay (show β + 1 ≤ lay.nB by omega)
  unfold sr2lagND; omega

theorem sr2lsec_OFix_ge (β κ j : ℕ) : sr2lagOffOF lay ≤ sr2lagOFix lay β κ + j := by
  unfold sr2lagOFix; omega

/-- Distinct (block, key, offset) triples give distinct digits. -/
theorem sr2lsec_OFix_inj {β β' κ κ' j j' : ℕ} (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hκ' : κ' < 2 ^ ((lay.ty β').ap + (lay.ty β').tp)) (hj : j < sr2lagOW lay β)
    (hj' : j' < sr2lagOW lay β') (h : sr2lagOFix lay β κ + j = sr2lagOFix lay β' κ' + j') :
    β = β' ∧ κ = κ' ∧ j = j' := by
  have r := sr2lsec_OFix_region lay hκ hj
  have r' := sr2lsec_OFix_region lay hκ' hj'
  have hβ : β = β' := by
    rcases lt_trichotomy β β' with hl | he | hg
    · have := sr2lsec_OFoff_mono lay (show β + 1 ≤ β' by omega); omega
    · exact he
    · have := sr2lsec_OFoff_mono lay (show β' + 1 ≤ β by omega); omega
  subst hβ
  unfold sr2lagOFix at h
  have hκκ : κ = κ' := by
    rcases lt_trichotomy κ κ' with hl | he | hg
    · have := Nat.mul_le_mul_right (sr2lagOW lay β) (show κ + 1 ≤ κ' by omega)
      rw [add_mul, one_mul] at this; omega
    · exact he
    · have := Nat.mul_le_mul_right (sr2lagOW lay β) (show κ' + 1 ≤ κ by omega)
      rw [add_mul, one_mul] at this; omega
  subst hκκ
  exact ⟨rfl, rfl, by omega⟩

variable {lay}

/-- The digit map of the omitted frames of keys `κ β` (block-major). -/
noncomputable def sr2lsecIO (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (k : Fin (sr2lthkOff (sr2lagOW lay) lay.nB)) : Fin (sr2lagND lay) :=
  ⟨sr2lagOFix lay ((sr2lthkE lay.nB (sr2lagOW lay)).symm k).1
      (κ ((sr2lthkE lay.nB (sr2lagOW lay)).symm k).1) + ((sr2lthkE lay.nB (sr2lagOW lay)).symm k).2,
    sr2lsec_OFix_lt lay ((sr2lthkE lay.nB (sr2lagOW lay)).symm k).1.isLt (hκ _)
      ((sr2lthkE lay.nB (sr2lagOW lay)).symm k).2.isLt⟩

theorem sr2lsecIO_val (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (β : Fin lay.nB) (j : Fin (sr2lagOW lay β)) :
    (sr2lsecIO κ hκ (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, j⟩)).val = sr2lagOFix lay β (κ β) + j := by
  simp only [sr2lsecIO, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply]

theorem sr2lsecIO_inj (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    Function.Injective (sr2lsecIO κ hκ) := by
  intro k k' h
  obtain ⟨⟨β, j⟩, rfl⟩ := (sr2lthkE lay.nB (sr2lagOW lay)).surjective k
  obtain ⟨⟨β', j'⟩, rfl⟩ := (sr2lthkE lay.nB (sr2lagOW lay)).surjective k'
  have hv := congrArg Fin.val h
  rw [sr2lsecIO_val, sr2lsecIO_val] at hv
  obtain ⟨hb, -, hj⟩ := sr2lsec_OFix_inj lay (hκ _) (hκ _) j.isLt j'.isLt hv
  have hb' : β = β' := Fin.ext hb
  subst hb'
  have hj' : j = j' := Fin.ext hj
  subst hj'
  rfl

/-- Reading a replaced frame digit. -/
theorem sr2lsec_D_IO_in (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (j : Fin (sr2lagOW lay β)) :
    sr2lagD (sr2lsecSetI (sr2lsecIO κ hκ) (sr2lsecIO_inj κ hκ) b φ : Sr2lakDig lay)
        (sr2lagOFix lay β (κ β) + j) = (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, j⟩)).val := by
  have hv := sr2lsecIO_val κ hκ β j
  unfold sr2lagD
  rw [dif_pos (hv ▸ (sr2lsecIO κ hκ _).isLt)]
  have : (⟨sr2lagOFix lay β (κ β) + j, hv ▸ (sr2lsecIO κ hκ _).isLt⟩ : Fin (sr2lagND lay)) =
      sr2lsecIO κ hκ (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, j⟩) := Fin.ext hv.symm
  rw [this, sr2lsecSetI_in]

/-- Reading an untouched digit (another key of a block, or below the omitted frames). -/
theorem sr2lsec_D_IO_out (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {i : ℕ} (h : ∀ (β : Fin lay.nB) (j : Fin (sr2lagOW lay β)), sr2lagOFix lay β (κ β) + j ≠ i) :
    sr2lagD (sr2lsecSetI (sr2lsecIO κ hκ) (sr2lsecIO_inj κ hκ) b φ : Sr2lakDig lay) i =
      sr2lagD φ i := by
  unfold sr2lagD
  split_ifs with hi
  · rw [sr2lsecSetI_out]
    intro k hk
    obtain ⟨⟨β, j⟩, rfl⟩ := (sr2lthkE lay.nB (sr2lagOW lay)).surjective k
    have := congrArg Fin.val hk
    rw [sr2lsecIO_val] at this
    exact h β j this
  · rfl

theorem sr2lsec_D_IO_low (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {i : ℕ} (hi : i < sr2lagOffOF lay) :
    sr2lagD (sr2lsecSetI (sr2lsecIO κ hκ) (sr2lsecIO_inj κ hκ) b φ : Sr2lakDig lay) i =
      sr2lagD φ i :=
  sr2lsec_D_IO_out κ hκ b φ fun β j h => by
    have := sr2lsec_OFix_ge lay β (κ β) j; omega

theorem sr2lsec_D_IO_other (κ : ℕ → ℕ) (hκ : ∀ β, κ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {β κ' j : ℕ} (hκ' : κ' < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) (hne : κ' ≠ κ β)
    (hj : j < sr2lagOW lay β) :
    sr2lagD (sr2lsecSetI (sr2lsecIO κ hκ) (sr2lsecIO_inj κ hκ) b φ : Sr2lakDig lay)
        (sr2lagOFix lay β κ' + j) = sr2lagD φ (sr2lagOFix lay β κ' + j) :=
  sr2lsec_D_IO_out κ hκ b φ fun β₀ j₀ h => by
    obtain ⟨hb, hk, -⟩ := sr2lsec_OFix_inj lay (hκ β₀) hκ' j₀.isLt hj h
    subst hb
    exact hne hk.symm

end Frames

/-! ## What the omitted shifts read -/

section Reads

variable {lay : Sr2lakLay}

/-- Agreement on the `P` and `T` digits `[OffP, OffFF)`. -/
def sr2lsecAgPT (φ ψ : Sr2lakDig lay) : Prop :=
  ∀ i, sr2lagOffP lay ≤ i → i < sr2lagOffFF lay → sr2lagD φ i = sr2lagD ψ i

theorem sr2lsec_J_congr (hJ : lay.JT ≤ lay.dX + lay.SP) {φ ψ : Sr2lakDig lay} (h : sr2lsecAgPT φ ψ)
    (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17) {β c : ℕ} (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    sr2lagJ φ x b β c = sr2lagJ ψ x b β c := by
  unfold sr2lagJ sr2lagM
  split_ifs with hm
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold sr2lagT sr2lagF17
    have hlt : lay.off (·.nJ) β + c < lay.off (·.nJ) lay.nB :=
      sr2lthk_off_lt (fun i => (lay.ty i).nJ) hβ hc
    have hJ' : lay.off (·.nJ) lay.nB ≤ lay.dX + lay.SP := hJ
    have hd : lay.off (·.nJ) β + c - lay.dX + 1 ≤ lay.SP := by omega
    have h2 : (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i.val < lay.SP * lay.dX := by
      have := i.isLt
      calc (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i.val <
            (lay.off (·.nJ) β + c - lay.dX) * lay.dX + lay.dX := by omega
        _ = (lay.off (·.nJ) β + c - lay.dX + 1) * lay.dX := by ring
        _ ≤ lay.SP * lay.dX := Nat.mul_le_mul_right _ hd
    rw [h _ (by unfold sr2lagOffT; omega) (by unfold sr2lagOffFF; omega)]

theorem sr2lsec_Pout_congr {φ ψ : Sr2lakDig lay} (h : sr2lsecAgPT φ ψ) (x : Fin lay.dX → ZMod 17)
    (z : Fin lay.dZ → ZMod 17) (lc : ℕ → ZMod 17) {β r : ℕ} (hβ : β < lay.nB)
    (hr : r < (lay.ty β).rho) : sr2lagPout φ x z lc β r = sr2lagPout ψ x z lc β r := by
  have hP : ∀ c < lay.dIn, sr2lagP φ β r c = sr2lagP ψ β r c := by
    intro c hc
    unfold sr2lagP sr2lagF17
    have hs : lay.off (·.rho) β + r < lay.off (·.rho) lay.nB :=
      sr2lthk_off_lt (fun i => (lay.ty i).rho) hβ hr
    have h2 : (lay.off (·.rho) β + r) * lay.dIn + c < lay.off (·.rho) lay.nB * lay.dIn := by
      calc (lay.off (·.rho) β + r) * lay.dIn + c < (lay.off (·.rho) β + r) * lay.dIn + lay.dIn := by
            omega
        _ = (lay.off (·.rho) β + r + 1) * lay.dIn := by ring
        _ ≤ lay.off (·.rho) lay.nB * lay.dIn := Nat.mul_le_mul_right _ hs
    rw [h _ (by omega) (by unfold sr2lagOffFF sr2lagOffT; omega)]
  have hd : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)) := by
    unfold Sr2lakLay.dIn; ring
  unfold sr2lagPout
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => by rw [hP i (by have := i.isLt; omega)]
  · exact Finset.sum_congr rfl fun i _ => by rw [hP (lay.dX + i) (by have := i.isLt; omega)]
  · exact Finset.sum_congr rfl fun c hc => by
      rw [hP (lay.dX + lay.dZ + c) (by have := mem_range.mp hc; omega)]

theorem sr2lsec_loc_congr (β q : ℕ) (apb tpb J J' P P' : ℕ → ZMod 17)
    (hJ : ∀ c < (lay.ty β).nJ, J c = J' c) (hP : ∀ r < (lay.ty β).rho, P r = P' r) :
    sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β apb tpb J P) =
      sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β apb tpb J' P') := by
  unfold sr2lagLoc
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := mem_range.mp hc
  unfold Sr2lakTy.nIn at hc'
  congr 1
  unfold sr2lagInp
  split_ifs
  · rfl
  · rfl
  · apply hJ; omega
  · apply hP; omega

theorem sr2lsec_Vis_congr (hJ : lay.JT ≤ lay.dX + lay.SP) {φ ψ : Sr2lakDig lay}
    (h : sr2lsecAgPT φ ψ) (ls lt : ℕ) {β : ℕ} (hβ : β < lay.nB) (q : ℕ) :
    sr2lagVis φ ls lt β q = sr2lagVis ψ ls lt β q := by
  unfold sr2lagVis
  exact sr2lsec_loc_congr β q _ _ _ _ _ _ (fun c hc => sr2lsec_J_congr hJ h _ _ hβ hc)
    (fun r hr => sr2lsec_Pout_congr h _ _ _ hβ hr)

theorem sr2lsec_OH_congr (hJ : lay.JT ≤ lay.dX + lay.SP) {φ ψ : Sr2lakDig lay}
    (h : sr2lsecAgPT φ ψ) (x : Fin lay.dX → ZMod 17) (k : Fin lay.dZ → ZMod 17) {β : ℕ}
    (hβ : β < lay.nB) (q : ℕ) : sr2lagOH φ x k β q = sr2lagOH ψ x k β q := by
  unfold sr2lagOH
  exact sr2lsec_loc_congr β q _ _ _ _ _ _ (fun c hc => sr2lsec_J_congr hJ h _ _ hβ hc)
    (fun r hr => sr2lsec_Pout_congr h _ _ _ hβ hr)

/-- **The omitted shifts read only the `P` and `T` digits.** -/
theorem sr2lsec_EO_congr (hJ : lay.JT ≤ lay.dX + lay.SP) {φ ψ : Sr2lakDig lay}
    (h : sr2lsecAgPT φ ψ) (τ : Sr2lagTb) {β : ℕ} (hβ : β < lay.nB) (q : ℕ) :
    sr2lsecEO φ τ β q = sr2lsecEO ψ τ β q := by
  unfold sr2lsecEO
  rw [sr2lsec_Vis_congr hJ h _ _ hβ, sr2lsec_Vis_congr hJ h _ _ hβ, sr2lsec_OH_congr hJ h _ _ hβ]

end Reads

/-! ## The omitted frame step -/

section FrameStep

variable {lay : Sr2lakLay}

theorem sr2lsec_OW_pos (lay : Sr2lakLay) (β : ℕ) : 0 < sr2lagOW lay β := by
  unfold sr2lagOW; omega

theorem sr2lsec_OW_succ (lay : Sr2lakLay) (β : ℕ) {q : ℕ} (hq : q < (lay.ty β).oM.length) :
    q + 1 < sr2lagOW lay β := by
  unfold sr2lagOW Sr2lakTy.nO; omega

theorem sr2lsec_OW_eq (lay : Sr2lakLay) (β : ℕ) : sr2lagOW lay β = (lay.ty β).oM.length + 1 := by
  unfold sr2lagOW Sr2lakTy.nO; omega

/-- The donor keys of a base tuple. -/
def sr2lsecKD (lay : Sr2lakLay) (τ : Sr2lagTb) (β : ℕ) : ℕ := sr2lagKap (lay := lay) τ.lsD τ.ltD β
/-- The receiver keys of a base tuple. -/
def sr2lsecKR (lay : Sr2lakLay) (τ : Sr2lagTb) (β : ℕ) : ℕ := sr2lagKap (lay := lay) τ.lsR τ.ltR β

theorem sr2lsec_KD_lt (lay : Sr2lakLay) (τ : Sr2lagTb) (β : ℕ) :
    sr2lsecKD lay τ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := sr2lsec_kap_lt lay _ _ _

/-- The replaced digits: the donor's omitted frames. -/
noncomputable abbrev sr2lsecSetO (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay) :
    Sr2lakDig lay :=
  sr2lsecSetI (sr2lsecIO (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ))
    (sr2lsecIO_inj (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ)) b φ

theorem sr2lsec_AgPT_setO (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay) :
    sr2lsecAgPT (sr2lsecSetO τ b φ) φ := fun i _ hi =>
  sr2lsec_D_IO_low _ _ b φ (by unfold sr2lagOffOF; omega)

theorem sr2lsec_OSlot_setO (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (q : ℕ) :
    sr2lagOSlot (sr2lsecSetO τ b φ) β (sr2lsecKD lay τ β) q =
      sr2lagPerm (lay.ty β).oM.length
        (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, ⟨0, sr2lsec_OW_pos lay β⟩⟩)).val q := by
  unfold sr2lagOSlot
  have h := sr2lsec_D_IO_in (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ) b φ β ⟨0, sr2lsec_OW_pos lay β⟩
  simp only [add_zero] at h
  rw [h]; rfl

theorem sr2lsec_OOri_setO (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (q : ℕ) (hq : q < (lay.ty β).oM.length) :
    sr2lagOOri (sr2lsecSetO τ b φ) β (sr2lsecKD lay τ β) q =
      sr2lagAff (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, ⟨q + 1, sr2lsec_OW_succ lay β hq⟩⟩)).val := by
  unfold sr2lagOOri
  have h := sr2lsec_D_IO_in (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ) b φ β
    ⟨q + 1, sr2lsec_OW_succ lay β hq⟩
  rw [show sr2lagOFix lay β (sr2lsecKD lay τ β) + 1 + q =
    sr2lagOFix lay β (sr2lsecKD lay τ β) + (q + 1) by ring]
  exact congrArg sr2lagAff h

theorem sr2lsec_OSlot_setO_other (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {β κ' : ℕ} (hκ' : κ' < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) (hne : κ' ≠ sr2lsecKD lay τ β)
    (q : ℕ) : sr2lagOSlot (sr2lsecSetO τ b φ) β κ' q = sr2lagOSlot φ β κ' q := by
  unfold sr2lagOSlot
  have h := sr2lsec_D_IO_other (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ) b φ hκ' hne
    (sr2lsec_OW_pos lay β)
  simp only [add_zero] at h
  rw [h]

theorem sr2lsec_OOri_setO_other (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    {β κ' : ℕ} (hκ' : κ' < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) (hne : κ' ≠ sr2lsecKD lay τ β)
    {q : ℕ} (hq : q < (lay.ty β).oM.length) :
    sr2lagOOri (sr2lsecSetO τ b φ) β κ' q = sr2lagOOri φ β κ' q := by
  unfold sr2lagOOri
  have h := sr2lsec_D_IO_other (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ) b φ hκ' hne
    (sr2lsec_OW_succ lay β hq)
  rw [show sr2lagOFix lay β κ' + 1 + q = sr2lagOFix lay β κ' + (q + 1) by ring, h]

/-- The omitted block term after replacing the donor frames: distinct keys. -/
theorem sr2lsec_CO_set_sep (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (hne : sr2lsecKR lay τ β ≠ sr2lsecKD lay τ β) :
    sr2lsecCO (sr2lsecSetO τ b φ) τ β =
      ∑ q : Fin (lay.ty β).oM.length, srSiteExch ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
          (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, ⟨0, sr2lsec_OW_pos lay β⟩⟩)).val q.val) 0)
        ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lsecKR lay τ β) q) 0)
        (sr2ltfRel (sr2lagOOri φ β (sr2lsecKR lay τ β) q) (sr2lsecEO φ τ β q)
          (sr2lagAff (b (sr2lthkE lay.nB (sr2lagOW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩⟩)).val)) := by
  unfold sr2lsecCO
  rw [show (lay.ty β).nO = (lay.ty β).oM.length from rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hR : sr2lsecKR lay τ β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := sr2lsec_kap_lt lay _ _ _
  rw [show sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lsecKD lay τ β from rfl,
    show sr2lagKap (lay := lay) τ.lsR τ.ltR β = sr2lsecKR lay τ β from rfl,
    sr2lsec_OSlot_setO, sr2lsec_OSlot_setO_other τ b φ hR hne,
    sr2lsec_OOri_setO_other τ b φ hR hne q.isLt, sr2lsec_OOri_setO τ b φ β q q.isLt,
    sr2lsec_EO_congr hJ (sr2lsec_AgPT_setO τ b φ) τ β.isLt]

/-- The omitted block term after replacing the donor frames: equal keys. -/
theorem sr2lsec_CO_set_joint (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb)
    (b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay)
    (β : Fin lay.nB) (heq : sr2lsecKR lay τ β = sr2lsecKD lay τ β) :
    sr2lsecCO (sr2lsecSetO τ b φ) τ β =
      ∑ q : Fin (lay.ty β).oM.length, srSiteExch ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
          (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, ⟨0, sr2lsec_OW_pos lay β⟩⟩)).val q.val) 0)
        ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
          (b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, ⟨0, sr2lsec_OW_pos lay β⟩⟩)).val q.val) 0)
        (sr2ltfRel (sr2lagAff (b (sr2lthkE lay.nB (sr2lagOW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩⟩)).val) (sr2lsecEO φ τ β q)
          (sr2lagAff (b (sr2lthkE lay.nB (sr2lagOW lay)
            ⟨β, ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩⟩)).val)) := by
  unfold sr2lsecCO
  rw [show (lay.ty β).nO = (lay.ty β).oM.length from rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lsecKD lay τ β from rfl,
    show sr2lagKap (lay := lay) τ.lsR τ.ltR β = sr2lsecKR lay τ β from rfl, heq,
    sr2lsec_OSlot_setO, sr2lsec_OOri_setO τ b φ β q q.isLt,
    sr2lsec_EO_congr hJ (sr2lsec_AgPT_setO τ b φ) τ β.isLt]

/-- **Omitted weight** with per-block powers. -/
noncomputable def sr2lsecWO (uB : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : ℝ :=
  ∏ β ∈ range lay.nB, ((2 : ℝ) ^ (-(uB β : ℝ))) ^ sr2lsecCO φ τ β

variable (lay) in
/-- **Omitted section mean** over uniform digits. -/
noncomputable def sr2lsecMeanO (uB : ℕ → ℚ) (τ : Sr2lagTb) : ℝ :=
  (∑ φ : Sr2lakDig lay, sr2lsecWO uB φ τ) / (Fintype.card (Sr2lakDig lay) : ℝ)

/-- The omitted slot masks of block `β` as a `Fin`-family. -/
def sr2lsecOMsk (lay : Sr2lakLay) (β : ℕ) : Fin (lay.ty β).oM.length → ℕ :=
  fun q => (lay.ty β).oM.getD q.val 0

/-- **Per-block factor after the frame step**: `G(eO)` for equal keys, the separated bound
otherwise. -/
noncomputable def sr2lsecPsi0 (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (φ : Sr2lakDig lay) (τ : Sr2lagTb)
    (β : ℕ) : ℝ :=
  if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
    ((sr2lktG (sr2lsecOMsk lay β) (uB β) (fun q => sr2lsecEO φ τ β q.val) : ℚ) : ℝ)
  else sr2lsecSepB (lay.ty β).oM (uB β) (Y β)

/-- **The omitted frame step**: `MeanO ≤ E_φ Π_β Psi0_β(φ)`. -/
theorem sr2lsec_O_frame_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) :
    sr2lsecMeanO lay uB τ ≤
      (∑ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, sr2lsecPsi0 uB Y φ τ β) /
        (Fintype.card (Sr2lakDig lay) : ℝ) := by
  have hsplit := sr2lsec_splitI (N := sr2lagND lay) (R := sr2lagRad lay)
    (sr2lsecIO (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ))
    (sr2lsecIO_inj (sr2lsecKD lay τ) (sr2lsec_KD_lt lay τ)) (fun φ => sr2lsecWO uB φ τ)
  have hφ : ∀ φ : Sr2lakDig lay, ∑ b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay),
      sr2lsecWO uB (sr2lsecSetO τ b φ) τ ≤
      (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagOW lay) lay.nB) *
        ∏ β ∈ range lay.nB, sr2lsecPsi0 uB Y φ τ β := by
    intro φ
    set h : (β : Fin lay.nB) → (Fin (sr2lagOW lay β) → Fin (sr2lagRad lay)) → ℝ := fun β c =>
      if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
        ∏ q : Fin (lay.ty β).oM.length, ((2 : ℝ) ^ (-(uB β : ℝ))) ^
          srSiteExch ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
              (c ⟨0, sr2lsec_OW_pos lay β⟩).val q.val) 0)
            ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
              (c ⟨0, sr2lsec_OW_pos lay β⟩).val q.val) 0)
            (sr2ltfRel (sr2lagAff (c ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩).val)
              (sr2lsecEO φ τ β q)
              (sr2lagAff (c ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩).val))
      else
        ∏ q : Fin (lay.ty β).oM.length, ((2 : ℝ) ^ (-(uB β : ℝ))) ^
          srSiteExch ((lay.ty β).oM.getD (sr2lagPerm (lay.ty β).oM.length
              (c ⟨0, sr2lsec_OW_pos lay β⟩).val q.val) 0)
            ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lsecKR lay τ β) q) 0)
            (sr2ltfRel (sr2lagOOri φ β (sr2lsecKR lay τ β) q) (sr2lsecEO φ τ β q)
              (sr2lagAff (c ⟨q.val + 1, sr2lsec_OW_succ lay β q.isLt⟩).val)) with hh
    have hW : ∀ b : Fin (sr2lthkOff (sr2lagOW lay) lay.nB) → Fin (sr2lagRad lay),
        sr2lsecWO uB (sr2lsecSetO τ b φ) τ =
          ∏ β : Fin lay.nB, h β (fun j => b (sr2lthkE lay.nB (sr2lagOW lay) ⟨β, j⟩)) := by
      intro b
      unfold sr2lsecWO
      rw [← Fin.prod_univ_eq_prod_range (fun β => ((2 : ℝ) ^ (-(uB β : ℝ))) ^
        sr2lsecCO (sr2lsecSetO τ b φ) τ β)]
      refine Finset.prod_congr rfl fun β _ => ?_
      rw [hh]
      by_cases he : sr2lsecKR lay τ β = sr2lsecKD lay τ β
      · simp only [if_pos he]
        rw [sr2lsec_CO_set_joint hJ τ b φ β he, ← Finset.prod_pow_eq_pow_sum]
      · simp only [if_neg he]
        rw [sr2lsec_CO_set_sep hJ τ b φ β he, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl fun b _ => hW b, sr2lsec_sum_blocks lay.nB (sr2lagOW lay) h]
    have hpow : (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagOW lay) lay.nB) =
        ∏ β : Fin lay.nB, (sr2lagRad lay : ℝ) ^ (sr2lagOW lay β) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      exact (Fin.sum_univ_eq_sum_range (sr2lagOW lay) lay.nB).symm
    rw [hpow, ← Fin.prod_univ_eq_prod_range (fun β => sr2lsecPsi0 uB Y φ τ β),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun β _ => Finset.sum_nonneg fun _ _ => by
      simp only [hh]; split_ifs <;> exact Finset.prod_nonneg fun _ _ => by positivity) fun β _ => ?_
    unfold sr2lsecPsi0
    by_cases he : sr2lsecKR lay τ β = sr2lsecKD lay τ β
    · simp only [hh, if_pos he]
      exact sr2lsec_blk_joint_le (sr2lsec_OW_eq lay β) (sr2lsec_factO_dvd lay β.isLt)
        (sr2lsec_272_dvd lay) (hmsk β β.isLt) (huB β) (fun q => sr2lsecEO φ τ β q)
    · simp only [hh, if_neg he]
      refine sr2lsec_blk_sep_le (sr2lsec_OW_eq lay β) (sr2lsec_factO_dvd lay β.isLt)
        (sr2lsec_272_dvd lay) (hmsk β β.isLt) (huB β) (Y β) (hY β)
        (sr2ltfdPerm _ (sr2lagD φ (sr2lagOFix lay β (sr2lsecKR lay τ β)))) _ (fun q => ?_) _ _
      unfold sr2lagOSlot
      rw [sr2ltfd_perm_apply]
      rfl
  unfold sr2lsecMeanO
  rw [div_le_div_iff_of_pos_right (sr2lsec_card_pos lay)]
  have hRp : (0 : ℝ) < (sr2lagRad lay : ℝ) ^ (sr2lthkOff (sr2lagOW lay) lay.nB) := by
    have := sr2ltk_rad_pos lay; positivity
  refine le_of_mul_le_mul_right ?_ hRp
  rw [hsplit, Finset.sum_mul]
  exact Finset.sum_le_sum fun φ _ => by rw [mul_comm _ ((sr2lagRad lay : ℝ) ^ _)]; exact hφ φ

end FrameStep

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
# Affine section means: the omitted section, `P` mean (`ModSr2LayAffineKindMomSecOP`)

Prefix `sr2lsec`. With equal keys at block `β`, the omitted shift is the block's local shift
`eO_β = Sh_β(j_β, p_β)` (`sr2lsec_EO_eq_Sh`), where
* `j_β = sr2lsecJx φ τ β`: block `β`'s chunk of the mixed word `M(Δx, ΔSP)` (reads `T` only),
* `p_β = sr2lsecPx φ τ β = P_β w`: the pure matrix rows of block `β` at the argument
  `w = (Δx, Δk, Δlabel)` (`sr2lsecWv τ`).

For `w ≠ 0` the pure outputs are uniform and independent of `T` (`sr2lsec_P_mean`), so
(`sr2lsec_O_tuple_le`)

  `MeanO ≤ E_φ Π_β Psi_β(j_β φ)`,  `Psi_β(j) = κR = κD ? E_p G_β(Sh_β(j, p)) : SepB_β`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay}

/-! ## The shift as a local shift -/

/-- Spare-digit difference `ΔSP = SP(lsR) − SP(lsD)`. -/
def sr2lsecDSP (lay : Sr2lakLay) (τ : Sr2lagTb) : ℕ → ZMod 17 :=
  fun d => sr2lagSPd lay τ.lsR d - sr2lagSPd lay τ.lsD d

/-- Label-coordinate difference. -/
def sr2lsecDLC (lay : Sr2lakLay) (τ : Sr2lagTb) : ℕ → ZMod 17 :=
  fun c => sr2lagLabCoord lay τ.lsR τ.ltR c - sr2lagLabCoord lay τ.lsD τ.ltD c

/-- The `J` chunk of block `β`: `M(Δx, ΔSP)` restricted to the chunk. -/
def sr2lsecJx (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β : ℕ) : ℕ → ZMod 17 :=
  fun c => sr2lagJ φ (sr2lagVec lay.dX τ.dx) (sr2lsecDSP lay τ) β c

/-- The pure output of block `β`: `P_β (Δx, Δk, Δlabel)`. -/
def sr2lsecPx (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β : ℕ) : ℕ → ZMod 17 :=
  fun r => sr2lagPout φ (sr2lagVec lay.dX τ.dx) (sr2lagVec lay.dZ τ.dk) (sr2lsecDLC lay τ) β r

theorem sr2lsec_loc_lin (β q : ℕ) (f g h : ℕ → ZMod 17) :
    sr2lagLoc (lay := lay) β q f + sr2lagLoc (lay := lay) β q g - sr2lagLoc (lay := lay) β q h =
      sr2lagLoc (lay := lay) β q (fun c => f c + g c - h c) := by
  unfold sr2lagLoc
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => by ring

/-- **Equal keys: the omitted shift is the local shift of `(j, p)`.** -/
theorem sr2lsec_EO_eq_Sh (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β q : ℕ)
    (hq : q < (lay.ty β).oM.length) (heq : sr2lsecKR lay τ β = sr2lsecKD lay τ β) :
    sr2lsecEO φ τ β q = sr2lktSh (sr2ltkTab lay β) (fun c => sr2lsecJx φ τ β c.val)
      (fun r => sr2lsecPx φ τ β r.val) ⟨q, hq⟩ := by
  obtain ⟨hA, hT⟩ := sr2lsec_kap_eq lay _ _ _ _ β heq
  rw [← sr2ltk_loc_eq lay β q hq]
  unfold sr2lsecEO sr2lagVis sr2lagOH
  rw [sr2lsec_loc_lin]
  unfold sr2lagLoc
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := mem_range.mp hc
  unfold Sr2lakTy.nIn at hc'
  congr 1
  unfold sr2lagInp
  beta_reduce
  by_cases h1 : c < (lay.ty β).ap
  · simp only [h1, ↓reduceIte]
    rw [hA c h1]; ring
  by_cases h2 : c < (lay.ty β).ap + (lay.ty β).tp
  · simp only [h1, h2, ↓reduceIte]
    rw [hT (c - (lay.ty β).ap) (by omega)]; ring
  by_cases h3 : c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ
  · simp only [h1, h2, h3, ↓reduceIte]
    unfold sr2lsecJx sr2lagJ sr2lagM sr2lsecDSP
    split_ifs <;> simp <;> ring
  · simp only [h1, h2, h3, ↓reduceIte]
    unfold sr2lsecPx sr2lagPout sr2lsecDLC
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_sub,
      Finset.sum_sub_distrib]
    ring

/-! ## The pure argument -/

/-- The argument of `P` as a function of the column. -/
def sr2lsecWN (lay : Sr2lakLay) (τ : Sr2lagTb) (c : ℕ) : ZMod 17 :=
  if h : c < lay.dX then sr2lagVec lay.dX τ.dx ⟨c, h⟩
  else if h2 : c - lay.dX < lay.dZ then sr2lagVec lay.dZ τ.dk ⟨c - lay.dX, h2⟩
  else sr2lsecDLC lay τ (c - lay.dX - lay.dZ)

/-- The argument of `P` (length `dIn`). -/
def sr2lsecWv (lay : Sr2lakLay) (τ : Sr2lagTb) : Fin lay.dIn → ZMod 17 := fun c => sr2lsecWN lay τ c.val

theorem sr2lsec_Px_eq (φ : Sr2lakDig lay) (τ : Sr2lagTb) (β r : ℕ) :
    sr2lsecPx φ τ β r = ∑ c ∈ range lay.dIn, sr2lagP φ β r c * sr2lsecWN lay τ c := by
  have hd : lay.dIn = lay.dX + (lay.dZ + (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT))) := by
    unfold Sr2lakLay.dIn; ring
  rw [hd, Finset.sum_range_add, Finset.sum_range_add]
  unfold sr2lsecPx sr2lagPout
  rw [add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold sr2lsecWN; rw [dif_pos i.isLt]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold sr2lsecWN
    rw [dif_neg (by omega), dif_pos (by simp)]
    congr 2; exact Fin.ext (by simp)
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold sr2lsecWN
    rw [dif_neg (by omega), dif_neg (by simp), ← add_assoc]
    congr 2; omega

/-! ## The `P` digits -/

theorem sr2lsec_P_block_le (lay : Sr2lakLay) :
    sr2lagOffP lay + lay.RHO * lay.dIn ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT Sr2lakLay.RHO Sr2lakLay.tot; omega

/-- `J` reads only the `T` digits `[OffT, OffFF)`. -/
theorem sr2lsec_J_congrT (hJ : lay.JT ≤ lay.dX + lay.SP) {φ ψ : Sr2lakDig lay}
    (h : ∀ i, sr2lagOffT lay ≤ i → i < sr2lagOffFF lay → sr2lagD φ i = sr2lagD ψ i)
    (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17) {β c : ℕ} (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    sr2lagJ φ x b β c = sr2lagJ ψ x b β c := by
  unfold sr2lagJ sr2lagM
  split_ifs with hm
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold sr2lagT sr2lagF17
    have hlt : lay.off (·.nJ) β + c < lay.off (·.nJ) lay.nB :=
      sr2lthk_off_lt (fun i => (lay.ty i).nJ) hβ hc
    have hJ' : lay.off (·.nJ) lay.nB ≤ lay.dX + lay.SP := hJ
    have hd : lay.off (·.nJ) β + c - lay.dX + 1 ≤ lay.SP := by omega
    have h2 : (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i.val < lay.SP * lay.dX := by
      have := i.isLt
      calc (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i.val <
            (lay.off (·.nJ) β + c - lay.dX) * lay.dX + lay.dX := by omega
        _ = (lay.off (·.nJ) β + c - lay.dX + 1) * lay.dX := by ring
        _ ≤ lay.SP * lay.dX := Nat.mul_le_mul_right _ hd
    rw [h _ (by omega) (by unfold sr2lagOffFF; omega)]

/-- The pure matrix read from a block of `RHO · dIn` digits. -/
def sr2lsecPM (lay : Sr2lakLay) (v : Fin (lay.RHO * lay.dIn) → ZMod 17) :
    Fin lay.RHO → Fin lay.dIn → ZMod 17 := fun a c => v (finProdFinEquiv (a, c))

/-- After replacing the `P` digits by `b`, the pure outputs are `PM(b) w`. -/
theorem sr2lsec_Px_set (τ : Sr2lagTb) (b : Fin (lay.RHO * lay.dIn) → Fin (sr2lagRad lay))
    (φ : Sr2lakDig lay) (β : Fin lay.nB) (r : Fin (lay.ty β).rho) :
    sr2lsecPx (sr2lsecSet (sr2lagOffP lay) b φ : Sr2lakDig lay) τ β r =
      srMat17Hom (sr2lsecPM lay fun k => (((b k).val % 17 : ℕ) : ZMod 17)) (sr2lsecWv lay τ)
        (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩) := by
  rw [sr2lsec_Px_eq, srMat17Hom_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  unfold sr2lagP sr2lagF17 sr2lsecPM
  have hv : ((finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)) : ℕ) =
      (lay.off (·.rho) β + r) * lay.dIn + c := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, sr2lthkE_val]
    unfold sr2lthkNR sr2lthkOff Sr2lakLay.off
    ring
  have hlt := (finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)).isLt
  have hle := sr2lsec_P_block_le lay
  have hD : sr2lagD (sr2lsecSet (sr2lagOffP lay) b φ : Sr2lakDig lay)
      (sr2lagOffP lay + ((finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)) : ℕ)) =
      (b (finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c))).val :=
    sr2lsec_D_in b φ _ (by
      have h1 : ((finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)) : ℕ) <
          lay.RHO * lay.dIn := (finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)).isLt
      omega)
  rw [show sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + c =
      sr2lagOffP lay + ((finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, c)) : ℕ) by
    rw [hv]; ring]
  erw [hD]

theorem sr2lsec_Jx_set (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb)
    (b : Fin (lay.RHO * lay.dIn) → Fin (sr2lagRad lay)) (φ : Sr2lakDig lay) {β c : ℕ}
    (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    sr2lsecJx (sr2lsecSet (sr2lagOffP lay) b φ : Sr2lakDig lay) τ β c = sr2lsecJx φ τ β c := by
  unfold sr2lsecJx
  refine sr2lsec_J_congrT hJ (fun i hi _ => ?_) _ _ hβ hc
  refine sr2lsec_D_out b φ (Or.inr ?_)
  have : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := by
    unfold sr2lagOffT Sr2lakLay.RHO Sr2lakLay.tot; rfl
  omega

/-- **The `P` mean**: at `w ≠ 0` the pure outputs are uniform, independent over blocks and of
the `J` chunks. -/
theorem sr2lsec_P_mean (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) (hw : sr2lsecWv lay τ ≠ 0)
    (Φ : (β : Fin lay.nB) → (Fin (lay.ty β).nJ → ZMod 17) → (Fin (lay.ty β).rho → ZMod 17) → ℝ) :
    ∑ φ : Sr2lakDig lay, ∏ β : Fin lay.nB,
        Φ β (fun c => sr2lsecJx φ τ β c.val) (fun r => sr2lsecPx φ τ β r.val) =
      ∑ φ : Sr2lakDig lay, ∏ β : Fin lay.nB,
        (∑ p : Fin (lay.ty β).rho → ZMod 17, Φ β (fun c => sr2lsecJx φ τ β c.val) p) /
          (17 : ℝ) ^ (lay.ty β).rho := by
  have hRp : (0 : ℝ) < (sr2lagRad lay : ℝ) ^ (lay.RHO * lay.dIn) := by
    have := sr2ltk_rad_pos lay; positivity
  refine mul_right_cancel₀ hRp.ne' ?_
  rw [sr2lsec_split (sr2lagOffP lay) (sr2lsec_P_block_le lay), Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  -- the inner sum over the replaced `P` digits
  set H' : (Fin lay.RHO → ZMod 17) → ℝ := fun y => ∏ β : Fin lay.nB,
    Φ β (fun c => sr2lsecJx φ τ β c.val) (fun r => y (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩))
    with hH'
  have e1 : ∀ b : Fin (lay.RHO * lay.dIn) → Fin (sr2lagRad lay),
      ∏ β : Fin lay.nB, Φ β (fun c => sr2lsecJx (sr2lsecSet (sr2lagOffP lay) b φ : Sr2lakDig lay) τ β c.val)
        (fun r => sr2lsecPx (sr2lsecSet (sr2lagOffP lay) b φ : Sr2lakDig lay) τ β r.val) =
      H' (srMat17Hom (sr2lsecPM lay fun k => (((b k).val % 17 : ℕ) : ZMod 17)) (sr2lsecWv lay τ)) := by
    intro b
    refine Finset.prod_congr rfl fun β _ => ?_
    congr 1
    · funext c; exact sr2lsec_Jx_set hJ τ b φ β.isLt c.isLt
    · funext r; exact sr2lsec_Px_set τ b φ β r
  rw [Finset.sum_congr rfl fun b _ => e1 b]
  have hR0 : (0 : ℝ) < (sr2lagRad lay : ℝ) ^ (lay.RHO * lay.dIn) := hRp
  have hdm : ∑ b : Fin (lay.RHO * lay.dIn) → Fin (sr2lagRad lay),
      H' (srMat17Hom (sr2lsecPM lay fun k => (((b k).val % 17 : ℕ) : ZMod 17)) (sr2lsecWv lay τ)) =
      (∑ v : Fin (lay.RHO * lay.dIn) → ZMod 17, H' (srMat17Hom (sr2lsecPM lay v) (sr2lsecWv lay τ))) /
        (17 : ℝ) ^ (lay.RHO * lay.dIn) * (sr2lagRad lay : ℝ) ^ (lay.RHO * lay.dIn) := by
    have := sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay)
      (id : Fin (lay.RHO * lay.dIn) → Fin (lay.RHO * lay.dIn)) Function.injective_id
      (fun v => H' (srMat17Hom (sr2lsecPM lay v) (sr2lsecWv lay τ)))
    rw [div_eq_iff hR0.ne'] at this
    exact this
  have hfm : (∑ v : Fin (lay.RHO * lay.dIn) → ZMod 17, H' (srMat17Hom (sr2lsecPM lay v) (sr2lsecWv lay τ))) /
        (17 : ℝ) ^ (lay.RHO * lay.dIn) =
      (∑ M : Fin lay.RHO → Fin lay.dIn → ZMod 17, H' (srMat17Hom M (sr2lsecWv lay τ))) /
        (Fintype.card (Fin lay.RHO → Fin lay.dIn → ZMod 17) : ℝ) :=
    sr2ltk_flat_mean (m := lay.RHO) (d := lay.dIn) (fun M => H' (srMat17Hom M (sr2lsecWv lay τ)))
  have hmm : (∑ M : Fin lay.RHO → Fin lay.dIn → ZMod 17, H' (srMat17Hom M (sr2lsecWv lay τ))) /
        (Fintype.card (Fin lay.RHO → Fin lay.dIn → ZMod 17) : ℝ) =
      (∑ y : Fin lay.RHO → ZMod 17, H' y) / (17 : ℝ) ^ lay.RHO := by
    have h := sr2lkm_mat_mean_eq (m := lay.RHO) (sr2lsecWv lay τ) hw 0 H'
    simp only [Pi.zero_apply, add_zero] at h
    exact h
  have hsb := sr2lsec_sum_blocks lay.nB (sr2lthkNR lay)
    (fun β p => Φ β (fun c => sr2lsecJx φ τ β c.val) p)
  rw [hdm, hfm, hmm]
  have hsb' : ∑ y : Fin lay.RHO → ZMod 17, H' y =
      ∏ β : Fin lay.nB, ∑ p : Fin (lay.ty β).rho → ZMod 17, Φ β (fun c => sr2lsecJx φ τ β c.val) p :=
    hsb
  rw [hsb', sr2lthk_pow_RHO lay, Finset.prod_div_distrib]

/-! ## The per-tuple omitted bound -/

/-- **Per-block omitted factor** at a `J` chunk `j`: the pure-input mean of `G` for equal keys,
the separated bound otherwise. -/
noncomputable def sr2lsecPsi (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (τ : Sr2lagTb) (β : ℕ)
    (j : ℕ → ZMod 17) : ℝ :=
  if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
    (∑ p : Fin (lay.ty β).rho → ZMod 17, ((sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β)
      (sr2lktSh (sr2ltkTab lay β) (fun c => j c.val) p) : ℚ) : ℝ)) / (17 : ℝ) ^ (lay.ty β).rho
  else sr2lsecSepB (lay.ty β).oM (uB β) (Y β)

/-- **The omitted section per tuple** (`w ≠ 0`). -/
theorem sr2lsec_O_tuple_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) (hw : sr2lsecWv lay τ ≠ 0) :
    sr2lsecMeanO lay uB τ ≤
      (∑ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β (sr2lsecJx φ τ β)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) := by
  refine (sr2lsec_O_frame_le uB huB Y hY hmsk hJ τ).trans (le_of_eq ?_)
  congr 1
  set Φ : (β : Fin lay.nB) → (Fin (lay.ty β).nJ → ZMod 17) → (Fin (lay.ty β).rho → ZMod 17) → ℝ :=
    fun β j p => if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
      ((sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β) (sr2lktSh (sr2ltkTab lay β) j p) : ℚ) : ℝ)
    else sr2lsecSepB (lay.ty β).oM (uB β) (Y β) with hΦ
  have e0 : ∀ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, sr2lsecPsi0 uB Y φ τ β =
      ∏ β : Fin lay.nB, Φ β (fun c => sr2lsecJx φ τ β c.val) (fun r => sr2lsecPx φ τ β r.val) := by
    intro φ
    rw [← Fin.prod_univ_eq_prod_range (fun β => sr2lsecPsi0 uB Y φ τ β)]
    refine Finset.prod_congr rfl fun β _ => ?_
    unfold sr2lsecPsi0
    rw [hΦ]
    by_cases he : sr2lsecKR lay τ β = sr2lsecKD lay τ β
    · simp only [if_pos he]
      congr 2
      funext q
      exact sr2lsec_EO_eq_Sh φ τ β q.val q.isLt he
    · simp only [if_neg he]
  have e1 : ∀ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β (sr2lsecJx φ τ β) =
      ∏ β : Fin lay.nB, (∑ p : Fin (lay.ty β).rho → ZMod 17, Φ β (fun c => sr2lsecJx φ τ β c.val) p) /
        (17 : ℝ) ^ (lay.ty β).rho := by
    intro φ
    rw [← Fin.prod_univ_eq_prod_range (fun β => sr2lsecPsi (lay := lay) uB Y τ β (sr2lsecJx φ τ β))]
    refine Finset.prod_congr rfl fun β _ => ?_
    unfold sr2lsecPsi
    rw [hΦ]
    by_cases he : sr2lsecKR lay τ β = sr2lsecKD lay τ β
    · simp only [if_pos he]
      rfl
    · simp only [if_neg he]
      rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
  simp_rw [e0, e1]
  exact sr2lsec_P_mean hJ τ hw Φ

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
# Affine section means: independence of the two sections (`ModSr2LayAffineKindMomSecInd`)

Prefix `sr2lsec`. The tuple weight `W = Π_β (2^{-uB β})^{cF_β + cO_β} = WF · WO`
(`sr2lsec_W_eq`). The fixed weight reads only the digits below `OffP` and the fixed frames
`[OffFF, OffOF)`; the omitted weight reads only `[OffP, OffFF)` and the omitted frames
`[OffOF, ND)`. Hence (`sr2lsec_mean_eq`) `Mean = MeanF · MeanO`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay}

/-- **Tuple weight** with per-block powers. -/
noncomputable def sr2lsecW (uB : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : ℝ :=
  ∏ β ∈ range lay.nB, ((2 : ℝ) ^ (-(uB β : ℝ))) ^ (sr2lsecCF φ τ β + sr2lsecCO φ τ β)

variable (lay) in
/-- **Tuple mean** over uniform digits. -/
noncomputable def sr2lsecMean (uB : ℕ → ℚ) (τ : Sr2lagTb) : ℝ :=
  (∑ φ : Sr2lakDig lay, sr2lsecW uB φ τ) / (Fintype.card (Sr2lakDig lay) : ℝ)

theorem sr2lsec_W_eq (uB : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    sr2lsecW uB φ τ = sr2lsecWF uB φ τ * sr2lsecWO uB φ τ := by
  unfold sr2lsecW sr2lsecWF sr2lsecWO
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun β _ => pow_add _ _ _

/-- Agreement of digit vectors on a set of indices, read through `sr2lagD`. -/
theorem sr2lsec_D_of_agree {P : ℕ → Prop} {φ ψ : Sr2lakDig lay}
    (h : ∀ i : Fin (sr2lagND lay), P i.val → φ i = ψ i) {n : ℕ} (hn : P n) :
    sr2lagD φ n = sr2lagD ψ n := by
  unfold sr2lagD
  split_ifs with hi
  · rw [h ⟨n, hi⟩ hn]
  · rfl

/-- The omitted weight reads only `[OffP, OffFF)` and `[OffOF, ND)`. -/
theorem sr2lsec_WO_congr (hJ : lay.JT ≤ lay.dX + lay.SP) (uB : ℕ → ℚ) (τ : Sr2lagTb)
    {φ ψ : Sr2lakDig lay}
    (h : ∀ n, (sr2lagOffP lay ≤ n ∧ n < sr2lagOffFF lay) ∨ sr2lagOffOF lay ≤ n →
      sr2lagD φ n = sr2lagD ψ n) :
    sr2lsecWO uB φ τ = sr2lsecWO uB ψ τ := by
  unfold sr2lsecWO
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hβ' := mem_range.mp hβ
  refine congrArg _ ?_
  unfold sr2lsecCO
  refine Finset.sum_congr rfl fun q _ => ?_
  have hAg : sr2lsecAgPT φ ψ := fun i h1 h2 => h i (Or.inl ⟨h1, h2⟩)
  have hS : ∀ κ, sr2lagOSlot φ β κ q = sr2lagOSlot ψ β κ q := by
    intro κ; unfold sr2lagOSlot
    have := sr2lsec_OFix_ge lay β κ 0
    rw [h (sr2lagOFix lay β κ) (Or.inr (by omega))]
  have hO : ∀ κ, sr2lagOOri φ β κ q = sr2lagOOri ψ β κ q := by
    intro κ; unfold sr2lagOOri
    have := sr2lsec_OFix_ge lay β κ (1 + q)
    rw [h (sr2lagOFix lay β κ + 1 + q) (Or.inr (by omega))]
  rw [hS, hS, hO, hO, sr2lsec_EO_congr hJ hAg τ hβ']

theorem sr2lsec_FFix_lt_OF (lay : Sr2lakLay) {ls β j : ℕ} (hls : ls < lay.labS) (hβ : β < lay.nB)
    (hj : j < sr2lagFW lay β) :
    sr2lagOffFF lay ≤ sr2lagFFix lay ls β + j ∧ sr2lagFFix lay ls β + j < sr2lagOffOF lay := by
  rw [sr2lsec_FFix_eq]
  have hx := sr2lthk_off_lt (sr2lagFW lay) hβ hj
  have hF : sr2lthkOff (sr2lagFW lay) lay.nB = sr2lagFFW lay := rfl
  rw [hF] at hx
  have h := Nat.mul_le_mul_right (sr2lagFFW lay) (show ls + 1 ≤ lay.labS by omega)
  rw [add_mul, one_mul] at h
  unfold sr2lsecLoF sr2lagOffOF
  constructor <;> omega

/-- The fixed weight reads only `[0, OffP)` and `[OffFF, OffOF)`. -/
theorem sr2lsec_WF_congr (uB : ℕ → ℚ) (τ : Sr2lagTb) (hD : τ.lsD < lay.labS)
    (hR : τ.lsR < lay.labS) {φ ψ : Sr2lakDig lay}
    (h : ∀ n, n < sr2lagOffP lay ∨ (sr2lagOffFF lay ≤ n ∧ n < sr2lagOffOF lay) →
      sr2lagD φ n = sr2lagD ψ n) :
    sr2lsecWF uB φ τ = sr2lsecWF uB ψ τ := by
  unfold sr2lsecWF
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hβ' := mem_range.mp hβ
  refine congrArg _ ?_
  unfold sr2lsecCF
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q < (lay.ty β).fM.length := mem_range.mp hq
  have hS : ∀ ls, ls < lay.labS → sr2lagFSlot φ ls β q = sr2lagFSlot ψ ls β q := by
    intro ls hls; unfold sr2lagFSlot
    have := sr2lsec_FFix_lt_OF lay hls hβ' (sr2lsec_FW_pos lay β)
    rw [h (sr2lagFFix lay ls β) (Or.inr (by omega))]
  have hO : ∀ ls, ls < lay.labS → sr2lagFOri φ ls β q = sr2lagFOri ψ ls β q := by
    intro ls hls; unfold sr2lagFOri
    have := sr2lsec_FFix_lt_OF lay hls hβ' (sr2lsec_FW_succ lay β hq')
    rw [h (sr2lagFFix lay ls β + 1 + q) (Or.inr (by constructor <;> omega))]
  have hE : sr2ltbrE φ τ β q = sr2ltbrE ψ τ β q := by
    unfold sr2ltbrE sr2lagE sr2lagF17
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : lay.off (·.nF) β + q < lay.mF := sr2lthk_off_lt (fun i => (lay.ty i).nF) hβ' hq'
    have hlt : (lay.off (·.nF) β + q) * lay.dX + i.val < lay.mF * lay.dX := by
      have := i.isLt
      calc (lay.off (·.nF) β + q) * lay.dX + i.val < (lay.off (·.nF) β + q) * lay.dX + lay.dX := by
            omega
        _ = (lay.off (·.nF) β + q + 1) * lay.dX := by ring
        _ ≤ lay.mF * lay.dX := Nat.mul_le_mul_right _ hs
    have hP : sr2lagOffP lay = lay.mF * lay.dX := rfl
    rw [h ((lay.off (·.nF) β + q) * lay.dX + i.val) (Or.inl (by omega))]
  rw [hS _ hD, hS _ hR, hO _ hD, hO _ hR, hE]

/-- **The two sections are independent**: `Mean = MeanF · MeanO`. -/
theorem sr2lsec_mean_eq (hJ : lay.JT ≤ lay.dX + lay.SP) (uB : ℕ → ℚ) (τ : Sr2lagTb)
    (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS) :
    sr2lsecMean lay uB τ = sr2lsecMeanF lay uB τ * sr2lsecMeanO lay uB τ := by
  set p : Fin (sr2lagND lay) → Prop := fun i =>
    (sr2lagOffP lay ≤ i.val ∧ i.val < sr2lagOffFF lay) ∨ sr2lagOffOF lay ≤ i.val with hp
  have hPF : sr2lagOffP lay ≤ sr2lagOffFF lay := by unfold sr2lagOffFF sr2lagOffT; omega
  have hFO : sr2lagOffFF lay ≤ sr2lagOffOF lay := by unfold sr2lagOffOF; omega
  have hind := sr2lsec_indep p (fun φ => sr2lsecWO uB φ τ) (fun φ => sr2lsecWF uB φ τ)
    (fun φ ψ hφψ => sr2lsec_WO_congr hJ uB τ fun n hn =>
      sr2lsec_D_of_agree (P := fun n => (sr2lagOffP lay ≤ n ∧ n < sr2lagOffFF lay) ∨
        sr2lagOffOF lay ≤ n) (fun i hi => hφψ i hi) hn)
    (fun φ ψ hφψ => sr2lsec_WF_congr uB τ hD hR fun n hn =>
      sr2lsec_D_of_agree (P := fun n => n < sr2lagOffP lay ∨
        (sr2lagOffFF lay ≤ n ∧ n < sr2lagOffOF lay)) (fun i hi => hφψ i (by
          simp only [hp]; omega)) hn)
  unfold sr2lsecMean sr2lsecMeanF sr2lsecMeanO
  have hc := sr2lsec_card_pos lay
  simp_rw [sr2lsec_W_eq]
  rw [div_mul_div_comm, eq_div_iff (by positivity), mul_comm (∑ φ, sr2lsecWF uB φ τ), ← hind]
  have : ∑ φ : Sr2lakDig lay, sr2lsecWF uB φ τ * sr2lsecWO uB φ τ =
      ∑ φ : Sr2lakDig lay, sr2lsecWO uB φ τ * sr2lsecWF uB φ τ :=
    Finset.sum_congr rfl fun φ _ => mul_comm _ _
  rw [this]
  field_simp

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
# Affine section means: pure tuples and the nonzero `P` argument (`ModSr2LayAffineKindMomSecPure`)

Prefix `sr2lsec`.
* `sr2lsec_Wv_ne_zero_*`: the `P` argument `w = (Δx, Δk, Δlabel)` is nonzero for every valid
  tuple with labels in range: `Δx ≠ 0`, or `Δk ≠ 0`, or different target labels, or different
  source labels.
* `sr2lsec_O_pure_le` (**pure tuples**, `lsD = lsR`, `Δx = 0`): under the pure selection of
  every block, `MeanO ≤ Π_β (κR = κD ? C_β Π θJ + 17^{-ρ_β} : SepB_β)`. The fixed section of a
  pure tuple is `1` (`sr2lsec_F_pure_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay}

/-! ## Nonnegativity -/

theorem sr2lsec_Th_nonneg (u : ℚ) (i j : ℕ) : 0 ≤ sr2lsecTh u i j := by
  unfold sr2lsecTh; have := srScale_pos; positivity

theorem sr2lsec_sepB_nonneg (L : List ℕ) (u : ℚ) (Y : ℕ → ℝ) (hY : ∀ j, 0 < Y j) :
    0 ≤ sr2lsecSepB L u Y := by
  unfold sr2lsecSepB
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (sr2lsec_Th_nonneg _ _ _) (by positivity))
      (hY j).le) (hY i).le) _)

theorem sr2lsec_msk_lt (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) {β : ℕ}
    (hβ : β < lay.nB) (q : Fin (sr2ltkTab lay β).nO) : sr2lktMsk (sr2ltkTab lay β) q < 2 ^ 17 := by
  have hq : q.val < (lay.ty β).oM.length := q.isLt
  unfold sr2lktMsk
  exact hmsk β hβ _ (by
    show (lay.ty β).oM.getD q.val 0 ∈ (lay.ty β).oM
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _)

theorem sr2lsec_Psi_nonneg (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (τ : Sr2lagTb)
    {β : ℕ} (hβ : β < lay.nB) (j : ℕ → ZMod 17) : 0 ≤ sr2lsecPsi (lay := lay) uB Y τ β j := by
  unfold sr2lsecPsi
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun p _ => Rat.cast_nonneg.mpr
      (sr2lkt_G_nonneg _ (sr2lsec_msk_lt hmsk hβ) (huB β) _)) (by positivity)
  · exact sr2lsec_sepB_nonneg _ _ _ (hY β)

/-- A digit-mean bounded pointwise. -/
theorem sr2lsec_avg_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (B : ℝ) (hc : (0 : ℝ) < Fintype.card Ω)
    (h : ∀ φ, f φ ≤ B) : (∑ φ, f φ) / (Fintype.card Ω : ℝ) ≤ B := by
  rw [div_le_iff₀ hc]
  calc ∑ φ, f φ ≤ ∑ _φ : Ω, B := Finset.sum_le_sum fun φ _ => h φ
    _ = B * Fintype.card Ω := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-! ## Pure tuples -/

theorem sr2lsec_Jx_zero (φ : Sr2lakDig lay) (τ : Sr2lagTb) (hs : τ.lsD = τ.lsR)
    (hx : sr2lagVec lay.dX τ.dx = 0) (β : ℕ) : sr2lsecJx φ τ β = fun _ => 0 := by
  funext c
  unfold sr2lsecJx sr2lagJ sr2lagM sr2lsecDSP
  rw [hx, hs]
  split_ifs <;> simp

/-- The fixed weight of a pure tuple is `1`. -/
theorem sr2lsec_F_pure_eq (uB : ℕ → ℚ) (τ : Sr2lagTb) (hs : τ.lsD = τ.lsR)
    (hx : sr2lagVec lay.dX τ.dx = 0) : sr2lsecMeanF lay uB τ = 1 := by
  unfold sr2lsecMeanF sr2lsecWF
  simp_rw [sr2lsec_CF_zero _ τ hs hx, pow_zero, prod_const_one, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self (sr2lsec_card_pos lay).ne'

/-- **Pure block bound**: `C Π θJ + 17^{-ρ}` for equal keys, `SepB` otherwise. -/
noncomputable def sr2lsecPureB (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (τ : Sr2lagTb) (β : ℕ) : ℝ :=
  if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
    ((C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) + 1 / 17 ^ (lay.ty β).rho : ℚ) : ℝ)
  else sr2lsecSepB (lay.ty β).oM (uB β) (Y β)

/-- **Omitted section, pure tuples.** -/
theorem sr2lsec_O_pure_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) (hs : τ.lsD = τ.lsR)
    (hx : sr2lagVec lay.dX τ.dx = 0) (hw : sr2lsecWv lay τ ≠ 0) (C : ℕ → ℚ)
    (hC : ∀ β < lay.nB, sr2lktSelPure (C β) (sr2ltkTab lay β) (uB β)) :
    sr2lsecMeanO lay uB τ ≤ ∏ β ∈ range lay.nB, sr2lsecPureB (lay := lay) uB Y C τ β := by
  refine (sr2lsec_O_tuple_le uB huB Y hY hmsk hJ τ hw).trans
    (sr2lsec_avg_le _ _ (sr2lsec_card_pos lay) fun φ => ?_)
  refine Finset.prod_le_prod (fun β hβ => sr2lsec_Psi_nonneg uB huB Y hY hmsk τ (mem_range.mp hβ) _)
    fun β hβ => ?_
  rw [sr2lsec_Jx_zero φ τ hs hx β]
  unfold sr2lsecPsi sr2lsecPureB
  split_ifs
  · have h := sr2lkt_pure_mean_le (hC β (mem_range.mp hβ))
    calc (∑ p : Fin (lay.ty β).rho → ZMod 17, ((sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β)
            (sr2lktSh (sr2ltkTab lay β) (fun c => (fun _ => (0 : ZMod 17)) c.val) p) : ℚ) : ℝ)) /
          (17 : ℝ) ^ (lay.ty β).rho =
        (((∑ p : Fin (sr2ltkTab lay β).rho → ZMod 17, sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β)
            (sr2lktSh (sr2ltkTab lay β) 0 p)) / 17 ^ (sr2ltkTab lay β).rho : ℚ) : ℝ) := by
          push_cast; rfl
      _ ≤ _ := by exact_mod_cast h
  · exact le_rfl

/-! ## The `P` argument is nonzero -/

theorem sr2lsec_Wv_ne_zero_dx (τ : Sr2lagTb) (hx : sr2lagVec lay.dX τ.dx ≠ 0) :
    sr2lsecWv lay τ ≠ 0 := by
  intro h
  apply hx
  funext i
  have := congrFun h ⟨i.val, by unfold Sr2lakLay.dIn; omega⟩
  simp only [sr2lsecWv, sr2lsecWN, dif_pos i.isLt, Pi.zero_apply] at this
  exact this

theorem sr2lsec_Wv_ne_zero_dk (τ : Sr2lagTb) (hk : sr2lagVec lay.dZ τ.dk ≠ 0) :
    sr2lsecWv lay τ ≠ 0 := by
  intro h
  apply hk
  funext i
  have := congrFun h ⟨lay.dX + i.val, by have := i.isLt; unfold Sr2lakLay.dIn; omega⟩
  simp only [sr2lsecWv, sr2lsecWN, Pi.zero_apply] at this
  rw [dif_neg (by omega), dif_pos (by simp)] at this
  rw [Pi.zero_apply, ← this]
  exact congrArg _ (Fin.ext (by simp))

theorem sr2lsec_Wv_ne_zero_lc (τ : Sr2lagTb) {c : ℕ}
    (hc : c < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)) (hne : sr2lsecDLC lay τ c ≠ 0) :
    sr2lsecWv lay τ ≠ 0 := by
  intro h
  apply hne
  have := congrFun h ⟨lay.dX + lay.dZ + c, by unfold Sr2lakLay.dIn; omega⟩
  simp only [sr2lsecWv, sr2lsecWN, Pi.zero_apply] at this
  rw [dif_neg (by omega), dif_neg (by omega)] at this
  rw [← this]
  congr 1; omega

/-- A base-17 code with all digits zero is zero. -/
theorem sr2lsec_code_zero (d c : ℕ) (hc : c < 17 ^ d) (h : ∀ i < d, c / 17 ^ i % 17 = 0) : c = 0 := by
  induction d generalizing c with
  | zero => simpa using hc
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : c / 17 = 0 := ih (c / 17) (by rw [pow_succ] at hc; omega) fun i hi => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i + 1) (by omega)
    omega

theorem sr2lsec_vec_ne_zero {d c : ℕ} (hc : c < 17 ^ d) (hne : c ≠ 0) : sr2lagVec d c ≠ 0 := by
  intro h
  apply hne
  refine sr2lsec_code_zero d c hc fun i hi => ?_
  have := congrFun h ⟨i, hi⟩
  simp only [sr2lagVec, Pi.zero_apply] at this
  have h17 := (ZMod.natCast_eq_zero_iff (c / 17 ^ i % 17) 17).mp this
  have hl : c / 17 ^ i % 17 < 17 := Nat.mod_lt _ (by norm_num)
  exact Nat.eq_zero_of_dvd_of_lt h17 hl

/-- Bits of two numbers below `2^n` that agree below `n`: the numbers agree. -/
theorem sr2lsec_eq_of_bits {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ i < n, x.testBit i = y.testBit i) : x = y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases Nat.lt_or_ge i n with hi | hi
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hi))]

theorem sr2lsec_bit_diff {a b : Bool} (h : ((if a then 1 else 0 : ZMod 17) - if b then 1 else 0) = 0) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Different target labels have a nonzero label-coordinate difference. -/
theorem sr2lsec_DLC_tgt (τ : Sr2lagTb) (hD : τ.ltD < lay.labT) (hR : τ.ltR < lay.labT)
    (hne : τ.ltD ≠ τ.ltR) :
    ∃ c < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT), sr2lsecDLC lay τ c ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hne
  have hRT : ∀ i < lay.RT, sr2lagRTb lay τ.ltR i = sr2lagRTb lay τ.ltD i := by
    intro i hi
    have := hall (lay.AP + lay.SP + lay.RL + lay.TP + i) (by omega)
    unfold sr2lsecDLC sr2lagLabCoord at this
    simp only [show ¬ (lay.AP + lay.SP + lay.RL + lay.TP + i < lay.AP) by omega,
      show ¬ (lay.AP + lay.SP + lay.RL + lay.TP + i < lay.AP + lay.SP) by omega,
      show ¬ (lay.AP + lay.SP + lay.RL + lay.TP + i < lay.AP + lay.SP + lay.RL) by omega,
      show ¬ (lay.AP + lay.SP + lay.RL + lay.TP + i < lay.AP + lay.SP + lay.RL + lay.TP) by omega,
      ↓reduceIte, show lay.AP + lay.SP + lay.RL + lay.TP + i - lay.AP - lay.SP - lay.RL - lay.TP = i by
        omega] at this
    exact sr2lsec_bit_diff this
  have hTP : ∀ i < lay.TP, sr2lagTPb lay τ.ltR i = sr2lagTPb lay τ.ltD i := by
    intro i hi
    have := hall (lay.AP + lay.SP + lay.RL + i) (by omega)
    unfold sr2lsecDLC sr2lagLabCoord at this
    simp only [show ¬ (lay.AP + lay.SP + lay.RL + i < lay.AP) by omega,
      show ¬ (lay.AP + lay.SP + lay.RL + i < lay.AP + lay.SP) by omega,
      show ¬ (lay.AP + lay.SP + lay.RL + i < lay.AP + lay.SP + lay.RL) by omega,
      show (lay.AP + lay.SP + lay.RL + i < lay.AP + lay.SP + lay.RL + lay.TP) by omega,
      ↓reduceIte, show lay.AP + lay.SP + lay.RL + i - lay.AP - lay.SP - lay.RL = i by omega] at this
    exact sr2lsec_bit_diff this
  unfold sr2lagRTb at hRT
  unfold sr2lagTPb at hTP
  have hT : lay.labT = 2 ^ lay.TP * 2 ^ lay.RT := rfl
  have hmod := sr2lsec_eq_of_bits (Nat.mod_lt τ.ltR (by positivity : 0 < 2 ^ lay.RT))
    (Nat.mod_lt τ.ltD (by positivity)) hRT
  have hdiv := sr2lsec_eq_of_bits (n := lay.TP) (x := τ.ltR / 2 ^ lay.RT) (y := τ.ltD / 2 ^ lay.RT)
    (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hT]; exact hR))
    (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hT]; exact hD)) hTP
  have e1 := Nat.div_add_mod τ.ltR (2 ^ lay.RT)
  have e2 := Nat.div_add_mod τ.ltD (2 ^ lay.RT)
  rw [hmod, hdiv] at e1
  omega

/-- A pure-class tuple (`lsD = lsR`, `Δx = 0`, valid, labels and `Δk` in range) has `w ≠ 0`. -/
theorem sr2lsec_Wv_ne_zero_pure (τ : Sr2lagTb) (hok : sr2lagTbOK τ = true) (hs : τ.lsD = τ.lsR)
    (hx0 : τ.dx = 0) (hD : τ.ltD < lay.labT) (hR : τ.ltR < lay.labT) (hk : τ.dk < 17 ^ lay.dZ) :
    sr2lsecWv lay τ ≠ 0 := by
  unfold sr2lagTbOK at hok
  by_cases ht : τ.ltD = τ.ltR
  · have hk0 : τ.dk ≠ 0 := by
      intro h0
      simp [hs, ht, hx0, h0] at hok
    exact sr2lsec_Wv_ne_zero_dk τ (sr2lsec_vec_ne_zero hk hk0)
  · obtain ⟨c, hc, hne⟩ := sr2lsec_DLC_tgt τ hD hR ht
    exact sr2lsec_Wv_ne_zero_lc τ hc hne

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
# Affine section means: the main class (`ModSr2LayAffineKindMomSecMain`)

Prefix `sr2lsec`. The mixed word of a tuple is `M(Δx, ΔSP) = (Δx, ΔSP + T Δx)`, read
through `sr2lsecMw x y` (`= x` on `[0, dX)`, `= y` on `[dX, dX+SP)`).
* `sr2lsec_Jx_eq`: `J_β(φ) = Mw(Δx, T Δx + ΔSP)` on block `β`'s chunk.
* `sr2lsec_T_mean` (`Δx ≠ 0`): the `T` tail is uniform, so the digit mean of any function of the
  `J` chunks is the mean over a free tail `y`.
* `sr2lsec_O_main_le` (`Δx ≠ 0`, `w ≠ 0`): `MeanO ≤ 17^{-SP} Σ_y Π_β Psi_β(Mw(Δx, y))`.
* `sr2lsec_O_zero_le` (`Δx = 0`, `w ≠ 0`): `MeanO ≤ Π_β Psi_β(Mw(0, ΔSP))`.
* `sr2lsec_Mw_sum`: `Σ_{x,y} Π_β Ψ_β(Mw(x,y)) = 17^{dX+SP-JT} Π_β Σ_j Ψ_β(j)`.
* `sr2lsec_O_class_le` (**main class**, vector form): summing the per-tuple bounds over all
  `(Δx, ΔSP)` gives `≤ 17^{dX+SP} Π_β MainB_β`, with `MainB_β = C_β Π θJ + 17^{-(ρ+nJ)}` for equal
  keys and `SepB_β` otherwise.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay}

/-! ## The `T` digits -/

theorem sr2lsec_offT_le (lay : Sr2lakLay) : sr2lagOffT lay + lay.SP * lay.dX ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF
  omega

/-- The `T` digit indices. -/
def sr2lsecIT (lay : Sr2lakLay) : Fin (lay.SP * lay.dX) → Fin (sr2lagND lay) :=
  fun k => ⟨sr2lagOffT lay + k.val, by have := k.2; have := sr2lsec_offT_le lay; omega⟩

theorem sr2lsecIT_inj (lay : Sr2lakLay) : Function.Injective (sr2lsecIT lay) := by
  intro a b h
  simp only [sr2lsecIT, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

/-- The `T` matrix decoded from a flat vector. -/
def sr2lsecTM (lay : Sr2lakLay) (v : Fin (lay.SP * lay.dX) → ZMod 17) :
    Fin lay.SP → Fin lay.dX → ZMod 17 := fun s i => v (finProdFinEquiv (s, i))

theorem sr2lsec_T_eq (φ : Sr2lakDig lay) (s : Fin lay.SP) (i : Fin lay.dX) :
    sr2lagT φ s.val i.val =
      sr2lsecTM lay (fun k => (((φ (sr2lsecIT lay k)).val % 17 : ℕ) : ZMod 17)) s i := by
  have hlt : s.val * lay.dX + i.val < lay.SP * lay.dX := by
    have := s.2; have := i.2
    calc s.val * lay.dX + i.val < s.val * lay.dX + lay.dX := by omega
      _ = (s.val + 1) * lay.dX := by ring
      _ ≤ lay.SP * lay.dX := Nat.mul_le_mul_right _ (by omega)
  have hidx : ((finProdFinEquiv (s, i)) : ℕ) = s.val * lay.dX + i.val := by
    simp [finProdFinEquiv]; ring
  have hT := sr2lsec_offT_le lay
  unfold sr2lsecTM sr2lagT sr2lagF17 sr2lagD
  rw [dif_pos (by omega)]
  congr 3
  exact Fin.ext (by simp only [sr2lsecIT, hidx]; ring)

/-- The mixed word with tail `y`. -/
def sr2lsecMw (lay : Sr2lakLay) (x : Fin lay.dX → ZMod 17) (y : Fin lay.SP → ZMod 17) (m : ℕ) :
    ZMod 17 :=
  if h : m < lay.dX then x ⟨m, h⟩ else if h2 : m - lay.dX < lay.SP then y ⟨m - lay.dX, h2⟩ else 0

theorem sr2lsec_chunk_lt (lay : Sr2lakLay) {β c : ℕ} (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    lay.off (·.nJ) β + c < lay.JT :=
  sr2lthk_off_lt (fun i => (lay.ty i).nJ) hβ hc

/-- **The `J` chunk** is the mixed word `(Δx, T Δx + ΔSP)`. -/
theorem sr2lsec_Jx_eq (hJ : lay.JT ≤ lay.dX + lay.SP) (φ : Sr2lakDig lay) (τ : Sr2lagTb) {β c : ℕ}
    (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    sr2lsecJx φ τ β c = sr2lsecMw lay (sr2lagVec lay.dX τ.dx)
      (fun s => srMat17Hom (sr2lsecTM lay fun k => (((φ (sr2lsecIT lay k)).val % 17 : ℕ) : ZMod 17))
        (sr2lagVec lay.dX τ.dx) s + sr2lsecDSP lay τ s.val) (lay.off (·.nJ) β + c) := by
  have hm := sr2lsec_chunk_lt lay hβ hc
  unfold sr2lsecJx sr2lagJ sr2lagM sr2lsecMw
  split_ifs with h1 h2
  · rfl
  · rw [add_comm, srMat17Hom_apply]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (· * _) (sr2lsec_T_eq φ ⟨_, h2⟩ i)
  · exfalso; omega

/-- At `Δx = 0` the `J` chunk is `(0, ΔSP)`. -/
theorem sr2lsec_Jx_eq0 (hJ : lay.JT ≤ lay.dX + lay.SP) (φ : Sr2lakDig lay) (τ : Sr2lagTb)
    (hx : sr2lagVec lay.dX τ.dx = 0) {β c : ℕ} (hβ : β < lay.nB) (hc : c < (lay.ty β).nJ) :
    sr2lsecJx φ τ β c = sr2lsecMw lay 0 (fun s => sr2lsecDSP lay τ s.val) (lay.off (·.nJ) β + c) := by
  rw [sr2lsec_Jx_eq hJ φ τ hβ hc, hx]
  simp only [map_zero, Pi.zero_apply, zero_add]

/-- **The `T` mean** (`Δx ≠ 0`). -/
theorem sr2lsec_T_mean (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb)
    (hx : sr2lagVec lay.dX τ.dx ≠ 0) (Ψ : ℕ → (ℕ → ZMod 17) → ℝ)
    (hΨ : ∀ β < lay.nB, ∀ j j' : ℕ → ZMod 17, (∀ c < (lay.ty β).nJ, j c = j' c) → Ψ β j = Ψ β j') :
    (∑ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, Ψ β (sr2lsecJx φ τ β)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) =
      (∑ y : Fin lay.SP → ZMod 17, ∏ β ∈ range lay.nB,
        Ψ β (fun c => sr2lsecMw lay (sr2lagVec lay.dX τ.dx) y (lay.off (·.nJ) β + c))) /
        (17 : ℝ) ^ lay.SP := by
  set x := sr2lagVec lay.dX τ.dx with hxdef
  set H' : (Fin lay.SP → ZMod 17) → ℝ := fun y => ∏ β ∈ range lay.nB,
    Ψ β (fun c => sr2lsecMw lay x y (lay.off (·.nJ) β + c)) with hH'
  have e1 : ∀ φ : Sr2lakDig lay, ∏ β ∈ range lay.nB, Ψ β (sr2lsecJx φ τ β) =
      (fun v => H' (fun s => srMat17Hom (sr2lsecTM lay v) x s + sr2lsecDSP lay τ s.val))
        (fun k => (((φ (sr2lsecIT lay k)).val % 17 : ℕ) : ZMod 17)) := by
    intro φ
    refine Finset.prod_congr rfl fun β hβ => hΨ β (mem_range.mp hβ) _ _ fun c hc => ?_
    exact sr2lsec_Jx_eq hJ φ τ (mem_range.mp hβ) hc
  simp_rw [e1]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) (sr2lsecIT lay)
    (sr2lsecIT_inj lay) (fun v => H' (fun s => srMat17Hom (sr2lsecTM lay v) x s + sr2lsecDSP lay τ s.val))]
  unfold sr2lsecTM
  rw [sr2ltk_flat_mean (m := lay.SP) (d := lay.dX)
    (fun M => H' (fun s => srMat17Hom M x s + sr2lsecDSP lay τ s.val))]
  exact sr2lkm_mat_mean_eq (m := lay.SP) x hx (fun s => sr2lsecDSP lay τ s.val) H'

/-! ## Per-tuple omitted bounds through the mixed word -/

theorem sr2lsec_Psi_congr (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (τ : Sr2lagTb) {β : ℕ}
    (j j' : ℕ → ZMod 17) (h : ∀ c < (lay.ty β).nJ, j c = j' c) :
    sr2lsecPsi (lay := lay) uB Y τ β j = sr2lsecPsi (lay := lay) uB Y τ β j' := by
  unfold sr2lsecPsi
  split_ifs
  · refine congrArg (· / _) (Finset.sum_congr rfl fun p _ => ?_)
    have hf : (fun c : Fin (sr2ltkTab lay β).nJ => j c.val) = fun c => j' c.val :=
      funext fun c => h c.val c.isLt
    rw [hf]
  · rfl

/-- **Omitted section, `Δx ≠ 0`.** -/
theorem sr2lsec_O_main_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) (hx : sr2lagVec lay.dX τ.dx ≠ 0) :
    sr2lsecMeanO lay uB τ ≤
      (∑ y : Fin lay.SP → ZMod 17, ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β
        (fun c => sr2lsecMw lay (sr2lagVec lay.dX τ.dx) y (lay.off (·.nJ) β + c))) /
        (17 : ℝ) ^ lay.SP := by
  refine (sr2lsec_O_tuple_le uB huB Y hY hmsk hJ τ (sr2lsec_Wv_ne_zero_dx τ hx)).trans (le_of_eq ?_)
  exact sr2lsec_T_mean hJ τ hx _ fun β _ j j' h => sr2lsec_Psi_congr uB Y τ j j' h

/-- **Omitted section, `Δx = 0`** (`w ≠ 0`). -/
theorem sr2lsec_O_zero_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (τ : Sr2lagTb) (hx : sr2lagVec lay.dX τ.dx = 0)
    (hw : sr2lsecWv lay τ ≠ 0) :
    sr2lsecMeanO lay uB τ ≤ ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β
        (fun c => sr2lsecMw lay 0 (fun s => sr2lsecDSP lay τ s.val) (lay.off (·.nJ) β + c)) := by
  refine (sr2lsec_O_tuple_le uB huB Y hY hmsk hJ τ hw).trans
    (sr2lsec_avg_le _ _ (sr2lsec_card_pos lay) fun φ => le_of_eq ?_)
  refine Finset.prod_congr rfl fun β hβ => sr2lsec_Psi_congr uB Y τ _ _ fun c hc => ?_
  exact sr2lsec_Jx_eq0 hJ φ τ hx (mem_range.mp hβ) hc

/-! ## Summing over the mixed word -/

/-- Sum over a prefix-dependent function. -/
theorem sr2lsec_sum_prefix {A : Type*} [Fintype A] {n k : ℕ} (G : (Fin n → A) → ℝ) :
    ∑ z : Fin (n + k) → A, G (fun i => z (Fin.castAdd k i)) =
      (Fintype.card A : ℝ) ^ k * ∑ w : Fin n → A, G w := by
  rw [← (Fin.appendEquiv n k).sum_comp]
  simp only [Fin.appendEquiv_apply, Fin.append_left]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  push_cast
  rfl

/-- Extension by zero of a word. -/
def sr2lsecExt {N : ℕ} (z : Fin N → ZMod 17) (m : ℕ) : ZMod 17 := if h : m < N then z ⟨m, h⟩ else 0

/-- Marginalising a word to a prefix. -/
theorem sr2lsec_sum_ext {n N : ℕ} (hn : n ≤ N) (F : (ℕ → ZMod 17) → ℝ)
    (hF : ∀ f g : ℕ → ZMod 17, (∀ m < n, f m = g m) → F f = F g) :
    ∑ z : Fin N → ZMod 17, F (sr2lsecExt z) = (17 : ℝ) ^ (N - n) * ∑ w : Fin n → ZMod 17, F (sr2lsecExt w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := sr2lsec_sum_prefix (A := ZMod 17) (n := n) (k := k) (fun w => F (sr2lsecExt w))
  rw [ZMod.card, Nat.cast_ofNat] at h
  rw [show n + k - n = k by omega, ← h]
  refine Finset.sum_congr rfl fun z _ => hF _ _ fun m hm => ?_
  unfold sr2lsecExt
  rw [dif_pos (by omega), dif_pos hm]
  rfl

theorem sr2lsec_Mw_eq_ext (x : Fin lay.dX → ZMod 17) (y : Fin lay.SP → ZMod 17) :
    sr2lsecMw lay x y = sr2lsecExt (Fin.appendEquiv lay.dX lay.SP (x, y)) := by
  funext m
  unfold sr2lsecMw sr2lsecExt
  simp only [Fin.appendEquiv_apply]
  by_cases h1 : m < lay.dX
  · rw [dif_pos h1, dif_pos (by omega)]
    exact (Fin.append_left x y ⟨m, h1⟩).symm
  · rw [dif_neg h1]
    by_cases h2 : m - lay.dX < lay.SP
    · rw [dif_pos h2, dif_pos (by omega)]
      have := Fin.append_right x y ⟨m - lay.dX, h2⟩
      rw [← this]
      congr 1
      exact Fin.ext (by simp; omega)
    · rw [dif_neg h2, dif_neg (by omega)]

/-- **The mixed-word sum**: all `(x, y)` give every `J` word `17^{dX+SP-JT}` times. -/
theorem sr2lsec_Mw_sum (lay : Sr2lakLay) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (Ψ : ℕ → (ℕ → ZMod 17) → ℝ)
    (hΨ : ∀ β < lay.nB, ∀ j j' : ℕ → ZMod 17, (∀ c < (lay.ty β).nJ, j c = j' c) → Ψ β j = Ψ β j') :
    ∑ x : Fin lay.dX → ZMod 17, ∑ y : Fin lay.SP → ZMod 17,
        ∏ β ∈ range lay.nB, Ψ β (fun c => sr2lsecMw lay x y (lay.off (·.nJ) β + c)) =
      (17 : ℝ) ^ (lay.dX + lay.SP - lay.JT) *
        ∏ β : Fin lay.nB, ∑ j : Fin (lay.ty β).nJ → ZMod 17,
          Ψ β (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0) := by
  set F : (ℕ → ZMod 17) → ℝ := fun f => ∏ β ∈ range lay.nB, Ψ β (fun c => f (lay.off (·.nJ) β + c))
    with hFdef
  have hF : ∀ f g : ℕ → ZMod 17, (∀ m < lay.JT, f m = g m) → F f = F g := by
    intro f g h
    refine Finset.prod_congr rfl fun β hβ => hΨ β (mem_range.mp hβ) _ _ fun c hc => ?_
    exact h _ (sr2lsec_chunk_lt lay (mem_range.mp hβ) hc)
  have h1 : ∑ x : Fin lay.dX → ZMod 17, ∑ y : Fin lay.SP → ZMod 17, F (sr2lsecMw lay x y) =
      ∑ z : Fin (lay.dX + lay.SP) → ZMod 17, F (sr2lsecExt z) := by
    rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv lay.dX lay.SP).sum_comp]
    exact Finset.sum_congr rfl fun p _ => by rw [sr2lsec_Mw_eq_ext]
  have h2 := sr2lsec_sum_ext hJ F hF
  have h3 : ∑ w : Fin lay.JT → ZMod 17, F (sr2lsecExt w) =
      ∏ β : Fin lay.nB, ∑ j : Fin (lay.ty β).nJ → ZMod 17,
        Ψ β (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0) := by
    have hs := sr2lsec_sum_blocks (α := ZMod 17) lay.nB (fun i => (lay.ty i).nJ)
      (fun β j => Ψ β (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0))
    rw [← hs]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hFdef]
    simp only
    rw [← Fin.prod_univ_eq_prod_range (fun β => Ψ β (fun c => sr2lsecExt w (lay.off (·.nJ) β + c)))]
    refine Finset.prod_congr rfl fun β _ => hΨ β β.isLt _ _ fun c hc => ?_
    unfold sr2lsecExt
    rw [dif_pos (sr2lsec_chunk_lt lay β.isLt hc), dif_pos hc]
    congr 1
  rw [h1, h2, h3]

/-! ## The main class -/

/-- **Main block bound**: `C Π θJ + 17^{-(ρ+nJ)}` for equal keys, `SepB` otherwise. -/
noncomputable def sr2lsecMainB (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (τ : Sr2lagTb) (β : ℕ) : ℝ :=
  if sr2lsecKR lay τ β = sr2lsecKD lay τ β then
    ((C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) +
      1 / 17 ^ ((lay.ty β).rho + (lay.ty β).nJ) : ℚ) : ℝ)
  else sr2lsecSepB (lay.ty β).oM (uB β) (Y β)

theorem sr2lsec_Psi_sum_le (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (τ : Sr2lagTb) {β : ℕ}
    (hC : sr2lktSelMain (C β) (sr2ltkTab lay β) (uB β)) :
    ∑ j : Fin (lay.ty β).nJ → ZMod 17,
        sr2lsecPsi (lay := lay) uB Y τ β (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0) ≤
      (17 : ℝ) ^ (lay.ty β).nJ * sr2lsecMainB (lay := lay) uB Y C τ β := by
  unfold sr2lsecPsi sr2lsecMainB
  split_ifs with hk
  · have h := sr2lkt_main_mean_le hC
    have hR : (0 : ℝ) < 17 ^ ((lay.ty β).rho + (lay.ty β).nJ) := by positivity
    have e : ∀ j : Fin (lay.ty β).nJ → ZMod 17,
        (fun c : Fin (sr2ltkTab lay β).nJ => (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0) c.val) = j :=
      fun j => funext fun c => by
        show (if h : c.val < (lay.ty β).nJ then j ⟨c.val, h⟩ else 0) = j c
        rw [dif_pos (show c.val < (lay.ty β).nJ from c.isLt)]
        rfl
    simp_rw [e]
    rw [← Finset.sum_div, ← Fintype.sum_prod_type']
    have h' : ((∑ w : (Fin (sr2ltkTab lay β).nJ → ZMod 17) × (Fin (sr2ltkTab lay β).rho → ZMod 17),
        sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β) (sr2lktSh (sr2ltkTab lay β) w.1 w.2) : ℚ) : ℝ) /
          (17 : ℝ) ^ ((lay.ty β).rho + (lay.ty β).nJ) ≤
        ((C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) +
          1 / 17 ^ ((lay.ty β).rho + (lay.ty β).nJ) : ℚ) : ℝ) := by
      exact_mod_cast h
    rw [div_le_iff₀ hR] at h'
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 17 ^ (lay.ty β).rho)]
    push_cast at h' ⊢
    calc _ ≤ _ := h'
      _ = _ := by rw [pow_add]; ring
  · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast; rfl


/-- **Main class, omitted section** (vector form). For tuples sharing everything but
`(Δx, ΔSP)` (so the keys are fixed), the per-tuple bounds `Q(x, y)` of `sr2lsec_O_main_le`
(`x ≠ 0`) and `sr2lsec_O_zero_le` (`x = 0`, `ΔSP = y`) sum to at most `17^{dX+SP} Π_β MainB_β`. -/
theorem sr2lsec_O_class_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (C : ℕ → ℚ)
    (hC : ∀ β < lay.nB, sr2lktSelMain (C β) (sr2ltkTab lay β) (uB β)) (τ : Sr2lagTb) :
    ∑ x : Fin lay.dX → ZMod 17, ∑ y : Fin lay.SP → ZMod 17,
        ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β
          (fun c => sr2lsecMw lay x y (lay.off (·.nJ) β + c)) ≤
      (17 : ℝ) ^ (lay.dX + lay.SP) * ∏ β ∈ range lay.nB, sr2lsecMainB (lay := lay) uB Y C τ β := by
  refine (le_of_eq (sr2lsec_Mw_sum lay hJ (fun β j => sr2lsecPsi (lay := lay) uB Y τ β j)
    fun β _ j j' h => sr2lsec_Psi_congr uB Y τ j j' h)).trans ?_
  have hle : ∏ β : Fin lay.nB, ∑ j : Fin (lay.ty β).nJ → ZMod 17,
        sr2lsecPsi (lay := lay) uB Y τ β (fun c => if h : c < (lay.ty β).nJ then j ⟨c, h⟩ else 0) ≤
      ∏ β : Fin lay.nB, (17 : ℝ) ^ (lay.ty β).nJ * sr2lsecMainB (lay := lay) uB Y C τ β :=
    Finset.prod_le_prod (fun β _ => Finset.sum_nonneg fun j _ =>
      sr2lsec_Psi_nonneg uB huB Y hY hmsk τ β.isLt _) fun β _ => sr2lsec_Psi_sum_le uB Y C τ (hC β β.isLt)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Fin.prod_univ_eq_prod_range (fun β => sr2lsecMainB (lay := lay) uB Y C τ β)] at hle
  have hsum : ∑ β : Fin lay.nB, (lay.ty β).nJ = lay.JT :=
    Fin.sum_univ_eq_sum_range (fun β => (lay.ty β).nJ) lay.nB
  rw [hsum] at hle
  calc (17 : ℝ) ^ (lay.dX + lay.SP - lay.JT) * _ ≤
        (17 : ℝ) ^ (lay.dX + lay.SP - lay.JT) * ((17 : ℝ) ^ lay.JT *
          ∏ β ∈ range lay.nB, sr2lsecMainB (lay := lay) uB Y C τ β) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hJ]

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
# Affine section means: per-type crossing counts (`ModSr2LayAffineKindMomSecTy`)

Prefix `sr2lsty`. The per-type crossing counts `sr2lagSigG φ τ g` are the per-block counts
`CF_β + CO_β` summed over the blocks of type `g` (`sr2lsty_sigG_eq`). Hence
(`sr2lsty_rpow_eq`) `2^{-Σ_g u_g σ_g} = Π_β (2^{-u(blkTy β)})^{CF_β + CO_β} = sr2lsecW`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Per-block fixed count as a `countP` over the block's receiver target positions. -/
theorem sr2lsty_cntF (τ : Sr2lagTb) (β : ℕ) :
    List.countP (fun P => sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ P))
      ((List.range (lay.ty β).nF).flatMap fun p =>
        ((List.range 17).filter fun i => ((lay.ty β).fM.getD p 0).testBit i == false).map
          fun i => (β, p, i)) = sr2lsecCF φ τ β := by
  rw [List.countP_flatMap, sr2ltbr_list_sum_range]
  simp only [Function.comp_apply, List.countP_map]
  have hp : ∀ p, List.countP ((fun P => sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ P)) ∘ fun i => (β, p, i))
      ((List.range 17).filter fun i => ((lay.ty β).fM.getD p 0).testBit i == false) =
      ((range 17).filter fun i => (!((lay.ty β).fM.getD p 0).testBit i &&
        ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsD β (sr2lagPermInv (lay.ty β).nF
          (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p)) 0).testBit
          (sr2lagAffInv (sr2lagFOri φ τ.lsD β (sr2lagPermInv (lay.ty β).nF
            (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p))
            (srAff17Apply (sr2lagFOri φ τ.lsR β (sr2lagPermInv (lay.ty β).nF
              (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p)) (i : ZMod 17) -
              sr2ltbrE φ τ β (sr2lagPermInv (lay.ty β).nF
                (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p))).val) = true).card := by
    intro p
    rw [List.countP_filter, List.countP_eq_length_filter, sr2ltbr_len_filter_range]
    apply congrArg
    apply Finset.filter_congr
    intro i _
    simp only [Function.comp_apply, sr2lagIsSrcF, sr2lagSrcF, sr2ltbrE, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', Bool.and_comm]
  simp_rw [hp]
  rw [sr2ltbr_sum_perm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay τ.lsR β))
    (fun p q => ((range 17).filter fun i => (!((lay.ty β).fM.getD p 0).testBit i &&
        ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsD β q) 0).testBit
          (sr2lagAffInv (sr2lagFOri φ τ.lsD β q)
            (srAff17Apply (sr2lagFOri φ τ.lsR β q) (i : ZMod 17) - sr2ltbrE φ τ β q)).val) = true).card)]
  unfold sr2lsecCF
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sr2ltbr_site_eq]
  rfl

/-- Per-block omitted count as a `countP` over the block's receiver target positions. -/
theorem sr2lsty_cntO (τ : Sr2lagTb) (β : ℕ) :
    List.countP (fun P => sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ P))
      ((List.range (lay.ty β).nO).flatMap fun p =>
        ((List.range 17).filter fun i => ((lay.ty β).oM.getD p 0).testBit i == false).map
          fun i => (β, p, i)) = sr2lsecCO φ τ β := by
  rw [List.countP_flatMap, sr2ltbr_list_sum_range]
  simp only [Function.comp_apply, List.countP_map]
  set κR := sr2lagKap (lay := lay) τ.lsR τ.ltR β
  set κD := sr2lagKap (lay := lay) τ.lsD τ.ltD β
  set dR := sr2lagD φ (sr2lagOFix lay β κR)
  have hp : ∀ p, List.countP ((fun P => sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ P)) ∘ fun i => (β, p, i))
      ((List.range 17).filter fun i => ((lay.ty β).oM.getD p 0).testBit i == false) =
      ((range 17).filter fun i => (!((lay.ty β).oM.getD p 0).testBit i &&
        ((lay.ty β).oM.getD (sr2lagOSlot φ β κD (sr2lagPermInv (lay.ty β).nO dR p)) 0).testBit
          (sr2lagAffInv (sr2lagOOri φ β κD (sr2lagPermInv (lay.ty β).nO dR p))
            (srAff17Apply (sr2lagOOri φ β κR (sr2lagPermInv (lay.ty β).nO dR p)) (i : ZMod 17) -
              sr2lsecEO φ τ β (sr2lagPermInv (lay.ty β).nO dR p))).val) = true).card := by
    intro p
    rw [List.countP_filter, List.countP_eq_length_filter, sr2ltbr_len_filter_range]
    apply congrArg
    apply Finset.filter_congr
    intro i _
    have e : srAff17Apply (sr2lagOOri φ β κR (sr2lagPermInv (lay.ty β).nO dR p)) (i : ZMod 17) -
        sr2lagVis φ τ.lsR τ.ltR β (sr2lagPermInv (lay.ty β).nO dR p) -
        sr2lagOH φ (sr2lagVec lay.dX τ.dx) (sr2lagVec lay.dZ τ.dk) β
          (sr2lagPermInv (lay.ty β).nO dR p) +
        sr2lagVis φ τ.lsD τ.ltD β (sr2lagPermInv (lay.ty β).nO dR p) =
        srAff17Apply (sr2lagOOri φ β κR (sr2lagPermInv (lay.ty β).nO dR p)) (i : ZMod 17) -
          sr2lsecEO φ τ β (sr2lagPermInv (lay.ty β).nO dR p) := by
      unfold sr2lsecEO; ring
    simp only [Function.comp_apply, sr2lagIsSrcO, sr2lagSrcO, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', Bool.and_comm]
    rw [e]
  simp_rw [hp]
  rw [sr2ltbr_sum_perm (lay.ty β).nO dR
    (fun p q => ((range 17).filter fun i => (!((lay.ty β).oM.getD p 0).testBit i &&
        ((lay.ty β).oM.getD (sr2lagOSlot φ β κD q) 0).testBit
          (sr2lagAffInv (sr2lagOOri φ β κD q)
            (srAff17Apply (sr2lagOOri φ β κR q) (i : ZMod 17) - sr2lsecEO φ τ β q)).val) = true).card)]
  unfold sr2lsecCO
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sr2ltbr_site_eq]
  rfl

/-- **Per-type fixed bridge.** -/
theorem sr2lsty_crF_ty (τ : Sr2lagTb) (g : ℕ) :
    ((sr2lagCrF φ τ).filter fun k =>
        lay.blkTy ((sr2lagPos lay true false).getD k (0, 0, 0)).1 = g).length =
      ∑ β ∈ range lay.nB, if lay.blkTy β = g then sr2lsecCF φ τ β else 0 := by
  unfold sr2lagCrF
  rw [List.filter_filter, ← sr2ltbr_posFT_length lay, sr2ltbr_filter_idx (sr2lagPos lay true false)
    (0, 0, 0) (fun P => decide (lay.blkTy P.1 = g) && sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ P)),
    ← List.countP_eq_length_filter]
  unfold sr2lagPos
  simp only [ite_true]
  rw [List.countP_flatMap, sr2ltbr_list_sum_range]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Function.comp_apply]
  by_cases h : lay.blkTy β = g
  · rw [if_pos h, ← sr2lsty_cntF φ τ β]
    refine List.countP_congr fun P hP => ?_
    simp only [List.mem_flatMap, List.mem_map] at hP
    obtain ⟨p, _, i, _, rfl⟩ := hP
    simp [h]
  · rw [if_neg h, List.countP_eq_zero]
    intro P hP
    simp only [List.mem_flatMap, List.mem_map] at hP
    obtain ⟨p, _, i, _, rfl⟩ := hP
    simp [h]

/-- **Per-type omitted bridge.** -/
theorem sr2lsty_crO_ty (τ : Sr2lagTb) (g : ℕ) :
    ((sr2lagCrO φ τ).filter fun k =>
        lay.blkTy ((sr2lagPos lay false false).getD k (0, 0, 0)).1 = g).length =
      ∑ β ∈ range lay.nB, if lay.blkTy β = g then sr2lsecCO φ τ β else 0 := by
  unfold sr2lagCrO
  rw [List.filter_filter, ← sr2lsec_posOT_length lay, sr2ltbr_filter_idx (sr2lagPos lay false false)
    (0, 0, 0) (fun P => decide (lay.blkTy P.1 = g) && sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ P)),
    ← List.countP_eq_length_filter]
  unfold sr2lagPos
  simp only [Bool.false_eq_true, ite_false]
  rw [List.countP_flatMap, sr2ltbr_list_sum_range]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Function.comp_apply]
  by_cases h : lay.blkTy β = g
  · rw [if_pos h, ← sr2lsty_cntO φ τ β]
    refine List.countP_congr fun P hP => ?_
    simp only [List.mem_flatMap, List.mem_map] at hP
    obtain ⟨p, _, i, _, rfl⟩ := hP
    simp [h]
  · rw [if_neg h, List.countP_eq_zero]
    intro P hP
    simp only [List.mem_flatMap, List.mem_map] at hP
    obtain ⟨p, _, i, _, rfl⟩ := hP
    simp [h]

/-- **Per-type crossing counts**: `σ_g = Σ_{β : blkTy β = g} (CF_β + CO_β)`. -/
theorem sr2lsty_sigG_eq (τ : Sr2lagTb) (g : ℕ) :
    sr2lagSigG φ τ g =
      ∑ β ∈ range lay.nB, if lay.blkTy β = g then sr2lsecCF φ τ β + sr2lsecCO φ τ β else 0 := by
  unfold sr2lagSigG
  rw [sr2lsty_crF_ty, sr2lsty_crO_ty, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp

/-- **The sigG conversion**: `2^{-Σ_g u_g σ_g} = Π_β (2^{-u(blkTy β)})^{CF_β + CO_β}`. -/
theorem sr2lsty_rpow_eq (u : ℕ → ℚ) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (τ : Sr2lagTb) :
    (2 : ℝ) ^ (-((sr2lattExp u φ τ : ℚ) : ℝ)) = sr2lsecW (fun β => u (lay.blkTy β)) φ τ := by
  rw [sr2latt_rpow_prod]
  unfold sr2lsecW
  have h : ∀ g ∈ range lay.nTy, ((2 : ℝ) ^ (-((u g : ℚ) : ℝ))) ^ (sr2lagSigG φ τ g) =
      ∏ β ∈ range lay.nB, if lay.blkTy β = g then
        ((2 : ℝ) ^ (-((u g : ℚ) : ℝ))) ^ (sr2lsecCF φ τ β + sr2lsecCO φ τ β) else 1 := by
    intro g _
    rw [sr2lsty_sigG_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun β _ => ?_
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h, Finset.prod_comm]
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [Finset.prod_ite_eq, if_pos (mem_range.2 (hty β (mem_range.1 hβ)))]

/-- **Section mean of a base code** = the per-block tuple mean with `uB β = u (blkTy β)`. -/
theorem sr2lsty_sec_eq (u : ℕ → ℚ) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (c : ℕ) :
    sr2lateSec lay u c = sr2lsecMean lay (fun β => u (lay.blkTy β)) (sr2lagTbOf lay c) := by
  unfold sr2lateSec sr2lsecMean
  simp_rw [sr2lsty_rpow_eq _ u hty]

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
# Affine section means: the class sums (`ModSr2LayAffineKindMomSecOK`)

Prefix `sr2lsok`.

* Arithmetic: base-17 codes are determined by their digits (`sr2lsok_code_inj`,
  `sr2lsok_vec_inj`); sums over injective images (`sr2lsok_sum_inj_le`); code sums split
  (`sr2lsok_sum_range_mul`, `sr2lsok_code_sum`).
* Source labels: `ls = (ap·17^SP + sp)·2^RL + rl` (`sr2lsokLs`); its `ap` bits fix the keys
  (`sr2lsok_APb_Ls`), its spare digits are `vec sp` (`sr2lsok_SPd_Ls`); different source
  labels have different label coordinates (`sr2lsok_DLC_src`, so `w ≠ 0`).
* `sr2lsok_tuple_sep_le` / `sr2lsok_tuple_joint_le` (main class): `Mean ≤ SepF · Q` (lsR ≠ lsD),
  `Mean ≤ JoF · Q` (lsR = lsD, Δx ≠ 0); `sr2lsok_joint_vec_le`: equal-source glue (`17^dX`).
* `sr2lsok_vec_le` (**code → vector glue**): at fixed donor, `ap`, `rl`, `ltR`, `dk`, the sum
  of `Q` over `(dx < 17^dX, sp < 17^SP)` is at most `17^{dX+SP} Π_β MainB_β`.
* `sr2lsok_main_OK`, `sr2lsok_pure_OK`: `Sr2lateSecOK lay u 0 Bq`, `Sr2lateSecOK lay u 1 Bq`
  from a real bound `≤ Bq` per donor.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Arithmetic -/

theorem sr2lsok_div_eq {i j m : ℕ} (hj : j < m) : (i * m + j) / m = i := by
  have hm : 0 < m := by omega
  rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]

theorem sr2lsok_mod_eq {i j m : ℕ} (hj : j < m) : (i * m + j) % m = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem sr2lsok_sum_range_mul (a b : ℕ) (g : ℕ → ℝ) :
    ∑ c ∈ range (a * b), g c = ∑ i ∈ range a, ∑ j ∈ range b, g (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Base-17 codes are determined by their digits. -/
theorem sr2lsok_code_inj : ∀ (d a b : ℕ), a < 17 ^ d → b < 17 ^ d →
    (∀ i < d, a / 17 ^ i % 17 = b / 17 ^ i % 17) → a = b := by
  intro d
  induction d with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ d ih =>
    intro a b ha hb h
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / 17 = b / 17 := by
      refine ih (a / 17) (b / 17) ?_ ?_ fun i hi => ?_
      · rw [pow_succ] at ha; exact Nat.div_lt_of_lt_mul (by linarith)
      · rw [pow_succ] at hb; exact Nat.div_lt_of_lt_mul (by linarith)
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have e1 := Nat.div_add_mod a 17
    have e2 := Nat.div_add_mod b 17
    rw [hq, h0] at e1
    omega

theorem sr2lsok_cast_digit {x y : ℕ} (h : ((x % 17 : ℕ) : ZMod 17) = ((y % 17 : ℕ) : ZMod 17)) :
    x % 17 = y % 17 := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at h
  exact h

theorem sr2lsok_vec_inj {d a b : ℕ} (ha : a < 17 ^ d) (hb : b < 17 ^ d)
    (h : sr2lagVec d a = sr2lagVec d b) : a = b :=
  sr2lsok_code_inj d a b ha hb fun i hi => sr2lsok_cast_digit (congrFun h ⟨i, hi⟩)

theorem sr2lsok_vec_zero (d : ℕ) : sr2lagVec d 0 = 0 := by
  funext i; simp [sr2lagVec]

/-- A sum over an injective image is at most the full sum (nonnegative summands). -/
theorem sr2lsok_sum_inj_le {β : Type*} [Fintype β] [DecidableEq β] (n : ℕ) (g : ℕ → β)
    (hg : ∀ a < n, ∀ b < n, g a = g b → a = b) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ i ∈ range n, f (g i) ≤ ∑ b, f b := by
  rw [← Finset.sum_image (f := f) (g := g) (by
    intro a ha b hb h
    exact hg a (mem_range.1 ha) b (mem_range.1 hb) h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hf b

/-! ## 2. Source labels -/

section Labels

variable (lay : Sr2lakLay)

/-- The source label with `ap` bits `ap`, spare digits `sp`, `rl` bits `rl`. -/
def sr2lsokLs (ap sp rl : ℕ) : ℕ := (ap * 17 ^ lay.SP + sp) * 2 ^ lay.RL + rl

theorem sr2lsok_Ls_div {ap sp rl : ℕ} (hsp : sp < 17 ^ lay.SP) (hrl : rl < 2 ^ lay.RL) :
    sr2lsokLs lay ap sp rl / (2 ^ lay.RL * 17 ^ lay.SP) = ap := by
  unfold sr2lsokLs
  rw [← Nat.div_div_eq_div_mul, sr2lsok_div_eq hrl, sr2lsok_div_eq hsp]

theorem sr2lsok_APb_Ls {ap sp rl : ℕ} (hsp : sp < 17 ^ lay.SP) (hrl : rl < 2 ^ lay.RL) (i : ℕ) :
    sr2lagAPb lay (sr2lsokLs lay ap sp rl) i = ap.testBit i := by
  unfold sr2lagAPb; rw [sr2lsok_Ls_div lay hsp hrl]

theorem sr2lsok_SPd_Ls {ap sp rl : ℕ} (hsp : sp < 17 ^ lay.SP) (hrl : rl < 2 ^ lay.RL) (d : ℕ) :
    sr2lagSPd lay (sr2lsokLs lay ap sp rl) d = ((sp / 17 ^ d % 17 : ℕ) : ZMod 17) := by
  unfold sr2lagSPd sr2lsokLs
  rw [sr2lsok_div_eq hrl, sr2lsok_mod_eq hsp]

/-- The keys only read the `ap` bits. -/
theorem sr2lsok_kap_Ls {ap sp rl : ℕ} (hsp : sp < 17 ^ lay.SP) (hrl : rl < 2 ^ lay.RL) (lt β : ℕ) :
    sr2lagKap (lay := lay) (sr2lsokLs lay ap sp rl) lt β = sr2lagKap (lay := lay) (sr2lsokLs lay ap 0 0) lt β := by
  unfold sr2lagKap sr2lagAPblk
  simp only [sr2lsok_APb_Ls lay hsp hrl, sr2lsok_APb_Ls lay (by positivity : 0 < 17 ^ lay.SP)
    (by positivity : 0 < 2 ^ lay.RL)]

/-- The label sum splits into `(ap, sp, rl)`. -/
theorem sr2lsok_labS_sum (F : ℕ → ℝ) :
    ∑ e ∈ range lay.labS, F e = ∑ ap ∈ range (2 ^ lay.AP), ∑ sp ∈ range (17 ^ lay.SP),
      ∑ rl ∈ range (2 ^ lay.RL), F (sr2lsokLs lay ap sp rl) := by
  unfold Sr2lakLay.labS sr2lsokLs
  rw [sr2lsok_sum_range_mul, sr2lsok_sum_range_mul]

end Labels

/-! ## 3. Different source labels give `w ≠ 0` -/

section Src

variable {lay : Sr2lakLay}

theorem sr2lsok_DLC_src (τ : Sr2lagTb) (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS)
    (hne : τ.lsD ≠ τ.lsR) :
    ∃ c < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT), sr2lsecDLC lay τ c ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  have hRL : ∀ i < lay.RL, (τ.lsR % 2 ^ lay.RL).testBit i = (τ.lsD % 2 ^ lay.RL).testBit i := by
    intro i hi
    have := hall (lay.AP + lay.SP + i) (by omega)
    unfold sr2lsecDLC sr2lagLabCoord at this
    simp only [show ¬ (lay.AP + lay.SP + i < lay.AP) by omega,
      show ¬ (lay.AP + lay.SP + i < lay.AP + lay.SP) by omega,
      show (lay.AP + lay.SP + i < lay.AP + lay.SP + lay.RL) by omega,
      ↓reduceIte, show lay.AP + lay.SP + i - lay.AP - lay.SP = i by omega] at this
    exact sr2lsec_bit_diff this
  have hSP : ∀ d < lay.SP, (τ.lsR / 2 ^ lay.RL % 17 ^ lay.SP) / 17 ^ d % 17 =
      (τ.lsD / 2 ^ lay.RL % 17 ^ lay.SP) / 17 ^ d % 17 := by
    intro d hd
    have := hall (lay.AP + d) (by omega)
    unfold sr2lsecDLC sr2lagLabCoord at this
    simp only [show ¬ (lay.AP + d < lay.AP) by omega,
      show (lay.AP + d < lay.AP + lay.SP) by omega,
      ↓reduceIte, show lay.AP + d - lay.AP = d by omega] at this
    exact sr2lsok_cast_digit (sub_eq_zero.mp this)
  have hAP : ∀ i < lay.AP, (τ.lsR / (2 ^ lay.RL * 17 ^ lay.SP)).testBit i =
      (τ.lsD / (2 ^ lay.RL * 17 ^ lay.SP)).testBit i := by
    intro i hi
    have := hall i (by omega)
    unfold sr2lsecDLC sr2lagLabCoord at this
    simp only [show (i < lay.AP) by omega, ↓reduceIte] at this
    exact sr2lsec_bit_diff this
  have hS : lay.labS = 2 ^ lay.AP * (2 ^ lay.RL * 17 ^ lay.SP) := by
    unfold Sr2lakLay.labS; ring
  have hmod := sr2lsec_eq_of_bits (Nat.mod_lt τ.lsR (by positivity : 0 < 2 ^ lay.RL))
    (Nat.mod_lt τ.lsD (by positivity)) hRL
  have hdig := sr2lsok_code_inj lay.SP _ _ (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) hSP
  have hdiv := sr2lsec_eq_of_bits (n := lay.AP) (x := τ.lsR / (2 ^ lay.RL * 17 ^ lay.SP))
    (y := τ.lsD / (2 ^ lay.RL * 17 ^ lay.SP))
    (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hS]; exact hR))
    (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hS]; exact hD)) hAP
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hdiv
  have e1 := Nat.div_add_mod (τ.lsR / 2 ^ lay.RL) (17 ^ lay.SP)
  have e2 := Nat.div_add_mod (τ.lsD / 2 ^ lay.RL) (17 ^ lay.SP)
  rw [hdiv, hdig] at e1
  have hq : τ.lsR / 2 ^ lay.RL = τ.lsD / 2 ^ lay.RL := e1.symm.trans e2
  have e3 := Nat.div_add_mod τ.lsR (2 ^ lay.RL)
  have e4 := Nat.div_add_mod τ.lsD (2 ^ lay.RL)
  rw [hq, hmod] at e3
  exact e4.symm.trans e3

theorem sr2lsok_Wv_ne_zero_src (τ : Sr2lagTb) (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS)
    (hne : τ.lsD ≠ τ.lsR) : sr2lsecWv lay τ ≠ 0 := by
  obtain ⟨c, hc, h⟩ := sr2lsok_DLC_src τ hD hR hne
  exact sr2lsec_Wv_ne_zero_lc τ hc h

end Src

/-! ## 4. The main class: per-tuple bound -/

section Main

variable {lay : Sr2lakLay}

variable (lay) in
/-- The separated fixed factor `Π_β SepB_β(fM)` (receivers with `lsR ≠ lsD`). -/
noncomputable def sr2lsokSepF (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) : ℝ :=
  ∏ β ∈ range lay.nB, sr2lsecSepB (lay.ty β).fM (uB β) (Y β)

variable (lay) in
/-- The joint fixed factor `Π_β JoB_β(fM)` (receivers with `lsR = lsD`, `Δx ≠ 0`). -/
noncomputable def sr2lsokJoF (uB : ℕ → ℚ) : ℝ :=
  ∏ β ∈ range lay.nB, sr2lsecJoB (lay.ty β).fM (uB β)

theorem sr2lsok_SepF_nonneg (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j) :
    0 ≤ sr2lsokSepF lay uB Y :=
  prod_nonneg fun β _ => sr2lsec_sepB_nonneg _ _ _ (hY β)

theorem sr2lsok_JoF_nonneg (uB : ℕ → ℚ) : 0 ≤ sr2lsokJoF lay uB := by
  unfold sr2lsokJoF sr2lsecJoB sr2lktThQ
  positivity

/-- The per-tuple omitted bound: `O_zero` at `dx = 0`, `O_main` otherwise. -/
noncomputable def sr2lsokQ (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (τ : Sr2lagTb) : ℝ :=
  if τ.dx = 0 then ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β
      (fun c => sr2lsecMw lay 0 (fun s => sr2lsecDSP lay τ s.val) (lay.off (·.nJ) β + c))
  else (∑ y : Fin lay.SP → ZMod 17, ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ β
      (fun c => sr2lsecMw lay (sr2lagVec lay.dX τ.dx) y (lay.off (·.nJ) β + c))) / (17 : ℝ) ^ lay.SP

theorem sr2lsok_Q_nonneg (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (τ : Sr2lagTb) :
    0 ≤ sr2lsokQ (lay := lay) uB Y τ := by
  unfold sr2lsokQ
  split_ifs
  · exact prod_nonneg fun β hβ => sr2lsec_Psi_nonneg uB huB Y hY hmsk τ (mem_range.1 hβ) _
  · exact div_nonneg (sum_nonneg fun y _ => prod_nonneg fun β hβ =>
      sr2lsec_Psi_nonneg uB huB Y hY hmsk τ (mem_range.1 hβ) _) (by positivity)

theorem sr2lsok_MeanO_nonneg (uB : ℕ → ℚ) (τ : Sr2lagTb) : 0 ≤ sr2lsecMeanO lay uB τ := by
  unfold sr2lsecMeanO sr2lsecWO; positivity

/-- **Main-class tuple, omitted section**: `MeanO ≤ Q`. -/
theorem sr2lsok_MeanO_le_Q (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP)
    (τ : Sr2lagTb) (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS) (hx : τ.dx < 17 ^ lay.dX)
    (hpop : ¬(τ.lsD = τ.lsR ∧ τ.dx = 0)) :
    sr2lsecMeanO lay uB τ ≤ sr2lsokQ (lay := lay) uB Y τ := by
  unfold sr2lsokQ
  split_ifs with h0
  · have hs : τ.lsD ≠ τ.lsR := fun h => hpop ⟨h, h0⟩
    have hv : sr2lagVec lay.dX τ.dx = 0 := by rw [h0]; exact sr2lsok_vec_zero _
    exact sr2lsec_O_zero_le uB huB Y hY hmskO hJ τ hv (sr2lsok_Wv_ne_zero_src τ hD hR hs)
  · exact sr2lsec_O_main_le uB huB Y hY hmskO hJ τ (sr2lsec_vec_ne_zero hx h0)

/-- **Main-class tuple, different sources**: `Mean ≤ SepF · Q`. -/
theorem sr2lsok_tuple_sep_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmskF : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17)
    (hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (τ : Sr2lagTb) (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS) (hx : τ.dx < 17 ^ lay.dX)
    (hs : τ.lsD ≠ τ.lsR) :
    sr2lsecMean lay uB τ ≤ sr2lsokSepF lay uB Y * sr2lsokQ (lay := lay) uB Y τ := by
  rw [sr2lsec_mean_eq hJ uB τ hD hR]
  exact mul_le_mul (sr2lsec_F_sep_le uB huB Y hY hmskF τ hD hs)
    (sr2lsok_MeanO_le_Q uB huB Y hY hmskO hJ τ hD hR hx fun h => hs h.1)
    (sr2lsok_MeanO_nonneg uB τ) (sr2lsok_SepF_nonneg uB Y hY)

/-- **Main-class tuple, equal sources** (`Δx ≠ 0`): `Mean ≤ JoF · Q`. -/
theorem sr2lsok_tuple_joint_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmskF : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17)
    (hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (τ : Sr2lagTb) (hD : τ.lsD < lay.labS) (hR : τ.lsR < lay.labS) (hx : τ.dx < 17 ^ lay.dX)
    (hs : τ.lsD = τ.lsR) (hx0 : τ.dx ≠ 0) :
    sr2lsecMean lay uB τ ≤ sr2lsokJoF lay uB * sr2lsokQ (lay := lay) uB Y τ := by
  rw [sr2lsec_mean_eq hJ uB τ hD hR]
  exact mul_le_mul (sr2lsec_F_joint_le uB huB hmskF τ hD hs (sr2lsec_vec_ne_zero hx hx0))
    (sr2lsok_MeanO_le_Q uB huB Y hY hmskO hJ τ hD hR hx fun h => hx0 h.2)
    (sr2lsok_MeanO_nonneg uB τ) (sr2lsok_JoF_nonneg uB)

/-! ## 5. Code → vector glue -/

variable (lay) in
/-- The base tuple with donor `(ls, lt)`, receiver source label `(ap, sp, rl)`, `ltR`, `dx`, `dk`. -/
def sr2lsokTb (ls lt ap sp rl ltR dx dk : ℕ) : Sr2lagTb :=
  ⟨ls, lt, sr2lsokLs lay ap sp rl, ltR, dx, dk⟩

theorem sr2lsok_Psi_Tb (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) {ls lt ap sp rl ltR dx dk : ℕ}
    (hsp : sp < 17 ^ lay.SP) (hrl : rl < 2 ^ lay.RL) (β : ℕ) (j : ℕ → ZMod 17) :
    sr2lsecPsi (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl ltR dx dk) β j =
      sr2lsecPsi (lay := lay) uB Y (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β j := by
  unfold sr2lsecPsi sr2lsecKR sr2lsecKD sr2lsokTb
  simp only
  rw [sr2lsok_kap_Ls lay hsp hrl]

theorem sr2lsok_DSP_Tb {ls lt ap sp rl ltR dx dk : ℕ} (hsp : sp < 17 ^ lay.SP)
    (hrl : rl < 2 ^ lay.RL) :
    (fun s : Fin lay.SP => sr2lsecDSP lay (sr2lsokTb lay ls lt ap sp rl ltR dx dk) s.val) =
      fun s => sr2lagVec lay.SP sp s - sr2lagSPd lay ls s.val := by
  funext s
  unfold sr2lsecDSP sr2lsokTb
  simp only
  rw [sr2lsok_SPd_Ls lay hsp hrl]
  rfl

/-- **Code → vector glue** (main class). At a fixed donor `(ls, lt)`, fixed `ap`, `rl`, `ltR`, `dk`,
the per-tuple bounds summed over all codes `dx < 17^dX`, `sp < 17^SP` are at most
`17^{dX+SP} Π_β MainB_β`: the map `(dx, sp) ↦ (vec dx, ΔSP)` is injective. -/
theorem sr2lsok_vec_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (C : ℕ → ℚ)
    (hC : ∀ β < lay.nB, sr2lktSelMain (C β) (sr2ltkTab lay β) (uB β))
    (ls lt ap rl ltR dk : ℕ) (hrl : rl < 2 ^ lay.RL) :
    ∑ dx ∈ range (17 ^ lay.dX), ∑ sp ∈ range (17 ^ lay.SP),
        sr2lsokQ (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl ltR dx dk) ≤
      (17 : ℝ) ^ (lay.dX + lay.SP) *
        ∏ β ∈ range lay.nB, sr2lsecMainB (lay := lay) uB Y C (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β := by
  set τ0 := sr2lsokTb lay ls lt ap 0 0 ltR 0 0 with hτ0
  set H : (Fin lay.dX → ZMod 17) → (Fin lay.SP → ZMod 17) → ℝ := fun x y =>
    ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ0 β
      (fun c => sr2lsecMw lay x y (lay.off (·.nJ) β + c)) with hHdef
  have hH : ∀ x y, 0 ≤ H x y := fun x y =>
    prod_nonneg fun β hβ => sr2lsec_Psi_nonneg uB huB Y hY hmsk τ0 (mem_range.1 hβ) _
  refine le_trans ?_ (sr2lsec_O_class_le uB huB Y hY hmsk hJ C hC τ0)
  have hrow : ∀ dx ∈ range (17 ^ lay.dX), ∑ sp ∈ range (17 ^ lay.SP),
      sr2lsokQ (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl ltR dx dk) ≤
        ∑ y, H (sr2lagVec lay.dX dx) y := by
    intro dx _
    by_cases h0 : dx = 0
    · subst h0
      have e : ∀ sp ∈ range (17 ^ lay.SP),
          sr2lsokQ (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl ltR 0 dk) =
            H 0 (fun s => sr2lagVec lay.SP sp s - sr2lagSPd lay ls s.val) := by
        intro sp hsp
        unfold sr2lsokQ
        have h00 : (sr2lsokTb lay ls lt ap sp rl ltR 0 dk).dx = 0 := rfl
        rw [if_pos h00, sr2lsok_DSP_Tb (mem_range.1 hsp) hrl]
        exact prod_congr rfl fun β _ => sr2lsok_Psi_Tb uB Y (mem_range.1 hsp) hrl β _
      rw [sum_congr rfl e, sr2lsok_vec_zero]
      refine sr2lsok_sum_inj_le _ (fun sp s => sr2lagVec lay.SP sp s - sr2lagSPd lay ls s.val)
        (fun a ha b hb hab => sr2lsok_vec_inj ha hb (funext fun s => ?_)) (H 0) (hH 0)
      exact sub_left_inj.mp (congrFun hab s)
    · have e : ∀ sp ∈ range (17 ^ lay.SP),
          sr2lsokQ (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl ltR dx dk) =
            (∑ y, H (sr2lagVec lay.dX dx) y) / (17 : ℝ) ^ lay.SP := by
        intro sp hsp
        unfold sr2lsokQ
        rw [if_neg (show (sr2lsokTb lay ls lt ap sp rl ltR dx dk).dx ≠ 0 from h0)]
        refine congrArg (· / _) (sum_congr rfl fun y _ => prod_congr rfl fun β _ => ?_)
        exact sr2lsok_Psi_Tb uB Y (mem_range.1 hsp) hrl β _
      rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
  calc _ ≤ ∑ dx ∈ range (17 ^ lay.dX), ∑ y, H (sr2lagVec lay.dX dx) y := sum_le_sum hrow
    _ ≤ ∑ x, ∑ y, H x y := sr2lsok_sum_inj_le _ (sr2lagVec lay.dX)
        (fun a ha b hb h => sr2lsok_vec_inj ha hb h) (fun x => ∑ y, H x y)
        (fun x => sum_nonneg fun y _ => hH x y)

/-- **Equal-source glue**: at `lsR = lsD = ls`, fixed `ltR`, `dk`, the per-tuple bounds over the
codes `dx ≠ 0` sum to at most `17^dX Π_β MainB_β` (`ΔSP = 0`, only `Δx` varies). -/
theorem sr2lsok_joint_vec_le (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (C : ℕ → ℚ)
    (hC : ∀ β < lay.nB, sr2lktSelMain (C β) (sr2ltkTab lay β) (uB β)) (ls lt ltR dk : ℕ) :
    ∑ dx ∈ range (17 ^ lay.dX),
        (if dx = 0 then 0 else sr2lsokQ (lay := lay) uB Y ⟨ls, lt, ls, ltR, dx, dk⟩) ≤
      (17 : ℝ) ^ lay.dX *
        ∏ β ∈ range lay.nB, sr2lsecMainB (lay := lay) uB Y C ⟨ls, lt, ls, ltR, 0, 0⟩ β := by
  set τ0 : Sr2lagTb := ⟨ls, lt, ls, ltR, 0, 0⟩ with hτ0
  set H : (Fin lay.dX → ZMod 17) → (Fin lay.SP → ZMod 17) → ℝ := fun x y =>
    ∏ β ∈ range lay.nB, sr2lsecPsi (lay := lay) uB Y τ0 β
      (fun c => sr2lsecMw lay x y (lay.off (·.nJ) β + c)) with hHdef
  have hH : ∀ x y, 0 ≤ H x y := fun x y =>
    prod_nonneg fun β hβ => sr2lsec_Psi_nonneg uB huB Y hY hmsk τ0 (mem_range.1 hβ) _
  have hS : ∀ x, 0 ≤ ∑ y, H x y := fun x => sum_nonneg fun y _ => hH x y
  have hP : (0 : ℝ) < 17 ^ lay.SP := by positivity
  have hrow : ∀ dx ∈ range (17 ^ lay.dX),
      (if dx = 0 then 0 else sr2lsokQ (lay := lay) uB Y ⟨ls, lt, ls, ltR, dx, dk⟩) ≤
        (∑ y, H (sr2lagVec lay.dX dx) y) / (17 : ℝ) ^ lay.SP := by
    intro dx _
    split_ifs with h0
    · exact div_nonneg (hS _) hP.le
    · unfold sr2lsokQ
      have h1 : (⟨ls, lt, ls, ltR, dx, dk⟩ : Sr2lagTb).dx ≠ 0 := h0
      rw [if_neg h1]
      exact le_rfl
  have hcls := sr2lsec_O_class_le uB huB Y hY hmsk hJ C hC τ0
  calc _ ≤ ∑ dx ∈ range (17 ^ lay.dX), (∑ y, H (sr2lagVec lay.dX dx) y) / (17 : ℝ) ^ lay.SP :=
        sum_le_sum hrow
    _ = (∑ dx ∈ range (17 ^ lay.dX), ∑ y, H (sr2lagVec lay.dX dx) y) / (17 : ℝ) ^ lay.SP := by
        rw [sum_div]
    _ ≤ (∑ x, ∑ y, H x y) / (17 : ℝ) ^ lay.SP :=
        div_le_div_of_nonneg_right (sr2lsok_sum_inj_le _ (sr2lagVec lay.dX)
          (fun a ha b hb h => sr2lsok_vec_inj ha hb h) (fun x => ∑ y, H x y) hS) hP.le
    _ ≤ ((17 : ℝ) ^ (lay.dX + lay.SP) *
          ∏ β ∈ range lay.nB, sr2lsecMainB (lay := lay) uB Y C τ0 β) / (17 : ℝ) ^ lay.SP :=
        div_le_div_of_nonneg_right hcls hP.le
    _ = _ := by rw [pow_add]; field_simp

end Main

/-! ## 6. Code sums -/

section Codes

variable (lay : Sr2lakLay)

theorem sr2lsok_TbOf_code {a b e f x k : ℕ} (hb : b < lay.labT) (he : e < lay.labS)
    (hf : f < lay.labT) (hx : x < 17 ^ lay.dX) (hk : k < 17 ^ lay.dZ) :
    sr2lagTbOf lay (((((a * lay.labT + b) * lay.labS + e) * lay.labT + f) * 17 ^ lay.dX + x) *
      17 ^ lay.dZ + k) = ⟨a, b, e, f, x, k⟩ := by
  unfold sr2lagTbOf
  simp only [sr2lsok_div_eq hk, sr2lsok_mod_eq hk, sr2lsok_div_eq hx, sr2lsok_mod_eq hx,
    sr2lsok_div_eq hf, sr2lsok_mod_eq hf, sr2lsok_div_eq he, sr2lsok_mod_eq he,
    sr2lsok_div_eq hb, sr2lsok_mod_eq hb]

/-- **The code sum** as nested sums over the six fields. -/
theorem sr2lsok_code_sum (G : Sr2lagTb → ℝ) :
    ∑ c ∈ range (sr2lagNTb lay), G (sr2lagTbOf lay c) =
      ∑ a ∈ range lay.labS, ∑ b ∈ range lay.labT, ∑ e ∈ range lay.labS, ∑ f ∈ range lay.labT,
        ∑ x ∈ range (17 ^ lay.dX), ∑ k ∈ range (17 ^ lay.dZ), G ⟨a, b, e, f, x, k⟩ := by
  unfold sr2lagNTb
  rw [sr2lsok_sum_range_mul, sr2lsok_sum_range_mul, sr2lsok_sum_range_mul, sr2lsok_sum_range_mul,
    sr2lsok_sum_range_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => sum_congr rfl fun e he =>
    sum_congr rfl fun f hf => sum_congr rfl fun x hx => sum_congr rfl fun k hk => ?_
  rw [sr2lsok_TbOf_code lay (mem_range.1 hb) (mem_range.1 he) (mem_range.1 hf) (mem_range.1 hx)
    (mem_range.1 hk)]

variable {lay}

/-- **The donor class sum** at an in-range donor `(ls, lt)`, as a sum of tuple means. -/
theorem sr2lsok_sum_eq (u : ℕ → ℚ) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (p : ℕ)
    {ls lt : ℕ} (hls : ls < lay.labS) (hlt : lt < lay.labT) :
    ∑ c ∈ range (sr2lagNTb lay),
        (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt then
          sr2lateSec lay u c else 0) =
      ∑ e ∈ range lay.labS, ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
        ∑ k ∈ range (17 ^ lay.dZ),
          (if sr2lagTbOK (⟨ls, lt, e, f, x, k⟩ : Sr2lagTb) = true ∧
              sr2lattPop (⟨ls, lt, e, f, x, k⟩ : Sr2lagTb) = p then
            sr2lsecMean lay (fun β => u (lay.blkTy β)) ⟨ls, lt, e, f, x, k⟩ else 0) := by
  set G : Sr2lagTb → ℝ := fun τ =>
    if (sr2lagTbOK τ = true ∧ sr2lattPop τ = p) ∧ τ.lsD = ls ∧ τ.ltD = lt then
      sr2lsecMean lay (fun β => u (lay.blkTy β)) τ else 0 with hG
  have e1 : ∀ c, (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧
      (sr2lagTbOf lay c).ltD = lt then sr2lateSec lay u c else 0) = G (sr2lagTbOf lay c) := by
    intro c
    simp only [hG]
    by_cases h : (sr2lagTbOK (sr2lagTbOf lay c) = true ∧ sr2lattPop (sr2lagTbOf lay c) = p) ∧
        (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt
    · rw [if_pos h, if_pos (show sr2lattIn lay p c ∧ _ ∧ _ from h), sr2lsty_sec_eq u hty]
    · rw [if_neg h, if_neg (show ¬(sr2lattIn lay p c ∧ _ ∧ _) from h)]
  rw [sum_congr rfl fun c _ => e1 c, sr2lsok_code_sum]
  rw [sum_eq_single ls (fun a _ ha => sum_eq_zero fun b _ => sum_eq_zero fun e _ =>
      sum_eq_zero fun f _ => sum_eq_zero fun x _ => sum_eq_zero fun k _ => by simp [hG, ha])
    (fun h => absurd (mem_range.2 hls) h)]
  rw [sum_eq_single lt (fun b _ hb => sum_eq_zero fun e _ =>
      sum_eq_zero fun f _ => sum_eq_zero fun x _ => sum_eq_zero fun k _ => by simp [hG, hb])
    (fun h => absurd (mem_range.2 hlt) h)]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun k _ => ?_
  simp only [hG, and_self, and_true]

/-- `SecOK` from the in-range donors. -/
theorem sr2lsok_OK_of (u : ℕ → ℚ) (p : ℕ) (Bq : ℚ)
    (key : ∀ ls < lay.labS, ∀ lt < lay.labT, ∑ c ∈ range (sr2lagNTb lay),
      (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt then
        sr2lateSec lay u c else 0) ≤ (Bq : ℝ)) :
    Sr2lateSecOK lay u p Bq := by
  intro ls lt
  by_cases h : ls < lay.labS ∧ lt < lay.labT
  · exact key ls h.1 lt h.2
  · have h0 : ∑ c ∈ range (sr2lagNTb lay),
        (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt then
          sr2lateSec lay u c else 0) = 0 := by
      refine sum_eq_zero fun c hc => if_neg fun hh => h ?_
      obtain ⟨h1, h2⟩ := sr2late_tb_lt lay (mem_range.1 hc)
      exact ⟨hh.2.1 ▸ h1, hh.2.2 ▸ h2⟩
    rw [h0]
    refine le_trans (sum_nonneg fun c _ => ?_) (key 0 (sr2lalb_labS_pos lay) 0 (sr2lalb_labT_pos lay))
    split_ifs
    · exact sr2lateSec_nonneg (lay := lay) u c
    · exact le_rfl

end Codes

/-! ## 7. The rational restatements -/

section OK

variable {lay : Sr2lakLay}

variable (lay) in
/-- **Main-class donor bound** (real), two terms:
* receivers `lsR ≠ lsD` (over-counted to all `lsR`): `SepF · 2^RL · 17^dZ · 17^{dX+SP} ·
  Σ_{ap<2^AP} Σ_{ltR<labT} Π_β MainB_β(ls, lt, ap, ltR)`;
* receivers `lsR = lsD`, `Δx ≠ 0`: `JoF · 17^dZ · 17^dX · Σ_{ltR<labT} Π_β MainB_β(ls, lt, ls, ltR)`. -/
noncomputable def sr2lsokMainBnd (u : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (ls lt : ℕ) : ℝ :=
  sr2lsokSepF lay (fun β => u (lay.blkTy β)) Y *
    ((2 : ℝ) ^ lay.RL * (17 : ℝ) ^ lay.dZ * (17 : ℝ) ^ (lay.dX + lay.SP)) *
    ∑ ap ∈ range (2 ^ lay.AP), ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
      sr2lsecMainB (lay := lay) (fun β => u (lay.blkTy β)) Y C (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β +
  sr2lsokJoF lay (fun β => u (lay.blkTy β)) * ((17 : ℝ) ^ lay.dZ * (17 : ℝ) ^ lay.dX) *
    ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
      sr2lsecMainB (lay := lay) (fun β => u (lay.blkTy β)) Y C ⟨ls, lt, ls, ltR, 0, 0⟩ β

theorem sr2lsok_swap5 {A B C D E : Finset ℕ} (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, F a b c d e =
      ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, ∑ d ∈ D, ∑ a ∈ A, F a b c d e := by
  calc _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, F a b c d e := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ e ∈ E, F a b c d e :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ e ∈ E, F a b c d e :=
        sum_congr rfl fun b _ => sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ a ∈ A, F a b c d e :=
        sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := sum_congr rfl fun b _ => sum_congr rfl fun c _ => Finset.sum_comm

/-- **Main class (`p = 0`)**: `Sr2lateSecOK lay u 0 Bq` from the per-donor real bound. -/
theorem sr2lsok_main_OK (u : ℕ → ℚ) (hu : ∀ g, 0 ≤ u g)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j)
    (hmskF : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17)
    (hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (C : ℕ → ℚ) (hC : ∀ β < lay.nB, sr2lktSelMain (C β) (sr2ltkTab lay β) (u (lay.blkTy β)))
    (Bq : ℚ) (hB : ∀ ls < lay.labS, ∀ lt < lay.labT, sr2lsokMainBnd lay u Y C ls lt ≤ (Bq : ℝ)) :
    Sr2lateSecOK lay u 0 Bq := by
  refine sr2lsok_OK_of u 0 Bq fun ls hls lt hlt => ?_
  rw [sr2lsok_sum_eq u hty 0 hls hlt]
  set uB : ℕ → ℚ := fun β => u (lay.blkTy β) with huBdef
  have huB : ∀ β, 0 ≤ uB β := fun β => hu _
  have hSF := sr2lsok_SepF_nonneg (lay := lay) uB Y hY
  have hJF := sr2lsok_JoF_nonneg (lay := lay) uB
  have hQ := sr2lsok_Q_nonneg (lay := lay) uB huB Y hY hmskO
  refine le_trans ?_ (hB ls hls lt hlt)
  set A : ℕ → ℕ → ℕ → ℕ → ℝ := fun e f x k =>
    sr2lsokSepF lay uB Y * sr2lsokQ (lay := lay) uB Y ⟨ls, lt, e, f, x, k⟩ with hA
  set B : ℕ → ℕ → ℕ → ℕ → ℝ := fun e f x k =>
    if e = ls then (if x = 0 then 0 else
      sr2lsokJoF lay uB * sr2lsokQ (lay := lay) uB Y ⟨ls, lt, ls, f, x, k⟩) else 0 with hBdef
  calc _ ≤ ∑ e ∈ range lay.labS, ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
        ∑ k ∈ range (17 ^ lay.dZ), (A e f x k + B e f x k) := by
        refine sum_le_sum fun e he => sum_le_sum fun f hf => sum_le_sum fun x hx =>
          sum_le_sum fun k hk => ?_
        have hB0 : 0 ≤ B e f x k := by
          simp only [hBdef]; split_ifs
          · exact le_rfl
          · exact mul_nonneg hJF (hQ _)
          · exact le_rfl
        split_ifs with h
        · have hpop : ¬(ls = e ∧ x = 0) := fun hh => by
            have := h.2
            unfold sr2lattPop at this
            rw [if_pos hh] at this
            exact one_ne_zero this
          by_cases hs : ls = e
          · subst hs
            have hx0 : x ≠ 0 := fun h0 => hpop ⟨rfl, h0⟩
            have := sr2lsok_tuple_joint_le uB huB Y hY hmskF hmskO hJ ⟨ls, lt, ls, f, x, k⟩ hls hls
              (mem_range.1 hx) rfl hx0
            simp only [hA, hBdef, if_pos rfl, if_neg hx0]
            nlinarith [mul_nonneg hSF (hQ ⟨ls, lt, ls, f, x, k⟩)]
          · have := sr2lsok_tuple_sep_le uB huB Y hY hmskF hmskO hJ ⟨ls, lt, e, f, x, k⟩ hls
              (mem_range.1 he) (mem_range.1 hx) hs
            have hBe : B e f x k = 0 := by simp only [hBdef]; rw [if_neg (Ne.symm hs)]
            rw [hBe, add_zero]
            exact this
        · exact add_nonneg (mul_nonneg hSF (hQ _)) hB0
    _ = (∑ e ∈ range lay.labS, ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
          ∑ k ∈ range (17 ^ lay.dZ), A e f x k) +
        ∑ e ∈ range lay.labS, ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
          ∑ k ∈ range (17 ^ lay.dZ), B e f x k := by
        simp only [sum_add_distrib]
    _ ≤ _ := by
        unfold sr2lsokMainBnd
        refine add_le_add ?_ ?_
        · -- separated term, as before (all `lsR`)
          calc _ = sr2lsokSepF lay uB Y * ∑ ap ∈ range (2 ^ lay.AP), ∑ sp ∈ range (17 ^ lay.SP),
                ∑ rl ∈ range (2 ^ lay.RL), ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
                  ∑ k ∈ range (17 ^ lay.dZ),
                    sr2lsokQ (lay := lay) uB Y (sr2lsokTb lay ls lt ap sp rl f x k) := by
                simp only [hA, ← mul_sum]
                rw [sr2lsok_labS_sum lay (fun e => ∑ f ∈ range lay.labT, ∑ x ∈ range (17 ^ lay.dX),
                  ∑ k ∈ range (17 ^ lay.dZ), sr2lsokQ (lay := lay) uB Y ⟨ls, lt, e, f, x, k⟩)]
                rfl
            _ ≤ sr2lsokSepF lay uB Y * ∑ ap ∈ range (2 ^ lay.AP),
                ((2 : ℝ) ^ lay.RL * (17 : ℝ) ^ lay.dZ * (17 : ℝ) ^ (lay.dX + lay.SP)) *
                  ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
                    sr2lsecMainB (lay := lay) uB Y C (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun ap _ => ?_) hSF
                rw [sr2lsok_swap5]
                calc _ ≤ ∑ rl ∈ range (2 ^ lay.RL), ∑ f ∈ range lay.labT, ∑ k ∈ range (17 ^ lay.dZ),
                      (17 : ℝ) ^ (lay.dX + lay.SP) * ∏ β ∈ range lay.nB,
                        sr2lsecMainB (lay := lay) uB Y C (sr2lsokTb lay ls lt ap 0 0 f 0 0) β :=
                      sum_le_sum fun rl hrl => sum_le_sum fun f _ => sum_le_sum fun k _ =>
                        sr2lsok_vec_le uB huB Y hY hmskO hJ C hC ls lt ap rl f k (mem_range.1 hrl)
                  _ = _ := by
                      simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
                      push_cast
                      refine sum_congr rfl fun f _ => ?_
                      ring
            _ = _ := by
                rw [← mul_sum]
                ring
        · -- equal-source term: only `e = ls` and `x ≠ 0`
          rw [sum_eq_single ls (fun e _ he => sum_eq_zero fun f _ => sum_eq_zero fun x _ =>
              sum_eq_zero fun k _ => by simp only [hBdef]; rw [if_neg he])
            (fun h => absurd (mem_range.2 hls) h)]
          simp only [hBdef, if_pos rfl]
          calc _ = ∑ f ∈ range lay.labT, ∑ k ∈ range (17 ^ lay.dZ), sr2lsokJoF lay uB *
                ∑ x ∈ range (17 ^ lay.dX),
                  (if x = 0 then 0 else sr2lsokQ (lay := lay) uB Y ⟨ls, lt, ls, f, x, k⟩) := by
                refine sum_congr rfl fun f _ => ?_
                rw [Finset.sum_comm]
                refine sum_congr rfl fun k _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun x _ => ?_
                split_ifs <;> simp
            _ ≤ ∑ f ∈ range lay.labT, ∑ k ∈ range (17 ^ lay.dZ), sr2lsokJoF lay uB *
                ((17 : ℝ) ^ lay.dX * ∏ β ∈ range lay.nB,
                  sr2lsecMainB (lay := lay) uB Y C ⟨ls, lt, ls, f, 0, 0⟩ β) :=
                sum_le_sum fun f _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (sr2lsok_joint_vec_le uB huB Y hY hmskO hJ C hC ls lt f k) hJF
            _ = _ := by
                simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
                push_cast
                refine sum_congr rfl fun f _ => ?_
                ring

end OK

/-! ## 8. The pure class -/

section Pure

variable {lay : Sr2lakLay}

theorem sr2lsok_Psi_le_PureB (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (τ : Sr2lagTb) {β : ℕ}
    (hC : sr2lktSelPure (C β) (sr2ltkTab lay β) (uB β)) :
    sr2lsecPsi (lay := lay) uB Y τ β (fun _ => 0) ≤ sr2lsecPureB (lay := lay) uB Y C τ β := by
  unfold sr2lsecPsi sr2lsecPureB
  split_ifs
  · have h := sr2lkt_pure_mean_le hC
    calc (∑ p : Fin (lay.ty β).rho → ZMod 17, ((sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β)
            (sr2lktSh (sr2ltkTab lay β) (fun c => (fun _ => (0 : ZMod 17)) c.val) p) : ℚ) : ℝ)) /
          (17 : ℝ) ^ (lay.ty β).rho =
        (((∑ p : Fin (sr2ltkTab lay β).rho → ZMod 17, sr2lktG (sr2lktMsk (sr2ltkTab lay β)) (uB β)
            (sr2lktSh (sr2ltkTab lay β) 0 p)) / 17 ^ (sr2ltkTab lay β).rho : ℚ) : ℝ) := by
          push_cast; rfl
      _ ≤ _ := by exact_mod_cast h
  · exact le_rfl

theorem sr2lsok_PureB_nonneg (uB : ℕ → ℚ) (huB : ∀ β, 0 ≤ uB β) (Y : ℕ → ℕ → ℝ)
    (hY : ∀ β j, 0 < Y β j) (hmsk : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (C : ℕ → ℚ)
    (τ : Sr2lagTb) {β : ℕ} (hβ : β < lay.nB) (hC : sr2lktSelPure (C β) (sr2ltkTab lay β) (uB β)) :
    0 ≤ sr2lsecPureB (lay := lay) uB Y C τ β :=
  (sr2lsec_Psi_nonneg uB huB Y hY hmsk τ hβ _).trans (sr2lsok_Psi_le_PureB uB Y C τ hC)

variable (lay) in
/-- **Pure-class donor bound** (real): `17^dZ · Σ_{ltR < labT} Π_β PureB_β(ls, lt, ls, ltR)`. -/
noncomputable def sr2lsokPureBnd (u : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (ls lt : ℕ) : ℝ :=
  (17 : ℝ) ^ lay.dZ * ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
    sr2lsecPureB (lay := lay) (fun β => u (lay.blkTy β)) Y C ⟨ls, lt, ls, ltR, 0, 0⟩ β

/-- **Pure class (`p = 1`)**: `Sr2lateSecOK lay u 1 Bq` from the per-donor real bound. -/
theorem sr2lsok_pure_OK (u : ℕ → ℚ) (hu : ∀ g, 0 ≤ u g)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j)
    (hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (C : ℕ → ℚ) (hC : ∀ β < lay.nB, sr2lktSelPure (C β) (sr2ltkTab lay β) (u (lay.blkTy β)))
    (Bq : ℚ) (hB : ∀ ls < lay.labS, ∀ lt < lay.labT, sr2lsokPureBnd lay u Y C ls lt ≤ (Bq : ℝ)) :
    Sr2lateSecOK lay u 1 Bq := by
  refine sr2lsok_OK_of u 1 Bq fun ls hls lt hlt => ?_
  rw [sr2lsok_sum_eq u hty 1 hls hlt]
  set uB : ℕ → ℚ := fun β => u (lay.blkTy β) with huBdef
  have huB : ∀ β, 0 ≤ uB β := fun β => hu _
  refine le_trans ?_ (hB ls hls lt hlt)
  -- only `e = ls` and `x = 0` contribute
  rw [sum_eq_single ls (fun e _ he => sum_eq_zero fun f _ => sum_eq_zero fun x _ =>
      sum_eq_zero fun k _ => if_neg fun h => by
        have hp := h.2
        unfold sr2lattPop at hp
        split_ifs at hp with hh
        exact he hh.1.symm)
    (fun h => absurd (mem_range.2 hls) h)]
  have hx0 : (0 : ℕ) ∈ range (17 ^ lay.dX) := mem_range.2 (by positivity)
  rw [sum_congr rfl fun f _ => sum_eq_single 0 (fun x _ hx => sum_eq_zero fun k _ => if_neg fun h => by
        have hp := h.2
        unfold sr2lattPop at hp
        split_ifs at hp with hh
        exact hx hh.2)
    (fun h => absurd hx0 h)]
  unfold sr2lsokPureBnd
  rw [mul_sum]
  refine sum_le_sum fun f hf => ?_
  calc _ ≤ ∑ k ∈ range (17 ^ lay.dZ), ∏ β ∈ range lay.nB,
        sr2lsecPureB (lay := lay) uB Y C ⟨ls, lt, ls, f, 0, 0⟩ β := by
        refine sum_le_sum fun k hk => ?_
        split_ifs with h
        · set τ : Sr2lagTb := ⟨ls, lt, ls, f, 0, k⟩ with hτ
          have hv : sr2lagVec lay.dX τ.dx = 0 := sr2lsok_vec_zero _
          rw [sr2lsec_mean_eq hJ uB τ hls hls, sr2lsec_F_pure_eq uB τ rfl hv, one_mul]
          exact sr2lsec_O_pure_le uB huB Y hY hmskO hJ τ rfl hv
            (sr2lsec_Wv_ne_zero_pure τ h.1 rfl rfl hlt (mem_range.1 hf) (mem_range.1 hk)) C hC
        · exact prod_nonneg fun β hβ =>
            sr2lsok_PureB_nonneg uB huB Y hY hmskO C _ (mem_range.1 hβ) (hC β (mem_range.1 hβ))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl

end Pure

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
# Affine kind, `hBq`: the receiver sums (`ModSr2LayAffineKindTestsBqRcv`)

Prefix `sr2lbq`. The receiver sums of the section bounds factor per block (the keys of block `β`
read disjoint label bits):

* `sr2lbq_count_le`, `sr2lbq_sum_prod_le` (generic): words with an injective bit reading; fixing
  the bits of `P β` for `β ∈ T` leaves `≤ 2^{|I| − Σ_T |P β|}` words, so
  `Σ_x Π_β (E_β x ? A_β : S_β) ≤ 2^{|I|} Π_β (2^{-|P β|} A_β + S_β)`;
* `sr2lbq_rcv1` (main class, `lsR ≠ lsD` term): `Σ_{ap, ltR} Π_β f_β(τ0) ≤
  2^AP · labT · Π_β (2^{-(ap_β + tp_β)} A_β + S_β)`;
* `sr2lbq_rcv2` (`lsR = lsD` term, pure class): `Σ_{ltR} Π_β f_β(⟨ls, lt, ls, ltR, 0, 0⟩) ≤
  labT · Π_β (2^{-tp_β} A_β + S_β)`,

where `f_β τ = if KR τ β = KD τ β then A_β else S_β` (the shape of `MainB`, `PureB`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset


section Count
variable {α I : Type*} [Fintype I] [DecidableEq I]

theorem sr2lbq_count_le (X : Finset α) (bf : α → I → Bool) (hinj : Set.InjOn bf X)
    (P : Finset I) (b : I → Bool) :
    (X.filter fun x => ∀ i ∈ P, bf x i = b i).card ≤ 2 ^ (Fintype.card I - P.card) := by
  have hle : (X.filter fun x => ∀ i ∈ P, bf x i = b i).card ≤
      Fintype.card ({i // i ∉ P} → Bool) := by
    refine Finset.card_le_card_of_injOn (fun x => fun i : {i // i ∉ P} => bf x i.1)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    apply hinj hx.1 hy.1
    funext i
    by_cases hi : i ∈ P
    · rw [hx.2 i hi, hy.2 i hi]
    · exact congrFun hxy ⟨i, hi⟩
  have hc : Fintype.card {i // i ∉ P} = Fintype.card I - P.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fintype.card_fun, Fintype.card_bool, hc] at hle
  exact hle

theorem sr2lbq_sum_prod_le [DecidableEq α] (X : Finset α) (bf : α → I → Bool) (hinj : Set.InjOn bf X)
    (b : I → Bool) (nB : ℕ) (P : ℕ → Finset I)
    (hdisj : ∀ β < nB, ∀ γ < nB, β ≠ γ → Disjoint (P β) (P γ))
    (E : ℕ → α → Prop) [∀ β, DecidablePred (E β)]
    (hE : ∀ β < nB, ∀ x ∈ X, E β x → ∀ i ∈ P β, bf x i = b i)
    (A S : ℕ → ℝ) (hA : ∀ β, 0 ≤ A β) (hS : ∀ β, 0 ≤ S β) :
    ∑ x ∈ X, ∏ β ∈ range nB, (if E β x then A β else S β) ≤
      2 ^ Fintype.card I * ∏ β ∈ range nB, ((2 : ℝ)⁻¹ ^ (P β).card * A β + S β) := by
  have h1 : ∀ x, ∏ β ∈ range nB, (if E β x then A β else S β) ≤
      ∏ β ∈ range nB, ((if E β x then A β else 0) + S β) := fun x =>
    prod_le_prod (fun β _ => by split_ifs <;> simp [hA, hS]) fun β _ => by
      split_ifs <;> simp [hA, hS]
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  simp_rw [prod_add, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun T hT => ?_
  have hTs : T ⊆ range nB := mem_powerset.1 hT
  -- Σ_x Π_T ite · Π_rest S
  rw [← sum_mul]
  have hcnt : ∑ x ∈ X, ∏ β ∈ T, (if E β x then A β else 0) ≤
      (∏ β ∈ T, A β) * (2 : ℝ) ^ (Fintype.card I - (T.biUnion P).card) := by
    have e : ∀ x, ∏ β ∈ T, (if E β x then A β else 0) =
        if (∀ β ∈ T, E β x) then ∏ β ∈ T, A β else 0 := fun x => prod_ite_zero
    simp_rw [e]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun β _ => hA β)
    have hsub : (X.filter fun x => ∀ β ∈ T, E β x) ⊆
        X.filter fun x => ∀ i ∈ T.biUnion P, bf x i = b i := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, fun i hi => ?_⟩
      obtain ⟨β, hβ, hi⟩ := mem_biUnion.1 hi
      exact hE β (mem_range.1 (hTs hβ)) x hx.1 (hx.2 β hβ) i hi
    have := (card_le_card hsub).trans (sr2lbq_count_le X bf hinj (T.biUnion P) b)
    exact_mod_cast this
  have hcard : (T.biUnion P).card = ∑ β ∈ T, (P β).card := by
    refine card_biUnion fun β hβ γ hγ hne => hdisj β (mem_range.1 (hTs hβ)) γ
      (mem_range.1 (hTs hγ)) hne
  have hle : (T.biUnion P).card ≤ Fintype.card I := card_le_univ _
  have hpow : (2 : ℝ) ^ (Fintype.card I - (T.biUnion P).card) =
      2 ^ Fintype.card I * (2 : ℝ)⁻¹ ^ (T.biUnion P).card := by
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hle, inv_pow]
  rw [hpow, hcard] at hcnt
  have hSn : 0 ≤ ∏ β ∈ range nB \ T, S β := prod_nonneg fun β _ => hS β
  calc (∑ x ∈ X, ∏ β ∈ T, (if E β x then A β else 0)) * ∏ β ∈ range nB \ T, S β
      ≤ (∏ β ∈ T, A β) * (2 ^ Fintype.card I * (2 : ℝ)⁻¹ ^ (∑ β ∈ T, (P β).card)) *
          ∏ β ∈ range nB \ T, S β := mul_le_mul_of_nonneg_right hcnt hSn
    _ = 2 ^ Fintype.card I * ((∏ β ∈ T, (2 : ℝ)⁻¹ ^ (P β).card * A β) *
          ∏ β ∈ range nB \ T, S β) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        ring


end Count

/-! ## Offsets -/

section Off

variable (lay : Sr2lakLay)

theorem sr2lbq_off_succ (f : Sr2lakTy → ℕ) (β : ℕ) :
    lay.off f (β + 1) = lay.off f β + f (lay.ty β) := by
  unfold Sr2lakLay.off; rw [sum_range_succ]

theorem sr2lbq_off_mono (f : Sr2lakTy → ℕ) {β γ : ℕ} (h : β ≤ γ) : lay.off f β ≤ lay.off f γ := by
  unfold Sr2lakLay.off
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

theorem sr2lbq_off_end (f : Sr2lakTy → ℕ) {β : ℕ} (hβ : β < lay.nB) :
    lay.off f β + f (lay.ty β) ≤ lay.tot f := by
  rw [← sr2lbq_off_succ]; exact sr2lbq_off_mono lay f hβ

theorem sr2lbq_off_disj (f : Sr2lakTy → ℕ) {β γ : ℕ} (h : β < γ) :
    lay.off f β + f (lay.ty β) ≤ lay.off f γ := by
  rw [← sr2lbq_off_succ]; exact sr2lbq_off_mono lay f h

/-- The positions `[off β, off β + w β)` shifted by `s`, inside `Fin m`. -/
def sr2lbqPos (f : Sr2lakTy → ℕ) (s m β : ℕ) : Finset (Fin m) :=
  univ.filter fun i => s + lay.off f β ≤ i.val ∧ i.val < s + lay.off f β + f (lay.ty β)

theorem sr2lbqPos_card (f : Sr2lakTy → ℕ) (s m β : ℕ)
    (h : s + lay.off f β + f (lay.ty β) ≤ m) : (sr2lbqPos lay f s m β).card = f (lay.ty β) := by
  have : sr2lbqPos lay f s m β = (range (f (lay.ty β))).attach.image
      (fun i => (⟨s + lay.off f β + i.1, by have := mem_range.1 i.2; omega⟩ : Fin m)) := by
    ext ⟨i, hi⟩
    simp only [sr2lbqPos, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
      Subtype.exists, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨i - (s + lay.off f β), by omega, by omega⟩
    · rintro ⟨a, ha, -, rfl⟩; omega
  rw [this, card_image_of_injective _ (fun a b hab => by
    simp only [Fin.mk.injEq] at hab; exact Subtype.ext (by omega)), card_attach, card_range]

theorem sr2lbqPos_disj (f : Sr2lakTy → ℕ) (s m : ℕ) {β γ : ℕ} (hne : β ≠ γ) :
    Disjoint (sr2lbqPos lay f s m β) (sr2lbqPos lay f s m γ) := by
  rw [disjoint_left]
  intro i hi hj
  simp only [sr2lbqPos, mem_filter, mem_univ, true_and] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := sr2lbq_off_disj lay f h; omega
  · have := sr2lbq_off_disj lay f h; omega

end Off

/-! ## Bit readings -/

theorem sr2lbq_bits_inj {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ i : Fin m, a.testBit i.val = b.testBit i.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem sr2lbq_TPb (lay : Sr2lakLay) (lt j : ℕ) : sr2lagTPb lay lt j = lt.testBit (lay.RT + j) := by
  unfold sr2lagTPb; rw [Nat.testBit_div_two_pow, add_comm]

theorem sr2lbq_labT (lay : Sr2lakLay) : lay.labT = 2 ^ (lay.RT + lay.TP) := by
  unfold Sr2lakLay.labT; rw [pow_add, mul_comm]

/-! ## The two receiver sums -/

section Rcv

variable {lay : Sr2lakLay}

theorem sr2lbq_pos_tp {β : ℕ} (hβ : β < lay.nB) :
    lay.RT + lay.off (·.tp) β + (lay.ty β).tp ≤ lay.RT + lay.TP := by
  have := sr2lbq_off_end lay (·.tp) hβ
  unfold Sr2lakLay.TP; omega

theorem sr2lbq_pos_ap {β : ℕ} (hβ : β < lay.nB) :
    0 + lay.off (·.ap) β + (lay.ty β).ap ≤ lay.AP := by
  have := sr2lbq_off_end lay (·.ap) hβ
  unfold Sr2lakLay.AP; omega

/-- **Receiver sum, equal source labels** (`lsR = lsD`): only the `tp` bits are matched. -/
theorem sr2lbq_rcv2 (A S : ℕ → ℝ) (hA : ∀ β, 0 ≤ A β) (hS : ∀ β, 0 ≤ S β) (ls lt : ℕ) :
    ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
        (if sr2lsecKR lay ⟨ls, lt, ls, ltR, 0, 0⟩ β = sr2lsecKD lay ⟨ls, lt, ls, ltR, 0, 0⟩ β
          then A β else S β) ≤
      (lay.labT : ℝ) * ∏ β ∈ range lay.nB, ((2 : ℝ)⁻¹ ^ (lay.ty β).tp * A β + S β) := by
  have hinj : Set.InjOn (fun (ltR : ℕ) (i : Fin (lay.RT + lay.TP)) => ltR.testBit i.val)
      (range lay.labT : Finset ℕ) := by
    intro a ha b hb hab
    rw [coe_range, Set.mem_Iio, sr2lbq_labT] at ha hb
    exact sr2lbq_bits_inj ha hb fun i => congrFun hab i
  have h := sr2lbq_sum_prod_le (range lay.labT)
    (fun (ltR : ℕ) (i : Fin (lay.RT + lay.TP)) => ltR.testBit i.val) hinj
    (fun i => lt.testBit i.val) lay.nB
    (fun β => sr2lbqPos lay (·.tp) lay.RT (lay.RT + lay.TP) β)
    (fun β _ γ _ hne => sr2lbqPos_disj lay _ _ _ hne)
    (fun β ltR => sr2lsecKR lay ⟨ls, lt, ls, ltR, 0, 0⟩ β = sr2lsecKD lay ⟨ls, lt, ls, ltR, 0, 0⟩ β)
    (fun β hβ ltR _ hE i hi => by
      have hk := (sr2lsec_kap_eq lay ls ltR ls lt β hE).2
      simp only [sr2lbqPos, mem_filter, mem_univ, true_and] at hi
      have := hk (i.val - lay.RT - lay.off (·.tp) β) (by omega)
      rw [sr2lbq_TPb, sr2lbq_TPb, show lay.RT + (lay.off (·.tp) β +
        (i.val - lay.RT - lay.off (·.tp) β)) = i.val by omega] at this
      exact this) A S hA hS
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin, sr2lbq_labT]
  push_cast
  congr 1
  refine prod_congr rfl fun β hβ => ?_
  rw [sr2lbqPos_card lay _ _ _ _ (sr2lbq_pos_tp (mem_range.1 hβ))]

/-- Bit reading of a receiver `(ap, ltR)`. -/
def sr2lbqBf (lay : Sr2lakLay) (x : ℕ × ℕ) : Fin lay.AP ⊕ Fin (lay.RT + lay.TP) → Bool
  | Sum.inl i => x.1.testBit i.val
  | Sum.inr i => x.2.testBit i.val

/-- The donor's bits. -/
def sr2lbqB (lay : Sr2lakLay) (ls lt : ℕ) : Fin lay.AP ⊕ Fin (lay.RT + lay.TP) → Bool
  | Sum.inl i => sr2lagAPb lay ls i.val
  | Sum.inr i => lt.testBit i.val

/-- The key positions of block `β`. -/
def sr2lbqP (lay : Sr2lakLay) (β : ℕ) : Finset (Fin lay.AP ⊕ Fin (lay.RT + lay.TP)) :=
  (sr2lbqPos lay (·.ap) 0 lay.AP β).disjSum (sr2lbqPos lay (·.tp) lay.RT (lay.RT + lay.TP) β)

/-- **Receiver sum, all source labels**: the `ap` and `tp` bits are matched. -/
theorem sr2lbq_rcv1 (A S : ℕ → ℝ) (hA : ∀ β, 0 ≤ A β) (hS : ∀ β, 0 ≤ S β) (ls lt : ℕ) :
    ∑ ap ∈ range (2 ^ lay.AP), ∑ ltR ∈ range lay.labT, ∏ β ∈ range lay.nB,
        (if sr2lsecKR lay (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β =
            sr2lsecKD lay (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β then A β else S β) ≤
      (2 : ℝ) ^ lay.AP * (lay.labT : ℝ) *
        ∏ β ∈ range lay.nB, ((2 : ℝ)⁻¹ ^ ((lay.ty β).ap + (lay.ty β).tp) * A β + S β) := by
  have hinj : Set.InjOn (sr2lbqBf lay) (range (2 ^ lay.AP) ×ˢ range lay.labT : Finset (ℕ × ℕ)) := by
    intro a ha b hb hab
    rw [coe_product, coe_range, coe_range, Set.mem_prod, Set.mem_Iio, Set.mem_Iio,
      sr2lbq_labT] at ha hb
    exact Prod.ext (sr2lbq_bits_inj ha.1 hb.1 fun i => congrFun hab (Sum.inl i))
      (sr2lbq_bits_inj ha.2 hb.2 fun i => congrFun hab (Sum.inr i))
  have hdisj : ∀ β < lay.nB, ∀ γ < lay.nB, β ≠ γ → Disjoint (sr2lbqP lay β) (sr2lbqP lay γ) := by
    intro β _ γ _ hne
    rw [disjoint_left]
    rintro (i | i) hi hj
    · simp only [sr2lbqP, inl_mem_disjSum] at hi hj
      exact disjoint_left.1 (sr2lbqPos_disj lay _ _ _ hne) hi hj
    · simp only [sr2lbqP, inr_mem_disjSum] at hi hj
      exact disjoint_left.1 (sr2lbqPos_disj lay _ _ _ hne) hi hj
  have hAPb : ∀ ap j, sr2lagAPb lay (sr2lsokLs lay ap 0 0) j = ap.testBit j := fun ap j =>
    sr2lsok_APb_Ls lay (by positivity) (by positivity) j
  have h := sr2lbq_sum_prod_le (range (2 ^ lay.AP) ×ˢ range lay.labT) (sr2lbqBf lay) hinj
    (sr2lbqB lay ls lt) lay.nB (sr2lbqP lay) hdisj
    (fun β x => sr2lsecKR lay (sr2lsokTb lay ls lt x.1 0 0 x.2 0 0) β =
      sr2lsecKD lay (sr2lsokTb lay ls lt x.1 0 0 x.2 0 0) β)
    (fun β hβ x _ hE i hi => by
      have hk := sr2lsec_kap_eq lay _ _ ls lt β hE
      rcases i with i | i
      · simp only [sr2lbqP, inl_mem_disjSum, sr2lbqPos, mem_filter, mem_univ, true_and] at hi
        have := hk.1 (i.val - lay.off (·.ap) β) (by omega)
        rw [show lay.off (·.ap) β + (i.val - lay.off (·.ap) β) = i.val by omega] at this
        simp only [sr2lbqBf, sr2lbqB]
        rw [← hAPb]
        exact this
      · simp only [sr2lbqP, inr_mem_disjSum, sr2lbqPos, mem_filter, mem_univ, true_and] at hi
        have := hk.2 (i.val - lay.RT - lay.off (·.tp) β) (by omega)
        rw [sr2lbq_TPb, sr2lbq_TPb, show lay.RT + (lay.off (·.tp) β +
          (i.val - lay.RT - lay.off (·.tp) β)) = i.val by omega] at this
        exact this) A S hA hS
  rw [← sum_product' (s := range (2 ^ lay.AP)) (t := range lay.labT)
    (f := fun ap ltR => ∏ β ∈ range lay.nB,
        (if sr2lsecKR lay (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β =
            sr2lsecKD lay (sr2lsokTb lay ls lt ap 0 0 ltR 0 0) β then A β else S β))]
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add, sr2lbq_labT]
  push_cast
  congr 1
  refine prod_congr rfl fun β hβ => ?_
  rw [sr2lbqP, card_disjSum, sr2lbqPos_card lay _ _ _ _ (sr2lbq_pos_ap (mem_range.1 hβ)),
    sr2lbqPos_card lay _ _ _ _ (sr2lbq_pos_tp (mem_range.1 hβ))]

end Rcv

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
# Affine moments: the checker link (`ModSr2LayAffineKindMomLink`)

**New constraint from main:** the estimator must be
rational (`ModSr2LayAffineKindRat`: `sr2lakrPotQ T θ`, `sr2lakr_pot_final`). Tests `T_i` and
allowances `θ_i` must be rationals; `b_i = Cslack·popN·2^{-S_i}` is only the real bound behind
`θ_i ≥ b_i`, which `sr2lakr_rat_upper` supplies within a factor `1+1/n²`. To feed the derand
estimator, the `E`/`P` means here must be rescaled over the seed space `Fin K → Fin D`. The
decoder must make the in-block entries uniform and independent, e.g. digits equal to the entries.

Pitfalls: the checker casts `List ℕ → List ℚ` through the list monad, so use
`simp only [bind_pure_comp, List.map_eq_map]`, not a custom `rw`. `if … && …` in the checker is a
`Bool` condition: rewrite with `sr2lkl_ite_add` and `exact`, not `split_ifs` (the hidden `0 +`
in folds breaks `simp_all`). In `sr2lkb_row_sum`, `exact Equiv.sum_comp (Equiv.addRight (Pi.single …))`
times out in `whnf`: `set c := Pi.single …` first.

* `sr2lkl_joint_lookup`, `sr2lkl_sep_lookup`: for `u ∈ powers`,
  `srLookupQ (srEvalMaskSection q sites scales powers).jointVals u = Σ_i m_i srLg(scale/θJ_i)` and
  `….sepVals u = Σ_i [rs_i > 0 ∧ z_i > 0] m_i srLg(z_i · mass / rs_i)` with
  `rs_i = Σ_j m_j z_j θS_ij / scale` (list form, then `Fin n` form for `sites = ofFn (msk, m)`).
-/

namespace APSPResearch.Modular.SharedRows

open APSPResearch.Modular
open scoped BigOperators
open Finset

/-! ## Generic list folds -/

/-- A fold whose step adds a per-column increment, over a list mapped from `P`. -/
theorem sr2lkl_foldl_map {α X : Type*} (P : List α) (step : List ℚ → X → List ℚ) (v : X → α → ℚ)
    (hstep : ∀ x (F : α → ℚ), step (P.map F) x = P.map fun t => F t + v x t)
    (xs : List X) (F : α → ℚ) :
    xs.foldl step (P.map F) = P.map fun t => F t + (xs.map fun x => v x t).sum := by
  induction xs generalizing F with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, hstep, ih]
    congr 1; funext t; simp [List.sum_cons]; ring


/-- Lookup in a table `zip P (P.map h)` at a member key. -/
theorem sr2lkl_lookup_zip (P : List ℚ) (h : ℚ → ℚ) {u : ℚ} (hu : u ∈ P) :
    srLookupQ (List.zip P (P.map h)) u = h u := by
  unfold srLookupQ
  induction P with
  | nil => simp at hu
  | cons t P ih =>
    by_cases htu : t = u
    · subst htu; simp
    · have hu' : u ∈ P := by
        rcases List.mem_cons.mp hu with h1 | h1
        · exact absurd h1.symm htu
        · exact h1
      simpa [htu] using ih hu'

theorem sr2lkl_mem_dedup {u : ℚ} {xs : List ℚ} (hu : u ∈ xs) : u ∈ srDedupQ xs := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    unfold srDedupQ
    by_cases hc : xs.contains x
    · rw [ite_cond_eq_true _ _ (by simpa using hc)]
      rcases List.mem_cons.mp hu with h1 | h1
      · subst h1; exact ih (by simpa using hc)
      · exact ih h1
    · rw [ite_cond_eq_false _ _ (by simpa using hc)]
      rcases List.mem_cons.mp hu with h1 | h1
      · subst h1; simp
      · exact List.mem_cons_of_mem _ (ih h1)

/-! ## Single-power θ numerators and scales -/

/-- Joint θ numerator of a site with mask `r` at power `u`. -/
def sr2lklThJ (q : ℕ) (u : ℚ) (r : ℕ) : ℕ :=
  (srThetaNums q r (srMaskBits q r) true [srPowTable q (srFactorNum u)]).headD 0

/-- Separated θ numerator for target mask `r` and source mask `s` at power `u`. -/
def sr2lklThS (q : ℕ) (u : ℚ) (r s : ℕ) : ℕ :=
  (srThetaNums q r (srMaskBits q s) false [srPowTable q (srFactorNum u)]).headD 0

/-- The scale vector the checker uses at power `t`. -/
def sr2lklZ (scales : List (ℚ × List ℚ)) (t : ℚ) : List ℚ :=
  match scales.find? fun (p, _) => p == t with
  | some (_, z) => z
  | none => []

theorem sr2lkl_thetaNums_eval (q r : ℕ) (sBits : List ℕ) (joint : Bool) (P : List ℚ) :
    srThetaNums q r sBits joint (P.map fun t => srPowTable q (srFactorNum t)) =
      P.map fun t => (srThetaNums q r sBits joint [srPowTable q (srFactorNum t)]).headD 0 :=
  sr2lkt_thetaNums_map_single q r sBits joint P _

/-! ## The link, list form -/

/-- **Joint values** for a general site list: `O(u) = Σ_i m_i srLg(scale / θJ_i)`. -/
theorem sr2lkl_joint_lookup (q : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) :
    srLookupQ (srEvalMaskSection q sites scales powers).jointVals u =
      (sites.map fun x => x.2 * srLg ((srScale : ℚ) / (sr2lklThJ q u x.1 : ℚ))).sum := by
  simp only [srEvalMaskSection]
  rw [sr2lkl_foldl_map (srDedupQ powers) _
    (fun (x : ℕ × ℚ × List ℕ) t => x.2.1 * srLg ((srScale : ℚ) /
      ((srThetaNums q x.1 x.2.2 true [srPowTable q (srFactorNum t)]).headD 0 : ℚ)))]
  · rw [sr2lkl_lookup_zip _ _ (sr2lkl_mem_dedup hu)]
    simp [List.map_map, Function.comp_def, sr2lklThJ]
  · rintro ⟨r, m, bs⟩ F
    simp only
    rw [sr2lkl_thetaNums_eval]
    simp only [bind_pure_comp, List.map_eq_map, List.map_map]
    rw [sr2lkt_zipWith_map]
    rfl

theorem sr2lkl_mass_eq (sites : List (ℕ × ℚ)) :
    sites.foldl (fun acc (_, m) => acc + m) (0 : ℚ) = (sites.map Prod.snd).sum := by
  suffices h : ∀ a : ℚ, sites.foldl (fun acc (_, m) => acc + m) a = a + (sites.map Prod.snd).sum by
    simpa using h 0
  induction sites with
  | nil => intro a; simp
  | cons x sites ih => intro a; rw [List.foldl_cons, ih]; simp [List.sum_cons]; ring

theorem sr2lkl_ite_add (c : Bool) (s a : ℚ) :
    (if c = true then s + a else s) = s + (if c = true then a else 0) := by
  cases c <;> simp

/-- Row sum `rs_i = Σ_j m_j z_j θS_ij / scale` of the separated score at power `u`. -/
def sr2lklRow (q : ℕ) (u : ℚ) (scales : List (ℚ × List ℚ)) (sites : List (ℕ × ℚ)) (r : ℕ) : ℚ :=
  (sites.zipIdx.map fun y => y.1.2 * ((sr2lklZ scales u).getD y.2 0) *
    ((sr2lklThS q u r y.1.1 : ℚ) / (srScale : ℚ))).sum

/-- **Separated values** for a general site list:
`D(u) = Σ_i [rs_i > 0 ∧ z_i > 0] m_i srLg(z_i · mass / rs_i)`. -/
theorem sr2lkl_sep_lookup (q : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) :
    srLookupQ (srEvalMaskSection q sites scales powers).sepVals u =
      (sites.zipIdx.map fun x =>
        if 0 < sr2lklRow q u scales sites x.1.1 ∧ 0 < (sr2lklZ scales u).getD x.2 0 then
          x.1.2 * srLg ((sr2lklZ scales u).getD x.2 0 * (sites.map Prod.snd).sum /
            sr2lklRow q u scales sites x.1.1)
        else 0).sum := by
  simp only [srEvalMaskSection]
  rw [sr2lkl_foldl_map (srDedupQ powers) _
    (fun (x : (ℕ × ℚ × List ℕ) × ℕ) t =>
      let rs := ((sites.map fun (r, m) => (r, m, srMaskBits q r)).zipIdx.map fun y =>
        y.1.2.1 * ((sr2lklZ scales t).getD y.2 0) *
          (((srThetaNums q x.1.1 y.1.2.2 false [srPowTable q (srFactorNum t)]).headD 0 : ℚ) /
            (srScale : ℚ))).sum
      if (rs > 0 && (sr2lklZ scales t).getD x.2 0 > 0) = true then
        x.1.2.1 * srLg ((sr2lklZ scales t).getD x.2 0 *
          sites.foldl (fun acc (_, m) => acc + m) (0 : ℚ) / rs)
      else 0)]
  · rw [sr2lkl_lookup_zip _ _ (sr2lkl_mem_dedup hu), sr2lkl_mass_eq]
    simp only [zero_add, List.zipIdx_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp, Prod.map, id, sr2lklRow, sr2lklThS, gt_iff_lt, Bool.and_eq_true,
      decide_eq_true_eq]
    rfl
  · rintro ⟨⟨r, m, bs⟩, i⟩ F
    simp only
    rw [sr2lkl_foldl_map (srDedupQ powers) _
      (fun (y : (ℕ × ℚ × List ℕ) × ℕ) t => y.1.2.1 * ((sr2lklZ scales t).getD y.2 0) *
          (((srThetaNums q r y.1.2.2 false [srPowTable q (srFactorNum t)]).headD 0 : ℚ) /
            (srScale : ℚ)))]
    · rw [List.zip_map', sr2lkt_zipWith_map]
      congr 1; funext t
      simp only [zero_add]
      exact sr2lkl_ite_add _ _ _
    · rintro ⟨⟨r', n, sBs⟩, j⟩ G
      simp only
      rw [sr2lkl_thetaNums_eval, List.zip_map', sr2lkt_zipWith_map]
      rfl

/-! ## The link, `Fin` form (`sites = ofFn (msk, m)`) -/

theorem sr2lkl_zipIdx_ofFn {X : Type*} {k : ℕ} (f : Fin k → X) :
    (List.ofFn f).zipIdx = List.ofFn fun i => (f i, i.val) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem_zipIdx]

/-- Rational row sum `rs_i = Σ_j m_j Y_j θS_ij / scale` (`Fin` form). -/
def sr2lklRowF {k : ℕ} (q : ℕ) (u : ℚ) (scales : List (ℚ × List ℚ)) (msk : Fin k → ℕ) (m : Fin k → ℚ)
    (i : Fin k) : ℚ :=
  ∑ j, m j * ((sr2lklZ scales u).getD j 0) * ((sr2lklThS q u (msk i) (msk j) : ℚ) / (srScale : ℚ))


theorem sr2lkl_sep_lookup_fin {k : ℕ} (q : ℕ) (msk : Fin k → ℕ) (m : Fin k → ℚ)
    (scales : List (ℚ × List ℚ)) (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) :
    srLookupQ (srEvalMaskSection q (List.ofFn fun i => (msk i, m i)) scales powers).sepVals u =
      ∑ i, if 0 < sr2lklRowF q u scales msk m i ∧ 0 < (sr2lklZ scales u).getD i 0 then
        m i * srLg ((sr2lklZ scales u).getD i 0 * (∑ j, m j) / sr2lklRowF q u scales msk m i)
      else 0 := by
  rw [sr2lkl_sep_lookup q _ scales powers hu, sr2lkl_zipIdx_ofFn, List.map_ofFn, List.sum_ofFn]
  have hrow : ∀ r, sr2lklRow q u scales (List.ofFn fun i => (msk i, m i)) r =
      ∑ j, m j * ((sr2lklZ scales u).getD j 0) * ((sr2lklThS q u r (msk j) : ℚ) / (srScale : ℚ)) := by
    intro r
    rw [sr2lklRow, sr2lkl_zipIdx_ofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  have hmass : ((List.ofFn fun i => (msk i, m i)).map Prod.snd).sum = ∑ j, m j := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, hrow, hmass]
  rfl

/-! ## Section bounds as powers of two -/

/-- `(2^{-L})^c = 2^{-(b·(m·L))}` when `c = b·m`. -/
theorem sr2lkl_rpow_cnt (L b m : ℝ) (c : ℕ) (hc : (c : ℝ) = b * m) :
    ((2 : ℝ) ^ (-L)) ^ c = (2 : ℝ) ^ (-(b * (m * L))) := by
  rw [← Real.rpow_mul_natCast (by norm_num), hc]
  congr 1; ring

/-- A rounded θ numerator over the scale is at most `2^{-srLg(scale/θ)}`. -/
theorem sr2lkl_theta_le (t : ℕ) :
    (t : ℝ) / (srScale : ℝ) ≤ (2 : ℝ) ^ (-(srLg ((srScale : ℚ) / (t : ℚ)) : ℝ)) := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp only [Nat.cast_zero, zero_div]; positivity
  · have h := srDiv_le_two_rpow_neg_srLg (a := (t : ℚ)) (b := (srScale : ℚ)) (by exact_mod_cast ht)
      (by exact_mod_cast srScale_pos)
    simpa using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]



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
# Affine kind, `hBq`: block factors against the ledger (`ModSr2LayAffineKindTestsBqSec`)

Prefix `sr2lbq`. For a mask section `sites` (the ledger's `a.F.sites` or `a.O.sites`) at block
length `bw` with exact multiplicities `⌊bw m⌋ = bw m`, the block bounds of the section means
(`ModSr2LayAffineKindMomSec*`) are bounded by the ledger values `srEvalMaskSection`:

* `sr2lbq_joB_le`: `JoB(masks, u) ≤ 2^{-bw · jointVals(u)}` (also for `Π_q θJ` in `MainB`,
  `PureB`, `sr2lbq_thQ_prod_le`);
* `sr2lbq_sepB_le`: with distinct site masks and tilts `Y (mask_i) = z_i` (the checker's scales
  at `u`), `SepB(masks, u, Y) ≤ (bw·mass + 1)^{#sites} · 2^{-bw · sepVals(u)}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Lists -/

theorem sr2lbq_cnt_eq_count (L : List ℕ) (r : ℕ) : sr2lsecCnt L r = L.count r := by
  unfold sr2lsecCnt
  rw [card_filter]
  have : ∀ p : Fin L.length, L.getD p.val 0 = L[p.val] := fun p => by simp
  simp_rw [this]
  rw [Fin.sum_univ_fun_getElem L (fun x => if x = r then 1 else 0), List.count_eq_length_filter]
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : a = r <;> simp [h, ih] <;> omega

theorem sr2lbq_prod_getD (L : List ℕ) (f : ℕ → ℝ) :
    ∏ q : Fin L.length, f (L.getD q.val 0) = (L.map f).prod := by
  have : ∀ p : Fin L.length, L.getD p.val 0 = L[p.val] := fun p => by simp
  simp_rw [this]
  exact Fin.prod_univ_fun_getElem L f

theorem sr2lbq_masks_map_prod (bw : ℕ) (sites : List (ℕ × ℚ)) (f : ℕ → ℝ) :
    ((sr2lakrMasks bw sites).map f).prod = (sites.map fun s => f s.1 ^ sr2lakrW bw s.2).prod := by
  induction sites with
  | nil => simp [sr2lakrMasks]
  | cons s sites ih =>
    simp only [sr2lakrMasks, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]

/-- A list product of nonnegative factors, each below `2^{-(b x_s)}`, is below `2^{-b Σ x_s}`. -/
theorem sr2lbq_list_prod_le {α : Type*} (l : List α) (g : α → ℝ) (x : α → ℚ) (b : ℝ)
    (hg0 : ∀ s ∈ l, 0 ≤ g s) (hg : ∀ s ∈ l, g s ≤ (2 : ℝ) ^ (-(b * (x s : ℝ)))) :
    (l.map g).prod ≤ (2 : ℝ) ^ (-(b * ((l.map x).sum : ℚ) : ℝ)) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 := hg s (List.mem_cons_self ..)
    have h2 := ih (fun t ht => hg0 t (List.mem_cons_of_mem _ ht))
      (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have e : (2 : ℝ) ^ (-(b * (((x s + (l.map x).sum : ℚ)) : ℝ))) =
        (2 : ℝ) ^ (-(b * (x s : ℝ))) * (2 : ℝ) ^ (-(b * ((l.map x).sum : ℚ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (List.prod_nonneg fun y hy => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      exact hg0 t (List.mem_cons_of_mem _ ht)) (by positivity)

/-! ## 2. The joint factor -/

theorem sr2lbq_thQ_cast (r : ℕ) (u : ℚ) :
    ((sr2lktThQ r u : ℚ) : ℝ) = (sr2lklThJ 17 u r : ℝ) / (srScale : ℝ) := by
  rw [sr2lkt_ThQ_cast]; rfl

theorem sr2lbq_thQ_nonneg (r : ℕ) (u : ℚ) : (0 : ℝ) ≤ ((sr2lktThQ r u : ℚ) : ℝ) := by
  rw [sr2lbq_thQ_cast]; have := srScale_pos; positivity

/-- **Joint list product against `jointVals`.** -/
theorem sr2lbq_thQ_list_le (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) :
    ((sr2lakrMasks bw sites).map fun r => ((sr2lktThQ r u : ℚ) : ℝ)).prod ≤
      (2 : ℝ) ^ (-((bw : ℝ) *
        (srLookupQ (srEvalMaskSection 17 sites scales powers).jointVals u : ℝ))) := by
  rw [sr2lbq_masks_map_prod, sr2lkl_joint_lookup 17 sites scales powers hu]
  refine sr2lbq_list_prod_le sites _ _ (bw : ℝ) (fun s _ => pow_nonneg (sr2lbq_thQ_nonneg _ _) _)
    fun s hs => ?_
  have hc : ((sr2lakrW bw s.2 : ℕ) : ℝ) = (bw : ℝ) * (s.2 : ℝ) := by exact_mod_cast hW s hs
  rw [sr2lbq_thQ_cast, Rat.cast_mul, ← sr2lkl_rpow_cnt _ _ _ _ hc]
  exact pow_le_pow_left₀ (by have := srScale_pos; positivity) (sr2lkl_theta_le _) _

/-- **`JoB` against `jointVals`.** -/
theorem sr2lbq_joB_le (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) :
    sr2lsecJoB (sr2lakrMasks bw sites) u ≤
      (2 : ℝ) ^ (-((bw : ℝ) *
        (srLookupQ (srEvalMaskSection 17 sites scales powers).jointVals u : ℝ))) := by
  unfold sr2lsecJoB
  rw [sr2lbq_prod_getD (sr2lakrMasks bw sites) (fun r => ((sr2lktThQ r u : ℚ) : ℝ))]
  exact sr2lbq_thQ_list_le bw sites scales powers hu hW

/-! ## 3. The separated factor -/

section Sep

variable {bw : ℕ} {sites : List (ℕ × ℚ)}

theorem sr2lbq_W_pos (hbw : 0 < bw) (hm : ∀ s ∈ sites, 0 < s.2)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) {s : ℕ × ℚ} (hs : s ∈ sites) :
    0 < sr2lakrW bw s.2 := by
  have h1 := hW s hs
  have h2 : (0 : ℚ) < bw * s.2 := mul_pos (by exact_mod_cast hbw) (hm s hs)
  rw [← h1] at h2
  exact_mod_cast h2

theorem sr2lbq_masks_mem_iff (hbw : 0 < bw) (hm : ∀ s ∈ sites, 0 < s.2)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) (r : ℕ) :
    r ∈ sr2lakrMasks bw sites ↔ ∃ i : Fin sites.length, (sites.get i).1 = r := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hs
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    simp only [sr2lakrMasks, List.mem_flatMap, List.mem_replicate]
    exact ⟨sites.get i, List.get_mem _ _, (sr2lbq_W_pos hbw hm hW (List.get_mem _ _)).ne', rfl⟩

theorem sr2lbq_masks_count (hnd : (sites.map Prod.fst).Nodup) {s : ℕ × ℚ} (hs : s ∈ sites) :
    (sr2lakrMasks bw sites).count s.1 = sr2lakrW bw s.2 := by
  induction sites with
  | nil => simp at hs
  | cons t rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : ∀ x ∈ sr2lakrMasks bw rest, x ≠ t.1 := by
      intro x hx hxt
      obtain ⟨y, hy, rfl⟩ := sr2lakry_masks_mem hx
      exact hnd.1 (List.mem_map.2 ⟨y, hy, hxt⟩)
    simp only [sr2lakrMasks, List.flatMap_cons, List.count_append] at ih ⊢
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [List.count_replicate_self]
      show sr2lakrW bw s.2 + List.count s.1 (sr2lakrMasks bw rest) = sr2lakrW bw s.2
      rw [List.count_eq_zero.2 (fun h => hnot _ h rfl), add_zero]
    · have hne : t.1 ≠ s.1 := fun h => hnd.1 (List.mem_map.2 ⟨s, hs, h.symm⟩)
      rw [List.count_replicate, if_neg (by simpa using hne), zero_add]
      exact ih hnd.2 hs

/-- **`SepB` against `sepVals`**: distinct site masks, positive masses, exact multiplicities,
tilts equal to the checker's (positive) scales at `u`. -/
theorem sr2lbq_sepB_le (hbw : 0 < bw) (hm : ∀ s ∈ sites, 0 < s.2)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2)
    (hnd : (sites.map Prod.fst).Nodup) (scales : List (ℚ × List ℚ)) (powers : List ℚ) {u : ℚ}
    (hu : u ∈ powers) (Y : ℕ → ℝ)
    (hz : ∀ i : Fin sites.length, 0 < (sr2lklZ scales u).getD i.val 0)
    (hY : ∀ i : Fin sites.length, Y (sites.get i).1 = ((sr2lklZ scales u).getD i.val 0 : ℝ)) :
    sr2lsecSepB (sr2lakrMasks bw sites) u Y ≤
      (((sr2lakrMasks bw sites).length + 1 : ℕ) : ℝ) ^ sites.length *
        (2 : ℝ) ^ (-((bw : ℝ) *
          (srLookupQ (srEvalMaskSection 17 sites scales powers).sepVals u : ℝ))) := by
  set L := sr2lakrMasks bw sites with hL
  set k := sites.length
  set msk : Fin k → ℕ := fun i => (sites.get i).1 with hmsk
  set m : Fin k → ℚ := fun i => (sites.get i).2 with hmdef
  have hsites : List.ofFn (fun i => (msk i, m i)) = sites := by
    simp only [hmsk, hmdef, Prod.mk.eta]; exact List.ofFn_get sites
  have hinj : Function.Injective msk := by
    intro i j hij
    have := (List.nodup_iff_injective_get.1 hnd)
    apply Fin.ext
    have h2 := @this ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
      ⟨j.val, by rw [List.length_map]; exact j.isLt⟩
      (by simpa [hmsk] using hij)
    simpa using congrArg Fin.val h2
  have hfin : L.toFinset = univ.image msk := by
    ext r
    rw [List.mem_toFinset, sr2lbq_masks_mem_iff hbw hm hW, mem_image]
    constructor
    · rintro ⟨i, h⟩; exact ⟨i, mem_univ _, h⟩
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
  have hcnt : ∀ i, sr2lsecCnt L (msk i) = sr2lakrW bw (m i) := fun i => by
    rw [sr2lbq_cnt_eq_count]; exact sr2lbq_masks_count hnd (List.get_mem _ _)
  have hmpos : ∀ i, 0 < m i := fun i => hm _ (List.get_mem _ _)
  have hWi : ∀ i, ((sr2lakrW bw (m i) : ℕ) : ℝ) = (bw : ℝ) * (m i : ℝ) := fun i => by
    exact_mod_cast hW _ (List.get_mem _ _)
  set M : ℚ := ∑ j, m j with hM
  have hlen : (L.length : ℝ) = (bw : ℝ) * (M : ℝ) := by
    have := (sr2lakry_masks_exact hW).1
    have hsum : (sites.map fun s => s.2).sum = M := by
      rw [← hsites, List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum] at this
    have h' : ((L.length : ℕ) : ℝ) = (((bw : ℚ) * M : ℚ) : ℝ) := by exact_mod_cast this
    rw [h']; push_cast; rfl
  unfold sr2lsecSepB
  rw [hfin, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    prod_image fun a _ b _ h => hinj h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsep := sr2lkl_sep_lookup_fin 17 msk m scales powers hu
  rw [hsites] at hsep
  rw [hsep, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num)]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have : IsEmpty (Fin k) := by rw [hk]; exact Fin.isEmpty'
    simp
  have hMpos : 0 < M := Finset.sum_pos (fun j _ => hmpos j) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hbR : (0 : ℝ) < bw := by exact_mod_cast hbw
  have hYpos : ∀ j, (0 : ℝ) < Y (msk j) := fun j => by rw [hY]; exact_mod_cast hz j
  have hrs_nn : ∀ i, 0 ≤ sr2lklRowF 17 u scales msk m i := fun i =>
    Finset.sum_nonneg fun j _ => by
      have := srScale_pos
      have := hmpos j; have := hz j
      positivity
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · refine pow_nonneg (div_nonneg (Finset.sum_nonneg fun s hs => ?_) (hYpos i).le) _
    obtain ⟨j, -, rfl⟩ := mem_image.1 hs
    have h1 : 0 ≤ sr2lsecTh u (msk i) (msk j) := by unfold sr2lsecTh; have := srScale_pos; positivity
    exact mul_nonneg (mul_nonneg h1 (by positivity)) (hYpos j).le
  rw [sum_image fun a _ b _ h => hinj h, hcnt i]
  have hfac : (∑ j, sr2lsecTh u (msk i) (msk j) * ((sr2lsecCnt L (msk j) : ℝ) / (L.length : ℝ)) *
      Y (msk j)) / Y (msk i) =
      (sr2lklRowF 17 u scales msk m i : ℝ) / ((((sr2lklZ scales u).getD i.val 0) * M : ℚ) : ℝ) := by
    have hY' : ∀ j, Y (msk j) = ((sr2lklZ scales u).getD j.val 0 : ℝ) := hY
    simp only [hcnt, hWi, hlen, hY']
    unfold sr2lklRowF sr2lsecTh
    push_cast
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (0 : ℝ) < (((sr2lklZ scales u).getD i.val 0 : ℚ) : ℝ) := by exact_mod_cast hz i
    have h2 := hbR.ne'
    have h3 : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    field_simp
    unfold sr2lklThS; ring
  rw [hfac]
  by_cases hrs : 0 < sr2lklRowF 17 u scales msk m i
  · rw [ite_cond_eq_true _ _ (eq_true (show _ ∧ _ from ⟨hrs, hz i⟩)), Rat.cast_mul (m i),
      ← sr2lkl_rpow_cnt _ _ _ _ (hWi i)]
    refine pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hrs.le)
      (Rat.cast_nonneg.mpr (mul_pos (hz i) hMpos).le)) ?_ _
    exact srDiv_le_two_rpow_neg_srLg hrs (mul_pos (hz i) hMpos)
  · rw [ite_cond_eq_false _ _ (eq_false (fun h => hrs h.1))]
    have h0 : sr2lklRowF 17 u scales msk m i = 0 := le_antisymm (not_lt.mp hrs) (hrs_nn i)
    rw [h0]
    simp only [Rat.cast_zero, zero_div, mul_zero, neg_zero, Real.rpow_zero]
    exact pow_le_one₀ le_rfl zero_le_one

end Sep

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
# Affine kind, `hBq`: per-block factors (`ModSr2LayAffineKindTestsBqBlk`)

Prefix `sr2lbq`. Spec-free bounds of one block's factor in the class bounds, as powers
`E b x = 2^{-b x}` at block length `b = bw`:

* roundings: `17^{-clog₁₇ 2^{bw x}} ≤ E bw x`, `17^{-log₁₇ 2^{bw x}} ≤ 17 E bw x`,
  `17^{log₁₇ 2^{bw x}} ≤ 2^{bw x}`;
* `sr2lbq_AM_le`: the equal-key main value `C Π θJ + 17^{-(ρ+nJ)} ≤ (C+17) E bw (min(O.joint, ρ+xf))`;
* `sr2lbq_AP_le`: the equal-key pure value `C Π θJ + 17^{-ρ} ≤ (C+1) E bw (min(O.joint, ρ))`;
* `sr2lbq_two_le`: `P E x + Q E y ≤ (P+Q) E (min x y)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `2^{-b x}`. -/
noncomputable def sr2lbqE (b x : ℝ) : ℝ := (2 : ℝ) ^ (-(b * x))

theorem sr2lbqE_pos (b x : ℝ) : 0 < sr2lbqE b x := by unfold sr2lbqE; positivity

theorem sr2lbqE_mul (b x y : ℝ) : sr2lbqE b x * sr2lbqE b y = sr2lbqE b (x + y) := by
  unfold sr2lbqE; rw [← Real.rpow_add (by norm_num)]; ring_nf

theorem sr2lbqE_anti {b x y : ℝ} (hb : 0 ≤ b) (h : x ≤ y) : sr2lbqE b y ≤ sr2lbqE b x := by
  unfold sr2lbqE
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

theorem sr2lbq_two_le {b P Q x y : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    P * sr2lbqE b x + Q * sr2lbqE b y ≤ (P + Q) * sr2lbqE b (min x y) := by
  have h1 := sr2lbqE_anti hb (min_le_left x y)
  have h2 := sr2lbqE_anti hb (min_le_right x y)
  nlinarith [mul_le_mul_of_nonneg_left h1 hP, mul_le_mul_of_nonneg_left h2 hQ]

theorem sr2lbq_inv2_pow (bw : ℕ) (x : ℚ) {c : ℕ} (hc : (c : ℚ) = bw * x) :
    (2 : ℝ)⁻¹ ^ c = sr2lbqE bw x := by
  unfold sr2lbqE
  have : (c : ℝ) = (bw : ℝ) * (x : ℝ) := by exact_mod_cast hc
  rw [inv_pow, ← Real.rpow_natCast, this, Real.rpow_neg (by norm_num)]

theorem sr2lbq_two_pow (bw : ℕ) (x : ℚ) {c : ℕ} (hc : (c : ℚ) = bw * x) :
    (2 : ℝ) ^ c = sr2lbqE bw (-x) := by
  unfold sr2lbqE
  have : (c : ℝ) = (bw : ℝ) * (x : ℝ) := by exact_mod_cast hc
  rw [← Real.rpow_natCast, this]; push_cast; ring_nf

/-! ## 1. Base-17 roundings -/

theorem sr2lbq_two_pow_cast (bw : ℕ) (x : ℚ) (hx : ((sr2lakrW bw x : ℕ) : ℚ) = bw * x) :
    ((2 ^ sr2lakrW bw x : ℕ) : ℝ) = sr2lbqE bw (-x) := by
  push_cast; exact sr2lbq_two_pow bw x hx

theorem sr2lbq_clog_le (bw : ℕ) (x : ℚ) (hx : ((sr2lakrW bw x : ℕ) : ℚ) = bw * x) :
    (1 : ℝ) / (17 : ℝ) ^ (Nat.clog 17 (2 ^ sr2lakrW bw x)) ≤ sr2lbqE bw x := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 17) (2 ^ sr2lakrW bw x)
  have h' : ((2 ^ sr2lakrW bw x : ℕ) : ℝ) ≤ (17 : ℝ) ^ (Nat.clog 17 (2 ^ sr2lakrW bw x)) := by
    exact_mod_cast h
  rw [sr2lbq_two_pow_cast bw x hx] at h'
  have e : sr2lbqE bw x = 1 / sr2lbqE bw (-x) := by
    rw [eq_div_iff (sr2lbqE_pos _ _).ne', sr2lbqE_mul]; unfold sr2lbqE; simp
  rw [e]
  exact one_div_le_one_div_of_le (sr2lbqE_pos _ _) h'

theorem sr2lbq_log_inv_le (bw : ℕ) (x : ℚ) (hx : ((sr2lakrW bw x : ℕ) : ℚ) = bw * x) :
    (1 : ℝ) / (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw x)) ≤ 17 * sr2lbqE bw x := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 17) (2 ^ sr2lakrW bw x)
  have h' : ((2 ^ sr2lakrW bw x : ℕ) : ℝ) ≤ (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw x) + 1) := by
    exact_mod_cast h.le
  rw [sr2lbq_two_pow_cast bw x hx, pow_succ] at h'
  have e : sr2lbqE bw x = 1 / sr2lbqE bw (-x) := by
    rw [eq_div_iff (sr2lbqE_pos _ _).ne', sr2lbqE_mul]; unfold sr2lbqE; simp
  rw [e]
  have hp : (0 : ℝ) < (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw x)) := by positivity
  have hq := sr2lbqE_pos bw (-x)
  rw [div_le_iff₀ hp]
  calc (1 : ℝ) = (17 * (1 / sr2lbqE bw (-x))) * (sr2lbqE bw (-x) / 17) := by field_simp
    _ ≤ (17 * (1 / sr2lbqE bw (-x))) * (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by norm_num)]; linarith

theorem sr2lbq_pow_log_le (bw : ℕ) (x : ℚ) (hx : ((sr2lakrW bw x : ℕ) : ℚ) = bw * x) :
    (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw x)) ≤ sr2lbqE bw (-x) := by
  rw [← sr2lbq_two_pow_cast bw x hx]
  exact_mod_cast Nat.pow_log_le_self 17 (by positivity)

/-! ## 2. The equal-key values -/

theorem sr2lbq_thQ_prod_le (tab : Sr2lktTab) (bw : ℕ) (sites : List (ℕ × ℚ))
    (htab : tab.oM = sr2lakrMasks bw sites) (scales : List (ℚ × List ℚ)) (powers : List ℚ)
    {u : ℚ} (hu : u ∈ powers) (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) :
    ((∏ q, sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) ≤
      sr2lbqE bw (srLookupQ (srEvalMaskSection 17 sites scales powers).jointVals u) := by
  push_cast
  have h := sr2lbq_prod_getD tab.oM (fun r => ((sr2lktThQ r u : ℚ) : ℝ))
  have e : ∏ q : Fin tab.nO, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) =
      ∏ q : Fin tab.oM.length, ((sr2lktThQ (tab.oM.getD q.val 0) u : ℚ) : ℝ) := rfl
  rw [e, h, htab]
  exact sr2lbq_thQ_list_le bw sites scales powers hu hW

theorem sr2lbq_thQ_prod_nonneg (tab : Sr2lktTab) (u : ℚ) :
    (0 : ℝ) ≤ ((∏ q, sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) := by
  push_cast; exact prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _

/-- **Equal-key main value.** -/
theorem sr2lbq_AM_le (tab : Sr2lktTab) (bw : ℕ) (a : Sr2Affine) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) {C : ℚ} (hC : 0 ≤ C)
    (htab : tab.oM = sr2lakrMasks bw a.O.sites)
    (hW : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2)
    (hrho : tab.rho = Nat.clog 17 (2 ^ sr2lakrW bw a.rho))
    (hnJ : tab.nJ = Nat.log 17 (2 ^ sr2lakrW bw a.xf))
    (hWr : ((sr2lakrW bw a.rho : ℕ) : ℚ) = bw * a.rho)
    (hWx : ((sr2lakrW bw a.xf : ℕ) : ℚ) = bw * a.xf) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) ≤
      ((C : ℝ) + 17) * sr2lbqE bw
        (min (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ)
          ((a.rho + a.xf : ℚ) : ℝ)) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 := sr2lbq_thQ_prod_le tab bw a.O.sites htab scales powers hu hW
  have h2 : ((1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) ≤ 17 * sr2lbqE bw ((a.rho + a.xf : ℚ) : ℝ) := by
    push_cast
    rw [pow_add, show (1 : ℝ) / (17 ^ tab.rho * 17 ^ tab.nJ) =
      1 / 17 ^ tab.rho * (1 / 17 ^ tab.nJ) by ring, hrho, hnJ, ← sr2lbqE_mul]
    have e1 := sr2lbq_clog_le bw a.rho hWr
    have e2 := sr2lbq_log_inv_le bw a.xf hWx
    calc 1 / (17 : ℝ) ^ Nat.clog 17 (2 ^ sr2lakrW bw a.rho) *
          (1 / (17 : ℝ) ^ Nat.log 17 (2 ^ sr2lakrW bw a.xf))
        ≤ sr2lbqE bw a.rho * (17 * sr2lbqE bw a.xf) :=
          mul_le_mul e1 e2 (by positivity) (sr2lbqE_pos _ _).le
      _ = _ := by ring
  push_cast at h1 h2 ⊢
  have := sr2lbq_two_le hb hC' (by norm_num : (0 : ℝ) ≤ 17)
    (x := (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ))
    (y := (a.rho : ℝ) + (a.xf : ℝ))
  have hp : (0 : ℝ) ≤ ∏ q, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) :=
    prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hC']

/-- **Equal-key pure value.** -/
theorem sr2lbq_AP_le (tab : Sr2lktTab) (bw : ℕ) (a : Sr2Affine) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) {C : ℚ} (hC : 0 ≤ C)
    (htab : tab.oM = sr2lakrMasks bw a.O.sites)
    (hW : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2)
    (hrho : tab.rho = Nat.clog 17 (2 ^ sr2lakrW bw a.rho))
    (hWr : ((sr2lakrW bw a.rho : ℕ) : ℚ) = bw * a.rho) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ tab.rho : ℚ) : ℝ) ≤
      ((C : ℝ) + 1) * sr2lbqE bw
        (min (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ)
          (a.rho : ℝ)) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 := sr2lbq_thQ_prod_le tab bw a.O.sites htab scales powers hu hW
  have h2 : ((1 / 17 ^ tab.rho : ℚ) : ℝ) ≤ 1 * sr2lbqE bw (a.rho : ℝ) := by
    push_cast; rw [hrho, one_mul]; exact sr2lbq_clog_le bw a.rho hWr
  push_cast at h1 h2 ⊢
  have := sr2lbq_two_le hb hC' (by norm_num : (0 : ℝ) ≤ 1)
    (x := (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ))
    (y := (a.rho : ℝ))
  have hp : (0 : ℝ) ≤ ∏ q, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) :=
    prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hC']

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
# Affine kind, `hBq`: one block against the ledger gains (`ModSr2LayAffineKindTestsBqTy`)

Prefix `sr2lbq`. For a base type `τ` built from an affine record `a` at block length `bw`
(hypotheses `Sr2lbqTyH`), the three per-block factors of the class bounds (after the receiver
sums `sr2lbq_rcv1`, `sr2lbq_rcv2` and with the block's share of the code counts) are at most a
constant times `2^{-bw · gain}`, with `gain` the ledger gain of `sr2LGains a (u, v)`:

* `sr2lbq_main1` (main class, `lsR ≠ lsD`): `count · SepB_F · (2^{-(ap+tp)} A_M + SepB_O)`;
* `sr2lbq_main2` (main class, `lsR = lsD`, `Δx ≠ 0`): `count · JoB_F · (2^{-tp} A_M + SepB_O)`;
* `sr2lbq_pure` (pure class): `count · (2^{-tp} A_P + SepB_O)`.

The constants are `cF = (|fM|+1)^{#F sites}`, `cO = (|oM|+1)^{#O sites}` and the selection
constant `C`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Hypotheses on a base type** `τ` of an affine record `a` at block length `bw`. -/
structure Sr2lbqTyH (τ : Sr2lakTy) (a : Sr2Affine) (bw : ℕ) : Prop where
  bw_pos : 0 < bw
  fM : τ.fM = sr2lakrMasks bw a.F.sites
  oM : τ.oM = sr2lakrMasks bw a.O.sites
  ap : (τ.ap : ℚ) = bw * a.vy
  tp : (τ.tp : ℚ) = bw * a.vt
  nJ : τ.nJ = Nat.log 17 (2 ^ sr2lakrW bw a.xf)
  rho : τ.rho = Nat.clog 17 (2 ^ sr2lakrW bw a.rho)
  Wr : ((sr2lakrW bw a.rho : ℕ) : ℚ) = bw * a.rho
  Wx : ((sr2lakrW bw a.xf : ℕ) : ℚ) = bw * a.xf
  WF : ∀ s ∈ a.F.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2
  WO : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2
  mF : ∀ s ∈ a.F.sites, 0 < s.2
  mO : ∀ s ∈ a.O.sites, 0 < s.2
  ndF : (a.F.sites.map Prod.fst).Nodup
  ndO : (a.O.sites.map Prod.fst).Nodup
  /-- The source-label share `2^{rl+ap} 17^{sp} ≤ 2^{bw y}` (no truncation of `rl`). -/
  src : (2 : ℝ) ^ (τ.rl + τ.ap) * (17 : ℝ) ^ τ.sp ≤ sr2lbqE bw (-a.y)
  /-- The target-label share `tp + rt = bw t`. -/
  tgt : ((τ.tp + τ.rt : ℕ) : ℚ) = bw * a.t

/-- Tilts equal to the checker's scales at `u` on a section. -/
def Sr2lbqTilt (Y : ℕ → ℝ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ) : Prop :=
  ∀ i : Fin sites.length, 0 < (sr2lklZ scales u).getD i.val 0 ∧
    Y (sites.get i).1 = ((sr2lklZ scales u).getD i.val 0 : ℝ)

/-- The separated-section constant `(|masks| + 1)^{#sites}`. -/
noncomputable def sr2lbqCs (bw : ℕ) (sites : List (ℕ × ℚ)) : ℝ :=
  (((sr2lakrMasks bw sites).length + 1 : ℕ) : ℝ) ^ sites.length

theorem sr2lbqCs_one_le (bw : ℕ) (sites : List (ℕ × ℚ)) : 1 ≤ sr2lbqCs bw sites := by
  unfold sr2lbqCs; exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))

section Ty

variable {τ : Sr2lakTy} {a : Sr2Affine} {bw : ℕ} (h : Sr2lbqTyH τ a bw)
include h

theorem sr2lbq_sepF_le {u : ℚ} {Y : ℕ → ℝ} (hY : Sr2lbqTilt Y a.F.sites a.F.weights u) :
    sr2lsecSepB τ.fM u Y ≤ sr2lbqCs bw a.F.sites *
      sr2lbqE bw (srLookupQ (sr2LEvalF a u).sepVals u) := by
  rw [h.fM]
  exact sr2lbq_sepB_le h.bw_pos h.mF h.WF h.ndF a.F.weights [u] (List.mem_singleton_self u) Y
    (fun i => (hY i).1) (fun i => (hY i).2)

theorem sr2lbq_sepO_le {u v w : ℚ} (hw : w = u ∨ w = v) {Y : ℕ → ℝ}
    (hY : Sr2lbqTilt Y a.O.sites a.O.weights w) :
    sr2lsecSepB τ.oM w Y ≤ sr2lbqCs bw a.O.sites *
      sr2lbqE bw (srLookupQ (sr2LEvalO a u v).sepVals w) := by
  rw [h.oM]
  exact sr2lbq_sepB_le h.bw_pos h.mO h.WO h.ndO a.O.weights [u, v]
    (by rcases hw with rfl | rfl <;> simp) Y (fun i => (hY i).1) (fun i => (hY i).2)

theorem sr2lbq_joF_le (u : ℚ) :
    sr2lsecJoB τ.fM u ≤ sr2lbqE bw (srLookupQ (sr2LEvalF a u).jointVals u) := by
  rw [h.fM]
  exact sr2lbq_joB_le bw a.F.sites a.F.weights [u] (List.mem_singleton_self u) h.WF

end Ty

/-! ## The three block factors -/

theorem sr2lbqE_mul3 (b x y z K : ℝ) :
    sr2lbqE b x * sr2lbqE b y * (K * sr2lbqE b z) = K * sr2lbqE b (x + y + z) := by
  rw [← sr2lbqE_mul b (x + y), ← sr2lbqE_mul b x]; ring

theorem sr2lbqE_mul2 (b x z K : ℝ) :
    sr2lbqE b x * (K * sr2lbqE b z) = K * sr2lbqE b (x + z) := by
  rw [← sr2lbqE_mul b x]; ring

section Fac

variable {τ : Sr2lakTy} {a : Sr2Affine} {bw : ℕ} (h : Sr2lbqTyH τ a bw)
include h

theorem sr2lbq_tab_AM (tab : Sr2lktTab) (htO : tab.oM = τ.oM) (htr : tab.rho = τ.rho)
    (htJ : tab.nJ = τ.nJ) {C : ℚ} (hC : 0 ≤ C) (u v : ℚ) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) ≤
      ((C : ℝ) + 17) * sr2lbqE bw
        (min (srLookupQ (sr2LEvalO a u v).jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ)) :=
  sr2lbq_AM_le tab bw a a.O.weights [u, v] (by simp) hC (htO.trans h.oM) h.WO (htr.trans h.rho)
    (htJ.trans h.nJ) h.Wr h.Wx

theorem sr2lbq_tab_AP (tab : Sr2lktTab) (htO : tab.oM = τ.oM) (htr : tab.rho = τ.rho)
    {C : ℚ} (hC : 0 ≤ C) (u v : ℚ) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) v + 1 / 17 ^ tab.rho : ℚ) : ℝ) ≤
      ((C : ℝ) + 1) * sr2lbqE bw (min (srLookupQ (sr2LEvalO a u v).jointVals v : ℝ) (a.rho : ℝ)) :=
  sr2lbq_AP_le tab bw a a.O.weights [u, v] (by simp) hC (htO.trans h.oM) h.WO (htr.trans h.rho) h.Wr

omit h in
/-- The main gain is below both receiver alternatives of the `lsR ≠ lsD` term. -/
theorem sr2lbq_main_le_sep (Fe Oe : SrMaskEval) (u : ℚ) :
    sr2LMain a Fe Oe u ≤ srLookupQ Fe.sepVals u +
      min (a.vy + a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) := by
  unfold sr2LMain
  try simp only
  rcases le_total (a.vy + a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf))
    (srLookupQ Oe.sepVals u) with hm | hm
  · rw [min_eq_left hm]
    have := min_le_right (srLookupQ Oe.sepVals u + min (srLookupQ Fe.sepVals u)
      (srLookupQ Fe.jointVals u + a.y)) (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf) +
        min (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y))
    have := min_le_left (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y)
    linarith
  · rw [min_eq_right hm]
    have := min_le_left (srLookupQ Oe.sepVals u + min (srLookupQ Fe.sepVals u)
      (srLookupQ Fe.jointVals u + a.y)) (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf) +
        min (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y))
    have := min_le_left (srLookupQ Fe.sepVals u) (srLookupQ Fe.jointVals u + a.y)
    linarith

omit h in
/-- The main gain is below both receiver alternatives of the `lsR = lsD` term. -/
theorem sr2lbq_main_le_jo (Fe Oe : SrMaskEval) (u : ℚ) :
    sr2LMain a Fe Oe u ≤ srLookupQ Fe.jointVals u + a.y +
      min (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) := by
  unfold sr2LMain
  try simp only
  rcases le_total (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf))
    (srLookupQ Oe.sepVals u) with hm | hm
  · rw [min_eq_left hm]
    have := min_le_right (srLookupQ Oe.sepVals u + min (srLookupQ Fe.sepVals u)
      (srLookupQ Fe.jointVals u + a.y)) (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf) +
        min (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y))
    have := min_le_right (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y)
    linarith
  · rw [min_eq_right hm]
    have := min_le_left (srLookupQ Oe.sepVals u + min (srLookupQ Fe.sepVals u)
      (srLookupQ Fe.jointVals u + a.y)) (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf) +
        min (srLookupQ Fe.sepVals u + a.vy) (srLookupQ Fe.jointVals u + a.y))
    have := min_le_right (srLookupQ Fe.sepVals u) (srLookupQ Fe.jointVals u + a.y)
    linarith

/-- **Main class, `lsR ≠ lsD` block factor.** -/
theorem sr2lbq_main1 (tab : Sr2lktTab) (htO : tab.oM = τ.oM) (htr : tab.rho = τ.rho)
    (htJ : tab.nJ = τ.nJ) {C : ℚ} (hC : 0 ≤ C) (u v : ℚ) {Y : ℕ → ℝ} (hYp : ∀ j, 0 < Y j)
    (hYF : Sr2lbqTilt Y a.F.sites a.F.weights u) (hYO : Sr2lbqTilt Y a.O.sites a.O.weights u)
    {dXj dZj : ℕ} (hdX : (17 : ℝ) ^ dXj ≤ sr2lbqE bw (-(a.k - a.y - a.t - a.z)))
    (hdZ : (17 : ℝ) ^ dZj ≤ sr2lbqE bw (-a.z)) :
    (2 : ℝ) ^ (τ.rl + τ.ap) * (17 : ℝ) ^ τ.sp * (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dXj *
        (17 : ℝ) ^ dZj * sr2lsecSepB τ.fM u Y *
        ((2 : ℝ)⁻¹ ^ (τ.ap + τ.tp) *
            ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) +
          sr2lsecSepB τ.oM u Y) ≤
      sr2lbqCs bw a.F.sites * ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
        sr2lbqE bw ((sr2LGains a (u, v)).1 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Fe := sr2LEvalF a u
  set Oe := sr2LEvalO a u v
  have hAM := sr2lbq_tab_AM h tab htO htr htJ hC u v
  have hSO := sr2lbq_sepO_le h (Or.inl rfl) (v := v) hYO
  have hSF := sr2lbq_sepF_le h hYF
  have h2 : (2 : ℝ)⁻¹ ^ (τ.ap + τ.tp) = sr2lbqE bw ((a.vy + a.vt : ℚ) : ℝ) :=
    sr2lbq_inv2_pow bw (a.vy + a.vt) (by push_cast; rw [h.ap, h.tp]; ring)
  have ht : (2 : ℝ) ^ (τ.tp + τ.rt) = sr2lbqE bw (-((a.t : ℚ) : ℝ)) := by
    have := sr2lbq_two_pow bw a.t h.tgt; rw [this]; (try push_cast); (try rfl)
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcO := sr2lbqCs_one_le bw a.O.sites
  have hcF := sr2lbqCs_one_le bw a.F.sites
  -- the inner bracket
  have hin : (2 : ℝ)⁻¹ ^ (τ.ap + τ.tp) *
        ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) +
        sr2lsecSepB τ.oM u Y ≤ ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
      sr2lbqE bw (min ((a.vy + a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
        ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) := by
    rw [h2]
    have e1 := mul_le_mul_of_nonneg_left hAM (sr2lbqE_pos bw ((a.vy + a.vt : ℚ) : ℝ)).le
    rw [mul_left_comm, sr2lbqE_mul] at e1
    have := sr2lbq_two_le hb (by linarith : (0 : ℝ) ≤ (C : ℝ) + 17) (by linarith : (0 : ℝ) ≤ sr2lbqCs bw a.O.sites)
      (x := ((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
      (y := (srLookupQ Oe.sepVals u : ℝ))
    linarith
  have hcnt : (2 : ℝ) ^ (τ.rl + τ.ap) * (17 : ℝ) ^ τ.sp * (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dXj *
      (17 : ℝ) ^ dZj ≤ sr2lbqE bw (-(a.k : ℝ)) := by
    rw [ht]
    have e : sr2lbqE bw (-(a.k : ℝ)) = sr2lbqE bw (-a.y) * sr2lbqE bw (-((a.t : ℚ) : ℝ)) *
        sr2lbqE bw (-(a.k - a.y - a.t - a.z)) * sr2lbqE bw (-a.z) := by
      rw [sr2lbqE_mul, sr2lbqE_mul, sr2lbqE_mul]; push_cast; ring_nf
    rw [e]
    have p1 := sr2lbqE_pos bw (-a.y)
    have p2 := sr2lbqE_pos bw (-((a.t : ℚ) : ℝ))
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h.src p2.le) hdX (by positivity)
      (mul_pos p1 p2).le) hdZ (by positivity) (mul_pos (mul_pos p1 p2) (sr2lbqE_pos _ _)).le
  have hSF0 : 0 ≤ sr2lsecSepB τ.fM u Y := sr2lsec_sepB_nonneg _ _ _ hYp
  have hSO0 : 0 ≤ sr2lsecSepB τ.oM u Y := sr2lsec_sepB_nonneg _ _ _ hYp
  have hAM0 : (0 : ℝ) ≤ ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u +
      1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) := by
    have := sr2lbq_thQ_prod_nonneg tab u
    push_cast at this ⊢
    positivity
  have hq : (sr2LGains a (u, v)).1 ≤ srLookupQ Fe.sepVals u +
      min (a.vy + a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) -
        a.k := by
    have := sr2lbq_main_le_sep (a := a) Fe Oe u
    show sr2LMain a Fe Oe u - a.k ≤ _
    linarith
  have hqR : ((sr2LGains a (u, v)).1 : ℝ) ≤ (srLookupQ Fe.sepVals u : ℝ) +
      min (((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
        (srLookupQ Oe.sepVals u : ℝ) + (-(a.k : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    linarith
  calc _ ≤ sr2lbqE bw (-(a.k : ℝ)) * (sr2lbqCs bw a.F.sites *
          sr2lbqE bw (srLookupQ Fe.sepVals u)) *
        (((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw (min ((a.vy + a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
            ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ))) := by
        refine mul_le_mul (mul_le_mul hcnt hSF hSF0 (sr2lbqE_pos _ _).le) hin
          (add_nonneg (mul_nonneg (by positivity) hAM0) hSO0)
          (mul_nonneg (sr2lbqE_pos _ _).le (mul_nonneg (by linarith) (sr2lbqE_pos _ _).le))
    _ = sr2lbqCs bw a.F.sites * ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw ((srLookupQ Fe.sepVals u : ℝ) +
            min (((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ)
              ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ) + (-(a.k : ℝ))) := by
        rw [← sr2lbqE_mul, ← sr2lbqE_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR)
          (mul_nonneg (by linarith) (by linarith))

/-- **Main class, `lsR = lsD` block factor.** -/
theorem sr2lbq_main2 (tab : Sr2lktTab) (htO : tab.oM = τ.oM) (htr : tab.rho = τ.rho)
    (htJ : tab.nJ = τ.nJ) {C : ℚ} (hC : 0 ≤ C) (u v : ℚ) {Y : ℕ → ℝ} (hYp : ∀ j, 0 < Y j)
    (hYO : Sr2lbqTilt Y a.O.sites a.O.weights u)
    {dXj dZj : ℕ} (hdX : (17 : ℝ) ^ dXj ≤ sr2lbqE bw (-(a.k - a.y - a.t - a.z)))
    (hdZ : (17 : ℝ) ^ dZj ≤ sr2lbqE bw (-a.z)) :
    (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dXj * (17 : ℝ) ^ dZj * sr2lsecJoB τ.fM u *
        ((2 : ℝ)⁻¹ ^ τ.tp *
            ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) +
          sr2lsecSepB τ.oM u Y) ≤
      ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) * sr2lbqE bw ((sr2LGains a (u, v)).1 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Fe := sr2LEvalF a u
  set Oe := sr2LEvalO a u v
  have hAM := sr2lbq_tab_AM h tab htO htr htJ hC u v
  have hSO := sr2lbq_sepO_le h (Or.inl rfl) (v := v) hYO
  have hJF := sr2lbq_joF_le h u
  have h2 : (2 : ℝ)⁻¹ ^ τ.tp = sr2lbqE bw ((a.vt : ℚ) : ℝ) := sr2lbq_inv2_pow bw a.vt h.tp
  have ht : (2 : ℝ) ^ (τ.tp + τ.rt) = sr2lbqE bw (-((a.t : ℚ) : ℝ)) := by
    have := sr2lbq_two_pow bw a.t h.tgt; rw [this]; (try push_cast); (try rfl)
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcO := sr2lbqCs_one_le bw a.O.sites
  have hin : (2 : ℝ)⁻¹ ^ τ.tp *
        ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) +
        sr2lsecSepB τ.oM u Y ≤ ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
      sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
        ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) := by
    rw [h2]
    have e1 := mul_le_mul_of_nonneg_left hAM (sr2lbqE_pos bw ((a.vt : ℚ) : ℝ)).le
    rw [mul_left_comm, sr2lbqE_mul] at e1
    have := sr2lbq_two_le hb (by linarith : (0 : ℝ) ≤ (C : ℝ) + 17)
      (by linarith : (0 : ℝ) ≤ sr2lbqCs bw a.O.sites)
      (x := ((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
      (y := (srLookupQ Oe.sepVals u : ℝ))
    linarith
  have hcnt : (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dXj * (17 : ℝ) ^ dZj ≤
      sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) := by
    rw [ht, ← sr2lbqE_mul, ← sr2lbqE_mul]
    have p2 := sr2lbqE_pos bw (-((a.t : ℚ) : ℝ))
    have hdX' : (17 : ℝ) ^ dXj ≤ sr2lbqE bw (-((a.k - a.y - a.t - a.z : ℚ) : ℝ)) := by
      convert hdX using 2; push_cast; ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdX' p2.le) hdZ (by positivity)
      (mul_pos p2 (sr2lbqE_pos _ _)).le
  have hJF0 : 0 ≤ sr2lsecJoB τ.fM u := by
    unfold sr2lsecJoB; exact prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _
  have hSO0 : 0 ≤ sr2lsecSepB τ.oM u Y := sr2lsec_sepB_nonneg _ _ _ hYp
  have hAM0 : (0 : ℝ) ≤ ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u +
      1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) := by
    have := sr2lbq_thQ_prod_nonneg tab u
    push_cast at this ⊢
    positivity
  have hq : (sr2LGains a (u, v)).1 ≤ srLookupQ Fe.jointVals u + a.y +
      min (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) -
        a.k := by
    have := sr2lbq_main_le_jo (a := a) Fe Oe u
    show sr2LMain a Fe Oe u - a.k ≤ _
    linarith
  have hqR : ((sr2LGains a (u, v)).1 : ℝ) ≤ (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) +
      -(a.z : ℝ)) + (srLookupQ Fe.jointVals u : ℝ) +
      min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
        (srLookupQ Oe.sepVals u : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    linarith
  calc _ ≤ sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) *
          sr2lbqE bw (srLookupQ Fe.jointVals u) *
        (((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
            ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ))) := by
        refine mul_le_mul (mul_le_mul hcnt hJF hJF0 (sr2lbqE_pos _ _).le) hin
          (add_nonneg (mul_nonneg (by positivity) hAM0) hSO0)
          (mul_nonneg (sr2lbqE_pos _ _).le (sr2lbqE_pos _ _).le)
    _ = ((C : ℝ) + 17 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw ((-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) +
            (srLookupQ Fe.jointVals u : ℝ) +
            min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ)
              ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) :=
        sr2lbqE_mul3 _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR) (by linarith)

/-- **Pure class block factor** (power `v`, tilts at `v`). -/
theorem sr2lbq_pure (tab : Sr2lktTab) (htO : tab.oM = τ.oM) (htr : tab.rho = τ.rho)
    {C : ℚ} (hC : 0 ≤ C) (u v : ℚ) {Y : ℕ → ℝ} (hYp : ∀ j, 0 < Y j)
    (hYO : Sr2lbqTilt Y a.O.sites a.O.weights v)
    {dZj : ℕ} (hdZ : (17 : ℝ) ^ dZj ≤ sr2lbqE bw (-a.z)) :
    (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dZj *
        ((2 : ℝ)⁻¹ ^ τ.tp *
            ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) v + 1 / 17 ^ tab.rho : ℚ) : ℝ) +
          sr2lsecSepB τ.oM v Y) ≤
      ((C : ℝ) + 1 + sr2lbqCs bw a.O.sites) * sr2lbqE bw ((sr2LGains a (u, v)).2 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Oe := sr2LEvalO a u v
  have hAP := sr2lbq_tab_AP h tab htO htr hC u v
  have hSO := sr2lbq_sepO_le h (Or.inr rfl) (u := u) hYO
  have h2 : (2 : ℝ)⁻¹ ^ τ.tp = sr2lbqE bw ((a.vt : ℚ) : ℝ) := sr2lbq_inv2_pow bw a.vt h.tp
  have ht : (2 : ℝ) ^ (τ.tp + τ.rt) = sr2lbqE bw (-((a.t : ℚ) : ℝ)) := by
    have := sr2lbq_two_pow bw a.t h.tgt; rw [this]; (try push_cast); (try rfl)
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcO := sr2lbqCs_one_le bw a.O.sites
  have hin : (2 : ℝ)⁻¹ ^ τ.tp *
        ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) v + 1 / 17 ^ tab.rho : ℚ) : ℝ) +
        sr2lsecSepB τ.oM v Y ≤ ((C : ℝ) + 1 + sr2lbqCs bw a.O.sites) *
      sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
        (srLookupQ Oe.sepVals v : ℝ)) := by
    rw [h2]
    have e1 := mul_le_mul_of_nonneg_left hAP (sr2lbqE_pos bw ((a.vt : ℚ) : ℝ)).le
    rw [mul_left_comm, sr2lbqE_mul] at e1
    have := sr2lbq_two_le hb (by linarith : (0 : ℝ) ≤ (C : ℝ) + 1)
      (by linarith : (0 : ℝ) ≤ sr2lbqCs bw a.O.sites)
      (x := ((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
      (y := (srLookupQ Oe.sepVals v : ℝ))
    linarith
  have hcnt : (2 : ℝ) ^ (τ.tp + τ.rt) * (17 : ℝ) ^ dZj ≤
      sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) := by
    rw [ht, ← sr2lbqE_mul]
    have p2 := sr2lbqE_pos bw (-((a.t : ℚ) : ℝ))
    exact mul_le_mul_of_nonneg_left hdZ p2.le
  have hSO0 : 0 ≤ sr2lsecSepB τ.oM v Y := sr2lsec_sepB_nonneg _ _ _ hYp
  have hAP0 : (0 : ℝ) ≤ ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) v + 1 / 17 ^ tab.rho : ℚ) : ℝ) := by
    have := sr2lbq_thQ_prod_nonneg tab v
    push_cast at this ⊢
    positivity
  have hqR : ((sr2LGains a (u, v)).2 : ℝ) ≤ (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) +
      min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
        (srLookupQ Oe.sepVals v : ℝ) := by
    have e : (sr2LGains a (u, v)).2 = min (srLookupQ Oe.sepVals v)
        (a.vt + min (srLookupQ Oe.jointVals v) a.rho) - a.z - a.t := rfl
    rw [e, min_comm]
    push_cast
    linarith
  calc _ ≤ sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) *
        (((C : ℝ) + 1 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
            (srLookupQ Oe.sepVals v : ℝ))) :=
        mul_le_mul hcnt hin (add_nonneg (mul_nonneg (by positivity) hAP0) hSO0)
          (sr2lbqE_pos _ _).le
    _ = ((C : ℝ) + 1 + sr2lbqCs bw a.O.sites) *
          sr2lbqE bw ((-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) +
            min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
              (srLookupQ Oe.sepVals v : ℝ)) :=
        sr2lbqE_mul2 _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR) (by linarith)

end Fac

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
# Affine kind, `hBq`: the class bounds as block products (`ModSr2LayAffineKindTestsBqCmb`)

Prefix `sr2lbq`. For any layout with hidden digit counts `dX = Σ_β dXb β`, `dZ = Σ_β dZb β`:

* `sr2lbq_main_cmb`: `sr2lsokMainBnd ≤ Π_β Q1_β + Π_β Q2_β`;
* `sr2lbq_pure_cmb`: `sr2lsokPureBnd ≤ Π_β Q3_β`;

with the per-block factors `sr2lbqQ1/Q2/Q3` (label and digit counts of the block times its
section factors; the receiver sums are `sr2lbq_rcv1`, `sr2lbq_rcv2`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cmb

variable (lay : Sr2lakLay)

theorem sr2lbq_pow_tot (b : ℝ) (f : Sr2lakTy → ℕ) :
    b ^ lay.tot f = ∏ β ∈ range lay.nB, b ^ f (lay.ty β) := by
  unfold Sr2lakLay.tot Sr2lakLay.off; rw [prod_pow_eq_pow_sum]

/-- The equal-key main value of block `β`. -/
noncomputable def sr2lbqAM (uB : ℕ → ℚ) (C : ℕ → ℚ) (β : ℕ) : ℝ :=
  ((C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) +
    1 / 17 ^ ((lay.ty β).rho + (lay.ty β).nJ) : ℚ) : ℝ)

/-- The equal-key pure value of block `β`. -/
noncomputable def sr2lbqAP (uB : ℕ → ℚ) (C : ℕ → ℚ) (β : ℕ) : ℝ :=
  ((C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) + 1 / 17 ^ (lay.ty β).rho : ℚ) : ℝ)

/-- The main `lsR ≠ lsD` block factor. -/
noncomputable def sr2lbqQ1 (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (dXb dZb : ℕ → ℕ)
    (β : ℕ) : ℝ :=
  (2 : ℝ) ^ ((lay.ty β).rl + (lay.ty β).ap) * (17 : ℝ) ^ (lay.ty β).sp *
    (2 : ℝ) ^ ((lay.ty β).tp + (lay.ty β).rt) * (17 : ℝ) ^ dXb β * (17 : ℝ) ^ dZb β *
    sr2lsecSepB (lay.ty β).fM (uB β) (Y β) *
    ((2 : ℝ)⁻¹ ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lbqAM lay uB C β +
      sr2lsecSepB (lay.ty β).oM (uB β) (Y β))

/-- The main `lsR = lsD` block factor. -/
noncomputable def sr2lbqQ2 (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (dXb dZb : ℕ → ℕ)
    (β : ℕ) : ℝ :=
  (2 : ℝ) ^ ((lay.ty β).tp + (lay.ty β).rt) * (17 : ℝ) ^ dXb β * (17 : ℝ) ^ dZb β *
    sr2lsecJoB (lay.ty β).fM (uB β) *
    ((2 : ℝ)⁻¹ ^ (lay.ty β).tp * sr2lbqAM lay uB C β + sr2lsecSepB (lay.ty β).oM (uB β) (Y β))

/-- The pure block factor. -/
noncomputable def sr2lbqQ3 (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ) (dZb : ℕ → ℕ)
    (β : ℕ) : ℝ :=
  (2 : ℝ) ^ ((lay.ty β).tp + (lay.ty β).rt) * (17 : ℝ) ^ dZb β *
    ((2 : ℝ)⁻¹ ^ (lay.ty β).tp * sr2lbqAP lay uB C β + sr2lsecSepB (lay.ty β).oM (uB β) (Y β))

variable {lay}

theorem sr2lbq_AM_nonneg (uB : ℕ → ℚ) (C : ℕ → ℚ) (hC : ∀ β, 0 ≤ C β) (β : ℕ) :
    0 ≤ sr2lbqAM lay uB C β := by
  unfold sr2lbqAM
  have : (0 : ℚ) ≤ ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) :=
    prod_nonneg fun q _ => by unfold sr2lktThQ; positivity
  have := hC β
  exact_mod_cast (by positivity : (0 : ℚ) ≤ C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q)
    (uB β) + 1 / 17 ^ ((lay.ty β).rho + (lay.ty β).nJ))

theorem sr2lbq_AP_nonneg (uB : ℕ → ℚ) (C : ℕ → ℚ) (hC : ∀ β, 0 ≤ C β) (β : ℕ) :
    0 ≤ sr2lbqAP lay uB C β := by
  unfold sr2lbqAP
  have : (0 : ℚ) ≤ ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q) (uB β) :=
    prod_nonneg fun q _ => by unfold sr2lktThQ; positivity
  have := hC β
  exact_mod_cast (by positivity : (0 : ℚ) ≤ C β * ∏ q, sr2lktThQ (sr2lktMsk (sr2ltkTab lay β) q)
    (uB β) + 1 / 17 ^ (lay.ty β).rho)

theorem sr2lbq_JoB_nonneg (L : List ℕ) (u : ℚ) : 0 ≤ sr2lsecJoB L u := by
  unfold sr2lsecJoB
  exact prod_nonneg fun q _ => by
    have : (0 : ℚ) ≤ sr2lktThQ (L.getD q 0) u := by unfold sr2lktThQ; positivity
    exact_mod_cast this

/-- **Main class bound as block products.** -/
theorem sr2lbq_main_cmb (u : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j) (C : ℕ → ℚ)
    (hC : ∀ β, 0 ≤ C β) (dXb dZb : ℕ → ℕ) (hdX : lay.dX = ∑ β ∈ range lay.nB, dXb β)
    (hdZ : lay.dZ = ∑ β ∈ range lay.nB, dZb β) (ls lt : ℕ) :
    sr2lsokMainBnd lay u Y C ls lt ≤
      ∏ β ∈ range lay.nB, sr2lbqQ1 lay (fun β => u (lay.blkTy β)) Y C dXb dZb β +
        ∏ β ∈ range lay.nB, sr2lbqQ2 lay (fun β => u (lay.blkTy β)) Y C dXb dZb β := by
  set uB : ℕ → ℚ := fun β => u (lay.blkTy β) with huB
  have hA := sr2lbq_AM_nonneg (lay := lay) uB C hC
  have hS : ∀ β, 0 ≤ sr2lsecSepB (lay.ty β).oM (uB β) (Y β) := fun β =>
    sr2lsec_sepB_nonneg _ _ _ (hY β)
  have h1 := sr2lbq_rcv1 (lay := lay) (sr2lbqAM lay uB C) _ hA hS ls lt
  have h2 := sr2lbq_rcv2 (lay := lay) (sr2lbqAM lay uB C) _ hA hS ls lt
  have hSF : 0 ≤ sr2lsokSepF lay uB Y :=
    prod_nonneg fun β _ => sr2lsec_sepB_nonneg _ _ _ (hY β)
  have hJF : 0 ≤ sr2lsokJoF lay uB := prod_nonneg fun β _ => sr2lbq_JoB_nonneg _ _
  unfold sr2lsokMainBnd
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hSF (by positivity))).trans (le_of_eq ?_)
    unfold sr2lbqQ1 sr2lsokSepF
    simp only [prod_mul_distrib]
    rw [show lay.labT = 2 ^ lay.TP * 2 ^ lay.RT from rfl, hdX, hdZ]
    push_cast
    simp only [Sr2lakLay.RL, Sr2lakLay.AP, Sr2lakLay.SP, Sr2lakLay.TP, Sr2lakLay.RT,
      sr2lbq_pow_tot, ← prod_pow_eq_pow_sum, pow_add, prod_mul_distrib]
    push_cast
    ring
  · refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hJF (by positivity))).trans (le_of_eq ?_)
    unfold sr2lbqQ2 sr2lsokJoF
    simp only [prod_mul_distrib]
    rw [show lay.labT = 2 ^ lay.TP * 2 ^ lay.RT from rfl, hdX, hdZ]
    push_cast
    simp only [Sr2lakLay.TP, Sr2lakLay.RT, sr2lbq_pow_tot, ← prod_pow_eq_pow_sum, pow_add,
      prod_mul_distrib]
    push_cast
    ring

/-- **Pure class bound as a block product.** -/
theorem sr2lbq_pure_cmb (u : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (hY : ∀ β j, 0 < Y β j) (C : ℕ → ℚ)
    (hC : ∀ β, 0 ≤ C β) (dZb : ℕ → ℕ) (hdZ : lay.dZ = ∑ β ∈ range lay.nB, dZb β) (ls lt : ℕ) :
    sr2lsokPureBnd lay u Y C ls lt ≤
      ∏ β ∈ range lay.nB, sr2lbqQ3 lay (fun β => u (lay.blkTy β)) Y C dZb β := by
  set uB : ℕ → ℚ := fun β => u (lay.blkTy β) with huB
  have hA := sr2lbq_AP_nonneg (lay := lay) uB C hC
  have hS : ∀ β, 0 ≤ sr2lsecSepB (lay.ty β).oM (uB β) (Y β) := fun β =>
    sr2lsec_sepB_nonneg _ _ _ (hY β)
  have h2 := sr2lbq_rcv2 (lay := lay) (sr2lbqAP lay uB C) _ hA hS ls lt
  unfold sr2lsokPureBnd
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  unfold sr2lbqQ3
  simp only [prod_mul_distrib]
  rw [show lay.labT = 2 ^ lay.TP * 2 ^ lay.RT from rfl, hdZ]
  push_cast
  simp only [Sr2lakLay.TP, Sr2lakLay.RT, sr2lbq_pow_tot, ← prod_pow_eq_pow_sum, pow_add,
    prod_mul_distrib]
  push_cast
  ring

end Cmb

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
# W16(a) affine kind, piece C: the crossing rates of the layout (`ModSr2LayAffineKindRecipeRates`)

Prefix `sr2lakrt`. For the recipe layout `sr2lakLay L n η N es`:
* `sr2lakrt_tot`: every total is `Σ_j ns_j · f(type j)`;
* `sr2lakrt_sec`: per affine type, `fT + oT = b_w · tgt_j` and `fS + oS = b_w · cross_j` (exact
  widths);
* `sr2lakrt_ns_le`: `ns_j b_w ≤ λ_j Lr + b_w`;
* `sr2lakrt_rates`: at `0 < η ≤ sr2lakEmax L` and `N ≥ N0`, the crossing count
  `FT + OT ≤ K0 (log₂ N + 1)` and the two exchange-rate bounds of `Sr2lakaRates`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Totals -/

theorem sr2lakrt_range_getD (g : ℕ → ℕ) : ∀ l : List ℕ,
    ∑ β ∈ range l.length, g (l.getD β 0) = (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sr2lakrt_range_getD g l, add_comm]

theorem sr2lakrt_sum_flatMap {α : Type*} (F : α → List ℕ) :
    ∀ l : List α, (l.flatMap F).sum = (l.map fun a => (F a).sum).sum
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, sr2lakrt_sum_flatMap F l]

section Tot

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **Totals of the layout**: `tot f = Σ_j ns_j · f(type j)`. -/
theorem sr2lakrt_tot (f : Sr2lakTy → ℕ) :
    (sr2lakLay L n η N es).tot f =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j * f (sr2lakTy L n j) := by
  unfold Sr2lakLay.tot Sr2lakLay.off Sr2lakLay.ty
  show ∑ i ∈ range (sr2lakBlks L n η N es).length,
      f (sr2lakTys L n ((sr2lakBlks L n η N es).getD i 0)) = _
  rw [sr2lakrt_range_getD (fun k => f (sr2lakTys L n k))]
  unfold sr2lakBlks
  rw [List.map_flatMap, sr2lakrt_sum_flatMap]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  unfold sr2lakTys
  rw [dif_pos j.isLt]

end Tot

/-! ## 2. Per-type crossing widths -/

section Sec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Exact crossing widths of an affine type**: `fT + oT = b_w · tgt`, `fS + oS = b_w · cross`. -/
theorem sr2lakrt_sec (j : Fin L.nb) :
    (((sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) = sr2lakBw L n * sr2lakoTgt (L.blk j) ∧
    (((sr2lakTy L n j).fS + (sr2lakTy L n j).oS : ℕ) : ℚ) =
      sr2lakBw L n * sr2stCrossCap (L.blk j) := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hmem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
    fun q hq h0 => sr2lakro_W hL n j (sr2lak_affRate_mem hr hq) h0
  have hWF : ∀ s ∈ a.F.sites, ((sr2lakrW (sr2lakBw L n) s.2 : ℕ) : ℚ) = sr2lakBw L n * s.2 :=
    fun s hs => hmem s.2 (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨s, hs, rfl⟩))))) (sr2lakry_valid hAff.masksF s hs).2.2.le
  have hWO : ∀ s ∈ a.O.sites, ((sr2lakrW (sr2lakBw L n) s.2 : ℕ) : ℚ) = sr2lakBw L n * s.2 :=
    fun s hs => hmem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hAff.masksO s hs).2.2.le
  obtain ⟨-, eSF, eTF, -⟩ := sr2lakry_section (bw := sr2lakBw L n) hAff.masksF hWF
  obtain ⟨-, eSO, eTO, -⟩ := sr2lakry_section (bw := sr2lakBw L n) hAff.masksO hWO
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  rw [hty]
  unfold sr2lakoTgt sr2stCrossCap
  rw [hr]
  refine ⟨?_, ?_⟩
  · push_cast
    change ((17 * (sr2lakrMasks (sr2lakBw L n) a.F.sites).length -
        sr2lakrPop (sr2lakrMasks (sr2lakBw L n) a.F.sites) : ℕ) : ℚ) +
      ((17 * (sr2lakrMasks (sr2lakBw L n) a.O.sites).length -
        sr2lakrPop (sr2lakrMasks (sr2lakBw L n) a.O.sites) : ℕ) : ℚ) = _
    rw [eTF, eTO]; unfold sr2LEvalF sr2LEvalO; ring
  · push_cast
    change ((sr2lakrPop (sr2lakrMasks (sr2lakBw L n) a.F.sites) : ℕ) : ℚ) +
      ((sr2lakrPop (sr2lakrMasks (sr2lakBw L n) a.O.sites) : ℕ) : ℚ) = _
    rw [eSF, eSO]; unfold sr2LEvalF sr2LEvalO; ring

end Sec

/-! ## 3. Block counts and the rate bounds -/

section Rates

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- `ns_j b_w ≤ λ_j Lr + b_w`. -/
theorem sr2lakrt_ns_le {η : ℚ} {N : ℕ} {es : List ℕ} (hlam : ∀ j, 0 ≤ L.lam (es.map (srExchRate N)) j)
    (hLr : 0 ≤ sr2lnksLr L η N) (j : Fin L.nb) :
    ((sr2lakNs L n η N es j : ℕ) : ℝ) * sr2lakBw L n ≤
      ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N + sr2lakBw L n := by
  rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h0 | h0
  · rw [h0]; push_cast; simp only [mul_zero, add_zero]
    exact mul_nonneg (by exact_mod_cast hlam j) hLr
  · have hb : (0 : ℝ) < sr2lakBw L n := by exact_mod_cast h0
    have hc := (Nat.ceil_lt_add_one (by
      have : (0 : ℝ) ≤ ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) := by exact_mod_cast hlam j
      positivity : (0 : ℝ) ≤ ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N /
        sr2lakBw L n)).le
    have e : (sr2lakNs L n η N es j : ℕ) = ⌈((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) *
        sr2lnksLr L η N / sr2lakBw L n⌉₊ := rfl
    rw [e]
    calc (⌈((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N / sr2lakBw L n⌉₊ : ℝ) *
          sr2lakBw L n ≤ (((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N /
            sr2lakBw L n + 1) * sr2lakBw L n := mul_le_mul_of_nonneg_right hc hb.le
      _ = _ := by field_simp

/-- A total whose per-type widths are `b_w g_j` is at most `Lr · mix g + b_w Σ g`. -/
theorem sr2lakrt_tot_le {η : ℚ} {N : ℕ} {es : List ℕ}
    (hlam : ∀ j, 0 ≤ L.lam (es.map (srExchRate N)) j) (hLr : 0 ≤ sr2lnksLr L η N)
    (f : Sr2lakTy → ℕ) (g : Fin L.nb → ℚ) (hg : ∀ j, 0 ≤ g j)
    (hf : ∀ j, ((f (sr2lakTy L n j) : ℕ) : ℚ) = sr2lakBw L n * g j) :
    (((sr2lakLay L n η N es).tot f : ℕ) : ℝ) ≤
      sr2lnksLr L η N * ((L.mix (es.map (srExchRate N)) g : ℚ) : ℝ) +
        sr2lakBw L n * ((∑ j, g j : ℚ) : ℝ) := by
  rw [sr2lakrt_tot]
  unfold Sr2LaySpec.mix
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (((f (sr2lakTy L n j) : ℕ) : ℝ)) = sr2lakBw L n * (g j : ℝ) := by exact_mod_cast hf j
  rw [h1]
  have h2 := sr2lakrt_ns_le n hlam hLr j
  have hgj : (0 : ℝ) ≤ (g j : ℝ) := by exact_mod_cast hg j
  have := mul_le_mul_of_nonneg_right h2 hgj
  nlinarith

/-- `mix g ≤ Σ g` for `g ≥ 0`. -/
theorem sr2lakrt_mix_le {xs : List ℚ} (hlam : ∀ j, 0 ≤ L.lam xs j) (hsum : ∑ j, L.lam xs j = 1)
    (g : Fin L.nb → ℚ) (hg : ∀ j, 0 ≤ g j) : L.mix xs g ≤ ∑ j, g j := by
  unfold Sr2LaySpec.mix
  refine Finset.sum_le_sum fun j _ => ?_
  have : L.lam xs j ≤ 1 := hsum ▸ Finset.single_le_sum (fun i _ => hlam i) (Finset.mem_univ j)
  nlinarith [hg j, hlam j]

theorem sr2lakrt_mix_nonneg {xs : List ℚ} (hlam : ∀ j, 0 ≤ L.lam xs j)
    (g : Fin L.nb → ℚ) (hg : ∀ j, 0 ≤ g j) : 0 ≤ L.mix xs g :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hg j)

include hk hL in
/-- **The rate core**: for `0 < η ≤ sr2lakEmax`, `ℓ = log₂ N ≥ 1`, a total with per-type widths
`b_w g_j` (`0 ≤ g_j`, `Σ g ≤ Rs`) is at most `(ℓ + 1)(2 Rs) + b_w Rs` and at most
`ℓ (mix g + σ/8) + (2 + b_w) Rs`. -/
theorem sr2lakrt_core {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (f : Sr2lakTy → ℕ) (g : Fin L.nb → ℚ)
    (hg : ∀ j, 0 ≤ g j) (hgR : ∑ j, g j ≤ sr2lakeRs L)
    (hf : ∀ j, ((f (sr2lakTy L n j) : ℕ) : ℚ) = sr2lakBw L n * g j) :
    (((sr2lakLay L n η N es).tot f : ℕ) : ℚ) ≤
        ((Nat.log2 N : ℚ) + 1) * (2 * sr2lakeRs L) + sr2lakBw L n * sr2lakeRs L ∧
      (((sr2lakLay L n η N es).tot f : ℕ) : ℚ) ≤
        (Nat.log2 N : ℚ) * (L.mix (es.map (srExchRate N)) g + sr2LSlack / 8) +
          (2 + sr2lakBw L n) * sr2lakeRs L := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have hδe : sr2lakeDel L = sr2lnksDel L := by unfold sr2lakeDel; rw [if_pos hδ]
  have hRs := sr2lakeRs_nonneg L
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  -- η/δ ≤ σ/(8(1+Rs))
  have hq : η / sr2lnksDel L ≤ sr2LSlack / (8 * (1 + sr2lakeRs L)) := by
    rw [div_le_iff₀ hδ]
    calc η ≤ sr2lakEmax L := hηm
      _ = sr2LSlack / (8 * (1 + sr2lakeRs L)) * sr2lnksDel L := by
        unfold sr2lakEmax; rw [hδe]; ring
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  set q := η / sr2lnksDel L with hqdef
  have hqRs : q * sr2lakeRs L ≤ sr2LSlack / 8 := by
    have h8 : (0 : ℚ) < 8 * (1 + sr2lakeRs L) := by positivity
    calc q * sr2lakeRs L ≤ sr2LSlack / (8 * (1 + sr2lakeRs L)) * sr2lakeRs L :=
          mul_le_mul_of_nonneg_right hq hRs
      _ ≤ sr2LSlack / (8 * (1 + sr2lakeRs L)) * (1 + sr2lakeRs L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = sr2LSlack / 8 := by field_simp
  have hq1 : q ≤ 1 := by
    have : sr2LSlack / (8 * (1 + sr2lakeRs L)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hLr : sr2lnksLr L η N = ((((Nat.log2 N : ℚ) + 1) * (1 + q) : ℚ) : ℝ) := rfl
  have hLr0 : 0 ≤ sr2lnksLr L η N := by rw [hLr]; exact_mod_cast (by positivity)
  have hT := sr2lakrt_tot_le n hlam hLr0 f g hg hf
  rw [hLr] at hT
  set m := L.mix (es.map (srExchRate N)) g with hm
  have hm0 : 0 ≤ m := sr2lakrt_mix_nonneg hlam g hg
  have hmR : m ≤ sr2lakeRs L := (sr2lakrt_mix_le hlam hsum g hg).trans hgR
  have hT' : (((sr2lakLay L n η N es).tot f : ℕ) : ℚ) ≤
      (((Nat.log2 N : ℚ) + 1) * (1 + q)) * m + sr2lakBw L n * ∑ j, g j := by
    exact_mod_cast hT
  have hbw : (0 : ℚ) ≤ sr2lakBw L n := Nat.cast_nonneg _
  have hgb := mul_le_mul_of_nonneg_left hgR hbw
  have hℓ : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have hqm : q * m ≤ sr2LSlack / 8 := (mul_le_mul_of_nonneg_left hmR hq0).trans hqRs
  constructor
  · have h1 : (1 + q) * m ≤ 2 * sr2lakeRs L := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ (Nat.log2 N : ℚ) + 1)
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hqm hℓ
    have h2 : (1 + q) * m ≤ 2 * sr2lakeRs L := by nlinarith
    nlinarith

theorem sr2lakrt_tot_add (lay : Sr2lakLay) (f g : Sr2lakTy → ℕ) :
    lay.tot f + lay.tot g = lay.tot (fun τ => f τ + g τ) := by
  unfold Sr2lakLay.tot Sr2lakLay.off
  rw [← Finset.sum_add_distrib]

include hk hL in
/-- **The layout rates** (`cross`, `rateT`, `rateS` of `Sr2lakaRates`) at `0 < η ≤ sr2lakEmax L`,
for `b_w > 0` and all large `N`. -/
theorem sr2lakrt_rates (hbw : 0 < sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ N0 K0 : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT ≤ K0 * (Nat.log2 N + 1) ∧
      srExchRate N ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) ≤
        L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack ∧
      srExchRate N ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) ≤
        L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack := by
  have hσ := sr2LSlack_pos
  have hRs := sr2lakeRs_nonneg L
  have hb : (0 : ℚ) < sr2lakBw L n := by exact_mod_cast hbw
  set k0 := ⌈8 * (2 + (sr2lakBw L n : ℚ)) * sr2lakeRs L / sr2LSlack⌉₊ + 1 with hk0
  refine ⟨2 ^ k0, ⌈2 * sr2lakeRs L + sr2lakBw L n * sr2lakeRs L⌉₊, Nat.one_le_two_pow,
    fun N es hN hdom => ?_⟩
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := k0); omega
  have hℓ : k0 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  have hℓq : (k0 : ℚ) ≤ Nat.log2 N := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℚ) ≤ Nat.log2 N := by
    have : (1 : ℚ) ≤ k0 := by exact_mod_cast (show 1 ≤ k0 by omega)
    linarith
  have hbig : 8 * (2 + (sr2lakBw L n : ℚ)) * sr2lakeRs L / sr2LSlack ≤ Nat.log2 N := by
    have := Nat.le_ceil (8 * (2 + (sr2lakBw L n : ℚ)) * sr2lakeRs L / sr2LSlack)
    have : (k0 : ℚ) = ⌈8 * (2 + (sr2lakBw L n : ℚ)) * sr2lakeRs L / sr2LSlack⌉₊ + 1 := by
      rw [hk0]; push_cast; ring
    linarith
  have hbig' : (2 + (sr2lakBw L n : ℚ)) * sr2lakeRs L ≤ Nat.log2 N * (sr2LSlack / 8) := by
    rw [div_le_iff₀ hσ] at hbig; linarith
  have hmax : max 1 ((Nat.log2 N : ℕ) : ℚ) = Nat.log2 N := max_eq_right hℓ1
  -- the two sections
  have hsec := sr2lakrt_sec hk hL n
  have hpos : ∀ (g : Fin L.nb → ℚ) (f : Sr2lakTy → ℕ),
      (∀ j, ((f (sr2lakTy L n j) : ℕ) : ℚ) = sr2lakBw L n * g j) → ∀ j, 0 ≤ g j := by
    intro g f hf j
    have := hf j
    have h0 : (0 : ℚ) ≤ ((f (sr2lakTy L n j) : ℕ) : ℚ) := Nat.cast_nonneg _
    rw [this] at h0
    exact (mul_nonneg_iff_of_pos_left hb).1 h0
  have hT : ∀ j, (((fun τ : Sr2lakTy => τ.fT + τ.oT) (sr2lakTy L n j) : ℕ) : ℚ) =
      sr2lakBw L n * sr2lakoTgt (L.blk j) := fun j => (hsec j).1
  have hS : ∀ j, (((fun τ : Sr2lakTy => τ.fS + τ.oS) (sr2lakTy L n j) : ℕ) : ℚ) =
      sr2lakBw L n * sr2stCrossCap (L.blk j) := fun j => (hsec j).2
  have hgT := hpos (fun j => sr2lakoTgt (L.blk j)) (fun τ => τ.fT + τ.oT) hT
  have hgS := hpos (fun j => sr2stCrossCap (L.blk j)) (fun τ => τ.fS + τ.oS) hS
  have hRT : ∑ j, sr2lakoTgt (L.blk j) ≤ sr2lakeRs L := Finset.sum_le_sum fun j _ => by
    have := le_abs_self (sr2lakoTgt (L.blk j)); have := abs_nonneg (sr2stCrossCap (L.blk j)); linarith
  have hRS : ∑ j, sr2stCrossCap (L.blk j) ≤ sr2lakeRs L := Finset.sum_le_sum fun j _ => by
    have := le_abs_self (sr2stCrossCap (L.blk j)); have := abs_nonneg (sr2lakoTgt (L.blk j)); linarith
  obtain ⟨cT1, cT2⟩ := sr2lakrt_core hk hL n hη hηm hdom (fun τ => τ.fT + τ.oT) _ hgT hRT hT
  obtain ⟨-, cS2⟩ := sr2lakrt_core hk hL n hη hηm hdom (fun τ => τ.fS + τ.oS) _ hgS hRS hS
  have eT : (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT =
      (sr2lakLay L n η N es).tot (fun τ => τ.fT + τ.oT) := sr2lakrt_tot_add _ _ _
  have eS : (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS =
      (sr2lakLay L n η N es).tot (fun τ => τ.fS + τ.oS) := sr2lakrt_tot_add _ _ _
  have hrate : ∀ (x : ℕ) (m : ℚ), (x : ℚ) ≤ (Nat.log2 N : ℚ) * (m + sr2LSlack / 8) +
      (2 + sr2lakBw L n) * sr2lakeRs L → srExchRate N x ≤ m + sr2LSlack := by
    intro x m hx
    unfold srExchRate
    rw [hmax, div_le_iff₀ (by linarith)]
    have : (Nat.log2 N : ℚ) * (m + sr2LSlack / 8) + (Nat.log2 N : ℚ) * (sr2LSlack / 8) ≤
        (m + sr2LSlack) * Nat.log2 N := by nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [eT]
    have hK := Nat.le_ceil (2 * sr2lakeRs L + sr2lakBw L n * sr2lakeRs L)
    have : (((sr2lakLay L n η N es).tot (fun τ => τ.fT + τ.oT) : ℕ) : ℚ) ≤
        ((⌈2 * sr2lakeRs L + sr2lakBw L n * sr2lakeRs L⌉₊ * (Nat.log2 N + 1) : ℕ) : ℚ) := by
      push_cast
      have h1 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℚ) ≤ (Nat.log2 N : ℚ) + 1)
      have h3 : 0 ≤ (Nat.log2 N : ℚ) * ((sr2lakBw L n : ℚ) * sr2lakeRs L) := by positivity
      nlinarith
    exact_mod_cast this
  · rw [eT]; exact hrate _ _ cT2
  · rw [eS]; exact hrate _ _ cS2

end Rates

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
# Affine kind, `hBq`: the recipe's base types (`ModSr2LayAffineKindTestsBqRec`)

Prefix `sr2lbq`.

* `sr2lbq_Z_pos`: a valid section has positive weights at its powers.
* `sr2lbqYv`, `sr2lbq_tilt1/2`: one tilt function for the F and O sections of a block (F first),
  equal to the checker's weights on both sections, under `Sr2lbqCons` (shared masks carry equal
  F/O weights); `sr2lbq_maskOK` gets Nodup and `Sr2lbqCons` from the ledger guard
  `Sr2laAffOK.maskOK` (`sr2LMaskOK`).
* `sr2lbq_src`: the source-label count `2^{rl+ap} 17^{sp} ≤ 2^{bw y}` of `sr2lakTyA`, for
  `5 ≤ bw (y + f − vy − xf)` (the `mixed` guard times `bw`).
* `sr2lbq_tyH`: the recipe's base type `j` satisfies `Sr2lbqTyH` for `5 ≤ bw σ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Weights -/

theorem sr2lbq_Z_pos {sites : List (ℕ × ℚ)} {scales : List (ℚ × List ℚ)} {powers : List ℚ}
    (hv : (srEvalMaskSection 17 sites scales powers).valid = true) {u : ℚ} (hu : u ∈ powers) :
    ∀ i < sites.length, 0 < (sr2lklZ scales u).getD i 0 := by
  intro i hi
  simp only [srEvalMaskSection, Bool.and_eq_true, List.all_eq_true] at hv
  have h := hv.2 (sr2lklZ scales u) (List.mem_map.2 ⟨u, sr2lkl_mem_dedup hu, rfl⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have hi' : i < (sr2lklZ scales u).length := h.1 ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact h.2 _ (List.getElem_mem hi')

/-- F/O weight consistency on shared masks. -/
def Sr2lbqCons (S1 : List (ℕ × ℚ)) (Z1 : List ℚ) (S2 : List (ℕ × ℚ)) (Z2 : List ℚ) : Prop :=
  ∀ i1 i2 (h1 : i1 < S1.length) (h2 : i2 < S2.length), S1[i1].1 = S2[i2].1 →
    Z1.getD i1 0 = Z2.getD i2 0

/-- The tilt of a block: the F weight of a mask of `S1`, else its O weight, else `1`. -/
noncomputable def sr2lbqYv (S1 : List (ℕ × ℚ)) (Z1 : List ℚ) (S2 : List (ℕ × ℚ)) (Z2 : List ℚ)
    (m : ℕ) : ℝ :=
  if (S1.map Prod.fst).idxOf m < S1.length then ((Z1.getD ((S1.map Prod.fst).idxOf m) 0 : ℚ) : ℝ)
  else if (S2.map Prod.fst).idxOf m < S2.length then
    ((Z2.getD ((S2.map Prod.fst).idxOf m) 0 : ℚ) : ℝ)
  else 1

section Tilt

variable {S1 S2 : List (ℕ × ℚ)} {Z1 Z2 : List ℚ}

theorem sr2lbq_idxOf (hnd : (S1.map Prod.fst).Nodup) (i : Fin S1.length) :
    (S1.map Prod.fst).idxOf (S1.get i).1 = i.val := by
  have h := List.Nodup.idxOf_getElem hnd i.val (by simp)
  simpa using h

theorem sr2lbqYv_pos (h1 : ∀ i < S1.length, 0 < Z1.getD i 0) (h2 : ∀ i < S2.length, 0 < Z2.getD i 0)
    (m : ℕ) : 0 < sr2lbqYv S1 Z1 S2 Z2 m := by
  unfold sr2lbqYv
  split_ifs with ha hb
  · have := h1 _ (by simpa using ha); exact_mod_cast this
  · have := h2 _ (by simpa using hb); exact_mod_cast this
  · exact one_pos

theorem sr2lbq_tilt1 (hnd : (S1.map Prod.fst).Nodup) (i : Fin S1.length) :
    sr2lbqYv S1 Z1 S2 Z2 (S1.get i).1 = ((Z1.getD i.val 0 : ℚ) : ℝ) := by
  unfold sr2lbqYv
  rw [sr2lbq_idxOf hnd i, if_pos i.isLt]

theorem sr2lbq_tilt2 (hnd : (S2.map Prod.fst).Nodup) (hc : Sr2lbqCons S1 Z1 S2 Z2)
    (i : Fin S2.length) :
    sr2lbqYv S1 Z1 S2 Z2 (S2.get i).1 = ((Z2.getD i.val 0 : ℚ) : ℝ) := by
  unfold sr2lbqYv
  split_ifs with ha hb
  · have hlt : (S1.map Prod.fst).idxOf (S2.get i).1 < (S1.map Prod.fst).length := by simpa using ha
    have hm := List.getElem_idxOf hlt
    simp only [List.getElem_map, List.get_eq_getElem] at hm
    rw [hc _ i.val ha i.isLt hm]
  · rw [sr2lbq_idxOf hnd i]
  · exact absurd (by rw [sr2lbq_idxOf hnd i]; exact i.isLt) hb

theorem sr2lbq_tilt1' (hnd : (S1.map Prod.fst).Nodup) (h1 : ∀ i < S1.length, 0 < Z1.getD i 0)
    {sc : List (ℚ × List ℚ)} {u : ℚ} (hZ : Z1 = sr2lklZ sc u) :
    Sr2lbqTilt (sr2lbqYv S1 Z1 S2 Z2) S1 sc u := by
  intro i
  subst hZ
  exact ⟨h1 i.val i.isLt, sr2lbq_tilt1 hnd i⟩

theorem sr2lbq_tilt2' (hnd : (S2.map Prod.fst).Nodup) (hc : Sr2lbqCons S1 Z1 S2 Z2)
    (h2 : ∀ i < S2.length, 0 < Z2.getD i 0)
    {sc : List (ℚ × List ℚ)} {u : ℚ} (hZ : Z2 = sr2lklZ sc u) :
    Sr2lbqTilt (sr2lbqYv S1 Z1 S2 Z2) S2 sc u := by
  intro i
  subst hZ
  exact ⟨h2 i.val i.isLt, sr2lbq_tilt2 hnd hc i⟩

/-- The ledger's `Bool` guards. -/
theorem sr2lbq_nodupB : ∀ l : List ℕ, sr2LNodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [sr2LNodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, sr2lbq_nodupB l h.2⟩
    have := h.1
    simp [hx] at this

theorem sr2lbq_consB (h : sr2LConsB S1 Z1 S2 Z2 = true) : Sr2lbqCons S1 Z1 S2 Z2 := by
  intro i1 i2 h1 h2 he
  simp only [sr2LConsB, List.all_eq_true, List.mem_range] at h
  have := h i1 h1 i2 h2
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, he] at this
  simpa using this

theorem sr2lbq_Z_eq (sc : List (ℚ × List ℚ)) (t : ℚ) : sr2LZ sc t = sr2lklZ sc t := by
  unfold sr2LZ sr2lklZ; rfl

/-- **The mask guard** `maskOK` of `Sr2laAffOK`: Nodup per section and F/O consistency. -/
theorem sr2lbq_maskOK {a : Sr2Affine} {u : ℚ} (h : sr2LMaskOK a u = true) :
    (a.F.sites.map Prod.fst).Nodup ∧ (a.O.sites.map Prod.fst).Nodup ∧
      Sr2lbqCons a.F.sites (sr2lklZ a.F.weights u) a.O.sites (sr2lklZ a.O.weights u) := by
  simp only [sr2LMaskOK, Bool.and_eq_true] at h
  refine ⟨sr2lbq_nodupB _ h.1.1, sr2lbq_nodupB _ h.1.2, ?_⟩
  have := sr2lbq_consB h.2
  simpa only [sr2lbq_Z_eq] using this

end Tilt

/-! ## 2. The source-label count -/

theorem sr2lbq_clog_sp (Wxf Wf : ℕ) :
    Nat.clog 2 (17 ^ (Nat.log 17 (2 ^ Wxf) - Nat.log 17 (2 ^ Wf))) ≤ 5 + Wxf - Wf := by
  set J := Nat.log 17 (2 ^ Wxf)
  set X := Nat.log 17 (2 ^ Wf)
  rcases le_or_gt J X with hJX | hJX
  · rw [Nat.sub_eq_zero_of_le hJX, pow_zero, Nat.clog_one_right]; exact Nat.zero_le _
  · have h1 : 17 ^ J ≤ 2 ^ Wxf := Nat.pow_log_le_self 17 (by positivity)
    have h2 : 2 ^ Wf < 17 ^ (X + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hsp : 17 ^ (J - X) * 17 ^ X = 17 ^ J := by rw [← pow_add, Nat.sub_add_cancel hJX.le]
    have h3 : 17 ^ (J - X) * 2 ^ Wf < 2 ^ (5 + Wxf) := by
      calc 17 ^ (J - X) * 2 ^ Wf < 17 ^ (J - X) * 17 ^ (X + 1) :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 17 * 17 ^ J := by rw [pow_succ, ← mul_assoc, hsp, mul_comm]
        _ ≤ 17 * 2 ^ Wxf := Nat.mul_le_mul_left _ h1
        _ < 2 ^ 5 * 2 ^ Wxf := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ = 2 ^ (5 + Wxf) := by rw [pow_add]
    have hle : Wf ≤ 5 + Wxf := by
      by_contra hc
      push_neg at hc
      have : 2 ^ (5 + Wxf) ≤ 2 ^ Wf := Nat.pow_le_pow_right (by norm_num) hc.le
      have : 2 ^ Wf ≤ 17 ^ (J - X) * 2 ^ Wf := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have h4 : 17 ^ (J - X) ≤ 2 ^ (5 + Wxf - Wf) := by
      have : 2 ^ (5 + Wxf) = 2 ^ (5 + Wxf - Wf) * 2 ^ Wf := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [this] at h3
      exact (Nat.lt_of_mul_lt_mul_right h3).le
    exact Nat.clog_le_of_le_pow h4

/-- **The source-label count.** -/
theorem sr2lbq_src (a : Sr2Affine) (bw : ℕ)
    (hy : ((sr2lakrW bw a.y : ℕ) : ℚ) = bw * a.y) (hvy : ((sr2lakrW bw a.vy : ℕ) : ℚ) = bw * a.vy)
    (hxf : ((sr2lakrW bw a.xf : ℕ) : ℚ) = bw * a.xf)
    (hf : ((sr2lakrW bw (a.k - a.y - a.t - a.z) : ℕ) : ℚ) = bw * (a.k - a.y - a.t - a.z))
    (hvl : a.vy ≤ a.y) (hbig : 5 ≤ (bw : ℚ) * (a.y + (a.k - a.y - a.t - a.z) - a.vy - a.xf)) :
    (2 : ℝ) ^ ((sr2lakrW bw a.y - sr2lakrAp a bw - Nat.clog 2 (17 ^ sr2lakrSp a bw)) +
        sr2lakrAp a bw) * (17 : ℝ) ^ sr2lakrSp a bw ≤ sr2lbqE bw (-a.y) := by
  rw [← sr2lbq_two_pow bw a.y hy]
  set Wy := sr2lakrW bw a.y
  set Wvy := sr2lakrW bw a.vy
  set c := Nat.clog 2 (17 ^ sr2lakrSp a bw)
  have hc : c ≤ 5 + sr2lakrW bw a.xf - sr2lakrW bw (a.k - a.y - a.t - a.z) :=
    sr2lbq_clog_sp _ _
  -- `Wvy + c ≤ Wy`
  have hfit : Wvy + c ≤ Wy := by
    rcases Nat.eq_zero_or_pos c with h0 | _
    · rw [h0, add_zero]
      have : (Wvy : ℚ) ≤ Wy := by
        rw [hvy, hy]; exact mul_le_mul_of_nonneg_left hvl (Nat.cast_nonneg _)
      exact_mod_cast this
    · have hq : ((Wvy + (5 + sr2lakrW bw a.xf) : ℕ) : ℚ) ≤
          ((Wy + sr2lakrW bw (a.k - a.y - a.t - a.z) : ℕ) : ℚ) := by
        push_cast; rw [hvy, hy, hxf, hf]; nlinarith
      have hq' : Wvy + (5 + sr2lakrW bw a.xf) ≤ Wy + sr2lakrW bw (a.k - a.y - a.t - a.z) := by
        exact_mod_cast hq
      omega
  have hsp : (17 : ℝ) ^ sr2lakrSp a bw ≤ (2 : ℝ) ^ c := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (17 ^ sr2lakrSp a bw)
    exact_mod_cast this
  have he : Wy - sr2lakrAp a bw - c + sr2lakrAp a bw + c = Wy := by
    show Wy - Wvy - c + Wvy + c = Wy; omega
  calc (2 : ℝ) ^ (Wy - sr2lakrAp a bw - c + sr2lakrAp a bw) * (17 : ℝ) ^ sr2lakrSp a bw
      ≤ (2 : ℝ) ^ (Wy - sr2lakrAp a bw - c + sr2lakrAp a bw) * (2 : ℝ) ^ c :=
        mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = (2 : ℝ) ^ Wy := by rw [← pow_add, he]

/-! ## 3. The recipe's base types -/

section Rec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lbq_ty_eq (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) :
    sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
  unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]

include hk hL in
/-- Exact widths of the affine rates at the recipe's block length. -/
theorem sr2lbq_W (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) {q : ℚ}
    (hq : q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw) (h0 : 0 ≤ q) :
    ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
  sr2lakro_W hL n j (sr2lak_affRate_mem hr hq) h0

include hk hL in
/-- **The recipe's base type `j` satisfies `Sr2lbqTyH`** once `5 ≤ bw σ`. -/
theorem sr2lbq_tyH (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) :
    Sr2lbqTyH (sr2lakTy L n j) a (sr2lakBw L n) := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  set bw := sr2lakBw L n with hbw
  have hbw0 : 0 < bw := by
    rcases Nat.eq_zero_or_pos bw with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have W := fun q hq h0 => sr2lbq_W hk hL n j hr (q := q) hq h0
  have hy := W a.y (by simp [sr2lakAffRates]) (by linarith [hA.y_pos])
  have ht := W a.t (by simp [sr2lakAffRates]) (by linarith [hA.t_pos])
  have hz := W a.z (by simp [sr2lakAffRates]) (by linarith [hA.z_pos])
  have hxf := W a.xf (by simp [sr2lakAffRates]) (by linarith [hA.xf_pos])
  have hvy := W a.vy (by simp [sr2lakAffRates]) (by linarith [hA.vy_pos])
  have hvt := W a.vt (by simp [sr2lakAffRates]) (by linarith [hA.vt_pos])
  have hrho := W a.rho (by simp [sr2lakAffRates]) (by linarith [hA.rho_z, hA.z_pos])
  have hf := W (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hA.f_pos])
  have hWF : ∀ s ∈ a.F.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 := fun s hs =>
    W s.2 (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))))
      (sr2lakry_valid hA.masksF s hs).2.2.le
  have hWO : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 := fun s hs =>
    W s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hA.masksO s hs).2.2.le
  rw [sr2lbq_ty_eq hk hL n j hr]
  refine ⟨hbw0, rfl, rfl, hvy, hvt, rfl, rfl, hrho, hxf, hWF, hWO,
    fun s hs => (sr2lakry_valid hA.masksF s hs).2.2,
    fun s hs => (sr2lakry_valid hA.masksO s hs).2.2, ?_, ?_, ?_, ?_⟩
  · exact (sr2lbq_maskOK hA.maskOK).1
  · exact (sr2lbq_maskOK hA.maskOK).2.1
  · exact sr2lbq_src a bw hy hvy hxf hf (by linarith [hA.vy_lt])
      (le_trans hbig (mul_le_mul_of_nonneg_left hA.mixed (Nat.cast_nonneg _)))
  · show ((sr2lakrW bw a.vt + (sr2lakrW bw a.t - sr2lakrW bw a.vt) : ℕ) : ℚ) = bw * a.t
    have hle : sr2lakrW bw a.vt ≤ sr2lakrW bw a.t := by
      have : ((sr2lakrW bw a.vt : ℕ) : ℚ) ≤ sr2lakrW bw a.t := by
        rw [hvt, ht]; exact mul_le_mul_of_nonneg_left (by linarith [hA.vt_lt]) (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [Nat.add_sub_cancel' hle, ht]

end Rec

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
# Affine kind, `hBq`: `clog₂` is eventually small (`ModSr2LayAffineKindTestsBqEv`)

Prefix `sr2lbq`. Spec-free.
* `sr2lbq_clog_small`: for `D : ℕ`, `0 < ε`, eventually `D · clog₂ x ≤ ε x`.
* `sr2lbq_clog_mul`, `sr2lbq_clog_pow`: `clog₂ (x y) ≤ clog₂ x + clog₂ y`, `clog₂ (x^P) ≤ P clog₂ x`.
* `sr2lbq_cbw_small`: `(A + P clog₂ b)/b ≤ ε` for all large `b`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lbq_clog_mul (x y : ℕ) : Nat.clog 2 (x * y) ≤ Nat.clog 2 x + Nat.clog 2 y := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) x) (Nat.le_pow_clog (by norm_num) y)

theorem sr2lbq_clog_pow (x P : ℕ) : Nat.clog 2 (x ^ P) ≤ P * Nat.clog 2 x := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) x) P

/-- `h² < x` for `h = (clog₂ x − 1)/2`, `x ≥ 2`. -/
theorem sr2lbq_clog_sq {x : ℕ} (hx : 2 ≤ x) :
    ((Nat.clog 2 x - 1) / 2) * ((Nat.clog 2 x - 1) / 2) < x := by
  set c := Nat.clog 2 x
  set h := (c - 1) / 2
  have hc : 2 ^ (c - 1) < x := by
    have hpos : 0 < c := Nat.clog_pos (by norm_num) hx
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < x)
    simpa [c] using this
  have h1 : h < 2 ^ h := Nat.lt_two_pow_self
  have h2 : 2 ^ h * 2 ^ h ≤ 2 ^ (c - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc h * h < 2 ^ h * 2 ^ h := Nat.mul_lt_mul'' h1 h1
    _ ≤ _ := h2
    _ < x := hc

/-- **`D · clog₂ x ≤ ε x` eventually.** -/
theorem sr2lbq_clog_small (D : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → (D : ℚ) * Nat.clog 2 x ≤ ε * x := by
  set H : ℕ := ⌈4 * (D : ℚ) / ε⌉₊ + 1 with hH
  have hH1 : 1 ≤ H := by omega
  have hHε : 4 * (D : ℚ) ≤ ε * H := by
    have := Nat.le_ceil (4 * (D : ℚ) / ε)
    rw [div_le_iff₀ hε] at this
    have : (H : ℚ) = ⌈4 * (D : ℚ) / ε⌉₊ + 1 := by rw [hH]; push_cast; ring
    nlinarith
  refine ⟨max 2 ⌈(D : ℚ) * (2 * H + 2) / ε⌉₊, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxq : (D : ℚ) * (2 * H + 2) / ε ≤ x :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hx)
  have hsq := sr2lbq_clog_sq hx2
  set c := Nat.clog 2 x
  set h := (c - 1) / 2
  have hch : c ≤ 2 * h + 2 := by omega
  have hD0 : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  rcases Nat.lt_or_ge h H with hl | hl
  · have : c ≤ 2 * H + 2 := by omega
    have hcq : (c : ℚ) ≤ 2 * H + 2 := by exact_mod_cast this
    rw [div_le_iff₀ hε] at hxq
    nlinarith
  · have hHh : H * h < x := lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) hsq
    have hHhq : (H : ℚ) * h ≤ x := by exact_mod_cast hHh.le
    have hh1 : 1 ≤ h := le_trans hH1 hl
    have hc4 : (c : ℚ) ≤ 4 * h := by
      have : c ≤ 4 * h := by omega
      exact_mod_cast this
    have hhq : (0 : ℚ) ≤ h := Nat.cast_nonneg _
    calc (D : ℚ) * c ≤ D * (4 * h) := mul_le_mul_of_nonneg_left hc4 hD0
      _ = (4 * D) * h := by ring
      _ ≤ (ε * H) * h := mul_le_mul_of_nonneg_right hHε hhq
      _ = ε * (H * h) := by ring
      _ ≤ ε * x := mul_le_mul_of_nonneg_left hHhq hε.le

/-- **`(A + P clog₂ b)/b ≤ ε` for all large `b`.** -/
theorem sr2lbq_cbw_small (A P : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ B0 : ℕ, 0 < B0 ∧ ∀ b : ℕ, B0 ≤ b → ((A : ℚ) + P * Nat.clog 2 b) / b ≤ ε := by
  obtain ⟨X0, hX0⟩ := sr2lbq_clog_small P (half_pos hε)
  refine ⟨max (max X0 1) ⌈2 * (A : ℚ) / ε⌉₊, by positivity, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb1
  have h1 := hX0 b (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb)
  have h2 : 2 * (A : ℚ) / ε ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hb)
  rw [div_le_iff₀ hε] at h2
  rw [div_le_iff₀ hbq]
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

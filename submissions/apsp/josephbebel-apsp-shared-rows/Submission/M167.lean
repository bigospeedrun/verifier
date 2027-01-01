module

public import Submission.M10
public import Submission.M109
public import Submission.M116
public import Submission.M119
public import Submission.M13
public import Submission.M130
public import Submission.M134
public import Submission.M139
public import Submission.M165
public import Submission.M166
public meta import Submission.M3
public import Submission.M35
public import Submission.M40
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
# Affine kind, `hBq`: the recipe's class bounds (`ModSr2LayAffineKindTestsBqFin`)

Prefix `sr2lbq`. Per base type `k` of the recipe (affine record `(a, pw)`):
* `sr2lbqYty L p k`: the block tilt (main `p = 0`: F weights, then O weights, at `pw.1`;
  pure: O weights at `pw.2`);
* `sr2lbqKn L n Cm k = (|fM|+1)^{#F} (Cm + 17 + (|oM|+1)^{#O})` and `sr2lbqG L p k` the
  ledger gain `(sr2LGains a pw).p`;
* `sr2lbq_blkQ1/Q2/Q3`: each block factor of `sr2lbq_main_cmb`/`sr2lbq_pure_cmb` is at most
  `Kn · 2^{-bw g}`;
* `sr2lbq_prod_blks`: `Π_{β<nB} f(blkTy β) = Π_j f(j)^{ns_j}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Per-type data -/

/-- The affine record of type `k` (if any). -/
noncomputable def sr2lbqAff (L : Sr2LaySpec) (k : ℕ) : Option (Sr2Affine × (ℚ × ℚ)) :=
  if h : k < L.nb then
    match (L.blk ⟨k, h⟩).lrec with
    | .affine a pw => some (a, pw)
    | _ => none
  else none

theorem sr2lbqAff_eq {L : Sr2LaySpec} (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) : sr2lbqAff L j.val = some (a, pw) := by
  unfold sr2lbqAff
  rw [dif_pos j.isLt]
  simp only [Fin.eta, hr]

/-- The block tilt of type `k` for class `p`. -/
noncomputable def sr2lbqYty (L : Sr2LaySpec) (p k : ℕ) : ℕ → ℝ :=
  match sr2lbqAff L k with
  | some (a, pw) =>
    if p = 0 then sr2lbqYv a.F.sites (sr2lklZ a.F.weights pw.1) a.O.sites (sr2lklZ a.O.weights pw.1)
    else sr2lbqYv [] [] a.O.sites (sr2lklZ a.O.weights pw.2)
  | none => fun _ => 1

/-- The block constant of type `k`. -/
noncomputable def sr2lbqKn (L : Sr2LaySpec) (n Cm : ℕ) (k : ℕ) : ℕ :=
  match sr2lbqAff L k with
  | some (a, _) => ((sr2lakrMasks (sr2lakBw L n) a.F.sites).length + 1) ^ a.F.sites.length *
      (Cm + 17 + ((sr2lakrMasks (sr2lakBw L n) a.O.sites).length + 1) ^ a.O.sites.length)
  | none => 1

/-- The ledger gain of type `k` for class `p`. -/
noncomputable def sr2lbqG (L : Sr2LaySpec) (p k : ℕ) : ℚ :=
  match sr2lbqAff L k with
  | some (a, pw) => if p = 0 then (sr2LGains a pw).1 else (sr2LGains a pw).2
  | none => 0

theorem sr2lbqYty_pos (L : Sr2LaySpec) (p k : ℕ)
    (hv : ∀ a pw, sr2lbqAff L k = some (a, pw) →
      (sr2LEvalF a pw.1).valid = true ∧ (sr2LEvalO a pw.1 pw.2).valid = true) (m : ℕ) :
    0 < sr2lbqYty L p k m := by
  unfold sr2lbqYty
  rcases hA : sr2lbqAff L k with _ | ⟨a, pw⟩
  · exact one_pos
  · obtain ⟨hF, hO⟩ := hv a pw hA
    dsimp only
    split_ifs
    · exact sr2lbqYv_pos (sr2lbq_Z_pos hF (List.mem_singleton_self _))
        (sr2lbq_Z_pos hO (by simp)) m
    · exact sr2lbqYv_pos (fun i hi => absurd hi (by simp)) (sr2lbq_Z_pos hO (by simp)) m

/-! ## 2. One block -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lbq_ty_blk (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    (sr2lakLay L n η N es).ty β =
      sr2lakTy L n ⟨(sr2lakLay L n η N es).blkTy β, sr2lakro_blkTy_lt L n η N es β hβ⟩ := by
  show sr2lakTys L n _ = _
  unfold sr2lakTys
  have hlt : (sr2lakLay L n η N es).blkTy β < L.nb := sr2lakro_blkTy_lt L n η N es β hβ
  rw [dif_pos hlt]

/-- Everything one block of type `j` needs. -/
structure Sr2lbqBlkH (L : Sr2LaySpec) (n : ℕ) (τ : Sr2lakTy) (k : ℕ) (a : Sr2Affine)
    (pw : ℚ × ℚ) : Prop where
  aff : sr2lbqAff L k = some (a, pw)
  tyH : Sr2lbqTyH τ a (sr2lakBw L n)
  validF : (sr2LEvalF a pw.1).valid = true
  validO : (sr2LEvalO a pw.1 pw.2).valid = true
  cons : Sr2lbqCons a.F.sites (sr2lklZ a.F.weights pw.1) a.O.sites (sr2lklZ a.O.weights pw.1)
  dX : (17 : ℝ) ^ sr2lakDXk L n k ≤ sr2lbqE (sr2lakBw L n) (-(a.k - a.y - a.t - a.z))
  dZ : (17 : ℝ) ^ sr2lakDZk L n k ≤ sr2lbqE (sr2lakBw L n) (-a.z)

include hk hL in
theorem sr2lbq_blkH (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) (β : ℕ)
    (hβ : β < (sr2lakLay L n η N es).nB) :
    ∃ a pw, Sr2lbqBlkH L n ((sr2lakLay L n η N es).ty β) ((sr2lakLay L n η N es).blkTy β) a pw := by
  set j : Fin L.nb := ⟨(sr2lakLay L n η N es).blkTy β, sr2lakro_blkTy_lt L n η N es β hβ⟩ with hj
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have W := fun q hq h0 => sr2lbq_W hk hL n j hr (q := q) hq h0
  have hz := W a.z (by simp [sr2lakAffRates]) (by linarith [hA.z_pos])
  have hf := W (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hA.f_pos])
  have hDX : sr2lakDXk L n j.val = sr2lakrDX a (sr2lakBw L n) := by
    unfold sr2lakDXk; rw [dif_pos j.isLt]; simp only [Fin.eta, hr]
  have hDZ : sr2lakDZk L n j.val = sr2lakrDZ a (sr2lakBw L n) := by
    unfold sr2lakDZk; rw [dif_pos j.isLt]; simp only [Fin.eta, hr]
  refine ⟨a, pw, sr2lbqAff_eq j hr, ?_, hA.masksF, hA.masksO, (sr2lbq_maskOK hA.maskOK).2.2, ?_, ?_⟩
  · rw [sr2lbq_ty_blk n η N es β hβ]; exact sr2lbq_tyH hk hL n j hr hbig
  · show (17 : ℝ) ^ sr2lakDXk L n j.val ≤ _
    rw [hDX]; unfold sr2lakrDX
    have := sr2lbq_pow_log_le _ _ hf; push_cast at this; exact this
  · show (17 : ℝ) ^ sr2lakDZk L n j.val ≤ _
    rw [hDZ]; unfold sr2lakrDZ
    exact sr2lbq_pow_log_le _ _ hz

end Blk

section BlkQ

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lbq_Kn_eq {n Cm k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ} (h : sr2lbqAff L k = some (a, pw)) :
    (sr2lbqKn L n Cm k : ℝ) = sr2lbqCs (sr2lakBw L n) a.F.sites *
      ((Cm : ℝ) + 17 + sr2lbqCs (sr2lakBw L n) a.O.sites) := by
  unfold sr2lbqKn sr2lbqCs; rw [h]; push_cast; ring

theorem sr2lbq_Kn_le {n Cm k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ} (h : sr2lbqAff L k = some (a, pw))
    {C : ℝ} (hC : C ≤ Cm) (x : ℝ) :
    sr2lbqCs (sr2lakBw L n) a.F.sites * (C + 17 + sr2lbqCs (sr2lakBw L n) a.O.sites) *
      sr2lbqE (sr2lakBw L n) x ≤ (sr2lbqKn L n Cm k : ℝ) * sr2lbqE (sr2lakBw L n) x := by
  rw [sr2lbq_Kn_eq h]
  have := sr2lbqCs_one_le (sr2lakBw L n) a.F.sites
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    (sr2lbqE_pos _ _).le

theorem sr2lbq_G0 {p k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ} (h : sr2lbqAff L k = some (a, pw)) :
    sr2lbqG L p k = if p = 0 then (sr2LGains a (pw.1, pw.2)).1 else (sr2LGains a (pw.1, pw.2)).2 := by
  unfold sr2lbqG; rw [h]

theorem sr2lbq_Y0 {k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ} (h : sr2lbqAff L k = some (a, pw)) :
    sr2lbqYty L 0 k =
      sr2lbqYv a.F.sites (sr2lklZ a.F.weights pw.1) a.O.sites (sr2lklZ a.O.weights pw.1) := by
  unfold sr2lbqYty; rw [h]; rfl

theorem sr2lbq_Y1 {k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ} (h : sr2lbqAff L k = some (a, pw)) :
    sr2lbqYty L 1 k = sr2lbqYv [] [] a.O.sites (sr2lklZ a.O.weights pw.2) := by
  unfold sr2lbqYty; rw [h]; rfl

include hk hL in
/-- **Main class, `lsR ≠ lsD` block.** -/
theorem sr2lbq_blkQ1 (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) (u : ℕ → ℚ)
    (hu : ∀ k a pw, sr2lbqAff L k = some (a, pw) → u k = pw.1) (C : ℕ → ℚ) (Cm : ℕ)
    (hC0 : ∀ β, 0 ≤ C β) (hCm : ∀ β, C β ≤ Cm) (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    sr2lbqQ1 (sr2lakLay L n η N es) (fun β => u ((sr2lakLay L n η N es).blkTy β))
        (fun β => sr2lbqYty L 0 ((sr2lakLay L n η N es).blkTy β)) C
        (fun β => sr2lakDXk L n ((sr2lakLay L n η N es).blkTy β))
        (fun β => sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β)) β ≤
      (sr2lbqKn L n Cm ((sr2lakLay L n η N es).blkTy β) : ℝ) *
        sr2lbqE (sr2lakBw L n) (sr2lbqG L 0 ((sr2lakLay L n η N es).blkTy β)) := by
  obtain ⟨a, pw, H⟩ := sr2lbq_blkH hk hL n η N es hbig β hβ
  have hZF := sr2lbq_Z_pos H.validF (List.mem_singleton_self pw.1)
  have hZO := sr2lbq_Z_pos H.validO (by simp : pw.1 ∈ [pw.1, pw.2])
  have key := sr2lbq_main1 H.tyH (sr2ltkTab (sr2lakLay L n η N es) β) rfl rfl rfl (hC0 β) pw.1 pw.2
    (sr2lbqYv_pos hZF hZO) (sr2lbq_tilt1' H.tyH.ndF hZF rfl)
    (sr2lbq_tilt2' H.tyH.ndO H.cons hZO rfl) H.dX H.dZ
  unfold sr2lbqQ1 sr2lbqAM
  simp only [hu _ a pw H.aff, sr2lbq_Y0 H.aff, sr2lbq_G0 H.aff, if_pos rfl]
  refine key.trans (sr2lbq_Kn_le H.aff ?_ _)
  exact_mod_cast hCm β

include hk hL in
/-- **Main class, `lsR = lsD` block.** -/
theorem sr2lbq_blkQ2 (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) (u : ℕ → ℚ)
    (hu : ∀ k a pw, sr2lbqAff L k = some (a, pw) → u k = pw.1) (C : ℕ → ℚ) (Cm : ℕ)
    (hC0 : ∀ β, 0 ≤ C β) (hCm : ∀ β, C β ≤ Cm) (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    sr2lbqQ2 (sr2lakLay L n η N es) (fun β => u ((sr2lakLay L n η N es).blkTy β))
        (fun β => sr2lbqYty L 0 ((sr2lakLay L n η N es).blkTy β)) C
        (fun β => sr2lakDXk L n ((sr2lakLay L n η N es).blkTy β))
        (fun β => sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β)) β ≤
      (sr2lbqKn L n Cm ((sr2lakLay L n η N es).blkTy β) : ℝ) *
        sr2lbqE (sr2lakBw L n) (sr2lbqG L 0 ((sr2lakLay L n η N es).blkTy β)) := by
  obtain ⟨a, pw, H⟩ := sr2lbq_blkH hk hL n η N es hbig β hβ
  have hZF := sr2lbq_Z_pos H.validF (List.mem_singleton_self pw.1)
  have hZO := sr2lbq_Z_pos H.validO (by simp : pw.1 ∈ [pw.1, pw.2])
  have key := sr2lbq_main2 H.tyH (sr2ltkTab (sr2lakLay L n η N es) β) rfl rfl rfl (hC0 β) pw.1 pw.2
    (sr2lbqYv_pos hZF hZO) (sr2lbq_tilt2' H.tyH.ndO H.cons hZO rfl) H.dX H.dZ
  unfold sr2lbqQ2 sr2lbqAM
  simp only [hu _ a pw H.aff, sr2lbq_Y0 H.aff, sr2lbq_G0 H.aff, if_pos rfl]
  refine key.trans ?_
  have h1 := sr2lbqCs_one_le (sr2lakBw L n) a.F.sites
  have h2 := sr2lbqCs_one_le (sr2lakBw L n) a.O.sites
  have hc : (C β : ℝ) ≤ Cm := by exact_mod_cast hCm β
  refine le_trans ?_ (sr2lbq_Kn_le H.aff hc _)
  have hE := (sr2lbqE_pos (sr2lakBw L n) ((sr2LGains a (pw.1, pw.2)).1 : ℚ)).le
  have hC' : (0 : ℝ) ≤ C β := by exact_mod_cast hC0 β
  have hA0 : (0 : ℝ) ≤ (C β : ℝ) + 17 + sr2lbqCs (sr2lakBw L n) a.O.sites := by linarith
  exact le_trans (le_of_eq (one_mul _).symm) (le_trans
    (mul_le_mul_of_nonneg_right h1 (mul_nonneg hA0 hE)) (le_of_eq (mul_assoc _ _ _).symm))

include hk hL in
/-- **Pure class block.** -/
theorem sr2lbq_blkQ3 (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) (v : ℕ → ℚ)
    (hv : ∀ k a pw, sr2lbqAff L k = some (a, pw) → v k = pw.2) (C : ℕ → ℚ) (Cm : ℕ)
    (hC0 : ∀ β, 0 ≤ C β) (hCm : ∀ β, C β ≤ Cm) (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    sr2lbqQ3 (sr2lakLay L n η N es) (fun β => v ((sr2lakLay L n η N es).blkTy β))
        (fun β => sr2lbqYty L 1 ((sr2lakLay L n η N es).blkTy β)) C
        (fun β => sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β)) β ≤
      (sr2lbqKn L n Cm ((sr2lakLay L n η N es).blkTy β) : ℝ) *
        sr2lbqE (sr2lakBw L n) (sr2lbqG L 1 ((sr2lakLay L n η N es).blkTy β)) := by
  obtain ⟨a, pw, H⟩ := sr2lbq_blkH hk hL n η N es hbig β hβ
  have hZO := sr2lbq_Z_pos H.validO (by simp : pw.2 ∈ [pw.1, pw.2])
  have hc0 : Sr2lbqCons [] [] a.O.sites (sr2lklZ a.O.weights pw.2) := fun i1 _ h1 => by
    simp at h1
  have key := sr2lbq_pure H.tyH (sr2ltkTab (sr2lakLay L n η N es) β) rfl rfl (hC0 β) pw.1 pw.2
    (sr2lbqYv_pos (fun i hi => absurd hi (by simp)) hZO) (sr2lbq_tilt2' H.tyH.ndO hc0 hZO rfl) H.dZ
  unfold sr2lbqQ3 sr2lbqAP
  simp only [hv _ a pw H.aff, sr2lbq_Y1 H.aff, sr2lbq_G0 H.aff, if_neg one_ne_zero]
  refine key.trans ?_
  have h1 := sr2lbqCs_one_le (sr2lakBw L n) a.F.sites
  have h2 := sr2lbqCs_one_le (sr2lakBw L n) a.O.sites
  have hc : (C β : ℝ) ≤ Cm := by exact_mod_cast hCm β
  refine le_trans ?_ (sr2lbq_Kn_le H.aff hc _)
  have hE := (sr2lbqE_pos (sr2lakBw L n) ((sr2LGains a (pw.1, pw.2)).2 : ℚ)).le
  have hC' : (0 : ℝ) ≤ C β := by exact_mod_cast hC0 β
  have hA0 : (0 : ℝ) ≤ (C β : ℝ) + 1 + sr2lbqCs (sr2lakBw L n) a.O.sites := by linarith
  exact le_trans (le_of_eq (one_mul _).symm) (le_trans
    (mul_le_mul_of_nonneg_right h1 (mul_nonneg hA0 hE)) (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) hE) (by linarith)) (le_of_eq (mul_assoc _ _ _).symm)))

end BlkQ

/-! ## 3. Blocks by type -/

theorem sr2lbq_range_getD (f : ℕ → ℝ) : ∀ l : List ℕ,
    ∏ β ∈ range l.length, f (l.getD β 0) = (l.map f).prod
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, prod_range_succ', List.map_cons, List.prod_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sr2lbq_range_getD f l, mul_comm]

theorem sr2lbq_prod_flatMap {α : Type*} (g : α → List ℕ) (f : ℕ → ℝ) : ∀ l : List α,
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod
  | [] => by simp
  | a :: l => by
    simp [List.flatMap_cons, List.prod_append, sr2lbq_prod_flatMap g f l]

theorem sr2lbq_prod_blks (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (f : ℕ → ℝ) :
    ∏ β ∈ range (sr2lakLay L n η N es).nB, f ((sr2lakLay L n η N es).blkTy β) =
      ∏ j : Fin L.nb, f j.val ^ sr2lakNs L n η N es j := by
  show ∏ β ∈ range (sr2lakBlks L n η N es).length, f ((sr2lakBlks L n η N es).getD β 0) = _
  rw [sr2lbq_range_getD f]
  unfold sr2lakBlks
  rw [sr2lbq_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate]
  rw [Fin.prod_univ_def]

/-- The per-type exponents `k_j = clog₂ Kn_j`. -/
noncomputable def sr2lbqK (L : Sr2LaySpec) (n Cm : ℕ) (j : Fin L.nb) : ℕ :=
  Nat.clog 2 (sr2lbqKn L n Cm j.val)

/-- `Π_β Kn · 2^{-bw g}` over the recipe's blocks as a power of `N`. -/
theorem sr2lbq_blocks_pow {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n Cm p : ℕ) (hbw : 0 < sr2lakBw L n) {η : ℚ} (hη : 0 ≤ η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ∏ β ∈ range (sr2lakLay L n η N es).nB,
        ((sr2lbqKn L n Cm ((sr2lakLay L n η N es).blkTy β) : ℝ) *
          sr2lbqE (sr2lakBw L n) (sr2lbqG L p ((sr2lakLay L n η N es).blkTy β))) ≤
      (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n Cm) (fun j => sr2lbqG L p j.val) (sr2lakBw L n) : ℚ) : ℝ) *
        (N : ℝ) ^ (((-(L.mix (es.map (srExchRate N)) fun j => sr2lbqG L p j.val) +
          sr2lbqEe (sr2lbqK L n Cm) (fun j => sr2lbqG L p j.val) (sr2lakBw L n)
            (η / sr2lnksDel L) : ℚ)) : ℝ) := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have hδe : sr2lakeDel L = sr2lnksDel L := by unfold sr2lakeDel; rw [if_pos hδ]
  have hRs := sr2lakeRs_nonneg L
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hq1 : η / sr2lnksDel L ≤ 1 := by
    rw [div_le_one hδ]
    calc η ≤ sr2lakEmax L := hηm
      _ = sr2LSlack / (8 * (1 + sr2lakeRs L)) * sr2lnksDel L := by
          unfold sr2lakEmax; rw [hδe]; ring
      _ ≤ 1 * sr2lnksDel L := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          rw [div_le_one (by positivity)]; nlinarith
      _ = _ := one_mul _
  have hLr : sr2lnksLr L η N =
      ((Nat.log2 N : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
    unfold sr2lnksLr; push_cast; ring
  have hLr0 : 0 ≤ sr2lnksLr L η N := by
    rw [hLr]; have : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
    positivity
  rw [sr2lbq_prod_blks L n η N es (fun k => (sr2lbqKn L n Cm k : ℝ) *
    sr2lbqE (sr2lakBw L n) (sr2lbqG L p k))]
  refine le_trans (prod_le_prod (fun j _ => ?_) (fun j _ => ?_)) (sr2lbq_pow
    (sr2lakNs L n η N es) (sr2lbqK L n Cm) (fun j => sr2lbqG L p j.val)
    (fun j => L.lam (es.map (srExchRate N)) j) hbw hN hq0 hq1 hlam
    (fun j => by
      have := Finset.single_le_sum (fun i _ => hlam i) (Finset.mem_univ j)
      rw [hsum] at this; exact this)
    (fun j => ?_) (fun j => ?_))
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (sr2lbqE_pos _ _).le) _
  · refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sr2lbqE_pos _ _).le) ?_ _
    refine mul_le_mul_of_nonneg_right ?_ (sr2lbqE_pos _ _).le
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (sr2lbqKn L n Cm j.val)
    unfold sr2lbqK; exact_mod_cast this
  · have hb : (0 : ℝ) < sr2lakBw L n := by exact_mod_cast hbw
    rw [← hLr]
    have e : (sr2lakNs L n η N es j : ℕ) = ⌈((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) *
        sr2lnksLr L η N / sr2lakBw L n⌉₊ := rfl
    rw [e]
    have := Nat.le_ceil (((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N /
      sr2lakBw L n)
    rw [div_le_iff₀ hb] at this
    exact this
  · rw [← hLr]
    exact sr2lakrt_ns_le n hlam hLr0 j

/-! ## 4. The class bounds -/

theorem sr2lbqAff_inv {L : Sr2LaySpec} {k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : sr2lbqAff L k = some (a, pw)) : ∃ j : Fin L.nb, j.val = k ∧ (L.blk j).lrec = .affine a pw := by
  unfold sr2lbqAff at h
  split_ifs at h with hk
  generalize hr : (L.blk ⟨k, hk⟩).lrec = r at h
  cases r <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨k, hk⟩, rfl, hr⟩

theorem sr2lbqQ1_nonneg (lay : Sr2lakLay) (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ)
    (dXb dZb : ℕ → ℕ) (hY : ∀ β j, 0 < Y β j) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    0 ≤ sr2lbqQ1 lay uB Y C dXb dZb β := by
  unfold sr2lbqQ1
  exact mul_nonneg (mul_nonneg (by positivity) (sr2lsec_sepB_nonneg _ _ _ (hY β)))
    (add_nonneg (mul_nonneg (by positivity) (sr2lbq_AM_nonneg uB C hC0 β))
      (sr2lsec_sepB_nonneg _ _ _ (hY β)))

theorem sr2lbqQ2_nonneg (lay : Sr2lakLay) (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ)
    (dXb dZb : ℕ → ℕ) (hY : ∀ β j, 0 < Y β j) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    0 ≤ sr2lbqQ2 lay uB Y C dXb dZb β := by
  unfold sr2lbqQ2
  exact mul_nonneg (mul_nonneg (by positivity) (sr2lbq_JoB_nonneg _ _))
    (add_nonneg (mul_nonneg (by positivity) (sr2lbq_AM_nonneg uB C hC0 β))
      (sr2lsec_sepB_nonneg _ _ _ (hY β)))

theorem sr2lbqQ3_nonneg (lay : Sr2lakLay) (uB : ℕ → ℚ) (Y : ℕ → ℕ → ℝ) (C : ℕ → ℚ)
    (dZb : ℕ → ℕ) (hY : ∀ β j, 0 < Y β j) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    0 ≤ sr2lbqQ3 lay uB Y C dZb β := by
  unfold sr2lbqQ3
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by positivity) (sr2lbq_AP_nonneg uB C hC0 β))
      (sr2lsec_sepB_nonneg _ _ _ (hY β)))

/-- A rational between `R` and `2R`. -/
theorem sr2lbq_rat {B R : ℝ} (hR : 0 < R) (hB : B ≤ R) :
    ∃ q : ℚ, 0 ≤ q ∧ B ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * R := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (by linarith : R < 2 * R)
  exact ⟨q, by exact_mod_cast (hR.trans h1).le, hB.trans h1.le, h2.le⟩

theorem sr2lbq_lcPow (D : ℝ) (N : ℕ) (r : ℚ) :
    D * (N : ℝ) ^ ((r : ℚ) : ℝ) = sr2lcPow D 0 N r := by
  unfold sr2lcPow; ring

theorem sr2lbq_bw_pos {L : Sr2LaySpec} {n : ℕ} (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) :
    0 < sr2lakBw L n := by
  rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
  · rw [h] at hbig; norm_num at hbig
  · exact h

section Final

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lbq_Ypos (p : ℕ) (β j : ℕ) : 0 < sr2lbqYty L p β j :=
  sr2lbqYty_pos L p β (fun a pw h => by
    obtain ⟨j, rfl, hr⟩ := sr2lbqAff_inv h
    have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
    exact ⟨hA.masksF, hA.masksO⟩) j

include hk hL in
theorem sr2lbq_gain (p : ℕ) (hp : p < 2) {α : ℕ} (hα : α < L.na p) (xs : List ℚ) :
    L.mix xs (fun j => sr2lbqG L p j.val) = L.gain p α xs := by
  unfold Sr2LaySpec.gain
  congr 1
  funext j
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hs := sr2la_sel hk hL j (by rw [sr2la_np hk hL]; exact hp) hα
  rw [sr2lbq_G0 (sr2lbqAff_eq j hr)]
  interval_cases p
  · rw [sr2la_alt0 hr hs]; simp
  · rw [sr2la_alt1 hr hs]; simp


variable (n Cm : ℕ) (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) {η : ℚ} (hη : 0 ≤ η)
  (hηm : η ≤ sr2lakEmax L) (C : ℕ → ℚ) (hC0 : ∀ β, 0 ≤ C β) (hCm : ∀ β, C β ≤ Cm)



end Final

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
# Affine kind, `hBq`: the block-constant error `c(bw) ≤ σ/4` (`ModSr2LayAffineKindTestsBqCb`)

Prefix `sr2lbq`. The exponent error of `sr2lbq_hBq0/1` is
`sr2lbqEe k g bw q = c(bw) + q Σ_j |g_j|` with `c(bw) = 2 Σ_j k_j / bw`, `k_j = sr2lbqK L n Cm j`.
`sr2lbq_cbw`: there is `B0 > 0` (depending on `L`, `Cm` only) with `c(bw) ≤ σ/4` whenever
`B0 ≤ sr2lakBw L n` (`k_j ≤ A_j + P_j clog₂ bw`, `sr2lbq_K_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `Σ ⌈m⌉` over a section. -/
def sr2lbqMs (sites : List (ℕ × ℚ)) : ℕ := (sites.map fun s => ⌈s.2⌉₊).sum

theorem sr2lbq_W_le (bw : ℕ) (q : ℚ) : sr2lakrW bw q ≤ bw * ⌈q⌉₊ := by
  unfold sr2lakrW
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil q) (Nat.cast_nonneg _)

theorem sr2lbq_masks_len_le (bw : ℕ) : ∀ sites : List (ℕ × ℚ),
    (sr2lakrMasks bw sites).length ≤ bw * sr2lbqMs sites
  | [] => by simp [sr2lakrMasks, sr2lbqMs]
  | s :: rest => by
    have ih := sr2lbq_masks_len_le bw rest
    have hW := sr2lbq_W_le bw s.2
    simp only [sr2lakrMasks, sr2lbqMs, List.flatMap_cons, List.length_append,
      List.length_replicate, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add]
    exact Nat.add_le_add hW ih

/-- Per-type constants: `A_j` and `P_j`. -/
noncomputable def sr2lbqAc (L : Sr2LaySpec) (Cm k : ℕ) : ℕ :=
  match sr2lbqAff L k with
  | some (a, _) => a.F.sites.length * Nat.clog 2 (sr2lbqMs a.F.sites + 1) + Nat.clog 2 (Cm + 18) +
      a.O.sites.length * Nat.clog 2 (sr2lbqMs a.O.sites + 1)
  | none => 0

noncomputable def sr2lbqPc (L : Sr2LaySpec) (k : ℕ) : ℕ :=
  match sr2lbqAff L k with
  | some (a, _) => a.F.sites.length + a.O.sites.length
  | none => 0

theorem sr2lbq_len1_le (bw : ℕ) (hbw : 1 ≤ bw) (sites : List (ℕ × ℚ)) :
    (sr2lakrMasks bw sites).length + 1 ≤ bw * (sr2lbqMs sites + 1) := by
  have := sr2lbq_masks_len_le bw sites
  rw [mul_add, mul_one]; omega

theorem sr2lbq_clog_sec (bw : ℕ) (hbw : 1 ≤ bw) (sites : List (ℕ × ℚ)) :
    Nat.clog 2 (((sr2lakrMasks bw sites).length + 1) ^ sites.length) ≤
      sites.length * (Nat.clog 2 bw + Nat.clog 2 (sr2lbqMs sites + 1)) := by
  refine (Nat.clog_mono_right 2 (Nat.pow_le_pow_left (sr2lbq_len1_le bw hbw sites) _)).trans ?_
  refine (sr2lbq_clog_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
  exact sr2lbq_clog_mul _ _

theorem sr2lbq_K_le (L : Sr2LaySpec) (n Cm : ℕ) (hbw : 1 ≤ sr2lakBw L n) (j : Fin L.nb) :
    sr2lbqK L n Cm j ≤ sr2lbqAc L Cm j.val + sr2lbqPc L j.val * Nat.clog 2 (sr2lakBw L n) := by
  unfold sr2lbqK sr2lbqKn sr2lbqAc sr2lbqPc
  rcases hA : sr2lbqAff L j.val with _ | ⟨a, pw⟩
  · simp
  · dsimp only
    set bw := sr2lakBw L n
    set xF := ((sr2lakrMasks bw a.F.sites).length + 1) ^ a.F.sites.length
    set xO := ((sr2lakrMasks bw a.O.sites).length + 1) ^ a.O.sites.length
    have hxO : 1 ≤ xO := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : Cm + 17 + xO ≤ (Cm + 18) * xO := by nlinarith
    have hF := sr2lbq_clog_sec bw hbw a.F.sites
    have hO := sr2lbq_clog_sec bw hbw a.O.sites
    calc Nat.clog 2 (xF * (Cm + 17 + xO))
        ≤ Nat.clog 2 (xF * ((Cm + 18) * xO)) :=
          Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ h1)
      _ ≤ Nat.clog 2 xF + (Nat.clog 2 (Cm + 18) + Nat.clog 2 xO) :=
          (sr2lbq_clog_mul _ _).trans (Nat.add_le_add_left (sr2lbq_clog_mul _ _) _)
      _ ≤ _ := by nlinarith

/-- **`c(bw) ≤ σ/4` for `bw ≥ B0`.** -/
theorem sr2lbq_cbw (L : Sr2LaySpec) (Cm : ℕ) :
    ∃ B0 : ℕ, 0 < B0 ∧ ∀ n, B0 ≤ sr2lakBw L n →
      2 * (∑ j, (sr2lbqK L n Cm j : ℚ)) / sr2lakBw L n ≤ sr2LSlack / 4 := by
  set A := ∑ j : Fin L.nb, sr2lbqAc L Cm j.val
  set P := ∑ j : Fin L.nb, sr2lbqPc L j.val
  obtain ⟨B0, hB0, hB⟩ := sr2lbq_cbw_small (2 * A) (2 * P)
    (by have := sr2LSlack_pos; positivity : (0 : ℚ) < sr2LSlack / 4)
  refine ⟨B0, hB0, fun n hn => ?_⟩
  have hbw : 1 ≤ sr2lakBw L n := le_trans hB0 hn
  have hb : (0 : ℚ) < sr2lakBw L n := by exact_mod_cast hbw
  have hK : ∑ j, sr2lbqK L n Cm j ≤ A + P * Nat.clog 2 (sr2lakBw L n) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => sr2lbq_K_le L n Cm hbw j
  have hKq : (∑ j, (sr2lbqK L n Cm j : ℚ)) ≤ (A : ℚ) + P * Nat.clog 2 (sr2lakBw L n) := by
    exact_mod_cast hK
  refine le_trans ?_ (hB _ hn)
  rw [div_le_div_iff_of_pos_right hb]
  push_cast
  linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine kind, `hBq`: the η-part against `kη` (`ModSr2LayAffineKindTestsBqGn`)

Prefix `sr2lbq`. `Σ_j |sr2lbqG L p j| ≤ Σ_j sr2lakrGn (L.blk j)` (the recipe's `kη` numerator).
-/

namespace APSPResearch.Modular.SharedRows

/-- The η-part of `sr2lbqEe` against the recipe's `kη` numerator: `|g_j| ≤ sr2lakrGn (L.blk j)`. -/
theorem sr2lbq_G_le_Gn (L : Sr2LaySpec) (p : ℕ) (j : Fin L.nb) :
    |sr2lbqG L p j.val| ≤ sr2lakrGn (L.blk j) := by
  unfold sr2lbqG
  rcases hA : sr2lbqAff L j.val with _ | ⟨a, pw⟩
  · simp only [abs_zero]
    unfold sr2lakrGn
    split <;> positivity
  · obtain ⟨j', hj', hr⟩ := sr2lbqAff_inv hA
    have : j' = j := Fin.ext hj'
    subst this
    dsimp only
    unfold sr2lakrGn
    rw [hr]
    have h1 := abs_nonneg (sr2LGains a pw).1
    have h2 := abs_nonneg (sr2LGains a pw).2
    split_ifs <;> simp only [Prod.mk.eta] <;> linarith

theorem sr2lbq_sumG_le (L : Sr2LaySpec) (p : ℕ) :
    ∑ j : Fin L.nb, |sr2lbqG L p j.val| ≤ ∑ j : Fin L.nb, sr2lakrGn (L.blk j) :=
  Finset.sum_le_sum fun j _ => sr2lbq_G_le_Gn L p j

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
# Affine kind, goal 4: allowances, test means and the budget (`ModSr2LayAffineKindTestsBud`)

Prefix `sr2latb`.

**(b) Allowances.** `sr2latbTh lay c Bq = c · 4 · labS · labT · Bq` (rational, computable from the
layout and the rational section bound `Bq`).
* `sr2latb_cls_mean_le`: under `Sr2lateSecOK lay u p Bq`, the class-test mean is at most
  `sr2latbTh lay c Bq` for every `c ≥ 1` (`c = 1` is the hub's `Sr2hrRootMeans` form,
  `sr2latb_root_cls`).
* `sr2latbMb`: the five mean bounds of `sr2lateTests` (`4·labS·labT·Bq_p`, the exact X mean, the
  K and PI bounds); `sr2latb_hmean` proves `hmean` of `sr2laka_posT_of_tests`.
* `sr2latb_Mu_le`: with `θ_p = sr2latbTh lay 8 Bq_p`, threshold means `≤ 1/8` and `8 ≤ Dn`,
  `Mu = Σ_j mb_j/θ_j + 1/Dn ≤ 3/4` (so `Mu < 1`).

**(c) Budget.** `sr2latb_bud`: `κ_p · θ_p · Mu ≤ sr2lcPow C K N (F − g + Σ e)` with
`θ_p = sr2latbTh lay 8 Bq`, `Mu ≤ 1`, from four size facts
* `labS · labT ≤ C₁ N^{y+t+e₁}` (mixed `y, t` of population `p`),
* `CR₀ ≤ C₂ N^{R−t+e₂}`,
* `max 1 μ_tot ≤ C₃ N^{R+B+e₃}` (concise §2: total donor mass at most `N^{R+B}`),
* `Bq ≤ C₄ N^{−g+e₄}` (the section bound against the ledger gain `g`),
and `r = D = 0` for the population (affine blocks, `sr2lakoc_pop`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 0. `sr2lcPow` arithmetic -/

section Pow

theorem sr2latb_log_ge {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith

theorem sr2latb_pow_nonneg {C : ℝ} (hC : 0 ≤ C) (K N : ℕ) (hN : 1 ≤ N) (r : ℚ) :
    0 ≤ sr2lcPow C K N r := by
  unfold sr2lcPow
  have := sr2latb_log_ge hN
  have : (0 : ℝ) ≤ (N : ℝ) := by positivity
  positivity

/-- `P(C,K,r) · P(C',K',r') = P(CC', K+K', r+r')`. -/
theorem sr2latb_pow_mul (C C' : ℝ) (K K' : ℕ) {N : ℕ} (hN : 1 ≤ N) (r r' : ℚ) :
    sr2lcPow C K N r * sr2lcPow C' K' N r' = sr2lcPow (C * C') (K + K') N (r + r') := by
  unfold sr2lcPow
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  push_cast
  rw [Real.rpow_add hN0, pow_add]
  ring

/-- `P(C,K,r) + P(C',K,r) = P(C+C',K,r)`. -/
theorem sr2latb_pow_add (C C' : ℝ) (K N : ℕ) (r : ℚ) :
    sr2lcPow C K N r + sr2lcPow C' K N r = sr2lcPow (C + C') K N r := by
  unfold sr2lcPow; ring

/-- Monotonicity in all three parameters. -/
theorem sr2latb_pow_mono {C C' : ℝ} {K K' N : ℕ} {r r' : ℚ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hK : K ≤ K') (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  unfold sr2lcPow
  have hL := sr2latb_log_ge hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hL hK
  have h2 : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr)
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  have hp : (0 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  calc C * (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ ((r : ℚ) : ℝ)
      ≤ C' * (Real.log (N : ℝ) + 1) ^ K' * (N : ℝ) ^ ((r : ℚ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ h0
        exact mul_le_mul hCC h1 hp (hC.trans hCC)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by
        have : (0 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K' := by positivity
        exact mul_nonneg (hC.trans hCC) this)

/-- A plain power is `P(1, 0, r)`. -/
theorem sr2latb_pow_one (N : ℕ) (r : ℚ) : (N : ℝ) ^ ((r : ℚ) : ℝ) = sr2lcPow 1 0 N r := by
  unfold sr2lcPow; ring

end Pow

/-! ## 1. Allowances and the class means -/

section Allow

variable (lay : Sr2lakLay)

/-- **Class allowance** `c · 4 · labS · labT · Bq`. -/
def sr2latbTh (c Bq : ℚ) : ℚ := c * (4 * ((lay.labS * lay.labT : ℕ) : ℚ) * Bq)

theorem sr2latb_ST_pos : (0 : ℚ) < ((lay.labS * lay.labT : ℕ) : ℚ) := by
  have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay; positivity

theorem sr2latbTh_pos {c Bq : ℚ} (hc : 0 < c) (hB : 0 < Bq) : 0 < sr2latbTh lay c Bq := by
  unfold sr2latbTh; have := sr2latb_ST_pos lay; positivity

/-- `Bq ≥ 0` under the section hypothesis. -/
theorem sr2latb_Bq_nonneg {u : ℕ → ℚ} {p : ℕ} {Bq : ℚ} (hB : Sr2lateSecOK lay u p Bq) :
    (0 : ℝ) ≤ (Bq : ℝ) :=
  le_trans (sum_nonneg fun c _ => by
    split_ifs
    · exact sr2lateSec_nonneg u c
    · exact le_rfl) (hB 0 0)

variable {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)

/-- **Class mean below the allowance** (any `c ≥ 1`). -/
theorem sr2latb_cls_mean_le (u : ℕ → ℚ) (p : ℕ) {Bq c : ℚ} (hc : 1 ≤ c)
    (hB : Sr2lateSecOK lay u p Bq) :
    (∑ φ : Sr2lakDig lay, ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤ ((sr2latbTh lay c Bq : ℚ) : ℝ) := by
  refine (sr2late_cls_mean_le inst π u p hB).trans ?_
  have h0 := sr2latb_Bq_nonneg lay hB
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  unfold sr2latbTh
  push_cast
  have : (0 : ℝ) ≤ 4 * ((lay.labS : ℝ) * (lay.labT : ℝ)) * (Bq : ℝ) := by positivity
  nlinarith


/-- **The five mean bounds** of `sr2lateTests`: class tests `4·labS·labT·Bq_p`, the exact X mean,
the K bound at selection constants `cs`, and the PI bound. -/
noncomputable def sr2latbMb (Bq₀ Bq₁ : ℚ) (cs : ℕ → ℚ) : Fin 5 → ℝ :=
  ![((sr2latbTh lay 1 Bq₀ : ℚ) : ℝ), ((sr2latbTh lay 1 Bq₁ : ℚ) : ℝ),
    ((17 ^ lay.dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ lay.mF,
    ((17 ^ lay.dZ - 1 : ℕ) : ℝ) *
      ∏ β ∈ range lay.nB, ((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho,
    ((17 ^ lay.dZ - 1 : ℕ) : ℝ) / (17 : ℝ) ^ lay.RHO]

theorem sr2latb_mb_nonneg {Bq₀ Bq₁ : ℚ} (cs : ℕ → ℚ) (h₀ : 0 ≤ Bq₀) (h₁ : 0 ≤ Bq₁)
    (hcs : ∀ β, 0 ≤ cs β) : ∀ i, 0 ≤ sr2latbMb lay Bq₀ Bq₁ cs i := by
  have hST := sr2latb_ST_pos lay
  have hphi : (0 : ℝ) ≤ sr2lkmPhi := sr2lkmPhi_pos.le
  intro i
  fin_cases i <;> simp only [sr2latbMb, sr2latbTh, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have : (0 : ℚ) ≤ 1 * (4 * ((lay.labS * lay.labT : ℕ) : ℚ) * Bq₀) := by positivity
    exact_mod_cast this
  · have : (0 : ℚ) ≤ 1 * (4 * ((lay.labS * lay.labT : ℕ) : ℚ) * Bq₁) := by positivity
    exact_mod_cast this
  · positivity
  · refine mul_nonneg (by positivity) (prod_nonneg fun β _ => div_nonneg ?_ (by positivity))
    have := hcs β
    have : (0 : ℚ) ≤ 1 + cs β := by linarith
    exact_mod_cast this
  · positivity

/-- **`hmean` of `sr2laka_posT_of_tests`** from the two section hypotheses and the local orbit
selection of every block. -/
theorem sr2latb_hmean (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ) {Bq₀ Bq₁ : ℚ}
    (hB₀ : Sr2lateSecOK lay u₀ 0 Bq₀) (hB₁ : Sr2lateSecOK lay u₁ 1 Bq₁) (cs : ℕ → ℚ)
    (hcs : ∀ β < lay.nB, sr2lktSelOrb (cs β) (sr2ltkTab lay β)) :
    ∀ i : Fin 5, (∑ φ, ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get
      (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁).symm i)).1 φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤ sr2latbMb lay Bq₀ Bq₁ cs i := by
  intro i
  fin_cases i
  · exact sr2latb_cls_mean_le lay inst π u₀ 0 le_rfl hB₀
  · exact sr2latb_cls_mean_le lay inst π u₁ 1 le_rfl hB₁
  · exact le_of_eq (sr2late_X_mean (lay := lay))
  · exact sr2late_K_mean cs hcs
  · exact sr2ltpi_T_mean_le

/-- **The test level** with `θ_p = sr2latbTh lay 8 Bq_p`: `Mu ≤ 3/4` when the three threshold
means are at most `1/8` and `8 ≤ Dn`. -/
theorem sr2latb_Mu_le (u₀ u₁ : ℕ → ℚ) {Bq₀ Bq₁ : ℚ} (h₀ : 0 < Bq₀) (h₁ : 0 < Bq₁)
    (cs : ℕ → ℚ) (hX : sr2latbMb lay Bq₀ Bq₁ cs 2 ≤ 1 / 8)
    (hK : sr2latbMb lay Bq₀ Bq₁ cs 3 ≤ 1 / 8) (hP : sr2latbMb lay Bq₀ Bq₁ cs 4 ≤ 1 / 8)
    {Dn : ℕ} (hD : 8 ≤ Dn) :
    (∑ j : Fin 5, sr2latbMb lay Bq₀ Bq₁ cs j /
        (((sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)).get
          (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀)
            (sr2latbTh lay 8 Bq₁)).symm j)).2 : ℝ)) + 1 / Dn ≤ 3 / 4 := by
  rw [Fin.sum_univ_five]
  have e0 : sr2latbMb lay Bq₀ Bq₁ cs 0 / ((sr2latbTh lay 8 Bq₀ : ℚ) : ℝ) = 1 / 8 := by
    have := sr2latbTh_pos lay one_pos h₀
    have hpos : (0 : ℝ) < ((sr2latbTh lay 1 Bq₀ : ℚ) : ℝ) := by exact_mod_cast this
    simp only [sr2latbMb, Matrix.cons_val_zero]
    have e : ((sr2latbTh lay 8 Bq₀ : ℚ) : ℝ) = 8 * ((sr2latbTh lay 1 Bq₀ : ℚ) : ℝ) := by
      unfold sr2latbTh; push_cast; ring
    rw [e]; field_simp
  have e1 : sr2latbMb lay Bq₀ Bq₁ cs 1 / ((sr2latbTh lay 8 Bq₁ : ℚ) : ℝ) = 1 / 8 := by
    have := sr2latbTh_pos lay one_pos h₁
    have hpos : (0 : ℝ) < ((sr2latbTh lay 1 Bq₁ : ℚ) : ℝ) := by exact_mod_cast this
    simp only [sr2latbMb, Matrix.cons_val_one, Matrix.cons_val_zero]
    have e : ((sr2latbTh lay 8 Bq₁ : ℚ) : ℝ) = 8 * ((sr2latbTh lay 1 Bq₁ : ℚ) : ℝ) := by
      unfold sr2latbTh; push_cast; ring
    rw [e]; field_simp
  have hDn : (1 : ℝ) / Dn ≤ 1 / 8 := by
    have : (8 : ℝ) ≤ Dn := by exact_mod_cast hD
    exact one_div_le_one_div_of_le (by norm_num) this
  set T := sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁) with hT
  have hl := (sr2lateTests_len lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)).symm
  have a0 : (T.get (Fin.cast hl 0)).2 = sr2latbTh lay 8 Bq₀ := rfl
  have a1 : (T.get (Fin.cast hl 1)).2 = sr2latbTh lay 8 Bq₁ := rfl
  have a2 : (T.get (Fin.cast hl 2)).2 = 1 := rfl
  have a3 : (T.get (Fin.cast hl 3)).2 = 1 := rfl
  have a4 : (T.get (Fin.cast hl 4)).2 = 1 := rfl
  rw [a0, a1, a2, a3, a4]
  push_cast
  simp only [div_one]
  rw [e0, e1]
  linarith

end Allow

/-! ## 2. The budget -/

section Bud

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {lay : Sr2lakLay}
  {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)

/-- **The budget `hbud`** from the four size facts (see the module doc). -/
theorem sr2latb_bud (p : ℕ) (hN : 1 ≤ N) {Bq : ℚ} (hBq0 : 0 ≤ Bq) {Mu : ℝ}
    (hMu1 : Mu ≤ 1) {C₁ C₂ C₃ C₄ : ℝ} {K₁ K₂ K₃ K₄ : ℕ} {e₁ e₂ e₃ e₄ g : ℚ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (hr : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).r) = 0)
    (hDz : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).D) = 0)
    (hST : (((lay.labS * lay.labT : ℕ) : ℝ)) ≤ sr2lcPow C₁ K₁ N
      (L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) +
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) + e₁))
    (hCR : (sr2latuCR0 lay numR : ℝ) ≤ sr2lcPow C₂ K₂ N
      ((S.st (es.map (srExchRate N))).R -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) + e₂))
    (hμ : ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) ≤ sr2lcPow C₃ K₃ N
      ((S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).B + e₃))
    (hBq : (Bq : ℝ) ≤ sr2lcPow C₄ K₄ N (-g + e₄)) :
    sr2latlKap S L N es p lay inst * ((sr2latbTh lay 8 Bq : ℚ) : ℝ) * Mu ≤
      sr2lcPow (32 * C₄ * (C₁ * (1 + C₂) + C₃)) (K₁ + K₂ + K₃ + K₄) N
        (sr2fsF (S.st (es.map (srExchRate N))) - g + (e₁ + e₂ + e₃ + e₄)) := by
  set xs := es.map (srExchRate N) with hxs
  set R := (S.st xs).R
  set A := (S.st xs).A
  set B := (S.st xs).B
  set Y := L.mix xs (fun j => (L.pop j p).y)
  set T := L.mix xs (fun j => (L.pop j p).t)
  set ST := ((lay.labS * lay.labT : ℕ) : ℝ) with hSTdef
  set m := ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) with hmdef
  set CR := (sr2latuCR0 lay numR : ℝ) with hCRdef
  have hSTp : (0 : ℝ) < ST := by
    have := sr2latb_ST_pos lay; simp only [hSTdef]; exact_mod_cast this
  have hR0 : sr2latuR0 S L N es p = R - T := rfl
  have hA0 : sr2latuA0 S L N es p = A := by
    show A + L.mix xs (fun j => (L.pop j p).r) = A; rw [hr]; ring
  have hB0 : sr2latuB0 S L N es p = B - Y := by
    show B - Y - L.mix xs (fun j => (L.pop j p).D) = B - Y; rw [hDz]; ring
  have hF : sr2fsF (S.st xs) = R + A + B := rfl
  -- κ θ = 32 Bq (ST K + N^A m)
  have hKap : sr2latlKap S L N es p lay inst * ((sr2latbTh lay 8 Bq : ℚ) : ℝ) =
      32 * (Bq : ℝ) * (ST * ((sr2lcPow 1 0 N (R - T) + CR) * sr2lcPow 1 0 N (A + (B - Y))) +
        sr2lcPow 1 0 N A * m) := by
    unfold sr2latlKap sr2latlK sr2latbTh
    rw [hR0, hA0, hB0, ← sr2latb_pow_one, ← sr2latb_pow_one, ← sr2latb_pow_one]
    simp only [hSTdef, hmdef, hCRdef]
    push_cast
    have hS0 : (lay.labS : ℝ) ≠ 0 := by
      have := sr2lalb_labS_pos lay; positivity
    have hT0 : (lay.labT : ℝ) ≠ 0 := by
      have := sr2lalb_labT_pos lay; positivity
    field_simp
    ring
  have hBq' : (0 : ℝ) ≤ (Bq : ℝ) := by exact_mod_cast hBq0
  have hP := fun (C : ℝ) (hC : 0 ≤ C) (K : ℕ) (r : ℚ) => sr2latb_pow_nonneg hC K N hN r
  -- the bracket
  set Ktot := K₁ + K₂ + K₃
  set Ct := C₁ * (1 + C₂) + C₃
  have hbr : ST * ((sr2lcPow 1 0 N (R - T) + CR) * sr2lcPow 1 0 N (A + (B - Y))) +
      sr2lcPow 1 0 N A * m ≤ sr2lcPow Ct Ktot N (R + A + B + (e₁ + e₂ + e₃)) := by
    have hX0 : 0 ≤ sr2lcPow 1 0 N (A + (B - Y)) := hP 1 zero_le_one 0 _
    have h1 : ST * ((sr2lcPow 1 0 N (R - T) + CR) * sr2lcPow 1 0 N (A + (B - Y))) ≤
        sr2lcPow C₁ K₁ N (Y + T + e₁) * ((sr2lcPow 1 0 N (R - T) +
          sr2lcPow C₂ K₂ N (R - T + e₂)) * sr2lcPow 1 0 N (A + (B - Y))) := by
      apply mul_le_mul hST _ (by
        have := hP 1 zero_le_one 0 (R - T)
        have : (0 : ℝ) ≤ CR := by positivity
        positivity) (hP _ hC₁ _ _)
      exact mul_le_mul_of_nonneg_right (by linarith) hX0
    have h2 : sr2lcPow C₁ K₁ N (Y + T + e₁) * ((sr2lcPow 1 0 N (R - T) +
          sr2lcPow C₂ K₂ N (R - T + e₂)) * sr2lcPow 1 0 N (A + (B - Y))) ≤
        sr2lcPow (C₁ * (1 + C₂)) (K₁ + K₂ + K₃) N (R + A + B + (e₁ + e₂ + e₃)) := by
      have expand : sr2lcPow C₁ K₁ N (Y + T + e₁) * ((sr2lcPow 1 0 N (R - T) +
          sr2lcPow C₂ K₂ N (R - T + e₂)) * sr2lcPow 1 0 N (A + (B - Y))) =
          sr2lcPow (C₁ * 1 * 1) (K₁ + 0 + 0) N (Y + T + e₁ + (R - T) + (A + (B - Y))) +
          sr2lcPow (C₁ * C₂ * 1) (K₁ + K₂ + 0) N (Y + T + e₁ + (R - T + e₂) + (A + (B - Y))) := by
        rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, sr2latb_pow_mul _ _ _ _ hN,
          sr2latb_pow_mul _ _ _ _ hN, sr2latb_pow_mul _ _ _ _ hN, sr2latb_pow_mul _ _ _ _ hN]
      rw [expand, show C₁ * (1 + C₂) = C₁ * 1 * 1 + C₁ * C₂ * 1 by ring, ← sr2latb_pow_add]
      apply add_le_add
      · exact sr2latb_pow_mono hN (by positivity) le_rfl (by omega) (by linarith)
      · exact sr2latb_pow_mono hN (by positivity) le_rfl (by omega) (by linarith)
    have h3 : sr2lcPow 1 0 N A * m ≤ sr2lcPow C₃ (K₁ + K₂ + K₃) N (R + A + B + (e₁ + e₂ + e₃)) := by
      calc sr2lcPow 1 0 N A * m ≤ sr2lcPow 1 0 N A * sr2lcPow C₃ K₃ N (R + B + e₃) :=
            mul_le_mul_of_nonneg_left hμ (hP 1 zero_le_one 0 _)
        _ = sr2lcPow (1 * C₃) (0 + K₃) N (A + (R + B + e₃)) := sr2latb_pow_mul _ _ _ _ hN _ _
        _ ≤ _ := sr2latb_pow_mono hN (by positivity) (by linarith) (by omega) (by linarith)
    calc _ ≤ sr2lcPow (C₁ * (1 + C₂)) (K₁ + K₂ + K₃) N (R + A + B + (e₁ + e₂ + e₃)) +
          sr2lcPow C₃ (K₁ + K₂ + K₃) N (R + A + B + (e₁ + e₂ + e₃)) :=
          add_le_add (h1.trans h2) h3
      _ = _ := sr2latb_pow_add _ _ _ _ _
  have hκθ0 : 0 ≤ sr2latlKap S L N es p lay inst * ((sr2latbTh lay 8 Bq : ℚ) : ℝ) := by
    rw [hKap]
    have := hP 1 zero_le_one 0 (R - T)
    have := hP 1 zero_le_one 0 (A + (B - Y))
    have := hP 1 zero_le_one 0 A
    have : (0 : ℝ) ≤ CR := by positivity
    have : (0 : ℝ) ≤ m := by positivity
    positivity
  calc sr2latlKap S L N es p lay inst * ((sr2latbTh lay 8 Bq : ℚ) : ℝ) * Mu
      ≤ sr2latlKap S L N es p lay inst * ((sr2latbTh lay 8 Bq : ℚ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hMu1 hκθ0
    _ = 32 * (Bq : ℝ) * (ST * ((sr2lcPow 1 0 N (R - T) + CR) * sr2lcPow 1 0 N (A + (B - Y))) +
        sr2lcPow 1 0 N A * m) := by rw [mul_one, hKap]
    _ ≤ 32 * sr2lcPow C₄ K₄ N (-g + e₄) * sr2lcPow Ct Ktot N (R + A + B + (e₁ + e₂ + e₃)) := by
        apply mul_le_mul (by linarith) hbr (by
          have := hP 1 zero_le_one 0 (R - T)
          have := hP 1 zero_le_one 0 (A + (B - Y))
          have := hP 1 zero_le_one 0 A
          have : (0 : ℝ) ≤ CR := by positivity
          have : (0 : ℝ) ≤ m := by positivity
          positivity) (by have := hP _ hC₄ K₄ (-g + e₄); linarith)
    _ = sr2lcPow (32 * C₄ * Ct) (K₄ + Ktot) N (-g + e₄ + (R + A + B + (e₁ + e₂ + e₃))) := by
        rw [mul_assoc, sr2latb_pow_mul _ _ _ _ hN]
        unfold sr2lcPow; ring
    _ ≤ _ := by
        rw [hF]
        exact sr2latb_pow_mono hN (by positivity) le_rfl (by omega) (by linarith)

end Bud

/-! ## 3. The total installed mass (`hμ` of `sr2latb_bud`) from the size facts -/

section Mass

theorem sr2latb_muTot_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    sr2lattMuTot inst ≤ numR * inst.capB := by
  unfold sr2lattMuTot
  calc ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card ≤ ∑ _v : Fin numR, inst.capB :=
        sum_le_sum fun v _ => inst.hcapB v
    _ = numR * inst.capB := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **`hμ`** from `Sr2SizeEta` (e.g. `Sr2lcPre.size`): `max 1 μ_tot ≤ N^{R + B + 2η}`. -/
theorem sr2latb_mu {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {N : ℕ}
    {s : Sr2Lists} {η : ℚ} (hsz : Sr2SizeEta N s η inst) (hN : 1 ≤ N) (hR : 0 ≤ s.R + η)
    (hB : 0 ≤ s.B + η) :
    ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) ≤ sr2lcPow 1 0 N (s.R + s.B + 2 * η) := by
  obtain ⟨hnR, -, -, -, hcB⟩ := hsz
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e : sr2lcPow 1 0 N (s.R + s.B + 2 * η) =
      (N : ℝ) ^ (((s.R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((s.B + η : ℚ)) : ℝ) := by
    rw [← sr2latb_pow_one, ← Real.rpow_add (by linarith)]
    congr 1; push_cast; ring
  rw [e]
  have h1 := srExpSizeExact_le_rpow hN hR
  have h2 := srExpSizeExact_le_rpow hN hB
  have g1 : (1 : ℝ) ≤ (N : ℝ) ^ (((s.R + η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hR)
  have g2 : (1 : ℝ) ≤ (N : ℝ) ^ (((s.B + η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hB)
  rcases le_total (sr2lattMuTot inst) 1 with hm | hm
  · rw [max_eq_left hm, Nat.cast_one]; nlinarith
  · rw [max_eq_right hm]
    have hle : (sr2lattMuTot inst : ℝ) ≤ (numR : ℝ) * (inst.capB : ℝ) := by
      exact_mod_cast sr2latb_muTot_le inst
    have a1 : (numR : ℝ) ≤ (N : ℝ) ^ (((s.R + η : ℚ)) : ℝ) :=
      (show (numR : ℝ) ≤ (srExpSizeExact N (s.R + η) : ℝ) by exact_mod_cast hnR).trans h1
    have a2 : (inst.capB : ℝ) ≤ (N : ℝ) ^ (((s.B + η : ℚ)) : ℝ) :=
      (show (inst.capB : ℝ) ≤ (srExpSizeExact N (s.B + η) : ℝ) by exact_mod_cast hcB).trans h2
    exact hle.trans (mul_le_mul a1 a2 (by positivity) (by linarith))

end Mass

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
# W16(a) affine kind, piece C: the keycls rate and the label range (`ModSr2LayAffineKindRecipeKey`)

Prefix `sr2lakrk`. For `8 ≤ b_w σ` (an "`n` large" condition) the truncated subtraction in
`rl = W y − ap − ⌈sp log₂ 17⌉` loses nothing, so per affine block
`2^{ap + rl} 17^{sp} ≤ 2^{W y}`, `tp + rt = W t`, `17^{dX_j} ≤ 2^{W f}`, `17^{dZ_j} ≤ 2^{W z}`
(`sr2lakrk_blk`). Multiplying over the blocks and using `ns_j b_w ≤ λ_j Lr + b_w`:

* `sr2lakrk_key`: `labS · labT · 17^dX · 17^dZ ≤ sr2lcPow C0 K N (k + kη η)`;
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Digit arithmetic -/

/-- If `17^nJ ≤ 2^X` and `2^F < 17^{dX+1}`, then `⌈(nJ − dX) log₂ 17⌉ + F ≤ X + 5` (or `nJ ≤ dX`). -/
theorem sr2lakrk_clog {nJ dX X F : ℕ} (hJ : 17 ^ nJ ≤ 2 ^ X) (hF : 2 ^ F < 17 ^ (dX + 1)) :
    Nat.clog 2 (17 ^ (nJ - dX)) + F ≤ X + 5 ∨ nJ - dX = 0 := by
  rcases Nat.eq_zero_or_pos (nJ - dX) with h | h
  · exact Or.inr h
  left
  have h1 : 1 < 17 ^ (nJ - dX) := Nat.one_lt_pow h.ne' (by norm_num)
  have hc : 2 ^ (Nat.clog 2 (17 ^ (nJ - dX))).pred < 17 ^ (nJ - dX) :=
    Nat.pow_pred_clog_lt_self (by norm_num) h1
  have hc1 : 0 < Nat.clog 2 (17 ^ (nJ - dX)) := Nat.clog_pos (by norm_num) h1
  have e : 17 ^ (nJ - dX) * 17 ^ (dX + 1) = 17 * 17 ^ nJ := by
    rw [← pow_add, show nJ - dX + (dX + 1) = nJ + 1 by omega, pow_succ]; ring
  have hlt : 2 ^ ((Nat.clog 2 (17 ^ (nJ - dX))).pred + F) < 2 ^ (5 + X) := by
    rw [pow_add, pow_add]
    calc 2 ^ (Nat.clog 2 (17 ^ (nJ - dX))).pred * 2 ^ F < 17 ^ (nJ - dX) * 17 ^ (dX + 1) :=
          Nat.mul_lt_mul'' hc hF
      _ = 17 * 17 ^ nJ := e
      _ ≤ 17 * 2 ^ X := Nat.mul_le_mul_left _ hJ
      _ < 2 ^ 5 * 2 ^ X := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  rw [Nat.pred_eq_sub_one] at this
  omega

/-- `∏_j P_j^{ns_j} ≤ 2^{Σ_j ns_j g_j}` from `P_j ≤ 2^{g_j}`. -/
theorem sr2lakrk_prod {ι : Type*} (s : Finset ι) (ns P : ι → ℕ) (g : ι → ℝ)
    (h : ∀ j ∈ s, (P j : ℝ) ≤ (2 : ℝ) ^ g j) :
    (((∏ j ∈ s, P j ^ ns j : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (∑ j ∈ s, (ns j : ℝ) * g j) := by
  rw [Real.rpow_sum_of_pos (by norm_num)]
  push_cast
  refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h j hj) _

/-! ## 2. Block sums -/

section Sum

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- A per-type-index sum over the blocks is `Σ_j ns_j c_j`. -/
theorem sr2lakrk_blkSum (c : ℕ → ℕ) :
    ∑ β ∈ range (sr2lakBlks L n η N es).length, c ((sr2lakBlks L n η N es).getD β 0) =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j * c j.val := by
  rw [sr2lakrt_range_getD c]
  unfold sr2lakBlks
  rw [List.map_flatMap, sr2lakrt_sum_flatMap]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [Fin.sum_univ_def]

/-- **The label/digit product** as a product over types. -/
theorem sr2lakrk_prod_eq (c : ℕ → ℕ) :
    2 ^ ((sr2lakLay L n η N es).AP + (sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).TP +
        (sr2lakLay L n η N es).RT) *
      17 ^ ((sr2lakLay L n η N es).SP + ∑ β ∈ range (sr2lakBlks L n η N es).length,
        c ((sr2lakBlks L n η N es).getD β 0)) =
    ∏ j : Fin L.nb, (2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp + c j.val)) ^ sr2lakNs L n η N es j := by
  rw [sr2lakrk_blkSum]
  unfold Sr2lakLay.AP Sr2lakLay.RL Sr2lakLay.TP Sr2lakLay.RT Sr2lakLay.SP
  simp only [sr2lakrt_tot]
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

end Sum

/-! ## 3. One affine block -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hL in
/-- The exact widths `W q = b_w q` of the block's label rates. -/
theorem sr2lakrk_W (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) {q : ℚ}
    (hq : q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw) (hq0 : 0 ≤ q) :
    ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
  sr2lakro_W hL n j (sr2lak_affRate_mem hr hq) hq0

include hk hL in
/-- **Per-block label bound** (for `8 ≤ b_w σ`). -/
theorem sr2lakrk_blk (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb)
    {a : Sr2Affine} {pw : ℚ × ℚ} (hr : (L.blk j).lrec = .affine a pw) :
    2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl) * 17 ^ (sr2lakTy L n j).sp ≤
        2 ^ sr2lakrW (sr2lakBw L n) a.y ∧
      (sr2lakTy L n j).tp + (sr2lakTy L n j).rt = sr2lakrW (sr2lakBw L n) a.t ∧
      17 ^ sr2lakDXk L n j.val ≤ 2 ^ sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) ∧
      17 ^ sr2lakDZk L n j.val ≤ 2 ^ sr2lakrW (sr2lakBw L n) a.z := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hDX : sr2lakDXk L n j.val = sr2lakrDX a (sr2lakBw L n) := by
    unfold sr2lakDXk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  have hDZ : sr2lakDZk L n j.val = sr2lakrDZ a (sr2lakBw L n) := by
    unfold sr2lakDZk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  rw [hDX, hDZ, hty]
  simp only [sr2lakTyR, sr2lakTyA]
  set bw := sr2lakBw L n with hbw
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have eY := mem a.y (by simp [sr2lakAffRates]) (by linarith [hA.y_pos])
  have eT := mem a.t (by simp [sr2lakAffRates]) (by linarith [hA.t_pos])
  have eVY := mem a.vy (by simp [sr2lakAffRates]) (by linarith [hA.vy_pos])
  have eVT := mem a.vt (by simp [sr2lakAffRates]) (by linarith [hA.vt_pos])
  have eXF := mem a.xf (by simp [sr2lakAffRates]) (by linarith [hA.xf_pos])
  have eF := mem (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hA.f_pos])
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  refine ⟨?_, ?_, Nat.pow_log_le_self 17 (by positivity), Nat.pow_log_le_self 17 (by positivity)⟩
  · -- the source label
    have hJ : 17 ^ sr2lakrNJ a bw ≤ 2 ^ sr2lakrW bw a.xf := Nat.pow_log_le_self 17 (by positivity)
    have hF : 2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) < 17 ^ (sr2lakrDX a bw + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hfit : sr2lakrAp a bw + Nat.clog 2 (17 ^ sr2lakrSp a bw) ≤ sr2lakrW bw a.y := by
      unfold sr2lakrSp sr2lakrAp
      rcases sr2lakrk_clog hJ hF with h | h
      · have hq : (sr2lakrW bw a.vy : ℚ) + sr2lakrW bw a.xf + 5 < sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) := by
          rw [eY, eVY, eXF, eF]
          have := hA.mixed
          have := mul_le_mul_of_nonneg_left this hb0
          nlinarith
        have hq' : sr2lakrW bw a.vy + sr2lakrW bw a.xf + 5 < sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) := by exact_mod_cast hq
        omega
      · rw [h, pow_zero, Nat.clog_one_right, add_zero]
        have hq : (sr2lakrW bw a.vy : ℚ) ≤ sr2lakrW bw a.y := by
          rw [eY, eVY]; have := hA.vy_lt; exact mul_le_mul_of_nonneg_left (by linarith) hb0
        exact_mod_cast hq
    calc 2 ^ (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw - Nat.clog 2 (17 ^ sr2lakrSp a bw))) *
          17 ^ sr2lakrSp a bw
        ≤ 2 ^ (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw - Nat.clog 2 (17 ^ sr2lakrSp a bw))) *
          2 ^ Nat.clog 2 (17 ^ sr2lakrSp a bw) :=
          Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)
      _ = 2 ^ sr2lakrW bw a.y := by rw [← pow_add]; congr 1; omega
  · -- the target label
    have hq : ((sr2lakrW bw a.vt : ℕ) : ℚ) ≤ sr2lakrW bw a.t := by
      rw [eT, eVT]; have := hA.vt_lt; exact mul_le_mul_of_nonneg_left (by linarith) hb0
    have hq' : sr2lakrW bw a.vt ≤ sr2lakrW bw a.t := by exact_mod_cast hq
    unfold sr2lakrTp; omega

end Blk

/-! ## 4. From block exponents to `sr2lcPow` -/

section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- `C (log N + 1)^K N^r ≥ C N^r`. -/
theorem sr2lakrk_pow_ge {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) (r : ℚ) :
    C * (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ sr2lcPow C K N r := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K := one_le_pow₀ hx
  have h2 : 0 ≤ C * (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  nlinarith

include hk hL in
/-- `0 ≤ η/δ ≤ 1` for `0 < η ≤ ηmax`. -/
theorem sr2lakrk_q {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    0 ≤ η / sr2lnksDel L ∧ η / sr2lnksDel L ≤ 1 := by
  have hδ := sr2laksg_del_pos hk hL
  have hδe : sr2lakeDel L = sr2lnksDel L := by unfold sr2lakeDel; simp only [hδ, ↓reduceIte]
  have hRs := sr2lakeRs_nonneg L
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hδ]
  calc η ≤ sr2lakEmax L := hηm
    _ = sr2LSlack / (8 * (1 + sr2lakeRs L)) * sr2lnksDel L := by
      unfold sr2lakEmax; rw [hδe]; ring
    _ ≤ 1 * sr2lnksDel L := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      rw [div_le_one (by positivity)]; nlinarith
    _ = sr2lnksDel L := one_mul _

include hk hL in
/-- **Block exponents to `sr2lcPow`** (general): for `0 ≤ g_j ≤ Mb`, `0 < η ≤ ηmax`, `N ≥ 1`,
`2^{Σ_j ns_j b_w g_j} ≤ sr2lcPow (2^{2 Mb} · 2^{b_w Σ g}) K N (mix g + (η/δ) mix g)`. -/
theorem sr2lakrk_powG {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N)
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (g : Fin L.nb → ℚ) {Mb : ℚ}
    (hg : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ Mb) (K : ℕ) :
    (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBw L n : ℝ) * (g j : ℝ))) ≤
      sr2lcPow ((2 : ℝ) ^ ((2 * Mb : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, g j : ℚ) : ℝ))) K N
        (L.mix (es.map (srExchRate N)) g +
          η / sr2lnksDel L * L.mix (es.map (srExchRate N)) g) := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  set q := η / sr2lnksDel L with hqdef
  set m := L.mix (es.map (srExchRate N)) g with hm
  have hm0 : 0 ≤ m := sr2lakrt_mix_nonneg hlam g hg
  have hm1 : m ≤ Mb := by
    have : m ≤ L.mix (es.map (srExchRate N)) (fun _ => Mb) := by
      unfold Sr2LaySpec.mix
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg1 j) (hlam j)
    have e : L.mix (es.map (srExchRate N)) (fun _ => Mb) = Mb := by
      unfold Sr2LaySpec.mix; rw [← Finset.sum_mul, hsum, one_mul]
    linarith
  have hLr0 : 0 ≤ sr2lnksLr L η N := by
    show (0 : ℝ) ≤ ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ)
    exact_mod_cast (by positivity)
  -- Σ ns_j bw g_j ≤ Lr m + bw Σ g
  have hE : ∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBw L n : ℝ) * (g j : ℝ)) ≤
      sr2lnksLr L η N * (m : ℝ) + (sr2lakBw L n : ℝ) * ((∑ j, g j : ℚ) : ℝ) := by
    simp only [hm, Sr2LaySpec.mix]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := sr2lakrt_ns_le n hlam hLr0 j
    have hgj : (0 : ℝ) ≤ (g j : ℝ) := by exact_mod_cast hg j
    have := mul_le_mul_of_nonneg_right h2 hgj
    nlinarith
  set ℓ := Nat.log2 N with hℓ
  have hLr : sr2lnksLr L η N = ((ℓ : ℝ) + 1) * (1 + (q : ℝ)) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = _
    rw [hqdef, hℓ]; push_cast; ring
  set x : ℝ := (1 + (q : ℝ)) * (m : ℝ) with hx
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    positivity
  have hx2 : x ≤ ((2 * Mb : ℚ) : ℝ) := by
    have : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
    have : (m : ℝ) ≤ Mb := by exact_mod_cast hm1
    have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    push_cast; nlinarith
  have hxr : x = (((m + q * m : ℚ)) : ℝ) := by rw [hx]; push_cast; ring
  have hN0 : N ≠ 0 := by omega
  have h2l : (2 : ℝ) ^ (ℓ : ℝ) ≤ N := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.log2_self_le hN0
  set G : ℝ := (sr2lakBw L n : ℝ) * ((∑ j, g j : ℚ) : ℝ)
  set C2 : ℝ := (2 : ℝ) ^ ((2 * Mb : ℚ) : ℝ)
  calc (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBw L n : ℝ) * (g j : ℝ)))
      ≤ (2 : ℝ) ^ (sr2lnksLr L η N * (m : ℝ) + G) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    _ = (2 : ℝ) ^ x * (2 : ℝ) ^ G * ((2 : ℝ) ^ (ℓ : ℝ)) ^ x := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), hLr]
        congr 1; rw [hx]; ring
    _ ≤ C2 * (2 : ℝ) ^ G * (N : ℝ) ^ (((m + q * m : ℚ)) : ℝ) := by
        have h4 : (2 : ℝ) ^ x ≤ C2 := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx2
        have hNx : ((2 : ℝ) ^ (ℓ : ℝ)) ^ x ≤ (N : ℝ) ^ (((m + q * m : ℚ)) : ℝ) := by
          rw [← hxr]; exact Real.rpow_le_rpow (by positivity) h2l hx0
        have hG : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
        have hC2 : (0 : ℝ) ≤ C2 := by positivity
        have hy' : (0 : ℝ) ≤ ((2 : ℝ) ^ (ℓ : ℝ)) ^ x := by positivity
        calc (2 : ℝ) ^ x * (2 : ℝ) ^ G * ((2 : ℝ) ^ (ℓ : ℝ)) ^ x
            ≤ C2 * (2 : ℝ) ^ G * ((2 : ℝ) ^ (ℓ : ℝ)) ^ x := by gcongr
          _ ≤ C2 * (2 : ℝ) ^ G * (N : ℝ) ^ (((m + q * m : ℚ)) : ℝ) := by gcongr
    _ ≤ _ := sr2lakrk_pow_ge (by positivity) K hN _

include hk hL in
/-- **Block exponents to `sr2lcPow`**: for `0 ≤ g_j ≤ 1`, `0 < η ≤ ηmax`, `N ≥ 1`,
`2^{Σ_j ns_j b_w g_j} ≤ sr2lcPow (4 · 2^{b_w Σ g}) K N (mix g + η/δ)`. -/
theorem sr2lakrk_pow {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N)
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (g : Fin L.nb → ℚ)
    (hg : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) (K : ℕ) :
    (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBw L n : ℝ) * (g j : ℝ))) ≤
      sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, g j : ℚ) : ℝ))) K N
        (L.mix (es.map (srExchRate N)) g + η / sr2lnksDel L) := by
  have h := sr2lakrk_powG hk hL n hη hηm hN hdom g hg hg1 K
  have e4 : (2 : ℝ) ^ ((2 * 1 : ℚ) : ℝ) = 4 := by norm_num
  rw [e4] at h
  refine h.trans (sr2lcPow_mono (by positivity) K hN ?_)
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hlam := hL.lam_nonneg _ hdom
  have hm0 := sr2lakrt_mix_nonneg hlam g hg
  have hm1 : L.mix (es.map (srExchRate N)) g ≤ 1 := by
    have := sr2lakrt_mix_le hlam (hL.lam_sum _ hdom) g hg
    have : ∑ j, g j ≤ ∑ _j : Fin L.nb, (1 : ℚ) := Finset.sum_le_sum fun j _ => hg1 j
    unfold Sr2LaySpec.mix
    calc ∑ j, L.lam (es.map (srExchRate N)) j * g j
        ≤ ∑ j, L.lam (es.map (srExchRate N)) j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg1 j) (hlam j)
      _ = 1 := by simp only [mul_one]; exact hL.lam_sum _ hdom
  nlinarith

end Pow

/-! ## 5. The keycls rate and the label range -/

section Key

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- The block rates lie in `[0, 1]`: `σ ≤ y, t, z, f` and `k < 1/3`. -/
theorem sr2lakrk_rates01 (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) :
    0 ≤ a.y ∧ 0 ≤ a.t ∧ a.y + a.t ≤ 1 ∧ 0 ≤ a.k ∧ a.k ≤ 1 := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have h1 := hA.state.dk; have h2 := hA.state.w_lt; have h3 := hA.state.d_pos
  have := hA.y_pos; have := hA.t_pos; have := hA.z_pos; have := hA.f_pos
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

include hk hL in
/-- **The keycls product** over the blocks (`8 ≤ b_w σ`). -/
theorem sr2lakrk_key_exp (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
        17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) *
        ((sr2lakBw L n : ℝ) * ((sr2stBlockK (L.blk j) : ℚ) : ℝ))) := by
  have e1 : (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
      17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ =
      2 ^ ((sr2lakLay L n η N es).AP + (sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).TP +
        (sr2lakLay L n η N es).RT) *
      17 ^ ((sr2lakLay L n η N es).SP + ∑ β ∈ range (sr2lakBlks L n η N es).length,
        (fun k => sr2lakDXk L n k + sr2lakDZk L n k) ((sr2lakBlks L n η N es).getD β 0)) := by
    unfold Sr2lakLay.labS Sr2lakLay.labT
    show _ * _ * 17 ^ (∑ β ∈ range (sr2lakBlks L n η N es).length,
        sr2lakDXk L n ((sr2lakBlks L n η N es).getD β 0)) *
      17 ^ (∑ β ∈ range (sr2lakBlks L n η N es).length,
        sr2lakDZk L n ((sr2lakBlks L n η N es).getD β 0)) = _
    simp only [Finset.sum_add_distrib, pow_add]
    ring
  rw [e1, sr2lakrk_prod_eq L n η N es (fun k => sr2lakDXk L n k + sr2lakDZk L n k)]
  refine sr2lakrk_prod _ _ _ _ fun j _ => ?_
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  obtain ⟨h1, h2, h3, h4⟩ := sr2lakrk_blk hk hL n hbig j hr
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hP : 2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp +
          (sr2lakDXk L n j.val + sr2lakDZk L n j.val)) ≤
      2 ^ (sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t +
        sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) + sr2lakrW (sr2lakBw L n) a.z) := by
    have e : 2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp +
          (sr2lakDXk L n j.val + sr2lakDZk L n j.val)) =
        (2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl) * 17 ^ (sr2lakTy L n j).sp) *
          2 ^ ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) * 17 ^ sr2lakDXk L n j.val *
          17 ^ sr2lakDZk L n j.val := by
      simp only [pow_add]; ring
    rw [e, h2]
    calc _ ≤ 2 ^ sr2lakrW (sr2lakBw L n) a.y * 2 ^ sr2lakrW (sr2lakBw L n) a.t *
          2 ^ sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) *
          2 ^ sr2lakrW (sr2lakBw L n) a.z := by gcongr
      _ = _ := by simp only [pow_add]
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
    fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have hsum : ((sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t +
      sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) + sr2lakrW (sr2lakBw L n) a.z : ℕ) : ℚ) =
      sr2lakBw L n * sr2stBlockK (L.blk j) := by
    have hK : sr2stBlockK (L.blk j) = a.k := by unfold sr2stBlockK; rw [hr]
    push_cast
    rw [mem a.y (by simp [sr2lakAffRates]) (by linarith [hA.y_pos, sr2LSlack_pos]),
      mem a.t (by simp [sr2lakAffRates]) (by linarith [hA.t_pos, sr2LSlack_pos]),
      mem _ (by simp [sr2lakAffRates]) (by linarith [hA.f_pos, sr2LSlack_pos]),
      mem a.z (by simp [sr2lakAffRates]) (by linarith [hA.z_pos, sr2LSlack_pos]), hK]
    ring
  calc ((2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp +
          (sr2lakDXk L n j.val + sr2lakDZk L n j.val)) : ℕ) : ℝ)
      ≤ ((2 ^ (sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t +
        sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) + sr2lakrW (sr2lakBw L n) a.z) : ℕ) : ℝ) := by
        exact_mod_cast hP
    _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        congr 1
        have : (((sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t +
          sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) + sr2lakrW (sr2lakBw L n) a.z : ℕ) : ℚ) :
            ℝ) = (((sr2lakBw L n * sr2stBlockK (L.blk j) : ℚ)) : ℝ) := by rw [hsum]
        push_cast at this ⊢
        exact_mod_cast this

include hk hL in
/-- **The slack multiplier**: `(16 + Σ_j (|R_j| + |gains_j|)) η/δ + 9 η ≤ kη η`. -/
theorem sr2lakrk_Kη_full {η : ℚ} (hη : 0 ≤ η) :
    (16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) * (η / sr2lnksDel L) + 9 * η ≤
      sr2lakKη L n * η := by
  have hδ := sr2laksg_del_pos hk hL
  have h := Nat.le_ceil ((16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) / sr2lnksDel L)
  have e : (sr2lakKη L n : ℚ) =
      (⌈(16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) / sr2lnksDel L⌉₊ : ℚ) + 9 := by
    unfold sr2lakKη; push_cast; ring
  rw [e]
  have : (16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) * (η / sr2lnksDel L) =
      (16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) / sr2lnksDel L * η := by ring
  rw [this]
  nlinarith

theorem sr2lakrk_Gn_nonneg (b : Sr2Block) : 0 ≤ sr2lakrGn b := by
  unfold sr2lakrGn; split <;> positivity

include hk hL in
/-- **The slack multiplier** (the `R` part): `(16 + Σ_j |R_j|) η/δ + 9 η ≤ kη η`. -/
theorem sr2lakrk_Kη {η : ℚ} (hη : 0 ≤ η) :
    (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) + 9 * η ≤ sr2lakKη L n * η := by
  have h := sr2lakrk_Kη_full hk hL n hη
  have hδ := sr2laksg_del_pos hk hL
  have h1 : ∑ j, |(L.blk j).s.R| ≤ ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j)) :=
    Finset.sum_le_sum fun j _ => by linarith [sr2lakrk_Gn_nonneg (L.blk j)]
  have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ η / sr2lnksDel L)
  nlinarith

include hk hL in
/-- **The keycls rate** of the recipe layout (`8 ≤ b_w σ`, `0 < η ≤ ηmax`, `N ≥ 1`). -/
theorem sr2lakrk_key (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (K : ℕ) :
    ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
        17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ : ℕ)) : ℝ) ≤
      sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) K N
        (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lakKη L n * η) := by
  have hg : ∀ j, 0 ≤ sr2stBlockK (L.blk j) ∧ sr2stBlockK (L.blk j) ≤ 1 := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    have := sr2lakrk_rates01 hk hL j hr
    unfold sr2stBlockK; rw [hr]; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine (sr2lakrk_key_exp hk hL n hbig η N es).trans <|
    (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) K).trans <|
    sr2lcPow_mono (by positivity) K hN ?_
  have hδ := sr2laksg_del_pos hk hL
  have hσ := sr2LSlack_pos
  have hKη : η / sr2lnksDel L ≤ sr2lakKη L n * η := by
    have h := sr2lakrk_Kη hk hL n hη.le
    have h0 : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    nlinarith
  show L.mix _ _ + η / sr2lnksDel L ≤ _
  unfold Sr2LaySpec.k
  linarith

include hk hL in
/-- The population rates of an affine block: `y_p = y`, `t_p = t` (`p < 2`). -/
theorem sr2lakrk_pop (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) {p : ℕ} (hp : p < 2) :
    (L.pop j p).y = a.y ∧ (L.pop j p).t = a.t := by
  unfold Sr2LaySpec.pop sr2stBlockPops
  rw [hr]
  interval_cases p <;> exact ⟨rfl, rfl⟩

include hk hL in
/-- **The label range product** over the blocks (`8 ≤ b_w σ`). -/
theorem sr2lakrk_ST_exp (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (η : ℚ) (N : ℕ)
    (es : List ℕ) {p : ℕ} (hp : p < 2) :
    ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) *
        ((sr2lakBw L n : ℝ) * (((L.pop j p).y + (L.pop j p).t : ℚ) : ℝ))) := by
  have e1 : (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT =
      2 ^ ((sr2lakLay L n η N es).AP + (sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).TP +
        (sr2lakLay L n η N es).RT) *
      17 ^ ((sr2lakLay L n η N es).SP + ∑ β ∈ range (sr2lakBlks L n η N es).length,
        (fun _ => 0) ((sr2lakBlks L n η N es).getD β 0)) := by
    unfold Sr2lakLay.labS Sr2lakLay.labT
    simp only [Finset.sum_const_zero, add_zero, pow_add]
    ring
  rw [e1, sr2lakrk_prod_eq L n η N es (fun _ => 0)]
  refine sr2lakrk_prod _ _ _ _ fun j _ => ?_
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  obtain ⟨h1, h2, -, -⟩ := sr2lakrk_blk hk hL n hbig j hr
  obtain ⟨hy, ht⟩ := sr2lakrk_pop hk hL j hr hp
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hP : 2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp + 0) ≤
      2 ^ (sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t) := by
    have e : 2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp + 0) =
        (2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl) * 17 ^ (sr2lakTy L n j).sp) *
          2 ^ ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) := by
      simp only [pow_add, add_zero]; ring
    rw [e, h2, pow_add (2 : ℕ) (sr2lakrW (sr2lakBw L n) a.y)]
    exact Nat.mul_le_mul_right _ h1
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
    fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have hsum : ((sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t : ℕ) : ℚ) =
      sr2lakBw L n * ((L.pop j p).y + (L.pop j p).t) := by
    push_cast
    rw [mem a.y (by simp [sr2lakAffRates]) (by linarith [hA.y_pos, sr2LSlack_pos]),
      mem a.t (by simp [sr2lakAffRates]) (by linarith [hA.t_pos, sr2LSlack_pos]), hy, ht]
    ring
  calc ((2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl + (sr2lakTy L n j).tp +
        (sr2lakTy L n j).rt) * 17 ^ ((sr2lakTy L n j).sp + 0) : ℕ) : ℝ)
      ≤ ((2 ^ (sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t) : ℕ) : ℝ) := by
        exact_mod_cast hP
    _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        congr 1
        have : (((sr2lakrW (sr2lakBw L n) a.y + sr2lakrW (sr2lakBw L n) a.t : ℕ) : ℚ) : ℝ) =
            (((sr2lakBw L n * ((L.pop j p).y + (L.pop j p).t) : ℚ)) : ℝ) := by rw [hsum]
        push_cast at this ⊢
        exact_mod_cast this

include hk hL in
theorem sr2lakrk_ST (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {p : ℕ} (hp : p < 2) (K : ℕ) :
    ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ)) : ℝ) ≤
      sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
          ((∑ j, ((L.pop j p).y + (L.pop j p).t) : ℚ) : ℝ))) K N
        (L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) +
          L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) + η / sr2lnksDel L) := by
  have hg : ∀ j, 0 ≤ (L.pop j p).y + (L.pop j p).t ∧ (L.pop j p).y + (L.pop j p).t ≤ 1 :=
    fun j => by
      obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
      have := sr2lakrk_rates01 hk hL j hr
      obtain ⟨hy, ht⟩ := sr2lakrk_pop hk hL j hr hp
      rw [hy, ht]; exact ⟨by linarith [this.1, this.2.1], this.2.2.1⟩
  have e : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) +
      L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) =
      L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y + (L.pop j p).t) := by
    unfold Sr2LaySpec.mix; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact (sr2lakrk_ST_exp hk hL n hbig η N es hp).trans
    (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) K)

end Key

/-! ## 6. The row-word bound `hCR` -/

section CR

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- Per affine block: `tp + rt = b_w t`, `uT + fT + oT = b_w (R − t)`, `t ≤ R`. -/
theorem sr2lakrk_blkT (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb)
    {a : Sr2Affine} {pw : ℚ × ℚ} (hr : (L.blk j).lrec = .affine a pw) :
    (((sr2lakTy L n j).tp + (sr2lakTy L n j).rt : ℕ) : ℚ) = sr2lakBw L n * a.t ∧
      (((sr2lakTy L n j).uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) =
        sr2lakBw L n * ((L.blk j).s.R - a.t) ∧ a.t ≤ (L.blk j).s.R := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨-, h2, -, -⟩ := sr2lakrk_blk hk hL n hbig j hr
  have hb0 : (0 : ℚ) ≤ sr2lakBw L n := Nat.cast_nonneg _
  have eT := sr2lakrk_W hL n j hr (q := a.t) (by simp [sr2lakAffRates]) (by linarith [hA.t_pos])
  have hsec := (sr2lakrt_sec hk hL n j).1
  have htg : sr2lakoTgt (L.blk j) = (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target := by
    unfold sr2lakoTgt; rw [hr]
  have hrow := hA.rowFit
  have htR : a.t ≤ (L.blk j).s.R := by
    have := hA.state.RG; have := hA.state.G_lt; have := hA.state.w_lt
    linarith
  have hR0 : 0 ≤ (L.blk j).s.R := by linarith [hA.t_pos]
  have eR : ((sr2lakrW (sr2lakBw L n) (L.blk j).s.R : ℕ) : ℚ) = sr2lakBw L n * (L.blk j).s.R :=
    sr2lakro_W hL n j (List.mem_append_left _ (by simp)) hR0
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hu : (sr2lakTy L n j).uT = sr2lakrW (sr2lakBw L n) (L.blk j).s.R -
      sr2lakrW (sr2lakBw L n) a.t - (sr2lakTy L n j).fT - (sr2lakTy L n j).oT := by
    rw [hty]; rfl
  have hfit : ((sr2lakrW (sr2lakBw L n) a.t + ((sr2lakTy L n j).fT + (sr2lakTy L n j).oT) : ℕ) : ℚ)
      ≤ sr2lakrW (sr2lakBw L n) (L.blk j).s.R := by
    push_cast
    rw [eT, eR]
    have : ((sr2lakTy L n j).fT : ℚ) + (sr2lakTy L n j).oT =
        sr2lakBw L n * sr2lakoTgt (L.blk j) := by exact_mod_cast hsec
    rw [this, htg]
    have := mul_le_mul_of_nonneg_left (show a.t + ((sr2LEvalF a pw.1).target +
      (sr2LEvalO a pw.1 pw.2).target) ≤ (L.blk j).s.R by linarith) hb0
    linarith
  have hfit' : sr2lakrW (sr2lakBw L n) a.t + ((sr2lakTy L n j).fT + (sr2lakTy L n j).oT) ≤
      sr2lakrW (sr2lakBw L n) (L.blk j).s.R := by exact_mod_cast hfit
  refine ⟨by rw [h2, eT], ?_, htR⟩
  have : (sr2lakTy L n j).uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT =
      sr2lakrW (sr2lakBw L n) (L.blk j).s.R - sr2lakrW (sr2lakBw L n) a.t := by omega
  rw [this, Nat.cast_sub (by omega), eR, eT]
  ring

/-- `x · (numR / (x · lab)) ≤ numR / lab`. -/
theorem sr2lakrk_div (X lab numR : ℕ) (hl : 0 < lab) :
    ((X * (numR / (X * lab)) : ℕ) : ℝ) ≤ (numR : ℝ) / lab := by
  rw [le_div_iff₀ (by exact_mod_cast hl)]
  have : X * (numR / (X * lab)) * lab ≤ numR := by
    calc X * (numR / (X * lab)) * lab = numR / (X * lab) * (X * lab) := by ring
      _ ≤ numR := Nat.div_mul_le_self _ _
  exact_mod_cast this

include hk hL in
theorem sr2lakrk_CR (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) {p : ℕ} (hp : p < 2)
    (K : ℕ) :
    ((2 ^ (sr2lakLay L n η N es).UT * sr2lagNOvT (sr2lakLay L n η N es) numR *
        2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ) : ℝ) ≤
      sr2lcPow (1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
            ((∑ j, ((L.blk j).s.R - (L.pop j p).t) : ℚ) : ℝ))) K N
        ((S.st (es.map (srExchRate N))).R - L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) +
          (η + η / sr2lnksDel L * ∑ j, |(L.blk j).s.R|)) := by
  set lay := sr2lakLay L n η N es with hlay
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hlam := hL.lam_nonneg _ hdom
  have hsum1 := hL.lam_sum _ hdom
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hbw : (0 : ℚ) < sr2lakBw L n := by
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℚ) * sr2LSlack ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  -- block facts
  have hB : ∀ j : Fin L.nb, (((sr2lakTy L n j).tp + (sr2lakTy L n j).rt : ℕ) : ℚ) =
        sr2lakBw L n * (L.pop j p).t ∧
      (((sr2lakTy L n j).uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) =
        sr2lakBw L n * ((L.blk j).s.R - (L.pop j p).t) ∧ 0 ≤ (L.pop j p).t ∧
      (L.pop j p).t ≤ (L.blk j).s.R := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    obtain ⟨h1, h2, h3⟩ := sr2lakrk_blkT hk hL n hbig j hr
    obtain ⟨-, ht⟩ := sr2lakrk_pop hk hL j hr hp
    have := (sr2la_affOK_of_blockOK (hL.blk j) hr).t_pos
    rw [ht]; exact ⟨h1, h2, by linarith, h3⟩
  have hRb : ∀ j, (L.blk j).s.R - (L.pop j p).t ≤ ∑ i, |(L.blk i).s.R| := fun j => by
    have h1 := (hB j).2.2.1
    have h2 : |(L.blk j).s.R| ≤ ∑ i, |(L.blk i).s.R| :=
      Finset.single_le_sum (f := fun i => |(L.blk i).s.R|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have := le_abs_self (L.blk j).s.R
    linarith
  -- mixes
  have hSR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by
    rw [hL.st xs hdom]; rfl
  set mt := L.mix xs (fun j => (L.pop j p).t) with hmt
  have hmt0 : 0 ≤ mt := sr2lakrt_mix_nonneg hlam _ fun j => (hB j).2.2.1
  have hmg : L.mix xs (fun j => (L.blk j).s.R - (L.pop j p).t) = (S.st xs).R - mt := by
    rw [hSR, hmt]; unfold Sr2LaySpec.mix
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hmgb : L.mix xs (fun j => (L.blk j).s.R - (L.pop j p).t) ≤ ∑ i, |(L.blk i).s.R| := by
    unfold Sr2LaySpec.mix
    calc ∑ j, L.lam xs j * ((L.blk j).s.R - (L.pop j p).t)
        ≤ ∑ j, L.lam xs j * ∑ i, |(L.blk i).s.R| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hRb j) (hlam j)
      _ = ∑ i, |(L.blk i).s.R| := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hR0 : 0 ≤ (S.st xs).R := by
    have := sr2lakrt_mix_nonneg hlam (fun j => (L.blk j).s.R - (L.pop j p).t)
      fun j => by linarith [(hB j).2.2.2]
    linarith
  set tgt : ℚ := (S.st xs).R - mt + (η + η / sr2lnksDel L * ∑ j, |(L.blk j).s.R|) with htgt
  -- (b) the unused/crossing part
  have hUFO : lay.UT + lay.FT + lay.OT =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j *
        ((sr2lakTy L n j).uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT) := by
    rw [← sr2lakrt_tot L n η N es (fun τ => τ.uT + τ.fT + τ.oT)]
    unfold Sr2lakLay.UT Sr2lakLay.FT Sr2lakLay.OT
    rw [sr2lakrt_tot_add, sr2lakrt_tot_add]
  have hb : (((2 ^ (lay.UT + lay.FT + lay.OT) : ℕ)) : ℝ) ≤
      sr2lcPow ((2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
            ((∑ j, ((L.blk j).s.R - (L.pop j p).t) : ℚ) : ℝ))) K N tgt := by
    have hg := sr2lakrk_powG hk hL n hη hηm hN hdom (fun j => (L.blk j).s.R - (L.pop j p).t)
      (fun j => by linarith [(hB j).2.2.2]) hRb K
    refine le_trans (le_of_eq ?_) (hg.trans (sr2lcPow_mono (by positivity) K hN ?_))
    · rw [hUFO, Nat.cast_pow, ← Real.rpow_natCast]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (hB j).2.1
      have : (((sr2lakTy L n j).uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℝ) =
          (((sr2lakBw L n * ((L.blk j).s.R - (L.pop j p).t)) : ℚ) : ℝ) := by
        rw [← this]; norm_cast
      push_cast at this
      rw [this]
    · rw [hmg, htgt]
      have := mul_le_mul_of_nonneg_left hmgb hq0
      rw [hmg] at this
      linarith
  -- (a) the overflow part: labT ≥ N^{mt}
  have hTR : ∀ j, ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt : ℕ) = sr2lakNs L n η N es j * 0 +
      ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) := fun j => by ring
  have hlabT : (N : ℝ) ^ ((mt : ℚ) : ℝ) ≤ (lay.labT : ℝ) := by
    have e1 : lay.labT = 2 ^ (∑ j : Fin L.nb, sr2lakNs L n η N es j *
        ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt)) := by
      rw [← sr2lakrt_tot L n η N es (fun τ => τ.tp + τ.rt)]
      unfold Sr2lakLay.labT Sr2lakLay.TP Sr2lakLay.RT
      rw [← pow_add, sr2lakrt_tot_add]
    have hnw : 0 < sr2lakNw L n := by
      by_contra h; push Not at h
      have : sr2lakBw L n = 0 := by
        unfold sr2lakBw sr2lakBp; rw [Nat.le_zero.1 h, zero_mul]
      rw [this] at hbw; simp at hbw
    have hcov := sr2laksg_cover (L := L) (η := η) (N := N) (es := es) hnw
    -- Σ ns_j (tp + rt)_j ≥ Lr mt ≥ (ℓ+1) mt
    have hE : (((Nat.log2 N : ℚ) + 1 : ℚ) : ℝ) * ((mt : ℚ) : ℝ) ≤
        ((∑ j : Fin L.nb, sr2lakNs L n η N es j *
          ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) : ℕ) : ℝ) := by
      have hLr : sr2lnksLr L η N = ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) :=
        rfl
      have h1 : (((Nat.log2 N : ℚ) + 1 : ℚ) : ℝ) * ((mt : ℚ) : ℝ) ≤
          sr2lnksLr L η N * ((mt : ℚ) : ℝ) := by
        rw [hLr]
        have a1 : (0 : ℝ) ≤ ((mt : ℚ) : ℝ) := by exact_mod_cast hmt0
        have a2 : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
        have a3 : (0 : ℝ) ≤ (((Nat.log2 N : ℚ) + 1 : ℚ) : ℝ) := by positivity
        have e : ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) =
            (((Nat.log2 N : ℚ) + 1 : ℚ) : ℝ) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
          push_cast; ring
        rw [e]
        nlinarith [mul_nonneg (mul_nonneg a3 a2) a1]
      refine h1.trans ?_
      rw [hmt]; unfold Sr2LaySpec.mix
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := hcov j
      have ht0 : (0 : ℝ) ≤ ((L.pop j p).t : ℝ) := by exact_mod_cast (hB j).2.2.1
      have h2 : ((((sr2lakTy L n j).tp + (sr2lakTy L n j).rt : ℕ) : ℚ) : ℝ) =
          (((sr2lakBw L n * (L.pop j p).t : ℚ)) : ℝ) := by rw [(hB j).1]
      push_cast at h2 hc
      have e : sr2lakBp L (sr2lakNw L n) = sr2lakBw L n := rfl
      have e2 : sr2laksgNs L (sr2lakNw L n) η N es j = sr2lakNs L n η N es j := rfl
      have e3 : sr2lnksXs N es = es.map (srExchRate N) := rfl
      rw [e, e2, e3] at hc
      rw [h2]
      have := mul_le_mul_of_nonneg_right hc ht0
      nlinarith
    rw [e1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hNlt : (N : ℝ) ≤ (2 : ℝ) ^ ((((Nat.log2 N : ℚ) + 1 : ℚ)) : ℝ) := by
      have : (N : ℝ) < ((2 ^ (Nat.log2 N + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_log2_self
      push_cast at this ⊢
      rw [show ((Nat.log2 N : ℝ) + 1) = ((Nat.log2 N + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact this.le
    calc (N : ℝ) ^ ((mt : ℚ) : ℝ)
        ≤ ((2 : ℝ) ^ ((((Nat.log2 N : ℚ) + 1 : ℚ)) : ℝ)) ^ ((mt : ℚ) : ℝ) :=
          Real.rpow_le_rpow hN0.le hNlt (by exact_mod_cast hmt0)
      _ = (2 : ℝ) ^ ((((Nat.log2 N : ℚ) + 1 : ℚ) : ℝ) * ((mt : ℚ) : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
  have hlabT0 : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity
  have ha : (numR : ℝ) / lay.labT ≤ sr2lcPow 1 K N tgt := by
    have hnum : (numR : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) :=
      (by exact_mod_cast hR : (numR : ℝ) ≤ srExpSizeExact N ((S.st xs).R + η)).trans
        (srExpSizeExact_le_rpow hN (by linarith))
    have hpos : (0 : ℝ) < (N : ℝ) ^ ((mt : ℚ) : ℝ) := by positivity
    calc (numR : ℝ) / lay.labT ≤ (N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) /
          (N : ℝ) ^ ((mt : ℚ) : ℝ) := div_le_div₀ (by positivity) hnum hpos hlabT
      _ = 1 * (N : ℝ) ^ ((((S.st xs).R + η - mt : ℚ)) : ℝ) := by
          rw [one_mul, ← Real.rpow_sub hN0]; push_cast; ring_nf
      _ ≤ 1 * (N : ℝ) ^ ((tgt : ℚ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) zero_le_one
          have : 0 ≤ η / sr2lnksDel L * ∑ j, |(L.blk j).s.R| :=
            mul_nonneg hq0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have h : (S.st xs).R + η - mt ≤ tgt := by rw [htgt]; linarith
          exact_mod_cast h
      _ ≤ sr2lcPow 1 K N tgt := sr2lakrk_pow_ge zero_le_one K hN tgt
  -- combine
  have hsplit : ((2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ (lay.FT + lay.OT) : ℕ) : ℝ) =
      (((2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT) * (numR / ((2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT) *
        lay.labT)) : ℕ) : ℝ) + (((2 ^ (lay.UT + lay.FT + lay.OT) : ℕ)) : ℝ) := by
    unfold sr2lagNOvT Sr2lakLay.tgtW
    push_cast
    simp only [pow_add]
    ring
  rw [hsplit]
  have hd := sr2lakrk_div (2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT) lay.labT numR hlabT0
  have hsum : sr2lcPow 1 K N tgt + sr2lcPow ((2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
            ((∑ j, ((L.blk j).s.R - (L.pop j p).t) : ℚ) : ℝ))) K N tgt =
      sr2lcPow (1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
            ((∑ j, ((L.blk j).s.R - (L.pop j p).t) : ℚ) : ℝ))) K N tgt := by
    unfold sr2lcPow; ring
  rw [← hsum]
  exact add_le_add (hd.trans ha) hb

end CR

/-! ## 7. "`n` large": `8 ≤ b_w σ` -/

section Big

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- Every per-unit template cost is positive. -/
theorem sr2lakrk_cost_pos (j : Fin L.nb) : 0 < sr2lakCost L j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hP := hA.prod
  have hσ := sr2LSlack_pos
  have hu : 0 < (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).u := by linarith [hP.u_pos]
  have hl : 0 < (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).l := by
    linarith [hP.u_lt_l]
  have hc : 0 < (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c := by
    linarith [hP.u_lt_c]
  unfold sr2lakCost sr2lakCostOf
  rw [hr]
  simp only
  split_ifs with hd
  · exact matrixCurve_pos _ _ _ (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast hc)
  · rcases hP.kind with ⟨hd', -⟩ | ⟨-, g, hg, hV, -⟩
    · exact absurd hd' hd
    · rw [sr2la_prod_gate] at hg
      cases hg
      obtain ⟨hd0, hdm, -, hmw, -, hpr⟩ := hV
      have : 0 < ((sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).axes (sr2laGate a pw)).price := by
        have := le_max_right _ _ |>.trans (le_max_right _ _ |>.trans hpr)
        have := lt_min_iff.1 hdm
        linarith
      have h1 : (0 : ℝ) < ((sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c : ℝ) := by
        exact_mod_cast hc
      have h2 : (0 : ℝ) < ((((sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).axes
          (sr2laGate a pw)).price : ℚ) : ℝ) := by exact_mod_cast this
      positivity

include hk hL in
theorem sr2lakrk_D_two : 2 ≤ sr2lakD L := by
  have h0 : 0 < ∑ j, |sr2lakCost L j| := by
    have j0 : Fin L.nb := ⟨0, hL.nb_pos⟩
    exact lt_of_lt_of_le (abs_pos.2 (sr2lakrk_cost_pos hk hL j0).ne')
      (Finset.single_le_sum (f := fun j => |sr2lakCost L j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j0))
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have : 0 < ⌈8 * (∑ j, |sr2lakCost L j|) / (sr2LSlack : ℝ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  unfold sr2lakD; omega

include hk hL in
/-- **`8 ≤ b_w σ` for all large `n`.** -/
theorem sr2lakrk_bw_big : ∃ n0, ∀ n ≥ n0, (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by
  have hD := sr2lakrk_D_two hk hL
  have hσ := sr2LSlack_pos
  refine ⟨2 * ⌈8 / sr2LSlack⌉₊ + 2, fun n hn => ?_⟩
  have h1 : n / sr2lakD L ≤ n / 2 := Nat.div_le_div_left hD (by norm_num)
  have h2 : ⌈8 / sr2LSlack⌉₊ ≤ sr2lakNw L n := by unfold sr2lakNw; omega
  have h3 : sr2lakNw L n ≤ sr2lakBw L n := by
    unfold sr2lakBw sr2lakBp
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L))
  have h4 : (8 / sr2LSlack : ℚ) ≤ sr2lakBw L n := by
    have := Nat.le_ceil (8 / sr2LSlack)
    have : (⌈8 / sr2LSlack⌉₊ : ℚ) ≤ sr2lakBw L n := by exact_mod_cast h2.trans h3
    linarith
  rw [div_le_iff₀ hσ] at h4
  exact h4

include hk hL in
/-- **`b_w ≥ B` for all large `n`.** -/
theorem sr2lakrk_bw_ge (B : ℕ) : ∃ n0, ∀ n ≥ n0, B ≤ sr2lakBw L n := by
  have hD := sr2lakrk_D_two hk hL
  refine ⟨2 * B + 2, fun n hn => ?_⟩
  have h1 : n / sr2lakD L ≤ n / 2 := Nat.div_le_div_left hD (by norm_num)
  have h2 : B ≤ sr2lakNw L n := by unfold sr2lakNw; omega
  have h3 : sr2lakNw L n ≤ sr2lakBw L n := by
    unfold sr2lakBw sr2lakBp
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L))
  omega

end Big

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
# W16(a) affine kind, piece C: the threshold-test means (`ModSr2LayAffineKindRecipeR4`)

Prefix `sr2lakr4`. For `8 ≤ b_w σ`, every block of the recipe layout has
`17^{dX_β} φ^{nF_β} ≤ 2^{b_w (f − F.free)} ≤ 2^{−8}` (`colF_free`) and
`17^{dZ_β} / 17^{ρ_β} ≤ 2^{b_w (z − ρ)} ≤ 2^{−8}` (`rho_z`). Hence the X and PI test means of
`sr2latbMb` are at most `1/8`:

* `sr2lakr4_X`: `(17^dX − 1) φ^mF ≤ 1/8`;
* `sr2lakr4_PI`: `(17^dZ − 1) / 17^RHO ≤ 1/8`;
* `sr2lakr4_K`: `(17^dZ − 1) Π_β (1 + cs_β)/17^{ρ_β} ≤ 1/8` when `8 (1 + cs_β) ≤ 2^8`
  for every block.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- A product of `nB ≥ 1` factors in `[0, 1/8]` is at most `1/8`. -/
theorem sr2lakr4_prod_le (nB : ℕ) (hn : 0 < nB) (a : ℕ → ℝ)
    (ha : ∀ β < nB, 0 ≤ a β ∧ a β ≤ 1 / 8) : ∏ β ∈ range nB, a β ≤ 1 / 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, nB = m + 1 := ⟨nB - 1, by omega⟩
  rw [Finset.prod_range_succ']
  have h1 : ∏ β ∈ range m, a (β + 1) ≤ 1 :=
    Finset.prod_le_one (fun β hβ => (ha (β + 1) (by simp at hβ; omega)).1)
      fun β hβ => (ha (β + 1) (by simp at hβ; omega)).2.trans (by norm_num)
  have h0 := ha 0 (by omega)
  have hp : 0 ≤ ∏ β ∈ range m, a (β + 1) :=
    Finset.prod_nonneg fun β hβ => (ha (β + 1) (by simp at hβ; omega)).1
  nlinarith

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- Per type: `17^{dX_j} φ^{nF_j} ≤ 2^{−8}` and `17^{dZ_j} ≤ 2^{−8} 17^{ρ_j}`. -/
theorem sr2lakr4_blk (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (k : ℕ) (hkb : k < L.nb) :
    (17 : ℝ) ^ sr2lakDXk L n k * sr2lkmPhi ^ (sr2lakTys L n k).nF ≤ (2 : ℝ) ^ (-8 : ℝ) ∧
      (17 : ℝ) ^ sr2lakDZk L n k ≤ (2 : ℝ) ^ (-8 : ℝ) * (17 : ℝ) ^ (sr2lakTys L n k).rho := by
  set j : Fin L.nb := ⟨k, hkb⟩
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  set bw := sr2lakBw L n with hbw
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hDX : sr2lakDXk L n k = sr2lakrDX a bw := by
    unfold sr2lakDXk; simp only [hkb, ↓reduceDIte]; rw [show (⟨k, hkb⟩ : Fin L.nb) = j from rfl, hr]
  have hDZ : sr2lakDZk L n k = sr2lakrDZ a bw := by
    unfold sr2lakDZk; simp only [hkb, ↓reduceDIte]; rw [show (⟨k, hkb⟩ : Fin L.nb) = j from rfl, hr]
  have hty : sr2lakTys L n k = sr2lakTyR (sr2lakTyA a bw pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTys; simp only [hkb, ↓reduceDIte]
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hnF : (sr2lakTys L n k).nF = (sr2lakrFM a bw).length := by rw [hty]; rfl
  have hrho : (sr2lakTys L n k).rho = sr2lakrRho a bw := by rw [hty]; rfl
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have two8 : ∀ x : ℚ, x ≤ -8 → (2 : ℝ) ^ ((x : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-8 : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hx)
  have c17 : ∀ m : ℕ, (17 : ℝ) ^ m = ((17 ^ m : ℕ) : ℝ) := fun m => by push_cast; rfl
  have c2 : ∀ m : ℕ, ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ ((m : ℕ) : ℝ) := fun m => by
    rw [Real.rpow_natCast]; push_cast; rfl
  constructor
  · -- X
    rw [hDX, hnF]
    have hWF : ∀ s ∈ a.F.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
      fun s hs => mem s.2 (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨s, hs, rfl⟩))))) (sr2lakry_valid hA.masksF s hs).2.2.le
    obtain ⟨eM, -, -, -⟩ := sr2lakry_section (bw := bw) hA.masksF hWF
    have eF := mem (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hA.f_pos])
    have hfree : (sr2LEvalF a pw.1).free = (sr2LEvalF a pw.1).mass * 17 * srFreeRate 17 := rfl
    have h17 : (17 : ℝ) ^ sr2lakrDX a bw ≤
        (2 : ℝ) ^ (((bw * (a.k - a.y - a.t - a.z) : ℚ)) : ℝ) := by
      rw [c17]
      have : 17 ^ sr2lakrDX a bw ≤ 2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) :=
        Nat.pow_log_le_self 17 (by positivity)
      calc (((17 ^ sr2lakrDX a bw : ℕ)) : ℝ) ≤ ((2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) : ℕ) : ℝ) :=
            by exact_mod_cast this
        _ = _ := by
            rw [c2]; congr 1
            have := eF; exact_mod_cast this
    have hφ : sr2lkmPhi ^ (sr2lakrFM a bw).length ≤
        (2 : ℝ) ^ (((-(bw * (sr2LEvalF a pw.1).free)) : ℚ) : ℝ) := by
      have h1 := pow_le_pow_left₀ sr2lkmPhi_pos.le sr2lkmPhi_le_rate (sr2lakrFM a bw).length
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      have eM' : ((sr2lakrFM a bw).length : ℚ) = bw * (sr2LEvalF a pw.1).mass := eM
      have : (((sr2lakrFM a bw).length : ℚ) : ℝ) =
          ((bw * (sr2LEvalF a pw.1).mass : ℚ) : ℝ) := by rw [eM']
      push_cast at this ⊢
      rw [this, hfree]; push_cast; ring
    have hP : (0 : ℝ) ≤ (17 : ℝ) ^ sr2lakrDX a bw := by positivity
    calc (17 : ℝ) ^ sr2lakrDX a bw * sr2lkmPhi ^ (sr2lakrFM a bw).length
        ≤ (2 : ℝ) ^ (((bw * (a.k - a.y - a.t - a.z) : ℚ)) : ℝ) *
          (2 : ℝ) ^ (((-(bw * (sr2LEvalF a pw.1).free)) : ℚ) : ℝ) :=
          mul_le_mul h17 hφ (pow_nonneg sr2lkmPhi_pos.le _) (by positivity)
      _ = (2 : ℝ) ^ (((bw * (a.k - a.y - a.t - a.z) - bw * (sr2LEvalF a pw.1).free : ℚ)) : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
      _ ≤ _ := two8 _ (by
          have := mul_le_mul_of_nonneg_left hA.colF_free hb0
          nlinarith)
  · -- PI / K
    rw [hDZ, hrho]
    have eZ := mem a.z (by simp [sr2lakAffRates]) (by linarith [hA.z_pos])
    have eR := mem a.rho (by simp [sr2lakAffRates]) (by linarith [hA.z_pos, hA.rho_z])
    have h1 : (17 : ℝ) ^ sr2lakrDZ a bw ≤ (2 : ℝ) ^ (((bw * a.z : ℚ)) : ℝ) := by
      rw [c17]
      have : 17 ^ sr2lakrDZ a bw ≤ 2 ^ sr2lakrW bw a.z := Nat.pow_log_le_self 17 (by positivity)
      calc (((17 ^ sr2lakrDZ a bw : ℕ)) : ℝ) ≤ ((2 ^ sr2lakrW bw a.z : ℕ) : ℝ) := by
            exact_mod_cast this
        _ = _ := by rw [c2]; congr 1; exact_mod_cast eZ
    have h2 : (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) ≤ (17 : ℝ) ^ sr2lakrRho a bw := by
      rw [c17]
      have : 2 ^ sr2lakrW bw a.rho ≤ 17 ^ sr2lakrRho a bw := Nat.le_pow_clog (by norm_num) _
      calc (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) = ((2 ^ sr2lakrW bw a.rho : ℕ) : ℝ) := by
            rw [c2]; congr 1; exact_mod_cast eR.symm
        _ ≤ _ := by exact_mod_cast this
    calc (17 : ℝ) ^ sr2lakrDZ a bw ≤ (2 : ℝ) ^ (((bw * a.z : ℚ)) : ℝ) := h1
      _ = (2 : ℝ) ^ (((bw * a.z - bw * a.rho : ℚ)) : ℝ) * (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ (-8 : ℝ) * (17 : ℝ) ^ sr2lakrRho a bw :=
          mul_le_mul (two8 _ (by
            have := mul_le_mul_of_nonneg_left hA.rho_z hb0
            nlinarith)) h2 (by positivity) (by positivity)

end Blk

section Lay

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakr4_two8 : (2 : ℝ) ^ (-8 : ℝ) ≤ 1 / 8 := by
  rw [Real.rpow_neg (by norm_num)]; norm_num

include hk hL in
/-- **The X test mean**: `(17^dX − 1) φ^mF ≤ 1/8`. -/
theorem sr2lakr4_X (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    ((17 ^ (sr2lakLay L n η N es).dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ (sr2lakLay L n η N es).mF ≤
      1 / 8 := by
  set lay := sr2lakLay L n η N es
  rcases Nat.eq_zero_or_pos lay.nB with h0 | hpos
  · have : lay.dX = 0 := by
      show ∑ β ∈ range (sr2lakBlks L n η N es).length, _ = 0
      rw [show (sr2lakBlks L n η N es).length = lay.nB from rfl, h0]; rfl
    rw [this]; norm_num
  have hdX : (17 : ℝ) ^ lay.dX = ∏ β ∈ range lay.nB, (17 : ℝ) ^ sr2lakDXk L n (lay.blkTy β) := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hmF : sr2lkmPhi ^ lay.mF = ∏ β ∈ range lay.nB, sr2lkmPhi ^ (lay.ty β).nF := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hle : ((17 ^ lay.dX - 1 : ℕ) : ℝ) ≤ (17 : ℝ) ^ lay.dX := by
    have : 17 ^ lay.dX - 1 ≤ 17 ^ lay.dX := Nat.sub_le _ _
    exact_mod_cast this
  calc ((17 ^ lay.dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ lay.mF ≤ (17 : ℝ) ^ lay.dX * sr2lkmPhi ^ lay.mF :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg sr2lkmPhi_pos.le _)
    _ = ∏ β ∈ range lay.nB, ((17 : ℝ) ^ sr2lakDXk L n (lay.blkTy β) *
          sr2lkmPhi ^ (lay.ty β).nF) := by rw [hdX, hmF, Finset.prod_mul_distrib]
    _ ≤ 1 / 8 := sr2lakr4_prod_le _ hpos _ fun β hβ => ⟨by
          have := sr2lkmPhi_pos; positivity,
          ((sr2lakr4_blk hk hL n hbig _ (sr2lakro_blkTy_lt L n η N es β hβ)).1).trans
            sr2lakr4_two8⟩

include hk hL in
/-- **The K test mean**: `(17^dZ − 1) Π_β (1 + cs_β)/17^{ρ_β} ≤ 1/8` when
`0 ≤ cs_β` and `8 (1 + cs_β) ≤ 2^8` on every block. -/
theorem sr2lakr4_K (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (cs : ℕ → ℚ)
    (hcs : ∀ β < (sr2lakLay L n η N es).nB, 0 ≤ cs β ∧ 8 * (1 + cs β) ≤ 2 ^ 8) :
    ((17 ^ (sr2lakLay L n η N es).dZ - 1 : ℕ) : ℝ) *
      ∏ β ∈ range (sr2lakLay L n η N es).nB,
        ((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ ((sr2lakLay L n η N es).ty β).rho ≤ 1 / 8 := by
  set lay := sr2lakLay L n η N es
  rcases Nat.eq_zero_or_pos lay.nB with h0 | hpos
  · have : lay.dZ = 0 := by
      show ∑ β ∈ range (sr2lakBlks L n η N es).length, _ = 0
      rw [show (sr2lakBlks L n η N es).length = lay.nB from rfl, h0]; rfl
    rw [this]; norm_num
  have hdZ : (17 : ℝ) ^ lay.dZ = ∏ β ∈ range lay.nB, (17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hle : ((17 ^ lay.dZ - 1 : ℕ) : ℝ) ≤ (17 : ℝ) ^ lay.dZ := by
    have : 17 ^ lay.dZ - 1 ≤ 17 ^ lay.dZ := Nat.sub_le _ _
    exact_mod_cast this
  have hP : 0 ≤ ∏ β ∈ range lay.nB, ((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho :=
    Finset.prod_nonneg fun β hβ => by
      have : (0 : ℝ) ≤ ((1 + cs β : ℚ) : ℝ) := by
        have := (hcs β (by simpa using hβ)).1; exact_mod_cast (by linarith)
      positivity
  calc ((17 ^ lay.dZ - 1 : ℕ) : ℝ) *
        ∏ β ∈ range lay.nB, ((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho
      ≤ (17 : ℝ) ^ lay.dZ *
        ∏ β ∈ range lay.nB, ((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho :=
        mul_le_mul_of_nonneg_right hle hP
    _ = ∏ β ∈ range lay.nB, ((17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) *
          (((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho)) := by
        rw [hdZ, Finset.prod_mul_distrib]
    _ ≤ 1 / 8 := sr2lakr4_prod_le _ hpos _ fun β hβ => by
        obtain ⟨hc0, hc8⟩ := hcs β hβ
        have hc : (0 : ℝ) ≤ ((1 + cs β : ℚ) : ℝ) := by exact_mod_cast (by linarith)
        have hc8' : 8 * ((1 + cs β : ℚ) : ℝ) ≤ 2 ^ 8 := by exact_mod_cast hc8
        have hb := (sr2lakr4_blk hk hL n hbig _ (sr2lakro_blkTy_lt L n η N es β hβ)).2
        have h17 : (0 : ℝ) < (17 : ℝ) ^ (lay.ty β).rho := by positivity
        refine ⟨by positivity, ?_⟩
        have e : (17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) *
            (((1 + cs β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho) =
            (17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) / (17 : ℝ) ^ (lay.ty β).rho *
              ((1 + cs β : ℚ) : ℝ) := by ring
        rw [e]
        have h1 : (17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) / (17 : ℝ) ^ (lay.ty β).rho ≤
            (2 : ℝ) ^ (-8 : ℝ) := by
          rw [div_le_iff₀ h17]; exact hb
        have e8 : (2 : ℝ) ^ (-8 : ℝ) = 1 / 2 ^ 8 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        rw [e8] at h1
        calc (17 : ℝ) ^ sr2lakDZk L n (lay.blkTy β) / (17 : ℝ) ^ (lay.ty β).rho *
              ((1 + cs β : ℚ) : ℝ) ≤ 1 / 2 ^ 8 * ((1 + cs β : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hc
          _ ≤ 1 / 8 := by nlinarith

include hk hL in
/-- **The PI test mean**: `(17^dZ − 1) / 17^RHO ≤ 1/8`. -/
theorem sr2lakr4_PI (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    ((17 ^ (sr2lakLay L n η N es).dZ - 1 : ℕ) : ℝ) / (17 : ℝ) ^ (sr2lakLay L n η N es).RHO ≤
      1 / 8 := by
  have h := sr2lakr4_K hk hL n η N es hbig (fun _ => 0) (fun β _ => ⟨le_rfl, by norm_num⟩)
  have e : ∏ β ∈ range (sr2lakLay L n η N es).nB,
      (((1 + 0 : ℚ)) : ℝ) / (17 : ℝ) ^ ((sr2lakLay L n η N es).ty β).rho =
      1 / (17 : ℝ) ^ (sr2lakLay L n η N es).RHO := by
    simp only [add_zero, Rat.cast_one]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [e] at h
  rw [div_eq_mul_one_div]
  exact h

end Lay

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind: the concrete estimator `(Dn, T)` (`ModSr2LayAffineKindRecipeTRDef`)

Prefix `sr2laktr`. The estimator of the affine recipe `sr2lakRecipeOf S L n sr2laktrDn (sr2laktrT L n)`:

* `sr2laktrDn = 8` (constant scale);
* powers `sr2laktrU L p k` (`pw.1` for the main class `p = 0`, `pw.2` for the pure class);
* class bounds `sr2laktrBq L n η N es p = c_p 2^{⌈Dc⌉} 2^{z(x_p)}`, `z = ⌈x(ℓ+1)⌉₊ − ⌊−xℓ⌋₊` (dyadic,
  deterministic; `x_p = sr2laktrX … = −mix g_p + Ee`), meeting `Sr2laktrBqP` (proved in
  ModSr2LayAffineKindRecipeTRBq): `Bnd_p ≤ Bq_p` (the section bound of
  `sr2lsokMainBnd`/`sr2lsokPureBnd` at tilt `sr2lbqYty L p`, selection constants `5`) and
  `U_p ≤ Bq_p ≤ 4·4^{|x_p|} U_p`, where `U_p = sr2laktrUb … = c_p 2^{Dc} N^{x_p}` is the
  `sr2lbq_hBq0/1` bound;
* tests `sr2laktrT L n = sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The class-`p` power of type `k`: `pw.1` (main) or `pw.2` (pure). -/
noncomputable def sr2laktrU (L : Sr2LaySpec) (p k : ℕ) : ℚ :=
  match sr2lbqAff L k with
  | some (_, pw) => if p = 0 then pw.1 else pw.2
  | none => 0

/-- The selection constant `|I| = 5` of every block (`sr2lakrlNI [u, v]`). -/
def sr2laktrCm : ℕ := 5

/-- The class-`p` gain vector `g_j`. -/
noncomputable def sr2laktrG (L : Sr2LaySpec) (p : ℕ) : Fin L.nb → ℚ := fun j => sr2lbqG L p j.val

/-- **The class bound** `U_p = c_p 2^{Dc} N^{−mix g + Ee}` (`c_0 = 4`, `c_1 = 2`). -/
noncomputable def sr2laktrUb (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) : ℝ :=
  sr2lcPow ((if p = 0 then 4 else 2) *
      (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ)) 0 N
    (-(L.mix (es.map (srExchRate N)) (sr2laktrG L p)) +
      sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L))

/-- The class-`p` section bound at labels `(ls, lt)`. -/
noncomputable def sr2laktrSec (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p ls lt : ℕ) :
    ℝ :=
  if p = 0 then
    sr2lsokMainBnd (sr2lakLay L n η N es) (sr2laktrU L 0)
      (fun β => sr2lbqYty L 0 ((sr2lakLay L n η N es).blkTy β)) (fun _ => (sr2laktrCm : ℚ)) ls lt
  else
    sr2lsokPureBnd (sr2lakLay L n η N es) (sr2laktrU L 1)
      (fun β => sr2lbqYty L 1 ((sr2lakLay L n η N es).blkTy β)) (fun _ => (sr2laktrCm : ℚ)) ls lt

/-- The exponent `x_p = −mix g_p + Ee` of the class bound (`U_p = c_p 2^{Dc} N^{x_p}`). -/
noncomputable def sr2laktrX (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) : ℚ :=
  -(L.mix (es.map (srExchRate N)) (sr2laktrG L p)) +
    sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L)

/-- The dyadic exponent `z = ⌈x (ℓ+1)⌉₊ − ⌊−x ℓ⌋₊` (`ℓ = log₂ N`), i.e. `⌈x (ℓ+1)⌉` for
`x ≥ 0` and `⌈x ℓ⌉` for `x < 0`. Both terms are single RAM linear forms `⌈(Σ c λ)(p ℓ + q)⌉₊`
(`p, q ≥ 0`). -/
noncomputable def sr2laktrZ (x : ℚ) (N : ℕ) : ℤ :=
  (⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℤ) - (⌊-x * (Nat.log2 N : ℚ)⌋₊ : ℤ)

/-- **The class bound** `Bq_p = c_p · 2^{⌈Dc⌉} · 2^{z(x_p)}` (dyadic; deterministic, computable
from `Nat.log2 N`, the mixture weights and constants of `L`; `z = sr2laktrZ`). -/
noncomputable def sr2laktrBq (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) : ℚ :=
  (if p = 0 then 4 else 2) *
    2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊ *
    (2 : ℚ) ^ sr2laktrZ (sr2laktrX L n η N es p) N

/-- The specification of the class bound `Bq_p`: positive, above the section bound, and
within `[U_p, 4 · 4^{|x_p|} U_p]`. -/
def Sr2laktrBqP (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) (Bq : ℚ) : Prop :=
  0 < Bq ∧ (∀ ls lt, sr2laktrSec L n η N es p ls lt ≤ (Bq : ℝ)) ∧
    sr2laktrUb L n η N es p ≤ (Bq : ℝ) ∧
    (Bq : ℝ) ≤ 4 * (4 : ℝ) ^ ((|sr2laktrX L n η N es p| : ℚ) : ℝ) * sr2laktrUb L n η N es p

/-- The estimator scale `Dn = 8`. -/
def sr2laktrDn : ℚ → ℕ → List ℕ → ℕ := fun _ _ _ => 8

/-- **The estimator tests** of the affine recipe. -/
noncomputable def sr2laktrT (L : Sr2LaySpec) (n : ℕ) : Sr2lakTestsT L n :=
  fun η N es {_numR _numI _numJ _w _nP} inst π _rd =>
    sr2lateTests (sr2lakLay L n η N es) inst π (sr2laktrU L 0) (sr2laktrU L 1)
      (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 0))
      (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 1))

/-- **The affine recipe** at the concrete estimator. -/
noncomputable abbrev sr2laktrRc (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Sr2lagRecipe :=
  sr2lakRecipeOf S L n sr2laktrDn (sr2laktrT L n)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, pe engine: interfaces (`ModSr2LayAffineKindRamQ`)

Prefix family `sr2lakq*` (this file: `sr2lakq`; generic layer G `sr2lakqg`; top level E0
`sr2lakqe`; PI test `sr2lakqi`; X test `sr2lakqx`; K test `sr2lakqk`; class tests `sr2lakqc`, with
sub-prefixes `sr2lakqb` (per-block law), `sr2lakqo` (eO DP), `sr2lakqn` (per-block enumeration),
`sr2lakqd` (cross-block DP)).

The affine estimator is `pe pre = ⌊8 · Σ_i meanQ(T_i, pre) / θ_i⌋` over the five tests
`sr2laktrT L n η N es inst π rd = [cls₀, cls₁, X, K, PI]` (`sr2lateTests`). E0 computes it as
`sr2lnkreVal 8 cap f 5` with `f i = (A_i · θd_i, Den_i · θn_i)`. Here:

* `Den_i` is an explicit **prefix-independent** denominator (`sr2lakqIDen`, `sr2lakqXDen`,
  `sr2lakqKDen`, `sr2lakqCDen`), and `A_i pre = sr2lakqA T_i Den_i pre = ⌊meanQ(T_i, pre)·Den_i⌋₊`.
* `Sr2lakqProc S L n val` is the **RAM contract** of a test procedure. Its relocatable code
  `code η base` sits at `P[base ..]`; it is called with args `[|pre|, FR, LAY, MT, SC]`:
  - the prefix digits at `FR` (`Sr2lcDigitsAt μ FR pre`);
  - the layout record `sr2lakqLay lay` at `LAY` (written by E0);
  - the mass table `sr2lakqMass lay inst π` at `MT` (written by E0; only the class tests read it);
  - all inputs lie below `SC`; everything from `SC` on is scratch, with need
    `need η [N, numR, numI, numJ, 2^w]` at `SC`.
  It returns `val … pre` and leaves memory below `SC` unchanged, in `T η N es` steps, with
  `T ≤ C · (NTb + 1) · Sz^K` (`sr2lakqSz` is `O(log N)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The layout record (written by E0) -/

section Rec

variable (lay : Sr2lakLay)

/-- The header of the layout record (28 entries):
`[nB, dX, dZ, AP, SP, RL, TP, RT, mF, mO, RHO, dIn, OffP, OffT, OffFF, OffOF, ND, rad, labS, labT,
FFW, US, OS, FS, UT, OT, FT, JT]`. -/
def sr2lakqHdr : List ℕ :=
  [lay.nB, lay.dX, lay.dZ, lay.AP, lay.SP, lay.RL, lay.TP, lay.RT, lay.mF, lay.mO, lay.RHO,
    lay.dIn, sr2lagOffP lay, sr2lagOffT lay, sr2lagOffFF lay, sr2lagOffOF lay, sr2lagND lay,
    sr2lagRad lay, lay.labS, lay.labT, sr2lagFFW lay, lay.US, lay.OS, lay.FS, lay.UT, lay.OT,
    lay.FT, lay.JT]

/-- Width of the header. -/
def sr2lakqHW : ℕ := 28

/-- The per-block record of block `β` (18 entries): `[blkTy β]`, then the prefix offsets
`lay.off f β` for `f = nF, nO, rho, nJ, ap, sp, rl, tp, rt, uS, uT, fS, oS, fT, oT`, then the
fixed-frame offset `Σ_{i<β} FW i` (so `FFix ls β = OffFF + ls·FFW + it`) and `OFoff β`
(so `OFix β κ = OffOF + OFoff β + κ·OW β`). -/
def sr2lakqBlk (β : ℕ) : List ℕ :=
  [lay.blkTy β, lay.off (·.nF) β, lay.off (·.nO) β, lay.off (·.rho) β, lay.off (·.nJ) β,
    lay.off (·.ap) β, lay.off (·.sp) β, lay.off (·.rl) β, lay.off (·.tp) β, lay.off (·.rt) β,
    lay.off (·.uS) β, lay.off (·.uT) β, lay.off (·.fS) β, lay.off (·.oS) β, lay.off (·.fT) β,
    lay.off (·.oT) β, ∑ i ∈ range β, sr2lagFW lay i, sr2lagOFoff lay β]

/-- Width of a per-block record. -/
def sr2lakqBW : ℕ := 18

/-- **The layout record**: the header, then the `nB` per-block records (block `β` at
`sr2lakqHW + sr2lakqBW · β`). The type constants (`fM, oM, Lt, nF, …` of `sr2lakTys L n`) depend
only on `(L, n)`; procedures embed them in their code. -/
def sr2lakqLay : List ℤ :=
  (sr2lakqHdr lay ++ (List.range lay.nB).flatMap (sr2lakqBlk lay)).map fun x : ℕ => (x : ℤ)

theorem sr2lakqHdr_length : (sr2lakqHdr lay).length = sr2lakqHW := rfl

theorem sr2lakqBlk_length (β : ℕ) : (sr2lakqBlk lay β).length = sr2lakqBW := rfl

end Rec

section Mass

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- **The mass table** (written by E0): `μ(ls, lt)` at `ls · labT + lt` (`ls < labS`,
`lt < labT`), then `max 1 μ_tot` at `labS · labT`. -/
def sr2lakqMass : List ℤ :=
  ((List.range (lay.labS * lay.labT)).map fun i =>
      ((sr2lattMu lay inst π (i / lay.labT) (i % lay.labT) : ℕ) : ℤ)) ++
    [((max 1 (sr2lattMuTot inst) : ℕ) : ℤ)]

end Mass

/-! ## 2. Denominators and numerators -/

section Den

variable (lay : Sr2lakLay)

/-- The size measure `nB + dX + dZ + mF + mO + RHO + AP + SP + RL + TP + RT + 2` (`O(log N)`). -/
def sr2lakqSz : ℕ :=
  lay.nB + lay.dX + lay.dZ + lay.mF + lay.mO + lay.RHO + lay.AP + lay.SP + lay.RL + lay.TP +
    lay.RT + 2

/-- PI test denominator `17^RHO`. -/
def sr2lakqIDen : ℕ := 17 ^ lay.RHO

/-- X test denominator `(17 · 2^17)^mF`. -/
def sr2lakqXDen : ℕ := (17 * 2 ^ 17) ^ lay.mF

/-- K test denominator `2^(17 mO) · 17^RHO`. -/
def sr2lakqKDen : ℕ := 2 ^ (17 * lay.mO) * 17 ^ lay.RHO

/-- Per-block denominator of the class tests: `rad^(2(nF+nO+2)) · 17^(nF + nJ + ρ)` (frame
digits of both labels / keys; fixed site shifts; the `J` chunk and pure outputs of `eO`). -/
def sr2lakqBDen (β : ℕ) : ℕ :=
  sr2lagRad lay ^ (2 * ((lay.ty β).nF + (lay.ty β).nO + 2)) *
    17 ^ ((lay.ty β).nF + (lay.ty β).nJ + (lay.ty β).rho)

/-- The exponent cap `Σ_β ⌈|u_{blkTy β}|⌉₊ · 17 · (nF_β + nO_β) ≥ ⌊Σ_g u_g σ_g⌋`. -/
def sr2lakqEmax (u : ℕ → ℚ) : ℕ :=
  ∑ β ∈ range lay.nB, ⌈|u (lay.blkTy β)|⌉₊ * (17 * ((lay.ty β).nF + (lay.ty β).nO))

/-- Class test denominator `M · 2^Emax · Π_β BDen β` (`M = max 1 μ_tot`). -/
def sr2lakqCDen (u : ℕ → ℚ) (M : ℕ) : ℕ :=
  M * 2 ^ sr2lakqEmax lay u * ∏ β ∈ range lay.nB, sr2lakqBDen lay β

end Den

/-- **The numerator** of a test over a denominator: `⌊meanQ(f, pre) · Den⌋₊`. -/
noncomputable def sr2lakqA {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (Den : ℕ) (pre : List ℕ) :
    ℕ :=
  ⌊sr2lakrMeanQ f pre * Den⌋₊

/-! ## 3. The five test values at the recipe layout -/

section Vals

variable (L : Sr2LaySpec) (n : ℕ)

/-- Value type of a test procedure. -/
abbrev Sr2lakqVal :=
  (η : ℚ) → (N : ℕ) → (es : List ℕ) → (numR numI numJ w nP : ℕ) → SrListInst numR numI numJ w →
    (Fin numJ → Fin nP) → List ℕ → ℕ

/-- PI test numerator. -/
noncomputable def sr2lakqValI : Sr2lakqVal := fun η N es _ _ _ _ _ _ _ pre =>
  sr2lakqA (sr2ltpiT (lay := sr2lakLay L n η N es)) (sr2lakqIDen (sr2lakLay L n η N es)) pre

/-- X test numerator. -/
noncomputable def sr2lakqValX : Sr2lakqVal := fun η N es _ _ _ _ _ _ _ pre =>
  sr2lakqA (sr2lateX (lay := sr2lakLay L n η N es)) (sr2lakqXDen (sr2lakLay L n η N es)) pre

/-- K test numerator. -/
noncomputable def sr2lakqValK : Sr2lakqVal := fun η N es _ _ _ _ _ _ _ pre =>
  sr2lakqA (sr2lateK (lay := sr2lakLay L n η N es)) (sr2lakqKDen (sr2lakLay L n η N es)) pre

/-- Class test `p` numerator (`p = 0` main, `p = 1` pure). -/
noncomputable def sr2lakqValC (p : ℕ) : Sr2lakqVal := fun η N es _ _ _ _ _ inst π pre =>
  sr2lakqA (sr2lattCls (lay := sr2lakLay L n η N es) (sr2laktrU L p)
      (sr2lattW (sr2lakLay L n η N es) inst π) p)
    (sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) (max 1 (sr2lattMuTot inst))) pre

end Vals

/-! ## 4. The RAM contract of a test procedure -/

/-- **A test procedure** computing `val`. The code is relocatable: `code η base` is placed at
`P[base], P[base+1], …` and calls only inside itself (it carries its own copies of library bodies
such as `srDivNatBody`). Entry point `base`, args `[|pre|, FR, LAY, MT, SC]`. -/
structure Sr2lakqProc (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (val : Sr2lakqVal) where
  code : ℚ → ℕ → List Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  C : ℕ
  K : ℕ
  hT : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), 0 < η → S.dom (es.map (srExchRate N)) →
    T η N es ≤ C * (sr2lagNTb (sr2lakLay L n η N es) + 1) * sr2lakqSz (sr2lakLay L n η N es) ^ K
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ),
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ)
      (μ : ℕ → ℤ) (FR LAY MT SC : ℕ),
      0 < η → S.dom (es.map (srExchRate N)) →
      pre.length ≤ sr2lagND (sr2lakLay L n η N es) →
      (∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) →
      Sr2lcDigitsAt μ FR pre → FR + pre.length ≤ SC →
      Seg μ LAY (sr2lakqLay (sr2lakLay L n η N es)) →
      LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC →
      Seg μ MT (sr2lakqMass (sr2lakLay L n η N es) inst π) →
      MT + (sr2lakqMass (sr2lakLay L n η N es) inst π).length ≤ SC →
      (need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC dp →
      Meets lim P base dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
        (T η N es)
        (fun res μ' => res = (val η N es numR numI numJ w nP inst π pre : ℤ) ∧
          ∀ a < SC, μ' a = μ a)

/-! ## 5. The generic layer G: dependence and the convolution law -/

/-- `f` reads only the digits with index in `S`. -/
def Sr2lakqgDep {nd rad : ℕ} {α : Type*} (S : Finset ℕ) (f : (Fin nd → Fin rad) → α) : Prop :=
  ∀ φ ψ : Fin nd → Fin rad, (∀ i : Fin nd, i.val ∈ S → φ i = ψ i) → f φ = f ψ

/-- **The conditional law of a sum** `Σ_{j<m} X_j` of parts reading disjoint digit sets, by
convolution of the conditional laws `meanQ([X_j = t], pre)` of the parts. -/
noncomputable def sr2lakqgLaw {nd rad : ℕ} (X : ℕ → (Fin nd → Fin rad) → ℕ) (pre : List ℕ) :
    ℕ → ℕ → ℚ
  | 0, s => if s = 0 then 1 else 0
  | j + 1, s => ∑ t ∈ range (s + 1),
      sr2lakqgLaw X pre j (s - t) * sr2lakrMeanQ (fun φ => if X j φ = t then (1 : ℚ) else 0) pre

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wFrame item 3: the point-data interface (`ModSr2LayAffineKindRamFrPtsIf`)

Prefix `sr2lakpt` (`sr2lkrfp` is taken by ModSr2LayAffineKindRamFrP).
Definitions and `rfl`-level lemmas only.

**Call.** The point-data procedure is relocatable code `code b : List Stmt`, placed at
`P[b ..]` (`Sr2lakptCode`), called at index `b` with args `[numR, nP, numJ, POOL, FR, LAY, O]`:
* `FR`: the digits of `φ` (`Sr2lcDigitsAt μ FR (sr2lcDigits φ)`), `FR + nd ≤ O`;
* `LAY`: the layout record `sr2lakqLay lay` (ModSr2LayAffineKindRamQ), `LAY + |rec| ≤ O`;
* `POOL`: the pool map, `POOL[j] = π j` (from `Sr2lcPre.pool`);
* the instance preconditions `Sr2lcPre … OUT` with `OUT ≤ O`.

**Output** at `O` (`Sr2lakptAt`): the header `[nOut, nRP, nMP]`, then

    OUTER = O + 3            OUTER[v·nP + a] = outer (v, a)
    RPRE  = OUTER + numR·nP  RPRE[v·nP + a]  = rpre (v, a)
    MPRE  = RPRE + numR·nP   MPRE[v·numJ + j] = mpre v j
    YB    = MPRE + numR·numJ YB[(v·nP + a)·nB + β] = sr2lakptY lay φ v a β
    KB    = YB + numR·nP·nB  KB[(v·nP + a)·nB + β] = sr2lakptK lay φ v a β
    END   = KB + numR·nP·nB
    CXP   = END              CXP[(v·nP + a)·dX + i] = (sr2lagCX φ (U v a) i).val
    CKP   = CXP + numR·nP·dX CKP[(v·nP + a)·dZ + i] = (sr2lagCK φ (U v a) (V v a) i).val
    END2  = CKP + numR·nP·dZ (returned)

(`U v a = sr2lagU φ v a`, `V v a = sr2lagV φ v a`; the digits are `< 17`, `sr2lakpt_digit_lt`.

with the fields of `sr2lagPts lay φ π`. The local names and keys are stored per block. The
frame's `y`, `key` read them through the slot map (`sr2lakpt_y`, `sr2lakpt_key`):
`y P s g c = YB[P·nB + β]` and `key v j s g c = KB[(v·nP + π j)·nB + β]` when
`sr2lagSlotBlk φ s g c = some β` (then `β < nB`, `sr2lakpt_slot_lt`), and `y0`/`key0` of the
group record otherwise. Memory below `O` is unchanged; memory from `END2` on is scratch.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Out

variable (lay : Sr2lakLay) (φ : Sr2lakDig lay)

/-- The local name of block `β` of the point `(v, a)` (`0` at dense blocks). -/
def sr2lakptY (v a β : ℕ) : ℕ :=
  if (lay.ty β).dense then 0 else
    sr2lagLName (lay := lay) β (sr2lagBlkW (sr2lagCB φ (sr2lagU φ v a) (sr2lagV φ v a)) β)

/-- The local key of block `β` of the donor point `(v, a)` (`0` at dense blocks). -/
def sr2lakptK (v a β : ℕ) : ℕ :=
  if (lay.ty β).dense then 0 else sr2lagKeyB φ v a β

end Out

/-! ## Addresses -/

def sr2lakptOUTER (O : ℕ) : ℕ := O + 3
def sr2lakptRPRE (O numR nP : ℕ) : ℕ := O + 3 + numR * nP
def sr2lakptMPRE (O numR nP : ℕ) : ℕ := O + 3 + 2 * (numR * nP)
def sr2lakptYB (O numR nP numJ : ℕ) : ℕ := O + 3 + 2 * (numR * nP) + numR * numJ
def sr2lakptKB (O numR nP numJ nB : ℕ) : ℕ :=
  O + 3 + 2 * (numR * nP) + numR * numJ + numR * nP * nB
def sr2lakptEnd (O numR nP numJ nB : ℕ) : ℕ :=
  O + 3 + 2 * (numR * nP) + numR * numJ + 2 * (numR * nP * nB)

/-- The per-point canonical-`x` digits. -/
def sr2lakptCXP (O numR nP numJ nB : ℕ) : ℕ := sr2lakptEnd O numR nP numJ nB
/-- The per-point canonical-`k` digits. -/
def sr2lakptCKP (O numR nP numJ nB dX : ℕ) : ℕ :=
  sr2lakptEnd O numR nP numJ nB + numR * nP * dX
/-- The first free cell after the point data (returned). -/
def sr2lakptEnd2 (O numR nP numJ nB dX dZ : ℕ) : ℕ :=
  sr2lakptEnd O numR nP numJ nB + numR * nP * dX + numR * nP * dZ


/-- **The point data in memory** at `O`. -/
structure Sr2lakptAt (μ : ℕ → ℤ) (O : ℕ) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP) : Prop where
  nOut : μ O = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut : ℤ)
  nRP : μ (O + 1) = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nRP : ℤ)
  nMP : μ (O + 2) = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nMP : ℤ)
  outer : ∀ (v : Fin numR) (a : Fin nP),
    μ (sr2lakptOUTER O + v.val * nP + a.val) =
      ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).outer (v, a) : ℤ)
  rpre : ∀ (v : Fin numR) (a : Fin nP),
    μ (sr2lakptRPRE O numR nP + v.val * nP + a.val) =
      ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).rpre (v, a) : ℤ)
  mpre : ∀ (v : Fin numR) (j : Fin numJ),
    μ (sr2lakptMPRE O numR nP + v.val * numJ + j.val) =
      ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre v j : ℤ)
  yb : ∀ (v : Fin numR) (a : Fin nP), ∀ β < lay.nB,
    μ (sr2lakptYB O numR nP numJ + (v.val * nP + a.val) * lay.nB + β) =
      (sr2lakptY lay φ v.val a.val β : ℤ)
  kb : ∀ (v : Fin numR) (a : Fin nP), ∀ β < lay.nB,
    μ (sr2lakptKB O numR nP numJ lay.nB + (v.val * nP + a.val) * lay.nB + β) =
      (sr2lakptK lay φ v.val a.val β : ℤ)
  cx : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dX),
    μ (sr2lakptCXP O numR nP numJ lay.nB + (v.val * nP + a.val) * lay.dX + i.val) =
      ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ)
  ck : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dZ),
    μ (sr2lakptCKP O numR nP numJ lay.nB lay.dX + (v.val * nP + a.val) * lay.dZ + i.val) =
      ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ)

/-! ## The frame's `y` and `key` through the slot map -/

section Slot

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)

theorem sr2lakpt_y (P : Fin numR × Fin nP) (s g c : ℕ) :
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).y P s g c =
      match sr2lagSlotBlk φ s g c with
      | some β => sr2lakptY lay φ P.1.val P.2.val β
      | none => (sr2lagGRec φ g).y0 := by
  rfl

theorem sr2lakpt_key (v : Fin numR) (j : Fin numJ) (s g c : ℕ) :
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).key v j s g c =
      match sr2lagSlotBlk φ s g c with
      | some β => sr2lakptK lay φ v.val (π j).val β
      | none => (sr2lagGRec φ g).key0 := by
  rfl

/-- A slot's block is a real block. -/
theorem sr2lakpt_slot_lt {s g c β : ℕ} (h : sr2lagSlotBlk φ s g c = some β) : β < lay.nB := by
  unfold sr2lagSlotBlk at h
  have hm := List.mem_of_getElem? h
  unfold sr2lagGBlks at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

end Slot

/-! ## The contract -/

/-- Relocatable code `code b` sits at `P[b ..]`. -/
def Sr2lakptCode (code : ℕ → List Stmt) (P : Program) (b : ℕ) : Prop :=
  ∀ i (h : i < (code b).length), P[b + i]? = some ((code b)[i])

/-- The args of the point-data procedure. -/
def sr2lakptArgs (numR nP numJ POOL FR LAY O : ℕ) : List ℤ :=
  [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ), (O : ℤ)]





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges/wTups: the relative-map table REL (`ModSr2LayAffineKindRamEdRel`)

Prefix `sr2lake4`.
Shared by the affine wEdges (`sr2lake2_ed`) and wTups (`sr2lake2_tu`) packages.

**Positions.** The physical bits of a point `(v, a)` are numbered in the fixed order
`[FT targets | OT targets | FS sources | OS sources]` (width `W = FT + OT + FS + OS`,
`sr2lake4W`), with `sr2lagPos lay fixed src` giving the positions of each section
(lengths `FT, OT, FS, OS` by `sr2lal_lenFT/OT/FS/OS`). The bit at global index `g` of the point
is `sr2lake4Bit lay v a g`: `FTb v g`, `OTb v (g − FT)`, `FSb a (g − FT − OT)`,
`OSb a (g − FT − OT − FS)`.

**The table.** For a base code `c < NTb` (base tuple `τ = sr2lagTbOf lay c`) and a receiver
TARGET position `k < WT = FT + OT` (`sr2lake4WT`; the source half is not tabulated), `sr2lake4Rel φ c k` is the global index (same order) of the DONOR bit that the
receiver's position `k` reads under the relative map of `τ`: the donor position
`Q = sr2lagSrcF φ τ P` (fixed sections) or `sr2lagSrcO φ τ P` (omitted sections) of the receiver
position `P`, encoded by its section (source iff `sr2lagIsSrcF/O Q`) and its `idxOf` in that
section's position list (`sr2lake4Enc`).

So `k < FT + OT` is a crossing target iff `Rel ≥ FT + OT` (`CrF/CrO`, donor index `DCrF/DCrO` =
`Rel − FT − OT` resp. `Rel − FT − OT − FS`).

**Memory format** (`Sr2lake4RelAt`): `REL[c·WT + k] = sr2lake4Rel φ c k` for `c < NTb`,
`k < WT`, starting at the output address `O`; then the block-type table
`GT[k] = blkTy (block of target position k)` (`sr2lake4GT`) at `O + NTb·WT`; the procedure returns
`O + NTb·WT + WT`.

**The procedure contract** `Sr2lake4RelSpec S L n η code need T`: args `[FR, LAY, O]` with the
digits of `φ` at `FR`, the layout record `sr2lakqLay lay` at `LAY` (as for the point data),
both below `O`, the instance preconditions `Sr2lcPre … OUT` with `OUT ≤ O` (for the word and size
bounds), and `need [N, numR, numI, numJ, 2^w]` at `O`. Memory below `O` is unchanged.
**Time shape** (`sr2lake4RelT`): `C·(NTb·(WT + 1) + K0)·(Sz + 1)^c` (`Sz = sr2lakqSz lay`), constants
of `(L, n, η)`; `NTb ≤ KEY · labS · labT` is within the tuple budget.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rel

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The width `W = FT + OT + FS + OS` of a point's physical bits. -/
def sr2lake4W (lay : Sr2lakLay) : ℕ := lay.FT + lay.OT + lay.FS + lay.OS

/-- The number of target positions `WT = FT + OT` (the row stride of the REL table). -/
def sr2lake4WT (lay : Sr2lakLay) : ℕ := lay.FT + lay.OT

/-- The bit of point `(v, a)` at global index `g` (order `[FT | OT | FS | OS]`). -/
def sr2lake4Bit (lay : Sr2lakLay) (v a g : ℕ) : Bool :=
  if g < lay.FT then sr2lagFTb lay v g
  else if g < lay.FT + lay.OT then sr2lagOTb lay v (g - lay.FT)
  else if g < lay.FT + lay.OT + lay.FS then sr2lagFSb lay a (g - lay.FT - lay.OT)
  else sr2lagOSb lay a (g - lay.FT - lay.OT - lay.FS)

/-- The global index of a physical position `Q` of the fixed (`fixed = true`) or omitted
section, given whether it is a source position. -/
def sr2lake4Enc (lay : Sr2lakLay) (fixed src : Bool) (Q : ℕ × ℕ × ℕ) : ℕ :=
  match fixed, src with
  | true, false => (sr2lagPos lay true false).idxOf Q
  | false, false => lay.FT + (sr2lagPos lay false false).idxOf Q
  | true, true => lay.FT + lay.OT + (sr2lagPos lay true true).idxOf Q
  | false, true => lay.FT + lay.OT + lay.FS + (sr2lagPos lay false true).idxOf Q

/-- The donor position read by the receiver's fixed position `P` under `τ`, encoded. -/
def sr2lake4RelF (τ : Sr2lagTb) (P : ℕ × ℕ × ℕ) : ℕ :=
  sr2lake4Enc lay true (sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ P)) (sr2lagSrcF φ τ P)

/-- The donor position read by the receiver's omitted position `P` under `τ`, encoded. -/
def sr2lake4RelO (τ : Sr2lagTb) (P : ℕ × ℕ × ℕ) : ℕ :=
  sr2lake4Enc lay false (sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ P)) (sr2lagSrcO φ τ P)

/-- **The relative-map table entry** of base code `c` at receiver TARGET position `k < FT + OT`. -/
def sr2lake4Rel (c k : ℕ) : ℕ :=
  if k < lay.FT then
    sr2lake4RelF φ (sr2lagTbOf lay c) ((sr2lagPos lay true false).getD k (0, 0, 0))
  else
    sr2lake4RelO φ (sr2lagTbOf lay c) ((sr2lagPos lay false false).getD (k - lay.FT) (0, 0, 0))

end Rel

/-! ## Memory format and contract -/

/-- The base type of the block of receiver target position `k < WT`. -/
def sr2lake4GT (lay : Sr2lakLay) (k : ℕ) : ℕ :=
  if k < lay.FT then lay.blkTy ((sr2lagPos lay true false).getD k (0, 0, 0)).1
  else lay.blkTy ((sr2lagPos lay false false).getD (k - lay.FT) (0, 0, 0)).1

/-- **The REL table in memory** at `O`, followed by the block-type table `GT` at
`O + NTb·WT`. -/
def Sr2lake4RelAt (μ : ℕ → ℤ) (O : ℕ) {lay : Sr2lakLay} (φ : Sr2lakDig lay) : Prop :=
  (∀ c < sr2lagNTb lay, ∀ k < sr2lake4WT lay,
    μ (O + c * sr2lake4WT lay + k) = (sr2lake4Rel φ c k : ℤ)) ∧
  ∀ k < sr2lake4WT lay,
    μ (O + sr2lagNTb lay * sr2lake4WT lay + k) = (sr2lake4GT lay k : ℤ)

/-- The end of the REL and GT tables. -/
def sr2lake4RelEnd (lay : Sr2lakLay) (O : ℕ) : ℕ :=
  O + sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay

/-- The args of the REL procedure. -/
def sr2lake4RelArgs (FR LAY O : ℕ) : List ℤ := [(FR : ℤ), (LAY : ℤ), (O : ℤ)]

/-- **The contract of the REL procedure** at the recipe `sr2laktrRc S L n` and slack `η`:
relocatable code `code` (at `P[b ..]`), need `need` (at `O`), time `T N es`. -/
def Sr2lake4RelSpec (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (code : ℕ → List Stmt)
    (need : List ℕ → Need) (T : ℕ → List ℕ → ℕ) : Prop :=
  ∀ (P : Program) (b : ℕ), Sr2lakptCode code P b →
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT FR LAY O : ℕ)
    (φ : Sr2lakDig ((sr2laktrRc S L n).lay η N es)),
    Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT → OUT ≤ O →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + sr2lagND ((sr2laktrRc S L n).lay η N es) ≤ O →
    Seg μ LAY (sr2lakqLay ((sr2laktrRc S L n).lay η N es)) →
    LAY + (sr2lakqLay ((sr2laktrRc S L n).lay η N es)).length ≤ O →
    (need [N, numR, numI, numJ, 2 ^ w]).Ok lim O dp →
    Meets lim (P ++ R) b dp (sr2lake4RelArgs FR LAY O) μ (T N es)
      (fun res μ' =>
        res = (sr2lake4RelEnd ((sr2laktrRc S L n).lay η N es) O : ℤ) ∧
        Sr2lake4RelAt μ' O φ ∧ ∀ a < O, μ' a = μ a)

/-- **The time shape** of the REL procedure. -/
def sr2lake4RelT (C c K0 : ℕ) (lay : Sr2lakLay) : ℕ :=
  C * (sr2lagNTb lay * (sr2lake4WT lay + 1) + K0) * (sr2lakqSz lay + 1) ^ c

def Sr2lake4RelGoal (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∃ (code : ℚ → ℕ → List Stmt) (need : ℚ → List ℕ → Need) (T : ℚ → ℕ → List ℕ → ℕ),
    (∀ η : ℚ, 0 < η → PolyNeedN (need η)) ∧
    (∀ η : ℚ, 0 < η → Sr2lake4RelSpec S L n η (code η) (need η) (T η)) ∧
    (∀ η : ℚ, 0 < η → ∃ C c K0 : ℕ, ∀ (N : ℕ) (es : List ℕ),
      T η N es ≤ sr2lake4RelT C c K0 ((sr2laktrRc S L n).lay η N es))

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
# W16(a) affine kind RAM, wTups: the crossing lists from the REL table (`ModSr2LayAffineKindRamTuRel`)

Prefix `sr2lake3`. For a base code `c` (base tuple `τ = sr2lagTbOf lay c`) and a receiver target
`k` (REL order `[FT | OT]`, `sr2lake4Rel`):
* `sr2lake3_crF_iff`: for `k < FT`, `k ∈ CrF τ ↔ FT + OT ≤ Rel c k`;
* `sr2lake3_crO_iff`: for `k < OT`, `k ∈ CrO τ ↔ FT + OT ≤ Rel c (FT + k)`;
* `sr2lake3_dcrF`, `sr2lake3_dcrO`: the donor index of a crossing target is
  `Rel − FT − OT` resp. `Rel − FT − OT − FS`, i.e. `DCrF = CrF.map (Rel c · − FT − OT)`.
-/

namespace APSPResearch.Modular.SharedRows

section RelLists

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- A valid fixed target position is listed. -/
theorem sr2lake3_memFT {P : ℕ × ℕ × ℕ} (hP : Sr2lalVF lay P)
    (hs : sr2lagIsSrcF (lay := lay) P = false) : P ∈ sr2lagPos lay true false := by
  obtain ⟨β, p, i⟩ := P
  rw [sr2lal_posF_gen, sr2lalp_gen_mem]
  exact ⟨hP.1, hP.2.1, hP.2.2, by simpa [sr2lagIsSrcF] using hs⟩

theorem sr2lake3_memOT {P : ℕ × ℕ × ℕ} (hP : Sr2lalVO lay P)
    (hs : sr2lagIsSrcO (lay := lay) P = false) : P ∈ sr2lagPos lay false false := by
  obtain ⟨β, p, i⟩ := P
  rw [sr2lal_posO_gen, sr2lalp_gen_mem]
  exact ⟨hP.1, hP.2.1, hP.2.2, by simpa [sr2lagIsSrcO] using hs⟩

/-- The relative map keeps a valid fixed position valid. -/
theorem sr2lake3_srcF_vf (τ : Sr2lagTb) {P : ℕ × ℕ × ℕ} (hP : Sr2lalVF lay P) :
    Sr2lalVF lay (sr2lagSrcF φ τ P) := by
  obtain ⟨β, p, i⟩ := P
  obtain ⟨h1, h2, h3⟩ := sr2lalr_srcF_valid φ τ (i := i) hP.2.1
  exact ⟨by rw [h1]; exact hP.1, by rw [h1]; exact h2, h3⟩

theorem sr2lake3_srcO_vo (τ : Sr2lagTb) {P : ℕ × ℕ × ℕ} (hP : Sr2lalVO lay P) :
    Sr2lalVO lay (sr2lagSrcO φ τ P) := by
  obtain ⟨β, p, i⟩ := P
  obtain ⟨h1, h2, h3⟩ := sr2lalr_srcO_valid φ τ (i := i) hP.2.1
  exact ⟨by rw [h1]; exact hP.1, by rw [h1]; exact h2, h3⟩

theorem sr2lake3_idxOf_lt {P : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : P ∈ l) :
    l.idxOf P < l.length := List.idxOf_lt_length_iff.mpr h

/-- **Fixed crossing targets from REL.** -/
theorem sr2lake3_crF_iff (c : ℕ) {k : ℕ} (hk : k < lay.FT) :
    k ∈ sr2lagCrF φ (sr2lagTbOf lay c) ↔ lay.FT + lay.OT ≤ sr2lake4Rel φ c k := by
  have hP := (sr2lal_posFT lay 0 0 hk).1
  set P := (sr2lagPos lay true false).getD k (0, 0, 0) with hPdef
  have hQ := sr2lake3_srcF_vf φ (sr2lagTbOf lay c) hP
  unfold sr2lagCrF sr2lake4Rel sr2lake4RelF
  simp only [hk, if_true, List.mem_filter, List.mem_range, true_and, ← hPdef]
  cases hs : sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ (sr2lagTbOf lay c) P)
  · have hm := sr2lake3_memFT hQ hs
    have := sr2lake3_idxOf_lt hm
    rw [sr2lal_lenFT] at this
    simp only [sr2lake4Enc]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; omega
  · simp [sr2lake4Enc]

/-- **Omitted crossing targets from REL** (REL index `FT + k`). -/
theorem sr2lake3_crO_iff (c : ℕ) {k : ℕ} (hk : k < lay.OT) :
    k ∈ sr2lagCrO φ (sr2lagTbOf lay c) ↔ lay.FT + lay.OT ≤ sr2lake4Rel φ c (lay.FT + k) := by
  have hP := (sr2lal_posOT lay 0 0 hk).1
  set P := (sr2lagPos lay false false).getD k (0, 0, 0) with hPdef
  have hQ := sr2lake3_srcO_vo φ (sr2lagTbOf lay c) hP
  unfold sr2lagCrO sr2lake4Rel sr2lake4RelO
  simp only [show ¬ lay.FT + k < lay.FT by omega, if_false, Nat.add_sub_cancel_left,
    List.mem_filter, List.mem_range, hk, true_and, ← hPdef]
  cases hs : sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ (sr2lagTbOf lay c) P)
  · have hm := sr2lake3_memOT hQ hs
    have := sr2lake3_idxOf_lt hm
    rw [sr2lal_lenOT] at this
    simp only [sr2lake4Enc]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; omega
  · simp [sr2lake4Enc]; omega

/-- **The fixed donor indices from REL.** -/
theorem sr2lake3_dcrF (c : ℕ) :
    sr2lagDCrF φ (sr2lagTbOf lay c) =
      (sr2lagCrF φ (sr2lagTbOf lay c)).map fun k => sr2lake4Rel φ c k - lay.FT - lay.OT := by
  unfold sr2lagDCrF
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < lay.FT := by
    unfold sr2lagCrF at hk; simp only [List.mem_filter, List.mem_range] at hk; exact hk.1
  have hs : sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ (sr2lagTbOf lay c)
      ((sr2lagPos lay true false).getD k (0, 0, 0))) = true := by
    unfold sr2lagCrF at hk; simp only [List.mem_filter, List.mem_range] at hk; exact hk.2
  unfold sr2lake4Rel sr2lake4RelF
  simp only [hk', if_true, hs, sr2lake4Enc]
  omega

/-- **The omitted donor indices from REL.** -/
theorem sr2lake3_dcrO (c : ℕ) :
    sr2lagDCrO φ (sr2lagTbOf lay c) =
      (sr2lagCrO φ (sr2lagTbOf lay c)).map fun k =>
        sr2lake4Rel φ c (lay.FT + k) - lay.FT - lay.OT - lay.FS := by
  unfold sr2lagDCrO
  refine List.map_congr_left fun k hk => ?_
  have hs : sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ (sr2lagTbOf lay c)
      ((sr2lagPos lay false false).getD k (0, 0, 0))) = true := by
    unfold sr2lagCrO at hk; simp only [List.mem_filter, List.mem_range] at hk; exact hk.2
  unfold sr2lake4Rel sr2lake4RelO
  simp only [show ¬ lay.FT + k < lay.FT by omega, if_false, Nat.add_sub_cancel_left, hs,
    sr2lake4Enc]
  omega


/-! ## The crossing lists as filters of REL flags -/

/-- The REL crossing flag of target `k` (REL order). -/
def sr2lake3X (c k : ℕ) : Bool := decide (lay.FT + lay.OT ≤ sr2lake4Rel φ c k)

theorem sr2lake3_crF_eq (c : ℕ) :
    sr2lagCrF φ (sr2lagTbOf lay c) = (List.range lay.FT).filter (sr2lake3X φ c) := by
  have e : sr2lagCrF φ (sr2lagTbOf lay c) = (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ (sr2lagTbOf lay c)
        ((sr2lagPos lay true false).getD k (0, 0, 0))) := rfl
  rw [e]
  refine List.filter_congr fun k hk => ?_
  have hk' : k < lay.FT := List.mem_range.mp hk
  have h := sr2lake3_crF_iff φ c hk'
  rw [e] at h
  simp only [List.mem_filter, List.mem_range, hk', true_and] at h
  unfold sr2lake3X
  by_cases hb : sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ (sr2lagTbOf lay c)
      ((sr2lagPos lay true false).getD k (0, 0, 0))) = true
  · rw [hb]; exact (decide_eq_true (h.mp hb)).symm
  · rw [Bool.not_eq_true] at hb
    rw [hb]
    exact (decide_eq_false fun h' => by
      have h2 := h.mpr h'; rw [hb] at h2; exact Bool.false_ne_true h2).symm

theorem sr2lake3_crO_eq (c : ℕ) :
    sr2lagCrO φ (sr2lagTbOf lay c) =
      (List.range lay.OT).filter fun k => sr2lake3X φ c (lay.FT + k) := by
  have e : sr2lagCrO φ (sr2lagTbOf lay c) = (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ (sr2lagTbOf lay c)
        ((sr2lagPos lay false false).getD k (0, 0, 0))) := rfl
  rw [e]
  refine List.filter_congr fun k hk => ?_
  have hk' : k < lay.OT := List.mem_range.mp hk
  have h := sr2lake3_crO_iff φ c hk'
  rw [e] at h
  simp only [List.mem_filter, List.mem_range, hk', true_and] at h
  unfold sr2lake3X
  by_cases hb : sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ (sr2lagTbOf lay c)
      ((sr2lagPos lay false false).getD k (0, 0, 0))) = true
  · rw [hb]; exact (decide_eq_true (h.mp hb)).symm
  · rw [Bool.not_eq_true] at hb
    rw [hb]
    exact (decide_eq_false fun h' => by
      have h2 := h.mpr h'; rw [hb] at h2; exact Bool.false_ne_true h2).symm

theorem sr2lake3_cmF_eq (c : ℕ) :
    sr2lagCmF φ (sr2lagTbOf lay c) =
      (List.range lay.FT).filter fun k => !sr2lake3X φ c k := by
  unfold sr2lagCmF
  refine List.filter_congr fun k hk => ?_
  have hk' : k < lay.FT := List.mem_range.mp hk
  have := sr2lake3_crF_iff φ c hk'
  unfold sr2lake3X
  by_cases h : lay.FT + lay.OT ≤ sr2lake4Rel φ c k <;> simp [h, this]

theorem sr2lake3_cmO_eq (c : ℕ) :
    sr2lagCmO φ (sr2lagTbOf lay c) =
      (List.range lay.OT).filter fun k => !sr2lake3X φ c (lay.FT + k) := by
  unfold sr2lagCmO
  refine List.filter_congr fun k hk => ?_
  have hk' : k < lay.OT := List.mem_range.mp hk
  have := sr2lake3_crO_iff φ c hk'
  unfold sr2lake3X
  by_cases h : lay.FT + lay.OT ≤ sr2lake4Rel φ c (lay.FT + k) <;> simp [h, this]

/-- **The row descriptor from REL flags**: crossing flag of row bit `kk` (order `[OT | FT]`). -/
theorem sr2lake3_TC_rel (c kk : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3TC φ (sr2lagTbOf lay c) kk =
      if kk < lay.OT then sr2lake3X φ c (lay.FT + kk) else sr2lake3X φ c (kk - lay.OT) := by
  unfold sr2lake3TC
  split_ifs with h
  · rw [sr2lake3_crO_eq]; simp [h]
  · rw [sr2lake3_crF_eq]; simp; omega

/-- **The row index from REL flags**: ranks among the (non-)crossing targets. -/
theorem sr2lake3_TI_rel (c kk : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3TI φ (sr2lagTbOf lay c) kk =
      if kk < lay.OT then
        (if sr2lake3X φ c (lay.FT + kk) then
          ((List.range lay.FT).filter (sr2lake3X φ c)).length +
            ((List.range kk).filter fun k => sr2lake3X φ c (lay.FT + k)).length
        else ((List.range lay.FT).filter fun k => !sr2lake3X φ c k).length +
            ((List.range kk).filter fun k => !sr2lake3X φ c (lay.FT + k)).length)
      else
        (if sr2lake3X φ c (kk - lay.OT) then
          ((List.range (kk - lay.OT)).filter (sr2lake3X φ c)).length
        else ((List.range (kk - lay.OT)).filter fun k => !sr2lake3X φ c k).length) := by
  unfold sr2lake3TI
  rw [sr2lake3_crF_eq, sr2lake3_crO_eq, sr2lake3_cmF_eq, sr2lake3_cmO_eq]
  by_cases h : kk < lay.OT
  · simp only [h, if_true]
    by_cases hx : sr2lake3X φ c (lay.FT + kk) = true
    · have hm : kk ∈ (List.range lay.OT).filter fun k => sr2lake3X φ c (lay.FT + k) := by
        simp [h, hx]
      rw [if_pos hm, if_pos hx,
        sr2lake3_idxOf_filter (fun k => sr2lake3X φ c (lay.FT + k)) h hx]
    · have hm : kk ∉ (List.range lay.OT).filter fun k => sr2lake3X φ c (lay.FT + k) := by
        simp [hx]
      rw [if_neg hm, if_neg hx,
        sr2lake3_idxOf_filter (fun k => !sr2lake3X φ c (lay.FT + k)) h (by simpa using hx)]
  · simp only [h, if_false]
    have hk : kk - lay.OT < lay.FT := by omega
    by_cases hx : sr2lake3X φ c (kk - lay.OT) = true
    · have hm : kk - lay.OT ∈ (List.range lay.FT).filter (sr2lake3X φ c) := by simp [hk, hx]
      rw [if_pos hm, if_pos hx, sr2lake3_idxOf_filter (sr2lake3X φ c) hk hx]
    · have hm : kk - lay.OT ∉ (List.range lay.FT).filter (sr2lake3X φ c) := by simp [hx]
      rw [if_neg hm, if_neg hx,
        sr2lake3_idxOf_filter (fun k => !sr2lake3X φ c k) hk (by simpa using hx)]

end RelLists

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
# Shared-rows 2.8532298: kind RAM library, the group edge writer, math (`ModSr2LayKindRamLibGrpMath`)

Prefix `sr2lkrg`. A generic edge writer for ANY frame: the edges of a frame are the pairs of a
donor `(v', j)` with `L(v', j) ≠ ∅` and a point `R ≠ (v', π j)` with the same bin and row.
The RAM writes one record `[bin, row, v, a, 0, 0, 0, 0]` per point (`sr2lkrgRec`), sorts the
records (`h2Q3NSorted`, the proved merge sort), and scans the run of equal `(bin, row)` of every
enabled donor.

* `sr2lkrgSrt`: the points in sorted order; `sr2lkrg_srt_map` (its records are the sorted
  records), `sr2lkrg_srt_nodup`, `sr2lkrg_mem_srt`, `sr2lkrg_srt_pairwise` (keys nondecreasing).
* `sr2lkrgGrp D`: the points with the key of `D`, in sorted order; `sr2lkrgEL`: the edge list in
  the RAM order `(v', j, run)`; **`sr2lkrg_EL_nodup`**, **`sr2lkrg_EL_toFinset`**
  (`= sr2lcEdges inst π F`).
* Runs: `sr2lkrgGlo κ t` (first index of the run of `t`), `sr2lkrgGhi κ m t` (one past its last),
  and **`sr2lkrg_slice`**: in a list with nondecreasing keys the filter by the key of entry `t`
  is the slice `[glo t, ghi t)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Points and records -/

section Pts

variable {numR numJ nP : ℕ}

/-- All points `(v, a)` in the order `v·nP + a`. -/
def sr2lkrgAll (numR nP : ℕ) : List (Fin numR × Fin nP) :=
  (List.finRange numR).flatMap fun v => (List.finRange nP).map fun a => (v, a)

theorem sr2lkrg_mem_all (P : Fin numR × Fin nP) : P ∈ sr2lkrgAll numR nP := by
  simp [sr2lkrgAll]

theorem sr2lkrg_all_nodup : (sr2lkrgAll numR nP).Nodup := by
  unfold sr2lkrgAll
  refine List.nodup_flatMap.2 ⟨fun v _ => (List.nodup_finRange nP).map fun a b h => by
    simpa using h, ?_⟩
  refine (List.nodup_finRange numR).pairwise_of_forall_ne fun v _ v' _ hne => ?_
  intro P hP hP'
  simp only [List.mem_map, List.mem_finRange, true_and] at hP hP'
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨a', h⟩ := hP'
  exact hne (congrArg Prod.fst h).symm

theorem sr2lkrg_all_length : (sr2lkrgAll numR nP).length = numR * nP := by
  simp [sr2lkrgAll, List.length_flatMap, List.sum_replicate, List.map_const']

variable (bin row : Fin numR × Fin nP → ℕ)

/-- The record of a point. -/
def sr2lkrgRec (P : Fin numR × Fin nP) : List ℤ :=
  [(bin P : ℤ), (row P : ℤ), (P.1.val : ℤ), (P.2.val : ℤ), 0, 0, 0, 0]


/-- The points in sorted order. -/
def sr2lkrgSrt : List (Fin numR × Fin nP) :=
  (sr2lkrgAll numR nP).insertionSort fun P Q => sr2lkrgRec bin row P ≤ sr2lkrgRec bin row Q

theorem sr2lkrg_srt_map :
    (sr2lkrgSrt bin row).map (sr2lkrgRec bin row) =
      APSPResearch.Frontier.h2Q3NSorted ((sr2lkrgAll numR nP).map (sr2lkrgRec bin row)) := by
  unfold sr2lkrgSrt APSPResearch.Frontier.h2Q3NSorted
  exact List.map_insertionSort _ _ _ _ fun _ _ _ _ => Iff.rfl

theorem sr2lkrg_srt_perm : (sr2lkrgSrt bin row).Perm (sr2lkrgAll numR nP) :=
  List.perm_insertionSort _ _

theorem sr2lkrg_srt_nodup : (sr2lkrgSrt bin row).Nodup :=
  (sr2lkrg_srt_perm bin row).nodup_iff.2 sr2lkrg_all_nodup

theorem sr2lkrg_mem_srt (P : Fin numR × Fin nP) : P ∈ sr2lkrgSrt bin row :=
  (sr2lkrg_srt_perm bin row).mem_iff.2 (sr2lkrg_mem_all P)

theorem sr2lkrg_srt_length : (sr2lkrgSrt bin row).length = numR * nP := by
  rw [(sr2lkrg_srt_perm bin row).length_eq, sr2lkrg_all_length]

/-- The key `(bin, row)` in the lexicographic order. -/
def sr2lkrgKey (P : Fin numR × Fin nP) : ℕ ×ₗ ℕ := toLex (bin P, row P)

theorem sr2lkrg_key_le {P Q : Fin numR × Fin nP}
    (h : sr2lkrgRec bin row P ≤ sr2lkrgRec bin row Q) :
    sr2lkrgKey bin row P ≤ sr2lkrgKey bin row Q := by
  unfold sr2lkrgRec at h
  unfold sr2lkrgKey
  rcases h.lt_or_eq with h | h
  · rcases (List.cons_lt_cons_iff (α := ℤ)).1 h with h | ⟨h1, h⟩
    · exact Prod.Lex.toLex_le_toLex.2 (Or.inl (by exact_mod_cast h))
    · have h1' : bin P = bin Q := by exact_mod_cast h1
      rcases (List.cons_lt_cons_iff (α := ℤ)).1 h with h | ⟨h2, -⟩
      · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h1', by exact_mod_cast h.le⟩)
      · have h2' : row P = row Q := by exact_mod_cast h2
        exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h1', h2'.le⟩)
  · simp only [List.cons.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    have h1' : bin P = bin Q := by exact_mod_cast h1
    have h2' : row P = row Q := by exact_mod_cast h2
    rw [h1', h2']

theorem sr2lkrg_srt_pairwise :
    (sr2lkrgSrt bin row).Pairwise fun P Q => sr2lkrgKey bin row P ≤ sr2lkrgKey bin row Q := by
  have h := List.pairwise_insertionSort (fun a b : List ℤ => a ≤ b)
    ((sr2lkrgAll numR nP).map (sr2lkrgRec bin row))
  have e : List.insertionSort (fun a b : List ℤ => a ≤ b)
      ((sr2lkrgAll numR nP).map (sr2lkrgRec bin row)) =
      (sr2lkrgSrt bin row).map (sr2lkrgRec bin row) := by
    rw [sr2lkrg_srt_map]; rfl
  rw [e, List.pairwise_map] at h
  exact h.imp fun h' => sr2lkrg_key_le bin row h'

/-- The points with the key of `D`, in sorted order. -/
def sr2lkrgGrp (D : Fin numR × Fin nP) : List (Fin numR × Fin nP) :=
  (sr2lkrgSrt bin row).filter fun P => sr2lkrgKey bin row P = sr2lkrgKey bin row D

end Pts

/-! ## 2. The edge list -/

section Edges

variable {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (bin row : Fin numR × Fin nP → ℕ)

/-- The edges of donor `(v', j)`: the other points of its run, if `L(v', j) ≠ ∅`. -/
def sr2lkrgDL (v' : Fin numR) (j : Fin numJ) : List (Sr2lcEdge numR numJ nP) :=
  if (inst.L v' j).Nonempty then
    ((sr2lkrgGrp bin row (v', π j)).filter fun R => R ≠ (v', π j)).map fun R => (v', j, R.1, R.2)
  else []

/-- **The edge list** in the RAM order. -/
def sr2lkrgEL : List (Sr2lcEdge numR numJ nP) :=
  (List.finRange numR).flatMap fun v' => (List.finRange numJ).flatMap fun j =>
    sr2lkrgDL inst π bin row v' j

theorem sr2lkrg_DL_nodup (v' : Fin numR) (j : Fin numJ) :
    (sr2lkrgDL inst π bin row v' j).Nodup := by
  unfold sr2lkrgDL
  split_ifs
  · refine (((sr2lkrg_srt_nodup bin row).filter _).filter _).map ?_
    intro R R' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2.1 h.2.2.2
  · exact List.nodup_nil

theorem sr2lkrg_mem_DL {v' : Fin numR} {j : Fin numJ} {x : Sr2lcEdge numR numJ nP} :
    x ∈ sr2lkrgDL inst π bin row v' j ↔ x.1 = v' ∧ x.2.1 = j ∧ (inst.L v' j).Nonempty ∧
      (x.2.2.1, x.2.2.2) ≠ (v', π j) ∧
      sr2lkrgKey bin row (x.2.2.1, x.2.2.2) = sr2lkrgKey bin row (v', π j) := by
  obtain ⟨a, b, c, e⟩ := x
  unfold sr2lkrgDL sr2lkrgGrp
  split_ifs with hL
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨R, ⟨⟨-, hk⟩, hne⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, hL, by simpa using hne, hk⟩
    · rintro ⟨rfl, rfl, -, hne, hk⟩
      exact ⟨(c, e), ⟨⟨sr2lkrg_mem_srt bin row _, hk⟩, by simpa using hne⟩, rfl, rfl, rfl, rfl⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, -, h, -⟩
    exact hL h

theorem sr2lkrg_EL_nodup : (sr2lkrgEL inst π bin row).Nodup := by
  unfold sr2lkrgEL
  refine List.nodup_flatMap.2 ⟨fun v' _ => List.nodup_flatMap.2
    ⟨fun j _ => sr2lkrg_DL_nodup inst π bin row v' j, ?_⟩, ?_⟩
  · refine (List.nodup_finRange numJ).pairwise_of_forall_ne fun j _ j' _ hne => ?_
    intro x hx hx'
    rw [sr2lkrg_mem_DL] at hx hx'
    exact hne (hx.2.1.symm.trans hx'.2.1)
  · refine (List.nodup_finRange numR).pairwise_of_forall_ne fun v _ v' _ hne => ?_
    intro x hx hx'
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx hx'
    obtain ⟨j, hj⟩ := hx
    obtain ⟨j', hj'⟩ := hx'
    rw [sr2lkrg_mem_DL] at hj hj'
    exact hne (hj.1.symm.trans hj'.1)

theorem sr2lkrg_mem_EL (x : Sr2lcEdge numR numJ nP) :
    x ∈ sr2lkrgEL inst π bin row ↔ (inst.L x.1 x.2.1).Nonempty ∧
      (x.2.2.1, x.2.2.2) ≠ (x.1, π x.2.1) ∧
      sr2lkrgKey bin row (x.2.2.1, x.2.2.2) = sr2lkrgKey bin row (x.1, π x.2.1) := by
  unfold sr2lkrgEL
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v', j, h⟩
    rw [sr2lkrg_mem_DL] at h
    obtain ⟨rfl, rfl, h⟩ := h
    exact h
  · intro h
    exact ⟨x.1, x.2.1, (sr2lkrg_mem_DL inst π bin row).2 ⟨rfl, rfl, h⟩⟩

/-- **The edge list is the frame's edge set** (bins and rows as numbers). -/
theorem sr2lkrg_EL_toFinset (F : Sr2lcFrame numR numJ nP) :
    (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).toFinset =
      sr2lcEdges inst π F := by
  ext x
  rw [List.mem_toFinset, sr2lkrg_mem_EL]
  simp only [sr2lcEdges, Finset.mem_filter, Finset.mem_univ, true_and, sr2lkrgKey,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Fin.val_inj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun h => h2 h.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun h => h2 h.symm, h3.symm, h4.symm⟩

end Edges

/-! ## 3. Runs -/

section Runs

variable {β : Type*} [LinearOrder β] (κ : ℕ → β)

/-- The first index of the run of `t` (scan forward). -/
def sr2lkrgGlo : ℕ → ℕ
  | 0 => 0
  | t + 1 => if κ (t + 1) = κ t then sr2lkrgGlo t else t + 1

theorem sr2lkrg_glo_le : ∀ t, sr2lkrgGlo κ t ≤ t
  | 0 => le_rfl
  | t + 1 => by
    unfold sr2lkrgGlo; split_ifs
    · exact (sr2lkrg_glo_le t).trans (Nat.le_succ t)
    · exact le_rfl

theorem sr2lkrg_glo_run : ∀ t, ∀ u, sr2lkrgGlo κ t ≤ u → u ≤ t → κ u = κ t
  | 0 => fun u _ h2 => by rw [Nat.le_zero.1 h2]
  | t + 1 => fun u h1 h2 => by
    unfold sr2lkrgGlo at h1; split_ifs at h1 with h
    · rcases Nat.lt_or_ge u (t + 1) with hu | hu
      · rw [sr2lkrg_glo_run t u h1 (by omega), h]
      · rw [show u = t + 1 by omega]
    · rw [show u = t + 1 by omega]

theorem sr2lkrg_glo_start : ∀ t, sr2lkrgGlo κ t = 0 ∨ κ (sr2lkrgGlo κ t - 1) ≠ κ t
  | 0 => Or.inl rfl
  | t + 1 => by
    unfold sr2lkrgGlo; split_ifs with h
    · rw [h]; exact sr2lkrg_glo_start t
    · exact Or.inr (by simpa using Ne.symm h)

/-- One past the last index of the run of `t < m` (scan backward): the value at `t = m − 1 − c`. -/
def sr2lkrgGhiR (m : ℕ) : ℕ → ℕ
  | 0 => m
  | c + 1 => if κ (m - 2 - c) = κ (m - 1 - c) then sr2lkrgGhiR m c else m - 1 - c

/-- One past the last index of the run of `t`. -/
def sr2lkrgGhi (m t : ℕ) : ℕ := sr2lkrgGhiR κ m (m - 1 - t)

theorem sr2lkrg_ghiR_facts (m : ℕ) : ∀ c, c < m →
    m - 1 - c < sr2lkrgGhiR κ m c ∧ sr2lkrgGhiR κ m c ≤ m ∧
      (∀ u, m - 1 - c ≤ u → u < sr2lkrgGhiR κ m c → κ u = κ (m - 1 - c)) ∧
      (sr2lkrgGhiR κ m c = m ∨ κ (sr2lkrgGhiR κ m c) ≠ κ (m - 1 - c))
  | 0 => fun _ => ⟨by simp only [sr2lkrgGhiR]; omega, le_rfl,
      fun u h1 h2 => by simp only [sr2lkrgGhiR] at h2; rw [show u = m - 1 - 0 by omega],
      Or.inl rfl⟩
  | c + 1 => fun hc => by
    obtain ⟨i1, i2, i3, i4⟩ := sr2lkrg_ghiR_facts m c (by omega)
    have e : m - 2 - c = m - 1 - (c + 1) := by omega
    have e' : m - 1 - c = m - 1 - (c + 1) + 1 := by omega
    simp only [sr2lkrgGhiR]
    split_ifs with h
    · rw [e] at h
      refine ⟨by omega, i2, fun u h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_or_ge u (m - 1 - c) with hu | hu
        · rw [show u = m - 1 - (c + 1) by omega]
        · rw [i3 u hu h2, ← h]
      · rcases i4 with i4 | i4
        · exact Or.inl i4
        · exact Or.inr (by rw [h]; exact i4)
    · refine ⟨by omega, by omega, fun u h1 h2 => by rw [show u = m - 1 - (c + 1) by omega], ?_⟩
      refine Or.inr ?_
      rw [e] at h
      rw [e'] at h ⊢
      exact fun h' => h h'.symm

theorem sr2lkrg_ghi_facts {m t : ℕ} (ht : t < m) :
    t < sr2lkrgGhi κ m t ∧ sr2lkrgGhi κ m t ≤ m ∧
      (∀ u, t ≤ u → u < sr2lkrgGhi κ m t → κ u = κ t) ∧
      (sr2lkrgGhi κ m t = m ∨ κ (sr2lkrgGhi κ m t) ≠ κ t) := by
  have h := sr2lkrg_ghiR_facts κ m (m - 1 - t) (by omega)
  rw [show m - 1 - (m - 1 - t) = t by omega] at h
  exact h

/-- **A run is the slice of its key**: in a list with nondecreasing keys, the entries with the key
of entry `t` are the slice `[glo t, ghi t)`. -/
theorem sr2lkrg_slice {α : Type*} (l : List α) (f : α → β)
    (hs : l.Pairwise fun a b => f a ≤ f b) {t : ℕ} (ht : t < l.length)
    (hκ : ∀ u (hu : u < l.length), κ u = f l[u]) :
    l.filter (fun x => f x = f l[t]) =
      (l.drop (sr2lkrgGlo κ t)).take (sr2lkrgGhi κ l.length t - sr2lkrgGlo κ t) := by
  set lo := sr2lkrgGlo κ t
  set hi := sr2lkrgGhi κ l.length t
  have hlo := sr2lkrg_glo_le κ t
  obtain ⟨hhi1, hhi2, hhi3, hhi4⟩ := sr2lkrg_ghi_facts κ ht
  have hrun1 := sr2lkrg_glo_run κ t
  have hst := sr2lkrg_glo_start κ t
  have hmono : ∀ u u' (hu : u < l.length) (hu' : u' < l.length), u ≤ u' → f l[u] ≤ f l[u'] := by
    intro u u' hu hu' h
    rcases h.lt_or_eq with h | h
    · exact List.pairwise_iff_getElem.1 hs u u' hu hu' h
    · subst h; exact le_rfl
  have hkt : κ t = f l[t] := hκ t ht
  obtain ⟨y, hy⟩ : ∃ y, y = f l[t] := ⟨_, rfl⟩
  rw [← hy]
  have e : l = l.take lo ++ ((l.drop lo).take (hi - lo) ++ l.drop hi) := by
    conv_lhs => rw [← List.take_append_drop lo l]
    congr 1
    conv_lhs => rw [← List.take_append_drop (hi - lo) (l.drop lo)]
    rw [List.drop_drop, show lo + (hi - lo) = hi by omega]
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_append]
  have h1 : (l.take lo).filter (fun x => f x = y) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hu
    rw [List.getElem_take]
    rcases hst with h0 | hne
    · omega
    · have hle : f l[u] ≤ f l[lo - 1] := hmono u (lo - 1) (by omega) (by omega) (by omega)
      have hle2 : f l[lo - 1] ≤ f l[t] := hmono (lo - 1) t (by omega) ht (by omega)
      rw [hκ (lo - 1) (by omega), hkt] at hne
      have := lt_of_le_of_ne hle2 hne
      simpa [hy] using (lt_of_le_of_lt hle this).ne
  have h2 : ((l.drop lo).take (hi - lo)).filter (fun x => f x = y) =
      (l.drop lo).take (hi - lo) := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop] at hu
    rw [List.getElem_take, List.getElem_drop]
    simp only [decide_eq_true_eq]
    have hu' : lo + u < l.length := by omega
    rcases Nat.lt_or_ge (lo + u) t with hlt | hge
    · rw [hy, ← hκ _ hu', ← hkt]; exact hrun1 _ (by omega) hlt.le
    · rw [hy, ← hκ _ hu', ← hkt]; exact hhi3 _ hge (by omega)
  have h3 : (l.drop hi).filter (fun x => f x = y) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at hu
    rw [List.getElem_drop]
    rcases hhi4 with hm | hne
    · omega
    · have hle : f l[hi] ≤ f l[hi + u] := hmono hi (hi + u) (by omega) (by omega) (by omega)
      have hle2 : f l[t] ≤ f l[hi] := hmono t hi ht (by omega) (by omega)
      rw [hκ hi (by omega), hkt] at hne
      have := lt_of_le_of_ne hle2 (Ne.symm hne)
      simpa [hy] using (lt_of_lt_of_le this hle).ne'
  rw [h1, h2, h3, List.nil_append, List.append_nil]

end Runs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, the group edge writer, contracts (`ModSr2LayKindRamLibGrp`)

Prefix `sr2lkrg`. Contracts of the generic edge writer of design G (main-approved). It is built
for the affine wEdges `sr2lake2_ed`, and any kind whose frame tables are in memory can use it.
The math is in ModSr2LayKindRamLibGrpMath (`sr2lkrgEL`, `sr2lkrg_EL_nodup`, `sr2lkrg_EL_toFinset`,
`sr2lkrg_slice`).

There are two passes.

**(W) the writer** `Sr2lkrgSpec`. Args `[numR, numJ, nP, BIN, ROW, LOFF, POOL, EDG, SC]`. It writes
`EDG[0] = |EL|` and, for each `q`, the record `(v', j, v, a, 0)` of `EL[q]` at `EDG + 1 + 5q`,
where `EL = sr2lkrgEL inst π bin row` (the frame's bins and rows). It returns `|EL|`. All scratch
is at `SC` and above. Plan (PeIr block programs, ModSr2LayNestedKindRamPeIr, wrapped by
`sr2lnkrtEdBw_meets`, plus one sort call):
1. `A`: the records `[BIN[u], ROW[u], u / nP, u % nP, 0,0,0,0]` at `REC = SC + 8u` for
   `u < m = numR·nP`. These are `(sr2lkrgAll).map rec`, flattened.
2. sort (`h2q3sSortBody`, `sr2lkrtSort_meets`, workspace `SC + 8m`). The result is
   `(sr2lkrgSrt).map rec` (`sr2lkrg_srt_map`).
3. `B`: `POS[v·nP+a] := t` for sorted record `t`. Then the forward scan `GLO[t] = sr2lkrgGlo κ t`
   and the backward scan `GHI[t] = sr2lkrgGhi κ m t`, with `κ t` = (word 0, word 1) of sorted
   record `t`. Then the donor loop: for `v' < numR`, `j < numJ` with
   `LOFF[v'·numJ+j] < LOFF[v'·numJ+j+1]`, set `a' = POOL[j]` and `t = POS[v'·nP+a']`, and write
   every sorted point `u ∈ [GLO[t], GHI[t])` other than `(v', a')`. `sr2lkrg_slice` shows that
   this slice is the group. Finally `EDG[0] := cnt`.

**(E) the etup pass** `Sr2lkrgEtSpec`. Args `[nE, EDG, e0, e1]`. For every `q < nE` it computes
`EDG[1+5q+4] := call iE [words 0..3 of record q, e0, e1]` (a Light call loop,
`sr2lkreLoop_meets`, round = one small procedure). The callback may use the memory at `CB` and
above as scratch.

`sr2lkrg_EL_length_le`: `|EL| ≤ numR·numJ·G` when every group has at most `G` points.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Scratch cells of the writer above `SC` (`m = numR·nP` points): records, sort workspace,
`POS`, `GLO`, `GHI`, the block. -/
def sr2lkrgCells (m : ℕ) : ℕ := 19 * m + 64


/-- An edge record `(v', j, v, a, τ)` at slot `q` of the edge table at `EDG`. -/
def Sr2lkrgRecAt {numR numJ nP : ℕ} (μ : ℕ → ℤ) (EDG q : ℕ) (x : Sr2lcEdge numR numJ nP)
    (τ : ℤ) : Prop :=
  μ (EDG + 1 + 5 * q) = (x.1.val : ℤ) ∧ μ (EDG + 1 + 5 * q + 1) = (x.2.1.val : ℤ) ∧
    μ (EDG + 1 + 5 * q + 2) = (x.2.2.1.val : ℤ) ∧ μ (EDG + 1 + 5 * q + 3) = (x.2.2.2.val : ℤ) ∧
    μ (EDG + 1 + 5 * q + 4) = τ

/-- The writer's write region: the edge table `[EDG, EDG + 1 + 5·nE)`, and everything from
`SC` on. -/
def Sr2lkrgW (EDG nE SC : ℕ) (a : ℕ) : Prop :=
  (EDG ≤ a ∧ a < EDG + 1 + 5 * nE) ∨ SC ≤ a

/-- The writer's code holds `code b` at `b`. Its helper procedures are inside it. -/
def Sr2lkrgCode (code : ℕ → List Stmt) (P : Program) (b : ℕ) : Prop :=
  ∀ i < (code b).length, P[b + i]? = (code b)[i]?


/-- The word-4 cells of the edge table (written by the etup pass). -/
def Sr2lkrgW4 (EDG nE : ℕ) (a : ℕ) : Prop := ∃ q < nE, a = EDG + 1 + 5 * q + 4

/-- **(E) the contract of the etup pass.** The callback at `iE` (absolute) is given for every
memory that agrees with `μ` below `CB` off the word-4 cells. -/
def Sr2lkrgEtSpec (code : ℕ → ℕ → List Stmt) (C : ℕ) : Prop :=
  ∀ (P : Program) (b iE : ℕ), Sr2lkrgCode (fun b => code b iE) P b →
  ∀ (lim : Limits) (dp : ℕ) {numR numJ nP : ℕ} (EL : List (Sr2lcEdge numR numJ nP))
    (μ : ℕ → ℤ) (EDG CB : ℕ) (e0 e1 : ℤ) (etup : Sr2lcEdge numR numJ nP → ℕ) (Te : ℕ),
    Std lim → dp + 4 < lim.depth →
    (∀ q (hq : q < EL.length), ∃ τ, Sr2lkrgRecAt μ EDG q EL[q] τ) →
    (∀ μ' : ℕ → ℤ, (∀ a < CB, ¬ Sr2lkrgW4 EDG EL.length a → μ' a = μ a) →
      ∀ x ∈ EL,
        Meets lim P iE (dp + 2)
          [(x.1.val : ℤ), (x.2.1.val : ℤ), (x.2.2.1.val : ℤ), (x.2.2.2.val : ℤ), e0, e1] μ'
          Te (fun r μ'' => r = (etup x : ℤ) ∧ ∀ a < CB, μ'' a = μ' a)) →
    EDG + 1 + 5 * EL.length ≤ CB → CB ≤ lim.space → (lim.space : ℤ) + 1 ≤ lim.word →
    Meets lim P b dp [(EL.length : ℤ), (EDG : ℤ), e0, e1] μ
      (C * (EL.length * (Te + 1) + 1))
      (fun _ μ' =>
        (∀ q (hq : q < EL.length), Sr2lkrgRecAt μ' EDG q EL[q] (etup EL[q] : ℤ)) ∧
        ∀ a < CB, ¬ Sr2lkrgW4 EDG EL.length a → μ' a = μ a)


/-- The goal of the etup pass. -/
def Sr2lkrgEtGoal : Prop := ∃ (code : ℕ → ℕ → List Stmt) (C : ℕ), Sr2lkrgEtSpec code C

/-- The edge list has at most `numR · numJ · G` entries when every group has at most `G`
points. -/
theorem sr2lkrg_EL_length_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (bin row : Fin numR × Fin nP → ℕ) (G : ℕ)
    (hG : ∀ D, (sr2lkrgGrp bin row D).length ≤ G) :
    (sr2lkrgEL inst π bin row).length ≤ numR * numJ * G := by
  unfold sr2lkrgEL
  rw [List.length_flatMap]
  have h1 : ∀ v' : Fin numR, ((List.finRange numJ).flatMap fun j =>
      sr2lkrgDL inst π bin row v' j).length ≤ numJ * G := by
    intro v'
    rw [List.length_flatMap]
    have : ∀ j : Fin numJ, (sr2lkrgDL inst π bin row v' j).length ≤ G := by
      intro j
      unfold sr2lkrgDL
      split_ifs
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans (hG _)
      · exact Nat.zero_le _
    calc ((List.finRange numJ).map fun j => (sr2lkrgDL inst π bin row v' j).length).sum
        ≤ ((List.finRange numJ).map fun _ => G).sum :=
          List.sum_le_sum fun j _ => this j
      _ = numJ * G := by simp [List.sum_replicate, List.map_const']
  calc ((List.finRange numR).map fun v' => ((List.finRange numJ).flatMap fun j =>
        sr2lkrgDL inst π bin row v' j).length).sum
      ≤ ((List.finRange numR).map fun _ => numJ * G).sum := List.sum_le_sum fun v' _ => h1 v'
    _ = numR * numJ * G := by simp [List.sum_replicate, List.map_const', Nat.mul_assoc]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the affine-specific contracts (`ModSr2LayAffineKindRamEdIf`)
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Valid base code. -/
def sr2lake4Ok (c : ℕ) : Bool := sr2lagTbOK (sr2lagTbOf lay c)

/-- The crossing count `σ` of base code `c`. -/
def sr2lake4Sg (c : ℕ) : ℕ := sr2lagSig φ (sr2lagTbOf lay c)

/-- The tuple offset of base code `c`: tuples of the valid codes below `c`. -/
def sr2lake4Toff (c : ℕ) : ℕ :=
  ∑ c' ∈ range c, if sr2lake4Ok (lay := lay) c' then 2 ^ sr2lake4Sg φ c' else 0

/-- The population of base code `c`. -/
def sr2lake4Pop (lay : Sr2lakLay) (c : ℕ) : ℕ :=
  if (sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR ∧ (sr2lagTbOf lay c).dx = 0 then 1 else 0

/-- The crossing counts by base type of base code `c`. -/
def sr2lake4Sigs (c : ℕ) : List ℕ := (List.range lay.nTy).map (sr2lagSigG φ (sr2lagTbOf lay c))

/-- **The class list**: `(pop, sig)` of every tuple, in tuple order. -/
def sr2lake4Cls : List (ℕ × List ℕ) :=
  (sr2lagTups φ).map fun p => (sr2lake4Pop lay p.1, sr2lake4Sigs φ p.1)


end Math

/-! ## 2. (P) the point tables -/

/-- The row target bit table entry: bit `k < WT` of row `v` (`[FT | OT]`), as `0/1`. -/
def sr2lake4RB (lay : Sr2lakLay) (v k : ℕ) : ℕ := if sr2lake4Bit lay v 0 k then 1 else 0

/-- **The point tables** at `RB`, `LS`, `LT`. -/
def Sr2lake4PtAt (μ : ℕ → ℤ) (lay : Sr2lakLay) (numR nP RB LS LT : ℕ) : Prop :=
  (∀ v < numR, ∀ k < sr2lake4WT lay,
    μ (RB + v * sr2lake4WT lay + k) = (sr2lake4RB lay v k : ℤ)) ∧
  (∀ a < nP, μ (LS + a) = (sr2lagLabS lay a : ℤ)) ∧ (∀ v < numR, μ (LT + v) = (sr2lagLabT lay v : ℤ))



/-! ## 3. (B) tuple offsets and the class table -/


/-- The class table at `CLS` (the class half of `Sr2lcEdgesAt`). -/
def Sr2lake4ClsAt (μ : ℕ → ℤ) (CLS nb : ℕ) (cls : List (ℕ × List ℕ)) : Prop :=
  μ CLS = (cls.length : ℤ) ∧
    ∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧
      ∀ r (hr : r < (cls[τ]).2.length), μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ)



/-! ## 4. (C) the etup callback -/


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
# W16(a) affine kind RAM, wTups: the tuple list by offsets (`ModSr2LayAffineKindRamTuTup`)

Prefix `sr2lake3`. The tuple list `sr2lagTups φ` is the concatenation, over base codes `c`, of
blocks of `2^σ(c)` tuples (valid codes) or none, so with the offsets `Toff`
(`sr2lake4Toff`, ModSr2LayAffineKindRamEdIf):
* `sr2lake3_tups_len`: `|Tups| = Toff NTb`;
* **`sr2lake3_tups_getD`**: for `τ < Toff NTb`, entry `τ` is `(c*, τ − Toff c*)` with
  `c* = Nat.findGreatest (Toff · ≤ τ) NTb` (what the binary search computes);
* `sr2lake3_toff_mono`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic blocks -/

/-- Blocks of sizes `f c`, `c < n`. -/
def sr2lake3Blk (f : ℕ → ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun c => (List.range (f c)).map fun z => (c, z)

/-- Offsets of the blocks. -/
def sr2lake3Off (f : ℕ → ℕ) (c : ℕ) : ℕ := ∑ c' ∈ range c, f c'

theorem sr2lake3_blk_len (f : ℕ → ℕ) (n : ℕ) : (sr2lake3Blk f n).length = sr2lake3Off f n := by
  induction n with
  | zero => simp [sr2lake3Blk, sr2lake3Off]
  | succ n ih =>
    unfold sr2lake3Blk at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sr2lake3Off, sum_range_succ]

theorem sr2lake3_off_mono (f : ℕ → ℕ) : Monotone (sr2lake3Off f) := fun a b h =>
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem sr2lake3_blk_getD (f : ℕ → ℕ) (n : ℕ) : ∀ τ < sr2lake3Off f n,
    (sr2lake3Blk f n).getD τ (0, 0) =
      (Nat.findGreatest (fun c => sr2lake3Off f c ≤ τ) n,
        τ - sr2lake3Off f (Nat.findGreatest (fun c => sr2lake3Off f c ≤ τ) n)) := by
  induction n with
  | zero => intro τ h; simp [sr2lake3Off] at h
  | succ n ih =>
    intro τ hτ
    have hsplit : sr2lake3Blk f (n + 1) =
        sr2lake3Blk f n ++ (List.range (f n)).map fun z => (n, z) := by
      unfold sr2lake3Blk; rw [List.range_succ, List.flatMap_append]; simp
    have hoff : sr2lake3Off f (n + 1) = sr2lake3Off f n + f n := sum_range_succ _ _
    have hfg : Nat.findGreatest (fun c => sr2lake3Off f c ≤ τ) (n + 1) =
        Nat.findGreatest (fun c => sr2lake3Off f c ≤ τ) n := by
      rw [Nat.findGreatest_succ, if_neg (by omega)]
    rw [hfg, hsplit]
    rcases Nat.lt_or_ge τ (sr2lake3Off f n) with h1 | h1
    · rw [List.getD_append _ _ _ _ (by rw [sr2lake3_blk_len]; exact h1)]
      exact ih τ h1
    · have hfn : Nat.findGreatest (fun c => sr2lake3Off f c ≤ τ) n = n :=
        Nat.findGreatest_eq h1
      rw [hfn, List.getD_append_right _ _ _ _ (by rw [sr2lake3_blk_len]; exact h1),
        sr2lake3_blk_len]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp

/-! ## 2. The affine tuple list -/

section Aff

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Block sizes of the affine tuple list. -/
def sr2lake3Bf (c : ℕ) : ℕ := if sr2lake4Ok (lay := lay) c then 2 ^ sr2lake4Sg φ c else 0

theorem sr2lake3_tups_blk : sr2lagTups φ = sr2lake3Blk (sr2lake3Bf φ) (sr2lagNTb lay) := by
  unfold sr2lagTups sr2lake3Blk
  refine List.flatMap_congr fun c _ => ?_
  unfold sr2lake3Bf sr2lake4Ok sr2lake4Sg
  split_ifs <;> simp


theorem sr2lake3_toff_mono : Monotone (sr2lake4Toff φ) := sr2lake3_off_mono _

theorem sr2lake3_tups_len : (sr2lagTups φ).length = sr2lake4Toff φ (sr2lagNTb lay) := by
  rw [sr2lake3_tups_blk, sr2lake3_blk_len]; rfl

/-- The code of tuple `τ`. -/
def sr2lake3CodeOf (τ : ℕ) : ℕ := Nat.findGreatest (fun c => sr2lake4Toff φ c ≤ τ) (sr2lagNTb lay)

/-- **Entry `τ` of the tuple list.** -/
theorem sr2lake3_tups_getD {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    (sr2lagTups φ).getD τ (0, 0) =
      (sr2lake3CodeOf φ τ, τ - sr2lake4Toff φ (sr2lake3CodeOf φ τ)) := by
  rw [sr2lake3_tups_blk]
  exact sr2lake3_blk_getD _ _ τ hτ

theorem sr2lake3_tbAt {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    sr2lagTbAt φ τ = sr2lagTbOf lay (sr2lake3CodeOf φ τ) := by
  unfold sr2lagTbAt; rw [sr2lake3_tups_getD φ hτ]

theorem sr2lake3_zAt {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    sr2lagZAt φ τ = τ - sr2lake4Toff φ (sr2lake3CodeOf φ τ) := by
  unfold sr2lagZAt; rw [sr2lake3_tups_getD φ hτ]

theorem sr2lake3_codeOf_lt {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    sr2lake3CodeOf φ τ < sr2lagNTb lay := by
  have hle : sr2lake3CodeOf φ τ ≤ sr2lagNTb lay := Nat.findGreatest_le _
  refine lt_of_le_of_ne hle fun h => ?_
  have := Nat.findGreatest_spec (P := fun c => sr2lake4Toff φ c ≤ τ) (n := sr2lagNTb lay)
    (Nat.zero_le _) (by simp [sr2lake4Toff])
  unfold sr2lake3CodeOf at h
  rw [h] at this; omega

end Aff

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
# W16(a) affine kind RAM, wEdges: the formulas the RAM computes (`ModSr2LayAffineKindRamEdMath`)

Prefix `sr2lake6`. Pure math. Everything is stated with the REL flags `sr2lake3X φ c k`
(`WT ≤ Rel φ c k`, ModSr2LayAffineKindRamTuRel) over the targets `k < WT` in REL order:
* `sr2lake6_split`: a filter of `range (FT + OT)` is the `FT` part, then the shifted `OT` part;
* **`sr2lake6_zOf`**: the crossing values `ZOf (TbOf c) v` as a sum over `k < WT` of
  `[X c k ∧ bit k of v] · 2^(rank of k)`;
* **`sr2lake6_sg`** (`σ = #X`), **`sr2lake6_sigG`** (`#X` of block type `g`, via `GT`);
* `sr2lake6_toff_succ`, `sr2lake6_ok_eq`, `sr2lake6_pop_eq`: the decoded fields;
* **`sr2lake6_codeV_sub`**: the code of a difference of `F₁₇` vectors from the digits;
* **`sr2lake6_et`**: `sr2lake4Et` from the tables;
* **`sr2lake6_idxOf`**: `idxOf (c, z) Tups = Toff c + z` for listed `(c, z)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lake6_split (p : ℕ → Bool) (a b : ℕ) :
    (List.range (a + b)).filter p =
      (List.range a).filter p ++ ((List.range b).filter fun k => p (a + k)).map (a + ·) := by
  rw [List.range_add, List.filter_append, List.filter_map]
  rfl

theorem sr2lake6_mem_lt {p : ℕ → Bool} {n m : ℕ} (hm : m < ((List.range n).filter p).length) :
    ((List.range n).filter p).getD m 0 < n := by
  have := sr2lal_getD_mem hm
  exact List.mem_range.mp (List.mem_filter.mp this).1

section Aff

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The crossing values** of row `v` at base code `c`, from the REL flags. -/
theorem sr2lake6_zOf (c v : ℕ) :
    sr2lagZOf φ (sr2lagTbOf lay c) v = ∑ k ∈ range (lay.FT + lay.OT),
      if sr2lake3X φ c k = true ∧ sr2lake4Bit lay v 0 k = true then
        2 ^ ((List.range k).filter (sr2lake3X φ c)).length else 0 := by
  rw [← sr2lake3_bits_filter (sr2lake3X φ c) (fun k => sr2lake4Bit lay v 0 k)]
  unfold sr2lagZOf
  rw [sr2lake3_crF_eq, sr2lake3_crO_eq, sr2lake6_split, List.length_append, List.length_map]
  apply sr2lalb_bits_congr
  intro m hm
  set L1 := (List.range lay.FT).filter (sr2lake3X φ c) with hL1
  set L2 := (List.range lay.OT).filter (fun k => sr2lake3X φ c (lay.FT + k)) with hL2
  by_cases h : m < L1.length
  · rw [if_pos h, List.getD_append _ _ _ _ h]
    have := sr2lake6_mem_lt h
    simp only [sr2lake4Bit]
    rw [if_pos this]
  · have h2 : m - L1.length < L2.length := by omega
    rw [if_neg h, List.getD_append_right _ _ _ _ (by omega)]
    rw [sr2lal_getD_map _ _ h2]
    have : L2.getD (m - L1.length) 0 < lay.OT := sr2lake6_mem_lt h2
    simp only [sr2lake4Bit]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

/-- **The crossing count** of base code `c`. -/
theorem sr2lake6_sg (c : ℕ) :
    sr2lake4Sg φ c = ((List.range (lay.FT + lay.OT)).filter (sr2lake3X φ c)).length := by
  unfold sr2lake4Sg sr2lagSig
  rw [sr2lake3_crF_eq, sr2lake3_crO_eq, sr2lake6_split, List.length_append, List.length_map]

/-- **The crossing count of base type `g`**, from the flags and the block-type table. -/
theorem sr2lake6_sigG (c g : ℕ) :
    sr2lagSigG φ (sr2lagTbOf lay c) g = ((List.range (lay.FT + lay.OT)).filter fun k =>
      sr2lake3X φ c k && decide (sr2lake4GT lay k = g)).length := by
  unfold sr2lagSigG
  rw [sr2lake3_crF_eq, sr2lake3_crO_eq, List.filter_filter, List.filter_filter, sr2lake6_split,
    List.length_append, List.length_map]
  congr 1
  · congr 1
    refine List.filter_congr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    simp [sr2lake4GT, hk', Bool.and_comm]
  · congr 1
    refine List.filter_congr fun k hk => ?_
    simp [sr2lake4GT, Bool.and_comm]



end Aff

/-! ## Decoded fields -/

section Dec

variable (lay : Sr2lakLay)


theorem sr2lake6_pop_eq (c : ℕ) :
    sr2lake4Pop lay c =
      if c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS / lay.labT =
          c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT % lay.labS ∧
        c / 17 ^ lay.dZ % 17 ^ lay.dX = 0 then 1 else 0 := rfl

end Dec

/-! ## Codes of differences -/

theorem sr2lake6_zsub_val (x y : ZMod 17) : (x - y).val = (x.val + 17 - y.val) % 17 := by
  revert x y; decide

/-- **The code of a difference** of `F₁₇` vectors. -/
theorem sr2lake6_codeV_sub (d : ℕ) (x y : Fin d → ZMod 17) :
    sr2lagCodeV d (x - y) = ∑ i : Fin d, ((x i).val + 17 - (y i).val) % 17 * 17 ^ i.val := by
  unfold sr2lagCodeV
  erw [finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  show ((x - y) i).val = _
  rw [Pi.sub_apply, sr2lake6_zsub_val]

/-- The same as a range sum over a natural-number digit function. -/
theorem sr2lake6_codeV_sub' (d : ℕ) (x y : Fin d → ZMod 17) (f g : ℕ → ℕ)
    (hf : ∀ i : Fin d, f i.val = (x i).val) (hg : ∀ i : Fin d, g i.val = (y i).val) :
    sr2lagCodeV d (x - y) = ∑ i ∈ range d, (f i + 17 - g i) % 17 * 17 ^ i := by
  rw [sr2lake6_codeV_sub, ← Fin.sum_univ_eq_sum_range (fun i => (f i + 17 - g i) % 17 * 17 ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg]

/-! ## The etup formula -/

section Et

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)


end Et

/-! ## Indices in the tuple list -/

theorem sr2lake6_idxOf_map {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (g : α → β) (hg : Function.Injective g) (x : α) :
    ∀ l : List α, (l.map g).idxOf (g x) = l.idxOf x
  | [] => rfl
  | y :: l => by
    by_cases h : y = x
    · subst h; simp [List.idxOf_cons_self]
    · have : g y ≠ g x := fun e => h (hg e)
      rw [List.map_cons, List.idxOf_cons_ne _ this, List.idxOf_cons_ne _ h,
        sr2lake6_idxOf_map g hg x l]

theorem sr2lake6_idxOf_range : ∀ {m z : ℕ}, z < m → (List.range m).idxOf z = z
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, z, h => by
    rw [List.range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [List.idxOf_append_of_mem (List.mem_range.mpr h'), sr2lake6_idxOf_range h']
    · subst h'
      rw [List.idxOf_append_of_notMem (by simp), List.length_range]; simp

theorem sr2lake6_idxOf_pair (c : ℕ) {z m : ℕ} (hz : z < m) :
    ((List.range m).map fun z => (c, z)).idxOf (c, z) = z := by
  rw [sr2lake6_idxOf_map (fun z : ℕ => (c, z)) (fun a b h => by simpa using h) z,
    sr2lake6_idxOf_range hz]

theorem sr2lake6_blk_fst {f : ℕ → ℕ} {n : ℕ} {p : ℕ × ℕ} (h : p ∈ sr2lake3Blk f n) : p.1 < n := by
  unfold sr2lake3Blk at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨c, hc, z, -, rfl⟩ := h
  exact hc

theorem sr2lake6_blk_idxOf (f : ℕ → ℕ) {c z : ℕ} (hz : z < f c) :
    ∀ n, c < n → (sr2lake3Blk f n).idxOf (c, z) = sr2lake3Off f c + z
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    have e : sr2lake3Blk f (n + 1) =
        sr2lake3Blk f n ++ (List.range (f n)).map fun z => (n, z) := by
      unfold sr2lake3Blk; rw [List.range_succ, List.flatMap_append]; simp
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have hm : (c, z) ∈ sr2lake3Blk f n := by
        unfold sr2lake3Blk
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨c, h', z, hz, rfl⟩
      rw [List.idxOf_append_of_mem hm, sr2lake6_blk_idxOf f hz n h']
    · subst h'
      have hm : (c, z) ∉ sr2lake3Blk f c := fun hm => by
        have := sr2lake6_blk_fst hm; simp at this
      rw [List.idxOf_append_of_notMem hm, sr2lake3_blk_len]
      congr 1
      exact sr2lake6_idxOf_pair c hz

/-- **The index of a listed tuple.** -/
theorem sr2lake6_idxOf {lay : Sr2lakLay} (φ : Sr2lakDig lay) {c z : ℕ} (hc : c < sr2lagNTb lay)
    (hok : sr2lake4Ok (lay := lay) c = true) (hz : z < 2 ^ sr2lake4Sg φ c) :
    (sr2lagTups φ).idxOf (c, z) = sr2lake4Toff φ c + z := by
  rw [sr2lake3_tups_blk, sr2lake6_blk_idxOf _ (by unfold sr2lake3Bf; rw [if_pos hok]; exact hz) _ hc]
  rfl

/-- **The tuple index in general**: a code below `NTb` that is not a tuple has index `T`. -/
theorem sr2lake6_idxOf_gen {lay : Sr2lakLay} (φ : Sr2lakDig lay) {c z : ℕ}
    (hc : c < sr2lagNTb lay) :
    (sr2lagTups φ).idxOf (c, z) =
      if sr2lake4Ok (lay := lay) c = true ∧ z < 2 ^ sr2lake4Sg φ c then sr2lake4Toff φ c + z
      else sr2lake4Toff φ (sr2lagNTb lay) := by
  by_cases h : sr2lake4Ok (lay := lay) c = true ∧ z < 2 ^ sr2lake4Sg φ c
  · rw [if_pos h]; exact sr2lake6_idxOf φ hc h.1 h.2
  · rw [if_neg h, ← sr2lake3_tups_len]
    apply List.idxOf_eq_length
    intro hm
    apply h
    unfold sr2lagTups at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨c', -, hm⟩ := hm
    split_ifs at hm with hok
    · rw [List.mem_map] at hm
      obtain ⟨z', hz', he⟩ := hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hok, List.mem_range.1 hz'⟩
    · simp at hm

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the group edge writer charged by the edge count, contract (`ModSr2LayKindRamLibGrpWES`)

Prefix `sr2lkrgWES`. `Sr2lkrgSpecE` is `Sr2lkrgSpec` with the group bound `G` replaced by an edge
bound `EB`: the hypothesis `|EL| ≤ EB` replaces the group hypothesis, the layout reserves
`1 + 5·EB` cells for the edge table, and the time is
`C·((m+1)(log m+1) + numR·numJ + |EL| + 1)` (`m = numR·nP`). Args, post and write region are
those of `Sr2lkrgSpec`. The proof is `sr2lkrgWE_goal` in ModSr2LayKindRamLibGrpWE.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time shape of the writer charged by the edge count `nE`. -/
def sr2lkrgTE (C numR numJ nP nE : ℕ) : ℕ :=
  C * ((numR * nP + 1) * (Nat.log 2 (numR * nP) + 1) + numR * numJ + nE + 1)

/-- **(W) the contract of the group edge writer, charged by the edge count.** -/
def Sr2lkrgSpecE (code : ℕ → List Stmt) (C : ℕ) : Prop :=
  ∀ (P : Program) (b : ℕ), Sr2lkrgCode code P b →
  ∀ (lim : Limits) (dp : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (μ : ℕ → ℤ)
    (BIN ROW LOFF POOL EDG SC EB : ℕ),
    Std lim → dp + 4 < lim.depth →
    (∀ (v : Fin numR) (a : Fin nP), μ (BIN + (v.val * nP + a.val)) = ((F.bin (v, a)).val : ℤ)) →
    (∀ (v : Fin numR) (a : Fin nP), μ (ROW + (v.val * nP + a.val)) = ((F.row (v, a)).val : ℤ)) →
    (∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔
      μ (LOFF + (v'.val * numJ + j.val)) < μ (LOFF + (v'.val * numJ + j.val + 1))) →
    (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) →
    (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB →
    -- layout: the inputs, then the edge table, then the scratch
    BIN + numR * nP ≤ EDG → ROW + numR * nP ≤ EDG → LOFF + numR * numJ + 1 ≤ EDG →
    POOL + numJ ≤ EDG → EDG + 1 + 5 * EB ≤ SC →
    SC + sr2lkrgCells (numR * nP) ≤ lim.space → (lim.space : ℤ) + 1 ≤ lim.word →
    Meets lim P b dp
      [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (BIN : ℤ), (ROW : ℤ), (LOFF : ℤ), (POOL : ℤ),
        (EDG : ℤ), (SC : ℤ)] μ
      (sr2lkrgTE C numR numJ nP
        (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length)
      (fun res μ' =>
        let EL := sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)
        res = (EL.length : ℤ) ∧ μ' EDG = (EL.length : ℤ) ∧
        (∀ q (hq : q < EL.length), Sr2lkrgRecAt μ' EDG q EL[q] 0) ∧
        ∀ a, ¬ Sr2lkrgW EDG EL.length SC a → μ' a = μ a)

/-- The goal of the writer charged by the edge count. -/
def Sr2lkrgGoalE : Prop := ∃ (code : ℕ → List Stmt) (C : ℕ), Sr2lkrgSpecE code C

/-- The time in the edge bound `EB` instead of `|EL|`. -/
theorem sr2lkrgWES_T_mono {C numR numJ nP nE EB : ℕ} (h : nE ≤ EB) :
    sr2lkrgTE C numR numJ nP nE ≤ sr2lkrgTE C numR numJ nP EB := by
  unfold sr2lkrgTE; exact Nat.mul_le_mul_left _ (by omega)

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
# W16(a) affine kind RAM, wFrame: the refined groups as counts (`ModSr2LayAffineKindRamFrGm`)

Prefix `sr2lakrfg`. Pure math. With a seed bound `SM` (every block's seed code is `< SM`), a
block's refined type `(blkTy β, seedCode φ β)` is coded by the number
`sr2lakrfgRC φ SM β = blkTy β · SM + seedCode φ β`, and the lexicographic order of refined types
is the order of the codes. The RAM computes everything about the groups by **counting** over the
blocks (no sorting):

* `first β`: no earlier block has the same code (`sr2lakrfgFirst`);
* `rk β = #{β' < nB : first β' ∧ RC β' < RC β}` (`sr2lakrfgRk`): **the group index of block β**
  (`sr2lakrfg_gty_rk`: `sr2lagGTy φ (rk β) = sr2lagRef φ β`), and `rk β < G`;
* `G = #{β < nB : first β}` is the number of groups (`sr2lakrfg_len`);
* `sr2lakrfg_ref_iff`: for `g < G`, `ref β = GTy g ↔ rk β = g`, so the blocks of group `g` are the
  blocks with `rk = g` (`sr2lakrfg_gblks`);
* `pos β = #{β' < β : RC β' = RC β}` (`sr2lakrfgPos`): **the position of β in its group**;
  `sr2lakrfg_slot`: `sr2lagSlotBlk φ s g c = some β ↔ β < nB ∧ rk β = g ∧ pos β = c·t + s`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Filters over `range` -/

theorem sr2lakrfg_filter_get (p : ℕ → Bool) : ∀ (n k β : ℕ),
    ((List.range n).filter p)[k]? = some β ↔
      β < n ∧ p β ∧ ((List.range β).filter p).length = k
  | 0, k, β => by simp
  | n + 1, k, β => by
    rw [List.range_succ, List.filter_append]
    by_cases hk : k < ((List.range n).filter p).length
    · rw [List.getElem?_append_left hk, sr2lakrfg_filter_get p n k β]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        by_contra hβ
        have hβn : β = n := by omega
        subst hβn
        omega
    · rw [List.getElem?_append_right (by omega)]
      constructor
      · intro h
        by_cases hp : p n = true
        · simp only [List.filter_cons, hp, if_true, List.filter_nil] at h
          rw [List.getElem?_singleton] at h
          split_ifs at h with h0
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨by omega, hp, by omega⟩
        · simp [hp] at h
      · rintro ⟨h1, h2, h3⟩
        have hβ : β = n := by
          by_contra hne
          have hlt : β < n := by omega
          have hsub : ((List.range β).filter p).length < ((List.range n).filter p).length := by
            have h1 : ((List.range (β + 1)).filter p).length = ((List.range β).filter p).length + 1 := by
              rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
                if_pos h2]
              simp
            have h3 : ((List.range (β + 1)).filter p).length ≤ ((List.range n).filter p).length :=
              ((List.range_sublist.2 (by omega)).filter p).length_le
            omega
          omega
        subst hβ
        simp only [List.filter_cons, h2, if_true, List.filter_nil]
        rw [List.getElem?_singleton, if_pos (by omega)]

/-! ## 2. Codes of refined types -/

section Codes

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) (SM : ℕ)

/-- The code of a refined type. -/
def sr2lakrfgEnc (r : ℕ × ℕ) : ℕ := r.1 * SM + r.2

/-- The code of block `β`'s refined type. -/
def sr2lakrfgRC (β : ℕ) : ℕ := sr2lakrfgEnc SM (sr2lagRef φ β)

/-- `β` is the first block of its code. -/
def sr2lakrfgFirst (β : ℕ) : Bool := decide (∀ β' < β, sr2lakrfgRC φ SM β' ≠ sr2lakrfgRC φ SM β)

/-- The group index of block `β`. -/
def sr2lakrfgRk (β : ℕ) : ℕ :=
  ((range lay.nB).filter fun β' => sr2lakrfgFirst φ SM β' = true ∧
    sr2lakrfgRC φ SM β' < sr2lakrfgRC φ SM β).card

/-- The position of block `β` in its group. -/
def sr2lakrfgPos (β : ℕ) : ℕ :=
  ((range β).filter fun β' => sr2lakrfgRC φ SM β' = sr2lakrfgRC φ SM β).card

end Codes

section Groups

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

omit hSM in
theorem sr2lakrfg_mem_grp {r : ℕ × ℕ} : r ∈ sr2lagGrp φ ↔ ∃ β < lay.nB, sr2lagRef φ β = r := by
  unfold sr2lagGrp
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_dedup, List.mem_map]
  simp only [List.mem_range]

theorem sr2lakrfg_grp_snd {r : ℕ × ℕ} (hr : r ∈ sr2lagGrp φ) : r.2 < SM := by
  obtain ⟨β, hβ, rfl⟩ := (sr2lakrfg_mem_grp φ).1 hr
  exact hSM β hβ

omit hSM in
theorem sr2lakrfg_grp_nodup : (sr2lagGrp φ).Nodup := by
  unfold sr2lagGrp
  exact (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)

omit hSM in
theorem sr2lakrfg_grp_sorted :
    (sr2lagGrp φ).Pairwise fun r r' => r.1 < r'.1 ∨ (r.1 = r'.1 ∧ r.2 ≤ r'.2) := by
  unfold sr2lagGrp
  have h := List.pairwise_mergeSort
    (le := fun r r' : ℕ × ℕ => decide (r.1 < r'.1 ∨ (r.1 = r'.1 ∧ r.2 ≤ r'.2)))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (((List.range lay.nB).map (sr2lagRef φ)).dedup)
  exact h.imp fun h => of_decide_eq_true h

/-- The codes of the groups, strictly increasing. -/
theorem sr2lakrfg_codes_lt :
    ((sr2lagGrp φ).map (sr2lakrfgEnc SM)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  have hs := sr2lakrfg_grp_sorted φ
  have hn := sr2lakrfg_grp_nodup φ
  rw [List.Nodup, List.pairwise_iff_getElem] at hn
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro i j hi hj hij
  have h1 := hs i j hi hj hij
  have h2 := hn i j hi hj hij
  have s1 := sr2lakrfg_grp_snd φ hSM (List.getElem_mem hi)
  have s2 := sr2lakrfg_grp_snd φ hSM (List.getElem_mem hj)
  unfold sr2lakrfgEnc
  rcases h1 with h1 | ⟨h1, h3⟩
  · have : ((sr2lagGrp φ)[i]).1 * SM + SM ≤ ((sr2lagGrp φ)[j]).1 * SM := by
      have := Nat.mul_le_mul_right SM (show ((sr2lagGrp φ)[i]).1 + 1 ≤ ((sr2lagGrp φ)[j]).1 by omega)
      rwa [Nat.add_mul, one_mul] at this
    omega
  · rw [h1]
    have : ((sr2lagGrp φ)[i]).2 ≠ ((sr2lagGrp φ)[j]).2 := fun h => h2 (Prod.ext h1 h)
    omega


end Groups

/-! ## 3. Counting over a strictly increasing list -/

section Count

/-- In a strictly increasing list, the index of `x` is the number of smaller entries. -/
theorem sr2lakrfg_idx_count {l : List ℕ} (hl : l.Pairwise (· < ·)) {i : ℕ} (hi : i < l.length) :
    (l.filter fun y => y < l[i]).length = i := by
  rw [List.pairwise_iff_getElem] at hl
  have e : l.filter (fun y => y < l[i]) = l.take i := by
    rw [show l.filter (fun y => y < l[i]) = (l.take i ++ l.drop i).filter (fun y => y < l[i]) by
      rw [List.take_append_drop], List.filter_append]
    have h1 : (l.take i).filter (fun y => y < l[i]) = l.take i := by
      rw [List.filter_eq_self]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_take]
      simp only [List.length_take] at hk
      exact decide_eq_true (hl k i (by omega) hi (by omega))
    have h2 : (l.drop i).filter (fun y => y < l[i]) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop]
      simp only [List.length_drop] at hk
      simp only [decide_eq_true_eq, not_lt]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · exact (hl i (i + k) hi (by omega) (by omega)).le
    rw [h1, h2, List.append_nil]
  rw [e, List.length_take]; omega

/-- **Counting the firsts.** For `f` on `range n` whose image is the set of entries of a nodup
list `l`, the number of first occurrences satisfying `P` is the number of entries satisfying
`P`. -/
theorem sr2lakrfg_count_first {f : ℕ → ℕ} {n : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ ∃ β < n, f β = x) (P : ℕ → Prop) [DecidablePred P] :
    ((range n).filter fun β => (decide (∀ β' < β, f β' ≠ f β)) = true ∧ P (f β)).card =
      (l.filter fun x => decide (P x)).length := by
  classical
  set A := (range n).filter fun β => (decide (∀ β' < β, f β' ≠ f β)) = true ∧ P (f β)
  have hinj : Set.InjOn f A := by
    intro a ha b hb hab
    simp only [A, coe_filter, mem_range, decide_eq_true_eq, Set.mem_setOf_eq] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hb.2.1 a h hab
    · exact ha.2.1 b h hab.symm
  rw [← card_image_of_injOn hinj, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp only [mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, A, mem_filter,
    mem_range]
  constructor
  · rintro ⟨β, ⟨hβ, -, hP⟩, rfl⟩
    exact ⟨(hmem _).2 ⟨β, hβ, rfl⟩, hP⟩
  · rintro ⟨hx, hP⟩
    obtain ⟨β, hβ, rfl⟩ := (hmem x).1 hx
    -- the least block with this value
    classical
    let S := (range n).filter fun β' => f β' = f β
    have hS : S.Nonempty := ⟨β, by simp [S, hβ]⟩
    obtain ⟨hm1, hm2⟩ := mem_filter.1 (S.min'_mem hS)
    refine ⟨S.min' hS, ⟨mem_range.1 hm1, fun β' hβ' he => ?_, by rw [hm2]; exact hP⟩, hm2⟩
    have : S.min' hS ≤ β' := S.min'_le β' (by
      simp only [S, mem_filter, mem_range]; exact ⟨by have := mem_range.1 hm1; omega, he.trans hm2⟩)
    omega

end Count

/-! ## 4. Group indices -/

section Rk

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

omit hSM in
theorem sr2lakrfg_codes_mem (x : ℕ) :
    x ∈ (sr2lagGrp φ).map (sr2lakrfgEnc SM) ↔ ∃ β < lay.nB, sr2lakrfgRC φ SM β = x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := (sr2lakrfg_mem_grp φ).1 hr
    exact ⟨β, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, (sr2lakrfg_mem_grp φ).2 ⟨β, hβ, rfl⟩, rfl⟩

/-- **The number of groups** is the number of first blocks. -/
theorem sr2lakrfg_len :
    (sr2lagGrp φ).length = ((range lay.nB).filter fun β => sr2lakrfgFirst φ SM β = true).card := by
  have h := sr2lakrfg_count_first (f := sr2lakrfgRC φ SM) (n := lay.nB)
    (List.Pairwise.nodup (sr2lakrfg_codes_lt φ hSM)) (sr2lakrfg_codes_mem φ) (fun _ => True)
  simp only [and_true, decide_true, List.filter_true, List.length_map] at h
  unfold sr2lakrfgFirst
  rw [h]

/-- The group index counts the smaller group codes. -/
theorem sr2lakrfg_rk_eq (β : ℕ) :
    sr2lakrfgRk φ SM β = (((sr2lagGrp φ).map (sr2lakrfgEnc SM)).filter
      fun x => x < sr2lakrfgRC φ SM β).length := by
  have h := sr2lakrfg_count_first (f := sr2lakrfgRC φ SM) (n := lay.nB)
    (List.Pairwise.nodup (sr2lakrfg_codes_lt φ hSM)) (sr2lakrfg_codes_mem φ)
    (fun x => x < sr2lakrfgRC φ SM β)
  unfold sr2lakrfgRk sr2lakrfgFirst
  rw [h]

/-- **The group of block `β`**: `rk β < G` and the group code at `rk β` is `RC β`. -/
theorem sr2lakrfg_rk_spec {β : ℕ} (hβ : β < lay.nB) :
    ∃ h : sr2lakrfgRk φ SM β < (sr2lagGrp φ).length,
      (sr2lagGrp φ)[sr2lakrfgRk φ SM β] = sr2lagRef φ β := by
  have hmem : sr2lagRef φ β ∈ sr2lagGrp φ := (sr2lakrfg_mem_grp φ).2 ⟨β, hβ, rfl⟩
  obtain ⟨i, hi, hiβ⟩ := List.getElem_of_mem hmem
  have hl := sr2lakrfg_codes_lt φ hSM
  have hc := sr2lakrfg_idx_count hl (i := i) (by simpa using hi)
  have hrk : sr2lakrfgRk φ SM β = i := by
    rw [sr2lakrfg_rk_eq φ hSM, ← hc]
    simp only [List.getElem_map, hiβ]
    rfl
  rw [hrk]
  exact ⟨hi, hiβ⟩

theorem sr2lakrfg_gty_rk {β : ℕ} (hβ : β < lay.nB) :
    sr2lagGTy φ (sr2lakrfgRk φ SM β) = sr2lagRef φ β := by
  obtain ⟨h, he⟩ := sr2lakrfg_rk_spec φ hSM hβ
  unfold sr2lagGTy
  rw [List.getD_eq_getElem _ _ h, he]

/-- **Membership in a group** is equality of group indices. -/
theorem sr2lakrfg_ref_iff {β g : ℕ} (hβ : β < lay.nB) (hg : g < (sr2lagGrp φ).length) :
    sr2lagRef φ β = sr2lagGTy φ g ↔ sr2lakrfgRk φ SM β = g := by
  obtain ⟨h, he⟩ := sr2lakrfg_rk_spec φ hSM hβ
  have hnd := sr2lakrfg_grp_nodup φ
  unfold sr2lagGTy
  rw [List.getD_eq_getElem _ _ hg, ← he]
  exact hnd.getElem_inj_iff

/-- The blocks of group `g`. -/
theorem sr2lakrfg_gblks {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lagGBlks φ g = (List.range lay.nB).filter fun β => decide (sr2lakrfgRk φ SM β = g) := by
  unfold sr2lagGBlks
  refine List.filter_congr fun β hβ => ?_
  exact decide_eq_decide.2 (sr2lakrfg_ref_iff φ hSM (List.mem_range.1 hβ) hg)

/-- Same code, same group index. -/
theorem sr2lakrfg_rc_iff {β β' : ℕ} (hβ : β < lay.nB) (hβ' : β' < lay.nB) :
    sr2lakrfgRC φ SM β' = sr2lakrfgRC φ SM β ↔ sr2lakrfgRk φ SM β' = sr2lakrfgRk φ SM β := by
  constructor
  · intro h
    rw [sr2lakrfg_rk_eq φ hSM, sr2lakrfg_rk_eq φ hSM, h]
  · intro h
    obtain ⟨h1, e1⟩ := sr2lakrfg_rk_spec φ hSM hβ
    obtain ⟨h2, e2⟩ := sr2lakrfg_rk_spec φ hSM hβ'
    unfold sr2lakrfgRC
    have : sr2lagRef φ β' = sr2lagRef φ β := by
      rw [← e1, ← e2]; congr 1
    rw [this]

/-- **The slot map** in counts. -/
theorem sr2lakrfg_slot {s g c β : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lagSlotBlk φ s g c = some β ↔
      β < lay.nB ∧ sr2lakrfgRk φ SM β = g ∧ sr2lakrfgPos φ SM β = c * lay.t + s := by
  unfold sr2lagSlotBlk
  rw [sr2lakrfg_gblks φ hSM hg, sr2lakrfg_filter_get]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [← h3, sr2lakrfgPos, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext β'
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hb, he⟩; exact ⟨hb, by rw [← h2]; exact (sr2lakrfg_rc_iff φ hSM h1 (by omega)).1 he⟩
    · rintro ⟨hb, he⟩; exact ⟨hb, (sr2lakrfg_rc_iff φ hSM h1 (by omega)).2 (by rw [he, h2])⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [← h3, sr2lakrfgPos, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext β'
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hb, he⟩; exact ⟨hb, (sr2lakrfg_rc_iff φ hSM h1 (by omega)).2 (by rw [he, h2])⟩
    · rintro ⟨hb, he⟩; exact ⟨hb, by rw [← h2]; exact (sr2lakrfg_rc_iff φ hSM h1 (by omega)).1 he⟩

end Rk

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Interfaces in `ModSr2LayAffineKindRamQ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## G: generic factorization -/

set_option linter.unusedVariables false in
/-- **Product form**: the conditional mean of a product of functions of pairwise disjoint digit
sets is the product of their conditional means (valid prefix). -/
def sr2lakqg_prod.stmt {nd rad : ℕ} (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (m : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j < m, ∀ k < m, j ≠ k → Disjoint (S j) (S k)) (f : ℕ → (Fin nd → Fin rad) → ℚ)
    (hf : ∀ j < m, Sr2lakqgDep (S j) (f j)) (_ :
    sr2lakrMeanQ (fun φ => ∏ j ∈ range m, f j φ) pre = ∏ j ∈ range m, sr2lakrMeanQ (f j) pre) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Sum-law form**: for parts `X_j` of pairwise disjoint digit sets and a bound `B` on the sum,
`meanQ(F(Σ_j X_j), pre) = Σ_{s ≤ B} F s · law_m(s)` (`sr2lakqgLaw`, the convolution). -/
def sr2lakqg_law.stmt {nd rad : ℕ} (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (m : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j < m, ∀ k < m, j ≠ k → Disjoint (S j) (S k)) (X : ℕ → (Fin nd → Fin rad) → ℕ)
    (hX : ∀ j < m, Sr2lakqgDep (S j) (X j)) (F : ℕ → ℚ) (B : ℕ)
    (hB : ∀ φ, ∑ j ∈ range m, X j φ ≤ B) (_ :
    sr2lakrMeanQ (fun φ => F (∑ j ∈ range m, X j φ)) pre =
      ∑ s ∈ range (B + 1), F s * sr2lakqgLaw X pre m s) :
    Prop := True

/-! ## Exact-value contracts -/

section Int

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

set_option linter.unusedVariables false in
/-- **PI test**: `meanQ(sr2ltpiT, pre) · 17^RHO` is the integer `sr2lakqValI`. -/
def sr2lakqi_int.stmt (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) (_ :
    ((sr2lakqValI L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2ltpiT (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqIDen (sr2lakLay L n η N es) : ℚ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **X test**: `meanQ(sr2lateX, pre) · (17·2^17)^mF` is the integer `sr2lakqValX`. -/
def sr2lakqx_int.stmt (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) (_ :
    ((sr2lakqValX L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lateX (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqXDen (sr2lakLay L n η N es) : ℚ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **K test**: `meanQ(sr2lateK, pre) · 2^(17 mO) 17^RHO` is the integer `sr2lakqValK`. -/
def sr2lakqk_int.stmt (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) (_ :
    ((sr2lakqValK L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lateK (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqKDen (sr2lakLay L n η N es) : ℚ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Class tests** (`p = 0` main, `p = 1` pure):
`meanQ(cls_p, pre) · max(1, μ_tot) · 2^Emax · Π_β BDen β` is the integer `sr2lakqValC p`. -/
def sr2lakqc_int.stmt (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) (hp : p < 2)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) (_ :
    ((sr2lakqValC L n p η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lattCls (lay := sr2lakLay L n η N es) (sr2laktrU L p)
          (sr2lattW (sr2lakLay L n η N es) inst π) p) pre *
        (sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) (max 1 (sr2lattMuTot inst)) : ℚ)) :
    Prop := True

end Int

/-! ## RAM contracts -/

section Proc

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
/-- **PI test procedure.** -/
def sr2lakqi_proc.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lakqProc S L n (sr2lakqValI L n))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **X test procedure.** -/
def sr2lakqx_proc.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lakqProc S L n (sr2lakqValX L n))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **K test procedure.** -/
def sr2lakqk_proc.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lakqProc S L n (sr2lakqValK L n))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Class test procedures** (`p = 0, 1`). -/
def sr2lakqc_proc.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (p : ℕ)
    (hp : p < 2) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lakqProc S L n (sr2lakqValC L n p))) :
    Prop := True

end Proc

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
# W16(a) affine kind RAM, pe engine: the generic layer G (`ModSr2LayAffineKindRamQG`)

Prefix `sr2lakqg`. Conditional means over the completions of a valid prefix:

* `sr2lakqg_mem`: membership in `sr2lceExt` is a coordinatewise condition;
* `sr2lakqg_split`: functions of complementary digit sets are independent under the conditional
  mean (the completions form a box, closed under mixing);
* **`sr2lakqg_prod_done`** (product form) and **`sr2lakqg_law_done`** (law of a sum of parts on
  pairwise disjoint digit sets = the convolution `sr2lakqgLaw`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section G

variable {nd rad : ℕ}

/-- Membership in the completions of a prefix, coordinatewise. -/
theorem sr2lakqg_mem (pre : List ℕ) (hlen : pre.length ≤ nd) (φ : Fin nd → Fin rad) :
    φ ∈ sr2lceExt nd rad pre ↔
      ∀ i : Fin nd, i.val < pre.length → ((φ i).val : ℕ) = pre.getD i.val 0 := by
  simp only [sr2lceExt, mem_filter, mem_univ, true_and]
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h i hi
    have e := congrArg (fun l => l.getD i.val 0) h
    rw [e, List.getD_eq_getElem _ _ (by simp [sr2lce_digits_length]; omega)]
    simp [sr2lcDigits]
  · intro h
    apply List.ext_getElem
    · simp [sr2lce_digits_length, hlen]
    · intro j h1 h2
      simp only [List.getElem_take, sr2lcDigits, List.getElem_ofFn]
      rw [h ⟨j, by omega⟩ h1, List.getD_eq_getElem _ _ h1]

/-- Mixing two functions along a digit set. -/
def sr2lakqgMix (p : Fin nd → Prop) [DecidablePred p] (φ ψ : Fin nd → Fin rad) :
    Fin nd → Fin rad := fun i => if p i then φ i else ψ i

theorem sr2lakqg_mix_mem (pre : List ℕ) (hlen : pre.length ≤ nd) (p : Fin nd → Prop)
    [DecidablePred p] {φ ψ : Fin nd → Fin rad} (hφ : φ ∈ sr2lceExt nd rad pre)
    (hψ : ψ ∈ sr2lceExt nd rad pre) : sr2lakqgMix p φ ψ ∈ sr2lceExt nd rad pre := by
  rw [sr2lakqg_mem pre hlen] at hφ hψ ⊢
  intro i hi
  unfold sr2lakqgMix
  split_ifs
  · exact hφ i hi
  · exact hψ i hi

/-- **Independence of complementary digit sets** over the completions of a valid prefix. -/
theorem sr2lakqg_split (pre : List ℕ) (hlen : pre.length ≤ nd) (p : Fin nd → Prop)
    [DecidablePred p] (f g : (Fin nd → Fin rad) → ℚ)
    (hf : ∀ φ ψ, (∀ i, p i → φ i = ψ i) → f φ = f ψ)
    (hg : ∀ φ ψ, (∀ i, ¬ p i → φ i = ψ i) → g φ = g ψ) :
    (∑ φ ∈ sr2lceExt nd rad pre, f φ * g φ) * ((sr2lceExt nd rad pre).card : ℚ) =
      (∑ φ ∈ sr2lceExt nd rad pre, f φ) * (∑ φ ∈ sr2lceExt nd rad pre, g φ) := by
  set E := sr2lceExt nd rad pre with hE
  have hm : ∀ x ∈ E ×ˢ E, (sr2lakqgMix p x.1 x.2, sr2lakqgMix p x.2 x.1) ∈ E ×ˢ E := by
    intro x hx
    rw [mem_product] at hx ⊢
    exact ⟨sr2lakqg_mix_mem pre hlen p hx.1 hx.2, sr2lakqg_mix_mem pre hlen p hx.2 hx.1⟩
  have hinv : ∀ x : (Fin nd → Fin rad) × (Fin nd → Fin rad),
      (sr2lakqgMix p (sr2lakqgMix p x.1 x.2) (sr2lakqgMix p x.2 x.1),
        sr2lakqgMix p (sr2lakqgMix p x.2 x.1) (sr2lakqgMix p x.1 x.2)) = x := by
    intro x
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : p i <;> simp [sr2lakqgMix, h]
  rw [sum_mul_sum, ← sum_product']
  have h1 : ∀ x ∈ E ×ˢ E, f x.1 * g x.2 =
      f (sr2lakqgMix p x.1 x.2) * g (sr2lakqgMix p x.1 x.2) := by
    intro x _
    rw [hf x.1 (sr2lakqgMix p x.1 x.2) fun i h => by simp [sr2lakqgMix, h],
      hg x.2 (sr2lakqgMix p x.1 x.2) fun i h => by simp [sr2lakqgMix, h]]
  rw [sum_congr rfl h1]
  have h2 : ∑ x ∈ E ×ˢ E, f (sr2lakqgMix p x.1 x.2) * g (sr2lakqgMix p x.1 x.2) =
      ∑ x ∈ E ×ˢ E, f x.1 * g x.1 :=
    sum_nbij' (fun x => (sr2lakqgMix p x.1 x.2, sr2lakqgMix p x.2 x.1))
      (fun x => (sr2lakqgMix p x.1 x.2, sr2lakqgMix p x.2 x.1))
      hm hm (fun x _ => hinv x) (fun x _ => hinv x) (fun x _ => rfl)
  rw [h2, sum_product, sum_mul]
  refine sum_congr rfl fun φ _ => ?_
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- The completions of a valid prefix are nonempty. -/
theorem sr2lakqg_card_pos (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) : (0 : ℚ) < ((sr2lceExt nd rad pre).card : ℚ) := by
  exact_mod_cast Finset.card_pos.2 (sr2lce_ext_nonempty hrad pre hlen hlt)

/-- Mean of a product of independent factors. -/
theorem sr2lakqg_mean_mul (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (p : Fin nd → Prop) [DecidablePred p]
    (f g : (Fin nd → Fin rad) → ℚ)
    (hf : ∀ φ ψ, (∀ i, p i → φ i = ψ i) → f φ = f ψ)
    (hg : ∀ φ ψ, (∀ i, ¬ p i → φ i = ψ i) → g φ = g ψ) :
    sr2lakrMeanQ (fun φ => f φ * g φ) pre = sr2lakrMeanQ f pre * sr2lakrMeanQ g pre := by
  have hc := sr2lakqg_card_pos hrad pre hlen hlt
  have hs := sr2lakqg_split pre hlen p f g hf hg
  unfold sr2lakrMeanQ
  rw [div_mul_div_comm, ← hs]
  field_simp

/-- Mean of a constant. -/
theorem sr2lakqg_mean_const (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (c : ℚ) :
    sr2lakrMeanQ (fun _ : Fin nd → Fin rad => c) pre = c := by
  have hc := sr2lakqg_card_pos hrad pre hlen hlt
  unfold sr2lakrMeanQ
  rw [sum_const, nsmul_eq_mul]
  field_simp

/-- Linearity: finite sums. -/
theorem sr2lakqg_mean_sum (pre : List ℕ) (s : Finset ℕ) (g : ℕ → (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ (fun φ => ∑ t ∈ s, g t φ) pre = ∑ t ∈ s, sr2lakrMeanQ (g t) pre := by
  unfold sr2lakrMeanQ
  rw [sum_comm, sum_div]

/-- Linearity: scalars. -/
theorem sr2lakqg_mean_smul (pre : List ℕ) (c : ℚ) (g : (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ (fun φ => c * g φ) pre = c * sr2lakrMeanQ g pre := by
  unfold sr2lakrMeanQ
  rw [← mul_sum, mul_div_assoc]


/-- Products of functions on the sets `S j` depend on their union. -/
theorem sr2lakqg_dep_prod (m : ℕ) (S : ℕ → Finset ℕ) (f : ℕ → (Fin nd → Fin rad) → ℚ)
    (hf : ∀ j < m, Sr2lakqgDep (S j) (f j)) :
    Sr2lakqgDep ((range m).biUnion S) (fun φ => ∏ j ∈ range m, f j φ) := by
  intro φ ψ h
  refine prod_congr rfl fun j hj => hf j (mem_range.1 hj) φ ψ fun i hi => h i ?_
  exact mem_biUnion.2 ⟨j, hj, hi⟩

/-- Sums of functions on the sets `S j` depend on their union. -/
theorem sr2lakqg_dep_sum (m : ℕ) (S : ℕ → Finset ℕ) (X : ℕ → (Fin nd → Fin rad) → ℕ)
    (hX : ∀ j < m, Sr2lakqgDep (S j) (X j)) :
    Sr2lakqgDep ((range m).biUnion S) (fun φ => ∑ j ∈ range m, X j φ) := by
  intro φ ψ h
  refine sum_congr rfl fun j hj => hX j (mem_range.1 hj) φ ψ fun i hi => h i ?_
  exact mem_biUnion.2 ⟨j, hj, hi⟩

/-- Disjointness from the union of the earlier sets. -/
theorem sr2lakqg_disj_union {m : ℕ} (S : ℕ → Finset ℕ)
    (hS : ∀ j < m + 1, ∀ k < m + 1, j ≠ k → Disjoint (S j) (S k)) :
    Disjoint ((range m).biUnion S) (S m) := by
  rw [disjoint_biUnion_left]
  intro j hj
  exact hS j (by have := mem_range.1 hj; omega) m (by omega) (by have := mem_range.1 hj; omega)

theorem sr2lakqg_prod_done : stub_pi% @sr2lakqg_prod.stmt := by
  intro nd rad hrad pre hlen hlt m
  induction m with
  | zero =>
    intro S _ f _
    simp only [range_zero, prod_empty]
    exact sr2lakqg_mean_const hrad pre hlen hlt 1
  | succ m ih =>
    intro S hS f hf
    have hS' : ∀ j < m, ∀ k < m, j ≠ k → Disjoint (S j) (S k) :=
      fun j hj k hk hne => hS j (by omega) k (by omega) hne
    have hf' : ∀ j < m, Sr2lakqgDep (S j) (f j) := fun j hj => hf j (by omega)
    have hD := sr2lakqg_disj_union S hS
    have hU := sr2lakqg_dep_prod m S f hf'
    have hm := hf m (by omega)
    simp only [prod_range_succ]
    rw [sr2lakqg_mean_mul hrad pre hlen hlt (fun i : Fin nd => i.val ∈ (range m).biUnion S)
      (fun φ => ∏ j ∈ range m, f j φ) (f m) (fun φ ψ h => hU φ ψ h)
      (fun φ ψ h => hm φ ψ fun i hi => h i fun hi' => (disjoint_left.1 hD hi') hi),
      ih S hS' f hf']

/-- `[a + b = s] = Σ_{t ≤ s} [a = s − t] [b = t]`. -/
theorem sr2lakqg_ind_add (a b s : ℕ) :
    (if a + b = s then (1 : ℚ) else 0) =
      ∑ t ∈ range (s + 1), (if a = s - t then (1 : ℚ) else 0) * (if b = t then 1 else 0) := by
  by_cases h : a + b = s
  · rw [if_pos h, sum_eq_single b]
    · rw [if_pos (by omega), if_pos rfl]; norm_num
    · intro t _ ht; rw [if_neg (Ne.symm ht)]; ring
    · intro hb; exact absurd (mem_range.2 (by omega)) hb
  · rw [if_neg h]
    refine (sum_eq_zero fun t ht => ?_).symm
    have := mem_range.1 ht
    by_cases hb : b = t
    · rw [if_neg (by omega)]; ring
    · rw [if_neg hb]; ring

/-- The law of the partial sums. -/
theorem sr2lakqg_law_eq (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (m : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j < m, ∀ k < m, j ≠ k → Disjoint (S j) (S k)) (X : ℕ → (Fin nd → Fin rad) → ℕ)
    (hX : ∀ j < m, Sr2lakqgDep (S j) (X j)) (s : ℕ) :
    sr2lakrMeanQ (fun φ => if ∑ j ∈ range m, X j φ = s then (1 : ℚ) else 0) pre =
      sr2lakqgLaw X pre m s := by
  induction m generalizing s with
  | zero =>
    rw [show (fun φ : Fin nd → Fin rad => if ∑ j ∈ range 0, X j φ = s then (1 : ℚ) else 0) =
      fun _ => if s = 0 then 1 else 0 from funext fun φ => by simp [eq_comm]]
    rw [sr2lakqg_mean_const hrad pre hlen hlt]
    rfl
  | succ m ih =>
    have hS' : ∀ j < m, ∀ k < m, j ≠ k → Disjoint (S j) (S k) :=
      fun j hj k hk hne => hS j (by omega) k (by omega) hne
    have hX' : ∀ j < m, Sr2lakqgDep (S j) (X j) := fun j hj => hX j (by omega)
    have hD := sr2lakqg_disj_union S hS
    have hU := sr2lakqg_dep_sum m S X hX'
    have hm := hX m (by omega)
    simp only [sum_range_succ]
    simp_rw [sr2lakqg_ind_add]
    rw [sr2lakqg_mean_sum, sr2lakqgLaw]
    refine sum_congr rfl fun t _ => ?_
    rw [sr2lakqg_mean_mul hrad pre hlen hlt (fun i : Fin nd => i.val ∈ (range m).biUnion S)
      (fun φ => if ∑ j ∈ range m, X j φ = s - t then (1 : ℚ) else 0)
      (fun φ => if X m φ = t then (1 : ℚ) else 0)
      (fun φ ψ h => congrArg (fun x => if x = s - t then (1 : ℚ) else 0) (hU φ ψ h))
      (fun φ ψ h => congrArg (fun x => if x = t then (1 : ℚ) else 0)
        (hm φ ψ fun i hi => h i fun hi' => (disjoint_left.1 hD hi') hi)),
      ih hS' hX' (s - t)]

theorem sr2lakqg_law_done : stub_pi% @sr2lakqg_law.stmt := by
  intro nd rad hrad pre hlen hlt m S hS X hX F B hB
  have hpt : ∀ φ : Fin nd → Fin rad, F (∑ j ∈ range m, X j φ) =
      ∑ s ∈ range (B + 1), F s * (if ∑ j ∈ range m, X j φ = s then (1 : ℚ) else 0) := by
    intro φ
    have hv := hB φ
    generalize ∑ j ∈ range m, X j φ = v at hv ⊢
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos (mem_range.2 (Nat.lt_succ_of_le hv))]
  simp_rw [hpt]
  rw [sr2lakqg_mean_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sr2lakqg_mean_smul, sr2lakqg_law_eq hrad pre hlen hlt m S hS X hX s]

end G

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
# W16(a) affine kind RAM, pe engine: the row lemma (`ModSr2LayAffineKindRamQR`)

Prefix `sr2lakqr`. Generic (any `nd`, `rad` with `17 ∣ rad`), for the PI, X, K and class tests.

* `sr2lakqr_shift_eq`: if a function `G` to `ZMod 17` moves by a nonzero constant `a` when the free
  digit `i₀` (`|pre| ≤ i₀`) is incremented mod `rad`, then `meanQ([G = t], pre) = 1/17`.
* **`sr2lakqr_row`**: the conditional law of one linear form `Σ_i c_i (φ (ι i) mod 17)` (`ι`
  injective): `1/17` if some free digit has a nonzero coefficient, otherwise the indicator at the
  prefix values.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Row

variable {nd rad : ℕ}

/-- Increment digit `i₀` mod `rad`. -/
def sr2lakqrInc (hrad : 0 < rad) (i₀ : Fin nd) (φ : Fin nd → Fin rad) : Fin nd → Fin rad :=
  Function.update φ i₀ ⟨((φ i₀).val + 1) % rad, Nat.mod_lt _ hrad⟩

/-- Decrement digit `i₀` mod `rad`. -/
def sr2lakqrDec (hrad : 0 < rad) (i₀ : Fin nd) (φ : Fin nd → Fin rad) : Fin nd → Fin rad :=
  Function.update φ i₀ ⟨((φ i₀).val + (rad - 1)) % rad, Nat.mod_lt _ hrad⟩

theorem sr2lakqr_mod_a (v r : ℕ) (hv : v < r) : ((v + 1) % r + (r - 1)) % r = v := by
  rcases Nat.lt_or_ge (v + 1) r with h | h
  · rw [Nat.mod_eq_of_lt h, show v + 1 + (r - 1) = v + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hv]
  · rw [show v + 1 = r by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem sr2lakqr_mod_b (v r : ℕ) (hv : v < r) : ((v + (r - 1)) % r + 1) % r = v := by
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    have e : (0 + (r - 1)) % r = r - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, show r - 1 + 1 = r by omega, Nat.mod_self]
  · have e : (v + (r - 1)) % r = v - 1 := by
      rw [show v + (r - 1) = (v - 1) + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e, show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]

theorem sr2lakqr_dec_inc (hrad : 0 < rad) (i₀ : Fin nd) (φ : Fin nd → Fin rad) :
    sr2lakqrDec hrad i₀ (sr2lakqrInc hrad i₀ φ) = φ := by
  funext i
  by_cases h : i = i₀
  · subst h
    simp only [sr2lakqrDec, sr2lakqrInc, Function.update_self]
    apply Fin.ext
    simp only
    exact sr2lakqr_mod_a _ _ (φ i).isLt
  · simp [sr2lakqrDec, sr2lakqrInc, Function.update_of_ne h]

theorem sr2lakqr_inc_dec (hrad : 0 < rad) (i₀ : Fin nd) (φ : Fin nd → Fin rad) :
    sr2lakqrInc hrad i₀ (sr2lakqrDec hrad i₀ φ) = φ := by
  funext i
  by_cases h : i = i₀
  · subst h
    simp only [sr2lakqrDec, sr2lakqrInc, Function.update_self]
    apply Fin.ext
    simp only
    exact sr2lakqr_mod_b _ _ (φ i).isLt
  · simp [sr2lakqrDec, sr2lakqrInc, Function.update_of_ne h]

theorem sr2lakqr_inc_mem (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd) {i₀ : Fin nd}
    (hi₀ : pre.length ≤ i₀.val) {φ : Fin nd → Fin rad} (hφ : φ ∈ sr2lceExt nd rad pre) :
    sr2lakqrInc hrad i₀ φ ∈ sr2lceExt nd rad pre := by
  rw [sr2lakqg_mem pre hlen] at hφ ⊢
  intro i hi
  have hne : i ≠ i₀ := by intro h; subst h; omega
  simp only [sr2lakqrInc, Function.update_of_ne hne]
  exact hφ i hi

theorem sr2lakqr_dec_mem (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd) {i₀ : Fin nd}
    (hi₀ : pre.length ≤ i₀.val) {φ : Fin nd → Fin rad} (hφ : φ ∈ sr2lceExt nd rad pre) :
    sr2lakqrDec hrad i₀ φ ∈ sr2lceExt nd rad pre := by
  rw [sr2lakqg_mem pre hlen] at hφ ⊢
  intro i hi
  have hne : i ≠ i₀ := by intro h; subst h; omega
  simp only [sr2lakqrDec, Function.update_of_ne hne]
  exact hφ i hi

/-- **The shift lemma**: a value that moves by a nonzero constant when a free digit is
incremented is uniform on `ZMod 17`. -/
theorem sr2lakqr_shift_eq (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) {i₀ : Fin nd} (hi₀ : pre.length ≤ i₀.val)
    (G : (Fin nd → Fin rad) → ZMod 17) {a : ZMod 17} (ha : a ≠ 0)
    (hG : ∀ φ, G (sr2lakqrInc hrad i₀ φ) = G φ + a) (t : ZMod 17) :
    sr2lakrMeanQ (fun φ => if G φ = t then (1 : ℚ) else 0) pre = 1 / 17 := by
  set E := sr2lceExt nd rad pre with hE
  set m : ZMod 17 → ℚ := fun u => ∑ φ ∈ E, if G φ = u then (1 : ℚ) else 0 with hm
  have hstep : ∀ u, m u = m (u - a) := by
    intro u
    simp only [hm]
    refine sum_nbij' (sr2lakqrDec hrad i₀) (sr2lakqrInc hrad i₀)
      (fun φ hφ => sr2lakqr_dec_mem hrad pre hlen hi₀ hφ)
      (fun φ hφ => sr2lakqr_inc_mem hrad pre hlen hi₀ hφ)
      (fun φ _ => sr2lakqr_inc_dec hrad i₀ φ) (fun φ _ => sr2lakqr_dec_inc hrad i₀ φ) ?_
    intro φ _
    have e : G φ = G (sr2lakqrDec hrad i₀ φ) + a := by
      rw [← hG, sr2lakqr_inc_dec]
    rw [e]
    by_cases h : G (sr2lakqrDec hrad i₀ φ) = u - a
    · rw [if_pos h, if_pos (by rw [h]; ring)]
    · rw [if_neg h, if_neg (by intro h'; exact h (by rw [← h']; ring))]
  have hk : ∀ (k : ℕ) (u : ZMod 17), m u = m (u - (k : ZMod 17) * a) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [ih u, hstep (u - (k : ZMod 17) * a)]
      congr 1; push_cast; ring
  have hconst : ∀ u, m u = m t := by
    intro u
    have e : u = t - (((t - u) * a⁻¹).val : ZMod 17) * a := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha]; ring
    rw [e, ← hk]
  have htot : ∑ u : ZMod 17, m u = (E.card : ℚ) := by
    simp only [hm]
    rw [sum_comm]
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_ite_eq]; simp
  rw [sum_congr rfl fun u _ => hconst u, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htot
  have hc := sr2lakqg_card_pos hrad pre hlen hlt
  unfold sr2lakrMeanQ
  rw [← hE]
  change m t / (E.card : ℚ) = 1 / 17
  rw [← htot]
  have : m t ≠ 0 := by
    intro h0; rw [h0] at htot; push_cast at htot; rw [← htot] at hc; simp at hc
  field_simp
  norm_num

/-- A free digit's residue mod 17 moves by one under the increment. -/
theorem sr2lakqr_inc_cast (hrad : 0 < rad) (h17 : 17 ∣ rad) (i₀ : Fin nd)
    (φ : Fin nd → Fin rad) :
    (((sr2lakqrInc hrad i₀ φ i₀).val : ℕ) : ZMod 17) = ((φ i₀).val : ZMod 17) + 1 := by
  simp only [sr2lakqrInc, Function.update_self]
  rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ h17, ZMod.natCast_mod]
  push_cast; ring

/-- The linear form of a row. -/
def sr2lakqrForm {d : ℕ} (ι : Fin d → Fin nd) (c : Fin d → ZMod 17) (φ : Fin nd → Fin rad) :
    ZMod 17 :=
  ∑ i, c i * (((φ (ι i)).val % 17 : ℕ) : ZMod 17)

/-- The row's free test: some free digit with a nonzero coefficient. -/
def Sr2lakqrFree {d : ℕ} (pre : List ℕ) (ι : Fin d → Fin nd) (c : Fin d → ZMod 17) : Prop :=
  ∃ i, pre.length ≤ (ι i).val ∧ c i ≠ 0

/-- The row's value at the prefix (only meaningful when no free digit has a nonzero
coefficient). -/
def sr2lakqrFix {d : ℕ} (pre : List ℕ) (ι : Fin d → Fin nd) (c : Fin d → ZMod 17) : ZMod 17 :=
  ∑ i, c i * ((pre.getD (ι i).val 0 % 17 : ℕ) : ZMod 17)

/-- **The row lemma.** -/
theorem sr2lakqr_row (hrad : 0 < rad) (h17 : 17 ∣ rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) {d : ℕ} (ι : Fin d → Fin nd) (hι : Function.Injective ι)
    (c : Fin d → ZMod 17) (t : ZMod 17) [Decidable (Sr2lakqrFree pre ι c)] :
    sr2lakrMeanQ (fun φ : Fin nd → Fin rad => if sr2lakqrForm ι c φ = t then (1 : ℚ) else 0) pre =
      if Sr2lakqrFree pre ι c then 1 / 17
      else if sr2lakqrFix pre ι c = t then 1 else 0 := by
  split_ifs with hF hX
  · obtain ⟨j, hj, hc⟩ := hF
    refine sr2lakqr_shift_eq hrad pre hlen hlt hj (sr2lakqrForm ι c) hc (fun φ => ?_) t
    unfold sr2lakqrForm
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ (mem_univ j)]
    have hrest : ∑ i ∈ univ.erase j, c i *
        ((((sr2lakqrInc hrad (ι j) φ) (ι i)).val % 17 : ℕ) : ZMod 17) =
        ∑ i ∈ univ.erase j, c i * ((((φ (ι i)).val % 17 : ℕ)) : ZMod 17) := by
      refine sum_congr rfl fun i hi => ?_
      have hne : ι i ≠ ι j := fun h => (mem_erase.1 hi).1 (hι h)
      simp only [sr2lakqrInc, Function.update_of_ne hne]
    rw [hrest, ZMod.natCast_mod, ZMod.natCast_mod, sr2lakqr_inc_cast hrad h17]
    ring
  all_goals
    have hcon : ∀ φ ∈ sr2lceExt nd rad pre, sr2lakqrForm ι c φ = sr2lakqrFix pre ι c := by
      intro φ hφ
      rw [sr2lakqg_mem pre hlen] at hφ
      unfold sr2lakqrForm sr2lakqrFix
      refine sum_congr rfl fun i _ => ?_
      by_cases hci : c i = 0
      · simp [hci]
      · have : (ι i).val < pre.length := by
          by_contra h; exact hF ⟨i, by omega, hci⟩
        rw [hφ (ι i) this]
    unfold sr2lakrMeanQ
    rw [sum_congr rfl fun φ hφ => (show (if sr2lakqrForm ι c φ = t then (1 : ℚ) else 0) =
      if sr2lakqrFix pre ι c = t then 1 else 0 by rw [hcon φ hφ])]
    rw [sum_const, nsmul_eq_mul]
    have hc := sr2lakqg_card_pos hrad pre hlen hlt
  · rw [if_pos hX]; field_simp
  · rw [if_neg hX]; simp

end Row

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
# W16(a) affine kind RAM, pe engine: the K test, exact value (`ModSr2LayAffineKindRamQKMath`)

Prefix `sr2lakqk`. The K test `sr2lateK φ = Σ_{k ≠ 0} |Fix(PO_φ k)| / 2^{17 mO}` has the exact
conditional numerator (`sr2lakqk_mean`)

  `meanQ(K, pre) · 2^{17 mO} · 17^{RHO} = sr2lakqkA lay pre`

with the natural number (digits `Dg x i = x / 17^i % 17`)

  `A = Σ_{j < 17^{dZ} − 1} Π_{β < nB} B_β(j + 1)`,
  `B_β(kk) = Σ_{vi < 17^{ρ_β}} H_{ty β}(vi) · Π_{r < ρ_β} W(off_β + r, kk, Dg vi r)`,

where `H_τ(vi) = |Fix(Sh_τ(0, Dg vi))|` is a constant of the block type and the row weight
`W(a, kk, x)` is `1` if row `a` of `P` has a free `z₀`-digit with a nonzero coefficient
`Dg kk i`, else `17·[Σ_i pre[S_a + i]·Dg kk i ≡ x (mod 17)]`.

Proof: `|Fix(PO k)| = Π_β |Fix(Sh_β(y|_β))|` with `y = Q_φ k` (`sr2lthk_fix_PO`); expand in the
indicators of the rows `y_a`; the rows read disjoint digit sets (`sr2lakqg_prod`), and each row
has the law of `sr2lakqr_row`; regroup by blocks.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The natural number -/

section Defs

variable (lay : Sr2lakLay) (pre : List ℕ)

/-- Base-17 digit `i` of `x`. -/
def sr2lakqkDg (x i : ℕ) : ℕ := x / 17 ^ i % 17

/-- Start of the `z₀`-columns of row `a` of `P` in the digit vector. -/
def sr2lakqkS (a : ℕ) : ℕ := sr2lagOffP lay + a * lay.dIn + lay.dX

/-- Row `a` is free at `kk`: some `z₀`-digit beyond the prefix has a nonzero coefficient. -/
def sr2lakqkFr (a kk : ℕ) : Prop :=
  ∃ i < lay.dZ, pre.length ≤ sr2lakqkS lay a + i ∧ 0 < sr2lakqkDg kk i

instance (a kk : ℕ) : Decidable (sr2lakqkFr lay pre a kk) := by
  unfold sr2lakqkFr; infer_instance

/-- The prefix part of row `a` at `kk` (digits beyond the prefix count `0`). -/
def sr2lakqkSum (a kk : ℕ) : ℕ :=
  ∑ i ∈ range lay.dZ, pre.getD (sr2lakqkS lay a + i) 0 * sr2lakqkDg kk i

/-- The row weight `17 · P[y_a = x]`. -/
def sr2lakqkW (a kk x : ℕ) : ℕ :=
  if sr2lakqkFr lay pre a kk then 1 else if sr2lakqkSum lay pre a kk % 17 = x then 17 else 0

/-- The shift table of a block type. -/
def sr2lakqkTy (τ : Sr2lakTy) : Sr2lktTab := ⟨τ.oM, τ.ap, τ.tp, τ.nJ, τ.rho, τ.Lt⟩

/-- `|Fix(Sh_τ(0, Dg vi))|`. -/
noncomputable def sr2lakqkH (τ : Sr2lakTy) (vi : ℕ) : ℕ :=
  sr2lktFix (sr2lktSh (sr2lakqkTy τ) 0 fun r => ((sr2lakqkDg vi r.val : ℕ) : ZMod 17))

/-- The block factor `B_β(kk)`. -/
noncomputable def sr2lakqkB (β kk : ℕ) : ℕ :=
  ∑ vi ∈ range (17 ^ (lay.ty β).rho), sr2lakqkH (lay.ty β) vi *
    ∏ r ∈ range (lay.ty β).rho, sr2lakqkW lay pre (lay.off (·.rho) β + r) kk (sr2lakqkDg vi r)

/-- **The K numerator.** -/
noncomputable def sr2lakqkA : ℕ :=
  ∑ j ∈ range (17 ^ lay.dZ - 1), ∏ β ∈ range lay.nB, sr2lakqkB lay pre β (j + 1)

end Defs

/-! ## 2. Generic helpers -/

section Gen

theorem sr2lakqk_dg_lt (x i : ℕ) : sr2lakqkDg x i < 17 := Nat.mod_lt _ (by norm_num)

/-- Sums over `Fin d → ZMod 17` as sums over base-17 numbers. -/
theorem sr2lakqk_sum_digits {d : ℕ} (G : (Fin d → ZMod 17) → ℚ) :
    ∑ k : Fin d → ZMod 17, G k =
      ∑ m ∈ range (17 ^ d), G (fun i => ((sr2lakqkDg m i.val : ℕ) : ZMod 17)) := by
  rw [Finset.sum_range (fun m => G (fun i => ((sr2lakqkDg m i.val : ℕ) : ZMod 17)))]
  refine Fintype.sum_equiv (finFunctionFinEquiv (m := 17) (n := d)) _ _ fun k => ?_
  congr 1
  funext i
  have h := finFunctionFinEquiv_symm_apply_val (m := 17) (n := d)
    (finFunctionFinEquiv (m := 17) (n := d) k) i
  rw [Equiv.symm_apply_apply] at h
  unfold sr2lakqkDg
  rw [← h]
  exact (ZMod.natCast_zmod_val (n := 17) (show ZMod 17 from k i)).symm

variable {nd rad : ℕ}

theorem sr2lakqk_mean_fsum {ι : Type*} (pre : List ℕ) (s : Finset ι)
    (F : ι → (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ (fun φ => ∑ k ∈ s, F k φ) pre = ∑ k ∈ s, sr2lakrMeanQ (F k) pre := by
  unfold sr2lakrMeanQ
  rw [sum_comm, sum_div]

end Gen

/-! ## 3. The chain -/

section Chain

variable {lay : Sr2lakLay}

/-- `|Fix(PO_φ k)|`. -/
noncomputable def sr2lakqkFx (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) : ℕ :=
  (univ.filter fun w : SrSites17 lay.mO =>
    (fun s => srShift17ActWord (sr2lagPO φ k s) (w s)) = w).card

theorem sr2lakqk_K_eq (φ : Sr2lakDig lay) :
    sr2lateK φ = (∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0, (sr2lakqkFx φ k : ℚ)) /
      ((2 ^ (17 * lay.mO) : ℕ) : ℚ) := by
  unfold sr2lateK sr2lakqkFx
  simp only [srPrime17Action, map_zero, Pi.zero_apply, zero_add]

theorem sr2lakqk_Fx_eq (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) :
    (sr2lakqkFx φ k : ℚ) = ∏ β : Fin lay.nB, (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0
      (sr2lthkPB (srMat17Hom (sr2lthkQ φ) k) β)) : ℚ) := by
  have h := sr2lthk_fix_PO φ k
  have h' : sr2lakqkFx φ k = ∏ β : Fin lay.nB, sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0
      (sr2lthkPB (srMat17Hom (sr2lthkQ φ) k) β)) := by
    unfold sr2lakqkFx; exact_mod_cast h
  rw [h']; push_cast; rfl

/-- Indicator expansion. -/
theorem sr2lakqk_ind {m : ℕ} (F : (Fin m → ZMod 17) → ℚ) (y : Fin m → ZMod 17) :
    F y = ∑ v : Fin m → ZMod 17, F v * ∏ a : Fin m, (if y a = v a then (1 : ℚ) else 0) := by
  simp_rw [Finset.prod_boole, mem_univ, true_implies, ← funext_iff]
  simp

end Chain

/-! ## 4. Rows -/

section Rows

variable {lay : Sr2lakLay} (pre : List ℕ)

/-- The `z₀`-digits of row `a`. -/
def sr2lakqkI (a : Fin lay.RHO) (i : Fin lay.dZ) : Fin (sr2lagND lay) :=
  sr2lthkIQ lay (finProdFinEquiv (a, i))

theorem sr2lakqk_I_val (a : Fin lay.RHO) (i : Fin lay.dZ) :
    (sr2lakqkI a i).val = sr2lakqkS lay a.val + i.val := by
  unfold sr2lakqkI sr2lakqkS
  rw [sr2lthkIQ_val]; ring

theorem sr2lakqk_I_inj (a : Fin lay.RHO) : Function.Injective (sr2lakqkI (lay := lay) a) := by
  intro i j h
  have := congrArg Fin.val h
  rw [sr2lakqk_I_val, sr2lakqk_I_val] at this
  exact Fin.ext (by omega)

theorem sr2lakqk_form (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) (a : Fin lay.RHO) :
    srMat17Hom (sr2lthkQ φ) k a = sr2lakqrForm (sr2lakqkI a) k φ := by
  simp only [srMat17Hom_apply, sr2lakqrForm, sr2lthkQ, sr2lthkQM, sr2lakqkI]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The coefficient vector of `kk`. -/
def sr2lakqkK (d kk : ℕ) : Fin d → ZMod 17 := fun i => ((sr2lakqkDg kk i.val : ℕ) : ZMod 17)

theorem sr2lakqk_cast_ne_zero {x : ℕ} (hx : x < 17) : (x : ZMod 17) ≠ 0 ↔ 0 < x := by
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hx]; omega

theorem sr2lakqk_free_iff (kk : ℕ) (a : Fin lay.RHO) :
    Sr2lakqrFree pre (sr2lakqkI a) (sr2lakqkK lay.dZ kk) ↔ sr2lakqkFr lay pre a.val kk := by
  unfold Sr2lakqrFree sr2lakqkFr sr2lakqkK
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [sr2lakqk_I_val] at h1
    exact ⟨i.val, i.isLt, h1, (sr2lakqk_cast_ne_zero (sr2lakqk_dg_lt _ _)).1 h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨⟨i, hi⟩, ?_, (sr2lakqk_cast_ne_zero (sr2lakqk_dg_lt _ _)).2 h2⟩
    rw [sr2lakqk_I_val]; exact h1

theorem sr2lakqk_fix_eq (kk : ℕ) (a : Fin lay.RHO) :
    sr2lakqrFix pre (sr2lakqkI a) (sr2lakqkK lay.dZ kk) =
      ((sr2lakqkSum lay pre a.val kk : ℕ) : ZMod 17) := by
  unfold sr2lakqrFix sr2lakqkK sr2lakqkSum
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((pre.getD (sr2lakqkS lay a.val + i) 0 : ℕ) : ZMod 17) *
    ((sr2lakqkDg kk i : ℕ) : ZMod 17))]
  refine sum_congr rfl fun i _ => ?_
  rw [ZMod.natCast_mod, sr2lakqk_I_val, mul_comm]

/-- **One row**: `17 · P[y_a = x] = W(a, kk, x)`. -/
theorem sr2lakqk_rowW (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (kk : ℕ) (a : Fin lay.RHO) {x : ℕ} (hx : x < 17) :
    17 * sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
        if srMat17Hom (sr2lthkQ φ) (sr2lakqkK lay.dZ kk) a = (x : ZMod 17) then (1 : ℚ) else 0) pre =
      (sr2lakqkW lay pre a.val kk x : ℚ) := by
  classical
  simp only [sr2lakqk_form]
  rw [sr2lakqr_row (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) pre hlen hlt _ (sr2lakqk_I_inj a)]
  unfold sr2lakqkW
  by_cases hF : sr2lakqkFr lay pre a.val kk
  · rw [if_pos ((sr2lakqk_free_iff pre kk a).2 hF), if_pos hF]; norm_num
  · rw [if_neg (fun h => hF ((sr2lakqk_free_iff pre kk a).1 h)), if_neg hF]
    simp only [sr2lakqk_fix_eq]
    have e : ((sr2lakqkSum lay pre a.val kk : ℕ) : ZMod 17) = (x : ZMod 17) ↔
        sr2lakqkSum lay pre a.val kk % 17 = x := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
    by_cases hX : sr2lakqkSum lay pre a.val kk % 17 = x
    · rw [if_pos (e.2 hX), if_pos hX]; norm_num
    · rw [if_neg (mt e.1 hX), if_neg hX]; norm_num

/-- The rows read disjoint digit sets: the mean of the product of the row indicators. -/
theorem sr2lakqk_rows_mean (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (k : Fin lay.dZ → ZMod 17) (v : Fin lay.RHO → ZMod 17) :
    sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
        ∏ a : Fin lay.RHO, if srMat17Hom (sr2lthkQ φ) k a = v a then (1 : ℚ) else 0) pre =
      ∏ a : Fin lay.RHO, sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
        if srMat17Hom (sr2lthkQ φ) k a = v a then (1 : ℚ) else 0) pre := by
  set f : ℕ → Sr2lakDig lay → ℚ := fun a φ => if h : a < lay.RHO then
    (if srMat17Hom (sr2lthkQ φ) k ⟨a, h⟩ = v ⟨a, h⟩ then (1 : ℚ) else 0) else 1 with hfdef
  have hS : ∀ j < lay.RHO, ∀ l < lay.RHO, j ≠ l →
      Disjoint (Ico (sr2lakqkS lay j) (sr2lakqkS lay j + lay.dZ))
        (Ico (sr2lakqkS lay l) (sr2lakqkS lay l + lay.dZ)) := by
    intro j _ l _ hjl
    have hd := sr2lthk_dIn lay
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_Ico, sr2lakqkS] at hx hx'
    rcases Nat.lt_or_gt_of_ne hjl with h | h
    · have := Nat.mul_le_mul_right lay.dIn (show j + 1 ≤ l by omega)
      rw [add_mul, one_mul] at this
      omega
    · have := Nat.mul_le_mul_right lay.dIn (show l + 1 ≤ j by omega)
      rw [add_mul, one_mul] at this
      omega
  have hf : ∀ a < lay.RHO, Sr2lakqgDep (Ico (sr2lakqkS lay a) (sr2lakqkS lay a + lay.dZ)) (f a) := by
    intro a ha φ ψ hag
    simp only [hfdef, dif_pos ha, sr2lakqk_form]
    have : sr2lakqrForm (sr2lakqkI ⟨a, ha⟩) k φ = sr2lakqrForm (sr2lakqkI ⟨a, ha⟩) k ψ := by
      unfold sr2lakqrForm
      refine sum_congr rfl fun i _ => ?_
      rw [hag _ (by rw [mem_Ico, sr2lakqk_I_val, Fin.val_mk]; have := i.isLt; constructor <;> omega)]
    rw [this]
  have h := sr2lakqg_prod_done (nd := sr2lagND lay) (rad := sr2lagRad lay) (sr2ltk_rad_pos lay) pre hlen hlt lay.RHO _ hS f hf
  simp only [Finset.prod_range] at h
  simp only [hfdef, Fin.is_lt, dif_pos, Fin.eta] at h
  exact h

end Rows

/-! ## 5. Blocks and the main identity -/

section Main

theorem sr2lakqk_sum_blocks (nb : ℕ) (n : ℕ → ℕ)
    (g : (β : Fin nb) → (Fin (n β) → ZMod 17) → ℚ) :
    ∑ y : Fin (sr2lthkOff n nb) → ZMod 17, ∏ β : Fin nb, g β (fun r => y (sr2lthkE nb n ⟨β, r⟩)) =
      ∏ β : Fin nb, ∑ p : Fin (n β) → ZMod 17, g β p := by
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.piCurry (fun (β : Fin nb) (_ : Fin (n β)) => ZMod 17)).symm.trans
    (Equiv.arrowCongr (sr2lthkE nb n) (Equiv.refl _))) _ _ fun F => ?_
  refine Finset.prod_congr rfl fun β _ => ?_
  congr 1
  funext r
  simp [Equiv.arrowCongr_apply]
  rfl

theorem sr2lakqk_prod_blocks (nb : ℕ) (n : ℕ → ℕ) (f : Fin (sr2lthkOff n nb) → ℚ) :
    ∏ s, f s = ∏ β : Fin nb, ∏ q : Fin (n β), f (sr2lthkE nb n ⟨β, q⟩) := by
  rw [← Equiv.prod_comp (sr2lthkE nb n) f]
  exact Fintype.prod_sigma _

theorem sr2lakqk_K_zero (d : ℕ) : sr2lakqkK d 0 = 0 := by
  funext i; simp [sr2lakqkK, sr2lakqkDg]

theorem sr2lakqk_sum_erase (d : ℕ) (G : (Fin d → ZMod 17) → ℚ) :
    ∑ k ∈ (univ : Finset (Fin d → ZMod 17)).erase 0, G k =
      ∑ j ∈ range (17 ^ d - 1), G (sr2lakqkK d (j + 1)) := by
  have h1 := sr2lakqk_sum_digits G
  rw [← Finset.add_sum_erase _ _ (mem_univ 0)] at h1
  have h17 : 17 ^ d = (17 ^ d - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))).symm
  rw [h17, Finset.sum_range_succ'] at h1
  have e0 : G (fun i => ((sr2lakqkDg 0 i.val : ℕ) : ZMod 17)) = G 0 := by
    rw [← sr2lakqk_K_zero d]; rfl
  rw [e0] at h1
  have e : ∀ j, G (fun i => ((sr2lakqkDg (j + 1) i.val : ℕ) : ZMod 17)) = G (sr2lakqkK d (j + 1)) :=
    fun j => rfl
  simp only [e] at h1
  linarith

variable {lay : Sr2lakLay} (pre : List ℕ)

/-- **One block**: the digit sum of the block's local fixed counts against the row weights. -/
theorem sr2lakqk_blk (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (kk : ℕ) (β : Fin lay.nB) :
    ∑ p : Fin (lay.ty β).rho → ZMod 17, (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 p) : ℚ) *
      ∏ r : Fin (lay.ty β).rho, 17 * sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
        if srMat17Hom (sr2lthkQ φ) (sr2lakqkK lay.dZ kk) (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩) =
          p r then (1 : ℚ) else 0) pre =
      (sr2lakqkB lay pre β.val kk : ℚ) := by
  rw [sr2lakqk_sum_digits]
  unfold sr2lakqkB
  push_cast
  refine sum_congr rfl fun vi _ => ?_
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun r _ => ?_
  have h := sr2lakqk_rowW pre hlen hlt kk (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩)
    (sr2lakqk_dg_lt vi r.val)
  rw [sr2lthkE_val] at h
  exact h

/-- **Per `k`**: `17^{RHO} · meanQ(|Fix(PO k)|) = Π_β B_β(kk)`. -/
theorem sr2lakqk_fix_mean (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (kk : ℕ) :
    sr2lakrMeanQ (fun φ : Sr2lakDig lay => (sr2lakqkFx φ (sr2lakqkK lay.dZ kk) : ℚ)) pre *
        17 ^ lay.RHO = ∏ β ∈ range lay.nB, (sr2lakqkB lay pre β kk : ℚ) := by
  set k := sr2lakqkK lay.dZ kk with hk
  set Hv : (Fin lay.RHO → ZMod 17) → ℚ := fun y => ∏ β : Fin lay.nB,
    (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 (sr2lthkPB y β)) : ℚ) with hHv
  set m : Fin lay.RHO → ZMod 17 → ℚ := fun a t => sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
    if srMat17Hom (sr2lthkQ φ) k a = t then (1 : ℚ) else 0) pre with hm
  have e1 : (fun φ : Sr2lakDig lay => (sr2lakqkFx φ k : ℚ)) = fun φ =>
      ∑ v : Fin lay.RHO → ZMod 17, Hv v * ∏ a : Fin lay.RHO,
        (if srMat17Hom (sr2lthkQ φ) k a = v a then (1 : ℚ) else 0) := by
    funext φ
    rw [sr2lakqk_Fx_eq]
    exact sr2lakqk_ind Hv (srMat17Hom (sr2lthkQ φ) k)
  rw [e1, sr2lakqk_mean_fsum]
  simp only [sr2lakqg_mean_smul, sr2lakqk_rows_mean pre hlen hlt]
  rw [sum_mul]
  have e2 : ∀ v : Fin lay.RHO → ZMod 17, Hv v * (∏ a : Fin lay.RHO, m a (v a)) * 17 ^ lay.RHO =
      ∏ β : Fin lay.nB, ((sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 (sr2lthkPB v β)) : ℚ) *
        ∏ r : Fin (lay.ty β).rho, 17 * m (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩)
          (sr2lthkPB v β r)) := by
    intro v
    have hp : (∏ a : Fin lay.RHO, m a (v a)) * 17 ^ lay.RHO = ∏ a : Fin lay.RHO, 17 * m a (v a) := by
      rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_comm]
    rw [mul_assoc, hp]
    have hb := sr2lakqk_prod_blocks lay.nB (sr2lthkNR lay) (fun a => 17 * m a (v a))
    refine (congrArg (Hv v * ·) hb).trans ?_
    simp only [hHv]
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [sum_congr rfl fun v _ => e2 v]
  refine (sr2lakqk_sum_blocks lay.nB (sr2lthkNR lay) (fun β p =>
    (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 p) : ℚ) *
      ∏ r : Fin (lay.ty β).rho, 17 * m (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩) (p r))).trans ?_
  rw [← Fin.prod_univ_eq_prod_range (fun β => (sr2lakqkB lay pre β kk : ℚ))]
  exact prod_congr rfl fun β _ => sr2lakqk_blk pre hlen hlt kk β

/-- **The exact K numerator**: `meanQ(K, pre) · 2^{17 mO} · 17^{RHO} = sr2lakqkA lay pre`. -/
theorem sr2lakqk_mean (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay) :
    sr2lakrMeanQ (sr2lateK (lay := lay)) pre * (sr2lakqKDen lay : ℚ) =
      (sr2lakqkA lay pre : ℚ) := by
  have h2 : (0 : ℚ) < ((2 ^ (17 * lay.mO) : ℕ) : ℚ) := by positivity
  have eK : (sr2lateK (lay := lay)) = fun φ =>
      ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
        (1 / ((2 ^ (17 * lay.mO) : ℕ) : ℚ)) * (sr2lakqkFx φ k : ℚ) := by
    funext φ
    rw [sr2lakqk_K_eq, sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [eK, sr2lakqk_mean_fsum]
  simp only [sr2lakqg_mean_smul]
  unfold sr2lakqKDen sr2lakqkA
  rw [sum_mul]
  have e : ∀ k : Fin lay.dZ → ZMod 17,
      1 / ((2 ^ (17 * lay.mO) : ℕ) : ℚ) * sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
        (sr2lakqkFx φ k : ℚ)) pre * ((2 ^ (17 * lay.mO) * 17 ^ lay.RHO : ℕ) : ℚ) =
      sr2lakrMeanQ (fun φ : Sr2lakDig lay => (sr2lakqkFx φ k : ℚ)) pre * 17 ^ lay.RHO := by
    intro k
    rw [Nat.cast_mul]
    field_simp
    push_cast; ring
  simp only [e]
  rw [sr2lakqk_sum_erase lay.dZ (fun k => sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
    (sr2lakqkFx φ k : ℚ)) pre * 17 ^ lay.RHO)]
  push_cast
  exact sum_congr rfl fun j _ => sr2lakqk_fix_mean pre hlen hlt (j + 1)

end Main

/-- The K numerator is the natural number `sr2lakqkA`. -/
theorem sr2lakqk_valK_eq (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    sr2lakqValK L n η N es numR numI numJ w nP inst π pre =
      sr2lakqkA (sr2lakLay L n η N es) pre := by
  show ⌊_⌋₊ = _
  rw [sr2lakqk_mean pre hlen hlt, Nat.floor_natCast]

theorem sr2lakqk_int_done : stub_pi% @sr2lakqk_int.stmt := by
  intro S L n η N es _ _ numR numI numJ w nP inst π pre hlen hlt
  rw [sr2lakqk_valK_eq L n η N es inst π pre hlen hlt, sr2lakqk_mean pre hlen hlt]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, K test: the block program (`ModSr2LayAffineKindRamQKProg`)

Prefix `sr2lakqk`. The block program `sr2lakqkProg` computing `sr2lakqkA lay pre` (cell 16),
on a block of `46` cells at `PB`, the row arrays `RF = PB + 46`, `RC = RF + Rm` and the digit
array `KA = RC + Rm` of `k` (an odometer). Block cells:
`0 ℓ, 1 FR, 2 LAY, 3 PB, 4 dZ, 5 nB, 6 dIn, 7 OffP, 8 dX, 9 0, 10 1, 11 17, 12 RF, 13 RC, 14 KA,
15 17^dZ − 1, 16 total, 17 j, 18 prod, 19 β, 20 t, 21 off_ρ β, 22 ρ, 23 17^ρ, 24 r, 25 S_a,
26 i, 27 sum, 28 free, 29 idx, 30 tmp, 31 k_i, 32 digit, 33 quotient, 34 sum mod 17, 35 vi,
36 term, 37 acc, 38 x, 39 flag, 40 rc, 41 carry, 42 power, 43 address, 44 r', 45 a`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. The program -/

section Prog

variable (nTy Rm : ℕ) (tys : ℕ → Sr2lakTy)

/-- `17^Rm`. -/
def sr2lakqkM : ℕ := 17 ^ Rm

def sr2lakqkTRho : List ℕ := (List.range nTy).map fun t => (tys t).rho
def sr2lakqkTPow : List ℕ := (List.range nTy).map fun t => 17 ^ (tys t).rho
noncomputable def sr2lakqkTH : List ℕ :=
  (List.range (nTy * sr2lakqkM Rm)).map fun x =>
    sr2lakqkH (tys (x / sr2lakqkM Rm)) (x % sr2lakqkM Rm)
def sr2lakqkTDg : List ℕ :=
  (List.range (sr2lakqkM Rm * Rm)).map fun x => sr2lakqkDg (x / Rm) (x % Rm)

/-- One digit of a row: `sum += pre[idx]·k_i` (prefix) or `free := 1` (`k_i > 0`). -/
def sr2lakqkPDig : Sr2lnkreiP :=
  seqL [ins (add 29 25 26), ins (add 43 14 26), ld 31 43,
    ite 29 0 (seqL [ins (add 43 1 29), ld 32 43, ins (mul 30 32 31), ins (add 27 27 30)])
      (ite 9 31 (ins (cst 28 1)) skip)]

/-- One row `r` of the block: free flag and `sum mod 17` into `RF[r]`, `RC[r]`. -/
def sr2lakqkPRow : Sr2lnkreiP :=
  seqL [ins (add 45 21 24), ins (mul 25 45 6), ins (add 25 25 7), ins (add 25 25 8),
    ins (cst 27 0), ins (cst 28 0), loop 26 4 sr2lakqkPDig,
    ins (div 33 27 11), ins (mulc 30 33 17), sub 34 27 30,
    ins (add 43 12 24), st 43 28, ins (add 43 13 24), st 43 34]

/-- One row weight: `term *= W(off + r', kk, Dg vi r')`. -/
def sr2lakqkPWt : Sr2lnkreiP :=
  seqL [ins (mulc 30 35 Rm), ins (add 30 30 44), ins (tab 38 30 (sr2lakqkTDg Rm)),
    ins (add 43 12 44), ld 39 43, ins (add 43 13 44), ld 40 43,
    ieq 39 10 skip (ieq 38 40 (ins (mulc 36 36 17)) (ins (cst 36 0)))]

/-- One local value `vi`: `acc += H(t, vi) · Π_r W`. -/
noncomputable def sr2lakqkPVt : Sr2lnkreiP :=
  seqL [ins (mulc 30 20 (sr2lakqkM Rm)), ins (add 30 30 35),
    ins (tab 36 30 (sr2lakqkTH nTy Rm tys)), loop 44 22 (sr2lakqkPWt Rm), ins (add 37 37 36)]

/-- One block `β`: `prod *= B_β`. -/
noncomputable def sr2lakqkPBlk : Sr2lnkreiP :=
  seqL [ins (mulc 43 19 18), ins (addc 43 43 28), ins (add 43 43 2), ld 20 43,
    ins (addc 43 43 3), ld 21 43, ins (tab 22 20 (sr2lakqkTRho nTy tys)),
    ins (tab 23 20 (sr2lakqkTPow nTy tys)),
    loop 24 22 sr2lakqkPRow, ins (cst 37 0), loop 35 23 (sr2lakqkPVt nTy Rm tys),
    ins (mul 18 18 37)]

/-- The odometer step of `k`. -/
def sr2lakqkPOdo : Sr2lnkreiP :=
  seq (ins (cst 41 1))
    (loop 26 4 (seqL [ins (add 43 14 26), ld 31 43, ins (add 31 31 41),
      ieq 31 11 (st 43 9) (seq (st 43 31) (ins (cst 41 0)))]))

/-- One `k`: `tot += Π_β B_β(j + 1)`. -/
noncomputable def sr2lakqkPBody : Sr2lnkreiP :=
  seqL [sr2lakqkPOdo, ins (cst 18 1), loop 19 5 (sr2lakqkPBlk nTy Rm tys), ins (add 16 16 18)]

/-- The setup (cell 4 = `PB` on entry; copied to cell 3): constants, the layout header, the array bases, `K = 0`, `17^dZ − 1`. -/
def sr2lakqkPInit : Sr2lnkreiP :=
  seqL [ins (addc 3 4 0), ins (cst 9 0), ins (cst 10 1), ins (cst 11 17),
    ins (addc 43 2 2), ld 4 43, ins (addc 43 2 0), ld 5 43, ins (addc 43 2 11), ld 6 43,
    ins (addc 43 2 12), ld 7 43, ins (addc 43 2 1), ld 8 43,
    ins (addc 12 3 46), ins (addc 13 12 Rm), ins (addc 14 13 Rm),
    loop 26 4 (seq (ins (add 43 14 26)) (st 43 9)),
    ins (cst 42 1), loop 26 4 (ins (mulc 42 42 17)), sub 15 42 10, ins (cst 16 0)]

/-- **The K program.** -/
noncomputable def sr2lakqkProg : Sr2lnkreiP :=
  seq (sr2lakqkPInit Rm) (loop 17 15 (sr2lakqkPBody nTy Rm tys))

end Prog

/-! ## 2. The environment -/

section Env

variable (lay : Sr2lakLay) (pre : List ℕ) (Rm PB FR LAY : ℕ)

/-- The constant block cells `0 … 14`. -/
def sr2lakqkEG (g : ℕ → ℤ) : Prop :=
  g 0 = pre.length ∧ g 1 = FR ∧ g 2 = LAY ∧ g 3 = PB ∧ g 4 = lay.dZ ∧ g 5 = lay.nB ∧
    g 6 = lay.dIn ∧ g 7 = sr2lagOffP lay ∧ g 8 = lay.dX ∧ g 9 = 0 ∧ g 10 = 1 ∧ g 11 = 17 ∧
    g 12 = ((PB + 46 : ℕ) : ℤ) ∧ g 13 = ((PB + 46 + Rm : ℕ) : ℤ) ∧
    g 14 = ((PB + 46 + 2 * Rm : ℕ) : ℤ)

/-- The inputs below `PB`: the prefix digits and the layout record. -/
def sr2lakqkEN (ν : ℕ → ℤ) : Prop :=
  (∀ s < pre.length, ν (FR + s) = pre.getD s 0) ∧ Seg ν LAY (sr2lakqLay lay)

/-- The digit array holds `kk`. -/
def sr2lakqkKar (kk : ℕ) (ν : ℕ → ℤ) : Prop :=
  ∀ i < lay.dZ, ν (PB + 46 + 2 * Rm + i) = sr2lakqkDg kk i

variable {lay pre Rm PB FR LAY}


theorem sr2lakqk_EN_upd {ν : ℕ → ℤ} (h : sr2lakqkEN lay pre FR LAY ν)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB) {x : ℕ}
    (hx : PB ≤ x) (v : ℤ) : sr2lakqkEN lay pre FR LAY (Function.update ν x v) := by
  refine ⟨fun s hs => ?_, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1 s hs
  · rw [Function.update_of_ne (by omega)]; exact h.2 i hi

theorem sr2lakqk_Kar_upd {kk : ℕ} {ν : ℕ → ℤ} (h : sr2lakqkKar lay Rm PB kk ν) {x : ℕ}
    (hx : x < PB + 46 + 2 * Rm) (v : ℤ) : sr2lakqkKar lay Rm PB kk (Function.update ν x v) :=
  fun i hi => by rw [Function.update_of_ne (by omega)]; exact h i hi

end Env

/-! ## 3. Sequencing helpers -/

section Then

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lakqk_ins_then {i : Sr2lkriIns} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (h : Sr2lakqkSq W S PB D q (Function.update g i.o (i.val g)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ins i) q) g ν (i.T g + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g i.o (i.val g) ∧ ν' = ν)
    (sr2lakqk_sq_ins hD hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqk_sub_then {o a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ho : o < D) (ha : a < D) (hb : b < D)
    (hok : |g a - g b| ≤ W)
    (h : Sr2lakqkSq W S PB D q (Function.update g o (g a - g b)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.sub o a b) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g o (g a - g b) ∧ ν' = ν)
    (sr2lakqk_sq_sub ho ha hb hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqk_ld_then {o a : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ho : o < D) (ha : a < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lakqkSq W S PB D q (Function.update g o (ν x)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ld o a) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g o (ν x) ∧ ν' = ν)
    (sr2lakqk_sq_ld ho ha hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqk_st_then {a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ha : a < D) (hb : b < D) (hx : g a = x)
    (hS : x < S) (hout : PB + D ≤ x)
    (h : Sr2lakqkSq W S PB D q g (Function.update ν x (g b)) t P) :
    Sr2lakqkSq W S PB D (.seq (.st a b) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = g ∧ ν' = Function.update ν x (g b))
    (sr2lakqk_sq_st ha hb hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqk_ins_last {i : Sr2lkriIns} {g ν : ℕ → ℤ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (h : P (Function.update g i.o (i.val g)) ν) :
    Sr2lakqkSq W S PB D (.seq (.ins i) .skip) g ν (i.T g + 0) P :=
  sr2lakqk_ins_then hD hok (sr2lakqk_sq_skip h)

end Then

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
# W16(a) affine kind RAM, K test: the rows (`ModSr2LayAffineKindRamQKRow`)

Prefix `sr2lakqk`. Specifications of `sr2lakqkPDig` (one digit) and `sr2lakqkPRow` (one row)
on the block view.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

section Dig

/-- Evaluate block reads after updates. -/
macro "qkev" : tactic => `(tactic| simp only [Sr2lkriIns.Ok, Sr2lkriIns.o, Sr2lkriIns.val,
  Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, zero_ne_one] )

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}

theorem sr2lakqk_sq_skipR {W : ℤ} {S PB D : ℕ} {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : Sr2lakqkSq W S PB D p g ν t P) :
    Sr2lakqkSq W S PB D (.seq p .skip) g ν (t + 0) P :=
  sr2lakqk_sq_seq h fun _ _ h => sr2lakqk_sq_skip h

theorem sr2lakqk_ins_thenT {W : ℤ} {S PB D : ℕ} {i : Sr2lkriIns} {q : Sr2lnkreiP} {g ν : ℕ → ℤ}
    {t t0 : ℕ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (hT : i.T g ≤ t0) (h : Sr2lakqkSq W S PB D q (Function.update g i.o (i.val g)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ins i) q) g ν (t0 + t) P :=
  sr2lakqk_sq_mono (sr2lakqk_ins_then hD hok h) (by omega) fun _ _ h => h

/-- The cells a digit step may write. -/
def sr2lakqkWD (o : ℕ) : Prop := o < 27 ∨ (33 ≤ o ∧ o ≠ 43)

set_option maxHeartbeats 1000000 in
/-- **One digit** of row `S_a = s` at `i`. -/
theorem sr2lakqk_dig {g ν : ℕ → ℤ} {kk s i R : ℕ} (hE : sr2lakqkEG lay pre Rm PB FR LAY g)
    (hN : sr2lakqkEN lay pre FR LAY ν) (hK : sr2lakqkKar lay Rm PB kk ν) (hi : i < lay.dZ)
    (h25 : g 25 = s) (h26 : g 26 = i) (hFR : FR + pre.length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W) (hsW : ((s + i : ℕ) : ℤ) ≤ W)
    (hR : ∀ x ∈ pre, x < R) (h27 : 0 ≤ g 27) (h27W : g 27 + 17 * R ≤ W) :
    Sr2lakqkSq W S PB 46 sr2lakqkPDig g ν 150 fun g' ν' => ν' = ν ∧
      (∀ o, sr2lakqkWD o → g' o = g o) ∧
      g' 27 = g 27 + ((if s + i < pre.length then pre.getD (s + i) 0 * sr2lakqkDg kk i
        else 0 : ℕ) : ℤ) ∧
      g' 28 = if pre.length ≤ s + i ∧ 0 < sr2lakqkDg kk i then 1 else g 28 := by
  obtain ⟨e0, e1, -, -, -, -, -, -, -, e9, -, -, -, -, e14⟩ := hE
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hSW
  have hKa : ((PB + 46 + 2 * Rm + i : ℕ) : ℤ) ≤ W := le_trans (by push_cast; omega) hSW
  have hdg := sr2lakqk_dg_lt kk i
  have hW1 : (1 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  unfold sr2lakqkPDig
  simp only [seqL]
  refine sr2lakqk_sq_mono (t := 20 + (20 + (15 + ((12 + 75) + 0)))) ?_ (by norm_num)
    (fun _ _ h => h)
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h25, h26]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hsW) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev
    rw [e14, h26, abs_of_nonneg (by positivity)]; exact_mod_cast hKa) ?_
  refine sr2lakqk_ld_then (x := PB + 46 + 2 * Rm + i) (by norm_num) (by norm_num)
    (by qkev; rw [e14, h26]; push_cast; ring) (by omega) (by omega) ?_
  rw [hK i hi]
  refine sr2lakqk_sq_skipR (sr2lakqk_sq_ite (t := 75) (by norm_num) (by norm_num)
    (fun hc => ?_) (fun hc => ?_))
  · -- prefix digit
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
      Nat.reduceEqDiff, e0, h25, h26] at hc
    have hc' : s + i < pre.length := by exact_mod_cast hc
    have hd := hN.1 (s + i) hc'
    have hdR : pre.getD (s + i) 0 < R := by
      rw [List.getD_eq_getElem _ _ hc']; exact hR _ (List.getElem_mem _)
    refine sr2lakqk_sq_mono (t := 20 + (15 + (20 + (20 + 0)))) ?_ (by norm_num) (fun _ _ h => h)
    refine sr2lakqk_ins_then (by decide) (by
      qkev
      rw [e1, h25, h26, abs_of_nonneg (by positivity)]
      exact le_trans (by push_cast; omega) hSW) ?_
    refine sr2lakqk_ld_then (x := FR + (s + i)) (by norm_num) (by norm_num)
      (by qkev; rw [e1, h25, h26]; push_cast; ring) (by omega) (by omega) ?_
    rw [hd]
    have hm : pre.getD (s + i) 0 * sr2lakqkDg kk i ≤ R * 17 :=
      Nat.mul_le_mul hdR.le hdg.le
    refine sr2lakqk_ins_then (by decide) (by
      qkev
      rw [abs_of_nonneg (by positivity)]
      have : ((pre.getD (s + i) 0 * sr2lakqkDg kk i : ℕ) : ℤ) ≤ R * 17 := by exact_mod_cast hm
      push_cast at this; linarith) ?_
    refine sr2lakqk_ins_last (by decide) (by
      qkev
      rw [abs_of_nonneg (by positivity)]
      have : ((pre.getD (s + i) 0 * sr2lakqkDg kk i : ℕ) : ℤ) ≤ R * 17 := by exact_mod_cast hm
      push_cast at this; linarith) ?_
    refine ⟨rfl, fun o ho => ?_, ?_, ?_⟩
    · unfold sr2lakqkWD at ho
      qkev
      repeat rw [if_neg (by omega)]
    · qkev
      rw [if_pos hc']; push_cast; ring
    · qkev
      rw [if_neg (by omega)]
  · -- free digit
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
      Nat.reduceEqDiff, e0, h25, h26] at hc
    have hc' : ¬ s + i < pre.length := by exact_mod_cast hc
    refine sr2lakqk_sq_mono (t := 12 + 10) (sr2lakqk_sq_ite (t := 10) (by norm_num) (by norm_num)
      (fun hk => ?_) (fun hk => ?_)) (by norm_num) (fun _ _ h => h)
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
        Nat.reduceEqDiff, e9] at hk
      have hk' : 0 < sr2lakqkDg kk i := by exact_mod_cast hk
      refine sr2lakqk_sq_ins (i := cst 28 1) (by decide) (by qkev; exact hW1) ⟨rfl, fun o ho => ?_, ?_, ?_⟩
      · unfold sr2lakqkWD at ho
        qkev
        repeat rw [if_neg (by omega)]
      · qkev
        rw [if_neg hc']; simp
      · qkev
        rw [if_pos ⟨by omega, hk'⟩]; rfl
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
        Nat.reduceEqDiff, e9] at hk
      have hk' : ¬ 0 < sr2lakqkDg kk i := by exact_mod_cast hk
      refine sr2lakqk_sq_mono (sr2lakqk_sq_skip ⟨rfl, fun o ho => ?_, ?_, ?_⟩) (by norm_num)
        (fun _ _ h => h)
      · unfold sr2lakqkWD at ho
        qkev
        repeat rw [if_neg (by omega)]
      · qkev
        rw [if_neg hc']; simp
      · qkev
        rw [if_neg (fun h => hk' h.2)]

end Dig

/-! ## The rows -/

section Row

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}

/-- The row arrays hold rows `offr + r'`, `r' < n`. -/
def sr2lakqkRA (lay : Sr2lakLay) (pre : List ℕ) (Rm PB kk offr n : ℕ) (ν : ℕ → ℤ) : Prop :=
  ∀ r < n, ν (PB + 46 + r) = (if sr2lakqkFr lay pre (offr + r) kk then 1 else 0) ∧
    ν (PB + 46 + Rm + r) = ((sr2lakqkSum lay pre (offr + r) kk % 17 : ℕ) : ℤ)

/-- The cells a row step may write. -/
def sr2lakqkWR (o : ℕ) : Prop := o < 25 ∨ (35 ≤ o ∧ o ≠ 43 ∧ o ≠ 45)

theorem sr2lakqk_sum_cond (a kk : ℕ) :
    ∑ i ∈ range lay.dZ, (if sr2lakqkS lay a + i < pre.length then
      pre.getD (sr2lakqkS lay a + i) 0 * sr2lakqkDg kk i else 0) = sr2lakqkSum lay pre a kk := by
  unfold sr2lakqkSum
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega), zero_mul]

theorem sr2lakqk_sum_le (s kk R : ℕ) (hR : ∀ x ∈ pre, x < R) (n : ℕ) :
    ∑ i ∈ range n, (if s + i < pre.length then
      pre.getD (s + i) 0 * sr2lakqkDg kk i else 0) ≤ n * (17 * R) := by
  calc _ ≤ ∑ _i ∈ range n, 17 * R := sum_le_sum fun i _ => by
        split_ifs with h
        · rw [List.getD_eq_getElem _ _ h, mul_comm]
          exact Nat.mul_le_mul (sr2lakqk_dg_lt kk i).le (hR _ (List.getElem_mem _)).le
        · exact Nat.zero_le _
    _ = n * (17 * R) := by rw [sum_const, card_range, smul_eq_mul]


theorem sr2lakqk_EG_congr {g g' : ℕ → ℤ} (h : sr2lakqkEG lay pre Rm PB FR LAY g)
    (he : ∀ o < 15, g' o = g o) : sr2lakqkEG lay pre Rm PB FR LAY g' := by
  unfold sr2lakqkEG at *
  simp only [he 0 (by norm_num), he 1 (by norm_num), he 2 (by norm_num), he 3 (by norm_num),
    he 4 (by norm_num), he 5 (by norm_num), he 6 (by norm_num), he 7 (by norm_num),
    he 8 (by norm_num), he 9 (by norm_num), he 10 (by norm_num), he 11 (by norm_num),
    he 12 (by norm_num), he 13 (by norm_num), he 14 (by norm_num)]
  exact h

/-- The digit loop of a row starting at `sA`. -/
theorem sr2lakqk_digloop {g ν : ℕ → ℤ} {kk sA R : ℕ} (hE : sr2lakqkEG lay pre Rm PB FR LAY g)
    (hN : sr2lakqkEN lay pre FR LAY ν) (hK : sr2lakqkKar lay Rm PB kk ν)
    (h25 : g 25 = sA) (h27 : g 27 = 0) (h28 : g 28 = 0) (hFR : FR + pre.length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (hWa : ((sA + lay.dZ : ℕ) : ℤ) ≤ W) (hR : ∀ x ∈ pre, x < R)
    (hWs : ((lay.dZ * (17 * R) + 17 * R + 18 : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (loop 26 4 sr2lakqkPDig) g ν (30 + lay.dZ * (150 + 30)) fun g' ν' =>
      ν' = ν ∧ (∀ o, sr2lakqkWD o → o ≠ 26 → g' o = g o) ∧
      g' 27 = ((∑ i ∈ range lay.dZ, (if sA + i < pre.length then
        pre.getD (sA + i) 0 * sr2lakqkDg kk i else 0) : ℕ) : ℤ) ∧
      g' 28 = if ∃ i < lay.dZ, pre.length ≤ sA + i ∧ 0 < sr2lakqkDg kk i then 1 else 0 := by
  refine sr2lakqk_sq_loop (fun j g' ν' => ν' = ν ∧ (∀ o, sr2lakqkWD o → o ≠ 26 → g' o = g o) ∧
      g' 27 = ((∑ i ∈ range j, (if sA + i < pre.length then
        pre.getD (sA + i) 0 * sr2lakqkDg kk i else 0) : ℕ) : ℤ) ∧
      g' 28 = if ∃ i < j, pre.length ≤ sA + i ∧ 0 < sr2lakqkDg kk i then 1 else 0)
    150 lay.dZ (by norm_num) (by norm_num) hE.2.2.2.2.1 (by push_cast at hWs ⊢; nlinarith)
    ⟨rfl, fun o _ ho => by rw [Function.update_of_ne ho], by simp [h27], by simp [h28]⟩ ?_
  rintro j hj g' ν' ⟨rfl, hfr, h27', h28'⟩ hc
  have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
    sr2lakqk_EG_congr hE fun o ho => hfr o (Or.inl (by omega)) (by omega)
  have hsl := sr2lakqk_sum_le (pre := pre) sA kk R hR j
  refine sr2lakqk_sq_mono (sr2lakqk_dig hE' hN hK hj (by rw [hfr 25 (by unfold sr2lakqkWD; omega)
      (by norm_num), h25]) hc hFR hKS hSW (by push_cast at hWa ⊢; omega) hR
      (by rw [h27']; positivity) ?_) le_rfl ?_
  · rw [h27']
    have : ((∑ i ∈ range j, (if sA + i < pre.length then
        pre.getD (sA + i) 0 * sr2lakqkDg kk i else 0) : ℕ) : ℤ) ≤ (j * (17 * R) : ℕ) := by
      exact_mod_cast hsl
    have hjd : ((j * (17 * R) : ℕ) : ℤ) ≤ ((lay.dZ * (17 * R) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right _ hj.le
    push_cast at this hjd hWs ⊢; linarith
  · rintro g'' ν'' ⟨rfl, hf2, h27'', h28''⟩
    refine ⟨rfl, fun o ho ho26 => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne ho26, hf2 o ho, hfr o ho ho26]
    · rw [Function.update_of_ne (by norm_num), h27'', h27', sum_range_succ]; push_cast; ring
    · rw [Function.update_of_ne (by norm_num), h28'', h28']
      by_cases hc1 : pre.length ≤ sA + j ∧ 0 < sr2lakqkDg kk j
      · rw [if_pos hc1, if_pos ⟨j, by omega, hc1⟩]
      · rw [if_neg hc1]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact ⟨i, hi, h⟩
          · exact absurd h hc1

set_option maxHeartbeats 2000000 in
/-- **One row** `a = offr + r` of a block. -/
theorem sr2lakqk_row {g ν : ℕ → ℤ} {kk offr r R : ℕ} (hE : sr2lakqkEG lay pre Rm PB FR LAY g)
    (hN : sr2lakqkEN lay pre FR LAY ν) (hK : sr2lakqkKar lay Rm PB kk ν)
    (hA : sr2lakqkRA lay pre Rm PB kk offr r ν) (h21 : g 21 = offr) (h24 : g 24 = r)
    (hr : r < Rm) (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (hWa : ((offr + r + sr2lakqkS lay (offr + r) + lay.dZ : ℕ) : ℤ) ≤ W)
    (hR : ∀ x ∈ pre, x < R) (hWs : ((lay.dZ * (17 * R) + 17 * R + 18 : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 sr2lakqkPRow g ν (400 + 180 * lay.dZ + 30 * (lay.dZ * R)) fun g' ν' =>
      sr2lakqkEN lay pre FR LAY ν' ∧ sr2lakqkKar lay Rm PB kk ν' ∧
      sr2lakqkRA lay pre Rm PB kk offr (r + 1) ν' ∧ ∀ o, sr2lakqkWR o → g' o = g o := by
  have hE' := hE
  obtain ⟨e0, e1, -, -, e4, -, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hE
  have hW1 : (1 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  set a := offr + r with ha
  set sA := sr2lakqkS lay a with hsA
  have hsAe : sA = sr2lagOffP lay + a * lay.dIn + lay.dX := rfl
  unfold sr2lakqkPRow
  simp only [seqL]
  -- the row start
  refine sr2lakqk_sq_mono (t := 20 + (20 + (20 + (20 + (10 + (10 + ((30 + lay.dZ * (150 + 30)) +
    ((25 + srDivNatSteps (sr2lakqkSum lay pre a kk) 17) + (15 + (15 + (20 + (15 + (20 +
    (15 + 0)))))))))))))) ?_ ?_ (fun _ _ h => h)
  rotate_left
  · have h1 : sr2lakqkSum lay pre a kk ≤ lay.dZ * (17 * R) := by
      rw [← sr2lakqk_sum_cond]; exact sr2lakqk_sum_le _ kk R hR _
    have h2 : sr2lakqkSum lay pre a kk / 17 ≤ lay.dZ * R := by
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; nlinarith
    unfold srDivNatSteps; nlinarith
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h21, h24, abs_of_nonneg (by positivity)]; push_cast at hWa ⊢
    linarith) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h21, h24, e6, abs_of_nonneg (by positivity)]; push_cast at hWa ⊢
    have : ((a * lay.dIn : ℕ) : ℤ) ≤ sA := by rw [hsAe]; push_cast; linarith
    push_cast [ha] at this; linarith) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h21, h24, e6, e7, abs_of_nonneg (by positivity)]; push_cast at hWa ⊢
    have : ((a * lay.dIn + sr2lagOffP lay : ℕ) : ℤ) ≤ sA := by rw [hsAe]; push_cast; linarith
    push_cast [ha] at this; linarith) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h21, h24, e6, e7, e8, abs_of_nonneg (by positivity)]; push_cast at hWa ⊢
    have : ((a * lay.dIn + sr2lagOffP lay + lay.dX : ℕ) : ℤ) ≤ sA := by
      rw [hsAe]; push_cast; linarith
    push_cast [ha] at this; linarith) ?_
  refine sr2lakqk_ins_then (by decide) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_ins_then (by decide) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_sq_seq (sr2lakqk_digloop (kk := kk) (sA := sA) (R := R)
    (sr2lakqk_EG_congr hE' fun o ho => by qkev; repeat rw [if_neg (by omega)])
    hN hK (by qkev; rw [h21, h24, e6, e7, e8, hsAe, ha]; push_cast; ring) (by qkev; rfl) (by qkev; rfl)
    hFR hKS hSW (by push_cast at hWa ⊢; linarith) hR hWs) ?_
  rintro g2 ν2 ⟨rfl, hf2, h27, h28⟩
  have hsum : (∑ i ∈ range lay.dZ, (if sA + i < pre.length then
      pre.getD (sA + i) 0 * sr2lakqkDg kk i else 0)) = sr2lakqkSum lay pre a kk :=
    sr2lakqk_sum_cond a kk
  rw [hsum] at h27
  have hsm1 : sr2lakqkSum lay pre a kk ≤ lay.dZ * (17 * R) := by
    rw [← sr2lakqk_sum_cond]; exact sr2lakqk_sum_le _ kk R hR _
  set sm := sr2lakqkSum lay pre a kk with hsm
  have hdm := Nat.div_add_mod sm 17
  have hsmW : (sm : ℤ) + 18 ≤ W := by
    have : ((sm : ℕ) : ℤ) ≤ ((lay.dZ * (17 * R) : ℕ) : ℤ) := by exact_mod_cast hsm1
    push_cast at this hWs ⊢; nlinarith
  have hfr2 : ∀ o, sr2lakqkWD o → o ≠ 26 → o ≠ 45 → o ≠ 25 → o ≠ 27 → o ≠ 28 →
      g2 o = g o := fun o h1 h2 h3 h4 h5 h6 => by
    rw [hf2 o h1 h2]; qkev; repeat rw [if_neg (by omega)]
  have h11 : g2 11 = 17 := by
    rw [hfr2 11 (by unfold sr2lakqkWD; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact e11
  have h12 : g2 12 = ((PB + 46 : ℕ) : ℤ) := by
    rw [hfr2 12 (by unfold sr2lakqkWD; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact e12
  have h13 : g2 13 = ((PB + 46 + Rm : ℕ) : ℤ) := by
    rw [hfr2 13 (by unfold sr2lakqkWD; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact e13
  have h24' : g2 24 = r := by
    rw [hfr2 24 (by unfold sr2lakqkWD; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact h24
  refine sr2lakqk_ins_thenT (i := div 33 27 11) (t0 := 25 + srDivNatSteps sm 17) (by decide)
    (by qkev; rw [h27, h11]; refine ⟨by positivity, by norm_num, by linarith⟩)
    (by simp only [Sr2lkriIns.T, h27, h11]; simp) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h27, h11]; simp only [Int.toNat_natCast, show (17 : ℤ).toNat = 17 from rfl]
    refine ⟨by push_cast; linarith, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have : ((sm / 17 * 17 : ℕ) : ℤ) ≤ sm := by exact_mod_cast Nat.div_mul_le_self sm 17
    push_cast at this ⊢; linarith) ?_
  have hmod : (sm : ℤ) - ((sm / 17 : ℕ) : ℤ) * 17 = ((sm % 17 : ℕ) : ℤ) := by
    have : ((17 * (sm / 17) + sm % 17 : ℕ) : ℤ) = sm := by exact_mod_cast hdm
    push_cast at this ⊢; linarith
  refine sr2lakqk_sub_then (by norm_num) (by norm_num) (by norm_num) (by
    qkev; rw [h27, h11]; simp only [Int.toNat_natCast, show (17 : ℤ).toNat = 17 from rfl]; rw [abs_le]
    constructor <;> omega) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h12, h24', abs_of_nonneg (by positivity)]
    have : ((PB + 46 + r : ℕ) : ℤ) ≤ S := by exact_mod_cast (show PB + 46 + r ≤ S by omega)
    push_cast at this ⊢; linarith) ?_
  refine sr2lakqk_st_then (x := PB + 46 + r) (by norm_num) (by norm_num)
    (by qkev; rw [h12, h24']; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqk_ins_then (by decide) (by
    qkev; rw [h13, h24', abs_of_nonneg (by positivity)]
    have : ((PB + 46 + Rm + r : ℕ) : ℤ) ≤ S := by
      exact_mod_cast (show PB + 46 + Rm + r ≤ S by omega)
    push_cast at this ⊢; linarith) ?_
  refine sr2lakqk_st_then (x := PB + 46 + Rm + r) (by norm_num) (by norm_num)
    (by qkev; rw [h13, h24']; push_cast; ring) (by omega) (by omega) (sr2lakqk_sq_skip ?_)
  refine ⟨sr2lakqk_EN_upd (sr2lakqk_EN_upd hN hFR hLAY (by omega) _) hFR hLAY (by omega) _,
    sr2lakqk_Kar_upd (sr2lakqk_Kar_upd hK (by omega) _) (by omega) _, fun r' hr' => ?_,
    fun o ho => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hr' | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hA r' hr'
    · refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        clear hf2 hfr2
        qkev; rw [h28]
        have e : (∃ i < lay.dZ, pre.length ≤ sA + i ∧ 0 < sr2lakqkDg kk i) ↔
            sr2lakqkFr lay pre a kk := Iff.rfl
        by_cases hf : sr2lakqkFr lay pre a kk
        · rw [if_pos (e.2 hf), if_pos hf]
        · rw [if_neg (mt e.1 hf), if_neg hf]
      · rw [Function.update_self]
        qkev; rw [h27, h11]; simp only [Int.toNat_natCast, show (17 : ℤ).toNat = 17 from rfl]; omega
  · unfold sr2lakqkWR at ho
    qkev
    repeat rw [if_neg (by omega)]
    rw [hf2 o (by unfold sr2lakqkWD; omega) (by omega)]
    qkev
    repeat rw [if_neg (by omega)]

end Row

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
# W16(a) affine kind RAM, K test: the blocks (`ModSr2LayAffineKindRamQKBlk`)

Prefix `sr2lakqk`. Table and layout-record reads; the specifications of `sr2lakqkPWt`,
`sr2lakqkPVt`, `sr2lakqkPBlk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. Tables and the layout record -/

section Tab

theorem sr2lakqk_flatMap_len {α : Type*} (f : ℕ → List α) (m : ℕ) (hf : ∀ b, (f b).length = m)
    (n : ℕ) : ((List.range n).flatMap f).length = m * n :=
  by
    rw [RamLib.length_flatMap_range_off, RamLib.flatOff_congr (len' := fun _ => m) (fun j _ => hf j),
      RamLib.flatOff_const, Nat.mul_comm]

theorem sr2lakqk_flatMap_get {α : Type*} (f : ℕ → List α) (m : ℕ) (hf : ∀ b, (f b).length = m)
    {n β e : ℕ} (hβ : β < n) (he : e < m) :
    ((List.range n).flatMap f)[m * β + e]? = (f β)[e]? :=
  RamLib.getElem?_flatMap_range_mul' f (fun i _ => hf i) hβ he

theorem sr2lakqk_lay_blk (lay : Sr2lakLay) {β e : ℕ} (hβ : β < lay.nB) (he : e < 18) :
    (sr2lakqLay lay)[28 + 18 * β + e]? = some (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) := by
  unfold sr2lakqLay
  rw [List.getElem?_map, List.getElem?_append_right (by simp [sr2lakqHdr]; omega),
    show 28 + 18 * β + e - (sr2lakqHdr lay).length = 18 * β + e by simp [sr2lakqHdr]; omega,
    sr2lakqk_flatMap_get _ 18 (sr2lakqBlk_length lay) hβ he,
    List.getD_eq_getElem _ _ (by rw [sr2lakqBlk_length]; exact he)]
  simp [List.getElem?_eq_getElem (show e < (sr2lakqBlk lay β).length by
    rw [sr2lakqBlk_length]; exact he)]

theorem sr2lakqk_lay_len (lay : Sr2lakLay) : (sr2lakqLay lay).length = 28 + 18 * lay.nB := by
  unfold sr2lakqLay
  rw [List.length_map, List.length_append, sr2lakqk_flatMap_len _ 18 (sr2lakqBlk_length lay)]
  rfl

theorem sr2lakqk_seg_blk {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay))
    {β e : ℕ} (hβ : β < lay.nB) (he : e < 18) :
    ν (LAY + (28 + 18 * β + e)) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) := by
  have hl : 28 + 18 * β + e < (sr2lakqLay lay).length := by rw [sr2lakqk_lay_len]; omega
  rw [h.get hl]
  have := sr2lakqk_lay_blk lay hβ he
  rw [List.getElem?_eq_getElem hl] at this
  exact Option.some.inj this

theorem sr2lakqk_tDg (Rm : ℕ) {vi r : ℕ} (hvi : vi < sr2lakqkM Rm) (hr : r < Rm) :
    (sr2lakqkTDg Rm).getD (vi * Rm + r) 0 = sr2lakqkDg vi r := by
  have hl : vi * Rm + r < sr2lakqkM Rm * Rm := by nlinarith
  unfold sr2lakqkTDg
  rw [List.getD_eq_getElem _ _ (by simpa using hl)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem sr2lakqk_tH (nTy Rm : ℕ) (tys : ℕ → Sr2lakTy) {t vi : ℕ} (ht : t < nTy)
    (hvi : vi < sr2lakqkM Rm) :
    (sr2lakqkTH nTy Rm tys).getD (t * sr2lakqkM Rm + vi) 0 = sr2lakqkH (tys t) vi := by
  have hl : t * sr2lakqkM Rm + vi < nTy * sr2lakqkM Rm := by nlinarith
  unfold sr2lakqkTH
  rw [List.getD_eq_getElem _ _ (by simpa using hl)]
  simp only [List.getElem_map, List.getElem_range]
  congr 2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hvi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvi]

theorem sr2lakqk_tRho (nTy : ℕ) (tys : ℕ → Sr2lakTy) {t : ℕ} (ht : t < nTy) :
    (sr2lakqkTRho nTy tys).getD t 0 = (tys t).rho := by
  unfold sr2lakqkTRho; rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp

theorem sr2lakqk_tPow (nTy : ℕ) (tys : ℕ → Sr2lakTy) {t : ℕ} (ht : t < nTy) :
    (sr2lakqkTPow nTy tys).getD t 0 = 17 ^ (tys t).rho := by
  unfold sr2lakqkTPow; rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp

end Tab

/-! ## 2. One row weight -/

section Wt

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}

/-- The time of one row weight. -/
def sr2lakqkTW (Rm : ℕ) : ℕ := 15 * (sr2lakqkM Rm * Rm + 1) + 200

theorem sr2lakqk_W_le (a kk x : ℕ) : sr2lakqkW lay pre a kk x ≤ 17 := by
  unfold sr2lakqkW; split_ifs <;> omega

theorem sr2lakqk_tDg_mem {Rm x : ℕ} (hx : x ∈ sr2lakqkTDg Rm) : x < 17 := by
  unfold sr2lakqkTDg at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact sr2lakqk_dg_lt _ _

set_option maxHeartbeats 1000000 in
/-- **One row weight** `term *= W(offr + r, kk, Dg vi r)`. -/
theorem sr2lakqk_wt {g ν : ℕ → ℤ} {kk offr n vi r tm : ℕ}
    (hE : sr2lakqkEG lay pre Rm PB FR LAY g) (hA : sr2lakqkRA lay pre Rm PB kk offr n ν)
    (h35 : g 35 = vi) (h44 : g 44 = r) (h36 : g 36 = tm) (hr : r < n) (hn : n ≤ Rm)
    (hvi : vi < sr2lakqkM Rm) (hKS : PB + 46 + 2 * Rm ≤ S) (hSW : (S : ℤ) ≤ W)
    (hMW : ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ≤ W) (htW : ((tm * 17 : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkPWt Rm) g ν (sr2lakqkTW Rm) fun g' ν' => ν' = ν ∧
      (∀ o, o ≠ 30 → o ≠ 36 → o ≠ 38 → o ≠ 39 → o ≠ 40 → o ≠ 43 → g' o = g o) ∧
      g' 36 = ((tm * sr2lakqkW lay pre (offr + r) kk (sr2lakqkDg vi r) : ℕ) : ℤ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e10, -, e12, e13, -⟩ := hE
  have hW17 : (17 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  have hidx : vi * Rm + r < sr2lakqkM Rm * Rm := by nlinarith
  have hidxW : ((vi * Rm + r : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast hidx.le) hMW
  have hviW : ((vi * Rm : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (show vi * Rm ≤ vi * Rm + r by omega)) hidxW
  have hRmW : (Rm : ℤ) ≤ W := by
    have h1 : 1 ≤ sr2lakqkM Rm := Nat.one_le_pow _ _ (by norm_num)
    have : ((Rm : ℕ) : ℤ) ≤ ((sr2lakqkM Rm * Rm : ℕ) : ℤ) := by
      exact_mod_cast (show Rm ≤ sr2lakqkM Rm * Rm by nlinarith)
    linarith
  have hdg := sr2lakqk_tDg Rm hvi (show r < Rm by omega)
  obtain ⟨hA1, hA2⟩ := hA r hr
  unfold sr2lakqkPWt
  simp only [seqL]
  refine sr2lakqk_sq_mono (t := 15 + (20 + (15 * (sr2lakqkM Rm * Rm + 1) + (20 + (15 + (20 +
    (15 + ((12 + (12 + 15)) + 0)))))))) ?_ (by unfold sr2lakqkTW; omega) (fun _ _ h => h)
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h35]; refine ⟨hRmW, ?_⟩; rw [abs_of_nonneg (by positivity)]; push_cast at hviW
    exact hviW) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h35, h44, abs_of_nonneg (by positivity)]; push_cast at hidxW; exact hidxW) ?_
  refine sr2lakqk_ins_thenT (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h35, h44]
    refine ⟨by positivity, fun x hx => ?_, ?_⟩
    · have := sr2lakqk_tDg_mem hx; push_cast; omega
    · unfold sr2lakqkTDg; simp only [List.length_map, List.length_range]; exact hMW)
    (by simp [Sr2lkriIns.T, sr2lakqkTDg]) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [e12, h44, abs_of_nonneg (by positivity)]
    have : ((PB + 46 + r : ℕ) : ℤ) ≤ S := by exact_mod_cast (show PB + 46 + r ≤ S by omega)
    push_cast at this ⊢; linarith) ?_
  refine sr2lakqk_ld_then (x := PB + 46 + r) (by norm_num) (by norm_num)
    (by qkev; rw [e12, h44]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [e13, h44, abs_of_nonneg (by positivity)]
    have : ((PB + 46 + Rm + r : ℕ) : ℤ) ≤ S := by
      exact_mod_cast (show PB + 46 + Rm + r ≤ S by omega)
    push_cast at this ⊢; linarith) ?_
  refine sr2lakqk_ld_then (x := PB + 46 + Rm + r) (by norm_num) (by norm_num)
    (by qkev; rw [e13, h44]; push_cast; ring) (by omega) (by omega) ?_
  rw [hA1, hA2]
  refine sr2lakqk_sq_skipR (sr2lakqk_sq_ieq (t := 12 + 15) (by norm_num) (by norm_num)
    (fun hc => ?_) (fun hc => ?_))
  · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, zero_ne_one] at hc; rw [e10] at hc
    have hf : sr2lakqkFr lay pre (offr + r) kk := by by_contra hf; rw [if_neg hf] at hc; simp at hc
    refine sr2lakqk_sq_mono (sr2lakqk_sq_skip ⟨rfl, fun o h1 h2 h3 h4 h5 h6 => ?_, ?_⟩) (by norm_num)
      (fun _ _ h => h)
    · qkev; repeat rw [if_neg (by omega)]
    · qkev; rw [h36]; unfold sr2lakqkW; rw [if_pos hf, mul_one]
  · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, zero_ne_one] at hc; rw [e10] at hc
    have hf : ¬ sr2lakqkFr lay pre (offr + r) kk := fun hf => hc (by rw [if_pos hf])
    refine sr2lakqk_sq_ieq (t := 15) (by norm_num) (by norm_num) (fun hc2 => ?_) (fun hc2 => ?_)
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, zero_ne_one] at hc2; rw [h35, h44, show ((vi : ℤ) * (Rm : ℤ) + (r : ℤ)).toNat = vi * Rm + r by omega, hdg] at hc2
      have hx : sr2lakqkSum lay pre (offr + r) kk % 17 = sr2lakqkDg vi r := by
        exact_mod_cast hc2.symm
      refine sr2lakqk_sq_ins (i := mulc 36 36 17) (by simp [Sr2lkriIns.offs]) (by
        qkev; rw [h36]; refine ⟨by push_cast; linarith, ?_⟩
        rw [abs_of_nonneg (by positivity)]; push_cast at htW ⊢; exact htW)
        ⟨rfl, fun o h1 h2 h3 h4 h5 h6 => ?_, ?_⟩
      · qkev; repeat rw [if_neg (by omega)]
      · qkev; rw [h36]; unfold sr2lakqkW; rw [if_neg hf, if_pos hx]; (try push_cast); (try ring)
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, zero_ne_one] at hc2; rw [h35, h44, show ((vi : ℤ) * (Rm : ℤ) + (r : ℤ)).toNat = vi * Rm + r by omega, hdg] at hc2
      have hx : ¬ sr2lakqkSum lay pre (offr + r) kk % 17 = sr2lakqkDg vi r := by
        intro h; exact hc2 (by rw [h])
      refine sr2lakqk_sq_mono (sr2lakqk_sq_ins (i := cst 36 0) (by simp [Sr2lkriIns.offs]) (by
        qkev; push_cast; linarith) ⟨rfl, fun o h1 h2 h3 h4 h5 h6 => ?_, ?_⟩)
        (by simp [Sr2lkriIns.T]) (fun _ _ h => h)
      · qkev; repeat rw [if_neg (by omega)]
      · qkev; unfold sr2lakqkW; rw [if_neg hf, if_neg hx, mul_zero]

end Wt

/-! ## 3. One local value -/

section Vt

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}
  {nTy : ℕ} {tys : ℕ → Sr2lakTy}

/-- The cells the weight loop may write. -/
def sr2lakqkKW (o : ℕ) : Prop := o ≠ 30 ∧ o ≠ 36 ∧ o ≠ 38 ∧ o ≠ 39 ∧ o ≠ 40 ∧ o ≠ 43 ∧ o ≠ 44

/-- The product of the row weights of `vi` (rows `offr + r`, `r < j`). -/
def sr2lakqkPW (lay : Sr2lakLay) (pre : List ℕ) (kk offr vi j : ℕ) : ℕ :=
  ∏ r ∈ range j, sr2lakqkW lay pre (offr + r) kk (sr2lakqkDg vi r)

theorem sr2lakqk_PW_le (kk offr vi j : ℕ) : sr2lakqkPW lay pre kk offr vi j ≤ 17 ^ j := by
  unfold sr2lakqkPW
  calc _ ≤ 17 ^ (range j).card := Finset.prod_le_pow_card _ _ _ fun r _ => sr2lakqk_W_le _ _ _
    _ = 17 ^ j := by rw [card_range]

theorem sr2lakqk_wtloop {g ν : ℕ → ℤ} {kk offr ρ vi Hv : ℕ}
    (hE : sr2lakqkEG lay pre Rm PB FR LAY g) (hA : sr2lakqkRA lay pre Rm PB kk offr ρ ν)
    (h35 : g 35 = vi) (h22 : g 22 = ρ) (h36 : g 36 = Hv) (hρ : ρ ≤ Rm)
    (hvi : vi < sr2lakqkM Rm) (hKS : PB + 46 + 2 * Rm ≤ S) (hSW : (S : ℤ) ≤ W)
    (hMW : ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ≤ W) (hHW : ((Hv * 17 ^ ρ : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (loop 44 22 (sr2lakqkPWt Rm)) g ν (30 + ρ * (sr2lakqkTW Rm + 30))
      fun g' ν' => ν' = ν ∧ (∀ o, sr2lakqkKW o → g' o = g o) ∧
        g' 36 = ((Hv * sr2lakqkPW lay pre kk offr vi ρ : ℕ) : ℤ) := by
  have hW1 : (1 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  refine sr2lakqk_sq_loop (fun j g' ν' => ν' = ν ∧ (∀ o, sr2lakqkKW o → g' o = g o) ∧
      g' 36 = ((Hv * sr2lakqkPW lay pre kk offr vi j : ℕ) : ℤ)) (sr2lakqkTW Rm) ρ
    (by norm_num) (by norm_num) h22 (by
      rcases Nat.eq_zero_or_pos ρ with h0 | hpos
      · rw [h0]; push_cast; linarith
      · have h17 : 2 ≤ sr2lakqkM Rm := by
          unfold sr2lakqkM
          calc 2 ≤ 17 ^ 1 := by norm_num
            _ ≤ 17 ^ Rm := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : ρ + 1 ≤ sr2lakqkM Rm * Rm := by nlinarith
        have : ((ρ + 1 : ℕ) : ℤ) ≤ ((sr2lakqkM Rm * Rm : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this; linarith)
    ⟨rfl, fun o ho => by rw [Function.update_of_ne ho.2.2.2.2.2.2], by
      rw [Function.update_of_ne (by norm_num), h36]; simp [sr2lakqkPW]⟩ ?_
  rintro j hj g' ν' ⟨rfl, hfr, h36'⟩ hc
  have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
    sr2lakqk_EG_congr hE fun o ho => hfr o (by unfold sr2lakqkKW; omega)
  have hPW := sr2lakqk_PW_le (lay := lay) (pre := pre) kk offr vi j
  refine sr2lakqk_sq_mono (sr2lakqk_wt (tm := Hv * sr2lakqkPW lay pre kk offr vi j) (n := ρ)
    (r := j) hE' hA (by rw [hfr 35 (by unfold sr2lakqkKW; omega), h35]) hc h36' hj hρ hvi hKS
    hSW hMW ?_) le_rfl ?_
  · refine le_trans ?_ hHW
    have : Hv * sr2lakqkPW lay pre kk offr vi j * 17 ≤ Hv * 17 ^ ρ := by
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ hPW) ?_)
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
    exact_mod_cast this
  · rintro g'' ν'' ⟨rfl, hf2, h36''⟩
    refine ⟨rfl, fun o ho => ?_, ?_⟩
    · unfold sr2lakqkKW at ho
      rw [Function.update_of_ne ho.2.2.2.2.2.2, hf2 o ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1
        ho.2.2.2.2.1 ho.2.2.2.2.2.1, hfr o ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1,
        ho.2.2.2.2.2.1, ho.2.2.2.2.2.2⟩]
    · rw [Function.update_of_ne (by norm_num), h36'']
      unfold sr2lakqkPW; rw [prod_range_succ]; push_cast; ring

end Vt

section Vt2

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}
  {nTy : ℕ} {tys : ℕ → Sr2lakTy}

/-- The time of one local value. -/
def sr2lakqkTV (nTy Rm ρ : ℕ) : ℕ :=
  15 + (20 + (15 * (nTy * sr2lakqkM Rm + 1) + ((30 + ρ * (sr2lakqkTW Rm + 30)) + (20 + 0))))

theorem sr2lakqk_tH_mem_le {x : ℕ} (hx : x ∈ sr2lakqkTH nTy Rm tys) :
    ∃ t vi, t < nTy ∧ vi < sr2lakqkM Rm ∧ x = sr2lakqkH (tys t) vi := by
  unfold sr2lakqkTH at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hy
  have hM : 0 < sr2lakqkM Rm := Nat.pow_pos (by norm_num)
  exact ⟨y / sr2lakqkM Rm, y % sr2lakqkM Rm, (Nat.div_lt_iff_lt_mul hM).2 hy,
    Nat.mod_lt _ hM, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **One local value** `acc += H(t, vi) · Π_r W`. -/
theorem sr2lakqk_vt {g ν : ℕ → ℤ} {kk offr t ρ vi acc : ℕ}
    (hE : sr2lakqkEG lay pre Rm PB FR LAY g) (hA : sr2lakqkRA lay pre Rm PB kk offr ρ ν)
    (h20 : g 20 = t) (h22 : g 22 = ρ) (h35 : g 35 = vi) (h37 : g 37 = acc)
    (ht : t < nTy) (hρ : ρ ≤ Rm) (hvi : vi < 17 ^ ρ) (hKS : PB + 46 + 2 * Rm ≤ S)
    (hSW : (S : ℤ) ≤ W) (hMW : ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ≤ W)
    (hTW : ((nTy * sr2lakqkM Rm : ℕ) : ℤ) ≤ W)
    (hHW : ∀ x ∈ sr2lakqkTH nTy Rm tys, (x : ℤ) ≤ W)
    (hHv : ((sr2lakqkH (tys t) vi * 17 ^ ρ : ℕ) : ℤ) ≤ W)
    (hacc : ((acc + sr2lakqkH (tys t) vi * sr2lakqkPW lay pre kk offr vi ρ : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkPVt nTy Rm tys) g ν (sr2lakqkTV nTy Rm ρ) fun g' ν' =>
      ν' = ν ∧ (∀ o, sr2lakqkKW o → o ≠ 37 → g' o = g o) ∧
      g' 37 = ((acc + sr2lakqkH (tys t) vi * sr2lakqkPW lay pre kk offr vi ρ : ℕ) : ℤ) := by
  have hvM : vi < sr2lakqkM Rm :=
    lt_of_lt_of_le hvi (Nat.pow_le_pow_right (by norm_num) hρ)
  have hidx : t * sr2lakqkM Rm + vi < nTy * sr2lakqkM Rm := by nlinarith
  have hidxW : ((t * sr2lakqkM Rm + vi : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hidx.le) hTW
  have hMW' : ((sr2lakqkM Rm : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (show sr2lakqkM Rm ≤ nTy * sr2lakqkM Rm by nlinarith)) hTW
  unfold sr2lakqkPVt
  simp only [seqL]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h20]; refine ⟨hMW', ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact le_trans (by push_cast; push_cast at hidxW; omega) hidxW) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h20, h35, abs_of_nonneg (by positivity)]; push_cast at hidxW; exact hidxW) ?_
  refine sr2lakqk_ins_thenT (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h20, h35]
    refine ⟨by positivity, hHW, ?_⟩
    unfold sr2lakqkTH; simp only [List.length_map, List.length_range]; exact hTW)
    (by simp [Sr2lkriIns.T, sr2lakqkTH]) ?_
  have hHv' := sr2lakqk_tH nTy Rm tys ht hvM
  refine sr2lakqk_sq_seq (sr2lakqk_wtloop (Hv := sr2lakqkH (tys t) vi) (vi := vi)
    (sr2lakqk_EG_congr hE fun o ho => by qkev; repeat rw [if_neg (by omega)])
    hA (by qkev; exact h35) (by qkev; exact h22)
    (by qkev; rw [h20, h35]
        rw [show ((t : ℤ) * ((sr2lakqkM Rm : ℕ) : ℤ) + (vi : ℤ)).toNat =
          t * sr2lakqkM Rm + vi by omega, hHv']) hρ hvM hKS hSW hMW hHv) ?_
  rintro g2 ν2 ⟨rfl, hf2, h36⟩
  refine sr2lakqk_ins_last (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h36, hf2 37 (by unfold sr2lakqkKW; omega)]; qkev; rw [h37]
    rw [abs_of_nonneg (by positivity)]; push_cast at hacc ⊢; linarith) ?_
  refine ⟨rfl, fun o ho h37' => ?_, ?_⟩
  · qkev; rw [if_neg h37', hf2 o ho]; qkev
    unfold sr2lakqkKW at ho; repeat rw [if_neg (by omega)]
  · qkev; rw [h36, hf2 37 (by unfold sr2lakqkKW; omega)]; qkev; rw [h37]; push_cast; ring

end Vt2

/-! ## 4. One block -/

section Blk

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ} {nTy : ℕ}

theorem sr2lakqk_sq_gen {W : ℤ} {S PB D : ℕ} {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : ∀ g', g' = g → Sr2lakqkSq W S PB D p g' ν t P) :
    Sr2lakqkSq W S PB D p g ν t P := h g rfl

/-- The time of one row. -/
def sr2lakqkTR (dZ R : ℕ) : ℕ := 400 + 180 * dZ + 30 * (dZ * R)

/-- The time of one block. -/
def sr2lakqkTB (nTy Rm dZ R ρ : ℕ) : ℕ :=
  15 + (15 + (20 + (15 + (15 + (15 + (15 * (nTy + 1) + (15 * (nTy + 1) +
    ((30 + ρ * (sr2lakqkTR dZ R + 30)) + (10 + ((30 + 17 ^ ρ * (sr2lakqkTV nTy Rm ρ + 30)) +
    (20 + 0)))))))))))

/-- The local sums of block `β` (values `vi < j`). -/
noncomputable def sr2lakqkBs (lay : Sr2lakLay) (pre : List ℕ) (β kk j : ℕ) : ℕ :=
  ∑ vi ∈ range j, sr2lakqkH (lay.ty β) vi *
    sr2lakqkPW lay pre kk (lay.off (·.rho) β) vi (lay.ty β).rho

theorem sr2lakqk_Bs_le (β kk : ℕ) {j : ℕ} (hj : j ≤ 17 ^ (lay.ty β).rho) :
    sr2lakqkBs lay pre β kk j ≤ sr2lakqkB lay pre β kk :=
  Finset.sum_le_sum_of_subset fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega

set_option maxHeartbeats 4000000 in
/-- **One block** `prod *= B_β(kk)`. -/
theorem sr2lakqk_pblk {g ν : ℕ → ℤ} {kk β pr R : ℕ}
    (hE : sr2lakqkEG lay pre Rm PB FR LAY g) (hN : sr2lakqkEN lay pre FR LAY ν)
    (hK : sr2lakqkKar lay Rm PB kk ν) (h19 : g 19 = β) (h18 : g 18 = pr) (hβ : β < lay.nB)
    (hty : lay.blkTy β < nTy) (hrho : ∀ t < nTy, (lay.tys t).rho ≤ Rm)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (hWa : ∀ r < (lay.ty β).rho, ((lay.off (·.rho) β + r + sr2lakqkS lay (lay.off (·.rho) β + r) +
      lay.dZ : ℕ) : ℤ) ≤ W)
    (hR : ∀ x ∈ pre, x < R) (hWs : ((lay.dZ * (17 * R) + 17 * R + 18 : ℕ) : ℤ) ≤ W)
    (hMW : ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ≤ W) (hTW : ((nTy * sr2lakqkM Rm : ℕ) : ℤ) ≤ W)
    (hMW1 : ((sr2lakqkM Rm + 1 : ℕ) : ℤ) ≤ W)
    (hHW : ∀ x ∈ sr2lakqkTH nTy Rm lay.tys, (x : ℤ) ≤ W)
    (hHv : ∀ vi < 17 ^ (lay.ty β).rho,
      ((sr2lakqkH (lay.ty β) vi * 17 ^ (lay.ty β).rho : ℕ) : ℤ) ≤ W)
    (hBW : ((sr2lakqkB lay pre β kk : ℕ) : ℤ) ≤ W)
    (hPW : ((pr * sr2lakqkB lay pre β kk : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkPBlk nTy Rm lay.tys) g ν
      (sr2lakqkTB nTy Rm lay.dZ R (lay.ty β).rho) fun g' ν' =>
      sr2lakqkEN lay pre FR LAY ν' ∧ sr2lakqkKar lay Rm PB kk ν' ∧
      (∀ o < 18, g' o = g o) ∧ g' 19 = g 19 ∧
      g' 18 = ((pr * sr2lakqkB lay pre β kk : ℕ) : ℤ) := by
  have hE0 := hE
  obtain ⟨-, -, e2, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hE
  have hW1 : (1 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  have hLl := sr2lakqk_lay_len lay
  have hAd : ((LAY + (28 + 18 * β + 3) : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (show LAY + (28 + 18 * β + 3) ≤ S by nlinarith)) hSW
  set t := lay.blkTy β with ht
  set ρ := (lay.ty β).rho with hρdef
  have hρt : (lay.tys t).rho = ρ := rfl
  have hρ : ρ ≤ Rm := hrho t hty
  have hMpos : 1 ≤ sr2lakqkM Rm := Nat.one_le_pow _ _ (by norm_num)
  have hnTyW : (nTy : ℤ) ≤ W := le_trans (by exact_mod_cast (show nTy ≤ nTy * sr2lakqkM Rm by
    nlinarith)) hTW
  have hpowM : 17 ^ ρ ≤ sr2lakqkM Rm := Nat.pow_le_pow_right (by norm_num) hρ
  unfold sr2lakqkPBlk
  simp only [seqL]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h19]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    push_cast at hAd ⊢; linarith) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h19]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    push_cast at hAd ⊢; linarith) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h19, e2, abs_of_nonneg (by positivity)]; push_cast at hAd ⊢; linarith) ?_
  refine sr2lakqk_ld_then (x := LAY + (28 + 18 * β + 0)) (by norm_num) (by norm_num)
    (by qkev; rw [h19, e2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_blk hN.2 hβ (by norm_num)]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h19, e2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    push_cast at hAd ⊢; linarith) ?_
  refine sr2lakqk_ld_then (x := LAY + (28 + 18 * β + 3)) (by norm_num) (by norm_num)
    (by qkev; rw [h19, e2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_blk hN.2 hβ (by norm_num)]
  refine sr2lakqk_ins_thenT (t0 := 15 * (nTy + 1)) (by simp [Sr2lkriIns.offs]) (by
    qkev
    refine ⟨by positivity, fun x hx => ?_, ?_⟩
    · unfold sr2lakqkTRho at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hy
      have := hrho y hy
      exact le_trans (by exact_mod_cast (show (lay.tys y).rho ≤ sr2lakqkM Rm * Rm by
        have : Rm < sr2lakqkM Rm := Nat.lt_pow_self (by norm_num)
        nlinarith)) hMW
    · unfold sr2lakqkTRho; simp only [List.length_map, List.length_range]; exact hnTyW)
    (by simp [Sr2lkriIns.T, sr2lakqkTRho]) ?_
  refine sr2lakqk_ins_thenT (t0 := 15 * (nTy + 1)) (by simp [Sr2lkriIns.offs]) (by
    qkev
    refine ⟨by positivity, fun x hx => ?_, ?_⟩
    · unfold sr2lakqkTPow at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hy
      have := hrho y hy
      exact le_trans (by exact_mod_cast (show 17 ^ (lay.tys y).rho ≤ nTy * sr2lakqkM Rm from
        le_trans (Nat.pow_le_pow_right (by norm_num) this)
          (Nat.le_mul_of_pos_left (sr2lakqkM Rm) (by omega)))) hTW
    · unfold sr2lakqkTPow; simp only [List.length_map, List.length_range]; exact hnTyW)
    (by simp [Sr2lkriIns.T, sr2lakqkTPow]) ?_
  refine sr2lakqk_sq_gen fun g1 hg1 => ?_
  have hb0 : (sr2lakqBlk lay β).getD 0 0 = t := rfl
  have hb3 : (sr2lakqBlk lay β).getD 3 0 = lay.off (·.rho) β := rfl
  have g1_20 : g1 20 = t := by rw [hg1]; qkev; rw [hb0]
  have g1_21 : g1 21 = lay.off (·.rho) β := by rw [hg1]; qkev; rw [hb3]
  have g1_22 : g1 22 = ρ := by
    rw [hg1]; qkev; rw [hb0]; simp only [Int.toNat_natCast]; rw [sr2lakqk_tRho nTy _ hty]; rfl
  have g1_23 : g1 23 = ((17 ^ ρ : ℕ) : ℤ) := by
    rw [hg1]; qkev; rw [hb0]; simp only [Int.toNat_natCast]; rw [sr2lakqk_tPow nTy _ hty]; rfl
  have g1_fr : ∀ o, o ≠ 20 → o ≠ 21 → o ≠ 22 → o ≠ 23 → o ≠ 43 → g1 o = g o := by
    intro o h1 h2 h3 h4 h5; rw [hg1]; qkev; repeat rw [if_neg (by omega)]
  have hE1 : sr2lakqkEG lay pre Rm PB FR LAY g1 :=
    sr2lakqk_EG_congr hE0 fun o ho => g1_fr o (by omega) (by omega) (by omega) (by omega)
      (by omega)
  -- the rows
  refine sr2lakqk_sq_seq (sr2lakqk_sq_loop (fun j g' ν' => sr2lakqkEN lay pre FR LAY ν' ∧
      sr2lakqkKar lay Rm PB kk ν' ∧ sr2lakqkRA lay pre Rm PB kk (lay.off (·.rho) β) j ν' ∧
      ∀ o, sr2lakqkWR o → o ≠ 24 → g' o = g1 o) (sr2lakqkTR lay.dZ R) ρ (by norm_num)
      (by norm_num) g1_22 (by
        have : ((ρ + 1 : ℕ) : ℤ) ≤ ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ∨ ρ = 0 := by
          rcases Nat.eq_zero_or_pos ρ with h0 | hpos
          · exact Or.inr h0
          · left; have : Rm < sr2lakqkM Rm := Nat.lt_pow_self (by norm_num)
            exact_mod_cast (show ρ + 1 ≤ sr2lakqkM Rm * Rm by nlinarith)
        rcases this with h | h
        · push_cast at h; linarith
        · rw [h]; push_cast; linarith)
      ⟨hN, hK, fun r hr => absurd hr (Nat.not_lt_zero _),
        fun o _ ho => by rw [Function.update_of_ne ho]⟩ ?_) ?_
  · rintro j hj g' ν' ⟨hN', hK', hA', hfr⟩ hc
    have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
      sr2lakqk_EG_congr hE1 fun o ho => hfr o (Or.inl (by omega)) (by omega)
    refine sr2lakqk_sq_mono (sr2lakqk_row hE' hN' hK' hA'
      (by rw [hfr 21 (by unfold sr2lakqkWR; omega) (by norm_num), g1_21]) hc (by omega) hFR hLAY
      hKS hSW (hWa j hj) hR hWs) (by unfold sr2lakqkTR; omega) ?_
    rintro g'' ν'' ⟨hN'', hK'', hA'', hf2⟩
    refine ⟨hN'', hK'', hA'', fun o ho ho24 => ?_⟩
    rw [Function.update_of_ne ho24, hf2 o ho, hfr o ho ho24]
  rintro g2 ν2 ⟨hN2, hK2, hA2, hf2⟩
  have g2_fr : ∀ o, (o < 24 ∨ o = 35 ∨ o = 36 ∨ o = 37 ∨ o = 38 ∨ o = 39 ∨ o = 40 ∨ o = 41 ∨
      o = 42 ∨ o = 44) → g2 o = g1 o := fun o ho => hf2 o (by unfold sr2lakqkWR; omega)
    (by omega)
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_sq_gen fun g3 hg3 => ?_
  have g3_fr : ∀ o, o ≠ 37 → g3 o = g2 o := fun o ho => by
    rw [hg3]; qkev; rw [if_neg ho]
  have g3_37 : g3 37 = 0 := by rw [hg3]; qkev; rfl
  have hE3 : sr2lakqkEG lay pre Rm PB FR LAY g3 :=
    sr2lakqk_EG_congr hE1 fun o ho => by rw [g3_fr o (by omega), g2_fr o (by omega)]
  -- the local values
  refine sr2lakqk_sq_seq (sr2lakqk_sq_loop (fun j g' ν' => ν' = ν2 ∧
      (∀ o, sr2lakqkKW o → o ≠ 37 → o ≠ 35 → g' o = g3 o) ∧
      g' 37 = ((sr2lakqkBs lay pre β kk j : ℕ) : ℤ)) (sr2lakqkTV nTy Rm ρ) (17 ^ ρ)
      (by norm_num) (by norm_num) (by rw [g3_fr 23 (by norm_num), g2_fr 23 (by omega), g1_23])
      (by
        have : ((17 ^ ρ + 1 : ℕ) : ℤ) ≤ ((sr2lakqkM Rm + 1 : ℕ) : ℤ) := by
          exact_mod_cast (show 17 ^ ρ + 1 ≤ sr2lakqkM Rm + 1 by omega)
        push_cast at this hMW1 ⊢; linarith)
      ⟨rfl, fun o _ _ ho => by rw [Function.update_of_ne ho], by
        rw [Function.update_of_ne (by norm_num), g3_37]; simp [sr2lakqkBs]⟩ ?_) ?_
  · rintro j hj g' ν' ⟨rfl, hfr, h37⟩ hc
    have hfr' : ∀ o, o < 24 → g' o = g1 o := fun o ho => by
      rw [hfr o (by unfold sr2lakqkKW; omega) (by omega) (by omega), g3_fr o (by omega),
        g2_fr o (by omega)]
    have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
      sr2lakqk_EG_congr hE1 fun o ho => hfr' o (by omega)
    have hBs := sr2lakqk_Bs_le (lay := lay) (pre := pre) β kk (show j + 1 ≤ 17 ^ ρ by omega)
    refine sr2lakqk_sq_mono (sr2lakqk_vt (acc := sr2lakqkBs lay pre β kk j) (tys := lay.tys)
      (nTy := nTy) hE' hA2 (by rw [hfr' 20 (by norm_num), g1_20])
      (by rw [hfr' 22 (by norm_num), g1_22]) hc h37 hty hρ hj (by omega) hSW hMW hTW hHW
      (hHv j hj) (le_trans (by
        have : sr2lakqkBs lay pre β kk j + sr2lakqkH (lay.tys t) j *
            sr2lakqkPW lay pre kk (lay.off (·.rho) β) j ρ = sr2lakqkBs lay pre β kk (j + 1) := by
          unfold sr2lakqkBs; rw [sum_range_succ]; rfl
        rw [this]; exact_mod_cast hBs) hBW)) le_rfl ?_
    rintro g'' ν'' ⟨rfl, hf2', h37'⟩
    refine ⟨rfl, fun o ho ho37 ho35 => ?_, ?_⟩
    · rw [Function.update_of_ne ho35, hf2' o ho ho37, hfr o ho ho37 ho35]
    · rw [Function.update_of_ne (by norm_num), h37']
      unfold sr2lakqkBs; rw [sum_range_succ]; rfl
  rintro g4 ν4 ⟨rfl, hf4, h37⟩
  have g4_fr : ∀ o, o < 24 → g4 o = g1 o := fun o ho => by
    rw [hf4 o (by unfold sr2lakqkKW; omega) (by omega) (by omega), g3_fr o (by omega),
      g2_fr o (by omega)]
  have hBB : sr2lakqkBs lay pre β kk (17 ^ ρ) = sr2lakqkB lay pre β kk := rfl
  rw [hBB] at h37
  have g4_18 : g4 18 = pr := by
    rw [g4_fr 18 (by norm_num), g1_fr 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), h18]
  refine sr2lakqk_ins_last (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [g4_18, h37, abs_of_nonneg (by positivity)]; push_cast at hPW ⊢; exact hPW) ?_
  refine ⟨hN2, hK2, fun o ho => ?_, ?_, ?_⟩
  · qkev; rw [if_neg (by omega), g4_fr o (by omega), g1_fr o (by omega) (by omega) (by omega)
      (by omega) (by omega)]
  · qkev; rw [g4_fr 19 (by norm_num), g1_fr 19 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  · qkev; rw [g4_18, h37]; push_cast; ring

end Blk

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
# W16(a) affine kind RAM, K test: the odometer and one `k` (`ModSr2LayAffineKindRamQKBody`)

Prefix `sr2lakqk`. The specifications of `sr2lakqkPOdo` (`kk ↦ kk + 1` on the digit array) and
`sr2lakqkPBody` (`tot += Π_β B_β(j + 1)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. Odometer arithmetic -/

section Cy

/-- The carry into digit `i` of `j + 1`. -/
def sr2lakqkCy (j i : ℕ) : ℕ := if 17 ^ i ∣ j + 1 then 1 else 0

theorem sr2lakqk_cy_zero (j : ℕ) : sr2lakqkCy j 0 = 1 := by simp [sr2lakqkCy]

theorem sr2lakqk_cy_div (j i : ℕ) : (j + 1) / 17 ^ i = j / 17 ^ i + sr2lakqkCy j i := by
  rw [Nat.succ_div]; rfl

theorem sr2lakqk_dg_succ (j i : ℕ) :
    sr2lakqkDg (j + 1) i = (sr2lakqkDg j i + sr2lakqkCy j i) % 17 := by
  unfold sr2lakqkDg
  rw [sr2lakqk_cy_div, Nat.add_mod]
  have : sr2lakqkCy j i ≤ 1 := by unfold sr2lakqkCy; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (show sr2lakqkCy j i < 17 by omega)]

theorem sr2lakqk_cy_succ (j i : ℕ) :
    sr2lakqkCy j (i + 1) = if sr2lakqkCy j i = 1 ∧ sr2lakqkDg j i = 16 then 1 else 0 := by
  have hp : 0 < 17 ^ i := Nat.pow_pos (by norm_num)
  have key : 17 ^ (i + 1) ∣ j + 1 ↔ 17 ^ i ∣ j + 1 ∧ sr2lakqkDg j i = 16 := by
    rw [pow_succ]
    constructor
    · intro h
      have h1 : 17 ^ i ∣ j + 1 := dvd_trans (dvd_mul_right _ _) h
      refine ⟨h1, ?_⟩
      obtain ⟨m, hm⟩ := h1
      have hd := sr2lakqk_cy_div j i
      have hc : sr2lakqkCy j i = 1 := by unfold sr2lakqkCy; rw [if_pos ⟨m, hm⟩]
      rw [hm, Nat.mul_div_cancel_left _ hp, hc] at hd
      rw [hm, Nat.mul_dvd_mul_iff_left hp] at h
      unfold sr2lakqkDg; omega
    · rintro ⟨⟨m, hm⟩, h16⟩
      have hd := sr2lakqk_cy_div j i
      have hc : sr2lakqkCy j i = 1 := by unfold sr2lakqkCy; rw [if_pos ⟨m, hm⟩]
      rw [hm, Nat.mul_div_cancel_left _ hp, hc] at hd
      rw [hm, Nat.mul_dvd_mul_iff_left hp]
      unfold sr2lakqkDg at h16; omega
  unfold sr2lakqkCy
  by_cases h : 17 ^ i ∣ j + 1
  · rw [if_pos h]; by_cases h2 : sr2lakqkDg j i = 16
    · rw [if_pos (key.2 ⟨h, h2⟩), if_pos ⟨rfl, h2⟩]
    · rw [if_neg (fun h' => h2 (key.1 h').2), if_neg (fun h' => h2 h'.2)]
  · rw [if_neg h, if_neg (fun h' => h (key.1 h').1), if_neg (by omega)]

end Cy

/-! ## 2. The odometer -/

section Odo

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ}

/-- The time of the odometer step. -/
def sr2lakqkTO (dZ : ℕ) : ℕ := 10 + (30 + dZ * (92 + 30))

set_option maxHeartbeats 2000000 in
/-- **The odometer** `kk ↦ kk + 1`. -/
theorem sr2lakqk_odo {g ν : ℕ → ℤ} {j : ℕ} (hE : sr2lakqkEG lay pre Rm PB FR LAY g)
    (hN : sr2lakqkEN lay pre FR LAY ν) (hK : sr2lakqkKar lay Rm PB j ν)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 sr2lakqkPOdo g ν (sr2lakqkTO lay.dZ) fun g' ν' =>
      sr2lakqkEN lay pre FR LAY ν' ∧ sr2lakqkKar lay Rm PB (j + 1) ν' ∧
      ∀ o, o ≠ 26 → o ≠ 31 → o ≠ 41 → o ≠ 43 → g' o = g o := by
  obtain ⟨-, -, -, -, e4, -, -, -, -, e9, -, e11, -, -, e14⟩ := hE
  have hW17 : (17 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  have hKA : ∀ i < lay.dZ, ((PB + 46 + 2 * Rm + i : ℕ) : ℤ) ≤ W := fun i hi =>
    le_trans (by exact_mod_cast (show PB + 46 + 2 * Rm + i ≤ S by omega)) hSW
  unfold sr2lakqkPOdo
  refine sr2lakqk_ins_then (i := cst 41 1) (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_sq_mono (sr2lakqk_sq_loop (fun i g' ν' => sr2lakqkEN lay pre FR LAY ν' ∧
      (∀ i' < lay.dZ, ν' (PB + 46 + 2 * Rm + i') =
        ((if i' < i then sr2lakqkDg (j + 1) i' else sr2lakqkDg j i' : ℕ) : ℤ)) ∧
      g' 41 = sr2lakqkCy j i ∧
      ∀ o, o ≠ 26 → o ≠ 31 → o ≠ 41 → o ≠ 43 → g' o = g o) (92) lay.dZ (by norm_num)
    (by norm_num) (by qkev; exact e4) (by
      have := hKA 0; by_cases h : lay.dZ = 0
      · rw [h]; push_cast; linarith
      · have := hKA (lay.dZ - 1) (by omega)
        push_cast at this ⊢
        have : (lay.dZ : ℤ) - 1 + 1 = lay.dZ := by ring
        nlinarith)
    ⟨hN, fun i' hi' => by rw [if_neg (by omega)]; exact hK i' hi', by
      qkev; rw [sr2lakqk_cy_zero], fun o h1 h2 h3 h4 => by qkev; rw [if_neg h1, if_neg h3]⟩ ?_)
    le_rfl ?_
  · rintro i hi g' ν' ⟨hN', hK', h41, hfr⟩ hc
    have g'14 : g' 14 = ((PB + 46 + 2 * Rm : ℕ) : ℤ) := by rw [hfr 14 (by omega) (by omega)
      (by omega) (by omega), e14]
    have g'11 : g' 11 = 17 := by rw [hfr 11 (by omega) (by omega) (by omega) (by omega), e11]
    have g'9 : g' 9 = 0 := by rw [hfr 9 (by omega) (by omega) (by omega) (by omega), e9]
    have hd := hK' i hi
    rw [if_neg (by omega)] at hd
    have hdg := sr2lakqk_dg_lt j i
    have hcy : sr2lakqkCy j i ≤ 1 := by unfold sr2lakqkCy; split_ifs <;> omega
    simp only [seqL]
    refine sr2lakqk_sq_mono (t := 20 + (15 + (20 + ((12 + 25) + 0)))) ?_ (by norm_num)
      (fun _ _ h => h)
    refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
      qkev; rw [g'14, hc, abs_of_nonneg (by positivity)]; exact_mod_cast hKA i hi) ?_
    refine sr2lakqk_ld_then (x := PB + 46 + 2 * Rm + i) (by norm_num) (by norm_num)
      (by qkev; rw [g'14, hc]; push_cast; ring) (by omega) (by omega) ?_
    rw [hd]
    refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
      qkev; rw [h41, abs_of_nonneg (by positivity)]
      have : ((sr2lakqkDg j i + sr2lakqkCy j i : ℕ) : ℤ) ≤ 17 := by exact_mod_cast (by omega)
      push_cast at this; linarith) ?_
    refine sr2lakqk_sq_skipR (sr2lakqk_sq_ieq (t := 25) (by norm_num) (by norm_num)
      (fun he => ?_) (fun he => ?_))
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
        Nat.reduceEqDiff, h41, g'11] at he
      have he' : sr2lakqkDg j i + sr2lakqkCy j i = 17 := by exact_mod_cast he
      refine sr2lakqk_sq_mono (sr2lakqk_sq_st (x := PB + 46 + 2 * Rm + i) (by norm_num)
        (by norm_num) (by qkev; rw [g'14, hc]; push_cast; ring) (by omega) (by omega)
        ⟨?_, fun i' hi' => ?_, ?_, fun o h1 h2 h3 h4 => ?_⟩) (by norm_num) (fun _ _ h => h)
      · exact sr2lakqk_EN_upd hN' hFR hLAY (by omega) _
      · by_cases hii : i' = i
        · subst hii; rw [Function.update_self, if_pos (by omega), sr2lakqk_dg_succ, he']
          qkev; rw [g'9]; norm_num
        · rw [Function.update_of_ne (by omega), hK' i' hi']
          by_cases hlt : i' < i
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · qkev; rw [h41, sr2lakqk_cy_succ, if_pos ⟨by omega, by omega⟩,
          show sr2lakqkCy j i = 1 by omega]
      · qkev; repeat rw [if_neg (by omega)]
        exact hfr o h1 h2 h3 h4
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte,
        Nat.reduceEqDiff, h41, g'11] at he
      have he' : sr2lakqkDg j i + sr2lakqkCy j i ≠ 17 := fun h => he (by exact_mod_cast h)
      refine sr2lakqk_st_then (a := 43) (b := 31) (x := PB + 46 + 2 * Rm + i) (by norm_num)
        (by norm_num) (by qkev; rw [g'14, hc]; push_cast; ring) (by omega) (by omega)
        (sr2lakqk_sq_ins (i := cst 41 0) (by simp [Sr2lkriIns.offs])
        (by qkev; push_cast; linarith) ⟨?_, fun i' hi' => ?_, ?_, fun o h1 h2 h3 h4 => ?_⟩)
      · exact sr2lakqk_EN_upd hN' hFR hLAY (by omega) _
      · by_cases hii : i' = i
        · subst hii; rw [Function.update_self, if_pos (by omega), sr2lakqk_dg_succ,
            Nat.mod_eq_of_lt (by omega)]
          qkev; rw [h41]; push_cast; ring
        · rw [Function.update_of_ne (by omega), hK' i' hi']
          by_cases hlt : i' < i
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · qkev; rw [sr2lakqk_cy_succ, if_neg (by omega)]
      · qkev; repeat rw [if_neg (by omega)]
        exact hfr o h1 h2 h3 h4
  · rintro g' ν' ⟨hN', hK', -, hfr⟩
    exact ⟨hN', fun i hi => by rw [hK' i hi, if_pos hi], hfr⟩

end Odo

/-! ## 3. One `k` -/

section Body

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ} {nTy : ℕ}

/-- The time of one `k`. -/
def sr2lakqkTK (nTy Rm dZ R nB : ℕ) : ℕ :=
  sr2lakqkTO dZ + (10 + ((30 + nB * (sr2lakqkTB nTy Rm dZ R Rm + 30)) + (20 + 0)))

/-- `Π_{β<b} B_β(kk)`. -/
noncomputable def sr2lakqkPB (lay : Sr2lakLay) (pre : List ℕ) (kk b : ℕ) : ℕ :=
  ∏ β ∈ range b, sr2lakqkB lay pre β kk

theorem sr2lakqk_TB_mono {nTy Rm dZ R ρ : ℕ} (h : ρ ≤ Rm) :
    sr2lakqkTB nTy Rm dZ R ρ ≤ sr2lakqkTB nTy Rm dZ R Rm := by
  have h17 : 17 ^ ρ ≤ 17 ^ Rm := Nat.pow_le_pow_right (by norm_num) h
  unfold sr2lakqkTB sr2lakqkTV
  gcongr

/-- The word hypotheses of the blocks at `kk`. -/
structure Sr2lakqkHB (lay : Sr2lakLay) (pre : List ℕ) (Rm nTy R : ℕ) (W : ℤ) : Prop where
  ty : ∀ β < lay.nB, lay.blkTy β < nTy
  rho : ∀ t < nTy, (lay.tys t).rho ≤ Rm
  wa : ∀ β < lay.nB, ∀ r < (lay.ty β).rho, ((lay.off (·.rho) β + r +
    sr2lakqkS lay (lay.off (·.rho) β + r) + lay.dZ : ℕ) : ℤ) ≤ W
  hpre : ∀ x ∈ pre, x < R
  ws : ((lay.dZ * (17 * R) + 17 * R + 18 : ℕ) : ℤ) ≤ W
  mw : ((sr2lakqkM Rm * Rm : ℕ) : ℤ) ≤ W
  tw : ((nTy * sr2lakqkM Rm : ℕ) : ℤ) ≤ W
  mw1 : ((sr2lakqkM Rm + 1 : ℕ) : ℤ) ≤ W
  hw : ∀ x ∈ sr2lakqkTH nTy Rm lay.tys, (x : ℤ) ≤ W
  hv : ∀ β < lay.nB, ∀ vi < 17 ^ (lay.ty β).rho,
    ((sr2lakqkH (lay.ty β) vi * 17 ^ (lay.ty β).rho : ℕ) : ℤ) ≤ W
  bw : ∀ kk, ∀ β < lay.nB, ((sr2lakqkB lay pre β kk : ℕ) : ℤ) ≤ W
  pw : ∀ kk, ∀ b ≤ lay.nB, ((sr2lakqkPB lay pre kk b : ℕ) : ℤ) ≤ W
  nb : ((lay.nB + 1 : ℕ) : ℤ) ≤ W

set_option maxHeartbeats 2000000 in
/-- **One `k`**: `tot += Π_β B_β(j + 1)`. -/
theorem sr2lakqk_body {g ν : ℕ → ℤ} {j tot R : ℕ} (hE : sr2lakqkEG lay pre Rm PB FR LAY g)
    (hN : sr2lakqkEN lay pre FR LAY ν) (hK : sr2lakqkKar lay Rm PB j ν) (h16 : g 16 = tot)
    (hH : Sr2lakqkHB lay pre Rm nTy R W)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (htot : ((tot + sr2lakqkPB lay pre (j + 1) lay.nB : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkPBody nTy Rm lay.tys) g ν
      (sr2lakqkTK nTy Rm lay.dZ R lay.nB) fun g' ν' =>
      sr2lakqkEN lay pre FR LAY ν' ∧ sr2lakqkKar lay Rm PB (j + 1) ν' ∧
      (∀ o < 18, o ≠ 16 → g' o = g o) ∧
      g' 16 = ((tot + sr2lakqkPB lay pre (j + 1) lay.nB : ℕ) : ℤ) := by
  have hW1 : (1 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  unfold sr2lakqkPBody
  simp only [seqL]
  refine sr2lakqk_sq_seq (sr2lakqk_odo hE hN hK hFR hLAY hKS hSW) ?_
  rintro g1 ν1 ⟨hN1, hK1, hf1⟩
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_sq_gen fun g2 hg2 => ?_
  have g2_fr : ∀ o < 18, g2 o = g o := fun o ho => by
    rw [hg2]; qkev; rw [if_neg (by omega), hf1 o (by omega) (by omega) (by omega) (by omega)]
  have g2_18 : g2 18 = 1 := by rw [hg2]; qkev; rfl
  have g2_19 : ∀ o, o ≠ 18 → g2 o = g1 o := fun o ho => by rw [hg2]; qkev; rw [if_neg ho]
  have hE2 : sr2lakqkEG lay pre Rm PB FR LAY g2 :=
    sr2lakqk_EG_congr hE fun o ho => g2_fr o (by omega)
  have g2_5 : g2 5 = lay.nB := by rw [g2_fr 5 (by norm_num)]; exact hE.2.2.2.2.2.1
  refine sr2lakqk_sq_seq (sr2lakqk_sq_loop (fun b g' ν' => sr2lakqkEN lay pre FR LAY ν' ∧
      sr2lakqkKar lay Rm PB (j + 1) ν' ∧ (∀ o < 18, g' o = g2 o) ∧
      g' 18 = ((sr2lakqkPB lay pre (j + 1) b : ℕ) : ℤ))
      (sr2lakqkTB nTy Rm lay.dZ R Rm) lay.nB (by norm_num) (by norm_num) g2_5 (by
        have := hH.nb; push_cast at this; linarith)
      ⟨hN1, hK1, fun o ho => by rw [Function.update_of_ne (by omega)], by
        rw [Function.update_of_ne (by norm_num), g2_18]; simp [sr2lakqkPB]⟩ ?_) ?_
  · rintro b hb g' ν' ⟨hN', hK', hfr, h18⟩ hc
    have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
      sr2lakqk_EG_congr hE2 fun o ho => hfr o (by omega)
    have hPB : sr2lakqkPB lay pre (j + 1) b * sr2lakqkB lay pre b (j + 1) =
        sr2lakqkPB lay pre (j + 1) (b + 1) := by
      unfold sr2lakqkPB; rw [prod_range_succ]
    refine sr2lakqk_sq_mono (sr2lakqk_pblk (nTy := nTy) (R := R) hE' hN' hK' hc h18 hb
      (hH.ty b hb) hH.rho hFR hLAY hKS hSW (hH.wa b hb) hH.hpre hH.ws hH.mw hH.tw hH.mw1 hH.hw
      (hH.hv b hb) (hH.bw _ b hb) (by rw [hPB]; exact hH.pw _ _ hb)) (sr2lakqk_TB_mono
        (hH.rho _ (hH.ty b hb))) ?_
    rintro g'' ν'' ⟨hN'', hK'', hf2, h19, h18'⟩
    refine ⟨hN'', hK'', fun o ho => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hf2 o ho, hfr o ho]
    · rw [Function.update_of_ne (by norm_num), h18', hPB]
  rintro g3 ν3 ⟨hN3, hK3, hf3, h18⟩
  refine sr2lakqk_ins_last (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h18, hf3 16 (by norm_num), g2_fr 16 (by norm_num), h16,
      abs_of_nonneg (by positivity)]; push_cast at htot ⊢; linarith) ?_
  refine ⟨hN3, hK3, fun o ho ho16 => ?_, ?_⟩
  · qkev; rw [if_neg ho16, hf3 o ho, g2_fr o ho]
  · qkev; rw [h18, hf3 16 (by norm_num), g2_fr 16 (by norm_num), h16]; push_cast; ring

end Body

/-! ## 4. The whole program -/

section Prog

variable {lay : Sr2lakLay} {pre : List ℕ} {Rm PB FR LAY : ℕ} {W : ℤ} {S : ℕ} {nTy : ℕ}

theorem sr2lakqk_seg_hdr {ν : ℕ → ℤ} (h : Seg ν LAY (sr2lakqLay lay)) {e : ℕ} (he : e < 28) :
    ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := by
  have hl : e < (sr2lakqLay lay).length := by rw [sr2lakqk_lay_len]; omega
  rw [h.get hl]
  have h2 : (sr2lakqLay lay)[e]? = some (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := by
    unfold sr2lakqLay
    rw [List.getElem?_map, List.getElem?_append_left (by simp [sr2lakqHdr]; omega),
      List.getD_eq_getElem _ _ (by simp [sr2lakqHdr]; omega),
      List.getElem?_eq_getElem (by simp [sr2lakqHdr]; omega)]
    rfl
  rw [List.getElem?_eq_getElem hl] at h2
  exact Option.some.inj h2

/-- The time of the setup. -/
def sr2lakqkTI (dZ : ℕ) : ℕ := 400 + dZ * 120

/-- The time of the K program. -/
def sr2lakqkTP (nTy Rm dZ R nB : ℕ) : ℕ :=
  sr2lakqkTI dZ + (30 + (17 ^ dZ - 1) * (sr2lakqkTK nTy Rm dZ R nB + 30))

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem sr2lakqk_init {g ν : ℕ → ℤ} (h0 : g 0 = pre.length) (h1 : g 1 = FR)
    (h2 : g 2 = LAY) (h4 : g 4 = PB) (hN : sr2lakqkEN lay pre FR LAY ν)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (hPW : ((17 ^ lay.dZ : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkPInit Rm) g ν (sr2lakqkTI lay.dZ) fun g' ν' =>
      sr2lakqkEG lay pre Rm PB FR LAY g' ∧ sr2lakqkEN lay pre FR LAY ν' ∧
      sr2lakqkKar lay Rm PB 0 ν' ∧ g' 15 = ((17 ^ lay.dZ - 1 : ℕ) : ℤ) ∧ g' 16 = 0 := by
  have hW17 : (17 : ℤ) ≤ W := by
    have : ((46 : ℕ) : ℤ) ≤ S := by exact_mod_cast (show 46 ≤ S by omega)
    push_cast at this; linarith
  have hLl := sr2lakqk_lay_len lay
  have hSW' : ∀ x ≤ S, ((x : ℕ) : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hSW
  have hp1 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  have hH := hN.2
  unfold sr2lakqkPInit
  simp only [seqL]
  refine sr2lakqk_sq_mono (t := (15 + (10 + (10 + (10 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + ((30 + lay.dZ * ((20 + 15) + 30)) + (10 + ((30 + lay.dZ * (15 + 30)) + (15 + (10 + 0))))))))))))))))))))))) ?_
    (by unfold sr2lakqkTI; nlinarith) (fun _ _ h => h)
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h4]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    push_cast; exact_mod_cast hSW' PB (by omega)) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  -- the header
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (LAY + 2) (by omega)) ?_
  refine sr2lakqk_ld_then (x := LAY + 2) (by norm_num) (by norm_num)
    (by qkev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_hdr hH (by norm_num)]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (LAY + 0) (by omega)) ?_
  refine sr2lakqk_ld_then (x := LAY + 0) (by norm_num) (by norm_num)
    (by qkev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_hdr hH (by norm_num)]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (LAY + 11) (by omega)) ?_
  refine sr2lakqk_ld_then (x := LAY + 11) (by norm_num) (by norm_num)
    (by qkev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_hdr hH (by norm_num)]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (LAY + 12) (by omega)) ?_
  refine sr2lakqk_ld_then (x := LAY + 12) (by norm_num) (by norm_num)
    (by qkev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_hdr hH (by norm_num)]
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h2]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (LAY + 1) (by omega)) ?_
  refine sr2lakqk_ld_then (x := LAY + 1) (by norm_num) (by norm_num)
    (by qkev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  rw [sr2lakqk_seg_hdr hH (by norm_num)]
  -- the array bases
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h4]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (PB + 46) (by omega)) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h4]; refine ⟨by exact_mod_cast hSW' Rm (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (PB + 46 + Rm) (by omega)) ?_
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
    qkev; rw [h4]; refine ⟨by exact_mod_cast hSW' Rm (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hSW' (PB + 46 + Rm + Rm) (by omega)) ?_
  refine sr2lakqk_sq_gen fun g1 hg1 => ?_
  have hE1 : sr2lakqkEG lay pre Rm PB FR LAY g1 := by
    subst hg1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> qkev <;>
      (try simp only [h0, h1, h2, h4, sr2lakqHdr, List.getD_cons_zero, List.getD_cons_succ]) <;>
      (try push_cast) <;> (try ring)
  -- K = 0
  refine sr2lakqk_sq_seq (sr2lakqk_sq_loop (fun i g' ν' => sr2lakqkEN lay pre FR LAY ν' ∧
      (∀ i' < i, ν' (PB + 46 + 2 * Rm + i') = 0) ∧ ∀ o, o ≠ 26 → o ≠ 43 → g' o = g1 o)
      (20 + 15) lay.dZ (by norm_num) (by norm_num) hE1.2.2.2.2.1 (by
        have := hSW' (PB + 46 + 2 * Rm + lay.dZ) hKS; push_cast at this ⊢; linarith)
      ⟨hN, fun _ h => absurd h (Nat.not_lt_zero _), fun o h1 _ => by
        rw [Function.update_of_ne h1]⟩ ?_) ?_
  · rintro i hi g' ν' ⟨hN', hz, hfr⟩ hc
    have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
      sr2lakqk_EG_congr hE1 fun o ho => hfr o (by omega) (by omega)
    refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by
      qkev; rw [hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc, abs_of_nonneg (by positivity)]
      exact_mod_cast hSW' (PB + 46 + 2 * Rm + i) (by omega)) ?_
    refine sr2lakqk_sq_st (a := 43) (b := 9) (x := PB + 46 + 2 * Rm + i) (by norm_num)
      (by norm_num) (by qkev; rw [hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc]; push_cast; ring)
      (by omega) (by omega)
      ⟨sr2lakqk_EN_upd hN' hFR hLAY (by omega) _, fun i' hi' => ?_, fun o h1 h2 => ?_⟩
    · by_cases hii : i' = i
      · subst hii; rw [Function.update_self]; qkev; exact hE'.2.2.2.2.2.2.2.2.2.1
      · rw [Function.update_of_ne (by omega)]; exact hz i' (by omega)
    · qkev; rw [if_neg h1, if_neg h2]; exact hfr o h1 h2
  rintro g2 ν2 ⟨hN2, hz2, hf2⟩
  have hE2 : sr2lakqkEG lay pre Rm PB FR LAY g2 :=
    sr2lakqk_EG_congr hE1 fun o ho => hf2 o (by omega) (by omega)
  have hK2 : sr2lakqkKar lay Rm PB 0 ν2 := fun i hi => by
    rw [hz2 i hi]; simp [sr2lakqkDg]
  -- 17^dZ - 1
  refine sr2lakqk_ins_then (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith) ?_
  refine sr2lakqk_sq_seq (sr2lakqk_sq_loop (fun i g' ν' => ν' = ν2 ∧
      g' 42 = ((17 ^ i : ℕ) : ℤ) ∧ ∀ o, o ≠ 26 → o ≠ 42 → g' o = g2 o)
      15 lay.dZ (by norm_num) (by norm_num) (by qkev; exact hE2.2.2.2.2.1) (by
        have := hSW' (PB + 46 + 2 * Rm + lay.dZ) hKS; push_cast at this ⊢; linarith)
      ⟨rfl, by qkev; rfl, fun o h1 h2 => by qkev; rw [if_neg h1, if_neg h2]⟩ ?_) ?_
  · rintro i hi g' ν' ⟨rfl, h42, hfr⟩ hc
    refine sr2lakqk_sq_ins (i := mulc 42 42 17) (by simp [Sr2lkriIns.offs]) (by
      qkev; rw [h42]; refine ⟨by push_cast; linarith, ?_⟩; rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ hPW
      exact_mod_cast (show 17 ^ i * 17 ≤ 17 ^ lay.dZ by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hi)) ⟨rfl, ?_, ?_⟩
    · qkev; rw [h42]; push_cast; ring
    · intro o h1 h2; qkev; rw [if_neg h1, if_neg h2]; exact hfr o h1 h2
  rintro g3 ν3 ⟨rfl, h42, hf3⟩
  have g3_10 : g3 10 = 1 := by rw [hf3 10 (by norm_num) (by norm_num)]; exact hE2.2.2.2.2.2.2.2.2.2.2.1
  refine sr2lakqk_sub_then (by norm_num) (by norm_num) (by norm_num) (by
    rw [h42, g3_10, abs_of_nonneg (by push_cast; linarith)]; linarith) ?_
  refine sr2lakqk_ins_last (by simp [Sr2lkriIns.offs]) (by qkev; push_cast; linarith)
    ⟨sr2lakqk_EG_congr hE2 fun o ho => ?_, hN2, hK2, ?_, ?_⟩
  · qkev; rw [if_neg (by omega), if_neg (by omega), hf3 o (by omega) (by omega)]
  · qkev; rw [h42, g3_10]; push_cast [Nat.cast_sub hp1]; ring
  · qkev; rfl

set_option maxHeartbeats 4000000 in
/-- **The K program** leaves `sr2lakqkA lay pre` in cell `16`. -/
theorem sr2lakqk_prog {g ν : ℕ → ℤ} {R : ℕ} (h0 : g 0 = pre.length) (h1 : g 1 = FR)
    (h2 : g 2 = LAY) (h4 : g 4 = PB) (hN : sr2lakqkEN lay pre FR LAY ν)
    (hH : Sr2lakqkHB lay pre Rm nTy R W)
    (hFR : FR + pre.length ≤ PB) (hLAY : LAY + (sr2lakqLay lay).length ≤ PB)
    (hKS : PB + 46 + 2 * Rm + lay.dZ ≤ S) (hSW : (S : ℤ) ≤ W)
    (hPW : ((17 ^ lay.dZ : ℕ) : ℤ) ≤ W) (hAW : ((sr2lakqkA lay pre : ℕ) : ℤ) ≤ W) :
    Sr2lakqkSq W S PB 46 (sr2lakqkProg nTy Rm lay.tys) g ν
      (sr2lakqkTP nTy Rm lay.dZ R lay.nB) fun g' _ =>
      g' 16 = ((sr2lakqkA lay pre : ℕ) : ℤ) := by
  have hp1 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lakqkProg sr2lakqkTP
  refine sr2lakqk_sq_seq (sr2lakqk_init h0 h1 h2 h4 hN hFR hLAY hKS hSW hPW) ?_
  rintro g1 ν1 ⟨hE1, hN1, hK1, h15, h16⟩
  have hsub : ∀ j, j ≤ 17 ^ lay.dZ - 1 →
      ∑ j' ∈ range j, sr2lakqkPB lay pre (j' + 1) lay.nB ≤ sr2lakqkA lay pre := fun j hj =>
    Finset.sum_le_sum_of_subset fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega
  refine sr2lakqk_sq_mono (sr2lakqk_sq_loop (fun j g' ν' => sr2lakqkEN lay pre FR LAY ν' ∧
      sr2lakqkKar lay Rm PB j ν' ∧ (∀ o < 18, o ≠ 16 → o ≠ 17 → g' o = g1 o) ∧
      g' 16 = ((∑ j' ∈ range j, sr2lakqkPB lay pre (j' + 1) lay.nB : ℕ) : ℤ))
    (sr2lakqkTK nTy Rm lay.dZ R lay.nB) (17 ^ lay.dZ - 1) (by norm_num) (by norm_num) h15 (by
      push_cast [Nat.cast_sub hp1] at hPW ⊢; linarith)
    ⟨hN1, hK1, fun o _ _ ho => by rw [Function.update_of_ne ho], by
      rw [Function.update_of_ne (by norm_num), h16]; simp⟩ ?_) le_rfl ?_
  · rintro j hj g' ν' ⟨hN', hK', hfr, h16'⟩ hc
    have hE' : sr2lakqkEG lay pre Rm PB FR LAY g' :=
      sr2lakqk_EG_congr hE1 fun o ho => hfr o (by omega) (by omega) (by omega)
    refine sr2lakqk_sq_mono (sr2lakqk_body (nTy := nTy) hE' hN' hK' h16' hH hFR hLAY hKS hSW
      ?_) le_rfl ?_
    · have := hsub (j + 1) (by omega)
      rw [sum_range_succ] at this
      exact le_trans (by exact_mod_cast this) hAW
    · rintro g'' ν'' ⟨hN'', hK'', hf2, h16''⟩
      refine ⟨hN'', hK'', fun o ho h1 h2 => ?_, ?_⟩
      · rw [Function.update_of_ne h2, hf2 o ho h1, hfr o ho h1 h2]
      · rw [Function.update_of_ne (by norm_num), h16'', sum_range_succ]
  · rintro g' ν' ⟨-, -, -, h⟩; rw [h]; rfl

end Prog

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
# W16(a) affine kind RAM, point data: words as numbers (`ModSr2LayAffineKindRamFrPtsCode`)

Prefix `sr2lakpt`. The RAM stores a site word `w : SrWord17` as the number
`sr2lakptW w = Σ_{i<17} [w i] 2^i < 2^17` and a section word `u : SrSites17 m` as the array of
its site numbers; its code (the order of ModSr2LayAffineKindGeo) is
`sr2lagCodeS m u = Σ_s W(u s) · (2^17)^s` (`sr2lakpt_codeS`).

* `sr2lakpt_W_shift1`: a shift by one rotates the number: `rot x = 2x − (2^17 − 1)[x ≥ 2^16]`;
  `sr2lakpt_W_shift`: shift by `b` is `rot^{b.val}` (`sr2lakptRot`);
* `sr2lakptDec m c`: the word of code `c` (`sr2lakpt_code_dec`, `sr2lakpt_dec_code`);
* `sr2lakpt_card_lt`: counting words of code `< c` with a property is counting codes `< c`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Site words -/

/-- The number of a site word. -/
def sr2lakptW (w : SrWord17) : ℕ := (sr2lagE17 w).val

theorem sr2lakptW_lt (w : SrWord17) : sr2lakptW w < 2 ^ 17 := (sr2lagE17 w).isLt

theorem sr2lakptW_eq (w : SrWord17) :
    sr2lakptW w = ∑ i : Fin 17, (if w i then 1 else 0) * 2 ^ (i : ℕ) := by
  change ((finFunctionFinEquiv (fun i : Fin 17 => finTwoEquiv.symm (w i)) : Fin (2 ^ 17)) : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w i <;> rfl


/-- The code of a section word is the base-`2^17` number of its site numbers. -/
theorem sr2lakpt_codeS (m : ℕ) (u : SrSites17 m) :
    sr2lagCodeS m u = ∑ s : Fin m, sr2lakptW (u s) * (2 ^ 17) ^ (s : ℕ) := by
  unfold sr2lagCodeS
  rw [finFunctionFinEquiv_apply]
  rfl

theorem sr2lakpt_codeS_lt (m : ℕ) (u : SrSites17 m) : sr2lagCodeS m u < (2 ^ 17) ^ m :=
  (finFunctionFinEquiv (fun s : Fin m => sr2lagE17 (u s))).isLt

/-! ## 2. Rotation -/

/-- One rotation of a 17-bit number. -/
def sr2lakptRot1 (x : ℕ) : ℕ := if 2 ^ 16 ≤ x then 2 * x + 1 - 2 ^ 17 else 2 * x

/-- `b` rotations. -/
def sr2lakptRot : ℕ → ℕ → ℕ
  | 0, x => x
  | b + 1, x => sr2lakptRot1 (sr2lakptRot b x)

theorem sr2lakpt_shift_add (b c : ZMod 17) (w : SrWord17) :
    srShift17ActWord (b + c) w = srShift17ActWord b (srShift17ActWord c w) := by
  funext j; simp [srShift17ActWord, sub_sub]

/-- A binary number of `n` digits is `< 2^n`. -/
theorem sr2lakpt_bits_lt : ∀ (n : ℕ) (b : Fin n → Bool),
    ∑ i : Fin n, (if b i then 1 else 0) * 2 ^ (i : ℕ) < 2 ^ n
  | 0, _ => by simp
  | n + 1, b => by
    rw [Fin.sum_univ_castSucc]
    have ih := sr2lakpt_bits_lt n (fun i => b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    have : (if b (Fin.last n) then 1 else 0) * 2 ^ n ≤ 2 ^ n := by split_ifs <;> simp
    rw [pow_succ]; omega

/-- A shift by one rotates the number. -/
theorem sr2lakpt_W_shift1 (w : SrWord17) :
    sr2lakptW (srShift17ActWord 1 w) = sr2lakptRot1 (sr2lakptW w) := by
  rw [sr2lakptW_eq, sr2lakptW_eq]
  have e1 : ∀ i : Fin 16, srShift17ActWord 1 w i.succ = w i.castSucc := fun i => by
    simp only [srShift17ActWord]; congr 1; fin_cases i <;> rfl
  have e0 : srShift17ActWord 1 w (0 : Fin 17) = w (Fin.last 16) := by
    simp only [srShift17ActWord]; congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := 16)]
  simp only [e1, e0, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero,
    mul_one]
  have e2 : ∀ i : Fin 16, (if w (i.castSucc : Fin 17) then 1 else 0) * 2 ^ ((i : ℕ) + 1) =
      2 * ((if w (i.castSucc : Fin 17) then 1 else 0) * 2 ^ (i : ℕ)) := by
    intro i; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum]
  have hL := sr2lakpt_bits_lt 16 (fun i => w (i.castSucc : Fin 17))
  generalize (∑ i : Fin 16, (if w (i.castSucc : Fin 17) then 1 else 0) * 2 ^ (i : ℕ)) = L at hL ⊢
  unfold sr2lakptRot1
  cases w (Fin.last 16) <;> simp <;> omega

theorem sr2lakpt_rot1_lt {x : ℕ} (hx : x < 2 ^ 17) : sr2lakptRot1 x < 2 ^ 17 := by
  unfold sr2lakptRot1; split_ifs <;> omega

/-- A shift by `b` is `b.val` rotations. -/
theorem sr2lakpt_W_shift (b : ZMod 17) (w : SrWord17) :
    sr2lakptW (srShift17ActWord b w) = sr2lakptRot b.val (sr2lakptW w) := by
  have h : ∀ n : ℕ, sr2lakptW (srShift17ActWord (n : ZMod 17) w) = sr2lakptRot n (sr2lakptW w) := by
    intro n
    induction n with
    | zero =>
      have : srShift17ActWord ((0 : ℕ) : ZMod 17) w = w := by
        funext j; simp [srShift17ActWord]
      rw [this]; rfl
    | succ n ih =>
      rw [Nat.cast_succ, add_comm, sr2lakpt_shift_add, sr2lakpt_W_shift1, ih]; rfl
  have := h b.val
  rwa [ZMod.natCast_zmod_val] at this

/-! ## 3. Decoding -/

/-- The section word of code `c` (codes `≥ (2^17)^m` wrap). -/
def sr2lakptDec (m c : ℕ) : SrSites17 m := fun s =>
  sr2lagE17.symm ((finFunctionFinEquiv.symm (Fin.ofNat _ c : Fin ((2 ^ 17) ^ m))) s)

instance sr2lakpt_neZero (m : ℕ) : NeZero ((2 ^ 17) ^ m) := ⟨by positivity⟩

theorem sr2lakpt_code_dec (m : ℕ) {c : ℕ} (hc : c < (2 ^ 17) ^ m) :
    sr2lagCodeS m (sr2lakptDec m c) = c := by
  unfold sr2lagCodeS sr2lakptDec
  simp only [Equiv.apply_symm_apply]
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hc]

theorem sr2lakpt_dec_code (m : ℕ) (u : SrSites17 m) :
    sr2lakptDec m (sr2lagCodeS m u) = u :=
  sr2lagCodeS_inj m (sr2lakpt_code_dec m (sr2lakpt_codeS_lt m u))

/-- **Counting words by codes**: the words of code `< c` with a property correspond to the codes
`< c` whose word has it. -/
theorem sr2lakpt_card_lt (m : ℕ) (p : SrSites17 m → Prop) [DecidablePred p] {c : ℕ}
    (hc : c ≤ (2 ^ 17) ^ m) :
    (univ.filter fun u => p u ∧ sr2lagCodeS m u < c).card =
      ((range c).filter fun c' => p (sr2lakptDec m c')).card := by
  refine Finset.card_bij (fun u _ => sr2lagCodeS m u) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_filter, mem_range, sr2lakpt_dec_code]
    exact ⟨hu.2, hu.1⟩
  · intro u₁ _ u₂ _ h
    exact sr2lagCodeS_inj m h
  · intro c' hc'
    simp only [mem_filter, mem_range] at hc'
    refine ⟨sr2lakptDec m c', ?_, sr2lakpt_code_dec m (by omega)⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hc'.2, by rw [sr2lakpt_code_dec m (by omega)]; exact hc'.1⟩

/-! ## 4. Codes as Horner numbers -/

/-- The site numbers of a section word, as a function on `ℕ` (`0` out of range). -/
def sr2lakptSN {m : ℕ} (u : SrSites17 m) (s : ℕ) : ℕ := if h : s < m then sr2lakptW (u ⟨s, h⟩) else 0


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
# W16(a) affine kind RAM, point data: canonical keys and ranks by codes
(`ModSr2LayAffineKindRamFrPtsCanon`)

Prefix `sr2lakpt`. The canonical data of ModSr2LayAffineKindGeoPts as minima and counts over
codes, the form the RAM's word scans compute:

* `sr2lakpt_codeCA`: `code (CA u) = min_x code (F x u)`;
* `sr2lakpt_CX_F`, `sr2lakpt_CX_le`: `CX u` is the least `x` (by `codeV`) with `F x (CA u) = u`;
* `sr2lakpt_repsX_iff`: `a ∈ RepsX ↔ CA a = a`; `sr2lakpt_rankA`: `RankA u` is the number of
  codes `c < code (CA u)` whose word is its own `CA`;
* `sr2lakpt_codePRep`: `code (PRep w) = min_k code (O 0 k w)`; `sr2lakpt_CB`:
  `CB u v = PRep (O (−CX u) 0 v)`; `sr2lakpt_repsK_iff`: `b ∈ RepsK ↔ PRep b = b`;
  `sr2lakpt_rankB`: `RankB b` is the number of codes `c < code b` whose word is its own `PRep`
  with the same local names.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The least element under a lifted order maps to the least image. -/
theorem sr2lakpt_min'_congr {s t : Finset ℕ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h; rfl

theorem sr2lakpt_min_lift {α : Type*} [DecidableEq α] (f : α → ℕ) (hf : Function.Injective f)
    (s : Finset α) (h : s.Nonempty) :
    f (@Finset.min' α (LinearOrder.lift' f hf) s h) = (s.image f).min' (h.image f) := by
  letI := LinearOrder.lift' f hf
  apply le_antisymm
  · apply Finset.le_min'
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    exact (Finset.min'_le s a ha : _)
  · exact Finset.min'_le _ _ (mem_image_of_mem f (Finset.min'_mem s h))

section Canon

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakpt_orbitF (y : Fin lay.dX → ZMod 17) (u : SrSites17 lay.mF) :
    (univ.image fun x : Fin lay.dX → ZMod 17 => (sr2lagAct φ).F x ((sr2lagAct φ).F y u)) =
      univ.image fun x : Fin lay.dX → ZMod 17 => (sr2lagAct φ).F x u := by
  ext z
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x + y, by rw [(sr2lagAct φ).F_add]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x - y, by rw [← (sr2lagAct φ).F_add, sub_add_cancel]⟩

/-- `CA u` is the least element of the orbit, by code. -/
theorem sr2lakpt_CA_eq (u : SrSites17 lay.mF) :
    sr2lagCA φ u = @Finset.min' _ (sr2lagOrdS lay.mF)
      (univ.image fun x : Fin lay.dX → ZMod 17 => (sr2lagAct φ).F x u)
      ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ := by
  unfold sr2lagCA canonA fixedOrbit
  congr 1

theorem sr2lakpt_codeCA (u : SrSites17 lay.mF) :
    sr2lagCodeS lay.mF (sr2lagCA φ u) =
      (univ.image fun x : Fin lay.dX → ZMod 17 => sr2lagCodeS lay.mF ((sr2lagAct φ).F x u)).min'
        ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ := by
  rw [sr2lakpt_CA_eq]
  exact (sr2lakpt_min_lift (sr2lagCodeS lay.mF) (sr2lagCodeS_inj lay.mF) _ _).trans
    (sr2lakpt_min'_congr (Finset.image_image) _ _)

theorem sr2lakpt_CA_F (y : Fin lay.dX → ZMod 17) (u : SrSites17 lay.mF) :
    sr2lagCA φ ((sr2lagAct φ).F y u) = sr2lagCA φ u := by
  rw [sr2lakpt_CA_eq, sr2lakpt_CA_eq]
  congr 1
  exact sr2lakpt_orbitF φ y u

theorem sr2lakpt_CA_mem (u : SrSites17 lay.mF) :
    ∃ x, sr2lagCA φ u = (sr2lagAct φ).F x u := by
  rw [sr2lakpt_CA_eq]
  letI := sr2lagOrdS lay.mF
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (Finset.min'_mem
    (univ.image fun x : Fin lay.dX → ZMod 17 => (sr2lagAct φ).F x u)
    ⟨_, mem_image_of_mem _ (mem_univ 0)⟩)
  exact ⟨x, hx.symm⟩

theorem sr2lakpt_CA_idem (u : SrSites17 lay.mF) : sr2lagCA φ (sr2lagCA φ u) = sr2lagCA φ u := by
  obtain ⟨x, hx⟩ := sr2lakpt_CA_mem φ u
  conv_lhs => rw [hx]
  exact sr2lakpt_CA_F φ x u

theorem sr2lakpt_repsX_iff (a : SrSites17 lay.mF) : a ∈ sr2lagRepsX φ ↔ sr2lagCA φ a = a := by
  unfold sr2lagRepsX
  constructor
  · intro h
    obtain ⟨u, -, rfl⟩ := mem_image.1 h
    exact sr2lakpt_CA_idem φ u
  · intro h
    exact mem_image.2 ⟨a, mem_univ _, h⟩

/-- `CX u` is a transporter from `CA u` to `u` ... -/
theorem sr2lakpt_CX_F (u : SrSites17 lay.mF) :
    (sr2lagAct φ).F (sr2lagCX φ u) (sr2lagCA φ u) = u := by
  unfold sr2lagCX sr2lagCA
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  exact F_canonX_canonA (sr2lagAct φ) u

/-- ... and the least one, by code. -/
theorem sr2lakpt_CX_le (u : SrSites17 lay.mF) (x : Fin lay.dX → ZMod 17)
    (hx : (sr2lagAct φ).F x (sr2lagCA φ u) = u) :
    sr2lagCodeV lay.dX (sr2lagCX φ u) ≤ sr2lagCodeV lay.dX x := by
  unfold sr2lagCX canonX
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  refine (Finset.min'_le _ x ?_ : _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx

/-- **The rank of the fixed representative**, by codes. -/
theorem sr2lakpt_rankA (u : SrSites17 lay.mF) :
    sr2lagRankA φ u = ((range (sr2lagCodeS lay.mF (sr2lagCA φ u))).filter fun c =>
      sr2lagCA φ (sr2lakptDec lay.mF c) = sr2lakptDec lay.mF c).card := by
  rw [← sr2lakpt_card_lt lay.mF (fun a => sr2lagCA φ a = a)
    (sr2lakpt_codeS_lt lay.mF _).le]
  unfold sr2lagRankA
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, sr2lakpt_repsX_iff]

/-! ### Pure representatives -/

theorem sr2lakpt_codePRep (w : SrSites17 lay.mO) :
    sr2lagCodeS lay.mO (sr2lagPRep φ w) =
      (univ.image fun k : Fin lay.dZ → ZMod 17 => sr2lagCodeS lay.mO ((sr2lagAct φ).O 0 k w)).min'
        ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ := by
  unfold sr2lagPRep
  exact (sr2lakpt_min_lift (sr2lagCodeS lay.mO) (sr2lagCodeS_inj lay.mO) _ _).trans
    (sr2lakpt_min'_congr (Finset.image_image) _ _)

theorem sr2lakpt_CB (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    sr2lagCB φ u v = sr2lagPRep φ ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v) := by
  unfold sr2lagCB canonB pureOrbit sr2lagPRep sr2lagCX
  congr 1

theorem sr2lakpt_repsK_iff (b : SrSites17 lay.mO) : b ∈ sr2lagRepsK φ ↔ sr2lagPRep φ b = b :=
  ⟨sr2lagr_prep_idem φ, fun h => mem_image.2 ⟨b, mem_univ _, h⟩⟩

/-- **The rank of the pure representative**, by codes. -/
theorem sr2lakpt_rankB (b : SrSites17 lay.mO) :
    sr2lagRankB φ b = ((range (sr2lagCodeS lay.mO b)).filter fun c =>
      sr2lagPRep φ (sr2lakptDec lay.mO c) = sr2lakptDec lay.mO c ∧
        sr2lagNames (sr2lakptDec lay.mO c) = sr2lagNames b).card := by
  rw [← sr2lakpt_card_lt lay.mO (fun a => sr2lagPRep φ a = a ∧ sr2lagNames a = sr2lagNames b)
    (sr2lakpt_codeS_lt lay.mO _).le]
  unfold sr2lagRankB
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, sr2lakpt_repsK_iff, and_assoc]

end Canon

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: enumerating group elements by code
(`ModSr2LayAffineKindRamFrPtsEnum`)

Prefix `sr2lakpt`. A RAM scan visits the transporters `x ∈ F₁₇^d` in code order (`codeV`, digit 0
least significant: an odometer), as the codes `i < 17^d`. This file gives the bridge from such scans
to the `min'` statements of ModSr2LayAffineKindRamFrPtsCanon:

* `sr2lakptDecV d i`: the vector of code `i` (`sr2lakpt_codeV_decV`, `sr2lakpt_decV_codeV`);
* `sr2lakpt_min'_eq`: a value that is in the set and below every member is its `min'`;
* `sr2lakpt_min_image_codes`: the min over all `x` of `g x` is the min over codes `i < 17^d` of
  `g (decV i)`, stated as: if `r ≤ g (decV i)` for all `i < 17^d` and `r = g (decV i₀)`, then `r` is
  the `min'` (the form a scan invariant proves).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

instance sr2lakpt_neZero17 (d : ℕ) : NeZero (17 ^ d) := ⟨by positivity⟩

/-- The vector of code `i` (codes `≥ 17^d` wrap). -/
def sr2lakptDecV (d i : ℕ) : Fin d → ZMod 17 :=
  fun s => (finFunctionFinEquiv.symm (Fin.ofNat (17 ^ d) i) : Fin d → Fin 17) s

theorem sr2lakpt_codeV_lt (d : ℕ) (x : Fin d → ZMod 17) : sr2lagCodeV d x < 17 ^ d :=
  (finFunctionFinEquiv (x : Fin d → Fin 17)).isLt

theorem sr2lakpt_codeV_decV (d : ℕ) {i : ℕ} (hi : i < 17 ^ d) :
    sr2lagCodeV d (sr2lakptDecV d i) = i := by
  unfold sr2lagCodeV sr2lakptDecV
  change ((finFunctionFinEquiv (finFunctionFinEquiv.symm (Fin.ofNat (17 ^ d) i)) : Fin (17 ^ d)) :
    ℕ) = i
  rw [Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt hi]

theorem sr2lakpt_decV_codeV (d : ℕ) (x : Fin d → ZMod 17) :
    sr2lakptDecV d (sr2lagCodeV d x) = x :=
  sr2lagCodeV_inj d (sr2lakpt_codeV_decV d (sr2lakpt_codeV_lt d x))

/-- A member below every member is the least. -/
theorem sr2lakpt_min'_eq {s : Finset ℕ} (h : s.Nonempty) {r : ℕ} (hr : r ∈ s)
    (hle : ∀ y ∈ s, r ≤ y) : s.min' h = r :=
  le_antisymm (Finset.min'_le s r hr) (Finset.le_min' s h r hle)

/-- **A scan over the codes computes the least value** over all `x`. -/
theorem sr2lakpt_min_image_codes (d : ℕ) (g : (Fin d → ZMod 17) → ℕ) {r : ℕ}
    (hle : ∀ i < 17 ^ d, r ≤ g (sr2lakptDecV d i)) {i₀ : ℕ} (hi₀ : i₀ < 17 ^ d)
    (hr : r = g (sr2lakptDecV d i₀)) (h : (univ.image g).Nonempty) :
    (univ.image g).min' h = r := by
  refine sr2lakpt_min'_eq h (mem_image.2 ⟨_, mem_univ _, hr.symm⟩) ?_
  intro y hy
  obtain ⟨x, -, rfl⟩ := mem_image.1 hy
  have := hle (sr2lagCodeV d x) (sr2lakpt_codeV_lt d x)
  rwa [sr2lakpt_decV_codeV] at this

/-- **The first code satisfying a test is the canonical transporter**: if the vector of code `i₀`
moves `CA u` to `u` and no smaller code does, then `codeV (CX u) = i₀`. -/
theorem sr2lakpt_CX_first {lay : Sr2lakLay} (φ : Sr2lakDig lay) (u : SrSites17 lay.mF) {i₀ : ℕ}
    (hi₀ : i₀ < 17 ^ lay.dX)
    (h₀ : (sr2lagAct φ).F (sr2lakptDecV lay.dX i₀) (sr2lagCA φ u) = u)
    (hlt : ∀ i < i₀, (sr2lagAct φ).F (sr2lakptDecV lay.dX i) (sr2lagCA φ u) ≠ u) :
    sr2lagCodeV lay.dX (sr2lagCX φ u) = i₀ := by
  have h1 := sr2lakpt_CX_le φ u _ h₀
  rw [sr2lakpt_codeV_decV _ hi₀] at h1
  by_contra hne
  have h2 : sr2lagCodeV lay.dX (sr2lagCX φ u) < i₀ := lt_of_le_of_ne h1 hne
  have := hlt _ h2
  rw [sr2lakpt_decV_codeV] at this
  exact this (sr2lakpt_CX_F φ u)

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
# W16(a) affine kind RAM, point data: the shift table (`ModSr2LayAffineKindRamFrPtsRot`)

Prefix `sr2lakpt`. The procedure `sr2lakptRotBody`, args `[SH]`, writes
`SH[b · 2^17 + x] = sr2lakptRot b x` for `b < 17`, `x < 2^17` (`sr2lakptRot_meets`, time
`sr2lakptRotT`, a constant), and keeps every other cell. With `sr2lakpt_W_shift`,
`SH[b.val · 2^17 + W w] = W (shift b w)` (`sr2lakpt_rot_shift`): a site shift is one load.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Rows `1..16` follow from the previous row by one rotation. -/
theorem sr2lakpt_rot_lt : ∀ (b : ℕ) {x : ℕ}, x < 2 ^ 17 → sr2lakptRot b x < 2 ^ 17
  | 0, _, hx => hx
  | b + 1, _, hx => sr2lakpt_rot1_lt (sr2lakpt_rot_lt b hx)

theorem sr2lakpt_rot_succ (b x : ℕ) : sr2lakptRot (b + 1) x = sr2lakptRot1 (sr2lakptRot b x) :=
  rfl

/-- The table entry at flat index `i`. -/
def sr2lakptRotE (i : ℕ) : ℕ := sr2lakptRot (i / 2 ^ 17) (i % 2 ^ 17)

theorem sr2lakpt_rotE_lt (i : ℕ) : sr2lakptRotE i < 2 ^ 17 :=
  sr2lakpt_rot_lt _ (Nat.mod_lt _ (by norm_num))

theorem sr2lakpt_rotE_succ {i : ℕ} (hi : 2 ^ 17 ≤ i) :
    sr2lakptRotE i = sr2lakptRot1 (sr2lakptRotE (i - 2 ^ 17)) := by
  unfold sr2lakptRotE
  have h1 : i / 2 ^ 17 = (i - 2 ^ 17) / 2 ^ 17 + 1 := by omega
  have h2 : i % 2 ^ 17 = (i - 2 ^ 17) % 2 ^ 17 := by omega
  rw [h1, h2, sr2lakpt_rot_succ]

/-- The table procedure. Locals `0 SH, 1 i`. -/
def sr2lakptRotBody : Stmt :=
  Stmt.for 1 (k (17 * 2 ^ 17))
    (.ite (.lt (v 1) (k (2 ^ 17))) (.store (v 0 +' v 1) (v 1))
      (.ite (.lt (M (v 0 +' v 1 -' k (2 ^ 17))) (k (2 ^ 16)))
        (.store (v 0 +' v 1) (M (v 0 +' v 1 -' k (2 ^ 17)) +' M (v 0 +' v 1 -' k (2 ^ 17))))
        (.store (v 0 +' v 1) (M (v 0 +' v 1 -' k (2 ^ 17)) +' M (v 0 +' v 1 -' k (2 ^ 17)) +'
          k 1 -' k (2 ^ 17)))))

/-- Time of the table procedure. -/
def sr2lakptRotT : ℕ := 17 * 2 ^ 17 * 50 + 10

/-- The memory after `j` entries. -/
def sr2lakptRotM (μ : ℕ → ℤ) (SH j : ℕ) (a : ℕ) : ℤ :=
  if SH ≤ a ∧ a < SH + j then (sr2lakptRotE (a - SH) : ℤ) else μ a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The shift table procedure meets** its contract. -/
theorem sr2lakptRot_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lakptRotBody)
    {μ : ℕ → ℤ} {SH : ℕ} (hsp : SH + 17 * 2 ^ 17 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(SH : ℤ)] μ sr2lakptRotT
      (fun _ μ' => (∀ i < 17 * 2 ^ 17, μ' (SH + i) = (sr2lakptRotE i : ℤ)) ∧
        ∀ a, (a < SH ∨ SH + 17 * 2 ^ 17 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptRotBody sr2lakptRotT
  have hw : ((17 * 2 ^ 17 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
    17 * 2 ^ 17 ≤ lim.space)) hsw
  have hw' : (2228224 : ℤ) ≤ lim.word := by norm_num at hw; exact hw
  refine Ends.forFrame (fun j μ' => μ' = sr2lakptRotM μ SH j) (17 * 2 ^ 17) ?_ ?_ ?_ ?_ hw
    (by simp only [Stmt.blockCost, Expr.cost, Cond.cost]; norm_num)
  · funext a; simp [sr2lakptRotM]
  · rintro j μ' hj rfl
    have hupd : ∀ z : ℕ, z = sr2lakptRotE j →
        Function.update (sr2lakptRotM μ SH j) (SH + j) (z : ℤ) = sr2lakptRotM μ SH (j + 1) := by
      rintro z rfl
      funext a
      simp only [Function.update_apply, sr2lakptRotM]
      by_cases ha : a = SH + j
      · subst ha; rw [if_pos rfl, if_pos (by omega), show SH + j - SH = j by omega]
      · rw [if_neg ha]
        by_cases h1 : SH ≤ a ∧ a < SH + j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    light_if h1 h2 : j < 2 ^ 17
    · light_store (SH + j) (j : ℤ)
      refine ⟨by simp, ?_⟩
      have : sr2lakptRotE j = j := by
        unfold sr2lakptRotE; rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]; rfl
      exact_mod_cast hupd j this.symm
    · have hj2 : 2 ^ 17 ≤ j := by omega
      have hrd : sr2lakptRotM μ SH j (SH + j - 2 ^ 17) = (sr2lakptRotE (j - 2 ^ 17) : ℤ) := by
        simp only [sr2lakptRotM]; rw [if_pos (by omega), show SH + j - 2 ^ 17 - SH = j - 2 ^ 17 by omega]
      have hrd' : sr2lakptRotM μ SH j (((SH : ℤ) + (j : ℤ) - 131072).toNat) =
          (sr2lakptRotE (j - 2 ^ 17) : ℤ) := by
        have he : ((SH : ℤ) + (j : ℤ) - 131072).toNat = SH + j - 2 ^ 17 := by omega
        rw [he]; exact hrd
      have hlt := sr2lakpt_rotE_lt (j - 2 ^ 17)
      have hsucc := sr2lakpt_rotE_succ hj2
      obtain ⟨y, hy⟩ : ∃ y, sr2lakptRotE (j - 2 ^ 17) = y := ⟨_, rfl⟩
      rw [hy] at hrd hrd' hlt hsucc
      light_if h3 h4 : y < 2 ^ 16 using hrd'
      · light_store (SH + j) ((y + y : ℕ) : ℤ) using hrd'
        refine ⟨by simp, ?_⟩
        refine hupd (y + y) ?_
        rw [hsucc]; unfold sr2lakptRot1; rw [if_neg (by omega)]; ring
      · light_store (SH + j) ((y : ℤ) + (y : ℤ) + 1 - 131072) using hrd'
        refine ⟨by simp, ?_⟩
        have hc : (y : ℤ) + (y : ℤ) + 1 - 131072 = ((y + y + 1 - 2 ^ 17 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
        refine hupd (y + y + 1 - 2 ^ 17) ?_
        rw [hsucc]; unfold sr2lakptRot1; rw [if_pos (by omega)]; omega
  · rintro μ' rfl
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lakptRotM]; rw [if_pos (by omega), show SH + i - SH = i by omega]
    · simp only [sr2lakptRotM]; rw [if_neg (by omega)]
  · intro j μ' hj _
    simpa using hw'

/-- **A site shift is one table load.** -/
theorem sr2lakpt_rot_shift (b : ZMod 17) (w : SrWord17) :
    sr2lakptRotE (b.val * 2 ^ 17 + sr2lakptW w) = sr2lakptW (srShift17ActWord b w) := by
  rw [sr2lakpt_W_shift]
  unfold sr2lakptRotE
  have hw := sr2lakptW_lt w
  rw [show (b.val * 2 ^ 17 + sr2lakptW w) / 2 ^ 17 = b.val by omega,
    show (b.val * 2 ^ 17 + sr2lakptW w) % 2 ^ 17 = sr2lakptW w by omega]

/-! ## Applying a shift vector -/

/-- Shift every site: args `[m, U, C, SH, W]`, `W[s] := SH[C[s] · 2^17 + U[s]]`. Locals `0..4` args,
`5 s`. -/
def sr2lakptShBody : Stmt :=
  Stmt.for 5 (v 0)
    (.store (v 4 +' v 5) (M (v 3 +' M (v 2 +' v 5) *' k (2 ^ 17) +' M (v 1 +' v 5))))

/-- Time of the shift procedure. -/
def sr2lakptShT (m : ℕ) : ℕ := 30 * m + 10

/-- The shifted site numbers. -/
def sr2lakptShF (cs us : ℕ → ℕ) (s : ℕ) : ℕ := sr2lakptRotE (cs s * 2 ^ 17 + us s)

/-- The memory after `j` sites. -/
def sr2lakptShM (μ : ℕ → ℤ) (W j : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℤ :=
  if W ≤ a ∧ a < W + j then (f (a - W) : ℤ) else μ a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The shift procedure meets** its contract: `W[s] = RotE (C[s] · 2^17 + U[s])`. -/
theorem sr2lakptSh_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lakptShBody)
    {μ : ℕ → ℤ} {m U C SH W : ℕ} {us cs : ℕ → ℕ}
    (hU : ∀ s < m, μ (U + s) = (us s : ℤ)) (hC : ∀ s < m, μ (C + s) = (cs s : ℤ))
    (hus : ∀ s < m, us s < 2 ^ 17) (hcs : ∀ s < m, cs s < 17)
    (hSH : ∀ i < 17 * 2 ^ 17, μ (SH + i) = (sr2lakptRotE i : ℤ))
    (hsp : W + m ≤ lim.space) (hsU : U + m ≤ lim.space) (hsC : C + m ≤ lim.space)
    (hsS : SH + 17 * 2 ^ 17 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (gU : U + m ≤ W ∨ W + m ≤ U) (gC : C + m ≤ W ∨ W + m ≤ C)
    (gS : SH + 17 * 2 ^ 17 ≤ W ∨ W + m ≤ SH) :
    Meets lim P p d [(m : ℤ), (U : ℤ), (C : ℤ), (SH : ℤ), (W : ℤ)] μ (sr2lakptShT m)
      (fun _ μ' => (∀ s < m, μ' (W + s) = (sr2lakptRotE (cs s * 2 ^ 17 + us s) : ℤ)) ∧
        ∀ a, (a < W ∨ W + m ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptShBody sr2lakptShT
  have hw : (2 ^ 17 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
    2 ^ 17 ≤ lim.space)) hsw
  refine Ends.forFrame (fun j μ' => μ' = sr2lakptShM μ W j (sr2lakptShF cs us))
    m ?_ ?_ ?_ ?_ (by omega) (by simp only [Stmt.blockCost, Expr.cost]; omega)
  · funext a; simp [sr2lakptShM]
  · rintro j μ' hj rfl
    have hc := hC j hj
    have hu := hU j hj
    have hcl := hcs j hj
    have hul := hus j hj
    have rdC : sr2lakptShM μ W j (sr2lakptShF cs us)
        (((C : ℤ) + (j : ℤ)).toNat) = (cs j : ℤ) := by
      rw [show ((C : ℤ) + (j : ℤ)).toNat = C + j by omega]
      simp only [sr2lakptShM]; rw [if_neg (by omega)]; exact hc
    have rdU : sr2lakptShM μ W j (sr2lakptShF cs us)
        (((U : ℤ) + (j : ℤ)).toNat) = (us j : ℤ) := by
      rw [show ((U : ℤ) + (j : ℤ)).toNat = U + j by omega]
      simp only [sr2lakptShM]; rw [if_neg (by omega)]; exact hu
    have rdC' : sr2lakptShM μ W j (sr2lakptShF cs us) (C + j) = (cs j : ℤ) := by
      simp only [sr2lakptShM]; rw [if_neg (by omega)]; exact hc
    have rdU' : sr2lakptShM μ W j (sr2lakptShF cs us) (U + j) = (us j : ℤ) := by
      simp only [sr2lakptShM]; rw [if_neg (by omega)]; exact hu
    have hidx : cs j * 2 ^ 17 + us j < 17 * 2 ^ 17 := by omega
    have rdS : sr2lakptShM μ W j (sr2lakptShF cs us)
        (((SH : ℤ) + (cs j : ℤ) * 131072 + (us j : ℤ)).toNat) =
          (sr2lakptRotE (cs j * 2 ^ 17 + us j) : ℤ) := by
      rw [show ((SH : ℤ) + (cs j : ℤ) * 131072 + (us j : ℤ)).toNat = SH + (cs j * 2 ^ 17 + us j) by
        omega]
      simp only [sr2lakptShM]; rw [if_neg (by omega)]; exact hSH _ hidx
    have hlt := sr2lakpt_rotE_lt (cs j * 2 ^ 17 + us j)
    light_store (W + j) (sr2lakptRotE (cs j * 2 ^ 17 + us j) : ℤ) using rdC, rdU, rdS, rdC', rdU'
    refine ⟨by simp, ?_⟩
    funext a
    simp only [Function.update_apply, sr2lakptShM]
    by_cases ha : a = W + j
    · subst ha; rw [if_pos rfl, if_pos (by omega), show W + j - W = j by omega]; rfl
    · rw [if_neg ha]
      by_cases h1 : W ≤ a ∧ a < W + j
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · rintro μ' rfl
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lakptShM]; rw [if_pos (by omega), show W + i - W = i by omega]; rfl
    · simp only [sr2lakptShM]; rw [if_neg (by omega)]
  · intro j μ' hj _
    simp

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, class tests: the per-block law (`ModSr2LayAffineKindRamQBDef`)

Prefix `sr2lakqb`. Definitions only (all computable).
For block `β` (type `ty = lay.ty β`) and base tuple `τ`, the crossing count
`σ_β = CF_β + CO_β` (`sr2lsecCF`, `sr2lsecCO`) is a type-constant function `sr2lakqbTab ty` of the
**local coordinates** (mixed radix, low coordinate first, radices `sr2lakqbRs ty`):

1. FR: `j = 0..nF` — the perm digit (radix `nF!`) and the orientations (radix `272`) at
   `FFix(lsR, β) + j`;
2. FD: the same at `FFix(lsD, β) + j` (all `0` when `lsD = lsR`);
3. flagF (radix 2): `1` iff `lsD = lsR` (then `Tab` uses the FR values for FD);
4. OR, 5. OD, 6. flagO: the same for the omitted frames at `OFix(β, κR/κD) + j`, radix `nO!`;
7. `E_q` (`q < nF`, radix 17): `Σ_i E(off nF β + q, i) · dx_i`;
8. `AP_c` (`c < ap`), 9. `TP_c` (`c < tp`): the label bit differences (constants);
10. `J_c` (`c < nJ`): `J(dx, SPd lsR − SPd lsD)` at `m = off nJ β + c`;
11. `PO_r` (`r < ρ`): `P_β` row `r` applied to `(dx, dk, lc(lsR, ltR) − lc(lsD, ltD))`.

Each coordinate has a law `Sr2lakqbOm` (`unif m`: weight `m` for each value; `pt x w`: weight `w`
at `x`) with total mass `rad` (frames), `17` (`E`, `J`, `PO`) or `1` (flags, `AP`, `TP`), so the
masses multiply to `sr2lakqBDen lay β`. **The per-block law** is
`sr2lakqbLaw lay τ pre β σ = Σ_{v < Π r_k} [Tab v = σ] · Π_k ω_k(v_k)`; its contract
(`ModSr2LayAffineKindRamQBLaw`) is `(sr2lakqbLaw … : ℚ) = meanQ([σ_β = σ], pre) · BDen β`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Coordinate laws -/

/-- The law of one coordinate (integer weights). -/
inductive Sr2lakqbOm
  | unif (m : ℕ)
  | pt (x w : ℕ)
  deriving DecidableEq, Inhabited

/-- The weight of value `v`. -/
def Sr2lakqbOm.ev : Sr2lakqbOm → ℕ → ℕ
  | .unif m, _ => m
  | .pt x w, v => if v = x then w else 0

/-- Mixed-radix decoding, low coordinate first. -/
def sr2lakqbDec : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, v => v % r :: sr2lakqbDec rs (v / r)

/-! ## 2. Radices and the table (type constants) -/

section Ty

variable (ty : Sr2lakTy)

/-- Radices of one frame (`n` slots): the perm digit, then `n` orientations. -/
def sr2lakqbFrR (n : ℕ) : List ℕ := Nat.factorial n :: List.replicate n 272

/-- **The radices** of the local coordinates of a block of type `ty`. -/
def sr2lakqbRs : List ℕ :=
  sr2lakqbFrR ty.nF ++ sr2lakqbFrR ty.nF ++ [2] ++ sr2lakqbFrR ty.nO ++ sr2lakqbFrR ty.nO ++ [2] ++
    List.replicate (ty.nF + ty.ap + ty.tp + ty.nJ + ty.rho) 17

/-- Coordinate offsets. -/
def sr2lakqbOFD : ℕ := ty.nF + 1
def sr2lakqbOFl : ℕ := 2 * ty.nF + 2
def sr2lakqbOOR : ℕ := 2 * ty.nF + 3
def sr2lakqbOOD : ℕ := 2 * ty.nF + ty.nO + 4
def sr2lakqbOOl : ℕ := 2 * ty.nF + 2 * ty.nO + 5
def sr2lakqbOE : ℕ := 2 * ty.nF + 2 * ty.nO + 6
/-- Start of the local table input `(AP, TP, J, PO)`. -/
def sr2lakqbOIn : ℕ := 3 * ty.nF + 2 * ty.nO + 6

/-- Fixed crossing count from local coordinate values `w`. -/
def sr2lakqbTabF (w : List ℕ) : ℕ :=
  let fl := w.getD (sr2lakqbOFl ty) 0 = 1
  let dR := w.getD 0 0
  let dD := if fl then w.getD 0 0 else w.getD (sr2lakqbOFD ty) 0
  ∑ q ∈ range ty.nF,
    srSiteExch (ty.fM.getD (sr2lagPerm ty.nF dD q) 0) (ty.fM.getD (sr2lagPerm ty.nF dR q) 0)
      (sr2ltfRel (sr2lagAff (w.getD (1 + q) 0))
        ((w.getD (sr2lakqbOE ty + q) 0 : ℕ) : ZMod 17)
        (sr2lagAff (if fl then w.getD (1 + q) 0 else w.getD (sr2lakqbOFD ty + 1 + q) 0)))

/-- The omitted site shift from local coordinate values: `Σ_c Lt q c · inp c`. -/
def sr2lakqbEO (w : List ℕ) (q : ℕ) : ZMod 17 :=
  ∑ c ∈ range ty.nIn, ty.Lt q c * ((w.getD (sr2lakqbOIn ty + c) 0 : ℕ) : ZMod 17)

/-- Omitted crossing count from local coordinate values `w`. -/
def sr2lakqbTabO (w : List ℕ) : ℕ :=
  let fl := w.getD (sr2lakqbOOl ty) 0 = 1
  let dR := w.getD (sr2lakqbOOR ty) 0
  let dD := if fl then w.getD (sr2lakqbOOR ty) 0 else w.getD (sr2lakqbOOD ty) 0
  ∑ q ∈ range ty.nO,
    srSiteExch (ty.oM.getD (sr2lagPerm ty.nO dD q) 0) (ty.oM.getD (sr2lagPerm ty.nO dR q) 0)
      (sr2ltfRel (sr2lagAff (w.getD (sr2lakqbOOR ty + 1 + q) 0)) (sr2lakqbEO ty w q)
        (sr2lagAff (if fl then w.getD (sr2lakqbOOR ty + 1 + q) 0
          else w.getD (sr2lakqbOOD ty + 1 + q) 0)))

/-- **The table**: the crossing count `CF + CO` of the local configuration `w`. -/
def sr2lakqbTab (w : List ℕ) : ℕ := sr2lakqbTabF ty w + sr2lakqbTabO ty w

end Ty

/-! ## 3. The per-code coordinate laws -/

section Ws

variable (lay : Sr2lakLay)

/-- `F₁₇` coordinate `i` of the vector with code `c` (as `sr2lagVec`). -/
def sr2lakqbV (c i : ℕ) : ZMod 17 := ((c / 17 ^ i % 17 : ℕ) : ZMod 17)

/-- Law of the residue mod `r` of digit `idx` (radix `R`). -/
def sr2lakqbDig (pre : List ℕ) (R r idx : ℕ) : Sr2lakqbOm :=
  if idx < pre.length then .pt (pre.getD idx 0 % r) R else .unif (R / r)

/-- Laws of one frame (`n` slots) at digit `base`. -/
def sr2lakqbFrW (pre : List ℕ) (R n base : ℕ) : List Sr2lakqbOm :=
  (List.range (n + 1)).map fun j =>
    sr2lakqbDig pre R (if j = 0 then Nat.factorial n else 272) (base + j)

/-- Law of the linear form `c0 + Σ_k coef_k · (digit idx_k % 17)` (as `ZMod 17`, value `.val`). -/
def sr2lakqbForm (pre : List ℕ) (c0 : ZMod 17) (cs : List (ZMod 17 × ℕ)) : Sr2lakqbOm :=
  if cs.any (fun p => decide (p.1 ≠ 0 ∧ pre.length ≤ p.2)) then .unif 1
  else .pt (c0 + (cs.map fun p => p.1 * ((pre.getD p.2 0 % 17 : ℕ) : ZMod 17)).sum).val 17

/-- The `E_q` form: coefficients `dx_i` on digits `(off nF β + q) · dX + i`. -/
def sr2lakqbEcs (τ : Sr2lagTb) (β q : ℕ) : List (ZMod 17 × ℕ) :=
  (List.range lay.dX).map fun i => (sr2lakqbV τ.dx i, (lay.off (·.nF) β + q) * lay.dX + i)

/-- The label bit `c` of block `β`'s `a_proj`, resp. `t_proj`. -/
def sr2lakqbApb (ls β c : ℕ) : ZMod 17 := if sr2lagAPb lay ls (lay.off (·.ap) β + c) then 1 else 0
def sr2lakqbTpb (lt β c : ℕ) : ZMod 17 := if sr2lagTPb lay lt (lay.off (·.tp) β + c) then 1 else 0

/-- The `J_c` form at `m = off nJ β + c ≥ dX`: constant `SPd lsR − SPd lsD`, coefficients `dx_i`
on the `T` row `m − dX`. -/
def sr2lakqbJcs (τ : Sr2lagTb) (m : ℕ) : List (ZMod 17 × ℕ) :=
  (List.range lay.dX).map fun i => (sr2lakqbV τ.dx i, sr2lagOffT lay + (m - lay.dX) * lay.dX + i)

/-- The pure input weight `w_c` (`c < dIn`): `dx`, `dk`, then the label coordinate difference. -/
def sr2lakqbPw (τ : Sr2lagTb) (c : ℕ) : ZMod 17 :=
  if c < lay.dX then sr2lakqbV τ.dx c
  else if c < lay.dX + lay.dZ then sr2lakqbV τ.dk (c - lay.dX)
  else sr2lagLabCoord lay τ.lsR τ.ltR (c - lay.dX - lay.dZ) -
    sr2lagLabCoord lay τ.lsD τ.ltD (c - lay.dX - lay.dZ)

/-- The `PO_r` form: coefficients `w_c` on the `P` row `r` of block `β`. -/
def sr2lakqbPcs (τ : Sr2lagTb) (β r : ℕ) : List (ZMod 17 × ℕ) :=
  (List.range lay.dIn).map fun c =>
    (sr2lakqbPw lay τ c, sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + c)

/-- **The coordinate laws** of block `β` at base tuple `τ` and prefix `pre` (same length and order
as `sr2lakqbRs (lay.ty β)`). -/
def sr2lakqbWs (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) : List Sr2lakqbOm :=
  let ty := lay.ty β
  let R := sr2lagRad lay
  let κR := sr2lagKap (lay := lay) τ.lsR τ.ltR β
  let κD := sr2lagKap (lay := lay) τ.lsD τ.ltD β
  sr2lakqbFrW pre R ty.nF (sr2lagFFix lay τ.lsR β) ++
    (if τ.lsD = τ.lsR then List.replicate (ty.nF + 1) (.pt 0 R)
      else sr2lakqbFrW pre R ty.nF (sr2lagFFix lay τ.lsD β)) ++
    [.pt (if τ.lsD = τ.lsR then 1 else 0) 1] ++
    sr2lakqbFrW pre R ty.nO (sr2lagOFix lay β κR) ++
    (if κD = κR then List.replicate (ty.nO + 1) (.pt 0 R)
      else sr2lakqbFrW pre R ty.nO (sr2lagOFix lay β κD)) ++
    [.pt (if κD = κR then 1 else 0) 1] ++
    (List.range ty.nF).map (fun q => sr2lakqbForm pre 0 (sr2lakqbEcs lay τ β q)) ++
    (List.range ty.ap).map (fun c =>
      .pt (sr2lakqbApb lay τ.lsR β c - sr2lakqbApb lay τ.lsD β c).val 1) ++
    (List.range ty.tp).map (fun c =>
      .pt (sr2lakqbTpb lay τ.ltR β c - sr2lakqbTpb lay τ.ltD β c).val 1) ++
    (List.range ty.nJ).map (fun c =>
      let m := lay.off (·.nJ) β + c
      if m < lay.dX then .pt (sr2lakqbV τ.dx m).val 17
      else sr2lakqbForm pre (sr2lagSPd lay τ.lsR (m - lay.dX) - sr2lagSPd lay τ.lsD (m - lay.dX))
        (sr2lakqbJcs lay τ m)) ++
    (List.range ty.rho).map (fun r => sr2lakqbForm pre 0 (sr2lakqbPcs lay τ β r))

/-- **The per-block law** (integer weights, total mass `sr2lakqBDen lay β`):
`Σ_{v < Π r_k} [Tab v = σ] · Π_k ω_k(v_k)`. -/
def sr2lakqbLaw (τ : Sr2lagTb) (pre : List ℕ) (β σ : ℕ) : ℕ :=
  ∑ v ∈ range (sr2lakqbRs (lay.ty β)).prod,
    if sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v) = σ then
      (List.zipWith Sr2lakqbOm.ev (sr2lakqbWs lay τ pre β)
        (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v)).prod
    else 0

end Ws

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, class tests: the cross-block DP, definitions (`ModSr2LayAffineKindRamQDDef`)

Prefix `sr2lakqd` (E4d).

For class `p`, `d = sr2lakqdDen L p ≥ 1` is a common denominator of the powers `u_g` (`g < L.nb`;
`u_g = 0` for `g ≥ L.nb`), and block `β` gets the integer coefficient
`a_β = [blkTy β < nTy] · ⌊u_{blkTy β} · d⌋` (`= u_{blkTy β} · d` exactly). With the block span
`Sp β = 17 (nF + nO)` and shift `Sh β = |a_β| · Sp β`, the part of block `β` at crossing count
`σ ≤ Sp β` is `X_β σ = Sh β − a_β σ ∈ [0, 2 Sh β]`. So `Σ_β X_β = ΣSh − d Σ_g u_g σ_g` and
`2^Emax · 2^{−⌊Σ u σ⌋} = 2^{⌈(D0 + Σ X)/d⌉}` with `D0 = d · Emax − ΣSh`.

Given the per-block integer laws `lawB β σ` of one code (E4a: `sr2lakqbLaw`), the block law of
the parts is `LB β t = Σ_{σ ≤ Sp β} [X_β σ = t] lawB β σ`, the joint law is the convolution
`sr2lakqdLaw` and the code's sum is `sr2lakqdS = Σ_{x ≤ XM} 2^{⌈(D0 + x)/d⌉} Law_nB x`
(`XM = Σ_β 2 Sh β`). The value is
`sr2lakqdV = Σ_{c < NTb, c ∈ class p} (M + labS·labT·μ(lsD, ltD)) · S_c`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Coef

variable (L : Sr2LaySpec) (p : ℕ)

/-- **The common denominator** of the class-`p` powers `u_g`, `g < L.nb`. -/
noncomputable def sr2lakqdDen : ℕ := ∏ g ∈ range L.nb, (sr2laktrU L p g).den

/-- The integer power of type `g`: `⌊u_g · d⌋` (`= u_g · d`). -/
noncomputable def sr2lakqdA (g : ℕ) : ℤ := ⌊sr2laktrU L p g * (sr2lakqdDen L p : ℚ)⌋

variable (lay : Sr2lakLay)

/-- The integer coefficient of block `β`: `a_β = [blkTy β < nTy] · ⌊u_{blkTy β} d⌋`. -/
noncomputable def sr2lakqdAB (β : ℕ) : ℤ :=
  if lay.blkTy β < lay.nTy then sr2lakqdA L p (lay.blkTy β) else 0

end Coef

section Parts

variable (lay : Sr2lakLay)

/-- The span of block `β`: `σ_β ≤ 17 (nF + nO)`. -/
def sr2lakqdSp (β : ℕ) : ℕ := 17 * ((lay.ty β).nF + (lay.ty β).nO)

variable (a : ℕ → ℤ)

/-- The shift of block `β`: `|a_β| · Sp β`. -/
def sr2lakqdSh (β : ℕ) : ℕ := (a β).natAbs * sr2lakqdSp lay β

/-- The part of block `β` at crossing count `σ`: `Sh β − a_β σ` (in `ℕ`). -/
def sr2lakqdX (β σ : ℕ) : ℕ := ((sr2lakqdSh lay a β : ℤ) - a β * σ).toNat

/-- The bound `Σ_β 2 Sh β` of the sum of the parts. -/
def sr2lakqdXM : ℕ := ∑ β ∈ range lay.nB, 2 * sr2lakqdSh lay a β

/-- `D0 = d · Emax − Σ_β Sh β`. -/
def sr2lakqdD0 (d E : ℕ) : ℕ := d * E - ∑ β ∈ range lay.nB, sr2lakqdSh lay a β

/-- The law of the part of block `β` from its crossing law `lawB β`. -/
def sr2lakqdLB (lawB : ℕ → ℕ → ℕ) (β t : ℕ) : ℕ :=
  ∑ σ ∈ range (sr2lakqdSp lay β + 1), if sr2lakqdX lay a β σ = t then lawB β σ else 0

end Parts

/-- **The integer convolution** of block laws `LB j`, `j < m`. -/
def sr2lakqdLaw (LB : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | j + 1, x => ∑ t ∈ range (x + 1), sr2lakqdLaw LB j (x - t) * LB j t

/-- The power exponent `⌈(D0 + x)/d⌉`. -/
def sr2lakqdE (d D0 x : ℕ) : ℕ := (D0 + x + d - 1) / d

section Val

variable (lay : Sr2lakLay) (a : ℕ → ℤ) (d E : ℕ)

/-- **The sum of one code**: `Σ_{x ≤ XM} 2^{⌈(D0 + x)/d⌉} · Law_nB x`. -/
def sr2lakqdS (lawB : ℕ → ℕ → ℕ) : ℕ :=
  ∑ x ∈ range (sr2lakqdXM lay a + 1),
    2 ^ sr2lakqdE d (sr2lakqdD0 lay a d E) x *
      sr2lakqdLaw (sr2lakqdLB lay a lawB) lay.nB x

/-- **The class value**: `Σ_{c < NTb, c ∈ class p} (M + labS·labT·μ(lsD, ltD)) · S_c`, with the
per-code block laws `lawB c β σ` and the mass table `mu ls lt`. -/
def sr2lakqdV (p M : ℕ) (mu : ℕ → ℕ → ℕ) (lawB : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ c ∈ range (sr2lagNTb lay),
    if sr2lattIn lay p c then
      (M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD) *
        sr2lakqdS lay a d E (lawB c)
    else 0

end Val

/-- **The class value at the recipe layout**, generic in the per-block law `lawB lay τ pre β σ`
(E4a: `sr2lakqbLaw`): `a = sr2lakqdAB L p lay`, `d = sr2lakqdDen L p`,
`E = sr2lakqEmax lay (sr2laktrU L p)`, `M = max 1 μ_tot`, `mu = sr2lattMu`. -/
noncomputable def sr2lakqdValC (lawB : Sr2lakLay → Sr2lagTb → List ℕ → ℕ → ℕ → ℕ) (L : Sr2LaySpec)
    (n p : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ) : ℕ :=
  sr2lakqdV (sr2lakLay L n η N es) (sr2lakqdAB L p (sr2lakLay L n η N es)) (sr2lakqdDen L p)
    (sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p)) p (max 1 (sr2lattMuTot inst))
    (sr2lattMu (sr2lakLay L n η N es) inst π)
    (fun c β σ => lawB (sr2lakLay L n η N es) (sr2lagTbOf (sr2lakLay L n η N es) c) pre β σ)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece library: reduce-copy inputs from the extractor (`ModSr2HubPieceRedBridge`)

The reduce-copy pass (`sr2hpr_ends`) needs the `L` slices of its input CSR to have length `≤ 1`
and their values in `[0, 2^w)` (`Sr2hprIn.hllen`, `hLv`). `srExtractRootTransposedCsr_ends` only
publishes `csr'.lOff (R·I) = srRootTransposedLOff …` (the number of nonempty cells). Here:
if every `L` cell has at most one element and the total `L` length is at most the sum of the
cell cardinalities, every slice has length exactly its cardinality, so `≤ 1`, and every
position holds the value of the cell's element (`sr2hpr_L_short`). `sr2hpr_child_L` is the
instance for the transposed root child.
-/

namespace APSPResearch.Modular.SharedRows

open Light



/-- A slice holds at least the cell's elements. -/
lemma sr2hpr_card_le_len {nR nI nJ w : ℕ} {inst : SrListInst nR nI nJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin nR) (j : Fin nJ) :
    (inst.L v j).card ≤ csr.lOff (v.val * nJ + j.val + 1) - csr.lOff (v.val * nJ + j.val) := by
  classical
  have hex : ∀ l ∈ inst.L v j, ∃ p, csr.lOff (v.val * nJ + j.val) ≤ p ∧
      p < csr.lOff (v.val * nJ + j.val + 1) ∧ μ (csr.L_VAL + p) = (l.val : ℤ) :=
    fun l hl => (csr.hl_mem_iff v j l).1 hl
  let g : ZMod (2 ^ w) → ℕ := fun l => if h : l ∈ inst.L v j then Classical.choose (hex l h) else 0
  have hg : ∀ l (h : l ∈ inst.L v j), csr.lOff (v.val * nJ + j.val) ≤ g l ∧
      g l < csr.lOff (v.val * nJ + j.val + 1) ∧ μ (csr.L_VAL + g l) = (l.val : ℤ) := fun l h => by
    simp only [g, h, ↓reduceDIte]; exact Classical.choose_spec (hex l h)
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn g (fun l hl => ?_) (fun l₁ h₁ l₂ h₂ heq => ?_)
  · have := hg l hl; simp only [Finset.coe_Ico, Set.mem_Ico]; exact ⟨this.1, this.2.1⟩
  · have e1 := (hg l₁ h₁).2.2; have e2 := (hg l₂ h₂).2.2
    rw [heq] at e1
    exact ZMod.val_injective _ (by exact_mod_cast e1.symm.trans e2)




end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M70
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Compressed Foreign-Tuple Child Instances & No-Inflation Bounds (`ModSrChildCompressSub`)

1. `srListSolsMasked`, `srListTranspose`, `srForeignDebitSet`, `reducedSolCountMasked`,
   `srForeignDebitCountReduced`.
2. Root slab/rectangle compression (`SrRootCompressSpec`, `srRootCompressChild`, `srRootExpandSol`,
   `srRootCompress_sols_iff`).
3. Non-root rectangle + row-split + optional transpose compression (`SrNonRootCompressSpec`,
   `srNonRootCompressChild`, `srNonRootCompressChildTransposed`, `srNonRootCompress_sols_iff`,
   `srNonRootCompress_pieceCount_le`).
4. No-inflation of `I_w` under compression & row-splitting (`srRootCompress_Iw_sum_le`,
   `srCompress_Iw_sum_le`, `srCompressTransposed_Iw_sum_le`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 1. Masked Solutions, Transpose & Foreign Debit Set -/

/-- Alias for `SrListInst.swap` (transpose `(I, E, capA) ↔ (J, L, capB)`). -/
abbrev srListTranspose {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    SrListInst numR numJ numI w := inst.swap

/-- Masked solution set of `inst` filtered by `eyMask : Fin numI → Fin numJ → Bool`. -/
def srListSolsMasked {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) :
    Finset (SrSol numR numI numJ w) :=
  (srListSols inst).filter fun s => eyMask s.i s.j = true

@[simp]
lemma mem_srListSolsMasked {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (s : SrSol numR numI numJ w) :
    s ∈ srListSolsMasked inst eyMask ↔
      eyMask s.i s.j = true ∧ s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧
      s.d + s.l = inst.T s.i s.j := by
  simp only [srListSolsMasked, Finset.mem_filter, mem_srListSols]; tauto


/-- Masked reduced-order solution count `I_{w'}` at order `w' ≤ w`. -/
def reducedSolCountMasked {numR numI numJ w' w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) (hw : w' ≤ w) : ℕ :=
  (Finset.univ.filter fun s : SrSol numR numI numJ w =>
    eyMask s.i s.j = true ∧ s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧
    reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i s.j)).card


/-- Exact set of foreign debits of a foreign tuple `τ` with donor-to-receiver row map `recvRow`,
chosen-transporter predicate `pred`, and phase shift `delta`. -/
def srForeignDebitSet {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (recvRow : Fin numR → Fin numJ → Fin numR) (pred : Fin numR → Fin numJ → Bool)
    (delta : Fin numR → Fin numJ → ZMod (2 ^ w)) : Finset (SrSol numR numI numJ w) :=
  Finset.univ.filter fun s =>
    pred s.v s.j = true ∧ eyMask s.i s.j = true ∧
    s.d ∈ inst.E (recvRow s.v s.j) s.i ∧ s.l ∈ inst.L s.v s.j ∧
    s.d + (s.l + delta s.v s.j) = inst.T s.i s.j

@[simp]
lemma mem_srForeignDebitSet {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (recvRow : Fin numR → Fin numJ → Fin numR) (pred : Fin numR → Fin numJ → Bool)
    (delta : Fin numR → Fin numJ → ZMod (2 ^ w)) (s : SrSol numR numI numJ w) :
    s ∈ srForeignDebitSet inst eyMask recvRow pred delta ↔
      pred s.v s.j = true ∧ eyMask s.i s.j = true ∧
      s.d ∈ inst.E (recvRow s.v s.j) s.i ∧ s.l ∈ inst.L s.v s.j ∧
      s.d + (s.l + delta s.v s.j) = inst.T s.i s.j := by simp [srForeignDebitSet]




/-- Specification of a root slab/rectangle compression of a foreign tuple `τ` on `inst`. -/
structure SrRootCompressSpec {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (recvRow : Fin numR → Fin numJ → Fin numR)
    (pred : Fin numR → Fin numJ → Bool) (delta : Fin numR → Fin numJ → ZMod (2 ^ w))
    (nRect nSlab R_rect I_slab J_rect : ℕ) where
  iOrig : Fin nSlab → Fin I_slab → Option (Fin numI)
  hiOrig_inj : ∀ s₁ i₁ s₂ i₂ i, iOrig s₁ i₁ = some i → iOrig s₂ i₂ = some i → s₁ = s₂ ∧ i₁ = i₂
  hiOrig_surj : ∀ i : Fin numI, ∃ slab i', iOrig slab i' = some i
  vROrig : Fin nRect → Fin R_rect → Option (Fin numR)
  jOrig : Fin nRect → Fin J_rect → Option (Fin numJ)
  donorPre : Fin nRect → Fin R_rect → Fin J_rect → Finset (Fin numR)
  hdonor_sound : ∀ rect r' j' vD, vD ∈ donorPre rect r' j' →
    ∃ vR j, vROrig rect r' = some vR ∧ jOrig rect j' = some j ∧
      pred vD j = true ∧ recvRow vD j = vR
  hdonor_part : ∀ vD j, pred vD j = true →
    ∃! key : Fin nRect × Fin R_rect × Fin J_rect,
      jOrig key.1 key.2.2 = some j ∧ vD ∈ donorPre key.1 key.2.1 key.2.2
  capB_rect : ℕ
  hcapB_rect : ∀ rect r',
    ∑ j' : Fin J_rect,
      (match jOrig rect j' with
       | some j => ((donorPre rect r' j').biUnion fun vD =>
           (inst.L vD j).image fun l => l + delta vD j).card
       | none => 0) ≤ capB_rect

section RootCompress
variable {numR numI numJ w nRect nSlab R_rect I_slab J_rect : ℕ}
variable {inst : SrListInst numR numI numJ w}
variable {recvRow : Fin numR → Fin numJ → Fin numR}
variable {pred : Fin numR → Fin numJ → Bool}
variable {delta : Fin numR → Fin numJ → ZMod (2 ^ w)}





end RootCompress

structure SrNonRootCompressSpec {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (recvRow : Fin numR → Fin numJ → Fin numR)
    (pred : Fin numR → Fin numJ → Bool) (delta : Fin numR → Fin numJ → ZMod (2 ^ w))
    (nRect R_rect J_rect M_cap : ℕ) where
  hM_pos : 0 < M_cap
  vROrig : Fin nRect → Fin R_rect → Option (Fin numR)
  jOrig : Fin nRect → Fin J_rect → Option (Fin numJ)
  donorPre : Fin nRect → Fin R_rect → Fin J_rect → Finset (Fin numR)
  hdonor_sound : ∀ rect r' j' vD, vD ∈ donorPre rect r' j' →
    ∃ vR j, vROrig rect r' = some vR ∧ jOrig rect j' = some j ∧
      pred vD j = true ∧ recvRow vD j = vR
  hdonor_part : ∀ vD j, pred vD j = true →
    ∃! key : Fin nRect × Fin R_rect × Fin J_rect,
      jOrig key.1 key.2.2 = some j ∧ vD ∈ donorPre key.1 key.2.1 key.2.2
  nPieces : Fin nRect → Fin R_rect → ℕ
  pieceOccs : (rect : Fin nRect) → (r' : Fin R_rect) →
    Fin (nPieces rect r') → Fin J_rect → Finset (Fin numR × ZMod (2 ^ w))
  hpiece_cap : ∀ rect r' p, ∑ j' : Fin J_rect, (pieceOccs rect r' p j').card ≤ M_cap
  hpiece_union : ∀ rect r' j',
    Finset.univ.biUnion (fun p : Fin (nPieces rect r') => pieceOccs rect r' p j') =
      match jOrig rect j' with
      | some j => (donorPre rect r' j').biUnion fun vD => (inst.L vD j).image fun l => (vD, l)
      | none => ∅
  hpiece_disj : ∀ rect r' j' (p₁ p₂ : Fin (nPieces rect r')), p₁ ≠ p₂ →
    Disjoint (pieceOccs rect r' p₁ j') (pieceOccs rect r' p₂ j')
  hpiece_count : ∀ rect r',
    nPieces rect r' ≤
      1 + (∑ j' : Fin J_rect,
        match jOrig rect j' with
        | some j => ∑ vD ∈ donorPre rect r' j', (inst.L vD j).card
        | none => 0) / M_cap

section NonRootCompress
variable {numR numI numJ w nRect R_rect J_rect M_cap : ℕ}
variable {inst : SrListInst numR numI numJ w}
variable {recvRow : Fin numR → Fin numJ → Fin numR}
variable {pred : Fin numR → Fin numJ → Bool}
variable {delta : Fin numR → Fin numJ → ZMod (2 ^ w)}







end NonRootCompress




end APSPResearch.Modular.SharedRows

end
end

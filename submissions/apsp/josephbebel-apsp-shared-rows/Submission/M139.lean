module

public import Submission.M110
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M13
public import Submission.M130
public import Submission.M134
public meta import Submission.M3
public import Submission.M72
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


/-!
# W16(a) affine kind, piece B: the affine labelling is exact (`ModSr2LayAffineKindLab`)

**Main theorem** `sr2lal_labOK`: at a digit vector `φ` whose frame data satisfies `Sr2lalHyp`
(valid local tables, local names in range, every block covered by a slot, global pure ranks in
range) and a pool map whose names are decoded by `(pool, slot)` (`hdec`), the labelling
`sr2lagLab φ π v₀ j₀` of the affine frame `sr2lakfFrame ent t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π`
satisfies `Sr2lvtLabOK ∧ Sr2lvtRpOK`.

Route: equal bin and row give equal canonical keys (`sr2lalk_binrow`, `sr2lalk_names`,
`sr2lalk_key`), hence `R = tupleMap(canonical tuple) D` (`sr2lalr_tupleMap`), whose physical form
is `sr2lagSrcF/SrcO` (`sr2lalr_relF/relO`). The own description would make the endpoints equal
(`sr2lalr_srcF_own`, `sr2lal_pool_eq`, `sr2lal_row_eq`), so the base tuple is listed. Then the
row, pool and receiving pool are reassembled field by field.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Bits at list indices -/

theorem sr2lal_bits_at {n n0 : ℕ} {l : List ℕ} {f g : ℕ → Bool} {k : ℕ} (hk : k ∈ l)
    (hn : n0 + l.length ≤ n) (hf : ∀ m < l.length, f (n0 + m) = g (l.getD m 0)) :
    (sr2lagBits n f).testBit (n0 + l.idxOf k) = g k := by
  obtain ⟨h1, h2⟩ := sr2lal_getD_idxOf 0 hk
  rw [sr2lalb_bits_testBit n f (by omega), hf _ h2, h1]

theorem sr2lal_bits_at0 {n : ℕ} {l : List ℕ} {f g : ℕ → Bool} {k : ℕ} (hk : k ∈ l)
    (hn : l.length ≤ n) (hf : ∀ m < l.length, f m = g (l.getD m 0)) :
    (sr2lagBits n f).testBit (l.idxOf k) = g k := by
  obtain ⟨h1, h2⟩ := sr2lal_getD_idxOf 0 hk
  rw [sr2lalb_bits_testBit n f (by omega), hf _ h2, h1]

theorem sr2lal_mem_compl {k n : ℕ} {l : List ℕ} (hk : k < n) (h : k ∉ l) :
    k ∈ (List.range n).filter (· ∉ l) := by
  simp [hk, h]

theorem sr2lal_mix_lt {U N R u o k : ℕ} (hu : u < U) (ho : o < N) (hk : k < R) :
    (u * N + o) * R + k < U * N * R :=
  calc (u * N + o) * R + k < (u * N + o) * R + R := by omega
    _ = (u * N + o + 1) * R := by ring
    _ ≤ (u * N + N) * R := Nat.mul_le_mul_right _ (by omega)
    _ = (u + 1) * N * R := by ring
    _ ≤ U * N * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)

/-! ## 2. Reassembly -/

section Asm

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The receiver row** is rebuilt from its crossing values, invariant and common values. -/
theorem sr2lal_rowOf (τ : Sr2lagTb) (v : ℕ) (hlt : τ.ltR = sr2lagLabT lay v) :
    sr2lagRowOf φ τ (sr2lagZOf φ τ v) (sr2lagUT lay v) (sr2lagOvT lay v) (sr2lagComOf φ τ v) =
      v := by
  unfold sr2lagRowOf
  conv_rhs => rw [← sr2lalb_asmT lay v]
  rw [hlt]
  refine sr2lalb_asmT_congr lay (fun k hk => ?_) (fun k hk => ?_)
  · by_cases hc : k ∈ sr2lagCrF φ τ
    · rw [if_pos hc]
      unfold sr2lagZOf
      exact sr2lal_bits_at0 hc (by omega) fun m hm => by rw [if_pos hm]
    · rw [if_neg hc]
      unfold sr2lagComOf
      exact sr2lal_bits_at0 (sr2lal_mem_compl hk hc) (by omega) fun m hm => by
        rw [if_pos hm]
  · by_cases hc : k ∈ sr2lagCrO φ τ
    · rw [if_pos hc]
      unfold sr2lagZOf
      exact sr2lal_bits_at hc le_rfl fun m hm => by
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg hc]
      unfold sr2lagComOf
      exact sr2lal_bits_at (sr2lal_mem_compl hk hc) (by unfold sr2lagCmO; omega)
        fun m hm => by rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- **The donor pool** is rebuilt from the receiver's crossing values, provided each crossing
target bit of the receiver equals the donor source bit it reads. -/
theorem sr2lal_poolOf (τ : Sr2lagTb) (v a' : ℕ) (hls : τ.lsD = sr2lagLabS lay a')
    (hcF : ∀ m < (sr2lagCrF φ τ).length,
      sr2lagFTb lay v ((sr2lagCrF φ τ).getD m 0) = sr2lagFSb lay a' ((sr2lagDCrF φ τ).getD m 0))
    (hcO : ∀ m < (sr2lagCrO φ τ).length,
      sr2lagOTb lay v ((sr2lagCrO φ τ).getD m 0) = sr2lagOSb lay a' ((sr2lagDCrO φ τ).getD m 0)) :
    sr2lagPoolOf φ τ (sr2lagZOf φ τ v) (sr2lagUS lay a') (sr2lagOvS lay a') (sr2lagNcOf φ τ a') =
      a' := by
  have lF : (sr2lagDCrF φ τ).length = (sr2lagCrF φ τ).length := List.length_map _
  have lO : (sr2lagDCrO φ τ).length = (sr2lagCrO φ τ).length := List.length_map _
  unfold sr2lagPoolOf
  conv_rhs => rw [← sr2lalb_asmS lay a']
  rw [hls]
  refine sr2lalb_asmS_congr lay (fun k hk => ?_) (fun k hk => ?_)
  · by_cases hc : k ∈ sr2lagDCrF φ τ
    · rw [if_pos hc]
      unfold sr2lagZOf
      exact sr2lal_bits_at0 hc (by omega) fun m hm => by
        rw [lF] at hm; rw [if_pos hm]; exact hcF m hm
    · rw [if_neg hc]
      unfold sr2lagNcOf
      exact sr2lal_bits_at0 (sr2lal_mem_compl hk hc) (by omega) fun m hm => by
        rw [if_pos hm]
  · by_cases hc : k ∈ sr2lagDCrO φ τ
    · rw [if_pos hc]
      unfold sr2lagZOf
      rw [lF]
      exact sr2lal_bits_at hc (by omega) fun m hm => by
        rw [lO] at hm
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
        exact hcO m hm
    · rw [if_neg hc]
      unfold sr2lagNcOf
      exact sr2lal_bits_at (sr2lal_mem_compl hk hc) (by unfold sr2lagNcO; omega)
        fun m hm => by rw [if_neg (by omega), Nat.add_sub_cancel_left]

end Asm

/-! ## 3. The hypotheses and the edge facts -/

/-- **Hypotheses of piece B** at a digit vector (see the module doc). -/
structure Sr2lalHyp (lay : Sr2lakLay) (φ : Sr2lakDig lay) (ent : List IncFactor × ℕ) (t : ℕ)
    (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP) : Prop where
  loc : Sr2lakLocOK ent (sr2lagLoc' lay φ)
  y_lt : ∀ P : Fin numR × Fin nP, ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < sr2lagKK φ g,
    (sr2lagPts lay φ π).y P s g c < ((sr2lagLoc' lay φ).R g).A * ((sr2lagLoc' lay φ).R g).B
  cov : ∀ β < lay.nB, ∃ s < t, ∃ g < (sr2lnkfUs ent).length, ∃ c < sr2lagKK φ g,
    sr2lagSlotBlk φ s g c = some β
  rk : ∀ P : Fin numR × Fin nP,
    sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
      sr2lagRKr lay

section Edge

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {ent : List IncFactor × ℕ} {t : ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}

/-- **The geometric facts of an edge** `(v', j, v, a)` with `a' = π j`: equal invariant
fields, and the receiver's physical bits read the donor's through the relative map of
`τb = sr2lagTbOfPair φ v' a' v a`. -/
theorem sr2lal_edge (H : Sr2lalHyp lay φ ent t numR π) {x : Sr2lcEdge numR numJ nP}
    (hx : x ∈ sr2lcEdges inst π (sr2lakfFrame ent t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π)) :
    (x.1, π x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧
    sr2lagUS lay (π x.2.1).val = sr2lagUS lay x.2.2.2.val ∧
    sr2lagOvS lay (π x.2.1).val = sr2lagOvS lay x.2.2.2.val ∧
    sr2lagUT lay x.1.val = sr2lagUT lay x.2.2.1.val ∧
    sr2lagOvT lay x.1.val = sr2lagOvT lay x.2.2.1.val ∧
    (∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ,
      sr2lagPhysF lay x.2.2.1.val x.2.2.2.val β p (i : ZMod 17) =
        sr2lagPhysF lay x.1.val (π x.2.1).val
          (sr2lagSrcF φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).1
          (sr2lagSrcF φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).2.1
          ((sr2lagSrcF φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).2.2 : ZMod 17)) ∧
    (∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ,
      sr2lagPhysO lay x.2.2.1.val x.2.2.2.val β p (i : ZMod 17) =
        sr2lagPhysO lay x.1.val (π x.2.1).val
          (sr2lagSrcO φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).1
          (sr2lagSrcO φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).2.1
          ((sr2lagSrcO φ (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)
            (β, p, i)).2.2 : ZMod 17)) := by
  obtain ⟨v', j, v, a⟩ := x
  simp only [sr2lcEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨-, hne, hbin, hrow⟩ := hx
  obtain ⟨ho, hp, hy⟩ := sr2lalk_binrow H.loc H.y_lt hbin hrow
  have hnm := sr2lalk_names φ π H.cov hy
  obtain ⟨h1, h2, h3, h4, hca, hcb⟩ := sr2lalk_key φ π H.rk ho hp hnm
  obtain ⟨hu, hv⟩ := sr2lalr_tupleMap φ hca hcb
  refine ⟨hne, h1, h2, h3, h4, fun β hβ p hp i => ?_, fun β hβ p hp i => ?_⟩
  · exact sr2lalr_relF φ _ hu rfl rfl (sr2lalb_vec_codeV _ _) hβ hp
  · exact sr2lalr_relO φ _ hv rfl rfl rfl rfl (sr2lalb_vec_codeV _ _) (sr2lalb_vec_codeV _ _) hβ hp

end Edge

/-! ## 4. The base tuple is listed -/

section Listed

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The own description never occurs on an edge**: if the relative map of `τb` reads every
physical bit at the same position, the endpoints coincide. -/
theorem sr2lal_tbOK {v a v' a' : ℕ} (hne : (v', a') ≠ (v, a))
    (hus : sr2lagUS lay a' = sr2lagUS lay a) (hovs : sr2lagOvS lay a' = sr2lagOvS lay a)
    (hut : sr2lagUT lay v' = sr2lagUT lay v) (hovt : sr2lagOvT lay v' = sr2lagOvT lay v)
    (hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ,
      sr2lagPhysF lay v a β p (i : ZMod 17) =
        sr2lagPhysF lay v' a' (sr2lagSrcF φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).1
          (sr2lagSrcF φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).2.1
          ((sr2lagSrcF φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).2.2 : ZMod 17))
    (hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ,
      sr2lagPhysO lay v a β p (i : ZMod 17) =
        sr2lagPhysO lay v' a' (sr2lagSrcO φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).1
          (sr2lagSrcO φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).2.1
          ((sr2lagSrcO φ (sr2lagTbOfPair φ v' a' v a) (β, p, i)).2.2 : ZMod 17)) :
    sr2lagTbOK (sr2lagTbOfPair φ v' a' v a) = true := by
  by_contra hbad
  set τ := sr2lagTbOfPair φ v' a' v a with hτ
  unfold sr2lagTbOK at hbad
  simp at hbad
  obtain ⟨⟨⟨hls, hlt⟩, hdx⟩, hdk⟩ := hbad
  have hF' : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ, i < 17 →
      sr2lagPhysF lay v a β p (i : ZMod 17) = sr2lagPhysF lay v' a' β p (i : ZMod 17) := by
    intro β hβ p hp i hi
    rw [hF β hβ p hp i, sr2lalr_srcF_own φ τ hls hdx hp hi]
  have hO' : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ, i < 17 →
      sr2lagPhysO lay v a β p (i : ZMod 17) = sr2lagPhysO lay v' a' β p (i : ZMod 17) := by
    intro β hβ p hp i hi
    rw [hO β hβ p hp i, sr2lalr_srcO_own φ τ hls hlt hdx hdk hp hi]
  have ha : a = a' := sr2lal_pool_eq lay hus.symm hovs.symm hls.symm
    (fun β hβ p hp i hi _ => hF' β hβ p hp i hi) (fun β hβ p hp i hi _ => hO' β hβ p hp i hi)
  have hv : v = v' := sr2lal_row_eq lay hut.symm hovt.symm hlt.symm
    (fun β hβ p hp i hi _ => hF' β hβ p hp i hi) (fun β hβ p hp i hi _ => hO' β hβ p hp i hi)
  exact hne (by rw [ha, hv])

/-- The base tuple of a pair is in range. -/
theorem sr2lal_tbOfPair_code (v' a' v a : ℕ) :
    sr2lagTbOf lay (sr2lagTbCode lay (sr2lagTbOfPair φ v' a' v a)) = sr2lagTbOfPair φ v' a' v a ∧
      sr2lagTbCode lay (sr2lagTbOfPair φ v' a' v a) < sr2lagNTb lay := by
  have h0 : sr2lagLabS lay a' < lay.labS := Nat.mod_lt _ (sr2lalb_labS_pos lay)
  have h1 : sr2lagLabT lay v' < lay.labT := Nat.mod_lt _ (sr2lalb_labT_pos lay)
  have h2 : sr2lagLabS lay a < lay.labS := Nat.mod_lt _ (sr2lalb_labS_pos lay)
  have h3 : sr2lagLabT lay v < lay.labT := Nat.mod_lt _ (sr2lalb_labT_pos lay)
  exact ⟨sr2lal_tbOf_code lay _ h1 h2 h3 (sr2lalb_codeV_lt _ _) (sr2lalb_codeV_lt _ _),
    sr2lal_tbCode_lt lay _ h0 h1 h2 h3 (sr2lalb_codeV_lt _ _) (sr2lalb_codeV_lt _ _)⟩

end Listed

/-! ## 5. Crossings and the receiving pool -/

section Cross

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lal_getD_mem {l : List ℕ} {m : ℕ} (hm : m < l.length) : l.getD m 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _

theorem sr2lal_getD_map (l : List ℕ) (h : ℕ → ℕ) {m : ℕ} (hm : m < l.length) :
    (l.map h).getD m 0 = h (l.getD m 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
    List.getD_eq_getElem _ _ hm]

/-- **Fixed crossings**: a crossing target bit of the receiver is the donor source bit it reads. -/
theorem sr2lal_crossF (τ : Sr2lagTb) {v a v' a' : ℕ}
    (hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ,
      sr2lagPhysF lay v a β p (i : ZMod 17) =
        sr2lagPhysF lay v' a' (sr2lagSrcF φ τ (β, p, i)).1 (sr2lagSrcF φ τ (β, p, i)).2.1
          ((sr2lagSrcF φ τ (β, p, i)).2.2 : ZMod 17))
    {m : ℕ} (hm : m < (sr2lagCrF φ τ).length) :
    sr2lagFTb lay v ((sr2lagCrF φ τ).getD m 0) = sr2lagFSb lay a' ((sr2lagDCrF φ τ).getD m 0) := by
  have hmem := sr2lal_getD_mem hm
  set k := (sr2lagCrF φ τ).getD m 0 with hkdef
  have hk := hmem
  unfold sr2lagCrF at hk
  rw [List.mem_filter, List.mem_range] at hk
  obtain ⟨hkFT, hsrc⟩ := hk
  obtain ⟨hV, -, hph⟩ := sr2lal_posFT lay v a hkFT
  set P := (sr2lagPos lay true false).getD k (0, 0, 0) with hP
  have e : ((P.1, P.2.1, P.2.2) : ℕ × ℕ × ℕ) = P := rfl
  have hrel := hF P.1 hV.1 P.2.1 hV.2.1 P.2.2
  rw [e] at hrel
  obtain ⟨hQ1, hQ2, hQ3⟩ := sr2lalr_srcF_valid φ τ (β := P.1) (i := P.2.2) hV.2.1
  rw [e] at hQ1 hQ2 hQ3
  set Q := sr2lagSrcF φ τ P with hQ
  have hQV : Sr2lalVF lay Q := ⟨by rw [hQ1]; exact hV.1, by rw [hQ1]; exact hQ2, hQ3⟩
  obtain ⟨hget, hidx⟩ := sr2lal_getD_idxOf (0, 0, 0) (sr2lal_memFS lay hQV (by simpa using hsrc))
  rw [sr2lal_lenFS] at hidx
  obtain ⟨-, -, hph'⟩ := sr2lal_posFS lay v' a' hidx
  rw [hget] at hph'
  have hD : (sr2lagDCrF φ τ).getD m 0 = (sr2lagPos lay true true).idxOf Q := by
    unfold sr2lagDCrF; rw [sr2lal_getD_map _ _ hm]
  rw [hD, ← hph', ← hrel, hph]

/-- **Omitted crossings.** -/
theorem sr2lal_crossO (τ : Sr2lagTb) {v a v' a' : ℕ}
    (hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ,
      sr2lagPhysO lay v a β p (i : ZMod 17) =
        sr2lagPhysO lay v' a' (sr2lagSrcO φ τ (β, p, i)).1 (sr2lagSrcO φ τ (β, p, i)).2.1
          ((sr2lagSrcO φ τ (β, p, i)).2.2 : ZMod 17))
    {m : ℕ} (hm : m < (sr2lagCrO φ τ).length) :
    sr2lagOTb lay v ((sr2lagCrO φ τ).getD m 0) = sr2lagOSb lay a' ((sr2lagDCrO φ τ).getD m 0) := by
  have hmem := sr2lal_getD_mem hm
  set k := (sr2lagCrO φ τ).getD m 0 with hkdef
  have hk := hmem
  unfold sr2lagCrO at hk
  rw [List.mem_filter, List.mem_range] at hk
  obtain ⟨hkOT, hsrc⟩ := hk
  obtain ⟨hV, -, hph⟩ := sr2lal_posOT lay v a hkOT
  set P := (sr2lagPos lay false false).getD k (0, 0, 0) with hP
  have e : ((P.1, P.2.1, P.2.2) : ℕ × ℕ × ℕ) = P := rfl
  have hrel := hO P.1 hV.1 P.2.1 hV.2.1 P.2.2
  rw [e] at hrel
  obtain ⟨hQ1, hQ2, hQ3⟩ := sr2lalr_srcO_valid φ τ (β := P.1) (i := P.2.2) hV.2.1
  rw [e] at hQ1 hQ2 hQ3
  set Q := sr2lagSrcO φ τ P with hQ
  have hQV : Sr2lalVO lay Q := ⟨by rw [hQ1]; exact hV.1, by rw [hQ1]; exact hQ2, hQ3⟩
  obtain ⟨hget, hidx⟩ := sr2lal_getD_idxOf (0, 0, 0) (sr2lal_memOS lay hQV (by simpa using hsrc))
  rw [sr2lal_lenOS] at hidx
  obtain ⟨-, -, hph'⟩ := sr2lal_posOS lay v' a' hidx
  rw [hget] at hph'
  have hD : (sr2lagDCrO φ τ).getD m 0 = (sr2lagPos lay false true).idxOf Q := by
    unfold sr2lagDCrO; rw [sr2lal_getD_map _ _ hm]
  rw [hD, ← hph', ← hrel, hph]

/-- **The receiving pool** of the donor is the receiver's pool. -/
theorem sr2lal_recvPool (τ : Sr2lagTb) {v a v' a' : ℕ} (hls : τ.lsR = sr2lagLabS lay a)
    (hus : sr2lagUS lay a' = sr2lagUS lay a) (hovs : sr2lagOvS lay a' = sr2lagOvS lay a)
    (hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ,
      sr2lagPhysF lay v a β p (i : ZMod 17) =
        sr2lagPhysF lay v' a' (sr2lagSrcF φ τ (β, p, i)).1 (sr2lagSrcF φ τ (β, p, i)).2.1
          ((sr2lagSrcF φ τ (β, p, i)).2.2 : ZMod 17))
    (hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ,
      sr2lagPhysO lay v a β p (i : ZMod 17) =
        sr2lagPhysO lay v' a' (sr2lagSrcO φ τ (β, p, i)).1 (sr2lagSrcO φ τ (β, p, i)).2.1
          ((sr2lagSrcO φ τ (β, p, i)).2.2 : ZMod 17)) :
    sr2lagRecvPool φ τ v' a' = a := by
  unfold sr2lagRecvPool
  conv_rhs => rw [← sr2lalb_asmS lay a]
  rw [hovs, hus, hls]
  refine sr2lalb_asmS_congr lay (fun k hk => ?_) (fun k hk => ?_)
  · obtain ⟨hV, -, hph⟩ := sr2lal_posFS lay v a hk
    rw [← hph, hF _ hV.1 _ hV.2.1]
  · obtain ⟨hV, -, hph⟩ := sr2lal_posOS lay v a hk
    rw [← hph, hO _ hV.1 _ hV.2.1]

end Cross

/-! ## 6. The main theorem -/

section Main

theorem sr2lal_mix2_lt {U N u o : ℕ} (hu : u < U) (ho : o < N) : u * N + o < U * N := by
  have := sr2lal_mix_lt (R := 1) (k := 0) hu ho one_pos
  simpa using this

/-- The name decoder finds the unique name with a given pool and slot. -/
theorem sr2lal_find {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (j j₀ : Fin numJ) :
    ((List.finRange numJ).find? fun j' => (π j').val = (π j).val ∧ j'.val / nP = j.val / nP).getD
      j₀ = j := by
  cases h : (List.finRange numJ).find? fun j' => (π j').val = (π j).val ∧ j'.val / nP = j.val / nP
  with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h j (List.mem_finRange j))
  | some j' =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact hdec j' j (Fin.ext this.1) this.2

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {ent : List IncFactor × ℕ} {t : ℕ}
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- **Piece B: the affine labelling is exact.** -/
theorem sr2lal_labOK (H : Sr2lalHyp lay φ ent t numR π)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂) :
    Sr2lvtLabOK inst π (sr2lakfFrame ent t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π)
        (sr2lagLab φ π v₀ j₀) ∧
      Sr2lvtRpOK inst π (sr2lakfFrame ent t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π)
        (sr2lagLab φ π v₀ j₀) := by
  have key : ∀ x ∈ sr2lcEdges inst π
      (sr2lakfFrame ent t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π),
      ((sr2lagLab φ π v₀ j₀).etup x < (sr2lagLab φ π v₀ j₀).nT ∧
        (sr2lagLab φ π v₀ j₀).erow x <
          (sr2lagLab φ π v₀ j₀).cR ((sr2lagLab φ π v₀ j₀).etup x) ∧
        (sr2lagLab φ π v₀ j₀).ename x <
          (sr2lagLab φ π v₀ j₀).cJ ((sr2lagLab φ π v₀ j₀).etup x) ∧
        (sr2lagLab φ π v₀ j₀).vOf ((sr2lagLab φ π v₀ j₀).etup x)
          ((sr2lagLab φ π v₀ j₀).erow x) = x.2.2.1 ∧
        (sr2lagLab φ π v₀ j₀).jOf ((sr2lagLab φ π v₀ j₀).etup x)
          ((sr2lagLab φ π v₀ j₀).ename x) = x.2.1) ∧
      (sr2lagLab φ π v₀ j₀).rp ((sr2lagLab φ π v₀ j₀).etup x) (x.1, x.2.1) = some x.2.2.2 := by
    intro x hx
    obtain ⟨hne, hus, hovs, hut, hovt, hF, hO⟩ := sr2lal_edge φ H hx
    obtain ⟨v', j, v, a⟩ := x
    simp only at hne hus hovs hut hovt hF hO ⊢
    set τ := sr2lagTbOfPair φ v'.val (π j).val v.val a.val with hτ
    have hne' : (v'.val, (π j).val) ≠ (v.val, a.val) := by
      intro h; apply hne
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨Fin.ext h.1, Fin.ext h.2⟩
    have hok := sr2lal_tbOK φ hne' hus hovs hut hovt hF hO
    obtain ⟨hcode, hclt⟩ := sr2lal_tbOfPair_code φ v'.val (π j).val v.val a.val
    have hz : sr2lagZOf φ τ v.val < 2 ^ sr2lagSig φ τ := by
      unfold sr2lagZOf sr2lagSig; exact sr2lalb_bits_lt _ _
    have hmem : (sr2lagTbCode lay τ, sr2lagZOf φ τ v.val) ∈ sr2lagTups φ :=
      sr2lal_mem_tups φ hclt (by rw [hcode]; exact hok) (by rw [hcode]; exact hz)
    obtain ⟨hlt, hTb, hZ⟩ := sr2lal_tups_get φ hmem
    rw [hcode] at hTb
    have hetup : (sr2lagLab φ π v₀ j₀).etup (v', j, v, a) =
        (sr2lagTups φ).idxOf (sr2lagTbCode lay τ, sr2lagZOf φ τ v.val) := rfl
    set idx := (sr2lagTups φ).idxOf (sr2lagTbCode lay τ, sr2lagZOf φ τ v.val) with hidx
    have hCom : sr2lagComOf φ τ v.val < 2 ^ ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length) := by
      unfold sr2lagComOf; exact sr2lalb_bits_lt _ _
    have hNc : sr2lagNcOf φ τ (π j).val <
        2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) := by
      unfold sr2lagNcOf; exact sr2lalb_bits_lt _ _
    have hUT := sr2lalb_UT_lt lay v.val
    have hOvT := sr2lalb_OvT_lt lay v.isLt
    have hUS := sr2lalb_US_lt lay (π j).val
    have hOvS := sr2lalb_OvS_lt lay (π j).isLt
    have hinvS := sr2lal_mix2_lt hUS hOvS
    have hslot : j.val / nP < numJ / nP + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)
    have herow : (sr2lagLab φ π v₀ j₀).erow (v', j, v, a) =
        (sr2lagUT lay v.val * sr2lagNOvT lay numR + sr2lagOvT lay v.val) *
          2 ^ ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length) + sr2lagComOf φ τ v.val := rfl
    have hename : (sr2lagLab φ π v₀ j₀).ename (v', j, v, a) =
        (j.val / nP * (2 ^ lay.US * sr2lagNOvS lay nP) +
          (sr2lagUS lay (π j).val * sr2lagNOvS lay nP + sr2lagOvS lay (π j).val)) *
            2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) + sr2lagNcOf φ τ (π j).val := rfl
    rw [hetup, herow, hename]
    refine ⟨⟨hlt, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show _ < 2 ^ lay.UT * sr2lagNOvT lay numR *
        2 ^ ((sr2lagCmF φ (sr2lagTbAt φ idx)).length + (sr2lagCmO φ (sr2lagTbAt φ idx)).length)
      rw [hTb]
      exact sr2lal_mix_lt hUT hOvT hCom
    · show _ < (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
        2 ^ ((sr2lagNcF φ (sr2lagTbAt φ idx)).length + (sr2lagNcO φ (sr2lagTbAt φ idx)).length)
      rw [hTb]
      exact sr2lal_mix_lt hslot hinvS hNc
    · simp only [sr2lagLab]
      rw [hTb, hZ, (sr2lal_divmod hCom).1, (sr2lal_divmod hCom).2, (sr2lal_divmod hOvT).1,
        (sr2lal_divmod hOvT).2, sr2lal_rowOf φ τ v.val rfl, dif_pos v.isLt]
    · simp only [sr2lagLab]
      rw [hTb, hZ, (sr2lal_divmod hNc).1, (sr2lal_divmod hNc).2, (sr2lal_divmod hinvS).1,
        (sr2lal_divmod hinvS).2, (sr2lal_divmod hOvS).1, (sr2lal_divmod hOvS).2,
        sr2lal_poolOf φ τ v.val (π j).val rfl (fun m hm => sr2lal_crossF φ τ hF hm)
          (fun m hm => sr2lal_crossO φ τ hO hm)]
      exact sr2lal_find π hdec j j₀
    · simp only [sr2lagLab]
      rw [hTb, sr2lal_recvPool φ τ rfl hus hovs hF hO, dif_pos a.isLt]
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

end Main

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
# W16(a) affine kind RAM, wTups: rows and pools of a tuple by descriptors (`ModSr2LayAffineKindRamTuRow`)

Prefix `sr2lake3`. The decoders `sr2lagRowOf`, `sr2lagPoolOf` of the affine labelling
(ModSr2LayAffineKindGeoLab) in the form a RAM loop computes: one pass over the field bits with a
per-base-tuple **descriptor** (is the bit a crossing bit, and its index into `z` or into the
common / non-crossing word).

* Row bits `k < OT + FT` (omitted targets `k < OT` first, then fixed targets `k − OT`):
  `sr2lake3TC` (crossing?), `sr2lake3TI` (index), `sr2lake3TB z com k` (the bit).
  **`sr2lake3_rowOf`**: `RowOf z ut ovT com = ut + 2^UT · Bits (OT+FT) (TB z com) +
  2^(UT+OT+FT) · (ovT · labT + ltR)`.
* Pool bits `k < OS + FS`: `sr2lake3SC`, `sr2lake3SI`, `sr2lake3SB`, **`sr2lake3_poolOf`**.
* `sr2lake3_bits_add`: `Bits (a + b) g = Bits a g + 2^a · Bits b (g (a + ·))`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lake3_bits_add (a b : ℕ) (g : ℕ → Bool) :
    sr2lagBits (a + b) g = sr2lagBits a g + 2 ^ a * sr2lagBits b (fun k => g (a + k)) := by
  induction b with
  | zero => simp [sr2lagBits]
  | succ b ih =>
    rw [← Nat.add_assoc, sr2lalb_bits_succ, ih, sr2lalb_bits_succ (n := b)]
    split_ifs <;> ring

section Desc

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb)

/-! ## 1. Row descriptors -/

/-- Row bit `k` (omitted targets first): a crossing bit? -/
def sr2lake3TC (k : ℕ) : Bool :=
  if k < lay.OT then decide (k ∈ sr2lagCrO φ τ) else decide (k - lay.OT ∈ sr2lagCrF φ τ)

/-- Row bit `k`: its index into `z` (crossing) or into the common word. -/
def sr2lake3TI (k : ℕ) : ℕ :=
  if k < lay.OT then
    (if k ∈ sr2lagCrO φ τ then (sr2lagCrF φ τ).length + (sr2lagCrO φ τ).idxOf k
      else (sr2lagCmF φ τ).length + (sr2lagCmO φ τ).idxOf k)
  else
    (if k - lay.OT ∈ sr2lagCrF φ τ then (sr2lagCrF φ τ).idxOf (k - lay.OT)
      else (sr2lagCmF φ τ).idxOf (k - lay.OT))

/-- Row bit `k` of the receiver row with crossing values `z` and common values `com`. -/
def sr2lake3TB (z com k : ℕ) : Bool :=
  (if sr2lake3TC φ τ k then z else com).testBit (sr2lake3TI φ τ k)

/-- **The receiver row by descriptors.** -/
theorem sr2lake3_rowOf (z ut ovT com : ℕ) :
    sr2lagRowOf φ τ z ut ovT com = ut + 2 ^ lay.UT * sr2lagBits (lay.OT + lay.FT)
      (sr2lake3TB φ τ z com) + 2 ^ (lay.UT + lay.OT + lay.FT) * (ovT * lay.labT + τ.ltR) := by
  rw [sr2lake3_bits_add]
  have hO : sr2lagBits lay.OT (sr2lake3TB φ τ z com) = sr2lagBits lay.OT (fun k =>
      if k ∈ sr2lagCrO φ τ then z.testBit ((sr2lagCrF φ τ).length + (sr2lagCrO φ τ).idxOf k)
      else com.testBit ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).idxOf k)) := by
    refine sr2lalb_bits_congr fun k hk => ?_
    unfold sr2lake3TB sr2lake3TC sr2lake3TI
    simp only [if_pos hk]
    by_cases h : k ∈ sr2lagCrO φ τ <;> simp [h]
  have hF : sr2lagBits lay.FT (fun k => sr2lake3TB φ τ z com (lay.OT + k)) =
      sr2lagBits lay.FT (fun k =>
      if k ∈ sr2lagCrF φ τ then z.testBit ((sr2lagCrF φ τ).idxOf k)
      else com.testBit ((sr2lagCmF φ τ).idxOf k)) := by
    refine sr2lalb_bits_congr fun k hk => ?_
    unfold sr2lake3TB sr2lake3TC sr2lake3TI
    simp only [show ¬ lay.OT + k < lay.OT by omega, if_false, Nat.add_sub_cancel_left]
    by_cases h : k ∈ sr2lagCrF φ τ <;> simp [h]
  rw [hO, hF]
  unfold sr2lagRowOf sr2lagAsmT
  simp only [pow_add]
  ring

/-! ## 2. Pool descriptors -/

/-- Pool bit `k` (omitted sources first): a crossing (donor-read) bit? -/
def sr2lake3SC (k : ℕ) : Bool :=
  if k < lay.OS then decide (k ∈ sr2lagDCrO φ τ) else decide (k - lay.OS ∈ sr2lagDCrF φ τ)

/-- Pool bit `k`: its index into `z` (crossing) or into the non-crossing word. -/
def sr2lake3SI (k : ℕ) : ℕ :=
  if k < lay.OS then
    (if k ∈ sr2lagDCrO φ τ then (sr2lagDCrF φ τ).length + (sr2lagDCrO φ τ).idxOf k
      else (sr2lagNcF φ τ).length + (sr2lagNcO φ τ).idxOf k)
  else
    (if k - lay.OS ∈ sr2lagDCrF φ τ then (sr2lagDCrF φ τ).idxOf (k - lay.OS)
      else (sr2lagNcF φ τ).idxOf (k - lay.OS))

/-- Pool bit `k` of the donor pool with crossing values `z` and non-crossing values `nc`. -/
def sr2lake3SB (z nc k : ℕ) : Bool :=
  (if sr2lake3SC φ τ k then z else nc).testBit (sr2lake3SI φ τ k)

/-- **The donor pool by descriptors.** -/
theorem sr2lake3_poolOf (z us ovS nc : ℕ) :
    sr2lagPoolOf φ τ z us ovS nc = us + 2 ^ lay.US * sr2lagBits (lay.OS + lay.FS)
      (sr2lake3SB φ τ z nc) + 2 ^ (lay.US + lay.OS + lay.FS) * (ovS * lay.labS + τ.lsD) := by
  rw [sr2lake3_bits_add]
  have hO : sr2lagBits lay.OS (sr2lake3SB φ τ z nc) = sr2lagBits lay.OS (fun k =>
      if k ∈ sr2lagDCrO φ τ then z.testBit ((sr2lagDCrF φ τ).length + (sr2lagDCrO φ τ).idxOf k)
      else nc.testBit ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).idxOf k)) := by
    refine sr2lalb_bits_congr fun k hk => ?_
    unfold sr2lake3SB sr2lake3SC sr2lake3SI
    simp only [if_pos hk]
    by_cases h : k ∈ sr2lagDCrO φ τ <;> simp [h]
  have hF : sr2lagBits lay.FS (fun k => sr2lake3SB φ τ z nc (lay.OS + k)) =
      sr2lagBits lay.FS (fun k =>
      if k ∈ sr2lagDCrF φ τ then z.testBit ((sr2lagDCrF φ τ).idxOf k)
      else nc.testBit ((sr2lagNcF φ τ).idxOf k)) := by
    refine sr2lalb_bits_congr fun k hk => ?_
    unfold sr2lake3SB sr2lake3SC sr2lake3SI
    simp only [show ¬ lay.OS + k < lay.OS by omega, if_false, Nat.add_sub_cancel_left]
    by_cases h : k ∈ sr2lagDCrF φ τ <;> simp [h]
  rw [hO, hF]
  unfold sr2lagPoolOf sr2lagAsmS
  simp only [pow_add]
  ring

end Desc

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wTups: the name decoder `jOf` as a table (`ModSr2LayAffineKindRamTuInv`)

Prefix `sr2lake3`. The labelling's donor name `jOf τ j'` (ModSr2LayAffineKindGeoLab) is
`find? (π j = a' ∧ j / nP = slot)` over `finRange numJ`, defaulting to `j₀ = ⟨0, _⟩` in the
geometry map. A RAM gets it from one table: `INV[s · nP + a] = (least j with π j = a,
j / nP = s) + 1`, or `0` if there is none. An ascending pass over `j < numJ` builds it: step `j`
touches only the cell of `(j / nP, π j)`, and fills it if it is empty.

* `sr2lake3InvM π m s a`: the cell `(s, a)` after the names `j < m`;
* `sr2lake3_invM_succ`: one step: the cell is filled with `m + 1` iff it was empty and
  `(s, a) = (m / nP, π m)`;
* **`sr2lake3_jOf_inv`**: `((finRange numJ).find? p).getD ⟨0, h⟩).val = INV − 1` (with `INV − 1 = 0`
  for an empty cell), `INV = sr2lake3InvM π numJ s a`.
-/

namespace APSPResearch.Modular.SharedRows

variable {numJ nP : ℕ} (π : Fin numJ → Fin nP)

/-- The decoder predicate on numbers (`false` beyond `numJ`). -/
def sr2lake3Q (s a j : ℕ) : Bool :=
  if h : j < numJ then decide ((π ⟨j, h⟩).val = a ∧ j / nP = s) else false

/-- The cell `(s, a)` after the names `j < m`: `1 +` the least such name, or `0`. -/
def sr2lake3InvM (m s a : ℕ) : ℕ := ((List.range m).find? (sr2lake3Q π s a)).elim 0 (· + 1)




/-- The predicate on `Fin numJ` agrees with the one on numbers. -/
theorem sr2lake3_find_map (s a : ℕ) :
    ((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).map
        (fun j => j.val) = (List.range numJ).find? (sr2lake3Q π s a) := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map]
  congr 2
  funext j
  simp [sr2lake3Q, j.isLt]

/-- **The decoder from the table.** -/
theorem sr2lake3_jOf_inv (s a : ℕ) (h0 : 0 < numJ) :
    (((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).getD
        ⟨0, h0⟩).val = sr2lake3InvM π numJ s a - 1 := by
  have e := sr2lake3_find_map π s a
  unfold sr2lake3InvM
  rw [← e]
  cases (List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s) <;> simp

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
# Shared-rows 2.8532298: kind RAM library, groups of a sorted key sequence
(`ModSr2LayKindRamLibTupsGrp`)

Prefix `sr2lkrt`. Pure counting facts about a key sequence `z : ℕ → ℤ` that is monotone on
`[0, m)` (the keys `slot·W + key` of the sorted records):
* `sr2lkrtD z i` the distinct keys of the first `i` records; a *start* (`i = 0` or a new key) is
  exactly an index whose key is not in `sr2lkrtD z i` (`sr2lkrt_start_iff`), and the number of
  starts before `i` is `#(sr2lkrtD z i)` (`sr2lkrt_cnt_eq`);
* the groups: `sr2lkrtZl z m g` the `g`-th distinct key (increasing, `sr2lkrt_zl_lt`); the start
  of key `u` has `#{u' < u}` starts before it (`sr2lkrt_rank_start`), and the records of group
  `g` are the indices in `[#{z < zl g}, #{z ≤ zl g})` (`sr2lkrt_lt_iff_cnt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Distinct keys of the first `i` records. -/
def sr2lkrtD (z : ℕ → ℤ) (i : ℕ) : Finset ℤ := (range i).image z

/-- Indices `j < m` with key below `u`. -/
def sr2lkrtLtCnt (z : ℕ → ℤ) (m : ℕ) (u : ℤ) : ℕ := ((range m).filter fun j => z j < u).card

/-- Indices `j < m` with key at most `u`. -/
def sr2lkrtLeCnt (z : ℕ → ℤ) (m : ℕ) (u : ℤ) : ℕ := ((range m).filter fun j => z j ≤ u).card

/-- The `g`-th distinct key. -/
def sr2lkrtZl (z : ℕ → ℤ) (m g : ℕ) : ℤ := ((sr2lkrtD z m).sort (· ≤ ·)).getD g 0

section

variable {z : ℕ → ℤ} {m : ℕ}

/-- Monotone on `[0, m)`. -/
def Sr2lkrtMono (z : ℕ → ℤ) (m : ℕ) : Prop := ∀ i j, i ≤ j → j < m → z i ≤ z j

theorem sr2lkrt_D_succ (z : ℕ → ℤ) (i : ℕ) : sr2lkrtD z (i + 1) = insert (z i) (sr2lkrtD z i) := by
  simp [sr2lkrtD, range_add_one, image_insert]

theorem sr2lkrt_mem_D {z : ℕ → ℤ} {i : ℕ} {u : ℤ} : u ∈ sr2lkrtD z i ↔ ∃ j < i, z j = u := by
  simp [sr2lkrtD]

/-- A start is an index with a new key. -/
theorem sr2lkrt_start_iff (hz : Sr2lkrtMono z m) {i : ℕ} (hi : i < m) :
    (i = 0 ∨ z (i - 1) ≠ z i) ↔ z i ∉ sr2lkrtD z i := by
  rw [sr2lkrt_mem_D]
  constructor
  · rintro (rfl | h) ⟨j, hj, hji⟩
    · omega
    · have h1 := hz j (i - 1) (by omega) (by omega)
      have h2 := hz (i - 1) i (by omega) hi
      exact h (le_antisymm h2 (hji ▸ h1))
  · intro h
    by_contra hc
    push_neg at hc
    exact h ⟨i - 1, by omega, hc.2⟩

/-- Count of the indices `j < i` satisfying a predicate. -/
def sr2lkrtCnt (st : ℕ → Prop) [DecidablePred st] (i : ℕ) : ℕ := ((range i).filter st).card

theorem sr2lkrtCnt_succ (st : ℕ → Prop) [DecidablePred st] (i : ℕ) :
    sr2lkrtCnt st (i + 1) = sr2lkrtCnt st i + if st i then 1 else 0 := by
  unfold sr2lkrtCnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The number of starts before `i` is the number of distinct keys before `i`. -/
theorem sr2lkrt_cnt_eq (hz : Sr2lkrtMono z m) (st : ℕ → Prop) [DecidablePred st]
    (hst : ∀ i < m, st i ↔ (i = 0 ∨ z (i - 1) ≠ z i)) :
    ∀ i ≤ m, sr2lkrtCnt st i = (sr2lkrtD z i).card := by
  intro i
  induction i with
  | zero => intro; simp [sr2lkrtCnt, sr2lkrtD]
  | succ i ih =>
    intro hi
    rw [sr2lkrtCnt_succ, ih (by omega), sr2lkrt_D_succ]
    by_cases h : st i
    · rw [if_pos h, card_insert_of_notMem ((sr2lkrt_start_iff hz (by omega)).1 ((hst i (by omega)).1 h))]
    · rw [if_neg h, insert_eq_of_mem]
      · rfl
      · by_contra hc
        exact h ((hst i (by omega)).2 ((sr2lkrt_start_iff hz (by omega)).2 hc))

/-- At a start, the earlier distinct keys are the keys below. -/
theorem sr2lkrt_D_start (hz : Sr2lkrtMono z m) {i : ℕ} (hi : i < m)
    (hs : z i ∉ sr2lkrtD z i) : sr2lkrtD z i = (sr2lkrtD z m).filter (· < z i) := by
  ext u
  simp only [mem_filter, sr2lkrt_mem_D]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, by omega, rfl⟩, lt_of_le_of_ne (hz j i (by omega) hi) fun h => hs ?_⟩
    exact sr2lkrt_mem_D.2 ⟨j, hj, h⟩
  · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
    refine ⟨j, ?_, rfl⟩
    by_contra hc
    exact absurd (hz i j (by omega) hj) (not_le.2 hlt)

/-- **Boundary**: the indices with key below `u` are an initial segment. -/
theorem sr2lkrt_lt_iff_cnt (hz : Sr2lkrtMono z m) (u : ℤ) {j : ℕ} (hj : j < m) :
    z j < u ↔ j < sr2lkrtLtCnt z m u := by
  have key : (range m).filter (fun j => z j < u) = range (sr2lkrtLtCnt z m u) := by
    set S := (range m).filter fun j => z j < u
    have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      simp only [S, mem_filter, mem_range] at hb ⊢
      exact ⟨by omega, lt_of_le_of_lt (hz a b hab hb.1) hb.2⟩
    have : ∀ a, a ∈ S ↔ a < S.card := by
      intro a
      constructor
      · intro ha
        have hsub : range (a + 1) ⊆ S := fun b hb => hdown b a (by simp at hb; omega) ha
        have := card_le_card hsub
        simp at this; omega
      · intro ha
        by_contra hc
        have hsub : S ⊆ range a := by
          intro b hb
          simp only [mem_range]
          by_contra hb'
          exact hc (hdown a b (by omega) hb)
        have := card_le_card hsub
        simp at this; omega
    ext a; rw [this a]; simp [sr2lkrtLtCnt, S]
  have h := congrArg (j ∈ ·) key
  simp only [mem_filter, mem_range, eq_iff_iff] at h
  constructor
  · intro hl; exact h.1 ⟨hj, hl⟩
  · intro hl; exact (h.2 hl).2

theorem sr2lkrt_le_iff_cnt (hz : Sr2lkrtMono z m) (u : ℤ) {j : ℕ} (hj : j < m) :
    z j ≤ u ↔ j < sr2lkrtLeCnt z m u := by
  have e : sr2lkrtLeCnt z m u = sr2lkrtLtCnt z m (u + 1) := by
    unfold sr2lkrtLeCnt sr2lkrtLtCnt
    congr 1; ext a; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e, ← sr2lkrt_lt_iff_cnt hz (u + 1) hj]
  omega

/-! ## Groups -/

theorem sr2lkrt_zl_len (z : ℕ → ℤ) (m : ℕ) :
    ((sr2lkrtD z m).sort (· ≤ ·)).length = (sr2lkrtD z m).card := Finset.length_sort _

theorem sr2lkrt_zl_lt {g g' : ℕ} (h : g < g') (hg' : g' < (sr2lkrtD z m).card) :
    sr2lkrtZl z m g < sr2lkrtZl z m g' := by
  have hs := (Finset.sortedLT_sort (sr2lkrtD z m)).strictMono_get
  have l := sr2lkrt_zl_len z m
  unfold sr2lkrtZl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  exact hs (a := ⟨g, by omega⟩) (b := ⟨g', by omega⟩) h

theorem sr2lkrt_zl_mem {g : ℕ} (hg : g < (sr2lkrtD z m).card) : sr2lkrtZl z m g ∈ sr2lkrtD z m := by
  have l := sr2lkrt_zl_len z m
  unfold sr2lkrtZl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)

theorem sr2lkrt_zl_surj {u : ℤ} (hu : u ∈ sr2lkrtD z m) :
    ∃ g < (sr2lkrtD z m).card, sr2lkrtZl z m g = u := by
  have l := sr2lkrt_zl_len z m
  obtain ⟨g, hg, e⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hu)
  refine ⟨g, by omega, ?_⟩
  unfold sr2lkrtZl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some, e]

/-- The rank of the `g`-th key is `g`. -/
theorem sr2lkrt_rank_zl {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    ((sr2lkrtD z m).filter (· < sr2lkrtZl z m g)).card = g := by
  have : (sr2lkrtD z m).filter (· < sr2lkrtZl z m g) = (range g).image (sr2lkrtZl z m) := by
    ext u
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hu, hlt⟩
      obtain ⟨g', hg', rfl⟩ := sr2lkrt_zl_surj hu
      refine ⟨g', ?_, rfl⟩
      by_contra hc
      rcases Nat.lt_or_ge g g' with h | h
      · exact absurd (sr2lkrt_zl_lt h hg') (not_lt.2 hlt.le)
      · have : g' = g := by omega
        subst this; exact lt_irrefl _ hlt
    · rintro ⟨g', hg', rfl⟩
      exact ⟨sr2lkrt_zl_mem (by omega), sr2lkrt_zl_lt hg' hg⟩
  rw [this, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd hab (ne_of_lt (sr2lkrt_zl_lt h (by omega)))
  · exact absurd hab (ne_of_gt (sr2lkrt_zl_lt h (by omega)))

/-- The first occurrence of a key is a start. -/
theorem sr2lkrt_first {u : ℤ} (hu : u ∈ sr2lkrtD z m) :
    ∃ i < m, z i = u ∧ z i ∉ sr2lkrtD z i := by
  classical
  have hex : ∃ i, i < m ∧ z i = u := by
    obtain ⟨i, hi, e⟩ := sr2lkrt_mem_D.1 hu; exact ⟨i, hi, e⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun h => ?_⟩
  obtain ⟨j, hj, e⟩ := sr2lkrt_mem_D.1 h
  exact Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, e.trans (Nat.find_spec hex).2⟩

theorem sr2lkrt_zl_injOn : Set.InjOn (sr2lkrtZl z m) (range (sr2lkrtD z m).card) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd hab (ne_of_lt (sr2lkrt_zl_lt h (by omega)))
  · exact absurd hab (ne_of_gt (sr2lkrt_zl_lt h (by omega)))

theorem sr2lkrt_zl_mono : Sr2lkrtMono (sr2lkrtZl z m) (sr2lkrtD z m).card := by
  intro a b hab hb
  rcases Nat.lt_or_eq_of_le hab with h | rfl
  · exact (sr2lkrt_zl_lt h hb).le
  · exact le_rfl

/-- Distinct keys below `t` counted through the groups. -/
theorem sr2lkrt_D_filter_card (t : ℤ) :
    ((sr2lkrtD z m).filter (· < t)).card = sr2lkrtLtCnt (sr2lkrtZl z m) (sr2lkrtD z m).card t := by
  unfold sr2lkrtLtCnt
  rw [← card_image_of_injOn (f := sr2lkrtZl z m) (s := (range (sr2lkrtD z m).card).filter
    fun g => sr2lkrtZl z m g < t)]
  · congr 1
    ext u
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hu, hlt⟩
      obtain ⟨g, hg, rfl⟩ := sr2lkrt_zl_surj hu
      exact ⟨g, ⟨hg, hlt⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hlt⟩, rfl⟩
      exact ⟨sr2lkrt_zl_mem hg, hlt⟩
  · intro a ha b hb hab
    exact sr2lkrt_zl_injOn (by simp at ha; simp [ha.1]) (by simp at hb; simp [hb.1]) hab

/-- Starts biject with distinct keys. -/
theorem sr2lkrt_start_card (hz : Sr2lkrtMono z m) (st : ℕ → Prop) [DecidablePred st]
    (hst : ∀ i < m, st i ↔ (i = 0 ∨ z (i - 1) ≠ z i)) (Q : ℤ → Prop) [DecidablePred Q] :
    ((range m).filter fun i => st i ∧ Q (z i)).card = ((sr2lkrtD z m).filter Q).card := by
  rw [← card_image_of_injOn (f := z)]
  · congr 1
    ext u
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, -, hq⟩, rfl⟩
      exact ⟨sr2lkrt_mem_D.2 ⟨i, hi, rfl⟩, hq⟩
    · rintro ⟨hu, hq⟩
      obtain ⟨i, hi, rfl, hs⟩ := sr2lkrt_first hu
      exact ⟨i, ⟨hi, (hst i hi).2 ((sr2lkrt_start_iff hz hi).2 hs), hq⟩, rfl⟩
  · intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
    have sa := (sr2lkrt_start_iff hz ha.1).1 ((hst a ha.1).1 ha.2.1)
    have sb := (sr2lkrt_start_iff hz hb.1).1 ((hst b hb.1).1 hb.2.1)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact sb (sr2lkrt_mem_D.2 ⟨a, h, hab⟩)
    · exact sa (sr2lkrt_mem_D.2 ⟨b, h, hab.symm⟩)

/-- **The groups of the pass.** If the pass stores, at every start `i`, the value `kf i` and
the index `i` at position `#starts before i`, and `m` after the last group, then group `g` holds
the key of the first record with key `zl g`, starts at `#{z < zl g}` and ends at `#{z ≤ zl g}`. -/
theorem sr2lkrt_groups (hz : Sr2lkrtMono z m) (st : ℕ → Prop) [DecidablePred st]
    (hst : ∀ i < m, st i ↔ (i = 0 ∨ z (i - 1) ≠ z i)) (kf : ℕ → ℤ) (K GO : ℕ → ℤ)
    (hK : ∀ i < m, st i → K (sr2lkrtCnt st i) = kf i ∧ GO (sr2lkrtCnt st i) = i)
    (hGm : GO (sr2lkrtCnt st m) = m) :
    sr2lkrtCnt st m = (sr2lkrtD z m).card ∧
    ∀ g < (sr2lkrtD z m).card, (∃ i < m, z i = sr2lkrtZl z m g ∧ K g = kf i) ∧
      GO g = sr2lkrtLtCnt z m (sr2lkrtZl z m g) ∧
      GO (g + 1) = sr2lkrtLeCnt z m (sr2lkrtZl z m g) := by
  have hc := sr2lkrt_cnt_eq hz st hst
  refine ⟨hc m le_rfl, ?_⟩
  -- the start of group `g`
  have hstart : ∀ g < (sr2lkrtD z m).card, ∃ i < m, z i = sr2lkrtZl z m g ∧
      sr2lkrtCnt st i = g ∧ st i ∧ i = sr2lkrtLtCnt z m (sr2lkrtZl z m g) := by
    intro g hg
    obtain ⟨i, hi, hzi, hs⟩ := sr2lkrt_first (sr2lkrt_zl_mem hg)
    refine ⟨i, hi, hzi, ?_, (hst i hi).2 ((sr2lkrt_start_iff hz hi).2 hs), ?_⟩
    · rw [hc i hi.le, sr2lkrt_D_start hz hi hs, hzi, sr2lkrt_rank_zl hg]
    · have hDi := sr2lkrt_D_start hz hi hs
      unfold sr2lkrtLtCnt
      rw [← hzi]
      have : (range m).filter (fun j => z j < z i) = range i := by
        ext j
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨hj, hlt⟩
          by_contra hc'
          exact absurd (hz i j (by omega) hj) (not_le.2 hlt)
        · intro hj
          refine ⟨by omega, ?_⟩
          have : z j ∈ sr2lkrtD z i := sr2lkrt_mem_D.2 ⟨j, hj, rfl⟩
          rw [hDi] at this
          exact (mem_filter.1 this).2
      rw [this, card_range]
  intro g hg
  obtain ⟨i, hi, hzi, hci, hsi, hiL⟩ := hstart g hg
  obtain ⟨hKi, hGi⟩ := hK i hi hsi
  rw [hci] at hKi hGi
  refine ⟨⟨i, hi, hzi, hKi⟩, by rw [hGi, ← hiL], ?_⟩
  rcases Nat.lt_or_ge (g + 1) (sr2lkrtD z m).card with h | h
  · obtain ⟨i', hi', hzi', hci', hsi', hiL'⟩ := hstart (g + 1) h
    obtain ⟨-, hGi'⟩ := hK i' hi' hsi'
    rw [hci'] at hGi'
    rw [hGi', hiL']
    unfold sr2lkrtLtCnt sr2lkrtLeCnt
    congr 2
    ext j
    simp only [mem_filter, mem_range, and_congr_right_iff]
    intro hj
    obtain ⟨g', hg', hg'e⟩ := sr2lkrt_zl_surj (z := z) (m := m) (sr2lkrt_mem_D.2 ⟨j, hj, rfl⟩)
    rw [← hg'e]
    constructor
    · intro hlt
      rcases Nat.lt_or_ge g' (g + 1) with h1 | h1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h2 | rfl
        · exact (sr2lkrt_zl_lt h2 hg).le
        · exact le_rfl
      · rcases Nat.lt_or_eq_of_le h1 with h2 | rfl
        · exact absurd (sr2lkrt_zl_lt h2 hg') (not_lt.2 hlt.le)
        · exact absurd hlt (lt_irrefl _)
    · intro hle
      by_contra hc'
      push_neg at hc'
      have := sr2lkrt_zl_lt (Nat.lt_succ_self g) h
      linarith
  · have hgG : g + 1 = (sr2lkrtD z m).card := by omega
    rw [hgG, ← hc m le_rfl, hGm]
    unfold sr2lkrtLeCnt
    have : (range m).filter (fun j => z j ≤ sr2lkrtZl z m g) = range m := by
      ext j
      simp only [mem_filter, mem_range, and_iff_left_iff_imp]
      intro hj
      obtain ⟨g', hg', hg'e⟩ := sr2lkrt_zl_surj (z := z) (m := m) (sr2lkrt_mem_D.2 ⟨j, hj, rfl⟩)
      rw [← hg'e]
      rcases Nat.lt_or_eq_of_le (show g' ≤ g by omega) with h1 | rfl
      · exact (sr2lkrt_zl_lt h1 hg).le
      · exact le_rfl
    rw [this, card_range]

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


/-!
# Nested kind RAM, edge writer: the scan of the sorted records (`ModSr2LayNestedKindRamEdScan`)

Prefix `sr2lnkrtEdSc`. Phase B1 of the edge writer (plan in ModSr2LayNestedKindRamEd). The input is
`m` sorted 8-word records `rec q = [key, b, λ, κ, v', j, v, a]` at `REC`. The block program
`sr2lnkrtEdScP` (block of 15 cells, args `[m, REC, EDG, GS, PB]`) does, for every record `i`:
* a start (`i = 0` or a new key): `GS[g] := i`, `g := g + 1`;
* the edge entry `(v', j, v, a, g − 1)` at `EDG + 1 + 5 i`.
At the end it sets `mem[EDG] := m`; the group count is in cell `6`.

Block cells: `0 m, 1 REC, 2 EDG, 3 GS, 4 PB, 5 i, 6 g, 7 prev, 8 addr, 9 cur, 10 val, 11 e,
12 zero, 13 one, 14 tmp`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 1. The program -/

/-- A start: `GS[g] := i`, `g := g + 1`. -/
def sr2lnkrtEdScSt : Sr2lnkreiP :=
  seqL [.ins (.add 14 3 6), .st 14 5, .ins (.addc 6 6 1)]

/-- Copy record word `4 + f` to edge word `f`. -/
def sr2lnkrtEdScCp (f : ℕ) : Sr2lnkreiP :=
  seqL [.ins (.addc 10 8 (4 + f)), .ld 10 10, .ins (.addc 14 11 f), .st 14 10]

/-- One record. -/
def sr2lnkrtEdScBody : Sr2lnkreiP :=
  seqL [.ins (.mulc 8 5 8), .ins (.add 8 8 1), .ld 9 8,
    .ieq 5 12 sr2lnkrtEdScSt (.ieq 9 7 .skip sr2lnkrtEdScSt),
    .ins (.addc 7 9 0),
    .ins (.mulc 11 5 5), .ins (.add 11 11 2), .ins (.addc 11 11 1),
    sr2lnkrtEdScCp 0, sr2lnkrtEdScCp 1, sr2lnkrtEdScCp 2, sr2lnkrtEdScCp 3,
    .sub 10 6 13, .ins (.addc 14 11 4), .st 14 10]

/-- **The scan program.** -/
def sr2lnkrtEdScP : Sr2lnkreiP :=
  seqL [.ins (.cst 6 0), .ins (.cst 7 0), .ins (.cst 12 0), .ins (.cst 13 1),
    .loop 5 0 sr2lnkrtEdScBody, .st 2 0]

theorem sr2lnkrtEdSc_wf : sr2lnkrtEdScP.Wf 15 := by
  simp [sr2lnkrtEdScP, sr2lnkrtEdScBody, sr2lnkrtEdScSt, sr2lnkrtEdScCp, seqL, Wf, wr,
    Sr2lkriIns.offs, Sr2lkriIns.o]

/-! ## 1b. Views: block cells and outside memory -/

/-- A memory seen as block cells `bc` (`x < D`) and outside memory `out`. -/
def Sr2lnkrtEdVw (PB D : ℕ) (μ : ℕ → ℤ) (bc out : ℕ → ℤ) : Prop :=
  (∀ x < D, μ (PB + x) = bc x) ∧ ∀ a, a < PB ∨ PB + D ≤ a → μ a = out a

theorem sr2lnkrtEdVw_val {PB : ℕ} {μ bc : ℕ → ℤ} (i : Sr2lkriIns)
    (h : ∀ x ∈ i.offs, μ (PB + x) = bc x) : i.val (sr2lkriG PB μ) = i.val bc := by
  cases i <;> simp_all [Sr2lkriIns.val, Sr2lkriIns.offs, sr2lkriG]

theorem sr2lnkrtEdVw_ok {PB : ℕ} {μ bc : ℕ → ℤ} (W : ℤ) (i : Sr2lkriIns)
    (h : ∀ x ∈ i.offs, μ (PB + x) = bc x) : i.Ok W (sr2lkriG PB μ) ↔ i.Ok W bc := by
  cases i <;> simp_all [Sr2lkriIns.Ok, Sr2lkriIns.offs, sr2lkriG]

section Vw

variable {PB D : ℕ} {μ bc out : ℕ → ℤ}

theorem sr2lnkrtEdVw_offs (h : Sr2lnkrtEdVw PB D μ bc out) {i : Sr2lkriIns}
    (hw : ∀ x ∈ i.offs, x < D) : ∀ x ∈ i.offs, μ (PB + x) = bc x :=
  fun x hx => h.1 x (hw x hx)

theorem sr2lnkrtEdVw_ins (h : Sr2lnkrtEdVw PB D μ bc out) {i : Sr2lkriIns}
    (hw : ∀ x ∈ i.offs, x < D) :
    Sr2lnkrtEdVw PB D (sr2lnkreiRun PB (.ins i) μ) (Function.update bc i.o (i.val bc)) out := by
  have ho : i.o ∈ i.offs := by cases i <;> simp [Sr2lkriIns.o, Sr2lkriIns.offs]
  have ho' := hw _ ho
  rw [sr2lnkreiRun, sr2lkriStep, sr2lnkrtEdVw_val i (sr2lnkrtEdVw_offs h hw)]
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · by_cases e : x = i.o
    · subst e; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne e, h.1 x hx]
  · rw [Function.update_of_ne (by omega), h.2 a ha]

theorem sr2lnkrtEdVw_sub (h : Sr2lnkrtEdVw PB D μ bc out) {o a b : ℕ} (ho : o < D) (ha : a < D)
    (hb : b < D) :
    Sr2lnkrtEdVw PB D (sr2lnkreiRun PB (.sub o a b) μ) (Function.update bc o (bc a - bc b))
      out := by
  rw [sr2lnkreiRun, h.1 a ha, h.1 b hb]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · by_cases e : x = o
    · subst e; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne e, h.1 x hx]
  · rw [Function.update_of_ne (by omega), h.2 y hy]

theorem sr2lnkrtEdVw_ld (h : Sr2lnkrtEdVw PB D μ bc out) {o a : ℕ} (ho : o < D) (ha : a < D)
    {A : ℕ} (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) :
    Sr2lnkrtEdVw PB D (sr2lnkreiRun PB (.ld o a) μ) (Function.update bc o (out A)) out := by
  rw [sr2lnkreiRun, h.1 a ha, hA, Int.toNat_natCast, h.2 A hAo]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · by_cases e : x = o
    · subst e; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne e, h.1 x hx]
  · rw [Function.update_of_ne (by omega), h.2 y hy]

theorem sr2lnkrtEdVw_st (h : Sr2lnkrtEdVw PB D μ bc out) {a b : ℕ} (ha : a < D) (hb : b < D)
    {A : ℕ} (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) :
    Sr2lnkrtEdVw PB D (sr2lnkreiRun PB (.st a b) μ) bc (Function.update out A (bc b)) := by
  rw [sr2lnkreiRun, h.1 a ha, hA, Int.toNat_natCast, h.1 b hb]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Function.update_of_ne (by omega), h.1 x hx]
  · by_cases e : y = A
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e, h.2 y hy]

theorem sr2lnkrtEdVw_cons {W : ℤ} {S PB D : ℕ} {p : Sr2lnkreiP} {t : List Sr2lnkreiP}
    {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (hok : sr2lnkreiOk W S PB D p μ)
    (h : sr2lnkreiOk W S PB D (seqL t) (sr2lnkreiRun PB p μ) ∧
      Q (sr2lnkreiRun PB (seqL t) (sr2lnkreiRun PB p μ))) :
    sr2lnkreiOk W S PB D (seqL (p :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (p :: t)) μ) :=
  ⟨⟨hok, h.1⟩, h.2⟩

theorem sr2lnkrtEdVw_nil {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (h : Q μ) :
    sr2lnkreiOk W S PB D (seqL []) μ ∧ Q (sr2lnkreiRun PB (seqL []) μ) := ⟨trivial, h⟩

/-- Flattening a nested sequence. -/
theorem sr2lnkrtEdVw_app {W : ℤ} {S PB D : ℕ} {Q : (ℕ → ℤ) → Prop} :
    ∀ (l t : List Sr2lnkreiP) (μ : ℕ → ℤ),
      (sr2lnkreiOk W S PB D (seqL (l ++ t)) μ ∧ Q (sr2lnkreiRun PB (seqL (l ++ t)) μ)) →
      sr2lnkreiOk W S PB D (seqL (seqL l :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (seqL l :: t)) μ)
  | [], t, μ, h => ⟨⟨trivial, h.1⟩, h.2⟩
  | p :: l, t, μ, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have := sr2lnkrtEdVw_app l t (sr2lnkreiRun PB p μ) ⟨h2, h3⟩
    exact ⟨⟨⟨h1, this.1.1⟩, this.1.2⟩, this.2⟩

theorem sr2lnkrtEdVw_skip {W : ℤ} {S PB D : ℕ} {Q : (ℕ → ℤ) → Prop} {t : List Sr2lnkreiP}
    {μ : ℕ → ℤ} (h : sr2lnkreiOk W S PB D (seqL t) μ ∧ Q (sr2lnkreiRun PB (seqL t) μ)) :
    sr2lnkreiOk W S PB D (seqL (.skip :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.skip :: t)) μ) :=
  ⟨⟨trivial, h.1⟩, h.2⟩

section VwC

variable {W : ℤ} {S PB D : ℕ} {μ bc out : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {t : List Sr2lnkreiP}

theorem sr2lnkrtEdVw_insC (h : Sr2lnkrtEdVw PB D μ bc out) {i : Sr2lkriIns}
    (hw : ∀ x ∈ i.offs, x < D) (hok : i.Ok W bc)
    (hk : ∀ μ', Sr2lnkrtEdVw PB D μ' (Function.update bc i.o (i.val bc)) out →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.ins i :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.ins i :: t)) μ) :=
  sr2lnkrtEdVw_cons ((sr2lnkrtEdVw_ok W i (sr2lnkrtEdVw_offs h hw)).2 hok)
    (hk _ (sr2lnkrtEdVw_ins h hw))

theorem sr2lnkrtEdVw_subC (h : Sr2lnkrtEdVw PB D μ bc out) {o a b : ℕ} (ho : o < D)
    (ha : a < D) (hb : b < D) (hok : |bc a - bc b| ≤ W)
    (hk : ∀ μ', Sr2lnkrtEdVw PB D μ' (Function.update bc o (bc a - bc b)) out →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.sub o a b :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (.sub o a b :: t)) μ) :=
  sr2lnkrtEdVw_cons (by show |_| ≤ W; rw [h.1 a ha, h.1 b hb]; exact hok)
    (hk _ (sr2lnkrtEdVw_sub h ho ha hb))

theorem sr2lnkrtEdVw_ldC (h : Sr2lnkrtEdVw PB D μ bc out) {o a : ℕ} (ho : o < D) (ha : a < D)
    {A : ℕ} (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) (hAS : A < S)
    (hk : ∀ μ', Sr2lnkrtEdVw PB D μ' (Function.update bc o (out A)) out →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.ld o a :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.ld o a :: t)) μ) :=
  sr2lnkrtEdVw_cons (by
      show 0 ≤ μ (PB + a) ∧ μ (PB + a) < S
      rw [h.1 a ha, hA]; exact ⟨by positivity, by exact_mod_cast hAS⟩)
    (hk _ (sr2lnkrtEdVw_ld h ho ha hA hAo))

theorem sr2lnkrtEdVw_stC (h : Sr2lnkrtEdVw PB D μ bc out) {a b : ℕ} (ha : a < D) (hb : b < D)
    {A : ℕ} (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) (hAS : A < S)
    (hk : ∀ μ', Sr2lnkrtEdVw PB D μ' bc (Function.update out A (bc b)) →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.st a b :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.st a b :: t)) μ) :=
  sr2lnkrtEdVw_cons (by
      show 0 ≤ μ (PB + a) ∧ μ (PB + a) < S ∧ ((μ (PB + a)).toNat < PB ∨ PB + D ≤ (μ (PB + a)).toNat)
      rw [h.1 a ha, hA, Int.toNat_natCast]; exact ⟨by positivity, by exact_mod_cast hAS, hAo⟩)
    (hk _ (sr2lnkrtEdVw_st h ha hb hA hAo))

theorem sr2lnkrtEdVw_ieqC (h : Sr2lnkrtEdVw PB D μ bc out) {a b : ℕ} (ha : a < D) (hb : b < D)
    {p q : Sr2lnkreiP}
    (h1 : bc a = bc b → sr2lnkreiOk W S PB D (seqL (p :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (p :: t)) μ))
    (h2 : bc a ≠ bc b → sr2lnkreiOk W S PB D (seqL (q :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (q :: t)) μ)) :
    sr2lnkreiOk W S PB D (seqL (.ieq a b p q :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (.ieq a b p q :: t)) μ) := by
  by_cases e : bc a = bc b
  · obtain ⟨⟨k1, k2⟩, k3⟩ := h1 e
    have e' : μ (PB + a) = μ (PB + b) := by rw [h.1 a ha, h.1 b hb, e]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (if μ (PB + a) = μ (PB + b) then _ else _); simp only [e', ↓reduceIte]; exact k1
    · show sr2lnkreiOk W S PB D (seqL t) (if μ (PB + a) = μ (PB + b) then _ else _)
      simp only [e', ↓reduceIte]; exact k2
    · show Q (sr2lnkreiRun PB (seqL t) (if μ (PB + a) = μ (PB + b) then _ else _))
      simp only [e', ↓reduceIte]; exact k3
  · obtain ⟨⟨k1, k2⟩, k3⟩ := h2 e
    have e' : μ (PB + a) ≠ μ (PB + b) := by rw [h.1 a ha, h.1 b hb]; exact e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (if μ (PB + a) = μ (PB + b) then _ else _); simp only [e', ↓reduceIte]; exact k1
    · show sr2lnkreiOk W S PB D (seqL t) (if μ (PB + a) = μ (PB + b) then _ else _)
      simp only [e', ↓reduceIte]; exact k2
    · show Q (sr2lnkreiRun PB (seqL t) (if μ (PB + a) = μ (PB + b) then _ else _))
      simp only [e', ↓reduceIte]; exact k3

/-! Variants with an abstract new view (the facts about the cells are hypotheses). -/

theorem sr2lnkrtEdVw_insA (h : Sr2lnkrtEdVw PB D μ bc out) (i : Sr2lkriIns)
    (hw : ∀ x ∈ i.offs, x < D) (hok : i.Ok W bc)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB D μ' bc' out → bc' i.o = i.val bc →
      (∀ x, x ≠ i.o → bc' x = bc x) →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.ins i :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.ins i :: t)) μ) :=
  sr2lnkrtEdVw_insC h hw hok fun μ' h' =>
    hk μ' _ h' (by simp) fun x hx => Function.update_of_ne hx _ _

theorem sr2lnkrtEdVw_subA (h : Sr2lnkrtEdVw PB D μ bc out) (o a b : ℕ) (ho : o < D)
    (ha : a < D) (hb : b < D) (hok : |bc a - bc b| ≤ W)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB D μ' bc' out → bc' o = bc a - bc b →
      (∀ x, x ≠ o → bc' x = bc x) →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.sub o a b :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (.sub o a b :: t)) μ) :=
  sr2lnkrtEdVw_subC h ho ha hb hok fun μ' h' =>
    hk μ' _ h' (by simp) fun x hx => Function.update_of_ne hx _ _

theorem sr2lnkrtEdVw_ldA (h : Sr2lnkrtEdVw PB D μ bc out) (o a : ℕ) (ho : o < D) (ha : a < D)
    (A : ℕ) (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) (hAS : A < S)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB D μ' bc' out → bc' o = out A →
      (∀ x, x ≠ o → bc' x = bc x) →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.ld o a :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.ld o a :: t)) μ) :=
  sr2lnkrtEdVw_ldC h ho ha hA hAo hAS fun μ' h' =>
    hk μ' _ h' (by simp) fun x hx => Function.update_of_ne hx _ _

theorem sr2lnkrtEdVw_stA (h : Sr2lnkrtEdVw PB D μ bc out) (a b : ℕ) (ha : a < D) (hb : b < D)
    (A : ℕ) (hA : bc a = (A : ℤ)) (hAo : A < PB ∨ PB + D ≤ A) (hAS : A < S)
    (hk : ∀ μ', Sr2lnkrtEdVw PB D μ' bc (Function.update out A (bc b)) →
      sr2lnkreiOk W S PB D (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB D (seqL (.st a b :: t)) μ ∧ Q (sr2lnkreiRun PB (seqL (.st a b :: t)) μ) :=
  sr2lnkrtEdVw_stC h ha hb hA hAo hAS hk

end VwC

end Vw

/-! ## 2. The specification -/

section Spec

variable (rec : ℕ → ℕ → ℤ)


/-- Starts. -/
def sr2lnkrtEdScS (q : ℕ) : Prop := q = 0 ∨ rec (q - 1) 0 ≠ rec q 0

instance (q : ℕ) : Decidable (sr2lnkrtEdScS rec q) := by
  unfold sr2lnkrtEdScS; infer_instance

/-- Number of starts before `q`. -/
def sr2lnkrtEdScC (q : ℕ) : ℕ := sr2lkrtCnt (sr2lnkrtEdScS rec) q

/-- Edge entry address. -/
def sr2lnkrtEdScE (EDG q : ℕ) : ℕ := EDG + 1 + 5 * q

/-- **The outside memory after `j` records.** -/
def sr2lnkrtEdScOut (μ₀ : ℕ → ℤ) (EDG GS : ℕ) : ℕ → ℕ → ℤ
  | 0 => μ₀
  | j + 1 =>
    let μ1 := if sr2lnkrtEdScS rec j then
      Function.update (sr2lnkrtEdScOut μ₀ EDG GS j) (GS + sr2lnkrtEdScC rec j) (j : ℤ)
      else sr2lnkrtEdScOut μ₀ EDG GS j
    Function.update (Function.update (Function.update (Function.update (Function.update μ1
      (sr2lnkrtEdScE EDG j) (rec j 4)) (sr2lnkrtEdScE EDG j + 1) (rec j 5))
      (sr2lnkrtEdScE EDG j + 2) (rec j 6)) (sr2lnkrtEdScE EDG j + 3) (rec j 7))
      (sr2lnkrtEdScE EDG j + 4) ((sr2lnkrtEdScC rec (j + 1) : ℤ) - 1)

end Spec

theorem sr2lnkrtEdSc_C_le (rec : ℕ → ℕ → ℤ) (j : ℕ) : sr2lnkrtEdScC rec j ≤ j := by
  unfold sr2lnkrtEdScC sr2lkrtCnt; exact (card_filter_le _ _).trans (by simp)

theorem sr2lnkrtEdSc_C_succ (rec : ℕ → ℕ → ℤ) (j : ℕ) :
    sr2lnkrtEdScC rec (j + 1) = sr2lnkrtEdScC rec j + if sr2lnkrtEdScS rec j then 1 else 0 :=
  sr2lkrtCnt_succ _ _

/-- Outside the tables the memory is the initial one. -/
theorem sr2lnkrtEdScOut_low (rec : ℕ → ℕ → ℤ) (μ₀ : ℕ → ℤ) (EDG GS : ℕ) :
    ∀ (j a : ℕ), (a < EDG + 1 ∨ EDG + 1 + 5 * j ≤ a) → (a < GS ∨ GS + j ≤ a) →
      sr2lnkrtEdScOut rec μ₀ EDG GS j a = μ₀ a
  | 0, _, _, _ => rfl
  | j + 1, a, h1, h2 => by
    have hC := sr2lnkrtEdSc_C_le rec j
    simp only [sr2lnkrtEdScOut, sr2lnkrtEdScE]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    split_ifs
    · rw [Function.update_of_ne (by omega)]
      exact sr2lnkrtEdScOut_low rec μ₀ EDG GS j a (by omega) (by omega)
    · exact sr2lnkrtEdScOut_low rec μ₀ EDG GS j a (by omega) (by omega)

/-! ## 3. One round -/

section Round

variable {PB : ℕ} (rec : ℕ → ℕ → ℤ) (m REC EDG GS : ℕ) (μ₀ : ℕ → ℤ)

/-- The invariant at the start of round `j` (and after the last round, `j = m`). -/
structure Sr2lnkrtEdScI (j : ℕ) (μ : ℕ → ℤ) : Prop where
  c0 : μ (PB + 0) = m
  c1 : μ (PB + 1) = REC
  c2 : μ (PB + 2) = EDG
  c3 : μ (PB + 3) = GS
  c5 : μ (PB + 5) = j
  c6 : μ (PB + 6) = sr2lnkrtEdScC rec j
  c7 : 0 < j → μ (PB + 7) = rec (j - 1) 0
  c12 : μ (PB + 12) = 0
  c13 : μ (PB + 13) = 1
  out : ∀ a, a < PB ∨ PB + 15 ≤ a → μ a = sr2lnkrtEdScOut rec μ₀ EDG GS j a

/-- The layout of the scan. -/
structure Sr2lnkrtEdScL (lim : Limits) (PB : ℕ) (rec : ℕ → ℕ → ℤ) (m REC EDG GS : ℕ)
    (μ₀ : ℕ → ℤ) : Prop where
  hrec : ∀ q < m, ∀ f < 8, μ₀ (REC + 8 * q + f) = rec q f
  hrecw : ∀ q < m, ∀ f < 8, |rec q f| ≤ lim.word
  r1 : EDG + 1 + 5 * m ≤ PB
  r2 : PB + 15 ≤ REC
  r3 : REC + 8 * m ≤ GS
  r4 : GS + m ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word

variable {lim : Limits} {PB : ℕ} {rec : ℕ → ℕ → ℤ} {m REC EDG GS : ℕ} {μ₀ : ℕ → ℤ}

theorem sr2lnkrtEdSc_cpA {W : ℤ} {S PB : ℕ} {μ bc out : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop}
    {t : List Sr2lnkreiP} (h : Sr2lnkrtEdVw PB 15 μ bc out) (f : ℕ) {R8 E : ℕ} {val : ℤ}
    (b8 : bc 8 = (R8 : ℤ)) (b11 : bc 11 = (E : ℤ)) (hrd : out (R8 + (4 + f)) = val)
    (hRo : R8 + (4 + f) < PB ∨ PB + 15 ≤ R8 + (4 + f)) (hRS : R8 + (4 + f) < S)
    (hEo : E + f < PB ∨ PB + 15 ≤ E + f) (hES : E + f < S)
    (hW : ((R8 + (4 + f) : ℕ) : ℤ) ≤ W) (hWE : ((E + f : ℕ) : ℤ) ≤ W)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB 15 μ' bc' (Function.update out (E + f) val) →
      (∀ x, x ≠ 10 → x ≠ 14 → bc' x = bc x) →
      sr2lnkreiOk W S PB 15 (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB 15 (seqL (sr2lnkrtEdScCp f :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (sr2lnkrtEdScCp f :: t)) μ) := by
  have hf0 : (0 : ℤ) ≤ (f : ℤ) := Nat.cast_nonneg _
  unfold sr2lnkrtEdScCp
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h (.addc 10 8 (4 + f)) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, b8]
    refine ⟨le_trans (by push_cast; omega) hW, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; exact hW
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b8] at e1 k1
  refine sr2lnkrtEdVw_ldA h1 10 10 (by norm_num) (by norm_num) (R8 + (4 + f))
    (by rw [e1]; push_cast; ring) hRo hRS fun μ2 bc2 h2 e2 k2 => ?_
  refine sr2lnkrtEdVw_insA h2 (.addc 14 11 f) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, k2 11 (by norm_num), k1 11 (by norm_num), b11]
    refine ⟨le_trans (by push_cast; omega) hWE, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hWE ⊢; exact hWE
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k2 11 (by norm_num), k1 11 (by norm_num), b11] at e3 k3
  refine sr2lnkrtEdVw_stA h3 14 10 (by norm_num) (by norm_num) (E + f)
    (by rw [e3]; push_cast; ring) hEo hES fun μ4 h4 => ?_
  rw [k3 10 (by norm_num), e2, hrd] at h4
  refine hk μ4 bc3 h4 fun x hx1 hx2 => ?_
  rw [k3 x hx2, k2 x hx1, k1 x hx1]

/-- The round invariant after the counter increment. -/
def sr2lnkrtEdScQ (PB : ℕ) (rec : ℕ → ℕ → ℤ) (m REC EDG GS : ℕ) (μ₀ : ℕ → ℤ) (j : ℕ)
    (μ' : ℕ → ℤ) : Prop :=
  Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ (j + 1) (Function.update μ' (PB + 5) ((j : ℤ) + 1))

/-- The memory after the start test of round `j`. -/
def sr2lnkrtEdScMid (rec : ℕ → ℕ → ℤ) (μ₀ : ℕ → ℤ) (EDG GS j : ℕ) : ℕ → ℤ :=
  if sr2lnkrtEdScS rec j then
    Function.update (sr2lnkrtEdScOut rec μ₀ EDG GS j) (GS + sr2lnkrtEdScC rec j) (j : ℤ)
  else sr2lnkrtEdScOut rec μ₀ EDG GS j

/-- The rest of a round, after the start test. -/
def sr2lnkrtEdScTl : List Sr2lnkreiP :=
  [.ins (.addc 7 9 0), .ins (.mulc 11 5 5), .ins (.add 11 11 2), .ins (.addc 11 11 1),
    sr2lnkrtEdScCp 0, sr2lnkrtEdScCp 1, sr2lnkrtEdScCp 2, sr2lnkrtEdScCp 3,
    .sub 10 6 13, .ins (.addc 14 11 4), .st 14 10]

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtEdSc_tail (H : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ₀) {j : ℕ} (hj : j < m)
    {μ bc : ℕ → ℤ} (hv : Sr2lnkrtEdVw PB 15 μ bc (sr2lnkrtEdScMid rec μ₀ EDG GS j))
    (b0 : bc 0 = m) (b1 : bc 1 = REC) (b2 : bc 2 = EDG) (b3 : bc 3 = GS) (b5 : bc 5 = j)
    (b6 : bc 6 = sr2lnkrtEdScC rec (j + 1)) (b8 : bc 8 = ((REC + 8 * j : ℕ) : ℤ))
    (b9 : bc 9 = rec j 0) (b12 : bc 12 = 0) (b13 : bc 13 = 1) :
    sr2lnkreiOk lim.word lim.space PB 15 (seqL sr2lnkrtEdScTl) μ ∧
      sr2lnkrtEdScQ PB rec m REC EDG GS μ₀ j (sr2lnkreiRun PB (seqL sr2lnkrtEdScTl) μ) := by
  obtain ⟨hrec, hrecw, r1, r2, r3, r4, sw⟩ := H
  have hC := sr2lnkrtEdSc_C_le rec (j + 1)
  have hNW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) sw
  have hR : ∀ f < 8, sr2lnkrtEdScMid rec μ₀ EDG GS j (REC + 8 * j + f) = rec j f := by
    intro f hf
    have : j * 8 + f < m * 8 := by nlinarith
    have hC' := sr2lnkrtEdSc_C_le rec j
    unfold sr2lnkrtEdScMid
    split_ifs
    · rw [Function.update_of_ne (by omega)]
      rw [sr2lnkrtEdScOut_low rec μ₀ EDG GS j _ (by omega) (by omega)]
      exact hrec j hj f hf
    · rw [sr2lnkrtEdScOut_low rec μ₀ EDG GS j _ (by omega) (by omega)]
      exact hrec j hj f hf
  have hE : ((sr2lnkrtEdScE EDG j + 5 : ℕ) : ℤ) ≤ lim.word := hNW _ (by
    unfold sr2lnkrtEdScE; nlinarith)
  have hw9 := hrecw j hj 0 (by norm_num)
  have hj5 : ((j * 5 : ℕ) : ℤ) ≤ lim.word := hNW _ (by nlinarith)
  unfold sr2lnkrtEdScTl
  refine sr2lnkrtEdVw_insA hv (.addc 7 9 0) (by simp [Sr2lkriIns.offs])
    (by simp only [Sr2lkriIns.Ok, b9, Nat.cast_zero, add_zero]; exact ⟨le_trans (by norm_num) (hNW 0 (by omega)), hw9⟩)
    fun μ1 bc1 h1 e1 k1 => ?_
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b9, Nat.cast_zero, add_zero] at e1 k1
  have hEw : ∀ f ≤ 5, ((sr2lnkrtEdScE EDG j + f : ℕ) : ℤ) ≤ lim.word := fun f hf =>
    le_trans (by push_cast; omega) hE
  refine sr2lnkrtEdVw_insA h1 (.mulc 11 5 5) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, k1 5 (by norm_num), b5]
    refine ⟨le_trans (by norm_num) (hNW 5 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hj5 ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k1 5 (by norm_num), b5] at e2 k2
  refine sr2lnkrtEdVw_insA h2 (.add 11 11 2) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, e2, k2 2 (by norm_num), k1 2 (by norm_num), b2]
    rw [abs_of_nonneg (by positivity)]
    have := hEw 0 (by norm_num); unfold sr2lnkrtEdScE at this; push_cast at this ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e2, k2 2 (by norm_num), k1 2 (by norm_num), b2]
    at e3 k3
  refine sr2lnkrtEdVw_insA h3 (.addc 11 11 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · simp only [Sr2lkriIns.Ok, e3]
    refine ⟨le_trans (by norm_num) (hNW 1 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have := hEw 0 (by norm_num); unfold sr2lnkrtEdScE at this; push_cast at this ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e3] at e4 k4
  have b11 : bc4 11 = ((sr2lnkrtEdScE EDG j : ℕ) : ℤ) := by
    rw [e4]; unfold sr2lnkrtEdScE; push_cast; ring
  have b8' : bc4 8 = ((REC + 8 * j : ℕ) : ℤ) := by
    rw [k4 8 (by norm_num), k3 8 (by norm_num), k2 8 (by norm_num), k1 8 (by norm_num), b8]
  have hRd : ∀ f < 4, ∀ out : ℕ → ℤ, (∀ a, REC ≤ a → out a = sr2lnkrtEdScMid rec μ₀ EDG GS j a) →
      out (REC + 8 * j + (4 + f)) = rec j (4 + f) := by
    intro f hf out ho
    rw [ho _ (by omega), ← hR (4 + f) (by omega)]
  have hRw : ∀ f < 4, ((REC + 8 * j + (4 + f) : ℕ) : ℤ) ≤ lim.word := fun f hf =>
    hNW _ (by nlinarith)
  have hEo : ∀ f < 5, sr2lnkrtEdScE EDG j + f < PB ∨ PB + 15 ≤ sr2lnkrtEdScE EDG j + f :=
    fun f hf => Or.inl (by unfold sr2lnkrtEdScE; nlinarith)
  have hES : ∀ f < 5, sr2lnkrtEdScE EDG j + f < lim.space :=
    fun f hf => by unfold sr2lnkrtEdScE; nlinarith
  have hRo : ∀ f < 4, PB + 15 ≤ REC + 8 * j + (4 + f) := fun f hf => by omega
  have hRS : ∀ f < 4, REC + 8 * j + (4 + f) < lim.space := fun f hf => by nlinarith
  have hupd : ∀ (o : ℕ → ℤ), (∀ a, REC ≤ a → o a = sr2lnkrtEdScMid rec μ₀ EDG GS j a) →
      ∀ f < 5, ∀ v : ℤ, ∀ a, REC ≤ a →
        Function.update o (sr2lnkrtEdScE EDG j + f) v a = sr2lnkrtEdScMid rec μ₀ EDG GS j a := by
    intro o ho f hf v a ha
    rw [Function.update_of_ne (by unfold sr2lnkrtEdScE; nlinarith), ho a ha]
  have kk : ∀ (bc' : ℕ → ℤ), (∀ x, x ≠ 10 → x ≠ 14 → bc' x = bc4 x) →
      bc' 8 = ((REC + 8 * j : ℕ) : ℤ) ∧ bc' 11 = ((sr2lnkrtEdScE EDG j : ℕ) : ℤ) :=
    fun bc' h => ⟨by rw [h 8 (by norm_num) (by norm_num), b8'],
      by rw [h 11 (by norm_num) (by norm_num), b11]⟩
  refine sr2lnkrtEdSc_cpA h4 0 b8' b11 (hRd 0 (by norm_num) _ fun a _ => rfl)
    (Or.inr (hRo 0 (by norm_num))) (hRS 0 (by norm_num)) (hEo 0 (by norm_num))
    (hES 0 (by norm_num)) (hRw 0 (by norm_num)) (hEw 0 (by norm_num)) fun μ5 bc5 h5 k5 => ?_
  have m5 := hupd _ (fun _ _ => rfl) 0 (by norm_num) (rec j (4 + 0))
  refine sr2lnkrtEdSc_cpA h5 1 (kk bc5 k5).1 (kk bc5 k5).2 (hRd 1 (by norm_num) _ m5)
    (Or.inr (hRo 1 (by norm_num))) (hRS 1 (by norm_num)) (hEo 1 (by norm_num))
    (hES 1 (by norm_num)) (hRw 1 (by norm_num)) (hEw 1 (by norm_num)) fun μ6 bc6 h6 k6 => ?_
  have k6' : ∀ x, x ≠ 10 → x ≠ 14 → bc6 x = bc4 x := fun x h1 h2 => by rw [k6 x h1 h2, k5 x h1 h2]
  have m6 := hupd _ m5 1 (by norm_num) (rec j (4 + 1))
  refine sr2lnkrtEdSc_cpA h6 2 (kk bc6 k6').1 (kk bc6 k6').2 (hRd 2 (by norm_num) _ m6)
    (Or.inr (hRo 2 (by norm_num))) (hRS 2 (by norm_num)) (hEo 2 (by norm_num))
    (hES 2 (by norm_num)) (hRw 2 (by norm_num)) (hEw 2 (by norm_num)) fun μ7 bc7 h7 k7 => ?_
  have k7' : ∀ x, x ≠ 10 → x ≠ 14 → bc7 x = bc4 x := fun x h1 h2 => by rw [k7 x h1 h2, k6' x h1 h2]
  have m7 := hupd _ m6 2 (by norm_num) (rec j (4 + 2))
  refine sr2lnkrtEdSc_cpA h7 3 (kk bc7 k7').1 (kk bc7 k7').2 (hRd 3 (by norm_num) _ m7)
    (Or.inr (hRo 3 (by norm_num))) (hRS 3 (by norm_num)) (hEo 3 (by norm_num))
    (hES 3 (by norm_num)) (hRw 3 (by norm_num)) (hEw 3 (by norm_num)) fun μ8 bc8 h8 k8 => ?_
  have k8' : ∀ x, x ≠ 10 → x ≠ 14 → bc8 x = bc4 x := fun x h1 h2 => by rw [k8 x h1 h2, k7' x h1 h2]
  -- cells of bc4 not in {10, 11, 14}
  have k4' : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 14 → x ≠ 7 → bc4 x = bc x := fun x h1 h2 h3 h4 => by
    rw [k4 x h2, k3 x h2, k2 x h2, k1 x h4]
  have kf : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 14 → x ≠ 7 → bc8 x = bc x := fun x h1 h2 h3 h4 => by
    rw [k8' x h1 h3, k4' x h1 h2 h3 h4]
  have hS1 : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) (hNW 1 (by omega))
  have hCw : ((j + 1 : ℕ) : ℤ) ≤ lim.word := hNW _ (by omega)
  refine sr2lnkrtEdVw_subA h8 10 6 13 (by norm_num) (by norm_num) (by norm_num) ?_
    fun μ9 bc9 h9 e9 k9 => ?_
  · rw [kf 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b6,
      kf 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b13, abs_le]
    have : ((sr2lnkrtEdScC rec (j + 1) : ℕ) : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by exact_mod_cast hC
    constructor <;> [skip; skip] <;> push_cast at this hCw ⊢ <;> omega
  rw [kf 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b6,
    kf 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b13] at e9
  have b11' : bc9 11 = ((sr2lnkrtEdScE EDG j : ℕ) : ℤ) := by
    rw [k9 11 (by norm_num)]; exact (kk bc8 k8').2
  refine sr2lnkrtEdVw_insA h9 (.addc 14 11 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ10 bc10 h10 e10 k10 => ?_
  · simp only [Sr2lkriIns.Ok, b11']
    refine ⟨le_trans (by norm_num) (hNW 4 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have := hEw 4 (by norm_num); push_cast at this ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b11'] at e10 k10
  have m8 := hupd _ m7 3 (by norm_num) (rec j (4 + 3))
  refine sr2lnkrtEdVw_stA h10 14 10 (by norm_num) (by norm_num) (sr2lnkrtEdScE EDG j + 4)
    (by rw [e10]; push_cast; ring) (hEo 4 (by norm_num)) (hES 4 (by norm_num))
    fun μ11 h11 => ?_
  refine sr2lnkrtEdVw_nil ?_
  rw [k10 10 (by norm_num), e9] at h11
  have kz : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 14 → x ≠ 7 → bc10 x = bc x := fun x h1 h2 h3 h4 => by
    rw [k10 x h3, k9 x h1, kf x h1 h2 h3 h4]
  have hOut : (Function.update (Function.update (Function.update (Function.update
      (Function.update (sr2lnkrtEdScMid rec μ₀ EDG GS j) (sr2lnkrtEdScE EDG j + 0) (rec j (4 + 0)))
      (sr2lnkrtEdScE EDG j + 1) (rec j (4 + 1))) (sr2lnkrtEdScE EDG j + 2) (rec j (4 + 2)))
      (sr2lnkrtEdScE EDG j + 3) (rec j (4 + 3)))
      (sr2lnkrtEdScE EDG j + 4) ((sr2lnkrtEdScC rec (j + 1) : ℤ) - 1)) =
      sr2lnkrtEdScOut rec μ₀ EDG GS (j + 1) := by
    simp only [sr2lnkrtEdScOut, sr2lnkrtEdScMid, add_zero]
  rw [hOut] at h11
  have g : ∀ x, x < 15 → x ≠ 5 →
      Function.update μ11 (PB + 5) ((j : ℤ) + 1) (PB + x) = bc10 x := fun x hx h5 => by
    rw [Function.update_of_ne (by omega), h11.1 x hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g 0 (by norm_num) (by norm_num), kz 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b0]
  · rw [g 1 (by norm_num) (by norm_num), kz 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b1]
  · rw [g 2 (by norm_num) (by norm_num), kz 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b2]
  · rw [g 3 (by norm_num) (by norm_num), kz 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b3]
  · simp
  · rw [g 6 (by norm_num) (by norm_num), kz 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b6]
  · intro _
    rw [g 7 (by norm_num) (by norm_num), k10 7 (by norm_num), k9 7 (by norm_num),
      k8' 7 (by norm_num) (by norm_num), k4 7 (by norm_num), k3 7 (by norm_num),
      k2 7 (by norm_num), e1]
    simp
  · rw [g 12 (by norm_num) (by norm_num), kz 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b12]
  · rw [g 13 (by norm_num) (by norm_num), kz 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), b13]
  · intro a ha
    rw [Function.update_of_ne (by omega), h11.2 a ha]

theorem sr2lnkrtEdSc_stA {W : ℤ} {S PB : ℕ} {μ bc out : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop}
    {t : List Sr2lnkreiP} (h : Sr2lnkrtEdVw PB 15 μ bc out) {GS c j : ℕ} (b3 : bc 3 = GS)
    (b5 : bc 5 = j) (b6 : bc 6 = c) (hA : GS + c < PB ∨ PB + 15 ≤ GS + c) (hAS : GS + c < S)
    (hW : ((GS + c + 1 : ℕ) : ℤ) ≤ W)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB 15 μ' bc' (Function.update out (GS + c) (j : ℤ)) →
      bc' 6 = c + 1 → (∀ x, x ≠ 6 → x ≠ 14 → bc' x = bc x) →
      sr2lnkreiOk W S PB 15 (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB 15 (seqL (sr2lnkrtEdScSt :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (sr2lnkrtEdScSt :: t)) μ) := by
  unfold sr2lnkrtEdScSt
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h (.add 14 3 6) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, b3, b6]
    rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b3, b6] at e1 k1
  refine sr2lnkrtEdVw_stA h1 14 5 (by norm_num) (by norm_num) (GS + c) (by rw [e1]; push_cast; ring)
    hA hAS fun μ2 h2 => ?_
  rw [k1 5 (by norm_num), b5] at h2
  refine sr2lnkrtEdVw_insA h2 (.addc 6 6 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, k1 6 (by norm_num), b6]
    have hW' := hW; push_cast at hW'
    refine ⟨by push_cast; linarith [(Nat.cast_nonneg (GS + c) : (0:ℤ) ≤ _)], ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k1 6 (by norm_num), b6] at e3 k3
  refine hk μ3 bc3 h3 (by rw [e3]; push_cast; ring) fun x h6 h14 => ?_
  rw [k3 x h6, k1 x h14]

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtEdSc_step (H : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ₀) {j : ℕ} (hj : j < m)
    {μ : ℕ → ℤ} (hI : Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ j μ) :
    sr2lnkreiOk lim.word lim.space PB 15 sr2lnkrtEdScBody μ ∧
      sr2lnkrtEdScQ PB rec m REC EDG GS μ₀ j (sr2lnkreiRun PB sr2lnkrtEdScBody μ) := by
  have H' := H
  obtain ⟨c0, c1, c2, c3, c5, c6, c7, c12, c13, hout⟩ := hI
  obtain ⟨hrec, hrecw, r1, r2, r3, r4, sw⟩ := H
  have hC := sr2lnkrtEdSc_C_le rec j
  have hNW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) sw
  have hR0 : sr2lnkrtEdScOut rec μ₀ EDG GS j (REC + 8 * j) = rec j 0 := by
    have : j * 8 < m * 8 := by nlinarith
    rw [sr2lnkrtEdScOut_low rec μ₀ EDG GS j _ (by omega) (by omega)]
    simpa using hrec j hj 0 (by norm_num)
  have hw8 : ((REC + 8 * j + 8 : ℕ) : ℤ) ≤ lim.word := hNW _ (by nlinarith)
  have h0 : Sr2lnkrtEdVw PB 15 μ (fun x => μ (PB + x)) (sr2lnkrtEdScOut rec μ₀ EDG GS j) :=
    ⟨fun _ _ => rfl, hout⟩
  show sr2lnkreiOk lim.word lim.space PB 15 (seqL (_ :: _ :: _ :: _ :: sr2lnkrtEdScTl)) μ ∧
    sr2lnkrtEdScQ PB rec m REC EDG GS μ₀ j
      (sr2lnkreiRun PB (seqL (_ :: _ :: _ :: _ :: sr2lnkrtEdScTl)) μ)
  refine sr2lnkrtEdVw_insA h0 (.mulc 8 5 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c5]
    refine ⟨le_trans (by norm_num) (hNW 8 (by nlinarith)), ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw8 ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c5] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 8 8 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 1 (by norm_num), c1]
    rw [abs_of_nonneg (by positivity)]; push_cast at hw8 ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 1 (by norm_num), c1] at e2 k2
  refine sr2lnkrtEdVw_ldA h2 9 8 (by norm_num) (by norm_num) (REC + 8 * j)
    (by rw [e2]; push_cast; ring) (Or.inr (by omega)) (by nlinarith) fun μ3 bc3 h3 e3 k3 => ?_
  rw [hR0] at e3
  have kb : ∀ x, x ≠ 8 → x ≠ 9 → bc3 x = μ (PB + x) := fun x h8 h9 => by
    rw [k3 x h9, k2 x h8, k1 x h8]
  have b8 : bc3 8 = ((REC + 8 * j : ℕ) : ℤ) := by rw [k3 8 (by norm_num), e2]; push_cast; ring
  have hCs := sr2lnkrtEdSc_C_succ rec j
  have hGS : GS + sr2lnkrtEdScC rec j < PB ∨ PB + 15 ≤ GS + sr2lnkrtEdScC rec j := Or.inr (by omega)
  have hGSS : GS + sr2lnkrtEdScC rec j < lim.space := by omega
  have hGW : ((GS + sr2lnkrtEdScC rec j + 1 : ℕ) : ℤ) ≤ lim.word := hNW _ (by omega)
  -- the start branch
  have hSt : sr2lnkrtEdScS rec j →
      sr2lnkreiOk lim.word lim.space PB 15 (seqL (sr2lnkrtEdScSt :: sr2lnkrtEdScTl)) μ3 ∧
        sr2lnkrtEdScQ PB rec m REC EDG GS μ₀ j
          (sr2lnkreiRun PB (seqL (sr2lnkrtEdScSt :: sr2lnkrtEdScTl)) μ3) := by
    intro hs
    refine sr2lnkrtEdSc_stA h3 (by rw [kb 3 (by norm_num) (by norm_num), c3])
      (by rw [kb 5 (by norm_num) (by norm_num), c5]) (by rw [kb 6 (by norm_num) (by norm_num), c6])
      hGS hGSS hGW fun μ4 bc4 h4 e4 k4 => ?_
    have hM : Function.update (sr2lnkrtEdScOut rec μ₀ EDG GS j) (GS + sr2lnkrtEdScC rec j) (j : ℤ)
        = sr2lnkrtEdScMid rec μ₀ EDG GS j := by
      unfold sr2lnkrtEdScMid; rw [ite_cond_eq_true _ _ (eq_true hs)]
    rw [hM] at h4
    have kc : ∀ x, x ≠ 6 → x ≠ 14 → x ≠ 8 → x ≠ 9 → bc4 x = μ (PB + x) := fun x a b c d => by
      rw [k4 x a b, kb x c d]
    exact sr2lnkrtEdSc_tail H' hj h4
      (by rw [kc 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c0])
      (by rw [kc 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c1])
      (by rw [kc 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c2])
      (by rw [kc 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c3])
      (by rw [kc 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c5])
      (by rw [e4, hCs, ite_cond_eq_true _ _ (eq_true hs)]; push_cast; ring)
      (by rw [k4 8 (by norm_num) (by norm_num), b8])
      (by rw [k4 9 (by norm_num) (by norm_num), e3])
      (by rw [kc 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c12])
      (by rw [kc 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), c13])
  -- the no-start branch
  have hNs : ¬ sr2lnkrtEdScS rec j →
      sr2lnkreiOk lim.word lim.space PB 15 (seqL (.skip :: sr2lnkrtEdScTl)) μ3 ∧
        sr2lnkrtEdScQ PB rec m REC EDG GS μ₀ j
          (sr2lnkreiRun PB (seqL (.skip :: sr2lnkrtEdScTl)) μ3) := by
    intro hs
    refine sr2lnkrtEdVw_skip ?_
    have hM : sr2lnkrtEdScOut rec μ₀ EDG GS j = sr2lnkrtEdScMid rec μ₀ EDG GS j := by
      unfold sr2lnkrtEdScMid; rw [ite_eq_right_iff.2 fun h => absurd h hs]
    rw [hM] at h3
    exact sr2lnkrtEdSc_tail H' hj h3 (by rw [kb 0 (by norm_num) (by norm_num), c0])
      (by rw [kb 1 (by norm_num) (by norm_num), c1])
      (by rw [kb 2 (by norm_num) (by norm_num), c2])
      (by rw [kb 3 (by norm_num) (by norm_num), c3])
      (by rw [kb 5 (by norm_num) (by norm_num), c5])
      (by rw [kb 6 (by norm_num) (by norm_num), c6, hCs, ite_eq_right_iff.2 fun h => absurd h hs,
        add_zero])
      b8 (by rw [e3])
      (by rw [kb 12 (by norm_num) (by norm_num), c12])
      (by rw [kb 13 (by norm_num) (by norm_num), c13])
  have b5 : bc3 5 = j := by rw [kb 5 (by norm_num) (by norm_num), c5]
  have b12 : bc3 12 = 0 := by rw [kb 12 (by norm_num) (by norm_num), c12]
  refine sr2lnkrtEdVw_ieqC h3 (by norm_num) (by norm_num) (fun e => hSt (Or.inl ?_)) fun e => ?_
  · rw [b5, b12] at e; exact_mod_cast e
  · have hj0 : 0 < j := by rw [b5, b12] at e; have : (j : ℤ) ≠ 0 := e; omega
    have b7 : bc3 7 = rec (j - 1) 0 := by rw [kb 7 (by norm_num) (by norm_num), c7 hj0]
    refine sr2lnkrtEdVw_ieqC h3 (by norm_num) (by norm_num) (fun e' => ?_) fun e' => ?_
    · refine hNs ?_
      rw [e3, b7] at e'
      rintro (h | h)
      · omega
      · exact h e'.symm
    · refine hSt (Or.inr ?_)
      rw [e3, b7] at e'
      exact fun h => e' h.symm

/-- The time of one round. -/
theorem sr2lnkrtEdSc_bodyT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lnkrtEdScBody μ ≤ 500 := by
  simp only [sr2lnkrtEdScBody, sr2lnkrtEdScSt, sr2lnkrtEdScCp, seqL, sr2lnkreiT, Sr2lkriIns.T]
  split_ifs <;> omega

theorem sr2lnkrtEdSc_loop (H : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ₀) {μ4 : ℕ → ℤ}
    (hm : μ4 (PB + 0) = m)
    (h0 : Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ 0 (Function.update μ4 (PB + 5) 0)) :
    sr2lnkreiOk lim.word lim.space PB 15 (.loop 5 0 sr2lnkrtEdScBody) μ4 ∧
      Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ m
        (sr2lnkreiRun PB (.loop 5 0 sr2lnkrtEdScBody) μ4) ∧
      sr2lnkreiT PB (.loop 5 0 sr2lnkrtEdScBody) μ4 ≤ 30 + 530 * m := by
  have key : ∀ j ≤ m, Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ j
      (sr2lnkreiIt PB 5 (sr2lnkreiRun PB sr2lnkrtEdScBody) μ4 j) ∧
      ∀ i < j, sr2lnkreiOk lim.word lim.space PB 15 sr2lnkrtEdScBody
        (sr2lnkreiIt PB 5 (sr2lnkreiRun PB sr2lnkrtEdScBody) μ4 i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨h0, fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨hI, hok⟩ := ih (by omega)
      have := sr2lnkrtEdSc_step H (by omega) hI
      refine ⟨this.2, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hok i hi
      · exact this.1
  have hmn : (μ4 (PB + 0)).toNat = m := by rw [hm]; simp
  have hNW : ((m + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by have := H.r2; have := H.r3; have := H.r4; exact_mod_cast (by omega)) H.sw
  refine ⟨⟨by rw [hmn]; push_cast at hNW ⊢; exact hNW, fun i hi => (key m le_rfl).2 i (by omega)⟩,
    ?_, ?_⟩
  · simp only [sr2lnkreiRun, hmn]; exact (key m le_rfl).1
  · simp only [sr2lnkreiT, hmn]
    have : ∑ j ∈ range m, (sr2lnkreiT PB sr2lnkrtEdScBody
        (sr2lnkreiIt PB 5 (sr2lnkreiRun PB sr2lnkrtEdScBody) μ4 j) + 30) ≤ ∑ _j ∈ range m, 530 :=
      sum_le_sum fun j _ => by
        have := sr2lnkrtEdSc_bodyT PB (sr2lnkreiIt PB 5 (sr2lnkreiRun PB sr2lnkrtEdScBody) μ4 j)
        omega
    simp only [sum_const, card_range, smul_eq_mul] at this
    omega

/-- The input of the scan: the five arguments at the block base, the layout outside. -/
structure Sr2lnkrtEdScIn (PB : ℕ) (m REC EDG GS : ℕ) (μ₀ μ : ℕ → ℤ) : Prop where
  a0 : μ (PB + 0) = m
  a1 : μ (PB + 1) = REC
  a2 : μ (PB + 2) = EDG
  a3 : μ (PB + 3) = GS
  out : ∀ a, a < PB ∨ PB + 15 ≤ a → μ a = μ₀ a

/-- **The scan (block level).** -/
theorem sr2lnkrtEdSc_run (H : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ₀) {μ : ℕ → ℤ}
    (hin : Sr2lnkrtEdScIn PB m REC EDG GS μ₀ μ) :
    sr2lnkreiOk lim.word lim.space PB 15 sr2lnkrtEdScP μ ∧
      sr2lnkreiRun PB sr2lnkrtEdScP μ (PB + 6) = sr2lnkrtEdScC rec m ∧
      (∀ a, a < PB ∨ PB + 15 ≤ a → sr2lnkreiRun PB sr2lnkrtEdScP μ a =
        Function.update (sr2lnkrtEdScOut rec μ₀ EDG GS m) EDG (m : ℤ) a) ∧
      sr2lnkreiT PB sr2lnkrtEdScP μ ≤ 85 + 530 * m := by
  obtain ⟨a0, a1, a2, a3, hout⟩ := hin
  have hW1 : (1 : ℤ) ≤ lim.word :=
    le_trans (by have := H.r2; have := H.r3; have := H.r4; exact_mod_cast (by omega)) H.sw
  set μ4 := sr2lnkreiRun PB (.ins (.cst 13 1)) (sr2lnkreiRun PB (.ins (.cst 12 0))
    (sr2lnkreiRun PB (.ins (.cst 7 0)) (sr2lnkreiRun PB (.ins (.cst 6 0)) μ))) with hμ4
  have e4 : ∀ x, μ4 x = if x = PB + 13 then 1 else if x = PB + 12 then 0 else
      if x = PB + 7 then 0 else if x = PB + 6 then 0 else μ x := by
    intro x
    simp only [hμ4, sr2lnkreiRun, sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply]
    split_ifs <;> simp_all
  have g4 : ∀ x, x ≠ 13 → x ≠ 12 → x ≠ 7 → x ≠ 6 → μ4 (PB + x) = μ (PB + x) := by
    intro x h1 h2 h3 h4
    rw [e4]; simp only [show PB + x ≠ PB + 13 by omega, show PB + x ≠ PB + 12 by omega,
      show PB + x ≠ PB + 7 by omega, show PB + x ≠ PB + 6 by omega, ↓reduceIte]
  have hm : μ4 (PB + 0) = m := by rw [g4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a0]
  have u : ∀ x, x ≠ 5 → Function.update μ4 (PB + 5) 0 (PB + x) = μ4 (PB + x) :=
    fun x hx => Function.update_of_ne (by omega) _ _
  have h0 : Sr2lnkrtEdScI (PB := PB) rec m REC EDG GS μ₀ 0 (Function.update μ4 (PB + 5) 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega), ?_, ?_, fun a ha => ?_⟩
    · rw [u 0 (by norm_num), hm]
    · rw [u 1 (by norm_num), g4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1]
    · rw [u 2 (by norm_num), g4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a2]
    · rw [u 3 (by norm_num), g4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a3]
    · simp
    · rw [u 6 (by norm_num), e4]; simp [sr2lnkrtEdScC, sr2lkrtCnt]
    · rw [u 12 (by norm_num), e4]; simp
    · rw [u 13 (by norm_num), e4]; simp
    rw [Function.update_of_ne (by omega), e4]
    simp only [show a ≠ PB + 13 by omega, show a ≠ PB + 12 by omega, show a ≠ PB + 7 by omega,
      show a ≠ PB + 6 by omega, ↓reduceIte]
    exact hout a ha
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdSc_loop H hm h0
  obtain ⟨c0, c1, c2, c3, c5, c6, c7, c12, c13, lout⟩ := lI
  have r1 := H.r1
  have r4 := H.r4
  have hRun : sr2lnkreiRun PB sr2lnkrtEdScP μ =
      sr2lnkreiRun PB (.st 2 0) (sr2lnkreiRun PB (.loop 5 0 sr2lnkrtEdScBody) μ4) := rfl
  have hT : sr2lnkreiT PB sr2lnkrtEdScP μ =
      10 + (10 + (10 + (10 + (sr2lnkreiT PB (.loop 5 0 sr2lnkrtEdScBody) μ4 + (15 + 0))))) := rfl
  have hE : (sr2lnkreiRun PB (.loop 5 0 sr2lnkrtEdScBody) μ4 (PB + 2)).toNat = EDG := by
    rw [c2]; simp
  refine ⟨⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨lok, ⟨?_, trivial⟩⟩⟩⟩⟩⟩, ?_, ?_, ?_⟩
  · simp only [sr2lnkreiOk]
    rw [hE, c2]
    have := H.r2; have := H.r3
    exact ⟨by positivity, by omega, Or.inl (by omega)⟩
  · rw [hRun]
    generalize sr2lnkreiRun PB (.loop 5 0 sr2lnkrtEdScBody) μ4 = L at hE c6 ⊢
    simp only [sr2lnkreiRun]
    rw [hE, Function.update_of_ne (by omega), c6]
  · intro a ha
    rw [hRun]
    generalize sr2lnkreiRun PB (.loop 5 0 sr2lnkrtEdScBody) μ4 = L at hE c0 lout ⊢
    simp only [sr2lnkreiRun]
    rw [hE, c0]
    by_cases e : a = EDG
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e, lout a ha]
  · rw [hT]; omega

end Round

/-! ## 4. The procedure -/

/-- **The scan procedure.** Args `[m, REC, EDG, GS, PB]`; returns the number of groups. -/
def sr2lnkrtEdScProc (z iDiv iPow iLog : ℕ) : Stmt :=
  sr2lnkrtEdBw 5 4 z iDiv iPow iLog 6 sr2lnkrtEdScP

section Meets

variable {lim : Limits} {P : Program} {dp : ℕ}

/-- **The scan procedure meets its specification.** -/
theorem sr2lnkrtEdSc_meets {p z iDiv iPow iLog PB : ℕ} {rec : ℕ → ℕ → ℤ} {m REC EDG GS : ℕ}
    {μ : ℕ → ℤ} (hp : P[p]? = some (sr2lnkrtEdScProc z iDiv iPow iLog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hz : 5 ≤ z)
    (H : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ) (hd : dp < lim.depth) :
    Meets lim P p dp [(m : ℤ), REC, EDG, GS, PB] μ (145 + 530 * m) fun res μ' =>
      res = sr2lnkrtEdScC rec m ∧ ∀ a, a < PB ∨ PB + 15 ≤ a →
        μ' a = Function.update (sr2lnkrtEdScOut rec μ EDG GS m) EDG (m : ℤ) a := by
  have hin : Sr2lnkrtEdScIn PB m REC EDG GS μ (sr2lnkrtEdIn PB [(m : ℤ), REC, EDG, GS, PB] μ) :=
    ⟨sr2lnkrtEd_in_get (by simp), sr2lnkrtEd_in_get (by simp), sr2lnkrtEd_in_get (by simp),
      sr2lnkrtEd_in_get (by simp), fun a ha => sr2lnkrtEd_in_out (by simp; omega)⟩
  obtain ⟨hok, hres, hout, hT⟩ := sr2lnkrtEdSc_run H hin
  have := H.r2; have := H.r3; have := H.r4
  refine (sr2lnkrtEdBw_meets hp hdiv hpow hlog (by simp) (by norm_num) (by simp) hz (D := 15)
    (by norm_num) (by norm_num) (by omega) H.sw hd sr2lnkrtEdSc_wf hok).mono ?_ ?_
  · unfold sr2lnkrtEdBwT; omega
  · rintro res μ' ⟨rfl, rfl⟩
    exact ⟨hres, hout⟩

end Meets

/-! ## 5. The rank of a record -/

/-- For sorted keys, the group index `C (i + 1) − 1` of record `i` is the number of distinct keys
below its key. -/
theorem sr2lnkrtEdSc_rank {rec : ℕ → ℕ → ℤ} {m : ℕ} (hz : Sr2lkrtMono (fun q => rec q 0) m)
    {i : ℕ} (hi : i < m) :
    sr2lnkrtEdScC rec (i + 1) - 1 =
      ((sr2lkrtD (fun q => rec q 0) m).filter (· < rec i 0)).card := by
  have hC : sr2lnkrtEdScC rec (i + 1) = (sr2lkrtD (fun q => rec q 0) (i + 1)).card :=
    sr2lkrt_cnt_eq hz (sr2lnkrtEdScS rec) (fun _ _ => Iff.rfl) (i + 1) hi
  have he : (sr2lkrtD (fun q => rec q 0) m).filter (· < rec i 0) =
      (sr2lkrtD (fun q => rec q 0) (i + 1)).erase (rec i 0) := by
    ext u
    simp only [mem_filter, mem_erase, sr2lkrt_mem_D]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
      refine ⟨hlt.ne, j, ?_, rfl⟩
      by_contra hc
      exact absurd (hz i j (by omega) hj) (not_le.2 hlt)
    · rintro ⟨hne, j, hj, rfl⟩
      exact ⟨⟨j, by omega, rfl⟩, lt_of_le_of_ne (hz j i (by omega) hi) hne⟩
  rw [he, card_erase_of_mem (sr2lkrt_mem_D.2 ⟨i, by omega, rfl⟩), hC]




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
# Nested kind RAM, edge writer: reading the scan output (`ModSr2LayNestedKindRamEdOut`)

Prefix `sr2lnkrtEdOu`. Closed forms for `sr2lnkrtEdScOut` (ModSr2LayNestedKindRamEdScan):
* the edge entries: `Out j (E q + f) = rec q (4 + f)` (`f < 4`), and `Out j (E q + 4) = C (q+1) − 1`;
* the group starts: `Out j (GS + C i) = i` for every start `i < j`;
* `C` is monotone, and strictly increasing across a start.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Out

variable (rec : ℕ → ℕ → ℤ) (μ₀ : ℕ → ℤ) (EDG GS : ℕ)

theorem sr2lnkrtEdOu_C_mono {i j : ℕ} (h : i ≤ j) : sr2lnkrtEdScC rec i ≤ sr2lnkrtEdScC rec j := by
  unfold sr2lnkrtEdScC sr2lkrtCnt
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem sr2lnkrtEdOu_C_lt {i j : ℕ} (hi : sr2lnkrtEdScS rec i) (h : i < j) :
    sr2lnkrtEdScC rec i < sr2lnkrtEdScC rec j := by
  have h1 := sr2lnkrtEdSc_C_succ rec i
  rw [ite_cond_eq_true _ _ (eq_true hi)] at h1
  have := sr2lnkrtEdOu_C_mono rec (show i + 1 ≤ j by omega)
  omega

/-- The edge entry words of record `q < j`. -/
theorem sr2lnkrtEdOu_E (hGS : EDG + 1 + 5 * j ≤ GS) :
    ∀ q < j, (∀ f < 4, sr2lnkrtEdScOut rec μ₀ EDG GS j (sr2lnkrtEdScE EDG q + f) = rec q (4 + f)) ∧
      sr2lnkrtEdScOut rec μ₀ EDG GS j (sr2lnkrtEdScE EDG q + 4) =
        (sr2lnkrtEdScC rec (q + 1) : ℤ) - 1 := by
  induction j with
  | zero => intro q hq; omega
  | succ j ih =>
    intro q hq
    have hne : ∀ f ≤ 4, q < j → ∀ k ≤ 4, sr2lnkrtEdScE EDG q + f ≠ sr2lnkrtEdScE EDG j + k :=
      fun f hf hqj k hk => by unfold sr2lnkrtEdScE; omega
    have hC := sr2lnkrtEdSc_C_le rec j
    have hmid : ∀ f ≤ 4, q < j →
        (if sr2lnkrtEdScS rec j then
          Function.update (sr2lnkrtEdScOut rec μ₀ EDG GS j) (GS + sr2lnkrtEdScC rec j) (j : ℤ)
          else sr2lnkrtEdScOut rec μ₀ EDG GS j) (sr2lnkrtEdScE EDG q + f) =
        sr2lnkrtEdScOut rec μ₀ EDG GS j (sr2lnkrtEdScE EDG q + f) := by
      intro f hf hqj
      split_ifs
      · rw [Function.update_of_ne (by unfold sr2lnkrtEdScE; omega)]
      · rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hqj | rfl
    · obtain ⟨ih1, ih2⟩ := ih (by omega) q hqj
      simp only [sr2lnkrtEdScOut]
      refine ⟨fun f hf => ?_, ?_⟩
      · rw [Function.update_of_ne (hne f (by omega) hqj 4 le_rfl),
          Function.update_of_ne (hne f (by omega) hqj 3 (by omega)),
          Function.update_of_ne (hne f (by omega) hqj 2 (by omega)),
          Function.update_of_ne (hne f (by omega) hqj 1 (by omega)),
          Function.update_of_ne (by have := hne f (by omega) hqj 0 (by omega); simpa using this),
          hmid f (by omega) hqj, ih1 f hf]
      · rw [Function.update_of_ne (hne 4 le_rfl hqj 4 le_rfl),
          Function.update_of_ne (hne 4 le_rfl hqj 3 (by omega)),
          Function.update_of_ne (hne 4 le_rfl hqj 2 (by omega)),
          Function.update_of_ne (hne 4 le_rfl hqj 1 (by omega)),
          Function.update_of_ne (by have := hne 4 le_rfl hqj 0 (by omega); simpa using this),
          hmid 4 le_rfl hqj, ih2]
    · simp only [sr2lnkrtEdScOut]
      refine ⟨fun f hf => ?_, by simp⟩
      interval_cases f
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
      · rw [Function.update_of_ne (by omega)]; simp

/-- The group starts. -/
theorem sr2lnkrtEdOu_GS (hGS : EDG + 1 + 5 * j ≤ GS) :
    ∀ i < j, sr2lnkrtEdScS rec i →
      sr2lnkrtEdScOut rec μ₀ EDG GS j (GS + sr2lnkrtEdScC rec i) = i := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi hs
    have hCi := sr2lnkrtEdSc_C_le rec i
    have hE : ∀ k ≤ 4, GS + sr2lnkrtEdScC rec i ≠ sr2lnkrtEdScE EDG j + k :=
      fun k hk => by unfold sr2lnkrtEdScE; omega
    simp only [sr2lnkrtEdScOut]
    rw [Function.update_of_ne (hE 4 le_rfl), Function.update_of_ne (hE 3 (by omega)),
      Function.update_of_ne (hE 2 (by omega)), Function.update_of_ne (hE 1 (by omega)),
      Function.update_of_ne (by simpa using hE 0 (by omega))]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hij | rfl
    · have hlt := sr2lnkrtEdOu_C_lt rec hs hij
      split_ifs
      · rw [Function.update_of_ne (by omega), ih (by omega) i hij hs]
      · exact ih (by omega) i hij hs
    · rw [ite_cond_eq_true _ _ (eq_true hs)]; simp

end Out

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
# Nested kind RAM, edge writer: the glue between the sorted records and the tuples (`ModSr2LayNestedKindRamEdGlue`)

Prefix `sr2lnkrtEdGl`. Setting: `xs` lists the edges of the nested frame (no duplicates). The
records `rec q` are sorted by `rec q 0 = key B (EdgeT xs[q])` (`Sr2lnkrtEdGlR`). Then:
* `sr2lnkrtEdGl_D`: the distinct record keys are the edge keys `sr2lnkrtEdKs` (cast to `ℤ`);
* **`sr2lnkrtEdGl_etup`**: the scan's group index `C (q+1) − 1` is `etup xs[q]`
  (= `idxOf` in `sr2lnktTrips`);
* **`sr2lnkrtEdGl_nT`**: the scan's group count `C m` is `|sr2lnktTrips|`;
* **`sr2lnkrtEdGl_group`**: for `g < |trips|`, a start `i` has `C i = g` and `EdgeT xs[i] = trips[g]`.
  So the class row copied from record `GS[g] = i` (`sr2lnkrtEdOu_GS`) is the row of `trips[g]`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Every count below `C m` is reached at a start. -/
theorem sr2lnkrtEdGl_reach (rec : ℕ → ℕ → ℤ) :
    ∀ m g, g < sr2lnkrtEdScC rec m → ∃ i < m, sr2lnkrtEdScS rec i ∧ sr2lnkrtEdScC rec i = g
  | 0, g, h => by simp [sr2lnkrtEdScC, sr2lkrtCnt] at h
  | m + 1, g, h => by
    rw [sr2lnkrtEdSc_C_succ] at h
    by_cases hg : g < sr2lnkrtEdScC rec m
    · obtain ⟨i, hi, hs, hc⟩ := sr2lnkrtEdGl_reach rec m g hg
      exact ⟨i, by omega, hs, hc⟩
    · split_ifs at h with hs
      · exact ⟨m, by omega, hs, by omega⟩
      · omega

section Glue

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {B : ℕ}

/-- The sorted records of the edge list `xs`. -/
structure Sr2lnkrtEdGlR (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (B : ℕ) (xs : List (Sr2lcEdge numR numJ nPv)) (rec : ℕ → ℕ → ℤ) : Prop where
  nd : xs.Nodup
  set : xs.toFinset = sr2lcEdges inst π F
  key : ∀ q (hq : q < xs.length), rec q 0 = (sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π xs[q]) : ℤ)
  mono : Sr2lkrtMono (fun q => rec q 0) xs.length
  bd : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y)

variable {xs : List (Sr2lcEdge numR numJ nPv)} {rec : ℕ → ℕ → ℤ}

theorem sr2lnkrtEdGl_mem (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) {q : ℕ}
    (hq : q < xs.length) : xs[q] ∈ sr2lcEdges inst π F := by
  rw [← R.set, List.mem_toFinset]; exact List.getElem_mem hq

/-- The distinct record keys are the edge keys. -/
theorem sr2lnkrtEdGl_D (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) :
    sr2lkrtD (fun q => rec q 0) xs.length =
      (sr2lnkrtEdKs Γ t fp Y inst π F B).map Nat.castEmbedding := by
  ext u
  simp only [sr2lkrt_mem_D, mem_map, sr2lnkrtEdKs, mem_image, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨xs[q], sr2lnkrtEdGl_mem R hq, rfl⟩, (R.key q hq).symm⟩
  · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩
    rw [← R.set, List.mem_toFinset, List.mem_iff_getElem] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨q, hq, R.key q hq⟩

theorem sr2lnkrtEdGl_C_pos (rec : ℕ → ℕ → ℤ) (q : ℕ) : 1 ≤ sr2lnkrtEdScC rec (q + 1) := by
  have h1 : sr2lnkrtEdScC rec 1 = 1 := by
    have hs : sr2lnkrtEdScS rec 0 := Or.inl rfl
    rw [sr2lnkrtEdSc_C_succ, ite_cond_eq_true _ _ (eq_true hs)]
    simp [sr2lnkrtEdScC, sr2lkrtCnt]
  have := sr2lnkrtEdOu_C_mono rec (show 1 ≤ q + 1 by omega)
  omega

/-- **The scan's group index is `etup`.** -/
theorem sr2lnkrtEdGl_etup (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) {q : ℕ}
    (hq : q < xs.length) :
    (sr2lnkrtEdScC rec (q + 1) : ℤ) - 1 =
      ((sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π xs[q]) : ℤ) := by
  have hr := sr2lnkrtEdSc_rank R.mono hq
  rw [sr2lnkrtEdGl_D R, filter_map, card_map, R.key q hq] at hr
  rw [sr2lnkrtEd_idx R.bd (sr2lnkrtEdGl_mem R hq)]
  have hp := sr2lnkrtEdGl_C_pos rec q
  have : ((sr2lnkrtEdKs Γ t fp Y inst π F B).filter
      ((fun u : ℤ => u < (sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π xs[q]) : ℤ)) ∘
        Nat.castEmbedding)).card =
      ((sr2lnkrtEdKs Γ t fp Y inst π F B).filter
        (· < sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π xs[q]))).card := by
    congr 1; ext k; simp
  rw [this] at hr
  omega

/-- **The scan's group count is the number of tuples.** -/
theorem sr2lnkrtEdGl_nT (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) :
    sr2lnkrtEdScC rec xs.length = (sr2lnktTrips Γ t fp Y inst π F).length := by
  rw [sr2lnkrtEdScC, sr2lkrt_cnt_eq R.mono (sr2lnkrtEdScS rec) (fun _ _ => Iff.rfl) _ le_rfl,
    sr2lnkrtEdGl_D R, card_map, ← List.length_map (f := sr2lnkrtEdKey B),
    sr2lnkrtEd_trips_keys R.bd, Finset.length_sort]


end Glue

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
# Nested kind RAM, edge writer: from the sorted rows to the record bundle (`ModSr2LayNestedKindRamEdSrt`)

Prefix `sr2lnkrtEdSr`. Phase A writes one 8-word row `sr2lnkrtEdSrRow kf lw kw (x, i)
= [key x, i, lw x, kw x, v', j, v, a]` per edge `x` of an enumeration `xs0` (`i` = position, the side
index). The sort (`sr2lkrtSort_meets`) replaces the rows by `h2Q3NSorted rows`.
**`sr2lnkrtEdSr_glue`**: the sorted rows are the rows of a permutation `ps` of `xs0.zipIdx`, and
`xs = ps.map fst` with `rec q f = sorted[q][f]` satisfies `Sr2lnkrtEdGlR` (input of the scan glue).
`sr2lnkrtEdSr_seg_get` reads the rows back from memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Reading a flattened segment of 8-word rows. -/
theorem sr2lnkrtEdSr_flat_get : ∀ (rows : List (List ℤ)), (∀ r ∈ rows, r.length = 8) →
    ∀ q (hq : q < rows.length) f (_hf : f < 8),
      ∃ h : 8 * q + f < rows.flatten.length, rows.flatten[8 * q + f] = (rows[q]).getD f 0
  | [], _, q, hq, _, _ => absurd hq (by simp)
  | r :: rs, hl, q, hq, f, hf => by
    have hr : r.length = 8 := hl r (by simp)
    have hrs : ∀ r ∈ rs, r.length = 8 := fun r' h => hl r' (by simp [h])
    cases q with
    | zero =>
      refine ⟨by simp [List.length_flatten]; omega, ?_⟩
      simp only [List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show f < r.length by omega)]
    | succ q =>
      obtain ⟨h, e⟩ := sr2lnkrtEdSr_flat_get rs hrs q (by simpa using hq) f hf
      refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp only [hr, show 8 * (q + 1) + f - 8 = 8 * q + f by omega]
      exact e

theorem sr2lnkrtEdSr_seg_get {μ : ℕ → ℤ} {a : ℕ} {rows : List (List ℤ)}
    (hseg : Seg μ a rows.flatten) (hl : ∀ r ∈ rows, r.length = 8) {q f : ℕ}
    (hq : q < rows.length) (hf : f < 8) : μ (a + 8 * q + f) = (rows[q]).getD f 0 := by
  obtain ⟨h, e⟩ := sr2lnkrtEdSr_flat_get rows hl q hq f hf
  rw [add_assoc, hseg _ h, e]

variable {numR numJ nPv : ℕ}

/-- The row of edge `x` at position `i`. -/
def sr2lnkrtEdSrRow (kf : Sr2lcEdge numR numJ nPv → ℕ) (lw kw : Sr2lcEdge numR numJ nPv → ℤ)
    (p : Sr2lcEdge numR numJ nPv × ℕ) : List ℤ :=
  [(kf p.1 : ℤ), (p.2 : ℤ), lw p.1, kw p.1, (p.1.1.val : ℤ), (p.1.2.1.val : ℤ),
    (p.1.2.2.1.val : ℤ), (p.1.2.2.2.val : ℤ)]

theorem sr2lnkrtEdSr_head_le {x y : ℤ} {l l' : List ℤ} (h : x :: l ≤ y :: l') : x ≤ y := by
  by_contra hc
  have h' : ¬ (y :: l' < x :: l) := not_lt.2 h
  exact h' (List.Lex.rel (not_le.1 hc))

section Glue

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numI w : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {B : ℕ}


end Glue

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
# Nested kind RAM, edge writer: the tables from the sorted records (`ModSr2LayNestedKindRamEdTlG`)

Prefix `sr2lnkrtEdTl`. Pure glue for the tail of the edge writer (sort → scan → gather).
* `sr2lnkrtEdTl_glue`: `sr2lnkrtEdSr_glue` for any list `ys` of `(edge, side index)` pairs
  (`ys.map fst` lists the edges once), not only `xs0.zipIdx`.
* **`sr2lnkrtEdTl_at`**: from the record bundle `Sr2lnkrtEdGlR`, the scan's edge entries, the
  count `C m` at `CLS` and the class rows copied from the group starts, the tables
  `Sr2lcEdgesAt` hold with `etup x = idxOf trips (EdgeT x)` and the class list
  `trips.map (popF, sigF)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Glue

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {B : ℕ}

/-- **The sorted rows give the record bundle** (any side indices). -/
theorem sr2lnkrtEdTl_glue (lw kw : Sr2lcEdge numR numJ nPv → ℤ)
    {ys : List (Sr2lcEdge numR numJ nPv × ℕ)} (hnd : (ys.map Prod.fst).Nodup)
    (hset : (ys.map Prod.fst).toFinset = sr2lcEdges inst π F)
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y)) :
    ∃ ps : List (Sr2lcEdge numR numJ nPv × ℕ),
      APSPResearch.Frontier.h2Q3NSorted (ys.map (sr2lnkrtEdSrRow
          (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)) =
        ps.map (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw) ∧
      ps.Perm ys ∧
      Sr2lnkrtEdGlR Γ t fp Y inst π F B (ps.map Prod.fst)
        (fun q f => ((ps.map (sr2lnkrtEdSrRow
          (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)).getD q []).getD f 0) := by
  set row := sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw
  let r' : Sr2lcEdge numR numJ nPv × ℕ → Sr2lcEdge numR numJ nPv × ℕ → Prop :=
    fun a b => row a ≤ row b
  have : DecidableRel r' := fun a b => inferInstanceAs (Decidable (row a ≤ row b))
  set ps := ys.insertionSort r' with hps
  have hmap : ps.map row = APSPResearch.Frontier.h2Q3NSorted (ys.map row) :=
    List.map_insertionSort r' (fun a b : List ℤ => a ≤ b) row _ fun _ _ _ _ => Iff.rfl
  have hperm : ps.Perm ys := List.perm_insertionSort r' _
  have hxs : (ps.map Prod.fst).Perm (ys.map Prod.fst) := hperm.map Prod.fst
  refine ⟨ps, hmap.symm, hperm, ?_, ?_, ?_, ?_, hB⟩
  · exact hxs.nodup_iff.2 hnd
  · rw [← hset]; ext x; simp only [List.mem_toFinset, hxs.mem_iff]
  · intro q hq
    simp only [List.length_map] at hq
    simp [List.getD_eq_getElem?_getD, hq, row, sr2lnkrtEdSrRow]
  · intro i j hij hj
    simp only [List.length_map] at hj
    have hpw : (ps.map row).Pairwise (· ≤ ·) := by
      rw [hmap]; exact List.pairwise_insertionSort _ _
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have := List.pairwise_iff_getElem.1 hpw i j (by simp; omega) (by simpa using hj) hlt
      simp only [List.getElem_map] at this
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show i < ps.length by omega), List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some, row, sr2lnkrtEdSrRow] at this ⊢
      exact sr2lnkrtEdSr_head_le this
    · exact le_rfl

/-- The tuple of a start: if record `i` starts group `g = C i`, its tuple is `trips[g]`. -/
theorem sr2lnkrtEdTl_start {xs : List (Sr2lcEdge numR numJ nPv)} {rec : ℕ → ℕ → ℤ}
    (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) {i : ℕ} (hi : i < xs.length)
    (hs : sr2lnkrtEdScS rec i) :
    ∃ hg : sr2lnkrtEdScC rec i < (sr2lnktTrips Γ t fp Y inst π F).length,
      sr2lnktEdgeT Γ t fp Y π xs[i] = (sr2lnktTrips Γ t fp Y inst π F)[sr2lnkrtEdScC rec i] := by
  have hmem : sr2lnktEdgeT Γ t fp Y π xs[i] ∈ sr2lnktTrips Γ t fp Y inst π F :=
    (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).2 ⟨_, sr2lnkrtEdGl_mem R hi, rfl⟩
  have he := sr2lnkrtEdGl_etup R hi
  rw [sr2lnkrtEdSc_C_succ, ite_cond_eq_true _ _ (eq_true hs)] at he
  have hidx : (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π xs[i]) =
      sr2lnkrtEdScC rec i := by
    push_cast at he; omega
  have hlt : (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π xs[i]) <
      (sr2lnktTrips Γ t fp Y inst π F).length := List.idxOf_lt_length_of_mem hmem
  refine ⟨hidx ▸ hlt, ?_⟩
  have := List.getElem_idxOf hlt
  simp only [hidx] at this
  exact this.symm

/-- **The edge and class tables** from the scan and gather outputs. -/
theorem sr2lnkrtEdTl_at {xs : List (Sr2lcEdge numR numJ nPv)} {rec : ℕ → ℕ → ℤ}
    (R : Sr2lnkrtEdGlR Γ t fp Y inst π F B xs rec) {μ : ℕ → ℤ} {EDG CLS nb : ℕ}
    (popF : Bool × ℕ × ℕ × ℕ → ℕ) (sigF : Bool × ℕ × ℕ × ℕ → List ℕ)
    (hsig : ∀ e ∈ sr2lnktTrips Γ t fp Y inst π F, (sigF e).length = nb)
    (hrec : ∀ q (hq : q < xs.length), rec q 4 = ((xs[q]).1.val : ℤ) ∧
      rec q 5 = ((xs[q]).2.1.val : ℤ) ∧ rec q 6 = ((xs[q]).2.2.1.val : ℤ) ∧
      rec q 7 = ((xs[q]).2.2.2.val : ℤ))
    (hE0 : μ EDG = (xs.length : ℤ))
    (hE : ∀ q < xs.length, (∀ f < 4, μ (EDG + 1 + 5 * q + f) = rec q (4 + f)) ∧
      μ (EDG + 1 + 5 * q + 4) = (sr2lnkrtEdScC rec (q + 1) : ℤ) - 1)
    (hC0 : μ CLS = (sr2lnkrtEdScC rec xs.length : ℤ))
    (hcl : ∀ g < sr2lnkrtEdScC rec xs.length, ∃ i, ∃ hi : i < xs.length,
      sr2lnkrtEdScS rec i ∧ sr2lnkrtEdScC rec i = g ∧ ∀ r < 1 + nb,
        μ (CLS + 1 + g * (1 + nb) + r) =
          ((popF (sr2lnktEdgeT Γ t fp Y π xs[i]) : ℤ) ::
            (sigF (sr2lnktEdgeT Γ t fp Y π xs[i])).map (fun u : ℕ => (u : ℤ))).getD r 0) :
    Sr2lcEdgesAt μ EDG CLS nb inst π F
      (fun x => (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x))
      ((sr2lnktTrips Γ t fp Y inst π F).map fun e => (popF e, sigF e)) := by
  have hnT := sr2lnkrtEdGl_nT R
  refine ⟨xs, R.nd, R.set, hE0, fun q hq => ?_, ?_, fun τ hτ => ?_⟩
  · obtain ⟨h1, h2⟩ := hE q hq
    obtain ⟨r4, r5, r6, r7⟩ := hrec q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := h1 0 (by norm_num); rw [add_zero] at this; rw [this, r4]
    · rw [h1 1 (by norm_num), r5]
    · rw [h1 2 (by norm_num), r6]
    · rw [h1 3 (by norm_num), r7]
    · rw [h2, sr2lnkrtEdGl_etup R hq]
  · rw [hC0, hnT, List.length_map]
  · rw [List.length_map] at hτ
    obtain ⟨i, hi, hs, hci, hrow⟩ := hcl τ (by rw [hnT]; exact hτ)
    obtain ⟨hg, he⟩ := sr2lnkrtEdTl_start R hi hs
    simp only [hci] at he
    rw [he] at hrow
    simp only [List.getElem_map]
    have hl := hsig _ (List.getElem_mem hτ)
    refine ⟨?_, hl, fun r hr => ?_⟩
    · have := hrow 0 (by omega)
      rw [add_zero, mul_comm] at this
      rw [this]; simp
    · have := hrow (1 + r) (by omega)
      rw [show CLS + 1 + τ * (1 + nb) + (1 + r) = CLS + 1 + (1 + nb) * τ + 1 + r by ring] at this
      rw [this, add_comm 1 r]
      simp [List.getD_eq_getElem?_getD, hr]

end Glue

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
# Nested kind RAM, edge writer: the class table gather (`ModSr2LayNestedKindRamEdCls`)

Prefix `sr2lnkrtEdCl`. Phase B2 of the edge writer (plan in ModSr2LayNestedKindRamEd). Group `g < nT`
starts at record `s g` (`GS[g]`). The record's word 1 is the index `ix (s g)` of its row in the side
table `SIDE` (`w = 1 + nb` words per row: `pop, sig_0, …`). The block program `sr2lnkrtEdClP` (block of
16 cells, args `[nT, GS, REC, SIDE, CLS, w, PB]`) copies row `ix (s g)` of `SIDE` to
`CLS + 1 + g·w`, for every `g`, and then sets `CLS[0] := nT`.

Also: a generic loop lemma `sr2lnkrtEdLp_run` for PeIr loops with an invariant.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 0. A generic loop lemma -/

/-- **A PeIr loop with an invariant.** -/
theorem sr2lnkrtEdLp_run {W : ℤ} {S PB D c n N K : ℕ} {b : Sr2lnkreiP} {μ : ℕ → ℤ}
    (I : ℕ → (ℕ → ℤ) → Prop) (hn : μ (PB + n) = N) (hW : (N : ℤ) + 1 ≤ W)
    (h0 : I 0 (Function.update μ (PB + c) 0))
    (hs : ∀ j < N, ∀ μ', I j μ' → sr2lnkreiOk W S PB D b μ' ∧ sr2lnkreiT PB b μ' ≤ K ∧
      I (j + 1) (Function.update (sr2lnkreiRun PB b μ') (PB + c) ((j : ℤ) + 1))) :
    sr2lnkreiOk W S PB D (.loop c n b) μ ∧ I N (sr2lnkreiRun PB (.loop c n b) μ) ∧
      sr2lnkreiT PB (.loop c n b) μ ≤ 30 + (K + 30) * N := by
  have key : ∀ j ≤ N, I j (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih => intro hj; exact (hs j (by omega) _ (ih (by omega))).2.2
  have hN : (μ (PB + n)).toNat = N := by rw [hn]; simp
  refine ⟨⟨by rw [hN]; exact hW, fun j hj => (hs j (by omega) _ (key j (by omega))).1⟩, ?_, ?_⟩
  · simp only [sr2lnkreiRun, hN]; exact key N le_rfl
  · simp only [sr2lnkreiT, hN]
    have : ∑ j ∈ range N, (sr2lnkreiT PB b (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j) + 30) ≤
        ∑ _j ∈ range N, (K + 30) :=
      sum_le_sum fun j hj => by
        have := (hs j (mem_range.1 hj) _ (key j (mem_range.1 hj).le)).2.1
        omega
    simp only [sum_const, card_range, smul_eq_mul] at this
    nlinarith

/-! ## 1. The program -/

/-- Copy word `r` of the row. -/
def sr2lnkrtEdClIn : Sr2lnkreiP :=
  seqL [.ins (.add 13 11 8), .ld 14 13, .ins (.add 15 12 8), .st 15 14]

/-- One group. -/
def sr2lnkrtEdClBody : Sr2lnkreiP :=
  seqL [.ins (.add 9 1 7), .ld 9 9, .ins (.mulc 9 9 8), .ins (.add 9 9 2), .ins (.addc 9 9 1),
    .ld 10 9, .ins (.mul 11 10 6), .ins (.add 11 11 3), .ins (.mul 12 7 6), .ins (.add 12 12 4),
    .ins (.addc 12 12 1), .loop 8 6 sr2lnkrtEdClIn]

/-- **The gather program.** -/
def sr2lnkrtEdClP : Sr2lnkreiP :=
  seqL [.loop 7 0 sr2lnkrtEdClBody, .st 4 0]

theorem sr2lnkrtEdCl_wf : sr2lnkrtEdClP.Wf 16 := by
  simp [sr2lnkrtEdClP, sr2lnkrtEdClBody, sr2lnkrtEdClIn, seqL, Wf, wr,
    Sr2lkriIns.offs, Sr2lkriIns.o]

/-! ## 2. The specification -/

/-- The outside memory after `n` copied words. -/
def sr2lnkrtEdClN (μ₀ : ℕ → ℤ) (CLS SIDE w : ℕ) (src : ℕ → ℕ) (n : ℕ) : ℕ → ℤ := fun a =>
  if CLS + 1 ≤ a ∧ a < CLS + 1 + n then
    μ₀ (SIDE + src ((a - (CLS + 1)) / w) * w + (a - (CLS + 1)) % w)
  else μ₀ a

theorem sr2lnkrtEdClN_low {μ₀ : ℕ → ℤ} {CLS SIDE w : ℕ} {src : ℕ → ℕ} {n a : ℕ}
    (h : a < CLS + 1 ∨ CLS + 1 + n ≤ a) : sr2lnkrtEdClN μ₀ CLS SIDE w src n a = μ₀ a := by
  unfold sr2lnkrtEdClN; rw [ite_eq_right_iff.2 fun h' => absurd h (by omega)]

theorem sr2lnkrtEdClN_succ (μ₀ : ℕ → ℤ) (CLS SIDE w : ℕ) (src : ℕ → ℕ) (n : ℕ) :
    Function.update (sr2lnkrtEdClN μ₀ CLS SIDE w src n) (CLS + 1 + n)
      (μ₀ (SIDE + src (n / w) * w + n % w)) = sr2lnkrtEdClN μ₀ CLS SIDE w src (n + 1) := by
  funext a
  by_cases e : a = CLS + 1 + n
  · subst e
    simp only [Function.update_self, sr2lnkrtEdClN]
    rw [ite_cond_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
      show CLS + 1 + n - (CLS + 1) = n by omega]
  · rw [Function.update_of_ne e]
    unfold sr2lnkrtEdClN
    by_cases h : CLS + 1 ≤ a ∧ a < CLS + 1 + n
    · rw [ite_cond_eq_true _ _ (eq_true h),
        ite_cond_eq_true _ _ (eq_true ⟨h.1, by omega⟩)]
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h,
        ite_eq_right_iff.2 fun h' => absurd ⟨h'.1, by omega⟩ h]

/-- **The copied rows.** -/
theorem sr2lnkrtEdClN_get {μ₀ : ℕ → ℤ} {CLS SIDE w : ℕ} {src : ℕ → ℕ} {nT g r : ℕ}
    (hg : g < nT) (hr : r < w) :
    sr2lnkrtEdClN μ₀ CLS SIDE w src (nT * w) (CLS + 1 + g * w + r) =
      μ₀ (SIDE + src g * w + r) := by
  unfold sr2lnkrtEdClN
  have : g * w + r < nT * w := by nlinarith
  rw [ite_cond_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  have e : CLS + 1 + g * w + r - (CLS + 1) = r + w * g := by ring_nf; omega
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- The layout of the gather. -/
structure Sr2lnkrtEdClL (lim : Limits) (PB nT GS REC SIDE CLS w : ℕ) (s ix : ℕ → ℕ)
    (μ₀ : ℕ → ℤ) : Prop where
  hs : ∀ g < nT, μ₀ (GS + g) = s g
  hix : ∀ g < nT, μ₀ (REC + 8 * s g + 1) = ix (s g)
  o1 : CLS + 1 + nT * w ≤ PB
  o2 : PB + 16 ≤ GS
  o3 : PB + 16 ≤ REC
  o4 : PB + 16 ≤ SIDE
  o5 : GS + nT ≤ lim.space
  o6 : ∀ g < nT, REC + 8 * s g + 2 ≤ lim.space
  o7 : ∀ g < nT, SIDE + ix (s g) * w + w ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word

/-- The fixed cells of round `g`. -/
structure Sr2lnkrtEdClC (PB nT GS REC SIDE CLS w g : ℕ) (μ : ℕ → ℤ) : Prop where
  c0 : μ (PB + 0) = nT
  c1 : μ (PB + 1) = GS
  c2 : μ (PB + 2) = REC
  c3 : μ (PB + 3) = SIDE
  c4 : μ (PB + 4) = CLS
  c6 : μ (PB + 6) = w
  c7 : μ (PB + 7) = g


/-- The inner invariant: round `g`, `r` words copied. -/
def sr2lnkrtEdClII (PB nT GS REC SIDE CLS w : ℕ) (s ix : ℕ → ℕ) (μ₀ : ℕ → ℤ) (g r : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  Sr2lnkrtEdClC PB nT GS REC SIDE CLS w g μ ∧ μ (PB + 8) = r ∧
    μ (PB + 11) = ((SIDE + ix (s g) * w : ℕ) : ℤ) ∧ μ (PB + 12) = ((CLS + 1 + g * w : ℕ) : ℤ) ∧
    ∀ a, a < PB ∨ PB + 16 ≤ a →
      μ a = sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (g * w + r) a

/-- The outer invariant: `g` rounds done. -/
def sr2lnkrtEdClOI (PB nT GS REC SIDE CLS w : ℕ) (s ix : ℕ → ℕ) (μ₀ : ℕ → ℤ) (g : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  Sr2lnkrtEdClC PB nT GS REC SIDE CLS w g μ ∧
    ∀ a, a < PB ∨ PB + 16 ≤ a →
      μ a = sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (g * w) a

/-- The inner continuation. -/
def sr2lnkrtEdClQ (PB nT GS REC SIDE CLS w : ℕ) (s ix : ℕ → ℕ) (μ₀ : ℕ → ℤ) (g r : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  sr2lnkrtEdClII PB nT GS REC SIDE CLS w s ix μ₀ g (r + 1) (Function.update μ (PB + 8) ((r : ℤ) + 1))

section Steps

variable {lim : Limits} {PB nT GS REC SIDE CLS w : ℕ} {s ix : ℕ → ℕ} {μ₀ : ℕ → ℤ}

theorem sr2lnkrtEdCl_C_of {g : ℕ} {μ μ' : ℕ → ℤ} (h : Sr2lnkrtEdClC PB nT GS REC SIDE CLS w g μ)
    (k : ∀ x ∈ [0, 1, 2, 3, 4, 6, 7], μ' (PB + x) = μ (PB + x)) :
    Sr2lnkrtEdClC PB nT GS REC SIDE CLS w g μ' := by
  obtain ⟨c0, c1, c2, c3, c4, c6, c7⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at k
  obtain ⟨k0, k1, k2, k3, k4, k6, k7⟩ := k
  exact ⟨k0.trans c0, k1.trans c1, k2.trans c2, k3.trans c3, k4.trans c4, k6.trans c6, k7.trans c7⟩

theorem sr2lnkrtEdCl_inT (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lnkrtEdClIn μ = 70 := by
  simp [sr2lnkrtEdClIn, seqL, sr2lnkreiT, Sr2lkriIns.T]

set_option maxHeartbeats 2000000 in
/-- **One copied word.** -/
theorem sr2lnkrtEdCl_inner (H : Sr2lnkrtEdClL lim PB nT GS REC SIDE CLS w s ix μ₀) {g r : ℕ}
    (hg : g < nT) (hr : r < w) {μ : ℕ → ℤ}
    (hI : sr2lnkrtEdClII PB nT GS REC SIDE CLS w s ix μ₀ g r μ) :
    sr2lnkreiOk lim.word lim.space PB 16 sr2lnkrtEdClIn μ ∧ sr2lnkreiT PB sr2lnkrtEdClIn μ ≤ 70 ∧
      sr2lnkrtEdClII PB nT GS REC SIDE CLS w s ix μ₀ g (r + 1)
        (Function.update (sr2lnkreiRun PB sr2lnkrtEdClIn μ) (PB + 8) ((r : ℤ) + 1)) := by
  obtain ⟨hC, h8, h11, h12, hout⟩ := hI
  have o1 := H.o1; have o4 := H.o4; have o7 := H.o7 g hg; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) sw
  have hgw : g * w + r < nT * w := by nlinarith
  suffices main : sr2lnkreiOk lim.word lim.space PB 16 sr2lnkrtEdClIn μ ∧
      sr2lnkrtEdClQ PB nT GS REC SIDE CLS w s ix μ₀ g r (sr2lnkreiRun PB sr2lnkrtEdClIn μ) from
    ⟨main.1, (sr2lnkrtEdCl_inT μ).le, main.2⟩
  have h0 : Sr2lnkrtEdVw PB 16 μ (fun x => μ (PB + x))
      (sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (g * w + r)) := ⟨fun _ _ => rfl, hout⟩
  unfold sr2lnkrtEdClIn
  refine sr2lnkrtEdVw_insA (Q := sr2lnkrtEdClQ PB nT GS REC SIDE CLS w s ix μ₀ g r) h0
    (.add 13 11 8)
    (by simp [Sr2lkriIns.offs]) ?_ fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, h11, h8]
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by push_cast; omega) (hNW (SIDE + ix (s g) * w + w) o7)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, h11, h8] at e1 k1
  refine sr2lnkrtEdVw_ldA h1 14 13 (by norm_num) (by norm_num) (SIDE + ix (s g) * w + r)
    (by rw [e1]; push_cast; ring) (Or.inr (by omega)) (show SIDE + ix (s g) * w + r < lim.space by omega)
    fun μ2 bc2 h2 e2 k2 => ?_
  rw [sr2lnkrtEdClN_low (Or.inr (by nlinarith))] at e2
  refine sr2lnkrtEdVw_insA h2 (.add 15 12 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, k2 12 (by norm_num), k1 12 (by norm_num), h12,
      k2 8 (by norm_num), k1 8 (by norm_num), h8]
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by push_cast; nlinarith) (hNW PB (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k2 12 (by norm_num), k1 12 (by norm_num), h12,
    k2 8 (by norm_num), k1 8 (by norm_num), h8] at e3 k3
  refine sr2lnkrtEdVw_stA h3 15 14 (by norm_num) (by norm_num) (CLS + 1 + (g * w + r))
    (by rw [e3]; push_cast; ring) (Or.inl (by nlinarith))
    (show CLS + 1 + (g * w + r) < lim.space by nlinarith) fun μ4 h4 => ?_
  refine sr2lnkrtEdVw_nil ?_
  rw [k3 14 (by norm_num), e2] at h4
  have kk : ∀ x, x ≠ 13 → x ≠ 14 → x ≠ 15 → x < 16 → μ4 (PB + x) = μ (PB + x) :=
    fun x a b c d => by rw [h4.1 x d, k3 x c, k2 x b, k1 x a]
  have hw0 : 0 < w := by omega
  have hdv : (g * w + r) / w = g := by
    rw [show g * w + r = r + w * g by ring, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hr,
      zero_add]
  have hmd : (g * w + r) % w = r := by
    rw [show g * w + r = r + w * g by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨sr2lnkrtEdCl_C_of hC ?_, by simp, ?_, ?_, fun a ha => ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [Function.update_of_ne (by omega)]
    exact kk x (by omega) (by omega) (by omega) (by omega)
  · rw [Function.update_of_ne (by omega), kk 11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), h11]
  · rw [Function.update_of_ne (by omega), kk 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), h12]
  · rw [Function.update_of_ne (by omega), h4.2 a ha,
      show g * w + (r + 1) = g * w + r + 1 by ring, ← sr2lnkrtEdClN_succ, hdv, hmd]

end Steps


/-! ## 3. One group -/

/-- `T` of a sequence with a last element. -/
theorem sr2lnkrtEdLp_snocT (PB : ℕ) : ∀ (l : List Sr2lnkreiP) (q : Sr2lnkreiP) (μ : ℕ → ℤ),
    sr2lnkreiT PB (seqL (l ++ [q])) μ =
      sr2lnkreiT PB (seqL l) μ + sr2lnkreiT PB q (sr2lnkreiRun PB (seqL l) μ)
  | [], q, μ => by simp [seqL, sr2lnkreiT, sr2lnkreiRun]
  | p :: l, q, μ => by
    simp only [List.cons_append, seqL, sr2lnkreiT, sr2lnkreiRun]
    rw [sr2lnkrtEdLp_snocT PB l q]; ring

theorem sr2lnkrtEdLp_snocOk {W : ℤ} {S PB D : ℕ} : ∀ (l : List Sr2lnkreiP) (q : Sr2lnkreiP)
    (μ : ℕ → ℤ), sr2lnkreiOk W S PB D (seqL (l ++ [q])) μ → sr2lnkreiOk W S PB D (seqL l) μ
  | [], _, _, _ => trivial
  | _ :: l, q, _, h => ⟨h.1, sr2lnkrtEdLp_snocOk l q _ h.2⟩

/-- The prefix of a group round. -/
def sr2lnkrtEdClPre : List Sr2lnkreiP :=
  [.ins (.add 9 1 7), .ld 9 9, .ins (.mulc 9 9 8), .ins (.add 9 9 2), .ins (.addc 9 9 1),
    .ld 10 9, .ins (.mul 11 10 6), .ins (.add 11 11 3), .ins (.mul 12 7 6), .ins (.add 12 12 4),
    .ins (.addc 12 12 1)]

theorem sr2lnkrtEdCl_body_eq :
    sr2lnkrtEdClBody = seqL (sr2lnkrtEdClPre ++ [.loop 8 6 sr2lnkrtEdClIn]) := rfl

theorem sr2lnkrtEdCl_bodyT {W : ℤ} {S PB : ℕ} {μ : ℕ → ℤ} {w : ℕ}
    (hok : sr2lnkreiOk W S PB 16 sr2lnkrtEdClBody μ) (h6 : μ (PB + 6) = w) :
    sr2lnkreiT PB sr2lnkrtEdClBody μ ≤ 235 + 100 * w := by
  rw [sr2lnkrtEdCl_body_eq] at hok ⊢
  have hpre := sr2lnkrtEdLp_snocOk _ _ _ hok
  have hk : sr2lnkreiRun PB (seqL sr2lnkrtEdClPre) μ (PB + 6) = μ (PB + 6) :=
    sr2lnkrei_keep (by norm_num) _ μ
      (by simp [sr2lnkrtEdClPre, seqL, Wf, Sr2lkriIns.offs])
      (by simp [sr2lnkrtEdClPre, seqL, wr, Sr2lkriIns.o]) hpre
  rw [sr2lnkrtEdLp_snocT]
  have h1 : sr2lnkreiT PB (seqL sr2lnkrtEdClPre) μ = 195 := by
    simp [sr2lnkrtEdClPre, seqL, sr2lnkreiT, Sr2lkriIns.T]
  simp only [sr2lnkreiT, sr2lnkrtEdCl_inT, sum_const, card_range, smul_eq_mul, hk, h6,
    Int.toNat_natCast, h1]
  omega

/-- The outer continuation. -/
def sr2lnkrtEdClQ2 (PB nT GS REC SIDE CLS w : ℕ) (s ix : ℕ → ℕ) (μ₀ : ℕ → ℤ) (g : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  sr2lnkrtEdClOI PB nT GS REC SIDE CLS w s ix μ₀ (g + 1) (Function.update μ (PB + 7) ((g : ℤ) + 1))

section Outer

variable {lim : Limits} {PB nT GS REC SIDE CLS w : ℕ} {s ix : ℕ → ℕ} {μ₀ : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **One group.** -/
theorem sr2lnkrtEdCl_outer (H : Sr2lnkrtEdClL lim PB nT GS REC SIDE CLS w s ix μ₀) {g : ℕ}
    (hg : g < nT) {μ : ℕ → ℤ} (hI : sr2lnkrtEdClOI PB nT GS REC SIDE CLS w s ix μ₀ g μ) :
    sr2lnkreiOk lim.word lim.space PB 16 sr2lnkrtEdClBody μ ∧
      sr2lnkreiT PB sr2lnkrtEdClBody μ ≤ 235 + 100 * w ∧
      sr2lnkrtEdClOI PB nT GS REC SIDE CLS w s ix μ₀ (g + 1)
        (Function.update (sr2lnkreiRun PB sr2lnkrtEdClBody μ) (PB + 7) ((g : ℤ) + 1)) := by
  obtain ⟨hC, hout⟩ := hI
  have hC' := hC
  obtain ⟨c0, c1, c2, c3, c4, c6, c7⟩ := hC'
  have o1 := H.o1; have o2 := H.o2; have o3 := H.o3; have o4 := H.o4; have o5 := H.o5
  have o6 := H.o6 g hg; have o7 := H.o7 g hg; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) sw
  have hgw : g * w + w ≤ nT * w := by nlinarith
  suffices main : sr2lnkreiOk lim.word lim.space PB 16 sr2lnkrtEdClBody μ ∧
      sr2lnkrtEdClQ2 PB nT GS REC SIDE CLS w s ix μ₀ g (sr2lnkreiRun PB sr2lnkrtEdClBody μ) from
    ⟨main.1, sr2lnkrtEdCl_bodyT main.1 c6, main.2⟩
  have h0 : Sr2lnkrtEdVw PB 16 μ (fun x => μ (PB + x))
      (sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (g * w)) := ⟨fun _ _ => rfl, hout⟩
  have hlow : ∀ a, PB + 16 ≤ a →
      sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (g * w) a = μ₀ a :=
    fun a ha => sr2lnkrtEdClN_low (Or.inr (by omega))
  unfold sr2lnkrtEdClBody
  -- 1. 9 := GS + g
  refine sr2lnkrtEdVw_insA (Q := sr2lnkrtEdClQ2 PB nT GS REC SIDE CLS w s ix μ₀ g) h0
    (.add 9 1 7) (by simp [Sr2lkriIns.offs]) ?_ fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c1, c7]
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; omega) (hNW _ o5)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c1, c7] at e1 k1
  -- 2. 9 := s g
  refine sr2lnkrtEdVw_ldA h1 9 9 (by norm_num) (by norm_num) (GS + g)
    (by rw [e1]; push_cast; ring) (Or.inr (by omega)) (show GS + g < lim.space by omega)
    fun μ2 bc2 h2 e2 k2 => ?_
  rw [hlow _ (by omega), H.hs g hg] at e2
  -- 3. 9 := 8 s g
  refine sr2lnkrtEdVw_insA h2 (.mulc 9 9 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, e2]
    refine ⟨le_trans (by norm_num) (hNW 8 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; omega) (hNW _ o6)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e2] at e3 k3
  -- 4. 9 := REC + 8 s g
  refine sr2lnkrtEdVw_insA h3 (.add 9 9 2) (by simp [Sr2lkriIns.offs]) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · simp only [Sr2lkriIns.Ok, e3, k3 2 (by norm_num), k2 2 (by norm_num), k1 2 (by norm_num), c2]
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; omega) (hNW _ o6)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e3, k3 2 (by norm_num), k2 2 (by norm_num),
    k1 2 (by norm_num), c2] at e4 k4
  -- 5. 9 := REC + 8 s g + 1
  refine sr2lnkrtEdVw_insA h4 (.addc 9 9 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ5 bc5 h5 e5 k5 => ?_
  · simp only [Sr2lkriIns.Ok, e4]
    refine ⟨le_trans (by norm_num) (hNW 1 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; omega) (hNW _ o6)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e4] at e5 k5
  -- 6. 10 := ix (s g)
  refine sr2lnkrtEdVw_ldA h5 10 9 (by norm_num) (by norm_num) (REC + 8 * s g + 1)
    (by rw [e5]; push_cast; ring) (Or.inr (by omega))
    (show REC + 8 * s g + 1 < lim.space by omega) fun μ6 bc6 h6 e6 k6 => ?_
  rw [hlow _ (by omega), H.hix g hg] at e6
  have k6' : ∀ x, x ≠ 9 → x ≠ 10 → bc6 x = μ (PB + x) := fun x a b => by
    rw [k6 x b, k5 x a, k4 x a, k3 x a, k2 x a, k1 x a]
  -- 7. 11 := ix * w
  refine sr2lnkrtEdVw_insA h6 (.mul 11 10 6) (by simp [Sr2lkriIns.offs]) ?_
    fun μ7 bc7 h7 e7 k7 => ?_
  · simp only [Sr2lkriIns.Ok, e6, k6' 6 (by norm_num) (by norm_num), c6]
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; nlinarith) (hNW _ o7)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e6, k6' 6 (by norm_num) (by norm_num), c6] at e7 k7
  -- 8. 11 := SIDE + ix * w
  refine sr2lnkrtEdVw_insA h7 (.add 11 11 3) (by simp [Sr2lkriIns.offs]) ?_
    fun μ8 bc8 h8 e8 k8 => ?_
  · simp only [Sr2lkriIns.Ok, e7, k7 3 (by norm_num), k6' 3 (by norm_num) (by norm_num), c3]
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by push_cast; nlinarith) (hNW _ o7)
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e7, k7 3 (by norm_num),
    k6' 3 (by norm_num) (by norm_num), c3] at e8 k8
  -- 9. 12 := g * w
  refine sr2lnkrtEdVw_insA h8 (.mul 12 7 6) (by simp [Sr2lkriIns.offs]) ?_
    fun μ9 bc9 h9 e9 k9 => ?_
  · simp only [Sr2lkriIns.Ok, k8 7 (by norm_num), k7 7 (by norm_num),
      k6' 7 (by norm_num) (by norm_num), c7, k8 6 (by norm_num), k7 6 (by norm_num),
      k6' 6 (by norm_num) (by norm_num), c6]
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by nlinarith) (hNW PB (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k8 7 (by norm_num), k7 7 (by norm_num),
      k6' 7 (by norm_num) (by norm_num), c7, k8 6 (by norm_num), k7 6 (by norm_num),
      k6' 6 (by norm_num) (by norm_num), c6] at e9 k9
  -- 10. 12 := CLS + g * w
  refine sr2lnkrtEdVw_insA h9 (.add 12 12 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ10 bc10 h10 e10 k10 => ?_
  · simp only [Sr2lkriIns.Ok, e9, k9 4 (by norm_num), k8 4 (by norm_num), k7 4 (by norm_num),
      k6' 4 (by norm_num) (by norm_num), c4]
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by nlinarith) (hNW PB (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e9, k9 4 (by norm_num), k8 4 (by norm_num),
    k7 4 (by norm_num), k6' 4 (by norm_num) (by norm_num), c4] at e10 k10
  -- 11. 12 := CLS + 1 + g * w
  refine sr2lnkrtEdVw_insA h10 (.addc 12 12 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ11 bc11 h11 e11 k11 => ?_
  · simp only [Sr2lkriIns.Ok, e10]
    refine ⟨le_trans (by norm_num) (hNW 1 (by omega)), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by push_cast; nlinarith) (hNW PB (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e10] at e11 k11
  have kf : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x < 16 → μ11 (PB + x) = μ (PB + x) :=
    fun x a b c d hx => by
      rw [h11.1 x hx, k11 x d, k10 x d, k9 x d, k8 x c, k7 x c, k6' x a b]
  have f11 : μ11 (PB + 11) = ((SIDE + ix (s g) * w : ℕ) : ℤ) := by
    rw [h11.1 11 (by norm_num), k11 11 (by norm_num), k10 11 (by norm_num),
      k9 11 (by norm_num), e8]; push_cast; ring
  have f12 : μ11 (PB + 12) = ((CLS + 1 + g * w : ℕ) : ℤ) := by
    rw [h11.1 12 (by norm_num), e11]; push_cast; ring
  -- the inner loop
  have hII0 : sr2lnkrtEdClII PB nT GS REC SIDE CLS w s ix μ₀ g 0
      (Function.update μ11 (PB + 8) 0) := by
    refine ⟨sr2lnkrtEdCl_C_of hC ?_, by simp, ?_, ?_, fun a ha => ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [Function.update_of_ne (by omega)]
      exact kf x (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [Function.update_of_ne (by omega), f11]
    · rw [Function.update_of_ne (by omega), f12]
    · rw [Function.update_of_ne (by omega), h11.2 a ha, add_zero]
  have hw6 : μ11 (PB + 6) = w := by
    rw [kf 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c6]
  obtain ⟨lok, lI, -⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 16) (K := 70)
    (fun r μ' => sr2lnkrtEdClII PB nT GS REC SIDE CLS w s ix μ₀ g r μ') hw6
    (le_trans (by push_cast; omega) (hNW _ o7)) hII0
    (fun r hr μ' h => sr2lnkrtEdCl_inner H hg hr h)
  refine sr2lnkrtEdVw_cons lok (sr2lnkrtEdVw_nil ?_)
  obtain ⟨lC, -, -, -, lout⟩ := lI
  obtain ⟨l0, l1, l2, l3, l4, l6, l7⟩ := lC
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by omega), l0]
  · rw [Function.update_of_ne (by omega), l1]
  · rw [Function.update_of_ne (by omega), l2]
  · rw [Function.update_of_ne (by omega), l3]
  · rw [Function.update_of_ne (by omega), l4]
  · rw [Function.update_of_ne (by omega), l6]
  · rw [Function.update_of_ne (by omega), lout a ha, add_mul, one_mul]

end Outer


/-! ## 4. The gather -/

section Run

variable {lim : Limits} {PB nT GS REC SIDE CLS w : ℕ} {s ix : ℕ → ℕ} {μ₀ : ℕ → ℤ}

/-- The input of the gather: the arguments at the block base, the layout outside. -/
structure Sr2lnkrtEdClIn' (PB nT GS REC SIDE CLS w : ℕ) (μ₀ μ : ℕ → ℤ) : Prop where
  a0 : μ (PB + 0) = nT
  a1 : μ (PB + 1) = GS
  a2 : μ (PB + 2) = REC
  a3 : μ (PB + 3) = SIDE
  a4 : μ (PB + 4) = CLS
  out : ∀ a, a < PB ∨ PB + 16 ≤ a → μ a = μ₀ a

/-- **The gather (block level).** -/
theorem sr2lnkrtEdCl_run (H : Sr2lnkrtEdClL lim PB nT GS REC SIDE CLS w s ix μ₀) {μ : ℕ → ℤ}
    (hin : Sr2lnkrtEdClIn' PB nT GS REC SIDE CLS w μ₀ μ) (h6 : μ (PB + 6) = w) :
    sr2lnkreiOk lim.word lim.space PB 16 sr2lnkrtEdClP μ ∧
      (∀ a, a < PB ∨ PB + 16 ≤ a → sr2lnkreiRun PB sr2lnkrtEdClP μ a =
        Function.update (sr2lnkrtEdClN μ₀ CLS SIDE w (fun q => ix (s q)) (nT * w)) CLS (nT : ℤ) a) ∧
      sr2lnkreiT PB sr2lnkrtEdClP μ ≤ 45 + (265 + 100 * w) * nT := by
  obtain ⟨a0, a1, a2, a3, a4, hout⟩ := hin
  have o1 := H.o1; have o2 := H.o2; have o5 := H.o5; have sw := H.sw
  have h0 : sr2lnkrtEdClOI PB nT GS REC SIDE CLS w s ix μ₀ 0 (Function.update μ (PB + 7) 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega), a0]
    · rw [Function.update_of_ne (by omega), a1]
    · rw [Function.update_of_ne (by omega), a2]
    · rw [Function.update_of_ne (by omega), a3]
    · rw [Function.update_of_ne (by omega), a4]
    · rw [Function.update_of_ne (by omega), h6]
    · rw [Function.update_of_ne (by omega), hout a ha, zero_mul,
        sr2lnkrtEdClN_low (by omega)]
  obtain ⟨lok, ⟨lC, lout⟩, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 16)
    (K := 235 + 100 * w) (fun g μ' => sr2lnkrtEdClOI PB nT GS REC SIDE CLS w s ix μ₀ g μ') a0
    (le_trans (show (nT : ℤ) + 1 ≤ ((GS + nT : ℕ) : ℤ) by push_cast; omega)
      (le_trans (by exact_mod_cast o5) sw)) h0
    (fun g hg μ' h => sr2lnkrtEdCl_outer H hg h)
  have hRun : sr2lnkreiRun PB sr2lnkrtEdClP μ =
      sr2lnkreiRun PB (.st 4 0) (sr2lnkreiRun PB (.loop 7 0 sr2lnkrtEdClBody) μ) := rfl
  have hT : sr2lnkreiT PB sr2lnkrtEdClP μ =
      sr2lnkreiT PB (.loop 7 0 sr2lnkrtEdClBody) μ + (15 + 0) := rfl
  have hE : (sr2lnkreiRun PB (.loop 7 0 sr2lnkrtEdClBody) μ (PB + 4)).toNat = CLS := by
    rw [lC.c4]; simp
  refine ⟨⟨lok, ⟨?_, trivial⟩⟩, fun a ha => ?_, ?_⟩
  · simp only [sr2lnkreiOk]
    rw [hE, lC.c4]
    exact ⟨by positivity, by omega, Or.inl (by omega)⟩
  · rw [hRun]
    generalize sr2lnkreiRun PB (.loop 7 0 sr2lnkrtEdClBody) μ = L at hE lC lout ⊢
    simp only [sr2lnkreiRun]
    rw [hE, lC.c0]
    by_cases e : a = CLS
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e, lout a ha]
  · rw [hT]; nlinarith

end Run

/-! ## 5. The procedure -/

/-- **The gather procedure.** Args `[nT, GS, REC, SIDE, CLS, PB, w]`. -/
def sr2lnkrtEdClProc (z iDiv iPow iLog : ℕ) : Stmt :=
  sr2lnkrtEdBw 7 5 z iDiv iPow iLog 0 sr2lnkrtEdClP

section Meets

variable {lim : Limits} {P : Program} {dp : ℕ}

/-- **The gather procedure meets its specification**: after it, `CLS[0] = nT` and
`CLS[1 + g·w + r] = SIDE[ix (s g)·w + r]` (`sr2lnkrtEdClN_get`); the rest below `PB` and above
`PB + 16` is unchanged. -/
theorem sr2lnkrtEdCl_meets {p z iDiv iPow iLog PB nT GS REC SIDE CLS w : ℕ} {s ix : ℕ → ℕ}
    {μ : ℕ → ℤ} (hp : P[p]? = some (sr2lnkrtEdClProc z iDiv iPow iLog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hz : 7 ≤ z)
    (H : Sr2lnkrtEdClL lim PB nT GS REC SIDE CLS w s ix μ) (hd : dp < lim.depth) :
    Meets lim P p dp [(nT : ℤ), GS, REC, SIDE, CLS, PB, w] μ (125 + (265 + 100 * w) * nT)
      fun _ μ' => ∀ a, a < PB ∨ PB + 16 ≤ a →
        μ' a = Function.update (sr2lnkrtEdClN μ CLS SIDE w (fun q => ix (s q)) (nT * w)) CLS
          (nT : ℤ) a := by
  have hin : Sr2lnkrtEdClIn' PB nT GS REC SIDE CLS w μ
      (sr2lnkrtEdIn PB [(nT : ℤ), GS, REC, SIDE, CLS, PB, w] μ) :=
    ⟨sr2lnkrtEd_in_get (by simp), sr2lnkrtEd_in_get (by simp), sr2lnkrtEd_in_get (by simp),
      sr2lnkrtEd_in_get (by simp), sr2lnkrtEd_in_get (by simp),
      fun a ha => sr2lnkrtEd_in_out (by simp; omega)⟩
  have h6 : sr2lnkrtEdIn PB [(nT : ℤ), GS, REC, SIDE, CLS, PB, w] μ (PB + 6) = w :=
    sr2lnkrtEd_in_get (by simp)
  obtain ⟨hok, hout, hT⟩ := sr2lnkrtEdCl_run H hin h6
  have := H.o1; have := H.o2; have := H.o5
  refine (sr2lnkrtEdBw_meets hp hdiv hpow hlog (by simp) (by norm_num) (by simp) hz (D := 16)
    (by norm_num) (by norm_num) (by omega) H.sw hd sr2lnkrtEdCl_wf hok).mono ?_ ?_
  · unfold sr2lnkrtEdBwT; omega
  · rintro res μ' ⟨rfl, -⟩
    exact hout

end Meets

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
# Nested kind RAM, edge writer: the tail procedure (`ModSr2LayNestedKindRamEdTl`)

Prefix `sr2lnkrtEdTl`. `sr2lnkrtEdTlBody iSort iScan iCls`, args
`[m, REC, SIDE, EDG, OUTC, w, PB, GS, WS]` (`w = 1 + nb`). Phase A has left
* the 8-word rows `sr2lnkrtEdSrRow key lw kw (x, i)` of a list `ys` of `(edge, side index)` pairs at `REC`;
* the side row `(pop, sig…)` of the tuple of `x` at `SIDE + i·w`, for every `(x, i) ∈ ys`.
The tail then
* sorts the rows (`h2q3sSortBody`, workspace `WS`);
* scans them (`sr2lnkrtEdScProc`): edge table at `EDG`, group starts at `GS`, block at `PB`;
* sets `CLS = EDG + 1 + 5m`, `OUTC := CLS`;
* gathers the class rows (`sr2lnkrtEdClProc`);
* returns `END = CLS + 1 + nT·w`.

**`sr2lnkrtEdTl_meets`**: `Sr2lcEdgesLoc μ' EDG CLS nb END` holds with
`etup x = idxOf trips (EdgeT x)` and class list `trips.map (popF, sigF)`. Memory below `EDG`,
except `OUTC`, is unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The tail of the edge writer.** Args `[m, REC, SIDE, EDG, OUTC, w, PB, GS, WS]`; locals `9`
(ignored), `10 nT`, `11 CLS`. -/
def sr2lnkrtEdTlBody (iSort iScan iCls : ℕ) : Stmt :=
  .call iSort [v 0, k 8, v 1, v 8] 9 ;;
  .call iScan [v 0, v 1, v 3, v 7, v 6] 10 ;;
  .set 11 (v 3 +' k 1 +' k 5 *' v 0) ;;
  .store (v 4) (v 11) ;;
  .call iCls [v 10, v 7, v 1, v 2, v 11, v 6, v 5] 9 ;;
  .set 0 (v 11 +' k 1 +' v 10 *' v 5)

/-- The sort time bound. -/
def sr2lnkrtEdTlS (m : ℕ) : ℕ := 500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1))

/-- Time of `sr2lnkrtEdTlBody`. -/
def sr2lnkrtEdTlT (m nb : ℕ) : ℕ :=
  sr2lnkrtEdTlS m + (145 + 530 * m) + (125 + (365 + 100 * nb) * m) + 100

/-- The layout of the tail. -/
structure Sr2lnkrtEdTlL (lim : Limits) {E : Type} (ys : List (E × ℕ)) (row : E × ℕ → List ℤ)
    (nb m REC SIDE EDG OUTC PB GS WS NS : ℕ) (μ : ℕ → ℤ) : Prop where
  std : Std lim
  len : ys.length = m
  rl : ∀ p ∈ ys, (row p).length = 8
  seg : Seg μ REC (ys.map row).flatten
  ix : ∀ p ∈ ys, p.2 < NS
  wd : ∀ p ∈ ys, ∀ f < 8, |(row p).getD f 0| ≤ lim.word
  o0 : OUTC < EDG
  o1 : EDG + 2 + (6 + nb) * m ≤ PB
  o2 : PB + 16 ≤ REC
  o3 : REC + 8 * m ≤ GS
  o4 : GS + m ≤ WS
  o5 : WS + 8 * m ≤ SIDE
  o6 : SIDE + NS * (1 + nb) ≤ lim.space

section Meets

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {B : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The tail of the edge writer meets its specification.** -/
theorem sr2lnkrtEdTl_meets {lim : Limits} {P : Program} {p dp iSort iScan iCls z iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdTlBody iSort iScan iCls))
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hscan : P[iScan]? = some (sr2lnkrtEdScProc z iDiv iPow iLog))
    (hcls : P[iCls]? = some (sr2lnkrtEdClProc z iDiv iPow iLog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hz : 7 ≤ z)
    (lw kw : Sr2lcEdge numR numJ nPv → ℤ) {ys : List (Sr2lcEdge numR numJ nPv × ℕ)}
    (hnd : (ys.map Prod.fst).Nodup) (hset : (ys.map Prod.fst).toFinset = sr2lcEdges inst π F)
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y))
    (popF : Bool × ℕ × ℕ × ℕ → ℕ) (sigF : Bool × ℕ × ℕ × ℕ → List ℕ) {nb : ℕ}
    (hsig : ∀ e ∈ sr2lnktTrips Γ t fp Y inst π F, (sigF e).length = nb)
    {m REC SIDE EDG OUTC PB GS WS NS : ℕ} {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdTlL lim ys
      (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
      nb m REC SIDE EDG OUTC PB GS WS NS μ)
    (hside : ∀ q ∈ ys, ∀ r < 1 + nb, μ (SIDE + q.2 * (1 + nb) + r) =
      ((popF (sr2lnktEdgeT Γ t fp Y π q.1) : ℤ) ::
        (sigF (sr2lnktEdgeT Γ t fp Y π q.1)).map (fun u : ℕ => (u : ℤ))).getD r 0)
    (hd : dp + 1 < lim.depth) :
    Meets lim P p dp [(m : ℤ), REC, SIDE, EDG, OUTC, ((1 + nb : ℕ) : ℤ), PB, GS, WS] μ
      (sr2lnkrtEdTlT m nb) fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧
        μ' OUTC = (CLS : ℤ) ∧ CLS = EDG + 1 + 5 * m ∧
        END = CLS + 1 + (sr2lnktTrips Γ t fp Y inst π F).length * (1 + nb) ∧
        Sr2lcEdgesLoc μ' EDG CLS nb END inst π F
          (fun x => (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x))
          ((sr2lnktTrips Γ t fp Y inst π F).map fun e => (popF e, sigF e)) ∧
        ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a := by
  set row := sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw
    with hrow
  set trips := sr2lnktTrips Γ t fp Y inst π F with htrips
  have o0 := H.o0; have o1 := H.o1; have o2 := H.o2; have o3 := H.o3; have o4 := H.o4
  have o5 := H.o5; have o6 := H.o6
  have hsw := H.std.space_le
  have hc100 := H.std.const_le
  have hm1 : m ≤ (6 + nb) * m := Nat.le_mul_of_pos_left _ (by omega)
  have hmw : m * (1 + nb) ≤ (6 + nb) * m := by nlinarith
  have h6 : (6 + nb) * m = 5 * m + m * (1 + nb) := by ring
  have hspZ : ((SIDE : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show SIDE ≤ lim.space by nlinarith)
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdTlBody
  -- the sort
  have hS := sr2lkrtSort_meets (P := P) (d := dp + 1) hsort H.std (m := m) (a := REC) (ws := WS)
    (rows := ys.map row) (by rw [List.length_map, H.len])
    (fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact H.rl q hq) H.seg (by omega)
    (by omega) (by push_cast; omega)
  refine Ends.callToThen hS (fun r1 μ1 ⟨hk1, hseg1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  -- the glue
  obtain ⟨ps, hsorted, hperm, R⟩ := sr2lnkrtEdTl_glue (Γ := Γ) (t := t) (fp := fp) (Y := Y)
    lw kw hnd hset hB
  rw [← hrow] at hsorted R
  rw [hsorted] at hseg1
  set rec : ℕ → ℕ → ℤ := fun q f => ((ps.map row).getD q []).getD f 0 with hrec
  have hpl : ps.length = m := by rw [hperm.length_eq, H.len]
  have hmemps : ∀ q (hq : q < ps.length), ps[q] ∈ ys := fun q hq =>
    hperm.subset (List.getElem_mem hq)
  have hrecq : ∀ q (hq : q < ps.length) f, rec q f = (row ps[q]).getD f 0 := fun q hq f => by
    simp [hrec, List.getD_eq_getElem?_getD, hq]
  have hrecμ : ∀ q < m, ∀ f < 8, μ1 (REC + 8 * q + f) = rec q f := fun q hq f hf => by
    rw [sr2lnkrtEdSr_seg_get hseg1 (fun r hr => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hr; exact H.rl q' (hperm.subset hq'))
      (by rw [List.length_map]; omega) hf]
    rw [hrecq q (by omega)]; simp
  -- the scan
  have HS : Sr2lnkrtEdScL lim PB rec m REC EDG GS μ1 := by
    refine ⟨hrecμ, fun q hq f hf => ?_, by omega, by omega, by omega, by omega, hsw⟩
    rw [hrecq q (by omega)]
    exact H.wd _ (hmemps q (by omega)) f hf
  have hSc := sr2lnkrtEdSc_meets (P := P) (dp := dp + 1) hscan hdiv hpow hlog (by omega) HS
    (by omega)
  refine Ends.callToThen hSc (fun r2 μ2 ⟨hr2, hk2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  subst hr2
  set nT := sr2lnkrtEdScC rec m with hnT
  have hnTm : nT ≤ m := sr2lnkrtEdSc_C_le rec m
  have hnTt : nT = trips.length := by
    have := sr2lnkrtEdGl_nT R; rw [List.length_map, hpl] at this; exact this
  set CLS := EDG + 1 + 5 * m with hCLS
  have hnTw : nT * (1 + nb) ≤ m * (1 + nb) := Nat.mul_le_mul_right _ hnTm
  refine Ends.setToThen ((CLS : ℕ) : ℤ) ?_ (by simp [frame, abs_le]; push_cast; omega)
    (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  refine Ends.storeToThen OUTC ((CLS : ℕ) : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le]; omega) (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  have hOutlow : ∀ a, (a < EDG + 1 ∨ EDG + 1 + 5 * m ≤ a) → (a < GS ∨ GS + m ≤ a) →
      sr2lnkrtEdScOut rec μ1 EDG GS m a = μ1 a := sr2lnkrtEdScOut_low rec μ1 EDG GS m
  set Out := sr2lnkrtEdScOut rec μ1 EDG GS m with hOut
  set μ3 := Function.update μ2 OUTC (CLS : ℤ) with hμ3
  -- memory after the scan
  have hm2 : ∀ a, (a < PB ∨ PB + 15 ≤ a) → a ≠ OUTC →
      μ3 a = Function.update Out EDG (m : ℤ) a := fun a h1 h2 => by
    rw [hμ3, Function.update_of_ne h2, hk2 a h1]
  -- the starts
  have hGS : EDG + 1 + 5 * m ≤ GS := by omega
  have hstart : ∀ g < nT, ∃ i < m, sr2lnkrtEdScS rec i ∧ sr2lnkrtEdScC rec i = g ∧
      μ3 (GS + g) = (i : ℤ) := fun g hg => by
    obtain ⟨i, hi, hs, hc⟩ := sr2lnkrtEdGl_reach rec m g hg
    refine ⟨i, hi, hs, hc, ?_⟩
    rw [hm2 _ (Or.inr (by omega)) (by omega), Function.update_of_ne (by omega), ← hc]
    exact sr2lnkrtEdOu_GS rec μ1 EDG GS hGS i hi hs
  set s : ℕ → ℕ := fun g => (μ3 (GS + g)).toNat with hs
  set ix : ℕ → ℕ := fun q => (ps.map Prod.snd).getD q 0 with hix
  have hsg : ∀ g < nT, ∃ i < m, sr2lnkrtEdScS rec i ∧ sr2lnkrtEdScC rec i = g ∧ s g = i :=
    fun g hg => by
      obtain ⟨i, hi, h1, h2, h3⟩ := hstart g hg
      exact ⟨i, hi, h1, h2, by simp only [hs, h3, Int.toNat_natCast]⟩
  have hixq : ∀ q (hq : q < ps.length), ix q = ps[q].2 := fun q hq => by
    simp [hix, List.getD_eq_getElem?_getD, hq]
  -- the gather
  have HC : Sr2lnkrtEdClL lim PB nT GS REC SIDE CLS (1 + nb) s ix μ3 := by
    refine ⟨fun g hg => ?_, fun g hg => ?_, by omega, by omega, by omega, by omega, by omega,
      fun g hg => ?_, fun g hg => ?_, hsw⟩
    · obtain ⟨i, -, -, -, h3⟩ := hsg g hg
      obtain ⟨i', -, -, -, h3'⟩ := hstart g hg
      rw [h3, h3']
      have : s g = i' := by simp only [hs, h3', Int.toNat_natCast]
      omega
    · obtain ⟨i, hi, -, -, h3⟩ := hsg g hg
      rw [h3, hm2 _ (Or.inr (by omega)) (by omega), Function.update_of_ne (by omega),
        hOutlow _ (Or.inr (by omega)) (Or.inl (by omega)),
        hrecμ i hi 1 (by norm_num), hrecq i (by omega), hixq i (by omega)]
      simp [hrow, sr2lnkrtEdSrRow]
    · obtain ⟨i, hi, -, -, h3⟩ := hsg g hg
      rw [h3]; omega
    · obtain ⟨i, hi, -, -, h3⟩ := hsg g hg
      rw [h3, hixq i (by omega)]
      have := H.ix _ (hmemps i (by omega))
      have : (ps[i].2 + 1) * (1 + nb) ≤ NS * (1 + nb) := Nat.mul_le_mul_right _ this
      nlinarith
  have hCl := (sr2lnkrtEdCl_meets (P := P) (dp := dp + 1) hcls hdiv hpow hlog hz HC
    (by omega)).mono (show 125 + (265 + 100 * (1 + nb)) * nT ≤ 125 + (365 + 100 * nb) * m by
      nlinarith) fun r μ' h => h
  refine Ends.callToThen hCl (fun r4 μ4 hk4 => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;>
          push_cast <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  have hEND : CLS + 1 + nT * (1 + nb) ≤ lim.space := by omega
  refine Ends.setTo (((CLS + 1 + nT * (1 + nb) : ℕ)) : ℤ) ?_
    (by
      have hE : ((CLS + 1 + nT * (1 + nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hEND
      have hX : (0 : ℤ) ≤ (nT : ℤ) * (1 + (nb : ℤ)) := by positivity
      simp [frame, abs_le]; push_cast at hE ⊢
      rw [abs_of_nonneg (by positivity)]
      refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩) (by unfold sr2lnkrtEdTlT sr2lnkrtEdTlS; light_time)
  dsimp only
  -- the result
  set Cl := sr2lnkrtEdClN μ3 CLS SIDE (1 + nb) (fun q => ix (s q)) (nT * (1 + nb)) with hCl
  have hk4' : ∀ a, a < CLS + 1 → μ4 a = if a = CLS then (nT : ℤ) else μ3 a := fun a ha => by
    rw [hk4 a (Or.inl (by omega))]
    by_cases e : a = CLS
    · subst e; simp
    · rw [Function.update_of_ne e, ite_cond_eq_false _ _ (eq_false e), hCl, sr2lnkrtEdClN_low (Or.inl ha)]
  refine ⟨CLS, CLS + 1 + nT * (1 + nb), by simp [frame], ?_, rfl, by rw [hnTt], ?_, ?_⟩
  · rw [hk4' OUTC (by omega), ite_cond_eq_false _ _ (eq_false (by omega)), hμ3, Function.update_self]
  · intro μ'' h''
    have hlen : (ps.map Prod.fst).length = m := by rw [List.length_map, hpl]
    refine sr2lnkrtEdTl_at R popF sigF hsig (fun q hq => ?_) ?_ (fun q hq => ?_) ?_
      (fun g hg => ?_)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hrecq q (by simpa using hq)] <;>
        simp [hrow, sr2lnkrtEdSrRow]
    · rw [h'' EDG le_rfl (by omega), hk4' EDG (by omega), ite_cond_eq_false _ _ (eq_false (by omega)),
        hm2 EDG (Or.inl (by omega)) (by omega), Function.update_self, hlen]
    · rw [hlen] at hq
      obtain ⟨e1, e2⟩ := sr2lnkrtEdOu_E rec μ1 EDG GS hGS q hq
      refine ⟨fun f hf => ?_, ?_⟩
      · rw [h'' _ (by omega) (by omega), hk4' _ (by omega), ite_cond_eq_false _ _ (eq_false (by omega)),
          hm2 _ (Or.inl (by omega)) (by omega), Function.update_of_ne (by omega)]
        exact e1 f hf
      · rw [h'' _ (by omega) (by omega), hk4' _ (by omega), ite_cond_eq_false _ _ (eq_false (by omega)),
          hm2 _ (Or.inl (by omega)) (by omega), Function.update_of_ne (by omega)]
        exact e2
    · rw [hlen, h'' CLS (by omega) (by omega), hk4' CLS (by omega), ite_cond_eq_true _ _ (eq_true rfl)]
    · rw [hlen] at hg
      obtain ⟨i, hi, h1, h2, h3⟩ := hsg g hg
      refine ⟨i, by rw [hlen]; exact hi, h1, h2, fun r hr => ?_⟩
      have hgw : g * (1 + nb) + r < nT * (1 + nb) := by nlinarith
      rw [h'' _ (by omega) (by omega), hk4 _ (Or.inl (by omega)),
        Function.update_of_ne (by omega), hCl, sr2lnkrtEdClN_get hg hr]
      rw [h3, hixq i (by omega)]
      have hiy : ps[i].2 < NS := H.ix _ (hmemps i (by omega))
      have hlt : SIDE + ps[i].2 * (1 + nb) + r < SIDE + NS * (1 + nb) := by nlinarith
      rw [hm2 _ (Or.inr (by omega)) (by omega), Function.update_of_ne (by omega),
        hOutlow _ (Or.inr (by omega)) (Or.inr (by omega)),
        hk1 _ (Or.inr (by omega)) (Or.inr (by omega)), hside _ (hmemps i (by omega)) r hr]
      simp only [List.getElem_map]
  · intro a ha1 ha2
    rw [hk4' a (by omega), ite_cond_eq_false _ _ (eq_false (by omega)), hm2 a (Or.inl (by omega)) ha2,
      Function.update_of_ne (by omega),
      hOutlow a (Or.inl (by omega)) (Or.inl (by omega)),
      hk1 a (Or.inl (by omega)) (Or.inl (by omega))]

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
# Shared-rows 2.8532298: S1b pure math, rotated group instances (`ModSr2BandMath`)

Rows of a batch are packed into groups `gof r`. Each row `r` is rotated by `ξ r`:
its requests by `−ξ r`, its right lists by `+ξ r`. The **group instance** has one row per group,
the distinct union of the rotated right lists of its rows, and the rotated *registered* requests.

* `sr2bdGroupInst_complete`: a true solution at a registered request is a group solution at the
  shifted read.
* `sr2bdGroupInst_sound`: probing the original list at a registered request restores a true
  solution (de-merge).
* `sr2bdGroupInst_deg_le`: the group degree at a shifted read is at most the own degree plus the
  interference `Σ_{r' ≠ r} deg(r', i, e − ξ r + ξ r')` of the other rows of the group. This is the
  edge cost (`PhaseEdge`) of the greedy phase rule.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nG : ℕ}

/-- Rows of group `g`: rows of the batch (`inB`) with `gof r = g`. -/
def sr2bdRowsOf (inB : Fin numR → Bool) (gof : Fin numR → Fin nG) (g : Fin nG) : Finset (Fin numR) :=
  Finset.univ.filter fun r => inB r = true ∧ gof r = g

/-- Group requests: the rotated registered requests of the rows of group `g` at column `i`. -/
def sr2bdGE (inB : Fin numR → Bool) (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) (g : Fin nG) (i : Fin numI) :
    Finset (ZMod (2 ^ w)) :=
  (sr2bdRowsOf inB gof g).biUnion fun r => (reg r i).image (· - ξ r)

/-- Group right list: the distinct union of the rotated right lists of the rows of group `g`. -/
def sr2bdGL (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool) (gof : Fin numR → Fin nG)
    (ξ : Fin numR → ZMod (2 ^ w)) (g : Fin nG) (j : Fin numJ) : Finset (ZMod (2 ^ w)) :=
  (sr2bdRowsOf inB gof g).biUnion fun r => (inst.L r j).image (· + ξ r)

/-- **The rotated group instance** of a batch (caps: the largest group masses). -/
def sr2bdGroupInst (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) : SrListInst nG numI numJ w where
  T := inst.T
  E := sr2bdGE inB gof ξ reg
  L := sr2bdGL inst inB gof ξ
  capA := Finset.univ.sup fun g => ∑ i, (sr2bdGE inB gof ξ reg g i).card
  capB := Finset.univ.sup fun g => ∑ j, (sr2bdGL inst inB gof ξ g j).card
  hcapA g := Finset.le_sup (f := fun g => ∑ i, (sr2bdGE inB gof ξ reg g i).card) (Finset.mem_univ g)
  hcapB g := Finset.le_sup (f := fun g => ∑ j, (sr2bdGL inst inB gof ξ g j).card)
    (Finset.mem_univ g)

theorem sr2bd_mem_rowsOf {inB : Fin numR → Bool} {gof : Fin numR → Fin nG} {g : Fin nG}
    {r : Fin numR} : r ∈ sr2bdRowsOf inB gof g ↔ inB r = true ∧ gof r = g := by
  simp [sr2bdRowsOf]

theorem sr2bd_mem_GL {inst : SrListInst numR numI numJ w} {inB : Fin numR → Bool}
    {gof : Fin numR → Fin nG} {ξ : Fin numR → ZMod (2 ^ w)} {g : Fin nG} {j : Fin numJ}
    {x : ZMod (2 ^ w)} :
    x ∈ sr2bdGL inst inB gof ξ g j ↔
      ∃ r, (inB r = true ∧ gof r = g) ∧ x - ξ r ∈ inst.L r j := by
  simp only [sr2bdGL, Finset.mem_biUnion, sr2bd_mem_rowsOf, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, l, hl, rfl⟩; exact ⟨r, hr, by simpa using hl⟩
  · rintro ⟨r, hr, hx⟩; exact ⟨r, hr, x - ξ r, hx, by ring⟩

theorem sr2bd_mem_GE {inB : Fin numR → Bool} {gof : Fin numR → Fin nG}
    {ξ : Fin numR → ZMod (2 ^ w)} {reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))}
    {g : Fin nG} {i : Fin numI} {x : ZMod (2 ^ w)} :
    x ∈ sr2bdGE inB gof ξ reg g i ↔ ∃ r, (inB r = true ∧ gof r = g) ∧ x + ξ r ∈ reg r i := by
  simp only [sr2bdGE, Finset.mem_biUnion, sr2bd_mem_rowsOf, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, e, he, rfl⟩; exact ⟨r, hr, by simpa using he⟩
  · rintro ⟨r, hr, hx⟩; exact ⟨r, hr, x + ξ r, hx, by ring⟩

/-- **Completeness.** A true solution at a registered request of a batch row is a solution of the
group instance at the shifted read `(gof r, i, e − ξ r)`. -/
theorem sr2bdGroupInst_complete {inst : SrListInst numR numI numJ w} {inB : Fin numR → Bool}
    {gof : Fin numR → Fin nG} {ξ : Fin numR → ZMod (2 ^ w)}
    {reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))} {s : SrSol numR numI numJ w}
    (hs : s ∈ srListSols inst) (hB : inB s.v = true) (hreg : s.d ∈ reg s.v s.i) :
    (⟨gof s.v, s.i, s.d - ξ s.v, s.j, s.l + ξ s.v⟩ : SrSol nG numI numJ w) ∈
      srListSols (sr2bdGroupInst inst inB gof ξ reg) := by
  rw [mem_srListSols] at hs ⊢
  obtain ⟨_, hl, hsum⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · show _ ∈ sr2bdGE inB gof ξ reg _ _
    exact sr2bd_mem_GE.2 ⟨s.v, ⟨hB, rfl⟩, by simpa using hreg⟩
  · show _ ∈ sr2bdGL inst inB gof ξ _ _
    exact sr2bd_mem_GL.2 ⟨s.v, ⟨hB, rfl⟩, by simpa using hl⟩
  · show _ = inst.T s.i s.j
    rw [← hsum]; ring

/-- **De-merge soundness.** At a request `e ∈ E(r, i)`, a name `j` whose complement `T i j − e`
lies in the original list `L(r, j)` gives a true solution. -/
theorem sr2bd_probe_sound {inst : SrListInst numR numI numJ w} {r : Fin numR} {i : Fin numI}
    {e : ZMod (2 ^ w)} {j : Fin numJ} (he : e ∈ inst.E r i) (hl : inst.T i j - e ∈ inst.L r j) :
    (⟨r, i, e, j, inst.T i j - e⟩ : SrSol numR numI numJ w) ∈ srListSols inst := by
  rw [mem_srListSols]; exact ⟨he, hl, by ring⟩

/-- A group solution at the shifted read of a request has the original complement once the
rotation is undone. -/
theorem sr2bdGroupInst_sol_l {inst : SrListInst numR numI numJ w} {inB : Fin numR → Bool}
    {gof : Fin numR → Fin nG} {ξ : Fin numR → ZMod (2 ^ w)}
    {reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))} {t : SrSol nG numI numJ w}
    (ht : t ∈ srListSols (sr2bdGroupInst inst inB gof ξ reg)) : t.l = inst.T t.i t.j - t.d := by
  rw [mem_srListSols] at ht
  have := ht.2.2; change t.d + t.l = inst.T t.i t.j at this
  rw [← this]; ring

/-- **Degree bound with interference.** The group degree at the shifted read `e − ξ r` of a batch
row `r` in group `g` is at most the own degree plus, over the other rows `r'` of the group, the
degree of `r'` at the translated read `e − ξ r + ξ r'`. -/
theorem sr2bdGroupInst_deg_le (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) (r : Fin numR) (i : Fin numI)
    (e : ZMod (2 ^ w)) :
    sr2stDeg (sr2bdGroupInst inst inB gof ξ reg) (gof r) i (e - ξ r) ≤
      sr2stDeg inst r i e +
        ∑ r' ∈ (sr2bdRowsOf inB gof (gof r)).erase r, sr2stDeg inst r' i (e - ξ r + ξ r') := by
  classical
  unfold sr2stDeg
  set S := Finset.univ.filter fun j : Fin numJ =>
    (sr2bdGroupInst inst inB gof ξ reg).T i j - (e - ξ r) ∈
      (sr2bdGroupInst inst inB gof ξ reg).L (gof r) j
  have hsub : S ⊆ (Finset.univ.filter fun j : Fin numJ => inst.T i j - e ∈ inst.L r j) ∪
      ((sr2bdRowsOf inB gof (gof r)).erase r).biUnion fun r' =>
        Finset.univ.filter fun j : Fin numJ => inst.T i j - (e - ξ r + ξ r') ∈ inst.L r' j := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    change inst.T i j - (e - ξ r) ∈ sr2bdGL inst inB gof ξ (gof r) j at hj
    obtain ⟨r', hr', hx⟩ := sr2bd_mem_GL.1 hj
    by_cases h : r' = r
    · subst h
      refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hx using 1; ring
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r', ?_, ?_⟩)
      · exact Finset.mem_erase.2 ⟨h, sr2bd_mem_rowsOf.2 hr'⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        convert hx using 1; ring
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: S1b contracts, band ⇐ batches ⇐ rounds ⇐ capped (`ModSr2BandDefs`)

Stubs: `ModSr2BandStubs`; glue: `ModSr2BandParts`.

```
Sr2BandRate S      all reads, degree ≤ Kd, histogram HIST            (S1b-0: exponents, ζ, packing, batch loop)
 ⇐ Sr2bdBatchRate S one batch: ≤ N^{R−ζ+η} groups of ≤ 2^eb rows    (S1b-1: round loop until no read is pending)
 ⇐ Sr2bdRoundRate S one round: greedy rotations, register ≥ half    (S1b-2: phase edges, group CSR, cap call, de-merge)
 ⇐ Sr2CapRate S
```

* A **batch** is a list of distinct rows `ROWS[0..nB)` cut into `nG` contiguous groups
  `[GOFF[g], GOFF[g+1])` of at most `2^eb` rows and at most `N^{A+η}` reads each, with
  `ζ = eb / log N ≤ w − G`, `nG ≤ N^{R−ζ+η}` and degree bound `Kd ≤ N^{B−w+ζ+η}`.
* A **round** gets the pending read positions (`FLAG[p] = 1`, all in rows of the batch), picks the
  rotations by the greedy phase rule on edges request → other row of its group with costs from
  `HIST` (`sr2bdGroupInst_deg_le`), registers the pending reads with interference at most twice
  the mean (so at least half), solves the rotated group instance (`sr2bdGroupInst`) by the capped
  solver and probes the original lists at the registered reads (`sr2bd_probe_sound`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Histogram, batches, read positions -/

/-- The histogram input of a band call (main's final form): an upper bound for every degree, and
mass at most `capB` per `(row, column)`. -/
def Sr2bdHistIn {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ)
    (HIST : ℕ) : Prop :=
  (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ w)),
    (sr2stDeg inst v i x : ℤ) ≤ μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val)) ∧
  ∀ (v : Fin numR) (i : Fin numI),
    ∑ x : ZMod (2 ^ w), μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) ≤ (inst.capB : ℤ)

/-- The row of a read position (the `v` with `eOff v ≤ p < eOff (v+1)`). -/
def Sr2bdAtRow {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : ℕ) (v : Fin numR) : Prop :=
  csr.eOff v.val ≤ p ∧ p < csr.eOff (v.val + 1)

/-- The solutions at a set `P` of read positions: `s` whose read `(s.v, s.i, s.d)` is stored at a
position of `P`. -/
noncomputable def sr2bdSolsAt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (P : Set ℕ) : Finset (SrSol numR numI numJ w) := by
  classical
  exact (srListSols inst).filter fun s =>
    ∃ p ∈ P, Sr2bdAtRow csr p s.v ∧ csr.eI p = s.i ∧ csr.eD p = s.d

/-- A batch descriptor in memory: distinct rows `ROWS[0..nB)`, group offsets `GOFF[0..nG]`. -/
structure Sr2bdBatchIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N : ℕ) (s : Sr2Lists) (η : ℚ) (eb nB nG ROWS GOFF : ℕ) where
  rows : Fin nB → Fin numR
  goff : ℕ → ℕ
  rows_inj : Function.Injective rows
  rows_mem : ∀ k : Fin nB, μ (ROWS + k.val) = ((rows k).val : ℤ)
  goff_zero : goff 0 = 0
  goff_end : goff nG = nB
  goff_mono : ∀ g < nG, goff g ≤ goff (g + 1)
  goff_mem : ∀ g ≤ nG, μ (GOFF + g) = (goff g : ℤ)
  /-- At most `2^eb` rows per group. -/
  grp_rows : ∀ g < nG, goff (g + 1) - goff g ≤ 2 ^ eb
  /-- At most `N^{A+η}` reads per group. -/
  grp_reads : ∀ g < nG,
    ∑ k ∈ Finset.Ico (goff g) (goff (g + 1)),
      (if h : k < nB then csr.eOff ((rows ⟨k, h⟩).val + 1) - csr.eOff (rows ⟨k, h⟩).val else 0)
      ≤ srExpSizeExact N (s.A + η)
  /-- At most `N^{R−ζ+η}` groups. -/
  ngroups : nG ≤ srExpSizeExact N (s.R - srExchRate N eb + η)

/-- The read positions of the rows of a batch. -/
def Sr2bdBatchIn.pos {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {N : ℕ} {s : Sr2Lists} {η : ℚ} {eb nB nG ROWS GOFF : ℕ}
    (B : Sr2bdBatchIn csr N s η eb nB nG ROWS GOFF) : Set ℕ :=
  {p | ∃ k : Fin nB, Sr2bdAtRow csr p (B.rows k)}

/-- Common hypotheses of a batch or round call at parameters `es`: the band hypotheses (sizes,
order, degree bound, histogram, room) and the band shift `ζ = eb / log N ≤ w − G` with
`Kd ≤ N^{B−w+ζ+η}`. -/
structure Sr2bdPre {numR numI numJ w : ℕ} (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (lim : Limits)
    (HIST Kd eb SCRATCH : ℕ) : Prop where
  dom : S.dom (es.map (srExchRate N))
  size : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst
  ord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w
  deg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kd
  shift : srExchRate N eb ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G
  kd : Kd ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) +
    srExchRate N eb + η)
  hist : Sr2bdHistIn inst μ HIST
  room : Sr2Room csr lim SCRATCH
  hist_below : HIST + numR * numI * 2 ^ w ≤ SCRATCH

/-- The words of a batch or round call (the `es` follow). -/
def sr2bdArgs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb nB nG ROWS GOFF : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
    [(HIST : ℤ), (Kd : ℤ), (eb : ℤ), (nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ)]

/-- The input cells of a batch or round call: the CSR arrays, `HIST`, `ROWS`, `GOFF`. -/
def sr2bdIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (HIST nB nG ROWS GOFF : ℕ) (a : ℕ) : Prop :=
  sr2stIn csr a ∨ (HIST ≤ a ∧ a < HIST + numR * numI * 2 ^ w) ∨ (ROWS ≤ a ∧ a < ROWS + nB) ∨
    (GOFF ≤ a ∧ a < GOFF + nG + 1)

/-- Output of a call writing the solutions `sols`: a duplicate-free list with that set at `OUT`,
its length returned, every other cell below `SCRATCH` satisfying `keep` kept. -/
def Sr2bdOut {numR numI numJ w : ℕ} (sols : Finset (SrSol numR numI numJ w)) (OUT SCRATCH : ℕ)
    (keep : ℕ → Prop) (μ : ℕ → ℤ) (res : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ outList : List (SrSol numR numI numJ w),
    outList.Nodup ∧ outList.toFinset = sols ∧ res = (outList.length : ℤ) ∧
    Seg μ' OUT (outList.flatMap srSolWords) ∧
    ∀ a < SCRATCH, keep a → (a < OUT ∨ OUT + 5 * outList.length ≤ a) → μ' a = μ a

/-! ## 2. Batch contract (S1b-1) -/

/-- **Batch contract.** Solve every read of the rows of one batch, cost `C (log N+1)^K N^{F−d+ε}`.
Args `sr2bdArgs ++ [OUT, SCRATCH] ++ es`. -/
def Sr2bdBatchRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (HIST Kd eb nB nG ROWS GOFF OUT SCRATCH : ℕ)
        (B : Sr2bdBatchIn csr N (S.st (es.map (srExchRate N))) η eb nB nG ROWS GOFF),
        N0 ≤ N → Sr2bdPre S η N es inst μ csr lim HIST Kd eb SCRATCH →
        ROWS + nB ≤ SCRATCH → GOFF + nG + 1 ≤ SCRATCH →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ SCRATCH →
        (∀ a, sr2bdIn csr HIST nB nG ROWS GOFF a →
          a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ a) →
        Meets lim (P ++ R) i dp
          (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++ [(OUT : ℤ), (SCRATCH : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es) (Sr2bdOut (sr2bdSolsAt csr B.pos) OUT SCRATCH (fun _ => True) μ)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

/-! ## 3. Round contract (S1b-2) -/

/-- The pending read positions: `FLAG[p] = 1`. -/
def sr2bdPend {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ₀ : ℕ → ℤ}
    (csr : SrListCsr inst μ₀) (μ : ℕ → ℤ) (FLAG : ℕ) : Finset ℕ :=
  (Finset.range (csr.eOff numR)).filter fun p => μ (FLAG + p) = 1

/-- **Round contract.** The `FLAG` cells (`FLAG[p] ∈ {0, 1}` for `p < eOff numR`) mark the
pending reads, all in rows of the batch, finitely many: `npend` of them. One round registers a set
`reg` of pending reads, at least half of them, writes their solutions, and clears their flags.
Cost `C (log N+1)^K N^{F−d+ε}`. Args `sr2bdArgs ++ [FLAG, OUT, SCRATCH] ++ es`. -/
def Sr2bdRoundRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (HIST Kd eb nB nG ROWS GOFF FLAG OUT SCRATCH : ℕ)
        (B : Sr2bdBatchIn csr N (S.st (es.map (srExchRate N))) η eb nB nG ROWS GOFF),
        N0 ≤ N → Sr2bdPre S η N es inst μ csr lim HIST Kd eb SCRATCH →
        ROWS + nB ≤ SCRATCH → GOFF + nG + 1 ≤ SCRATCH → FLAG + csr.eOff numR ≤ SCRATCH →
        (∀ p < csr.eOff numR, μ (FLAG + p) = 0 ∨ μ (FLAG + p) = 1) →
        ↑(sr2bdPend csr μ FLAG) ⊆ B.pos →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        OUT + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ FLAG)).card ≤ SCRATCH →
        (∀ a, (sr2bdIn csr HIST nB nG ROWS GOFF a ∨ (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)) →
          a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ FLAG)).card ≤ a) →
        Meets lim (P ++ R) i dp
          (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++
            [(FLAG : ℤ), (OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun res μ' => ∃ reg : Finset ℕ, reg ⊆ sr2bdPend csr μ FLAG ∧
            sr2bdPend csr μ' FLAG = sr2bdPend csr μ FLAG \ reg ∧
            (∀ p < csr.eOff numR, μ' (FLAG + p) = 0 ∨ μ' (FLAG + p) = 1) ∧
            2 * (sr2bdPend csr μ' FLAG).card ≤ (sr2bdPend csr μ FLAG).card ∧
            Sr2bdOut (sr2bdSolsAt csr ↑reg) OUT SCRATCH
              (fun a => a < FLAG ∨ FLAG + csr.eOff numR ≤ a) μ res μ')) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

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
# Shared-rows 2.8532298: S1b solution sets at read positions (`ModSr2BandSols`)

Set algebra for the loops of S1b-0 (batches) and S1b-1 (rounds):

* `sr2bdSolsAt_union`, `sr2bdSolsAt_disjoint`: solutions at a union of position sets, and at
  disjoint position sets (a solution determines its read position, `he_nodup`).
* `sr2bdSolsAt_rows`: the solutions at the positions of a set of rows are the solutions in those
  rows; `sr2bdSolsAt_all`: all rows give `srListSolsMasked inst sr2stAll`.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2bd_mem_solsAt (csr : SrListCsr inst μ) (P : Set ℕ) (s : SrSol numR numI numJ w) :
    s ∈ sr2bdSolsAt csr P ↔
      s ∈ srListSols inst ∧ ∃ p ∈ P, Sr2bdAtRow csr p s.v ∧ csr.eI p = s.i ∧ csr.eD p = s.d := by
  classical
  unfold sr2bdSolsAt
  simp only [Finset.mem_filter]

theorem sr2bdSolsAt_mono (csr : SrListCsr inst μ) {P P' : Set ℕ} (h : P ⊆ P') :
    sr2bdSolsAt csr P ⊆ sr2bdSolsAt csr P' := by
  intro s hs
  rw [sr2bd_mem_solsAt] at hs ⊢
  obtain ⟨h1, p, hp, h2⟩ := hs
  exact ⟨h1, p, h hp, h2⟩

theorem sr2bdSolsAt_union (csr : SrListCsr inst μ) (P P' : Set ℕ) :
    sr2bdSolsAt csr (P ∪ P') = sr2bdSolsAt csr P ∪ sr2bdSolsAt csr P' := by
  classical
  ext s
  simp only [Finset.mem_union, sr2bd_mem_solsAt, Set.mem_union]
  constructor
  · rintro ⟨h1, p, hp | hp, h2⟩
    · exact Or.inl ⟨h1, p, hp, h2⟩
    · exact Or.inr ⟨h1, p, hp, h2⟩
  · rintro (⟨h1, p, hp, h2⟩ | ⟨h1, p, hp, h2⟩)
    · exact ⟨h1, p, Or.inl hp, h2⟩
    · exact ⟨h1, p, Or.inr hp, h2⟩

/-- A solution sits at one read position only. -/
theorem sr2bd_pos_unique (csr : SrListCsr inst μ) {s : SrSol numR numI numJ w} {p p' : ℕ}
    (h : Sr2bdAtRow csr p s.v ∧ csr.eI p = s.i ∧ csr.eD p = s.d)
    (h' : Sr2bdAtRow csr p' s.v ∧ csr.eI p' = s.i ∧ csr.eD p' = s.d) : p = p' :=
  csr.he_nodup s.v p p' h.1.1 h.1.2 h'.1.1 h'.1.2 (h.2.1.trans h'.2.1.symm)
    (h.2.2.trans h'.2.2.symm)

theorem sr2bdSolsAt_disjoint (csr : SrListCsr inst μ) {P P' : Set ℕ} (h : Disjoint P P') :
    Disjoint (sr2bdSolsAt csr P) (sr2bdSolsAt csr P') := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  rw [sr2bd_mem_solsAt] at hs hs'
  obtain ⟨_, p, hp, h1⟩ := hs
  obtain ⟨_, p', hp', h2⟩ := hs'
  have := sr2bd_pos_unique csr h1 h2
  subst this
  exact Set.disjoint_left.1 h hp hp'

/-- Every solution sits at some read position of its row. -/
theorem sr2bd_exists_pos (csr : SrListCsr inst μ) {s : SrSol numR numI numJ w}
    (hs : s ∈ srListSols inst) : ∃ p, Sr2bdAtRow csr p s.v ∧ csr.eI p = s.i ∧ csr.eD p = s.d := by
  rw [mem_srListSols] at hs
  obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete s.v s.i s.d hs.1
  exact ⟨p, ⟨h1, h2⟩, h3, h4⟩

/-- The solutions at the positions of the rows `V` are the solutions in rows `V`. -/
theorem sr2bdSolsAt_rows (csr : SrListCsr inst μ) (V : Set (Fin numR)) (s : SrSol numR numI numJ w) :
    s ∈ sr2bdSolsAt csr {p | ∃ v ∈ V, Sr2bdAtRow csr p v} ↔ s ∈ srListSols inst ∧ s.v ∈ V := by
  rw [sr2bd_mem_solsAt]
  constructor
  · rintro ⟨h1, p, ⟨v, hv, hpv⟩, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hne
    have hvne : v ≠ s.v := fun h => hne (h ▸ hv)
    -- the row intervals of distinct rows are disjoint
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvne) with hlt | hlt
    · have := sr2bd_eOff_le csr (show v.val + 1 ≤ s.v.val by omega) s.v.isLt.le
      have := hpv.2; have := h2.1.1; omega
    · have := sr2bd_eOff_le csr (show s.v.val + 1 ≤ v.val by omega) v.isLt.le
      have := hpv.1; have := h2.1.2; omega
  · rintro ⟨h1, hv⟩
    obtain ⟨p, hp⟩ := sr2bd_exists_pos csr h1
    exact ⟨h1, p, ⟨s.v, hv, hp.1⟩, hp⟩
where
  /-- Offsets are monotone up to `numR`. -/
  sr2bd_eOff_le (csr : SrListCsr inst μ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ numR) :
      csr.eOff j ≤ csr.eOff k := by
    induction k with
    | zero => simp at hjk; subst hjk; rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (csr.heOff_mono k (by omega))


/-- The solutions of a batch are those in its rows. -/
theorem sr2bdSolsAt_batch {csr : SrListCsr inst μ} {N : ℕ} {st : Sr2Lists} {η : ℚ}
    {eb nB nG ROWS GOFF : ℕ} (B : Sr2bdBatchIn csr N st η eb nB nG ROWS GOFF)
    (s : SrSol numR numI numJ w) :
    s ∈ sr2bdSolsAt csr B.pos ↔ s ∈ srListSols inst ∧ s.v ∈ Set.range B.rows := by
  have : B.pos = {p | ∃ v ∈ Set.range B.rows, Sr2bdAtRow csr p v} := by
    ext p
    simp only [Sr2bdBatchIn.pos, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨B.rows k, ⟨k, rfl⟩, hk⟩
    · rintro ⟨v, ⟨k, rfl⟩, hk⟩; exact ⟨k, hk⟩
  rw [this, sr2bdSolsAt_rows]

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
# Shared-rows 2.8532298: S1b pure math, registration and group sizes (`ModSr2BandMark`)

* `sr2bd_markov`: if `Σ_{p ∈ U} Q · c p ≤ Σ_{p ∈ U} m p` and every `m p ≤ Θ`, then at most half of
  `U` has `2Θ < Q · c p`. With `c` the interference of a request under the greedy rotations
  (`greedyPhase_bound`: `Q · phaseObj ≤ phaseTableSum`) and `m` its table mass, at least half of
  the pending requests register.
* `sr2bdGroupInst_deg_le_of`: a registered request (interference `≤ M` measured by any upper
  bound `H` of the degrees) has group degree `≤ Kd + M`.
* `sr2bdGroupInst_capB_le`, `sr2bdGroupInst_capA_le`: the group masses, for `Sr2SizeEta` at the
  band-shifted state.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nG : ℕ}

/-- **Markov for registration.** -/
theorem sr2bd_markov {ι : Type*} (U : Finset ι) (Q Θ : ℕ) (c m : ι → ℕ)
    (hsum : ∑ p ∈ U, Q * c p ≤ ∑ p ∈ U, m p) (hm : ∀ p ∈ U, m p ≤ Θ) :
    2 * (U.filter fun p => 2 * Θ < Q * c p).card ≤ U.card := by
  classical
  set Bad := U.filter fun p => 2 * Θ < Q * c p
  have h1 : ∑ p ∈ Bad, (2 * Θ + 1) ≤ ∑ p ∈ U, Q * c p := by
    calc ∑ p ∈ Bad, (2 * Θ + 1) ≤ ∑ p ∈ Bad, Q * c p :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2
      _ ≤ ∑ p ∈ U, Q * c p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : ∑ p ∈ U, m p ≤ ∑ _p ∈ U, Θ := Finset.sum_le_sum hm
  simp only [Finset.sum_const, smul_eq_mul] at h1 h2
  by_cases hΘ : Θ = 0
  · subst hΘ
    have : Bad.card = 0 := by nlinarith
    omega
  · have hpos : 0 < Θ := Nat.pos_of_ne_zero hΘ
    by_contra hc
    push Not at hc
    have : U.card * Θ < Bad.card * (2 * Θ + 1) := by nlinarith
    omega

/-- **Registered degree.** If the own degree is `≤ Kd` and the interference measured by an upper
bound `H ≥ deg` is `≤ M`, the group degree at the shifted read is `≤ Kd + M`. -/
theorem sr2bdGroupInst_deg_le_of (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) (H : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ)
    (hH : ∀ v i x, sr2stDeg inst v i x ≤ H v i x) {Kd M : ℕ} (r : Fin numR) (i : Fin numI)
    (e : ZMod (2 ^ w)) (hown : sr2stDeg inst r i e ≤ Kd)
    (hint : ∑ r' ∈ (sr2bdRowsOf inB gof (gof r)).erase r, H r' i (e - ξ r + ξ r') ≤ M) :
    sr2stDeg (sr2bdGroupInst inst inB gof ξ reg) (gof r) i (e - ξ r) ≤ Kd + M := by
  have h := sr2bdGroupInst_deg_le inst inB gof ξ reg r i e
  have h2 : ∑ r' ∈ (sr2bdRowsOf inB gof (gof r)).erase r, sr2stDeg inst r' i (e - ξ r + ξ r') ≤
      ∑ r' ∈ (sr2bdRowsOf inB gof (gof r)).erase r, H r' i (e - ξ r + ξ r') :=
    Finset.sum_le_sum fun r' _ => hH _ _ _
  omega

/-- The right mass of a group is at most (rows of the group) · `capB`. -/
theorem sr2bdGL_mass_le (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w)) (g : Fin nG) :
    ∑ j, (sr2bdGL inst inB gof ξ g j).card ≤ (sr2bdRowsOf inB gof g).card * inst.capB := by
  calc ∑ j, (sr2bdGL inst inB gof ξ g j).card
      ≤ ∑ j, ∑ r ∈ sr2bdRowsOf inB gof g, (inst.L r j).card := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le)
    _ = ∑ r ∈ sr2bdRowsOf inB gof g, ∑ j, (inst.L r j).card := Finset.sum_comm
    _ ≤ ∑ _r ∈ sr2bdRowsOf inB gof g, inst.capB := Finset.sum_le_sum fun r _ => inst.hcapB r
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- **Group right cap.** With at most `G0` rows per group, `capB' ≤ G0 · capB`. -/
theorem sr2bdGroupInst_capB_le (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) {G0 : ℕ}
    (hG : ∀ g, (sr2bdRowsOf inB gof g).card ≤ G0) :
    (sr2bdGroupInst inst inB gof ξ reg).capB ≤ G0 * inst.capB := by
  show (Finset.univ.sup fun g => ∑ j, (sr2bdGL inst inB gof ξ g j).card) ≤ _
  refine Finset.sup_le fun g _ => (sr2bdGL_mass_le inst inB gof ξ g).trans ?_
  exact Nat.mul_le_mul_right _ (hG g)

/-- **Group left cap.** With at most `T` registered requests per group, `capA' ≤ T`. -/
theorem sr2bdGroupInst_capA_le (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool)
    (gof : Fin numR → Fin nG) (ξ : Fin numR → ZMod (2 ^ w))
    (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w))) {T : ℕ}
    (hT : ∀ g, ∑ r ∈ sr2bdRowsOf inB gof g, ∑ i, (reg r i).card ≤ T) :
    (sr2bdGroupInst inst inB gof ξ reg).capA ≤ T := by
  show (Finset.univ.sup fun g => ∑ i, (sr2bdGE inB gof ξ reg g i).card) ≤ _
  refine Finset.sup_le fun g _ => le_trans ?_ (hT g)
  calc ∑ i, (sr2bdGE inB gof ξ reg g i).card
      ≤ ∑ i, ∑ r ∈ sr2bdRowsOf inB gof g, (reg r i).card := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le)
    _ = _ := Finset.sum_comm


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
# Shared-rows 2.8532298: S1b group-instance sizes at the band-shifted state (`ModSr2BandSize`)

`sr2bdGroupInst_sizeEta`: the rotated group instance of a batch satisfies `Sr2SizeEta` at
`sr2stShift s ζ`, `ζ = eb / log N` (the hypothesis of the capped contract `Sr2CapRate`), with the
same `η` as the band instance. Uses `srExpSizeExact N ζ = 2^eb` (`sr2bd_size_exch`).
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nG : ℕ}

/-- `N^{eb / log N} = 2^eb` exactly (for `N ≥ 2`). -/
theorem sr2bd_size_exch {N : ℕ} (hN : 2 ≤ N) (eb : ℕ) :
    srExpSizeExact N (srExchRate N eb) = 2 ^ eb := by
  have hL : 1 ≤ Nat.log2 N := by
    rw [Nat.le_log2 (by omega)]; omega
  have hmax : (max 1 (Nat.log2 N) : ℚ) = (Nat.log2 N : ℚ) := by
    rw [max_eq_right]; exact_mod_cast hL
  have hr : 0 ≤ srExchRate N eb := by unfold srExchRate; positivity
  have hmul : ((Nat.log2 N : ℕ) : ℝ) * ((srExchRate N eb : ℚ) : ℝ) = (eb : ℝ) := by
    unfold srExchRate
    rw [hmax]
    have hL0 : ((Nat.log2 N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show Nat.log2 N ≠ 0 by omega)
    push_cast
    field_simp
  unfold srExpSizeExact
  congr 1
  apply le_antisymm
  · have := srDyadicExpExact_le_mul (Nat.log2 N) hr
    rw [hmul] at this; exact_mod_cast this
  · rw [srDyadicExpExact_ge_iff _ _ hr, hmul]

theorem sr2bd_shift_rate (s : Sr2Lists) (ζ η : ℚ) :
    (sr2stShift s ζ).B - (sr2stShift s ζ).G + η = s.B - s.G + η := by
  simp only [sr2stShift]; ring

/-- **Group sizes.** With at most `2^eb` rows and at most `N^{A+η}` registered requests per group
and at most `N^{R−ζ+η}` groups, the group instance has `η`-inflated sizes at the shifted state. -/
theorem sr2bdGroupInst_sizeEta {N : ℕ} (hN : 2 ≤ N) {s : Sr2Lists} {η : ℚ} {eb : ℕ}
    (inst : SrListInst numR numI numJ w) (inB : Fin numR → Bool) (gof : Fin numR → Fin nG)
    (ξ : Fin numR → ZMod (2 ^ w)) (reg : Fin numR → Fin numI → Finset (ZMod (2 ^ w)))
    (hsz : Sr2SizeEta N s η inst) (hB : 0 ≤ s.B + η)
    (hnG : nG ≤ srExpSizeExact N (s.R - srExchRate N eb + η))
    (hG : ∀ g, (sr2bdRowsOf inB gof g).card ≤ 2 ^ eb)
    (hT : ∀ g, ∑ r ∈ sr2bdRowsOf inB gof g, ∑ i, (reg r i).card ≤ srExpSizeExact N (s.A + η)) :
    Sr2SizeEta N (sr2stShift s (srExchRate N eb)) η (sr2bdGroupInst inst inB gof ξ reg) := by
  obtain ⟨_, hI, hJ, _, hcB⟩ := hsz
  have hr : 0 ≤ srExchRate N eb := by unfold srExchRate; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [sr2stShift] using hnG
  · simpa [sr2stShift] using hI
  · rw [sr2bd_shift_rate]; exact hJ
  · simpa [sr2stShift] using sr2bdGroupInst_capA_le inst inB gof ξ reg hT
  · calc (sr2bdGroupInst inst inB gof ξ reg).capB ≤ 2 ^ eb * inst.capB :=
          sr2bdGroupInst_capB_le inst inB gof ξ reg hG
      _ ≤ srExpSizeExact N (srExchRate N eb) * srExpSizeExact N (s.B + η) := by
          rw [sr2bd_size_exch hN]; exact Nat.mul_le_mul_left _ hcB
      _ ≤ srExpSizeExact N (srExchRate N eb + (s.B + η)) := srExpSizeExact_mul_le N hr hB
      _ = srExpSizeExact N ((sr2stShift s (srExchRate N eb)).B + η) := by
          congr 1; simp only [sr2stShift]; ring

/-- **CSR row slice.** The reads stored for row `v` are exactly its requests:
`eOff (v+1) − eOff v = Σ_i |E(v, i)|`. -/
theorem sr2bd_row_slice {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (v : Fin numR) : csr.eOff (v.val + 1) - csr.eOff v.val = ∑ i, (inst.E v i).card := by
  classical
  set S : Finset (Fin numI × ZMod (2 ^ w)) := Finset.univ.filter fun q => q.2 ∈ inst.E v q.1
  have hS : S.card = ∑ i, (inst.E v i).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]; simp
  rw [← hS, ← Nat.card_Ico]
  refine Finset.card_bij (fun p _ => (csr.eI p, csr.eD p)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_Ico] at hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact csr.he_sound v p hp.1 hp.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_Ico] at hp₁ hp₂
    simp only [Prod.mk.injEq] at h
    exact csr.he_nodup v p₁ p₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2 h.1 h.2
  · intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v q.1 q.2 hq
    exact ⟨p, Finset.mem_Ico.2 ⟨h1, h2⟩, by rw [h3, h4]⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-2 round, grouping data and part contracts (`ModSr2BandRound2Defs`)

The round (`Sr2bdRoundRate`) is a straight-line body (`ModSr2BandRound2Glue`) that calls

* `phase` (S1b-2a, `Sr2bd2PhaseSpec`): greedy rotations `ξ` of the batch rows from `HIST`, and a
  registration flag `REG[p]` per read, at least half of the pending reads registered, with
  interference `≤ X` (the return value, `X · 2^w ≤ 2 · 2^eb · capB`);
* `gcsr` (S1b-2b, `Sr2bd2GcsrSpec`): the CSR of the rotated group instance over the registered
  reads (`sr2bd2GInst`), at a fixed layout from `G0`;
* the capped solver (`Sr2CapRate`) on that CSR, with `Kc = Kd + X`;
* `demerge` (S1b-2c, `Sr2bd2DemSpec`): from the group solutions, the true solutions at the
  registered reads (probe the original lists), and clear their flags.

This file: the grouping data `Sr2bd2Grp` (pure, from a `Sr2bdBatchIn`), the derived maps
(`gidx`, `inB`, `gof`, `xi`), the registered request sets `sr2bd2RegF`, the group instance
`sr2bd2GInst`, the interference in memory `sr2bd2Interf`, and the three part contracts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Grouping data -/

/-- Grouping data of a batch (pure): distinct rows, contiguous groups of at most `2^eb` rows. -/
structure Sr2bd2Grp (numR nB nG eb : ℕ) where
  rows : Fin nB → Fin numR
  goff : ℕ → ℕ
  rows_inj : Function.Injective rows
  goff_zero : goff 0 = 0
  goff_end : goff nG = nB
  goff_mono : ∀ g < nG, goff g ≤ goff (g + 1)
  grp_rows : ∀ g < nG, goff (g + 1) - goff g ≤ 2 ^ eb

namespace Sr2bd2Grp

variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

/-- The grouping data in memory: `ROWS[k] = rows k`, `GOFF[g] = goff g`. -/
def Mem (μ : ℕ → ℤ) (ROWS GOFF : ℕ) : Prop :=
  (∀ k : Fin nB, μ (ROWS + k.val) = ((G.rows k).val : ℤ)) ∧
    ∀ g ≤ nG, μ (GOFF + g) = (G.goff g : ℤ)

/-- The group of batch index `k`: the least `g` with `k < goff (g+1)`. -/
noncomputable def gidx (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ g, k < G.goff (g + 1) then Nat.find h else 0

/-- The read positions of the rows of the batch. -/
def pos {numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : Set ℕ :=
  {p | ∃ k : Fin nB, Sr2bdAtRow csr p (G.rows k)}

/-- Rows of the batch. -/
noncomputable def inB (r : Fin numR) : Bool := by
  classical
  exact decide (∃ k, G.rows k = r)

/-- The batch index of a row (`0` off the batch). -/
noncomputable def kof (r : Fin numR) : ℕ := by
  classical
  exact if h : ∃ k, G.rows k = r then (Classical.choose h).val else 0

/-- The group of a row. -/
noncomputable def gof (hG : 0 < nG) (r : Fin numR) : Fin nG :=
  ⟨G.gidx (G.kof r) % nG, Nat.mod_lt _ hG⟩

/-- The rotation of a row (`0` off the batch). -/
noncomputable def xi {w : ℕ} (ξ : Fin nB → ZMod (2 ^ w)) (r : Fin numR) : ZMod (2 ^ w) := by
  classical
  exact if h : ∃ k, G.rows k = r then ξ (Classical.choose h) else 0

/-- Batch reads: the reads of the rows of the batch. -/
def bReads {numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : ℕ :=
  ∑ k : Fin nB, (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val)

end Sr2bd2Grp

/-- The grouping data of a batch descriptor. -/
def Sr2bdBatchIn.grp {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {N : ℕ} {s : Sr2Lists} {η : ℚ} {eb nB nG ROWS GOFF : ℕ}
    (B : Sr2bdBatchIn csr N s η eb nB nG ROWS GOFF) : Sr2bd2Grp numR nB nG eb where
  rows := B.rows
  goff := B.goff
  rows_inj := B.rows_inj
  goff_zero := B.goff_zero
  goff_end := B.goff_end
  goff_mono := B.goff_mono
  grp_rows := B.grp_rows

/-! ## 2. Registered requests, group instance, interference -/

section Inst

variable {numR numI numJ w nB nG eb : ℕ}

/-- The registered requests of row `r` at column `i`: the reads at registered positions. -/
noncomputable def sr2bd2RegF {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (reg : Finset ℕ) (r : Fin numR) (i : Fin numI) :
    Finset (ZMod (2 ^ w)) := by
  classical
  exact (reg.filter fun p => Sr2bdAtRow csr p r ∧ csr.eI p = i).image csr.eD

/-- **The group instance of a round**: rows = groups, rotations `ξ` of the batch rows, requests at
the registered positions `reg`. -/
noncomputable def sr2bd2GInst (inst : SrListInst numR numI numJ w) {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) : SrListInst nG numI numJ w :=
  sr2bdGroupInst inst G.inB (G.gof hG) (G.xi ξ) (sr2bd2RegF csr reg)

/-- The `HIST`-interference in memory of a read `(i, e)` of batch row `k`: the sum over the other
rows `k'` of its group of `HIST(rows k', i, e − ξ k + ξ k')`. -/
noncomputable def sr2bd2Interf (μ : ℕ → ℤ) (HIST numI : ℕ) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (k : Fin nB) (i : ℕ) (e : ZMod (2 ^ w)) : ℤ := by
  classical
  exact ∑ k' ∈ Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k.val ∧ k' ≠ k),
    μ (HIST + ((G.rows k').val * numI + i) * 2 ^ w + (e - ξ k + ξ k').val)

/-- The layout of the group CSR from `G0`: `E_OFF, E_I, E_D, L_OFF, L_VAL`. -/
def sr2bd2GEI (G0 nG : ℕ) : ℕ := G0 + nG + 1
def sr2bd2GED (G0 nG nRd : ℕ) : ℕ := G0 + nG + 1 + nRd
def sr2bd2GLO (G0 nG nRd : ℕ) : ℕ := G0 + nG + 1 + 2 * nRd
def sr2bd2GLV (G0 nG nRd numJ : ℕ) : ℕ := G0 + nG + 1 + 2 * nRd + (nG * numJ + 1)
/-- Size of the group CSR region (with the `2^{w+1}` sentinel room). -/
def sr2bd2GSize (nG nRd numJ LM w : ℕ) : ℕ := nG + 1 + 2 * nRd + (nG * numJ + 1) + LM + 2 * 2 ^ w

end Inst

/-! ## 3. Part contracts -/

/-- Input cells of the phase part: `E_OFF`, `E_I`, `E_D`, `HIST`, `ROWS`, `GOFF`, `FLAG`. -/
def sr2bd2PhaseIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (HIST nB nG ROWS GOFF FLAG : ℕ) (a : ℕ) : Prop :=
  (csr.E_OFF ≤ a ∧ a < csr.E_OFF + numR + 1) ∨ (csr.E_I ≤ a ∧ a < csr.E_I + csr.eOff numR) ∨
    (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff numR) ∨ (HIST ≤ a ∧ a < HIST + numR * numI * 2 ^ w) ∨
    (ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
    (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)

/-- **S1b-2a. Phases and registration.** Args
`[numR, numI, 2^w, E_OFF, E_I, E_D, HIST, nB, nG, ROWS, GOFF, FLAG, XI, REG, SCRATCH]`. Writes
rotations `XI[k] = ξ k` (`k < nB`) and flags `REG[p] ∈ {0,1}` (`p < eOff numR`) of a set `reg` of
pending reads, at least half of them, each with `HIST`-interference `≤ X`; returns `X`, with
`X · 2^w ≤ 2 · 2^eb · capB`. Keeps every cell below `XI`. (Greedy phases on edges request → other
row of its group with costs `δ ↦ HIST(r', i, e − δ)`, `srGreedyPhase_ends`, `sr2bd_greedy_half`
with `Θ` = the largest table mass, `X = ⌊2Θ / 2^w⌋`.) -/
def Sr2bd2PhaseSpec : Prop :=
  ∃ (P : Program) (i cT cS cW cD : ℕ),
    ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (HIST eb nB nG ROWS GOFF FLAG XI REG SCRATCH : ℕ) (G : Sr2bd2Grp numR nB nG eb),
      0 < nB → G.Mem μ ROWS GOFF → Sr2bdHistIn inst μ HIST →
      (∀ p < csr.eOff numR, μ (FLAG + p) = 0 ∨ μ (FLAG + p) = 1) →
      ↑(sr2bdPend csr μ FLAG) ⊆ G.pos csr →
      (∀ a, sr2bd2PhaseIn csr HIST nB nG ROWS GOFF FLAG a → a < XI) →
      XI + nB ≤ REG → REG + csr.eOff numR ≤ SCRATCH →
      SCRATCH + cS * (1 + nB + 2 ^ w + csr.eOff numR * nB * 2 ^ w) ≤ lim.space →
      (lim.space : ℤ) ≤ lim.word →
      ((cW * ((1 + csr.eOff numR) * (1 + nB) * 2 ^ w * (1 + inst.capB)) : ℕ) : ℤ) ≤ lim.word →
      dp + cD ≤ lim.depth →
      Meets lim (P ++ R) i dp
        [(numR : ℤ), (numI : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
          (HIST : ℤ), (nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (FLAG : ℤ), (XI : ℤ), (REG : ℤ),
          (SCRATCH : ℤ)] μ
        (cT * (1 + nB + nG + csr.eOff numR + 2 ^ w + G.bReads csr * 2 ^ eb * 2 ^ w))
        (fun res μ' => ∃ (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (X : ℕ),
          res = (X : ℤ) ∧ reg ⊆ sr2bdPend csr μ FLAG ∧
          2 * (sr2bdPend csr μ FLAG \ reg).card ≤ (sr2bdPend csr μ FLAG).card ∧
          (∀ k : Fin nB, μ' (XI + k.val) = ((ξ k).val : ℤ)) ∧
          (∀ p < csr.eOff numR, μ' (REG + p) = if p ∈ reg then 1 else 0) ∧
          X * 2 ^ w ≤ 2 * (2 ^ eb * inst.capB) ∧
          (∀ p ∈ reg, ∀ k : Fin nB, Sr2bdAtRow csr p (G.rows k) →
            sr2bd2Interf μ HIST numI G ξ k (csr.eI p).val (csr.eD p) ≤ X) ∧
          ∀ a < XI, μ' a = μ a)

/-- Input cells of the group CSR part: the CSR, `ROWS`, `GOFF`, `XI`, `REG`. -/
def sr2bd2GcsrIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (nB nG ROWS GOFF XI REG : ℕ) (a : ℕ) : Prop :=
  sr2stIn csr a ∨ (ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
    (XI ≤ a ∧ a < XI + nB) ∨ (REG ≤ a ∧ a < REG + csr.eOff numR)

/-- **S1b-2b. The group CSR.** Args `[numR, numI, numJ, 2^w, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL,
nB, nG, ROWS, GOFF, XI, REG, G0, SCRATCH]`. Builds the CSR of `sr2bd2GInst` (sharing `T_TAB`) at
the layout `sr2bd2G*` from `G0`, inside `[G0, G0 + sr2bd2GSize)`; keeps every cell below `G0`.
(Group requests deduplicated by a mark table of size `numI · 2^w`, cleared after each group;
group lists by a mark buffer of size `2^w` per `(g, j)`, scanned in order.) -/
def Sr2bd2GcsrSpec : Prop :=
  ∃ (P : Program) (i cT cS cW cD : ℕ),
    ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (eb nB nG ROWS GOFF XI REG G0 SCRATCH : ℕ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
      (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ),
      G.Mem μ ROWS GOFF →
      (∀ k : Fin nB, μ (XI + k.val) = ((ξ k).val : ℤ)) →
      (∀ p < csr.eOff numR, μ (REG + p) = if p ∈ reg then 1 else 0) →
      ↑reg ⊆ G.pos csr →
      (∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) →
      (∀ a, sr2bd2GcsrIn csr nB nG ROWS GOFF XI REG a → a < G0) →
      G0 + sr2bd2GSize nG (csr.eOff numR) numJ (csr.lOff (numR * numJ)) w ≤ SCRATCH →
      SCRATCH + cS * (1 + numI * 2 ^ w + 2 ^ w) ≤ lim.space →
      (lim.space : ℤ) ≤ lim.word →
      ((cW * ((1 + numI) * (1 + numJ) * 2 ^ w)) : ℕ) ≤ lim.word →
      dp + cD ≤ lim.depth →
      Meets lim (P ++ R) i dp
        ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
          [(nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (G0 : ℤ),
            (SCRATCH : ℤ)]) μ
        (cT * (1 + nB + nG + csr.eOff numR + numI * 2 ^ w + (nB + nG) * numJ * 2 ^ w))
        (fun _ μ' => ∃ gcsr : SrListCsr (sr2bd2GInst inst csr G hG ξ reg) μ',
          gcsr.T_TAB = csr.T_TAB ∧ gcsr.E_OFF = G0 ∧ gcsr.E_I = sr2bd2GEI G0 nG ∧
          gcsr.E_D = sr2bd2GED G0 nG (csr.eOff numR) ∧
          gcsr.L_OFF = sr2bd2GLO G0 nG (csr.eOff numR) ∧
          gcsr.L_VAL = sr2bd2GLV G0 nG (csr.eOff numR) numJ ∧
          gcsr.eOff nG ≤ csr.eOff numR ∧ gcsr.lOff (nG * numJ) ≤ csr.lOff (numR * numJ) ∧
          (∀ p < gcsr.lOff (nG * numJ),
            0 ≤ μ' (gcsr.L_VAL + p) ∧ μ' (gcsr.L_VAL + p) < 2 ^ w) ∧
          ∀ a < G0, μ' a = μ a)

/-- Input cells of the de-merge part (besides `FLAG`): the CSR, `ROWS`, `GOFF`, `XI`, `REG`, the
group solutions. -/
def sr2bd2DemIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (nB nG ROWS GOFF XI REG SOLS nS : ℕ) (a : ℕ) : Prop :=
  sr2bd2GcsrIn csr nB nG ROWS GOFF XI REG a ∨ (SOLS ≤ a ∧ a < SOLS + 5 * nS)

/-- **S1b-2c. De-merge.** Args `[numR, numI, numJ, 2^w, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, nB,
nG, ROWS, GOFF, XI, REG, SOLS, nS, FLAG, OUT, SCRATCH]`. From the list of all solutions of the
group instance at `SOLS` (`nS` records), writes the solutions at the registered reads at `OUT`
(probe `L(r, j)` for `T(i, j) − e` at each group solution of the shifted read) and clears their
flags. `Kc` (ghost) bounds the group degrees. `FLAG` may overlap the other inputs (the round
contract does not exclude it), so clear the flags after the last read of an input. (Sort the group solutions by group, chain the
registered reads by shifted key in a table of size `numI · 2^w` per group.) -/
def Sr2bd2DemSpec : Prop :=
  ∃ (P : Program) (i cT cS cW cD : ℕ),
    ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (eb nB nG ROWS GOFF XI REG SOLS nS FLAG OUT SCRATCH Kc : ℕ) (G : Sr2bd2Grp numR nB nG eb)
      (hG : 0 < nG) (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ)
      (gl : List (SrSol nG numI numJ w)),
      G.Mem μ ROWS GOFF →
      (∀ k : Fin nB, μ (XI + k.val) = ((ξ k).val : ℤ)) →
      (∀ p < csr.eOff numR, μ (REG + p) = if p ∈ reg then 1 else 0) →
      ↑reg ⊆ G.pos csr →
      gl.Nodup → gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg) → nS = gl.length →
      Seg μ SOLS (gl.flatMap srSolWords) →
      (∀ g i d, d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i →
        sr2stDeg (sr2bd2GInst inst csr G hG ξ reg) g i d ≤ Kc) →
      (∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) →
      (∀ a, (sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS nS a ∨
        (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)) → a < SCRATCH) →
      OUT + 5 * (sr2bdSolsAt csr ↑reg).card ≤ SCRATCH →
      (∀ a, (sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS nS a ∨
        (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)) →
        a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr ↑reg).card ≤ a) →
      SCRATCH + cS * (1 + nG + nS + numI * 2 ^ w + csr.eOff numR) ≤ lim.space →
      (lim.space : ℤ) ≤ lim.word →
      ((cW * ((1 + numI) * (1 + numJ) * 2 ^ w)) : ℕ) ≤ lim.word →
      dp + cD ≤ lim.depth →
      Meets lim (P ++ R) i dp
        ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
          [(nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (SOLS : ℤ), (nS : ℤ),
            (FLAG : ℤ), (OUT : ℤ), (SCRATCH : ℤ)]) μ
        (cT * (1 + nB + nG + csr.eOff numR + numI * 2 ^ w + nS + (w + 1) * reg.card * Kc))
        (fun res μ' => ∃ outList : List (SrSol numR numI numJ w),
          outList.Nodup ∧ outList.toFinset = sr2bdSolsAt csr ↑reg ∧
          res = (outList.length : ℤ) ∧ Seg μ' OUT (outList.flatMap srSolWords) ∧
          (∀ p < csr.eOff numR, μ' (FLAG + p) = if p ∈ reg then 0 else μ (FLAG + p)) ∧
          ∀ a < SCRATCH, (a < FLAG ∨ FLAG + csr.eOff numR ≤ a) →
            (a < OUT ∨ OUT + 5 * outList.length ≤ a) → μ' a = μ a)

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
# Shared-rows 2.8532298: S2b, tally from layout core and corrections (`ModSr2StepTally`)

`sr2st_tally_of_layout_done : type_of% @sr2st_tally_of_layout`. The tally procedure calls the
layout core (raw marks `own + foreign`, tuple system in `[SCRATCH, TEND)`), reads
`nReads = eOff numR`, and calls the corrections, which subtract the foreign marks.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Arithmetic and CSR helpers -/

/-- At a served parameter of a step, `F − d > 0` (from the setup estimate). -/
theorem sr2stT_F_sub_d_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    {xs : List ℚ} (hdom : S.dom xs) : 0 < sr2fsF (S.st xs) - S.d xs := by
  obtain ⟨parent, t, ht, inv⟩ := hset xs hdom
  have h1 := inv.A_gt; have h2 := inv.B_gt; have h3 := inv.RG; have h4 := inv.G_lt
  have h5 := inv.w_lt; have h6 := inv.dk; have h7 := inv.k_pos
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  unfold sr2fsF
  linarith

/-- The reads of one row are at most `numI · 2^w` (distinct `(i, d)` pairs). -/
theorem sr2stT_row_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : ℕ) (hv : v < numR) :
    csr.eOff (v + 1) - csr.eOff v ≤ numI * 2 ^ w := by
  have hinj : Set.InjOn (fun p => (csr.eI p, csr.eD p))
      (↑(Finset.Ico (csr.eOff v) (csr.eOff (v + 1))) : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    exact csr.he_nodup ⟨v, hv⟩ p₁ p₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2 heq.1 heq.2
  have h := Finset.card_le_card_of_injOn (fun p => (csr.eI p, csr.eD p))
    (t := (Finset.univ : Finset (Fin numI × ZMod (2 ^ w))))
    (fun _ _ => by simp) hinj
  simpa [Nat.card_Ico, Finset.card_univ, Fintype.card_prod, ZMod.card] using h

/-- Offsets are bounded by `k · numI · 2^w`. -/
theorem sr2stT_eOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ k ≤ numR, csr.eOff k ≤ k * (numI * 2 ^ w) := by
  intro k hk
  induction k with
  | zero => simp [csr.heOff_zero]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := sr2stT_row_le csr k (by omega)
    have h3 := csr.heOff_mono k (by omega)
    rw [Nat.succ_mul]; omega

/-- Offsets are monotone up to `numR`. -/
theorem sr2stT_eOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ numR) :
    csr.eOff j ≤ csr.eOff k := by
  induction k with
  | zero => simp at hjk; subst hjk; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (csr.heOff_mono k (by omega))

/-- Every read position lies in some row. -/
theorem sr2stT_row_of_lt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {p : ℕ} (hp : p < csr.eOff numR) :
    ∃ v : Fin numR, csr.eOff v.val ≤ p ∧ p < csr.eOff (v.val + 1) := by
  have key : ∀ k ≤ numR, p < csr.eOff k →
      ∃ v : Fin numR, csr.eOff v.val ≤ p ∧ p < csr.eOff (v.val + 1) := by
    intro k
    induction k with
    | zero => intro _ h; simp [csr.heOff_zero] at h
    | succ k ih =>
      intro hk h
      by_cases h' : p < csr.eOff k
      · exact ih (by omega) h'
      · exact ⟨⟨k, by omega⟩, by simpa using h', h⟩
  exact key numR le_rfl hp

/-! ## 2. The need of the tally procedure -/

/-- Need of the tally procedure at `[N, numR, numI, numJ, 2^w]`: room for the layout core
(`PL`) and for the corrections at the largest parameters `[N, numR·numI·2^w, numJ+1, 2^w, PL]`
(`PC`). -/
def sr2stTNeed (sl kl sc kc : ℕ) : List ℕ → Need
  | [a, b, c, d, e] =>
      let PL := polyBound sl kl [a, b, c, d, e]
      let PC := polyBound sc kc [a, b * c * e, d + 1, e, PL]
      { word := PL + PC + 1, cells := PL + PC, depth := PL + PC + 1 }
  | _ => ⟨0, 0, 0⟩

theorem sr2stT_need_poly (sl kl sc kc : ℕ) : PolyNeedN (sr2stTNeed sl kl sc kc) := by
  refine ⟨sl + sc + 5 * kc * (sl + 1) + 2, kl + 5 * kc * (kl + 1), fun ps => ?_⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    try simp [sr2stTNeed]
  set U := (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) with hU
  have hPB : ∀ s k, polyBound s k [a, b, c, d, e] = 2 ^ s * U ^ k := by
    intro s k; simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hU]
  have hU1 : 1 ≤ U := by rw [hU]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hpow : ∀ k, 1 ≤ U ^ k := fun k => Nat.one_le_pow _ _ hU1
  set PL := polyBound sl kl [a, b, c, d, e] with hPL
  have hPLe : PL = 2 ^ sl * U ^ kl := by rw [hPL, hPB]
  set M := 2 ^ (sl + 1) * U ^ (kl + 1) with hM
  have hUk : U ^ kl ≤ U ^ (kl + 1) := Nat.pow_le_pow_right hU1 (by omega)
  have hU_le : U ≤ U ^ (kl + 1) := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ (kl + 1) := Nat.pow_le_pow_right hU1 (by omega)
  have h2 : 2 ≤ 2 ^ (sl + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (sl + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2UM : 2 * U ≤ M := Nat.mul_le_mul h2 hU_le
  have hUM : U ≤ M := by omega
  have hPL1 : PL + 1 ≤ M := by
    have h1 : 1 ≤ 2 ^ sl * U ^ kl := Nat.mul_pos (Nat.two_pow_pos _) (hpow kl)
    have h3 : 2 ^ sl * U ^ kl ≤ 2 ^ sl * U ^ (kl + 1) := Nat.mul_le_mul_left _ hUk
    have h4 : M = 2 * (2 ^ sl * U ^ (kl + 1)) := by rw [hM, pow_succ]; ring
    omega
  have hbU : b * c * e + 1 ≤ U := by
    have : (b + 1) * (c + 1) * (e + 1) ≤ U := by
      rw [hU]
      calc (b + 1) * (c + 1) * (e + 1) = 1 * ((b + 1) * ((c + 1) * (1 * (e + 1)))) := by ring
        _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by
          gcongr <;> omega
    nlinarith [Nat.zero_le (b * c), Nat.zero_le (b * e), Nat.zero_le (c * e)]
  have haU : a + 1 ≤ U := by
    rw [hU]
    calc a + 1 = (a + 1) * (1 * (1 * (1 * 1))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  have hdU : d + 1 ≤ U := by
    rw [hU]
    calc d + 1 = 1 * (1 * (1 * ((d + 1) * 1))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  have heU : e + 1 ≤ U := by
    rw [hU]
    calc e + 1 = 1 * (1 * (1 * (1 * (e + 1)))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  clear_value M PL U
  have hprod : (a + 1) * ((b * c * e + 1) * ((d + 1 + 1) * ((e + 1) * (PL + 1)))) ≤ M ^ 5 := by
    calc _ ≤ M * (M * (M * (M * M))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hPL1)))
      _ = M ^ 5 := by ring
  have hPC : polyBound sc kc [a, b * c * e, d + 1, e, PL] ≤
      2 ^ (sc + 5 * kc * (sl + 1)) * U ^ (5 * kc * (kl + 1)) := by
    have : polyBound sc kc [a, b * c * e, d + 1, e, PL] =
        2 ^ sc * ((a + 1) * ((b * c * e + 1) * ((d + 1 + 1) * ((e + 1) * (PL + 1))))) ^ kc := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [this]
    calc 2 ^ sc * ((a + 1) * ((b * c * e + 1) * ((d + 1 + 1) * ((e + 1) * (PL + 1))))) ^ kc
        ≤ 2 ^ sc * (M ^ 5) ^ kc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod _)
      _ = 2 ^ sc * (2 ^ ((sl + 1) * (5 * kc)) * U ^ ((kl + 1) * (5 * kc))) := by
        rw [hM, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
      _ = 2 ^ (sc + 5 * kc * (sl + 1)) * U ^ (5 * kc * (kl + 1)) := by
        rw [pow_add, mul_assoc, show (sl + 1) * (5 * kc) = 5 * kc * (sl + 1) by ring,
          show (kl + 1) * (5 * kc) = 5 * kc * (kl + 1) by ring]
  set S := sl + sc + 5 * kc * (sl + 1) with hS
  set K := kl + 5 * kc * (kl + 1) with hK
  have hX : 1 ≤ 2 ^ S * U ^ K := Nat.mul_pos (Nat.two_pow_pos _) (hpow K)
  have hL' : PL ≤ 2 ^ S * U ^ K := by
    rw [hPLe]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right hU1 (by omega))
  have hC' : 2 ^ (sc + 5 * kc * (sl + 1)) * U ^ (5 * kc * (kl + 1)) ≤ 2 ^ S * U ^ K :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right hU1 (by omega))
  have htot : PL + polyBound sc kc [a, b * c * e, d + 1, e, PL] + 1 ≤
      polyBound (S + 2) K [a, b, c, d, e] := by
    rw [hPB, pow_add]
    have : 2 ^ S * 2 ^ 2 * U ^ K = 4 * (2 ^ S * U ^ K) := by ring
    omega
  exact ⟨htot, by omega, htot⟩

/-! ## 3. Locals and costs of the body -/

theorem sr2stT_vars_val (l : List ℤ) (μ : ℕ → ℤ) :
    ((List.range l.length).map Expr.var).map (·.val ⟨frame l, μ⟩) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [Expr.val, frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

theorem sr2stT_vars_cost (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map fun k => Expr.var (f k)).map Expr.cost).sum = n := by
  simp [List.map_map, Function.comp_def, Expr.cost]

theorem sr2stT_frame_es (pre : List ℤ) (hpre : pre.length = 16) (es : List ℕ) (k : ℕ)
    (hk : k < es.length) :
    frame (pre ++ es.map (fun e : ℕ => (e : ℤ))) (16 + k) = (es[k] : ℤ) := by
  simp [frame, List.getD_eq_getElem?_getD, List.getElem?_append_right, hpre, hk]

theorem sr2stT_pb5_mono {s k a b c d e a' b' c' d' e' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    polyBound s k [a, b, c, d, e] ≤ polyBound s k [a', b', c', d', e'] := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  gcongr

/-- Cost of the tally: the layout at `ε/5`, the corrections at `ε/5 + 4η ≤ ε`, and the glue. -/
theorem sr2stT_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) {N : ℕ}
    {xs : List ℚ} (hdom : S.dom xs) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {η : ℚ}
    (hη : (η : ℝ) ≤ ε / 5) {Cl Cc : ℝ} {Kl Kc : ℕ} (hCl : 0 ≤ Cl) (hCc : 0 ≤ Cc) {Tl Tc c0 : ℕ}
    (hTl : (Tl : ℝ) ≤ sr2stBudget S Cl Kl (ε / 5) N xs)
    (hTc : (Tc : ℝ) ≤ sr2stBudget S Cc Kc (ε / 5 + 4 * η) N xs) :
    ((Tl + Tc + c0 : ℕ) : ℝ) ≤ sr2stBudget S (Cl + Cc + c0) (Kl + Kc) ε N xs := by
  unfold sr2stBudget at *
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x := Real.log (N : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by have := Real.log_nonneg hN1; linarith
  set E : ℝ := ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) with hE
  have hE0 : 0 ≤ E := by
    rw [hE]; exact_mod_cast (sr2stT_F_sub_d_pos hset hdom).le
  have hpl : x ^ Kl ≤ x ^ (Kl + Kc) := pow_le_pow_right₀ hx1 (by omega)
  have hpc : x ^ Kc ≤ x ^ (Kl + Kc) := pow_le_pow_right₀ hx1 (by omega)
  have hp1 : 1 ≤ x ^ (Kl + Kc) := one_le_pow₀ hx1
  have hrl : (N : ℝ) ^ (E + ε / 5) ≤ (N : ℝ) ^ (E + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hrc : (N : ℝ) ^ (E + (ε / 5 + 4 * η)) ≤ (N : ℝ) ^ (E + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hr1 : 1 ≤ (N : ℝ) ^ (E + ε) := Real.one_le_rpow hN1 (by linarith)
  have hxl : 0 ≤ x ^ Kl := by positivity
  have hxc : 0 ≤ x ^ Kc := by positivity
  have hA : Cl * x ^ Kl * (N : ℝ) ^ (E + ε / 5) ≤ Cl * x ^ (Kl + Kc) * (N : ℝ) ^ (E + ε) := by
    gcongr
  have hB : Cc * x ^ Kc * (N : ℝ) ^ (E + (ε / 5 + 4 * η)) ≤
      Cc * x ^ (Kl + Kc) * (N : ℝ) ^ (E + ε) := by gcongr
  have hC : (c0 : ℝ) ≤ c0 * x ^ (Kl + Kc) * (N : ℝ) ^ (E + ε) := by
    have h0 : (0 : ℝ) ≤ c0 := by positivity
    calc (c0 : ℝ) = c0 * 1 * 1 := by ring
      _ ≤ c0 * x ^ (Kl + Kc) * (N : ℝ) ^ (E + ε) := by gcongr
  have hTl' := hTl; have hTc' := hTc
  rw [show E + ε / 5 = E + ε / 5 from rfl] at hTl'
  push_cast
  nlinarith [hTl', hTc', hA, hB, hC]

/-! ## 4. The program -/

/-- Tally body: `TEND := layout(args)`, `nReads := mem[E_OFF + numR]`,
`corrections(N, 2^w, nP, nReads, BUCKETS, SCRATCH, TEND, es)`. -/
def sr2stTBody (m il ic : ℕ) : Stmt :=
  .call il ((List.range (16 + m)).map fun k => Expr.var k) (16 + m) ;;
  (.set (17 + m) (.load (.op .add (.var 6) (.var 1))) ;;
   .call ic ([Expr.var 0, .var 4, .var 11, .var (17 + m), .var 14, .var 15, .var (16 + m)] ++
      (List.range m).map fun k => Expr.var (16 + k)) 0)

/-- Tally program: the body, the layout core behind it, the corrections behind both. -/
def sr2stTProg (m : ℕ) (Pl : Program) (il : ℕ) (Pc : Program) (ic : ℕ) : Program :=
  Program.behind (Program.behind [sr2stTBody m (il + 1) (ic + (1 + Pl.length))] Pl) Pc

/-! ## 5. S2b -/

theorem sr2st_tally_of_layout_done : stub_pi% @sr2st_tally_of_layout.stmt := by
  intro S L b n kids route m har hL hset hlay hcorr ε hε
  obtain ⟨η, ηt, C0, K0, N0l, Pl, il, Tl, needL, Cl, Kl, hη, hηt, hηε, hN0l, hCl, hpolyL, hSolL,
    hRateL⟩ := hlay (ε / 5) (by positivity)
  obtain ⟨N0c, Pc, ic, Tc, needC, Cc, Kc, hN0c, hCc, hpolyC, hSolC, hRateC⟩ :=
    hcorr (ε / 5) (by positivity) ηt C0 K0 hηt
  obtain ⟨sl, kl, hbL⟩ := hpolyL
  obtain ⟨sc, kc, hbC⟩ := hpolyC
  refine ⟨η, max N0l N0c, sr2stTProg m Pl il Pc ic, 0,
    fun N es => Tl N es + Tc N es + (2 * m + 32), sr2stTNeed sl kl sc kc,
    Cl + Cc + ((2 * m + 32 : ℕ) : ℝ), Kl + Kc, hη, le_max_of_le_left hN0l, by positivity,
    sr2stT_need_poly sl kl sc kc, ?_, ?_⟩
  swap
  · intro N es hN hdom
    have hN1 : 1 ≤ N := le_trans hN0l (le_trans (le_max_left _ _) hN)
    exact sr2stT_cost hset hdom hN1 hε hηε hCl hCc
      (hRateL N es (le_trans (le_max_left _ _) hN) hdom)
      (hRateC N es (le_trans (le_max_right _ _) hN) hdom)
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS BUCKETS SCRATCH hN hpre hneed
  have hdom := hpre.dom
  have hlen : es.length = m := by simpa using har _ hdom
  -- the need
  set PL := polyBound sl kl [N, numR, numI, numJ, 2 ^ w] with hPL
  set PC := polyBound sc kc [N, numR * numI * 2 ^ w, numJ + 1, 2 ^ w, PL] with hPC
  have hNw : ((PL + PC + 1 : ℕ) : ℤ) ≤ lim.word := hneed.word
  have hNc : SCRATCH + (PL + PC) ≤ lim.space := hneed.cells
  have hNs : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hNd : dp + (PL + PC + 1) ≤ lim.depth := hneed.depth
  have hbL5 := hbL [N, numR, numI, numJ, 2 ^ w]
  have hneedL : (needL [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH (dp + 1) :=
    ⟨le_trans (by exact_mod_cast hbL5.1.trans (by omega : PL ≤ PL + PC + 1)) hNw,
      le_trans (by omega) hNc, hNs, le_trans (by omega) hNd⟩
  -- the layout call
  set pre : List ℤ := [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++
    sr2stCsrArgs csr ++ [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (SCRATCH : ℤ)]
    with hpre_def
  have hprelen : pre.length = 16 := by simp [hpre_def, sr2stCsrArgs]
  have hAlen : (pre ++ es.map (fun e : ℕ => (e : ℤ))).length = 16 + m := by simp [hprelen, hlen]
  have hML := hSolL [] lim (dp + 1) N es numR numI numJ w nP inst μ csr π POOL SLOTS BUCKETS
    SCRATCH (le_trans (le_max_left _ _) hN) hpre hneedL
  have hML' := sr2cd_meets_prefix (B := sr2stTProg m Pl il Pc ic)
    (by unfold sr2stTProg Program.behind; exact List.prefix_append _ _)
    (sr2cd_meets_behind (Q := [sr2stTBody m (il + 1) (ic + (1 + Pl.length))]) hML) R
  have hcs1 : (((List.range (16 + m)).map fun k => Expr.var k).map Expr.cost).sum = 16 + m :=
    sr2stT_vars_cost (fun k => k) _
  have hcs2 : (([Expr.var 0, .var 4, .var 11, .var (17 + m), .var 14, .var 15, .var (16 + m)] ++
      (List.range m).map fun k => Expr.var (16 + k)).map Expr.cost).sum = 7 + m := by
    rw [List.map_append, List.sum_append, sr2stT_vars_cost (fun k => 16 + k) m]
    simp [Expr.cost]
  refine Meets.of_body (body := sr2stTBody m (il + 1) (ic + (1 + Pl.length)))
    (by simp [sr2stTProg, Program.behind]) ?_
  refine Ends.callThen hML' ?_ ⟨fun e he => ?_, ?_⟩ (by omega) (by beta_reduce; rw [hcs1]; omega)
  rotate_left
  · simp only [List.mem_map, List.mem_range] at he
    obtain ⟨k, _, rfl⟩ := he
    trivial
  · have := sr2stT_vars_val (pre ++ es.map (fun e : ℕ => (e : ℤ))) μ
    rw [hAlen] at this
    exact this
  intro r μ1 hr
  obtain ⟨TEND, sys, hres, hle1, hle2, hmem, htup, hepre, hbk, hwd, hfr⟩ := hr
  subst hres
  rw [hcs1]
  -- nReads
  have hEin : sr2stIn csr (csr.E_OFF + numR) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hEsc : csr.E_OFF + numR < SCRATCH := hpre.room.below _ hEin
  have hEout := hpre.buck_disj _ (Or.inl hEin)
  have hEval : μ1 (csr.E_OFF + numR) = (csr.eOff numR : ℤ) := by
    rw [hfr _ hEsc hEout]; exact csr.heOff_mem numR le_rfl
  have hloc6 : (Function.update (frame (pre ++ es.map (fun e : ℕ => (e : ℤ)))) (16 + m)
      (TEND : ℤ)) 6 = (csr.E_OFF : ℤ) := by
    rw [Function.update_of_ne (by omega)]
    simp [frame, hpre_def, sr2stCsrArgs]
  have hloc1 : (Function.update (frame (pre ++ es.map (fun e : ℕ => (e : ℤ)))) (16 + m)
      (TEND : ℤ)) 1 = (numR : ℤ) := by
    rw [Function.update_of_ne (by omega)]
    simp [frame, hpre_def]
  refine Ends.setValThen (csr.eOff numR : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
  swap
  · refine ⟨⟨⟨trivial, trivial, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, hloc6, hloc1]
      rw [abs_of_nonneg (by positivity)]
      have : ((csr.E_OFF + numR : ℕ) : ℤ) < SCRATCH := by exact_mod_cast hEsc
      push_cast at this
      have : (SCRATCH : ℤ) ≤ lim.space := by exact_mod_cast (by omega : SCRATCH ≤ lim.space)
      linarith
    · simp only [Expr.val, Op.eval, hloc6, hloc1]; positivity
    · simp only [Expr.val, Op.eval, hloc6, hloc1]
      exact_mod_cast (by omega : csr.E_OFF + numR < lim.space)
    · simp only [Expr.val, Op.eval, hloc6, hloc1]
      rw [show ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR by omega]
      exact hEval
  -- the corrections call
  have hnR : csr.eOff numR ≤ numR * numI * 2 ^ w := by
    have := sr2stT_eOff_le csr numR le_rfl; rw [mul_assoc]; exact this
  have hnP : nP ≤ numJ + 1 := hpre.pool.2.2.2.2.1
  have hbC5 := hbC [N, csr.eOff numR, nP, 2 ^ w, TEND - SCRATCH]
  have hmono : polyBound sc kc [N, csr.eOff numR, nP, 2 ^ w, TEND - SCRATCH] ≤ PC :=
    sr2stT_pb5_mono le_rfl hnR hnP le_rfl (by have := hbL5.2.1; omega)
  have hneedC : (needC [N, csr.eOff numR, nP, 2 ^ w, TEND - SCRATCH]).Ok lim TEND (dp + 1) :=
    ⟨le_trans (by exact_mod_cast hbC5.1.trans (hmono.trans (by omega : PC ≤ PL + PC + 1))) hNw,
      le_trans (by have := hbL5.2.1; have := hbC5.2.1; omega) hNc, hNs,
      le_trans (by have := hbC5.2.2; omega) hNd⟩
  have htags : ∀ p < csr.eOff numR, ∀ a : Fin nP,
      μ1 (BUCKETS + 3 * (p * nP + a.val)) = (p : ℤ) := by
    intro p hp a
    obtain ⟨v, h1, h2⟩ := sr2stT_row_of_lt csr hp
    exact (hbk v p h1 h2 a).1
  have hwdC : ∀ p < csr.eOff numR, ∀ a : Fin nP,
      (sr2stFCnt sys p a : ℤ) ≤ μ1 (BUCKETS + 3 * (p * nP + a.val) + 1) ∧
        μ1 (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
        (sr2stFSum sys p a : ℤ) ≤ μ1 (BUCKETS + 3 * (p * nP + a.val) + 2) ∧
        μ1 (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word := by
    intro p hp a
    obtain ⟨v, h1, h2⟩ := sr2stT_row_of_lt csr hp
    obtain ⟨-, t2, t3⟩ := hbk v p h1 h2 a
    obtain ⟨w1, w2⟩ := hwd p hp a
    rw [t2] at w1 ⊢; rw [t3] at w2 ⊢
    refine ⟨?_, w1, ?_, w2⟩ <;> push_cast <;> omega
  have hMC := hSolC [] lim (dp + 1) N es numR numJ w nP sys μ1 (csr.eOff numR) BUCKETS SCRATCH
    TEND (le_trans (le_max_right _ _) hN) hdom hpre.ord hmem htup hepre hpre.buck_below htags
    hwdC hle1 hneedC
  have hlenB : (Program.behind [sr2stTBody m (il + 1) (ic + (1 + Pl.length))] Pl).length =
      1 + Pl.length := by
    simp only [Program.behind, List.length_append, List.length_map, List.length_singleton]
  have hMC0 := sr2cd_meets_behind
    (Q := Program.behind [sr2stTBody m (il + 1) (ic + (1 + Pl.length))] Pl) hMC
  rw [hlenB] at hMC0
  have hMC' := sr2cd_meets_prefix (B := sr2stTProg m Pl il Pc ic)
    (by unfold sr2stTProg; exact List.prefix_rfl) hMC0 R
  refine Ends.callLast hMC' (fun r μ2 h2 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
    (by beta_reduce; simp only [hcs2, Expr.cost]; omega)
  · dsimp only
    refine ⟨fun v p h1 h2' a => ?_, fun a ha hout => ?_⟩
    · have hp : p < csr.eOff numR :=
        lt_of_lt_of_le h2' (sr2stT_eOff_mono csr (Nat.succ_le_of_lt v.2) le_rfl)
      obtain ⟨t1, t2, t3⟩ := hbk v p h1 h2' a
      obtain ⟨u1, u2, u3⟩ := h2.1 p hp a
      refine ⟨u1, ?_, ?_⟩
      · rw [u2, t2]; push_cast; ring
      · rw [u3, t3]; push_cast; ring
    · rw [h2.2 a (by omega) hout, hfr a ha hout]
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at he
    rcases he with he | ⟨k, _, rfl⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · trivial
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      Expr.val]
    congr 1
    · simp [Function.update, frame, hpre_def, sr2stCsrArgs]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [if_neg (by omega), if_neg (by omega)]
    · apply List.ext_getElem (by simp [hlen])
      intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact sr2stT_frame_es pre hprelen es k (by omega)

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
# Shared-rows 2.8532298: S1b-2 round, pure math of the glue (`ModSr2BandRound2Math`)

* `Sr2bd2Grp`: the group index `gidx` of a batch index, the row maps `inB`, `gof`, `xi` at batch
  rows, and the rows of a group (`sr2bd2_rowsOf_eq`): at most `2^eb` of them.
* `sr2bd2_gdeg_le`: every group read of `sr2bd2GInst` has degree `≤ Kd + X` when the registered
  reads have `HIST`-interference `≤ X`.
* Counting: registered requests of a group, group reads `≤ |reg|`, solutions `≤ reads · K`.
* The pending set after the round.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2bd2Grp

variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem goff_mono' {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nG) : G.goff a ≤ G.goff b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (G.goff_mono b (by omega))

include G in
theorem nG_pos (hB : 0 < nB) : 0 < nG := by
  rcases Nat.eq_zero_or_pos nG with h | h
  · have h1 := G.goff_end; have h2 := G.goff_zero; subst h; omega
  · exact h

theorem gidx_ex {k : ℕ} (hk : k < nB) : ∃ g, k < G.goff (g + 1) := by
  have := nG_pos G (by omega)
  exact ⟨nG - 1, by rw [show nG - 1 + 1 = nG by omega, G.goff_end]; exact hk⟩

theorem gidx_spec {k : ℕ} (hk : k < nB) :
    G.gidx k < nG ∧ G.goff (G.gidx k) ≤ k ∧ k < G.goff (G.gidx k + 1) := by
  classical
  have hex := G.gidx_ex hk
  have hdef : G.gidx k = Nat.find hex := by
    unfold gidx; rw [dif_pos hex]
  have hs : k < G.goff (Nat.find hex + 1) := Nat.find_spec hex
  have hmin : ∀ g < Nat.find hex, ¬ k < G.goff (g + 1) := fun g hg => Nat.find_min hex hg
  have hnG := nG_pos G (by omega)
  rw [hdef]
  refine ⟨?_, ?_, hs⟩
  · by_contra h
    exact hmin (nG - 1) (by omega)
      (by rw [show nG - 1 + 1 = nG by omega, G.goff_end]; exact hk)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, G.goff_zero]; omega
    · have := hmin (Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this; omega

theorem gidx_eq {k g : ℕ} (hg : g < nG) (h1 : G.goff g ≤ k) (h2 : k < G.goff (g + 1)) :
    G.gidx k = g := by
  have hk : k < nB := by
    have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
    rw [G.goff_end] at this; omega
  obtain ⟨s1, s2, s3⟩ := G.gidx_spec hk
  rcases lt_trichotomy (G.gidx k) g with h | h | h
  · have := G.goff_mono' (a := G.gidx k + 1) (b := g) (by omega) (by omega); omega
  · exact h
  · have := G.goff_mono' (a := g + 1) (b := G.gidx k) (by omega) (by omega); omega

theorem choose_eq (k : Fin nB) (h : ∃ k', G.rows k' = G.rows k) : Classical.choose h = k :=
  G.rows_inj (Classical.choose_spec h)

theorem kof_rows (k : Fin nB) : G.kof (G.rows k) = k.val := by
  classical
  have h : ∃ k', G.rows k' = G.rows k := ⟨k, rfl⟩
  unfold kof; rw [dif_pos h, G.choose_eq k h]

theorem xi_rows {w : ℕ} (ξ : Fin nB → ZMod (2 ^ w)) (k : Fin nB) : G.xi ξ (G.rows k) = ξ k := by
  classical
  have h : ∃ k', G.rows k' = G.rows k := ⟨k, rfl⟩
  unfold xi; rw [dif_pos h, G.choose_eq k h]

theorem inB_rows (k : Fin nB) : G.inB (G.rows k) = true := by
  classical
  unfold inB; simp

theorem inB_iff (r : Fin numR) : G.inB r = true ↔ ∃ k, G.rows k = r := by
  classical
  unfold inB; simp

theorem gof_rows (hG : 0 < nG) (k : Fin nB) :
    (G.gof hG (G.rows k)).val = G.gidx k.val := by
  unfold gof; simp only [G.kof_rows k]
  exact Nat.mod_eq_of_lt (G.gidx_spec k.2).1

/-- Batch indices of group `g`. -/
noncomputable def kset (g : ℕ) : Finset (Fin nB) := by
  classical
  exact Finset.univ.filter fun k : Fin nB => G.gidx k.val = g

theorem mem_kset {g : ℕ} {k : Fin nB} : k ∈ G.kset g ↔ G.gidx k.val = g := by
  classical
  unfold kset; simp

theorem rowsOf_eq (hG : 0 < nG) (g : Fin nG) :
    sr2bdRowsOf G.inB (G.gof hG) g = (G.kset g.val).image G.rows := by
  classical
  ext r
  rw [sr2bd_mem_rowsOf, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := (G.inB_iff r).1 h1
    refine ⟨k, G.mem_kset.2 ?_, rfl⟩
    rw [← G.gof_rows hG k, h2]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨G.inB_rows k, Fin.ext ?_⟩
    rw [G.gof_rows hG k]; exact G.mem_kset.1 hk

theorem kset_sub (g : ℕ) (hg : g < nG) :
    (G.kset g).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico (G.goff g) (G.goff (g + 1)) := by
  intro k hk
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hk
  obtain ⟨k', hk', rfl⟩ := hk
  have h := G.mem_kset.1 hk'
  obtain ⟨_, s2, s3⟩ := G.gidx_spec k'.2
  rw [h] at s2 s3
  exact Finset.mem_Ico.2 ⟨s2, s3⟩

theorem kset_card (g : ℕ) (hg : g < nG) : (G.kset g).card ≤ 2 ^ eb := by
  have h := Finset.card_le_card (G.kset_sub g hg)
  rw [Finset.card_map, Nat.card_Ico] at h
  exact h.trans (G.grp_rows g hg)

theorem rowsOf_card (hG : 0 < nG) (g : Fin nG) :
    (sr2bdRowsOf G.inB (G.gof hG) g).card ≤ 2 ^ eb := by
  rw [G.rowsOf_eq hG g]
  exact Finset.card_image_le.trans (G.kset_card g.val g.2)

end Sr2bd2Grp

/-! ## Degrees of the group instance -/

section Deg

variable {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2bd2_mem_regF (csr : SrListCsr inst μ) (reg : Finset ℕ) (r : Fin numR) (i : Fin numI)
    (x : ZMod (2 ^ w)) :
    x ∈ sr2bd2RegF csr reg r i ↔ ∃ p ∈ reg, Sr2bdAtRow csr p r ∧ csr.eI p = i ∧ csr.eD p = x := by
  classical
  unfold sr2bd2RegF
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, h4⟩; exact ⟨p, h1, h2, h3, h4⟩
  · rintro ⟨p, h1, h2, h3, h4⟩; exact ⟨p, ⟨h1, h2, h3⟩, h4⟩

/-- A group read comes from a registered read of a batch row of its group. -/
theorem sr2bd2_gread (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) {g : Fin nG} {i : Fin numI}
    {d : ZMod (2 ^ w)} (hd : d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i) :
    ∃ k : Fin nB, ∃ p ∈ reg, G.gof hG (G.rows k) = g ∧ Sr2bdAtRow csr p (G.rows k) ∧
      csr.eI p = i ∧ d = csr.eD p - ξ k := by
  change d ∈ sr2bdGE G.inB (G.gof hG) (G.xi ξ) (sr2bd2RegF csr reg) g i at hd
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := sr2bd_mem_GE.1 hd
  obtain ⟨k, rfl⟩ := (G.inB_iff r).1 h1
  obtain ⟨p, hp, h4, h5, h6⟩ := (sr2bd2_mem_regF csr reg _ i _).1 h3
  refine ⟨k, p, hp, h2, h4, h5, ?_⟩
  rw [h6, G.xi_rows]; ring

/-- **Group degrees.** If every read has degree `≤ Kd`, `HIST` bounds the degrees, and every
registered read has `HIST`-interference `≤ X`, every group read has degree `≤ Kd + X`. -/
theorem sr2bd2_gdeg_le (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) {HIST Kd X : ℕ}
    (hH : Sr2bdHistIn inst μ HIST) (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kd)
    (hint : ∀ p ∈ reg, ∀ k : Fin nB, Sr2bdAtRow csr p (G.rows k) →
      sr2bd2Interf μ HIST numI G ξ k (csr.eI p).val (csr.eD p) ≤ X)
    (g : Fin nG) (i : Fin numI) (d : ZMod (2 ^ w))
    (hd : d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i) :
    sr2stDeg (sr2bd2GInst inst csr G hG ξ reg) g i d ≤ Kd + X := by
  classical
  obtain ⟨k, p, hp, hg, hrow, hi, rfl⟩ := sr2bd2_gread csr G hG ξ reg hd
  subst hg; subst hi
  set H : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ := fun v i x =>
    (μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val)).toNat with hHdef
  have hHle : ∀ v i x, sr2stDeg inst v i x ≤ H v i x := by
    intro v i x
    have := hH.1 v i x
    simp only [hHdef]; omega
  have hnn : ∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ w)),
      0 ≤ μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) := by
    intro v i x; have := hH.1 v i x; omega
  have hown : sr2stDeg inst (G.rows k) (csr.eI p) (csr.eD p) ≤ Kd :=
    hdeg _ _ _ (csr.he_sound _ p hrow.1 hrow.2)
  have hsum : ∑ r' ∈ (sr2bdRowsOf G.inB (G.gof hG) (G.gof hG (G.rows k))).erase (G.rows k),
      H r' (csr.eI p) (csr.eD p - G.xi ξ (G.rows k) + G.xi ξ r') ≤ X := by
    rw [G.rowsOf_eq hG, ← Finset.image_erase G.rows_inj, Finset.sum_image
      (fun a _ b _ h => G.rows_inj h)]
    have h0 := hint p hp k hrow
    unfold sr2bd2Interf at h0
    have hset : ((G.kset (G.gof hG (G.rows k)).val).erase k) =
        Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k.val ∧ k' ≠ k) := by
      ext k'
      simp only [Finset.mem_erase, G.mem_kset, Finset.mem_filter, Finset.mem_univ, true_and,
        G.gof_rows hG k]
      tauto
    rw [hset]
    have hcast : ((∑ k' ∈ Finset.univ.filter
        (fun k' : Fin nB => G.gidx k'.val = G.gidx k.val ∧ k' ≠ k),
        H (G.rows k') (csr.eI p) (csr.eD p - G.xi ξ (G.rows k) + G.xi ξ (G.rows k')) : ℕ) : ℤ) =
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k.val ∧ k' ≠ k),
          μ (HIST + ((G.rows k').val * numI + (csr.eI p).val) * 2 ^ w +
            (csr.eD p - ξ k + ξ k').val) := by
      push_cast
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [hHdef, G.xi_rows]
      exact Int.toNat_of_nonneg (hnn _ _ _)
    have : ((∑ k' ∈ Finset.univ.filter
        (fun k' : Fin nB => G.gidx k'.val = G.gidx k.val ∧ k' ≠ k),
        H (G.rows k') (csr.eI p) (csr.eD p - G.xi ξ (G.rows k) + G.xi ξ (G.rows k')) : ℕ) : ℤ)
        ≤ X := by rw [hcast]; exact h0
    exact_mod_cast this
  have := sr2bdGroupInst_deg_le_of inst G.inB (G.gof hG) (G.xi ξ) (sr2bd2RegF csr reg) H hHle
    (G.rows k) (csr.eI p) (csr.eD p) hown hsum
  rw [G.xi_rows] at this
  exact this

end Deg

/-! ## Counting -/

section Count

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- Telescoping the row lengths. -/
theorem sr2bd2_sum_rowlen (csr : SrListCsr inst μ) :
    ∑ v : Fin numR, (csr.eOff (v.val + 1) - csr.eOff v.val) = csr.eOff numR := by
  rw [Fin.sum_univ_eq_sum_range (fun v => csr.eOff (v + 1) - csr.eOff v)]
  have : ∀ n ≤ numR, ∑ v ∈ Finset.range n, (csr.eOff (v + 1) - csr.eOff v) = csr.eOff n := by
    intro n hn
    induction n with
    | zero => simp [csr.heOff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := csr.heOff_mono n (by omega); omega
  exact this numR le_rfl

/-- **Solutions per read.** If every read has degree `≤ K`, there are at most `eOff numR · K`
solutions. -/
theorem sr2bd2_sols_card_le (csr : SrListCsr inst μ) {K : ℕ}
    (hK : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ K) :
    (srListSols inst).card ≤ csr.eOff numR * K := by
  classical
  set Rd : Finset (Fin numR × Fin numI × ZMod (2 ^ w)) :=
    Finset.univ.filter fun q => q.2.2 ∈ inst.E q.1 q.2.1 with hRd
  have hsub : srListSols inst ⊆ Rd.biUnion fun q =>
      ((Finset.univ.filter fun j : Fin numJ => inst.T q.2.1 j - q.2.2 ∈ inst.L q.1 j).image
        fun j => (⟨q.1, q.2.1, q.2.2, j, inst.T q.2.1 j - q.2.2⟩ : SrSol numR numI numJ w)) := by
    intro s hs
    rw [mem_srListSols] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    refine Finset.mem_biUnion.2 ⟨(s.v, s.i, s.d), by simp [hRd, h1], ?_⟩
    have hl : s.l = inst.T s.i s.j - s.d := by rw [← h3]; ring
    refine Finset.mem_image.2 ⟨s.j, by simp [← hl, h2], ?_⟩
    rw [← hl]
  have hc : (Rd.biUnion fun q =>
      ((Finset.univ.filter fun j : Fin numJ => inst.T q.2.1 j - q.2.2 ∈ inst.L q.1 j).image
        fun j => (⟨q.1, q.2.1, q.2.2, j, inst.T q.2.1 j - q.2.2⟩ : SrSol numR numI numJ w))).card
      ≤ Rd.card * K := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun q hq => ?_
    refine Finset.card_image_le.trans ?_
    simp only [hRd, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hK _ _ _ hq
  have hR : Rd.card = csr.eOff numR := by
    rw [← sr2bd2_sum_rowlen csr]
    simp_rw [sr2bd_row_slice csr]
    rw [hRd, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]; simp
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hc
    _ = _ := by rw [hR]

theorem sr2bd2_eOff_le_capA (csr : SrListCsr inst μ) : csr.eOff numR ≤ numR * inst.capA := by
  rw [← sr2bd2_sum_rowlen csr]
  calc _ ≤ ∑ _v : Fin numR, inst.capA := Finset.sum_le_sum fun v _ => csr.row_eLen_le v
    _ = _ := by simp

theorem sr2bd2_lOff_le (csr : SrListCsr inst μ) : csr.lOff (numR * numJ) ≤ numR * numJ * 2 ^ w := by
  have : ∀ n ≤ numR * numJ, csr.lOff n ≤ n * 2 ^ w := by
    intro n hn
    induction n with
    | zero => simp [csr.hlOff_zero]
    | succ n ih =>
      have h1 := ih (by omega)
      have hJ : 0 < numJ := by
        rcases Nat.eq_zero_or_pos numJ with h | h
        · rw [h, Nat.mul_zero] at hn; omega
        · exact h
      have hv : n / numJ < numR := by
        rw [Nat.div_lt_iff_lt_mul hJ]; omega
      have h2 := csr.hl_len ⟨n / numJ, hv⟩ ⟨n % numJ, Nat.mod_lt _ hJ⟩
      simp only at h2
      rw [show n / numJ * numJ + n % numJ = n by rw [Nat.mul_comm]; exact Nat.div_add_mod n numJ]
        at h2
      have h3 := csr.hlOff_mono n (by omega)
      rw [Nat.succ_mul]; omega
  exact this _ le_rfl

end Count

section CountG

variable {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- The batch positions as a finset. -/
theorem sr2bd2_reg_card_le (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb)
    {reg : Finset ℕ} (hreg : ↑reg ⊆ G.pos csr) : reg.card ≤ G.bReads csr := by
  classical
  have hsub : reg ⊆ Finset.univ.biUnion fun k : Fin nB =>
      Finset.Ico (csr.eOff (G.rows k).val) (csr.eOff ((G.rows k).val + 1)) := by
    intro p hp
    obtain ⟨k, h1, h2⟩ := hreg hp
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_Ico.2 ⟨h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  unfold Sr2bd2Grp.bReads
  exact le_of_eq (Finset.sum_congr rfl fun k _ => Nat.card_Ico _ _)

/-- Registered requests of the rows of a group: at most the reads of the group's rows. -/
theorem sr2bd2_grp_reg_le (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (reg : Finset ℕ) (g : Fin nG) :
    ∑ r ∈ sr2bdRowsOf G.inB (G.gof hG) g, ∑ i, (sr2bd2RegF csr reg r i).card ≤
      ∑ k ∈ Finset.Ico (G.goff g.val) (G.goff (g.val + 1)),
        (if h : k < nB then csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val
          else 0) := by
  classical
  have hrow : ∀ r : Fin numR, ∑ i, (sr2bd2RegF csr reg r i).card ≤
      csr.eOff (r.val + 1) - csr.eOff r.val := by
    intro r
    calc ∑ i, (sr2bd2RegF csr reg r i).card
        ≤ ∑ i, (reg.filter fun p => Sr2bdAtRow csr p r ∧ csr.eI p = i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = (reg.filter fun p => Sr2bdAtRow csr p r).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := csr.eI) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.filter_filter]
      _ ≤ (Finset.Ico (csr.eOff r.val) (csr.eOff (r.val + 1))).card := by
          refine Finset.card_le_card fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          exact Finset.mem_Ico.2 hp.2
      _ = _ := Nat.card_Ico _ _
  rw [G.rowsOf_eq hG g, Finset.sum_image (fun a _ b _ h => G.rows_inj h)]
  calc _ ≤ ∑ k ∈ G.kset g.val, (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val) :=
        Finset.sum_le_sum fun k _ => hrow _
    _ = ∑ k ∈ (G.kset g.val).map ⟨Fin.val, Fin.val_injective⟩,
          (if h : k < nB then csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val
            else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [k.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset (G.kset_sub g.val g.2)

/-- The batch reads split into the groups. -/
theorem sr2bd2_bReads_eq (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) :
    G.bReads csr = ∑ g ∈ Finset.range nG, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)),
      (if h : k < nB then csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val
        else 0) := by
  set f : ℕ → ℕ := fun k =>
    if h : k < nB then csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val else 0
  have h1 : G.bReads csr = ∑ k ∈ Finset.range nB, f k := by
    unfold Sr2bd2Grp.bReads
    rw [← Fin.sum_univ_eq_sum_range f nB]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, k.2]
  have h2 : ∀ n ≤ nG, ∑ k ∈ Finset.range (G.goff n), f k =
      ∑ g ∈ Finset.range n, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k := by
    intro n hn
    induction n with
    | zero => simp [G.goff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (G.goff_mono n (by omega))]
  rw [h1, ← h2 nG le_rfl, G.goff_end]

/-- A position lies in at most one row. -/
theorem sr2bd2_atRow_unique (csr : SrListCsr inst μ) {p : ℕ} {r r' : Fin numR}
    (h : Sr2bdAtRow csr p r) (h' : Sr2bdAtRow csr p r') : r = r' := by
  rcases lt_trichotomy r.val r'.val with hl | hl | hl
  · have := sr2stT_eOff_mono csr (j := r.val + 1) (k := r'.val) (by omega) (by omega)
    have := h.2; have := h'.1; omega
  · exact Fin.ext hl
  · have := sr2stT_eOff_mono csr (j := r'.val + 1) (k := r.val) (by omega) (by omega)
    have := h'.2; have := h.1; omega

/-- Registered requests over all rows: at most `|reg|`. -/
theorem sr2bd2_regF_total (csr : SrListCsr inst μ) (reg : Finset ℕ) :
    ∑ r : Fin numR, ∑ i, (sr2bd2RegF csr reg r i).card ≤ reg.card := by
  classical
  have hrow : ∀ r : Fin numR, ∑ i, (sr2bd2RegF csr reg r i).card ≤
      (reg.filter fun p => Sr2bdAtRow csr p r).card := by
    intro r
    calc ∑ i, (sr2bd2RegF csr reg r i).card
        ≤ ∑ i, (reg.filter fun p => Sr2bdAtRow csr p r ∧ csr.eI p = i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = (reg.filter fun p => Sr2bdAtRow csr p r).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := csr.eI) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.filter_filter]
  refine (Finset.sum_le_sum fun r _ => hrow r).trans ?_
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card fun p hp => by
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hp
      exact (Finset.mem_filter.1 hr).1
  · intro r _ r' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hne (sr2bd2_atRow_unique csr (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp').2)

/-- Group reads are at most the registered reads. -/
theorem sr2bd2_greads_le (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) :
    ∑ g, ∑ i, ((sr2bd2GInst inst csr G hG ξ reg).E g i).card ≤ reg.card := by
  classical
  have h1 : ∀ g i, ((sr2bd2GInst inst csr G hG ξ reg).E g i).card ≤
      ∑ r ∈ sr2bdRowsOf G.inB (G.gof hG) g, (sr2bd2RegF csr reg r i).card := fun g i =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le)
  calc _ ≤ ∑ g, ∑ i, ∑ r ∈ sr2bdRowsOf G.inB (G.gof hG) g, (sr2bd2RegF csr reg r i).card :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => h1 g i
    _ = ∑ g, ∑ r ∈ sr2bdRowsOf G.inB (G.gof hG) g, ∑ i, (sr2bd2RegF csr reg r i).card := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ ≤ ∑ r : Fin numR, ∑ i, (sr2bd2RegF csr reg r i).card := by
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        · intro g _ g' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro r hr hr'
          rw [sr2bd_mem_rowsOf] at hr hr'
          exact hne (hr.2.symm.trans hr'.2)
    _ ≤ _ := sr2bd2_regF_total csr reg

/-- The reads of a CSR: `eOff numR = Σ_v Σ_i |E v i|`. -/
theorem sr2bd2_eOff_eq (csr : SrListCsr inst μ) :
    csr.eOff numR = ∑ v, ∑ i, (inst.E v i).card := by
  rw [← sr2bd2_sum_rowlen csr]
  exact Finset.sum_congr rfl fun v _ => sr2bd_row_slice csr v

end CountG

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
# Shared-rows 2.8532298: S1b-2 round, size and cost arithmetic (`ModSr2BandRound2Rate`)

* `sr2bd2_kc_le`: `Kc = Kd + X ≤ 5 · N^{B − w + ζ + η}` and `≤ N^{B − w + ζ + η + y}` once
  `N^y ≥ 8` (the hypothesis of the capped call).
* `sr2bd2_w_le`: `w ≤ log₂ N + 5` at tight order.
* `sr2bd2_sizeEta_mono`: `Sr2SizeEta` is monotone in `η`.
* `sr2bd2_cost`: the cost of the round against `sr2stBudget`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `srExpSizeExact` is monotone in the rate (also for negative rates). -/
theorem sr2bd2_size_mono (n : ℕ) {a b : ℚ} (hab : a ≤ b) :
    srExpSizeExact n a ≤ srExpSizeExact n b := by
  rcases le_or_gt 0 a with ha | ha
  · exact srExpSizeExact_mono n ha hab
  · have : srDyadicExpExact (Nat.log2 n) a = 0 := by
      unfold srDyadicExpExact
      have : a.num.toNat = 0 := Int.toNat_eq_zero.2 (Rat.num_neg.2 ha).le
      simp [this]
    unfold srExpSizeExact
    rw [this, pow_zero]
    exact Nat.one_le_two_pow

theorem sr2bd2_sizeEta_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {N : ℕ}
    {s : Sr2Lists} {η η' : ℚ} (h : Sr2SizeEta N s η inst) (hη : η ≤ η') :
    Sr2SizeEta N s η' inst := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.trans (sr2bd2_size_mono N (by linarith)), h2.trans (sr2bd2_size_mono N (by linarith)),
    h3.trans (sr2bd2_size_mono N (by linarith)), h4.trans (sr2bd2_size_mono N (by linarith)),
    h5.trans (sr2bd2_size_mono N (by linarith))⟩

/-- `N^y ≥ 8` once `log₂ N · y ≥ 3`. -/
theorem sr2bd2_eight_le {N : ℕ} {y : ℚ} (hy : 0 ≤ y) (h : (3 : ℝ) ≤ (Nat.log2 N : ℝ) * (y : ℝ)) :
    8 ≤ srExpSizeExact N y := by
  have h3 : 3 ≤ srDyadicExpExact (Nat.log2 N) y := by
    rw [srDyadicExpExact_ge_iff _ _ hy]; exact_mod_cast h
  unfold srExpSizeExact
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h3

/-- **The capped degree bound.** -/
theorem sr2bd2_kc_le {N : ℕ} (hN : 2 ≤ N) {Bq wo η : ℚ} {eb w Kd X capB : ℕ}
    (hx : 0 ≤ Bq - wo + srExchRate N eb + η) (hw0 : 0 ≤ wo) (hB : 0 ≤ Bq + η)
    (hKd : Kd ≤ srExpSizeExact N (Bq - wo + srExchRate N eb + η))
    (hX : X * 2 ^ w ≤ 2 * (2 ^ eb * capB)) (hcap : capB ≤ srExpSizeExact N (Bq + η))
    (hord : srExpSizeExact N wo ≤ 2 ^ w) :
    Kd + X ≤ 5 * srExpSizeExact N (Bq - wo + srExchRate N eb + η) := by
  have hζ : 0 ≤ srExchRate N eb := by unfold srExchRate; positivity
  set x := Bq - wo + srExchRate N eb + η with hxdef
  have h1 : 2 ^ eb * capB ≤ srExpSizeExact N (srExchRate N eb + (Bq + η)) := by
    rw [← sr2bd_size_exch hN eb]
    exact (Nat.mul_le_mul_left _ hcap).trans (srExpSizeExact_mul_le N hζ hB)
  have h2 : srExpSizeExact N (srExchRate N eb + (Bq + η)) ≤
      2 * (srExpSizeExact N x * srExpSizeExact N wo) := by
    have : srExchRate N eb + (Bq + η) = x + wo := by rw [hxdef]; ring
    rw [this]; exact srExpSizeExact_le_two_mul N hx hw0
  have h3 : X * 2 ^ w ≤ (4 * srExpSizeExact N x) * 2 ^ w := by
    calc X * 2 ^ w ≤ 2 * (2 ^ eb * capB) := hX
      _ ≤ 2 * (2 * (srExpSizeExact N x * srExpSizeExact N wo)) := by omega
      _ = 4 * srExpSizeExact N x * srExpSizeExact N wo := by ring
      _ ≤ 4 * srExpSizeExact N x * 2 ^ w := Nat.mul_le_mul_left _ hord
  have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos w)
  omega

theorem sr2bd2_kc_le' {N : ℕ} {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) {K : ℕ}
    (hK : K ≤ 5 * srExpSizeExact N x) (h8 : 8 ≤ srExpSizeExact N y) :
    K ≤ srExpSizeExact N (x + y) := by
  have := srExpSizeExact_mul_le N hx hy
  have h5 : 5 * srExpSizeExact N x ≤ srExpSizeExact N x * srExpSizeExact N y := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- At tight order with `wo ≤ 1`, `w ≤ log₂ N + 5`. -/
theorem sr2bd2_w_le {N : ℕ} {wo : ℚ} {w : ℕ} (hwo : wo ≤ 1) (h : Sr2TightOrd N wo w) :
    w ≤ Nat.log2 N + 5 := by
  have h1 : srExpSizeExact N wo ≤ 2 ^ Nat.log2 N := by
    calc srExpSizeExact N wo ≤ srExpSizeExact N 1 := sr2bd2_size_mono N hwo
      _ = 2 ^ Nat.log2 N := by
        unfold srExpSizeExact srDyadicExpExact; simp
  have h2 : 2 ^ w ≤ 2 ^ (Nat.log2 N + 5) := by
    rw [pow_add]; have := h.2; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

/-- `N^2` bounds the exact size at rate `≤ 2`. -/
theorem sr2bd2_size_le_pow {N : ℕ} (hN : 1 ≤ N) {r : ℚ} {k : ℕ} (hr : r ≤ k) :
    srExpSizeExact N r ≤ N ^ k := by
  have h1 := sr2bd2_size_mono N hr
  have h2 : (srExpSizeExact N (k : ℚ) : ℝ) ≤ (N : ℝ) ^ ((k : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN (by positivity)
  have h3 : (N : ℝ) ^ (((k : ℚ) : ℝ)) = ((N ^ k : ℕ) : ℝ) := by
    push_cast; exact Real.rpow_natCast _ _
  rw [h3] at h2
  exact h1.trans (by exact_mod_cast h2)

/-- **Cost of the round.** The capped call at `ε/2`, the rest within
`c0 (log₂ N + 6) N^{F−d+8η}`, `8η ≤ ε/2`. -/
theorem sr2bd2_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) {N : ℕ}
    {xs : List ℚ} (hdom : S.dom xs) (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) {η : ℚ} (hη0 : 0 ≤ η)
    (hη : 8 * (η : ℝ) ≤ ε / 2) {Cc : ℝ} {Kc : ℕ} (hCc : 0 ≤ Cc) {Tc c0 : ℕ}
    (hTc : (Tc : ℝ) ≤ sr2stBudget S Cc Kc (ε / 2) N xs) :
    ((Tc + c0 * (Nat.log2 N + 6) *
        srExpSizeExact N (sr2fsF (S.st xs) - S.d xs + 8 * η) : ℕ) : ℝ) ≤
      sr2stBudget S (Cc + 12 * c0) (Kc + 1) ε N xs := by
  unfold sr2stBudget at *
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set x := Real.log (N : ℝ) + 1 with hx
  have hlog0 := Real.log_nonneg hN1
  have hx1 : 1 ≤ x := by linarith
  have hFd := sr2stT_F_sub_d_pos hset hdom
  set E : ℝ := ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) with hE
  have hE0 : 0 ≤ E := by rw [hE]; exact_mod_cast hFd.le
  -- the size
  have hS : (srExpSizeExact N (sr2fsF (S.st xs) - S.d xs + 8 * η) : ℝ) ≤ (N : ℝ) ^ (E + ε / 2) := by
    have h1 := srExpSizeExact_le_rpow (n := N) (by omega)
      (r := sr2fsF (S.st xs) - S.d xs + 8 * η) (by linarith)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    rw [hE]; push_cast; linarith
  -- the log
  have hL : ((Nat.log2 N : ℕ) : ℝ) + 6 ≤ 12 * x := by
    have h2 : ((2 : ℝ)) ^ (Nat.log2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
    have h3 : ((Nat.log2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log N := by
      have := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at this
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have : ((Nat.log2 N : ℕ) : ℝ) ≤ 2 * Real.log N := by
      have h0 : (0 : ℝ) ≤ (Nat.log2 N : ℕ) := by positivity
      nlinarith
    linarith
  have hpow : x ^ Kc ≤ x ^ (Kc + 1) := pow_le_pow_right₀ hx1 (by omega)
  have hpx : x ^ (Kc + 1) = x ^ Kc * x := pow_succ _ _
  have hp1 : 1 ≤ x ^ Kc := one_le_pow₀ hx1
  have hrc : (N : ℝ) ^ (E + ε / 2) ≤ (N : ℝ) ^ (E + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNp : 0 ≤ (N : ℝ) ^ (E + ε / 2) := by positivity
  have hA : Cc * x ^ Kc * (N : ℝ) ^ (E + ε / 2) ≤ Cc * x ^ (Kc + 1) * (N : ℝ) ^ (E + ε) := by
    gcongr
  have hc0 : (0 : ℝ) ≤ c0 := by positivity
  have hB : (c0 : ℝ) * (((Nat.log2 N : ℕ) : ℝ) + 6) *
      (srExpSizeExact N (sr2fsF (S.st xs) - S.d xs + 8 * η) : ℝ) ≤
      12 * c0 * x ^ (Kc + 1) * (N : ℝ) ^ (E + ε) := by
    have hS0 : (0 : ℝ) ≤ (srExpSizeExact N (sr2fsF (S.st xs) - S.d xs + 8 * η) : ℝ) := by
      positivity
    calc (c0 : ℝ) * (((Nat.log2 N : ℕ) : ℝ) + 6) *
          (srExpSizeExact N (sr2fsF (S.st xs) - S.d xs + 8 * η) : ℝ)
        ≤ c0 * (12 * x) * (N : ℝ) ^ (E + ε / 2) := by gcongr
      _ ≤ 12 * c0 * (x ^ Kc * x) * (N : ℝ) ^ (E + ε) := by
          have hx0 : 0 ≤ x := by linarith
          have : x ≤ x ^ Kc * x := by nlinarith
          calc (c0 : ℝ) * (12 * x) * (N : ℝ) ^ (E + ε / 2)
              = 12 * c0 * x * (N : ℝ) ^ (E + ε / 2) := by ring
            _ ≤ 12 * c0 * (x ^ Kc * x) * (N : ℝ) ^ (E + ε) := by gcongr
      _ = 12 * c0 * x ^ (Kc + 1) * (N : ℝ) ^ (E + ε) := by rw [hpx]
  push_cast
  nlinarith [hTc, hA, hB]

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
# Kind RAM library, frame writer: the two-level Horner code (`ModSr2LayAffineKindRamFrH`)

Family-agnostic (prefix `sr2lkrfh`). The procedure `sr2lkrfhBody`, args `[pre, DIG, t, G, RAD]`,
computes the mixed-frame code `sr2lnkfEnc bs t pre dig` (ModSr2LayNestedKindFamFrame) of a
prefix and a digit array: `RAD[g] = bs[g]` (`G = |bs|`, radices positive),
`DIG[s·G + g] = dig s g`. It runs the Horner scheme over rows `s = t−1, …, 0` and groups
`g = 0, …, G−1`: `x ← x · bs[g] + dig s g`. Every intermediate value is at most the result,
so the word bound is `Enc ≤ word` (`sr2lkrfh_meets`, time `sr2lkrfhT t G = t (20G + 24) + 6`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Math -/

/-- Horner over the first `r` groups of one row, starting from `x`. -/
def sr2lkrfhR (bs : List ℕ) (x : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => sr2lkrfhR bs x d r * bs.getD r 1 + d r

/-- Horner over rows `t−1, …, 0` of row codes `f`, starting from `x`. -/
def sr2lkrfhG (D : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, t + 1 => sr2lkrfhG D f (x * D + f t) t

theorem sr2lkrfh_R_cons (b : ℕ) (bs : List ℕ) (x : ℕ) (d : ℕ → ℕ) :
    ∀ r, sr2lkrfhR (b :: bs) x d (r + 1) = sr2lkrfhR bs (x * b + d 0) (fun j => d (j + 1)) r
  | 0 => by simp [sr2lkrfhR]
  | r + 1 => by
    rw [sr2lkrfhR, sr2lkrfh_R_cons b bs x d r, sr2lkrfhR]
    simp

/-- A full row is `x · Π bs + EncS bs d`. -/
theorem sr2lkrfh_R_len : ∀ (bs : List ℕ) (x : ℕ) (d : ℕ → ℕ),
    sr2lkrfhR bs x d bs.length = x * bs.prod + sr2itEncS bs d
  | [], x, d => by simp [sr2lkrfhR, sr2itEncS]
  | b :: bs, x, d => by
    rw [List.length_cons, sr2lkrfh_R_cons, sr2lkrfh_R_len bs]
    simp only [List.prod_cons, sr2itEncS]
    ring

theorem sr2lkrfh_G_eq (D : ℕ) (f : ℕ → ℕ) : ∀ (t x : ℕ),
    sr2lkrfhG D f x t = x * D ^ t + sr2itEncD D f t
  | 0, x => by simp [sr2lkrfhG, sr2itEncD]
  | t + 1, x => by
    rw [sr2lkrfhG, sr2lkrfh_G_eq D f t, sr2itEncD]
    ring

/-- The rows done after `q` outer rounds. -/
def sr2lkrfhX (bs : List ℕ) (t pre : ℕ) (dig : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => pre
  | q + 1 => sr2lkrfhR bs (sr2lkrfhX bs t pre dig q) (dig (t - 1 - q)) bs.length

/-- The row codes. -/
def sr2lkrfhF (bs : List ℕ) (dig : ℕ → ℕ → ℕ) (s : ℕ) : ℕ := sr2itEncS bs (dig s)

theorem sr2lkrfh_X_inv (bs : List ℕ) (t pre : ℕ) (dig : ℕ → ℕ → ℕ) :
    ∀ q ≤ t, sr2lkrfhG bs.prod (sr2lkrfhF bs dig) (sr2lkrfhX bs t pre dig q) (t - q) =
      sr2lkrfhG bs.prod (sr2lkrfhF bs dig) pre t
  | 0, _ => by simp [sr2lkrfhX]
  | q + 1, hq => by
    rw [← sr2lkrfh_X_inv bs t pre dig q (by omega)]
    rw [show t - q = (t - (q + 1)) + 1 by omega, sr2lkrfhG, sr2lkrfhX, sr2lkrfh_R_len,
      show t - 1 - q = t - (q + 1) by omega]
    rfl

/-- **The Horner result** is the mixed-frame code. -/
theorem sr2lkrfh_X_t (bs : List ℕ) (t pre : ℕ) (dig : ℕ → ℕ → ℕ) :
    sr2lkrfhX bs t pre dig t = sr2lnkfEnc bs t pre dig := by
  have h := sr2lkrfh_X_inv bs t pre dig t le_rfl
  rw [Nat.sub_self, sr2lkrfhG] at h
  rw [h, sr2lkrfh_G_eq]
  rfl

theorem sr2lkrfh_G_ge {D : ℕ} (hD : 0 < D) (f : ℕ → ℕ) (t x : ℕ) : x ≤ sr2lkrfhG D f x t := by
  rw [sr2lkrfh_G_eq]
  have : 1 ≤ D ^ t := Nat.one_le_pow _ _ hD
  nlinarith

theorem sr2lkrfh_R_mono {bs : List ℕ} (hpos : ∀ g < bs.length, 0 < bs.getD g 1) (x : ℕ)
    (d : ℕ → ℕ) : ∀ {r r'}, r ≤ r' → r' ≤ bs.length → sr2lkrfhR bs x d r ≤ sr2lkrfhR bs x d r'
  | r, r', hrr, hr' => by
    induction r' with
    | zero => obtain rfl : r = 0 := by omega
              exact le_rfl
    | succ r' ih =>
      rcases Nat.eq_or_lt_of_le hrr with h | h
      · rw [h]
      · have h1 := ih (by omega) (by omega)
        have h2 := hpos r' (by omega)
        show _ ≤ sr2lkrfhR bs x d r' * bs.getD r' 1 + d r'
        nlinarith

theorem sr2lkrfh_X_le {bs : List ℕ} (hpos : ∀ g < bs.length, 0 < bs.getD g 1) (t pre : ℕ)
    (dig : ℕ → ℕ → ℕ) {q : ℕ} (hq : q ≤ t) :
    sr2lkrfhX bs t pre dig q ≤ sr2lnkfEnc bs t pre dig := by
  have hD : 0 < bs.prod := List.prod_pos fun b hb => by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hb
    have := hpos g hg
    rwa [List.getD_eq_getElem _ _ hg] at this
  have h := sr2lkrfh_X_inv bs t pre dig q hq
  have ht : sr2lkrfhX bs t pre dig t = sr2lkrfhG bs.prod (sr2lkrfhF bs dig) pre t := by
    simpa [Nat.sub_self, sr2lkrfhG] using sr2lkrfh_X_inv bs t pre dig t le_rfl
  rw [← sr2lkrfh_X_t, ht, ← h]
  exact sr2lkrfh_G_ge hD _ _ _

/-! ## 2. The procedure -/

/-- Inner loop over the groups. Locals: `0 x, 1 DIG, 2 t, 3 G, 4 RAD, 5 q, 6 g, 7 row base`. -/
def sr2lkrfhInner : Stmt :=
  Stmt.for 6 (v 3) (.set 0 (v 0 *' M (v 4 +' v 6) +' M (v 7 +' v 6)))

/-- The Horner procedure: args `[pre, DIG, t, G, RAD]`. -/
def sr2lkrfhBody : Stmt :=
  Stmt.for 5 (v 2) (.set 7 (v 1 +' (v 2 -' k 1 -' v 5) *' v 3) ;; sr2lkrfhInner)

/-- Time of the Horner procedure. -/
def sr2lkrfhT (t G : ℕ) : ℕ := t * (20 * G + 24) + 6

set_option maxHeartbeats 4000000 in
/-- **The Horner procedure meets** its contract: it returns the mixed-frame code and keeps the
memory. -/
theorem sr2lkrfh_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrfhBody)
    {μ : ℕ → ℤ} {bs : List ℕ} {t pre DIG RAD : ℕ} {dig : ℕ → ℕ → ℕ}
    (hpos : ∀ g < bs.length, 0 < bs.getD g 1)
    (hrad : ∀ g < bs.length, μ (RAD + g) = ((bs.getD g 1 : ℕ) : ℤ))
    (hdig : ∀ s < t, ∀ g < bs.length, μ (DIG + s * bs.length + g) = (dig s g : ℤ))
    (hsp1 : DIG + t * bs.length ≤ lim.space) (hsp2 : RAD + bs.length ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hV : (sr2lnkfEnc bs t pre dig : ℤ) ≤ lim.word) :
    Meets lim P p d [(pre : ℤ), (DIG : ℤ), (t : ℤ), (bs.length : ℤ), (RAD : ℤ)] μ
      (sr2lkrfhT t bs.length) (fun r μ' => r = (sr2lnkfEnc bs t pre dig : ℤ) ∧ μ' = μ) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrfhBody sr2lkrfhT
  obtain ⟨G, hG⟩ : ∃ G, bs.length = G := ⟨_, rfl⟩
  rw [hG] at hpos hrad hdig hsp1 hsp2 ⊢
  obtain ⟨V, hVd⟩ : ∃ V, sr2lnkfEnc bs t pre dig = V := ⟨_, rfl⟩
  rw [hVd] at hV ⊢
  have hXle : ∀ q ≤ t, sr2lkrfhX bs t pre dig q ≤ V := fun q hq => by
    rw [← hVd]; exact sr2lkrfh_X_le (hG ▸ hpos) t pre dig hq
  refine Ends.for (fun q σ => ∃ a b : ℤ, σ = ⟨frame [(sr2lkrfhX bs t pre dig q : ℤ), (DIG : ℤ),
      (t : ℤ), (G : ℤ), (RAD : ℤ), (q : ℤ), a, b], μ⟩) t (20 * G + 16) ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; ring_nf; omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrfhX]
  case bound =>
    rintro q σ - - ⟨a, b, rfl⟩
    simp
  case done =>
    rintro σ - ⟨a, b, rfl⟩
    refine ⟨?_, rfl⟩
    simp [frame, sr2lkrfh_X_t, hVd]
  case round =>
    rintro q σ hq - ⟨a, b, rfl⟩
    have hGt : (t - 1 - q) * G + G ≤ t * G := by
      have : (t - 1 - q + 1) * G ≤ t * G := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hcast : ((t : ℤ) - 1 - (q : ℤ)) * (G : ℤ) = (((t - 1 - q) * G : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    obtain ⟨w, hw⟩ : ∃ w, (t - 1 - q) * G = w := ⟨_, rfl⟩
    rw [hw] at hGt hcast
    obtain ⟨tG, htG⟩ : ∃ tG, t * G = tG := ⟨_, rfl⟩
    rw [htG] at hGt hsp1
    light_set (((DIG + w : ℕ) : ℤ)) using hcast
    unfold sr2lkrfhInner
    have hX1 := hXle (q + 1) (by omega)
    simp only [sr2lkrfhX] at hX1
    refine Ends.for (fun g σ => σ = ⟨frame [(sr2lkrfhR bs (sr2lkrfhX bs t pre dig q)
        (dig (t - 1 - q)) g : ℤ), (DIG : ℤ), (t : ℤ), (G : ℤ), (RAD : ℤ), (q : ℤ), (g : ℤ),
        ((DIG + w : ℕ) : ℤ)], μ⟩) G 12 ?istart ?iround ?idone ?ibound
      (by omega) (by simp only [Expr.cost]; omega)
    case istart =>
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrfhR]
    case ibound =>
      rintro g σ - - rfl
      simp
    case idone =>
      rintro σ - rfl
      refine ⟨by simp, ?_⟩
      refine ⟨G, ((DIG + w : ℕ) : ℤ), ?_⟩
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrfhX, hG, ← hw]
    case iround =>
      rintro g σ hg - rfl
      have hmono := sr2lkrfh_R_mono (bs := bs) (hG ▸ hpos) (sr2lkrfhX bs t pre dig q)
        (dig (t - 1 - q)) (r := g + 1) (r' := G) (by omega) (by omega)
      have hstep : sr2lkrfhR bs (sr2lkrfhX bs t pre dig q) (dig (t - 1 - q)) (g + 1) =
          sr2lkrfhR bs (sr2lkrfhX bs t pre dig q) (dig (t - 1 - q)) g * bs.getD g 1 +
            dig (t - 1 - q) g := rfl
      rw [hG] at hX1
      have hd := hdig (t - 1 - q) (by omega) g hg
      rw [hw] at hd
      have hr := hrad g hg
      obtain ⟨x, hx⟩ : ∃ x, sr2lkrfhR bs (sr2lkrfhX bs t pre dig q) (dig (t - 1 - q)) g = x :=
        ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, bs.getD g 1 = b := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, dig (t - 1 - q) g = y := ⟨_, rfl⟩
      rw [hx, hb, hy] at hstep
      rw [hb] at hr
      rw [hy] at hd
      obtain ⟨xb, hxb⟩ : ∃ xb, x * b = xb := ⟨_, rfl⟩
      rw [hxb] at hstep
      have hxbZ : (x : ℤ) * (b : ℤ) = (xb : ℤ) := by rw [← hxb]; push_cast; ring
      have hd' : μ (((DIG : ℤ) + (w : ℤ) + (g : ℤ)).toNat) = (y : ℤ) := by
        rw [show ((DIG : ℤ) + (w : ℤ) + (g : ℤ)).toNat = DIG + w + g by omega]; exact hd
      rw [hx]
      light_set (((xb + y : ℕ) : ℤ)) using hr, hd', hxbZ
      refine ⟨by simp, ?_⟩
      simp only [State.mk.injEq, and_true]
      rw [hstep]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp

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
# Kind RAM library, frame writer: a table of mixed-frame codes (`ModSr2LayAffineKindRamFrT`)

Family-agnostic (prefix `sr2lkrft`). `sr2lkrftBody iH`, args `[n, PRE, DIG, t, G, RAD, TAB]`,
writes `TAB[i] = sr2lnkfEnc bs t (pre i) (dig i)` for `i < n`, where `PRE[i] = pre i`,
`DIG[i·(t·G) + s·G + g] = dig i s g` and `RAD[g] = bs[g]` (`G = |bs|`). It calls the Horner
procedure `sr2lkrfhBody` at `iH` once per entry (`sr2lkrft_meets`, time
`sr2lkrftT n t G = n (sr2lkrfhT t G + 29) + 6`). The inputs must not overlap `[TAB, TAB + n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The table procedure. Locals: `0 n, 1 PRE, 2 DIG, 3 t, 4 G, 5 RAD, 6 TAB, 7 i, 8 x`. -/
def sr2lkrftBody (iH : ℕ) : Stmt :=
  Stmt.for 7 (v 0)
    (.call iH [M (v 1 +' v 7), v 2 +' v 7 *' (v 3 *' v 4), v 3, v 4, v 5] 8 ;;
      .store (v 6 +' v 7) (v 8))

/-- Time of the table procedure. -/
def sr2lkrftT (n t G : ℕ) : ℕ := n * (sr2lkrfhT t G + 29) + 6

/-- The memory after `j` entries. -/
def sr2lkrftM (μ : ℕ → ℤ) (TAB : ℕ) (f : ℕ → ℕ) (j : ℕ) (a : ℕ) : ℤ :=
  if TAB ≤ a ∧ a < TAB + j then (f (a - TAB) : ℤ) else μ a

theorem sr2lkrft_M_succ (μ : ℕ → ℤ) (TAB : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    Function.update (sr2lkrftM μ TAB f j) (TAB + j) (f j : ℤ) = sr2lkrftM μ TAB f (j + 1) := by
  funext a
  simp only [Function.update_apply, sr2lkrftM]
  by_cases ha : a = TAB + j
  · subst ha; rw [if_pos rfl, if_pos (by omega), show TAB + j - TAB = j by omega]
  · rw [if_neg ha]
    by_cases h1 : TAB ≤ a ∧ a < TAB + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The table procedure meets** its contract. -/
theorem sr2lkrft_meets {lim : Limits} {P : Program} {p iH d : ℕ}
    (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {μ : ℕ → ℤ} {bs : List ℕ} {n t PRE DIG RAD TAB : ℕ} {pre : ℕ → ℕ} {dig : ℕ → ℕ → ℕ → ℕ}
    (hpos : ∀ g < bs.length, 0 < bs.getD g 1)
    (hrad : ∀ g < bs.length, μ (RAD + g) = ((bs.getD g 1 : ℕ) : ℤ))
    (hpre : ∀ i < n, μ (PRE + i) = (pre i : ℤ))
    (hdig : ∀ i < n, ∀ s < t, ∀ g < bs.length,
      μ (DIG + i * (t * bs.length) + s * bs.length + g) = (dig i s g : ℤ))
    (hsp1 : DIG + n * (t * bs.length) ≤ lim.space) (hsp2 : RAD + bs.length ≤ lim.space)
    (hsp3 : PRE + n ≤ lim.space) (hsp4 : TAB + n ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ∀ i < n, (sr2lnkfEnc bs t (pre i) (dig i) : ℤ) ≤ lim.word)
    (hd1 : DIG + n * (t * bs.length) ≤ TAB ∨ TAB + n ≤ DIG)
    (hd2 : RAD + bs.length ≤ TAB ∨ TAB + n ≤ RAD)
    (hd3 : PRE + n ≤ TAB ∨ TAB + n ≤ PRE) :
    Meets lim P p d [(n : ℤ), (PRE : ℤ), (DIG : ℤ), (t : ℤ), (bs.length : ℤ), (RAD : ℤ),
        (TAB : ℤ)] μ (sr2lkrftT n t bs.length)
      (fun _ μ' => (∀ i < n, μ' (TAB + i) = (sr2lnkfEnc bs t (pre i) (dig i) : ℤ)) ∧
        ∀ a, (a < TAB ∨ TAB + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrftBody sr2lkrftT
  obtain ⟨G, hG⟩ : ∃ G, bs.length = G := ⟨_, rfl⟩
  rw [hG] at hpos hrad hdig hsp1 hsp2 hd1 hd2 ⊢
  obtain ⟨tG, htG⟩ : ∃ tG, t * G = tG := ⟨_, rfl⟩
  rw [htG] at hdig hsp1 hd1
  have hn : n ≤ lim.space := by omega
  let f : ℕ → ℕ := fun i => sr2lnkfEnc bs t (pre i) (dig i)
  refine Ends.for (fun j σ => ∃ x : ℤ, σ = ⟨frame [(n : ℤ), (PRE : ℤ), (DIG : ℤ), (t : ℤ),
      (G : ℤ), (RAD : ℤ), (TAB : ℤ), (j : ℤ), x], sr2lkrftM μ TAB f j⟩) n
      (sr2lkrfhT t G + 21) ?start ?round ?done ?bound
    (by omega) (le_of_eq (by simp only [Expr.cost]; ring))
  case start =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, by funext a; simp [sr2lkrftM]⟩
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ - - ⟨x, rfl⟩
    simp
  case done =>
    rintro σ - ⟨x, rfl⟩
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lkrftM]
      rw [if_pos (by omega), show TAB + i - TAB = i by omega]
    · simp only [sr2lkrftM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - ⟨x, rfl⟩
    -- inputs are untouched by the writes so far
    have hM : ∀ a, (a < TAB ∨ TAB + j ≤ a) → sr2lkrftM μ TAB f j a = μ a := fun a ha => by
      simp only [sr2lkrftM]; rw [if_neg (by omega)]
    have hjtG : j * tG + tG ≤ n * tG := by
      have : (j + 1) * tG ≤ n * tG := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hpj : sr2lkrftM μ TAB f j (PRE + j) = (pre j : ℤ) := by
      rw [hM _ (by omega)]; exact hpre j hj
    have hpj' : sr2lkrftM μ TAB f j (((PRE : ℤ) + (j : ℤ)).toNat) = (pre j : ℤ) := by
      rw [show ((PRE : ℤ) + (j : ℤ)).toNat = PRE + j by omega]; exact hpj
    have hcall := sr2lkrfh_meets (lim := lim) (p := iH) (d := d + 1) (μ := sr2lkrftM μ TAB f j)
      (bs := bs) (t := t) (pre := pre j) (DIG := DIG + j * tG) (RAD := RAD) (dig := dig j) hH
      (hG ▸ hpos)
      (fun g hg => by rw [hM _ (by omega)]; exact hrad g (hG ▸ hg))
      (fun s hs g hg => by
        have hsG : s * G + G ≤ tG := by
          rw [← htG]
          have : (s + 1) * G ≤ t * G := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; exact this
        rw [hG, hM _ (by omega)]
        have := hdig j hj s hs g (hG ▸ hg)
        rw [show DIG + j * tG + s * G + g = DIG + j * tG + s * G + g by rfl]
        exact this)
      (by rw [hG]; omega) (by rw [hG]; omega) ht hsw (hV j hj)
    rw [hG] at hcall
    have hmul0 : ((t : ℤ) * (G : ℤ)) = (tG : ℤ) := by rw [← htG]; push_cast; ring
    have hmul : ((j : ℤ) * (tG : ℤ)) = ((j * tG : ℕ) : ℤ) := by push_cast; ring
    obtain ⟨jt, hjt⟩ : ∃ jt, j * tG = jt := ⟨_, rfl⟩
    rw [hjt] at hmul hjtG hcall
    have htGle : tG ≤ n * tG := Nat.le_mul_of_pos_left _ (by omega)
    light_call hcall using hpj', hmul0, hmul with r μ' ⟨rfl, rfl⟩
    have hfj := hV j hj
    light_store (TAB + j) ((sr2lnkfEnc bs t (pre j) (dig j) : ℕ) : ℤ)
    refine ⟨by simp, ((sr2lnkfEnc bs t (pre j) (dig j) : ℕ) : ℤ), ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, sr2lkrft_M_succ μ TAB f j⟩
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp

/-! ## Copying a segment -/

/-- The copy procedure: args `[n, SRC, DST]`, `DST[i] := SRC[i]` for `i < n`. Locals: `3 i`. -/
def sr2lkrfcBody : Stmt :=
  Stmt.for 3 (v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3)))

/-- Time of the copy procedure. -/
def sr2lkrfcT (n : ℕ) : ℕ := 17 * n + 6

/-- The memory after copying `j` cells. -/
def sr2lkrfcM (μ : ℕ → ℤ) (SRC DST j : ℕ) (a : ℕ) : ℤ :=
  if DST ≤ a ∧ a < DST + j then μ (SRC + (a - DST)) else μ a

set_option maxHeartbeats 1000000 in
/-- **The copy procedure meets** its contract (source and target disjoint). -/
theorem sr2lkrfc_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrfcBody)
    {μ : ℕ → ℤ} {n SRC DST : ℕ} (hsp1 : SRC + n ≤ lim.space) (hsp2 : DST + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdis : SRC + n ≤ DST ∨ DST + n ≤ SRC) :
    Meets lim P p d [(n : ℤ), (SRC : ℤ), (DST : ℤ)] μ (sr2lkrfcT n)
      (fun _ μ' => (∀ i < n, μ' (DST + i) = μ (SRC + i)) ∧
        ∀ a, (a < DST ∨ DST + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrfcBody sr2lkrfcT
  refine Ends.forFrame (fun j μ' => μ' = sr2lkrfcM μ SRC DST j) n ?_ ?_ ?_ ?_ (by omega)
    (by simp only [Stmt.blockCost, Expr.cost]; omega)
  · funext a; simp [sr2lkrfcM]
  · rintro j μ' hj rfl
    have hsrc : sr2lkrfcM μ SRC DST j (((SRC : ℤ) + (j : ℤ)).toNat) = μ (SRC + j) := by
      rw [show ((SRC : ℤ) + (j : ℤ)).toNat = SRC + j by omega]
      simp only [sr2lkrfcM]; rw [if_neg (by omega)]
    have hsrc' : sr2lkrfcM μ SRC DST j (SRC + j) = μ (SRC + j) := by
      simp only [sr2lkrfcM]; rw [if_neg (by omega)]
    light_store (DST + j) (μ (SRC + j)) using hsrc, hsrc'
    refine ⟨by simp, ?_⟩
    funext a
    simp only [Function.update_apply, sr2lkrfcM]
    by_cases ha : a = DST + j
    · subst ha; rw [if_pos rfl, if_pos (by omega), show DST + j - DST = j by omega]
    · rw [if_neg ha]
      by_cases h1 : DST ≤ a ∧ a < DST + j
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · rintro μ' rfl
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lkrfcM]; rw [if_pos (by omega), show DST + i - DST = i by omega]
    · simp only [sr2lkrfcM]; rw [if_neg (by omega)]
  · intro j μ' hj _
    simp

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
# Dense visible kind RAM: unranking as a top-down scan (`ModSr2LayVisKindDenseRamUnrank`)

Prefix `sr2lvkdg`. The cell subsets of the dense geometry are `sr2lvkdUnrank w k r`
(= `(sr2lvkdSubs w k).getD (r mod C(w,k)) ∅`). The RAM computes them by the classical top-down
scan: for `s = w − 1, …, 0`, with the current `(k, r)`, slot `s` is in the set iff
`C(s, k) ≤ r`, and then `r −= C(s, k)`, `k −= 1` (`sr2lvkdgIt`). `sr2lvkdg_it_eq`: the scan
gives the unranked subset; `sr2lvkdg_mem_it`: slot `s` is in it iff the bit of the scan state at
`s` is set (`sr2lvkdgSt`: the state `(k, r)` after the slots `≥ s` are processed).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The top-down unranking scan of the slots `< s`. -/
def sr2lvkdgIt : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | s + 1, k, r => if s.choose k ≤ r then insert s (sr2lvkdgIt s (k - 1) (r - s.choose k))
      else sr2lvkdgIt s k r

/-- **The scan is the unranking** (`r < C(n, k)`). -/
theorem sr2lvkdg_getD_eq : ∀ (n k r : ℕ), r < n.choose k →
    (sr2lvkdSubs n k).getD r ∅ = sr2lvkdgIt n k r
  | 0, 0, r, h => by
    have : r = 0 := by simpa using h
    subst this; rfl
  | 0, k + 1, r, h => by simp at h
  | n + 1, 0, r, h => by
    have : r = 0 := by simpa using h
    subst this
    simp only [sr2lvkdSubs, sr2lvkdgIt, Nat.choose_zero_right, Nat.one_ne_zero, nonpos_iff_eq_zero,
      ite_false, List.getD_cons_zero]
    rw [← sr2lvkdg_getD_eq n 0 0 (by simp)]
    cases n <;> rfl
  | n + 1, k + 1, r, h => by
    simp only [sr2lvkdSubs, sr2lvkdgIt, Nat.add_sub_cancel]
    have hA := sr2lvkd_subs_length n (k + 1)
    have hB := sr2lvkd_subs_length n k
    rw [Nat.choose_succ_succ'] at h
    by_cases hc : n.choose (k + 1) ≤ r
    · rw [if_pos hc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA,
        List.getElem?_map, List.getElem?_eq_getElem (by rw [hB]; omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [← sr2lvkdg_getD_eq n k (r - n.choose (k + 1)) (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB]; omega)]
      rfl
    · rw [if_neg hc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← sr2lvkdg_getD_eq n (k + 1) r (by omega), List.getD_eq_getElem?_getD]

/-- **The cell subset by the scan.** -/
theorem sr2lvkdg_it_eq {n k : ℕ} (hk : k ≤ n) (r : ℕ) :
    sr2lvkdUnrank n k r = sr2lvkdgIt n k (r % n.choose k) := by
  unfold sr2lvkdUnrank
  exact sr2lvkdg_getD_eq n k _ (Nat.mod_lt _ (Nat.choose_pos hk))

/-- The scan state `(k, r)` after the slots `≥ s` of a width-`n` scan (`s ≤ n`). -/
def sr2lvkdgSt (n k r : ℕ) : ℕ → ℕ × ℕ
  | s => if h : n ≤ s then (k, r) else
      let p := sr2lvkdgSt n k r (s + 1)
      if s.choose p.1 ≤ p.2 then (p.1 - 1, p.2 - s.choose p.1) else p
termination_by s => n - s

theorem sr2lvkdgSt_top (n k r : ℕ) : sr2lvkdgSt n k r n = (k, r) := by
  rw [sr2lvkdgSt]; simp

theorem sr2lvkdgSt_step (n k r s : ℕ) (hs : s < n) :
    sr2lvkdgSt n k r s = if s.choose (sr2lvkdgSt n k r (s + 1)).1 ≤ (sr2lvkdgSt n k r (s + 1)).2
      then ((sr2lvkdgSt n k r (s + 1)).1 - 1,
        (sr2lvkdgSt n k r (s + 1)).2 - s.choose (sr2lvkdgSt n k r (s + 1)).1)
      else sr2lvkdgSt n k r (s + 1) := by
  rw [sr2lvkdgSt]; simp [show ¬ n ≤ s by omega]

/-- The scan from the state at `s` is the scan below `s` (the slots `≥ s` are the inserted
ones). -/
theorem sr2lvkdg_it_split (n k r : ℕ) : ∀ d s, s + d = n →
    sr2lvkdgIt n k r = sr2lvkdgIt s (sr2lvkdgSt n k r s).1 (sr2lvkdgSt n k r s).2 ∪
      ((range n \ range s).filter fun t =>
        t.choose (sr2lvkdgSt n k r (t + 1)).1 ≤ (sr2lvkdgSt n k r (t + 1)).2)
  | 0, s, h => by
    subst h
    simp only [Nat.add_zero]
    rw [sr2lvkdgSt_top]
    simp
  | d + 1, s, h => by
    rw [sr2lvkdg_it_split n k r d (s + 1) (by omega)]
    rw [sr2lvkdgSt_step n k r s (by omega)]
    simp only [sr2lvkdgIt]
    ext x
    simp only [mem_union, mem_filter, mem_sdiff, mem_range]
    split_ifs with hc
    · simp only [mem_insert]
      constructor
      · rintro ((rfl | hx) | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inr ⟨⟨by omega, by omega⟩, hc⟩
        · exact Or.inl hx
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · rintro (hx | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inl (Or.inr hx)
        · by_cases hxs : x = s
          · exact Or.inl (Or.inl hxs)
          · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · constructor
      · rintro (hx | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · rintro (hx | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inl hx
        · by_cases hxs : x = s
          · subst hxs; exact absurd h3 hc
          · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩

/-- **Membership by the scan bit**: `t < n` is in the scanned set iff `C(t, k_t) ≤ r_t`, with
`(k_t, r_t)` the state after the slots `> t`. -/
theorem sr2lvkdg_mem_it (n k r t : ℕ) (ht : t < n) :
    t ∈ sr2lvkdgIt n k r ↔
      t.choose (sr2lvkdgSt n k r (t + 1)).1 ≤ (sr2lvkdgSt n k r (t + 1)).2 := by
  rw [sr2lvkdg_it_split n k r n 0 (by omega)]
  simp [sr2lvkdgIt, ht]

/-- **The scan invariant**: `r_s < C(s, k_s)` for every `s ≤ n` when `r < C(n, k)`. -/
theorem sr2lvkdg_st_inv {n k r : ℕ} (h : r < n.choose k) : ∀ d s, s + d = n →
    (sr2lvkdgSt n k r s).2 < s.choose (sr2lvkdgSt n k r s).1
  | 0, s, hs => by
    subst hs; simp only [Nat.add_zero]; rw [sr2lvkdgSt_top]; exact h
  | d + 1, s, hs => by
    have ih := sr2lvkdg_st_inv h d (s + 1) (by omega)
    rw [sr2lvkdgSt_step n k r s (by omega)]
    set p := sr2lvkdgSt n k r (s + 1)
    split_ifs with hc
    · rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · rw [h0] at ih hc; simp at ih hc; omega
      · have e := Nat.choose_succ_succ' s (p.1 - 1)
        rw [Nat.sub_add_cancel hpos] at e
        simp only
        omega
    · omega

/-- When the scan takes slot `s`, the current `k` is positive. -/
theorem sr2lvkdg_st_pos {n k r : ℕ} (h : r < n.choose k) {s : ℕ} (hs : s < n)
    (hc : s.choose (sr2lvkdgSt n k r (s + 1)).1 ≤ (sr2lvkdgSt n k r (s + 1)).2) :
    1 ≤ (sr2lvkdgSt n k r (s + 1)).1 := by
  have ih := sr2lvkdg_st_inv h (n - (s + 1)) (s + 1) (by omega)
  rcases Nat.eq_zero_or_pos (sr2lvkdgSt n k r (s + 1)).1 with h0 | hpos
  · rw [h0] at ih hc; simp at ih hc; omega
  · exact hpos

/-- The scan's `k` never grows and its `r` never grows. -/
theorem sr2lvkdg_st_le (n k r : ℕ) : ∀ d s, s + d = n →
    (sr2lvkdgSt n k r s).1 ≤ k ∧ (sr2lvkdgSt n k r s).2 ≤ r
  | 0, s, hs => by subst hs; simp only [Nat.add_zero]; rw [sr2lvkdgSt_top]; simp
  | d + 1, s, hs => by
    have ih := sr2lvkdg_st_le n k r d (s + 1) (by omega)
    rw [sr2lvkdgSt_step n k r s (by omega)]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · exact ih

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
# Dense visible kind RAM: the cell loop (`ModSr2LayVisKindDenseRamCell`)

Prefix `sr2lvkde`. One cell subset of the dense geometry as 0/1 words: args
`[w, k, r, PT, ST, OUT]` with a Pascal table `PT[s·ST + κ] = C(s, κ)`. For `i < w`, `s = w−1−i`:
`c = PT[s·ST + k]`; if `r < c` then `OUT[s] := 0`, else `OUT[s] := 1; r −= c; k −= 1`. With
`r < C(w, k)` it writes `OUT[t] = [t ∈ sr2lvkdgIt w k r]` (`sr2lvkde_meets`), so by
`sr2lvkdg_it_eq` the subset `sr2lvkdUnrank w k r₀` for `r = r₀ mod C(w, k)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The loop body. Locals: `0 w, 1 k, 2 r, 3 PT, 4 ST, 5 OUT, 6 i, 7 s, 8 c`. -/
def sr2lvkdeRound : Stmt :=
  .set 7 (v 0 -' k 1 -' v 6) ;;
    (.set 8 (.load (v 3 +' v 7 *' v 4 +' v 1)) ;;
      .ite (.lt (v 2) (v 8)) (.store (v 5 +' v 7) (k 0))
        (.store (v 5 +' v 7) (k 1) ;; (.set 2 (v 2 -' v 8) ;; .set 1 (v 1 -' k 1))))

/-- The cell procedure. -/
def sr2lvkdeBody : Stmt := Stmt.for 6 (v 0) sr2lvkdeRound ;; .set 0 (k 0)

/-- Time of the cell procedure. -/
def sr2lvkdeT (w : ℕ) : ℕ := 50 * w + 10

/-- The 0/1 word of a membership. -/
def sr2lvkdeB (b : Prop) [Decidable b] : ℤ := if b then 1 else 0

/-- The memory after `j` rounds. -/
noncomputable def sr2lvkdeM (μ : ℕ → ℤ) (w k r OUT j : ℕ) (a : ℕ) : ℤ :=
  if OUT + (w - j) ≤ a ∧ a < OUT + w then sr2lvkdeB (a - OUT ∈ sr2lvkdgIt w k r) else μ a

theorem sr2lvkde_M0 (μ : ℕ → ℤ) (w k r OUT : ℕ) : sr2lvkdeM μ w k r OUT 0 = μ := by
  funext a; simp only [sr2lvkdeM, Nat.sub_zero]; rw [if_neg (by omega)]

/-- One write of the scan. -/
theorem sr2lvkde_M_succ (μ : ℕ → ℤ) {w k r OUT j : ℕ} (hj : j < w) :
    Function.update (sr2lvkdeM μ w k r OUT j) (OUT + (w - 1 - j))
        (sr2lvkdeB (w - 1 - j ∈ sr2lvkdgIt w k r)) = sr2lvkdeM μ w k r OUT (j + 1) := by
  funext a
  simp only [Function.update_apply, sr2lvkdeM]
  by_cases ha : a = OUT + (w - 1 - j)
  · subst ha; rw [if_pos rfl, if_pos (by omega), show OUT + (w - 1 - j) - OUT = w - 1 - j by omega]
  · rw [if_neg ha]
    by_cases h1 : OUT + (w - j) ≤ a ∧ a < OUT + w
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The cell loop meets** its contract. -/
theorem sr2lvkde_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lvkdeBody)
    {μ : ℕ → ℤ} {w k r PT ST OUT : ℕ} (hr : r < w.choose k) (hk : k < ST)
    (htab : ∀ s < w, ∀ κ ≤ k, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hdisj : ∀ s < w, ∀ κ ≤ k, PT + s * ST + κ < OUT ∨ OUT + w ≤ PT + s * ST + κ)
    (hsp1 : PT + w * ST ≤ lim.space) (hsp2 : OUT + w ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 ^ w + r + 1 ≤ lim.word) :
    Meets lim P p d [(w : ℤ), (k : ℤ), (r : ℤ), (PT : ℤ), (ST : ℤ), (OUT : ℤ)] μ (sr2lvkdeT w)
      fun res μ' => res = 0 ∧
        (∀ t < w, μ' (OUT + t) = sr2lvkdeB (t ∈ sr2lvkdgIt w k r)) ∧
        ∀ a, a < OUT ∨ OUT + w ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdeBody sr2lvkdeT
  set St := sr2lvkdgSt w k r with hSt
  have hsw : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2w : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  have hwsp : (w : ℤ) ≤ lim.space := by exact_mod_cast (show w ≤ lim.space by omega)
  have hwW : (lim.space : ℤ) + 1 ≤ lim.word := by linarith
  have hrW : (r : ℤ) + 2 ^ w ≤ lim.word := by linarith
  let I : ℕ → State → Prop := fun j σ => ∃ z7 z8 : ℤ,
    σ = ⟨frame [(w : ℤ), ((St (w - j)).1 : ℤ), ((St (w - j)).2 : ℤ), (PT : ℤ), (ST : ℤ),
      (OUT : ℤ), (j : ℤ), z7, z8], sr2lvkdeM μ w k r OUT j⟩
  refine Ends.next (w * 48 + 6) (Ends.for I w 40 ?start ?round ?done ?bound (by omega)
    (by simp only [Expr.cost]; omega)) (by omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [State.mk.injEq, Nat.sub_zero, sr2lvkde_M0, and_true]
    rw [hSt, sr2lvkdgSt_top]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - ⟨z7, z8, rfl⟩
    simp [frame]
  case done =>
    rintro σ - ⟨z7, z8, rfl⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost]; omega)
    refine ⟨by simp, fun t ht => ?_, fun a ha => ?_⟩
    · simp only [sr2lvkdeM]
      rw [if_pos (by omega), show OUT + t - OUT = t by omega]
    · simp only [sr2lvkdeM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - ⟨z7, z8, rfl⟩
    set s := w - 1 - j with hs
    have hws : w - j = s + 1 := by omega
    rw [hws]
    have hle := sr2lvkdg_st_le w k r (w - (s + 1)) (s + 1) (by omega)
    have hstep := sr2lvkdgSt_step w k r s (by omega)
    have hmem := sr2lvkdg_mem_it w k r s (by omega)
    have hpos0 := fun hs' hc => sr2lvkdg_st_pos hr (s := s) hs' hc
    rw [← hSt] at hle hstep hmem hpos0
    generalize hp : St (s + 1) = pp at hle hstep hmem hpos0 ⊢
    obtain ⟨kj, rj⟩ := pp
    simp only at hle hstep hmem hpos0 ⊢
    have hkj_le : kj ≤ k := hle.1
    have hrj_le : rj ≤ r := hle.2
    have hc_val : μ (PT + s * ST + kj) = (s.choose kj : ℤ) := htab s (by omega) kj hkj_le
    have hc_M : sr2lvkdeM μ w k r OUT j (PT + s * ST + kj) = (s.choose kj : ℤ) := by
      simp only [sr2lvkdeM]
      rw [if_neg (by have := hdisj s (by omega) kj hkj_le; omega), hc_val]
    have hcb : (s.choose kj : ℤ) ≤ 2 ^ w := by
      have := Nat.choose_le_two_pow s kj
      have h2 : (2 : ℕ) ^ s ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h2
    have haddr : PT + s * ST + kj < lim.space := by
      have : s * ST + kj < w * ST := by
        have : (s + 1) * ST ≤ w * ST := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      omega
    have hsST : ((s * ST : ℕ) : ℤ) ≤ lim.space := by
      have : s * ST ≤ w * ST := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast (show s * ST ≤ lim.space by omega)
    have hPTs : (PT : ℤ) + (s : ℤ) * ST ≤ lim.space := by
      have : PT + s * ST ≤ lim.space := by omega
      exact_mod_cast this
    have hsv : ((w : ℤ) - 1 - j) = (s : ℤ) := by rw [hs]; omega
    -- set 7
    refine Ends.setThen ?_ (by simp [frame, abs_le]; omega) (by simp [Expr.cost])
    simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_one,
      hsv]
    -- set 8
    refine Ends.setThen ?_ (by
      simp [Expr.Safe, frame, Limits.Addr, abs_le]
      have ha : (PT : ℤ) + s * ST + kj < lim.space := by exact_mod_cast haddr
      have hs0 : (0 : ℤ) ≤ s * ST := by positivity
      push_cast at hsST
      refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩, by positivity,
        ha⟩) (by simp [Expr.cost])
    simp only [Expr.val, Op.eval, Function.update_apply, frame, List.getD_cons_zero,
      List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte]
    have e8 : ((PT : ℤ) + (s : ℤ) * ST + kj).toNat = PT + s * ST + kj := by
      rw [show (PT : ℤ) + (s : ℤ) * ST + kj = ((PT + s * ST + kj : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [e8, hc_M]
    have hsucc : w - (j + 1) = s := by omega
    have hOs : (OUT : ℤ) + s < lim.space := by
      have : OUT + s < lim.space := by omega
      exact_mod_cast this
    have hOs' : ((OUT : ℤ) + (s : ℤ)).toNat = OUT + (w - 1 - j) := by omega
    have hrjz : (rj : ℤ) ≤ r := by exact_mod_cast hrj_le
    refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_) (by simp [Cond.Safe])
      (by simp [Cond.cost, Expr.cost])
    · -- `r < c`: slot `s` is free
      simp only [Cond.Holds, Expr.val, Function.update_apply, frame, List.getD_cons_zero,
        List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte] at hlt
      have hlt' : rj < s.choose kj := by exact_mod_cast hlt
      have hnot : s ∉ sr2lvkdgIt w k r := fun h => by rw [hmem] at h; omega
      have hSs : St s = (kj, rj) := by rw [hstep, if_neg (by omega)]
      refine Ends.storeLast ?_ ?_ (by simp [Expr.cost])
      · refine ⟨by simp [Function.update_apply], s, s.choose kj, ?_⟩
        rw [State.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [hsucc, hSs]
          funext i
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
            simp [frame, Function.update_apply]
        · simp only [Expr.val, Op.eval, Function.update_apply, frame, List.getD_cons_zero,
            List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte]
          rw [hOs', ← sr2lvkde_M_succ μ hj]
          congr 1
          simp [sr2lvkdeB, ← hs, hnot]
      · simp [Expr.Safe, Function.update_apply, frame, Limits.Addr, abs_le]
        omega
    · -- `c ≤ r`: slot `s` is taken
      simp only [Cond.Holds, Expr.val, Function.update_apply, frame, List.getD_cons_zero,
        List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte, not_lt] at hge
      have hge' : s.choose kj ≤ rj := by exact_mod_cast hge
      have hin : s ∈ sr2lvkdgIt w k r := by rw [hmem]; exact hge'
      have hpos : 1 ≤ kj := hpos0 (by omega) hge'
      have hSs : St s = (kj - 1, rj - s.choose kj) := by rw [hstep, if_pos hge']
      refine Ends.storeThen ?_ (by
        simp [Expr.Safe, Function.update_apply, frame, Limits.Addr, abs_le]; omega)
        (by simp [Expr.cost])
      refine Ends.setThen ?_ (by
        simp [Expr.Safe, Function.update_apply, frame, abs_le]; omega)
        (by simp [Expr.cost])
      refine Ends.setLast ?_ (by
        simp [Expr.Safe, Function.update_apply, frame, abs_le]; omega) (by simp [Expr.cost])
      refine ⟨by simp [Function.update_apply], s, s.choose kj, ?_⟩
      rw [State.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [hsucc, hSs]
        funext i
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
          simp [frame, Function.update_apply] <;> omega
      · simp only [Expr.val, Op.eval, Function.update_apply, frame, List.getD_cons_zero,
          List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte]
        rw [hOs', ← sr2lvkde_M_succ μ hj]
        congr 1
        simp [sr2lvkdeB, ← hs, hin]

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
# Dense visible kind RAM: one cut section (`ModSr2LayVisKindDenseRamSec`)

Prefix `sr2lvkdhs`. Args `[m, f, c, DIG, OUT, PT, ST]`: writes the forbidden set of a cut section,
`OUT[t] = [t ∈ sr2lvkdCells m f c Y]` for `t < m + f`, from the binary digits
`DIG[q] = ⌊Y / 2^q⌋ mod 2` (`q < m + f`) and a Pascal table `PT[s·ST + κ] = C(s, κ)`
(`s < Wt`, `κ < ST`, `m + f < Wt`, `f < ST`). Per cell `i < c`: the bounds
`⌊(i+1)m/c⌋, ⌊(i+1)f/c⌋` by `srDivNat`, the width `w`, the subset size `kk`, the offset
`off = ⌊im/c⌋ + ⌊if/c⌋`, `C = C(w, kk)` from the table, the rank by the Horner procedure, and
the cell loop at `OUT + off` (`sr2lvkdhs_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Cell offsets and membership -/

theorem sr2lvkdhs_sum_lt {c : ℕ} (g : ℕ → ℕ) (j : Fin c) :
    ∑ i ∈ univ.filter (· < j), g i.val = ∑ i ∈ range j.val, g i := by
  have hmap : (univ.filter (· < j)).map Fin.valEmbedding = range j.val := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, by simpa [Fin.lt_def] using hx, rfl⟩
  rw [← hmap, sum_map]
  rfl

theorem sr2lvkdhs_part_sum (a c j : ℕ) :
    ∑ i ∈ range j, sr2lvkdPart a c i = j * a / c := by
  have hmono : Monotone fun i : ℕ => i * a / c :=
    fun x y h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  unfold sr2lvkdPart
  rw [Finset.sum_range_tsub hmono]
  simp

/-- The offset of cell `j`. -/
theorem sr2lvkdhs_off (m f c : ℕ) (j : Fin c) :
    sr2lvkdOff (sr2lvkdCw m f c) j = j.val * m / c + j.val * f / c := by
  unfold sr2lvkdOff sr2lvkdCw
  rw [sr2lvkdhs_sum_lt (fun i => sr2lvkdPart m c i + sr2lvkdPart f c i) j, sum_add_distrib,
    sr2lvkdhs_part_sum, sr2lvkdhs_part_sum]

/-- Membership in a union of shifted blocks, inside block `j`. -/
theorem sr2lvkdhs_U_mem {nb : ℕ} (w : Fin nb → ℕ) {A : Fin nb → Finset ℕ}
    (hA : ∀ j, A j ⊆ range (w j)) (j : Fin nb) {t : ℕ} (ht : t < w j) :
    t + sr2lvkdOff w j ∈ sr2lvkdU w A ↔ t ∈ A j := by
  simp only [sr2lvkdU, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i, a, ha, hai⟩
    obtain ⟨rfl, rfl⟩ := sr2lvkd_off_inj w (mem_range.1 (hA i ha)) ht hai
    exact ha
  · intro h; exact ⟨j, t, h, rfl⟩

/-- **A slot of cell `j`** of a cut section, as the cell loop computes it. -/
theorem sr2lvkdhs_mem (m f c Y : ℕ) (j : Fin c) {t : ℕ} (ht : t < sr2lvkdCw m f c j) :
    (j.val * m / c + j.val * f / c + t ∈ sr2lvkdCells m f c Y) ↔
      t ∈ sr2lvkdgIt (sr2lvkdCw m f c j) (sr2lvkdPart f c j)
        (Y / 2 ^ (j.val * m / c + j.val * f / c) % 2 ^ sr2lvkdCw m f c j %
          (sr2lvkdCw m f c j).choose (sr2lvkdPart f c j)) := by
  unfold sr2lvkdCells
  rw [← sr2lvkdhs_off, add_comm, sr2lvkdhs_U_mem _ (fun i => (sr2lvkd_cell_mem m f c Y i).1) j ht]
  unfold sr2lvkdCell
  rw [sr2lvkdg_it_eq (by unfold sr2lvkdCw; omega)]

/-! ## 2. The procedure -/

/-- The loop body. Locals: `0 m, 1 f, 2 c, 3 DIG, 4 OUT, 5 PT, 6 ST, 7 i, 8 qm, 9 qf, 10 qm',
11 qf', 12 w, 13 kk, 14 off, 15 C, 16 r, 17 junk`. -/
def sr2lvkdhsRound (iDiv iHor iCell : ℕ) : Stmt :=
  .call iDiv [(v 7 +' k 1) *' v 0, v 2] 10 ;;
  (.call iDiv [(v 7 +' k 1) *' v 1, v 2] 11 ;;
  (.set 13 (v 11 -' v 9) ;;
  (.set 12 (v 10 -' v 8 +' v 13) ;;
  (.set 14 (v 8 +' v 9) ;;
  (.set 15 (.load (v 5 +' v 12 *' v 6 +' v 13)) ;;
  (.call iHor [v 3 +' v 14, v 12, v 15] 16 ;;
  (.call iCell [v 12, v 13, v 16, v 5, v 6, v 4 +' v 14] 17 ;;
  (.set 8 (v 10) ;; .set 9 (v 11)))))))))

/-- The section procedure. -/
def sr2lvkdhsBody (iDiv iHor iCell : ℕ) : Stmt :=
  .set 8 (k 0) ;; (.set 9 (k 0) ;;
    (Stmt.for 7 (v 2) (sr2lvkdhsRound iDiv iHor iCell) ;; .set 0 (k 0)))

/-- Time of the section procedure. -/
def sr2lvkdhsT (m f c : ℕ) : ℕ := c * (113 * (m + f) + 208) + 12

/-- The memory after `j` cells. -/
def sr2lvkdhsM (μ : ℕ → ℤ) (m f c Y OUT j : ℕ) (a : ℕ) : ℤ :=
  if OUT ≤ a ∧ a < OUT + (j * m / c + j * f / c) then
    sr2lvkdeB (a - OUT ∈ sr2lvkdCells m f c Y) else μ a

theorem sr2lvkdhs_M0 (μ : ℕ → ℤ) (m f c Y OUT : ℕ) : sr2lvkdhsM μ m f c Y OUT 0 = μ := by
  funext a; simp only [sr2lvkdhsM, Nat.zero_mul, Nat.zero_div]; rw [if_neg (by omega)]

theorem sr2lvkdhs_div_le {a c j : ℕ} (hj : j ≤ c) : j * a / c ≤ a := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · calc j * a / c ≤ c * a / c := Nat.div_le_div_right (Nat.mul_le_mul_right _ hj)
      _ = a := Nat.mul_div_cancel_left _ hc

theorem sr2lvkdhs_tab_lt {s κ Wt ST : ℕ} (hs : s < Wt) (hκ : κ < ST) : s * ST + κ < Wt * ST := by
  have : (s + 1) * ST ≤ Wt * ST := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul] at this; omega

theorem sr2lvkdhs_div_mono (a c j : ℕ) : j * a / c ≤ (j + 1) * a / c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))

set_option maxHeartbeats 8000000 in
/-- **The section procedure meets** its contract. -/
theorem sr2lvkdhs_meets {lim : Limits} {P : Program} {p d iDiv iHor iCell : ℕ}
    (hp : P[p]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {m f c DIG OUT PT ST Wt Y : ℕ} (hc : 1 ≤ c)
    (hbits : ∀ q < m + f, μ (DIG + q) = ((Y / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ s < Wt, ∀ κ < ST, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hWt : m + f < Wt) (hST : f < ST)
    (hDO : DIG + (m + f) ≤ OUT ∨ OUT + (m + f) ≤ DIG)
    (hTO : PT + Wt * ST ≤ OUT ∨ OUT + (m + f) ≤ PT)
    (hspD : DIG + (m + f) ≤ lim.space) (hspT : PT + Wt * ST ≤ lim.space)
    (hspO : OUT + (m + f) ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + c * (m + f) + c + 1 ≤ lim.word) :
    Meets lim P p d [(m : ℤ), (f : ℤ), (c : ℤ), (DIG : ℤ), (OUT : ℤ), (PT : ℤ), (ST : ℤ)] μ
      (sr2lvkdhsT m f c)
      fun res μ' => res = 0 ∧
        (∀ t < m + f, μ' (OUT + t) = sr2lvkdeB (t ∈ sr2lvkdCells m f c Y)) ∧
        ∀ a, a < OUT ∨ OUT + (m + f) ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdhsBody sr2lvkdhsT
  have hc0 : 0 < c := hc
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcmf : (0 : ℤ) ≤ (c : ℤ) * (m + f) := by positivity
  have hmfW : ((m + f : ℕ) : ℤ) ≤ c * (m + f) := by
    push_cast; nlinarith [(show (1 : ℤ) ≤ c by exact_mod_cast hc)]
  push_cast at hmfW
  -- the memory outside the output
  have hMout : ∀ j ≤ c, ∀ a, a < OUT ∨ OUT + (m + f) ≤ a → sr2lvkdhsM μ m f c Y OUT j a = μ a := by
    intro j hj a ha
    have h1 := sr2lvkdhs_div_le (a := m) hj
    have h2 := sr2lvkdhs_div_le (a := f) hj
    simp only [sr2lvkdhsM]; rw [if_neg (by omega)]
  let I : ℕ → State → Prop := fun j σ => ∃ z10 z11 z12 z13 z14 z15 z16 z17 : ℤ,
    σ = ⟨frame [(m : ℤ), (f : ℤ), (c : ℤ), (DIG : ℤ), (OUT : ℤ), (PT : ℤ), (ST : ℤ), (j : ℤ),
      ((j * m / c : ℕ) : ℤ), ((j * f / c : ℕ) : ℤ), z10, z11, z12, z13, z14, z15, z16, z17],
      sr2lvkdhsM μ m f c Y OUT j⟩
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.next (c * (113 * (m + f) + 208) + 6)
    (Ends.for I c (113 * (m + f) + 200) ?start ?round ?done ?bound
    (by push_cast; linarith) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
    simp only [State.mk.injEq, and_true, sr2lvkdhs_M0, Nat.zero_mul, Nat.zero_div]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [frame]
  case bound =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, z16, z17, rfl⟩
    simp [frame]
  case done =>
    rintro σ - ⟨z10, z11, z12, z13, z14, z15, z16, z17, rfl⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    have e1 : c * m / c = m := Nat.mul_div_cancel_left _ hc0
    have e2 : c * f / c = f := Nat.mul_div_cancel_left _ hc0
    refine ⟨by simp, fun t ht => ?_, fun a ha => hMout c le_rfl a ha⟩
    simp only [sr2lvkdhsM, e1, e2]
    rw [if_pos (by omega), show OUT + t - OUT = t by omega]
  case round =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, z16, z17, rfl⟩
    have hja := sr2lvkdhs_div_mono m c j
    have hjb := sr2lvkdhs_div_mono f c j
    have hma := sr2lvkdhs_div_le (a := m) (show j + 1 ≤ c by omega)
    have hfb := sr2lvkdhs_div_le (a := f) (show j + 1 ≤ c by omega)
    obtain ⟨qa, hqa⟩ : ∃ q, q = j * m / c := ⟨_, rfl⟩
    obtain ⟨qb, hqb⟩ : ∃ q, q = j * f / c := ⟨_, rfl⟩
    obtain ⟨qa', hqa'⟩ : ∃ q, q = (j + 1) * m / c := ⟨_, rfl⟩
    obtain ⟨qb', hqb'⟩ : ∃ q, q = (j + 1) * f / c := ⟨_, rfl⟩
    rw [← hqa, ← hqa'] at hja
    rw [← hqb, ← hqb'] at hjb
    rw [← hqa'] at hma
    rw [← hqb'] at hfb
    simp only [← hqa, ← hqb]
    obtain ⟨w, hw⟩ : ∃ w, w = qa' - qa + (qb' - qb) := ⟨_, rfl⟩
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = qb' - qb := ⟨_, rfl⟩
    obtain ⟨off, hoff⟩ : ∃ off, off = qa + qb := ⟨_, rfl⟩
    have hCw : sr2lvkdCw m f c ⟨j, hj⟩ = w := by
      show sr2lvkdPart m c j + sr2lvkdPart f c j = w
      unfold sr2lvkdPart; rw [← hqa, ← hqb, ← hqa', ← hqb']; omega
    have hPf : sr2lvkdPart f c j = kk := by
      unfold sr2lvkdPart; rw [← hqb, ← hqb']; omega
    have hwW : w < Wt := by omega
    have hkST : kk < ST := by omega
    have hkw : kk ≤ w := by omega
    have hCpos : 1 ≤ w.choose kk := Nat.choose_pos hkw
    have hCle : w.choose kk ≤ 2 ^ Wt :=
      (Nat.choose_le_two_pow w kk).trans (Nat.pow_le_pow_right (by norm_num) hwW.le)
    have hCz : ((w.choose kk : ℕ) : ℤ) ≤ 2 ^ Wt := by exact_mod_cast hCle
    have h2w : ((2 ^ w : ℕ) : ℤ) ≤ 2 ^ Wt := by
      have : 2 ^ w ≤ 2 ^ Wt := Nat.pow_le_pow_right (by norm_num) hwW.le
      exact_mod_cast this
    have hjmN : (j + 1) * m ≤ c * (m + f) :=
      (Nat.mul_le_mul_right _ (show j + 1 ≤ c by omega)).trans (Nat.mul_le_mul_left _ (by omega))
    have hjfN : (j + 1) * f ≤ c * (m + f) :=
      (Nat.mul_le_mul_right _ (show j + 1 ≤ c by omega)).trans (Nat.mul_le_mul_left _ (by omega))
    have hjm : ((j : ℤ) + 1) * m ≤ c * (m + f) := by exact_mod_cast hjmN
    have hjf : ((j : ℤ) + 1) * f ≤ c * (m + f) := by exact_mod_cast hjfN
    have hjm0 : (0 : ℤ) ≤ ((j : ℤ) + 1) * m := by positivity
    have hjf0 : (0 : ℤ) ≤ ((j : ℤ) + 1) * f := by positivity
    have hwd1 : (((j + 1) * m + c + 1 : ℕ) : ℤ) ≤ lim.word := by push_cast; push_cast at hjmN; linarith
    have hwd2 : (((j + 1) * f + c + 1 : ℕ) : ℤ) ≤ lim.word := by push_cast; push_cast at hjfN; linarith
    have hT1 : srDivNatSteps ((j + 1) * m) c ≤ 30 * m + 35 := by unfold srDivNatSteps; omega
    have hT2 : srDivNatSteps ((j + 1) * f) c ≤ 30 * f + 35 := by unfold srDivNatSteps; omega
    have hD1 := srDivNat_meets (d := d + 1) (μ := sr2lvkdhsM μ m f c Y OUT j) hpD hc hwd1
    simp only [← hqa'] at hD1
    light_call hD1 using hT1 with r1 μ1 ⟨rfl, rfl⟩
    have hD2 := srDivNat_meets (d := d + 1) (μ := sr2lvkdhsM μ m f c Y OUT j) hpD hc hwd2
    simp only [← hqb'] at hD2
    light_call hD2 using hT1, hT2 with r2 μ2 ⟨rfl, rfl⟩
    light_set ((kk : ℕ) : ℤ)
    light_set ((w : ℕ) : ℤ)
    light_set ((off : ℕ) : ℤ)
    -- C(w, kk) from the table
    have hTab : ∀ s < Wt, ∀ κ < ST,
        sr2lvkdhsM μ m f c Y OUT j (PT + s * ST + κ) = (s.choose κ : ℤ) := by
      intro s hs κ hκ
      have := sr2lvkdhs_tab_lt hs hκ
      rw [hMout j hj.le _ (by omega), htab s hs κ hκ]
    have hadrN : PT + w * ST + kk < lim.space := by
      have := sr2lvkdhs_tab_lt hwW hkST; omega
    have hadr : (PT : ℤ) + w * ST + kk < lim.space := by exact_mod_cast hadrN
    have hwST0 : (0 : ℤ) ≤ (w : ℤ) * ST := by positivity
    have hCl : sr2lvkdhsM μ m f c Y OUT j ((PT : ℤ) + w * ST + kk).toNat =
        ((w.choose kk : ℕ) : ℤ) := by
      rw [show ((PT : ℤ) + w * ST + kk).toNat = PT + w * ST + kk by
        rw [show (PT : ℤ) + w * ST + kk = ((PT + w * ST + kk : ℕ) : ℤ) by push_cast; ring]
        exact Int.toNat_natCast _]
      exact hTab w hwW kk hkST
    light_set ((w.choose kk : ℕ) : ℤ) using hCl
    -- the rank
    have hbH : ∀ q < w, sr2lvkdhsM μ m f c Y OUT j (DIG + off + q) =
        ((Y / 2 ^ off / 2 ^ q % 2 : ℕ) : ℤ) := by
      intro q hq
      rw [hMout j hj.le _ (by omega), add_assoc, hbits (off + q) (by omega),
        Nat.div_div_eq_div_mul, ← pow_add]
    have hH := sr2lvkdhr_meets (lim := lim) (d := d + 1) (μ := sr2lvkdhsM μ m f c Y OUT j) hpH
      (DIG := DIG + off) (w := w) (C := w.choose kk) (Y := Y / 2 ^ off) hCpos hbH
      (by omega) (by linarith)
    light_call hH using sr2lvkdhrT with r3 μ3 ⟨rfl, rfl⟩
    -- the cell loop
    set r := Y / 2 ^ off % 2 ^ w % w.choose kk with hr
    have hrC : r < w.choose kk := Nat.mod_lt _ (by omega)
    have hrz : ((r : ℕ) : ℤ) < 2 ^ Wt := by
      have : ((r : ℕ) : ℤ) < ((w.choose kk : ℕ) : ℤ) := by exact_mod_cast hrC
      linarith
    have hCe := sr2lvkde_meets (lim := lim) (d := d + 1) (μ := sr2lvkdhsM μ m f c Y OUT j) hpC
      (w := w) (k := kk) (r := r) (PT := PT) (ST := ST) (OUT := OUT + off) hrC hkST
      (fun s hs κ hκ => hTab s (by omega) κ (by omega))
      (fun s hs κ hκ => by
        have := sr2lvkdhs_tab_lt (show s < Wt by omega) (show κ < ST by omega); omega)
      (by have := Nat.mul_le_mul_right ST hwW.le; omega) (by omega)
      (by push_cast; push_cast at h2w; linarith)
    light_call hCe using sr2lvkdeT, sr2lvkdhrT with r4 μ4 ⟨-, hc1, hc2⟩
    light_set ((qa' : ℕ) : ℤ) using sr2lvkdhrT, sr2lvkdeT
    light_set ((qb' : ℕ) : ℤ) using sr2lvkdhrT, sr2lvkdeT
    refine ⟨by simp, ((qa' : ℕ) : ℤ), ((qb' : ℕ) : ℤ), ((w : ℕ) : ℤ), ((kk : ℕ) : ℤ), ((off : ℕ) : ℤ),
      ((w.choose kk : ℕ) : ℤ), ((r : ℕ) : ℤ), r4, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      simp only [setLocal, ← hqa', ← hqb']
      push_cast
      rfl
    · funext x
      by_cases hx : OUT + off ≤ x ∧ x < OUT + off + w
      · obtain ⟨t, rfl⟩ : ∃ t, x = OUT + off + t := ⟨x - (OUT + off), by omega⟩
        rw [hc1 t (by omega)]
        simp only [sr2lvkdhsM, ← hqa', ← hqb']
        rw [if_pos (by omega), show OUT + off + t - OUT = off + t by omega]
        have hmem := sr2lvkdhs_mem m f c Y ⟨j, hj⟩ (t := t) (by rw [hCw]; omega)
        simp only [← hqa, ← hqb, hCw, hPf, ← hoff] at hmem
        simp only [sr2lvkdeB, hmem, hr]
      · rw [hc2 x (by omega)]
        simp only [sr2lvkdhsM, ← hqa', ← hqb', ← hqa, ← hqb]
        by_cases h1 : OUT ≤ x ∧ x < OUT + (qa + qb)
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]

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
# Dense visible kind RAM: the forbidden sets of one tag (`ModSr2LayVisKindDenseRamTag`)

Prefix `sr2lvkdt`. Args `[PB, FR, l, SFT, SOT, PT, ST]`. The geometry `G` is read from the param
block at `PB` (`Sr2lvkdtAt`: `mF, fF, mO, fO` at `10 + 5j + 0..3`, `Bt, NF, NO, nc` at
`E, E+1, E+3, E+7`, `offF, offO` at `E + 16 + 3j + 0..1`, `E = sr2lvkdtE nb = sr2lvkdqE nb`). From the digits
`FR[l·Bt + q] = ⌊X / 2^q⌋ mod 2` (`q < Bt`) of the tag word `X`, it writes the rows
`SFT[l·NF + s] = [s ∈ G.SF X]` (`s < NF`) and `SOT[l·NO + s] = [s ∈ G.SO X]` (`s < NO`) by two
section calls per block (`sr2lvkdt_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Block offsets as range sums -/

/-- A block quantity as a function of `ℕ` (`0` outside). -/
def sr2lvkdtN {nb : ℕ} (w : Fin nb → ℕ) (i : ℕ) : ℕ := if h : i < nb then w ⟨i, h⟩ else 0

/-- The offset of block `j` (any `j ≤ nb`). -/
def sr2lvkdtOff {nb : ℕ} (w : Fin nb → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, sr2lvkdtN w i

theorem sr2lvkdt_off_eq {nb : ℕ} (w : Fin nb → ℕ) (j : Fin nb) :
    sr2lvkdOff w j = sr2lvkdtOff w j.val := by
  unfold sr2lvkdOff sr2lvkdtOff
  rw [← sr2lvkdhs_sum_lt (sr2lvkdtN w) j]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkdtN, i.isLt]

theorem sr2lvkdt_off_succ {nb : ℕ} (w : Fin nb → ℕ) (j : ℕ) (hj : j < nb) :
    sr2lvkdtOff w (j + 1) = sr2lvkdtOff w j + w ⟨j, hj⟩ := by
  unfold sr2lvkdtOff
  rw [sum_range_succ]
  simp [sr2lvkdtN, hj]

theorem sr2lvkdt_off_all {nb : ℕ} (w : Fin nb → ℕ) : sr2lvkdtOff w nb = ∑ j, w j := by
  unfold sr2lvkdtOff
  rw [Finset.sum_range (sr2lvkdtN w)]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkdtN, i.isLt]

theorem sr2lvkdt_off_mono {nb : ℕ} (w : Fin nb → ℕ) {i j : ℕ} (hij : i ≤ j) :
    sr2lvkdtOff w i ≤ sr2lvkdtOff w j :=
  sum_le_sum_of_subset (range_subset_range.2 hij)

/-! ## 2. The geometry in the param block -/

/-- The start of the second param section (`= sr2lvkdqE nb`). -/
def sr2lvkdtE (nb : ℕ) : ℕ := 10 + 5 * nb

/-- The geometry cells of the dense param block. -/
structure Sr2lvkdtAt {nb : ℕ} (μ : ℕ → ℤ) (PB : ℕ) (G : Sr2lvkdGeo nb) : Prop where
  mF : ∀ j : Fin nb, μ (PB + (10 + j.val * 5)) = (G.mF j : ℤ)
  fF : ∀ j : Fin nb, μ (PB + (11 + j.val * 5)) = (G.fF j : ℤ)
  mO : ∀ j : Fin nb, μ (PB + (12 + j.val * 5)) = (G.mO j : ℤ)
  fO : ∀ j : Fin nb, μ (PB + (13 + j.val * 5)) = (G.fO j : ℤ)
  bt : μ (PB + sr2lvkdtE nb) = (G.Bt : ℤ)
  nf : μ (PB + (sr2lvkdtE nb + 1)) = (G.NF : ℤ)
  no : μ (PB + (sr2lvkdtE nb + 3)) = (G.NO : ℤ)
  nc : μ (PB + (sr2lvkdtE nb + 7)) = (G.nc : ℤ)
  offF : ∀ j : Fin nb, μ (PB + (sr2lvkdtE nb + 16 + j.val * 3)) = (G.offF j : ℤ)
  offO : ∀ j : Fin nb, μ (PB + (sr2lvkdtE nb + 17 + j.val * 3)) = (G.offO j : ℤ)

/-- The extent of the geometry cells. -/
def sr2lvkdtLen (nb : ℕ) : ℕ := sr2lvkdtE nb + 18 + nb * 3

theorem Sr2lvkdtAt.congr {nb : ℕ} {μ μ' : ℕ → ℤ} {PB : ℕ} {G : Sr2lvkdGeo nb}
    (h : Sr2lvkdtAt μ PB G) (hk : ∀ a, PB ≤ a → a < PB + sr2lvkdtLen nb → μ' a = μ a) :
    Sr2lvkdtAt μ' PB G := by
  unfold sr2lvkdtLen sr2lvkdtE at hk
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun j => ?_,
    fun j => ?_⟩
  · rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h.mF j
  · rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h.fF j
  · rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h.mO j
  · rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h.fO j
  · rw [hk _ (by omega) (by rw [hE]; omega)]; exact h.bt
  · rw [hk _ (by omega) (by rw [hE]; omega)]; exact h.nf
  · rw [hk _ (by omega) (by rw [hE]; omega)]; exact h.no
  · rw [hk _ (by omega) (by rw [hE]; omega)]; exact h.nc
  · rw [hk _ (by omega) (by have := j.isLt; rw [hE]; omega)]; exact h.offF j
  · rw [hk _ (by omega) (by have := j.isLt; rw [hE]; omega)]; exact h.offO j

/-! ## 3. Membership in a block of the forbidden sets -/

theorem sr2lvkdt_SF_mem {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wF j) :
    (G.offF j + t ∈ G.SF X) ↔
      t ∈ sr2lvkdCells (G.mF j) (G.fF j) (G.nc + 1) (X / 2 ^ G.offF j) := by
  rw [G.SF_eq, add_comm]
  exact sr2lvkdhs_U_mem G.wF (fun i => (G.secF_mem X i).1) j ht

theorem sr2lvkdt_SO_mem {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wO j) :
    (G.offO j + t ∈ G.SO X) ↔
      t ∈ sr2lvkdCells (G.mO j) (G.fO j) (G.nc + 1) (X / 2 ^ (G.NF + G.offO j)) := by
  rw [G.SO_eq, add_comm]
  exact sr2lvkdhs_U_mem G.wO (fun i => (G.secO_mem X i).1) j ht

theorem sr2lvkdt_SF_B {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wF j) : sr2lvkdeB (G.offF j + t ∈ G.SF X) =
      sr2lvkdeB (t ∈ sr2lvkdCells (G.mF j) (G.fF j) (G.nc + 1) (X / 2 ^ G.offF j)) := by
  simp only [sr2lvkdeB, sr2lvkdt_SF_mem G X j ht]

theorem sr2lvkdt_SO_B {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wO j) : sr2lvkdeB (G.offO j + t ∈ G.SO X) =
      sr2lvkdeB (t ∈ sr2lvkdCells (G.mO j) (G.fO j) (G.nc + 1) (X / 2 ^ (G.NF + G.offO j))) := by
  simp only [sr2lvkdeB, sr2lvkdt_SO_mem G X j ht]

/-! ## 4. The procedure -/

/-- The loop body. Locals: `0 PB, 1 FR, 2 l, 3 SFT, 4 SOT, 5 PT, 6 ST, 7 j, 8 Bt, 9 NF, 10 NO,
11 c, 12 FR + l·Bt, 13 junk, 14 mF, 15 fF, 16 mO, 17 fO, 18 offF, 19 offO`. -/
def sr2lvkdtRound (nb iSec : ℕ) : Stmt :=
  .set 14 (.load (v 0 +' k 10 +' v 7 *' k 5)) ;;
  (.set 15 (.load (v 0 +' k 11 +' v 7 *' k 5)) ;;
  (.set 16 (.load (v 0 +' k 12 +' v 7 *' k 5)) ;;
  (.set 17 (.load (v 0 +' k 13 +' v 7 *' k 5)) ;;
  (.set 18 (.load (v 0 +' k (sr2lvkdtE nb + 16) +' v 7 *' k 3)) ;;
  (.set 19 (.load (v 0 +' k (sr2lvkdtE nb + 17) +' v 7 *' k 3)) ;;
  (.call iSec [v 14, v 15, v 11, v 12 +' v 18, v 3 +' v 2 *' v 9 +' v 18, v 5, v 6] 13 ;;
  .call iSec [v 16, v 17, v 11, v 12 +' v 9 +' v 19, v 4 +' v 2 *' v 10 +' v 19, v 5, v 6] 13))))))

/-- The tag procedure. -/
def sr2lvkdtBody (nb iSec : ℕ) : Stmt :=
  .set 8 (.load (v 0 +' k (sr2lvkdtE nb))) ;;
  (.set 9 (.load (v 0 +' k (sr2lvkdtE nb + 1))) ;;
  (.set 10 (.load (v 0 +' k (sr2lvkdtE nb + 3))) ;;
  (.set 11 (.load (v 0 +' k (sr2lvkdtE nb + 7)) +' k 1) ;;
  (.set 12 (v 1 +' v 2 *' v 8) ;;
  (Stmt.for 7 (k nb) (sr2lvkdtRound nb iSec) ;; .set 0 (k 0))))))

/-- Time of the tag procedure (`c = nc + 1`). -/
def sr2lvkdtT (nb Bt c : ℕ) : ℕ := nb * (c * (113 * Bt + 416) + 128) + 40

/-- Two intervals are disjoint. -/
def Sr2lvkdtDisj (a la b lb : ℕ) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- The memory after `j` blocks. -/
def sr2lvkdtM {nb : ℕ} (μ : ℕ → ℤ) (G : Sr2lvkdGeo nb) (X RF RO j : ℕ) (a : ℕ) : ℤ :=
  if RF ≤ a ∧ a < RF + sr2lvkdtOff G.wF j then sr2lvkdeB (a - RF ∈ G.SF X)
  else if RO ≤ a ∧ a < RO + sr2lvkdtOff G.wO j then sr2lvkdeB (a - RO ∈ G.SO X)
  else μ a

theorem sr2lvkdt_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

theorem sr2lvkdt_wF_le {nb : ℕ} (G : Sr2lvkdGeo nb) (j : Fin nb) : G.offF j + G.wF j ≤ G.NF :=
  sr2lvkd_off_add_le G.wF j

theorem sr2lvkdt_wO_le {nb : ℕ} (G : Sr2lvkdGeo nb) (j : Fin nb) : G.offO j + G.wO j ≤ G.NO :=
  sr2lvkd_off_add_le G.wO j

set_option maxHeartbeats 16000000 in
/-- **The tag procedure meets** its contract. -/
theorem sr2lvkdt_meets {lim : Limits} {P : Program} {p d nb iSec iDiv iHor iCell : ℕ}
    (hp : P[p]? = some (sr2lvkdtBody nb iSec))
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody) (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {PB FR l SFT SOT PT ST Wt X : ℕ}
    (hgeo : Sr2lvkdtAt μ PB G)
    (hbits : ∀ q < G.Bt, μ (FR + l * G.Bt + q) = ((X / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ s < Wt, ∀ κ < ST, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hWt : G.Bt < Wt) (hST : G.Bt < ST)
    (hFO : Sr2lvkdtDisj (SFT + l * G.NF) G.NF (SOT + l * G.NO) G.NO)
    (hFP : Sr2lvkdtDisj (SFT + l * G.NF) G.NF PB (sr2lvkdtLen nb))
    (hOP : Sr2lvkdtDisj (SOT + l * G.NO) G.NO PB (sr2lvkdtLen nb))
    (hFD : Sr2lvkdtDisj (SFT + l * G.NF) G.NF (FR + l * G.Bt) G.Bt)
    (hOD : Sr2lvkdtDisj (SOT + l * G.NO) G.NO (FR + l * G.Bt) G.Bt)
    (hFT : Sr2lvkdtDisj (SFT + l * G.NF) G.NF PT (Wt * ST))
    (hOT : Sr2lvkdtDisj (SOT + l * G.NO) G.NO PT (Wt * ST))
    (hspF : SFT + l * G.NF + G.NF ≤ lim.space) (hspO : SOT + l * G.NO + G.NO ≤ lim.space)
    (hspD : FR + l * G.Bt + G.Bt ≤ lim.space) (hspT : PT + Wt * ST ≤ lim.space)
    (hspP : PB + sr2lvkdtLen nb ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (l : ℤ), (SFT : ℤ), (SOT : ℤ), (PT : ℤ), (ST : ℤ)] μ
      (sr2lvkdtT nb G.Bt (G.nc + 1))
      fun res μ' => res = 0 ∧
        (∀ s < G.NF, μ' (SFT + l * G.NF + s) = sr2lvkdeB (s ∈ G.SF X)) ∧
        (∀ s < G.NO, μ' (SOT + l * G.NO + s) = sr2lvkdeB (s ∈ G.SO X)) ∧
        ∀ a, (a < SFT + l * G.NF ∨ SFT + l * G.NF + G.NF ≤ a) →
          (a < SOT + l * G.NO ∨ SOT + l * G.NO + G.NO ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdtBody sr2lvkdtT
  unfold Sr2lvkdtDisj at hFO hFP hOP hFD hOD hFT hOT
  obtain ⟨RF, hRF⟩ : ∃ RF, RF = SFT + l * G.NF := ⟨_, rfl⟩
  obtain ⟨RO, hRO⟩ : ∃ RO, RO = SOT + l * G.NO := ⟨_, rfl⟩
  obtain ⟨DB, hDB⟩ : ∃ DB, DB = FR + l * G.Bt := ⟨_, rfl⟩
  simp only [← hRF] at hFO hFP hFD hFT hspF ⊢
  simp only [← hRO] at hFO hOP hOD hOT hspO ⊢
  simp only [← hDB] at hbits hFD hOD hspD ⊢
  have hRFz : (RF : ℤ) = SFT + l * G.NF := by rw [hRF]; push_cast; ring
  have hROz : (RO : ℤ) = SOT + l * G.NO := by rw [hRO]; push_cast; ring
  have hDBz : (DB : ℤ) = FR + l * G.Bt := by rw [hDB]; push_cast; ring
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hLen : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  push_cast at hword
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnbW : (nb : ℤ) ≤ lim.space := by
    have : nb ≤ lim.space := by rw [hLen] at hspP; omega
    exact_mod_cast this
  have hncW : (G.nc : ℤ) + 1 ≤ lim.word := by linarith
  -- the memory outside the two rows
  have hoffF : ∀ j ≤ nb, sr2lvkdtOff G.wF j ≤ G.NF := fun j hj =>
    (sr2lvkdt_off_mono G.wF hj).trans (sr2lvkdt_off_all G.wF).le
  have hoffO : ∀ j ≤ nb, sr2lvkdtOff G.wO j ≤ G.NO := fun j hj =>
    (sr2lvkdt_off_mono G.wO hj).trans (sr2lvkdt_off_all G.wO).le
  have hMout : ∀ j ≤ nb, ∀ a, (a < RF ∨ RF + G.NF ≤ a) → (a < RO ∨ RO + G.NO ≤ a) →
      sr2lvkdtM μ G X RF RO j a = μ a := by
    intro j hj a h1 h2
    have := hoffF j hj
    have := hoffO j hj
    simp only [sr2lvkdtM]; rw [if_neg (by omega), if_neg (by omega)]
  -- the header loads
  have l1 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + ((sr2lvkdtE nb : ℕ) : ℤ)) (by push_cast; ring)
    hgeo.bt
  have l2 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hgeo.nf
  have l3 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 3))
    (by push_cast; ring) hgeo.no
  have l4 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 7))
    (by push_cast; ring) hgeo.nc
  have hPBz : ((PB + sr2lvkdtLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  rw [hLen, hE] at hPBz
  push_cast at hPBz
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  light_set (G.Bt : ℤ) using l1, hgeo.bt
  light_set (G.NF : ℤ) using l2
  light_set (G.NO : ℤ) using l3
  light_set ((G.nc : ℤ) + 1) using l4
  light_set (DB : ℤ) using hDBz
  let I : ℕ → State → Prop := fun j σ => ∃ z13 z14 z15 z16 z17 z18 z19 : ℤ,
    σ = ⟨frame [(PB : ℤ), (FR : ℤ), (l : ℤ), (SFT : ℤ), (SOT : ℤ), (PT : ℤ), (ST : ℤ), (j : ℤ),
      (G.Bt : ℤ), (G.NF : ℤ), (G.NO : ℤ), (G.nc : ℤ) + 1, (DB : ℤ), z13, z14, z15, z16, z17,
      z18, z19], sr2lvkdtM μ G X RF RO j⟩
  refine Ends.next (nb * ((G.nc + 1) * (113 * G.Bt + 416) + 128) + 6)
    (Ends.for I nb ((G.nc + 1) * (113 * G.Bt + 416) + 120) ?start ?round ?done ?bound
    (by linarith) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, 0, 0, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      funext i
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | i <;> simp [frame]
    · funext a
      have h0F : sr2lvkdtOff G.wF 0 = 0 := by simp [sr2lvkdtOff]
      have h0O : sr2lvkdtOff G.wO 0 = 0 := by simp [sr2lvkdtOff]
      simp only [sr2lvkdtM]
      rw [if_neg (by omega), if_neg (by omega)]
  case bound =>
    rintro j σ hj - ⟨z13, z14, z15, z16, z17, z18, z19, rfl⟩
    simp [frame]; linarith
  case done =>
    rintro σ - ⟨z13, z14, z15, z16, z17, z18, z19, rfl⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    have eF := sr2lvkdt_off_all G.wF
    have eO := sr2lvkdt_off_all G.wO
    refine ⟨by simp, fun s hs => ?_, fun s hs => ?_, fun a h1 h2 => hMout nb le_rfl a h1 h2⟩
    · simp only [sr2lvkdtM, eF]
      rw [if_pos (by unfold Sr2lvkdGeo.NF at hs; omega), show RF + s - RF = s by omega]
    · simp only [sr2lvkdtM, eF, eO]
      rw [if_neg (by unfold Sr2lvkdGeo.NF Sr2lvkdGeo.NO at *; omega),
        if_pos (by unfold Sr2lvkdGeo.NO at hs; omega), show RO + s - RO = s by omega]
  case round =>
    rintro j σ hj - ⟨z13, z14, z15, z16, z17, z18, z19, rfl⟩
    set jF : Fin nb := ⟨j, hj⟩ with hjF
    have hwF := sr2lvkdt_wF_le G jF
    have hwO := sr2lvkdt_wO_le G jF
    have hwFd : G.wF jF = G.mF jF + G.fF jF := rfl
    have hwOd : G.wO jF = G.mO jF + G.fO jF := rfl
    have hoFj : G.offF jF = sr2lvkdtOff G.wF j := sr2lvkdt_off_eq G.wF jF
    have hoOj : G.offO jF = sr2lvkdtOff G.wO j := sr2lvkdt_off_eq G.wO jF
    have hoF1 : sr2lvkdtOff G.wF (j + 1) = G.offF jF + G.wF jF := by
      rw [sr2lvkdt_off_succ G.wF j hj, hoFj]
    have hoO1 : sr2lvkdtOff G.wO (j + 1) = G.offO jF + G.wO jF := by
      rw [sr2lvkdt_off_succ G.wO j hj, hoOj]
    have hgj : Sr2lvkdtAt (sr2lvkdtM μ G X RF RO j) PB G :=
      hgeo.congr fun a h1 h2 => hMout j hj.le a (by omega) (by omega)
    have m1 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j) (a := (PB : ℤ) + 10 + (j : ℤ) * 5)
      (b := PB + (10 + jF.val * 5)) (by push_cast; ring) (hgj.mF jF)
    have m2 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j) (a := (PB : ℤ) + 11 + (j : ℤ) * 5)
      (b := PB + (11 + jF.val * 5)) (by push_cast; ring) (hgj.fF jF)
    have m3 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j) (a := (PB : ℤ) + 12 + (j : ℤ) * 5)
      (b := PB + (12 + jF.val * 5)) (by push_cast; ring) (hgj.mO jF)
    have m4 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j) (a := (PB : ℤ) + 13 + (j : ℤ) * 5)
      (b := PB + (13 + jF.val * 5)) (by push_cast; ring) (hgj.fO jF)
    have m5 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j)
      (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 16) + (j : ℤ) * 3)
      (b := PB + (sr2lvkdtE nb + 16 + jF.val * 3)) (by push_cast; ring) (hgj.offF jF)
    have m6 := sr2lvkdt_ld (μ := sr2lvkdtM μ G X RF RO j)
      (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 17) + (j : ℤ) * 3)
      (b := PB + (sr2lvkdtE nb + 17 + jF.val * 3)) (by push_cast; ring) (hgj.offO jF)
    have hjz : (j : ℤ) < nb := by exact_mod_cast hj
    light_set (G.mF jF : ℤ) using m1
    light_set (G.fF jF : ℤ) using m2
    light_set (G.mO jF : ℤ) using m3
    light_set (G.fO jF : ℤ) using m4
    light_set (G.offF jF : ℤ) using m5
    light_set (G.offO jF : ℤ) using m6
    -- section F
    have hcm : ((G.nc + 1) * (G.mF jF + G.fF jF) : ℕ) ≤ (G.nc + 1) * G.Bt :=
      Nat.mul_le_mul_left _ (by omega)
    have hcm' : ((G.nc + 1) * (G.mO jF + G.fO jF) : ℕ) ≤ (G.nc + 1) * G.Bt :=
      Nat.mul_le_mul_left _ (by omega)
    have hTs : sr2lvkdhsT (G.mF jF) (G.fF jF) (G.nc + 1) + sr2lvkdhsT (G.mO jF) (G.fO jF)
        (G.nc + 1) ≤ (G.nc + 1) * (113 * G.Bt + 416) + 24 := by
      unfold sr2lvkdhsT
      have : (G.nc + 1) * (113 * (G.mF jF + G.fF jF) + 208) +
          (G.nc + 1) * (113 * (G.mO jF + G.fO jF) + 208) ≤ (G.nc + 1) * (113 * G.Bt + 416) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hS1 := sr2lvkdhs_meets (lim := lim) (d := d + 1) (μ := sr2lvkdtM μ G X RF RO j) hpS hpD hpH hpC
      (by omega) (m := G.mF jF) (f := G.fF jF) (c := G.nc + 1) (DIG := DB + G.offF jF)
      (OUT := RF + G.offF jF) (PT := PT) (ST := ST) (Wt := Wt) (Y := X / 2 ^ G.offF jF)
      (by omega)
      (fun q hq => by
        rw [hMout j hj.le _ (by omega) (by omega), add_assoc, hbits _ (by omega),
          Nat.div_div_eq_div_mul, ← pow_add])
      (fun s hs κ hκ => by
        have := sr2lvkdhs_tab_lt hs hκ
        rw [hMout j hj.le _ (by omega) (by omega), htab s hs κ hκ])
      (by omega) (by omega) (by omega) (by omega) (by omega) hspT (by omega)
      (by push_cast; push_cast at hcm; linarith)
    light_call hS1 using hTs with r1 μ1 ⟨-, hF1, hF2⟩
    -- section O
    have hS2 := sr2lvkdhs_meets (lim := lim) (d := d + 1) (μ := μ1) hpS hpD hpH hpC
      (by omega) (m := G.mO jF) (f := G.fO jF) (c := G.nc + 1) (DIG := DB + G.NF + G.offO jF)
      (OUT := RO + G.offO jF) (PT := PT) (ST := ST) (Wt := Wt)
      (Y := X / 2 ^ (G.NF + G.offO jF)) (by omega)
      (fun q hq => by
        rw [hF2 _ (by omega), hMout j hj.le _ (by omega) (by omega),
          show DB + G.NF + G.offO jF + q = DB + (G.NF + G.offO jF + q) by omega,
          hbits _ (by omega), Nat.div_div_eq_div_mul, ← pow_add])
      (fun s hs κ hκ => by
        have := sr2lvkdhs_tab_lt hs hκ
        rw [hF2 _ (by omega), hMout j hj.le _ (by omega) (by omega), htab s hs κ hκ])
      (by omega) (by omega) (by omega) (by omega) (by omega) hspT (by omega)
      (by push_cast; push_cast at hcm'; linarith)
    light_call hS2 using hTs with r2 μ2 ⟨-, hO1, hO2⟩
    refine ⟨by simp, r2, (G.mF jF : ℤ), (G.fF jF : ℤ), (G.mO jF : ℤ), (G.fO jF : ℤ),
      (G.offF jF : ℤ), (G.offO jF : ℤ), ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · funext a
      by_cases hA : RO + G.offO jF ≤ a ∧ a < RO + G.offO jF + G.wO jF
      · obtain ⟨t, rfl⟩ : ∃ t, a = RO + G.offO jF + t := ⟨a - (RO + G.offO jF), by omega⟩
        rw [hO1 t (by omega)]
        simp only [sr2lvkdtM, hoO1]
        rw [if_neg (by omega), if_pos (by omega),
          show RO + G.offO jF + t - RO = G.offO jF + t by omega,
          sr2lvkdt_SO_B G X jF (by omega)]
      by_cases hB : RF + G.offF jF ≤ a ∧ a < RF + G.offF jF + G.wF jF
      · obtain ⟨t, rfl⟩ : ∃ t, a = RF + G.offF jF + t := ⟨a - (RF + G.offF jF), by omega⟩
        rw [hO2 _ (by omega), hF1 t (by omega)]
        simp only [sr2lvkdtM, hoF1]
        rw [if_pos (by omega), show RF + G.offF jF + t - RF = G.offF jF + t by omega,
          sr2lvkdt_SF_B G X jF (by omega)]
      rw [hO2 _ (by omega), hF2 _ (by omega)]
      simp only [sr2lvkdtM, hoF1, hoO1, ← hoFj, ← hoOj]
      split_ifs <;> first | rfl | omega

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
# Dense visible kind RAM: counting crossings (`ModSr2LayVisKindDenseRamCnt`)

Prefix `sr2lvkdct`. Generic. Args `[A, B, n]` with 0/1 rows `A[t] = [t ∈ S₁]`, `B[t] = [t ∈ S₂]`
(`t < n`, as `sr2lvkdeB`): returns `#{t < n | t ∈ S₁ ∧ t ∉ S₂}`, which is `(S₁ \ S₂).card` when
`S₁ ⊆ range n` (`sr2lvkdct_meets`, `sr2lvkdct_card`; time `26n + 10`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The count of crossings below `j`. -/
def sr2lvkdctC (S₁ S₂ : Finset ℕ) (j : ℕ) : ℕ :=
  ((range j).filter (fun t => t ∈ S₁ ∧ t ∉ S₂)).card

theorem sr2lvkdct_succ (S₁ S₂ : Finset ℕ) (j : ℕ) :
    sr2lvkdctC S₁ S₂ (j + 1) = sr2lvkdctC S₁ S₂ j + if j ∈ S₁ ∧ j ∉ S₂ then 1 else 0 := by
  unfold sr2lvkdctC
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem sr2lvkdct_card {S₁ S₂ : Finset ℕ} {n : ℕ} (h : S₁ ⊆ range n) :
    sr2lvkdctC S₁ S₂ n = (S₁ \ S₂).card := by
  unfold sr2lvkdctC
  congr 1
  ext t
  simp only [mem_filter, mem_range, mem_sdiff]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨mem_range.1 (h h1), h1, h2⟩

theorem sr2lvkdct_le (S₁ S₂ : Finset ℕ) (j : ℕ) : sr2lvkdctC S₁ S₂ j ≤ j :=
  (card_filter_le _ _).trans (card_range j).le

/-- The loop body. Locals: `0 A, 1 B, 2 n, 3 t, 4 cnt`. -/
def sr2lvkdctRound : Stmt :=
  .ite (.eq (.load (v 0 +' v 3)) (k 1))
    (.ite (.eq (.load (v 1 +' v 3)) (k 0)) (.set 4 (v 4 +' k 1)) .skip) .skip

/-- The count procedure. -/
def sr2lvkdctBody : Stmt := .set 4 (k 0) ;; (Stmt.for 3 (v 2) sr2lvkdctRound ;; .set 0 (v 4))

/-- Time of the count procedure. -/
def sr2lvkdctT (n : ℕ) : ℕ := n * 26 + 10

set_option maxHeartbeats 4000000 in
/-- **The count procedure meets** its contract. -/
theorem sr2lvkdct_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lvkdctBody)
    {μ : ℕ → ℤ} {A B n : ℕ} {S₁ S₂ : Finset ℕ}
    (hA : ∀ t < n, μ (A + t) = sr2lvkdeB (t ∈ S₁)) (hB : ∀ t < n, μ (B + t) = sr2lvkdeB (t ∈ S₂))
    (hspA : A + n ≤ lim.space) (hspB : B + n ≤ lim.space)
    (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (B : ℤ), (n : ℤ)] μ (sr2lvkdctT n)
      fun res μ' => μ' = μ ∧ res = (sr2lvkdctC S₁ S₂ n : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdctBody sr2lvkdctT
  have hS0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  let I : ℕ → State → Prop := fun j σ =>
    σ = ⟨frame [(A : ℤ), (B : ℤ), (n : ℤ), (j : ℤ), (sr2lvkdctC S₁ S₂ j : ℤ)], μ⟩
  light_set (0 : ℤ)
  refine Ends.next (n * 26 + 6) (Ends.for I n 18 ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case start =>
    simp only [I, State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    simp [sr2lvkdctC]
  case bound =>
    rintro j σ hj - rfl
    simp [frame]
  case done =>
    rintro σ - rfl
    refine Ends.setLast ?_ (by simp) (by simp [Expr.cost])
    simp [frame]
  case round =>
    rintro j σ hj - rfl
    have hle := sr2lvkdct_le S₁ S₂ j
    have hsucc := sr2lvkdct_succ S₁ S₂ j
    have lA : μ ((A : ℤ) + j).toNat = sr2lvkdeB (j ∈ S₁) := by
      rw [show ((A : ℤ) + j).toNat = A + j by omega]; exact hA j hj
    have lB : μ ((B : ℤ) + j).toNat = sr2lvkdeB (j ∈ S₂) := by
      rw [show ((B : ℤ) + j).toNat = B + j by omega]; exact hB j hj
    have lA' := hA j hj
    have lB' := hB j hj
    by_cases h1 : j ∈ S₁
    · have e1 : sr2lvkdeB (j ∈ S₁) = 1 := by simp [sr2lvkdeB, h1]
      rw [e1] at lA lA'
      light_if f1 f2 : True using lA, lA'
      swap
      · exact absurd trivial f2
      by_cases h2 : j ∈ S₂
      · have e2 : sr2lvkdeB (j ∈ S₂) = 1 := by simp [sr2lvkdeB, h2]
        rw [e2] at lB lB'
        rw [if_neg (by tauto), Nat.add_zero] at hsucc
        light_if g1 g2 : False using lB, lB'
        · exact absurd g1 id
        light_skip
        refine ⟨by simp, ?_⟩
        simp only [I, State.mk.injEq, and_true]
        rw [update_frame_setLocal, hsucc]
        simp
      · have e2 : sr2lvkdeB (j ∈ S₂) = 0 := by simp [sr2lvkdeB, h2]
        rw [e2] at lB lB'
        rw [if_pos ⟨h1, h2⟩] at hsucc
        light_if g1 g2 : True using lB, lB'
        swap
        · exact absurd trivial g2
        light_set ((sr2lvkdctC S₁ S₂ j : ℤ) + 1)
        refine ⟨by simp, ?_⟩
        simp only [I, State.mk.injEq, and_true]
        rw [update_frame_setLocal, hsucc]
        simp
    · have e1 : sr2lvkdeB (j ∈ S₁) = 0 := by simp [sr2lvkdeB, h1]
      rw [e1] at lA lA'
      rw [if_neg (by tauto), Nat.add_zero] at hsucc
      light_if f1 f2 : False using lA, lA'
      · exact absurd f1 id
      light_skip
      refine ⟨by simp, ?_⟩
      simp only [I, State.mk.injEq, and_true]
      rw [update_frame_setLocal, hsucc]
      simp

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
# Dense visible kind RAM: the crossing counts of a tag pair (`ModSr2LayVisKindDenseRamSig`)

Prefix `sr2lvkdsg`. Args `[PB, SFT, SOT, l₁, l₂, SIGT, nT]`: with the rows of the tags `l₁, l₂`
in `SFT`/`SOT` (as written by `sr2lvkdt_meets`), writes
`SIGT[(l₁·nT + l₂)·nb + j] = G.sigJ X₁ X₂ j` for `j < nb` by two count calls per block
(`sr2lvkdsg_pair_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The loop body. Locals: `0 PB, 1 SFT, 2 SOT, 3 l₁, 4 l₂, 5 SIGT, 6 nT, 7 j, 8 NF, 9 NO,
10 cF, 11 cO, 12 offF, 13 offO, 14 wF, 15 wO, 16 BASE`. -/
def sr2lvkdsgRound (nb iCnt : ℕ) : Stmt :=
  .set 12 (.load (v 0 +' k (sr2lvkdtE nb + 16) +' v 7 *' k 3)) ;;
  (.set 13 (.load (v 0 +' k (sr2lvkdtE nb + 17) +' v 7 *' k 3)) ;;
  (.set 14 (.load (v 0 +' k 10 +' v 7 *' k 5) +' .load (v 0 +' k 11 +' v 7 *' k 5)) ;;
  (.set 15 (.load (v 0 +' k 12 +' v 7 *' k 5) +' .load (v 0 +' k 13 +' v 7 *' k 5)) ;;
  (.call iCnt [v 1 +' v 3 *' v 8 +' v 12, v 1 +' v 4 *' v 8 +' v 12, v 14] 10 ;;
  (.call iCnt [v 2 +' v 3 *' v 9 +' v 13, v 2 +' v 4 *' v 9 +' v 13, v 15] 11 ;;
  .store (v 16 +' v 7) (v 10 +' v 11))))))

/-- The pair procedure. -/
def sr2lvkdsgBody (nb iCnt : ℕ) : Stmt :=
  .set 8 (.load (v 0 +' k (sr2lvkdtE nb + 1))) ;;
  (.set 9 (.load (v 0 +' k (sr2lvkdtE nb + 3))) ;;
  (.set 16 (v 5 +' (v 3 *' v 6 +' v 4) *' k nb) ;;
  (Stmt.for 7 (k nb) (sr2lvkdsgRound nb iCnt) ;; .set 0 (k 0))))

/-- Time of the pair procedure. -/
def sr2lvkdsgT (nb Bt : ℕ) : ℕ := nb * (26 * Bt + 128) + 30

/-- The memory after `j` blocks. -/
def sr2lvkdsgM {nb : ℕ} (μ : ℕ → ℤ) (G : Sr2lvkdGeo nb) (X₁ X₂ BASE j : ℕ) (a : ℕ) : ℤ :=
  if BASE ≤ a ∧ a < BASE + j then (sr2lvkdtN (G.sigJ X₁ X₂) (a - BASE) : ℤ) else μ a

theorem sr2lvkdsg_secF {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wF j) : sr2lvkdeB (G.offF j + t ∈ G.SF X) = sr2lvkdeB (t ∈ G.secF X j) := by
  have h' := sr2lvkdt_SF_mem G X j ht
  unfold sr2lvkdeB
  by_cases h : t ∈ G.secF X j
  · rw [if_pos (h'.2 h), if_pos h]
  · rw [if_neg (fun h'' => h (h'.1 h'')), if_neg h]

theorem sr2lvkdsg_secO {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ) (j : Fin nb) {t : ℕ}
    (ht : t < G.wO j) : sr2lvkdeB (G.offO j + t ∈ G.SO X) = sr2lvkdeB (t ∈ G.secO X j) := by
  have h' := sr2lvkdt_SO_mem G X j ht
  unfold sr2lvkdeB
  by_cases h : t ∈ G.secO X j
  · rw [if_pos (h'.2 h), if_pos h]
  · rw [if_neg (fun h'' => h (h'.1 h'')), if_neg h]

set_option maxHeartbeats 16000000 in
/-- **The pair procedure meets** its contract. -/
theorem sr2lvkdsg_pair_meets {lim : Limits} {P : Program} {p d nb iCnt : ℕ}
    (hp : P[p]? = some (sr2lvkdsgBody nb iCnt)) (hpC : P[iCnt]? = some sr2lvkdctBody)
    (hd : d < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {PB SFT SOT l₁ l₂ SIGT nT X₁ X₂ : ℕ}
    (hgeo : Sr2lvkdtAt μ PB G) (hl₁ : l₁ < nT) (hl₂ : l₂ < nT)
    (hF₁ : ∀ s < G.NF, μ (SFT + l₁ * G.NF + s) = sr2lvkdeB (s ∈ G.SF X₁))
    (hF₂ : ∀ s < G.NF, μ (SFT + l₂ * G.NF + s) = sr2lvkdeB (s ∈ G.SF X₂))
    (hO₁ : ∀ s < G.NO, μ (SOT + l₁ * G.NO + s) = sr2lvkdeB (s ∈ G.SO X₁))
    (hO₂ : ∀ s < G.NO, μ (SOT + l₂ * G.NO + s) = sr2lvkdeB (s ∈ G.SO X₂))
    (hW : ∀ a, SIGT + (l₁ * nT + l₂) * nb ≤ a → a < SIGT + (l₁ * nT + l₂) * nb + nb →
      (a < PB ∨ PB + sr2lvkdtLen nb ≤ a) ∧ (a < SFT ∨ SFT + nT * G.NF ≤ a) ∧
        (a < SOT ∨ SOT + nT * G.NO ≤ a))
    (hspF : SFT + nT * G.NF ≤ lim.space) (hspO : SOT + nT * G.NO ≤ lim.space)
    (hspS : SIGT + (l₁ * nT + l₂) * nb + nb ≤ lim.space)
    (hspP : PB + sr2lvkdtLen nb ≤ lim.space) (hll : l₁ * nT + l₂ ≤ lim.space)
    (hBts : G.Bt ≤ lim.space)
    (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (SFT : ℤ), (SOT : ℤ), (l₁ : ℤ), (l₂ : ℤ), (SIGT : ℤ), (nT : ℤ)] μ
      (sr2lvkdsgT nb G.Bt)
      fun res μ' => res = 0 ∧
        (∀ j : Fin nb, μ' (SIGT + (l₁ * nT + l₂) * nb + j) = (G.sigJ X₁ X₂ j : ℤ)) ∧
        ∀ a, a < SIGT + (l₁ * nT + l₂) * nb ∨ SIGT + (l₁ * nT + l₂) * nb + nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdsgBody sr2lvkdsgT
  obtain ⟨BASE, hBASE⟩ : ∃ B, B = SIGT + (l₁ * nT + l₂) * nb := ⟨_, rfl⟩
  rw [← hBASE] at hW hspS ⊢
  have hBz : (BASE : ℤ) = SIGT + ((l₁ : ℤ) * nT + l₂) * nb := by rw [hBASE]; push_cast; ring
  have hLen : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnbW : nb ≤ lim.space := by rw [hLen] at hspP; omega
  have hr₁F : l₁ * G.NF + G.NF ≤ nT * G.NF := by
    have := Nat.mul_le_mul_right G.NF (show l₁ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hr₂F : l₂ * G.NF + G.NF ≤ nT * G.NF := by
    have := Nat.mul_le_mul_right G.NF (show l₂ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hr₁O : l₁ * G.NO + G.NO ≤ nT * G.NO := by
    have := Nat.mul_le_mul_right G.NO (show l₁ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hr₂O : l₂ * G.NO + G.NO ≤ nT * G.NO := by
    have := Nat.mul_le_mul_right G.NO (show l₂ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  -- the memory outside the output
  have hMout : ∀ j ≤ nb, ∀ a, (a < BASE ∨ BASE + nb ≤ a) → sr2lvkdsgM μ G X₁ X₂ BASE j a = μ a := by
    intro j hj a ha; simp only [sr2lvkdsgM]; rw [if_neg (by omega)]
  have hMin : ∀ j ≤ nb, ∀ a, (PB ≤ a ∧ a < PB + sr2lvkdtLen nb) ∨ (SFT ≤ a ∧ a < SFT + nT * G.NF) ∨
      (SOT ≤ a ∧ a < SOT + nT * G.NO) → sr2lvkdsgM μ G X₁ X₂ BASE j a = μ a := by
    intro j hj a ha
    refine hMout j hj a ?_
    by_contra hc
    have := hW a (by omega) (by omega)
    omega
  have l1 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hgeo.nf
  have l2 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 3))
    (by push_cast; ring) hgeo.no
  have hPBz : ((PB + sr2lvkdtLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  rw [hLen, hE] at hPBz
  push_cast at hPBz
  light_set (G.NF : ℤ) using l1
  light_set (G.NO : ℤ) using l2
  have hBsp : (BASE : ℤ) + nb ≤ lim.space := by exact_mod_cast hspS
  have hlnb : (0 : ℤ) ≤ ((l₁ : ℤ) * nT + l₂) * nb := by positivity
  have hl1nT : (0 : ℤ) ≤ (l₁ : ℤ) * nT := by positivity
  have hllz : (l₁ : ℤ) * nT + l₂ ≤ lim.space := by exact_mod_cast hll
  light_set (BASE : ℤ) using hBz
  let I : ℕ → State → Prop := fun j σ => ∃ z10 z11 z12 z13 z14 z15 : ℤ,
    σ = ⟨frame [(PB : ℤ), (SFT : ℤ), (SOT : ℤ), (l₁ : ℤ), (l₂ : ℤ), (SIGT : ℤ), (nT : ℤ), (j : ℤ),
      (G.NF : ℤ), (G.NO : ℤ), z10, z11, z12, z13, z14, z15, (BASE : ℤ)],
      sr2lvkdsgM μ G X₁ X₂ BASE j⟩
  refine Ends.next (nb * (26 * G.Bt + 128) + 6)
    (Ends.for I nb (26 * G.Bt + 120) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, 0, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      funext i
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
        simp [frame]
    · funext a; simp only [sr2lvkdsgM]; rw [if_neg (by omega)]
  case bound =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, rfl⟩
    simp [frame]; omega
  case done =>
    rintro σ - ⟨z10, z11, z12, z13, z14, z15, rfl⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun j => ?_, fun a ha => hMout nb le_rfl a ha⟩
    simp only [sr2lvkdsgM]
    rw [if_pos (by have := j.isLt; omega), show BASE + j.val - BASE = j.val by omega]
    simp [sr2lvkdtN, j.isLt]
  case round =>
    rintro j σ hj - ⟨z10, z11, z12, z13, z14, z15, rfl⟩
    set jF : Fin nb := ⟨j, hj⟩ with hjF
    have hwF := sr2lvkdt_wF_le G jF
    have hwO := sr2lvkdt_wO_le G jF
    have hwFd : G.wF jF = G.mF jF + G.fF jF := rfl
    have hwOd : G.wO jF = G.mO jF + G.fO jF := rfl
    have hgj : Sr2lvkdtAt (sr2lvkdsgM μ G X₁ X₂ BASE j) PB G :=
      hgeo.congr fun a h1 h2 => hMin j hj.le a (Or.inl ⟨h1, h2⟩)
    have m1 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) (a := (PB : ℤ) + 10 + (j : ℤ) * 5)
      (b := PB + (10 + jF.val * 5)) (by push_cast; ring) (hgj.mF jF)
    have m2 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) (a := (PB : ℤ) + 11 + (j : ℤ) * 5)
      (b := PB + (11 + jF.val * 5)) (by push_cast; ring) (hgj.fF jF)
    have m3 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) (a := (PB : ℤ) + 12 + (j : ℤ) * 5)
      (b := PB + (12 + jF.val * 5)) (by push_cast; ring) (hgj.mO jF)
    have m4 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) (a := (PB : ℤ) + 13 + (j : ℤ) * 5)
      (b := PB + (13 + jF.val * 5)) (by push_cast; ring) (hgj.fO jF)
    have m5 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j)
      (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 16) + (j : ℤ) * 3)
      (b := PB + (sr2lvkdtE nb + 16 + jF.val * 3)) (by push_cast; ring) (hgj.offF jF)
    have m6 := sr2lvkdt_ld (μ := sr2lvkdsgM μ G X₁ X₂ BASE j)
      (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 17) + (j : ℤ) * 3)
      (b := PB + (sr2lvkdtE nb + 17 + jF.val * 3)) (by push_cast; ring) (hgj.offO jF)
    have hjz : (j : ℤ) < nb := by exact_mod_cast hj
    light_set (G.offF jF : ℤ) using m5
    light_set (G.offO jF : ℤ) using m6
    light_set ((G.mF jF : ℤ) + G.fF jF) using m1, m2
    light_set ((G.mO jF : ℤ) + G.fO jF) using m3, m4
    have hC1 := sr2lvkdct_meets (lim := lim) (d := d + 1) (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) hpC
      (A := SFT + l₁ * G.NF + G.offF jF) (B := SFT + l₂ * G.NF + G.offF jF) (n := G.wF jF)
      (S₁ := G.secF X₁ jF) (S₂ := G.secF X₂ jF)
      (fun t ht => by
        rw [hMin j hj.le _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), add_assoc,
          hF₁ _ (by omega), sr2lvkdsg_secF G X₁ jF ht])
      (fun t ht => by
        rw [hMin j hj.le _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), add_assoc,
          hF₂ _ (by omega), sr2lvkdsg_secF G X₂ jF ht])
      (by omega) (by omega) hword
    light_call hC1 using sr2lvkdctT with r1 μ1 ⟨rfl, rfl⟩
    have hC2 := sr2lvkdct_meets (lim := lim) (d := d + 1) (μ := sr2lvkdsgM μ G X₁ X₂ BASE j) hpC
      (A := SOT + l₁ * G.NO + G.offO jF) (B := SOT + l₂ * G.NO + G.offO jF) (n := G.wO jF)
      (S₁ := G.secO X₁ jF) (S₂ := G.secO X₂ jF)
      (fun t ht => by
        rw [hMin j hj.le _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), add_assoc,
          hO₁ _ (by omega), sr2lvkdsg_secO G X₁ jF ht])
      (fun t ht => by
        rw [hMin j hj.le _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), add_assoc,
          hO₂ _ (by omega), sr2lvkdsg_secO G X₂ jF ht])
      (by omega) (by omega) hword
    light_call hC2 using sr2lvkdctT with r2 μ2 ⟨rfl, rfl⟩
    have hNFs : G.NF ≤ nT * G.NF := Nat.le_mul_of_pos_left _ (by omega)
    have hNOs : G.NO ≤ nT * G.NO := Nat.le_mul_of_pos_left _ (by omega)
    have hc1 := sr2lvkdct_le (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF)
    have hc2 := sr2lvkdct_le (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF)
    have hCs : sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) +
        sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) ≤ lim.space := by omega
    have hCsz : ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℕ) : ℤ) +
        ((sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast hCs
    have hBj : BASE + j < lim.space := by omega
    light_store (BASE + j) ((sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℤ) +
      (sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℤ)) using sr2lvkdctT
    refine ⟨by simp, (sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℤ),
      (sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℤ), (G.offF jF : ℤ), (G.offO jF : ℤ),
      (G.mF jF : ℤ) + G.fF jF, (G.mO jF : ℤ) + G.fO jF, ?_⟩
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · have hsig : (sr2lvkdctC (G.secF X₁ jF) (G.secF X₂ jF) (G.wF jF) : ℤ) +
          (sr2lvkdctC (G.secO X₁ jF) (G.secO X₂ jF) (G.wO jF) : ℤ) = (G.sigJ X₁ X₂ jF : ℤ) := by
        rw [sr2lvkdct_card (G.secF_mem X₁ jF).1, sr2lvkdct_card (G.secO_mem X₁ jF).1]
        simp [Sr2lvkdGeo.sigJ]
      rw [hsig]
      funext a
      simp only [Function.update_apply, sr2lvkdsgM]
      by_cases ha : a = BASE + j
      · subst ha
        rw [if_pos rfl, if_pos (by omega), show BASE + j - BASE = j by omega]
        simp [sr2lvkdtN, hj, hjF]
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
# Dense visible kind RAM: all signature rows (`ModSr2LayVisKindDenseRamSigs`)

Prefix `sr2lvkdsl`. Args `[PB, SFT, SOT, SIGT, nT]`. One flat loop over `i < nT·nT` with the
counters `l₁ = i / nT`, `l₂ = i % nT`; each round calls the pair procedure (`sr2lvkdsg`), which
writes `SIGT[i·nb + j] = G.sigJ (X l₁) (X l₂) j` (`sr2lvkdsl_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkdsl_mul {a b : ℕ} (n : ℕ) (h : a < b) : a * n + n ≤ b * n := by
  have := Nat.mul_le_mul_right n (show a + 1 ≤ b by omega); rw [Nat.add_mul] at this; omega

theorem sr2lvkdsl_B (S : Finset ℕ) (s : ℕ) : sr2lvkdeB (s ∈ S) = sr2lkrlMem S s := rfl

/-- The counter step. -/
theorem sr2lvkdsl_step {i n : ℕ} (hn : 0 < n) :
    (i % n + 1 = n → (i + 1) / n = i / n + 1 ∧ (i + 1) % n = 0) ∧
    (i % n + 1 ≠ n → (i + 1) / n = i / n ∧ (i + 1) % n = i % n + 1) := by
  have h := Nat.div_add_mod i n
  have hm := Nat.mod_lt i hn
  refine ⟨fun hc => (Nat.div_mod_unique hn).2 ⟨?_, hn⟩, fun hc => (Nat.div_mod_unique hn).2
    ⟨?_, by omega⟩⟩
  · rw [Nat.mul_add]; omega
  · omega

/-- The loop body. Locals: `0 PB, 1 SFT, 2 SOT, 3 SIGT, 4 nT, 5 i, 6 l₁, 7 l₂, 8 nT², 9 junk`. -/
def sr2lvkdslRound (iPair : ℕ) : Stmt :=
  .call iPair [v 0, v 1, v 2, v 6, v 7, v 3, v 4] 9 ;;
  .ite (.eq (v 7 +' k 1) (v 4)) (.set 7 (k 0) ;; .set 6 (v 6 +' k 1)) (.set 7 (v 7 +' k 1))

/-- The all-pairs procedure. -/
def sr2lvkdslBody (iPair : ℕ) : Stmt :=
  .set 8 (v 4 *' v 4) ;; (.set 6 (k 0) ;; (.set 7 (k 0) ;;
  (Stmt.for 5 (v 8) (sr2lvkdslRound iPair) ;; .set 0 (k 0))))

/-- Time of the all-pairs procedure. -/
def sr2lvkdslT (nb Bt nT : ℕ) : ℕ := nT * nT * (sr2lvkdsgT nb Bt + 40) + 30

set_option maxHeartbeats 8000000 in
/-- **The all-pairs procedure meets** its contract. -/
theorem sr2lvkdsl_meets {lim : Limits} {P : Program} {p d nb iPair iCnt : ℕ}
    (hp : P[p]? = some (sr2lvkdslBody iPair))
    (hpP : P[iPair]? = some (sr2lvkdsgBody nb iCnt)) (hpC : P[iCnt]? = some sr2lvkdctBody)
    (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {X : ℕ → ℕ} {PB SFT SOT SIGT nT : ℕ}
    (hgeo : Sr2lvkdtAt μ PB G)
    (hF : ∀ l < nT, ∀ s < G.NF, μ (SFT + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s)
    (hO : ∀ l < nT, ∀ s < G.NO, μ (SOT + l * G.NO + s) = sr2lkrlMem (G.SO (X l)) s)
    (hSP : Sr2lvkdtDisj SIGT (nT * nT * nb) PB (sr2lvkdtLen nb))
    (hSF : Sr2lvkdtDisj SIGT (nT * nT * nb) SFT (nT * G.NF))
    (hSO : Sr2lvkdtDisj SIGT (nT * nT * nb) SOT (nT * G.NO))
    (hspF : SFT + nT * G.NF ≤ lim.space) (hspO : SOT + nT * G.NO ≤ lim.space)
    (hspS : SIGT + nT * nT * nb ≤ lim.space)
    (hspP : PB + sr2lvkdtLen nb ≤ lim.space) (hnn : nT * nT ≤ lim.space)
    (hBts : G.Bt ≤ lim.space) (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (SFT : ℤ), (SOT : ℤ), (SIGT : ℤ), (nT : ℤ)] μ
      (sr2lvkdslT nb G.Bt nT)
      fun res μ' => res = 0 ∧
        (∀ l₁ < nT, ∀ l₂ < nT, ∀ j : Fin nb,
          μ' (SIGT + (l₁ * nT + l₂) * nb + j) = (G.sigJ (X l₁) (X l₂) j : ℤ)) ∧
        ∀ a, a < SIGT ∨ SIGT + nT * nT * nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdslBody sr2lvkdslT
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
        (G.sigJ (X (i' / nT)) (X (i' % nT)) j : ℤ)) ∧
      ∀ a, a < SIGT ∨ SIGT + i * nb ≤ a → μ' a = μ a
  refine Ends.next (nT * nT * (sr2lvkdsgT nb G.Bt + 40) + 10)
    (Ends.for I (nT * nT) (sr2lvkdsgT nb G.Bt + 32) ?start ?round ?done ?bound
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
        omega)
    have hFr := fun l hl s hs => (hG2 (SFT + l * G.NF + s) (by
        have := sr2lvkdsl_mul G.NF hl
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        omega)).trans (hF l hl s hs)
    have hOr := fun l hl s hs => (hG2 (SOT + l * G.NO + s) (by
        have := sr2lvkdsl_mul G.NO hl
        have : i * nb ≤ nT * nT * nb := Nat.mul_le_mul_right _ hi.le
        omega)).trans (hO l hl s hs)
    have hPair := sr2lvkdsg_pair_meets (lim := lim) (d := d + 1) (μ := μ') hpP hpC (by omega)
      (G := G) (PB := PB) (SFT := SFT) (SOT := SOT) (l₁ := i / nT) (l₂ := i % nT) (SIGT := SIGT)
      (nT := nT) (X₁ := X (i / nT)) (X₂ := X (i % nT)) hgeo' hl₁ hl₂
      (fun s hs => (hFr _ hl₁ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hFr _ hl₂ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hOr _ hl₁ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun s hs => (hOr _ hl₂ s hs).trans (sr2lvkdsl_B _ _).symm)
      (fun a h1 h2 => by rw [hdm] at h1 h2; omega)
      hspF hspO (by rw [hdm]; omega) hspP (by rw [hdm]; omega) hBts hword
    rw [hdm] at hPair
    light_call hPair using sr2lvkdsgT with r1 μ1 ⟨-, hP1, hP2⟩
    have hmem : (∀ i' < i + 1, ∀ j : Fin nb, μ1 (SIGT + i' * nb + j) =
        (G.sigJ (X (i' / nT)) (X (i' % nT)) j : ℤ)) ∧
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

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Frame writer: header and point loops, generic (`ModSr2LayNestedKindRamFrHd`)

Prefix `sr2lnkrf`. Family-agnostic pieces of a `wFrame` consumer.

* `sr2lnkrf_frameLoc` (pure): a 12-word header at `OUT` pointing at tables `PCL/BIN/ROW`
  (`v·nP + a`), `MID` (`v·numJ + j`) and `Φ`, all inside `[OUT, END)`, gives
  `Sr2lcFrameLoc μ OUT END menu F`.
* **Point loops** `sr2lnkrfAllBody pR` / `sr2lnkrfRowBody q` (args `[nV, nA, x₀ … x₅]`): for
  `v < nV`, `a < nA`, call `q` with `[v, a, x₀ … x₅]`. The point procedure `q` writes `m`
  values `f k v a` at `T k + v·nA + a` (`k < m`, tables below `SCR`, pairwise disjoint) and
  keeps every other cell below `SCR`; it may assume that cells below `SCR` outside the tables
  hold their initial values (`Sr2lnkrfOut`). `sr2lnkrfAll_meets`: at the end all tables are
  written (`Sr2lnkrfDone … (nV·nA)`) and the rest below `SCR` is unchanged.
  Time `sr2lnkrfAllT nV nA bq = nV (nA (bq + 18) + 26) + 8`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The header -/

/-- **A frame from its header and tables.** -/
theorem sr2lnkrf_frameLoc {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    {ie BIN ROW MID PHI PCL : ℕ} (hie : menu[ie]? = some F.ent)
    (h0 : μ OUT = (ie : ℤ)) (h1 : μ (OUT + 1) = (F.t : ℤ)) (h2 : μ (OUT + 2) = (F.nBin : ℤ))
    (h3 : μ (OUT + 3) = (F.nRow : ℤ)) (h4 : μ (OUT + 4) = (F.nMid : ℤ))
    (h5 : μ (OUT + 5) = (BIN : ℤ)) (h6 : μ (OUT + 6) = (ROW : ℤ)) (h7 : μ (OUT + 7) = (MID : ℤ))
    (h8 : μ (OUT + 8) = (PHI : ℤ)) (h9 : μ (OUT + 9) = (F.nCls : ℤ))
    (h10 : μ (OUT + 10) = (PCL : ℤ)) (h11 : μ (OUT + 11) = (F.nOut : ℤ))
    (hcls : ∀ (v : Fin numR) (a : Fin nP), μ (PCL + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ))
    (hbin : ∀ (v : Fin numR) (a : Fin nP), μ (BIN + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ))
    (hrow : ∀ (v : Fin numR) (a : Fin nP), μ (ROW + v.val * nP + a.val) = ((F.row (v, a)).val : ℤ))
    (hmid : ∀ (v : Fin numR) (j : Fin numJ), μ (MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ))
    (hphi : Seg μ PHI F.Φ)
    (rH : OUT + 12 ≤ END) (rC : OUT ≤ PCL ∧ PCL + numR * nP ≤ END)
    (rB : OUT ≤ BIN ∧ BIN + numR * nP ≤ END) (rR : OUT ≤ ROW ∧ ROW + numR * nP ≤ END)
    (rM : OUT ≤ MID ∧ MID + numR * numJ ≤ END) (rP : OUT ≤ PHI ∧ PHI + F.Φ.length ≤ END) :
    Sr2lcFrameLoc μ OUT END menu F := by
  intro μ'' hμ
  have hv : ∀ {x : ℕ} {n : ℕ}, x < n → n ≤ numR → ∀ {y m : ℕ}, y < m → x * m + y < numR * m :=
    fun {x n} hx hn {y m} hy => by nlinarith
  refine ⟨ie, BIN, ROW, MID, PHI, PCL, hie, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ _ le_rfl (by omega), h0]
  · rw [hμ _ (by omega) (by omega), h1]
  · rw [hμ _ (by omega) (by omega), h2]
  · rw [hμ _ (by omega) (by omega), h3]
  · rw [hμ _ (by omega) (by omega), h4]
  · rw [hμ _ (by omega) (by omega), h5]
  · rw [hμ _ (by omega) (by omega), h6]
  · rw [hμ _ (by omega) (by omega), h7]
  · rw [hμ _ (by omega) (by omega), h8]
  · rw [hμ _ (by omega) (by omega), h9]
  · rw [hμ _ (by omega) (by omega), h10]
  · rw [hμ _ (by omega) (by omega), h11]
  · intro v a
    have := hv v.isLt le_rfl a.isLt
    rw [hμ _ (by omega) (by omega), hcls]
  · intro v a
    have := hv v.isLt le_rfl a.isLt
    rw [hμ _ (by omega) (by omega), hbin]
  · intro v a
    have := hv v.isLt le_rfl a.isLt
    rw [hμ _ (by omega) (by omega), hrow]
  · intro v j
    have := hv v.isLt le_rfl j.isLt
    rw [hμ _ (by omega) (by omega), hmid]
  · intro i hi
    rw [hμ _ (by omega) (by omega)]
    exact hphi i hi

/-! ## 2. Point loops -/

/-- The tables written for the points `v·nA + a < n`. -/
def Sr2lnkrfDone (m : ℕ) (T : ℕ → ℕ) (nV nA : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (n : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  ∀ k < m, ∀ v < nV, ∀ a < nA, v * nA + a < n → μ (T k + v * nA + a) = f k v a

/-- Cells below `SCR` outside the tables hold their initial values. -/
def Sr2lnkrfOut (m : ℕ) (T : ℕ → ℕ) (nV nA SCR : ℕ) (μ0 μ : ℕ → ℤ) : Prop :=
  ∀ x < SCR, (∀ k < m, x < T k ∨ T k + nV * nA ≤ x) → μ x = μ0 x

/-- The post of a point procedure at `(v, a)`. -/
def Sr2lnkrfPt (m : ℕ) (T : ℕ → ℕ) (nA SCR : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (v a : ℕ)
    (μ μ'' : ℕ → ℤ) : Prop :=
  (∀ k < m, μ'' (T k + v * nA + a) = f k v a) ∧
    ∀ x < SCR, (∀ k < m, x ≠ T k + v * nA + a) → μ'' x = μ x

theorem sr2lnkrf_pt_step {m : ℕ} {T : ℕ → ℕ} {nV nA SCR : ℕ} {f : ℕ → ℕ → ℕ → ℤ}
    {μ0 μ μ'' : ℕ → ℤ} {v a : ℕ} (hv : v < nV) (ha : a < nA)
    (hT : ∀ k < m, T k + nV * nA ≤ SCR)
    (hdis : ∀ k < m, ∀ k' < m, k ≠ k' → T k + nV * nA ≤ T k' ∨ T k' + nV * nA ≤ T k)
    (hD : Sr2lnkrfDone m T nV nA f (v * nA + a) μ) (hO : Sr2lnkrfOut m T nV nA SCR μ0 μ)
    (hP : Sr2lnkrfPt m T nA SCR f v a μ μ'') :
    Sr2lnkrfDone m T nV nA f (v * nA + a + 1) μ'' ∧ Sr2lnkrfOut m T nV nA SCR μ0 μ'' := by
  obtain ⟨hw, hk⟩ := hP
  have hin : ∀ {x y : ℕ}, x < nV → y < nA → x * nA + y < nV * nA := fun {x y} hx hy => by
    nlinarith
  have hpt := hin hv ha
  refine ⟨fun k hk' v' hv' a' ha' hlt => ?_, fun x hx hout => ?_⟩
  · have hpt' := hin hv' ha'
    rcases Nat.lt_or_ge (v' * nA + a') (v * nA + a) with h | h
    · rw [hk _ (by have := hT k hk'; omega) fun k'' hk'' => ?_]
      · exact hD k hk' v' hv' a' ha' h
      · intro he
        by_cases hkk : k = k''
        · subst hkk; omega
        · rcases hdis k hk' k'' hk'' hkk with h1 | h1 <;> omega
    · have e : v' * nA + a' = v * nA + a := by omega
      have ev : v' = v := by
        have h1 := Nat.add_mul_div_right a' v' (show 0 < nA by omega)
        have h2 := Nat.add_mul_div_right a v (show 0 < nA by omega)
        rw [Nat.div_eq_of_lt ha', zero_add] at h1
        rw [Nat.div_eq_of_lt ha, zero_add] at h2
        rw [← h1, ← h2, Nat.add_comm a', Nat.add_comm a, Nat.mul_comm v', Nat.mul_comm v,
          Nat.mul_comm nA v', Nat.mul_comm nA v, e]
      subst ev
      have ea : a' = a := by omega
      subst ea
      exact hw k hk'
  · rw [hk x hx fun k hk' he => by rcases hout k hk' with h1 | h1 <;> omega]
    exact hO x hx hout

/-- One row: args `[v, nA, x₀ … x₅]`; counter `8`, accumulator `9`. -/
def sr2lnkrfRowBody (q : ℕ) : Stmt :=
  sr2lkreLoop 8 1 9 q [v 0, v 8, v 2, v 3, v 4, v 5, v 6, v 7]

/-- All rows: args `[nV, nA, x₀ … x₅]`; counter `8`, accumulator `9`. -/
def sr2lnkrfAllBody (pR : ℕ) : Stmt :=
  sr2lkreLoop 8 0 9 pR [v 8, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

/-- Time of one row. -/
def sr2lnkrfRowT (nA bq : ℕ) : ℕ := nA * (bq + 18) + 8

/-- Time of all rows. -/
def sr2lnkrfAllT (nV nA bq : ℕ) : ℕ := nV * (sr2lnkrfRowT nA bq + 18) + 8

section Loops

variable {lim : Limits} {P : Program} {dp q pR pA : ℕ} {m : ℕ} {T : ℕ → ℕ} {nV nA SCR : ℕ}
  {f : ℕ → ℕ → ℕ → ℤ} {μ0 : ℕ → ℤ} {x0 x1 x2 x3 x4 x5 : ℤ} {bq : ℕ}

set_option maxHeartbeats 2000000 in
/-- **One row.** -/
theorem sr2lnkrfRow_meets (hp : P[pR]? = some (sr2lnkrfRowBody q))
    (hT : ∀ k < m, T k + nV * nA ≤ SCR)
    (hdis : ∀ k < m, ∀ k' < m, k ≠ k' → T k + nV * nA ≤ T k' ∨ T k' + nV * nA ≤ T k)
    (hq : ∀ v < nV, ∀ a < nA, ∀ μ, Sr2lnkrfOut m T nV nA SCR μ0 μ →
      Meets lim P q (dp + 1) [(v : ℤ), (a : ℤ), x0, x1, x2, x3, x4, x5] μ bq fun _ μ'' =>
        Sr2lnkrfPt m T nA SCR f v a μ μ'')
    (hd : dp < lim.depth) (hnw : (nA : ℤ) ≤ lim.word) {v : ℕ} (hv : v < nV) {μ : ℕ → ℤ}
    (hD : Sr2lnkrfDone m T nV nA f (v * nA) μ) (hO : Sr2lnkrfOut m T nV nA SCR μ0 μ) :
    Meets lim P pR dp [(v : ℤ), (nA : ℤ), x0, x1, x2, x3, x4, x5] μ (sr2lnkrfRowT nA bq)
      fun _ μ' => Sr2lnkrfDone m T nV nA f ((v + 1) * nA) μ' ∧
        Sr2lnkrfOut m T nV nA SCR μ0 μ' := by
  have hvals : ∀ c acc i, i ∈ [2, 3, 4, 5, 6, 7] →
      sr2lkreLoopL [(v : ℤ), (nA : ℤ), x0, x1, x2, x3, x4, x5] 8 9 c acc i =
        [(v : ℤ), (nA : ℤ), x0, x1, x2, x3, x4, x5].getD i 0 := by
    intro c acc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sr2lkreLoopL, frame]
  refine (sr2lkreLoop_meets hp (by norm_num) (by norm_num) (by norm_num) (n := nA)
    (by simp [frame])
    (fun c _ μ' => Sr2lnkrfDone m T nV nA f (v * nA + c) μ' ∧ Sr2lnkrfOut m T nV nA SCR μ0 μ')
    (fun c _ => [(v : ℤ), (c : ℤ), x0, x1, x2, x3, x4, x5]) (fun _ => bq) ?_ ⟨by simpa using hD, hO⟩
    ?_ hd hnw ?_).mono le_rfl ?_
  · intro c acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame, Function.update_apply]
  · intro c hc acc μ' ⟨hD', hO'⟩
    exact (hq v hv c hc μ' hO').mono le_rfl fun _ μ'' hP =>
      sr2lnkrf_pt_step hv hc hT hdis hD' hO' hP
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrfRowT]
    nlinarith
  · rintro _ μ' ⟨h1, h2⟩
    exact ⟨by rw [show (v + 1) * nA = v * nA + nA by ring]; exact h1, h2⟩

set_option maxHeartbeats 2000000 in
/-- **All rows.** -/
theorem sr2lnkrfAll_meets (hp : P[pA]? = some (sr2lnkrfAllBody pR))
    (hpR : P[pR]? = some (sr2lnkrfRowBody q))
    (hT : ∀ k < m, T k + nV * nA ≤ SCR)
    (hdis : ∀ k < m, ∀ k' < m, k ≠ k' → T k + nV * nA ≤ T k' ∨ T k' + nV * nA ≤ T k)
    (hq : ∀ v < nV, ∀ a < nA, ∀ μ, Sr2lnkrfOut m T nV nA SCR μ0 μ →
      Meets lim P q (dp + 2) [(v : ℤ), (a : ℤ), x0, x1, x2, x3, x4, x5] μ bq fun _ μ'' =>
        Sr2lnkrfPt m T nA SCR f v a μ μ'')
    (hd : dp + 1 < lim.depth) (hnw : (nA : ℤ) ≤ lim.word) (hvw : (nV : ℤ) ≤ lim.word) :
    Meets lim P pA dp [(nV : ℤ), (nA : ℤ), x0, x1, x2, x3, x4, x5] μ0 (sr2lnkrfAllT nV nA bq)
      fun _ μ' => Sr2lnkrfDone m T nV nA f (nV * nA) μ' ∧
        Sr2lnkrfOut m T nV nA SCR μ0 μ' := by
  refine (sr2lkreLoop_meets hp (by norm_num) (by norm_num) (by norm_num) (n := nV)
    (by simp [frame])
    (fun c _ μ' => Sr2lnkrfDone m T nV nA f (c * nA) μ' ∧ Sr2lnkrfOut m T nV nA SCR μ0 μ')
    (fun c _ => [(c : ℤ), (nA : ℤ), x0, x1, x2, x3, x4, x5]) (fun _ => sr2lnkrfRowT nA bq) ?_
    ⟨fun k _ v _ a _ h => by omega, fun _ _ _ => rfl⟩ ?_ (by omega) hvw ?_).mono le_rfl ?_
  · intro c acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame, Function.update_apply]
  · intro c hc acc μ' ⟨hD', hO'⟩
    exact sr2lnkrfRow_meets hpR hT hdis hq hd hnw hc hD' hO'
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrfAllT]
    nlinarith
  · rintro _ μ' h
    exact h

end Loops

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
# Nested kind RAM, edge writer: storing a record (`ModSr2LayNestedKindRamEdCs`)

Prefix `sr2lnkrtEdCs`. `sr2lnkrtEdCsS lC n es s` stores the expressions `es` at
`loc lC + n, loc lC + n + 1, …` and continues with `s`. **`sr2lnkrtEdCs_ends`**: if every
expression evaluates (in every memory) to its value, the memory after the stores is
`sr2lnkrtEdCsM C n vals μ` (the cells `[C + n, C + n + |vals|)` hold `vals`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The store sequence. -/
def sr2lnkrtEdCsS (lC : ℕ) : ℕ → List Expr → Stmt → Stmt
  | _, [], s => s
  | n, e :: es, s => .store (v lC +' k n) e ;; sr2lnkrtEdCsS lC (n + 1) es s

/-- Its cost. -/
def sr2lnkrtEdCsT (lC : ℕ) : ℕ → List Expr → ℕ
  | _, [] => 0
  | n, e :: es => (v lC +' k n).cost + e.cost + 1 + sr2lnkrtEdCsT lC (n + 1) es

/-- The memory after the stores. -/
def sr2lnkrtEdCsM (C n : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if C + n ≤ a ∧ a < C + n + vals.length then vals.getD (a - (C + n)) 0 else μ a

theorem sr2lnkrtEdCsM_cons (C n : ℕ) (x : ℤ) (vals : List ℤ) (μ : ℕ → ℤ) :
    sr2lnkrtEdCsM C (n + 1) vals (Function.update μ (C + n) x) =
      sr2lnkrtEdCsM C n (x :: vals) μ := by
  funext a
  unfold sr2lnkrtEdCsM
  simp only [List.length_cons]
  by_cases h1 : C + (n + 1) ≤ a ∧ a < C + (n + 1) + vals.length
  · rw [if_pos h1, if_pos (by omega)]
    rw [show a - (C + n) = (a - (C + (n + 1))) + 1 by omega]
    simp
  · rw [if_neg h1]
    by_cases h2 : a = C + n
    · subst h2; rw [Function.update_self, if_pos (by omega)]; simp
    · rw [Function.update_of_ne h2]
      rw [if_neg (by omega)]

theorem sr2lnkrtEdCs_ends {lim : Limits} {P : Program} {d lC C : ℕ} {s : Stmt}
    {loc : ℕ → ℤ} {Q : State → Prop} :
    ∀ (es : List Expr) (vals : List ℤ) (n : ℕ) (μ : ℕ → ℤ) (T : ℕ),
      es.length = vals.length →
      (∀ i < es.length, ∀ μ' : ℕ → ℤ, (v lC +' k (n + i)).Safe lim ⟨loc, μ'⟩ ∧
        (v lC +' k (n + i)).val ⟨loc, μ'⟩ = ((C + n + i : ℕ) : ℤ)) →
      C + n + es.length ≤ lim.space →
      (∀ p ∈ es.zip vals, ∀ μ' : ℕ → ℤ, p.1.Safe lim ⟨loc, μ'⟩ ∧ p.1.val ⟨loc, μ'⟩ = p.2) →
      sr2lnkrtEdCsT lC n es ≤ T →
      Ends lim P d s ⟨loc, sr2lnkrtEdCsM C n vals μ⟩ (T - sr2lnkrtEdCsT lC n es) Q →
      Ends lim P d (sr2lnkrtEdCsS lC n es s) ⟨loc, μ⟩ T Q
  | [], vals, n, μ, T, hl, _, _, _, _, hs => by
    have : vals = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst this
    have e : sr2lnkrtEdCsM C n [] μ = μ := by
      funext a; unfold sr2lnkrtEdCsM; simp only [List.length_nil]; rw [if_neg (by omega)]
    rw [e] at hs
    simpa [sr2lnkrtEdCsS, sr2lnkrtEdCsT] using hs
  | e :: es, vals, n, μ, T, hl, ha, hsp, he, hT, hs => by
    obtain ⟨x, vals', rfl⟩ : ∃ x vals', vals = x :: vals' := by
      cases vals with
      | nil => simp at hl
      | cons x vals' => exact ⟨x, vals', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [sr2lnkrtEdCsS]
    simp only [sr2lnkrtEdCsT] at hT hs
    have ha0 := ha 0 (by simp) μ
    simp only [Nat.add_zero] at ha0
    have he0 := he (e, x) (by simp) μ
    refine sr_storeToThen (C + n) x ?_ ⟨ha0.1, ha0.2, he0.1, he0.2, by simp at hsp; omega⟩
      (by omega)
    have IH := sr2lnkrtEdCs_ends (lim := lim) (P := P) (d := d) (lC := lC) (C := C) (s := s)
      (loc := loc) (Q := Q) es vals' (n + 1) (Function.update μ (C + n) x)
      (T - ((v lC +' k n).cost + e.cost + 1)) hl
      (fun i hi μ' => by
        have := ha (i + 1) (by simp; omega) μ'
        rw [show n + 1 + i = n + (i + 1) by omega, show C + (n + 1) + i = C + n + (i + 1) by omega]
        exact this)
      (by simp at hsp; omega)
      (fun p hp μ' => he p (by simp [List.zip_cons_cons, hp]) μ') (by omega)
    rw [sr2lnkrtEdCsM_cons] at IH
    exact IH (by
      rw [show T - ((v lC +' k n).cost + e.cost + 1) - sr2lnkrtEdCsT lC (n + 1) es =
        T - ((v lC +' k n).cost + e.cost + 1 + sr2lnkrtEdCsT lC (n + 1) es) by omega]
      exact hs)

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
# `sr2lnkra_ed_done`: the size of the edge enumeration (`ModSr2LayNestedKindRamEdDn8a`)

Prefix `sr2lnkre`. **`sr2lnkre_cap_pow`**: `numR * numJ * nTag ≤ Ck · N^{F − d + kη η}`
(the `cap` of the edge writer), from the size facts of `Sr2lcPre`, `sr2lnkw_nTag_bound` and the
state invariant (`hcost` of `sr2lnkw_work_gen`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cap

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

theorem sr2lnkre_cap_pow (hset : Sr2StepSetup S L) (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    {η : ℚ} (hη : 0 < η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((((srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) *
        (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)) *
        (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
          (sr2lnksT L nc η N es) : ℕ) : ℝ)) ≤
      sr2lcPow (sr2lnkwCk L nc η) 0 N
        (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lnkwKeta L * η) := by
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hCk := sr2lnkwCk_nonneg L nc η
  have hnT := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hdom
  rw [sr2lcPow, pow_zero, mul_one] at hnT
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  obtain ⟨-, -, -, hG0, hGw, hdk, hkp, -, hw13, hA34, hB34, hRG, -, -, -⟩ := hinv
  have hKk0 : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
  have hKq0 : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
  have hKp0 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _
  have hKr0 : (0 : ℚ) ≤ sr2lnkwKr L := Nat.cast_nonneg _
  have hkη : (sr2lnkwKeta L : ℚ) = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 +
      sr2lnkwKr L := by
    unfold sr2lnkwKeta; push_cast; ring
  have hkη' : (sr2lnkwKeta L : ℚ) * η = sr2lnkzKq L * η + sr2lnkwKk L * η +
      sr2lnkwKg (sr2lnkwPr L) * η + 9 * η + sr2lnkwKr L * η := by rw [hkη]; ring
  have hq1 : (0 : ℚ) ≤ sr2lnkzKq L * η := mul_nonneg hKq0 hη0
  have hq2 : (0 : ℚ) ≤ sr2lnkwKk L * η := mul_nonneg hKk0 hη0
  have hq3 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) * η := mul_nonneg hKp0 hη0
  have hq4 : (0 : ℚ) ≤ sr2lnkwKr L * η := mul_nonneg hKr0 hη0
  have hFd : sr2fsF (S.st (es.map (srExchRate N))) = (S.st (es.map (srExchRate N))).R +
      (S.st (es.map (srExchRate N))).A + (S.st (es.map (srExchRate N))).B := rfl
  have hexp : (S.st (es.map (srExchRate N))).R + η + ((S.st (es.map (srExchRate N))).B -
        (S.st (es.map (srExchRate N))).G + η) + (L.k (es.map (srExchRate N)) + sr2LSlack / 4 +
        sr2lnkwKk L * η) ≤ sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        sr2lnkwKeta L * η := by
    rw [hFd, hkη']
    linarith
  obtain ⟨sR1, sR⟩ := sr2lnkw_size hN1 (r := (S.st (es.map (srExchRate N))).R + η)
    (by linarith)
  obtain ⟨sJ1, sJ⟩ := sr2lnkw_size hN1
    (r := (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)
    (by linarith)
  set eR : ℚ := (S.st (es.map (srExchRate N))).R + η
  set eJ : ℚ := (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η
  set eT : ℚ := L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lnkwKk L * η
  set nT := (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
    (sr2lnksT L nc η N es)
  have hnT0 : (0 : ℝ) ≤ nT := Nat.cast_nonneg _
  have hpR : (0 : ℝ) ≤ (N : ℝ) ^ (eR : ℝ) := Real.rpow_nonneg hN0 _
  have hpJ : (0 : ℝ) ≤ (N : ℝ) ^ (eJ : ℝ) := Real.rpow_nonneg hN0 _
  have hpT : (0 : ℝ) ≤ (N : ℝ) ^ (eT : ℝ) := Real.rpow_nonneg hN0 _
  have hpow3 : (N : ℝ) ^ (eR : ℝ) * (N : ℝ) ^ (eJ : ℝ) * (N : ℝ) ^ (eT : ℝ) =
      (N : ℝ) ^ ((eR + eJ + eT : ℚ) : ℝ) := by
    rw [sr2lnkw_rpow_mul hN1, sr2lnkw_rpow_mul hN1]; push_cast; ring_nf
  have hle : (N : ℝ) ^ ((eR + eJ + eT : ℚ) : ℝ) ≤ (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lnkwKeta L * η : ℚ) : ℝ) :=
    sr2lnkw_rpow_le hN1 (by exact_mod_cast hexp)
  unfold sr2lcPow
  push_cast
  calc ((srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) : ℕ) : ℝ) *
        (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) : ℕ) * nT ≤ (N : ℝ) ^ (eR : ℝ) * (N : ℝ) ^ (eJ : ℝ) *
        (sr2lnkwCk L nc η * (N : ℝ) ^ (eT : ℝ)) := by
        have h1 := sR
        have h2 := sJ
        have h3 : (nT : ℝ) ≤ sr2lnkwCk L nc η * (N : ℝ) ^ (eT : ℝ) := hnT
        exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) hpR) h3 hnT0 (by positivity)
    _ = sr2lnkwCk L nc η * (N : ℝ) ^ ((eR + eJ + eT : ℚ) : ℝ) := by rw [← hpow3]; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hle hCk
      simpa using this

end Cap

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind data as math + RAM halves (`ModSr2LayVisKindProjSplit`)

Kind-agnostic and menu-parametric. `Sr2lcKindData S L` (ModSr2LayCoreDefs) is split at a menu
`menu` and a family map `fam : ℚ → Sr2lcFamMap` into
* `Sr2lvkpMath S L menu fam`: slack multiplier, histogram tiles, and the math `Sr2lcFamOK` of
  every family (the FamOK part);
* `Sr2lvkpRam S L menu fam kη ηmax`: the kind procedures (`Sr2lcKindRam`) and their cost at
  every slack `η ≤ ηmax` (the math half's `ηmax`).

Any kind (visible, projected, fixed, terminal, …) can use the split.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The math half of kind data** at the menu `menu` and family map `fam`: every field of
`Sr2lcKindData` except the arity and the RAM procedures. -/
structure Sr2lvkpMath (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
    (fam : ℚ → Sr2lcFamMap) where
  kη : ℕ
  tiles : ℚ → List (ℚ × ℚ × ℚ)
  tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2
  /-- The largest slack at which the family is checked (`famOK`). -/
  ηmax : ℚ := 1
  ηmax_pos : 0 < ηmax := by norm_num
  famOK : ∀ η : ℚ, 0 < η → η ≤ ηmax → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lcFamOK S L menu N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
        (fam η N es inst π (Sr2lcRd.ofCsr csr))
  tile_at : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
    (tiles η)[(fam η N es inst π rd).si]? = some (fam η N es inst π rd).tile

/-- **The RAM half of kind data** at the menu `menu`, family map `fam`, slack multiplier `kη`
and largest slack `ηmax`: the kind procedures and their cost at every slack `0 < η ≤ ηmax`. -/
structure Sr2lvkpRam (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
    (fam : ℚ → Sr2lcFamMap) (kη : ℕ) (ηmax : ℚ) where
  ram : ∀ η : ℚ, 0 < η → η ≤ ηmax → Sr2lcKindRam S L menu η (fam η)
  cost : ∀ (η : ℚ) (hη : 0 < η) (hηm : η ≤ ηmax), ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w), N0 ≤ N → S.dom (es.map (srExchRate N)) →
    (((fam η N es inst π rd).nd * (fam η N es inst π rd).rad * ((ram η hη hηm).Tpe N es + 1) +
        (ram η hη hηm).Tdm N es + (ram η hη hηm).Tfr N es + (ram η hη hηm).Ted N es +
        (ram η hη hηm).Ttu N es : ℕ) : ℝ) ≤
      sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        kη * η)

/-- **Assembly**: the math and RAM halves at a common menu and family map give kind data. -/
def sr2lvkpKindData {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    {menu : List (List IncFactor × ℕ)} {fam : ℚ → Sr2lcFamMap} (M : Sr2lvkpMath S L menu fam)
    (R : Sr2lvkpRam S L menu fam M.kη M.ηmax) : Sr2lcKindData S L where
  menu := menu
  m := m
  har := har
  kη := M.kη
  tiles := M.tiles
  tiles_pos := M.tiles_pos
  fam := fam
  ηmax := M.ηmax
  ηmax_pos := M.ηmax_pos
  famOK := M.famOK
  tile_at := M.tile_at
  ram := R.ram
  cost := fun η hη hle => R.cost η hη hle

@[simp] theorem sr2lvkpKindData_menu {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ}
    (har : Sr2Arity S m) {menu : List (List IncFactor × ℕ)} {fam : ℚ → Sr2lcFamMap}
    (M : Sr2lvkpMath S L menu fam) (R : Sr2lvkpRam S L menu fam M.kη M.ηmax) :
    (sr2lvkpKindData har M R).menu = menu := rfl

/-- **The visible kind conclusion from the two halves** and the menu restriction. -/
theorem sr2lvkp_data_of_parts {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    {W : Fin L.nb → Sr2VisWord} {menu : List (List IncFactor × ℕ)} {fam : ℚ → Sr2lcFamMap}
    (hmenu : ∀ s ∈ menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f)
    (M : Sr2lvkpMath S L menu fam) (R : Sr2lvkpRam S L menu fam M.kη M.ηmax) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f :=
  ⟨sr2lvkpKindData har M R, hmenu⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: RAM half of the dense visible kind (`ModSr2LayVisKindRamStubs`)

The RAM procedures (`dims`, `pe`, `wFrame`, `wEdges`, `wTups`) of the dense visible family
`sr2lvkdFam S L W` at the menu `sr2lvkdMenu L W`, with the spec-dependent slack multiplier
`sr2lvkdKeta L W`, and their cost. The math half (`Sr2lvkpMath`) is proved separately (ModSr2LayVisKindFam*), then the two are
assembled with `sr2lvkp_data_of_parts`.

Procedure notes for the implementer:
* `pe pre` = `sr2lvePeC nT Bt 1 (range (L.na 0)) id wt T pre` (ModSr2LayVisKindEst) with the
  **dyadic** local factor `T = sr2lvkdTq = Π_j Π_c 2^{−⌊u_{jα}·sigC X₁ X₂ j c⌋}` (per-cell
  crossings `Sr2lvkdGeo.sigC`, `sigC_sum`) and integer `wt = sr2lvkdWq` (`sr2lvkdPw`,
  `sr2lvkdMass`). Every conditional mean is an integer over a power of 2 of size poly(N), so
  `⌊D · mean⌋` is exact in Light words (the earlier rational `θ` needed N^{Θ(log log N)}
  denominators). Do not enumerate the `2^{2Bt}` word pairs: the pair means factor over cells.
  `λ_j(xs)` comes from `hlam : Sr2LamImpl S L m` (exact num/den); plan in
  ModSr2LayVisKindDenseRam.
  One `pe` call is `N^{2k}` pairs × polylog; `nd · rad = 2 · nT · Bt ≈ 2 N^k log N`,
  total `N^{3k}` polylog, and `3k < 1 − 3d < F − d − 1/2` from `Sr2StateInv` (k ≤ w − d,
  w < 1/3, A, B > 3/4).
-/

namespace APSPResearch.Modular.SharedRows

/-- **The slack multiplier of the dense visible kind**, depending on the spec. The tensor length
`sr2lvkdLr = n (1 + η/σ) + O(1)` covers every axis (rates only certified `≥ σ = sr2LSlack`), so
the product price carries `≈ n η Σ_j price_j / σ` extra bits: `kη ≥ (Σ_j |price_j| + 4)/σ`.
The RAM cost `N^{3k}` polylog fits any `kη`. -/
noncomputable def sr2lvkdKeta (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ⌈(∑ j, |(sr2lvkdTy L W j).price| + 4) / (sr2LSlack : ℝ)⌉₊ + 16

set_option linter.unusedVariables false in
def sr2lvkd_ram.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    Nonempty (Sr2lvkpRam S L (sr2lvkdMenu L W) (sr2lvkdFam S L W) (sr2lvkdKeta L W) 1)) :
    Prop := True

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
# Dense visible kind RAM: copying the middle numbers (`ModSr2LayVisKindDenseRamFc`)

Prefix `sr2lvkdfc`. The point procedure of the second `MID` loop: `MID[v·numJ + j] := MT[j]`
(`sr2lvkdfc_hq`, the `hq` of `sr2lnkrfAll_meets` with `m = 1`, `nA = numJ`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[v, j, MT, MID, numJ, x₃, x₄, x₅]`. -/
def sr2lvkdfcBody : Stmt :=
  .store (v 3 +' v 0 *' v 4 +' v 1) (M (v 2 +' v 1)) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
/-- **The point hypothesis of the `MID` copy loop.** -/
theorem sr2lvkdfc_hq {lim : Limits} {P : Program} {q dp : ℕ}
    (hq : P[q]? = some sr2lvkdfcBody)
    {numR numJ MT MID SCR : ℕ} {mt : ℕ → ℤ} {μ0 : ℕ → ℤ} {x3 x4 x5 : ℤ}
    (hmt : ∀ j < numJ, μ0 (MT + j) = mt j) (hmtw : ∀ j < numJ, |mt j| ≤ lim.word)
    (hMTs : MT + numJ ≤ SCR) (hMTo : MT + numJ ≤ MID ∨ MID + numR * numJ ≤ MT)
    (hMIDs : MID + numR * numJ ≤ SCR) (hsp : SCR ≤ lim.space)
    (hsw : (lim.space : ℤ) + 1 ≤ lim.word) :
    ∀ v < numR, ∀ j < numJ, ∀ μ, Sr2lnkrfOut 1 (fun _ => MID) numR numJ SCR μ0 μ →
      Meets lim P q (dp + 2) [(v : ℤ), (j : ℤ), (MT : ℤ), (MID : ℤ), (numJ : ℤ), x3, x4, x5] μ 20
        fun _ μ'' => Sr2lnkrfPt 1 (fun _ => MID) numJ SCR (fun _ _ j => mt j) v j μ μ'' := by
  intro v hv j hj μ hO
  refine Meets.of_body hq ?_
  unfold sr2lvkdfcBody
  have hI : v * numJ + j < numR * numJ := by nlinarith
  have hm : μ (MT + j) = mt j := by
    rw [hO _ (by omega) (fun k hk => by beta_reduce; rcases hMTo with h | h <;> omega)]; exact hmt j hj
  have hm' : μ ((MT : ℤ) + (j : ℤ)).toNat = mt j := by
    rw [show (MT : ℤ) + (j : ℤ) = ((MT + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; exact hm
  have hw := hmtw j hj
  rw [abs_le] at hw
  have hIz : (0 : ℤ) ≤ (v : ℤ) * numJ := by positivity
  have hIz' : (MID : ℤ) + ((v : ℤ) * numJ + j) < lim.space := by
    have : MID + (v * numJ + j) < lim.space := by omega
    exact_mod_cast this
  refine Ends.storeToThen (MID + v * numJ + j) (mt j) ?_
    (by simp [frame, abs_le, Limits.Addr, hm', hm] <;> omega) (by light_time)
  refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time)
  refine ⟨fun k hk => ?_, fun x hx hxo => ?_⟩
  · show Function.update μ (MID + v * numJ + j) _ (MID + v * numJ + j) = _
    rw [Function.update_self]
  · show Function.update μ (MID + v * numJ + j) _ x = _
    rw [Function.update_of_ne (hxo 0 (by norm_num))]

/-- Args `[v, a, T, nA, x₂ … x₅]`: `T[v·nA + a] := a` (with `nV = 1`: the identity table). -/
def sr2lvkdfiBody : Stmt :=
  .store (v 2 +' v 0 *' v 3 +' v 1) (v 1) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
/-- **The point hypothesis of the identity-table loop.** -/
theorem sr2lvkdfi_hq {lim : Limits} {P : Program} {q dp : ℕ}
    (hq : P[q]? = some sr2lvkdfiBody)
    {nV nA T SCR : ℕ} {μ0 : ℕ → ℤ} {x2 x3 x4 x5 : ℤ}
    (hTs : T + nV * nA ≤ SCR) (hsp : SCR ≤ lim.space)
    (hsw : (lim.space : ℤ) + 1 ≤ lim.word) :
    ∀ v < nV, ∀ a < nA, ∀ μ, Sr2lnkrfOut 1 (fun _ => T) nV nA SCR μ0 μ →
      Meets lim P q (dp + 2) [(v : ℤ), (a : ℤ), (T : ℤ), (nA : ℤ), x2, x3, x4, x5] μ 20
        fun _ μ'' => Sr2lnkrfPt 1 (fun _ => T) nA SCR (fun _ _ a => (a : ℤ)) v a μ μ'' := by
  intro v hv a ha μ _
  refine Meets.of_body hq ?_
  unfold sr2lvkdfiBody
  have hI : v * nA + a < nV * nA := by nlinarith
  have hIz : (0 : ℤ) ≤ (v : ℤ) * nA := by positivity
  have hIz' : (T : ℤ) + ((v : ℤ) * nA + a) < lim.space := by
    have : T + (v * nA + a) < lim.space := by omega
    exact_mod_cast this
  refine Ends.storeToThen (T + v * nA + a) (a : ℤ) ?_
    (by simp [frame, abs_le, Limits.Addr] <;> omega) (by light_time)
  refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time)
  refine ⟨fun k hk => ?_, fun x hx hxo => ?_⟩
  · show Function.update μ (T + v * nA + a) _ (T + v * nA + a) = _
    rw [Function.update_self]
  · show Function.update μ (T + v * nA + a) _ x = _
    rw [Function.update_of_ne (hxo 0 (by norm_num))]

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M119
public import Submission.M127
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M136
public import Submission.M137
public import Submission.M138
public import Submission.M142
public import Submission.M145
public meta import Submission.M3
public import Submission.M50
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
# Shared-rows 2.8532298: kind RAM library, the read CSR of a tuple (`ModSr2LayKindRamLibTupsAtE`)

Prefix `sr2lkrt`. Child row `ρ` of tuple `τ` is a copy of the read row `vOf τ ρ` of the instance
CSR: `E_OFF[ρ] = Σ_{ρ' < ρ} rl ρ'` (`rl` the row lengths), the copied words `E_I, E_D`, and the
read preimage `EP[2p] = ` original position, `EP[2p + 1] = 0` (`Sr2lkrtTupE`). Proved: the
`SrListCsr` read fields (`sr2lkrt_e_mem`, `sr2lkrt_e_sound`, `sr2lkrt_e_nodup`,
`sr2lkrt_e_complete`) and the preimage set (`sr2lkrt_e_pre`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Row length of the receiving row of child row `ρ`. -/
def sr2lkrtRl {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (lab : Sr2lvtLab numR numJ nP) (τ ρ : ℕ) : ℕ :=
  csr.eOff ((lab.vOf τ ρ).val + 1) - csr.eOff (lab.vOf τ ρ).val

/-- The read part of a tuple in memory. -/
structure Sr2lkrtTupE {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ0) (lab : Sr2lvtLab numR numJ nP) (τ EO EI ED EP ID : ℕ) : Prop where
  eo : ∀ ρ ≤ lab.cR τ, μ (EO + ρ) = (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ : ℤ)
  row : ∀ ρ < lab.cR τ, ∀ c < sr2lkrtRl csr lab τ ρ,
    μ (EI + (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c)) =
        ((csr.eI (csr.eOff (lab.vOf τ ρ).val + c)).val : ℤ) ∧
      μ (ED + (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c)) =
        ((csr.eD (csr.eOff (lab.vOf τ ρ).val + c)).val : ℤ) ∧
      μ (EP + 2 * (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c)) =
        ((csr.eOff (lab.vOf τ ρ).val + c : ℕ) : ℤ) ∧
      μ (EP + 2 * (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c) + 1) = 0
  id : ∀ p ≤ sr2lkrtPre (sr2lkrtRl csr lab τ) (lab.cR τ), μ (ID + p) = (p : ℤ)

/-- Original position of child position `p`. -/
def sr2lkrtOp (μ : ℕ → ℤ) (EP p : ℕ) : ℕ := (μ (EP + 2 * p)).toNat

theorem sr2lkrt_pre_split (dd : ℕ → ℕ) {n p : ℕ} (hp : p < sr2lkrtPre dd n) :
    ∃ ρ < n, sr2lkrtPre dd ρ ≤ p ∧ p < sr2lkrtPre dd ρ + dd ρ := by
  induction n with
  | zero => simp [sr2lkrtPre] at hp
  | succ n ih =>
    rw [sr2lkrtPre_succ] at hp
    by_cases h : p < sr2lkrtPre dd n
    · obtain ⟨ρ, hρ, a, b⟩ := ih h; exact ⟨ρ, by omega, a, b⟩
    · exact ⟨n, by omega, by omega, hp⟩

@[simp] theorem sr2lkrt_ofCsr_eOff {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) : (Sr2lcRd.ofCsr csr).eOff = csr.eOff := rfl
@[simp] theorem sr2lkrt_ofCsr_eI {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) : (Sr2lcRd.ofCsr csr).eI = csr.eI := rfl
@[simp] theorem sr2lkrt_ofCsr_eD {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) : (Sr2lcRd.ofCsr csr).eD = csr.eD := rfl

theorem sr2lkrt_mem_rows (rd : Sr2lcRd numI w) (v p : ℕ) :
    p ∈ sr2lvtRows rd v ↔ rd.eOff v ≤ p ∧ p < rd.eOff (v + 1) := Finset.mem_Ico

section

variable {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ} {csr : SrListCsr inst μ0}
  {lab : Sr2lvtLab numR numJ nP} {τ EO EI ED EP ID : ℕ}

theorem sr2lkrt_op_eq (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) {ρ c : ℕ}
    (hρ : ρ < lab.cR τ) (hc : c < sr2lkrtRl csr lab τ ρ) :
    sr2lkrtOp μ EP (sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c) = csr.eOff (lab.vOf τ ρ).val + c := by
  unfold sr2lkrtOp; rw [(hE.row ρ hρ c hc).2.2.1, Int.toNat_natCast]

theorem sr2lkrt_e_mem (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) {p : ℕ}
    (hp : p < sr2lkrtPre (sr2lkrtRl csr lab τ) (lab.cR τ)) :
    μ (EI + p) = ((csr.eI (sr2lkrtOp μ EP p)).val : ℤ) ∧
      μ (ED + p) = ((csr.eD (sr2lkrtOp μ EP p)).val : ℤ) := by
  obtain ⟨ρ, hρ, a, b⟩ := sr2lkrt_pre_split _ hp
  obtain ⟨c, rfl⟩ : ∃ c, p = sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c :=
    ⟨p - sr2lkrtPre (sr2lkrtRl csr lab τ) ρ, by omega⟩
  have hc : c < sr2lkrtRl csr lab τ ρ := by omega
  rw [sr2lkrt_op_eq hE hρ hc]
  exact ⟨(hE.row ρ hρ c hc).1, (hE.row ρ hρ c hc).2.1⟩

/-- Child positions of row `ρ`. -/
theorem sr2lkrt_e_row (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) {ρ p : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lkrtPre (sr2lkrtRl csr lab τ) ρ ≤ p)
    (h2 : p < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ + 1)) :
    ∃ c < sr2lkrtRl csr lab τ ρ, p = sr2lkrtPre (sr2lkrtRl csr lab τ) ρ + c ∧
      sr2lkrtOp μ EP p = csr.eOff (lab.vOf τ ρ).val + c := by
  rw [sr2lkrtPre_succ] at h2
  refine ⟨p - sr2lkrtPre (sr2lkrtRl csr lab τ) ρ, by omega, by omega, ?_⟩
  rw [← sr2lkrt_op_eq hE hρ (show p - _ < _ by omega)]
  congr 1; omega


/-- **Soundness** of the copied reads. -/
theorem sr2lkrt_e_sound (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) (ρ : Fin (lab.cR τ))
    {p : ℕ} (h1 : sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val ≤ p)
    (h2 : p < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ.val + 1)) :
    csr.eD (sr2lkrtOp μ EP p) ∈ sr2lvtE (Sr2lcRd.ofCsr csr) lab τ ρ.val (csr.eI (sr2lkrtOp μ EP p)) := by
  obtain ⟨c, hc, -, hop⟩ := sr2lkrt_e_row hE ρ.isLt h1 h2
  rw [hop]
  unfold sr2lkrtRl at hc
  unfold sr2lvtE
  rw [Finset.mem_image]
  exact ⟨_, Finset.mem_filter.2 ⟨(sr2lkrt_mem_rows _ _ _).2 ⟨by simp, by simp; omega⟩, rfl⟩, rfl⟩

/-- **No duplicate** copied reads in a row. -/
theorem sr2lkrt_e_nodup (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) (ρ : Fin (lab.cR τ))
    {p₁ p₂ : ℕ} (a1 : sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val ≤ p₁)
    (b1 : p₁ < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ.val + 1))
    (a2 : sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val ≤ p₂)
    (b2 : p₂ < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ.val + 1))
    (hi : csr.eI (sr2lkrtOp μ EP p₁) = csr.eI (sr2lkrtOp μ EP p₂))
    (hd : csr.eD (sr2lkrtOp μ EP p₁) = csr.eD (sr2lkrtOp μ EP p₂)) : p₁ = p₂ := by
  obtain ⟨c1, hc1, e1, o1⟩ := sr2lkrt_e_row hE ρ.isLt a1 b1
  obtain ⟨c2, hc2, e2, o2⟩ := sr2lkrt_e_row hE ρ.isLt a2 b2
  rw [o1, o2] at hi hd
  unfold sr2lkrtRl at hc1 hc2
  have := csr.he_nodup (lab.vOf τ ρ.val) _ _ (by omega) (by omega) (by omega) (by omega) hi hd
  omega

/-- **Completeness** of the copied reads. -/
theorem sr2lkrt_e_complete (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) (ρ : Fin (lab.cR τ))
    (i : Fin numI) (d : ZMod (2 ^ w)) (hd : d ∈ sr2lvtE (Sr2lcRd.ofCsr csr) lab τ ρ.val i) :
    ∃ p, sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val ≤ p ∧
      p < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ.val + 1) ∧
      csr.eI (sr2lkrtOp μ EP p) = i ∧ csr.eD (sr2lkrtOp μ EP p) = d := by
  unfold sr2lvtE at hd
  rw [Finset.mem_image] at hd
  obtain ⟨q, hq, rfl⟩ := hd
  rw [Finset.mem_filter, sr2lkrt_mem_rows] at hq
  obtain ⟨⟨q1, q2⟩, hqi⟩ := hq
  simp only [sr2lkrt_ofCsr_eOff, sr2lkrt_ofCsr_eI, sr2lkrt_ofCsr_eD] at q1 q2 hqi ⊢
  set c := q - csr.eOff (lab.vOf τ ρ.val).val
  have hc : c < sr2lkrtRl csr lab τ ρ.val := by unfold sr2lkrtRl; omega
  refine ⟨sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val + c, by omega, by rw [sr2lkrtPre_succ]; omega, ?_⟩
  rw [sr2lkrt_op_eq hE ρ.isLt hc, show csr.eOff (lab.vOf τ ρ.val).val + c = q by omega]
  exact ⟨hqi, rfl⟩

/-- **The read preimage** of a child position is its original position. -/
theorem sr2lkrt_e_pre (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID) (ρ : Fin (lab.cR τ))
    {p : ℕ} (h1 : sr2lkrtPre (sr2lkrtRl csr lab τ) ρ.val ≤ p)
    (h2 : p < sr2lkrtPre (sr2lkrtRl csr lab τ) (ρ.val + 1)) :
    sr2lvtEPre (Sr2lcRd.ofCsr csr) lab τ ρ.val (csr.eI (sr2lkrtOp μ EP p))
      (csr.eD (sr2lkrtOp μ EP p)) = {sr2lkrtOp μ EP p} := by
  obtain ⟨c, hc, -, hop⟩ := sr2lkrt_e_row hE ρ.isLt h1 h2
  rw [hop]
  unfold sr2lkrtRl at hc
  ext q
  unfold sr2lvtEPre
  rw [Finset.mem_filter, sr2lkrt_mem_rows, Finset.mem_singleton]
  simp only [sr2lkrt_ofCsr_eOff, sr2lkrt_ofCsr_eI, sr2lkrt_ofCsr_eD]
  constructor
  · rintro ⟨⟨q1, q2⟩, hi, hd⟩
    exact csr.he_nodup (lab.vOf τ ρ.val) _ _ q1 q2 (by omega) (by omega) hi hd
  · rintro rfl; exact ⟨⟨by omega, by omega⟩, rfl, rfl⟩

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
# Shared-rows 2.8532298: kind RAM library, one tuple in memory (`ModSr2LayKindRamLibTupsAt`)

Prefix `sr2lkrt`. **`sr2lkrt_tupAt`**: from the global pass data (`Sr2lkrtGlob`), the read
copy (`Sr2lkrtTupE`), the `T` copy, the local slot offsets and the 16-word header, the tuple `τ`
of `sr2lvtTups` is in memory (`Sr2TupAt`). Header words: `pop, cR, numI, cJ, T, EO, EI, ED, LO,
KEYS + base, ID, EP, GOFF + base, LPG, SIG, nSig` with `base = #{groups below slot SB τ}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Number of groups below global slot `s`. -/
def sr2lkrtCntS (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) (s : ℕ) :
    ℕ := ((sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).filter
      (· < (s : ℤ) * ((2 ^ w : ℕ) : ℤ))).card

section

variable {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
  {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
  {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))}

theorem sr2lkrt_cntS_mono {s s' : ℕ} (h : s ≤ s') :
    sr2lkrtCntS π F ξ lab PL s ≤ sr2lkrtCntS π F ξ lab PL s' := by
  unfold sr2lkrtCntS
  refine card_le_card fun u hu => ?_
  simp only [mem_filter] at hu ⊢
  refine ⟨hu.1, lt_of_lt_of_le hu.2 ?_⟩
  have : (s : ℤ) ≤ s' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem sr2lkrt_cntS_le (s : ℕ) :
    sr2lkrtCntS π F ξ lab PL s ≤ (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card :=
  card_filter_le _ _

/-- Group `g` is in slot `s` iff it lies between the slot offsets. -/
theorem sr2lkrt_grp_in {s g : ℕ} (h1 : sr2lkrtCntS π F ξ lab PL s ≤ g)
    (h2 : g < sr2lkrtCntS π F ξ lab PL (s + 1)) :
    g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card ∧
      (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g ∧
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ) := by
  have hg := lt_of_lt_of_le h2 (sr2lkrt_cntS_le (s + 1))
  refine ⟨hg, ?_, ?_⟩
  · by_contra hc; push_neg at hc
    have := (sr2lkrt_grp_slot hg _).1 hc
    unfold sr2lkrtCntS at h1; omega
  · have := (sr2lkrt_grp_slot hg (((s + 1 : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ))).2 h2
    push_cast at this; exact this

theorem sr2lkrt_grp_in' {s g : ℕ}
    (hg : g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card)
    (h1 : (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g)
    (h2 : sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)) :
    sr2lkrtCntS π F ξ lab PL s ≤ g ∧ g < sr2lkrtCntS π F ξ lab PL (s + 1) := by
  constructor
  · by_contra hc; push_neg at hc
    exact absurd ((sr2lkrt_grp_slot hg _).2 hc) (not_lt.2 h1)
  · unfold sr2lkrtCntS
    rw [← sr2lkrt_grp_slot hg]; push_cast; exact h2

set_option maxHeartbeats 8000000 in
/-- **One tuple in memory.** -/
theorem sr2lkrt_tupAt {μ : ℕ → ℤ} {KEYS GOFF LPG APL LOFFG : ℕ}
    (glob : Sr2lkrtGlob inst π F ξ lab PL μ KEYS GOFF LPG APL LOFFG)
    (hGend : μ (GOFF + (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card) = (PL.length : ℤ))
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab)
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) {τ H T EO EI ED EP ID LO SIG : ℕ}
    (hE : Sr2lkrtTupE μ csr lab τ EO EI ED EP ID)
    (hT : ∀ (i : Fin numI) (j' : Fin (lab.cJ τ)),
      μ (T + i.val * lab.cJ τ + j'.val) = ((inst.T i (lab.jOf τ j'.val)).val : ℤ))
    (hLO : ∀ idx ≤ lab.cR τ * lab.cJ τ, μ (LO + idx) =
      ((sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + idx) -
        sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) : ℕ) : ℤ))
    (hSIG : ∀ q (hq : q < (lab.sig τ).length), μ (SIG + q) = ((lab.sig τ)[q] : ℤ))
    (hH : μ H = (lab.pop τ : ℤ) ∧ μ (H + 1) = (lab.cR τ : ℤ) ∧ μ (H + 2) = (numI : ℤ) ∧
      μ (H + 3) = (lab.cJ τ : ℤ) ∧ μ (H + 4) = (T : ℤ) ∧ μ (H + 5) = (EO : ℤ) ∧
      μ (H + 6) = (EI : ℤ) ∧ μ (H + 7) = (ED : ℤ) ∧ μ (H + 8) = (LO : ℤ) ∧
      μ (H + 9) = ((KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) : ℕ) : ℤ) ∧
      μ (H + 10) = (ID : ℤ) ∧ μ (H + 11) = (EP : ℤ) ∧
      μ (H + 12) = ((GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) : ℕ) : ℤ) ∧
      μ (H + 13) = (LPG : ℤ) ∧ μ (H + 14) = (SIG : ℤ) ∧
      μ (H + 15) = ((lab.sig τ).length : ℤ)) :
    Sr2TupAt μ H (sr2lvtTup inst π F (Sr2lcRd.ofCsr csr) ξ lab τ) := by
  have hbase_le : ∀ idx, sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) ≤ sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + idx) := fun idx =>
    sr2lkrt_cntS_mono (by omega)
  -- the local slot `idx = ρ·cJ + j'` is the global slot `Sl τ ρ j'`
  have hsl : ∀ ρ j', sr2lkrtSB lab τ + (ρ * lab.cJ τ + j') = sr2lkrtSl lab τ ρ j' := by
    intro ρ j'; unfold sr2lkrtSl; ring
  -- local position `p` of slot `(ρ, j')` ↦ group `sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p`
  have hloc : ∀ (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (p : ℕ),
      sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val)) - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) ≤ p →
      p < sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val + 1)) - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) →
      sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card ∧
      (sr2lkrtSl lab τ ρ j' : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤
        sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) ∧
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) <
        ((sr2lkrtSl lab τ ρ j' : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ) := by
    intro ρ j' p h1 h2
    have b1 := hbase_le (ρ.val * lab.cJ τ + j'.val)
    have b2 := hbase_le (ρ.val * lab.cJ τ + j'.val + 1)
    rw [hsl] at b1 h1
    rw [show sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val + 1) = sr2lkrtSl lab τ ρ j' + 1 by
      rw [← hsl]; ring] at b2 h2
    exact sr2lkrt_grp_in (by omega) (by omega)
  have hkey : ∀ g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card, ∀ s : ℕ, (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g →
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ) →
      μ (KEYS + g) = sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g -
        (s : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
    intro g hg s h1 h2
    rw [glob.keys g hg, sr2lkrt_zl_emod h1 h2]
  -- the child CSR
  let csr' : SrListCsr (sr2lvtInst inst π F (Sr2lcRd.ofCsr csr) ξ lab τ) μ :=
    { T_TAB := T, E_OFF := EO, E_I := EI, E_D := ED, L_OFF := LO, L_VAL := KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ)
      eOff := sr2lkrtPre (sr2lkrtRl csr lab τ)
      eI := fun p => csr.eI (sr2lkrtOp μ EP p)
      eD := fun p => csr.eD (sr2lkrtOp μ EP p)
      lOff := fun idx => sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + idx) - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ)
      hT := fun i j' => hT i j'
      heOff_zero := by simp [sr2lkrtPre]
      heOff_mono := fun v _ => sr2lkrtPre_mono _ (by omega)
      heOff_mem := hE.eo
      he_mem := fun p hp => sr2lkrt_e_mem hE hp
      he_sound := fun v p h1 h2 => sr2lkrt_e_sound hE v h1 h2
      he_nodup := fun v p₁ p₂ a1 b1 a2 b2 hi hd => sr2lkrt_e_nodup hE v a1 b1 a2 b2 hi hd
      he_complete := fun v i d hd => sr2lkrt_e_complete hE v i d hd
      hlOff_zero := by
        show sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + 0) - _ = 0
        rw [Nat.add_zero, Nat.sub_self]
      hlOff_mono := fun idx _ => Nat.sub_le_sub_right (sr2lkrt_cntS_mono (by omega)) _
      hlOff_mem := hLO
      hl_len := by
        intro ρ j'
        show (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val + 1)) - _) -
          (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val)) - _) ≤ 2 ^ w
        have b1 := hbase_le (ρ.val * lab.cJ τ + j'.val)
        have := sr2lkrt_slot_card (w := w) (sr2lkrtZs π F ξ lab PL) PL.length (sr2lkrtSl lab τ ρ j')
        rw [show sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val + 1) = sr2lkrtSl lab τ ρ j' + 1 by
          rw [← hsl]; ring, show sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val) =
          sr2lkrtSl lab τ ρ j' by rw [← hsl]]
        rw [hsl] at b1
        have e : sr2lkrtCntS π F ξ lab PL (sr2lkrtSl lab τ ρ j' + 1) = ((sr2lkrtD (sr2lkrtZs π F ξ lab PL)
            PL.length).filter (· < ((sr2lkrtSl lab τ ρ j' : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ))).card := by
          simp only [sr2lkrtCntS]; push_cast; rfl
        have e' : sr2lkrtCntS π F ξ lab PL (sr2lkrtSl lab τ ρ j') = ((sr2lkrtD (sr2lkrtZs π F ξ lab PL)
            PL.length).filter (· < (sr2lkrtSl lab τ ρ j' : ℤ) * ((2 ^ w : ℕ) : ℤ))).card := rfl
        omega
      hl_sorted := by
        intro ρ j' p₁ p₂ a b c
        obtain ⟨g1, l1, u1⟩ := hloc ρ j' p₁ a (by omega)
        obtain ⟨g2, l2, u2⟩ := hloc ρ j' p₂ (by omega) c
        show μ (KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p₁) < μ (KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p₂)
        rw [add_assoc, add_assoc, hkey _ g1 _ l1 u1, hkey _ g2 _ l2 u2]
        have := sr2lkrt_zl_lt (z := sr2lkrtZs π F ξ lab PL) (m := PL.length)
          (show sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p₁ < sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p₂ by omega) g2
        linarith
      hl_mem_iff := by
        intro ρ j' l
        show l ∈ sr2lvtL inst π F ξ lab τ ρ.val j'.val ↔ _
        rw [sr2lkrt_L_mem_iff hlab glob.set ρ.isLt j'.isLt l]
        have b1 := hbase_le (ρ.val * lab.cJ τ + j'.val)
        constructor
        · rintro ⟨g, hg, hzg⟩
          have hlv := sr2lkrt_val_lt l
          have h1 : (sr2lkrtSl lab τ ρ j' : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤
              sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g := by
            rw [hzg]; linarith [Int.natCast_nonneg l.val]
          have h2 : sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g <
              ((sr2lkrtSl lab τ ρ j' : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ) := by
            rw [hzg]; linarith
          obtain ⟨c1, c2⟩ := sr2lkrt_grp_in' hg h1 h2
          rw [← hsl] at c1 c2
          refine ⟨g - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ), by omega, by
            rw [show sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val + 1) =
              sr2lkrtSB lab τ + (ρ.val * lab.cJ τ + j'.val) + 1 by ring]; omega, ?_⟩
          show μ (KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + (g - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ))) = _
          rw [show KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + (g - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ)) = KEYS + g by omega, hkey g hg _ h1 h2, hzg]; ring
        · rintro ⟨p, a, b, hp⟩
          obtain ⟨g1, l1, u1⟩ := hloc ρ j' p a b
          refine ⟨sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p, g1, ?_⟩
          have := hkey _ g1 _ l1 u1
          change μ (KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) = _ at hp
          rw [add_assoc] at hp
          linarith }
  refine ⟨csr', ID, EP, GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ), LPG, SIG, fun p => p,
    fun p => (μ (GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p)).toNat, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1,
    hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hSIG,
    fun p hp => hE.id p hp, ?_, ?_, ?_⟩
  · -- read preimages
    intro ρ p h1 h2
    refine ⟨by simp, [(sr2lkrtOp μ EP p, 0)], List.nodup_singleton _, ?_, by simp, ?_⟩
    · show _ = (sr2lvtEPre (Sr2lcRd.ofCsr csr) lab τ ρ.val (csr.eI (sr2lkrtOp μ EP p))
        (csr.eD (sr2lkrtOp μ EP p))).image fun p => (p, 0)
      rw [sr2lkrt_e_pre hE ρ h1 h2]; simp
    · intro q hq r hr
      simp only [List.length_map, List.length_singleton] at hq
      obtain rfl : q = 0 := by omega
      obtain ⟨c, hc, rfl, hop⟩ := sr2lkrt_e_row hE ρ.isLt h1 h2
      simp only [List.map_cons, List.map_nil, List.getElem_cons_zero, List.length_cons,
        List.length_nil] at hr ⊢
      have hr' := (hE.row ρ.val ρ.isLt c hc)
      interval_cases r
      · simp only [add_zero, List.getElem_cons_zero]
        rw [hop, hr'.2.2.1]
      · simp only [add_zero, List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_zero]
        exact hr'.2.2.2
  · -- donor offsets
    intro p hp
    have hp' : sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p ≤ (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card := by
      have := hbase_le (lab.cR τ * lab.cJ τ)
      have h3 : p ≤ sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ + lab.cR τ * lab.cJ τ) - sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) := hp
      have := sr2lkrt_cntS_le (π := π) (F := F) (ξ := ξ) (lab := lab) (PL := PL)
        (sr2lkrtSB lab τ + lab.cR τ * lab.cJ τ)
      omega
    have h0 : 0 ≤ μ (GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) := by
      rcases Nat.lt_or_eq_of_le hp' with h | h
      · rw [add_assoc, (glob.goff _ h).1]; exact Int.natCast_nonneg _
      · rw [add_assoc, h, hGend]; exact Int.natCast_nonneg _
    exact (Int.toNat_of_nonneg h0).symm
  · -- donor preimages
    intro ρ j' p a b
    obtain ⟨g1, l1, u1⟩ := hloc ρ j' p a b
    obtain ⟨gl, gu⟩ := glob.goff _ g1
    obtain ⟨l, lst, hl, hnd, hset, hlen, hseg, hrpb⟩ :=
      sr2lkrt_lp_group glob hlab hrp ρ.isLt j'.isLt g1 l1 u1
    have e1 : (μ (GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p)).toNat = sr2lkrtLtCnt (sr2lkrtZs π F ξ lab PL) PL.length
        (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p)) := by
      rw [show GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p = GOFF + (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) by ring, gl, Int.toNat_natCast]
    have e2 : (μ (GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + (p + 1))).toNat = sr2lkrtLeCnt (sr2lkrtZs π F ξ lab PL)
        PL.length (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p)) := by
      rw [show GOFF + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + (p + 1) = GOFF + (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) + 1 by ring, gu, Int.toNat_natCast]
    refine ⟨by beta_reduce; rw [e1, e2]; exact sr2lkrt_ltcnt_le _ _ _, l, lst, ?_, hnd, hset, ?_, ?_, ?_⟩
    · show μ (KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) = _
      rw [show KEYS + sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p = KEYS + (sr2lkrtCntS π F ξ lab PL (sr2lkrtSB lab τ) + p) by ring]; exact hl
    · beta_reduce; rw [e1, e2, hlen]
    · beta_reduce; rw [e1]; exact hseg
    · intro q hq g' hg'
      obtain ⟨i', e, x, hx, hxg⟩ := hg'
      have hx0 : x.2 = 0 := by
        simp only [sr2lvtTup, mem_image] at hx
        obtain ⟨p', -, rfl⟩ := hx; rfl
      rw [← hxg, hx0]
      obtain ⟨a', hq2, hra, hμa⟩ := hrpb q hq
      rw [hq2, add_zero, hμa]
      simp [sr2lvtTup, hra]

end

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
# Nested kind RAM, wTups: groups of sorted records by slot (`ModSr2LayNestedKindRamTuGrp`)

Prefix `sr2lnkrtTu`. Pure facts, generic over the record type.
A record list `R : List α` with a key `f : α → ℕ` of the form `slot · M + c` (`c < M`) is sorted
(`Sr2lkrtMono`). Its groups are the distinct keys `sr2lkrtZl z m g`, and `sr2lnkrtTuCnt z m M s`
counts the groups below slot `s`.
* `sr2lnkrtTu_grp_in(')`: group `g` lies in slot range `[a, b)` iff `cnt a ≤ g < cnt b`.
* `sr2lnkrtTu_st`: the records of group `g` are the indices `[LtCnt, LeCnt)`, and that range is
  nonempty.
* `sr2lnkrtTu_idx_of`: a record with key `Zl g` has its index in that range.
* `sr2lnkrtTu_dm`: decoding `s · M + c` with `c < M`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Keys of a record list. -/
def sr2lnkrtTuZs {α : Type*} (f : α → ℕ) (R : List α) (j : ℕ) : ℤ := (((R.map f).getD j 0 : ℕ) : ℤ)

theorem sr2lnkrtTu_zs_get {α : Type*} {f : α → ℕ} {R : List α} {j : ℕ} (hj : j < R.length) :
    sr2lnkrtTuZs f R j = (f R[j] : ℤ) := by
  simp [sr2lnkrtTuZs, List.getD_eq_getElem?_getD, hj]

/-- Groups below slot `s` (keys below `s · M`). -/
def sr2lnkrtTuCnt (z : ℕ → ℤ) (m M s : ℕ) : ℕ :=
  ((sr2lkrtD z m).filter (· < (s : ℤ) * (M : ℤ))).card

section

variable {z : ℕ → ℤ} {m M : ℕ}

theorem sr2lnkrtTu_cnt_mono {s s' : ℕ} (h : s ≤ s') :
    sr2lnkrtTuCnt z m M s ≤ sr2lnkrtTuCnt z m M s' := by
  unfold sr2lnkrtTuCnt
  refine card_le_card fun u hu => ?_
  simp only [mem_filter] at hu ⊢
  refine ⟨hu.1, lt_of_lt_of_le hu.2 ?_⟩
  have : (s : ℤ) ≤ s' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem sr2lnkrtTu_cnt_le (s : ℕ) : sr2lnkrtTuCnt z m M s ≤ (sr2lkrtD z m).card :=
  card_filter_le _ _

theorem sr2lnkrtTu_grp_slot {g : ℕ} (hg : g < (sr2lkrtD z m).card) (t : ℤ) :
    sr2lkrtZl z m g < t ↔ g < ((sr2lkrtD z m).filter (· < t)).card := by
  rw [sr2lkrt_D_filter_card]
  exact sr2lkrt_lt_iff_cnt sr2lkrt_zl_mono t hg

/-- Group `g` lies in slots `[a, b)` iff it is between the counts. -/
theorem sr2lnkrtTu_grp_in {a b g : ℕ} (h1 : sr2lnkrtTuCnt z m M a ≤ g)
    (h2 : g < sr2lnkrtTuCnt z m M b) :
    g < (sr2lkrtD z m).card ∧ (a : ℤ) * (M : ℤ) ≤ sr2lkrtZl z m g ∧
      sr2lkrtZl z m g < (b : ℤ) * (M : ℤ) := by
  have hg := lt_of_lt_of_le h2 (sr2lnkrtTu_cnt_le b)
  refine ⟨hg, ?_, (sr2lnkrtTu_grp_slot hg _).2 h2⟩
  by_contra hc; push Not at hc
  have := (sr2lnkrtTu_grp_slot hg _).1 hc
  unfold sr2lnkrtTuCnt at h1; omega

theorem sr2lnkrtTu_grp_in' {a b g : ℕ} (hg : g < (sr2lkrtD z m).card)
    (h1 : (a : ℤ) * (M : ℤ) ≤ sr2lkrtZl z m g) (h2 : sr2lkrtZl z m g < (b : ℤ) * (M : ℤ)) :
    sr2lnkrtTuCnt z m M a ≤ g ∧ g < sr2lnkrtTuCnt z m M b := by
  constructor
  · by_contra hc; push Not at hc
    exact absurd ((sr2lnkrtTu_grp_slot hg _).2 hc) (not_lt.2 h1)
  · exact (sr2lnkrtTu_grp_slot hg _).1 h2

/-- **The records of a group**: `[LtCnt, LeCnt)` is nonempty and all its keys are `Zl g`. -/
theorem sr2lnkrtTu_st (hz : Sr2lkrtMono z m) {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    sr2lkrtLtCnt z m (sr2lkrtZl z m g) < sr2lkrtLeCnt z m (sr2lkrtZl z m g) ∧
      sr2lkrtLeCnt z m (sr2lkrtZl z m g) ≤ m ∧
      ∀ j, sr2lkrtLtCnt z m (sr2lkrtZl z m g) ≤ j → j < sr2lkrtLeCnt z m (sr2lkrtZl z m g) →
        z j = sr2lkrtZl z m g := by
  set u := sr2lkrtZl z m g
  have hLm : sr2lkrtLeCnt z m u ≤ m := sr2lkrt_lecnt_le z m u
  obtain ⟨j0, hj0, e0⟩ := sr2lkrt_mem_D.1 (sr2lkrt_zl_mem hg)
  have a1 : j0 < sr2lkrtLeCnt z m u := (sr2lkrt_le_iff_cnt hz u hj0).1 e0.le
  have a2 : ¬ j0 < sr2lkrtLtCnt z m u := fun h => absurd ((sr2lkrt_lt_iff_cnt hz u hj0).2 h) (by omega)
  refine ⟨by omega, hLm, fun j h1 h2 => ?_⟩
  have hj : j < m := by omega
  have b1 := (sr2lkrt_le_iff_cnt hz u hj).2 h2
  have b2 : ¬ z j < u := fun h => absurd ((sr2lkrt_lt_iff_cnt hz u hj).1 h) (by omega)
  omega

/-- A record whose key is `Zl g` lies in the range of group `g`. -/
theorem sr2lnkrtTu_idx_of (hz : Sr2lkrtMono z m) {g j : ℕ} (hj : j < m)
    (h : z j = sr2lkrtZl z m g) :
    sr2lkrtLtCnt z m (sr2lkrtZl z m g) ≤ j ∧ j < sr2lkrtLeCnt z m (sr2lkrtZl z m g) := by
  constructor
  · by_contra hc; push Not at hc
    have := (sr2lkrt_lt_iff_cnt hz _ hj).2 hc; omega
  · exact (sr2lkrt_le_iff_cnt hz _ hj).1 h.le

end

/-- Decoding `s · M + c` with `c < M`. -/
theorem sr2lnkrtTu_dm {M s s' c c' : ℕ} (hc : c < M) (hc' : c' < M)
    (h : s * M + c = s' * M + c') : s = s' ∧ c = c' := by
  have hM : 0 < M := by omega
  have e1 : (s * M + c) / M = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hc, Nat.zero_add]
  have e2 : (s' * M + c') / M = s' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hc', Nat.zero_add]
  have hs : s = s' := by rw [← e1, ← e2, h]
  subst hs; exact ⟨rfl, by omega⟩

/-- A key `s · M + c` (`c < M`) in `[a · M, b · M)` has its slot in `[a, b)`. -/
theorem sr2lnkrtTu_slot_rng {M s c a b : ℕ} (hc : c < M) (h1 : a * M ≤ s * M + c)
    (h2 : s * M + c < b * M) : a ≤ s ∧ s < b := by
  have hM : 0 < M := by omega
  constructor
  · by_contra hh; push Not at hh
    have : (s + 1) * M ≤ a * M := Nat.mul_le_mul_right _ hh
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · by_contra hh; push Not at hh
    have : b * M ≤ s * M := Nat.mul_le_mul_right _ hh
    omega

/-- At most `M` groups in one slot. -/
theorem sr2lnkrtTu_slot_card (z : ℕ → ℤ) (m M s : ℕ) :
    sr2lnkrtTuCnt z m M (s + 1) - sr2lnkrtTuCnt z m M s ≤ M := by
  unfold sr2lnkrtTuCnt
  set D := sr2lkrtD z m
  set a : ℤ := (s : ℤ) * (M : ℤ)
  set b : ℤ := ((s + 1 : ℕ) : ℤ) * (M : ℤ)
  have hab : b = a + (M : ℤ) := by simp only [a, b]; push_cast; ring
  have hsplit : D.filter (· < b) ⊆ D.filter (· < a) ∪ (D.filter (· < b)).filter (a ≤ ·) := by
    intro u hu; simp only [mem_union, mem_filter] at hu ⊢
    by_cases h : u < a
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr ⟨hu, by omega⟩
  have hc := (card_le_card hsplit).trans (card_union_le _ _)
  have hsub : (D.filter (· < b)).filter (a ≤ ·) ⊆ Ico a b := by
    intro u hu; simp only [mem_filter, mem_Ico] at hu ⊢; exact ⟨hu.2, hu.1.2⟩
  have h2 := card_le_card hsub
  rw [Int.card_Ico, show b - a = (M : ℤ) by rw [hab]; ring, Int.toNat_natCast] at h2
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
# Nested kind RAM, wTups: the group pass in key form (`ModSr2LayNestedKindRamTuGp`)

Prefix `sr2lnkrtTu`. **`sr2lnkrtTu_gp_groups`** restates the generic
group pass `sr2lkrtGp_meets`, whose groups are defined by a change of `(sl, kk)`, in terms of the
combined key `z i = sl i · M + kk i` (with `kk < M`). Group `g` has
* `KEYS[g] = Zl g mod M`;
* `GOFF[g] = #{z < Zl g}` and `GOFF[g + 1] = #{z ≤ Zl g}`.

The group count is `#distinct z`. These are the `keys`/`goff`/`epo` fields of `Sr2lnkrtTuLIn` and
`Sr2lnkrtTuEIn`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTu_gp_groups {m M : ℕ} {sl kk : ℕ → ℕ} {z : ℕ → ℤ}
    (hM : ∀ i < m, kk i < M) (hzf : ∀ i < m, z i = ((sl i * M + kk i : ℕ) : ℤ))
    (hz : Sr2lkrtMono z m) {μ : ℕ → ℤ} {KEYS GOFF : ℕ}
    (hK : ∀ i < m, sr2lkrtSt sl kk i →
      μ (KEYS + sr2lkrtGc sl kk i) = (kk i : ℤ) ∧ μ (GOFF + sr2lkrtGc sl kk i) = (i : ℤ))
    (hGm : μ (GOFF + sr2lkrtGc sl kk m) = (m : ℤ)) :
    sr2lkrtGc sl kk m = (sr2lkrtD z m).card ∧
      ∀ g < (sr2lkrtD z m).card, μ (KEYS + g) = sr2lkrtZl z m g % (M : ℤ) ∧
        μ (GOFF + g) = (sr2lkrtLtCnt z m (sr2lkrtZl z m g) : ℤ) ∧
        μ (GOFF + g + 1) = (sr2lkrtLeCnt z m (sr2lkrtZl z m g) : ℤ) := by
  have hst : ∀ i < m, sr2lkrtSt sl kk i ↔ (i = 0 ∨ z (i - 1) ≠ z i) := by
    intro i hi
    unfold sr2lkrtSt
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have hi' : i - 1 < m := by omega
      rw [hzf _ hi', hzf _ hi]
      have e : ((sl (i - 1) * M + kk (i - 1) : ℕ) : ℤ) = ((sl i * M + kk i : ℕ) : ℤ) ↔
          sl (i - 1) = sl i ∧ kk (i - 1) = kk i := by
        rw [Nat.cast_inj]
        constructor
        · exact sr2lnkrtTu_dm (hM _ hi') (hM _ hi)
        · rintro ⟨a, b⟩; rw [a, b]
      simp only [ne_eq, e, not_and_or]
  obtain ⟨hc, hg⟩ := sr2lkrt_groups hz (sr2lkrtSt sl kk) hst (fun i => (kk i : ℤ))
    (fun g => μ (KEYS + g)) (fun g => μ (GOFF + g)) hK hGm
  refine ⟨hc, fun g hgl => ?_⟩
  obtain ⟨⟨i, hi, hzi, hk⟩, h1, h2⟩ := hg g hgl
  refine ⟨?_, h1, by rw [add_assoc]; exact h2⟩
  beta_reduce at hk
  rw [hk, ← hzi, hzf i hi]
  push_cast
  rw [add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hM i hi)]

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
# Nested kind RAM, wTups: generic glue for the sort and the group pass (`ModSr2LayNestedKindRamTuGl`)

Prefix `sr2lnkrtTu`. Generic over the record type.

* **`sr2lnkrtTu_st_iff`**: the group pass's start predicate is a change of the combined key
  `z i = sl i · M + kk i` (`kk < M`).
* **`sr2lnkrtTu_pre_gh`**: the prefix sums of the pass's slot counts `CNT[r] = Gh r` are the
  group counts below a slot, `sr2lnkrtTuCnt z m M s`.
* **`sr2lnkrtTu_sort`**: after `sr2lkrtSort_meets` on rows `ER0.map row`, the sorted rows are
  `ER.map row` for a permutation `ER` of `ER0`, and the combined keys are monotone.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {m M : ℕ} {sl kk : ℕ → ℕ} {z : ℕ → ℤ}

theorem sr2lnkrtTu_st_iff (hM : ∀ i < m, kk i < M) (hzf : ∀ i < m, z i = ((sl i * M + kk i : ℕ) : ℤ))
    {i : ℕ} (hi : i < m) : sr2lkrtSt sl kk i ↔ (i = 0 ∨ z (i - 1) ≠ z i) := by
  unfold sr2lkrtSt
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · have hi' : i - 1 < m := by omega
    rw [hzf _ hi', hzf _ hi]
    have e : ((sl (i - 1) * M + kk (i - 1) : ℕ) : ℤ) = ((sl i * M + kk i : ℕ) : ℤ) ↔
        sl (i - 1) = sl i ∧ kk (i - 1) = kk i := by
      rw [Nat.cast_inj]
      constructor
      · exact sr2lnkrtTu_dm (hM _ hi') (hM _ hi)
      · rintro ⟨a, b⟩; rw [a, b]
    simp only [ne_eq, e, not_and_or]

/-- Slot counts of the pass are the distinct keys of the slot. -/
theorem sr2lnkrtTu_gh_eq (hM : ∀ i < m, kk i < M) (hzf : ∀ i < m, z i = ((sl i * M + kk i : ℕ) : ℤ))
    (hz : Sr2lkrtMono z m) (r : ℕ) :
    sr2lkrtGh sl kk r m = ((sr2lkrtD z m).filter fun u =>
      (r : ℤ) * (M : ℤ) ≤ u ∧ u < ((r : ℤ) + 1) * (M : ℤ)).card := by
  rw [← sr2lkrt_start_card hz _ (fun i hi => sr2lnkrtTu_st_iff hM hzf hi)]
  unfold sr2lkrtGh sr2lkrtCnt
  congr 1
  refine filter_congr fun i hi => ?_
  rw [mem_range] at hi
  rw [hzf i hi]
  have hMp : (0 : ℤ) < (M : ℤ) := by have := hM i hi; exact_mod_cast (show 0 < M by omega)
  push_cast
  rw [sr2lkrt_slot_bounds hMp ⟨by positivity, by exact_mod_cast hM i hi⟩]

/-- **Prefix sums of the slot counts** are the group counts below a slot. -/
theorem sr2lnkrtTu_pre_gh (hM : ∀ i < m, kk i < M)
    (hzf : ∀ i < m, z i = ((sl i * M + kk i : ℕ) : ℤ)) (hz : Sr2lkrtMono z m) (s : ℕ) :
    sr2lkrtPre (fun r => sr2lkrtGh sl kk r m) s = sr2lnkrtTuCnt z m M s := by
  induction s with
  | zero =>
    simp only [sr2lkrtPre, Finset.range_zero, Finset.sum_empty, sr2lnkrtTuCnt, Nat.cast_zero,
      zero_mul]
    symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu
    obtain ⟨j, hj, rfl⟩ := sr2lkrt_mem_D.1 hu
    rw [hzf j hj]; exact not_lt.2 (by positivity)
  | succ s ih =>
    rw [sr2lkrtPre_succ, ih, sr2lnkrtTu_gh_eq hM hzf hz s]
    unfold sr2lnkrtTuCnt
    set D := sr2lkrtD z m
    have hW : (0 : ℤ) ≤ (M : ℤ) := by positivity
    rw [← card_filter_add_card_filter_not
      (s := D.filter (· < ((s + 1 : ℕ) : ℤ) * (M : ℤ))) (fun u => u < (s : ℤ) * (M : ℤ)),
      filter_filter, filter_filter]
    congr 2
    · refine filter_congr fun u _ => ?_
      push_cast
      constructor
      · intro h; exact ⟨lt_of_lt_of_le h (by nlinarith), h⟩
      · exact fun h => h.2
    · refine filter_congr fun u _ => ?_
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, not_lt.2 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨not_lt.1 h2, h1⟩

end Gen

/-! ## The sort -/

/-- **Sorted records.** Rows `row e = [sl e, 0, 0, kk e] ++ tail e` with `0 ≤ kk e < M`. The
sorted rows are the rows of a permutation `ER` of `ER0`, and the combined key
`sl · M + kk` is monotone along `ER`. -/
theorem sr2lnkrtTu_sort {α : Type*} (sl kk : α → ℕ) (tl : α → List ℤ) (M : ℕ)
    (ER0 : List α) (hk : ∀ e ∈ ER0, kk e < M) :
    ∃ ER : List α,
      APSPResearch.Frontier.h2Q3NSorted (ER0.map fun e => [(sl e : ℤ), 0, 0, (kk e : ℤ)] ++ tl e) =
        ER.map (fun e => [(sl e : ℤ), 0, 0, (kk e : ℤ)] ++ tl e) ∧
      ER.Perm ER0 ∧
      ∀ i j (hij : i ≤ j) (hj : j < ER.length),
        ((sl (ER[i]'(by omega)) * M + kk (ER[i]'(by omega)) : ℕ) : ℤ) ≤
          ((sl ER[j] * M + kk ER[j] : ℕ) : ℤ) := by
  set row := fun e : α => [(sl e : ℤ), 0, 0, (kk e : ℤ)] ++ tl e
  let r' : α → α → Prop := fun a b => row a ≤ row b
  have : DecidableRel r' := fun a b => inferInstanceAs (Decidable (row a ≤ row b))
  set ER := ER0.insertionSort r' with hER
  have hmap : ER.map row = APSPResearch.Frontier.h2Q3NSorted (ER0.map row) :=
    List.map_insertionSort r' (fun a b : List ℤ => a ≤ b) row _ fun _ _ _ _ => Iff.rfl
  have hperm : ER.Perm ER0 := List.perm_insertionSort r' _
  refine ⟨ER, hmap.symm, hperm, fun i j hij hj => ?_⟩
  have hkE : ∀ e ∈ ER, kk e < M := fun e he => hk e (hperm.mem_iff.1 he)
  have hpw : (ER.map row).Pairwise (· ≤ ·) := by
    rw [hmap]; exact List.pairwise_insertionSort _ _
  have hi : i < ER.length := by omega
  have hle : row ER[i] ≤ row ER[j] := by
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have := List.pairwise_iff_getElem.1 hpw i j (by simp; omega) (by simpa using hj) hlt
      simpa only [List.getElem_map] using this
    · exact le_rfl
  have a1 := hkE _ (List.getElem_mem hi)
  have a2 := hkE _ (List.getElem_mem hj)
  have := sr2lkrt_z_mono_of_le (W := (M : ℤ)) ⟨by positivity, by exact_mod_cast a1⟩
    ⟨by positivity, by exact_mod_cast a2⟩ hle
  simp only [sr2lkrtZ, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ] at this
  push_cast
  linarith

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
# Nested kind RAM, wTups: the child reads of a multi-receiver tuple (`ModSr2LayNestedKindRamTuAtE`)

Prefix `sr2lnkrtTu`. This file is generic over `Sr2ltmLab`.

**E records** `(s, i, k, p, g)`: global row slot `s = RB + ρ`, read class `i = eI p`, shifted key
`k = (eD p + shR τ ρ g).val`, read position `p` and label `g`. Their sort key is
`s · (numI·W) + (i·W + k)`. The records are sorted and grouped by `(s, i, k)`. A group is one
child read `(ρ, i, k)`, and its records give that read's preimages `(p, g)`.

`Sr2lnkrtTuEIn` is the memory after the pass, at the global arrays:
* `EO`: the per-tuple row offsets;
* `EIg`, `EDg`: the class and key of each group's first record;
* `EPO`: the group starts (`GOFF`);
* `EP`: `(p, g)` per record, 2 words each.

The tuple's pointers are `EIg + h0`, `EDg + h0` and `EPO + h0`, with `h0 = cnt RB`. The lemmas here
give the E fields of the child `SrListCsr` and the `EP` part of `Sr2TupAt`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- Sort key of an E record `(s, i, k, p, g)`. -/
def sr2lnkrtTuFE (numI w : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  e.1 * (numI * 2 ^ w) + (e.2.1 * 2 ^ w + e.2.2.1)

/-- Keys of the E records. -/
abbrev sr2lnkrtTuZE (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ → ℤ :=
  sr2lnkrtTuZs (sr2lnkrtTuFE numI w) ER

/-- Groups below global row `s`. -/
abbrev sr2lnkrtTuCE (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (s : ℕ) : ℕ :=
  sr2lnkrtTuCnt (sr2lnkrtTuZE numI w ER) ER.length (numI * 2 ^ w) s

/-- Number of groups. -/
abbrev sr2lnkrtTuGE (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  (sr2lkrtD (sr2lnkrtTuZE numI w ER) ER.length).card

/-- Index of the first record of group `g`. -/
abbrev sr2lnkrtTuStE (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (g : ℕ) : ℕ :=
  sr2lkrtLtCnt (sr2lnkrtTuZE numI w ER) ER.length
    (sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length g)

/-- End index (exclusive) of group `g`. -/
abbrev sr2lnkrtTuEnE (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (g : ℕ) : ℕ :=
  sr2lkrtLeCnt (sr2lnkrtTuZE numI w ER) ER.length
    (sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length g)

/-- **The E part of a tuple in memory** (tuple `τ`, global row base `RB`). -/
structure Sr2lnkrtTuEIn (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (τ RB : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (μ : ℕ → ℤ)
    (EO EIg EDg EPO EP : ℕ) : Prop where
  nodup : ER.Nodup
  bnd : ∀ e ∈ ER, e.2.1 < numI ∧ e.2.2.1 < 2 ^ w
  sound : ∀ e ∈ ER, ∀ ρ < lab.cR τ, e.1 = RB + ρ →
    (e.2.2.2.1, e.2.2.2.2) ∈ sr2ltmRL rd lab τ ρ ∧ e.2.1 = (rd.eI e.2.2.2.1).val ∧
      e.2.2.1 = (rd.eD e.2.2.2.1 + sr2ltmShR ξ lab τ ρ e.2.2.2.2).val
  complete : ∀ ρ < lab.cR τ, ∀ pg ∈ sr2ltmRL rd lab τ ρ,
    (RB + ρ, (rd.eI pg.1).val, (rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2).val, pg.1, pg.2) ∈ ER
  mono : Sr2lkrtMono (sr2lnkrtTuZE numI w ER) ER.length
  eo : ∀ ρ ≤ lab.cR τ, μ (EO + ρ) =
    ((sr2lnkrtTuCE numI w ER (RB + ρ) - sr2lnkrtTuCE numI w ER RB : ℕ) : ℤ)
  ei : ∀ g < sr2lnkrtTuGE numI w ER,
    μ (EIg + g) = ((ER.getD (sr2lnkrtTuStE numI w ER g) (0, 0, 0, 0, 0)).2.1 : ℤ)
  ed : ∀ g < sr2lnkrtTuGE numI w ER,
    μ (EDg + g) = ((ER.getD (sr2lnkrtTuStE numI w ER g) (0, 0, 0, 0, 0)).2.2.1 : ℤ)
  epo : ∀ g < sr2lnkrtTuGE numI w ER,
    μ (EPO + g) = (sr2lnkrtTuStE numI w ER g : ℤ) ∧ μ (EPO + g + 1) = (sr2lnkrtTuEnE numI w ER g : ℤ)
  epoEnd : μ (EPO + sr2lnkrtTuGE numI w ER) = (ER.length : ℤ)
  ep : ∀ j (hj : j < ER.length),
    μ (EP + 2 * j) = (ER[j].2.2.2.1 : ℤ) ∧ μ (EP + 2 * j + 1) = (ER[j].2.2.2.2 : ℤ)

/-! ## Decoding keys -/

theorem sr2lnkrtTu_zE_get {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {j : ℕ} (hj : j < ER.length) :
    sr2lnkrtTuZE numI w ER j = (sr2lnkrtTuFE numI w ER[j] : ℤ) := sr2lnkrtTu_zs_get hj

theorem sr2lnkrtTu_fE_inner {e : ℕ × ℕ × ℕ × ℕ × ℕ} (h : e.2.1 < numI ∧ e.2.2.1 < 2 ^ w) :
    e.2.1 * 2 ^ w + e.2.2.1 < numI * 2 ^ w := by
  have : (e.2.1 + 1) * 2 ^ w ≤ numI * 2 ^ w := Nat.mul_le_mul_right _ h.1
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Equal keys mean equal `(s, i, k)`. -/
theorem sr2lnkrtTu_fE_inj {e e' : ℕ × ℕ × ℕ × ℕ × ℕ} (h : e.2.1 < numI ∧ e.2.2.1 < 2 ^ w)
    (h' : e'.2.1 < numI ∧ e'.2.2.1 < 2 ^ w)
    (he : sr2lnkrtTuFE numI w e = sr2lnkrtTuFE numI w e') :
    e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ e.2.2.1 = e'.2.2.1 := by
  obtain ⟨a1, a2⟩ := sr2lnkrtTu_dm (sr2lnkrtTu_fE_inner h) (sr2lnkrtTu_fE_inner h') he
  obtain ⟨b1, b2⟩ := sr2lnkrtTu_dm h.2 h'.2 a2
  exact ⟨a1, b1, b2⟩

section

variable {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv}
  {τ RB : ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {μ : ℕ → ℤ} {EO EIg EDg EPO EP : ℕ}

/-- **The first record of a group** in the global row range `[a, b)`. -/
theorem sr2lnkrtTu_e_start (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {a b g : ℕ}
    (h1 : sr2lnkrtTuCE numI w ER a ≤ g) (h2 : g < sr2lnkrtTuCE numI w ER b) :
    g < sr2lnkrtTuGE numI w ER ∧ sr2lnkrtTuStE numI w ER g < sr2lnkrtTuEnE numI w ER g ∧
      sr2lnkrtTuEnE numI w ER g ≤ ER.length ∧
      (∀ j (hj : j < ER.length), sr2lnkrtTuStE numI w ER g ≤ j → j < sr2lnkrtTuEnE numI w ER g →
        (sr2lnkrtTuFE numI w ER[j] : ℤ) = sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length g ∧
        a ≤ ER[j].1 ∧ ER[j].1 < b) := by
  obtain ⟨hg, l1, l2⟩ := sr2lnkrtTu_grp_in h1 h2
  obtain ⟨s1, s2, s3⟩ := sr2lnkrtTu_st hE.mono hg
  refine ⟨hg, s1, s2, fun j hj j1 j2 => ?_⟩
  have hz := s3 j j1 j2
  rw [sr2lnkrtTu_zE_get hj] at hz
  have hin := sr2lnkrtTu_fE_inner (hE.bnd _ (List.getElem_mem hj))
  have k1 : a * (numI * 2 ^ w) ≤ ER[j].1 * (numI * 2 ^ w) + (ER[j].2.1 * 2 ^ w + ER[j].2.2.1) := by
    have : ((a * (numI * 2 ^ w) : ℕ) : ℤ) ≤ (sr2lnkrtTuFE numI w ER[j] : ℤ) := by
      rw [hz]; push_cast; exact l1
    exact_mod_cast this
  have k2 : ER[j].1 * (numI * 2 ^ w) + (ER[j].2.1 * 2 ^ w + ER[j].2.2.1) < b * (numI * 2 ^ w) := by
    have : (sr2lnkrtTuFE numI w ER[j] : ℤ) < ((b * (numI * 2 ^ w) : ℕ) : ℤ) := by
      rw [hz]; push_cast; exact l2
    exact_mod_cast this
  exact ⟨hz, sr2lnkrtTu_slot_rng hin k1 k2⟩

/-- First record of local position `h`. -/
def sr2lnkrtTuSR (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (RB h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ER.getD (sr2lnkrtTuStE numI w ER (sr2lnkrtTuCE numI w ER RB + h)) (0, 0, 0, 0, 0)

/-- Local row offsets. -/
def sr2lnkrtTuEOff (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (RB ρ : ℕ) : ℕ :=
  sr2lnkrtTuCE numI w ER (RB + ρ) - sr2lnkrtTuCE numI w ER RB

/-- Local read classes. -/
def sr2lnkrtTuEI (rd : Sr2lcRd numI w) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (RB h : ℕ) : Fin numI :=
  rd.eI (sr2lnkrtTuSR numI w ER RB h).2.2.2.1

/-- Local read keys. -/
def sr2lnkrtTuED (numI w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (RB h : ℕ) : ZMod (2 ^ w) :=
  ((sr2lnkrtTuSR numI w ER RB h).2.2.1 : ZMod (2 ^ w))

/-- A local position of row `ρ`: its first record is a record of row `ρ`. -/
theorem sr2lnkrtTu_e_pos (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) :
    sr2lnkrtTuCE numI w ER RB + h < sr2lnkrtTuGE numI w ER ∧
    sr2lnkrtTuStE numI w ER (sr2lnkrtTuCE numI w ER RB + h) <
        sr2lnkrtTuEnE numI w ER (sr2lnkrtTuCE numI w ER RB + h) ∧
      sr2lnkrtTuEnE numI w ER (sr2lnkrtTuCE numI w ER RB + h) ≤ ER.length ∧
      ∀ j (hj : j < ER.length), sr2lnkrtTuStE numI w ER (sr2lnkrtTuCE numI w ER RB + h) ≤ j →
        j < sr2lnkrtTuEnE numI w ER (sr2lnkrtTuCE numI w ER RB + h) →
        (sr2lnkrtTuFE numI w ER[j] : ℤ) =
          sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (sr2lnkrtTuCE numI w ER RB + h) ∧
        ER[j].1 = RB + ρ ∧ ER[j] ∈ ER := by
  have b0 : sr2lnkrtTuCE numI w ER RB ≤ sr2lnkrtTuCE numI w ER (RB + ρ) :=
    sr2lnkrtTu_cnt_mono (by omega)
  unfold sr2lnkrtTuEOff at h1 h2
  rw [show RB + (ρ + 1) = RB + ρ + 1 by ring] at h2
  obtain ⟨g1, g2, g3, g4⟩ := sr2lnkrtTu_e_start hE (a := RB + ρ) (b := RB + ρ + 1)
    (g := sr2lnkrtTuCE numI w ER RB + h) (by omega) (by omega)
  refine ⟨g1, g2, g3, fun j hj j1 j2 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := g4 j hj j1 j2
  exact ⟨k1, by omega, List.getElem_mem hj⟩

/-- The first record of a local position of row `ρ`. -/
theorem sr2lnkrtTu_e_sr (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) :
    ∃ j, ∃ hj : j < ER.length, j = sr2lnkrtTuStE numI w ER (sr2lnkrtTuCE numI w ER RB + h) ∧
      sr2lnkrtTuSR numI w ER RB h = ER[j] ∧ ER[j].1 = RB + ρ ∧ ER[j] ∈ ER ∧
      (sr2lnkrtTuFE numI w ER[j] : ℤ) =
        sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (sr2lnkrtTuCE numI w ER RB + h) := by
  obtain ⟨g1, g2, g3, g4⟩ := sr2lnkrtTu_e_pos hE hρ h1 h2
  have hj : sr2lnkrtTuStE numI w ER (sr2lnkrtTuCE numI w ER RB + h) < ER.length := by omega
  obtain ⟨k1, k2, k3⟩ := g4 _ hj le_rfl g2
  refine ⟨_, hj, rfl, ?_, k2, k3, k1⟩
  simp [sr2lnkrtTuSR, List.getD_eq_getElem?_getD, hj]

/-- Read class and key of a local position, from the record. -/
theorem sr2lnkrtTu_e_ik (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) :
    (sr2lnkrtTuSR numI w ER RB h).2.1 = (sr2lnkrtTuEI rd ER RB h).val ∧
      (sr2lnkrtTuSR numI w ER RB h).2.2.1 = (sr2lnkrtTuED numI w ER RB h).val ∧
      ((sr2lnkrtTuSR numI w ER RB h).2.2.2.1, (sr2lnkrtTuSR numI w ER RB h).2.2.2.2) ∈
        sr2ltmRL rd lab τ ρ ∧
      sr2lnkrtTuED numI w ER RB h = rd.eD (sr2lnkrtTuSR numI w ER RB h).2.2.2.1 +
        sr2ltmShR ξ lab τ ρ (sr2lnkrtTuSR numI w ER RB h).2.2.2.2 := by
  obtain ⟨j, hj, -, hsr, hs, hmem, -⟩ := sr2lnkrtTu_e_sr hE hρ h1 h2
  obtain ⟨c1, c2, c3⟩ := hE.sound _ hmem ρ hρ hs
  have hb := hE.bnd _ hmem
  rw [← hsr] at c1 c2 c3 hb
  refine ⟨c2, ?_, c1, ?_⟩
  · unfold sr2lnkrtTuED; rw [ZMod.val_natCast_of_lt hb.2]
  · unfold sr2lnkrtTuED; rw [c3, ZMod.natCast_zmod_val]

/-- `he_mem`: the stored class and key. -/
theorem sr2lnkrtTu_e_mem (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {h : ℕ}
    (hh : h < sr2lnkrtTuEOff numI w ER RB (lab.cR τ)) :
    μ (EIg + sr2lnkrtTuCE numI w ER RB + h) = ((sr2lnkrtTuEI rd ER RB h).val : ℤ) ∧
      μ (EDg + sr2lnkrtTuCE numI w ER RB + h) = ((sr2lnkrtTuED numI w ER RB h).val : ℤ) := by
  unfold sr2lnkrtTuEOff at hh
  set g := sr2lnkrtTuCE numI w ER RB + h with hgdef
  obtain ⟨g1, s1, s2, g4⟩ := sr2lnkrtTu_e_start hE (a := RB) (b := RB + lab.cR τ) (g := g)
    (by omega) (by omega)
  set st := sr2lnkrtTuStE numI w ER g with hst
  have hj : st < ER.length := by omega
  obtain ⟨-, k2, k3⟩ := g4 st hj le_rfl s1
  have hgd : ER.getD (sr2lnkrtTuStE numI w ER g) (0, 0, 0, 0, 0) = ER[st] := by
    rw [← hst]; simp [List.getD_eq_getElem?_getD, hj]
  have hsr : sr2lnkrtTuSR numI w ER RB h = ER[st] := by
    unfold sr2lnkrtTuSR; rw [← hgdef]; exact hgd
  have hmem := List.getElem_mem hj
  obtain ⟨-, c2, -⟩ := hE.sound _ hmem (ER[st].1 - RB) (by omega) (by omega)
  have hb := hE.bnd _ hmem
  rw [add_assoc, add_assoc, hE.ei _ g1, hE.ed _ g1]
  unfold sr2lnkrtTuEI sr2lnkrtTuED
  rw [hsr, ZMod.val_natCast_of_lt hb.2, hgd]
  exact ⟨by rw [c2], rfl⟩

/-- `he_sound`. -/
theorem sr2lnkrtTu_e_sound (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) :
    sr2lnkrtTuED numI w ER RB h ∈ sr2ltmE rd ξ lab τ ρ (sr2lnkrtTuEI rd ER RB h) := by
  obtain ⟨-, -, c3, c4⟩ := sr2lnkrtTu_e_ik hE hρ h1 h2
  simp only [sr2ltmE, mem_image, mem_filter]
  exact ⟨_, ⟨c3, rfl⟩, c4.symm⟩

/-- `he_nodup`. -/
theorem sr2lnkrtTu_e_nodup (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h h' : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) (h1' : sr2lnkrtTuEOff numI w ER RB ρ ≤ h')
    (h2' : h' < sr2lnkrtTuEOff numI w ER RB (ρ + 1))
    (hi : sr2lnkrtTuEI rd ER RB h = sr2lnkrtTuEI rd ER RB h')
    (hd : sr2lnkrtTuED numI w ER RB h = sr2lnkrtTuED numI w ER RB h') : h = h' := by
  obtain ⟨g1, -⟩ := sr2lnkrtTu_e_pos hE hρ h1 h2
  obtain ⟨g1', -⟩ := sr2lnkrtTu_e_pos hE hρ h1' h2'
  obtain ⟨j, hj, -, hsr, hs, -, hz⟩ := sr2lnkrtTu_e_sr hE hρ h1 h2
  obtain ⟨j', hj', -, hsr', hs', -, hz'⟩ := sr2lnkrtTu_e_sr hE hρ h1' h2'
  obtain ⟨a1, a2, -⟩ := sr2lnkrtTu_e_ik hE hρ h1 h2
  obtain ⟨b1, b2, -⟩ := sr2lnkrtTu_e_ik hE hρ h1' h2'
  rw [hsr] at a1 a2; rw [hsr'] at b1 b2
  have he : sr2lnkrtTuFE numI w ER[j] = sr2lnkrtTuFE numI w ER[j'] := by
    unfold sr2lnkrtTuFE; rw [hs, hs', a1, a2, b1, b2, hi, hd]
  have hzz : sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (sr2lnkrtTuCE numI w ER RB + h) =
      sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (sr2lnkrtTuCE numI w ER RB + h') := by
    rw [← hz, ← hz', he]
  have := sr2lkrt_zl_injOn (z := sr2lnkrtTuZE numI w ER) (m := ER.length)
    (by simp only [coe_range, Set.mem_Iio]; exact g1) (by simp only [coe_range, Set.mem_Iio]; exact g1') hzz
  omega

/-- The local position of a record of row `ρ`. -/
theorem sr2lnkrtTu_e_find (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ : ℕ}
    (hρ : ρ < lab.cR τ) {j : ℕ} (hj : j < ER.length) (hs : ER[j].1 = RB + ρ) :
    ∃ h, sr2lnkrtTuEOff numI w ER RB ρ ≤ h ∧ h < sr2lnkrtTuEOff numI w ER RB (ρ + 1) ∧
      (sr2lnkrtTuFE numI w ER[j] : ℤ) =
        sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (sr2lnkrtTuCE numI w ER RB + h) := by
  obtain ⟨g, hg, hzg⟩ := sr2lkrt_zl_surj (z := sr2lnkrtTuZE numI w ER) (m := ER.length)
    (sr2lkrt_mem_D.2 ⟨j, hj, rfl⟩)
  rw [sr2lnkrtTu_zE_get hj] at hzg
  have hin := sr2lnkrtTu_fE_inner (hE.bnd _ (List.getElem_mem hj))
  have M0 : (0 : ℤ) ≤ (ER[j].2.1 : ℤ) * 2 ^ w + (ER[j].2.2.1 : ℤ) := by positivity
  have l1 : ((RB + ρ : ℕ) : ℤ) * ((numI * 2 ^ w : ℕ) : ℤ) ≤
      sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length g := by
    rw [hzg, sr2lnkrtTuFE, hs]; push_cast; linarith
  have l2 : sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length g <
      ((RB + ρ + 1 : ℕ) : ℤ) * ((numI * 2 ^ w : ℕ) : ℤ) := by
    rw [hzg, sr2lnkrtTuFE, hs]
    have : ((ER[j].2.1 * 2 ^ w + ER[j].2.2.1 : ℕ) : ℤ) < ((numI * 2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast hin
    push_cast at this ⊢; nlinarith
  obtain ⟨c1, c2⟩ := sr2lnkrtTu_grp_in' hg l1 l2
  have c1' : sr2lnkrtTuCE numI w ER (RB + ρ) ≤ g := c1
  have c2' : g < sr2lnkrtTuCE numI w ER (RB + ρ + 1) := c2
  clear c1 c2
  have b0 : sr2lnkrtTuCE numI w ER RB ≤ sr2lnkrtTuCE numI w ER (RB + ρ) :=
    sr2lnkrtTu_cnt_mono (by omega)
  refine ⟨g - sr2lnkrtTuCE numI w ER RB, ?_, ?_, ?_⟩
  · unfold sr2lnkrtTuEOff; omega
  · unfold sr2lnkrtTuEOff; rw [show RB + (ρ + 1) = RB + ρ + 1 by ring]; omega
  · rw [show sr2lnkrtTuCE numI w ER RB + (g - sr2lnkrtTuCE numI w ER RB) = g by omega, hzg]

/-- `he_complete`. -/
theorem sr2lnkrtTu_e_complete (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ : ℕ}
    (hρ : ρ < lab.cR τ) (i : Fin numI) (d : ZMod (2 ^ w))
    (hd : d ∈ sr2ltmE rd ξ lab τ ρ i) :
    ∃ h, sr2lnkrtTuEOff numI w ER RB ρ ≤ h ∧ h < sr2lnkrtTuEOff numI w ER RB (ρ + 1) ∧
      sr2lnkrtTuEI rd ER RB h = i ∧ sr2lnkrtTuED numI w ER RB h = d := by
  simp only [sr2ltmE, mem_image, mem_filter] at hd
  obtain ⟨pg, ⟨hpg, hi⟩, rfl⟩ := hd
  have hmem := hE.complete ρ hρ pg hpg
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
  obtain ⟨h, h1, h2, hz⟩ := sr2lnkrtTu_e_find hE hρ hj (by rw [hjeq])
  obtain ⟨j', hj', -, hsr, hs', hmem', hz'⟩ := sr2lnkrtTu_e_sr hE hρ h1 h2
  have he : sr2lnkrtTuFE numI w ER[j'] = sr2lnkrtTuFE numI w ER[j] := by
    have := hz'.trans hz.symm; exact_mod_cast this
  obtain ⟨-, e2, e3⟩ := sr2lnkrtTu_fE_inj (hE.bnd _ hmem') (hE.bnd _ (List.getElem_mem hj)) he
  obtain ⟨a1, a2, -⟩ := sr2lnkrtTu_e_ik hE hρ h1 h2
  rw [hsr] at a1 a2
  refine ⟨h, h1, h2, Fin.ext ?_, ?_⟩
  · rw [← a1, e2, hjeq, hi]
  · apply ZMod.val_injective
    rw [← a2, e3, hjeq]

/-! ## Read preimages -/

/-- Read preimage offsets. -/
def sr2lnkrtTuEpOff (μ : ℕ → ℤ) (EPO h0 : ℕ) (h : ℕ) : ℕ := (μ (EPO + h0 + h)).toNat

/-- **The read preimages of a child read**: the records of its group. -/
theorem sr2lnkrtTu_e_pre (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) {ρ h : ℕ}
    (hρ : ρ < lab.cR τ) (h1 : sr2lnkrtTuEOff numI w ER RB ρ ≤ h)
    (h2 : h < sr2lnkrtTuEOff numI w ER RB (ρ + 1)) :
    sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB) h ≤
        sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB) (h + 1) ∧
      ∃ lst : List (ℕ × ℕ), lst.Nodup ∧
        lst.toFinset = sr2ltmEPre rd ξ lab τ ρ (sr2lnkrtTuEI rd ER RB h)
          (sr2lnkrtTuED numI w ER RB h) ∧
        lst.length = sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB) (h + 1) -
          sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB) h ∧
        Sr2PreSeg μ EP 2 (sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB) h)
          (lst.map fun q => [(q.1 : ℤ), (q.2 : ℤ)]) := by
  set h0 := sr2lnkrtTuCE numI w ER RB with hh0
  obtain ⟨g1, g2, g3, g4⟩ := sr2lnkrtTu_e_pos hE hρ h1 h2
  set st := sr2lnkrtTuStE numI w ER (h0 + h) with hst
  set en := sr2lnkrtTuEnE numI w ER (h0 + h) with hen
  obtain ⟨o1, o2⟩ := hE.epo _ g1
  have e1 : sr2lnkrtTuEpOff μ EPO h0 h = st := by
    unfold sr2lnkrtTuEpOff; rw [add_assoc, o1, Int.toNat_natCast]
  have e2 : sr2lnkrtTuEpOff μ EPO h0 (h + 1) = en := by
    unfold sr2lnkrtTuEpOff; rw [show EPO + h0 + (h + 1) = EPO + (h0 + h) + 1 by ring, o2,
      Int.toNat_natCast]
  rw [e1, e2]
  obtain ⟨j0, hj0, -, hsr, hs0, hmem0, hz0⟩ := sr2lnkrtTu_e_sr hE hρ h1 h2
  obtain ⟨a1, a2, -⟩ := sr2lnkrtTu_e_ik hE hρ h1 h2
  rw [hsr] at a1 a2
  let lst : List (ℕ × ℕ) := (List.range (en - st)).map fun q =>
    ((ER.getD (st + q) (0, 0, 0, 0, 0)).2.2.2.1, (ER.getD (st + q) (0, 0, 0, 0, 0)).2.2.2.2)
  have hget : ∀ q (hq : q < en - st), ER.getD (st + q) (0, 0, 0, 0, 0) = ER[st + q]'(by omega) := by
    intro q hq; simp [List.getD_eq_getElem?_getD, show st + q < ER.length by omega]
  -- membership in the group: a record of the group, with its preimage
  have hgrp : ∀ q (hq : q < en - st), ∃ hj : st + q < ER.length,
      ER[st + q].1 = RB + ρ ∧ ER[st + q].2.1 = (sr2lnkrtTuEI rd ER RB h).val ∧
      ER[st + q].2.2.1 = (sr2lnkrtTuED numI w ER RB h).val := by
    intro q hq
    have hj : st + q < ER.length := by omega
    obtain ⟨k1, k2, -⟩ := g4 _ hj (by omega) (by omega)
    have he : sr2lnkrtTuFE numI w ER[st + q] = sr2lnkrtTuFE numI w ER[j0] := by
      have := k1.trans hz0.symm; exact_mod_cast this
    obtain ⟨-, e2', e3'⟩ := sr2lnkrtTu_fE_inj (hE.bnd _ (List.getElem_mem hj))
      (hE.bnd _ hmem0) he
    exact ⟨hj, k2, by rw [e2', a1], by rw [e3', a2]⟩
  refine ⟨by omega, lst, ?_, ?_, by simp [lst], ?_⟩
  · -- nodup
    refine List.Nodup.map_on ?_ List.nodup_range
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [List.mem_range] at hq₁ hq₂
    obtain ⟨hj1, s1, i1, k1⟩ := hgrp q₁ hq₁
    obtain ⟨hj2, s2, i2, k2⟩ := hgrp q₂ hq₂
    rw [hget q₁ hq₁, hget q₂ hq₂] at heq
    simp only [Prod.mk.injEq] at heq
    have : ER[st + q₁] = ER[st + q₂] := by
      ext <;> simp_all
    have := (List.Nodup.getElem_inj_iff hE.nodup).1 this
    omega
  · -- the set
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, lst, sr2ltmEPre, mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hj, s1, i1, k1⟩ := hgrp q hq
      rw [hget q hq]
      obtain ⟨c1, c2, c3⟩ := hE.sound _ (List.getElem_mem hj) ρ hρ s1
      refine ⟨c1, Fin.ext (by rw [← c2, i1]), ?_⟩
      apply ZMod.val_injective; rw [← c3, k1]
    · rintro ⟨hx, hi, hd⟩
      have hmem := hE.complete ρ hρ x hx
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      have he : sr2lnkrtTuFE numI w ER[j] = sr2lnkrtTuFE numI w ER[j0] := by
        unfold sr2lnkrtTuFE; rw [hjeq, hs0, a1, a2]; simp only [hi, hd]
      have hzj : sr2lnkrtTuZE numI w ER j =
          sr2lkrtZl (sr2lnkrtTuZE numI w ER) ER.length (h0 + h) := by
        rw [sr2lnkrtTu_zE_get hj, he, hz0]
      obtain ⟨c1, c2⟩ := sr2lnkrtTu_idx_of hE.mono hj hzj
      have c1' : st ≤ j := c1
      have c2' : j < en := c2
      refine ⟨j - st, by omega, ?_⟩
      rw [hget _ (by omega)]
      simp only [show st + (j - st) = j by omega, hjeq]
  · -- the words
    intro q hq r hr
    have hq' : q < en - st := by simpa [lst] using hq
    obtain ⟨hj, -⟩ := hgrp q hq'
    obtain ⟨p1, p2⟩ := hE.ep (st + q) hj
    simp only [lst, List.getElem_map, List.getElem_range, List.length_cons, List.length_nil] at hr ⊢
    simp only [hget q hq']
    interval_cases r
    · simp only [List.getElem_cons_zero, add_zero]; exact p1
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact p2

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


/-!
# Nested kind RAM, wTups: `Sr2lnkrtTuEIn` from the RAM passes (`ModSr2LayNestedKindRamTuGlE`)

Prefix `sr2lnkrtTu`.

**`sr2lnkrtTu_eIn_of`** assembles the E bundle `Sr2lnkrtTuEIn` of one tuple from
* the pure facts of the (sorted, global) E record list `ER` (nodup, bounds, sound, complete) and
  the monotone combined key (`sr2lnkrtTu_sort`);
* the group pass `sr2lkrtGp_meets` on the rows `[s, 0, 0, i·W + k, p, g, i, k]` (slot `s`, key
  `i·W + k`, so `GOFF = EPO`);
* `EO[ρ] = OFF[RB + ρ] − OFF[RB]` with `OFF` the prefix sums of `CNT` (Psd, then a shift);
* the gathers `EIg[g] = XI[GOFF[g]]`, `EDg[g] = XD[GOFF[g]]` from the strided copies
  `XI[j] = i_j`, `XD[j] = k_j`;
* `EP[2j], EP[2j+1] = p_j, g_j`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- Slot of E record `i` (as read by the group pass). -/
def sr2lnkrtTuSlE (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (ER.getD i (0, 0, 0, 0, 0)).1

/-- Key of E record `i`: `i·W + k`. -/
def sr2lnkrtTuKkE (w : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : ℕ :=
  (ER.getD i (0, 0, 0, 0, 0)).2.1 * 2 ^ w + (ER.getD i (0, 0, 0, 0, 0)).2.2.1

theorem sr2lnkrtTu_getD_eq {α : Type*} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **The E bundle from the RAM passes.** -/
theorem sr2lnkrtTu_eIn_of {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {τ RB : ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {μ : ℕ → ℤ}
    {EO EIg EDg EPO EP KEYS XI XD : ℕ}
    (hnd : ER.Nodup) (hbnd : ∀ e ∈ ER, e.2.1 < numI ∧ e.2.2.1 < 2 ^ w)
    (hsound : ∀ e ∈ ER, ∀ ρ < lab.cR τ, e.1 = RB + ρ →
      (e.2.2.2.1, e.2.2.2.2) ∈ sr2ltmRL rd lab τ ρ ∧ e.2.1 = (rd.eI e.2.2.2.1).val ∧
        e.2.2.1 = (rd.eD e.2.2.2.1 + sr2ltmShR ξ lab τ ρ e.2.2.2.2).val)
    (hcomplete : ∀ ρ < lab.cR τ, ∀ pg ∈ sr2ltmRL rd lab τ ρ,
      (RB + ρ, (rd.eI pg.1).val, (rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2).val, pg.1, pg.2) ∈ ER)
    (hmono : ∀ i j (hij : i ≤ j) (hj : j < ER.length),
      sr2lnkrtTuFE numI w (ER[i]'(by omega)) ≤ sr2lnkrtTuFE numI w ER[j])
    (hK : ∀ i < ER.length, sr2lkrtSt (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i →
      μ (KEYS + sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i) =
        (sr2lnkrtTuKkE w ER i : ℤ) ∧
      μ (EPO + sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i) = (i : ℤ))
    (hGm : μ (EPO + sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length) =
      (ER.length : ℤ))
    (hEO : ∀ ρ ≤ lab.cR τ, μ (EO + ρ) =
      ((sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r ER.length)
          (RB + ρ) -
        sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r ER.length)
          RB : ℕ) : ℤ))
    (hXI : ∀ j (hj : j < ER.length), μ (XI + j) = (ER[j].2.1 : ℤ))
    (hXD : ∀ j (hj : j < ER.length), μ (XD + j) = (ER[j].2.2.1 : ℤ))
    (hEIg : ∀ g < sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length,
      μ (EIg + g) = μ (XI + (μ (EPO + g)).toNat))
    (hEDg : ∀ g < sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length,
      μ (EDg + g) = μ (XD + (μ (EPO + g)).toNat))
    (hEP : ∀ j (hj : j < ER.length),
      μ (EP + 2 * j) = (ER[j].2.2.2.1 : ℤ) ∧ μ (EP + 2 * j + 1) = (ER[j].2.2.2.2 : ℤ)) :
    Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP := by
  have hM : ∀ i < ER.length, sr2lnkrtTuKkE w ER i < numI * 2 ^ w := by
    intro i hi
    unfold sr2lnkrtTuKkE
    rw [sr2lnkrtTu_getD_eq _ hi]
    exact sr2lnkrtTu_fE_inner (hbnd _ (List.getElem_mem hi))
  have hzf : ∀ i < ER.length, sr2lnkrtTuZE numI w ER i =
      ((sr2lnkrtTuSlE ER i * (numI * 2 ^ w) + sr2lnkrtTuKkE w ER i : ℕ) : ℤ) := by
    intro i hi
    rw [sr2lnkrtTu_zE_get hi]
    unfold sr2lnkrtTuSlE sr2lnkrtTuKkE sr2lnkrtTuFE
    rw [sr2lnkrtTu_getD_eq _ hi]
  have hz : Sr2lkrtMono (sr2lnkrtTuZE numI w ER) ER.length := by
    intro i j hij hj
    rw [sr2lnkrtTu_zE_get (by omega), sr2lnkrtTu_zE_get hj]
    exact_mod_cast hmono i j hij hj
  obtain ⟨hGc, hg⟩ := sr2lnkrtTu_gp_groups hM hzf hz hK hGm
  have hpre := sr2lnkrtTu_pre_gh hM hzf hz
  have hepo : ∀ g < sr2lnkrtTuGE numI w ER,
      μ (EPO + g) = (sr2lnkrtTuStE numI w ER g : ℤ) ∧
        μ (EPO + g + 1) = (sr2lnkrtTuEnE numI w ER g : ℤ) := fun g hgl =>
    ⟨(hg g hgl).2.1, (hg g hgl).2.2⟩
  have hstl : ∀ g < sr2lnkrtTuGE numI w ER, sr2lnkrtTuStE numI w ER g < ER.length := by
    intro g hgl
    obtain ⟨s1, s2, -⟩ := sr2lnkrtTu_st hz hgl
    exact lt_of_lt_of_le s1 s2
  have hidx : ∀ g < sr2lnkrtTuGE numI w ER, (μ (EPO + g)).toNat = sr2lnkrtTuStE numI w ER g := by
    intro g hgl; rw [(hepo g hgl).1, Int.toNat_natCast]
  refine ⟨hnd, hbnd, hsound, hcomplete, hz, fun ρ hρ => ?_, fun g hgl => ?_, fun g hgl => ?_,
    hepo, ?_, hEP⟩
  · rw [hEO ρ hρ, hpre, hpre]
  · rw [hEIg g (hGc ▸ hgl), hidx g hgl, hXI _ (hstl g hgl), sr2lnkrtTu_getD_eq _ (hstl g hgl)]
  · rw [hEDg g (hGc ▸ hgl), hidx g hgl, hXD _ (hstl g hgl), sr2lnkrtTu_getD_eq _ (hstl g hgl)]
  · have h := hGm; rw [hGc] at h; exact h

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
# Nested kind RAM, wTups: the child donors of a multi-receiver tuple (`ModSr2LayNestedKindRamTuAtL`)

Prefix `sr2lnkrtTu`. This file is generic over `Sr2ltmLab`.

**L records** `(s, k, (v', j, l₀), r)`, one per donor record:
* `s = SB + ρ·cJ + j'` is the global slot;
* `k = (sr2ltmDk … τ ρ (v', j) l₀).val` is the child donor key;
* `r` is the offset of the donor's receiving-pool table (`RPB = APL + r`).

The sort key is `s · W + k`. Groups by `(s, k)` are the child donor records, and the records of a
group are its preimages. `Sr2lnkrtTuLIn` is the memory after the group pass (generic
`sr2lkrtGp_meets`): `KEYS`, `GOFF`, `LPG` (4 words per record) and the slot offsets `LO`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- Sort key of an L record. -/
def sr2lnkrtTuFL (w : ℕ) {β : Type*} (e : ℕ × ℕ × β × ℕ) : ℕ := e.1 * 2 ^ w + e.2.1

abbrev sr2lnkrtTuZL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) : ℕ → ℤ :=
  sr2lnkrtTuZs (sr2lnkrtTuFL w) LR

abbrev sr2lnkrtTuCL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (s : ℕ) : ℕ :=
  sr2lnkrtTuCnt (sr2lnkrtTuZL w LR) LR.length (2 ^ w) s

abbrev sr2lnkrtTuGL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) : ℕ :=
  (sr2lkrtD (sr2lnkrtTuZL w LR) LR.length).card

abbrev sr2lnkrtTuZlL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (g : ℕ) : ℤ :=
  sr2lkrtZl (sr2lnkrtTuZL w LR) LR.length g

abbrev sr2lnkrtTuStL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (g : ℕ) : ℕ :=
  sr2lkrtLtCnt (sr2lnkrtTuZL w LR) LR.length (sr2lnkrtTuZlL w LR g)

abbrev sr2lnkrtTuEnL (w : ℕ) {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (g : ℕ) : ℕ :=
  sr2lkrtLeCnt (sr2lnkrtTuZL w LR) LR.length (sr2lnkrtTuZlL w LR g)

/-- The receiving-pool word of a donor at a label: `pool + 1`, or `0` for none. -/
def sr2lnkrtTuRpw {nP : ℕ} (o : Option (Fin nP)) : ℤ := ((o.elim 0 fun a => a.val + 1 : ℕ) : ℤ)

/-- **The L part of a tuple in memory** (tuple `τ`, global slot base `SB`). -/
structure Sr2lnkrtTuLIn (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ SB : ℕ)
    (LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)) (μ : ℕ → ℤ)
    (KEYS GOFF LPG APL LO : ℕ) : Prop where
  nodup : (LR.map fun e => (e.1, e.2.2.1)).Nodup
  bnd : ∀ e ∈ LR, e.2.1 < 2 ^ w
  sound : ∀ e ∈ LR, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.1 = SB + (ρ * lab.cJ τ + j') →
    (e.2.2.1.1, e.2.2.1.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧
      e.2.2.1.2.2 ∈ inst.L e.2.2.1.1 e.2.2.1.2.1 ∧
      e.2.1 = (sr2ltmDk π F ξ lab τ ρ (e.2.2.1.1, e.2.2.1.2.1) e.2.2.1.2.2).val
  complete : ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, ∀ D ∈ sr2ltmDon inst π F lab τ ρ j',
    ∀ l₀ ∈ inst.L D.1 D.2, ∃ r, (SB + (ρ * lab.cJ τ + j'), (sr2ltmDk π F ξ lab τ ρ D l₀).val,
      (D.1, D.2, l₀), r) ∈ LR
  mono : Sr2lkrtMono (sr2lnkrtTuZL w LR) LR.length
  keys : ∀ g < sr2lnkrtTuGL w LR, μ (KEYS + g) = sr2lnkrtTuZlL w LR g % ((2 ^ w : ℕ) : ℤ)
  goff : ∀ g < sr2lnkrtTuGL w LR,
    μ (GOFF + g) = (sr2lnkrtTuStL w LR g : ℤ) ∧ μ (GOFF + g + 1) = (sr2lnkrtTuEnL w LR g : ℤ)
  goffEnd : μ (GOFF + sr2lnkrtTuGL w LR) = (LR.length : ℤ)
  lpg : ∀ j (hj : j < LR.length), μ (LPG + 4 * j) = (LR[j].2.2.1.1.val : ℤ) ∧
    μ (LPG + 4 * j + 1) = (LR[j].2.2.1.2.1.val : ℤ) ∧
    μ (LPG + 4 * j + 2) = (LR[j].2.2.1.2.2.val : ℤ) ∧
    μ (LPG + 4 * j + 3) = ((APL + LR[j].2.2.2 : ℕ) : ℤ)
  rpb : ∀ e ∈ LR, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.1 = SB + (ρ * lab.cJ τ + j') →
    ∀ g, (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
      μ (APL + e.2.2.2 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.2.2.1.1, e.2.2.1.2.1) g)
  lo : ∀ idx ≤ lab.cR τ * lab.cJ τ, μ (LO + idx) =
    ((sr2lnkrtTuCL w LR (SB + idx) - sr2lnkrtTuCL w LR SB : ℕ) : ℤ)

theorem sr2lnkrtTu_zL_get {β : Type*} {LR : List (ℕ × ℕ × β × ℕ)} {j : ℕ} (hj : j < LR.length) :
    sr2lnkrtTuZL w LR j = (sr2lnkrtTuFL w LR[j] : ℤ) := sr2lnkrtTu_zs_get hj

section

variable {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
  {lab : Sr2ltmLab numR numJ nPv} {nP τ SB : ℕ}
  {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {μ : ℕ → ℤ}
  {KEYS GOFF LPG APL LO : ℕ}

theorem sr2lnkrtTu_emod {u : ℤ} {s W : ℕ} (h1 : (s : ℤ) * (W : ℤ) ≤ u)
    (h2 : u < ((s + 1 : ℕ) : ℤ) * (W : ℤ)) : u % (W : ℤ) = u - (s : ℤ) * (W : ℤ) := by
  have h0 : 0 ≤ u - (s : ℤ) * (W : ℤ) := by linarith
  have h3 : u - (s : ℤ) * (W : ℤ) < (W : ℤ) := by push_cast at h2; linarith
  conv_lhs => rw [show u = (u - (s : ℤ) * (W : ℤ)) + (s : ℤ) * (W : ℤ) by ring]
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h3]

/-- Group `g` sits in one slot `s`: its records have slot `s`, and its key is `Zl g − s·W`. -/
theorem sr2lnkrtTu_l_grp (hL : Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO)
    {s g : ℕ} (h1 : sr2lnkrtTuCL w LR s ≤ g) (h2 : g < sr2lnkrtTuCL w LR (s + 1)) :
    g < sr2lnkrtTuGL w LR ∧ sr2lnkrtTuStL w LR g < sr2lnkrtTuEnL w LR g ∧
      sr2lnkrtTuEnL w LR g ≤ LR.length ∧
      μ (KEYS + g) = sr2lnkrtTuZlL w LR g - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ∧
      ∀ j (hj : j < LR.length), sr2lnkrtTuStL w LR g ≤ j → j < sr2lnkrtTuEnL w LR g →
        LR[j].1 = s ∧ (LR[j].2.1 : ℤ) = sr2lnkrtTuZlL w LR g - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
  obtain ⟨hg, l1, l2⟩ := sr2lnkrtTu_grp_in (z := sr2lnkrtTuZL w LR) h1 h2
  obtain ⟨s1, s2, s3⟩ := sr2lnkrtTu_st hL.mono hg
  refine ⟨hg, s1, s2, by rw [hL.keys g hg, sr2lnkrtTu_emod l1 l2], fun j hj j1 j2 => ?_⟩
  have hz := s3 j j1 j2
  rw [sr2lnkrtTu_zL_get hj] at hz
  have hb := hL.bnd _ (List.getElem_mem hj)
  have k1 : s * 2 ^ w ≤ LR[j].1 * 2 ^ w + LR[j].2.1 := by
    have : ((s * 2 ^ w : ℕ) : ℤ) ≤ (sr2lnkrtTuFL w LR[j] : ℤ) := by
      rw [hz]; push_cast at l1 ⊢; exact l1
    exact_mod_cast this
  have k2 : LR[j].1 * 2 ^ w + LR[j].2.1 < (s + 1) * 2 ^ w := by
    have : (sr2lnkrtTuFL w LR[j] : ℤ) < (((s + 1) * 2 ^ w : ℕ) : ℤ) := by
      rw [hz]; push_cast at l2 ⊢; exact l2
    exact_mod_cast this
  obtain ⟨a1, a2⟩ := sr2lnkrtTu_slot_rng hb k1 k2
  have hs : LR[j].1 = s := by omega
  refine ⟨hs, ?_⟩
  have e : (sr2lnkrtTuFL w LR[j] : ℤ) = (s : ℤ) * ((2 ^ w : ℕ) : ℤ) + LR[j].2.1 := by
    unfold sr2lnkrtTuFL; rw [hs]; push_cast; ring
  show _ = sr2lkrtZl (sr2lnkrtTuZL w LR) LR.length g - _
  linarith

/-- A record of slot `s` gives a group of slot `s` with its key. -/
theorem sr2lnkrtTu_l_find (hL : Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO)
    {j : ℕ} (hj : j < LR.length) :
    ∃ g, sr2lnkrtTuCL w LR LR[j].1 ≤ g ∧ g < sr2lnkrtTuCL w LR (LR[j].1 + 1) ∧
      sr2lnkrtTuZlL w LR g = (sr2lnkrtTuFL w LR[j] : ℤ) := by
  obtain ⟨g, hg, hzg⟩ := sr2lkrt_zl_surj (z := sr2lnkrtTuZL w LR) (m := LR.length)
    (sr2lkrt_mem_D.2 ⟨j, hj, rfl⟩)
  rw [sr2lnkrtTu_zL_get hj] at hzg
  have hb := hL.bnd _ (List.getElem_mem hj)
  have l1 : (LR[j].1 : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ sr2lkrtZl (sr2lnkrtTuZL w LR) LR.length g := by
    rw [hzg, sr2lnkrtTuFL]; push_cast; linarith [Int.natCast_nonneg LR[j].2.1]
  have l2 : sr2lkrtZl (sr2lnkrtTuZL w LR) LR.length g < ((LR[j].1 + 1 : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
    rw [hzg, sr2lnkrtTuFL]
    have : (LR[j].2.1 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast hb
    push_cast at this ⊢; linarith
  obtain ⟨c1, c2⟩ := sr2lnkrtTu_grp_in' hg l1 l2
  exact ⟨g, c1, c2, hzg⟩

/-- **The donor preimages of a child donor record** (local position `p` of slot `(ρ, j')`). -/
theorem sr2lnkrtTu_l_pre (hL : Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO)
    {ρ j' p : ℕ} (hρ : ρ < lab.cR τ) (hj' : j' < lab.cJ τ)
    (h1 : sr2lnkrtTuCL w LR (SB + (ρ * lab.cJ τ + j')) - sr2lnkrtTuCL w LR SB ≤ p)
    (h2 : p < sr2lnkrtTuCL w LR (SB + (ρ * lab.cJ τ + j' + 1)) - sr2lnkrtTuCL w LR SB) :
    (μ (GOFF + sr2lnkrtTuCL w LR SB + p)).toNat ≤ (μ (GOFF + sr2lnkrtTuCL w LR SB + (p + 1))).toNat ∧
    ∃ (l : ZMod (2 ^ w)) (lst : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
      μ (KEYS + sr2lnkrtTuCL w LR SB + p) = (l.val : ℤ) ∧ (lst.map Prod.fst).Nodup ∧
      (lst.map Prod.fst).toFinset = sr2ltmLPre inst π F ξ lab τ ρ j' l ∧
      lst.length = (μ (GOFF + sr2lnkrtTuCL w LR SB + (p + 1))).toNat -
        (μ (GOFF + sr2lnkrtTuCL w LR SB + p)).toNat ∧
      Sr2PreSeg μ LPG 4 (μ (GOFF + sr2lnkrtTuCL w LR SB + p)).toNat (lst.map fun q =>
        [(q.1.1.val : ℤ), (q.1.2.1.val : ℤ), (q.1.2.2.val : ℤ), (q.2 : ℤ)]) ∧
      ∀ q ∈ lst, ∀ g, (∃ p', (p', g) ∈ sr2ltmRL rd lab τ ρ) →
        μ (q.2 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (q.1.1, q.1.2.1) g) := by
  set h0 := sr2lnkrtTuCL w LR SB with hh0
  set s := SB + (ρ * lab.cJ τ + j') with hs
  have b0 : h0 ≤ sr2lnkrtTuCL w LR s := sr2lnkrtTu_cnt_mono (by omega)
  rw [show SB + (ρ * lab.cJ τ + j' + 1) = s + 1 by omega] at h2
  obtain ⟨hg, g1, g2, hkey, hrec⟩ := sr2lnkrtTu_l_grp hL (s := s) (g := h0 + p) (by omega) (by omega)
  set st := sr2lnkrtTuStL w LR (h0 + p) with hst
  set en := sr2lnkrtTuEnL w LR (h0 + p) with hen
  obtain ⟨o1, o2⟩ := hL.goff _ hg
  have e1 : (μ (GOFF + h0 + p)).toNat = st := by rw [add_assoc, o1, Int.toNat_natCast]
  have e2 : (μ (GOFF + h0 + (p + 1))).toNat = en := by
    rw [show GOFF + h0 + (p + 1) = GOFF + (h0 + p) + 1 by ring, o2, Int.toNat_natCast]
  rw [e1, e2]
  have hst_lt : st < LR.length := by omega
  obtain ⟨r0, k0⟩ := hrec st hst_lt le_rfl g1
  have hb0 := hL.bnd _ (List.getElem_mem hst_lt)
  -- every record of the group: slot `s`, the key of the first record, a donor record
  have hgrp : ∀ q (hq : q < en - st), ∃ hj : st + q < LR.length,
      LR[st + q].1 = s ∧ LR[st + q].2.1 = LR[st].2.1 ∧
      (LR[st + q].2.2.1.1, LR[st + q].2.2.1.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧
      LR[st + q].2.2.1.2.2 ∈ inst.L LR[st + q].2.2.1.1 LR[st + q].2.2.1.2.1 ∧
      LR[st + q].2.1 = (sr2ltmDk π F ξ lab τ ρ (LR[st + q].2.2.1.1, LR[st + q].2.2.1.2.1)
        LR[st + q].2.2.1.2.2).val := by
    intro q hq
    have hj : st + q < LR.length := by omega
    obtain ⟨a1, a2⟩ := hrec _ hj (by omega) (by omega)
    obtain ⟨c1, c2, c3⟩ := hL.sound _ (List.getElem_mem hj) ρ hρ j' hj' a1
    exact ⟨hj, a1, by have := a2.trans k0.symm; exact_mod_cast this, c1, c2, c3⟩
  have hle : en ≤ LR.length := g2
  let lst : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ) :=
    List.ofFn fun q : Fin (en - st) => ((LR[st + q.val]'(by omega)).2.2.1,
      APL + (LR[st + q.val]'(by omega)).2.2.2)
  refine ⟨by omega, (LR[st].2.1 : ZMod (2 ^ w)), lst, ?_, ?_, ?_, by simp [lst], ?_, ?_⟩
  · rw [ZMod.val_natCast_of_lt hb0, add_assoc, hkey, ← k0]
  · -- distinct donor records
    rw [List.map_ofFn]
    refine List.nodup_ofFn_ofInjective fun q₁ q₂ heq => ?_
    simp only [Function.comp_apply] at heq
    obtain ⟨hj1, s1, -⟩ := hgrp q₁ q₁.isLt
    obtain ⟨hj2, s2, -⟩ := hgrp q₂ q₂.isLt
    have hm : (LR.map fun e => (e.1, e.2.2.1))[st + q₁.val]'(by simp; omega) =
        (LR.map fun e => (e.1, e.2.2.1))[st + q₂.val]'(by simp; omega) := by
      simp only [List.getElem_map, s1, s2, heq]
    have := (List.Nodup.getElem_inj_iff hL.nodup).1 hm
    exact Fin.ext (by omega)
  · -- the set
    ext x
    simp only [lst, List.mem_toFinset, List.map_ofFn, List.mem_ofFn, Function.comp_apply,
      sr2ltmLPre, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨hj, -, k1, c1, c2, c3⟩ := hgrp q.val q.isLt
      refine ⟨c1, c2, ?_⟩
      apply ZMod.val_injective
      rw [← c3, ZMod.val_natCast_of_lt hb0, k1]
    · rintro ⟨hD, hl, hk⟩
      obtain ⟨r, hmem⟩ := hL.complete ρ hρ j' hj' _ hD _ hl
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      have hzj : sr2lnkrtTuZL w LR j = sr2lnkrtTuZlL w LR (h0 + p) := by
        have : (sr2ltmDk π F ξ lab τ ρ (x.1, x.2.1) x.2.2).val = LR[st].2.1 := by
          rw [hk, ZMod.val_natCast_of_lt hb0]
        rw [sr2lnkrtTu_zL_get hj, hjeq]
        simp only [sr2lnkrtTuFL, ← hs, this]
        have k0' := k0; push_cast at k0' ⊢; linarith
      obtain ⟨c1, c2⟩ := sr2lnkrtTu_idx_of hL.mono hj hzj
      have c1' : st ≤ j := c1
      have c2' : j < en := c2
      refine ⟨⟨j - st, by omega⟩, ?_⟩
      simp only [show st + (j - st) = j by omega, hjeq]
  · -- the words
    intro q hq r hr
    have hq' : q < en - st := by simpa [lst] using hq
    obtain ⟨hj, -⟩ := hgrp q hq'
    obtain ⟨p1, p2, p3, p4⟩ := hL.lpg (st + q) hj
    simp only [List.getElem_map, List.getElem_ofFn, List.length_cons, List.length_nil, lst] at hr ⊢
    interval_cases r
    · simp only [List.getElem_cons_zero, add_zero]; exact p1
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact p2
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact p3
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact p4
  · -- receiving pools
    intro q hq g hgl
    simp only [lst, List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    obtain ⟨hj, s1, -⟩ := hgrp i.val i.isLt
    exact hL.rpb _ (List.getElem_mem hj) ρ hρ j' hj' s1 g hgl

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


/-!
# Nested kind RAM, wTups: the L record list (`ModSr2LayNestedKindRamTuLl`)

Prefix `sr2lnkrtTuLl`. Pure.

An *L entry* `e = (x, s, r, cP)` stands for one donor `D = (x.1, x.2.1)` of one slot `s` of one
tuple (`x` is any edge with that donor; only `x.1, x.2.1` are read), with RPB offset `r` and a
class index `cP` for the second phase. Its records are `(s, key, (v', j, l), r)` for every
`l ∈ L D` (from the CSR slice `[Lo x, Hi x)`), with key `(l − ξ(cls(v', π j)) + ψ cP).val`.
* `sr2lnkrtTuLlQ` (pairs), `sr2lnkrtTuLlRec`, `sr2lnkrtTuLlList`.
* `Sr2lnkrtTuLlIt`: per tuple `τ` with slot base `SB`, the entries of its slots are donors of
  that slot (sound), every donor has an entry (complete), and `ψ cP` is the second phase of `Dk`.
* **`sr2lnkrtTuLl_facts`**: the nodup/bnd/sound/complete facts of `Sr2lnkrtTuLIn` for any
  permutation of `sr2lnkrtTuLlList`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

section csr

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)

/-- The pairs `(entry, donor key)` in emission order. -/
def sr2lnkrtTuLlQ (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    List ((Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ) × ZMod (2 ^ w)) :=
  ent.flatMap fun e =>
    (List.range (sr2lkrtHi csr e.1 - sr2lkrtLo csr e.1)).map fun c => (e, sr2lkrtLk csr e.1 c)

/-- The L record of a pair. -/
def sr2lnkrtTuLlRec (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (ξ ψ : ℕ → ZMod (2 ^ w)) (q : (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ) × ZMod (2 ^ w)) :
    ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ :=
  (q.1.2.1, (q.2 - ξ (F.cls (q.1.1.1, π q.1.1.2.1)).val + ψ q.1.2.2.2).val,
    (q.1.1.1, q.1.1.2.1, q.2), q.1.2.2.1)

/-- The emitted L records. -/
def sr2lnkrtTuLlList (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (ξ ψ : ℕ → ZMod (2 ^ w)) (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ) :=
  (sr2lnkrtTuLlQ csr ent).map (sr2lnkrtTuLlRec π F ξ ψ)

theorem sr2lnkrtTuLl_mem_Q (hLR : Sr2lkrtLR csr) {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)}
    {q : (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ) × ZMod (2 ^ w)} :
    q ∈ sr2lnkrtTuLlQ csr ent ↔ q.1 ∈ ent ∧ q.2 ∈ inst.L q.1.1.1 q.1.1.2.1 := by
  have := sr2lkrt_mem_Q csr hLR (lst := ent.map Prod.fst) (q := (q.1.1, q.2))
  simp only [sr2lnkrtTuLlQ, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, c, hc, rfl⟩
    refine ⟨he, ?_⟩
    have h2 := (sr2lkrt_mem_Q csr hLR (lst := [e.1]) (q := (e.1, sr2lkrtLk csr e.1 c))).1
      (by simp only [sr2lkrtQ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_map, List.mem_range]; exact ⟨c, hc, rfl⟩)
    exact h2.2
  · rintro ⟨he, hl⟩
    obtain ⟨-, x, -, c, hc, h⟩ : True ∧ ∃ x ∈ [q.1.1], ∃ c < sr2lkrtHi csr x - sr2lkrtLo csr x,
        (x, sr2lkrtLk csr x c) = (q.1.1, q.2) := by
      have h3 := (sr2lkrt_mem_Q csr hLR (lst := [q.1.1]) (q := (q.1.1, q.2))).2 ⟨by simp, hl⟩
      simp only [sr2lkrtQ, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
        List.mem_range] at h3
      obtain ⟨c, hc, h⟩ := h3
      exact ⟨trivial, q.1.1, by simp, c, hc, h⟩
    have hx : x = q.1.1 := (Prod.ext_iff.1 h).1
    subst hx
    refine ⟨q.1, he, c, hc, ?_⟩
    exact Prod.ext rfl (Prod.ext_iff.1 h).2

end csr

/-- **The entries of one tuple.** -/
structure Sr2lnkrtTuLlIt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ SB : ℕ) (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) : Prop where
  sound : ∀ e ∈ ent, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.2.1 = SB + (ρ * lab.cJ τ + j') →
    (e.1.1, e.1.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧
      ψ e.2.2.2 = if lab.un τ then 0 else ξ (lab.dcl τ ρ (e.1.1, e.1.2.1))
  complete : ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, ∀ D ∈ sr2ltmDon inst π F lab τ ρ j',
    ∃ e ∈ ent, e.2.1 = SB + (ρ * lab.cJ τ + j') ∧ e.1.1 = D.1 ∧ e.1.2.1 = D.2

section facts

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
  {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {ξ ψ : ℕ → ZMod (2 ^ w)}
  {lab : Sr2ltmLab numR numJ nPv} {τ SB : ℕ} {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)}

theorem sr2lnkrtTuLl_mem (hLR : Sr2lkrtLR csr) {r : ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ} :
    r ∈ sr2lnkrtTuLlList csr π F ξ ψ ent ↔ ∃ e ∈ ent, ∃ l ∈ inst.L e.1.1 e.1.2.1,
      sr2lnkrtTuLlRec π F ξ ψ (e, l) = r := by
  simp only [sr2lnkrtTuLlList, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := (sr2lnkrtTuLl_mem_Q csr hLR).1 hq
    exact ⟨q.1, h1, q.2, h2, rfl⟩
  · rintro ⟨e, he, l, hl, rfl⟩
    exact ⟨(e, l), (sr2lnkrtTuLl_mem_Q csr hLR).2 ⟨he, hl⟩, rfl⟩

/-- **The list facts.** -/
theorem sr2lnkrtTuLl_facts (hLR : Sr2lkrtLR csr) (hI : Sr2lnkrtTuLlIt inst π F ξ ψ lab τ SB ent)
    (hnd : (ent.map fun e => (e.2.1, e.1.1, e.1.2.1)).Nodup)
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)}
    (hperm : LR.Perm (sr2lnkrtTuLlList csr π F ξ ψ ent)) :
    (LR.map fun e => (e.1, e.2.2.1)).Nodup ∧ (∀ e ∈ LR, e.2.1 < 2 ^ w) ∧
    (∀ e ∈ LR, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.1 = SB + (ρ * lab.cJ τ + j') →
      (e.2.2.1.1, e.2.2.1.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧
        e.2.2.1.2.2 ∈ inst.L e.2.2.1.1 e.2.2.1.2.1 ∧
        e.2.1 = (sr2ltmDk π F ξ lab τ ρ (e.2.2.1.1, e.2.2.1.2.1) e.2.2.1.2.2).val) ∧
    (∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, ∀ D ∈ sr2ltmDon inst π F lab τ ρ j',
      ∀ l₀ ∈ inst.L D.1 D.2, ∃ r, (SB + (ρ * lab.cJ τ + j'), (sr2ltmDk π F ξ lab τ ρ D l₀).val,
        (D.1, D.2, l₀), r) ∈ LR) := by
  refine ⟨?_, fun e he => ?_, fun e he ρ hρ j' hj' hs => ?_, fun ρ hρ j' hj' D hD l₀ hl => ?_⟩
  · refine (hperm.map _).nodup_iff.2 ?_
    simp only [sr2lnkrtTuLlList, List.map_map]
    unfold sr2lnkrtTuLlQ
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun e _ => ?_, ?_⟩
    · rw [List.map_map]
      refine List.Nodup.map_on (fun c hc c' hc' h => ?_) List.nodup_range
      simp only [List.mem_range] at hc hc'
      simp only [Function.comp, sr2lnkrtTuLlRec, Prod.mk.injEq] at h
      exact sr2lkrt_lk_inj csr hLR e.1 hc hc' h.2.2.2
    · have hp := List.Nodup.of_map _ hnd
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.1 hnd)
      intro a b ha hb hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro y hy1 hy2
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hy1 hy2
      obtain ⟨c, -, rfl⟩ := hy1
      obtain ⟨c', -, h⟩ := hy2
      simp only [sr2lnkrtTuLlRec, Prod.mk.injEq] at h
      exact hab (by simp only [Prod.mk.injEq]; exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩)
  · obtain ⟨e', -, l, -, rfl⟩ := (sr2lnkrtTuLl_mem hLR).1 (hperm.subset he)
    exact ZMod.val_lt _
  · obtain ⟨e', he', l, hl, rfl⟩ := (sr2lnkrtTuLl_mem hLR).1 (hperm.subset he)
    obtain ⟨hD, hψ⟩ := hI.sound e' he' ρ hρ j' hj' hs
    refine ⟨hD, hl, ?_⟩
    simp only [sr2lnkrtTuLlRec, sr2ltmDk, hψ]
  · obtain ⟨e, he, hs, h1, h2⟩ := hI.complete ρ hρ j' hj' D hD
    obtain ⟨-, hψ⟩ := hI.sound e he ρ hρ j' hj' hs
    refine ⟨e.2.2.1, hperm.mem_iff.2 ((sr2lnkrtTuLl_mem hLR).2 ⟨e, he, l₀, by rw [h1, h2]; exact hl, ?_⟩)⟩
    simp only [sr2lnkrtTuLlRec, sr2ltmDk, hψ, hs, h1, h2]

end facts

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
# Nested kind RAM, wTups: the L records of the RAM record pass (`ModSr2LayNestedKindRamTuLm`)

Prefix `sr2lnkrtTuLm`. Pure.

The generic record pass `sr2lkrtRecs_meets` run on an *entry table* (9 words per entry
`sr2lnkrtTuLmW π F e = [v', j, 0, r, s, 0, 0, cls(v', π j), cP]`) emits the rows
`sr2lnkrtTuLmRow` of `sr2lnkrtTuLlList` (**`sr2lnkrtTuLm_list`**):
`[s, 0, 0, key, v', j, l, r]`.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nPv : ℕ}

/-- `flatMap` over a list as `flatMap` over its indices. -/
theorem sr2lnkrtTuLm_flatMap {α β : Type*} (f : α → List β) (d : α) :
    ∀ l : List α, l.flatMap f = (List.range l.length).flatMap fun q => f (l.getD q d)
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, sr2lnkrtTuLm_flatMap f d l]
    rfl

/-- The 9 table words of an entry. -/
def sr2lnkrtTuLmW (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (e : Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ) : List ℕ :=
  [e.1.1.val, e.1.2.1.val, 0, e.2.2.1, e.2.1, 0, 0, (F.cls (e.1.1, π e.1.2.1)).val, e.2.2.2]

/-- The row of an L record. -/
def sr2lnkrtTuLmRow (r : ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ) : List ℤ :=
  [(r.1 : ℤ), 0, 0, (r.2.1 : ℤ)] ++
    [(r.2.2.1.1.val : ℤ), (r.2.2.1.2.1.val : ℤ), (r.2.2.1.2.2.val : ℤ), (r.2.2.2 : ℤ)]

section

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)

/-- **The record pass emits the L rows.** -/
theorem sr2lnkrtTuLm_list (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ ψ : ℕ → ZMod (2 ^ w))
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ)
    (ph : ℕ → ℤ)
    (hed : ∀ q (hq : q < ent.length), ∀ f < 9, ed q f = (sr2lnkrtTuLmW π F ent[q]).getD f 0)
    (hlo : ∀ q (hq : q < ent.length), lo q = sr2lkrtLo csr ent[q].1 ∧
      hi q = sr2lkrtHi csr ent[q].1)
    (hph : ∀ q (hq : q < ent.length),
      ph (ed q 7) = ((ξ (F.cls (ent[q].1.1, π ent[q].1.2.1)).val).val : ℤ) ∧
      ph (ed q 8) = ((ψ ent[q].2.2.2).val : ℤ)) :
    sr2lkrtRecList ent.length ed lo hi (fun p => μ (csr.L_VAL + p)) ph ((2 ^ w : ℕ) : ℤ) =
      (sr2lnkrtTuLlList csr π F ξ ψ ent).map sr2lnkrtTuLmRow := by
  rcases ent with _ | ⟨e0, ent'⟩
  · rfl
  set ent := e0 :: ent' with hent
  unfold sr2lnkrtTuLlList sr2lnkrtTuLlQ
  rw [List.map_flatMap, sr2lnkrtTuLm_flatMap _ e0 ent]
  unfold sr2lkrtRecList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun q hq => ?_
  rw [List.mem_range] at hq
  rw [List.getD_eq_getElem _ _ hq, List.map_map]
  obtain ⟨h1, h2⟩ := hlo q hq
  rw [h1, h2, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range, ← h1, ← h2] at hc
  obtain ⟨p1, p2⟩ := hph q hq
  have hc' : c < sr2lkrtHi csr ent[q].1 - sr2lkrtLo csr ent[q].1 := by rw [← h1, ← h2]; exact hc
  have hlk := sr2lkrt_lk_val csr hLR ent[q].1 hc'
  have hk := sr2lkrt_key_val (sr2lkrtLk csr ent[q].1 c) (ξ (F.cls (ent[q].1.1, π ent[q].1.2.1)).val)
    (ψ ent[q].2.2.2)
  simp only [sr2lkrtRecOf, sr2lkrtRec, Function.comp_apply, sr2lnkrtTuLmRow, sr2lnkrtTuLlRec,
    hed q hq _ (by norm_num : 4 < 9), hed q hq _ (by norm_num : 5 < 9),
    hed q hq _ (by norm_num : 6 < 9), hed q hq _ (by norm_num : 0 < 9),
    hed q hq _ (by norm_num : 1 < 9), hed q hq _ (by norm_num : 3 < 9), p1, p2, h1]
  rw [← add_assoc, ← hlk, ← hk]
  simp [sr2lnkrtTuLmW]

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


/-!
# Nested kind RAM, wTups: L records, emitted and sorted (`ModSr2LayNestedKindRamTuLa`)

Prefix `sr2lnkrtTuLa`.

**`sr2lnkrtTuLa_meets`**: `sr2lnkrtTuLaBody iRecs iSort`, args
`[nE, EDG, LOFF, LVAL, numJ, PH, 2^w, REC]`: the generic record pass `sr2lkrtRecs_meets`, then
the width-8 sort with workspace `REC + 8m`. For any list `LL` of L records whose rows are the
pass's records (`sr2lkrtRecList … = LL.map sr2lnkrtTuLmRow`, e.g. `sr2lnkrtTuLm_list`), it
returns `m = |LL|` and leaves `Seg μ' REC (LR.map sr2lnkrtTuLmRow).flatten` for a permutation
`LR` of `LL`, monotone in `sr2lnkrtTuFL w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

/-- Args `[nE, EDG, LOFF, LVAL, numJ, PH, W, REC]`; local `8` the record count. -/
def sr2lnkrtTuLaBody (iRecs iSort : ℕ) : Stmt :=
  .call iRecs [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 8 ;;
  .call iSort [v 8, k 8, v 7, v 7 +' k 8 *' v 8] 9 ;;
  .set 0 (v 8)

/-- Time of `sr2lnkrtTuLaBody`. -/
def sr2lnkrtTuLaT (nE m : ℕ) : ℕ :=
  sr2lkrtRecsT nE m + 500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1)) + 100

set_option maxHeartbeats 8000000 in
/-- **L records, emitted and sorted.** -/
theorem sr2lnkrtTuLa_meets {lim : Limits} {P : Program} {p iRecs iE iSort d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuLaBody iRecs iSort))
    (hRecs : P[iRecs]? = some (sr2lkrtRecsBody iE)) (hE : P[iE]? = some sr2lkrtEdgeBody)
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hd : d + 2 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ} {nE EDG LOFF LVAL numJ' PH REC : ℕ}
    (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ)
    (LL : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ))
    (hRL : sr2lkrtRecList nE ed lo hi lv ph ((2 ^ w : ℕ) : ℤ) = LL.map sr2lnkrtTuLmRow)
    (hkb : ∀ e ∈ LL, e.2.1 < 2 ^ w)
    (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word) (hEDG : EDG + 9 * nE ≤ REC)
    (hed : ∀ q < nE, ∀ f < 9, μ (EDG + 9 * q + f) = (ed q f : ℤ) ∧ (ed q f : ℤ) ≤ lim.word)
    (hL : ∀ q < nE, μ (LOFF + ed q 0 * numJ' + ed q 1) = (lo q : ℤ) ∧
      μ (LOFF + ed q 0 * numJ' + ed q 1 + 1) = (hi q : ℤ) ∧ lo q ≤ hi q ∧
      LOFF + ed q 0 * numJ' + ed q 1 + 1 < REC ∧ LVAL + hi q ≤ REC)
    (hlv : ∀ q < nE, ∀ c < hi q - lo q,
      μ (LVAL + lo q + c) = lv (lo q + c) ∧ 0 ≤ lv (lo q + c) ∧ lv (lo q + c) < ((2 ^ w : ℕ) : ℤ))
    (hph : ∀ q < nE, ∀ f ∈ [7, 8], μ (PH + ed q f) = ph (ed q f) ∧ 0 ≤ ph (ed q f) ∧
      ph (ed q f) < ((2 ^ w : ℕ) : ℤ) ∧ PH + ed q f < REC)
    (hsp : REC + 16 * LL.length ≤ lim.space) :
    Meets lim P p d [(nE : ℤ), (EDG : ℤ), (LOFF : ℤ), (LVAL : ℤ), (numJ' : ℤ), (PH : ℤ),
        ((2 ^ w : ℕ) : ℤ), (REC : ℤ)] μ (sr2lnkrtTuLaT nE LL.length) fun r μ' =>
      r = (LL.length : ℤ) ∧
      ∃ LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ), LR.Perm LL ∧
        Seg μ' REC (LR.map sr2lnkrtTuLmRow).flatten ∧
        (∀ i j (hij : i ≤ j) (hj : j < LR.length),
          sr2lnkrtTuFL w (LR[i]'(by omega)) ≤ sr2lnkrtTuFL w LR[j]) ∧
        ∀ x, x < REC ∨ REC + 16 * LL.length ≤ x → μ' x = μ x := by
  have hlen : sr2lkrtS (fun q => hi q - lo q) nE = LL.length := by
    rw [← sr2lkrt_recList_len nE ed lo hi lv ph ((2 ^ w : ℕ) : ℤ), hRL, List.length_map]
  obtain ⟨m, hm⟩ : ∃ m, LL.length = m := ⟨_, rfl⟩
  rw [hm] at hsp hlen ⊢
  have hsw := hS.space_le
  have hc := hS.const_le
  have hW0 : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos w
  have hmw : ((m * 8 : ℕ) : ℤ) ≤ lim.word := by
    have : m * 8 ≤ lim.space := by omega
    have : ((m * 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuLaBody
  have c1 := sr2lkrtRecs_meets (P := P) (d := d + 1) hRecs hE (by omega) (μ := μ) (nE := nE)
    (EDG := EDG) (LOFF := LOFF) (LVAL := LVAL) (numJ := numJ') (PH := PH) (REC := REC)
    (W := ((2 ^ w : ℕ) : ℤ)) ed lo hi lv ph hW0 h2W hsw hEDG hed hL hlv hph (by rw [hlen]; omega)
  rw [hlen] at c1
  refine Ends.callToThen c1 (fun r1 μ1 ⟨hr1, hrec1, hf1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;>
          omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtTuLaT; light_time)
  subst hr1
  have hseg : Seg μ1 REC (LL.map sr2lnkrtTuLmRow).flatten := by
    rw [← hRL]; exact sr2lkrt_recs_seg hrec1
  have hS2 := sr2lkrtSort_meets (P := P) (d := d + 1) hsort hS (m := m) (a := REC)
    (ws := REC + 8 * m) (rows := LL.map sr2lnkrtTuLmRow) (by rw [List.length_map, hm])
    (fun r hr => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl) hseg (by omega) (by omega) hmw
  refine Ends.callToThen hS2 (fun r2 μ2 ⟨hk2, hseg2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, abs_le, Expr.Safe, Expr.val,
          Op.eval] <;> push_cast <;> omega,
      by simp [frame, Expr.val, Op.eval]⟩ (by omega)
    (by unfold sr2lnkrtTuLaT; light_time)
  obtain ⟨LR, hsorted, hperm, hmono⟩ := sr2lnkrtTu_sort
    (fun e : ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ => e.1) (fun e => e.2.1)
    (fun e => [(e.2.2.1.1.val : ℤ), (e.2.2.1.2.1.val : ℤ), (e.2.2.1.2.2.val : ℤ), (e.2.2.2 : ℤ)])
    (2 ^ w) LL hkb
  have hrow : (fun e : ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ =>
      [(e.1 : ℤ), 0, 0, (e.2.1 : ℤ)] ++ [(e.2.2.1.1.val : ℤ), (e.2.2.1.2.1.val : ℤ),
        (e.2.2.1.2.2.val : ℤ), (e.2.2.2 : ℤ)]) = sr2lnkrtTuLmRow := rfl
  rw [hrow] at hsorted
  rw [hsorted] at hseg2
  refine Ends.setTo ((m : ℕ) : ℤ) ?_ (by simp [frame, abs_le])
    (by unfold sr2lnkrtTuLaT; light_time)
  refine ⟨by simp [frame], LR, hperm, hseg2, fun i j hij hj => ?_, fun x hx => ?_⟩
  · have := hmono i j hij hj
    unfold sr2lnkrtTuFL
    exact_mod_cast this
  · show μ2 x = μ x
    rw [hk2 x (by omega) (by omega), hf1 x (by omega)]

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
# Nested kind RAM, wTups: `Sr2lnkrtTuLIn` from the RAM passes (`ModSr2LayNestedKindRamTuGlL`)

Prefix `sr2lnkrtTu`.

**`sr2lnkrtTu_lIn_of`** assembles the L bundle `Sr2lnkrtTuLIn` of one tuple from
* the pure facts of the (sorted, global) L record list `LR` and its monotone combined key;
* the group pass `sr2lkrtGp_meets` on the rows `[s, 0, 0, k, v', j, l₀, r]` (slot `s`, key `k`);
* `LO[idx] = OFF[SB + idx] − OFF[SB]` with `OFF` the prefix sums of `CNT`;
* the donor words `LPG` (from the pass) and the `RPB` tables.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- Slot of L record `i`. -/
def sr2lnkrtTuSlL {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (i : ℕ) : ℕ := (LR.map (·.1)).getD i 0

/-- Key of L record `i`. -/
def sr2lnkrtTuKkL {β : Type*} (LR : List (ℕ × ℕ × β × ℕ)) (i : ℕ) : ℕ := (LR.map (·.2.1)).getD i 0

theorem sr2lnkrtTu_slL_get {β : Type*} {LR : List (ℕ × ℕ × β × ℕ)} {i : ℕ} (hi : i < LR.length) :
    sr2lnkrtTuSlL LR i = LR[i].1 := by
  simp [sr2lnkrtTuSlL, List.getD_eq_getElem?_getD, hi]

theorem sr2lnkrtTu_kkL_get {β : Type*} {LR : List (ℕ × ℕ × β × ℕ)} {i : ℕ} (hi : i < LR.length) :
    sr2lnkrtTuKkL LR i = LR[i].2.1 := by
  simp [sr2lnkrtTuKkL, List.getD_eq_getElem?_getD, hi]

/-- **The L bundle from the RAM passes.** -/
theorem sr2lnkrtTu_lIn_of {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {nP τ SB : ℕ}
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {μ : ℕ → ℤ}
    {KEYS GOFF LPG APL LO : ℕ}
    (hnd : (LR.map fun e => (e.1, e.2.2.1)).Nodup) (hbnd : ∀ e ∈ LR, e.2.1 < 2 ^ w)
    (hsound : ∀ e ∈ LR, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.1 = SB + (ρ * lab.cJ τ + j') →
      (e.2.2.1.1, e.2.2.1.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧
        e.2.2.1.2.2 ∈ inst.L e.2.2.1.1 e.2.2.1.2.1 ∧
        e.2.1 = (sr2ltmDk π F ξ lab τ ρ (e.2.2.1.1, e.2.2.1.2.1) e.2.2.1.2.2).val)
    (hcomplete : ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, ∀ D ∈ sr2ltmDon inst π F lab τ ρ j',
      ∀ l₀ ∈ inst.L D.1 D.2, ∃ r, (SB + (ρ * lab.cJ τ + j'), (sr2ltmDk π F ξ lab τ ρ D l₀).val,
        (D.1, D.2, l₀), r) ∈ LR)
    (hmono : ∀ i j (hij : i ≤ j) (hj : j < LR.length),
      sr2lnkrtTuFL w (LR[i]'(by omega)) ≤ sr2lnkrtTuFL w LR[j])
    (hK : ∀ i < LR.length, sr2lkrtSt (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i →
      μ (KEYS + sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i) = (sr2lnkrtTuKkL LR i : ℤ) ∧
      μ (GOFF + sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i) = (i : ℤ))
    (hGm : μ (GOFF + sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) LR.length) =
      (LR.length : ℤ))
    (hlpg : ∀ j (hj : j < LR.length), μ (LPG + 4 * j) = (LR[j].2.2.1.1.val : ℤ) ∧
      μ (LPG + 4 * j + 1) = (LR[j].2.2.1.2.1.val : ℤ) ∧
      μ (LPG + 4 * j + 2) = (LR[j].2.2.1.2.2.val : ℤ) ∧
      μ (LPG + 4 * j + 3) = ((APL + LR[j].2.2.2 : ℕ) : ℤ))
    (hrpb : ∀ e ∈ LR, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.1 = SB + (ρ * lab.cJ τ + j') →
      ∀ g, (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
        μ (APL + e.2.2.2 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.2.2.1.1, e.2.2.1.2.1) g))
    (hLO : ∀ idx ≤ lab.cR τ * lab.cJ τ, μ (LO + idx) =
      ((sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) r LR.length)
          (SB + idx) -
        sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) r LR.length)
          SB : ℕ) : ℤ)) :
    Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO := by
  have hM : ∀ i < LR.length, sr2lnkrtTuKkL LR i < 2 ^ w := by
    intro i hi
    rw [sr2lnkrtTu_kkL_get hi]
    exact hbnd _ (List.getElem_mem hi)
  have hzf : ∀ i < LR.length, sr2lnkrtTuZL w LR i =
      ((sr2lnkrtTuSlL LR i * 2 ^ w + sr2lnkrtTuKkL LR i : ℕ) : ℤ) := by
    intro i hi
    rw [sr2lnkrtTu_zL_get hi, sr2lnkrtTu_slL_get hi, sr2lnkrtTu_kkL_get hi]
    rfl
  have hz : Sr2lkrtMono (sr2lnkrtTuZL w LR) LR.length := by
    intro i j hij hj
    rw [sr2lnkrtTu_zL_get (by omega), sr2lnkrtTu_zL_get hj]
    exact_mod_cast hmono i j hij hj
  obtain ⟨hGc, hg⟩ := sr2lnkrtTu_gp_groups hM hzf hz hK hGm
  have hpre := sr2lnkrtTu_pre_gh hM hzf hz
  refine ⟨hnd, hbnd, hsound, hcomplete, hz, fun g hgl => ?_, fun g hgl => ⟨(hg g hgl).2.1, (hg g hgl).2.2⟩,
    ?_, hlpg, hrpb, fun idx hidx => ?_⟩
  · rw [(hg g hgl).1]
  · have h := hGm; rw [hGc] at h; exact h
  · rw [hLO idx hidx, hpre, hpre]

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
# Nested kind RAM, wTups: the global L phase (`ModSr2LayNestedKindRamTuLp`)

Prefix `sr2lnkrtTuLp`.

**`sr2lnkrtTuLp_meets`**: `sr2lnkrtTuLpBody iLa iEb`, args
`[nE, EDG, LOFF, LVAL, numJ, PH, 2^w, REC, nS]`: L records emitted and sorted
(`sr2lnkrtTuLa_meets`), then the group pass with slot offsets at `KEYS = REC + 16m`
(`sr2lnkrtTuEb_meets`, `APL = 0`, so record word 7 must be the absolute RPB address). Returns
`m`. Afterwards `Sr2lnkrtTuLG w nS μ' REC LR` for a monotone permutation `LR` of `LL`.
Addresses: `KEYS = REC + 16m`, `GOFF = KEYS + m`, `LPG = KEYS + 2m + 1 + nS`,
`OFF = KEYS + 6m + 1 + 2nS`; end `sr2lnkrtTuLpEnd REC m nS = REC + 22m + 8 + 3nS`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

def sr2lnkrtTuLpEnd (REC m nS : ℕ) : ℕ := REC + 22 * m + 8 + 3 * nS

/-- **The global L data** in memory, for the sorted list `LR`. -/
structure Sr2lnkrtTuLG (nS : ℕ) (μ : ℕ → ℤ) (REC : ℕ)
    (LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)) : Prop where
  key : ∀ i < LR.length, sr2lkrtSt (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i →
    μ (REC + 16 * LR.length + sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i) =
      (sr2lnkrtTuKkL LR i : ℤ) ∧
    μ (REC + 16 * LR.length + LR.length + sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) i) =
      (i : ℤ)
  gm : μ (REC + 16 * LR.length + LR.length +
      sr2lkrtGc (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) LR.length) = (LR.length : ℤ)
  off : ∀ s ≤ nS, μ (REC + 16 * LR.length + 6 * LR.length + 1 + 2 * nS + s) =
    (sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) r LR.length) s : ℤ)
  lpg : ∀ j (hj : j < LR.length),
    μ (REC + 16 * LR.length + 2 * LR.length + 1 + nS + 4 * j) = (LR[j].2.2.1.1.val : ℤ) ∧
    μ (REC + 16 * LR.length + 2 * LR.length + 1 + nS + 4 * j + 1) =
      (LR[j].2.2.1.2.1.val : ℤ) ∧
    μ (REC + 16 * LR.length + 2 * LR.length + 1 + nS + 4 * j + 2) =
      (LR[j].2.2.1.2.2.val : ℤ) ∧
    μ (REC + 16 * LR.length + 2 * LR.length + 1 + nS + 4 * j + 3) = ((0 + LR[j].2.2.2 : ℕ) : ℤ)

/-- Args `[nE, EDG, LOFF, LVAL, numJ, PH, W, REC, nS]`; locals `9` the record count, `10`
KEYS. -/
def sr2lnkrtTuLpBody (iLa iEb : ℕ) : Stmt :=
  .call iLa [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 9 ;;
  .set 10 (v 7 +' k 16 *' v 9) ;;
  .call iEb [v 9, v 7, v 8, v 10] 11 ;;
  .set 0 (v 9)

/-- Time of `sr2lnkrtTuLpBody`. -/
def sr2lnkrtTuLpT (nE m nS : ℕ) : ℕ := sr2lnkrtTuLaT nE m + sr2lnkrtTuEbT m nS + 100

set_option maxHeartbeats 16000000 in
/-- **The global L phase.** -/
theorem sr2lnkrtTuLp_meets {lim : Limits} {P : Program}
    {p iLa iEb iRecs iE iSort iFill iGp iPsd d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuLpBody iLa iEb))
    (hLa : P[iLa]? = some (sr2lnkrtTuLaBody iRecs iSort))
    (hEb : P[iEb]? = some (sr2lnkrtTuEbBody iFill iGp iPsd))
    (hRecs : P[iRecs]? = some (sr2lkrtRecsBody iE)) (hE : P[iE]? = some sr2lkrtEdgeBody)
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hF : P[iFill]? = some sr2lkrtFillBody) (hGp : P[iGp]? = some sr2lkrtGpBody)
    (hPsd : P[iPsd]? = some sr2lkrtPsdBody)
    (hd : d + 3 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ} {nE EDG LOFF LVAL numJ' PH REC nS : ℕ}
    (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ)
    (LL : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ))
    (hRL : sr2lkrtRecList nE ed lo hi lv ph ((2 ^ w : ℕ) : ℤ) = LL.map sr2lnkrtTuLmRow)
    (hkb : ∀ e ∈ LL, e.2.1 < 2 ^ w ∧ e.1 < nS ∧ (e.2.2.2 : ℤ) ≤ lim.word)
    (hRw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word)
    (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word) (hEDG : EDG + 9 * nE ≤ REC)
    (hed : ∀ q < nE, ∀ f < 9, μ (EDG + 9 * q + f) = (ed q f : ℤ) ∧ (ed q f : ℤ) ≤ lim.word)
    (hL : ∀ q < nE, μ (LOFF + ed q 0 * numJ' + ed q 1) = (lo q : ℤ) ∧
      μ (LOFF + ed q 0 * numJ' + ed q 1 + 1) = (hi q : ℤ) ∧ lo q ≤ hi q ∧
      LOFF + ed q 0 * numJ' + ed q 1 + 1 < REC ∧ LVAL + hi q ≤ REC)
    (hlv : ∀ q < nE, ∀ c < hi q - lo q,
      μ (LVAL + lo q + c) = lv (lo q + c) ∧ 0 ≤ lv (lo q + c) ∧ lv (lo q + c) < ((2 ^ w : ℕ) : ℤ))
    (hph : ∀ q < nE, ∀ f ∈ [7, 8], μ (PH + ed q f) = ph (ed q f) ∧ 0 ≤ ph (ed q f) ∧
      ph (ed q f) < ((2 ^ w : ℕ) : ℤ) ∧ PH + ed q f < REC)
    (hsp : sr2lnkrtTuLpEnd REC LL.length nS ≤ lim.space) :
    Meets lim P p d [(nE : ℤ), (EDG : ℤ), (LOFF : ℤ), (LVAL : ℤ), (numJ' : ℤ), (PH : ℤ),
        ((2 ^ w : ℕ) : ℤ), (REC : ℤ), (nS : ℤ)] μ (sr2lnkrtTuLpT nE LL.length nS) fun r μ' =>
      r = (LL.length : ℤ) ∧
      ∃ LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ), LR.Perm LL ∧
        (∀ i j (hij : i ≤ j) (hj : j < LR.length),
          sr2lnkrtTuFL w (LR[i]'(by omega)) ≤ sr2lnkrtTuFL w LR[j]) ∧
        Sr2lnkrtTuLG nS μ' REC LR ∧
        ∀ x, x < REC ∨ sr2lnkrtTuLpEnd REC LL.length nS ≤ x → μ' x = μ x := by
  obtain ⟨m, hm⟩ : ∃ m, LL.length = m := ⟨_, rfl⟩
  rw [hm]
  rw [hm] at hsp
  unfold sr2lnkrtTuLpEnd at hsp
  have hsw := hS.space_le
  have hc := hS.const_le
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hspZ : ((REC + 22 * m + 8 + 3 * nS : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuLpBody
  have c1 := sr2lnkrtTuLa_meets (P := P) (d := d + 1) hLa hRecs hE hsort (by omega) hS ed lo hi
    lv ph LL hRL (fun e he => (hkb e he).1) h2W hEDG hed hL hlv hph (by rw [hm]; omega)
  rw [hm] at c1
  refine Ends.callToThen c1 (fun r1 μ1 ⟨hr1, LR, hperm, hseg1, hmono, hf1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;>
          push_cast <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtTuLpT; light_time)
  subst hr1
  have hlen : LR.length = m := by rw [hperm.length_eq, hm]
  subst hlen
  have hmem : ∀ i (hi : i < LR.length), LR[i] ∈ LL := fun i hi => hperm.subset (List.getElem_mem hi)
  have hrow : ∀ i (hi : i < LR.length), ∀ f < 8,
      μ1 (REC + 8 * i + f) = (sr2lnkrtTuLmRow LR[i]).getD f 0 := fun i hi f hf => by
    rw [sr2lkrt_seg_row hseg1 (fun r hr => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl)
      (by rw [List.length_map]; exact hi) hf, List.getElem_map]
  have hWw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by linarith
  have hwd : ∀ i (hi : i < LR.length), ∀ f < 4, 0 ≤ μ1 (REC + 8 * i + 4 + f) ∧
      μ1 (REC + 8 * i + 4 + f) ≤ lim.word := fun i hi f hf => by
    obtain ⟨b1, b2, b3⟩ := hkb _ (hmem i hi)
    rw [show REC + 8 * i + 4 + f = REC + 8 * i + (4 + f) by ring, hrow i hi _ (by omega)]
    have h1 : ((LR[i].2.2.1.1.val : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast LR[i].2.2.1.1.isLt.le) hRw.1
    have h2 : ((LR[i].2.2.1.2.1.val : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast LR[i].2.2.1.2.1.isLt.le) hRw.2
    have h3 : ((LR[i].2.2.1.2.2.val : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (ZMod.val_lt LR[i].2.2.1.2.2).le) hWw
    interval_cases f <;> simp [sr2lnkrtTuLmRow, -ZMod.natCast_val] <;> omega
  refine Ends.setToThen (((REC + 16 * LR.length : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuLpT; light_time)
  have c2 := sr2lnkrtTuEb_meets (P := P) (d := d + 1) hEb hF hGp hPsd (by omega) hsw (by omega)
    (μ := μ1) (m := LR.length) (REC := REC) (nS := nS) (KEYS := REC + 16 * LR.length)
    (sl := sr2lnkrtTuSlL LR) (kk := sr2lnkrtTuKkL LR) (by omega)
    (by unfold sr2lnkrtTuEbEnd; omega)
    (fun i hi => by
      obtain ⟨b1, b2, b3⟩ := hkb _ (hmem i hi)
      have e0 := hrow i hi 0 (by norm_num)
      have e3 := hrow i hi 3 (by norm_num)
      simp only [add_zero, sr2lnkrtTuLmRow] at e0 e3
      refine ⟨by rw [e0, sr2lnkrtTu_slL_get hi]; rfl, by rw [e3, sr2lnkrtTu_kkL_get hi]; rfl,
        by rw [sr2lnkrtTu_slL_get hi]; exact b2, ?_⟩
      rw [sr2lnkrtTu_kkL_get hi]
      exact le_trans (by exact_mod_cast b1.le) hWw)
    (fun i hi r hr => by
      obtain ⟨h1, h2⟩ := hwd i hi r (by omega)
      rw [abs_le]; constructor <;> omega)
    (fun i hi => hwd i hi 3 (by norm_num))
  refine Ends.callToThen c2 (fun r2 μ2 ⟨hr2, hK2, hG2, hC2, hL2, hA2, hO2, hf2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> push_cast <;>
          omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuLpT; light_time)
  refine Ends.setTo ((LR.length : ℕ) : ℤ) ?_ (by simp [frame, setLocal, abs_le])
    (by unfold sr2lnkrtTuLpT; light_time)
  unfold sr2lnkrtTuEbGo sr2lnkrtTuEbLp sr2lnkrtTuEbOf at *
  refine ⟨by simp [frame, setLocal], LR, hperm, hmono, ⟨fun i hi hs => hK2 i hi hs, hG2, hO2,
    fun j hj => ?_⟩, fun x hx => ?_⟩
  · have a0 := hL2 j hj 0 (by norm_num)
    have a1 := hL2 j hj 1 (by norm_num)
    have a2 := hL2 j hj 2 (by norm_num)
    have a3 := hA2 j hj
    rw [show REC + 8 * j + 4 + 0 = REC + 8 * j + 4 by ring, hrow j hj 4 (by norm_num)] at a0
    rw [show REC + 8 * j + 4 + 1 = REC + 8 * j + 5 by ring, hrow j hj 5 (by norm_num)] at a1
    rw [show REC + 8 * j + 4 + 2 = REC + 8 * j + 6 by ring, hrow j hj 6 (by norm_num)] at a2
    rw [hrow j hj 7 (by norm_num)] at a3
    simp only [add_zero] at a0
    dsimp only
    rw [a0, a1, a2, a3]
    simp [sr2lnkrtTuLmRow, -ZMod.natCast_val]
  · show μ2 x = μ x
    unfold sr2lnkrtTuLpEnd at hx
    rcases hx with hx | hx
    · rw [hf2 x (Or.inl (by omega)), hf1 x (Or.inl hx)]
    · rw [hf2 x (Or.inr (by unfold sr2lnkrtTuEbEnd; omega)), hf1 x (Or.inr (by omega))]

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
# Nested kind RAM, wTups: the L part of one tuple (`ModSr2LayNestedKindRamTuLx`)

Prefix `sr2lnkrtTuLx`. Pure.

**`sr2lnkrtTuLx_lIn`**: after the global L phase (`Sr2lnkrtTuLG`, `LR` a monotone permutation of
`sr2lnkrtTuLlList csr π F ξ ψ ent`), a tuple whose entries satisfy `Sr2lnkrtTuLlIt`, whose RPB
words are right, and whose `LO` table is the shift `LO[idx] = OFF[SB + idx] − OFF[SB]`
(`idx ≤ cR·cJ`) has `Sr2lnkrtTuLIn` with `KEYS = REC + 16m`, `GOFF = KEYS + m`,
`LPG = KEYS + 2m + 1 + nS`, `APL = 0`.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nPv : ℕ}

/-- **The L part of one tuple.** -/
theorem sr2lnkrtTuLx_lIn {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
    {rd : Sr2lcRd numI w} {ξ ψ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv}
    {nP τ SB nS REC LO : ℕ} {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)}
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {μ : ℕ → ℤ}
    (hLR : Sr2lkrtLR csr) (hI : Sr2lnkrtTuLlIt inst π F ξ ψ lab τ SB ent)
    (hnd : (ent.map fun e => (e.2.1, e.1.1, e.1.2.1)).Nodup)
    (hperm : LR.Perm (sr2lnkrtTuLlList csr π F ξ ψ ent))
    (hmono : ∀ i j (hij : i ≤ j) (hj : j < LR.length),
      sr2lnkrtTuFL w (LR[i]'(by omega)) ≤ sr2lnkrtTuFL w LR[j])
    (hG : Sr2lnkrtTuLG nS μ REC LR) (hSB : SB + lab.cR τ * lab.cJ τ ≤ nS)
    (hrpb : ∀ e ∈ ent, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.2.1 = SB + (ρ * lab.cJ τ + j') →
      ∀ g, (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
        μ (e.2.2.1 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.1.1, e.1.2.1) g))
    (hLO : ∀ idx ≤ lab.cR τ * lab.cJ τ, μ (LO + idx) =
      μ (REC + 16 * LR.length + 6 * LR.length + 1 + 2 * nS + (SB + idx)) -
        μ (REC + 16 * LR.length + 6 * LR.length + 1 + 2 * nS + SB)) :
    Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ (REC + 16 * LR.length)
      (REC + 16 * LR.length + LR.length) (REC + 16 * LR.length + 2 * LR.length + 1 + nS) 0 LO := by
  obtain ⟨hnd', hbnd, hsound, hcomplete⟩ := sr2lnkrtTuLl_facts hLR hI hnd hperm
  refine sr2lnkrtTu_lIn_of hnd' hbnd hsound hcomplete hmono hG.key hG.gm hG.lpg
    (fun e he ρ hρ j' hj' hs g hg => ?_) (fun idx hidx => ?_)
  · obtain ⟨e', he', l, -, rfl⟩ := (sr2lnkrtTuLl_mem hLR).1 (hperm.subset he)
    simp only [sr2lnkrtTuLlRec, zero_add] at hs ⊢
    exact hrpb e' he' ρ hρ j' hj' hs g hg
  · rw [hLO idx hidx, hG.off _ (by omega), hG.off _ (by omega),
      Nat.cast_sub (sr2lkrtPre_mono _ (by omega))]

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
# Nested kind RAM, wTups: one multi-receiver tuple in memory (`ModSr2LayNestedKindRamTuAt`)

Prefix `sr2lnkrtTu`. This file is generic over `Sr2ltmLab`.

**`sr2lnkrtTu_tupAt`** proves `Sr2TupAt μ H (sr2ltmTup inst π F rd ξ lab nP τ)` from four inputs:
* the E pass data (`Sr2lnkrtTuEIn`, ModSr2LayNestedKindRamTuAtE);
* the L pass data (`Sr2lnkrtTuLIn`, ModSr2LayNestedKindRamTuAtL);
* the `T` table `T[i·cJ + j'] = T(i, jOf τ j')`, with `0` at a dead name;
* the crossing counts `SIG`.

The 16 header words are `pop, cR, numI, cJ, T, EO, EIg + hE, EDg + hE, LO, KEYS + hL, EPO + hE, EP,
GOFF + hL, LPG, SIG, nSig`. Here `hE = #{E groups below row RB}` and `hL = #{L groups below slot SB}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

set_option maxHeartbeats 8000000 in
/-- **One multi-receiver tuple in memory.** -/
theorem sr2lnkrtTu_tupAt {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {nP τ : ℕ} {μ : ℕ → ℤ}
    {RB : ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {EO EIg EDg EPO EP : ℕ}
    (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP)
    {SB : ℕ} {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)}
    {KEYS GOFF LPG APL LO : ℕ}
    (hL : Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO)
    {H T SIG : ℕ}
    (hT : ∀ (i : Fin numI) (j' : Fin (lab.cJ τ)), μ (T + i.val * lab.cJ τ + j'.val) =
      ((((lab.jOf τ j'.val).map (inst.T i)).getD 0).val : ℤ))
    (hSIG : ∀ q (hq : q < (lab.sig τ).length), μ (SIG + q) = ((lab.sig τ)[q] : ℤ))
    (hH : μ H = (lab.pop τ : ℤ) ∧ μ (H + 1) = (lab.cR τ : ℤ) ∧ μ (H + 2) = (numI : ℤ) ∧
      μ (H + 3) = (lab.cJ τ : ℤ) ∧ μ (H + 4) = (T : ℤ) ∧ μ (H + 5) = (EO : ℤ) ∧
      μ (H + 6) = ((EIg + sr2lnkrtTuCE numI w ER RB : ℕ) : ℤ) ∧
      μ (H + 7) = ((EDg + sr2lnkrtTuCE numI w ER RB : ℕ) : ℤ) ∧ μ (H + 8) = (LO : ℤ) ∧
      μ (H + 9) = ((KEYS + sr2lnkrtTuCL w LR SB : ℕ) : ℤ) ∧
      μ (H + 10) = ((EPO + sr2lnkrtTuCE numI w ER RB : ℕ) : ℤ) ∧ μ (H + 11) = (EP : ℤ) ∧
      μ (H + 12) = ((GOFF + sr2lnkrtTuCL w LR SB : ℕ) : ℤ) ∧ μ (H + 13) = (LPG : ℤ) ∧
      μ (H + 14) = (SIG : ℤ) ∧ μ (H + 15) = ((lab.sig τ).length : ℤ)) :
    Sr2TupAt μ H (sr2ltmTup inst π F rd ξ lab nP τ) := by
  obtain ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15⟩ := hH
  have hLb : ∀ idx, sr2lnkrtTuCL w LR SB ≤ sr2lnkrtTuCL w LR (SB + idx) := fun idx => sr2lnkrtTu_cnt_mono (by omega)
  -- local donor positions of slot `(ρ, j')`
  have hloc : ∀ (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (p : ℕ),
      sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val)) - sr2lnkrtTuCL w LR SB ≤ p →
      p < sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val + 1)) - sr2lnkrtTuCL w LR SB →
      sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val)) ≤ sr2lnkrtTuCL w LR SB + p ∧
        sr2lnkrtTuCL w LR SB + p < sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val) + 1) := by
    intro ρ j' p h1 h2
    have b1 := hLb (ρ.val * lab.cJ τ + j'.val)
    rw [show SB + (ρ.val * lab.cJ τ + j'.val + 1) = SB + (ρ.val * lab.cJ τ + j'.val) + 1 by ring]
      at h2
    omega
  let csr' : SrListCsr (sr2ltmInst inst π F rd ξ lab τ) μ :=
    { T_TAB := T, E_OFF := EO, E_I := EIg + sr2lnkrtTuCE numI w ER RB, E_D := EDg + sr2lnkrtTuCE numI w ER RB, L_OFF := LO,
      L_VAL := KEYS + sr2lnkrtTuCL w LR SB
      eOff := sr2lnkrtTuEOff numI w ER RB
      eI := sr2lnkrtTuEI rd ER RB
      eD := sr2lnkrtTuED numI w ER RB
      lOff := fun idx => sr2lnkrtTuCL w LR (SB + idx) - sr2lnkrtTuCL w LR SB
      hT := fun i j' => hT i j'
      heOff_zero := by unfold sr2lnkrtTuEOff; rw [Nat.add_zero, Nat.sub_self]
      heOff_mono := fun v _ => Nat.sub_le_sub_right (sr2lnkrtTu_cnt_mono (by omega)) _
      heOff_mem := fun v hv => hE.eo v hv
      he_mem := fun p hp => sr2lnkrtTu_e_mem hE hp
      he_sound := fun v p h1 h2 => sr2lnkrtTu_e_sound hE v.isLt h1 h2
      he_nodup := fun v p₁ p₂ a1 b1 a2 b2 hi hd => sr2lnkrtTu_e_nodup hE v.isLt a1 b1 a2 b2 hi hd
      he_complete := fun v i d hd => sr2lnkrtTu_e_complete hE v.isLt i d hd
      hlOff_zero := by
        show sr2lnkrtTuCL w LR (SB + 0) - _ = 0
        rw [Nat.add_zero, Nat.sub_self]
      hlOff_mono := fun idx _ => Nat.sub_le_sub_right (sr2lnkrtTu_cnt_mono (by omega)) _
      hlOff_mem := hL.lo
      hl_len := by
        intro ρ j'
        show (sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val + 1)) - _) -
          (sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val)) - _) ≤ 2 ^ w
        have b1 := hLb (ρ.val * lab.cJ τ + j'.val)
        have := sr2lnkrtTu_slot_card (sr2lnkrtTuZL w LR) LR.length (2 ^ w)
          (SB + (ρ.val * lab.cJ τ + j'.val))
        rw [show SB + (ρ.val * lab.cJ τ + j'.val + 1) = SB + (ρ.val * lab.cJ τ + j'.val) + 1 by ring]
        have e1 : sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val) + 1) =
          sr2lnkrtTuCnt (sr2lnkrtTuZL w LR) LR.length (2 ^ w)
            (SB + (ρ.val * lab.cJ τ + j'.val) + 1) := rfl
        have e2 : sr2lnkrtTuCL w LR (SB + (ρ.val * lab.cJ τ + j'.val)) =
          sr2lnkrtTuCnt (sr2lnkrtTuZL w LR) LR.length (2 ^ w)
            (SB + (ρ.val * lab.cJ τ + j'.val)) := rfl
        omega
      hl_sorted := by
        intro ρ j' p₁ p₂ a b c
        obtain ⟨u1, u2⟩ := hloc ρ j' p₁ a (by omega)
        obtain ⟨v1, v2⟩ := hloc ρ j' p₂ (by omega) c
        obtain ⟨g1, -, -, k1, -⟩ := sr2lnkrtTu_l_grp hL u1 u2
        obtain ⟨g2, -, -, k2, -⟩ := sr2lnkrtTu_l_grp hL v1 v2
        show μ (KEYS + sr2lnkrtTuCL w LR SB + p₁) < μ (KEYS + sr2lnkrtTuCL w LR SB + p₂)
        rw [add_assoc, add_assoc, k1, k2]
        have := sr2lkrt_zl_lt (z := sr2lnkrtTuZL w LR) (m := LR.length)
          (show sr2lnkrtTuCL w LR SB + p₁ < sr2lnkrtTuCL w LR SB + p₂ by omega) g2
        show sr2lkrtZl _ _ _ - _ < sr2lkrtZl _ _ _ - _
        linarith
      hl_mem_iff := by
        intro ρ j' l
        show l ∈ sr2ltmL inst π F ξ lab τ ρ.val j'.val ↔ _
        have b1 := hLb (ρ.val * lab.cJ τ + j'.val)
        constructor
        · intro hl
          simp only [sr2ltmL, mem_biUnion, mem_image] at hl
          obtain ⟨D, hD, l₀, hl₀, rfl⟩ := hl
          obtain ⟨r, hmem⟩ := hL.complete ρ ρ.isLt j' j'.isLt D hD l₀ hl₀
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
          obtain ⟨g, c1, c2, hzg⟩ := sr2lnkrtTu_l_find hL hj
          simp only [hjeq] at c1 c2 hzg
          obtain ⟨-, -, -, k, -⟩ := sr2lnkrtTu_l_grp hL c1 c2
          refine ⟨g - sr2lnkrtTuCL w LR SB, by omega, by
            rw [show SB + (ρ.val * lab.cJ τ + j'.val + 1) =
              SB + (ρ.val * lab.cJ τ + j'.val) + 1 by ring]; omega, ?_⟩
          show μ (KEYS + sr2lnkrtTuCL w LR SB + (g - sr2lnkrtTuCL w LR SB)) = _
          rw [show KEYS + sr2lnkrtTuCL w LR SB + (g - sr2lnkrtTuCL w LR SB) = KEYS + g by omega, k]
          have hzg' : sr2lkrtZl (sr2lnkrtTuZL w LR) LR.length g = _ := hzg
          show sr2lkrtZl _ _ _ - _ = _
          rw [hzg', sr2lnkrtTuFL]; push_cast; ring
        · rintro ⟨p, a, b, hp⟩
          obtain ⟨u1, u2⟩ := hloc ρ j' p a b
          obtain ⟨-, s1, s2, k, hrec⟩ := sr2lnkrtTu_l_grp hL u1 u2
          have hst : sr2lnkrtTuStL w LR (sr2lnkrtTuCL w LR SB + p) < LR.length := by omega
          obtain ⟨r1, r2⟩ := hrec _ hst le_rfl s1
          obtain ⟨c1, c2, c3⟩ := hL.sound _ (List.getElem_mem hst) ρ ρ.isLt j' j'.isLt r1
          simp only [sr2ltmL, mem_biUnion, mem_image]
          refine ⟨_, c1, _, c2, ?_⟩
          apply ZMod.val_injective
          have hp' : μ (KEYS + (sr2lnkrtTuCL w LR SB + p)) = (l.val : ℤ) := by rw [← add_assoc]; exact hp
          rw [k, ← r2] at hp'
          rw [← c3]; exact_mod_cast hp' }
  refine ⟨csr', EPO + sr2lnkrtTuCE numI w ER RB, EP, GOFF + sr2lnkrtTuCL w LR SB, LPG, SIG, sr2lnkrtTuEpOff μ EPO (sr2lnkrtTuCE numI w ER RB),
    fun p => (μ (GOFF + sr2lnkrtTuCL w LR SB + p)).toNat, H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12,
    H13, H14, H15, hSIG, ?_, ?_, ?_, ?_⟩
  · -- read preimage offsets
    intro p hp
    have hp' : p ≤ sr2lnkrtTuCE numI w ER (RB + lab.cR τ) - sr2lnkrtTuCE numI w ER RB := hp
    clear hp
    have hle : sr2lnkrtTuCE numI w ER (RB + lab.cR τ) ≤ sr2lnkrtTuGE numI w ER :=
      sr2lnkrtTu_cnt_le _
    have hmo : sr2lnkrtTuCE numI w ER RB ≤ sr2lnkrtTuCE numI w ER (RB + lab.cR τ) :=
      sr2lnkrtTu_cnt_mono (by omega)
    have h0 : 0 ≤ μ (EPO + sr2lnkrtTuCE numI w ER RB + p) := by
      rcases Nat.lt_or_ge (sr2lnkrtTuCE numI w ER RB + p) (sr2lnkrtTuGE numI w ER) with h | h
      · rw [add_assoc, (hE.epo _ h).1]; exact Int.natCast_nonneg _
      · rw [add_assoc, show sr2lnkrtTuCE numI w ER RB + p = sr2lnkrtTuGE numI w ER by omega, hE.epoEnd]
        exact Int.natCast_nonneg _
    show μ (EPO + sr2lnkrtTuCE numI w ER RB + p) = ((μ (EPO + sr2lnkrtTuCE numI w ER RB + p)).toNat : ℤ)
    exact (Int.toNat_of_nonneg h0).symm
  · -- read preimages
    intro ρ p h1 h2
    exact sr2lnkrtTu_e_pre hE ρ.isLt h1 h2
  · -- donor offsets
    intro p hp
    have hp' : p ≤ sr2lnkrtTuCL w LR (SB + lab.cR τ * lab.cJ τ) - sr2lnkrtTuCL w LR SB := hp
    clear hp
    have hle : sr2lnkrtTuCL w LR (SB + lab.cR τ * lab.cJ τ) ≤ sr2lnkrtTuGL w LR :=
      sr2lnkrtTu_cnt_le _
    have hmo := hLb (lab.cR τ * lab.cJ τ)
    have h0 : 0 ≤ μ (GOFF + sr2lnkrtTuCL w LR SB + p) := by
      rcases Nat.lt_or_ge (sr2lnkrtTuCL w LR SB + p) (sr2lnkrtTuGL w LR) with h | h
      · rw [add_assoc, (hL.goff _ h).1]; exact Int.natCast_nonneg _
      · rw [add_assoc, show sr2lnkrtTuCL w LR SB + p = sr2lnkrtTuGL w LR by omega, hL.goffEnd]
        exact Int.natCast_nonneg _
    exact (Int.toNat_of_nonneg h0).symm
  · -- donor preimages
    intro ρ j' p a b
    obtain ⟨o1, l, lst, k1, k2, k3, k4, k5, k6⟩ := sr2lnkrtTu_l_pre hL ρ.isLt j'.isLt a b
    refine ⟨o1, l, lst, k1, k2, k3, k4, k5, fun q hq g hg => ?_⟩
    obtain ⟨i', e, x, hx, rfl⟩ := hg
    have hx' : x ∈ sr2ltmRL rd lab τ ρ.val := by
      simp only [sr2ltmTup, sr2ltmEPre, Finset.mem_filter] at hx; exact hx.1
    exact k6 q hq x.2 ⟨x.1, hx'⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDMJ0: mask-builder block-decode rules with `6 G ≤ J` (`Fq_tBw`, `Fq_eBw`, `Fl6_tBw`)

Copies of `Fq_tB/_eB`, `Fl6_tB` with `hJ : 6 * Λ.G ≤ J` (the table `sr2lnkrfMeta` has exactly `6 G` sections; only
rows `< 6 G` are looked up), via `Nx_tBw/Nx_eBw` of `EdDn17XT`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **The target-mask builder as a block-decode rule.** -/
theorem sr2lnkrtTuFq_tBw {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {Tab Meta WM0 WM1 : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    (xv κv bv lv : ℕ → ℕ) {Wn mk X wm wm0 wm1 : ℕ}
    (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hnk : FT.nk = 2) (hnB : nB = t * Λ.G * Kc)
    (hm : mk ≤ nB * (3 * Wn))
    (hx : ∀ τ < mb, xv τ < nT) (hκ : ∀ τ < mb, κv τ < nF)
    (hxX : ∀ τ < mb, xv τ ≤ X) (hxM : ∀ τ < mb, xv τ ≤ M) (hJ : 6 * Λ.G ≤ J)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwm0 : ∀ y ∈ WM0, y ≤ wm0) (hwm1 : ∀ y ∈ WM1, y ≤ wm1) (hWm0 : 2 ^ wm0 ≤ Wm)
    (hWm1 : 2 ^ wm1 ≤ Wm)
    (hdD : ∀ τ < mb, ∀ j, incSplitDigit (FT.bs Λ t Kc ks) (xv τ) j ≤ Dm)
    (hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M)
    (hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M)
    (hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M) (hmM : mk ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (7 + K) (8 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (xv τ) (κv τ) dg p)
            (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn (xv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) := by
  refine Fm.toPfQ hnB xv κv bv lv (fun ν τ ρ f env hτ A => ?_)
  exact sr2lnkrtTuNx_tBw HT hMW A.H A.F hG hWn hnk hnB hm A.hlK A.vFR A.vnT A.vnF A.vnB A.vx A.vκ
    (hx τ hτ) (hκ τ hτ) (hxX τ hτ) (hxM τ hτ) hJ hwl hWD hwm0 hwm1 hWm0 hWm1 (hdD τ hτ) hM0 hM1
    hV hmM

set_option maxHeartbeats 4000000 in
/-- **The envelope-mask builder as a block-decode rule.** -/
theorem sr2lnkrtTuFq_eBw {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {Tab Meta WM0 WM1 HY : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    (xv κv bv lv : ℕ → ℕ) {Wn mk X wm wm0 wm1 wy : ℕ}
    (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hnk : FF.nk = 2) (hnB : nB = t * Λ.G * Kc)
    (hm : mk ≤ nB * (3 * Wn))
    (hκ : ∀ τ < mb, κv τ < nF) (hκX : ∀ τ < mb, κv τ ≤ X) (hκM : ∀ τ < mb, κv τ ≤ M)
    (hJ : 6 * Λ.G ≤ J)
    (hwl : ∀ y ∈ FF.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwm0 : ∀ y ∈ WM0, y ≤ wm0) (hwm1 : ∀ y ∈ WM1, y ≤ wm1) (hWm0 : 2 ^ wm0 ≤ Wm)
    (hWm1 : 2 ^ wm1 ≤ Wm)
    (hwY : ∀ y ∈ HY, y ≤ wy) (hY2 : 2 ^ wy + wy + 1 ≤ M) (hYl : HY.length ≤ M)
    (hgM : 2 * Λ.G + 2 ≤ M)
    (hdD : ∀ τ < mb, ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) (κv τ) j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm)
    (hDm : Dm ≤ M)
    (hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M)
    (hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M)
    (hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M) (hmM : mk ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxEB Tab Meta WM0 WM1 HY FF Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (8 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxEW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (κv τ) dg p)
            (sr2lnkrtTuNxEW1 Tab Meta WM1 HY FF Λ t Kc ks Wn (κv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk)
                FF.wl.length wm + 15 * HY.length + 30 * wy + 600)) Wm Wn mk) := by
  refine Fm.toPfQ hnB xv κv bv lv (fun ν τ ρ f env hτ A => ?_)
  have hdD' := hdD τ hτ
  have := @sr2lnkrtTuNx_eBw W S PB D ν Tab Meta WM0 WM1 HY J Dm Wm Rm M HT hMW FF Λ env P t Kc ks A.H FR
    nT nF nB dg A.F Wn mk (3 + sFR) (3 + snT) (3 + snF) (3 + snB) (8 + K) (κv τ) X wm wm0 wm1 wy hG hWn
    hnk hnB hm A.hlK A.vFR A.vnT A.vnF A.vnB A.vκ (hκ τ hτ) (hκX τ hτ) (hκM τ hτ) hJ hwl hWD hwm0
    hwm1 hWm0 hWm1 hwY hY2 hYl hgM hdD' hDm hM0 hM1 hV hmM
  exact this

set_option maxHeartbeats 4000000 in
/-- **The target-mask builder at the `λ` slot as a block-decode rule** (`P = nktTgt λ`, family `κ₁ = famIx a₁` at level `12 + K`). -/
theorem sr2lnkrtTuFl6_tBw {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {Tab Meta WM0 WM1 : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    (xv κv bv lv dw k1 : ℕ → ℕ) {Wn mk X wm wm0 wm1 : ℕ}
    (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hnk : FT.nk = 2) (hnB : nB = t * Λ.G * Kc)
    (hm : mk ≤ nB * (3 * Wn))
    (hx : ∀ τ < mb, lv τ < nT) (hκ : ∀ τ < mb, k1 τ < nF)
    (hxX : ∀ τ < mb, lv τ ≤ X) (hxM : ∀ τ < mb, lv τ ≤ M) (hJ : 6 * Λ.G ≤ J)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwm0 : ∀ y ∈ WM0, y ≤ wm0) (hwm1 : ∀ y ∈ WM1, y ≤ wm1) (hWm0 : 2 ^ wm0 ≤ Wm)
    (hWm1 : 2 ^ wm1 ≤ Wm)
    (hdD : ∀ τ < mb, ∀ j, incSplitDigit (FT.bs Λ t Kc ks) (lv τ) j ≤ Dm)
    (hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M)
    (hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M)
    (hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M) (hmM : mk ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (10 + K) (12 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (lv τ) (k1 τ) dg p)
            (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn (lv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) := by
  refine Fm.toPfQ6 hnB xv κv bv lv dw k1 (fun ν τ ρ f env hτ A => ?_)
  exact sr2lnkrtTuNx_tBw HT hMW A.H A.F hG hWn hnk hnB hm A.hlK A.vFR A.vnT A.vnF A.vnB A.vx A.vκ
    (hx τ hτ) (hκ τ hτ) (hxX τ hτ) (hxM τ hτ) hJ hwl hWD hwm0 hwm1 hWm0 hWm1 (hdD τ hτ) hM0 hM1
    hV hmM

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: a per-tuple table from the six columns (`ModSr2LayNestedKindRamTuChASix`)

Prefix `sr2lnkrtTuChASix`. **`sr2lnkrtTuChASix_meets`**: `sr2lnkrtTuInBq_meets` for the six-read prefix expression with the block
decode over the identity prefix `ID` (`off c = c`, `m = nT`, `dv = 1`): table cell `τ` is `V τ 0 0`. For the CR, CN, CJ stages
(`hb` = `sr2lnkrtTuChACr_hb / _Cn_hb / _Cj_hb`). **`sr2lnkrtTuChASix_cell`**: the cells of the post.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChASix_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A ID : ℕ} {μ : ℕ → ℤ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} {tb M : ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + h.nT ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + h.nT ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h ID h.nT 1).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h ID h.nT 1 s : ℕ) : ℤ) ≤ lim.word)
    (hID : ∀ c ≤ h.nT, μ (ID + c) = (c : ℤ))
    (hIDr : B0 ≤ ID ∧ ID + h.nT < E)
    (hIDH : ID + h.nT < H ∨ H + sr2lnkrtTuLayK ≤ ID) (hIDA : ID + h.nT < A ∨ A + h.nT ≤ ID)
    (hW : ((lim.space + 16 * (2 * h.nT + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hnT : 1 ≤ h.nT)
    {xv κv bv lv dw k1 : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Cl lv M)
    (c5 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Cd dw M)
    (c6 : Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT H sr2lnkrtTuLayK h.nT μ h.Ck1 k1 M)
    (hb : Sr2lnkrtTuPfQ PB D A h.nT H sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT 1) μ h.nT 1 (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) tb) :
    Meets lim P p d (sr2lake3sStArgs A h.nT H PB (sr2lnkrtTuHvL h ID h.nT 1)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK h.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK h.nT h.nT
        (130 + (130 + (130 + (130 + (130 + (130 + tb + 15) + 15) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A h.nT H (sr2lnkrtTuHvL h ID h.nT 1)
        (sr2lnkrtTuBqSVal (fun c => c) h.nT 1 V) μ) := by
  refine sr2lnkrtTuInBq_meets C (fun c => c) hH hAr hHA hp hfp hq hdiv hpow hlog (fun a b hab => hab) rfl
    (by simp) le_rfl le_rfl hnT le_rfl hD hsp hsw hd hvW hID ⟨hIDr.1, hIDr.2⟩ hIDH hIDA hW ?_
  exact sr2lnkrtTuInSix_toBq hMW xv κv bv lv dw k1 c1 c2 c3 c4 c5 c6 hb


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
# Nested kind RAM, wTups front end: the donor entries from a labelled edge listing
(`ModSr2LayNestedKindRamTuFe`)

Prefix `sr2lnkrtTuFe`. Pure and generic over `Sr2ltmLab`.

An edge listing `X q` (`q < n`, every edge exactly once, any order) gives the L-side inputs of
the back end (`Sr2lnkrtTuBeIn`) without a dedup scan:
* the *group key* `sr2lnkrtTuFeK x = (etup x · numR + v') · numJ + j`;
* row `q` is a *start* if no earlier row has its key (`sr2lnkrtTuFeSt`); with the rows sorted
  by key this is the adjacent test (`sr2lnkrtTuFe_st_of_sorted`);
* a start whose child row/name are in range is *real* (`sr2lnkrtTuFeOk`) and gives the entry
  `(X q, slot, R0 + nLm·q, cZ)`, slot `SB τ + erow·cJ + ename` (`SB` = prefix sums of `cR·cJ`);
* the entry table has one row per `q < n`; non-real rows are *dummies* with an empty L range,
  which emit no records (**`sr2lnkrtTuFe_recList`** = the back end's `hRL`);
* the RPB block of the entry of start `q` is `[R0 + nLm·q, R0 + nLm·(q+1))`; every row `q'` of
  its group writes `Rv (X q')` at `R0 + nLm·q + eg (X q')`. Writers of one cell agree
  (`sr2lnkrtTuFe_rv_agree`).
Results: **`sr2lnkrtTuFe_llIt`**, **`sr2lnkrtTuFe_nd`**, **`sr2lnkrtTuFe_rpb`**,
`sr2lnkrtTuFe_slot_lt`, `sr2lnkrtTuFe_SB_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

section defs

variable (lab : Sr2ltmLab numR numJ nPv)

/-- Slot bases: prefix sums of `cR · cJ`. -/
def sr2lnkrtTuFeSB (τ : ℕ) : ℕ := ∑ τ' ∈ range τ, lab.cR τ' * lab.cJ τ'

/-- Row bases: prefix sums of `cR`. -/
def sr2lnkrtTuFeRB (τ : ℕ) : ℕ := ∑ τ' ∈ range τ, lab.cR τ'

/-- The group key `(τ, v', j)` of an edge. -/
def sr2lnkrtTuFeK (x : Sr2lcEdge numR numJ nPv) : ℕ :=
  (lab.etup x * numR + x.1.val) * numJ + x.2.1.val

/-- The global slot of an edge. -/
def sr2lnkrtTuFeSl (x : Sr2lcEdge numR numJ nPv) : ℕ :=
  sr2lnkrtTuFeSB lab (lab.etup x) + (lab.erow x * lab.cJ (lab.etup x) + lab.ename x)

variable (X : ℕ → Sr2lcEdge numR numJ nPv)

/-- Row `q` starts its group: no earlier row has its key. -/
def sr2lnkrtTuFeSt (q : ℕ) : Prop := ∀ q' < q, sr2lnkrtTuFeK lab (X q') ≠ sr2lnkrtTuFeK lab (X q)

instance (q : ℕ) : Decidable (sr2lnkrtTuFeSt lab X q) := by
  unfold sr2lnkrtTuFeSt; infer_instance

/-- Row `q` gives a real entry. -/
def sr2lnkrtTuFeOk (q : ℕ) : Prop :=
  sr2lnkrtTuFeSt lab X q ∧ lab.erow (X q) < lab.cR (lab.etup (X q)) ∧
    lab.ename (X q) < lab.cJ (lab.etup (X q))

instance (q : ℕ) : Decidable (sr2lnkrtTuFeOk lab X q) := by
  unfold sr2lnkrtTuFeOk; infer_instance

/-- The real rows. -/
def sr2lnkrtTuFeIx (n : ℕ) : List ℕ := (List.range n).filter fun q => decide (sr2lnkrtTuFeOk lab X q)

/-- The entry of row `q`. -/
def sr2lnkrtTuFeE (R0 nLm cZ q : ℕ) : Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ :=
  (X q, sr2lnkrtTuFeSl lab (X q), R0 + nLm * q, cZ)

/-- **The entries.** -/
def sr2lnkrtTuFeEnt (n R0 nLm cZ : ℕ) : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ) :=
  (sr2lnkrtTuFeIx lab X n).map (sr2lnkrtTuFeE lab X R0 nLm cZ)

end defs

/-- The RPB word an edge writes. -/
def sr2lnkrtTuFeRv (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) : ℤ :=
  if x.2.2.2.val < nP then ((x.2.2.2.val + 1 : ℕ) : ℤ) else 0

section facts

variable {lab : Sr2ltmLab numR numJ nPv}

/-! ## 1. Slots -/

theorem sr2lnkrtTuFe_SB_mono {τ τ' : ℕ} (h : τ ≤ τ') :
    sr2lnkrtTuFeSB lab τ ≤ sr2lnkrtTuFeSB lab τ' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem sr2lnkrtTuFe_SB_succ (τ : ℕ) :
    sr2lnkrtTuFeSB lab (τ + 1) = sr2lnkrtTuFeSB lab τ + lab.cR τ * lab.cJ τ :=
  sum_range_succ _ _

theorem sr2lnkrtTuFe_RB_succ (τ : ℕ) :
    sr2lnkrtTuFeRB lab (τ + 1) = sr2lnkrtTuFeRB lab τ + lab.cR τ :=
  sum_range_succ _ _

/-- The local slot `ρ·cJ + j'` is below `cR·cJ`. -/
theorem sr2lnkrtTuFe_loc_lt {cR cJ ρ j' : ℕ} (hρ : ρ < cR) (hj : j' < cJ) :
    ρ * cJ + j' < cR * cJ := by
  have : (ρ + 1) * cJ ≤ cR * cJ := Nat.mul_le_mul_right _ hρ
  nlinarith

theorem sr2lnkrtTuFe_SB_le {τ nT : ℕ} (h : τ < nT) :
    sr2lnkrtTuFeSB lab τ + lab.cR τ * lab.cJ τ ≤ sr2lnkrtTuFeSB lab nT := by
  rw [← sr2lnkrtTuFe_SB_succ]; exact sr2lnkrtTuFe_SB_mono h

theorem sr2lnkrtTuFe_RB_le {τ nT : ℕ} (h : τ < nT) :
    sr2lnkrtTuFeRB lab τ + lab.cR τ ≤ sr2lnkrtTuFeRB lab nT := by
  rw [← sr2lnkrtTuFe_RB_succ]; exact sum_le_sum_of_subset (range_subset_range.2 h)

/-- **Slots are injective** on `(τ, ρ < cR τ, j' < cJ τ)`. -/
theorem sr2lnkrtTuFe_SB_inj {τ τ' ρ ρ' j j' : ℕ} (hρ : ρ < lab.cR τ) (hj : j < lab.cJ τ)
    (hρ' : ρ' < lab.cR τ') (hj' : j' < lab.cJ τ')
    (h : sr2lnkrtTuFeSB lab τ + (ρ * lab.cJ τ + j) = sr2lnkrtTuFeSB lab τ' + (ρ' * lab.cJ τ' + j')) :
    τ = τ' ∧ ρ = ρ' ∧ j = j' := by
  have e1 := sr2lnkrtTuFe_loc_lt hρ hj
  have e2 := sr2lnkrtTuFe_loc_lt hρ' hj'
  have hτ : τ = τ' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := sr2lnkrtTuFe_SB_le (lab := lab) hlt; omega
    · have := sr2lnkrtTuFe_SB_le (lab := lab) hlt; omega
  subst hτ
  have hl : ρ * lab.cJ τ + j = ρ' * lab.cJ τ + j' := by omega
  have hcJ : 0 < lab.cJ τ := by omega
  have h1 : (ρ * lab.cJ τ + j) / lab.cJ τ = ρ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcJ, Nat.div_eq_of_lt hj, zero_add]
  have h2 : (ρ' * lab.cJ τ + j') / lab.cJ τ = ρ' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcJ, Nat.div_eq_of_lt hj', zero_add]
  have hρρ : ρ = ρ' := by rw [← h1, ← h2, hl]
  subst hρρ
  exact ⟨rfl, rfl, by omega⟩

theorem sr2lnkrtTuFe_slot_lt {x : Sr2lcEdge numR numJ nPv} {nT : ℕ} (hτ : lab.etup x < nT)
    (hr : lab.erow x < lab.cR (lab.etup x)) (hn : lab.ename x < lab.cJ (lab.etup x)) :
    sr2lnkrtTuFeSl lab x < sr2lnkrtTuFeSB lab nT := by
  have := sr2lnkrtTuFe_loc_lt hr hn
  have := sr2lnkrtTuFe_SB_le (lab := lab) hτ
  unfold sr2lnkrtTuFeSl; omega

/-! ## 2. Keys -/

theorem sr2lnkrtTuFe_K_inj {x y : Sr2lcEdge numR numJ nPv}
    (h : sr2lnkrtTuFeK lab x = sr2lnkrtTuFeK lab y) :
    lab.etup x = lab.etup y ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 := by
  unfold sr2lnkrtTuFeK at h
  have hj := x.2.1.isLt
  have hj' := y.2.1.isLt
  have hv := x.1.isLt
  have hv' := y.1.isLt
  have hJ : 0 < numJ := by omega
  have hR : 0 < numR := by omega
  have a1 : x.2.1.val = y.2.1.val := by
    have := congrArg (· % numJ) h
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using this
  have a2 : lab.etup x * numR + x.1.val = lab.etup y * numR + y.1.val := by
    have := congrArg (· / numJ) h
    simpa [Nat.add_comm _ x.2.1.val, Nat.add_comm _ y.2.1.val, Nat.add_mul_div_right _ _ hJ,
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] using this
  have a3 : x.1.val = y.1.val := by
    have := congrArg (· % numR) a2
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] using this
  have a4 : lab.etup x = lab.etup y := by
    have := congrArg (· / numR) a2
    simpa [Nat.add_comm _ x.1.val, Nat.add_comm _ y.1.val, Nat.add_mul_div_right _ _ hR,
      Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hv'] using this
  exact ⟨a4, Fin.ext a3, Fin.ext a1⟩

theorem sr2lnkrtTuFe_K_of {x y : Sr2lcEdge numR numJ nPv} (h1 : lab.etup x = lab.etup y)
    (h2 : x.1 = y.1) (h3 : x.2.1 = y.2.1) : sr2lnkrtTuFeK lab x = sr2lnkrtTuFeK lab y := by
  unfold sr2lnkrtTuFeK; rw [h1, h2, h3]

variable {X : ℕ → Sr2lcEdge numR numJ nPv} {n : ℕ}

/-- Every row has a start row with the same key at or before it. -/
theorem sr2lnkrtTuFe_exists_st (q : ℕ) :
    ∃ q₀ ≤ q, sr2lnkrtTuFeSt lab X q₀ ∧ sr2lnkrtTuFeK lab (X q₀) = sr2lnkrtTuFeK lab (X q) := by
  classical
  have hex : ∃ q₀, sr2lnkrtTuFeK lab (X q₀) = sr2lnkrtTuFeK lab (X q) := ⟨q, rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex rfl, fun q' hq' he => ?_, Nat.find_spec hex⟩
  exact Nat.find_min hex hq' (he.trans (Nat.find_spec hex))

/-- Two starts with the same key are the same row. -/
theorem sr2lnkrtTuFe_st_inj {q q' : ℕ} (h : sr2lnkrtTuFeSt lab X q) (h' : sr2lnkrtTuFeSt lab X q')
    (hk : sr2lnkrtTuFeK lab (X q) = sr2lnkrtTuFeK lab (X q')) : q = q' := by
  rcases Nat.lt_trichotomy q q' with hl | hl | hl
  · exact absurd hk (h' q hl)
  · exact hl
  · exact absurd hk.symm (h q' hl)

/-- With the keys monotone, a start is the adjacent test. -/
theorem sr2lnkrtTuFe_st_of_sorted (hmono : ∀ q q', q ≤ q' → q' < n →
      sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q')) {q : ℕ} (hq : q < n) :
    sr2lnkrtTuFeSt lab X q ↔
      (q = 0 ∨ sr2lnkrtTuFeK lab (X (q - 1)) ≠ sr2lnkrtTuFeK lab (X q)) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h (q - 1) (by omega))
  · rintro (h0 | hne) q' hq' he
    · omega
    · have a := hmono q' (q - 1) (by omega) (by omega)
      have b := hmono (q - 1) q (by omega) hq
      exact hne (by omega)

/-! ## 3. The entries -/

theorem sr2lnkrtTuFe_mem_ent {R0 nLm cZ : ℕ} {e : Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ} :
    e ∈ sr2lnkrtTuFeEnt lab X n R0 nLm cZ ↔
      ∃ q < n, sr2lnkrtTuFeOk lab X q ∧ sr2lnkrtTuFeE lab X R0 nLm cZ q = e := by
  simp [sr2lnkrtTuFeEnt, sr2lnkrtTuFeIx, and_assoc]

variable {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv}

/-- The hypotheses on the listing: every row is an edge, every edge is a row, and the child
row/name of an edge depend only on its tuple and donor. -/
structure Sr2lnkrtTuFeX (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv)
    (X : ℕ → Sr2lcEdge numR numJ nPv) (n : ℕ) : Prop where
  mem : ∀ q < n, X q ∈ sr2lcEdges inst π F
  all : ∀ x ∈ sr2lcEdges inst π F, ∃ q < n, X q = x
  dep : ∀ x ∈ sr2lcEdges inst π F, ∀ y ∈ sr2lcEdges inst π F, lab.etup x = lab.etup y →
    x.1 = y.1 → x.2.1 = y.2.1 → lab.erow x = lab.erow y ∧ lab.ename x = lab.ename y

/-- **The per-tuple entry facts.** -/
theorem sr2lnkrtTuFe_llIt (hX : Sr2lnkrtTuFeX inst π F lab X n) {ξ ψ : ℕ → ZMod (2 ^ w)}
    {R0 nLm cZ : ℕ} (hψ : ψ cZ = 0) (hun : ∀ τ, lab.un τ = true) (τ : ℕ) :
    Sr2lnkrtTuLlIt inst π F ξ ψ lab τ (sr2lnkrtTuFeSB lab τ)
      (sr2lnkrtTuFeEnt lab X n R0 nLm cZ) := by
  refine ⟨?_, ?_⟩
  · intro e he ρ hρ j' hj hsl
    obtain ⟨q, hq, ⟨-, hr, hn⟩, rfl⟩ := sr2lnkrtTuFe_mem_ent.1 he
    obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuFe_SB_inj hr hn hρ hj hsl
    refine ⟨?_, ?_⟩
    · simp only [sr2lnkrtTuFeE, sr2ltmDon, sr2ltmAt, mem_image, mem_filter]
      exact ⟨X q, ⟨hX.mem q hq, h1, h2, h3⟩, rfl⟩
    · simp only [sr2lnkrtTuFeE, hun, ite_true, hψ]
  · intro ρ hρ j' hj D hD
    simp only [sr2ltmDon, sr2ltmAt, mem_image, mem_filter] at hD
    obtain ⟨x, ⟨hxE, hτ, hr, hn⟩, rfl⟩ := hD
    obtain ⟨q₁, hq₁, rfl⟩ := hX.all x hxE
    obtain ⟨q, hqle, hst, hk⟩ := sr2lnkrtTuFe_exists_st (lab := lab) (X := X) q₁
    have hq : q < n := lt_of_le_of_lt hqle hq₁
    obtain ⟨k1, k2, k3⟩ := sr2lnkrtTuFe_K_inj hk
    obtain ⟨d1, d2⟩ := hX.dep _ (hX.mem q hq) _ hxE k1 k2 k3
    refine ⟨sr2lnkrtTuFeE lab X R0 nLm cZ q, sr2lnkrtTuFe_mem_ent.2 ⟨q, hq,
      ⟨hst, by rw [d1, k1, hτ, hr]; exact hρ, by rw [d2, k1, hτ, hn]; exact hj⟩, rfl⟩, ?_, k2, k3⟩
    simp only [sr2lnkrtTuFeE, sr2lnkrtTuFeSl, d1, d2, k1, hτ, hr, hn]

/-- **No two entries share `(slot, v', j)`.** -/
theorem sr2lnkrtTuFe_nd {R0 nLm cZ : ℕ} :
    ((sr2lnkrtTuFeEnt lab X n R0 nLm cZ).map fun e => (e.2.1, e.1.1, e.1.2.1)).Nodup := by
  unfold sr2lnkrtTuFeEnt
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro q hq q' hq' he
  simp only [sr2lnkrtTuFeIx, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq hq'
  obtain ⟨-, hs, hr, hn⟩ := hq
  obtain ⟨-, hs', hr', hn'⟩ := hq'
  simp only [Function.comp, sr2lnkrtTuFeE, sr2lnkrtTuFeSl, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  obtain ⟨t1, -, -⟩ := sr2lnkrtTuFe_SB_inj hr hn hr' hn' h1
  exact sr2lnkrtTuFe_st_inj hs hs' (sr2lnkrtTuFe_K_of t1 h2 h3)

/-- **Writers of one RPB cell agree**: rows `q₁`, `q₂` writing block `b₁`/`b₂` at label
`eg`, with `nLm·b₁ + eg₁ = nLm·b₂ + eg₂`, the same group start, write the same word. -/
theorem sr2lnkrtTuFe_rv_agree (hOK : Sr2ltmLabOK inst π F lab) (hX : Sr2lnkrtTuFeX inst π F lab X n)
    {nP q₁ q₂ : ℕ} (hq₁ : q₁ < n) (hq₂ : q₂ < n)
    (hk : sr2lnkrtTuFeK lab (X q₁) = sr2lnkrtTuFeK lab (X q₂))
    (hg : lab.eg (X q₁) = lab.eg (X q₂)) :
    sr2lnkrtTuFeRv nP (X q₁) = sr2lnkrtTuFeRv nP (X q₂) := by
  obtain ⟨k1, k2, k3⟩ := sr2lnkrtTuFe_K_inj hk
  have r1 := hOK.rcv _ (hX.mem q₁ hq₁)
  have r2 := hOK.rcv _ (hX.mem q₂ hq₂)
  rw [k1, k2, k3, hg] at r1
  rw [sr2lnkrtTuFeRv, sr2lnkrtTuFeRv, ← r1, r2]


/-- **The RPB words** (the `rpb` field of `Sr2lnkrtTuBeIn`), from the block contents: every row
of the group of start `q` wrote its word at `R0 + nLm·q + eg`. -/
theorem sr2lnkrtTuFe_rpb (hOK : Sr2ltmLabOK inst π F lab) (hX : Sr2lnkrtTuFeX inst π F lab X n)
    {rd : Sr2lcRd numI w} {μ : ℕ → ℤ} {nP R0 nLm cZ LO HI : ℕ}
    (hnL : ∀ x ∈ sr2lcEdges inst π F, lab.nLab (lab.etup x) ≤ nLm)
    (hLO : LO ≤ R0) (hHI : R0 + nLm * n ≤ HI)
    (hR : ∀ q < n, sr2lnkrtTuFeSt lab X q → ∀ q' < n,
      sr2lnkrtTuFeK lab (X q') = sr2lnkrtTuFeK lab (X q) →
      μ (R0 + nLm * q + lab.eg (X q')) = sr2lnkrtTuFeRv nP (X q')) :
    ∀ τ, ∀ e ∈ sr2lnkrtTuFeEnt lab X n R0 nLm cZ, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ,
      e.2.1 = sr2lnkrtTuFeSB lab τ + (ρ * lab.cJ τ + j') → ∀ g,
        (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
        LO ≤ e.2.2.1 + g ∧ e.2.2.1 + g < HI ∧
          μ (e.2.2.1 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.1.1, e.1.2.1) g) := by
  intro τ e he ρ hρ j' hj hsl g ⟨p, hpg⟩
  obtain ⟨q, hq, ⟨hst, hr, hn⟩, rfl⟩ := sr2lnkrtTuFe_mem_ent.1 he
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuFe_SB_inj hr hn hρ hj hsl
  subst h1 h2 h3
  obtain ⟨⟨v, hv, -⟩, hg⟩ := (sr2ltm_mem_RL (pg := (p, g))).1 hpg
  have hxE := hX.mem q hq
  obtain ⟨hyE, ht, -, -, heg⟩ := hOK.all _ hxE g hg v hv
  obtain ⟨q', hq', hy⟩ := hX.all _ hyE
  have hk : sr2lnkrtTuFeK lab (X q') = sr2lnkrtTuFeK lab (X q) := by
    rw [hy]; exact sr2lnkrtTuFe_K_of ht rfl rfl
  have hw := hR q hq hst q' hq' hk
  rw [hy, heg] at hw
  have hgl : g < nLm := lt_of_lt_of_le hg (hnL _ hxE)
  refine ⟨?_, ?_, ?_⟩
  · simp only [sr2lnkrtTuFeE]; omega
  · simp only [sr2lnkrtTuFeE]
    have : nLm * q + g < nLm * n := by
      have : nLm * (q + 1) ≤ nLm * n := Nat.mul_le_mul_left _ hq
      nlinarith
    omega
  · simp only [sr2lnkrtTuFeE]
    rw [hw, sr2lnkrtTuFeRv, sr2ltmRp, sr2lnkrtTuRpw]
    by_cases hp : (lab.rcv (lab.etup (X q)) ((X q).1, (X q).2.1) g).val < nP
    · simp [hp, hg]
    · simp [hp]

end facts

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
# Nested kind RAM, wTups front end: the E items (`ModSr2LayNestedKindRamTuFi`)

Prefix `sr2lnkrtTuFi`. Pure and generic over `Sr2ltmLab`.

One item per `(τ < nT, ρ < cR τ, g < nLab τ)`, at index `u = IB τ + ρ·nLab τ + g`
(`IB` = prefix sums of `cR·nLab`). The RAM fills item `u` from `τ = findGreatest (IB · ≤ u) nT`
(a binary search), `ρ = (u − IB τ) / nLab τ`, `g = (u − IB τ) % nLab τ`:
`it u = [RB τ + ρ, g, vOf τ ρ g + 1 (0 if dead), sh τ ρ g]` (**`sr2lnkrtTuFiIt`**).
Results: **`sr2lnkrtTuFi_elIt`** (`Sr2lnkrtTuElIt` per tuple), **`sr2lnkrtTuFi_inj`**,
`sr2lnkrtTuFi_sl_lt`, `sr2lnkrtTuFi_vx_lt`, and the decomposition `sr2lnkrtTuFi_dec`.
The shift `sh` is only needed at live labels (where `rcl < nCls`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

section defs

variable (lab : Sr2ltmLab numR numJ nPv)

/-- Item bases: prefix sums of `cR · nLab`. -/
def sr2lnkrtTuFiIB (τ : ℕ) : ℕ := ∑ τ' ∈ range τ, lab.cR τ' * lab.nLab τ'

/-- The tuple of item `u`. -/
def sr2lnkrtTuFiT (nT u : ℕ) : ℕ := Nat.findGreatest (fun τ => sr2lnkrtTuFiIB lab τ ≤ u) nT

/-- **The item words.** -/
def sr2lnkrtTuFiIt (sh : ℕ → ℕ → ℕ → ℕ) (nT u f : ℕ) : ℕ :=
  if f = 0 then sr2lnkrtTuFeRB lab (sr2lnkrtTuFiT lab nT u) +
      (u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u)
  else if f = 1 then
    (u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) % lab.nLab (sr2lnkrtTuFiT lab nT u)
  else if f = 2 then
    (lab.vOf (sr2lnkrtTuFiT lab nT u)
      ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u))
      ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) %
        lab.nLab (sr2lnkrtTuFiT lab nT u))).elim 0 fun v => v.val + 1
  else sh (sr2lnkrtTuFiT lab nT u)
      ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u))
      ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) % lab.nLab (sr2lnkrtTuFiT lab nT u))

end defs

section facts

variable {lab : Sr2ltmLab numR numJ nPv}

theorem sr2lnkrtTuFi_IB_succ (τ : ℕ) :
    sr2lnkrtTuFiIB lab (τ + 1) = sr2lnkrtTuFiIB lab τ + lab.cR τ * lab.nLab τ :=
  sum_range_succ _ _

theorem sr2lnkrtTuFi_IB_mono {τ τ' : ℕ} (h : τ ≤ τ') :
    sr2lnkrtTuFiIB lab τ ≤ sr2lnkrtTuFiIB lab τ' :=
  sum_le_sum_of_subset (range_subset_range.2 h)


/-- Row bases are injective on `(τ, ρ < cR τ)`. -/
theorem sr2lnkrtTuFi_RB_inj {τ τ' ρ ρ' : ℕ} (hρ : ρ < lab.cR τ) (hρ' : ρ' < lab.cR τ')
    (h : sr2lnkrtTuFeRB lab τ + ρ = sr2lnkrtTuFeRB lab τ' + ρ') : τ = τ' ∧ ρ = ρ' := by
  have hτ : τ = τ' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := sr2lnkrtTuFe_RB_le (lab := lab) hlt; omega
    · have := sr2lnkrtTuFe_RB_le (lab := lab) hlt; omega
  subst hτ; exact ⟨rfl, by omega⟩

/-- The tuple of an item in a tuple's range. -/
theorem sr2lnkrtTuFi_T_eq {nT τ u : ℕ} (hτ : τ < nT) (h1 : sr2lnkrtTuFiIB lab τ ≤ u)
    (h2 : u < sr2lnkrtTuFiIB lab (τ + 1)) : sr2lnkrtTuFiT lab nT u = τ := by
  unfold sr2lnkrtTuFiT
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hτ.le, fun _ => h1, fun n' hn' _ hP => ?_⟩
  have := sr2lnkrtTuFi_IB_mono (lab := lab) (show τ + 1 ≤ n' by omega)
  omega

/-- The tuple of an item below `IB nT`. -/
theorem sr2lnkrtTuFi_T_spec {nT u : ℕ} (hu : u < sr2lnkrtTuFiIB lab nT) :
    sr2lnkrtTuFiT lab nT u < nT ∧ sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u) ≤ u ∧
      u < sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u + 1) := by
  have hP0 : sr2lnkrtTuFiIB lab 0 ≤ u := by simp [sr2lnkrtTuFiIB]
  have hs : sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u) ≤ u :=
    Nat.findGreatest_spec (P := fun τ => sr2lnkrtTuFiIB lab τ ≤ u) (Nat.zero_le nT) hP0
  have hle : sr2lnkrtTuFiT lab nT u ≤ nT :=
    Nat.findGreatest_le (P := fun τ => sr2lnkrtTuFiIB lab τ ≤ u) nT
  have hlt : sr2lnkrtTuFiT lab nT u < nT := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h] at hs; omega
  refine ⟨hlt, hs, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun τ => sr2lnkrtTuFiIB lab τ ≤ u)
    (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt) (Nat.le_of_not_lt hc)

/-- **Decomposition** of an item index. -/
theorem sr2lnkrtTuFi_dec {nT u : ℕ} (hu : u < sr2lnkrtTuFiIB lab nT) :
    sr2lnkrtTuFiT lab nT u < nT ∧
      (u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u) <
        lab.cR (sr2lnkrtTuFiT lab nT u) ∧
      (u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) % lab.nLab (sr2lnkrtTuFiT lab nT u) <
        lab.nLab (sr2lnkrtTuFiT lab nT u) := by
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuFi_T_spec hu
  generalize sr2lnkrtTuFiT lab nT u = τ at h1 h2 h3 ⊢
  rw [sr2lnkrtTuFi_IB_succ] at h3
  have hr : u - sr2lnkrtTuFiIB lab τ < lab.cR τ * lab.nLab τ := by omega
  have hL : 0 < lab.nLab τ := by
    rcases Nat.eq_zero_or_pos (lab.nLab τ) with h | h
    · rw [h, mul_zero] at hr; omega
    · exact h
  exact ⟨h1, (Nat.div_lt_iff_lt_mul hL).2 hr, Nat.mod_lt _ hL⟩

/-- The item at `(τ, ρ, g)`. -/
theorem sr2lnkrtTuFi_at {nT τ ρ g : ℕ} (hτ : τ < nT) (hρ : ρ < lab.cR τ) (hg : g < lab.nLab τ) :
    sr2lnkrtTuFiIB lab τ + (ρ * lab.nLab τ + g) < sr2lnkrtTuFiIB lab nT ∧
      sr2lnkrtTuFiT lab nT (sr2lnkrtTuFiIB lab τ + (ρ * lab.nLab τ + g)) = τ ∧
      (sr2lnkrtTuFiIB lab τ + (ρ * lab.nLab τ + g) - sr2lnkrtTuFiIB lab τ) / lab.nLab τ = ρ ∧
      (sr2lnkrtTuFiIB lab τ + (ρ * lab.nLab τ + g) - sr2lnkrtTuFiIB lab τ) % lab.nLab τ = g := by
  have hl := sr2lnkrtTuFe_loc_lt hρ hg
  have hs := sr2lnkrtTuFi_IB_succ (lab := lab) τ
  have hm := sr2lnkrtTuFi_IB_mono (lab := lab) (show τ + 1 ≤ nT by omega)
  have hL : 0 < lab.nLab τ := by omega
  rw [Nat.add_sub_cancel_left]
  refine ⟨by omega, sr2lnkrtTuFi_T_eq hτ (by omega) (by omega), ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hg, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

variable {sh : ℕ → ℕ → ℕ → ℕ} {nT : ℕ}

/-- **The item facts of tuple `τ`.** -/
theorem sr2lnkrtTuFi_elIt {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    (hsh : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).isSome →
      ((sh τ ρ g : ℕ) : ZMod (2 ^ w)) = sr2ltmShR ξ lab τ ρ g) {τ : ℕ} (hτ : τ < nT) :
    Sr2lnkrtTuElIt rd ξ lab τ (sr2lnkrtTuFeRB lab τ) (sr2lnkrtTuFiIt lab sh nT)
      (sr2lnkrtTuFiIB lab nT) := by
  refine ⟨fun u hu ρ hρ hs => ?_, fun ρ hρ g hg => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := sr2lnkrtTuFi_dec hu
    simp only [sr2lnkrtTuFiIt, ↓reduceIte] at hs
    obtain ⟨e1, e2⟩ := sr2lnkrtTuFi_RB_inj t2 hρ hs
    simp only [sr2lnkrtTuFiIt, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, if_false, if_true]
    rw [← e1, ← e2]
    exact ⟨t3, rfl, hsh _ t1 _ t2 _ t3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := sr2lnkrtTuFi_at hτ hρ hg
    refine ⟨_, a1, ?_, ?_⟩
    · have b3 : (ρ * lab.nLab τ + g) / lab.nLab τ = ρ := by simpa using a3
      simp [sr2lnkrtTuFiIt, a2, b3]
    · have b4 : (ρ * lab.nLab τ + g) % lab.nLab τ = g := by simpa using a4
      simp [sr2lnkrtTuFiIt, a2, b4]

/-- **Items have distinct `(slot, label)`.** -/
theorem sr2lnkrtTuFi_inj : ∀ u < sr2lnkrtTuFiIB lab nT, ∀ u' < sr2lnkrtTuFiIB lab nT,
    sr2lnkrtTuFiIt lab sh nT u 0 = sr2lnkrtTuFiIt lab sh nT u' 0 →
    sr2lnkrtTuFiIt lab sh nT u 1 = sr2lnkrtTuFiIt lab sh nT u' 1 → u = u' := by
  intro u hu u' hu' h0 h1
  obtain ⟨-, t2, -⟩ := sr2lnkrtTuFi_dec hu
  obtain ⟨-, t2', -⟩ := sr2lnkrtTuFi_dec hu'
  obtain ⟨-, s2, -⟩ := sr2lnkrtTuFi_T_spec hu
  obtain ⟨-, s2', -⟩ := sr2lnkrtTuFi_T_spec hu'
  simp only [sr2lnkrtTuFiIt, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, if_false, if_true] at h0 h1
  obtain ⟨e1, e2⟩ := sr2lnkrtTuFi_RB_inj t2 t2' h0
  rw [← e1] at h1 e2 s2'
  have a := Nat.div_add_mod (u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u))
    (lab.nLab (sr2lnkrtTuFiT lab nT u))
  have b := Nat.div_add_mod (u' - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u))
    (lab.nLab (sr2lnkrtTuFiT lab nT u))
  rw [e2, h1] at a
  omega

theorem sr2lnkrtTuFi_sl_lt {u : ℕ} (hu : u < sr2lnkrtTuFiIB lab nT) :
    sr2lnkrtTuFiIt lab sh nT u 0 < sr2lnkrtTuFeRB lab nT := by
  obtain ⟨t1, t2, -⟩ := sr2lnkrtTuFi_dec hu
  have := sr2lnkrtTuFe_RB_le (lab := lab) t1
  simp only [sr2lnkrtTuFiIt, ↓reduceIte]; omega

theorem sr2lnkrtTuFi_vx_lt (u : ℕ) : sr2lnkrtTuFiIt lab sh nT u 2 < numR + 1 := by
  simp only [sr2lnkrtTuFiIt, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false,
    if_true]
  cases lab.vOf _ _ _ with
  | none => simp
  | some v => simpa using v.isLt

end facts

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
# Nested kind RAM, wTups front end: the item expression (`ModSr2LayNestedKindRamTuIp`)

Prefix `sr2lnkrtTuIp`. Generic over `Sr2ltmLab`.

`sr2lnkrtTuIpE K e2 e3` at `[H, PB, i]`: header `H[0 … K)` = `[IB, nT, RB, NL, …]` (the extra
words are context for `e2`, `e3`); `u = i / 4`, `f = i − 4u`, `τ` by binary search on `IB`,
`r = u − IB τ`, `ρ = r / NL τ`, `g = r − NL τ · ρ`; word `f` is `RB τ + ρ`, `g`, `e2`, `e3`.
`e2`/`e3` run at the environment `[H, PB, i] ++ hdr ++ [u, f, τ, r, ρ, g]` (length `9 + K`,
`τ, ρ, g` at levels `5 + K, 7 + K, 8 + K`: **`Sr2lnkrtTuIpEnv`**).
**`sr2lnkrtTuIp_G`**: the value is `sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)` when `e2` gives the
`vOf` word and `e3` gives `sh τ ρ g`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The item expression.** -/
def sr2lnkrtTuIpE (K : ℕ) (e2 e3 : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake3Pre 0 0 K
    (lett (sr2lnkrexmLdiv (3 + K) (v 2) (c 4))
      (lett (sub (v 2) (mul (c 4) (v (3 + K))))
        (sr2lnkrtTuDcE (5 + K) 3 4 (3 + K)
          (lett (sr2lnkrexmLdiv (7 + K) (v (6 + K)) (ld (add (v 6) (v (5 + K)))))
            (lett (sub (v (6 + K)) (mul (ld (add (v 6) (v (5 + K)))) (v (7 + K))))
              (eq (v (4 + K)) (c 0) (add (ld (add (v 5) (v (5 + K)))) (v (7 + K)))
                (eq (v (4 + K)) (c 1) (v (8 + K)) (eq (v (4 + K)) (c 2) e2 e3))))))))

/-- The environment the sub-expressions see. -/
def Sr2lnkrtTuIpEnv (K H PB : ℕ) (hv : ℕ → ℕ) (τ ρ g : ℕ) (xs : List ℕ) : Prop :=
  xs.length = 9 + K ∧ xs.getD 0 0 = H ∧ xs.getD 1 0 = PB ∧ (∀ s < K, xs.getD (3 + s) 0 = hv s) ∧
    xs.getD (5 + K) 0 = τ ∧ xs.getD (7 + K) 0 = ρ ∧ xs.getD (8 + K) 0 = g

/-- Time of the item expression. -/
def sr2lnkrtTuIpT (K nU nT t2 t3 : ℕ) : ℕ :=
  80 * K + 2 * sr2lnkrexmLdT (4 * nU + 4) (4 * nU + 4) + sr2lnkrtTuDcTm nT + t2 + t3 + 1200

theorem sr2lnkrtTuIp_hdr_getD (K : ℕ) (hv : ℕ → ℕ) (H PB i s : ℕ) (hs : s < K) :
    ([H, PB, i] ++ (List.range K).map hv).getD (3 + s) 0 = hv s := by
  rw [show 3 + s = ([H, PB, i] : List ℕ).length + s by simp, sr2lnkrexm_getD_app]
  simp [List.getD_eq_getElem?_getD, hs]

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

variable {numR numJ nPv : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The item rule.** -/
theorem sr2lnkrtTuIp_G {K : ℕ} (hK : 4 ≤ K) {e2 e3 : Sr2lnkrexE} {H i : ℕ} (hv : ℕ → ℕ)
    (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ) {nT nU t2 t3 : ℕ}
    (hnU : sr2lnkrtTuFiIB lab nT = nU) (hi : i < 4 * nU)
    (hH : H + K ≤ PB) (hPS : PB ≤ S) (hhdr : ∀ s < K, ν (H + s) = (hv s : ℤ) ∧ (hv s : ℤ) ≤ W)
    (h1 : hv 1 = nT)
    (hIB : ∀ c ≤ nT, ν (hv 0 + c) = (sr2lnkrtTuFiIB lab c : ℤ) ∧ hv 0 + c < PB)
    (hRB : ∀ τ < nT, ν (hv 2 + τ) = (sr2lnkrtTuFeRB lab τ : ℤ) ∧ hv 2 + τ < PB)
    (hNL : ∀ τ < nT, ν (hv 3 + τ) = (lab.nLab τ : ℤ) ∧ hv 3 + τ < PB)
    (hSW0 : (S : ℤ) ≤ W) (hW : ((16 * (4 * nU + nT + sr2lnkrtTuFeRB lab nT + 8) : ℕ) : ℤ) ≤ W)
    (he2 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, ∀ xs, Sr2lnkrtTuIpEnv K H PB hv τ ρ g xs →
      Sr2lnkrexG W S PB D ν e2 xs ((lab.vOf τ ρ g).elim 0 fun v => v.val + 1) t2)
    (he3 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, ∀ xs, Sr2lnkrtTuIpEnv K H PB hv τ ρ g xs →
      Sr2lnkrexG W S PB D ν e3 xs (sh τ ρ g) t3) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuIpE K e2 e3) [H, PB, i]
      (sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) (sr2lnkrtTuIpT K nU nT t2 t3) := by
  set M := 16 * (4 * nU + nT + sr2lnkrtTuFeRB lab nT + 8) with hM
  have hWn : ∀ x : ℕ, (x ≤ S ∨ x ≤ M) → (x : ℤ) ≤ W := fun x hx => by
    rcases hx with hx | hx
    · exact le_trans (by exact_mod_cast hx) hSW0
    · exact le_trans (by exact_mod_cast hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  -- the header
  refine mono (t := sr2lnkrtTuIpT K nU nT t2 t3 - 80 * K + 80 * K) ?_
    (by unfold sr2lnkrtTuIpT; omega)
  refine pre (kH := 0) (H := H) hv hSW K 0 [H, PB, i] (by simp) rfl (by omega)
    (fun s hs => ?_) ?_
  · obtain ⟨a1, a2⟩ := hhdr s hs
    simp only [Nat.zero_add]; exact ⟨a1, Or.inl (by omega), a2⟩
  simp only [Nat.zero_add]
  set E0 := [H, PB, i] ++ (List.range K).map hv with hE0
  have hl0 : E0.length = 3 + K := by simp [hE0]; omega
  have g0 : ∀ k < 3, E0.getD k 0 = ([H, PB, i] : List ℕ).getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by simpa using hk)
  have gh : ∀ s < K, E0.getD (3 + s) 0 = hv s := fun s hs => sr2lnkrtTuIp_hdr_getD K hv H PB i s hs
  -- the decomposition of the item index
  set u := i / 4 with hu
  have hu4 : i - 4 * u = i % 4 := by rw [Nat.mod_def]
  have huU : u < nU := by omega
  have hdec := sr2lnkrtTuFi_dec (lab := lab) (nT := nT) (u := u) (by omega)
  have hspec := sr2lnkrtTuFi_T_spec (lab := lab) (nT := nT) (u := u) (by omega)
  set τ := sr2lnkrtTuFiT lab nT u with hτ
  obtain ⟨hτn, hρc, hgL⟩ := hdec
  obtain ⟨-, hIBu, hIBu1⟩ := hspec
  rw [sr2lnkrtTuFi_IB_succ] at hIBu1
  have hIBm := sr2lnkrtTuFi_IB_mono (lab := lab) (show τ + 1 ≤ nT by omega)
  rw [sr2lnkrtTuFi_IB_succ] at hIBm
  have hRBm := sr2lnkrtTuFe_RB_le (lab := lab) hτn
  set r := u - sr2lnkrtTuFiIB lab τ with hr
  set nL := lab.nLab τ with hnL
  have hnL1 : 1 ≤ nL := by omega
  have hcR : nL ≤ lab.cR τ * nL := by
    rcases Nat.eq_zero_or_pos (lab.cR τ) with h | h
    · rw [h] at hρc; exact absurd hρc (Nat.not_lt_zero _)
    · exact Nat.le_mul_of_pos_left _ h
  have hnLU : nL ≤ nU := by omega
  have hrU : r < nU := by omega
  set ρ := r / nL with hρ
  set g := r % nL with hg
  have hgdef : r - nL * ρ = g := by rw [hg, Nat.mod_def]
  have hρr : nL * ρ ≤ r := Nat.mul_div_le r nL
  -- level 3+K: u
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0) (k := 2)
    (by omega) (by rw [g0 2 (by omega)]; rfl) (hWn i (by omega))
  have gu := ldiv (ℓ := 3 + K) hl0 vi (c (hWn 4 (by omega))) (by norm_num) (hWn _ (by omega))
  set E1 := E0 ++ [u] with hE1
  have g1 : ∀ k < 3 + K, E1.getD k 0 = E0.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g1u : E1.getD (3 + K) 0 = u := by
    rw [hE1, ← hl0, ← Nat.add_zero E0.length, sr2lnkrexm_getD_app]; rfl
  -- level 4+K: f
  have gf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 2)
      (by simp [hE1]; omega) (by rw [g1 2 (by omega), g0 2 (by omega)]; rfl) (hWn i (by omega)))
    (mul (c (hWn 4 (by omega))) (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
      (k := 3 + K) (by simp [hE1]; omega) g1u (hWn u (by omega))) (hWn _ (by omega)))
  rw [hu4] at gf
  set E2 := E1 ++ [i % 4] with hE2
  have hl2 : E2.length = 5 + K := by simp [hE2, hE1]; omega
  have g2 : ∀ k < 4 + K, E2.getD k 0 = E1.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by simp [hE1]; omega)
  have g2f : E2.getD (4 + K) 0 = i % 4 := by
    rw [hE2, show 4 + K = E1.length + 0 by simp [hE1]; omega, sr2lnkrexm_getD_app]; rfl
  -- the decode
  have hDc : sr2lnkrtTuDcT (sr2lnkrtTuFiIB lab) nT u = τ := rfl
  have htab : ∀ c ≤ nT, ν (hv 0 + c) = (sr2lnkrtTuFiIB lab c : ℤ) ∧ hv 0 + c < S ∧
      (hv 0 + c < PB ∨ PB + D ≤ hv 0 + c) ∧ (sr2lnkrtTuFiIB lab c : ℤ) ≤ W := by
    intro c hc
    obtain ⟨a1, a2⟩ := hIB c hc
    have := sr2lnkrtTuFi_IB_mono (lab := lab) hc
    exact ⟨a1, by omega, Or.inl a2, hWn _ (by omega)⟩
  set E3 := E2 ++ [τ, r] with hE3
  have hl3 : E3.length = 7 + K := by simp [hE3, hl2]; omega
  have g3 : ∀ k < 5 + K, E3.getD k 0 = E2.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g3τ : E3.getD (5 + K) 0 = τ := by
    rw [hE3, ← hl2, ← Nat.add_zero E2.length, sr2lnkrexm_getD_app]; rfl
  have g3r : E3.getD (6 + K) 0 = r := by
    rw [hE3, show 6 + K = E2.length + 1 by omega, sr2lnkrexm_getD_app]; rfl
  have gh3 : ∀ s < K, E3.getD (3 + s) 0 = hv s := fun s hs => by
    rw [g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), gh s hs]
  -- reads of `NL τ` and `RB τ`
  obtain ⟨nl1, nl2⟩ := hNL τ hτn
  obtain ⟨rb1, rb2⟩ := hRB τ hτn
  have hv3W : (hv 3 : ℤ) ≤ W := (hhdr 3 (by omega)).2
  have hv2W : (hv 2 : ℤ) ≤ W := (hhdr 2 (by omega)).2
  have LNL : ∀ xs : List ℕ, 6 < xs.length → 5 + K < xs.length → xs.getD 6 0 = hv 3 →
      xs.getD (5 + K) 0 = τ →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v 6) (.v (5 + K)))) xs nL 65 := fun xs a1 a2 a3 a4 =>
    ldv (add (vat a1 a3 hv3W) (vat a2 a4 (hWn τ (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl nl2) nl1 (hWn nL (by omega))
  -- level 7+K: ρ
  have e6 : E3.getD 6 0 = hv 3 := by simpa using gh3 3 (by omega)
  have vr := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (k := 6 + K)
    (by omega) g3r (hWn r (by omega))
  have gρ := ldiv (ℓ := 7 + K) hl3 vr
    (LNL (E3 ++ [r]) (by simp; omega) (by simp; omega)
      (by rw [sr2lnkrexm_getD_left _ (by omega), e6])
      (by rw [sr2lnkrexm_getD_left _ (by omega), g3τ])) hnL1 (hWn _ (by omega))
  set E4 := E3 ++ [ρ] with hE4
  have hl4 : E4.length = 8 + K := by simp [hE4, hl3]; omega
  have g4 : ∀ k < 7 + K, E4.getD k 0 = E3.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g4ρ : E4.getD (7 + K) 0 = ρ := by
    rw [hE4, ← hl3, ← Nat.add_zero E3.length, sr2lnkrexm_getD_app]; rfl
  -- level 8+K: g
  have gg := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 6 + K)
      (by omega) (by rw [g4 _ (by omega), g3r]) (hWn r (by omega)))
    (mul (LNL E4 (by omega) (by omega) (by rw [g4 _ (by omega), e6])
      (by rw [g4 _ (by omega), g3τ]))
      (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 7 + K) (by omega)
        g4ρ (hWn ρ (by have := Nat.div_le_self r nL; omega))) (hWn _ (by omega)))
  rw [hgdef] at gg
  set E5 := E4 ++ [g] with hE5
  have hl5 : E5.length = 9 + K := by simp [hE5, hl4]; omega
  have g5 : ∀ k < 8 + K, E5.getD k 0 = E4.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g5g : E5.getD (8 + K) 0 = g := by
    rw [hE5, ← hl4, ← Nat.add_zero E4.length, sr2lnkrexm_getD_app]; rfl
  have hEnv : Sr2lnkrtTuIpEnv K H PB hv τ ρ g E5 := by
    refine ⟨hl5, ?_, ?_, fun s hs => ?_, ?_, ?_, g5g⟩
    · rw [g5 _ (by omega), g4 _ (by omega), g3 _ (by omega), g2 _ (by omega), g1 _ (by omega),
        g0 _ (by omega)]; rfl
    · rw [g5 _ (by omega), g4 _ (by omega), g3 _ (by omega), g2 _ (by omega), g1 _ (by omega),
        g0 _ (by omega)]; rfl
    · rw [g5 _ (by omega), g4 _ (by omega), gh3 s hs]
    · rw [g5 _ (by omega), g4 _ (by omega), g3τ]
    · rw [g5 _ (by omega), g4ρ]
  -- the words
  have vf := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 4 + K)
    (by omega) (by rw [g5 _ (by omega), g4 _ (by omega), g3 _ (by omega), g2f])
    (hWn (i % 4) (by have := Nat.mod_lt i (show 4 > 0 by norm_num); omega))
  have e5 : E5.getD 5 0 = hv 2 := by
    rw [g5 _ (by omega), g4 _ (by omega)]; simpa using gh3 2 (by omega)
  have w0 := add (ldv (add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 5)
      (by omega) e5 hv2W)
      (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 5 + K) (by omega)
        (by rw [g5 _ (by omega), g4 _ (by omega), g3τ]) (hWn τ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl rb2) rb1 (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 7 + K) (by omega)
      (by rw [g5 _ (by omega), g4ρ]) (hWn ρ (by have := Nat.div_le_self r nL; omega)))
    (hWn _ (by
      have : (ρ + 1) * nL ≤ lab.cR τ * nL := by
        have : ρ + 1 ≤ lab.cR τ := hρc
        exact Nat.mul_le_mul_right _ this
      have : ρ ≤ lab.cR τ := by omega
      omega))
  have w1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 8 + K)
    (by omega) g5g (hWn g (by have := Nat.mod_lt r (show nL > 0 by omega); omega))
  have w2 := he2 τ hτn ρ hρc g hgL E5 hEnv
  have w3 := he3 τ hτn ρ hρc g hgL E5 hEnv
  have c0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (hWn 0 (by omega))
  have c1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (hWn 1 (by omega))
  have c2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (hWn 2 (by omega))
  have r2 := eq vf c2 (fun _ => w2) (fun _ => w3)
  have r1 := eq vf c1 (fun _ => w1) (fun _ => r2)
  have r0 := eq vf c0 (fun _ => w0) (fun _ => r1)
  have hbody := lett gρ (lett gg r0)
  have hdc := sr2lnkrtTuDc (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2)
    (ℓ := 5 + K) (kA := 3) (km := 4) (kg := 3 + K) (A := hv 0) (m := nT) (g := u)
    (sr2lnkrtTuFiIB lab) (fun a b h => sr2lnkrtTuFi_IB_mono h) (by simp [sr2lnkrtTuFiIB]) hl2
    (by omega) (by omega) (by omega)
    (by rw [g2 _ (by omega), g1 _ (by omega)]; simpa using gh 0 (by omega))
    (by rw [g2 _ (by omega), g1 _ (by omega), h1.symm]; simpa using gh 1 (by omega))
    (by rw [g2 _ (by omega), g1u]) htab hSW (hWn _ (by omega)) (b := _) (y := _) (tb := _)
    (by rw [hDc]; exact hbody)
  have htop := lett gu (lett gf hdc)
  have hval : (if i % 4 = 0 then sr2lnkrtTuFeRB lab τ + ρ else if i % 4 = 1 then g else
      if i % 4 = 2 then (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) else sh τ ρ g) =
      sr2lnkrtTuFiIt lab sh nT u (i % 4) := by
    unfold sr2lnkrtTuFiIt; rfl
  rw [hval] at htop
  have hT1 := sr2lnkrexm_ldT_mono (x := i) (y := 4) (X := 4 * nU + 4) (Y := 4 * nU + 4)
    (by omega) (by omega)
  have hT2 := sr2lnkrexm_ldT_mono (x := r) (y := nL) (X := 4 * nU + 4) (Y := 4 * nU + 4)
    (by omega) (by omega)
  have hT3 := sr2lnkrtTuDc_tm_mono (le_refl nT)
  refine htop.mono ?_
  unfold sr2lnkrtTuIpT
  simp only [max_def]
  split_ifs <;> omega

end Sr2lnkrexG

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
# Nested kind RAM, wTups tail: the item table `ITM` (`ModSr2LayNestedKindRamTuTlIt`)

Prefix `sr2lnkrtTuTlIt`. `ITM[4u + f] = sr2lnkrtTuFiIt lab sh nT u f` for `u < nU = IB nT`: `sr2lnkrtTuK_meets` with the expression
`sr2lnkrtTuIpE K e2 e3` (header `hv = [IB, nT, RB, NL, ...]`, `K = hv.length`). The read cells `IB[0..nT]`, `RB[0..nT)`, `NL[0..nT)`
must be at `< PB`, outside the header and outside the table; `e2` (the `vOf` word) and `e3` (the `sh` word) are rule hypotheses
at the round memory `ν` (`sr2lnkrtTuKNu`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuTlIt_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ)
    {e2 e3 : Sr2lnkrexE} {t2 t3 : ℕ} {hv : List ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuIpE hv.length e2 e3)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB nT nU : ℕ}
    (hnU : sr2lnkrtTuFiIB lab nT = nU) (hn : n = 4 * nU)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuIpE hv.length e2 e3) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hK : 4 ≤ hv.length) (h1 : hv.getD 1 0 = nT)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hIB : ∀ c ≤ nT, μ (hv.getD 0 0 + c) = (sr2lnkrtTuFiIB lab c : ℤ) ∧ hv.getD 0 0 + c < PB ∧
      (hv.getD 0 0 + c < H ∨ H + hv.length ≤ hv.getD 0 0 + c) ∧ (hv.getD 0 0 + c < A ∨ A + n ≤ hv.getD 0 0 + c))
    (hRB : ∀ τ < nT, μ (hv.getD 2 0 + τ) = (sr2lnkrtTuFeRB lab τ : ℤ) ∧ hv.getD 2 0 + τ < PB ∧
      (hv.getD 2 0 + τ < H ∨ H + hv.length ≤ hv.getD 2 0 + τ) ∧ (hv.getD 2 0 + τ < A ∨ A + n ≤ hv.getD 2 0 + τ))
    (hNL : ∀ τ < nT, μ (hv.getD 3 0 + τ) = (lab.nLab τ : ℤ) ∧ hv.getD 3 0 + τ < PB ∧
      (hv.getD 3 0 + τ < H ∨ H + hv.length ≤ hv.getD 3 0 + τ) ∧ (hv.getD 3 0 + τ < A ∨ A + n ≤ hv.getD 3 0 + τ))
    (hW : ((16 * (4 * nU + nT + sr2lnkrtTuFeRB lab nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (he2 : ∀ i < n, ∀ ν : ℕ → ℤ, sr2lnkrtTuKNu PB D A H hv
        (fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) μ i ν →
      ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, ∀ xs,
        Sr2lnkrtTuIpEnv hv.length H PB (fun s => hv.getD s 0) τ ρ g xs →
        Sr2lnkrexG lim.word lim.space PB D ν e2 xs ((lab.vOf τ ρ g).elim 0 fun v => v.val + 1) t2)
    (he3 : ∀ i < n, ∀ ν : ℕ → ℤ, sr2lnkrtTuKNu PB D A H hv
        (fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) μ i ν →
      ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, ∀ xs,
        Sr2lnkrtTuIpEnv hv.length H PB (fun s => hv.getD s 0) τ ρ g xs →
        Sr2lnkrexG lim.word lim.space PB D ν e3 xs (sh τ ρ g) t3) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (sr2lnkrtTuIpT hv.length nU nT t2 t3))
      (sr2lnkrtTuKPost PB D A n H hv (fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) μ) := by
  refine sr2lnkrtTuK_meets hp hfp hq hdiv hpow hlog _ hAO hAS hD hsp hsw hd hHP hHA ?_
  intro i hi ν hν
  have hi4 : i < 4 * nU := by omega
  refine Sr2lnkrexG.sr2lnkrtTuIp_G hK (fun s => hv.getD s 0) lab sh hnU hi4 hHP (by omega) (fun s hs => ?_) h1 ?_ ?_ ?_ hsw hW
    (he2 i hi ν hν) (he3 i hi ν hν)
  · exact ⟨hν.hd hs, hvW s hs⟩
  · intro c hc
    obtain ⟨a1, a2, a3, a4⟩ := hIB c hc
    refine ⟨?_, a2⟩
    rw [hν.keep a2 a3 (by omega), a1]
  · intro τ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hRB τ hτ
    refine ⟨?_, a2⟩
    rw [hν.keep a2 a3 (by omega), a1]
  · intro τ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hNL τ hτ
    refine ⟨?_, a2⟩
    rw [hν.keep a2 a3 (by omega), a1]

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
# Nested kind RAM, wTups tail: the item sub-expressions `e2`, `e3` (`ModSr2LayNestedKindRamTuTlItE`)

Prefix `sr2lnkrtTuTlItE`. At the `IpE` environment (`Sr2lnkrtTuIpEnv`, header `[IB, nT, RB, NL, ...]`, `τ ρ g` at `5+K, 7+K, 8+K`):
* the cell index `idx = (RB τ + ρ) * nI + g`  (**`sr2lnkrtTuTlItEIdx`**),
* **`e2 = VOF[idx]`** (`sr2lnkrtTuTlItE2`): the `vOf` word,
* **`e3 = if VOF[idx] = 0 then 0 else PH[RCL[idx]]`** (`sr2lnkrtTuTlItE3`): the `sh` word (`PH` = the padded `ψ` table `PH'`).
Rules `sr2lnkrtTuTlItE2_G`, `sr2lnkrtTuTlItE3_G` (read cells given as facts at the round memory).
**Runtime constants (GA):** `nI`, `VOF`, `RCL`, `PH` are no longer `.c` of the body: they are words `sI`, `sV`, `sR`, `sP` of the ITM stage's OWN header `hv`
(the argument list of the stage, `Sr2lnkrtTuIpEnv`: word `s` at `3 + s`), laid out `hv = [IB, nT, RB, NL, nI, VOF, RCL, PH]` (`sI = 4, sV = 5, sR = 6, sP = 7`, `K = hv.length = 8`);
hypotheses `hsI : sI < K`, `hvI : hv sI = nI` etc.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The cell index. -/
def sr2lnkrtTuTlItEIdx (K sI : ℕ) : Sr2lnkrexE :=
  .add (.mul (.add (.ld (.add (.v 5) (.v (5 + K)))) (.v (7 + K))) (.v (3 + sI))) (.v (8 + K))

def sr2lnkrtTuTlItE2 (K sI sV : ℕ) : Sr2lnkrexE := .ld (.add (.v (3 + sV)) (sr2lnkrtTuTlItEIdx K sI))

def sr2lnkrtTuTlItE3 (K sI sV sR sP : ℕ) : Sr2lnkrexE :=
  .eq (sr2lnkrtTuTlItE2 K sI sV) (.c 0) (.c 0)
    (.ld (.add (.v (3 + sP)) (.ld (.add (.v (3 + sR)) (sr2lnkrtTuTlItEIdx K sI)))))

/-- A cell fact: readable at `B + i`, value `y`. -/
def Sr2lnkrtTuTlCell (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (B i y : ℕ) : Prop :=
  ν (B + i) = y ∧ B + i < S ∧ (B + i < PB ∨ PB + D ≤ B + i) ∧ (y : ℤ) ≤ W

theorem sr2lnkrtTuTlItEIdx_G {W : ℤ} {S PB D H K nI τ ρ g rb M sI : ℕ} {ν : ℕ → ℤ} {hv : ℕ → ℕ} {xs : List ℕ}
    (hK : 4 ≤ K) (hsI : sI < K) (hvI : hv sI = nI) (he : Sr2lnkrtTuIpEnv K H PB hv τ ρ g xs) (hrb : ν (hv 2 + τ) = rb)
    (hrbS : hv 2 + τ < S) (hrbO : hv 2 + τ < PB ∨ PB + D ≤ hv 2 + τ) (hrbW : (rb : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : (rb + ρ) * nI + g + nI + ρ + rb + τ + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlItEIdx K sI) xs ((rb + ρ) * nI + g) 400 := by
  obtain ⟨hl, h0, h1, hh, hτ, hρ, hg⟩ := he
  have hWn : ∀ a : ℕ, (a ≤ S ∨ a ≤ M) → (a : ℤ) ≤ W := fun a ha => by
    rcases ha with ha | ha
    · exact le_trans (by exact_mod_cast ha) hSW
    · exact le_trans (by exact_mod_cast ha) hMW
  have v5 : xs.getD 5 0 = hv 2 := by simpa using hh 2 (by omega)
  have a1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 5)
    (by omega) v5 (hWn _ (by omega))
  have a2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 5 + K)
    (by omega) hτ (hWn τ (by omega))
  have a3 := Sr2lnkrexG.add a1 a2 (hWn _ (by omega))
  have a4 := Sr2lnkrexG.ldv a3 hrbS hrbO hrb hrbW
  have a5 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 7 + K)
    (by omega) hρ (hWn ρ (by omega))
  have a6 := Sr2lnkrexG.add a4 a5 (hWn _ (by omega))
  have a7 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 3 + sI)
    (by omega) ((hh sI hsI).trans hvI) (hWn nI (by omega))
  have a8 := Sr2lnkrexG.mul a6 a7 (hWn _ (by omega))
  have a9 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 8 + K)
    (by omega) hg (hWn g (by omega))
  exact (Sr2lnkrexG.add a8 a9 (hWn _ (by omega))).mono (by omega)

theorem sr2lnkrtTuTlItE2_G {W : ℤ} {S PB D H K nI τ ρ g rb M VOF y sI sV : ℕ} {ν : ℕ → ℤ} {hv : ℕ → ℕ}
    {xs : List ℕ} (hK : 4 ≤ K) (hsI : sI < K) (hvI : hv sI = nI) (hsV : sV < K) (hvV : hv sV = VOF) (he : Sr2lnkrtTuIpEnv K H PB hv τ ρ g xs) (hrb : ν (hv 2 + τ) = rb)
    (hrbS : hv 2 + τ < S) (hrbO : hv 2 + τ < PB ∨ PB + D ≤ hv 2 + τ) (hrbW : (rb : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : (rb + ρ) * nI + g + nI + ρ + rb + τ + 1 ≤ M)
    (hy : Sr2lnkrtTuTlCell W S PB D ν VOF ((rb + ρ) * nI + g) y) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlItE2 K sI sV) xs y 500 := by
  have hWn : ∀ a : ℕ, (a ≤ S ∨ a ≤ M) → (a : ℤ) ≤ W := fun a ha => by
    rcases ha with ha | ha
    · exact le_trans (by exact_mod_cast ha) hSW
    · exact le_trans (by exact_mod_cast ha) hMW
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have gi := sr2lnkrtTuTlItEIdx_G (nI := nI) hK hsI hvI he hrb hrbS hrbO hrbW hSW hMW (by omega)
  have gc := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 3 + sV)
    (by obtain ⟨hl, -⟩ := he; omega) ((he.2.2.2.1 sV hsV).trans hvV) (hWn VOF (by omega))
  have ga := Sr2lnkrexG.add gc gi (hWn _ (by omega))
  exact (Sr2lnkrexG.ldv ga y2 y3 y1 y4).mono (by omega)

theorem sr2lnkrtTuTlItE3_G {W : ℤ} {S PB D H K nI τ ρ g rb M VOF RCL PH v r p sI sV sR sP : ℕ} {ν : ℕ → ℤ}
    {hv : ℕ → ℕ} {xs : List ℕ} (hK : 4 ≤ K) (hsI : sI < K) (hvI : hv sI = nI) (hsV : sV < K) (hvV : hv sV = VOF)
    (hsR : sR < K) (hvR : hv sR = RCL) (hsP : sP < K) (hvP : hv sP = PH) (he : Sr2lnkrtTuIpEnv K H PB hv τ ρ g xs)
    (hrb : ν (hv 2 + τ) = rb)
    (hrbS : hv 2 + τ < S) (hrbO : hv 2 + τ < PB ∨ PB + D ≤ hv 2 + τ) (hrbW : (rb : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : (rb + ρ) * nI + g + nI + ρ + rb + τ + 1 ≤ M)
    (hv' : Sr2lnkrtTuTlCell W S PB D ν VOF ((rb + ρ) * nI + g) v)
    (hr : v ≠ 0 → Sr2lnkrtTuTlCell W S PB D ν RCL ((rb + ρ) * nI + g) r)
    (hp : v ≠ 0 → Sr2lnkrtTuTlCell W S PB D ν PH r p) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlItE3 K sI sV sR sP) xs (if v = 0 then 0 else p) 1500 := by
  have hWn : ∀ a : ℕ, (a ≤ S ∨ a ≤ M) → (a : ℤ) ≤ W := fun a ha => by
    rcases ha with ha | ha
    · exact le_trans (by exact_mod_cast ha) hSW
    · exact le_trans (by exact_mod_cast ha) hMW
  have g2 := sr2lnkrtTuTlItE2_G hK hsI hvI hsV hvV he hrb hrbS hrbO hrbW hSW hMW (by omega) hv'
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (n := 0)
    (hWn 0 (by omega))
  unfold sr2lnkrtTuTlItE3
  refine (Sr2lnkrexG.eq g2 g0 (vp := 0) (vq := p) (tp := 10) (tq := 900) (fun _ => g0) (fun hne => ?_)).mono
    (by omega)
  obtain ⟨r1, r2, r3, r4⟩ := hr hne
  obtain ⟨p1, p2, p3, p4⟩ := hp hne
  obtain ⟨v1, v2, v3, v4⟩ := hv'
  have gi := sr2lnkrtTuTlItEIdx_G (nI := nI) hK hsI hvI he hrb hrbS hrbO hrbW hSW hMW (by omega)
  have gR := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 3 + sR)
    (by obtain ⟨hl, -⟩ := he; omega) ((he.2.2.2.1 sR hsR).trans hvR) (hWn RCL (by omega))
  have gPH := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs) (k := 3 + sP)
    (by obtain ⟨hl, -⟩ := he; omega) ((he.2.2.2.1 sP hsP).trans hvP) (hWn PH (by omega))
  have ga := Sr2lnkrexG.add gR gi (hWn _ (by omega))
  have gl := Sr2lnkrexG.ldv ga r2 r3 r1 r4
  have gb := Sr2lnkrexG.add gPH gl (hWn _ (by omega))
  exact (Sr2lnkrexG.ldv gb p2 p3 p1 p4).mono (by omega)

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
# Nested kind RAM, wTups tail: the concrete ITM stage (`ModSr2LayNestedKindRamTuTlItC`)

Prefix `sr2lnkrtTuTlItC`. **`sr2lnkrtTuTlItC_meets`** = `sr2lnkrtTuTlIt_meets` with `e2 = VOF[idx]`, `e3 = if VOF[idx] = 0 then 0 else PH[RCL[idx]]`
(`sr2lnkrtTuTlItE2/E3`, `idx = (RB τ + ρ) * nI + g`). Memory-form cell facts at `μ` (below `PB`, outside header and table):
`VOF[idx] = (vOf τ ρ g).elim 0 (·.val + 1)`; where that is nonzero, `RCL[idx] = r τ ρ g` and `PH[r τ ρ g] = sh τ ρ g`; where zero, `sh τ ρ g = 0`.
Post: `ITM[4u + f] = sr2lnkrtTuFiIt lab sh nT u f`.
**Runtime constants (GA):** `nI VOF RCL PH` are words `sI sV sR sP` of the stage header `hv` (`hv = [IB, nT, RB, NL, nI, VOF, RCL, PH]`, indices `4..7`): hypotheses
`hsI : sI < hv.length`, `hvI : hv.getD sI 0 = nI`, etc. The stage expression is `IpE hv.length (ItE2 hv.length sI sV) (ItE3 hv.length sI sV sR sP)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A cell fact in memory form: below `PB`, outside the header and the table, readable, value `y`. -/
def Sr2lnkrtTuTlCellM (W : ℤ) (S PB H K A n : ℕ) (μ : ℕ → ℤ) (B i y : ℕ) : Prop :=
  μ (B + i) = y ∧ B + i < S ∧ B + i < PB ∧ (B + i < H ∨ H + K ≤ B + i) ∧ (B + i < A ∨ A + n ≤ B + i) ∧
    (y : ℤ) ≤ W

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuTlItC_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ)
    {hv : List ℕ} {nI VOF RCL PH sI sV sR sP : ℕ}
    (hsI : sI < hv.length) (hvI : hv.getD sI 0 = nI) (hsV : sV < hv.length) (hvV : hv.getD sV 0 = VOF)
    (hsR : sR < hv.length) (hvR : hv.getD sR 0 = RCL) (hsP : sP < hv.length) (hvP : hv.getD sP 0 = PH)
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length sI sV) (sr2lnkrtTuTlItE3 hv.length sI sV sR sP))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB nT nU : ℕ}
    (hnU : sr2lnkrtTuFiIB lab nT = nU) (hn : n = 4 * nU)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length sI sV)
      (sr2lnkrtTuTlItE3 hv.length sI sV sR sP)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hK : 4 ≤ hv.length) (h1 : hv.getD 1 0 = nT)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hIB : ∀ c ≤ nT, μ (hv.getD 0 0 + c) = (sr2lnkrtTuFiIB lab c : ℤ) ∧ hv.getD 0 0 + c < PB ∧
      (hv.getD 0 0 + c < H ∨ H + hv.length ≤ hv.getD 0 0 + c) ∧ (hv.getD 0 0 + c < A ∨ A + n ≤ hv.getD 0 0 + c))
    (hRB : ∀ τ < nT, μ (hv.getD 2 0 + τ) = (sr2lnkrtTuFeRB lab τ : ℤ) ∧ hv.getD 2 0 + τ < PB ∧
      (hv.getD 2 0 + τ < H ∨ H + hv.length ≤ hv.getD 2 0 + τ) ∧ (hv.getD 2 0 + τ < A ∨ A + n ≤ hv.getD 2 0 + τ))
    (hNL : ∀ τ < nT, μ (hv.getD 3 0 + τ) = (lab.nLab τ : ℤ) ∧ hv.getD 3 0 + τ < PB ∧
      (hv.getD 3 0 + τ < H ∨ H + hv.length ≤ hv.getD 3 0 + τ) ∧ (hv.getD 3 0 + τ < A ∨ A + n ≤ hv.getD 3 0 + τ))
    (hW : ((16 * (4 * nU + nT + sr2lnkrtTuFeRB lab nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hRBS : ∀ τ < nT, hv.getD 2 0 + τ < lim.space ∧ (sr2lnkrtTuFeRB lab τ : ℤ) ≤ lim.word)
    {M : ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (hvof : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      Sr2lnkrtTuTlCellM lim.word lim.space PB H hv.length A n μ VOF ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g)
        ((lab.vOf τ ρ g).elim 0 fun v => v.val + 1) ∧
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g + nI + ρ + sr2lnkrtTuFeRB lab τ + τ + 1 ≤ M)
    (hrcl : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ≠ 0 →
      ∃ r, Sr2lnkrtTuTlCellM lim.word lim.space PB H hv.length A n μ RCL ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) r ∧
        Sr2lnkrtTuTlCellM lim.word lim.space PB H hv.length A n μ PH r (sh τ ρ g))
    (hsh0 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0 →
      sh τ ρ g = 0) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (sr2lnkrtTuIpT hv.length nU nT 500 1500))
      (sr2lnkrtTuKPost PB D A n H hv (fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) μ) := by
  have key : ∀ i < n, ∀ ν : ℕ → ℤ, sr2lnkrtTuKNu PB D A H hv
      (fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4)) μ i ν → ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      ν (hv.getD 2 0 + τ) = (sr2lnkrtTuFeRB lab τ : ℤ) ∧
      Sr2lnkrtTuTlCell lim.word lim.space PB D ν VOF ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g)
        ((lab.vOf τ ρ g).elim 0 fun v => v.val + 1) := by
    intro i hi ν hν τ hτ ρ hρ g hg
    obtain ⟨b1, b2, b3, b4⟩ := hRB τ hτ
    obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, -⟩ := hvof τ hτ ρ hρ g hg
    refine ⟨by rw [hν.keep b2 b3 (by omega), b1], ?_, c2, Or.inl c3, c6⟩
    rw [hν.keep c3 c4 (by omega), c1]
  refine sr2lnkrtTuTlIt_meets lab sh hp hfp hq hdiv hpow hlog hnU hn hAO hAS hD hsp hsw hd hHP hHA hK h1 hvW
    hIB hRB hNL hW ?_ ?_
  · intro i hi ν hν τ hτ ρ hρ g hg xs he
    obtain ⟨k1, k2⟩ := key i hi ν hν τ hτ ρ hρ g hg
    obtain ⟨-, hMb⟩ := hvof τ hτ ρ hρ g hg
    obtain ⟨b1, b2, b3, b4⟩ := hRB τ hτ
    exact sr2lnkrtTuTlItE2_G (M := M) hK hsI hvI hsV hvV he k1 (hRBS τ hτ).1 (Or.inl b2) (hRBS τ hτ).2 hsw hMW (by omega) k2
  · intro i hi ν hν τ hτ ρ hρ g hg xs he
    obtain ⟨k1, k2⟩ := key i hi ν hν τ hτ ρ hρ g hg
    obtain ⟨-, hMb⟩ := hvof τ hτ ρ hρ g hg
    obtain ⟨b1, b2, b3, b4⟩ := hRB τ hτ
    by_cases hz : (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0
    · have := sr2lnkrtTuTlItE3_G (M := M) (RCL := RCL) (PH := PH) (r := 0) (p := 0) hK hsI hvI hsV hvV hsR hvR hsP hvP he k1
        (hRBS τ hτ).1 (Or.inl b2) (hRBS τ hτ).2 hsw hMW (by omega) k2 (fun h => absurd hz h) (fun h => absurd hz h)
      rw [hsh0 τ hτ ρ hρ g hg hz]; simpa [hz] using this
    · obtain ⟨r, ⟨r1, r2, r3, r4, r5, r6⟩, ⟨p1, p2, p3, p4, p5, p6⟩⟩ := hrcl τ hτ ρ hρ g hg hz
      have := sr2lnkrtTuTlItE3_G (M := M) (RCL := RCL) (PH := PH) hK hsI hvI hsV hvV hsR hvR hsP hvP he k1
        (hRBS τ hτ).1 (Or.inl b2) (hRBS τ hτ).2 hsw hMW (by omega) k2
        (fun _ => ⟨by rw [hν.keep r3 r4 (by omega), r1], r2, Or.inl r3, r6⟩)
        (fun _ => ⟨by rw [hν.keep p3 p4 (by omega), p1], p2, Or.inl p3, p6⟩)
      simpa [hz] using this

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the receiving individual `eg` (`ModSr2LayNestedKindRamTuNxI`)

Prefix `sr2lnkrtTuNx`.
* `sr2lnkrtTuNxInE FI FA HY Λ ℓ la`: the individual index `sr2lnktInd Z t a` of the pool word `a`
  (level `la`): the rI-encoding of the low parts `af a q % 2^{HY[g·2+q]}` (`HY` = the shift
  table `hi g`, `yi g` of ModSr2LayNestedKindRamEdSt), with long remainders.
  **`Sr2lnkrexG.sr2lnkrtTuNx_in`** (flat value), bridge **`sr2lnkrtTuNx_in_eq`**
  (`(sr2lnktYOf Z t fp).ind (Γ.tag t a)` is the flat value).
* `sr2lnkrtTuNxEgE`: `eg = [famIx λ' ≠ famIx λ] · ind(λ')` (family indices at levels).
  **`Sr2lnkrexG.sr2lnkrtTuNx_eg`**, bridge **`sr2lnkrtTuNx_eg_eq`** (`= lab.eg x`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The individual field of flat index `i` (level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrtTuNxIvE (FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLmd (ℓ + 1) (sr2lnkrexrDigL FA Λ (ℓ + 1) (v la) (sr2lnkrtEdStI25 (ℓ + 2) ℓ))
    (pow2 (sr2lnkrtEdStHE HY Λ (ℓ + 2) ℓ))


/-- The per-field time. -/
def sr2lnkrtTuNxIvT (nT X PA nA lA wm lH : ℕ) : ℕ :=
  3000 + 200 * nT + 30 * wm + 15 * lH + sr2lnkrexeTDL X PA nA lA wm + sr2lnkrexmLdT PA (2 ^ wm) +
    150



namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}




end Sr2lnkrexG

/-! ## Bridges -/

section Br

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- `ind` only reads the tag fields. -/
theorem sr2lnkrtTuNx_ind_tag (a : ℕ) : sr2lnktInd Z t (Γ.tag t a) = sr2lnktInd Z t a := by
  unfold sr2lnktInd
  refine sr2lnkl_enc_congr fun s hs g hg c hc q hq _ => ?_
  rw [Γ.nkt_af_tag hs hg hc (by omega) a]

/-- **The individual index, flat form.** -/
theorem sr2lnkrtTuNx_in_eq (a : ℕ) :
    (sr2lnktYOf Z t fp).ind (Γ.tag t a) =
      sr2itEncS (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)) fun i =>
        incSplitDigit (sr2lnkrtEdStBA (Γ := Γ) t) a (i / 2 * 5 + i % 2) %
          2 ^ (if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent)
            else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent)) %
        (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)).getD i 1 := by
  show sr2lnktInd Z t (Γ.tag t a) = _
  rw [sr2lnkrtTuNx_ind_tag]
  unfold sr2lnktInd sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  unfold sr2lnktWI
  by_cases h : j % 2 = 0
  · simp only [if_pos h]; rw [sr2lnkrtEdSt_af t a hj rfl]
  · simp only [if_neg h]; rw [sr2lnkrtEdSt_af t a hj rfl]


end Br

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
# Nested kind RAM, wTups front end: the entry table with dummy rows (`ModSr2LayNestedKindRamTuFd`)

Prefix `sr2lnkrtTuFd`. Pure.

**`sr2lnkrtTuFd_recList`**: an entry table with one row per listing row `q < n`, the real rows
(`sr2lnkrtTuFeOk`) holding the words `sr2lnkrtTuLmW` of their entry and the other rows an empty
L range (`hi q ≤ lo q`), makes the generic record pass emit exactly the L rows of the entries
`sr2lnkrtTuFeEnt` (the `hRL` field of `Sr2lnkrtTuBeIn`).
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nPv : ℕ}

theorem sr2lnkrtTuFd_flatMap_filter {α β : Type*} (G : α → List β) (p : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = false → G a = []) → l.flatMap G = (l.filter p).flatMap G
  | [], _ => rfl
  | a :: l, h => by
    have ih := sr2lnkrtTuFd_flatMap_filter G p l fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, List.flatMap_cons, ih]
    · rw [if_neg hp, h a List.mem_cons_self (by simpa using hp), List.nil_append, ih]

section

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)

/-- **The record pass over the entry table with dummy rows.** -/
theorem sr2lnkrtTuFd_recList (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (X : ℕ → Sr2lcEdge numR numJ nPv) (n R0 nLm cZ : ℕ) (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ)
    (ph : ℕ → ℤ)
    (hok : ∀ q < n, sr2lnkrtTuFeOk lab X q →
      (∀ f < 9, ed q f = (sr2lnkrtTuLmW π F (sr2lnkrtTuFeE lab X R0 nLm cZ q)).getD f 0) ∧
      lo q = sr2lkrtLo csr (X q) ∧ hi q = sr2lkrtHi csr (X q) ∧
      ph (ed q 7) = ((ξ (F.cls ((X q).1, π (X q).2.1)).val).val : ℤ) ∧
      ph (ed q 8) = ((ψ cZ).val : ℤ))
    (hdum : ∀ q < n, ¬ sr2lnkrtTuFeOk lab X q → hi q ≤ lo q) :
    sr2lkrtRecList n ed lo hi (fun p => μ (csr.L_VAL + p)) ph ((2 ^ w : ℕ) : ℤ) =
      (sr2lnkrtTuLlList csr π F ξ ψ (sr2lnkrtTuFeEnt lab X n R0 nLm cZ)).map
        sr2lnkrtTuLmRow := by
  set I := sr2lnkrtTuFeIx lab X n with hI
  have hmem : ∀ q ∈ I, q < n ∧ sr2lnkrtTuFeOk lab X q := by
    intro q hq
    simpa [hI, sr2lnkrtTuFeIx] using hq
  have step1 : sr2lkrtRecList n ed lo hi (fun p => μ (csr.L_VAL + p)) ph ((2 ^ w : ℕ) : ℤ) =
      sr2lkrtRecList I.length (fun k => ed (I.getD k 0)) (fun k => lo (I.getD k 0))
        (fun k => hi (I.getD k 0)) (fun p => μ (csr.L_VAL + p)) ph ((2 ^ w : ℕ) : ℤ) := by
    unfold sr2lkrtRecList
    rw [sr2lnkrtTuFd_flatMap_filter _ (fun q => decide (sr2lnkrtTuFeOk lab X q)) _ ?_]
    · rw [sr2lnkrtTuLm_flatMap _ 0]
      rfl
    · intro q hq hp
      rw [List.mem_range] at hq
      have := hdum q hq (by simpa using hp)
      rw [Nat.sub_eq_zero_of_le this]; rfl
  rw [step1]
  have hlen : (sr2lnkrtTuFeEnt lab X n R0 nLm cZ).length = I.length := List.length_map _
  have hget : ∀ k (hk : k < (sr2lnkrtTuFeEnt lab X n R0 nLm cZ).length),
      (sr2lnkrtTuFeEnt lab X n R0 nLm cZ)[k] = sr2lnkrtTuFeE lab X R0 nLm cZ (I.getD k 0) ∧
        I.getD k 0 ∈ I := by
    intro k hk
    have hk' : k < I.length := hlen ▸ hk
    refine ⟨?_, ?_⟩
    · simp only [sr2lnkrtTuFeEnt, List.getElem_map, ← hI, List.getD_eq_getElem _ _ hk']
    · rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  have := sr2lnkrtTuLm_list csr hLR π F ξ ψ (sr2lnkrtTuFeEnt lab X n R0 nLm cZ)
    (fun k => ed (I.getD k 0)) (fun k => lo (I.getD k 0)) (fun k => hi (I.getD k 0)) ph
    (fun q hq f hf => by
      obtain ⟨e1, e2⟩ := hget q hq
      obtain ⟨m1, m2⟩ := hmem _ e2
      rw [e1]; exact (hok _ m1 m2).1 f hf)
    (fun q hq => by
      obtain ⟨e1, e2⟩ := hget q hq
      obtain ⟨m1, m2⟩ := hmem _ e2
      rw [e1]; exact ⟨(hok _ m1 m2).2.1, (hok _ m1 m2).2.2.1⟩)
    (fun q hq => by
      obtain ⟨e1, e2⟩ := hget q hq
      obtain ⟨m1, m2⟩ := hmem _ e2
      rw [e1]; exact ⟨(hok _ m1 m2).2.2.2.1, (hok _ m1 m2).2.2.2.2⟩)
  rw [hlen] at this
  exact this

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


/-!
# Nested kind RAM, wTups front end: the entry-table words are the entries (`ModSr2LayNestedKindRamTuEw`)

Prefix `sr2lnkrtTuEw`. Pure.

With the sorted rows `row q = sr2lnkrtTuEwRow (X q)` = `[K, eg, rv, v, v', j, s1, cls]` (`rv = sr2lnkrtTuEwRv nP`, cast `sr2lnkrtTuEw_rv`)
(`s1 = slot + 1` in range, else `0`) and keys monotone, the entry expression value
`sr2lnkrtTuEtV` at `9q + f` is
* `(sr2lnkrtTuLmW π F (sr2lnkrtTuFeE … q)).getD f 0` at a real row (**`sr2lnkrtTuEw_ok`**);
* `0, DUMJ, …, cZ, cZ` at a dummy row (**`sr2lnkrtTuEw_dum`**),
which are the hypotheses `hok` (word part) / `hdum` of `sr2lnkrtTuFd_recList`.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nPv : ℕ}

section

variable (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)

/-- The in-range slot word `s1`. -/
def sr2lnkrtTuEwS1 (x : Sr2lcEdge numR numJ nPv) : ℕ :=
  if lab.erow x < lab.cR (lab.etup x) ∧ lab.ename x < lab.cJ (lab.etup x) then
    sr2lnkrtTuFeSl lab x + 1 else 0

/-- The RPB word as a natural. -/
def sr2lnkrtTuEwRv (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) : ℕ :=
  if x.2.2.2.val < nP then x.2.2.2.val + 1 else 0

theorem sr2lnkrtTuEw_rv (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) :
    ((sr2lnkrtTuEwRv nP x : ℕ) : ℤ) = sr2lnkrtTuFeRv nP x := by
  unfold sr2lnkrtTuEwRv sr2lnkrtTuFeRv; split_ifs <;> simp

/-- **The sorted edge row** of an edge. -/
def sr2lnkrtTuEwRow (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) : List ℕ :=
  [sr2lnkrtTuFeK lab x, lab.eg x, sr2lnkrtTuEwRv nP x, x.2.2.1.val, x.1.val, x.2.1.val,
    sr2lnkrtTuEwS1 lab x, (F.cls (x.1, π x.2.1)).val]

end

variable {lab : Sr2ltmLab numR numJ nPv} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
  {X : ℕ → Sr2lcEdge numR numJ nPv} {n nP : ℕ} {row : ℕ → ℕ → ℕ}

theorem sr2lnkrtTuEw_div {q f : ℕ} (hf : f < 9) : (9 * q + f) / 9 = q ∧
    9 * q + f - 9 * ((9 * q + f) / 9) = f := by
  have : (9 * q + f) / 9 = q := by omega
  exact ⟨this, by rw [this]; omega⟩

/-- The real flag is the `Ok` test. -/
theorem sr2lnkrtTuEw_real (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    {q : ℕ} (hq : q < n) :
    (sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0) = 1 ↔ sr2lnkrtTuFeOk lab X q) := by
  rw [sr2lnkrtTuFeOk, sr2lnkrtTuFe_st_of_sorted hmono hq]
  have h6 : row q 6 = sr2lnkrtTuEwS1 lab (X q) := by rw [hrow q hq]; rfl
  have h0 : row q 0 = sr2lnkrtTuFeK lab (X q) := by rw [hrow q hq]; rfl
  have hs : row q 6 = 0 ↔ ¬ (lab.erow (X q) < lab.cR (lab.etup (X q)) ∧
      lab.ename (X q) < lab.cJ (lab.etup (X q))) := by
    rw [h6, sr2lnkrtTuEwS1]; split_ifs with h <;> simp [h]
  unfold sr2lnkrtTuEtRv
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0
    by_cases h : row 0 6 = 0
    · simp only [if_pos rfl, if_pos h]; have := hs.1 h; tauto
    · simp only [if_pos rfl, if_neg h]; have := hs; tauto
  · have hp : row (q - 1) 0 = sr2lnkrtTuFeK lab (X (q - 1)) := by rw [hrow (q - 1) (by omega)]; rfl
    rw [if_neg (by omega), hp, h0]
    by_cases hk : sr2lnkrtTuFeK lab (X (q - 1)) = sr2lnkrtTuFeK lab (X q)
    · simp only [if_pos hk]; constructor
      · intro h; omega
      · rintro ⟨h1 | h1, -⟩ <;> [omega; exact absurd hk h1]
    · simp only [if_neg hk]
      by_cases h : row q 6 = 0
      · simp only [if_pos h]; have := hs.1 h; tauto
      · simp only [if_neg h]; have := hs; tauto

/-- **Real rows hold the entry words.** -/
theorem sr2lnkrtTuEw_ok {R0 nLm cZ DUMJ : ℕ}
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    {q : ℕ} (hq : q < n) (hok : sr2lnkrtTuFeOk lab X q) :
    ∀ f < 9, sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + f) =
      (sr2lnkrtTuLmW π F (sr2lnkrtTuFeE lab X R0 nLm cZ q)).getD f 0 := by
  intro f hf
  obtain ⟨d1, d2⟩ := sr2lnkrtTuEw_div (q := q) hf
  have hr := (sr2lnkrtTuEw_real hrow hmono hq).2 hok
  obtain ⟨-, hR, hN⟩ := hok
  unfold sr2lnkrtTuEtV
  rw [d2, d1, if_pos hr]
  have hc : ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0 := hrow q hq
  unfold sr2lnkrtTuEtRwv
  interval_cases f <;> simp [hc, sr2lnkrtTuEwRow, sr2lnkrtTuLmW, sr2lnkrtTuFeE, sr2lnkrtTuEwS1, hR, hN]

/-- **Dummy rows.** -/
theorem sr2lnkrtTuEw_dum {R0 nLm cZ DUMJ : ℕ}
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    {q : ℕ} (hq : q < n) (hok : ¬ sr2lnkrtTuFeOk lab X q) :
    sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + 0) = 0 ∧
      sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + 1) = DUMJ ∧
      sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + 7) = cZ ∧
      sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + 8) = cZ := by
  have hr : sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0) ≠ 1 :=
    fun h => hok ((sr2lnkrtTuEw_real hrow hmono hq).1 h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold sr2lnkrtTuEtV
    rw [(sr2lnkrtTuEw_div (by norm_num)).2, (sr2lnkrtTuEw_div (by norm_num)).1, if_neg hr]
    simp [sr2lnkrtTuEtDwv]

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
# Nested kind RAM, wTups front end: the sorted-row source (`ModSr2LayNestedKindRamTuSr`)

Prefix `sr2lnkrtTuSr`. Generic over `Sr2ltmLab`.

`sr2lnkrtTuSrE` at `[H, PB, i]`, header (14 words, **`sr2lnkrtTuSrHd`**)
`[EDG, POOL, DWE, nW, EGL, ERW, ENM, ECL, CR, CJ, SB, numR, numJ, nP]`: row `q = i / 8`, word
`f = i − 8q` of `sr2lnkrtTuEwRow lab π F nP x` for the edge `x` stored at `EDG + 1 + 5q`, from
the per-edge tables `EGL/ERW/ENM/ECL[q]` (`eg, erow, ename`, donor class) and the per-tuple
tables `CR/CJ/SB[τ]`. **`Sr2lnkrtTuSr_G`** (hypotheses **`Sr2lnkrtTuSrH`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The row words (levels: `7 EGL, 10 ECL, 13 SB, 14 numR, 15 numJ, 16 nP, 17 q, 18 f, 19 v',
20 j, 21 v, 22 a, 23 τ, 26 erow, 27 ename, 28 cR, 29 cJ`). -/
def sr2lnkrtTuSrB : Sr2lnkrexE :=
  eq (v 18) (c 0) (add (mul (add (mul (v 23) (v 14)) (v 19)) (v 15)) (v 20))
  (eq (v 18) (c 1) (ld (add (v 7) (v 17)))
  (eq (v 18) (c 2) (lt (v 22) (v 16) (add (v 22) (c 1)) (c 0))
  (eq (v 18) (c 3) (v 21)
  (eq (v 18) (c 4) (v 19)
  (eq (v 18) (c 5) (v 20)
  (eq (v 18) (c 6) (lt (v 26) (v 28) (lt (v 27) (v 29)
      (add (add (add (ld (add (v 13) (v 23))) (mul (v 26) (v 29))) (v 27)) (c 1)) (c 0)) (c 0))
   (ld (add (v 10) (v 17)))))))))

/-- **The sorted-row source expression.** -/
def sr2lnkrtTuSrE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 14
    (lett (sr2lnkrexmLdiv 17 (v 2) (c 8))
      (lett (sub (v 2) (mul (c 8) (v 17)))
        (sr2lnkrtTuSrRwE 19 3 4 5 6 17
          (lett (ld (add (v 8) (v 17))) (lett (ld (add (v 9) (v 17)))
            (lett (ld (add (v 11) (v 23))) (lett (ld (add (v 12) (v 23))) sr2lnkrtTuSrB)))))))

/-- The header. -/
def sr2lnkrtTuSrHd (EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB numR numJ nP : ℕ) : List ℕ :=
  [EDG, POOL, DWE, nW, EGL, ERW, ENM, ECL, CR, CJ, SB, numR, numJ, nP]

variable {numR numJ nPv : ℕ}

/-- The hypotheses of the row rule at row `q` (edge `x`). -/
structure Sr2lnkrtTuSrH (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) (lab : Sr2ltmLab numR numJ nPv)
    (H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP : ℕ) (q a1 cl Bd : ℕ)
    (x : Sr2lcEdge numR numJ nPv) : Prop where
  PS : PB ≤ S
  BW : ((S + Bd : ℕ) : ℤ) ≤ W
  hd : H + 14 ≤ PB ∧ ∀ s < 14, ν (H + s) =
    ((sr2lnkrtTuSrHd EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB numR numJ nP).getD s 0 : ℤ)
  hdB : ∀ s < 14, (sr2lnkrtTuSrHd EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB numR numJ nP).getD s 0
    ≤ S + Bd
  ed : ∀ f < 5, ν (EDG + 1 + 5 * q + f) = (([x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val,
    lab.etup x] : List ℕ).getD f 0 : ℤ) ∧ EDG + 1 + 5 * q + f < PB
  pool : ν (POOL + x.2.1.val) = (a1 : ℤ) ∧ POOL + x.2.1.val < PB
  egl : ν (EGL + q) = (lab.eg x : ℤ) ∧ EGL + q < PB
  erw : ν (ERW + q) = (lab.erow x : ℤ) ∧ ERW + q < PB
  enm : ν (ENM + q) = (lab.ename x : ℤ) ∧ ENM + q < PB
  ecl : ν (ECL + q) = (cl : ℤ) ∧ ECL + q < PB
  cr : ν (CR + lab.etup x) = (lab.cR (lab.etup x) : ℤ) ∧ CR + lab.etup x < PB
  cj : ν (CJ + lab.etup x) = (lab.cJ (lab.etup x) : ℤ) ∧ CJ + lab.etup x < PB
  sb : ν (SB + lab.etup x) = (sr2lnkrtTuFeSB lab (lab.etup x) : ℤ) ∧ SB + lab.etup x < PB
  bK : sr2lnkrtTuFeK lab x ≤ Bd ∧ 1 ≤ numJ
  bv : lab.eg x ≤ Bd ∧ cl ≤ Bd ∧ lab.erow x ≤ Bd ∧ lab.ename x ≤ Bd ∧ a1 ≤ Bd ∧
    DWE + q * nW ≤ S ∧ lab.cR (lab.etup x) ≤ Bd ∧ lab.cJ (lab.etup x) ≤ Bd ∧ numR ≤ Bd ∧
    nP ≤ Bd ∧ numJ ≤ Bd ∧ nPv ≤ Bd ∧ nW ≤ Bd
  bS : sr2lnkrtTuFeSB lab (lab.etup x) + lab.cR (lab.etup x) * lab.cJ (lab.etup x) ≤ Bd

/-- Time of the row expression. -/
def sr2lnkrtTuSrT (n : ℕ) : ℕ := 80 * 14 + sr2lnkrexmLdT (8 * n + 8) 8 + 4000

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The sorted-row source rule.** -/
theorem sr2lnkrtTuSr_G {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
    {lab : Sr2ltmLab numR numJ nPv}
    {H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP i n a1 Bd : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (h : Sr2lnkrtTuSrH W S PB ν lab H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP (i / 8) a1
      ((F.cls (x.1, π x.2.1)).val) Bd x)
    (hin : i < 8 * n) (hnB : 16 * (8 * n + 10) ≤ Bd) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuSrE [H, PB, i]
      ((sr2lnkrtTuEwRow lab π F nP x).getD (i % 8) 0) (sr2lnkrtTuSrT n) := by
  obtain ⟨hPS, hBW, ⟨hH, hhd⟩, hdB, hed, hpool, hegl, herw, henm, hecl, hcr, hcj, hsb,
    ⟨bK, hJ1⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, bS⟩ := h
  set M := S + Bd with hM
  have hWn : ∀ z ≤ M, (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz) hBW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  set hv := fun s => (sr2lnkrtTuSrHd EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB numR numJ nP).getD
    s 0 with hhv
  refine mono (t := sr2lnkrtTuSrT n - 80 * 14 + 80 * 14) ?_ (by unfold sr2lnkrtTuSrT; omega)
  refine pre (kH := 0) (H := H) hv hSW 14 0 [H, PB, i] (by simp) rfl (by omega)
    (fun s hs => by simp only [Nat.zero_add]; exact ⟨hhd s hs, Or.inl (by omega), hWn _ (hdB s hs)⟩) ?_
  have he0 : [H, PB, i] ++ (List.range 14).map (fun s => hv (0 + s)) =
      [H, PB, i, EDG, POOL, DWE, nW, EGL, ERW, ENM, ECL, CR, CJ, SB, numR, numJ, nP] := by
    simp [List.range_succ, hhv, sr2lnkrtTuSrHd]
  rw [he0]
  set q := i / 8 with hq
  set f := i % 8 with hf
  have hqn : q < n := by omega
  have hf8 : f < 8 := Nat.mod_lt _ (by norm_num)
  have hfd : i - 8 * q = f := by rw [hf, Nat.mod_def]
  set τ := lab.etup x with hτ
  set E0 : List ℕ := [H, PB, i, EDG, POOL, DWE, nW, EGL, ERW, ENM, ECL, CR, CJ, SB, numR, numJ, nP]
    with hE0
  -- q, f
  have gq := ldiv (ℓ := 17) (by simp [hE0]) (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := E0) (k := 2) (y := i) (by simp [hE0]) rfl (hWn i (by omega)))
    (c (hWn 8 (by omega))) (by norm_num)
    (hWn _ (le_trans (by omega : 16 * (i + 8 + 2) ≤ 16 * (8 * n + 10)) (by omega)))
  set E1 := E0 ++ [q] with hE1
  have gf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 2) (y := i)
      (by simp [hE1, hE0]) rfl (hWn i (by omega)))
    (mul (c (hWn 8 (by omega))) (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
      (k := 17) (y := q) (by simp [hE1, hE0]) (by simp [hE1, hE0]) (hWn q (by omega)))
      (hWn _ (by have := Nat.mul_div_le i 8; omega)))
  rw [hfd] at gf
  set E2 := E1 ++ [f] with hE2
  -- the edge prefix and the four loads
  have hR1 : 1 ≤ numR := by have := x.1.isLt; omega
  have hτB : τ ≤ Bd := by
    have bK' : (τ * numR + x.1.val) * numJ + x.2.1.val ≤ Bd := bK
    have : τ * 1 ≤ τ * numR := Nat.mul_le_mul_left _ hR1
    have : (τ * numR + x.1.val) * 1 ≤ (τ * numR + x.1.val) * numJ := Nat.mul_le_mul_left _ hJ1
    omega
  have hx1 : x.1.val ≤ Bd := by have := x.1.isLt; omega
  have hxj : x.2.1.val ≤ Bd := by have := x.2.1.isLt; omega
  have hxv : x.2.2.1.val ≤ Bd := by have := x.2.2.1.isLt; omega
  have hxa : x.2.2.2.val ≤ Bd := by have := x.2.2.2.isLt; omega
  set w : ℕ → ℕ := fun g => ([x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val, τ] : List ℕ).getD g 0
    with hw
  have hwW : ∀ g < 5, (w g : ℤ) ≤ W := fun g hg => by
    interval_cases g <;> exact hWn _ (by simp only [hw]; simp; omega)
  set er := lab.erow x
  set en := lab.ename x
  set cr := lab.cR τ
  set cj := lab.cJ τ
  set E : List ℕ := [H, PB, i, EDG, POOL, DWE, nW, EGL, ERW, ENM, ECL, CR, CJ, SB, numR, numJ, nP,
    q, f, x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val, τ, a1, DWE + q * nW, er, en, cr, cj] with hE
  have V' : ∀ (env : List ℕ) k y, k < env.length → env.getD k 0 = y → y ≤ M →
      Sr2lnkrexG W S PB D ν (.v k) env y 15 :=
    fun env k y hk hy hyM => vat hk hy (hWn y hyM)
  have L' : ∀ (env : List ℕ) (k1 k2 A B y : ℕ), k1 < env.length → k2 < env.length →
      env.getD k1 0 = A → env.getD k2 0 = B →
      A + B < PB → ν (A + B) = (y : ℤ) → y ≤ M →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v k1) (.v k2))) env y 65 := by
    intro env k1 k2 A B y h1 h2 e1 e2 hAB hy hyM
    exact ldv (add (V' env k1 A h1 e1 (by omega)) (V' env k2 B h2 e2 (by omega)) (hWn _ (by omega)))
      (by omega) (Or.inl hAB) hy (hWn y hyM)
  have V : ∀ k y, k < 30 → E.getD k 0 = y → y ≤ M → Sr2lnkrexG W S PB D ν (.v k) E y 15 :=
    fun k y hk hy hyM => V' E k y (by simp [hE]; omega) hy hyM
  have L : ∀ (k1 k2 A B y : ℕ), k1 < 30 → k2 < 30 → E.getD k1 0 = A → E.getD k2 0 = B →
      A + B < PB → ν (A + B) = (y : ℤ) → y ≤ M →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v k1) (.v k2))) E y 65 :=
    fun k1 k2 A B y h1 h2 => L' E k1 k2 A B y (by simp [hE]; omega) (by simp [hE]; omega)
  have C : ∀ m ≤ 8, Sr2lnkrexG W S PB D ν (.c m) E m 10 := fun m hm => c (hWn m (by omega))
  -- word 0
  have hK0 : (τ * numR + x.1.val) * numJ + x.2.1.val = sr2lnkrtTuFeK lab x := rfl
  have bK' : (τ * numR + x.1.val) * numJ + x.2.1.val ≤ Bd := bK
  have hK1 : τ * numR ≤ (τ * numR + x.1.val) * numJ := by
    have : (τ * numR + x.1.val) * 1 ≤ (τ * numR + x.1.val) * numJ := Nat.mul_le_mul_left _ hJ1
    omega
  have w0 := add (mul (add (mul (V 23 τ (by omega) rfl (by omega)) (V 14 numR (by omega) rfl (by omega))
      (hWn (τ * numR) (by omega))) (V 19 x.1.val (by omega) rfl (by omega))
      (hWn (τ * numR + x.1.val) (by
        have : (τ * numR + x.1.val) * 1 ≤ (τ * numR + x.1.val) * numJ := Nat.mul_le_mul_left _ hJ1
        omega)))
      (V 15 numJ (by omega) rfl (by omega)) (hWn ((τ * numR + x.1.val) * numJ) (by omega)))
      (V 20 x.2.1.val (by omega) rfl (by omega))
      (hWn ((τ * numR + x.1.val) * numJ + x.2.1.val) (by omega))
  rw [hK0] at w0
  have w1 := L 7 17 EGL q _ (by omega) (by omega) rfl rfl hegl.2 hegl.1 (by omega)
  have w2 := lt (V 22 x.2.2.2.val (by omega) rfl (by omega)) (V 16 nP (by omega) rfl (by omega))
    (fun _ => add (V 22 x.2.2.2.val (by omega) rfl (by omega)) (C 1 (by omega)) (hWn _ (by omega)))
    (fun _ => C 0 (by omega))
  have w3 := V 21 x.2.2.1.val (by omega) rfl (by omega)
  have w4 := V 19 x.1.val (by omega) rfl (by omega)
  have w5 := V 20 x.2.1.val (by omega) rfl (by omega)
  have w6 := lt (V 26 er (by omega) rfl (by omega)) (V 28 cr (by omega) rfl (by omega))
    (fun h1 => lt (V 27 en (by omega) rfl (by omega)) (V 29 cj (by omega) rfl (by omega))
      (fun h2 => by
        have hl := sr2lnkrtTuFe_loc_lt h1 h2
        have hm : er * cj ≤ er * cj + en := Nat.le_add_right _ _
        exact add (add (add (L 13 23 SB τ _ (by omega) (by omega) rfl rfl hsb.2 hsb.1 (by omega))
          (mul (V 26 er (by omega) rfl (by omega)) (V 29 cj (by omega) rfl (by omega))
            (hWn _ (by omega))) (hWn _ (by omega))) (V 27 en (by omega) rfl (by omega))
            (hWn _ (by omega))) (C 1 (by omega)) (hWn _ (by omega)))
      (fun _ => C 0 (by omega)))
    (fun _ => C 0 (by omega))
  have w7 := L 10 17 ECL q _ (by omega) (by omega) rfl rfl hecl.2 hecl.1 (by omega)
  have vf := V 18 f (by omega) rfl (by omega)
  have U : ∀ {p q : Sr2lnkrexE} {vp vq tp tq : ℕ} (T m : ℕ),
      (f = m → Sr2lnkrexG W S PB D ν p E vp tp) → (¬ f = m → Sr2lnkrexG W S PB D ν q E vq tq) →
      m ≤ 8 → tp ≤ T → tq ≤ T →
      Sr2lnkrexG W S PB D ν (.eq (.v 18) (.c m) p q) E (if f = m then vp else vq) (T + 37) :=
    fun T m hp hq hm h1 h2 => (eq vf (C _ hm) (fun h => (hp h).mono h1) (fun h => (hq h).mono h2)).mono
      (by simp only [max_self]; omega)
  have w2' := w2.mono (show _ ≤ 400 by simp only [max_def]; split_ifs <;> omega)
  have w6' := w6.mono (show _ ≤ 900 by simp only [max_def]; split_ifs <;> omega)
  have r6 := U 900 6 (fun _ => w6') (fun _ => w7) (by omega) (by omega) (by omega)
  have r5 := U 937 5 (fun _ => w5) (fun _ => r6) (by omega) (by omega) (by omega)
  have r4 := U 974 4 (fun _ => w4) (fun _ => r5) (by omega) (by omega) (by omega)
  have r3 := U 1011 3 (fun _ => w3) (fun _ => r4) (by omega) (by omega) (by omega)
  have r2 := U 1048 2 (fun _ => w2') (fun _ => r3) (by omega) (by omega) (by omega)
  have r1 := U 1085 1 (fun _ => w1) (fun _ => r2) (by omega) (by omega) (by omega)
  have r0 := U 1122 0 (fun _ => w0) (fun _ => r1) (by omega) (by omega) (by omega)
  have hval : (if f = 0 then sr2lnkrtTuFeK lab x else if f = 1 then lab.eg x else
      if f = 2 then (if x.2.2.2.val < nP then x.2.2.2.val + 1 else 0) else
      if f = 3 then x.2.2.1.val else if f = 4 then x.1.val else if f = 5 then x.2.1.val else
      if f = 6 then (if er < cr then (if en < cj then sr2lnkrtTuFeSB lab τ + er * cj + en + 1
        else 0) else 0) else (F.cls (x.1, π x.2.1)).val) =
      (sr2lnkrtTuEwRow lab π F nP x).getD f 0 := by
    have e6 : (if er < cr then (if en < cj then sr2lnkrtTuFeSB lab τ + er * cj + en + 1
        else 0) else 0) = sr2lnkrtTuEwS1 lab x := by
      unfold sr2lnkrtTuEwS1 sr2lnkrtTuFeSl
      by_cases h1 : er < cr <;> by_cases h2 : en < cj <;> simp [h1, h2, er, en, cr, cj, τ] <;> omega
    rw [e6]
    interval_cases f <;> simp [sr2lnkrtTuEwRow, sr2lnkrtTuEwRv]
  rw [hval] at r0
  -- assemble
  have hT : ∀ t < 30, E.take t ++ [E.getD t 0] = E.take (t + 1) := fun t ht => by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hE]; omega)]
    simp
  have e30 : E.take 30 = E := by simp [hE]
  have hb4 := lett (L' (E.take 29) 12 23 CJ τ cj (by simp [hE]) (by simp [hE]) rfl rfl hcj.2 hcj.1
    (by omega)) (by rw [show E.take 29 ++ [cj] = E from (hT 29 (by omega)).trans e30]; exact r0)
  have hb3 := lett (L' (E.take 28) 11 23 CR τ cr (by simp [hE]) (by simp [hE]) rfl rfl hcr.2 hcr.1
    (by omega)) (by rw [show E.take 28 ++ [cr] = E.take 29 from hT 28 (by omega)]; exact hb4)
  have hb2 := lett (L' (E.take 27) 9 17 ENM q en (by simp [hE]) (by simp [hE]) rfl rfl henm.2
    henm.1 (by omega)) (by rw [show E.take 27 ++ [en] = E.take 28 from hT 27 (by omega)]; exact hb3)
  have hb1 := lett (L' (E.take 26) 8 17 ERW q er (by simp [hE]) (by simp [hE]) rfl rfl herw.2
    herw.1 (by omega)) (by rw [show E.take 26 ++ [er] = E.take 27 from hT 26 (by omega)]; exact hb2)
  have hE19 : E.take 19 = E0 ++ [q, f] := by simp [hE, hE0]
  have hE26 : E.take 26 = (E0 ++ [q, f]) ++ [w 0, w 1, w 2, w 3, w 4, a1, DWE + q * nW] := by
    simp [hE, hE0, hw]
  rw [hE26] at hb1
  have hrw := sr2lnkrtTuSrRw (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [q, f])
    (ℓ := 19) (kE := 3) (kP := 4) (kD := 5) (kN := 6) (kq := 17) (EDG := EDG) (POOL := POOL)
    (DWE := DWE) (nW := nW) (q := q) (a1 := a1) w (by simp [hE0]) (by omega) (by omega) (by omega)
    (by omega) (by omega) rfl rfl rfl rfl rfl (fun g hg => by
      obtain ⟨a, b⟩ := hed g hg; exact ⟨by simpa [hw] using a, b⟩) (by simpa [hw] using hpool)
    hPS hSW (hWn 8 (by omega)) hwW (hWn a1 (by omega)) (hWn nW (by omega)) (hWn _ (by omega)) hb1
  have hf' := lett gf (show Sr2lnkrexG W S PB D ν _ (E1 ++ [f]) _ _ by
    rw [hE1, List.append_assoc]; exact hrw)
  have htop := lett gq hf'
  have hT1 := sr2lnkrexm_ldT_mono (x := i) (y := 8) (X := 8 * n + 8) (Y := 8) (by omega) le_rfl
  refine htop.mono ?_
  unfold sr2lnkrtTuSrT
  omega

end Sr2lnkrexG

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
# Nested kind RAM, wTups tail: glue for the sort stage (`ModSr2LayNestedKindRamTuTlSort`)

Prefix `sr2lnkrtTuTlSort`. The sort stage itself is `sr2lkrtSort_meets` (args `[m, 8, a, ws]`, `a = REC`, `ws = SRT`, `m = nE`);
this file bridges the row cells written by `sr2lnkrtTuTlSr_meets` (`μ (a + 8c + f) = (EwRow (xq c)).getD f 0`) to its `Seg` input,
and its `Seg` output to the cells `REC + 8q + f = (EwRow ER[q]).getD f 0` read by `Et`/`Gs`.
-/

namespace APSPResearch.Modular.SharedRows

open Light APSPResearch.Frontier

/-- The row as a word list of integers. -/
def sr2lnkrtTuTlSortRow {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) : List ℤ :=
  (sr2lnkrtTuEwRow lab π F nP x).map (fun v : ℕ => (v : ℤ))

theorem sr2lnkrtTuTlSortRow_len {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (nP : ℕ) (x : Sr2lcEdge numR numJ nPv) :
    (sr2lnkrtTuTlSortRow lab π F nP x).length = 8 := by
  simp [sr2lnkrtTuTlSortRow, sr2lnkrtTuEwRow]


/-- **Cells of a flattened list of 8-word rows.** -/
theorem sr2lnkrtTuTlSort_cell : ∀ (R : List (List ℤ)) {μ : ℕ → ℤ} {a : ℕ}, (∀ r ∈ R, r.length = 8) →
    Seg μ a R.flatten → ∀ q (hq : q < R.length), ∀ f < 8, μ (a + 8 * q + f) = (R[q]).getD f 0
  | [], _, _, _, _, q, hq, _, _ => absurd hq (by simp)
  | r :: R, μ, a, hl, hs, q, hq, f, hf => by
    have hr : r.length = 8 := hl r (by simp)
    rw [List.flatten_cons] at hs
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · have := hs f (by simp [hr]; omega)
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [this, List.getElem_append_left (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : f < r.length)]
    · have hs2 : Seg μ (a + 8) R.flatten := by
        intro i hi
        have := hs (8 + i) (by simp [hr]; simp at hi; omega)
        rw [List.getElem_append_right (by omega)] at this
        rw [show a + 8 + i = a + (8 + i) by omega, this]
        simp only [hr, Nat.add_sub_cancel_left]
      have ih := sr2lnkrtTuTlSort_cell R (fun r' h => hl r' (List.mem_cons_of_mem _ h)) hs2 (q - 1)
        (by simp at hq; omega) f hf
      rw [show a + 8 * q + f = a + 8 + 8 * (q - 1) + f by omega, ih]
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      simp

theorem sr2lnkrtTuTlSort_getD_cast : ∀ (l : List ℕ) (f : ℕ),
    (l.map (fun v : ℕ => (v : ℤ))).getD f 0 = ((l.getD f 0 : ℕ) : ℤ)
  | [], f => by simp
  | x :: l, 0 => by simp
  | x :: l, f + 1 => by simpa using sr2lnkrtTuTlSort_getD_cast l f

/-- **Input of the sort**: the unsorted row cells as a `Seg`. -/
theorem sr2lnkrtTuTlSort_in {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (nP : ℕ) {μ : ℕ → ℤ} {a n : ℕ} (xq : ℕ → Sr2lcEdge numR numJ nPv)
    (h : ∀ c < n, ∀ f < 8, μ (a + 8 * c + f) = (((sr2lnkrtTuEwRow lab π F nP (xq c)).getD f 0 : ℕ) : ℤ)) :
    Seg μ a (((List.range n).map fun c => sr2lnkrtTuTlSortRow lab π F nP (xq c)).flatten) := by
  refine sr2lkrt_seg_rows (fun c => sr2lnkrtTuTlSortRow lab π F nP (xq c))
    (fun c => sr2lnkrtTuTlSortRow_len lab π F nP (xq c)) n fun c hc f hf => ?_
  rw [h c hc f hf]
  unfold sr2lnkrtTuTlSortRow
  exact (sr2lnkrtTuTlSort_getD_cast _ f).symm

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
# Nested kind RAM, wTups, front chain without address-SUM hypotheses: the four reads (`ModSr2LayNestedKindRamTuAsW2`)

Copy of `sr2lnkrtTuPt_G` / `Sr2lnkrtTuPtRd` / `sr2lnkrtTuPtN_rd` with the single sum hypothesis
`R + E + Pl + i + q + j + a + a1 + 5 q + 10 ≤ M` replaced by (i) `(S : ℤ) ≤ W` (all addresses read are `< S`) and
(ii) the ATOM-only bound `i + q + j + a + a1 + 5 q + 10 ≤ M`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtTuPt_GW {env : List ℕ} {lR lE lP ℓ R E Pl i q j a a1 M : ℕ} {body : Sr2lnkrexE}
    {v t : ℕ} (hl : env.length = ℓ) (hR : Sr2lnkrtTuLvl env lR R) (hE : Sr2lnkrtTuLvl env lE E)
    (hP : Sr2lnkrtTuLvl env lP Pl) (hi : Sr2lnkrtTuLvl env 2 i)
    (hq : ν (R + i) = q) (hj : ν (E + (q * 5 + 2)) = j) (ha : ν (E + (q * 5 + 4)) = a)
    (ha1 : ν (Pl + j) = a1)
    (hSq : R + i < S) (hSj : E + (q * 5 + 2) < S) (hSa : E + (q * 5 + 4) < S) (hS1 : Pl + j < S)
    (hOq : R + i < PB ∨ PB + D ≤ R + i) (hOj : E + (q * 5 + 2) < PB ∨ PB + D ≤ E + (q * 5 + 2))
    (hOa : E + (q * 5 + 4) < PB ∨ PB + D ≤ E + (q * 5 + 4)) (hO1 : Pl + j < PB ∨ PB + D ≤ Pl + j)
    (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W) (hM : i + q + j + a + a1 + 5 * q + 10 ≤ M)
    (hb : Sr2lnkrexG W S PB D ν body (env ++ [q, j, a, a1]) v t) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuPtE lR lE lP ℓ body) env v (t + 600) := by
  subst hl
  have hWx : ∀ x : ℕ, (x ≤ M ∨ x < S) → (x : ℤ) ≤ W := fun x hx => by
    rcases hx with hx | hx
    · exact le_trans (by exact_mod_cast hx) hMW
    · exact le_trans (by exact_mod_cast hx.le) hSW
  have gR := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hR (hWx R (by omega))
  have gi := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hi (hWx i (by omega))
  have g1 := ldv (add gR gi (hWx _ (by omega))) hSq hOq hq (hWx q (by omega))
  -- the edge reads, in the environment extended by `q` (and `j`)
  have lvE : ∀ xs : List ℕ, Sr2lnkrtTuLvl (env ++ xs) lE E := fun xs => hE.app xs
  have lvq : ∀ k : ℕ, ∀ xs : List ℕ, (env ++ [q] ++ xs).getD env.length 0 = q ∧ env.length < (env ++ [q] ++ xs).length := by
    intro k xs
    refine ⟨?_, by simp⟩
    rw [List.append_assoc]
    have := sr2lnkrexm_getD_app env ([q] ++ xs) 0
    simpa using this
  have gq := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q]) (l := env.length) (a := q) ⟨by simp, by simpa using (lvq 0 []).1⟩
    (hWx q (by omega))
  have g5 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q]) (n := 5)
    (hWx 5 (by omega))
  have gE := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q]) (lvE [q]) (hWx E (by omega))
  have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q]) (n := 2)
    (hWx 2 (by omega))
  have g4 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q]) (n := 4)
    (hWx 4 (by omega))
  have g2j := ldv (add gE (add (mul gq g5 (hWx _ (by omega))) g2 (hWx _ (by omega)))
    (hWx _ (by omega))) hSj hOj hj (hWx j (by omega))
  have gE' := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q, j]) (by simpa using lvE [q, j]) (hWx E (by omega))
  have gq' := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q, j]) (l := env.length) (a := q) ⟨by simp, by
      have := (lvq 0 [j]).1; simpa using this⟩ (hWx q (by omega))
  have g5' := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q, j]) (n := 5)
    (hWx 5 (by omega))
  have g4' := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q, j]) (n := 4)
    (hWx 4 (by omega))
  have g2a := ldv (add gE' (add (mul gq' g5' (hWx _ (by omega))) g4' (hWx _ (by omega)))
    (hWx _ (by omega))) hSa hOa ha (hWx a (by omega))
  have gP := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q, j, a]) (by simpa using hP.app [q, j, a]) (hWx Pl (by omega))
  have gj := sr2lnkrtTuPt_lv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [q, j, a]) (l := env.length + 1) (a := j) ⟨by simp, by
      have := sr2lnkrexm_getD_app env [q, j, a] 1
      simpa using this⟩ (hWx j (by omega))
  have g3 := ldv (add gP gj (hWx _ (by omega))) hS1 hO1 ha1 (hWx a1 (by omega))
  have hb' : Sr2lnkrexG W S PB D ν body (env ++ [q] ++ [j] ++ [a] ++ [a1]) v t := by
    simpa using hb
  have all := lett g1 (lett g2j (lett (by simpa using g2a) (lett (by simpa using g3) hb')))
  exact all.mono (by omega)

end Sr2lnkrexG

/-- The memory / level facts of the four reads (the hypotheses of `sr2lnkrtTuPt_GW`). -/
structure Sr2lnkrtTuPtRdW (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ)
    (lR lE lP R E Pl i q j a a1 M : ℕ) : Prop where
  hR : Sr2lnkrtTuLvl env lR R
  hE : Sr2lnkrtTuLvl env lE E
  hP : Sr2lnkrtTuLvl env lP Pl
  hi : Sr2lnkrtTuLvl env 2 i
  hq : ν (R + i) = q
  hj : ν (E + (q * 5 + 2)) = j
  ha : ν (E + (q * 5 + 4)) = a
  ha1 : ν (Pl + j) = a1
  hSq : R + i < S
  hSj : E + (q * 5 + 2) < S
  hSa : E + (q * 5 + 4) < S
  hS1 : Pl + j < S
  hOq : R + i < PB ∨ PB + D ≤ R + i
  hOj : E + (q * 5 + 2) < PB ∨ PB + D ≤ E + (q * 5 + 2)
  hOa : E + (q * 5 + 4) < PB ∨ PB + D ≤ E + (q * 5 + 4)
  hO1 : Pl + j < PB ∨ PB + D ≤ Pl + j
  hSW : (S : ℤ) ≤ W
  hMW : (M : ℤ) ≤ W
  hM : i + q + j + a + a1 + 5 * q + 10 ≤ M

theorem Sr2lnkrtTuPtRdW.rule {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ} (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {body : Sr2lnkrexE} {v t : ℕ} (hb : Sr2lnkrexG W S PB D ν body (env ++ [q, j, a, a1]) v t) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuPtE lR lE lP env.length body) env v (t + 600) :=
  Sr2lnkrexG.sr2lnkrtTuPt_GW rfl B.hR B.hE B.hP B.hi B.hq B.hj B.ha B.ha1 B.hSq B.hSj B.hSa B.hS1
    B.hOq B.hOj B.hOa B.hO1 B.hSW B.hMW B.hM hb


theorem sr2lnkrtTuPtNW_rd {W : ℤ} {S PB D A n H : ℕ} {hv : List ℕ} {val : ℕ → ℕ} {μ ν : ℕ → ℤ}
    {i : ℕ} (hν : sr2lnkrtTuKNu PB D A H hv val μ i ν) (hi : i < n) (hPS : PB ≤ S)
    {sR sE sP : ℕ} (hsR : sR < hv.length) (hsE : sE < hv.length) (hsP : sP < hv.length)
    {R E Pl q j a a1 M : ℕ} (hvR : hv.getD sR 0 = R) (hvE : hv.getD sE 0 = E)
    (hvP : hv.getD sP 0 = Pl)
    (hμq : μ (R + i) = q) (hμj : μ (E + (q * 5 + 2)) = j) (hμa : μ (E + (q * 5 + 4)) = a)
    (hμ1 : μ (Pl + j) = a1)
    (oq : Sr2lnkrtTuPtOk PB H hv.length A n (R + i))
    (oj : Sr2lnkrtTuPtOk PB H hv.length A n (E + (q * 5 + 2)))
    (oa : Sr2lnkrtTuPtOk PB H hv.length A n (E + (q * 5 + 4)))
    (o1 : Sr2lnkrtTuPtOk PB H hv.length A n (Pl + j))
    (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W) (hM : i + q + j + a + a1 + 5 * q + 10 ≤ M) :
    Sr2lnkrtTuPtRdW W S PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl i q j a a1 M := by
  have lv : ∀ s, s < hv.length → ∀ y, hv.getD s 0 = y →
      Sr2lnkrtTuLvl ([H, PB, i] ++ hv) (3 + s) y := fun s hs y hy => by
    refine ⟨by simp; omega, ?_⟩
    have := sr2lnkrexm_getD_app [H, PB, i] hv s
    rw [← hy]; simpa using this
  have kq := sr2lnkrtTuPtN_keep hν hi.le oq
  have kj := sr2lnkrtTuPtN_keep hν hi.le oj
  have ka := sr2lnkrtTuPtN_keep hν hi.le oa
  have k1 := sr2lnkrtTuPtN_keep hν hi.le o1
  refine ⟨lv sR hsR R hvR, lv sE hsE E hvE, lv sP hsP Pl hvP,
    ⟨by simp, by simp⟩, by rw [kq, hμq], by rw [kj, hμj], by rw [ka, hμa], by rw [k1, hμ1],
    by have := oq.1; omega, by have := oj.1; omega, by have := oa.1; omega,
    by have := o1.1; omega, Or.inl oq.1, Or.inl oj.1, Or.inl oa.1, Or.inl o1.1, hSW, hMW, hM⟩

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
# Nested kind RAM, wTups: the four parameter columns (`ModSr2LayNestedKindRamTuPtC`)

Prefix `sr2lnkrtTuPtC`. Generic. The rules of the column bodies at the header environment `env`
(`sr2lnkrtTuPtE` prefix; `a` at level `env.length + 2`, `a₁` at `env.length + 3`):
`_x` (`x = tagIx a`), `_k` (`κ = famIx a`), `_l` (`λ = tagIx a₁`), `_b` (`b = [famIx a ≠ famIx a₁]`).
Values are the flat encodings of `sr2lnkrtEdSt_tx` / `_fx`, bridged to `tagIx` / `famIx` by
`sr2lnkrtEdSt_tx_eq` / `_fx_eq`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **Column `x`.** -/
theorem sr2lnkrtTuPtCW_x {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hT : FT.nk = 2) (hA : FA.nk = 5)
    {X wm : ℕ} (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuPtE lR lE lP env.length (sr2lnkrtEdStTxE FT FA Λ (env.length + 4) (env.length + 2)))
      env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod + 600) := by
  have hl := sr2lnkrtTuPt_lva env q j a a1
  exact B.rule (sr2lnkrtEdSt_tx hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.1.2 haX
    hwA hwT hW)

set_option maxHeartbeats 4000000 in
/-- **Column `λ`** (the tag index of `a₁`). -/
theorem sr2lnkrtTuPtCW_l {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hT : FT.nk = 2) (hA : FA.nk = 5)
    {X wm : ℕ} (haX : a1 ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuPtE lR lE lP env.length (sr2lnkrtEdStTxE FT FA Λ (env.length + 4) (env.length + 3)))
      env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a1 (i / 2 * 5 + i % 2) % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod + 600) := by
  have hl := sr2lnkrtTuPt_lva env q j a a1
  exact B.rule (sr2lnkrtEdSt_tx hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.2.2 haX
    hwA hwT hW)

set_option maxHeartbeats 4000000 in
/-- **Column `κ`.** -/
theorem sr2lnkrtTuPtCW_k {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hT : FT.nk = 2) (hA : FA.nk = 5)
    {X wm : ℕ} (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuPtE lR lE lP env.length (sr2lnkrtEdStFxE FT FA HY Λ (env.length + 4) (env.length + 2)))
      env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length + 600) := by
  have hl := sr2lnkrtTuPt_lva env q j a a1
  exact B.rule (sr2lnkrtEdSt_fx hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.1.2 haX
    hwA hwT hwY hW)

set_option maxHeartbeats 4000000 in
/-- **Column `b`**: `0` if the family indices of `a` and `a₁` agree, else `1`. -/
theorem sr2lnkrtTuPtCW_b {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hT : FT.nk = 2) (hA : FA.nk = 5)
    {X wm : ℕ} (haX : a ≤ X) (ha1X : a1 ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W)
    (hW1 : (1 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuPtE lR lE lP env.length
        (.eq (sr2lnkrtEdStFxE FT FA HY Λ (env.length + 4) (env.length + 2))
          (sr2lnkrtEdStFxE FT FA HY Λ (env.length + 4) (env.length + 3)) (.c 0) (.c 1)))
      env
      (if (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1) =
        (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a1 (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1) then 0 else 1)
      (2 * sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length + 700) := by
  have hl := sr2lnkrtTuPt_lva env q j a a1
  have g1 := sr2lnkrtEdSt_fx (ℓ := env.length + 4) (la := env.length + 2) hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.1.2 haX
    hwA hwT hwY hW
  have g2 := sr2lnkrtEdSt_fx (ℓ := env.length + 4) (la := env.length + 3) hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.2.2 ha1X
    hwA hwT hwY hW
  have c0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q, j, a, a1])
    (n := 0) (by omega)
  have c1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [q, j, a, a1])
    (n := 1) (by exact_mod_cast hW1)
  have := Sr2lnkrexG.eq g1 g2 (fun _ => c0) (fun _ => c1)
  exact B.rule (this.mono (by simp; omega))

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
# Nested kind RAM, wTups: a parameter-column stage (`ModSr2LayNestedKindRamTuPtM`)

Prefix `sr2lnkrtTuPtM`. Generic. **`sr2lnkrtTuPtMW_meets`**: the header-reading stage
(`sr2lnkrtTuKPm_meets`) for the column prefix `sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + |hv|) body`.
The caller supplies the column body rule `hcol` (e.g. `sr2lnkrtTuPtCW_x`) from the read facts
`Sr2lnkrtTuPtRdW` and the radix record `Sr2lnkrexrH`; the bridge from the round memory is here.
Result: `T[i] = val i` for `i < n` (`T = A`, the column), and the frame.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 2000000 in
/-- **A parameter-column stage.** -/
theorem sr2lnkrtTuPtMW_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {body : Sr2lnkrexE} {hv : List ℕ} {sR sE sP : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    -- the data
    (hsR : sR < hv.length) (hsE : sE < hv.length) (hsP : sP < hv.length)
    {R E Pl M : ℕ} (hvR : hv.getD sR 0 = R) (hvE : hv.getD sE 0 = E) (hvP : hv.getD sP 0 = Pl)
    (qf jf af a1f : ℕ → ℕ)
    (hμq : ∀ i < n, μ (R + i) = qf i) (hμj : ∀ i < n, μ (E + (qf i * 5 + 2)) = jf i)
    (hμa : ∀ i < n, μ (E + (qf i * 5 + 4)) = af i) (hμ1 : ∀ i < n, μ (Pl + jf i) = a1f i)
    (oq : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (R + i))
    (oj : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (E + (qf i * 5 + 2)))
    (oa : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (E + (qf i * 5 + 4)))
    (o1 : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (Pl + jf i))
    (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < n, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ M)
    {Λ : Sr2lnkrexrL} {Pp t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sPp st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ lim.word lim.space PB D A n H hv.length (fun s => hv.getD s 0) μ Pp t
      Kc ks FR nT nF nB Dm dg sPp st sK sFR snT snF snB)
    (hcol : ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) body) ([H, PB, i] ++ hv)
        (val i) tq) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (tq + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv val μ) := by
  refine sr2lnkrtTuKPm_meets (b := sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) body)
    hp hfp hq hdiv hpow hlog val hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν hν
  have hPS : PB ≤ lim.space := by omega
  have hrd := sr2lnkrtTuPtNW_rd (S := lim.space) (D := D) (W := lim.word) hν hi hPS hsR hsE hsP
    hvR hvE hvP (hμq i hi) (hμj i hi) (hμa i hi) (hμ1 i hi) (oq i hi) (oj i hi) (oa i hi) (o1 i hi)
    hsw hMW (hM i hi)
  have hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + hv.length ≤ x) → (x < A ∨ A + n ≤ x) →
      ν x = μ x := fun x h1 h2 h3 =>
    hν.2.2 x h1 h2 (by rcases h3 with h | h <;> [left; right] <;> omega)
  have hdr : ∀ s < hv.length, Sr2lnkrtTuLvl ([H, PB, i] ++ hv) (3 + s) (hv.getD s 0) :=
    fun s hs => ⟨by simp; omega, by
      have := sr2lnkrexm_getD_app [H, PB, i] hv s
      simpa using this⟩
  have hH := Fm.hrad hk hdr
  exact hcol i hi ν hrd rfl rfl hH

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
# Nested kind RAM, wTups: the column rules in the `hcol` shape of the stage (`ModSr2LayNestedKindRamTuPtS`)

Prefix `sr2lnkrtTuPtS`. Generic. **`sr2lnkrtTuPtSW_x`**, **`_l`**, **`_k`**, **`_b`**: the `hcol` argument of
`sr2lnkrtTuPtMW_meets` for the four columns (body at `ℓ = 3 + |hv| + 4`, level `3 + |hv| + 2` is `a`, `+ 3` is `a₁`). The value is any `val` that equals the flat encoding
(`hval`), so the stage statement is in terms of `val`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG


set_option maxHeartbeats 4000000 in
/-- **Column `x` in the stage shape.** -/
theorem sr2lnkrtTuPtSW_x {lim : Limits} {PB D H n : ℕ} {hv : List ℕ} {sR sE sP R E Pl M : ℕ}
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Pp t Kc : ℕ} {ks : ℕ → ℕ}
    (hT : FT.nk = 2) (hA : FA.nk = 5) {X wm : ℕ} (af a1f val : ℕ → ℕ)
    (haX : ∀ i < n, af i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < n, val i = sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (af i) (i' / 2 * 5 + i' % 2) % (FT.bs Λ t Kc ks).getD i' 1) :
    ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
          (sr2lnkrtEdStTxE FT FA Λ (3 + hv.length + 4) (3 + hv.length + 2))) ([H, PB, i] ++ hv)
        (val i) (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod + 600) := by
  intro i hi ν q j a a1 B ha ha1 H0
  subst ha
  have h := sr2lnkrtTuPtCW_x B H0 hT hA (haX i hi) hwA hwT hW
  rw [sr2lnkrtTuPtS_len] at h
  rw [hval i hi]
  exact h
set_option maxHeartbeats 4000000 in
/-- **Column `λ` in the stage shape.** -/
theorem sr2lnkrtTuPtSW_l {lim : Limits} {PB D H n : ℕ} {hv : List ℕ} {sR sE sP R E Pl M : ℕ}
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Pp t Kc : ℕ} {ks : ℕ → ℕ}
    (hT : FT.nk = 2) (hA : FA.nk = 5) {X wm : ℕ} (af a1f val : ℕ → ℕ)
    (haX : ∀ i < n, a1f i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < n, val i = sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) % (FT.bs Λ t Kc ks).getD i' 1) :
    ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
          (sr2lnkrtEdStTxE FT FA Λ (3 + hv.length + 4) (3 + hv.length + 3))) ([H, PB, i] ++ hv)
        (val i) (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod + 600) := by
  intro i hi ν q j a a1 B ha ha1 H0
  subst ha1
  have h := sr2lnkrtTuPtCW_l B H0 hT hA (haX i hi) hwA hwT hW
  rw [sr2lnkrtTuPtS_len] at h
  rw [hval i hi]
  exact h
set_option maxHeartbeats 4000000 in
/-- **Column `κ` in the stage shape.** -/
theorem sr2lnkrtTuPtSW_k {lim : Limits} {PB D H n : ℕ} {hv : List ℕ} {sR sE sP R E Pl M : ℕ}
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Pp t Kc : ℕ} {ks : ℕ → ℕ}
    (hT : FT.nk = 2) (hA : FA.nk = 5) {HY : List ℕ} {X wm : ℕ} (af a1f val : ℕ → ℕ)
    (haX : ∀ i < n, af i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < n, val i = sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (af i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ t Kc ks).getD i' 1) :
    ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
          (sr2lnkrtEdStFxE FT FA HY Λ (3 + hv.length + 4) (3 + hv.length + 2))) ([H, PB, i] ++ hv)
        (val i) (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length + 600) := by
  intro i hi ν q j a a1 B ha ha1 H0
  subst ha
  have h := sr2lnkrtTuPtCW_k B H0 hT hA (haX i hi) hwA hwT hwY hW
  rw [sr2lnkrtTuPtS_len] at h
  rw [hval i hi]
  exact h

set_option maxHeartbeats 4000000 in
/-- **Column `b` in the stage shape.** -/
theorem sr2lnkrtTuPtSW_b {lim : Limits} {PB D H n : ℕ} {hv : List ℕ} {sR sE sP R E Pl M : ℕ}
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {Pp t Kc : ℕ} {ks : ℕ → ℕ}
    (hT : FT.nk = 2) (hA : FA.nk = 5) {X wm : ℕ} (af a1f val : ℕ → ℕ)
    (haX : ∀ i < n, af i ≤ X) (ha1X : ∀ i < n, a1f i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ)
        ≤ lim.word) (hW1 : (1 : ℤ) ≤ lim.word)
    (hval : ∀ i < n, val i =
      if (sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (af i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ t Kc ks).getD i' 1) =
        (sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ t Kc ks).getD i' 1) then 0 else 1) :
    ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
          (.eq (sr2lnkrtEdStFxE FT FA HY Λ (3 + hv.length + 4) (3 + hv.length + 2))
            (sr2lnkrtEdStFxE FT FA HY Λ (3 + hv.length + 4) (3 + hv.length + 3)) (.c 0) (.c 1)))
        ([H, PB, i] ++ hv)
        (val i) (2 * sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length + 700) := by
  intro i hi ν q j a a1 B ha ha1 H0
  subst ha ha1
  have h := sr2lnkrtTuPtCW_b B H0 hT hA (haX i hi) (ha1X i hi) hwA hwT hwY hW hW1
  rw [sr2lnkrtTuPtS_len] at h
  rw [hval i hi]
  exact h

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the sixth column `κ₁ = famIx a₁` (`ModSr2LayNestedKindRamTuPtK1`)

Prefix `sr2lnkrtTuPtK1`. Generic. The family index of the donor label `a₁` (the `P` mask and the pool decode
of the donor label need `φ_{β, famIx a₁}`): `sr2lnkrtTuPtCW_k1` (column rule), `sr2lnkrtTuPtSW_k1` (stage shape).
Use with `sr2lnkrtTuPtMW_meets` as the other columns.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **Column `κ₁` (the family index of `a₁`).** -/
theorem sr2lnkrtTuPtCW_k1 {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hT : FT.nk = 2) (hA : FA.nk = 5)
    {X wm : ℕ} (ha1X : a1 ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuPtE lR lE lP env.length (sr2lnkrtEdStFxE FT FA HY Λ (env.length + 4) (env.length + 3)))
      env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a1 (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length + 600) := by
  have hl := sr2lnkrtTuPt_lva env q j a a1
  exact B.rule (sr2lnkrtEdSt_fx hT hA (H.app [q, j, a, a1]) (by simp) (by omega) hl.2.2 ha1X
    hwA hwT hwY hW)

set_option maxHeartbeats 4000000 in
/-- **Column `κ₁` in the stage shape.** -/
theorem sr2lnkrtTuPtSW_k1 {lim : Limits} {PB D H n : ℕ} {hv : List ℕ} {sR sE sP R E Pl M : ℕ}
    {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Pp t Kc : ℕ} {ks : ℕ → ℕ}
    (hT : FT.nk = 2) (hA : FA.nk = 5) {HY : List ℕ} {X wm : ℕ} (af a1f val : ℕ → ℕ)
    (ha1X : ∀ i < n, a1f i ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ i < n, val i = sr2itEncS (FT.bs Λ t Kc ks) fun i' =>
        incSplitDigit (FA.bs Λ t Kc ks) (a1f i) (i' / 2 * 5 + i' % 2) /
          2 ^ HY.getD (i' / 2 / Kc % Λ.G * 2 + i' % 2) 0 % (FT.bs Λ t Kc ks).getD i' 1) :
    ∀ i < n, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ hv) (3 + sR) (3 + sE) (3 + sP) R E Pl
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv) Pp t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
          (sr2lnkrtEdStFxE FT FA HY Λ (3 + hv.length + 4) (3 + hv.length + 3))) ([H, PB, i] ++ hv)
        (val i) (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length + 600) := by
  intro i hi ν q j a a1 B ha ha1 H0
  subst ha1
  have h := sr2lnkrtTuPtCW_k1 B H0 hT hA (ha1X i hi) hwA hwT hwY hW
  rw [sr2lnkrtTuPtS_len] at h
  rw [hval i hi]
  exact h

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
# Nested kind RAM, wTups: the donor-address column `dw` (`ModSr2LayNestedKindRamTuPtD`)

Prefix `sr2lnkrtTuPtD`. Generic. The fifth per-tuple parameter `dw[τ] = DWE + REP[τ] * nW` (the staged
donor-word address of tuple `τ`) as a column stage: **`sr2lnkrtTuPtDW_meets`** (the `sr2lnkrtTuPtMW_meets` shape
with the fixed body `DWE + q * nW`, `q = REP[i]` at the first `PtE` level; header slots `sD`, `snW`).
Result: `T[i] = DWE + qf i * nW` for `i < n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG


theorem sr2lnkrtTuPtDW_dw {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lR lE lP R E Pl i q j a a1 M sD snW DWE nW : ℕ}
    (B : Sr2lnkrtTuPtRdW W S PB D ν env lR lE lP R E Pl i q j a a1 M)
    (vD : Sr2lnkrtTuLvl env (3 + sD) DWE) (vW : Sr2lnkrtTuLvl env (3 + snW) nW)
    (hMW : (M : ℤ) ≤ W) (hM : DWE + nW + q * nW + env.length + q ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuPtE lR lE lP env.length (sr2lnkrtTuPtDE sD snW env.length)) env
      (DWE + q * nW) (20 + 15 + 15 + 20 + 15 + 600) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have vq : Sr2lnkrtTuLvl (env ++ [q, j, a, a1]) env.length q := by
    have h := sr2lnkrexm_getD_app env [q, j, a, a1] 0
    exact ⟨by simp, by simpa using h⟩
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (vD.app [q, j, a, a1]).1
    (vD.app [q, j, a, a1]).2 (hWn DWE (by omega))
  have g2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vq.1 vq.2 (hWn q (by omega))
  have g3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (vW.app [q, j, a, a1]).1
    (vW.app [q, j, a, a1]).2 (hWn nW (by omega))
  have g4 := mul g2 g3 (hWn (q * nW) (by omega))
  have g5 := add g1 g4 (hWn (DWE + q * nW) (by omega))
  exact (B.rule g5).mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **The donor-address column stage.** -/
theorem sr2lnkrtTuPtDW_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ} {sR sE sP sD snW : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 hv.length (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) (sr2lnkrtTuPtDE sD snW (3 + hv.length))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length) (sr2lnkrtTuPtDE sD snW (3 + hv.length)))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    -- the data
    (hsR : sR < hv.length) (hsE : sE < hv.length) (hsP : sP < hv.length)
    {R E Pl M : ℕ} (hvR : hv.getD sR 0 = R) (hvE : hv.getD sE 0 = E) (hvP : hv.getD sP 0 = Pl)
    (qf jf af a1f : ℕ → ℕ)
    (hμq : ∀ i < n, μ (R + i) = qf i) (hμj : ∀ i < n, μ (E + (qf i * 5 + 2)) = jf i)
    (hμa : ∀ i < n, μ (E + (qf i * 5 + 4)) = af i) (hμ1 : ∀ i < n, μ (Pl + jf i) = a1f i)
    (oq : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (R + i))
    (oj : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (E + (qf i * 5 + 2)))
    (oa : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (E + (qf i * 5 + 4)))
    (o1 : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (Pl + jf i))
    (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < n, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ M)
    (hsD : sD < hv.length) (hsW : snW < hv.length) {DWE nW : ℕ} (hvD : hv.getD sD 0 = DWE)
    (hvnW : hv.getD snW 0 = nW) (hMd : ∀ i < n, DWE + nW + qf i * nW + (3 + hv.length) + qf i ≤ M)
    (hval : ∀ i < n, val i = DWE + qf i * nW) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n ((20 + 15 + 15 + 20 + 15 + 600) + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv val μ) := by
  refine sr2lnkrtTuKPm_meets (b := sr2lnkrtTuPtE (3 + sR) (3 + sE) (3 + sP) (3 + hv.length)
    (sr2lnkrtTuPtDE sD snW (3 + hv.length)))
    hp hfp hq hdiv hpow hlog val hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν hν
  have hPS : PB ≤ lim.space := by omega
  have hrd := sr2lnkrtTuPtNW_rd (S := lim.space) (D := D) (W := lim.word) hν hi hPS hsR hsE hsP
    hvR hvE hvP (hμq i hi) (hμj i hi) (hμa i hi) (hμ1 i hi) (oq i hi) (oj i hi) (oa i hi) (o1 i hi)
    hsw hMW (hM i hi)
  have hdr : ∀ s < hv.length, Sr2lnkrtTuLvl ([H, PB, i] ++ hv) (3 + s) (hv.getD s 0) :=
    fun s hs => ⟨by simp; omega, by
      have := sr2lnkrexm_getD_app [H, PB, i] hv s
      simpa using this⟩
  have hlen : ([H, PB, i] ++ hv).length = 3 + hv.length := by simp; omega
  have h1 := hdr sD hsD; have h2 := hdr snW hsW
  rw [hvD] at h1; rw [hvnW] at h2
  have := sr2lnkrtTuPtDW_dw hrd h1 h2 hMW (by rw [hlen]; exact hMd i hi)
  rw [hlen] at this
  rw [hval i hi]
  exact this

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
# Nested kind RAM, wTups package: the row rule with long division (`ModSr2LayNestedKindRamTuAsTP1c`)

Prefix `sr2lnkrtTuAsTP`. Agent TP1. Reason: `RwGvoT RB = 600 + 90 * RB` is linear in `RB ~ max_τ c2 τ ~ PV ~ N^R` (`R >= 0.684`), which is NOT
covered by the SZ1 margin (1/12); long division makes the per-element time polylog.

* `sr2lnkrtTuAsTPvoE ℓ lO lτ lρ lPV lnR` : `ρ / ((O[τ+1] - O[τ]) / (nR / PV + 1))` with three `sr2lnkrexmLdiv` (indices `ℓ, ℓ+1, ℓ+2`, `ℓ = env.length`).
* `sr2lnkrtTuAsTP_vo`: as `sr2lnkrtTuRwG_vo`, time `sr2lnkrtTuAsTPvoT B = 3 * sr2lnkrexmLdT B B + 600` for every `B` with `ρ, c2*(nR/PV+1), nR, PV, nR/PV+1 ≤ B`
  (no `RB`), per-value word hypothesis `16 * (B + B + 2) ≤ W`-style: `hW16 : 16 * (B + B + 2) ≤ W` (all of `ρ nR PV q c2 ≤ B`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

def sr2lnkrtTuAsTPvoE (ℓ lO lτ lρ lPV lnR : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLdiv ℓ (.v lρ)
    (sr2lnkrexmLdiv (ℓ + 1) (.sub (.ld (.add (.v lO) (.add (.v lτ) (.c 1)))) (.ld (.add (.v lO) (.v lτ))))
      (.add (sr2lnkrexmLdiv (ℓ + 2) (.v lnR) (.v lPV)) (.c 1)))

def sr2lnkrtTuAsTPvoT (B : ℕ) : ℕ := 3 * sr2lnkrexmLdT B B + 600

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTP_vo {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {ℓ : ℕ}
    {lO lτ lρ lPV lnR O τ ρ PV nR o0 o1 c2 B M : ℕ} (hℓ : env.length = ℓ)
    (vO : lO < env.length ∧ env.getD lO 0 = O) (vτ : lτ < env.length ∧ env.getD lτ 0 = τ)
    (vρ : lρ < env.length ∧ env.getD lρ 0 = ρ) (vPV : lPV < env.length ∧ env.getD lPV 0 = PV)
    (vnR : lnR < env.length ∧ env.getD lnR 0 = nR)
    (hS0 : O + τ < S) (hS1 : O + (τ + 1) < S)
    (ho0 : O + τ < PB ∨ PB + D ≤ O + τ) (ho1 : O + (τ + 1) < PB ∨ PB + D ≤ O + (τ + 1))
    (hy0 : ν (O + τ) = o0) (hy1 : ν (O + (τ + 1)) = o1) (hMW : (M : ℤ) ≤ W)
    (hPV : 1 ≤ PV) (hc : o1 = o0 + c2 * (nR / PV + 1)) (hc2 : 1 ≤ c2)
    (hρB : ρ ≤ B) (hnB : nR ≤ B) (hPB' : PV ≤ B) (hqB : c2 * (nR / PV + 1) ≤ B)
    (hW16 : 16 * (B + B + 2) ≤ M)
    (hM : O + τ + 1 + o1 + nR + PV + ρ + c2 + 6 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTPvoE ℓ lO lτ lρ lPV lnR) env (ρ / c2) (sr2lnkrtTuAsTPvoT B) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs _ _ h => sr2lnkrtEdX_gl xs h.1 h.2
  have hnR1 : nR / PV + 1 ≤ B := by
    have := Nat.le_mul_of_pos_left (nR / PV + 1) hc2
    omega
  have hdiv : nR / PV ≤ nR := Nat.div_le_self _ _
  have hc2q : c2 ≤ c2 * (nR / PV + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e : o1 - o0 = c2 * (nR / PV + 1) := by omega
  -- innermost: nR / PV in env ++ [ρ] ++ [q]
  set e1 := env ++ [ρ] with he1
  have he1l : e1.length = ℓ + 1 := by simp [he1, hℓ]
  set e2 := e1 ++ [c2 * (nR / PV + 1)] with he2
  have he2l : e2.length = ℓ + 2 := by simp [he2, he1l]
  have u2 : ∀ {k y : ℕ}, k < env.length ∧ env.getD k 0 = y → k < e2.length ∧ e2.getD k 0 = y :=
    fun h => up _ (up [ρ] h)
  have u1 : ∀ {k y : ℕ}, k < env.length ∧ env.getD k 0 = y → k < e1.length ∧ e1.getD k 0 = y :=
    fun h => up [ρ] h
  -- nR / PV at env e2
  have gR := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (u2 vnR).1 (u2 vnR).2 (hWn _ (by omega))
  have e2nR : (e2 ++ [nR]).length = ℓ + 3 := by simp [he2l]
  have gP := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (up [nR] (u2 vPV)).1 (up [nR] (u2 vPV)).2
    (hWn _ (by omega))
  have gd := ldiv he2l gR gP hPV (hWn _ (by omega))
  have g1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (n := 1) (hWn 1 (by omega))
  have gb := add gd g1 (hWn _ (by omega))
  -- middle: (o1 - o0) in e1
  have gO := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (u1 vO).1 (u1 vO).2 (hWn _ (by omega))
  have gT := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (u1 vτ).1 (u1 vτ).2 (hWn _ (by omega))
  have g1' := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1) (n := 1) (hWn 1 (by omega))
  have gs1 := add gT g1' (hWn _ (by omega))
  have gs2 := add gO gs1 (hWn _ (by omega))
  have gl1 := ldv gs2 hS1 ho1 hy1 (hWn _ (by omega))
  have gs3 := add gO gT (hWn _ (by omega))
  have gl0 := ldv gs3 hS0 ho0 hy0 (hWn _ (by omega))
  have gsub := sub gl1 gl0
  rw [e] at gsub
  have h16 : 16 * (c2 * (nR / PV + 1) + (nR / PV + 1) + 2) ≤ M := by
    generalize c2 * (nR / PV + 1) = q at *
    generalize nR / PV + 1 = r at *
    omega
  have gm := ldiv he1l gsub gb (Nat.le_add_left 1 _) (hWn _ h16)
  have e3 : c2 * (nR / PV + 1) / (nR / PV + 1) = c2 := Nat.mul_div_cancel _ (Nat.succ_pos _)
  rw [e3] at gm
  have gρ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vρ.1 vρ.2 (hWn _ (by omega))
  have go := ldiv hℓ gρ gm hc2 (hWn _ (by omega))
  refine go.mono ?_
  have t1 : sr2lnkrexmLdT ρ c2 ≤ sr2lnkrexmLdT B B := sr2lnkrexm_ldT_mono hρB (by omega)
  have t2 : sr2lnkrexmLdT (c2 * (nR / PV + 1)) (nR / PV + 1) ≤ sr2lnkrexmLdT B B :=
    sr2lnkrexm_ldT_mono hqB hnR1
  have t3 : sr2lnkrexmLdT nR PV ≤ sr2lnkrexmLdT B B := sr2lnkrexm_ldT_mono hnB hPB'
  unfold sr2lnkrtTuAsTPvoT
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
# EN1: label-aware row rule with log-time row encoding (`ModSr2LayNestedKindRamTuAsEN1b`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. `sr2lnkrtTuAsEN_rule` = `sr2lnkrtTuAsTP_rule` (TP1d) with the row expression `sr2lnkreDn19XR`
(long-division digits) and time `sr2lnkreDn19XRT` (log in `Wm`); ONE new hypothesis `hWR16 : 16 * (Wm + 2^wmV + 2) <= W` right after `hWV`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsEN_rule {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    {WB : ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (B : Sr2lnkrtTuFrameB S PB D A n H K μ WB nB mb off Wm wd)
    {sWB sO snW sPV O PV : ℕ} (hsWB : sWB < K) (hsO : sO < K) (hsnW : snW < K) (hsPV : sPV < K)
    (hvWB : hvf sWB = WB) (hvO : hvf sO = O) (hvnW : hvf snW = 3 * nB) (hvPV : hvf sPV = PV)
    (hOS : ∀ τ ≤ mb, O + τ < S) (hOK : ∀ τ ≤ mb, Sr2lnkrtTuKeep PB D A n H K (O + τ) 1)
    (hOμ : ∀ τ ≤ mb, μ (O + τ) = (off τ : ℤ))
    {snR nR BB : ℕ} (hsnR : snR < K) (hvnR : hvf snR = nR) (c2 : ℕ → ℕ) (hPV1 : 1 ≤ PV)
    (hc2 : ∀ τ < mb, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (nR / PV + 1))
    (hBq : ∀ τ < mb, off (τ + 1) - off τ ≤ BB) (hBn : nR ≤ BB) (hBP : PV ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M)
    (hvoM : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      O + τ + 1 + off (τ + 1) + nR + PV + ρ + c2 τ + 6 ≤ M)
    {sMX snI MX nI : ℕ} (hsMX : sMX < K) (hsnI : snI < K) (hvMX : hvf sMX = MX) (hvnI : hvf snI = nI)
    (mkx : ℕ → ℕ) (hMXS : MX + nF * nI ≤ S) (hMXK : Sr2lnkrtTuKeep PB D A n H K MX (nF * nI))
    (hMXμ : ∀ i < nF * nI, μ (MX + i) = (mkx i : ℤ)) (hdv : dv ≤ nI)
    (xv κv bv lv : ℕ → ℕ) {X wm wmV : ℕ}
    (hbb : ∀ τ < mb, bv τ ≤ 1) (hκF : ∀ τ < mb, κv τ < nF)
    (hxgM : ∀ τ < mb, ∀ f < dv, MX + (κv τ * nI + f) + mkx (κv τ * nI + f) + xv τ + κv τ + f + nI + bv τ + 5 ≤ M)
    (hnB : nB = t * Λ.G * Kc) (hJ : 6 * Λ.G ≤ J) (hFT : FT.nk = 2) (hFV : FV.nk = 2)
    (hx : ∀ τ < mb, ∀ f < dv, bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ < nT)
    (hκ : ∀ τ < mb, κv τ < nF)
    (hxX : ∀ τ < mb, ∀ f < dv, bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ τ < mb, ∀ f < dv, ∀ j,
      incSplitDigit (FT.bs Λ t Kc ks) (bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ) j ≤ Dm)
    (hwlV : ∀ y ∈ FV.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wmV +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod + Wm : ℕ) : ℤ) ≤ W)
    (hWR16 : ((16 * (Wm + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hPM : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      (FV.bs Λ t Kc ks).prod + PV * (ρ / c2 τ) + PV + ρ / c2 τ ≤ M)
    (hV1 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv,
      FR + (nT + nF + nB +
        (bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ) + κv τ + 2 * nB + Kc + Λ.G) ≤ M)
    (hV2 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv,
      (WB + (off τ + ρ) * (3 * nB)) + (nT + nF + nB +
        (bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ) + κv τ + 2 * nB + Kc + Λ.G) ≤ M)
    (hDW1 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      WB + (off τ + ρ + 3 * nB + (off τ + ρ) * (3 * nB) + 2) ≤ M)
    (hDW2 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      O + (τ + off τ + ρ + 3 * nB + (off τ + ρ) * (3 * nB) + 2) ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env =>
        Sr2lnkrexG W S PB D ν
          (.lett (sr2lnkrtTuRwGxE (3 + sMX) (3 + snI) (8 + K) (4 + K) (9 + K) (7 + K))
            (.lett (sr2lnkrtTuRwDwE (3 + sWB) (3 + sO) (5 + K) (6 + K) (3 + snW))
              (.lett (sr2lnkrtTuAsTPvoE (13 + K) (3 + sO) (5 + K) (6 + K) (3 + sPV) (3 + snR))
                (sr2lnkreDn19XR Tab Meta FV FT Λ (14 + K) (3 + sFR) (12 + K) (3 + snT) (3 + snF) (3 + snB)
                  (11 + K) (8 + K) (3 + sPV) (13 + K))))) env
          (sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF
            nB (bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ) (κv τ) (wd τ ρ) dg i %
              (FV.bs Λ t Kc ks).getD i 1) + PV * (ρ / c2 τ))
          (280 + (170 + (sr2lnkrtTuAsTPvoT BB + sr2lnkreDn19XRT (t * Λ.G * Kc * FV.nk) FV.wl.length wmV Wm
            (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)) + 15) + 15) + 15) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  set xg : ℕ := bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * xv τ with hxgdef
  have A := Fm.at_env hnB hk hxs (x := xv τ) (κ := κv τ) (b := bv τ) (l := lv τ)
  set env : List ℕ := xs ++ [xv τ, κv τ, bv τ, lv τ] with henv
  have hlen : env.length = 11 + K := by simp [henv, hxs.1]; omega
  have hfn : f < nI := lt_of_lt_of_le hf hdv
  have hκn : κv τ * nI + f < nF * nI := by
    have h1 : κv τ + 1 ≤ nF := hκF τ hτ
    have h2 : (κv τ + 1) * nI ≤ nF * nI := Nat.mul_le_mul_right _ h1
    nlinarith
  have hMXk := hMXK.sub (a' := MX + (κv τ * nI + f)) (len' := 1) (by omega) (by omega)
  have hyμ : ν (MX + (κv τ * nI + f)) = (mkx (κv τ * nI + f) : ℤ) := by
    rw [hMXk.eq hk (by omega) (by omega), hMXμ _ hκn]
  have hh1 := fun s (hs : s < K) => (sr2lnkrtTuLvl_hdr hxs hs).app [xv τ, κv τ, bv τ, lv τ]
  have lvE : ∀ {l v : ℕ}, (l < xs.length ∧ xs.getD l 0 = v) → (l < env.length ∧ env.getD l 0 = v) :=
    fun h => ⟨by rw [hlen]; have := h.1; rw [hxs.1] at this; omega, by
      rw [henv, sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have vxx : (7 + K) < env.length ∧ env.getD (7 + K) 0 = xv τ := A.vx
  have vκκ : (8 + K) < env.length ∧ env.getD (8 + K) 0 = κv τ := A.vκ
  have vbb : (9 + K) < env.length ∧ env.getD (9 + K) 0 = bv τ := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app xs [xv τ, κv τ, bv τ, lv τ] 2
    rw [hxs.1] at this; simpa [show 7 + K + 2 = 9 + K by omega] using this
  have vff : (4 + K) < env.length ∧ env.getD (4 + K) 0 = f := by
    refine ⟨by omega, ?_⟩
    rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.1
  have hxe : Sr2lnkrexG W S PB D ν (sr2lnkrtTuRwGxE (3 + sMX) (3 + snI) (8 + K) (4 + K) (9 + K) (7 + K))
      env xg 280 := by
    have v1 := hh1 sMX hsMX; have v2 := hh1 snI hsnI
    rw [hvMX] at v1; rw [hvnI] at v2
    refine sr2lnkrtTuRwG_x (M := M) v1 v2 vκκ vff vbb vxx (by have := hMXS; omega) ?_ hyμ
      (hbb τ hτ) hMW (hxgM τ hτ f hf)
    obtain ⟨h3 | h3, h4, h5⟩ := hMXk <;> [left; right] <;> omega
  have env1len : (env ++ [xg]).length = 12 + K := by simp [hlen]; omega
  have lv1 : ∀ {l v : ℕ}, (l < env.length ∧ env.getD l 0 = v) →
      (l < (env ++ [xg]).length ∧ (env ++ [xg]).getD l 0 = v) := fun h =>
    ⟨by have := h.1; simp; omega, by rw [sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have hdw : Sr2lnkrexG W S PB D ν (sr2lnkrtTuRwDwE (3 + sWB) (3 + sO) (5 + K) (6 + K) (3 + snW))
      (env ++ [xg]) (WB + (off τ + ρ) * (3 * nB)) 170 := by
    have hh2 := fun s (hs : s < K) => (hh1 s hs).app [xg]
    have v1 := hh2 sWB hsWB; have v2 := hh2 sO hsO; have v3 := hh2 snW hsnW
    rw [hvWB] at v1; rw [hvO] at v2; rw [hvnW] at v3
    have vt : (5 + K) < (env ++ [xg]).length ∧ (env ++ [xg]).getD (5 + K) 0 = τ := by
      refine lv1 ⟨by omega, ?_⟩
      rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.1
    have vr : (6 + K) < (env ++ [xg]).length ∧ (env ++ [xg]).getD (6 + K) 0 = ρ := by
      refine lv1 ⟨by omega, ?_⟩
      rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.2
    have hKp := hOK τ hτ.le
    have hy : ν (O + τ) = (off τ : ℤ) := by
      rw [hKp.eq hk (by omega) (by omega), hOμ τ hτ.le]
    refine sr2lnkrtTuAsB_dw (M := M) v1 v2 vt vr v3 (hOS τ hτ.le) ?_ ?_ hMW (hDW1 τ hτ ρ hρ) (hDW2 τ hτ ρ hρ)
    · obtain ⟨h3 | h3, -, -⟩ := hKp <;> [left; right] <;> omega
    · exact hy
  have hBk := B.bk hk A.F hτ hρ
  set DWv : ℕ := WB + (off τ + ρ) * (3 * nB) with hDWv
  have hlen' : ((env ++ [xg]) ++ [DWv]).length = 13 + K := by simp [hlen]; omega
  have lv2 : ∀ {l v : ℕ}, (l < env.length ∧ env.getD l 0 = v) →
      (l < 13 + K ∧ ((env ++ [xg]) ++ [DWv]).getD l 0 = v) := fun h =>
    ⟨by have := h.1; omega, by
      rw [sr2lnkrexm_getD_left _ (by simp; have := h.1; omega), sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have hL := fun s (hs : s < K) => ((hh1 s hs).app [xg]).app [DWv]
  have vPV := hL sPV hsPV; rw [hvPV] at vPV
  have vDW : (12 + K) < 13 + K ∧ ((env ++ [xg]) ++ [DWv]).getD (12 + K) 0 = DWv := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app (env ++ [xg]) [DWv] 0
    rw [env1len] at this; simpa using this
  have vXG : (11 + K) < 13 + K ∧ ((env ++ [xg]) ++ [DWv]).getD (11 + K) 0 = xg := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by simp; omega)]
    have := sr2lnkrexm_getD_app env [xg] 0
    rw [hlen] at this; simpa using this
  have vτ0 : (5 + K) < env.length ∧ env.getD (5 + K) 0 = τ := by
    refine ⟨by omega, ?_⟩
    rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.1
  have vρ0 : (6 + K) < env.length ∧ env.getD (6 + K) 0 = ρ := by
    refine ⟨by omega, ?_⟩
    rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.2
  have hc2τ := hc2 τ hτ
  have hvoE : Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTPvoE (13 + K) (3 + sO) (5 + K) (6 + K) (3 + sPV) (3 + snR))
      ((env ++ [xg]) ++ [DWv]) (ρ / c2 τ) (sr2lnkrtTuAsTPvoT BB) := by
    have vO := hL sO hsO; rw [hvO] at vO
    have vnR := hL snR hsnR; rw [hvnR] at vnR
    have hK0 := hOK τ hτ.le
    have hK1 := hOK (τ + 1) (by omega)
    have hy0 : ν (O + τ) = (off τ : ℤ) := by
      rw [hK0.eq hk (by omega) (by omega), hOμ τ hτ.le]
    have hy1 : ν (O + (τ + 1)) = (off (τ + 1) : ℤ) := by
      rw [hK1.eq hk (by omega) (by omega), hOμ (τ + 1) (by omega)]
    have lvv := fun {l v : ℕ} (h : l < env.length ∧ env.getD l 0 = v) => lv2 h
    refine sr2lnkrtTuAsTP_vo (M := M) (B := BB) (c2 := c2 τ) hlen' (o0 := off τ) (o1 := off (τ + 1))
      vO ⟨by rw [hlen']; exact (lvv vτ0).1, (lvv vτ0).2⟩
      ⟨by rw [hlen']; exact (lvv vρ0).1, (lvv vρ0).2⟩
      vPV vnR
      (hOS τ hτ.le) (by have := hOS (τ + 1) (by omega); simpa [Nat.add_assoc] using this)
      ?_ ?_ hy0 hy1 hMW hPV1 hc2τ.2 hc2τ.1
      (by have := hBq τ hτ; omega) hBn hBP
      (by have h1 := hBq τ hτ; have h2 := hc2τ.2
          generalize c2 τ * (nR / PV + 1) = q at h1 h2 ⊢; omega) hW16
      (by have := hvoM τ hτ ρ hρ; omega)
    · obtain ⟨h3 | h3, -, -⟩ := hK0 <;> [left; right] <;> omega
    · obtain ⟨h3 | h3, -, -⟩ := hK1 <;> [left; right] <;> omega
  have hlen'' : (((env ++ [xg]) ++ [DWv]) ++ [ρ / c2 τ]).length = 14 + K := by simp [hlen]; omega
  have lv3 : ∀ {l v : ℕ}, (l < env.length ∧ env.getD l 0 = v) →
      (l < 14 + K ∧ (((env ++ [xg]) ++ [DWv]) ++ [ρ / c2 τ]).getD l 0 = v) := fun h =>
    ⟨by have := h.1; omega, by
      rw [sr2lnkrexm_getD_left _ (by simp; have := h.1; omega),
        sr2lnkrexm_getD_left _ (by simp; have := h.1; omega), sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have vPV3 := ((hh1 sPV hsPV).app [xg]).app [DWv] |>.app [ρ / c2 τ]
  rw [hvPV] at vPV3
  have vDW3 : (12 + K) < 14 + K ∧ (((env ++ [xg]) ++ [DWv]) ++ [ρ / c2 τ]).getD (12 + K) 0 = DWv := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact vDW.2
  have vXG3 : (11 + K) < 14 + K ∧ (((env ++ [xg]) ++ [DWv]) ++ [ρ / c2 τ]).getD (11 + K) 0 = xg := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact vXG.2
  have vvo3 : (13 + K) < 14 + K ∧ (((env ++ [xg]) ++ [DWv]) ++ [ρ / c2 τ]).getD (13 + K) 0 = ρ / c2 τ := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app ((env ++ [xg]) ++ [DWv]) [ρ / c2 τ] 0
    rw [hlen'] at this; simpa using this
  have hrow := sr2lnkrtTuAsEN_R HT hMW hSM (((A.H.app [xg]).app [DWv]).app [ρ / c2 τ]) hBk hnB hJ hlen''
    (lv3 A.vFR) vDW3 (lv3 A.vnT) (lv3 A.vnF) (lv3 A.vnB) vXG3 (lv3 vκκ)
    ⟨by have := vPV3.1; rw [hlen''] at this; exact this, vPV3.2⟩ vvo3 (hx τ hτ f hf) (hκ τ hτ) hFT hFV
    (hxX τ hτ f hf) hwl hWD (hdD τ hτ f hf) hwlV hWV hWR16 (hPM τ hτ ρ hρ) (hV1 τ hτ ρ hρ f hf) (hV2 τ hτ ρ hρ f hf)
  exact Sr2lnkrexG.lett hxe (Sr2lnkrexG.lett hdw (Sr2lnkrexG.lett hvoE hrow))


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
# EN1: RCL / VOF stages with log-time row encoding (`ModSr2LayNestedKindRamTuAsEN1d`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. Copies of `sr2lnkrtTuAsTPB7Tw/B9Row/B7_pfq/B9Rcl_meets/B11Vof_meets` (TP1g) with the row expression
`sr2lnkreDn19XR` and time `sr2lnkreDn19XRT`; ONE new hypothesis `hWR : 16 * (Wm + 2 ^ wmV + 2) <= M` right after `hW16`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The time of the row rule. -/
def sr2lnkrtTuAsENB7Tw (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV BB : ℕ) : ℕ :=
  280 + (170 + (sr2lnkrtTuAsTPvoT BB + sr2lnkreDn19XRT (h.t * Λ.G * h.Kc * FV.nk) FV.wl.length wmV Wm
    (sr2lnkrtEdXRFT (h.nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm)) + 15) + 15) + 15


/-- The row expression of the layout. -/
def sr2lnkrtTuAsENB9Row (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) : Sr2lnkrexE :=
  (.lett (sr2lnkrtTuRwGxE (3 + sr2lnkrtTuSlMKX) (3 + sr2lnkrtTuSlnI) (8 + sr2lnkrtTuLayK)
            (4 + sr2lnkrtTuLayK) (9 + sr2lnkrtTuLayK) (7 + sr2lnkrtTuLayK))
          (.lett (sr2lnkrtTuRwDwE (3 + sr2lnkrtTuSlWB) (3 + sr2lnkrtTuSlO) (5 + sr2lnkrtTuLayK)
              (6 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlnW))
            (.lett (sr2lnkrtTuAsTPvoE (13 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlO) (5 + sr2lnkrtTuLayK) (6 + sr2lnkrtTuLayK)
                (3 + sr2lnkrtTuSlPV) (3 + sr2lnkrtTuSlnR))
              (sr2lnkreDn19XR Tab Meta FV FT Λ (14 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlFR) (12 + sr2lnkrtTuLayK)
                (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (11 + sr2lnkrtTuLayK)
                (8 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlPV) (13 + sr2lnkrtTuLayK)))))


set_option maxHeartbeats 8000000 in
/-- The row rule. -/
theorem sr2lnkrtTuAsENB7_pfq {lim : Limits} {Λ : Sr2lnkrexrL} {PB B0 E D : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H A n offA m dv : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E) (hAr : B0 ≤ A ∧ A + n ≤ E)
    {Tab Meta : List ℕ} {J Wm Rm M wm wmV : ℕ} {FV FT : Sr2lnkrexrF} {off : ℕ → ℕ}
    {mkx xv κv bv lv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I lim.word lim.space Λ FV FT Tab Meta h ks off m dv J Dm Wm Rm M wm wmV mkx xv κv bv lv wd c2)
    (B : Sr2lnkrtTuFrameB lim.space PB D A n H sr2lnkrtTuLayK μ h.WB h.nB m off Wm wd)
    (hOS : ∀ τ ≤ m, h.O + τ < lim.space)
    (hOK : ∀ τ ≤ m, Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (h.O + τ) 1)
    (hOμ : ∀ τ ≤ m, μ (h.O + τ) = (off τ : ℤ))
    (hMXS : h.MKX + h.nF * h.nI ≤ lim.space)
    (hMXK : Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK h.MKX (h.nF * h.nI))
    (hMXμ : ∀ i < h.nF * h.nI, μ (h.MKX + i) = (mkx i : ℤ))
    {BB : ℕ} (hBq : ∀ τ < m, off (τ + 1) - off τ ≤ BB) (hBn : h.nR ≤ BB) (hBP : h.PV ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) (hWR : 16 * (Wm + 2 ^ wmV + 2) ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν
        (.lett (sr2lnkrtTuRwGxE (3 + sr2lnkrtTuSlMKX) (3 + sr2lnkrtTuSlnI) (8 + sr2lnkrtTuLayK)
            (4 + sr2lnkrtTuLayK) (9 + sr2lnkrtTuLayK) (7 + sr2lnkrtTuLayK))
          (.lett (sr2lnkrtTuRwDwE (3 + sr2lnkrtTuSlWB) (3 + sr2lnkrtTuSlO) (5 + sr2lnkrtTuLayK)
              (6 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlnW))
            (.lett (sr2lnkrtTuAsTPvoE (13 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlO) (5 + sr2lnkrtTuLayK) (6 + sr2lnkrtTuLayK)
                (3 + sr2lnkrtTuSlPV) (3 + sr2lnkrtTuSlnR))
              (sr2lnkreDn19XR Tab Meta FV FT Λ (14 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlFR) (12 + sr2lnkrtTuLayK)
                (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (11 + sr2lnkrtTuLayK)
                (8 + sr2lnkrtTuLayK) (3 + sr2lnkrtTuSlPV) (13 + sr2lnkrtTuLayK))))) env
        (sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 off m dv τ ρ f)
        (sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB) := by
  have Fm := C.frame hx hAr hH offA m dv
  have hmono := B.mono
  have hMn := R.big
  unfold sr2lnkrtTuChB7Mn at hMn
  have hoff : ∀ τ < m, off (τ + 1) ≤ off m := fun τ hτ => hmono (by omega)
  have hoff0 : ∀ τ < m, off τ ≤ off (τ + 1) := fun τ hτ => hmono (by omega)
  have hxgL : ∀ τ < m, ∀ f < dv, bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ < h.nTg := by
    intro τ hτ f hf
    have hκ := R.hκF τ hτ
    have hfn : f < h.nI := lt_of_lt_of_le hf R.hdv
    have hκn : κv τ * h.nI + f < h.nF * h.nI := by
      have h2 : (κv τ + 1) * h.nI ≤ h.nF * h.nI := Nat.mul_le_mul_right _ hκ
      nlinarith
    have h1 := R.hmkT _ hκn
    have h2 := R.hxT τ hτ
    have h3 := R.hbb τ hτ
    interval_cases hb : bv τ <;> simp <;> omega
  have hkn : ∀ τ < m, ∀ f < dv, κv τ * h.nI + f < h.nF * h.nI := by
    intro τ hτ f hf
    have hκ := R.hκF τ hτ
    have hfn : f < h.nI := lt_of_lt_of_le hf R.hdv
    have h2 : (κv τ + 1) * h.nI ≤ h.nF * h.nI := Nat.mul_le_mul_right _ hκ
    nlinarith
  have hrng : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, off τ + ρ < off m := by
    intro τ hτ ρ hρ; have := hoff τ hτ; omega
  have hmul : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, (off τ + ρ) * (3 * h.nB) ≤ off m * (3 * h.nB) := by
    intro τ hτ ρ hρ
    exact Nat.mul_le_mul_right _ (by have := hrng τ hτ ρ hρ; omega)
  have hvoM : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ,
      h.O + τ + 1 + off (τ + 1) + h.nR + h.PV + ρ + c2 τ + 6 ≤ M := by
    intro τ hτ ρ hρ
    have h1 := R.hc2 τ hτ
    have h2 := hoff τ hτ
    have h3 : c2 τ ≤ c2 τ * (h.nR / h.PV + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hxgM : ∀ τ < m, ∀ f < dv, h.MKX + (κv τ * h.nI + f) + mkx (κv τ * h.nI + f) + xv τ + κv τ + f + h.nI +
      bv τ + 5 ≤ M := by
    intro τ hτ f hf
    have h1 := hkn τ hτ f hf
    have h2 := R.hmkT _ h1
    have h3 := R.hxT τ hτ
    have h4 := R.hκF τ hτ
    have h5 := R.hbb τ hτ
    have h6 : f < h.nI := lt_of_lt_of_le hf R.hdv
    omega
  have hPM : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ,
      (FV.bs Λ h.t h.Kc ks).prod + h.PV * (ρ / c2 τ) + h.PV + ρ / c2 τ ≤ M := by
    intro τ hτ ρ hρ
    have h1 := hrng τ hτ ρ hρ
    have h2 : ρ / c2 τ ≤ ρ := Nat.div_le_self _ _
    have h3 : h.PV * (ρ / c2 τ) ≤ h.PV * off m := Nat.mul_le_mul_left _ (by omega)
    have := hoff0 τ hτ
    omega
  have hV1 : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv,
      h.FR + (h.nTg + h.nF + h.nB +
        (bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ) + κv τ + 2 * h.nB + h.Kc + Λ.G) ≤ M := by
    intro τ hτ ρ hρ f hf
    have h2 := hxgL τ hτ f hf
    have h4 := R.hκF τ hτ
    omega
  have hV2 : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv,
      (h.WB + (off τ + ρ) * (3 * h.nB)) + (h.nTg + h.nF + h.nB +
        (bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ) + κv τ + 2 * h.nB + h.Kc + Λ.G) ≤ M := by
    intro τ hτ ρ hρ f hf
    have h1 := hmul τ hτ ρ hρ
    have h2 := hxgL τ hτ f hf
    have h4 := R.hκF τ hτ
    omega
  have hDW1 : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ,
      h.WB + (off τ + ρ + 3 * h.nB + (off τ + ρ) * (3 * h.nB) + 2) ≤ M := by
    intro τ hτ ρ hρ
    have h1 := hmul τ hτ ρ hρ
    have h2 := hrng τ hτ ρ hρ
    omega
  have hDW2 : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ,
      h.O + (τ + off τ + ρ + 3 * h.nB + (off τ + ρ) * (3 * h.nB) + 2) ≤ M := by
    intro τ hτ ρ hρ
    have h1 := hmul τ hτ ρ hρ
    have h2 := hrng τ hτ ρ hρ
    omega
  have key := sr2lnkrtTuAsEN_rule (W := lim.word) (S := lim.space) (PB := PB) (D := D) (A := A) (n := n) (H := H)
    (K := sr2lnkrtTuLayK) (hvf := sr2lnkrtTuHvf h offA m dv) (μ := μ) (off := off) (mb := m) (dv := dv)
    R.HT R.MW R.SM Fm B (sWB := sr2lnkrtTuSlWB) (sO := sr2lnkrtTuSlO) (snW := sr2lnkrtTuSlnW)
    (sPV := sr2lnkrtTuSlPV) (by decide) (by decide) (by decide) (by decide) rfl rfl (by simp [sr2lnkrtTuHvf, R.hnW]) rfl
    hOS hOK hOμ (snR := sr2lnkrtTuSlnR) (nR := h.nR) (BB := BB) (by decide) rfl c2 R.hPV1 R.hc2
    hBq hBn hBP hW16 hvoM (sMX := sr2lnkrtTuSlMKX) (snI := sr2lnkrtTuSlnI) (by decide) (by decide) rfl rfl
    mkx hMXS hMXK hMXμ R.hdv xv κv bv lv (X := h.nTg) (wm := wm) (wmV := wmV) R.hbb R.hκF hxgM C.hnB R.hJ R.hFT R.hFV
    hxgL R.hκF (fun τ hτ f hf => (hxgL τ hτ f hf).le) R.hwl R.hWD (fun τ hτ f hf j => R.hdD _ (hxgL τ hτ f hf) j)
    R.hwlV R.hWV (le_trans (by exact_mod_cast hWR) R.MW) hPM hV1 hV2 hDW1 hDW2
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := key ν hh hk τ hτ ρ hρ f hf xs hxs
  have e : sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 off m dv τ ρ f =
      sr2lnkrtTuChB7Rv Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 τ ρ f := by
    unfold sr2lnkrtTuChB7RvC; simp [hτ, hρ, hf]
  beta_reduce
  rw [e]
  exact this






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# EN1: chain B as one `Meets` with log-time row/pool encodings (`ModSr2LayNestedKindRamTuAsEN1f`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. `sr2lnkrtTuAsENBFront_meets` = `sr2lnkrtTuAsTPBFront_meets` (TP1i) with the stage lemmas of EN1d/EN1e. Same
statement shape; times `sr2lnkrtTuAsENBFrTR/TV/TO` (row stage, VOF stage, JOF stage) use `sr2lnkreDn19XRT/XAT` (log in `Wm`). Two new hypotheses
`hWR : 16 * (Wm + 2^wmV + 2) <= M` (after `hW16`) and `hWA : 16 * ((Wm + Dm) + 2^wmV + 2) <= M` (after `hW16J`).
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- Time of the VOF stage. -/
def sr2lnkrtTuAsENBFrTV (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (off : ℕ → ℕ) : ℕ :=
  sr2lnkrtTuKT sr2lnkrtTuLayK (h.nI * off h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 15 + 12 +
          max (sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 10 + 20) 10) + 15) + 15) + 15) + 15))

/-- Time of the JOF stage. -/
def sr2lnkrtTuAsENBFrTO (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV wf nb BQ : ℕ) (pj : ℕ → ℕ) : ℕ :=
  sr2lnkrtTuKT sr2lnkrtTuLayK (1 * pj h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ + 15 + 12 +
          max (15 + ((sr2lnkrtTuAsTPTdM BQ + 15 + 20) + sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf
            BQ + 20) + 20 + 15) 10) + 15) + 15) + 15) + 15))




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



namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

set_option linter.unusedTactic false

variable (ex : ℕ → ℕ)

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsENGB11Vof_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta : List ℕ} {FV FT : Sr2lnkrexrF} {J Wm Rm M wm wmV nb : ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I lim.word lim.space Λ FV FT Tab Meta h ks off h.nT h.nI J Dm Wm Rm M wm wmV
      (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv)
      (sr2lnkrtTuChB8Cl h.nT bv) (sr2lnkrtTuChB8Cl h.nT lv) wd c2)
    (hRv1 : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
          (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI
          τ ρ f + 1 : ℕ) : ℤ) ≤ lim.word)
    (hMK : z.nMK = nF * z.nI)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h h.O h.nT h.nI).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnb : h.nI * off h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h h.O h.nT h.nI s : ℕ) : ℤ) ≤ lim.word)
    {BB : ℕ} (hBq : ∀ τ < h.nT, off (τ + 1) - off τ ≤ BB) (hBn : h.nR ≤ BB) (hBP : h.PV ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) (hWR : 16 * (Wm + 2 ^ wmV + 2) ≤ M)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL h h.O h.nT h.nI)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK (h.nI * off h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB + 15 + 12 +
          max (sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB + 10 + 20) 10) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D (sr2lnkrtTuLayVOF B0 z) (h.nI * off h.nT) B0 (sr2lnkrtTuHvL h h.O h.nT h.nI)
        (sr2lnkrtTuBqSVal off h.nT h.nI fun τ ρ f =>
          if sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
            (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f
              < h.nR then
            sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
            (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f + 1
          else 0) μ) := by
  subst hh
  dsimp only [sr2lnkrtTuAsGXHx] at *
  have hx := Po.ext
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  rw [sr2lnkrtTuChAE_eq] at hE
  have hoffE : off z.nT = z.totW := Po.offEnd
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have hEP := C.EPB
  have hB0 := C.BE
  have hAE : sr2lnkrtTuLayVOF B0 z + z.nI * off z.nT ≤ E := by rw [hoffE]; omega
  have pk := sr2lnkrtTuChB8_pack (P := P0) (t := t) (Kc := Kc) (FR := FR) (nF := nF) (nB := nB) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (nPv := nPv) (EDGE := EDGE) (POOL := POOL) (numR := numR) (sr2lnkrtTuAsGX_ctx_ex C (fun _ => 0)) hsp (A := sr2lnkrtTuLayVOF B0 z) (n := z.nI * off z.nT) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hAE hMK (sr2lnkrtTuAsGX_post_ex Po fun _ => 0) (sr2lnkrtTuAsGX_b7i_ex R fun _ => 0)
  have hw := sr2lnkrtTuAsENB7_pfq C hx (H := B0) (A := sr2lnkrtTuLayVOF B0 z) (n := z.nI * off z.nT)
    (offA := sr2lnkrtTuLayOW B0) (m := z.nT) (dv := z.nI) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (by rw [hoffE]; omega) R pk.B pk.hOS pk.hOK pk.hOμ pk.hMXS pk.hMXK pk.hMXμ hBq hBn hBP hW16 hWR
  have hMW := R.MW
  have hbig := R.big
  dsimp only [sr2lnkrtTuChB7Mn] at hbig
  have hW1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 1 ≤ M)) hMW
  exact sr2lnkrtTuChBVof_meets (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) C
    (row := sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)
    (sr2lnkrtTuChB7RvC Λ FV FT Tab Meta (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg
      (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv)
      (sr2lnkrtTuChB8Cl z.nT bv) wd c2 off z.nT z.nI) off
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) (by dsimp only [sr2lnkrtTuLayHv]; rw [hoffE]; omega) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hp hfp hq hdiv hpow hlog Po.offMono Po.off0 rfl
    hnb hD hsp hsw hd hvW (fun c hc => Po.hOW c hc)
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hW hMW pk.c1 pk.c2 pk.c3 pk.c4 hw
    (fun τ ρ f => by
      by_cases hv : τ < z.nT ∧ ρ < off (τ + 1) - off τ ∧ f < z.nI
      · exact hRv1 τ hv.1 ρ hv.2.1 f hv.2.2
      · have : sr2lnkrtTuChB7RvC Λ FV FT Tab Meta (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          ks dg (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv)
          (sr2lnkrtTuChB8Cl z.nT bv) wd c2 off z.nT z.nI τ ρ f = 0 := by
          unfold sr2lnkrtTuChB7RvC; rw [if_neg hv]
        rw [this]; simpa using hW1) hW1


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: nested facts for the entry builder (`ModSr2LayNestedKindRamTuFn`)

Prefix `sr2lnkrtTuFn`. Pure.

For the nested labelling `sr2lnktLab`:
* **`sr2lnkrtTuFn_dep`**: two edges with the same tuple index and donor have the same child row
  and child name (they depend on the tuple `(b, λ, κ)` and the donor only);
* **`sr2lnkrtTuFn_X`**: the listing hypotheses `Sr2lnkrtTuFeX` from a duplicate-free listing;
* `sr2lnkrtTuFn_nLab_le`: `nLab τ ≤ max nInd 1`; `sr2lnkrtTuFn_un`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)





theorem sr2lnkrtTuFn_nLab_le (τ : ℕ) :
    (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nLab τ ≤ max Y.nInd 1 := by
  simp only [sr2lnktLab]
  split_ifs <;> omega


end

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
# Shared-rows 2.8532298: kind RAM library, tuple core part 1: records and sort
(`ModSr2LayKindRamLibTupsC1`)

Prefix `sr2lkrt`. The tuple core `sr2lkrtCoreBody` (ModSr2LayKindRamLibTupsCore) has args
`[nE, EDG, LOFF, LVAL, numJ, PH, W, REC, nS, nP, nT, TT, TUP, nI, sT, sEO, sEI, sED]`
(`sr2lkrtCA`). Part 1 (`sr2lkrtC1`): the records of all edges (`sr2lkrtRecsBody`) into local
`18 = m`, the scratch `19 = WS = REC + 8m`, and the sort. **`sr2lkrtC1_ends`**: afterwards the
records at `REC` are `(PL.map Rw).flatten` for the sorted pair list `PL = sr2lkrtPL … (sr2lkrtQ …)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The core's arguments. -/
def sr2lkrtCA (nE EDG LOFF LVAL numJ PH W REC nS nP nT TT TUP nI sT sEO sEI sED : ℕ) : List ℤ :=
  [nE, EDG, LOFF, LVAL, numJ, PH, W, REC, nS, nP, nT, TT, TUP, nI, sT, sEO, sEI, sED].map
    fun x : ℕ => (x : ℤ)

/-- Part 1: records, then the sort. -/
def sr2lkrtC1 (iRecs iSort : ℕ) : Stmt :=
  .call iRecs [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 18 ;;
  .set 19 (v 7 +' k 8 *' v 18) ;;
  .call iSort [v 18, k 8, v 7, v 19] 29

/-- Time of part 1 for `nE` edges and `m` records. -/
def sr2lkrtC1T (nE m : ℕ) : ℕ :=
  sr2lkrtRecsT nE m + 500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1)) + 40

variable {numR numI numJ w nP : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Part 1: the sorted records.** -/
theorem sr2lkrtC1_ends {lim : Limits} {P : Program} {d iRecs iE iSort : ℕ}
    (hR : P[iRecs]? = some (sr2lkrtRecsBody iE)) (hE : P[iE]? = some sr2lkrtEdgeBody)
    (hS : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody) (hstd : Std lim)
    (hd : d + 3 < lim.depth)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP))
    {EDG PH REC nS nP' nT TT TUP nI sT sEO sEI sED : ℕ} {loc : ℕ → ℤ}
    (hloc : ∀ i < 18, loc i = (sr2lkrtCA lst.length EDG csr.L_OFF csr.L_VAL numJ PH (2 ^ w) REC nS
      nP' nT TT TUP nI sT sEO sEI sED).getD i 0)
    (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hEDG : EDG + 9 * lst.length ≤ REC)
    (hed : ∀ q < lst.length, ∀ f < 9, μ (EDG + 9 * q + f) = (sr2lkrtEd π F lab lst q f : ℤ) ∧
      (sr2lkrtEd π F lab lst q f : ℤ) ≤ lim.word)
    (hinst : csr.L_OFF + numR * numJ < REC ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ REC)
    (hph : ∀ (v : Fin numR) (a : Fin nP), μ (PH + (F.cls (v, a)).val) =
      ((ξ (F.cls (v, a)).val).val : ℤ) ∧ PH + (F.cls (v, a)).val < REC)
    (hsp : REC + 16 * (sr2lkrtQ csr lst).length ≤ lim.space) :
    Ends lim P d (sr2lkrtC1 iRecs iSort) ⟨loc, μ⟩
      (sr2lkrtC1T lst.length (sr2lkrtQ csr lst).length) fun σ =>
      ∃ μ2 : ℕ → ℤ, σ.mem = μ2 ∧ (∀ i < 18, σ.loc i = loc i) ∧
        σ.loc 18 = ((sr2lkrtQ csr lst).length : ℤ) ∧
        σ.loc 19 = ((REC + 8 * (sr2lkrtQ csr lst).length : ℕ) : ℤ) ∧
        Seg μ2 REC ((sr2lkrtPL π F ξ lab (sr2lkrtQ csr lst)).map (sr2lkrtRwP π F ξ lab)).flatten ∧
        ∀ x, x < REC ∨ REC + 16 * (sr2lkrtQ csr lst).length ≤ x → μ2 x = μ x := by
  have hsw := hstd.space_le
  set Q := sr2lkrtQ csr lst with hQ
  set m := Q.length with hm
  set nE := lst.length with hnE
  set lo : ℕ → ℕ := fun q => if h : q < lst.length then sr2lkrtLo csr lst[q] else 0 with hlo
  set hi : ℕ → ℕ := fun q => if h : q < lst.length then sr2lkrtHi csr lst[q] else 0 with hhi
  have hSm : sr2lkrtS (fun q => hi q - lo q) nE = m := by
    rw [← sr2lkrt_recList_len nE (sr2lkrtEd π F lab lst) lo hi (fun p => μ (csr.L_VAL + p))
      (fun c => ((ξ c).val : ℤ)) ((2 ^ w : ℕ) : ℤ), hm, hQ, hnE, hlo, hhi,
      sr2lkrt_recList_eq csr hLR π F ξ lab lst, List.length_map]
  have hW0 : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  have e : ∀ i < 18, loc i = _ := hloc
  have e0 : loc 0 = (nE : ℤ) := by simpa [sr2lkrtCA] using e 0 (by norm_num)
  have e1 : loc 1 = (EDG : ℤ) := by simpa [sr2lkrtCA] using e 1 (by norm_num)
  have e2 : loc 2 = (csr.L_OFF : ℤ) := by simpa [sr2lkrtCA] using e 2 (by norm_num)
  have e3 : loc 3 = (csr.L_VAL : ℤ) := by simpa [sr2lkrtCA] using e 3 (by norm_num)
  have e4 : loc 4 = (numJ : ℤ) := by simpa [sr2lkrtCA] using e 4 (by norm_num)
  have e5 : loc 5 = (PH : ℤ) := by simpa [sr2lkrtCA] using e 5 (by norm_num)
  have e6 : loc 6 = ((2 ^ w : ℕ) : ℤ) := by simpa [sr2lkrtCA] using e 6 (by norm_num)
  have e7 : loc 7 = (REC : ℤ) := by simpa [sr2lkrtCA] using e 7 (by norm_num)
  -- the records
  have hed' : ∀ q (hq : q < nE), sr2lkrtEd π F lab lst q 0 = lst[q].1.val ∧
      sr2lkrtEd π F lab lst q 1 = lst[q].2.1.val := by
    intro q hq
    have hq' : q < lst.length := hq
    simp [sr2lkrtEd, hq', sr2lkrtEw]
  have hL : ∀ q < nE, μ (csr.L_OFF + sr2lkrtEd π F lab lst q 0 * numJ +
        sr2lkrtEd π F lab lst q 1) = (lo q : ℤ) ∧
      μ (csr.L_OFF + sr2lkrtEd π F lab lst q 0 * numJ + sr2lkrtEd π F lab lst q 1 + 1) =
        (hi q : ℤ) ∧ lo q ≤ hi q ∧
      csr.L_OFF + sr2lkrtEd π F lab lst q 0 * numJ + sr2lkrtEd π F lab lst q 1 + 1 < REC ∧
      csr.L_VAL + hi q ≤ REC := by
    intro q hq
    obtain ⟨a0, a1⟩ := hed' q hq
    rw [a0, a1]
    have hlt : lst[q].1.val * numJ + lst[q].2.1.val < numR * numJ := by
      have : (lst[q].1.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ lst[q].1.isLt
      have := lst[q].2.1.isLt
      rw [add_mul] at *; omega
    obtain ⟨s1, s2⟩ := sr2lkrt_slice_le csr lst[q]
    have hq' : q < lst.length := hq
    simp only [hlo, hhi, hq', ↓reduceDIte, sr2lkrtLo, sr2lkrtHi] at s1 s2 ⊢
    refine ⟨by rw [add_assoc]; exact csr.hlOff_mem _ hlt.le, by
      rw [add_assoc, add_assoc]; exact csr.hlOff_mem _ hlt, s1, by omega, by omega⟩
  have hlv : ∀ q < nE, ∀ c < hi q - lo q, μ (csr.L_VAL + lo q + c) = μ (csr.L_VAL + (lo q + c)) ∧
      0 ≤ μ (csr.L_VAL + (lo q + c)) ∧ μ (csr.L_VAL + (lo q + c)) < ((2 ^ w : ℕ) : ℤ) := by
    intro q hq c hc
    obtain ⟨s1, s2⟩ := sr2lkrt_slice_le csr lst[q]
    have hq' : q < lst.length := hq
    simp only [hlo, hhi, hq', ↓reduceDIte] at hc ⊢
    obtain ⟨a, b⟩ := hLR (sr2lkrtLo csr lst[q] + c) (by omega)
    exact ⟨by rw [add_assoc], a, by push_cast; exact b⟩
  have hph' : ∀ q < nE, ∀ f ∈ [7, 8], μ (PH + sr2lkrtEd π F lab lst q f) =
      (((ξ (sr2lkrtEd π F lab lst q f)).val : ℕ) : ℤ) ∧
      0 ≤ (((ξ (sr2lkrtEd π F lab lst q f)).val : ℕ) : ℤ) ∧
      (((ξ (sr2lkrtEd π F lab lst q f)).val : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) ∧
      PH + sr2lkrtEd π F lab lst q f < REC := by
    intro q hq f hf
    have hq' : q < lst.length := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simp only [sr2lkrtEd, hq', ↓reduceDIte, sr2lkrtEw, List.getD_cons_succ, List.getD_cons_zero]
      obtain ⟨a, b⟩ := hph lst[q].1 (π lst[q].2.1)
      exact ⟨a, by positivity, sr2lkrt_val_lt _, b⟩
    · simp only [sr2lkrtEd, hq', ↓reduceDIte, sr2lkrtEw, List.getD_cons_succ, List.getD_cons_zero]
      obtain ⟨a, b⟩ := hph lst[q].2.2.1 lst[q].2.2.2
      exact ⟨a, by positivity, sr2lkrt_val_lt _, b⟩
  have hcall := sr2lkrtRecs_meets (lim := lim) (P := P) (d := d + 1) hR hE (by omega) (μ := μ)
    (nE := nE) (EDG := EDG) (LOFF := csr.L_OFF) (LVAL := csr.L_VAL) (numJ := numJ) (PH := PH)
    (REC := REC) (W := ((2 ^ w : ℕ) : ℤ)) (sr2lkrtEd π F lab lst) lo hi
    (fun p => μ (csr.L_VAL + p)) (fun c => ((ξ c).val : ℤ)) hW0 h2W hsw hEDG hed hL
    (fun q hq c hc => hlv q hq c hc) hph' (by rw [hSm]; omega)
  rw [hSm] at hcall
  refine Ends.callThen hcall (fun r μ1 ⟨hr, hrec, hfr⟩ => ?_) ?_ (by omega) ?_
  rotate_left
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp only [List.map_cons, List.map_nil, Expr.val, e0, e1, e2, e3, e4, e5, e6, e7]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, sr2lkrtC1T]
    omega
  subst hr
  have hseg : Seg μ1 REC (Q.map (sr2lkrtRwP π F ξ lab)).flatten := by
    rw [hQ, ← sr2lkrt_recList_eq csr hLR π F ξ lab lst]
    exact sr2lkrt_recs_seg hrec
  -- the scratch address
  set L1 := Function.update loc 18 (m : ℤ) with hL1
  have hms : ((m * 8 : ℕ) : ℤ) ≤ lim.word := by
    have : m * 8 ≤ lim.space := by omega
    have : ((m * 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have f7 : L1 7 = (REC : ℤ) := by rw [hL1, sr2lkrt_upd_ne (by omega)]; exact e7
  have f18 : L1 18 = (m : ℤ) := sr2lkrt_upd_eq rfl
  have k8 : ((8 : ℕ) : ℤ) ≤ lim.word := by have := hstd.const_le; push_cast; omega
  refine Ends.setValThen ((REC + 8 * m : ℕ) : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv f7)
    (sr2lkrt_gmul (z := ((8 * m : ℕ) : ℤ)) (sr2lkrt_gk k8) (sr2lkrt_gv f18) (by push_cast; ring)
      (ab _ (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC1T]; omega)
  set L2 := Function.update L1 19 ((REC + 8 * m : ℕ) : ℤ) with hL2
  have hsort := sr2lkrtSort_meets (lim := lim) (P := P) (d := d + 1) hS hstd (m := m) (a := REC)
    (ws := REC + 8 * m) (rows := Q.map (sr2lkrtRwP π F ξ lab)) (μ := μ1) (by simp [hm])
    (fun r hr => by
      simp only [List.mem_map] at hr
      obtain ⟨q, -, rfl⟩ := hr; rfl) hseg (by omega) (by omega) hms
  refine Ends.callLast hsort (fun r μ2 ⟨hfr2, hseg2⟩ => ?_) ?_ (by omega) ?_
  rotate_left
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · trivial
      · exact k8
      · trivial
      · trivial
    · simp only [List.map_cons, List.map_nil, Expr.val, hL2, hL1]
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq, e7, Nat.cast_ofNat]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, sr2lkrtC1T]
    omega
  refine ⟨μ2, rfl, fun i hi => ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hL2, hL1]
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq, hL2, hL1]
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq, hL2, hL1]
  · rw [← sr2lkrt_sorted_eq]; exact hseg2
  · rw [hfr2 x (by omega) (by omega)]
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
# Shared-rows 2.8532298: kind RAM library, one written tuple is in memory
(`ModSr2LayKindRamLibTupsTa`)

Prefix `sr2lkrt`. **`sr2lkrt_tupAt_of_tp`**: the data part `Sr2lkrtTpDat` (`sr2lkrt_dat_of_out`) of the output
`Sr2lkrtTpOut` of `sr2lkrtTp_meets`
gives `Sr2TupAt` for the tuple `τ` of `sr2lvtTups`, through `sr2lkrt_tupAt`. Here `vf`, `jf` and
`eo` are `vOf τ`, `jOf τ` and the `E_OFF` words of the instance CSR. The sources are the
instance CSR (`T`, `E_I`, `E_D`), and the global data is `Sr2lkrtGlob`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrt_eOff_le {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {a b : ℕ} (h : a ≤ b) (hb : b ≤ numR) : csr.eOff a ≤ csr.eOff b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact le_trans (ih (by omega) (by omega)) (csr.heOff_mono b (by omega))
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

/-- The data part of `Sr2lkrtTpOut` (everything but the frame). -/
def Sr2lkrtTpDat (μ μ' : ℕ → ℤ) (FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG : ℕ)
    (vf jf eo : ℕ → ℕ) : Prop :=
  let rl := sr2lkrtTrl vf eo
  let tot := sr2lkrtPre rl cR
  let EO := FREE + nI * cJ + 2 * cR
  let EI := EO + cR + 1 + tot
  let ED := EI + tot
  let EP := ED + tot
  let ID := EP + 2 * tot
  let LO := ID + tot + 1
  (∀ i < nI, ∀ j < cJ, μ' (FREE + i * cJ + j) = μ (sT + (i * nJ + jf j))) ∧
  (∀ ρ ≤ cR, μ' (EO + ρ) = (sr2lkrtPre rl ρ : ℤ)) ∧
  (∀ ρ < cR, ∀ c < rl ρ, μ' (EI + (sr2lkrtPre rl ρ + c)) = μ (sEI + (eo (vf ρ) + c)) ∧
    μ' (ED + (sr2lkrtPre rl ρ + c)) = μ (sED + (eo (vf ρ) + c)) ∧
    μ' (EP + 2 * (sr2lkrtPre rl ρ + c)) = ((eo (vf ρ) + c : ℕ) : ℤ) ∧
    μ' (EP + 2 * (sr2lkrtPre rl ρ + c) + 1) = 0) ∧
  (∀ p ≤ tot, μ' (ID + p) = (p : ℤ)) ∧
  (∀ idx ≤ cR * cJ, μ' (LO + idx) = μ (LOFFG + SBT + idx) - μ (LOFFG + SBT)) ∧
  (μ' H = POP ∧ μ' (H + 1) = cR ∧ μ' (H + 2) = nI ∧ μ' (H + 3) = cJ ∧ μ' (H + 4) = FREE ∧
    μ' (H + 5) = EO ∧ μ' (H + 6) = EI ∧ μ' (H + 7) = ED ∧ μ' (H + 8) = LO ∧
    μ' (H + 9) = KEYS + μ (LOFFG + SBT) ∧ μ' (H + 10) = ID ∧ μ' (H + 11) = EP ∧
    μ' (H + 12) = GOFF + μ (LOFFG + SBT) ∧ μ' (H + 13) = LPG ∧ μ' (H + 14) = SIG ∧
    μ' (H + 15) = NSIG)

theorem sr2lkrt_dat_of_out {μ μ' : ℕ → ℤ}
    {FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG : ℕ} {vf jf eo : ℕ → ℕ}
    (h : Sr2lkrtTpOut μ μ' FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo) :
    Sr2lkrtTpDat μ μ' FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **A written tuple is in memory.** -/
theorem sr2lkrt_tupAt_of_tp {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
    {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))} {μ μ' μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {τ : ℕ}
    {FREE H SIG sT sEI sED LOFFG KEYS GOFF LPG APL : ℕ}
    (hout : Sr2lkrtTpDat μ μ' FREE H numI (lab.cR τ) (lab.cJ τ) numJ (lab.pop τ) SIG
      (lab.sig τ).length (sr2lkrtSB lab τ) sT sEI sED LOFFG KEYS GOFF LPG
      (fun ρ => (lab.vOf τ ρ).val) (fun j => (lab.jOf τ j).val) csr.eOff)
    (hsT : ∀ (i : Fin numI) (j : Fin numJ), μ (sT + (i.val * numJ + j.val)) = ((inst.T i j).val : ℤ))
    (hsE : ∀ q < csr.eOff numR, μ (sEI + q) = ((csr.eI q).val : ℤ) ∧
      μ (sED + q) = ((csr.eD q).val : ℤ))
    (glob : Sr2lkrtGlob inst π F ξ lab PL μ' KEYS GOFF LPG APL LOFFG)
    (hτ : sr2lkrtSB lab (τ + 1) ≤ sr2lkrtSB lab lab.nT)
    (hloff : ∀ s ≤ sr2lkrtSB lab lab.nT, μ (LOFFG + s) = μ' (LOFFG + s))
    (hGend : μ' (GOFF + (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card) = (PL.length : ℤ))
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab)
    (hSIG : ∀ q (hq : q < (lab.sig τ).length), μ' (SIG + q) = ((lab.sig τ)[q] : ℤ)) :
    Sr2TupAt μ' H (sr2lvtTup inst π F (Sr2lcRd.ofCsr csr) ξ lab τ) := by
  have hrl : sr2lkrtTrl (fun ρ => (lab.vOf τ ρ).val) csr.eOff = sr2lkrtRl csr lab τ := rfl
  simp only [Sr2lkrtTpDat, hrl] at hout
  obtain ⟨oT, oEO, oRow, oID, oLO, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15⟩⟩ := hout
  have hSB1 : sr2lkrtSB lab (τ + 1) = sr2lkrtSB lab τ + lab.cR τ * lab.cJ τ := sr2lkrtSB_succ lab τ
  have hcnt : ∀ s ≤ sr2lkrtSB lab lab.nT, μ (LOFFG + s) = (sr2lkrtCntS π F ξ lab PL s : ℤ) :=
    fun s hs => by rw [hloff s hs, glob.loffg s hs]; rfl
  have hb := hcnt (sr2lkrtSB lab τ) (by omega)
  set tot := sr2lkrtPre (sr2lkrtRl csr lab τ) (lab.cR τ) with htot
  set EO := FREE + numI * lab.cJ τ + 2 * lab.cR τ with hEO
  set EI := EO + lab.cR τ + 1 + tot with hEI
  refine sr2lkrt_tupAt glob hGend hlab hrp csr (τ := τ) (H := H) (T := FREE) (EO := EO) (EI := EI)
    (ED := EI + tot) (EP := EI + tot + tot) (ID := EI + tot + tot + 2 * tot)
    (LO := EI + tot + tot + 2 * tot + tot + 1) (SIG := SIG)
    ⟨oEO, fun ρ hρ c hc => ?_, oID⟩ (fun i j' => ?_) (fun idx hidx => ?_) hSIG ?_
  · obtain ⟨a, b, c', d⟩ := oRow ρ hρ c hc
    have hv := (lab.vOf τ ρ).isLt
    have hq : csr.eOff (lab.vOf τ ρ).val + c < csr.eOff numR := by
      have := sr2lkrt_eOff_le csr (show (lab.vOf τ ρ).val + 1 ≤ numR by omega) le_rfl
      unfold sr2lkrtRl at hc; omega
    refine ⟨by rw [a]; exact (hsE _ hq).1, by rw [b]; exact (hsE _ hq).2, c', d⟩
  · rw [oT i.val i.isLt j'.val j'.isLt]
    exact hsT i (lab.jOf τ j'.val)
  · rw [oLO idx hidx, show LOFFG + sr2lkrtSB lab τ + idx = LOFFG + (sr2lkrtSB lab τ + idx) by ring,
      hcnt (sr2lkrtSB lab τ + idx) (by omega), hb]
    have := sr2lkrt_cntS_mono (π := π) (F := F) (ξ := ξ) (lab := lab) (PL := PL)
      (show sr2lkrtSB lab τ ≤ sr2lkrtSB lab τ + idx by omega)
    push_cast [this]; ring
  · refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, ?_, h13, h14, h15⟩
    · rw [h9, hb]; push_cast; ring
    · rw [h12, hb]; push_cast; ring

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
# Shared-rows 2.8532298: kind RAM library, congruence facts for the tuple loop
(`ModSr2LayKindRamLibTupsLoopC`)

Prefix `sr2lkrt`. `Sr2lkrtSrcIn P …`: `P` holds at every source address that one tuple reads
(`VOF`, `JOF`, the `T` table, the instance `E_OFF/E_I/E_D` words of its rows, `LOFFG`).
* `sr2lkrt_tpIn_congr`: `Sr2lkrtTpIn` only reads the sources.
* `sr2lkrt_dat_src`: `Sr2lkrtTpDat μ μ'` only reads `μ` at the sources.
* `sr2lkrt_dat_congr`: `Sr2lkrtTpDat μ μ'` only reads `μ'` in `[FREE, END) ∪ [H, H + 16)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `P` at every source address of one tuple. -/
def Sr2lkrtSrcIn (P : ℕ → Prop) (nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG : ℕ)
    (vf eo : ℕ → ℕ) : Prop :=
  (∀ ρ < cR, P (VOF + ρ) ∧ P (sEO + vf ρ) ∧ P (sEO + 1 + vf ρ) ∧
    ∀ q < eo (vf ρ + 1), P (sEI + q) ∧ P (sED + q)) ∧
  (∀ j < cJ, P (JOF + j)) ∧ (∀ q < nI * nJ, P (sT + q)) ∧ (∀ idx ≤ cR * cJ, P (LOFFG + SBT + idx))

theorem sr2lkrt_srcIn_mono {P Q : ℕ → Prop} {nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG : ℕ}
    {vf eo : ℕ → ℕ} (h : Sr2lkrtSrcIn P nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG vf eo)
    (hPQ : ∀ x, P x → Q x) :
    Sr2lkrtSrcIn Q nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG vf eo := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun ρ hρ => ?_, fun j hj => hPQ _ (h2 j hj), fun q hq => hPQ _ (h3 q hq),
    fun i hi => hPQ _ (h4 i hi)⟩
  obtain ⟨a, b, c, d⟩ := h1 ρ hρ
  exact ⟨hPQ _ a, hPQ _ b, hPQ _ c, fun q hq => ⟨hPQ _ (d q hq).1, hPQ _ (d q hq).2⟩⟩

theorem sr2lkrt_mul_lt {i n c j : ℕ} (hi : i < n) (hj : j < c) : i * c + j < n * c := by
  have : (i + 1) * c ≤ n * c := Nat.mul_le_mul_right _ hi
  rw [add_mul] at this; omega

theorem sr2lkrt_tpIn_congr {lim : Limits} {μ μ' : ℕ → ℤ}
    {FREE H nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG KEYS GOFF : ℕ} {vf jf eo : ℕ → ℕ}
    (h : Sr2lkrtTpIn lim μ FREE H nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG KEYS GOFF vf jf eo)
    (hs : Sr2lkrtSrcIn (fun x => μ' x = μ x) nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG vf eo) :
    Sr2lkrtTpIn lim μ' FREE H nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG KEYS GOFF vf jf eo := by
  obtain ⟨lay, sw, nw, rows, cols, tv, lof, base, seo⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := hs
  refine ⟨lay, sw, nw, fun ρ hρ => ?_, fun j hj => ?_, fun q hq => ?_, fun i hi => ?_, ?_, seo⟩
  · obtain ⟨a, b, c, d, e, f, g, hh, k⟩ := rows ρ hρ
    obtain ⟨t1, t2, t3, t4⟩ := s1 ρ hρ
    refine ⟨by rw [t1, a], by rw [t2, b], by rw [t3, c], d, e, f, g, hh, fun q hq => ?_⟩
    rw [(t4 q hq).1, (t4 q hq).2]; exact k q hq
  · rw [s2 j hj]; exact cols j hj
  · rw [s3 q hq]; exact tv q hq
  · rw [s4 i hi]; exact lof i hi
  · have := s4 0 (Nat.zero_le _); rw [add_zero] at this; rw [this]; exact base

theorem sr2lkrt_dat_src {μ μ0 μ' : ℕ → ℤ}
    {FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEO sEI sED LOFFG KEYS GOFF LPG VOF JOF : ℕ}
    {vf jf eo : ℕ → ℕ}
    (h : Sr2lkrtTpDat μ μ' FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo)
    (hs : Sr2lkrtSrcIn (fun x => μ x = μ0 x) nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG vf eo)
    (hjf : ∀ j < cJ, jf j < nJ) :
    Sr2lkrtTpDat μ0 μ' FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo := by
  obtain ⟨s1, -, s3, s4⟩ := hs
  have l0 := s4 0 (Nat.zero_le _); rw [add_zero] at l0
  simp only [Sr2lkrtTpDat] at h ⊢
  obtain ⟨a, b, c, d, e, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩⟩ := h
  refine ⟨fun i hi j hj => ?_, b, fun ρ hρ q hq => ?_, d, fun idx hidx => ?_,
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, by rw [f9, l0], f10, f11, by rw [f12, l0], f13, f14,
      f15⟩⟩
  · rw [a i hi j hj, s3 _ (sr2lkrt_mul_lt hi (hjf j hj))]
  · have hq' : eo (vf ρ) + q < eo (vf ρ + 1) := by unfold sr2lkrtTrl at hq; omega
    obtain ⟨c1, c2, c3, c4⟩ := c ρ hρ q hq
    exact ⟨by rw [c1, ((s1 ρ hρ).2.2.2 _ hq').1], by rw [c2, ((s1 ρ hρ).2.2.2 _ hq').2], c3, c4⟩
  · rw [e idx hidx, s4 idx hidx, l0]

theorem sr2lkrt_dat_congr {μ μ1 μ2 : ℕ → ℤ}
    {FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG : ℕ} {vf jf eo : ℕ → ℕ}
    (h : Sr2lkrtTpDat μ μ1 FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo)
    (hA : ∀ x, FREE ≤ x → x < sr2lkrtTpEnd FREE nI cR cJ (sr2lkrtPre (sr2lkrtTrl vf eo) cR) →
      μ2 x = μ1 x)
    (hH : ∀ x, H ≤ x → x < H + 16 → μ2 x = μ1 x) :
    Sr2lkrtTpDat μ μ2 FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
      vf jf eo := by
  unfold sr2lkrtTpEnd at hA
  simp only [Sr2lkrtTpDat] at h ⊢
  obtain ⟨a, b, c, d, e, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩⟩ := h
  have hpre : ∀ ρ < cR, ∀ q < sr2lkrtTrl vf eo ρ,
      sr2lkrtPre (sr2lkrtTrl vf eo) ρ + q < sr2lkrtPre (sr2lkrtTrl vf eo) cR := fun ρ hρ q hq => by
    have := sr2lkrtPre_mono (sr2lkrtTrl vf eo) (show ρ + 1 ≤ cR by omega)
    rw [sr2lkrtPre_succ] at this; omega
  refine ⟨fun i hi j hj => ?_, fun ρ hρ => ?_, fun ρ hρ q hq => ?_, fun p hp => ?_,
    fun idx hidx => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := sr2lkrt_mul_lt hi hj
    rw [hA _ (by omega) (by omega)]; exact a i hi j hj
  · rw [hA _ (by omega) (by omega)]; exact b ρ hρ
  · have := hpre ρ hρ q hq
    obtain ⟨c1, c2, c3, c4⟩ := c ρ hρ q hq
    exact ⟨by rw [hA _ (by omega) (by omega)]; exact c1, by rw [hA _ (by omega) (by omega)]; exact c2,
      by rw [hA _ (by omega) (by omega)]; exact c3, by rw [hA _ (by omega) (by omega)]; exact c4⟩
  · rw [hA _ (by omega) (by omega)]; exact d p hp
  · rw [hA _ (by omega) (by omega)]; exact e idx hidx
  all_goals (rw [hH _ (by omega) (by omega)]; assumption)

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
# Shared-rows 2.8532298: kind RAM library, the loop over tuples (`ModSr2LayKindRamLibTupsLoop`)

Prefix `sr2lkrt`. `sr2lkrtTlBody iTp`, args `[nT, TT, TUP, FREE0, nI, nJ, sT, sEO, sEI, sED,
LOFFG, KEYS, GOFF, LPG]`: for `τ < nT` it calls the one-tuple procedure `sr2lkrtTpBody`
(ModSr2LayKindRamLibTupsTp) with header `H τ = TUP + 1 + 16 τ`, the per-tuple words
`(pop, cR, cJ, VOF, JOF, SIG, nSig, SB)` of the tuple table at `TT + 8 τ`, and the free pointer
`sr2lkrtFr … τ` (threaded through local `15`); then `TUP[0] := nT`; returns `sr2lkrtFr … nT`.
**`sr2lkrtTl_meets`**: the data part `Sr2lkrtTpDat` of every tuple, read from the memory at the
start (`μ`), holds at the end.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[nT, TT, TUP, FREE0, nI, nJ, sT, sEO, sEI, sED, LOFFG, KEYS, GOFF, LPG]`; locals
`14 τ, 15 FREE, 16` the table row. -/
def sr2lkrtTlBody (iTp : ℕ) : Stmt :=
  .set 15 (v 3) ;;
  Stmt.for 14 (v 0)
    (.set 16 (v 1 +' k 8 *' v 14) ;;
     .call iTp [v 15, v 2 +' k 1 +' k 16 *' v 14, v 4, M (v 16 +' k 1), M (v 16 +' k 2), v 5,
       M (v 16), M (v 16 +' k 3), M (v 16 +' k 4), M (v 16 +' k 5), M (v 16 +' k 6),
       M (v 16 +' k 7), v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13] 15) ;;
  .store (v 2) (v 0) ;;
  .set 0 (v 15)

def sr2lkrtTlA (nT TT TUP FREE0 nI nJ sT sEO sEI sED LOFFG KEYS GOFF LPG : ℕ) : List ℤ :=
  [nT, TT, TUP, FREE0, nI, nJ, sT, sEO, sEI, sED, LOFFG, KEYS, GOFF, LPG].map fun x : ℕ => (x : ℤ)

/-- The free pointer before tuple `τ`. -/
def sr2lkrtFr (F0 nI : ℕ) (cR cJ : ℕ → ℕ) (vf : ℕ → ℕ → ℕ) (eo : ℕ → ℕ) : ℕ → ℕ
  | 0 => F0
  | τ + 1 => sr2lkrtTpEnd (sr2lkrtFr F0 nI cR cJ vf eo τ) nI (cR τ) (cJ τ)
      (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ))

theorem sr2lkrtFr_succ (F0 nI : ℕ) (cR cJ : ℕ → ℕ) (vf : ℕ → ℕ → ℕ) (eo : ℕ → ℕ) (τ : ℕ) :
    sr2lkrtFr F0 nI cR cJ vf eo (τ + 1) = sr2lkrtTpEnd (sr2lkrtFr F0 nI cR cJ vf eo τ) nI (cR τ)
      (cJ τ) (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) := rfl

theorem sr2lkrtFr_mono (F0 nI : ℕ) (cR cJ : ℕ → ℕ) (vf : ℕ → ℕ → ℕ) (eo : ℕ → ℕ) {τ τ' : ℕ}
    (h : τ ≤ τ') : sr2lkrtFr F0 nI cR cJ vf eo τ ≤ sr2lkrtFr F0 nI cR cJ vf eo τ' := by
  induction τ' with
  | zero => obtain rfl : τ = 0 := by omega
            exact le_rfl
  | succ τ' ih =>
    rcases Nat.lt_or_ge τ (τ' + 1) with h' | h'
    · refine le_trans (ih (by omega)) ?_
      rw [sr2lkrtFr_succ]; unfold sr2lkrtTpEnd; omega
    · obtain rfl : τ = τ' + 1 := by omega
      exact le_rfl

/-- Time of the tuple loop. -/
def sr2lkrtTlT (nI : ℕ) (cR cJ : ℕ → ℕ) (vf : ℕ → ℕ → ℕ) (eo : ℕ → ℕ) (nT : ℕ) : ℕ :=
  ∑ τ ∈ Finset.range nT,
    (sr2lkrtTpT nI (cR τ) (cJ τ) (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) + 120) + 30

set_option maxHeartbeats 8000000 in
/-- **The loop over tuples.** -/
theorem sr2lkrtTl_meets {lim : Limits} {P : Program} {p iTp d : ℕ} (q : Sr2lkrtTpProcs)
    (hp : P[p]? = some (sr2lkrtTlBody iTp)) (hTp : P[iTp]? = some (sr2lkrtTpBody q))
    (hTcp : P[q.tcp]? = some (sr2lkrtTcpBody q.gat))
    (hG : P[q.gat]? = some sr2lkrtGatherBody) (hPsd : P[q.psd]? = some sr2lkrtPsdBody)
    (hOp : P[q.op]? = some (sr2lkrtOpBody q.fill)) (hSp : P[q.sp]? = some sr2lkrtSpBody)
    (hF : P[q.fill]? = some sr2lkrtFillBody) (hSh : P[q.sh]? = some sr2lkrtShiftBody)
    (hd : d + 3 < lim.depth) {μ : ℕ → ℤ}
    {nT TT TUP FREE0 nI nJ sT sEO sEI sED LOFFG KEYS GOFF LPG : ℕ}
    (pop cR cJ VOF JOF SIG NSIG SBT : ℕ → ℕ) (vf jf : ℕ → ℕ → ℕ) (eo : ℕ → ℕ)
    (hlay : TUP + 1 + 16 * nT ≤ TT ∧ TT + 8 * nT ≤ FREE0) (hFs : FREE0 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (htab : ∀ τ < nT, μ (TT + 8 * τ) = pop τ ∧ μ (TT + 8 * τ + 1) = cR τ ∧
      μ (TT + 8 * τ + 2) = cJ τ ∧ μ (TT + 8 * τ + 3) = VOF τ ∧ μ (TT + 8 * τ + 4) = JOF τ ∧
      μ (TT + 8 * τ + 5) = SIG τ ∧ μ (TT + 8 * τ + 6) = NSIG τ ∧ μ (TT + 8 * τ + 7) = SBT τ)
    (hin : ∀ τ < nT, Sr2lkrtTpIn lim μ (sr2lkrtFr FREE0 nI cR cJ vf eo τ) (TUP + 1 + 16 * τ) nI
      (cR τ) (cJ τ) nJ (VOF τ) (JOF τ) (SBT τ) sT sEO sEI sED LOFFG KEYS GOFF (vf τ) (jf τ) eo)
    (hsrc : ∀ τ < nT, Sr2lkrtSrcIn (fun x => x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * nT ≤ x))
      nI (cR τ) (cJ τ) nJ (VOF τ) (JOF τ) (SBT τ) sT sEO sEI sED LOFFG (vf τ) eo) :
    Meets lim P p d (sr2lkrtTlA nT TT TUP FREE0 nI nJ sT sEO sEI sED LOFFG KEYS GOFF LPG) μ
      (sr2lkrtTlT nI cR cJ vf eo nT) fun r μ' =>
      r = (sr2lkrtFr FREE0 nI cR cJ vf eo nT : ℤ) ∧ μ' TUP = (nT : ℤ) ∧
      (∀ τ < nT, Sr2lkrtTpDat μ μ' (sr2lkrtFr FREE0 nI cR cJ vf eo τ) (TUP + 1 + 16 * τ) nI
        (cR τ) (cJ τ) nJ (pop τ) (SIG τ) (NSIG τ) (SBT τ) sT sEI sED LOFFG KEYS GOFF LPG (vf τ)
        (jf τ) eo) ∧
      ∀ x, (x < FREE0 ∧ (x < TUP ∨ TUP + 1 + 16 * nT ≤ x)) ∨
        sr2lkrtFr FREE0 nI cR cJ vf eo nT ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtTlBody
  set Fr := sr2lkrtFr FREE0 nI cR cJ vf eo with hFr
  set A := sr2lkrtTlA nT TT TUP FREE0 nI nJ sT sEO sEI sED LOFFG KEYS GOFF LPG with hA
  obtain ⟨hl1, hl2⟩ := hlay
  have hF0 : ∀ τ, FREE0 ≤ Fr τ := fun τ => sr2lkrtFr_mono FREE0 nI cR cJ vf eo (Nat.zero_le τ)
  have hFm : ∀ τ τ', τ ≤ τ' → Fr τ ≤ Fr τ' := fun _ _ h => sr2lkrtFr_mono FREE0 nI cR cJ vf eo h
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  let I : ℕ → State → Prop := fun τ σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 14, loc i = A.getD i 0) ∧ loc 15 = (Fr τ : ℤ) ∧
    (∀ τ' < τ, Sr2lkrtTpDat μ μc (Fr τ') (TUP + 1 + 16 * τ') nI (cR τ') (cJ τ') nJ (pop τ')
      (SIG τ') (NSIG τ') (SBT τ') sT sEI sED LOFFG KEYS GOFF LPG (vf τ') (jf τ') eo) ∧
    (∀ x, (x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * τ ≤ x)) ∨ Fr τ ≤ x → μc x = μ x)
  have hA0 : ∀ i < 14, frame A i = A.getD i 0 := fun i _ => rfl
  refine Ends.setThen ?_ (by simp [Expr.Safe]) (by simp [Expr.cost, sr2lkrtTlT])
  refine Ends.next (∑ τ ∈ Finset.range nT,
      (sr2lkrtTpT nI (cR τ) (cJ τ) (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) + 120) + 10)
    (Ends.forVar I nT (fun τ => sr2lkrtTpT nI (cR τ) (cJ τ)
      (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) + 100) ?start ?round ?done ?bound
      (by have := ab nT (by omega); rw [abs_le] at this; exact this.2) (by
        simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul]; omega))
    (by simp only [sr2lkrtTlT, Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, ?_, fun τ' hτ' => absurd hτ' (by omega), fun _ _ => rfl⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]; rfl
    · simp only [Function.update_apply, if_neg (show (15 : ℕ) ≠ 14 by omega), if_true]
      simp [Expr.val, frame, hA, sr2lkrtTlA, hFr, sr2lkrtFr]
  case bound =>
    rintro τ σ hτ - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num)
    simp only [hA, sr2lkrtTlA] at h0
    exact ⟨trivial, by simpa [Expr.val] using h0⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, h15, hdat, hfr⟩
    have e0 : loc 0 = (nT : ℤ) := by simpa [hA, sr2lkrtTlA] using hl 0 (by norm_num)
    have e2 : loc 2 = (TUP : ℤ) := by simpa [hA, sr2lkrtTlA] using hl 2 (by norm_num)
    have hTUPs : TUP < lim.space := by omega
    refine Ends.storeThen ?_ ⟨trivial, trivial, ?_⟩ (by simp only [Expr.cost, sr2lkrtTlT]; omega)
    swap
    · simp only [Expr.val, e2, Limits.Addr]; constructor <;> push_cast <;> omega
    refine Ends.setLast ?_ trivial (by simp only [Expr.cost, sr2lkrtTlT]; omega)
    simp only [Expr.val, e0, e2, Int.toNat_natCast]
    refine ⟨by simp [h15], by simp, fun τ hτ => ?_, fun x hx => ?_⟩
    · refine sr2lkrt_dat_congr (hdat τ hτ) (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
      · have := hF0 τ
        simp only [Function.update_apply]; rw [if_neg (by omega)]
      · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · have := hF0 nT
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact hfr x (by omega)
  case round =>
    rintro τ σ hτ hτ14 ⟨loc, μc, rfl, hl, h15, hdat, hfr⟩
    replace hτ14 : loc 14 = τ := hτ14
    have e : ∀ i < 14, loc i = A.getD i 0 := hl
    have e1 : loc 1 = (TT : ℤ) := by simpa [hA, sr2lkrtTlA] using e 1 (by norm_num)
    have e2 : loc 2 = (TUP : ℤ) := by simpa [hA, sr2lkrtTlA] using e 2 (by norm_num)
    have e4 : loc 4 = (nI : ℤ) := by simpa [hA, sr2lkrtTlA] using e 4 (by norm_num)
    have e5 : loc 5 = (nJ : ℤ) := by simpa [hA, sr2lkrtTlA] using e 5 (by norm_num)
    have e6 : loc 6 = (sT : ℤ) := by simpa [hA, sr2lkrtTlA] using e 6 (by norm_num)
    have e7 : loc 7 = (sEO : ℤ) := by simpa [hA, sr2lkrtTlA] using e 7 (by norm_num)
    have e8 : loc 8 = (sEI : ℤ) := by simpa [hA, sr2lkrtTlA] using e 8 (by norm_num)
    have e9 : loc 9 = (sED : ℤ) := by simpa [hA, sr2lkrtTlA] using e 9 (by norm_num)
    have e10 : loc 10 = (LOFFG : ℤ) := by simpa [hA, sr2lkrtTlA] using e 10 (by norm_num)
    have e11 : loc 11 = (KEYS : ℤ) := by simpa [hA, sr2lkrtTlA] using e 11 (by norm_num)
    have e12 : loc 12 = (GOFF : ℤ) := by simpa [hA, sr2lkrtTlA] using e 12 (by norm_num)
    have e13 : loc 13 = (LPG : ℤ) := by simpa [hA, sr2lkrtTlA] using e 13 (by norm_num)
    have hTTs : TT + 8 * τ + 8 ≤ lim.space := by omega
    have kw : ∀ c : ℕ, c ≤ 16 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
      have : 16 ≤ lim.space := by omega
      push_cast; omega
    -- the table row
    refine Ends.setValThen ((TT + 8 * τ : ℕ) : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv e1)
      (sr2lkrt_gmul (z := ((8 * τ : ℕ) : ℤ)) (sr2lkrt_gk (kw 8 (by omega))) (sr2lkrt_gv hτ14)
        (by push_cast; ring) (ab _ (by omega))) (by push_cast; ring) (ab _ (by omega)))
      (by simp only [Expr.cost]; omega)
    set L1 := Function.update loc 16 ((TT + 8 * τ : ℕ) : ℤ) with hL1
    have g : ∀ i, i < 16 → L1 i = loc i := fun i hi => sr2lkrt_upd_ne (by omega)
    have g16 : L1 16 = ((TT + 8 * τ : ℕ) : ℤ) := sr2lkrt_upd_eq rfl
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := htab τ hτ
    have mt : ∀ f < 8, μc (TT + 8 * τ + f) = μ (TT + 8 * τ + f) := fun f hf =>
      hfr _ (Or.inl ⟨by omega, Or.inr (by omega)⟩)
    have gm : ∀ f < 8, ∀ z : ℤ, μ (TT + 8 * τ + f) = z →
        (M (v 16 +' k f)).Gives lim ⟨L1, μc⟩ z := fun f hf z hz =>
      sr2lkrt_gM (b := TT + 8 * τ + f) (sr2lkrt_gadd (sr2lkrt_gv g16) (sr2lkrt_gk (kw f (by omega)))
        (by push_cast; ring) (ab _ (by omega))) (by omega) (by show μc _ = _; rw [mt f hf, hz])
    have gm0 : (M (v 16)).Gives lim ⟨L1, μc⟩ (pop τ : ℤ) :=
      sr2lkrt_gM (b := TT + 8 * τ) (sr2lkrt_gv g16) (by omega)
        (by show μc _ = _; rw [show TT + 8 * τ = TT + 8 * τ + 0 by rfl, mt 0 (by omega)]; exact t0)
    -- the call
    have hsrcE : Sr2lkrtSrcIn (fun x => μc x = μ x) nI (cR τ) (cJ τ) nJ (VOF τ) (JOF τ) (SBT τ)
        sT sEO sEI sED LOFFG (vf τ) eo :=
      sr2lkrt_srcIn_mono (hsrc τ hτ) fun x ⟨h1, h2⟩ => hfr x (Or.inl ⟨h1, by omega⟩)
    have hinτ := sr2lkrt_tpIn_congr (hin τ hτ) hsrcE
    have hjf : ∀ j < cJ τ, jf τ j < nJ := fun j hj => (hinτ.cols j hj).2
    have hcall := sr2lkrtTp_meets (d := d + 1) q hTp hTcp hG hPsd hOp hSp hF hSh (by omega)
      (POP := pop τ) (SIG := SIG τ) (NSIG := NSIG τ) (LPG := LPG) hinτ
    have hHs : TUP + 1 + 16 * τ + 16 ≤ lim.space := by omega
    refine Ends.callLast hcall (fun r μ' ⟨hr, hout⟩ => ?_) ?_ (by omega) ?_
    rotate_left
    · have l15 : L1 15 = (Fr τ : ℤ) := by rw [g 15 (by norm_num)]; exact h15
      have l14 : L1 14 = (τ : ℤ) := by rw [g 14 (by norm_num)]; exact hτ14
      have l2 : L1 2 = (TUP : ℤ) := by rw [g 2 (by norm_num)]; exact e2
      have l4 : L1 4 = (nI : ℤ) := by rw [g 4 (by norm_num)]; exact e4
      have l5 : L1 5 = (nJ : ℤ) := by rw [g 5 (by norm_num)]; exact e5
      have l6 : L1 6 = (sT : ℤ) := by rw [g 6 (by norm_num)]; exact e6
      have l7 : L1 7 = (sEO : ℤ) := by rw [g 7 (by norm_num)]; exact e7
      have l8 : L1 8 = (sEI : ℤ) := by rw [g 8 (by norm_num)]; exact e8
      have l9 : L1 9 = (sED : ℤ) := by rw [g 9 (by norm_num)]; exact e9
      have l10 : L1 10 = (LOFFG : ℤ) := by rw [g 10 (by norm_num)]; exact e10
      have l11 : L1 11 = (KEYS : ℤ) := by rw [g 11 (by norm_num)]; exact e11
      have l12 : L1 12 = (GOFF : ℤ) := by rw [g 12 (by norm_num)]; exact e12
      have l13 : L1 13 = (LPG : ℤ) := by rw [g 13 (by norm_num)]; exact e13
      have gH : (v 2 +' k 1 +' k 16 *' v 14).Gives lim ⟨L1, μc⟩ ((TUP + 1 + 16 * τ : ℕ) : ℤ) :=
        sr2lkrt_gadd (z := ((TUP + 1 + 16 * τ : ℕ) : ℤ))
          (sr2lkrt_gadd (z := ((TUP + 1 : ℕ) : ℤ)) (sr2lkrt_gv l2) (sr2lkrt_gk (kw 1 (by omega)))
            (by push_cast; ring) (ab (TUP + 1) (by omega)))
          (sr2lkrt_gmul (z := ((16 * τ : ℕ) : ℤ)) (sr2lkrt_gk (kw 16 (by omega)))
            (sr2lkrt_gv l14) (by push_cast; ring) (ab _ (by omega)))
          (by push_cast; ring) (ab _ (by omega))
      refine sr2lkrt_argsC (sr2lkrt_gv l15) ?_
      refine sr2lkrt_argsC gH ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l4) ?_
      refine sr2lkrt_argsC (gm 1 (by norm_num) _ t1) ?_
      refine sr2lkrt_argsC (gm 2 (by norm_num) _ t2) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l5) ?_
      refine sr2lkrt_argsC gm0 ?_
      refine sr2lkrt_argsC (gm 3 (by norm_num) _ t3) ?_
      refine sr2lkrt_argsC (gm 4 (by norm_num) _ t4) ?_
      refine sr2lkrt_argsC (gm 5 (by norm_num) _ t5) ?_
      refine sr2lkrt_argsC (gm 6 (by norm_num) _ t6) ?_
      refine sr2lkrt_argsC (gm 7 (by norm_num) _ t7) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l6) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l7) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l8) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l9) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l10) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l11) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l12) ?_
      refine sr2lkrt_argsC (sr2lkrt_gv l13) ?_
      exact sr2lkrt_argsN
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
    -- after the call
    have hsucc : Fr (τ + 1) = sr2lkrtTpEnd (Fr τ) nI (cR τ) (cJ τ)
        (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) := rfl
    have hfr' := hout.2.2.2.2.2.2
    have hend : sr2lkrtTpEnd (Fr τ) nI (cR τ) (cJ τ) (sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ)) =
        Fr τ + nI * cJ τ + 2 * cR τ + cR τ + 1 + sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ) +
          sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ) + sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ) +
          2 * sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ) +
          sr2lkrtPre (sr2lkrtTrl (vf τ) eo) (cR τ) + 1 + cR τ * cJ τ + 1 := by
      unfold sr2lkrtTpEnd; ring
    have hframe : ∀ x, (x < Fr τ ∧ (x < TUP + 1 + 16 * τ ∨ TUP + 1 + 16 * τ + 16 ≤ x)) ∨
        Fr (τ + 1) ≤ x → μ' x = μc x := by
      intro x hx
      refine hfr' x ?_
      rw [hsucc, hend] at hx; omega
    refine ⟨by simp [g 14 (by norm_num), hτ14], _, μ', rfl, fun i hi => ?_, ?_, fun τ' hτ' => ?_,
      fun x hx => ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), g i (by omega)]; exact e i hi
    · simp only [Function.update_apply, if_neg (show (15 : ℕ) ≠ 14 by omega), if_true, hr, hsucc]
    · rcases Nat.lt_or_ge τ' τ with h' | h'
      · refine sr2lkrt_dat_congr (hdat τ' h') (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
        · have h3 := hFm (τ' + 1) τ (by omega)
          have h4 : Fr (τ' + 1) = sr2lkrtTpEnd (Fr τ') nI (cR τ') (cJ τ')
              (sr2lkrtPre (sr2lkrtTrl (vf τ') eo) (cR τ')) := rfl
          have h5 := hF0 τ'
          exact hframe x (Or.inl ⟨by omega, Or.inr (by omega)⟩)
        · have := hF0 τ
          exact hframe x (Or.inl ⟨by omega, Or.inl (by omega)⟩)
      · obtain rfl : τ' = τ := by omega
        exact sr2lkrt_dat_src (sr2lkrt_dat_of_out hout) hsrcE hjf
    · rw [hframe x ?_]
      · exact hfr x (by omega)
      · rcases hx with ⟨h1, h2⟩ | h1
        · have := hF0 τ; exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr h1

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
# Shared-rows 2.8532298: kind RAM library, the written tuple system is in memory
(`ModSr2LayKindRamLibTupsMem`)

Prefix `sr2lkrt`. **`sr2lkrt_memLoc`**: after the tuple loop (`sr2lkrtTl_meets`, with the labels of
`lab` and the instance CSR as sources), the data of every tuple, the global data
(`Sr2lkrtGlob`), the end word `GOFF[|D|] = |PL|` and the `SIG` arrays give
`Sr2TupMemLoc μ' TUP TEND (sr2lvtTups …)`, provided all of them lie in `[TUP, TEND)`.
`sr2lkrt_glob_congr`: the global data only reads its arrays.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrt_D_card_le (z : ℕ → ℤ) (m : ℕ) : (sr2lkrtD z m).card ≤ m := by
  unfold sr2lkrtD
  exact le_trans card_image_le (by simp)

/-- The global data only reads its arrays. -/
theorem sr2lkrt_glob_congr {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
    {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))} {μ1 μ2 : ℕ → ℤ}
    {KEYS GOFF LPG APL LOFFG A B : ℕ}
    (h : Sr2lkrtGlob inst π F ξ lab PL μ1 KEYS GOFF LPG APL LOFFG)
    (hag : ∀ x, A ≤ x → x < B → μ2 x = μ1 x)
    (hb : A ≤ KEYS ∧ KEYS + PL.length ≤ B ∧ A ≤ GOFF ∧ GOFF + PL.length + 1 ≤ B ∧ A ≤ LPG ∧
      LPG + 4 * PL.length ≤ B ∧ A ≤ APL ∧ APL + nP ≤ B ∧ A ≤ LOFFG ∧
      LOFFG + sr2lkrtSB lab lab.nT + 1 ≤ B) :
    Sr2lkrtGlob inst π F ξ lab PL μ2 KEYS GOFF LPG APL LOFFG := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
  have hD := sr2lkrt_D_card_le (sr2lkrtZs π F ξ lab PL) PL.length
  refine ⟨h.nodup, h.set, h.mono, fun g hg => ?_, fun g hg => ?_, fun i hi => ?_, fun a ha => ?_,
    fun s hs => ?_⟩
  · rw [hag _ (by omega) (by omega)]; exact h.keys g hg
  · rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega)]; exact h.goff g hg
  · obtain ⟨c0, c1, c2, c3⟩ := h.lpg i hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hag _ (by omega) (by omega)] <;> assumption
  · rw [hag _ (by omega) (by omega)]; exact h.apl a ha
  · rw [hag _ (by omega) (by omega)]; exact h.loffg s hs

set_option maxHeartbeats 4000000 in
/-- **The written tuple system is in memory.** -/
theorem sr2lkrt_memLoc {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
    {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))} {μ μ' μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {TUP TEND FREE0 sT sEI sED LOFFG KEYS GOFF LPG APL : ℕ}
    (SIG : ℕ → ℕ)
    (hdat : ∀ τ < lab.nT, Sr2lkrtTpDat μ μ'
      (sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff τ)
      (TUP + 1 + 16 * τ) numI (lab.cR τ) (lab.cJ τ) numJ (lab.pop τ) (SIG τ) (lab.sig τ).length
      (sr2lkrtSB lab τ) sT sEI sED LOFFG KEYS GOFF LPG (fun ρ => (lab.vOf τ ρ).val)
      (fun j => (lab.jOf τ j).val) csr.eOff)
    (hcnt : μ' TUP = (lab.nT : ℤ))
    (glob : Sr2lkrtGlob inst π F ξ lab PL μ' KEYS GOFF LPG APL LOFFG)
    (hGend : μ' (GOFF + (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card) = (PL.length : ℤ))
    (hloff : ∀ s ≤ sr2lkrtSB lab lab.nT, μ (LOFFG + s) = μ' (LOFFG + s))
    (hSIG : ∀ τ < lab.nT, ∀ q (hq : q < (lab.sig τ).length), μ' (SIG τ + q) = ((lab.sig τ)[q] : ℤ))
    (hsT : ∀ (i : Fin numI) (j : Fin numJ), μ (sT + (i.val * numJ + j.val)) = ((inst.T i j).val : ℤ))
    (hsE : ∀ q < csr.eOff numR, μ (sEI + q) = ((csr.eI q).val : ℤ) ∧
      μ (sED + q) = ((csr.eD q).val : ℤ))
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab)
    (hlay : TUP + 1 + 16 * lab.nT ≤ FREE0 ∧
      sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff lab.nT ≤ TEND)
    (hglob : TUP ≤ KEYS ∧ KEYS + PL.length ≤ TEND ∧ TUP ≤ GOFF ∧ GOFF + PL.length + 1 ≤ TEND ∧
      TUP ≤ LPG ∧ LPG + 4 * PL.length ≤ TEND ∧ TUP ≤ APL ∧ APL + nP ≤ TEND ∧ TUP ≤ LOFFG ∧
      LOFFG + sr2lkrtSB lab lab.nT + 1 ≤ TEND)
    (hsig : ∀ τ < lab.nT, TUP ≤ SIG τ ∧ SIG τ + (lab.sig τ).length ≤ TEND) :
    Sr2TupMemLoc μ' TUP TEND (sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ lab) := by
  intro μ'' hag
  obtain ⟨l1, l2⟩ := hlay
  set Fr := sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff with hFr
  refine ⟨by rw [hag TUP le_rfl (by omega), hcnt, sr2lvt_len], fun t ht => ?_⟩
  rw [sr2lvt_len] at ht
  rw [sr2lvt_get]
  have hF0 : FREE0 ≤ Fr t := sr2lkrtFr_mono _ _ _ _ _ _ (Nat.zero_le t)
  have hF1 : Fr (t + 1) ≤ Fr lab.nT := sr2lkrtFr_mono _ _ _ _ _ _ (by omega)
  have hF2 : Fr (t + 1) = sr2lkrtTpEnd (Fr t) numI (lab.cR t) (lab.cJ t)
      (sr2lkrtPre (sr2lkrtTrl (fun ρ => (lab.vOf t ρ).val) csr.eOff) (lab.cR t)) := rfl
  have hD := sr2lkrt_D_card_le (sr2lkrtZs π F ξ lab PL) PL.length
  have hF0n : FREE0 ≤ Fr lab.nT := sr2lkrtFr_mono _ _ _ _ _ _ (Nat.zero_le _)
  have hSB := sr2lkrtSB_mono lab (show t + 1 ≤ lab.nT by omega)
  refine sr2lkrt_tupAt_of_tp csr (μ := μ) (μ' := μ'')
    (sr2lkrt_dat_congr (hdat t ht) (fun x h1 h2 => hag x (by omega) (by omega))
      (fun x h1 h2 => hag x (by omega) (by omega)))
    hsT hsE (sr2lkrt_glob_congr glob (fun x h1 h2 => hag x h1 h2) hglob) hSB
    (fun s hs => by rw [hloff s hs, hag _ (by omega) (by omega)])
    (by rw [hag _ (by omega) (by omega)]; exact hGend) hlab hrp
    (fun q hq => by rw [hag _ (by have := hsig t ht; omega) (by have := hsig t ht; omega)];
                    exact hSIG t ht q hq)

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
# Hub planner core, stage D1: exponential-rate bounds (`ModSr2Hub2PlanQCoreDEdX`)

Prefix `sr2h2qdx`. `Sr2h2qdxB p f`: `f n ≤ K (L+1)^k 2^{⌊p L / 100⌋}` for `n > 0`, `L = log₂ n`
(constants `K k` free). Closed under `+`, `*`, `log`; `sr2h2qdx_budget`: rate `p ≤ 270` fits
`sr2plBudget C k (27/10) n`.
-/

namespace APSPResearch.Modular.SharedRows

/-- `f` is `O((log n)^k 2^{p log n / 100})`. -/
def Sr2h2qdxB (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ K k : ℕ, ∀ n, 0 < n → f n ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (p * Nat.log2 n / 100)

theorem sr2h2qdx_mono {p q : ℕ} {f : ℕ → ℕ} (h : Sr2h2qdxB p f) (hpq : p ≤ q) : Sr2h2qdxB q f := by
  obtain ⟨K, k, h⟩ := h
  refine ⟨K, k, fun n hn => (h n hn).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hpq)))

theorem sr2h2qdx_le {p : ℕ} {f g : ℕ → ℕ} (h : Sr2h2qdxB p g) (hfg : ∀ n, 0 < n → f n ≤ g n) :
    Sr2h2qdxB p f := by
  obtain ⟨K, k, h⟩ := h
  exact ⟨K, k, fun n hn => (hfg n hn).trans (h n hn)⟩

theorem sr2h2qdx_const (p c : ℕ) : Sr2h2qdxB p fun _ => c := by
  refine ⟨c, 0, fun n hn => ?_⟩
  have := Nat.one_le_two_pow (n := p * Nat.log2 n / 100)
  simpa using Nat.mul_le_mul_left c this

theorem sr2h2qdx_log (p : ℕ) : Sr2h2qdxB p fun n => Nat.log2 n + 1 := by
  refine ⟨1, 1, fun n hn => ?_⟩
  have := Nat.one_le_two_pow (n := p * Nat.log2 n / 100)
  simpa using Nat.mul_le_mul_left (Nat.log2 n + 1) this

theorem sr2h2qdx_id : Sr2h2qdxB 100 fun n => n := by
  refine ⟨2, 0, fun n hn => ?_⟩
  have h := Nat.lt_log2_self (n := n)
  simp only [pow_zero, mul_one, Nat.mul_div_cancel_left _ (by norm_num : 0 < 100)]
  rw [pow_succ] at h; omega

theorem sr2h2qdx_add {p : ℕ} {f g : ℕ → ℕ} (hf : Sr2h2qdxB p f) (hg : Sr2h2qdxB p g) :
    Sr2h2qdxB p fun n => f n + g n := by
  obtain ⟨K1, k1, h1⟩ := hf
  obtain ⟨K2, k2, h2⟩ := hg
  refine ⟨K1 + K2, max k1 k2, fun n hn => ?_⟩
  have a1 : (Nat.log2 n + 1) ^ k1 ≤ (Nat.log2 n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have a2 : (Nat.log2 n + 1) ^ k2 ≤ (Nat.log2 n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have b1 := Nat.mul_le_mul_left K1 a1
  have b2 := Nat.mul_le_mul_left K2 a2
  have c1 := Nat.mul_le_mul_right (2 ^ (p * Nat.log2 n / 100)) b1
  have c2 := Nat.mul_le_mul_right (2 ^ (p * Nat.log2 n / 100)) b2
  have := h1 n hn
  have := h2 n hn
  nlinarith

theorem sr2h2qdx_mul {p q : ℕ} {f g : ℕ → ℕ} (hf : Sr2h2qdxB p f) (hg : Sr2h2qdxB q g) :
    Sr2h2qdxB (p + q) fun n => f n * g n := by
  obtain ⟨K1, k1, h1⟩ := hf
  obtain ⟨K2, k2, h2⟩ := hg
  refine ⟨K1 * K2, k1 + k2, fun n hn => ?_⟩
  have e : 2 ^ (p * Nat.log2 n / 100) * 2 ^ (q * Nat.log2 n / 100) ≤
      2 ^ ((p + q) * Nat.log2 n / 100) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul]; omega)
  calc f n * g n ≤ (K1 * (Nat.log2 n + 1) ^ k1 * 2 ^ (p * Nat.log2 n / 100)) *
        (K2 * (Nat.log2 n + 1) ^ k2 * 2 ^ (q * Nat.log2 n / 100)) :=
        Nat.mul_le_mul (h1 n hn) (h2 n hn)
    _ = K1 * K2 * (Nat.log2 n + 1) ^ (k1 + k2) *
        (2 ^ (p * Nat.log2 n / 100) * 2 ^ (q * Nat.log2 n / 100)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e

theorem sr2h2qdx_mul0 {p : ℕ} {f g : ℕ → ℕ} (hf : Sr2h2qdxB p f) (hg : Sr2h2qdxB 0 g) :
    Sr2h2qdxB p fun n => f n * g n := by
  simpa using sr2h2qdx_mul hf hg

theorem sr2h2qdx_smul {p : ℕ} {f : ℕ → ℕ} (c : ℕ) (hf : Sr2h2qdxB p f) :
    Sr2h2qdxB p fun n => c * f n := by
  simpa using sr2h2qdx_mul (sr2h2qdx_const 0 c) hf

theorem sr2h2qdx_pow {p : ℕ} {f : ℕ → ℕ} (hf : Sr2h2qdxB p f) (j : ℕ) :
    Sr2h2qdxB (p * j) fun n => f n ^ j := by
  induction j with
  | zero => simpa using sr2h2qdx_const 0 1
  | succ j ih =>
    have := sr2h2qdx_mul ih hf
    refine sr2h2qdx_le (sr2h2qdx_mono this (by ring_nf; exact le_rfl)) fun n hn => ?_
    rw [pow_succ]

/-- The polylog class `p = 0`: `f ≤ K (L+1)^k`. -/
theorem sr2h2qdx_zero_iff {f : ℕ → ℕ} :
    Sr2h2qdxB 0 f ↔ ∃ K k : ℕ, ∀ n, 0 < n → f n ≤ K * (Nat.log2 n + 1) ^ k := by
  constructor
  · rintro ⟨K, k, h⟩
    exact ⟨K, k, fun n hn => by simpa using h n hn⟩
  · rintro ⟨K, k, h⟩
    exact ⟨K, k, fun n hn => by simpa using h n hn⟩

/-- `log₂` of a bounded quantity is polylog (indeed linear in `L + 1`). -/
theorem sr2h2qdx_log2 {p : ℕ} {f : ℕ → ℕ} (hf : Sr2h2qdxB p f) :
    Sr2h2qdxB 0 fun n => Nat.log2 (f n) + 1 := by
  obtain ⟨K, k, h⟩ := hf
  rw [sr2h2qdx_zero_iff]
  refine ⟨K + k + p + 1, 1, fun n hn => ?_⟩
  have hf0 : f n ≤ 2 ^ (K + k * (Nat.log2 n + 1) + p * Nat.log2 n / 100) := by
    refine (h n hn).trans ?_
    have a1 : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have a2 : (Nat.log2 n + 1) ^ k ≤ 2 ^ (k * (Nat.log2 n + 1)) := by
      calc (Nat.log2 n + 1) ^ k ≤ (2 ^ (Nat.log2 n + 1)) ^ k :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
        _ = _ := by rw [← pow_mul, mul_comm]
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul a1 a2) le_rfl
  have hl : Nat.log2 (f n) ≤ K + k * (Nat.log2 n + 1) + p * Nat.log2 n / 100 := by
    rcases Nat.eq_zero_or_pos (f n) with h0 | h0
    · rw [h0]; simp
    · have := (Nat.log2_lt h0.ne').2 (lt_of_le_of_lt hf0 (Nat.pow_lt_pow_right (by norm_num)
        (Nat.lt_succ_self (K + k * (Nat.log2 n + 1) + p * Nat.log2 n / 100))))
      omega
  have : p * Nat.log2 n / 100 ≤ p * Nat.log2 n := Nat.div_le_self _ _
  nlinarith

/-- **A rate `≤ 2.7` fits the budget.** -/
theorem sr2h2qdx_budget {p : ℕ} {f : ℕ → ℕ} (hf : Sr2h2qdxB p f) (hp : p ≤ 270) :
    ∃ C k : ℕ, ∀ n, 0 < n → f n ≤ sr2plBudget C k (27 / 10) n := by
  obtain ⟨K, k, h⟩ := sr2h2qdx_mono hf hp
  refine ⟨K, k, fun n hn => ?_⟩
  have e : srDyadicExpExact (Nat.log2 n) (27 / 10) = 270 * Nat.log2 n / 100 := by
    unfold srDyadicExpExact
    have h1 : (27 / 10 : ℚ).num = 27 := by norm_num
    have h2 : (27 / 10 : ℚ).den = 10 := by norm_num
    rw [h1, h2]
    show Nat.log2 n * 27 / 10 = _
    omega
  unfold sr2plBudget srExpSizeExact
  rw [e]
  exact h n hn

end APSPResearch.Modular.SharedRows

end
end

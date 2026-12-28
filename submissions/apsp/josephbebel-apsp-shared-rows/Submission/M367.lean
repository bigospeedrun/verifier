module

public import Submission.M11
public import Submission.M13
public import Submission.M170
public import Submission.M187
public import Submission.M193
public import Submission.M194
public import Submission.M347
public import Submission.M364
public import Submission.M365
public import Submission.M366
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
# Hub planner core, stage F, part K, stage C/F: the chunk read and the count round (`ModSr2Hub2PlanQCoreFRamKCP1`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfcP
variable {lim : Limits} (q : Sr2h2qcfcP lim)

/-- The count-pass invariant after `t` items. -/
def CntI (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ μ q.ST = 0 ∧ ∀ k < q.nK, μ (q.ST + k + 1) = (sr2h2qcfcCnt q.E t k : ℕ)

end Sr2h2qcfcP

namespace Sr2h2qcfbP
variable {lim : Limits} (b : Sr2h2qcfbP lim)

def A : Sr2h2qcfcrcA :=
  ⟨b.RD0, b.nR, b.CO, b.CJ, b.CM, b.nSub, b.CHK, b.nCh, b.ST, b.RI, b.MS0, b.PS⟩

/-- Facts about the input memory and the layout. -/
structure Ok (E : ℕ → ℕ × ℕ × ℕ) : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  lay : (b.S E).Lay
  hE : ∀ i < b.nR, ∀ jj < b.len i, E (b.off i + jj) = b.item i jj
  hd1 : ∀ i < b.nR, b.μ0 (b.RD0 + 6 * i + 3) = (b.d1 i : ℤ)
  hd2 : ∀ i < b.nR, b.μ0 (b.RD0 + 6 * i + 4) = (b.d2 i : ℤ)
  hkr : ∀ i < b.nR, b.kr i < b.K1
  hco : ∀ k ≤ b.K1, b.μ0 (b.CO + k) = (b.coF k : ℤ)
  mono : ∀ k < b.K1, b.coF k ≤ b.coF (k + 1)
  hcj : ∀ p < b.coF b.K1, b.μ0 (b.CJ + p) = (b.cj p : ℤ)
  hcm : ∀ p < b.coF b.K1, b.μ0 (b.CM + p) = (b.cm p : ℤ)
  hchk : ∀ i < b.nR, ∀ jj < b.len i,
    b.μ0 (b.CHK + b.cj (b.coF (b.kr i) + jj)) = (b.chk (b.cj (b.coF (b.kr i) + jj)) : ℤ)
  chk_lt : ∀ i < b.nR, ∀ jj < b.len i, b.chk (b.cj (b.coF (b.kr i) + jj)) < b.nCh
  spRD : b.RD0 + 6 * b.nR ≤ lim.space
  spCO : b.CO + b.K1 + 1 ≤ lim.space
  spCJ : b.CJ + b.coF b.K1 ≤ lim.space
  spCM : b.CM + b.coF b.K1 ≤ lim.space
  spCHK : ∀ i < b.nR, ∀ jj < b.len i, b.CHK + b.cj (b.coF (b.kr i) + jj) < lim.space
  inRD : ∀ a, b.RD0 ≤ a → a < b.RD0 + 6 * b.nR → ¬ (b.S E).Out a
  inCO : ∀ a, b.CO ≤ a → a < b.CO + b.K1 + 1 → ¬ (b.S E).Out a
  inCJ : ∀ a, b.CJ ≤ a → a < b.CJ + b.coF b.K1 → ¬ (b.S E).Out a
  inCM : ∀ a, b.CM ≤ a → a < b.CM + b.coF b.K1 → ¬ (b.S E).Out a
  inCHK : ∀ i < b.nR, ∀ jj < b.len i, ¬ (b.S E).Out (b.CHK + b.cj (b.coF (b.kr i) + jj))
  hW : (b.nSub : ℤ) + 6 * b.nR + b.K1 + b.coF b.K1 + b.nCh + b.off b.nR + 100 ≤ lim.word
  hcjW : ∀ i < b.nR, ∀ jj < b.len i, (b.cj (b.coF (b.kr i) + jj) : ℤ) + b.CHK + 1 ≤ lim.word
  hcmW : ∀ p < b.coF b.K1, (b.cm p : ℤ) ≤ lim.word
  hkW : ∀ i < b.nR, (b.kr i : ℤ) + b.CO + 1 ≤ lim.word
  hcoW : ∀ k ≤ b.K1, (b.coF k : ℤ) ≤ lim.word

end Sr2h2qcfbP

section Key
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The row setup**: key, start, length. -/
theorem sr2h2qcfb_key_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {i : ℕ}
    (hi : i < b.nR) (x13 x14 x15 x16 x17 x18 x19 : ℤ) {μ : ℕ → ℤ} (hF : (b.S E).Fr μ) :
    Ends lim P d sr2h2qcfbKey
      ⟨frame (sr2h2qcfcrcL b.A i x13 x14 x15 x16 x17 x18 x19), μ⟩ 100
      fun σ' => ∃ key s : ℕ, σ'.loc = frame (sr2h2qcfcrcL b.A i key s (b.len i) x16 x17 x18 x19) ∧
        σ'.mem = μ ∧ (key = b.kr i ∧ s = b.coF (b.kr i)) := by
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spRD := hok.spRD
  have spCO := hok.spCO
  have hk := hok.hkr i hi
  have hkW := hok.hkW i hi
  have hcoW := hok.hcoW (b.kr i) (by omega)
  have hcoW1 := hok.hcoW (b.kr i + 1) (by omega)
  have hmono := hok.mono (b.kr i) hk
  have hRD : ∀ t, 3 ≤ t → t ≤ 4 → b.RD0 + 6 * i + t < b.RD0 + 6 * b.nR := fun t h1 h2 => by omega
  have r1 : μ (b.RD0 + 6 * i + 3) = (b.d1 i : ℤ) := by
    rw [hF _ (hok.inRD _ (by omega) (hRD 3 le_rfl (by omega)))]; exact hok.hd1 i hi
  have r2 : μ (b.RD0 + 6 * i + 4) = (b.d2 i : ℤ) := by
    rw [hF _ (hok.inRD _ (by omega) (hRD 4 (by omega) le_rfl))]; exact hok.hd2 i hi
  have r3 : μ (b.CO + b.kr i) = (b.coF (b.kr i) : ℤ) := by
    rw [hF _ (hok.inCO _ (by omega) (by omega))]; exact hok.hco (b.kr i) (by omega)
  have r4 : μ (b.CO + b.kr i + 1) = (b.coF (b.kr i + 1) : ℤ) := by
    rw [hF _ (hok.inCO _ (by omega) (by omega))]
    have := hok.hco (b.kr i + 1) (by omega)
    rwa [← Nat.add_assoc] at this
  have r1' : μ (((b.RD0 : ℤ) + (i : ℤ) * 6 + 3).toNat) = (b.d1 i : ℤ) := by
    rw [show ((b.RD0 : ℤ) + (i : ℤ) * 6 + 3).toNat = b.RD0 + 6 * i + 3 by omega]; exact r1
  have r2' : μ (((b.RD0 : ℤ) + (i : ℤ) * 6 + 4).toNat) = (b.d2 i : ℤ) := by
    rw [show ((b.RD0 : ℤ) + (i : ℤ) * 6 + 4).toNat = b.RD0 + 6 * i + 4 by omega]; exact r2
  unfold sr2h2qcfbKey
  have hkr : b.kr i = b.d1 i * b.nSub + b.d2 i := rfl
  have hkr' : ((b.kr i : ℕ) : ℤ) = (b.d1 i : ℤ) * b.nSub + b.d2 i := by simp [hkr]
  have hd10 : (0 : ℤ) ≤ (b.d2 i : ℤ) := by positivity
  have hd11 : (0 : ℤ) ≤ (b.d1 i : ℤ) * b.nSub := by positivity
  light_set ((b.kr i : ℕ) : ℤ) using r1', r2', Sr2h2qcfbP.A, sr2h2qcfcrcL, hkr
  have r3' : μ (((b.CO : ℤ) + ((b.kr i : ℕ) : ℤ)).toNat) = (b.coF (b.kr i) : ℤ) := by
    rw [show ((b.CO : ℤ) + ((b.kr i : ℕ) : ℤ)).toNat = b.CO + b.kr i by omega]; exact r3
  have r3'' : μ (((b.CO : ℤ) + ((b.d1 i : ℤ) * b.nSub + b.d2 i)).toNat) = (b.coF (b.kr i) : ℤ) := by
    rw [show ((b.CO : ℤ) + ((b.d1 i : ℤ) * b.nSub + b.d2 i)).toNat = b.CO + b.kr i by omega]; exact r3
  light_set ((b.coF (b.kr i) : ℕ) : ℤ) using r3, r3', r3'', Sr2h2qcfbP.A, sr2h2qcfcrcL
  have r4' : μ (((b.CO : ℤ) + ((b.kr i : ℕ) : ℤ) + 1).toNat) = (b.coF (b.kr i + 1) : ℤ) := by
    rw [show ((b.CO : ℤ) + ((b.kr i : ℕ) : ℤ) + 1).toNat = b.CO + b.kr i + 1 by omega]; exact r4
  light_set ((b.len i : ℕ) : ℤ) using r4', Sr2h2qcfbP.A, sr2h2qcfcrcL, Sr2h2qcfbP.len
  refine ⟨b.kr i, b.coF (b.kr i), ?_, rfl, rfl, rfl⟩
  simp [sr2h2qcfcrcL, setLocal]

end Key

theorem sr2h2qcfb_coF_mono (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {k k' : ℕ}
    (h : k ≤ k') (h' : k' ≤ b.K1) : b.coF k ≤ b.coF k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact (ih (by omega)).trans (hok.mono k' (by omega))

section Count
variable {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **One round of the count pass.** -/
theorem sr2h2qcfb_cnt_round (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {i : ℕ}
    (hi : i < b.nR) {key s jj : ℕ} (x17 x18 x19 : ℤ) {μ : ℕ → ℤ}
    (hR : key = b.kr i ∧ s = b.coF (b.kr i)) (hj : jj < b.len i)
    (hQ : (b.S E).CntI (b.off i + jj) μ) :
    Ends lim P d sr2h2qcfbCntR
      ⟨frame (sr2h2qcfcrcL b.A i key s (b.len i) jj x17 x18 x19), μ⟩ 100
      fun σ' => ∃ y17 y18 y19 : ℤ,
        σ'.loc = frame (sr2h2qcfcrcL b.A i key s (b.len i) jj y17 y18 y19) ∧
          (b.S E).CntI (b.off i + jj + 1) σ'.mem := by
  obtain ⟨hF, hC0, hC⟩ := hQ
  obtain ⟨rfl, rfl⟩ := hR
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spCJ := hok.spCJ
  have spST : b.ST + b.nCh + 1 ≤ lim.space := hok.lay.spST
  have hk := hok.hkr i hi
  have hm1 := hok.mono (b.kr i) hk
  have hm2 := sr2h2qcfb_coF_mono b hok (show b.kr i + 1 ≤ b.K1 by omega) le_rfl
  have hlen : b.len i = b.coF (b.kr i + 1) - b.coF (b.kr i) := rfl
  have hp : b.coF (b.kr i) + jj < b.coF b.K1 := by omega
  have hE := hok.hE i hi jj hj
  have rj : μ (b.CJ + (b.coF (b.kr i) + jj)) = (b.cj (b.coF (b.kr i) + jj) : ℤ) := by
    rw [hF _ (hok.inCJ _ (by omega) (by omega))]; exact hok.hcj _ hp
  have rj' : μ (((b.CJ : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat) =
      (b.cj (b.coF (b.kr i) + jj) : ℤ) := by
    rw [show ((b.CJ : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat = b.CJ + (b.coF (b.kr i) + jj) by omega]
    exact rj
  have rc : μ (b.CHK + b.cj (b.coF (b.kr i) + jj)) = (b.chk (b.cj (b.coF (b.kr i) + jj)) : ℤ) := by
    rw [hF _ (hok.inCHK i hi jj hj)]; exact hok.hchk i hi jj hj
  have rc' : μ (((b.CHK : ℤ) + ((b.cj (b.coF (b.kr i) + jj) : ℕ) : ℤ)).toNat) =
      (b.chk (b.cj (b.coF (b.kr i) + jj)) : ℤ) := by
    rw [show ((b.CHK : ℤ) + ((b.cj (b.coF (b.kr i) + jj) : ℕ) : ℤ)).toNat =
      b.CHK + b.cj (b.coF (b.kr i) + jj) by omega]
    exact rc
  have hcjW := hok.hcjW i hi jj hj
  have hspc := hok.spCHK i hi jj hj
  have hcl := hok.chk_lt i hi jj hj
  unfold sr2h2qcfbCntR sr2h2qcfbChunk
  light_set ((b.chk (b.cj (b.coF (b.kr i) + jj)) : ℕ) : ℤ) using rj, rj', rc, rc', Sr2h2qcfbP.A,
    sr2h2qcfcrcL
  generalize hc : b.chk (b.cj (b.coF (b.kr i) + jj)) = c at *
  have rs : μ (b.ST + c + 1) = (sr2h2qcfcCnt E (b.off i + jj) c : ℕ) := hC c hcl
  have rs' : μ (((b.ST : ℤ) + (c : ℤ) + 1).toNat) = (sr2h2qcfcCnt E (b.off i + jj) c : ℕ) := by
    rw [show ((b.ST : ℤ) + (c : ℤ) + 1).toNat = b.ST + c + 1 by omega]; exact rs
  have hb : ((b.ST : ℤ) + (c : ℤ) + 1).toNat = b.ST + c + 1 := by omega
  have hcn := sr2h2qcfc_cnt_le E (b.off i + jj) c
  have hoff : b.off i + jj < b.off b.nR := by
    have h1 : b.off (i + 1) ≤ b.off b.nR :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (show i + 1 ≤ b.nR by omega))
    have h2 : b.off (i + 1) = b.off i + b.len i := by
      simp [Sr2h2qcfbP.off, sr2h2qcfcrcOff, Finset.sum_range_succ]
    omega
  light_store (b.ST + c + 1) ((sr2h2qcfcCnt E (b.off i + jj) c + 1 : ℕ) : ℤ) using rs, rs', hb,
    Sr2h2qcfbP.A, sr2h2qcfcrcL
  refine ⟨(c : ℤ), x18, x19, by simp [sr2h2qcfcrcL, setLocal], ?_, ?_, ?_⟩
  · exact hF.upd (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega, by simp [Sr2h2qcfbP.S] <;> omega⟩) _
  · show Function.update μ (b.ST + c + 1) _ b.ST = 0
    rw [Function.update_of_ne (by omega)]; exact hC0
  · intro k hk
    show Function.update μ (b.ST + c + 1) _ (b.ST + k + 1) = _
    rw [sr2h2qcfc_cnt_succ]
    show _ = ((sr2h2qcfcCnt E (b.off i + jj) k + if (E (b.off i + jj)).1 = k then 1 else 0 : ℕ) : ℤ)
    rw [hE]
    by_cases hkc : k = c
    · subst hkc
      rw [Function.update_self, if_pos (by simp [Sr2h2qcfbP.item, hc])]
    · rw [Function.update_of_ne (by omega)]
      have := hC k hk
      rw [show (b.S E).ST + k + 1 = b.ST + k + 1 from rfl] at this
      rw [this, if_neg (by simp [Sr2h2qcfbP.item, hc]; omega)]
      simp
      rfl

set_option maxHeartbeats 16000000 in
/-- **One round of the fill pass.** -/
theorem sr2h2qcfb_fill_round (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {i : ℕ}
    (hi : i < b.nR) {key s jj : ℕ} (x17 x18 x19 : ℤ) {μ : ℕ → ℤ}
    (hR : key = b.kr i ∧ s = b.coF (b.kr i)) (hj : jj < b.len i)
    (hQ : (b.S E).FillI (b.off i + jj) μ) :
    Ends lim P d sr2h2qcfbFillR
      ⟨frame (sr2h2qcfcrcL b.A i key s (b.len i) jj x17 x18 x19), μ⟩ 100
      fun σ' => ∃ y17 y18 y19 : ℤ,
        σ'.loc = frame (sr2h2qcfcrcL b.A i key s (b.len i) jj y17 y18 y19) ∧
          (b.S E).FillI (b.off i + jj + 1) σ'.mem := by
  have hQ' := hQ
  obtain ⟨hF, hCO, hPOS, hA1, hA2⟩ := hQ
  obtain ⟨rfl, rfl⟩ := hR
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spCJ := hok.spCJ
  have spCM := hok.spCM
  have lay := hok.lay
  have spPS : b.PS + b.nCh ≤ lim.space := lay.spPS
  have spA1 : b.RI + b.off b.nR ≤ lim.space := lay.spA1
  have spA2 : b.MS0 + b.off b.nR ≤ lim.space := lay.spA2
  have hk := hok.hkr i hi
  have hm1 := hok.mono (b.kr i) hk
  have hm2 := sr2h2qcfb_coF_mono b hok (show b.kr i + 1 ≤ b.K1 by omega) le_rfl
  have hlen : b.len i = b.coF (b.kr i + 1) - b.coF (b.kr i) := rfl
  have hp : b.coF (b.kr i) + jj < b.coF b.K1 := by omega
  have hE := hok.hE i hi jj hj
  have rj : μ (b.CJ + (b.coF (b.kr i) + jj)) = (b.cj (b.coF (b.kr i) + jj) : ℤ) := by
    rw [hF _ (hok.inCJ _ (by omega) (by omega))]; exact hok.hcj _ hp
  have rj' : μ (((b.CJ : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat) =
      (b.cj (b.coF (b.kr i) + jj) : ℤ) := by
    rw [show ((b.CJ : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat = b.CJ + (b.coF (b.kr i) + jj) by omega]
    exact rj
  have rc : μ (b.CHK + b.cj (b.coF (b.kr i) + jj)) = (b.chk (b.cj (b.coF (b.kr i) + jj)) : ℤ) := by
    rw [hF _ (hok.inCHK i hi jj hj)]; exact hok.hchk i hi jj hj
  have rc' : μ (((b.CHK : ℤ) + ((b.cj (b.coF (b.kr i) + jj) : ℕ) : ℤ)).toNat) =
      (b.chk (b.cj (b.coF (b.kr i) + jj)) : ℤ) := by
    rw [show ((b.CHK : ℤ) + ((b.cj (b.coF (b.kr i) + jj) : ℕ) : ℤ)).toNat =
      b.CHK + b.cj (b.coF (b.kr i) + jj) by omega]
    exact rc
  have rm : μ (b.CM + (b.coF (b.kr i) + jj)) = (b.cm (b.coF (b.kr i) + jj) : ℤ) := by
    rw [hF _ (hok.inCM _ (by omega) (by omega))]; exact hok.hcm _ hp
  have rm' : μ (((b.CM : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat) =
      (b.cm (b.coF (b.kr i) + jj) : ℤ) := by
    rw [show ((b.CM : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat = b.CM + (b.coF (b.kr i) + jj) by omega]
    exact rm
  have hcjW := hok.hcjW i hi jj hj
  have hcmW := hok.hcmW _ hp
  have hspc := hok.spCHK i hi jj hj
  have hcl := hok.chk_lt i hi jj hj
  have hoff : b.off i + jj < b.off b.nR := by
    have h1 : b.off (i + 1) ≤ b.off b.nR :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (show i + 1 ≤ b.nR by omega))
    have h2 : b.off (i + 1) = b.off i + b.len i := by
      simp [Sr2h2qcfbP.off, sr2h2qcfcrcOff, Finset.sum_range_succ]
    omega
  unfold sr2h2qcfbFillR sr2h2qcfbChunk
  light_set ((b.chk (b.cj (b.coF (b.kr i) + jj)) : ℕ) : ℤ) using rj, rj', rc, rc', Sr2h2qcfbP.A,
    sr2h2qcfcrcL
  generalize hc : b.chk (b.cj (b.coF (b.kr i) + jj)) = c at *
  obtain ⟨pp, hpp⟩ : ∃ pp, pp = (b.S E).pre c + sr2h2qcfcCnt (b.S E).E (b.off i + jj) c := ⟨_, rfl⟩
  have rp : μ (b.PS + c) = (pp : ℤ) := by rw [hpp]; exact hPOS c hcl
  have rp' : μ (((b.PS : ℤ) + (c : ℤ)).toNat) = (pp : ℤ) := by
    rw [show ((b.PS : ℤ) + (c : ℤ)).toNat = b.PS + c by omega]; exact rp
  have hs : ((b.S E).E (b.off i + jj)).1 = c := by
    show (E (b.off i + jj)).1 = c
    rw [hE]; simp [Sr2h2qcfbP.item, hc]
  have hroom := sr2h2qcfc_pre_room (b.S E) (t := b.off i + jj) hoff hs hcl
  obtain ⟨-, -, hpT⟩ := hroom
  have hpT' : pp < b.off b.nR := by rw [hpp]; exact hpT
  light_set (pp : ℤ) using rp, rp', Sr2h2qcfbP.A, sr2h2qcfcrcL
  have b1 : ((b.PS : ℤ) + (c : ℤ)).toNat = b.PS + c := by omega
  light_store (b.PS + c) ((pp + 1 : ℕ) : ℤ) using b1, Sr2h2qcfbP.A, sr2h2qcfcrcL
  have b2 : ((b.RI : ℤ) + (pp : ℤ)).toNat = b.RI + pp := by omega
  light_store (b.RI + pp) (i : ℤ) using b2, Sr2h2qcfbP.A, sr2h2qcfcrcL
  have b3 : ((b.MS0 : ℤ) + (pp : ℤ)).toNat = b.MS0 + pp := by omega
  have hCMo : ¬ (b.S E).Out (b.CM + (b.coF (b.kr i) + jj)) :=
    hok.inCM _ (by omega) (by omega)
  have hne1 : b.CM + (b.coF (b.kr i) + jj) ≠ b.PS + c := by
    intro h; apply hCMo; rw [h]; exact Or.inr (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega, by simp [Sr2h2qcfbP.S] <;> omega⟩)
  have hne2 : b.CM + (b.coF (b.kr i) + jj) ≠ b.RI + pp := by
    intro h; apply hCMo; rw [h]; exact Or.inr (Or.inr (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega, by simp [Sr2h2qcfbP.S] <;> omega⟩))
  have rm3 : Function.update (Function.update μ (b.PS + c) ((pp + 1 : ℕ) : ℤ)) (b.RI + pp) (i : ℤ)
      (b.CM + (b.coF (b.kr i) + jj)) = (b.cm (b.coF (b.kr i) + jj) : ℤ) := by
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1]; exact rm
  have rm4 : Function.update (Function.update μ (b.PS + c) ((pp + 1 : ℕ) : ℤ)) (b.RI + pp) (i : ℤ)
      (((b.CM : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat) = (b.cm (b.coF (b.kr i) + jj) : ℤ) := by
    rw [show ((b.CM : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat = b.CM + (b.coF (b.kr i) + jj) by omega]
    exact rm3
  have rm5 : Function.update (Function.update μ (b.PS + c) ((pp : ℤ) + 1)) (b.RI + pp) (i : ℤ)
      (((b.CM : ℤ) + (b.coF (b.kr i) : ℤ) + (jj : ℤ)).toNat) = (b.cm (b.coF (b.kr i) + jj) : ℤ) := by
    have := rm4
    push_cast at this
    exact this
  light_store (b.MS0 + pp) ((b.cm (b.coF (b.kr i) + jj) : ℕ) : ℤ) using b3, rm3, rm4, rm5,
    Sr2h2qcfbP.A, sr2h2qcfcrcL
  refine ⟨(c : ℤ), (pp : ℤ), x19, by simp [sr2h2qcfcrcL, setLocal], ?_⟩
  have step := sr2h2qcfc_fill_step (b.S E) lay hoff hs hcl hQ'
  rw [← hpp] at step
  have e1 : ((b.S E).E (b.off i + jj)).2.1 = i := by
    show (E (b.off i + jj)).2.1 = i
    rw [hE]; simp [Sr2h2qcfbP.item]
  have e2 : ((b.S E).E (b.off i + jj)).2.2 = b.cm (b.coF (b.kr i) + jj) := by
    show (E (b.off i + jj)).2.2 = _
    rw [hE]; simp [Sr2h2qcfbP.item]
  rw [e1, e2] at step
  exact step

end Count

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
# Hub planner core, stage F, part K, stage C/F: zero, prefix, copy passes (`ModSr2Hub2PlanQCoreFRamKCP2`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfcP
variable {lim : Limits} (q : Sr2h2qcfcP lim)

/-- The prefix-pass invariant after `k` rounds. -/
def PrefI (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ ∀ i ≤ q.nK, μ (q.ST + i) =
    if i ≤ k then (q.pre i : ℕ) else (sr2h2qcfcCnt q.E q.T (i - 1) : ℕ)

/-- The copy-pass invariant after `k` rounds. -/
def CopyI (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ (∀ i ≤ q.nK, μ (q.ST + i) = (q.pre i : ℕ)) ∧ ∀ i < k, μ (q.PS + i) = (q.pre i : ℕ)

end Sr2h2qcfcP

namespace Sr2h2qcfbP
variable {lim : Limits} (b : Sr2h2qcfbP lim)

/-- The locals of the k-loops: the row-cell locals and the loop variable (20). -/
def Lb (x12 x13 x14 x15 x16 x17 x18 x19 kk : ℤ) : List ℤ :=
  [b.A.a0, b.A.a1, b.A.a2, b.A.a3, b.A.a4, b.A.a5, b.A.a6, b.A.a7, b.A.a8, b.A.a9, b.A.a10,
    b.A.a11, x12, x13, x14, x15, x16, x17, x18, x19, kk]

end Sr2h2qcfbP

section Loops
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The zero pass**: `ST[0 .. nCh]` is cleared. -/
theorem sr2h2qcfb_zero_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E)
    (x12 x13 x14 x15 x16 x17 x18 x19 kk : ℤ) {μ : ℕ → ℤ} (hF : (b.S E).Fr μ) :
    Ends lim P d sr2h2qcfbZero ⟨frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk), μ⟩
      (22 * (b.nCh + 1) + 8)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk') ∧
        (b.S E).Fr σ'.mem ∧ ∀ i ≤ b.nCh, σ'.mem (b.ST + i) = 0 := by
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spST : b.ST + b.nCh + 1 ≤ lim.space := hok.lay.spST
  unfold sr2h2qcfbZero
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 j) ∧
      (b.S E).Fr σ.mem ∧ ∀ i < j, σ.mem (b.ST + i) = 0) (b.nCh + 1) (fun _ => 12) ?_ ?_ ?_ ?_
    (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, fun i hi => absurd hi (by omega)⟩
    rw [update_frame_setLocal]
    simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
  · rintro j σ hj h20 ⟨hl, hFr, hz⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hz h20
    subst hl
    have hb : ((b.ST : ℤ) + (j : ℤ)).toNat = b.ST + j := by omega
    light_store (b.ST + j) ((0 : ℕ) : ℤ) using hb, Sr2h2qcfbP.Lb, Sr2h2qcfbP.A, sr2h2qcfcrcL, frame
    refine ⟨by simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, frame], ?_, ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
    · exact hFr.upd (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega, by simp [Sr2h2qcfbP.S] <;> omega⟩) _
    · intro i hi
      show Function.update σm (b.ST + j) ((0 : ℕ) : ℤ) (b.ST + i) = 0
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne (by omega)]
        exact hz i (by omega)
  · rintro σ h20 ⟨hl, hFr, hz⟩
    exact ⟨_, hl, hFr, fun i hi => hz i (by omega)⟩
  · rintro j σ hj h20 ⟨hl, hFr, hz⟩
    have h7 : σ.loc 7 = (b.nCh : ℤ) := by rw [hl]; simp [Sr2h2qcfbP.Lb, Sr2h2qcfbP.A, sr2h2qcfcrcL, frame]
    simp [Expr.Safe, Expr.val, h7]
    exact ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩

set_option maxHeartbeats 8000000 in
/-- **The prefix pass.** -/
theorem sr2h2qcfb_pref_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E)
    (x12 x13 x14 x15 x16 x17 x18 x19 kk : ℤ) {μ : ℕ → ℤ} (hI : (b.S E).CntI (b.off b.nR) μ) :
    Ends lim P d sr2h2qcfbPref ⟨frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk), μ⟩
      (28 * b.nCh + 6)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk') ∧
        (b.S E).PrefI b.nCh σ'.mem := by
  obtain ⟨hF, hC0, hC⟩ := hI
  have hnK : (b.S E).nK = b.nCh := rfl
  have hTT : (b.S E).T = b.off b.nR := rfl
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spST : b.ST + b.nCh + 1 ≤ lim.space := hok.lay.spST
  have hcn : ∀ k, sr2h2qcfcCnt (b.S E).E (b.S E).T k ≤ b.off b.nR := fun k => sr2h2qcfc_cnt_le (b.S E).E _ k
  have hpm : ∀ k, (b.S E).pre k ≤ b.off b.nR := fun k => sr2h2qcfc_pre_le E k _
  unfold sr2h2qcfbPref
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 j) ∧
      (b.S E).PrefI j σ.mem) b.nCh (fun _ => 20) ?_ ?_ ?_ ?_ (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, fun i hi => ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
    · by_cases h0 : i = 0
      · subst h0
        simp [Sr2h2qcfcP.pre, sr2h2qcfcPre]
        exact hC0
      · rw [if_neg (by omega)]
        have := hC (i - 1) (by omega)
        rw [show (b.S E).ST + (i - 1) + 1 = b.ST + i by show b.ST + (i - 1) + 1 = _; omega] at this
        exact this
  · rintro j σ hj h20 ⟨hl, hFr, hP⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hP h20
    subst hl
    have r0 : σm (b.ST + j) = ((b.S E).pre j : ℕ) := by
      have := hP j (by omega); rwa [if_pos le_rfl] at this
    have r1 : σm (b.ST + j + 1) = (sr2h2qcfcCnt (b.S E).E (b.S E).T j : ℕ) := by
      have := hP (j + 1) (by omega); rwa [if_neg (by omega), Nat.add_sub_cancel] at this
    have r0' : σm (((b.ST : ℤ) + (j : ℤ)).toNat) = ((b.S E).pre j : ℕ) := by
      rw [show ((b.ST : ℤ) + (j : ℤ)).toNat = b.ST + j by omega]; exact r0
    have r1' : σm (((b.ST : ℤ) + (j : ℤ) + 1).toNat) = (sr2h2qcfcCnt (b.S E).E (b.S E).T j : ℕ) := by
      rw [show ((b.ST : ℤ) + (j : ℤ) + 1).toNat = b.ST + j + 1 by omega]; exact r1
    have hps := (b.S E).pre_succ j
    have hc := hcn j
    have hp1 := hpm (j + 1)
    have hp2 := hpm j
    light_store (b.ST + j + 1) (((b.S E).pre (j + 1) : ℕ) : ℤ) using r0, r1, r0', r1', hps,
      Sr2h2qcfbP.Lb, Sr2h2qcfbP.A, sr2h2qcfcrcL, frame
    refine ⟨by simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, frame], ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
    · refine ⟨hFr.upd (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega, by simp [Sr2h2qcfbP.S] <;> omega⟩) _,
        fun i hi => ?_⟩
      show Function.update σm (b.ST + j + 1) _ (b.ST + i) = _
      by_cases hij : i = j + 1
      · subst hij
        rw [show b.ST + (j + 1) = b.ST + j + 1 by omega, Function.update_self, if_pos le_rfl]
      · rw [Function.update_of_ne (by omega)]
        have this : σm (b.ST + i) = _ := hP i hi
        by_cases hle : i ≤ j
        · rw [if_pos hle] at this; rw [this, if_pos (by omega)]
        · rw [if_neg hle] at this; rw [this, if_neg (by omega)]
  · rintro σ h20 ⟨hl, hP⟩
    exact ⟨_, hl, hP⟩
  · rintro j σ hj h20 ⟨hl, hP⟩
    have h7 : σ.loc 7 = (b.nCh : ℤ) := by rw [hl]; simp [Sr2h2qcfbP.Lb, Sr2h2qcfbP.A, sr2h2qcfcrcL, frame]
    simp [Expr.Safe, Expr.val, h7]

set_option maxHeartbeats 8000000 in
/-- **The copy pass**: `PS[k] = ST[k]`. -/
theorem sr2h2qcfb_copy_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E)
    (x12 x13 x14 x15 x16 x17 x18 x19 kk : ℤ) {μ : ℕ → ℤ} (hI : (b.S E).PrefI b.nCh μ) :
    Ends lim P d sr2h2qcfbCopy ⟨frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk), μ⟩
      (20 * b.nCh + 6)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk') ∧
        (b.S E).CopyI b.nCh σ'.mem := by
  obtain ⟨hF, hP⟩ := hI
  have hnK : (b.S E).nK = b.nCh := rfl
  have hTT : (b.S E).T = b.off b.nR := rfl
  have h100 := hok.c100
  have hsw := hok.sw
  have hW := hok.hW
  have spST : b.ST + b.nCh + 1 ≤ lim.space := hok.lay.spST
  have spPS : b.PS + b.nCh ≤ lim.space := hok.lay.spPS
  have hpm : ∀ k, (b.S E).pre k ≤ b.off b.nR := fun k => sr2h2qcfc_pre_le E k _
  have hCO : ∀ i ≤ b.nCh, μ (b.ST + i) = ((b.S E).pre i : ℕ) := fun i hi => by
    have := hP i hi; rwa [if_pos hi] at this
  unfold sr2h2qcfbCopy
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 j) ∧
      (b.S E).Fr σ.mem ∧ (∀ i ≤ b.nCh, σ.mem (b.ST + i) = ((b.S E).pre i : ℕ)) ∧
      ∀ i < j, σ.mem (b.PS + i) = ((b.S E).pre i : ℕ)) b.nCh (fun _ => 12) ?_ ?_ ?_ ?_
    (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, hCO, fun i hi => absurd hi (by omega)⟩
    rw [update_frame_setLocal]
    simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
  · rintro j σ hj h20 ⟨hl, hFr, hc, hq⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hc hq h20
    subst hl
    have r0 : σm (((b.ST : ℤ) + (j : ℤ)).toNat) = ((b.S E).pre j : ℕ) := by
      rw [show ((b.ST : ℤ) + (j : ℤ)).toNat = b.ST + j by omega]; exact hc j (by omega)
    have r0' : σm (b.ST + j) = ((b.S E).pre j : ℕ) := hc j (by omega)
    have hp1 := hpm j
    light_store (b.PS + j) (((b.S E).pre j : ℕ) : ℤ) using r0, r0', Sr2h2qcfbP.Lb,
      Sr2h2qcfbP.A, sr2h2qcfcrcL, frame
    refine ⟨by simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, frame], ?_, ?_, ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
    · exact hFr.upd (Or.inr (Or.inl ⟨by simp [Sr2h2qcfbP.S] <;> omega,
        by simp [Sr2h2qcfbP.S] <;> omega⟩)) _
    · intro i hi
      show Function.update σm (b.PS + j) _ (b.ST + i) = _
      rw [Function.update_of_ne (by have := hok.lay.dSP; simp [Sr2h2qcfbP.S] at *; omega)]
      exact hc i hi
    · intro i hi
      show Function.update σm (b.PS + j) _ (b.PS + i) = _
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hq i (by omega)
  · rintro σ h20 ⟨hl, hFr, hc, hq⟩
    exact ⟨_, hl, hFr, hc, hq⟩
  · rintro j σ hj h20 ⟨hl, hFr, hc, hq⟩
    have h7 : σ.loc 7 = (b.nCh : ℤ) := by rw [hl]; simp [Sr2h2qcfbP.Lb, Sr2h2qcfbP.A, sr2h2qcfcrcL, frame]
    simp [Expr.Safe, Expr.val, h7]

end Loops

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K, stage C/F: count and fill passes (`ModSr2Hub2PlanQCoreFRamKCP3`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Passes
variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfb_len_le (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {i : ℕ}
    (hi : i < b.nR) : (b.len i : ℤ) ≤ lim.word := by
  have h1 := hok.hcoW (b.kr i + 1) (by have := hok.hkr i hi; omega)
  have h2 := hok.mono (b.kr i) (hok.hkr i hi)
  have : b.len i ≤ b.coF (b.kr i + 1) := by unfold Sr2h2qcfbP.len; omega
  omega

set_option maxHeartbeats 8000000 in
/-- **The count pass.** -/
theorem sr2h2qcfb_count_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E)
    (x12 x13 x14 x15 x16 x17 x18 x19 : ℤ) {μ : ℕ → ℤ} (h0 : (b.S E).CntI 0 μ) :
    Ends lim P d sr2h2qcfbCount ⟨frame (sr2h2qcfcrcL b.A x12 x13 x14 x15 x16 x17 x18 x19), μ⟩
      (sr2h2qcfcrcT b.nR b.len 100 100)
      fun σ' => ∃ y13 y14 y15 y16 y17 y18 y19 : ℤ,
        σ'.loc = frame (sr2h2qcfcrcL b.A b.nR y13 y14 y15 y16 y17 y18 y19) ∧
          (b.S E).CntI (b.off b.nR) σ'.mem := by
  have hW := hok.hW
  refine sr2h2qcfcrc_loop b.A (nR := b.nR) rfl (by omega) b.len (fun i hi => sr2h2qcfb_len_le b hok hi)
    (fun t μ => (b.S E).CntI t μ) (fun i key s => key = b.kr i ∧ s = b.coF (b.kr i)) ?_ ?_
    x12 x13 x14 x15 x16 x17 x18 x19 μ h0
  · intro i hi x13 x14 x15 x16 x17 x18 x19 μ hQ
    refine Ends.mono (sr2h2qcfb_key_ends b hok hi x13 x14 x15 x16 x17 x18 x19 hQ.1) le_rfl ?_
    intro σ' h
    exact h
  · intro i hi key s jj x17 x18 x19 μ hR hj hQ
    exact sr2h2qcfb_cnt_round b hok hi x17 x18 x19 hR hj hQ

set_option maxHeartbeats 8000000 in
/-- **The fill pass.** -/
theorem sr2h2qcfb_fill_ends (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E)
    (x12 x13 x14 x15 x16 x17 x18 x19 : ℤ) {μ : ℕ → ℤ} (h0 : (b.S E).FillI 0 μ) :
    Ends lim P d sr2h2qcfbFill ⟨frame (sr2h2qcfcrcL b.A x12 x13 x14 x15 x16 x17 x18 x19), μ⟩
      (sr2h2qcfcrcT b.nR b.len 100 100)
      fun σ' => ∃ y13 y14 y15 y16 y17 y18 y19 : ℤ,
        σ'.loc = frame (sr2h2qcfcrcL b.A b.nR y13 y14 y15 y16 y17 y18 y19) ∧
          (b.S E).FillI (b.off b.nR) σ'.mem := by
  have hW := hok.hW
  refine sr2h2qcfcrc_loop b.A (nR := b.nR) rfl (by omega) b.len (fun i hi => sr2h2qcfb_len_le b hok hi)
    (fun t μ => (b.S E).FillI t μ) (fun i key s => key = b.kr i ∧ s = b.coF (b.kr i)) ?_ ?_
    x12 x13 x14 x15 x16 x17 x18 x19 μ h0
  · intro i hi x13 x14 x15 x16 x17 x18 x19 μ hQ
    refine Ends.mono (sr2h2qcfb_key_ends b hok hi x13 x14 x15 x16 x17 x18 x19 hQ.1) le_rfl ?_
    intro σ' h
    exact h
  · intro i hi key s jj x17 x18 x19 μ hR hj hQ
    exact sr2h2qcfb_fill_round b hok hi x17 x18 x19 hR hj hQ

end Passes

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
# Hub planner core, stage F, part K, stage C/F: the bucket sort (`ModSr2Hub2PlanQCoreFRamKCP4`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Top
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the bucket sort. -/
def sr2h2qcfbT (b : Sr2h2qcfbP lim) : ℕ :=
  (22 * (b.nCh + 1) + 8) + (28 * b.nCh + 6) + (20 * b.nCh + 6) +
    2 * sr2h2qcfcrcT b.nR b.len 100 100 + 100


theorem sr2h2qcfb_frame0' (b : Sr2h2qcfbP lim) (x12 x13 x14 x15 x16 x17 x18 x19 kk : ℤ) :
    frame (setLocal (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 kk) 20 ((0 : ℕ) : ℤ)) =
      frame (sr2h2qcfcrcL b.A x12 x13 x14 x15 x16 x17 x18 x19) := by
  funext j
  simp only [frame, Sr2h2qcfbP.Lb, sr2h2qcfcrcL, setLocal]
  by_cases hj : j < 21
  · interval_cases j <;> simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem sr2h2qcfb_frame1 (b : Sr2h2qcfbP lim) (x12 x13 x14 x15 x16 x17 x18 x19 : ℤ) :
    frame (sr2h2qcfcrcL b.A x12 x13 x14 x15 x16 x17 x18 x19) =
      frame (b.Lb x12 x13 x14 x15 x16 x17 x18 x19 0) := by
  funext j
  simp only [frame, Sr2h2qcfbP.Lb, sr2h2qcfcrcL]
  by_cases hj : j < 20
  · interval_cases j <;> simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    by_cases h : j = 20
    · subst h; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]

set_option maxHeartbeats 16000000 in
/-- **The bucket sort**. -/
theorem sr2h2qcfb_meets (b : Sr2h2qcfbP lim) {E : ℕ → ℕ × ℕ × ℕ} (hok : b.Ok E) {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfbBody) :
    Meets lim P pi d [(b.RD0 : ℤ), b.nR, b.CO, b.CJ, b.CM, b.nSub, b.CHK, b.nCh, b.ST, b.RI, b.MS0,
        b.PS] b.μ0 (sr2h2qcfbT b)
      fun r μ' => r = 0 ∧ (b.S E).FillI (b.off b.nR) μ' := by
  refine Meets.of_body hp ?_
  have hF0 : (b.S E).Fr b.μ0 := fun a _ => rfl
  have hfr : frame [(b.RD0 : ℤ), b.nR, b.CO, b.CJ, b.CM, b.nSub, b.CHK, b.nCh, b.ST, b.RI, b.MS0,
        b.PS] = frame (b.Lb 0 0 0 0 0 0 0 0 0) := by
    funext j
    simp only [frame, Sr2h2qcfbP.Lb, Sr2h2qcfbP.A]
    by_cases hj : j < 21
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  unfold sr2h2qcfbBody
  rw [hfr]
  have hW := hok.hW
  have h100 := hok.c100
  have hnc : (b.nCh : ℤ) ≤ lim.word := by omega
  have hT : sr2h2qcfbT b = (22 * (b.nCh + 1) + 8) + (28 * b.nCh + 6) + (20 * b.nCh + 6) +
    2 * sr2h2qcfcrcT b.nR b.len 100 100 + 100 := rfl
  have hLen := fun i (hi : i < b.nR) => sr2h2qcfb_len_le b hok hi
  light_piece (sr2h2qcfb_zero_ends (P := P) (d := d) b hok 0 0 0 0 0 0 0 0 0 hF0) using hT with σ
    ⟨kk1, hl1, hF1, hz1⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl1 hF1 hz1
  subst hl1
  light_set ((0 : ℕ) : ℤ) using hT
  rw [sr2h2qcfb_frame0']
  have hC0 : (b.S E).CntI 0 σm := by
    refine ⟨hF1, hz1 0 (Nat.zero_le _), fun k hk => ?_⟩
    rw [sr2h2qcfc_cnt_zero]
    have this : σm (b.ST + (k + 1)) = 0 :=
      hz1 (k + 1) (by have : (b.S E).nK = b.nCh := rfl; omega)
    show σm (b.ST + k + 1) = ((0 : ℕ) : ℤ)
    rw [Nat.add_assoc]; simpa using this
  light_piece (sr2h2qcfb_count_ends (P := P) (d := d) b hok 0 0 0 0 0 0 0 0 hC0) using hT with σ
    ⟨y13, y14, y15, y16, y17, y18, y19, hl2, hC2⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl2 hC2
  subst hl2
  rw [sr2h2qcfb_frame1] at *
  light_piece (sr2h2qcfb_pref_ends (P := P) (d := d) b hok b.nR y13 y14 y15 y16 y17 y18 y19 0 hC2)
    using hT with σ ⟨kk3, hl3, hP3⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl3 hP3
  subst hl3
  light_piece (sr2h2qcfb_copy_ends (P := P) (d := d) b hok b.nR y13 y14 y15 y16 y17 y18 y19 kk3 hP3)
    using hT with σ ⟨kk4, hl4, hC4⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl4 hC4
  subst hl4
  light_set ((0 : ℕ) : ℤ) using hT
  rw [sr2h2qcfb_frame0']
  obtain ⟨hFc, hSTc, hPSc⟩ := hC4
  have hFI : (b.S E).FillI 0 σm := by
    refine ⟨hFc, hSTc, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [sr2h2qcfc_cnt_zero]; exact hPSc k hk
    · simp [sr2h2qcfcCl]; intro i hi; simp at hi
    · simp [sr2h2qcfcCl]; intro i hi; simp at hi
  light_piece (sr2h2qcfb_fill_ends (P := P) (d := d) b hok b.nR y13 y14 y15 y16 y17 y18 y19 hFI) using hT with σ
    ⟨z13, z14, z15, z16, z17, z18, z19, hl5, hI5⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl5 hI5
  subst hl5
  light_set ((0 : ℕ) : ℤ) using hT
  refine ⟨by simp [sr2h2qcfcrcL, setLocal, frame], hI5⟩

end Top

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
# Hub planner core, stage F, part K: the tau loop, items and the sort (`ModSr2Hub2PlanQCoreFRamKTau3`)

Prefix `sr2h2qcfkt`. The flat item list `itemsT τ` read through `getD` is the item function `E` of the bucket
sort (`ET`); the chunk lists of the sort are the block data `Rs`, `Ms` of `Ds`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkt_flat_len {α : Type*} (L : ℕ → List α) (n : ℕ) :
    ((List.range n).flatMap L).length = ∑ j ∈ Finset.range n, (L j).length := by
  rw [List.length_flatMap]
  rfl

theorem sr2h2qcfkt_flat_getD {α : Type*} (L : ℕ → List α) (d : α) :
    ∀ (n i jj : ℕ), i < n → jj < (L i).length →
      ((List.range n).flatMap L).getD (∑ j ∈ Finset.range i, (L j).length + jj) d = (L i).getD jj d
  | 0, i, jj, hi, _ => by omega
  | n + 1, i, jj, hi, hjj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hin : i < n
    · have hlt : ∑ j ∈ Finset.range i, (L j).length + jj < ((List.range n).flatMap L).length := by
        rw [sr2h2qcfkt_flat_len]
        have h1 : ∑ j ∈ Finset.range (i + 1), (L j).length ≤ ∑ j ∈ Finset.range n, (L j).length :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Finset.sum_range_succ] at h1
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact sr2h2qcfkt_flat_getD L d n i jj hin hjj
    · have hi' : i = n := by omega
      subst hi'
      have hge : ((List.range i).flatMap L).length ≤ ∑ j ∈ Finset.range i, (L j).length + jj := by
        rw [sr2h2qcfkt_flat_len]; omega
      rw [List.getD_append_right _ _ _ _ hge, sr2h2qcfkt_flat_len]
      simp

theorem sr2h2qcfkt_filter_map_getD {α β : Type*} (l : List α) (d : α) (p : α → Bool) (f : α → β) :
    (l.filter p).map f = ((List.range l.length).filter (fun q => p (l.getD q d))).map
      (fun q => f (l.getD q d)) := by
  have h : l = (List.range l.length).map (fun q => l.getD q d) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_lhs => rw [h]
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def]

namespace Sr2h2qcfkG
variable (g : Sr2h2qcfkG)

/-- The item function of the bucket sort. -/
def ET (τ : ℕ) : ℕ → ℕ × ℕ × ℕ := fun t => (g.itemsT τ).getD t (0, 0, 0)

theorem ET_item (τ i jj : ℕ) (hi : i < g.nR τ) (hj : jj < g.lenR τ i) :
    g.ET τ (∑ j ∈ Finset.range i, g.lenR τ j + jj) = g.item τ i jj := by
  have := sr2h2qcfkt_flat_getD (fun i => (List.range (g.lenR τ i)).map (g.item τ i)) (0, 0, 0)
    (g.nR τ) i jj hi (by simpa using hj)
  simp only [List.length_map, List.length_range] at this
  unfold ET itemsT
  rw [this]
  simp [hj]

theorem cl_Rs (τ c : ℕ) :
    (sr2h2qcfcCl (g.ET τ) (g.nTot τ) c).map (fun q => (g.ET τ q).2.1) = (g.Ds τ c).Rs := by
  unfold sr2h2qcfcCl Ds ET nTot
  exact (sr2h2qcfkt_filter_map_getD (g.itemsT τ) (0, 0, 0) (fun x => decide (x.1 = c))
    (fun x => x.2.1)).symm

theorem cl_Ms (τ c : ℕ) :
    (sr2h2qcfcCl (g.ET τ) (g.nTot τ) c).map (fun q => (g.ET τ q).2.2) = (g.Ds τ c).Ms := by
  unfold sr2h2qcfcCl Ds ET nTot
  exact (sr2h2qcfkt_filter_map_getD (g.itemsT τ) (0, 0, 0) (fun x => decide (x.1 = c))
    (fun x => x.2.2)).symm

theorem cnt_nE (τ c : ℕ) : sr2h2qcfcCnt (g.ET τ) (g.nTot τ) c = (g.Ds τ c).nE := by
  have := congrArg List.length (g.cl_Rs τ c)
  simp only [List.length_map] at this
  exact this

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, layout and hypotheses (`ModSr2Hub2PlanQCoreFRamKTau4`)

Prefix `sr2h2qcfkt`. Scratch layout of tuple `τ` inside `SCR`:
`CTR(3) | CHK(n) | ST(nCh+1) | PS(nCh) | RI(nTot) | MS0(nTot) | SC(2 + 17 nTot)` (`nC := 2 nTot`).
`Wg` = everything the program may write; `InpA` = the input arrays (never written).
`Sr2h2qcfkG.Ok` = the memory-level hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable (g : Sr2h2qcfkG)

def CHKa : ℕ := g.SCR + 3
def STa (_τ : ℕ) : ℕ := g.SCR + 3 + g.n
def PSa (τ : ℕ) : ℕ := g.STa τ + g.nCh τ + 1
def RIa (τ : ℕ) : ℕ := g.PSa τ + g.nCh τ
def MSa (τ : ℕ) : ℕ := g.RIa τ + g.nTot τ
def SCa (τ : ℕ) : ℕ := g.MSa τ + g.nTot τ
def SzM (τ : ℕ) : ℕ := 2 + 17 * g.nTot τ

/-- Everything the program may write. -/
def Wg (a : ℕ) : Prop :=
  (g.SCR ≤ a ∧ a < g.SCR + g.SCRsz) ∨ (g.LAY ≤ a ∧ a < g.LAY + 4 * g.LayCap) ∨
  (g.PRW ≤ a ∧ a < g.PRW + 3 * g.PrwCap) ∨ (g.KEYS ≤ a ∧ a < g.KEYS + 6 * g.KeyCap) ∨
  (g.LAYI ≤ a ∧ a < g.LAYI + g.LayCap) ∨ a = g.CNT

/-- The input arrays. -/
def InpA (a : ℕ) : Prop :=
  (g.RO ≤ a ∧ a < g.RO + (g.nT + 1)) ∨ (g.COFF ≤ a ∧ a < g.COFF + (g.nT + 1)) ∨
  (g.PAR ≤ a ∧ a < g.PAR + 10 * g.nT) ∨ (g.RD ≤ a ∧ a < g.RD + 6 * g.ro g.nT) ∨
  (g.CW ≤ a ∧ a < g.CW + 6 * g.lo g.nT) ∨ (g.CO ≤ a ∧ a < g.CO + (g.n * g.nSub + 1)) ∨
  (g.CJ ≤ a ∧ a < g.CJ + g.coF (g.n * g.nSub)) ∨ (g.CM ≤ a ∧ a < g.CM + g.coF (g.n * g.nSub)) ∨
  (g.OB ≤ a ∧ a < g.OB + g.n * g.nSub)

def msumT (τ : ℕ) : ℕ := ((g.itemsT τ).map fun x => x.2.2).sum
def rsumT (τ : ℕ) : ℕ := ((g.itemsT τ).map fun x => x.2.1).sum

/-- The word bound of tuple `τ` (counts only; every address is bounded through `sp*` and `sw`). -/
def BIG (τ : ℕ) : ℕ :=
  8 * (g.n + g.nSub + g.n * g.nSub + g.SCRsz + 4 * g.LayCap + 3 * g.PrwCap + 6 * g.KeyCap +
      6 * g.ro g.nT + 6 * g.lo g.nT + g.coF (g.n * g.nSub) + 10 * g.nT) +
    60 * (g.nTot τ + g.nR τ + g.nCh τ + g.len τ) + 8 * (τ + g.cap τ + g.BR τ + g.bC τ) +
    4 * g.msumT τ + 2 * g.rsumT τ + 200

/-- The words of the input arrays that K actually reads as naturals (PAR words 6..9, RD words 1..4, CW word 1 of each record). -/
def InpR (a : ℕ) : Prop :=
  (g.RO ≤ a ∧ a < g.RO + (g.nT + 1)) ∨ (g.COFF ≤ a ∧ a < g.COFF + (g.nT + 1)) ∨
  (g.PAR ≤ a ∧ a < g.PAR + 10 * g.nT ∧ 6 ≤ (a - g.PAR) % 10) ∨
  (g.RD ≤ a ∧ a < g.RD + 6 * g.ro g.nT ∧ 1 ≤ (a - g.RD) % 6 ∧ (a - g.RD) % 6 ≤ 4) ∨
  (g.CW ≤ a ∧ a < g.CW + 6 * g.lo g.nT ∧ (a - g.CW) % 6 = 1) ∨ (g.CO ≤ a ∧ a < g.CO + (g.n * g.nSub + 1)) ∨
  (g.CJ ≤ a ∧ a < g.CJ + g.coF (g.n * g.nSub)) ∨ (g.CM ≤ a ∧ a < g.CM + g.coF (g.n * g.nSub)) ∨
  (g.OB ≤ a ∧ a < g.OB + g.n * g.nSub)

theorem InpR.inpA {a : ℕ} (h : g.InpR a) : g.InpA a := by
  unfold InpR at h
  unfold InpA
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- The memory-level hypotheses (all of them are about the initial memory `g.μ0`). -/
structure Ok (lim : Limits) : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  hnat : ∀ a, g.InpR a → 0 ≤ g.μ0 a
  hlt : ∀ a, g.InpR a → ((g.rd a : ℕ) : ℤ) + 1 ≤ lim.word
  spRO : g.RO + (g.nT + 1) ≤ lim.space
  spCOFF : g.COFF + (g.nT + 1) ≤ lim.space
  spPAR : g.PAR + 10 * g.nT ≤ lim.space
  spRD : g.RD + 6 * g.ro g.nT ≤ lim.space
  spCW : g.CW + 6 * g.lo g.nT ≤ lim.space
  spCO : g.CO + (g.n * g.nSub + 1) ≤ lim.space
  spCJ : g.CJ + g.coF (g.n * g.nSub) ≤ lim.space
  spCM : g.CM + g.coF (g.n * g.nSub) ≤ lim.space
  spOB : g.OB + g.n * g.nSub ≤ lim.space
  hInW : ∀ a, g.InpA a → ¬ g.Wg a
  spSCR : g.SCR + g.SCRsz ≤ lim.space
  spL : g.LAY + 4 * g.LayCap ≤ lim.space
  spP : g.PRW + 3 * g.PrwCap ≤ lim.space
  spK : g.KEYS + 6 * g.KeyCap ≤ lim.space
  spC : g.CNT < lim.space
  spLI : g.LAYI + g.LayCap ≤ lim.space
  dSI : g.SCR + g.SCRsz ≤ g.LAYI ∨ g.LAYI + g.LayCap ≤ g.SCR
  dIL : g.LAYI + g.LayCap ≤ g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.LAYI
  dIP : g.LAYI + g.LayCap ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.LAYI
  dIK : g.LAYI + g.LayCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.LAYI
  dCI : g.CNT < g.LAYI ∨ g.LAYI + g.LayCap ≤ g.CNT
  dSL : g.SCR + g.SCRsz ≤ g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.SCR
  dSP : g.SCR + g.SCRsz ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.SCR
  dSK : g.SCR + g.SCRsz ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.SCR
  dLP : g.LAY + 4 * g.LayCap ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.LAY
  dLK : g.LAY + 4 * g.LayCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.LAY
  dPK : g.PRW + 3 * g.PrwCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.PRW
  dCS : g.CNT < g.SCR ∨ g.SCR + g.SCRsz ≤ g.CNT
  dCL : g.CNT < g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.CNT
  dCP : g.CNT < g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.CNT
  dCK : g.CNT < g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.CNT
  capL : (g.cur g.nT).1 ≤ g.LayCap
  capP : (g.cur g.nT).2.1 ≤ g.PrwCap
  capK : (g.cur g.nT).2.2 ≤ g.KeyCap
  hword : ∀ τ < g.nT, ((g.BIG τ : ℕ) : ℤ) ≤ lim.word
  hmonoC : ∀ τ < g.nT, g.lo τ ≤ g.lo (τ + 1) ∧ g.lo (τ + 1) ≤ g.lo g.nT
  hmonoR : ∀ τ < g.nT, g.ro τ ≤ g.ro (τ + 1) ∧ g.ro (τ + 1) ≤ g.ro g.nT
  fit : ∀ τ < g.nT, 6 + g.n + 2 * g.nCh τ + 19 * g.nTot τ ≤ g.SCRsz
  bCpos : ∀ τ < g.nT, 0 < g.bC τ
  capPos : ∀ τ < g.nT, 0 < g.cap τ
  BRpos : ∀ τ < g.nT, 0 < g.BR τ
  hcoln : ∀ τ < g.nT, ∀ i < g.len τ, g.col τ i < g.n
  hcolinj : ∀ τ < g.nT, ∀ i < g.len τ, ∀ i' < g.len τ, g.col τ i = g.col τ i' → i = i'
  hlenCh : ∀ τ < g.nT, g.len τ ≤ g.nCh τ * g.bC τ
  hkr : ∀ τ < g.nT, ∀ i < g.nR τ, g.kr τ i < g.n * g.nSub
  hd12 : ∀ τ < g.nT, ∀ i < g.nR τ, g.d1 τ i < g.n ∧ g.d2 τ i < g.nSub
  hmonoCO : ∀ k < g.n * g.nSub, g.coF k ≤ g.coF (k + 1)
  hcellcol : ∀ τ < g.nT, ∀ i < g.nR τ, ∀ jj < g.lenR τ i,
    ∃ i' < g.len τ, g.col τ i' = g.cj (g.coF (g.kr τ i) + jj)
  hcmpos : ∀ τ < g.nT, ∀ i < g.nR τ, ∀ jj < g.lenR τ i, 0 < g.cm (g.coF (g.kr τ i) + jj)
  hOBr : ∀ τ < g.nT, ∀ i < g.nR τ, g.rw τ i 0 * g.nSub + g.rw τ i 1 < g.n * g.nSub
  hnCs : ∀ τ < g.nT, ∀ c < g.nCh τ, (g.Ds τ c).nCs ≤ 2 * g.nTot τ

theorem Ok.hsp {lim : Limits} {g' : Sr2h2qcfkG} (hok : g'.Ok lim) (a : ℕ) (ha : g'.InpA a) : a < lim.space := by
  have h1 := hok.spRO
  have h2 := hok.spCOFF
  have h3 := hok.spPAR
  have h4 := hok.spRD
  have h5 := hok.spCW
  have h6 := hok.spCO
  have h7 := hok.spCJ
  have h8 := hok.spCM
  have h9 := hok.spOB
  unfold Sr2h2qcfkG.InpA at ha
  omega

theorem rd_inp {lim : Limits} (hok : g.Ok lim) {a : ℕ} (h : g.InpR a) : g.μ0 a = (g.rd a : ℤ) := by
  unfold rd
  exact (Int.toNat_of_nonneg (hok.hnat a h)).symm

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, the data of the sort and the c loop (`ModSr2Hub2PlanQCoreFRamKTau5`)

Prefix `sr2h2qcfkt`. `bP τ μ` = the bucket-sort data of tuple `τ`; `tcP τ lb pb kc μS` = the c-loop data (after the
sort, memory `μS`), with the block data `Ds τ c`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

def bP (τ : ℕ) (μ : ℕ → ℤ) : Sr2h2qcfbP lim :=
  ⟨g.RD0 τ, g.nR τ, g.CO, g.CJ, g.CM, g.nSub, g.CHKa, g.nCh τ, g.STa τ, g.RIa τ, g.MSa τ, g.PSa τ,
    g.d1 τ, g.d2 τ, g.n * g.nSub, g.coF, g.cj, g.cm, g.chkF τ, μ⟩

/-- The input addresses of the block `c` of tuple `τ`. -/
def InpB (τ c : ℕ) (a : ℕ) : Prop :=
  (g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c ≤ a ∧
    a < g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + (g.Ds τ c).nE) ∨
  (g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c ≤ a ∧
    a < g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + (g.Ds τ c).nE) ∨ g.InpA a

def tcP (τ lb pb kc : ℕ) (μS : ℕ → ℤ) : Sr2h2qcfktcP lim where
  nCh := g.nCh τ
  τ := τ
  RI := g.RIa τ
  MS0 := g.MSa τ
  ST := g.STa τ
  RW := g.RD0 τ
  cap := g.cap τ
  BR := g.BR τ
  OB := g.OB
  nSub := g.nSub
  LAY := g.LAY
  PRW := g.PRW
  KEYS := g.KEYS
  nC := 2 * g.nTot τ
  SC := g.SCa τ
  CTR := g.SCR
  lb0 := lb
  pb0 := pb
  kc0 := kc
  SzM := g.SzM τ
  Ds := g.Ds τ
  pre := fun c => sr2h2qcfcPre (g.ET τ) (g.nTot τ) c
  Inp := g.InpB τ
  μ0 := μS

theorem bP_off_nR (τ : ℕ) (μ : ℕ → ℤ) : (g.bP (lim := lim) τ μ).off (g.nR τ) = g.nTot τ := by
  rw [nTot_eq]; rfl

theorem bP_S_pre (τ : ℕ) (μ : ℕ → ℤ) (c : ℕ) :
    ((g.bP (lim := lim) τ μ).S (g.ET τ)).pre c = sr2h2qcfcPre (g.ET τ) (g.nTot τ) c := by
  show sr2h2qcfcPre (g.ET τ) ((g.bP (lim := lim) τ μ).off (g.nR τ)) c = _
  rw [bP_off_nR]

/-! cursors -/

theorem cur_succ (τ : ℕ) : g.cur (τ + 1) =
    ((g.cur τ).1 + g.nLτ τ, (g.cur τ).2.1 + g.nCsτ τ, (g.cur τ).2.2 + g.nkτ τ) := rfl

theorem cur_mono {τ τ' : ℕ} (h : τ ≤ τ') :
    (g.cur τ).1 ≤ (g.cur τ').1 ∧ (g.cur τ).2.1 ≤ (g.cur τ').2.1 ∧ (g.cur τ).2.2 ≤ (g.cur τ').2.2 := by
  induction τ', h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ τ' _ ih => rw [cur_succ]; simp only; omega

theorem mem_itemsT (τ : ℕ) (x : ℕ × ℕ × ℕ) :
    x ∈ g.itemsT τ ↔ ∃ i < g.nR τ, ∃ jj < g.lenR τ i, g.item τ i jj = x := by
  simp [itemsT, List.mem_flatMap]

theorem Rs_lt (τ c i : ℕ) (hi : i ∈ (g.Ds τ c).Rs) : i < g.nR τ := by
  simp only [Ds, List.mem_map, List.mem_filter] at hi
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hi
  obtain ⟨i, hi, jj, -, rfl⟩ := (g.mem_itemsT τ x).1 hx
  exact hi

theorem Ms_pos (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) (c : ℕ) : ∀ m ∈ (g.Ds τ c).Ms, 0 < m := by
  intro m hm
  simp only [Ds, List.mem_map, List.mem_filter] at hm
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hm
  obtain ⟨i, hi, jj, hj, rfl⟩ := (g.mem_itemsT τ x).1 hx
  exact hok.hcmpos τ hτ i hi jj hj

theorem nE_le (τ c : ℕ) : (g.Ds τ c).nE ≤ g.nTot τ := by
  unfold Sr2h2qcfkzD.nE Ds nTot
  simp only [List.length_map]
  exact List.length_filter_le _ _

theorem Ms_sum_le (τ c : ℕ) : (g.Ds τ c).Ms.sum ≤ g.msumT τ := by
  unfold Ds msumT
  exact List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)

theorem Rs_sum_le (τ c : ℕ) : (g.Ds τ c).Rs.sum ≤ g.rsumT τ := by
  unfold Ds rsumT
  exact List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, the c-loop hypotheses (`ModSr2Hub2PlanQCoreFRamKTau6`)

Prefix `sr2h2qcfkt`. `tcP_ok`: after the bucket sort (post `FillI`), the c loop data `tcP` of tuple `τ`
satisfies `Sr2h2qcfktcP.Ok`, except for the per-block field `hzOk` which is an argument.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

theorem pre_le_nTot (τ c : ℕ) : sr2h2qcfcPre (g.ET τ) (g.nTot τ) c ≤ g.nTot τ :=
  sr2h2qcfc_pre_le _ _ _

theorem pre_add_nE (τ c : ℕ) : sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + (g.Ds τ c).nE =
    sr2h2qcfcPre (g.ET τ) (g.nTot τ) (c + 1) := by
  rw [sr2h2qcfc_pre_succ, g.cnt_nE]

theorem pre_succ_le (τ c : ℕ) : sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + (g.Ds τ c).nE ≤ g.nTot τ := by
  rw [pre_add_nE]; exact pre_le_nTot _ _ _

set_option maxHeartbeats 8000000 in
theorem tcP_ok (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ}
    (hlb : lb = (g.cur τ).1) (hpb : pb = (g.cur τ).2.1) (hkc : kc = (g.cur τ).2.2)
    {μ1 μS : ℕ → ℤ} (hFill : ((g.bP (lim := lim) τ μ1).S (g.ET τ)).FillI
      ((g.bP (lim := lim) τ μ1).off (g.nR τ)) μS)
    (hz : ∀ c < g.nCh τ, ∀ μ, (∀ a, g.InpB τ c a → μ a = μS a) →
      ((g.tcP (lim := lim) τ lb pb kc μS).zOf c μ).Ok) :
    (g.tcP (lim := lim) τ lb pb kc μS).Ok := by
  set q := g.tcP (lim := lim) τ lb pb kc μS with hq
  have eSC : q.SC = g.SCa τ := rfl
  have eSz : q.SzM = g.SzM τ := rfl
  have eLAY : q.LAY = g.LAY := rfl
  have ePRW : q.PRW = g.PRW := rfl
  have eKEYS : q.KEYS = g.KEYS := rfl
  have eCTR : q.CTR = g.SCR := rfl
  have elb : q.lb0 = lb := rfl
  have epb : q.pb0 = pb := rfl
  have ekc : q.kc0 = kc := rfl
  have enCh : q.nCh = g.nCh τ := rfl
  have eST : q.ST = g.STa τ := rfl
  have hfit := hok.fit τ hτ
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hcap := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have hL1 : q.lbc (g.nCh τ) = (g.cur (τ + 1)).1 := by
    subst hlb; rfl
  have hP1 : q.pbc (g.nCh τ) = (g.cur (τ + 1)).2.1 := by
    subst hpb; rfl
  have hK1 : q.kcc (g.nCh τ) = (g.cur (τ + 1)).2.2 := by
    subst hkc; rfl
  have hcL := hok.capL
  have hcP := hok.capP
  have hcK := hok.capK
  have hpre := g.pre_le_nTot τ (g.nCh τ)
  have dSL := hok.dSL
  have dSP := hok.dSP
  have dSK := hok.dSK
  have dLP := hok.dLP
  have dLK := hok.dLK
  have dPK := hok.dPK
  have dCS := hok.dCS
  have dCL := hok.dCL
  have dCP := hok.dCP
  have dCK := hok.dCK
  have hl0 : (g.cur τ).1 = lb := hlb.symm
  have hp0 : (g.cur τ).2.1 = pb := hpb.symm
  have hk0 : (g.cur τ).2.2 = kc := hkc.symm
  have hspS := hok.spSCR
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  have hspRD := hok.spRD
  have hspOB := hok.spOB
  have hmR := hok.hmonoR τ hτ
  refine ⟨hok.sw, hok.c100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hbig
    show ((g.nCh τ + τ + g.cap τ + g.BR τ + g.nSub + 2 * g.nTot τ + g.SzM τ +
      4 * q.lbc (g.nCh τ) +
      3 * q.pbc (g.nCh τ) +
      6 * q.kcc (g.nCh τ) +
      sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) + 2 * g.nCh τ + 100 : ℕ) : ℤ) ≤ lim.word
    have hm := hok.hmonoR τ hτ
    simp only [RIa, MSa, STa, SCa, SzM, PSa, RD0]
    clear dSL dSP dSK dLP dLK dPK dCS dCL dCP dCK hz hFill
    omega
  · show g.SCa τ + g.SzM τ ≤ lim.space
    simp only [SCa, SzM, MSa, RIa, STa, PSa]
    omega
  · show g.LAY + 4 * q.lbc (g.nCh τ) ≤ lim.space
    omega
  · show g.PRW + 3 * q.pbc (g.nCh τ) ≤ lim.space
    omega
  · show g.KEYS + 6 * q.kcc (g.nCh τ) ≤ lim.space
    omega
  · show g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) ≤ lim.space
    simp only [RIa, PSa, STa]
    omega
  · show g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) ≤ lim.space
    simp only [MSa, RIa, PSa, STa]
    omega
  · show g.RD0 τ ≤ lim.space
    simp only [RD0]
    omega
  · show g.OB ≤ lim.space
    omega
  · show g.STa τ + g.nCh τ + 1 ≤ lim.space
    simp only [STa]; omega
  · show g.SCR + 3 ≤ lim.space
    omega
  · intro c hc
    have := hFill.2.1 c hc
    rw [g.bP_S_pre] at this
    exact this
  · intro c hc
    exact g.pre_add_nE τ c
  · intro c hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro c hc a ha hW
    have hnE := g.pre_succ_le τ c
    have hnE' : (g.Ds τ c).nE = (q.Ds c).nE := rfl
    unfold Sr2h2qcfktcP.W at hW
    simp only [eSC, eSz, eLAY, ePRW, eKEYS, eCTR, elb, epb, ekc, enCh] at hW
    clear dSL dSP dSK dLP dLK dPK dCS dCL dCP dCK hz hFill
    rcases ha with ha | ha | ha
    · simp only [RIa, MSa, STa, SCa, SzM, PSa] at hW ha hnE
      rcases hW with h | h | h | h | h
      · omega
      · have := hok.dSL; omega
      · have := hok.dSP; omega
      · have := hok.dSK; omega
      · omega
    · simp only [RIa, MSa, STa, SCa, SzM, PSa] at hW ha hnE
      rcases hW with h | h | h | h | h
      · omega
      · have := hok.dSL; omega
      · have := hok.dSP; omega
      · have := hok.dSK; omega
      · omega
    · apply hok.hInW a ha
      unfold Wg
      simp only [RIa, MSa, STa, SCa, SzM, PSa] at hW
      rcases hW with h | h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inl ⟨by omega, by omega⟩
  · intro c hc hW
    unfold Sr2h2qcfktcP.W at hW
    simp only [eSC, eSz, eLAY, ePRW, eKEYS, eCTR, elb, epb, ekc, enCh, eST] at hW
    simp only [RIa, MSa, STa, SCa, SzM, PSa] at hW
    clear dSL dSP dSK dLP dLK dPK dCS dCL dCP dCK hz hFill
    rcases hW with h | h | h | h | h
    · omega
    · have := hok.dSL; omega
    · have := hok.dSP; omega
    · have := hok.dSK; omega
    · omega
  · intro c hc
    have := g.nE_le τ c
    show 2 + 7 * (g.Ds τ c).nE + 5 * (2 * g.nTot τ) ≤ g.SzM τ
    simp only [SzM]; omega
  · simp only [eSC, eSz, eLAY, elb, enCh]
    simp only [SCa, MSa, RIa, PSa, STa, SzM]; omega
  · simp only [eSC, eSz, ePRW, epb, enCh]
    simp only [SCa, MSa, RIa, PSa, STa, SzM]; omega
  · simp only [eSC, eSz, eKEYS, ekc, enCh]
    simp only [SCa, MSa, RIa, PSa, STa, SzM]; omega
  · simp only [eLAY, ePRW, elb, epb, enCh]
    omega
  · simp only [eLAY, eKEYS, elb, ekc, enCh]
    omega
  · simp only [ePRW, eKEYS, epb, ekc, enCh]
    omega
  · simp only [eSC, eSz, eCTR]
    simp only [SCa, MSa, RIa, PSa, STa, SzM]; omega
  · simp only [eLAY, eCTR, elb, enCh]
    omega
  · simp only [ePRW, eCTR, epb, enCh]
    omega
  · simp only [eKEYS, eCTR, ekc, enCh]
    omega

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, the block hypotheses (`ModSr2Hub2PlanQCoreFRamKTau7`)

Prefix `sr2h2qcfkt`. `zOk`: every block `(τ, c)` of the c loop satisfies `Sr2h2qcfkzP.Ok` for each memory that
agrees with the post-sort memory `μS` on the block's inputs `InpB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

set_option maxHeartbeats 16000000 in
theorem zOk (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ}
    (hlb : lb = (g.cur τ).1) (hpb : pb = (g.cur τ).2.1) (hkc : kc = (g.cur τ).2.2)
    {μ1 μS : ℕ → ℤ} (hFill : ((g.bP (lim := lim) τ μ1).S (g.ET τ)).FillI
      ((g.bP (lim := lim) τ μ1).off (g.nR τ)) μS)
    (hS0 : ∀ a, g.InpA a → μS a = g.μ0 a) :
    ∀ c < g.nCh τ, ∀ μ, (∀ a, g.InpB τ c a → μ a = μS a) →
      ((g.tcP (lim := lim) τ lb pb kc μS).zOf c μ).Ok := by
  intro c hc μ hag
  set q := g.tcP (lim := lim) τ lb pb kc μS with hq
  set z := q.zOf c μ with hz
  have hfit := hok.fit τ hτ
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hcap := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have hL1 : q.lbc (g.nCh τ) = (g.cur (τ + 1)).1 := by subst hlb; rfl
  have hP1 : q.pbc (g.nCh τ) = (g.cur (τ + 1)).2.1 := by subst hpb; rfl
  have hK1 : q.kcc (g.nCh τ) = (g.cur (τ + 1)).2.2 := by subst hkc; rfl
  have hLm : q.lbc (c + 1) ≤ q.lbc (g.nCh τ) := q.lbc_mono (show c + 1 ≤ g.nCh τ from hc)
  have hPm : q.pbc (c + 1) ≤ q.pbc (g.nCh τ) := q.pbc_mono (show c + 1 ≤ g.nCh τ from hc)
  have hKm : q.kcc (c + 1) ≤ q.kcc (g.nCh τ) := q.kcc_mono (show c + 1 ≤ g.nCh τ from hc)
  have hLs := q.lbc_succ c
  have hPs := q.pbc_succ c
  have hKs := q.kcc_succ c
  have hcL := hok.capL
  have hcP := hok.capP
  have hcK := hok.capK
  have hnE := g.pre_succ_le τ c
  have hnE2 := g.nE_le τ c
  have hnCs := hok.hnCs τ hτ c hc
  have hm := hok.hmonoR τ hτ
  have eRI : z.RI = g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c := rfl
  have eMS : z.MS0 = g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c := rfl
  have eSC : z.SC = g.SCa τ := rfl
  have eLY : z.LAYb = g.LAY + 4 * q.lbc c := rfl
  have ePR : z.PRWb = g.PRW + 3 * q.pbc c := rfl
  have eKE : z.KEYSb = g.KEYS + 6 * q.kcc c := rfl
  have elb : z.lb = q.lbc c := rfl
  have epb : z.pb = q.pbc c := rfl
  have enC : z.nC = 2 * g.nTot τ := rfl
  have eSz : z.Sz = 2 + 7 * (g.Ds τ c).nE + 5 * (2 * g.nTot τ) := rfl
  have eRW : z.RW = g.RD0 τ := rfl
  have eOB : z.OB = g.OB := rfl
  have enSub : z.nSub = g.nSub := rfl
  have eD : z.D = g.Ds τ c := rfl
  have hLs' : q.lbc (c + 1) = q.lbc c + (g.Ds τ c).nL := hLs
  have hPs' : q.pbc (c + 1) = q.pbc c + (g.Ds τ c).nCs := hPs
  have hKs' : q.kcc (c + 1) = q.kcc c + 2 * (g.Ds τ c).nk0 := hKs
  have segRI : SegN μS (g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c) (g.Ds τ c).Rs := by
    have h := hFill.2.2.2.1 c hc
    rw [g.bP_S_pre, g.bP_off_nR] at h
    rw [← g.cl_Rs]
    exact h
  have segMS : SegN μS (g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c) (g.Ds τ c).Ms := by
    have h := hFill.2.2.2.2 c hc
    rw [g.bP_S_pre, g.bP_off_nR] at h
    rw [← g.cl_Ms]
    exact h
  have hRsIn : ∀ i ∈ (g.Ds τ c).Rs, i < g.nR τ := fun i hi => g.Rs_lt τ c i hi
  have hInpA_RW : ∀ i < g.nR τ, ∀ t < 4, g.InpA (g.RD0 τ + 6 * i + 1 + t) := by
    intro i hi t ht
    unfold InpA RD0
    simp only [nR] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hInpR_RW : ∀ i < g.nR τ, ∀ t < 4, g.InpR (g.RD0 τ + 6 * i + 1 + t) := by
    intro i hi t ht
    unfold InpR RD0
    simp only [nR] at hi
    have := hok.hmonoR τ hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  have hInpR_OB : ∀ i < g.nR τ, g.InpR (g.OB + g.rw τ i 0 * g.nSub + g.rw τ i 1) := by
    intro i hi
    have := hok.hOBr τ hτ i hi
    unfold InpR
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))
  have hInpA_OB : ∀ i < g.nR τ, g.InpA (g.OB + g.rw τ i 0 * g.nSub + g.rw τ i 1) := by
    intro i hi
    have := hok.hOBr τ hτ i hi
    unfold InpA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))
  have hRWv : ∀ i < g.nR τ, ∀ t < 4, μ (g.RD0 τ + 6 * i + 1 + t) = (g.rw τ i t : ℕ) := by
    intro i hi t ht
    have h1 := hInpA_RW i hi t ht
    rw [hag _ (Or.inr (Or.inr h1)), hS0 _ h1, g.rd_inp hok (hInpR_RW i hi t ht)]
    rfl
  have hOBv : ∀ i < g.nR τ, μ (g.OB + g.rw τ i 0 * g.nSub + g.rw τ i 1) = (g.tgR τ i : ℕ) := by
    intro i hi
    have h1 := hInpA_OB i hi
    rw [hag _ (Or.inr (Or.inr h1)), hS0 _ h1, g.rd_inp hok (hInpR_OB i hi)]
    rfl
  have dSL := hok.dSL
  have dSP := hok.dSP
  have dSK := hok.dSK
  have dLP := hok.dLP
  have dLK := hok.dLK
  have dPK := hok.dPK
  have hspS := hok.spSCR
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  have hsw := hok.sw
  have hRsLen : (g.Ds τ c).Rs.length = (g.Ds τ c).nE := rfl
  have hhl : ((g.Ds τ c).nE : ℤ) = ((g.Ds τ c).Rs.length : ℤ) := rfl
  have hcc : (g.Ds τ c).cc = 2 * c := rfl
  have hDτ : (g.Ds τ c).τ = τ := rfl
  have hDcap : (g.Ds τ c).cap = g.cap τ := rfl
  have hDBR : (g.Ds τ c).BR = g.BR τ := rfl
  have hMsum := g.Ms_sum_le τ c
  have hRsum := g.Rs_sum_le τ c
  have hMsum' : z.D.Ms.sum ≤ g.msumT τ := hMsum
  have hRsum' : z.D.Rs.sum ≤ g.rsumT τ := hRsum
  refine ⟨hok.sw, hok.c100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, g.Ms_pos hok hτ c, hok.capPos τ hτ, hok.BRpos τ hτ⟩
    show (g.Ds τ c).Ms.length = (g.Ds τ c).Rs.length
    simp [Ds]
  · -- hnC
    exact hnCs
  · -- mRI
    refine Seg.congr segRI (fun i hi => ?_)
    have hi0 : i < z.D.Rs.length := by simpa using hi
    have hi' : i < (g.Ds τ c).nE := hi0
    exact hag _ (Or.inl ⟨by omega, by omega⟩)
  · -- mMS
    refine Seg.congr segMS (fun i hi => ?_)
    have hi0 : i < z.D.Ms.length := by simpa using hi
    have hi' : i < (g.Ds τ c).nE := by
      have := (g.Ds τ c).Ms.length
      have hl : (g.Ds τ c).Ms.length = (g.Ds τ c).Rs.length := by simp [Ds]
      have : i < (g.Ds τ c).Ms.length := hi0
      omega
    exact hag _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · intro i hi t ht
    exact hRWv i (hRsIn i hi) t ht
  · intro i hi
    exact hOBv i (hRsIn i hi)
  · intro t ht
    have ht' : t < (g.Ds τ c).nE := ht
    show g.InpB τ c (g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + t)
    exact Or.inl ⟨by omega, by omega⟩
  · intro t ht
    have ht' : t < (g.Ds τ c).nE := ht
    show g.InpB τ c (g.MSa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) c + t)
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · intro i hi t ht
    exact Or.inr (Or.inr (hInpA_RW i (hRsIn i hi) t ht))
  · intro i hi
    exact Or.inr (Or.inr (hInpA_OB i (hRsIn i hi)))
  · intro a ha
    simp only [eSC, eLY, ePR, eKE, eSz, eD]
    rcases ha with ha | ha | ha
    · simp only [RIa, MSa, STa, SCa, SzM, PSa] at ha ⊢
      omega
    · simp only [RIa, MSa, STa, SCa, SzM, PSa] at ha ⊢
      omega
    · have h1 := hok.hInW a ha
      have h2 := hok.hsp a ha
      unfold Wg at h1
      simp only [RIa, MSa, STa, SCa, SzM, PSa] at ⊢
      omega
  · simp only [eRI, eD]
    simp only [RIa, MSa, STa, SCa, PSa] at *
    omega
  · simp only [eMS, eD]
    simp only [RIa, MSa, STa, SCa, PSa] at *
    omega
  · simp only [eSC, eSz]
    simp only [RIa, MSa, STa, SCa, PSa, SzM] at *
    omega
  · simp only [eLY, eD]
    omega
  · simp only [ePR, eD]
    omega
  · simp only [eKE, eD]
    omega
  · simp only [eSC, eSz, eLY, eD]
    simp only [RIa, MSa, STa, SCa, PSa] at *
    omega
  · simp only [eSC, eSz, ePR, eD]
    simp only [RIa, MSa, STa, SCa, PSa] at *
    omega
  · simp only [eSC, eSz, eKE, eD]
    simp only [RIa, MSa, STa, SCa, PSa] at *
    omega
  · simp only [eLY, ePR, eD]
    omega
  · simp only [eLY, eKE, eD]
    omega
  · simp only [ePR, eKE, eD]
    omega
  · try simp only [eSC, eSz, eLY, ePR, eKE, eRI, eMS, eRW, eOB, enSub, elb, epb, enC, eD, hDτ, hcc, hDcap, hDBR]
    try simp only [RIa, MSa, STa, SCa, PSa, SzM, RD0]
    clear * - hbigτ hnn hfit hnE hnE2 hMsum hRsum hLm hPm hKm hLs' hPs' hKs' hL1 hP1 hK1 hcap hcL hcP hcK hc hm
    omega
  · intro i hi
    have hi' := hRsIn i hi
    have hswK := hok.sw
    have hspRDK := hok.spRD
    have hmRK := hok.hmonoR τ hτ
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · simp only [eRW]
      simp only [RD0, nR] at hi' ⊢
      omega
    · simp only [nR] at hi'
      omega
    · exact hok.hlt _ (hInpR_RW i hi' t ht)
  · intro i hi
    have hi' := hRsIn i hi
    have hr := hok.hOBr τ hτ i hi'
    have hswK := hok.sw
    have hspOBK := hok.spOB
    refine ⟨?_, ?_⟩
    · simp only [eOB, enSub]
      show (((g.OB + g.rw τ i 0 * g.nSub + g.rw τ i 1 : ℕ)) : ℤ) ≤ lim.word
      push_cast at hr ⊢
      omega
    · have := hok.hlt _ (hInpR_OB i hi')
      show ((g.tgR τ i : ℕ) : ℤ) ≤ lim.word
      unfold tgR
      omega

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, the sort hypotheses (`ModSr2Hub2PlanQCoreFRamKTau8`)

Prefix `sr2h2qcfkt`. `bP_ok`: after the chunk table (memory `μ1`), the bucket-sort data `bP τ μ1` satisfies
`Sr2h2qcfbP.Ok (ET τ)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfkt_idxOf_map (col : ℕ → ℕ) (len i : ℕ) (hi : i < len)
    (hinj : ∀ i < len, ∀ i' < len, col i = col i' → i = i') :
    ((List.range len).map col).idxOf (col i) = i := by
  have hnd : ((List.range len).map col).Nodup := by
    apply List.Nodup.map_on
    · intro x hx y hy h
      exact hinj x (List.mem_range.1 hx) y (List.mem_range.1 hy) h
    · exact List.nodup_range
  have := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
  simpa using this

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

theorem chkF_col (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.len τ) :
    g.chkF τ (g.col τ i) = i / g.bC τ := by
  unfold chkF colsL
  rw [sr2h2qcfkt_idxOf_map (g.col τ) (g.len τ) i hi (hok.hcolinj τ hτ)]

theorem inpA_rd (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.nR τ) {t : ℕ}
    (ht : t < 6) : g.InpA (g.RD0 τ + 6 * i + t) := by
  have hm := hok.hmonoR τ hτ
  unfold InpA RD0
  simp only [nR] at hi
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem inpA_cw (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.len τ) :
    g.InpA (g.CW + (6 * (g.lo τ + i) + 1)) := by
  have hm := hok.hmonoC τ hτ
  unfold InpA
  simp only [len, lo] at hi hm ⊢
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

theorem inpR_rd (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.nR τ) {t : ℕ}
    (ht : 1 ≤ t) (ht4 : t ≤ 4) : g.InpR (g.RD0 τ + 6 * i + t) := by
  have hm := hok.hmonoR τ hτ
  simp only [nR] at hi
  have e : g.RD0 τ + 6 * i + t - g.RD = 6 * (g.ro τ + i) + t := by unfold RD0; omega
  have h1 : g.RD ≤ g.RD0 τ + 6 * i + t := by unfold RD0; omega
  have h2 : g.RD0 τ + 6 * i + t < g.RD + 6 * g.ro g.nT := by unfold RD0; omega
  have h3 : (g.RD0 τ + 6 * i + t - g.RD) % 6 = t := by rw [e]; omega
  unfold InpR
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega, by omega⟩)))

theorem inpR_cw (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.len τ) :
    g.InpR (g.CW + (6 * (g.lo τ + i) + 1)) := by
  have hm := hok.hmonoC τ hτ
  simp only [len] at hi
  have h1 : g.CW ≤ g.CW + (6 * (g.lo τ + i) + 1) := by omega
  have h2 : g.CW + (6 * (g.lo τ + i) + 1) < g.CW + 6 * g.lo g.nT := by
    simp only [lo] at *; omega
  have h3 : (g.CW + (6 * (g.lo τ + i) + 1) - g.CW) % 6 = 1 := by omega
  unfold InpR
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))

theorem coF_mono (hok : g.Ok lim) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ g.n * g.nSub) :
    g.coF a ≤ g.coF b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (hok.hmonoCO b (by omega))


theorem cell_col (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {i : ℕ} (hi : i < g.nR τ) {jj : ℕ}
    (hj : jj < g.lenR τ i) : ∃ i' < g.len τ, g.col τ i' = g.cj (g.coF (g.kr τ i) + jj) :=
  hok.hcellcol τ hτ i hi jj hj

set_option maxHeartbeats 16000000 in
theorem bP_ok (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {μ1 : ℕ → ℤ}
    (hμ1 : ∀ a, g.InpA a → μ1 a = g.μ0 a)
    (hchk1 : ∀ i < g.len τ, μ1 (g.CHKa + g.col τ i) = ((i / g.bC τ : ℕ) : ℤ)) :
    (g.bP (lim := lim) τ μ1).Ok (g.ET τ) := by
  have hfit := hok.fit τ hτ
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hT := g.bP_off_nR (lim := lim) τ μ1
  have hspS := hok.spSCR
  have hm := hok.hmonoR τ hτ
  have rdv : ∀ a, g.InpR a → μ1 a = (g.rd a : ℤ) := fun a ha => by
    rw [hμ1 a ha.inpA]; exact g.rd_inp hok ha
  set b := g.bP (lim := lim) τ μ1 with hb
  have hSub : ∀ i < g.nR τ, ∀ jj < g.lenR τ i, ∃ i' < g.len τ, g.col τ i' = g.cj (g.coF (g.kr τ i) + jj) :=
    fun i hi jj hj => g.cell_col hok hτ hi hj
  have hcoln := hok.hcoln τ hτ
  refine ⟨hok.sw, hok.c100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show g.STa τ + g.nCh τ + 1 ≤ lim.space
      simp only [STa]; omega
    · show g.PSa τ + g.nCh τ ≤ lim.space
      simp only [PSa, STa]; omega
    · show g.RIa τ + b.off (g.nR τ) ≤ lim.space
      rw [hT]; simp only [RIa, PSa, STa]; omega
    · show g.MSa τ + b.off (g.nR τ) ≤ lim.space
      rw [hT]; simp only [MSa, RIa, PSa, STa]; omega
    · show g.STa τ + g.nCh τ + 1 ≤ g.PSa τ ∨ g.PSa τ + g.nCh τ ≤ g.STa τ
      simp only [PSa]; omega
    · show g.STa τ + g.nCh τ + 1 ≤ g.RIa τ ∨ g.RIa τ + b.off (g.nR τ) ≤ g.STa τ
      rw [hT]; simp only [RIa, PSa]; omega
    · show g.STa τ + g.nCh τ + 1 ≤ g.MSa τ ∨ g.MSa τ + b.off (g.nR τ) ≤ g.STa τ
      rw [hT]; simp only [MSa, RIa, PSa]; omega
    · show g.PSa τ + g.nCh τ ≤ g.RIa τ ∨ g.RIa τ + b.off (g.nR τ) ≤ g.PSa τ
      rw [hT]; simp only [RIa]; omega
    · show g.PSa τ + g.nCh τ ≤ g.MSa τ ∨ g.MSa τ + b.off (g.nR τ) ≤ g.PSa τ
      rw [hT]; simp only [MSa, RIa]; omega
    · show g.RIa τ + b.off (g.nR τ) ≤ g.MSa τ ∨ g.MSa τ + b.off (g.nR τ) ≤ g.RIa τ
      rw [hT]; simp only [MSa]; omega
  · intro i hi jj hj
    exact g.ET_item τ i jj hi hj
  · intro i hi
    show μ1 (g.RD0 τ + 6 * i + 3) = ((g.d1 τ i : ℕ) : ℤ)
    exact rdv _ (g.inpR_rd hok hτ hi (by omega) (by omega))
  · intro i hi
    show μ1 (g.RD0 τ + 6 * i + 4) = ((g.d2 τ i : ℕ) : ℤ)
    exact rdv _ (g.inpR_rd hok hτ hi (by omega) (by omega))
  · intro i hi
    exact hok.hkr τ hτ i hi
  · intro k hk
    have hk' : k ≤ g.n * g.nSub := hk
    have : g.InpR (g.CO + k) := by unfold InpR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    exact rdv _ this
  · intro k hk
    exact hok.hmonoCO k hk
  · intro p hp
    have hp' : p < g.coF (g.n * g.nSub) := hp
    have : g.InpR (g.CJ + p) := by unfold InpR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    exact rdv _ this
  · intro p hp
    have hp' : p < g.coF (g.n * g.nSub) := hp
    have : g.InpR (g.CM + p) := by unfold InpR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
    exact rdv _ this
  · intro i hi jj hj
    obtain ⟨i', hi', hc⟩ := hSub i hi jj hj
    show μ1 (g.CHKa + g.cj (g.coF (g.kr τ i) + jj)) = ((g.chkF τ (g.cj (g.coF (g.kr τ i) + jj)) : ℕ) : ℤ)
    rw [← hc, g.chkF_col hok hτ hi', hchk1 i' hi']
  · intro i hi jj hj
    obtain ⟨i', hi', hc⟩ := hSub i hi jj hj
    show g.chkF τ (g.cj (g.coF (g.kr τ i) + jj)) < g.nCh τ
    rw [← hc, g.chkF_col hok hτ hi']
    have := hok.hlenCh τ hτ
    exact (Nat.div_lt_iff_lt_mul (hok.bCpos τ hτ)).2 (by nlinarith)
  · show g.RD0 τ + 6 * g.nR τ ≤ lim.space
    have := hok.spRD
    simp only [RD0, nR]
    omega
  · show g.CO + g.n * g.nSub + 1 ≤ lim.space
    have := hok.spCO; omega
  · show g.CJ + g.coF (g.n * g.nSub) ≤ lim.space
    exact hok.spCJ
  · show g.CM + g.coF (g.n * g.nSub) ≤ lim.space
    exact hok.spCM
  · intro i hi jj hj
    obtain ⟨i', hi', hc⟩ := hSub i hi jj hj
    show g.CHKa + g.cj (g.coF (g.kr τ i) + jj) < lim.space
    rw [← hc]
    have := hcoln i' hi'
    simp only [CHKa]; omega
  · intro a h1 h2 hO
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + b.off (g.nR τ)) ∨ (g.MSa τ ≤ a ∧ a < g.MSa τ + b.off (g.nR τ)) := hO
    rw [hT] at hO'
    have h1' : g.RD0 τ ≤ a := h1
    have h2' : a < g.RD0 τ + 6 * g.nR τ := h2
    have hI : g.InpA a := by
      unfold InpA RD0 at *
      simp only [nR] at h2'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    apply hok.hInW a hI
    unfold Wg
    simp only [STa, PSa, RIa, MSa] at hO'
    rcases hO' with h | h | h | h <;> exact Or.inl ⟨by omega, by omega⟩
  · intro a h1 h2 hO
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + b.off (g.nR τ)) ∨ (g.MSa τ ≤ a ∧ a < g.MSa τ + b.off (g.nR τ)) := hO
    rw [hT] at hO'
    have h1' : g.CO ≤ a := h1
    have h2' : a < g.CO + g.n * g.nSub + 1 := h2
    have hI : g.InpA a := by unfold InpA; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    apply hok.hInW a hI
    unfold Wg
    simp only [STa, PSa, RIa, MSa] at hO'
    rcases hO' with h | h | h | h <;> exact Or.inl ⟨by omega, by omega⟩
  · intro a h1 h2 hO
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + b.off (g.nR τ)) ∨ (g.MSa τ ≤ a ∧ a < g.MSa τ + b.off (g.nR τ)) := hO
    rw [hT] at hO'
    have h1' : g.CJ ≤ a := h1
    have h2' : a < g.CJ + g.coF (g.n * g.nSub) := h2
    have hI : g.InpA a := by unfold InpA; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    apply hok.hInW a hI
    unfold Wg
    simp only [STa, PSa, RIa, MSa] at hO'
    rcases hO' with h | h | h | h <;> exact Or.inl ⟨by omega, by omega⟩
  · intro a h1 h2 hO
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + b.off (g.nR τ)) ∨ (g.MSa τ ≤ a ∧ a < g.MSa τ + b.off (g.nR τ)) := hO
    rw [hT] at hO'
    have h1' : g.CM ≤ a := h1
    have h2' : a < g.CM + g.coF (g.n * g.nSub) := h2
    have hI : g.InpA a := by unfold InpA; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
    apply hok.hInW a hI
    unfold Wg
    simp only [STa, PSa, RIa, MSa] at hO'
    rcases hO' with h | h | h | h <;> exact Or.inl ⟨by omega, by omega⟩
  · intro i hi jj hj hO
    obtain ⟨i', hi', hc⟩ := hSub i hi jj hj
    have hO' : (g.STa τ ≤ g.CHKa + g.cj (g.coF (g.kr τ i) + jj) ∧
        g.CHKa + g.cj (g.coF (g.kr τ i) + jj) < g.STa τ + g.nCh τ + 1) ∨
        (g.PSa τ ≤ g.CHKa + g.cj (g.coF (g.kr τ i) + jj) ∧
        g.CHKa + g.cj (g.coF (g.kr τ i) + jj) < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ g.CHKa + g.cj (g.coF (g.kr τ i) + jj) ∧
        g.CHKa + g.cj (g.coF (g.kr τ i) + jj) < g.RIa τ + b.off (g.nR τ)) ∨
        (g.MSa τ ≤ g.CHKa + g.cj (g.coF (g.kr τ i) + jj) ∧
        g.CHKa + g.cj (g.coF (g.kr τ i) + jj) < g.MSa τ + b.off (g.nR τ)) := hO
    rw [hT] at hO'
    rw [← hc] at hO'
    have := hcoln i' hi'
    simp only [CHKa, STa, PSa, RIa, MSa] at hO'
    omega
  · show (g.nSub : ℤ) + 6 * g.nR τ + ((g.n * g.nSub : ℕ) : ℤ) + g.coF (g.n * g.nSub) + g.nCh τ +
      b.off (g.nR τ) + 100 ≤ lim.word
    rw [hT]
    push_cast
    clear * - hbigτ hnn hfit hm hspS
    omega
  · intro i hi jj hj
    obtain ⟨i', hi', hc⟩ := hSub i hi jj hj
    show ((g.cj (g.coF (g.kr τ i) + jj) : ℕ) : ℤ) + g.CHKa + 1 ≤ lim.word
    rw [← hc]
    have := hcoln i' hi'
    simp only [CHKa]
    have hswK := hok.sw
    clear * - hbigτ hnn this hfit hspS hswK
    omega
  · intro p hp
    have hp' : p < g.coF (g.n * g.nSub) := hp
    have : g.InpR (g.CM + p) := by unfold InpR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
    have := hok.hlt _ this
    show ((g.cm p : ℕ) : ℤ) ≤ lim.word
    unfold cm
    omega
  · intro i hi
    have := hok.hkr τ hτ i hi
    show ((g.kr τ i : ℕ) : ℤ) + g.CO + 1 ≤ lim.word
    have hswK := hok.sw
    have hspCOK := hok.spCO
    clear * - hbigτ hnn this hswK hspCOK
    push_cast at this ⊢ hspCOK
    omega
  · intro k hk
    have hk' : k ≤ g.n * g.nSub := hk
    have : g.InpR (g.CO + k) := by unfold InpR; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    have := hok.hlt _ this
    show ((g.coF k : ℕ) : ℤ) ≤ lim.word
    unfold coF
    omega

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, the callee facts (`ModSr2Hub2PlanQCoreFRamKTau9`)

Prefix `sr2h2qcfkt`. For one tuple `τ` at a memory `μ` that agrees with `g.μ0` outside `Wg`: the chunk table
call (`chk_meets`), the cell total call (`tn_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

theorem mem_inp (hok : g.Ok lim) {μ : ℕ → ℤ} (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a) {a : ℕ}
    (ha : g.InpR a) : μ a = (g.rd a : ℤ) := by
  rw [hμ a (hok.hInW a ha.inpA)]; exact g.rd_inp hok ha

theorem chk_meets (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {μ : ℕ → ℤ}
    (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a) {P : Program} {pi d : ℕ}
    (hp : P[pi]? = some sr2h2qcfkqBody) :
    Meets lim P pi d [(g.CW : ℤ), g.lo τ, g.len τ, g.bC τ, g.CHKa] μ (70 * g.len τ + 40)
      fun r μ' => r = 0 ∧ (∀ i < g.len τ, μ' (g.CHKa + g.col τ i) = ((i / g.bC τ : ℕ) : ℤ)) ∧
        ∀ a, (∀ i < g.len τ, a ≠ g.CHKa + g.col τ i) → μ' a = μ a := by
  have hfit := hok.fit τ hτ
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hcoln := hok.hcoln τ hτ
  have hspS := hok.spSCR
  refine sr2h2qcfkq_meets (g.col τ) (hok.hcolinj τ hτ) (hok.bCpos τ hτ) hp hok.sw hok.c100 ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := g.mem_inp hok hμ (g.inpR_cw hok hτ hi)
    rw [show g.CW + 6 * (g.lo τ + i) + 1 = g.CW + (6 * (g.lo τ + i) + 1) by omega, this]; rfl
  · intro i hi
    have h1 := hok.hsp _ (g.inpA_cw hok hτ hi)
    omega
  · intro i hi
    have := hcoln i hi
    simp only [CHKa]
    omega
  · intro i hi i' hi' hh
    have h1 := g.inpA_cw hok hτ hi'
    apply hok.hInW _ h1
    unfold Wg
    have := hcoln i hi
    simp only [CHKa] at hh
    rw [← Nat.add_assoc] at h1
    omega
  · try simp only [CHKa]
    have hm := hok.hmonoC τ hτ
    clear * - hbigτ hnn hfit hm
    simp only [len] at *
    omega

set_option maxHeartbeats 8000000 in
theorem tn_meets (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {μ : ℕ → ℤ}
    (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a) {P : Program} {pi d : ℕ}
    (hp : P[pi]? = some sr2h2qcfktnBody) :
    Meets lim P pi d [(g.RD0 τ : ℤ), g.nR τ, g.CO, g.nSub] μ (60 * g.nR τ + 40)
      fun r μ' => r = ((g.nTot τ : ℕ) : ℤ) ∧ μ' = μ := by
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hm := hok.hmonoR τ hτ
  have hkr : ∀ i < g.nR τ, g.d1 τ i * g.nSub + g.d2 τ i < g.n * g.nSub := hok.hkr τ hτ
  have hmem : ∀ i < g.nR τ, ∀ t, 1 ≤ t → t ≤ 4 → μ (g.RD0 τ + 6 * i + t) = (g.rd (g.RD0 τ + 6 * i + t) : ℤ) :=
    fun i hi t ht ht' => g.mem_inp hok hμ (g.inpR_rd hok hτ hi ht ht')
  have hCO : ∀ i < g.nR τ, ∀ e ≤ 1, μ (g.CO + (g.d1 τ i * g.nSub + g.d2 τ i) + e) =
      (g.coF (g.d1 τ i * g.nSub + g.d2 τ i + e) : ℤ) := by
    intro i hi e he
    have := hkr i hi
    have h1 : g.InpR (g.CO + (g.d1 τ i * g.nSub + g.d2 τ i) + e) := by unfold InpR; omega
    rw [g.mem_inp hok hμ h1]
    unfold coF
    rw [show g.CO + (g.d1 τ i * g.nSub + g.d2 τ i + e) = g.CO + (g.d1 τ i * g.nSub + g.d2 τ i) + e by omega]
  have hM := sr2h2qcfktn_meets (P := P) (d := d) (g.d1 τ) (g.d2 τ) g.coF hp hok.sw
    (fun i hi => hmem i hi 3 (by omega) (by omega)) (fun i hi => hmem i hi 4 (by omega) (by omega))
    (fun i hi => by simpa using hCO i hi 0 (by omega)) (fun i hi => hCO i hi 1 (by omega))
    (fun i hi => by
      have := hkr i hi
      exact g.coF_mono hok (by omega) (by omega))
    (fun i hi => hok.hsp _ (g.inpA_rd hok hτ hi (by omega : 4 < 6)))
    (fun i hi => by
      have := hkr i hi
      exact hok.hsp _ (by unfold InpA; omega))
    (fun i hi => by
      have h1 := hkr i hi
      have h2 := hok.hd12 τ hτ i hi
      have h3 := g.coF_mono hok (show g.d1 τ i * g.nSub + g.d2 τ i ≤ g.n * g.nSub by omega) le_rfl
      have h4 := g.coF_mono hok (show g.d1 τ i * g.nSub + g.d2 τ i + 1 ≤ g.n * g.nSub by omega) le_rfl
      have h5 : g.d1 τ i * g.nSub ≤ g.n * g.nSub := Nat.mul_le_mul_right _ h2.1.le
      have hi' := hi
      simp only [nR] at hi'
      try simp only [RD0]
      push_cast
      push_cast at h5
      clear * - hbigτ hnn hm h2 h3 h4 h5 hi'
      omega)
    (by
      have h1 : ∑ i ∈ Finset.range (g.nR τ), (g.coF (g.d1 τ i * g.nSub + g.d2 τ i + 1) -
          g.coF (g.d1 τ i * g.nSub + g.d2 τ i)) = g.nTot τ := (g.nTot_eq τ).symm
      rw [h1]
      try simp only [RD0]
      push_cast
      clear * - hbigτ hnn hm
      omega)
  refine hM.mono le_rfl ?_
  rintro r μ' ⟨hr, hμ'⟩
  refine ⟨?_, hμ'⟩
  rw [hr, g.nTot_eq]
  rfl

end Sr2h2qcfkG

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
# Part K, time arithmetic of one tuple (`ModSr2Hub2PlanQCoreFRamKM4`)

Prefix `sr2h2qcfkm2`. The time of one tau iteration is
`Chk (70 lc + 40) + bucket sort (the sum below) + c loop (Sigma_c (600 nE + 1300 nCs + 1300 + 220) + 120)
+ c1 nR + c0` and is at most `(c0 + c1 + 6000) (1 + nR + L)` with `L = sum of run lengths`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The bucket sort time as a function of `nCh` and the row run lengths. -/
def sr2h2qcfkm2SortT (nCh nR : ℕ) (len : ℕ → ℕ) : ℕ :=
  (22 * (nCh + 1) + 8) + (28 * nCh + 6) + (20 * nCh + 6) + 2 * sr2h2qcfcrcT nR len 100 100 + 100

/-- The c loop time. -/
def sr2h2qcfkm2CT (nCh : ℕ) (nE nCs : ℕ → ℕ) : ℕ :=
  ∑ c ∈ Finset.range nCh, (600 * nE c + 1300 * nCs c + 1300 + 220) + 120

/-- The explicit time of one tau iteration. -/
def sr2h2qcfkm2TauT (lc nR nCh : ℕ) (len nE nCs : ℕ → ℕ) (c1 c0 : ℕ) : ℕ :=
  (70 * lc + 40) + sr2h2qcfkm2SortT nCh nR len + sr2h2qcfkm2CT nCh nE nCs + c1 * nR + c0

theorem sr2h2qcfkm2_sort_le (nCh nR : ℕ) (len : ℕ → ℕ) :
    sr2h2qcfkm2SortT nCh nR len ≤ 70 * nCh + 228 * nR + 216 * ∑ i ∈ Finset.range nR, len i + 200 := by
  unfold sr2h2qcfkm2SortT sr2h2qcfcrcT
  have e : ∀ i, 100 + len i * (100 + 8) + 14 = 114 + 108 * len i := fun i => by ring
  have : ∑ i ∈ Finset.range nR, (100 + len i * (100 + 8) + 14) =
      114 * nR + 108 * ∑ i ∈ Finset.range nR, len i := by
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    ring
  rw [this]; omega

theorem sr2h2qcfkm2_ct_le (nCh : ℕ) (nE nCs : ℕ → ℕ) (h : ∀ c < nCh, nCs c ≤ 2 * nE c) :
    sr2h2qcfkm2CT nCh nE nCs ≤ 3200 * ∑ c ∈ Finset.range nCh, nE c + 1520 * nCh + 120 := by
  unfold sr2h2qcfkm2CT
  have h1 : ∑ c ∈ Finset.range nCh, (600 * nE c + 1300 * nCs c + 1300 + 220) ≤
      ∑ c ∈ Finset.range nCh, (3200 * nE c + 1520) :=
    Finset.sum_le_sum fun c hc => by have := h c (Finset.mem_range.1 hc); omega
  have h2 : ∑ c ∈ Finset.range nCh, (3200 * nE c + 1520) =
      3200 * ∑ c ∈ Finset.range nCh, nE c + 1520 * nCh := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    ring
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
# Hub planner core, stage F, part K: the tau round procedure (`ModSr2Hub2PlanQCoreFRamKTau10`)

Prefix `sr2h2qcfkt`. `sr2h2qcfktrBody pN pQ pB pT`: one tuple. Args `[0 RD, 1 RO, 2 PAR, 3 CW, 4 COFF, 5 CO,
6 CJ, 7 CM, 8 n, 9 nSub, 10 OB, 11 KEYS, 12 PRW, 13 LAY, 14 SCR, 15 tau, 16 lb, 17 pb, 18 kc, 19 LAYI]`, locals
`20 RD0, 21 nR, 22 lo, 23 len, 24 bC, 25 cap, 26 BR, 27 nCh, 28 nTot, 29 CHK, 30 ST, 31 PS, 32 RI, 33 MS0,
34 SC, 35 tmp`; the last call `pL` (LAYI pass `sr2h2qcllBody pI`) writes `LAYI[lb ..]`. Calls: `pN` (cell total), `pQ` (chunk table), `pB` (bucket sort), `pT` (c loop). The new cursors
are left in `SCR, SCR+1, SCR+2`; returns 0.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfktrBody (pN pQ pB pT pL : ℕ) : Stmt :=
  .set 35 (M (v 1 +' v 15)) ;;
  .set 20 (v 0 +' k 6 *' v 35) ;;
  .set 21 (M (v 1 +' v 15 +' k 1) -' v 35) ;;
  .set 22 (M (v 4 +' v 15)) ;;
  .set 23 (M (v 4 +' v 15 +' k 1) -' v 22) ;;
  .set 35 (v 2 +' k 10 *' v 15) ;;
  .set 24 (M (v 35 +' k 7)) ;;
  .set 25 (M (v 35 +' k 8)) ;;
  .set 26 (M (v 35 +' k 6)) ;;
  .set 27 (M (v 35 +' k 9)) ;;
  .call pN [v 20, v 21, v 5, v 9] 28 ;;
  .set 29 (v 14 +' k 3) ;;
  .set 30 (v 29 +' v 8) ;;
  .set 31 (v 30 +' v 27 +' k 1) ;;
  .set 32 (v 31 +' v 27) ;;
  .set 33 (v 32 +' v 28) ;;
  .set 34 (v 33 +' v 28) ;;
  .call pQ [v 3, v 22, v 23, v 24, v 29] 35 ;;
  .call pB [v 20, v 21, v 5, v 6, v 7, v 9, v 29, v 27, v 30, v 32, v 33, v 31] 35 ;;
  .call pT [v 32, v 33, v 30, v 27, v 20, v 25, v 26, v 10, v 9, v 15, v 13, v 12, v 11,
    k 2 *' v 28, v 34, v 16, v 17, v 18, v 14] 35 ;;
  .set 35 (M (v 1 +' v 15)) ;;
  .call pL [v 32, v 30, v 27, v 19 +' v 16, v 35] 35 ;;
  .set 0 (k 0)

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

/-- The extra time of the `LAYI` pass (its Meets time `110 nTot + 210 nCh + 40` plus the call). -/
def LT (τ : ℕ) : ℕ := 110 * g.nTot τ + 210 * g.nCh τ + 600

/-- The time of one tuple. -/
def RT (τ : ℕ) : ℕ :=
  sr2h2qcfkm2TauT (g.len τ) (g.nR τ) (g.nCh τ) (g.lenR τ) (fun c => (g.Ds τ c).nE)
    (fun c => (g.Ds τ c).nCs) 60 500 + g.LT τ

/-- What one tuple may write. -/
def WR (τ lb pb kc : ℕ) (a : ℕ) : Prop :=
  (g.SCR ≤ a ∧ a < g.SCR + (6 + g.n + 2 * g.nCh τ + 19 * g.nTot τ)) ∨
  (g.LAY + 4 * lb ≤ a ∧ a < g.LAY + 4 * (g.cur (τ + 1)).1) ∨
  (g.PRW + 3 * pb ≤ a ∧ a < g.PRW + 3 * (g.cur (τ + 1)).2.1) ∨
  (g.KEYS + 6 * kc ≤ a ∧ a < g.KEYS + 6 * (g.cur (τ + 1)).2.2) ∨
  (g.LAYI + lb ≤ a ∧ a < g.LAYI + (g.cur (τ + 1)).1)

theorem RT_eq (τ : ℕ) : g.RT τ = (70 * g.len τ + 40) + sr2h2qcfkm2SortT (g.nCh τ) (g.nR τ) (g.lenR τ) +
    sr2h2qcfkm2CT (g.nCh τ) (fun c => (g.Ds τ c).nE) (fun c => (g.Ds τ c).nCs) + 60 * g.nR τ + 500 +
      g.LT τ := rfl

theorem bT_eq (τ : ℕ) (μ : ℕ → ℤ) : sr2h2qcfbT (g.bP (lim := lim) τ μ) =
    sr2h2qcfkm2SortT (g.nCh τ) (g.nR τ) (g.lenR τ) := rfl

theorem tcT_eq (τ lb pb kc : ℕ) (μ : ℕ → ℤ) : (g.tcP (lim := lim) τ lb pb kc μ).T =
    sr2h2qcfkm2CT (g.nCh τ) (fun c => (g.Ds τ c).nE) (fun c => (g.Ds τ c).nCs) := by
  simp only [Sr2h2qcfktcP.T, sr2h2qcfkm2CT, sr2h2qcfkzT]
  rfl

theorem WR_sub_Wg (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ}
    (hlb : lb = (g.cur τ).1) (hpb : pb = (g.cur τ).2.1) (hkc : kc = (g.cur τ).2.2) {a : ℕ}
    (h : g.WR τ lb pb kc a) : g.Wg a := by
  have hc := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have h1 := hok.capL
  have h2 := hok.capP
  have h3 := hok.capK
  have hfit := hok.fit τ hτ
  unfold WR at h
  unfold Wg
  omega

theorem notWR (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ}
    (hlb : lb = (g.cur τ).1) (hpb : pb = (g.cur τ).2.1) (hkc : kc = (g.cur τ).2.2) {μS : ℕ → ℤ}
    {a : ℕ} (h : ¬ g.WR τ lb pb kc a) :
    ¬ (g.tcP (lim := lim) τ lb pb kc μS).W a ∧
    ¬ ((g.bP (lim := lim) τ μS).S (g.ET τ)).Out a ∧ (∀ i < g.len τ, a ≠ g.CHKa + g.col τ i) := by
  have hL1 : (g.tcP (lim := lim) τ lb pb kc μS).lbc (g.nCh τ) = (g.cur (τ + 1)).1 := by subst hlb; rfl
  have hP1 : (g.tcP (lim := lim) τ lb pb kc μS).pbc (g.nCh τ) = (g.cur (τ + 1)).2.1 := by subst hpb; rfl
  have hK1 : (g.tcP (lim := lim) τ lb pb kc μS).kcc (g.nCh τ) = (g.cur (τ + 1)).2.2 := by subst hkc; rfl
  have hT := g.bP_off_nR (lim := lim) τ μS
  have hcoln := hok.hcoln τ hτ
  unfold WR at h
  push Not at h
  refine ⟨?_, ?_, ?_⟩
  · intro hW
    unfold Sr2h2qcfktcP.W at hW
    have e1 : (g.tcP (lim := lim) τ lb pb kc μS).SC = g.SCa τ := rfl
    have e2 : (g.tcP (lim := lim) τ lb pb kc μS).SzM = g.SzM τ := rfl
    have e3 : (g.tcP (lim := lim) τ lb pb kc μS).LAY = g.LAY := rfl
    have e4 : (g.tcP (lim := lim) τ lb pb kc μS).PRW = g.PRW := rfl
    have e5 : (g.tcP (lim := lim) τ lb pb kc μS).KEYS = g.KEYS := rfl
    have e6 : (g.tcP (lim := lim) τ lb pb kc μS).CTR = g.SCR := rfl
    have e7 : (g.tcP (lim := lim) τ lb pb kc μS).lb0 = lb := rfl
    have e8 : (g.tcP (lim := lim) τ lb pb kc μS).pb0 = pb := rfl
    have e9 : (g.tcP (lim := lim) τ lb pb kc μS).kc0 = kc := rfl
    have e0 : (g.tcP (lim := lim) τ lb pb kc μS).nCh = g.nCh τ := rfl
    rw [e0, hL1, hP1, hK1, e1, e2, e3, e4, e5, e6, e7, e8, e9] at hW
    simp only [SCa, SzM, MSa, RIa, PSa, STa] at hW
    have hnn : 0 ≤ g.nTot τ := Nat.zero_le _
    omega
  · intro hO
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + ((g.bP (lim := lim) τ μS).off (g.nR τ))) ∨
        (g.MSa τ ≤ a ∧ a < g.MSa τ + ((g.bP (lim := lim) τ μS).off (g.nR τ))) := hO
    rw [hT] at hO'
    simp only [STa, PSa, RIa, MSa] at hO'
    omega
  · intro i hi hh
    have := hcoln i hi
    simp only [CHKa] at hh
    omega

end Sr2h2qcfkG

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
# Part K, the `LAYI` pass of tuple `τ`: the data and its hypotheses (`ModSr2Hub2PlanQCoreFRamKL4`)

Prefix `sr2h2qcfkl`. `Sr2h2qcfkG.llP τ lb μ2` : the `Sr2h2qcllP` data of tuple `τ` read in the memory `μ2` after the
c loop (rows `RI`, chunk starts `ST`); `llP_ok` : its `Ok` from the c-loop data `tcP`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

/-- The data of the `LAYI` pass of tuple `τ`. -/
def llP (τ lb : ℕ) (μ2 : ℕ → ℤ) : Sr2h2qcllP lim where
  RI := g.RIa τ
  ST := g.STa τ
  nCh := g.nCh τ
  OUT := g.LAYI + lb
  base := g.ro τ
  pre := fun c => sr2h2qcfcPre (g.ET τ) (g.nTot τ) c
  Rs := fun c => (g.Ds τ c).Rs
  S := g.rsumT τ
  μ0 := μ2

theorem llP_acc (τ lb : ℕ) (μ2 : ℕ → ℤ) : (g.llP (lim := lim) τ lb μ2).acc (g.nCh τ) = g.layIT τ := rfl

theorem llP_tot (τ lb : ℕ) (μ2 : ℕ → ℤ) : (g.llP (lim := lim) τ lb μ2).tot = g.nLτ τ := by
  rw [Sr2h2qcllP.tot_eq]
  unfold nLτ
  exact Finset.sum_congr rfl fun c _ => (g.nL_eq_dd τ c).symm

theorem layIT_length (τ : ℕ) : (g.layIT τ).length = g.nLτ τ := by
  unfold layIT nLτ
  rw [List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  simp [nL_eq_dd]

theorem llP_ok (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ} (hlb : lb = (g.cur τ).1)
    {μS μ2 : ℕ → ℤ} (hqok : (g.tcP (lim := lim) τ lb pb kc μS).Ok)
    (hf : ∀ a, ¬ (g.tcP (lim := lim) τ lb pb kc μS).W a → μ2 a = μS a) :
    (g.llP (lim := lim) τ lb μ2).Ok := by
  have hfit := hok.fit τ hτ
  have hc := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have hcs : (g.cur (τ + 1)).1 = lb + g.nLτ τ := by rw [cur_succ, hlb]
  have hcL := hok.capL
  have hlt := g.llP_tot (lim := lim) τ lb μ2
  have hpn := g.pre_le_nTot τ (g.nCh τ)
  have hspSCR := hok.spSCR
  have hdSI := hok.dSI
  have hspLI := hok.spLI
  have hbigτ := hok.hword τ hτ
  have hm := hok.hmonoR τ hτ
  refine ⟨hok.sw, hok.c100, ?_, ?_, ?_, ?_, ?_, hqok.spST, ?_, ?_, ?_, ?_, ?_⟩
  · simp [llP, sr2h2qcfcPre]
  · intro c hc'
    exact (g.pre_add_nE τ c).symm
  · intro c hc'
    refine sr2h2qcl_segN_congr (μ := μS) ?_ (fun i hi => ?_)
    · exact (hqok.hzOk c hc' μS (fun _ _ => rfl)).mRI
    · exact hf _ (hqok.hInpW c hc' _ ((hqok.hzOk c hc' μS (fun _ _ => rfl)).inRI i hi))
  · intro c hc'
    show μ2 ((g.tcP (lim := lim) τ lb pb kc μS).ST + c) = _
    rw [hf _ (hqok.hSTW c hc')]
    exact hqok.hST c hc'
  · show g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) ≤ lim.space
    simp only [RIa, PSa, STa]
    omega
  · show g.LAYI + lb + (g.llP (lim := lim) τ lb μ2).tot ≤ lim.space
    rw [hlt]; omega
  · change g.LAYI + lb + (g.llP (lim := lim) τ lb μ2).tot ≤ g.RIa τ ∨
      g.RIa τ + sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) ≤ g.LAYI + lb
    rw [hlt]
    simp only [RIa, PSa, STa]
    omega
  · change g.LAYI + lb + (g.llP (lim := lim) τ lb μ2).tot ≤ g.STa τ ∨
      g.STa τ + g.nCh τ + 1 ≤ g.LAYI + lb
    rw [hlt]
    simp only [STa]
    omega
  · show g.ro τ + g.rsumT τ + 3 * sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) +
      2 * g.nCh τ + 20 ≤ lim.word
    have hro := hok.hmonoR τ hτ
    have h1 : g.ro τ + g.rsumT τ + 3 * sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) + 2 * g.nCh τ + 20 ≤
        g.BIG τ := by
      unfold BIG
      omega
    have h2 : ((g.ro τ + g.rsumT τ + 3 * sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) + 2 * g.nCh τ + 20 : ℕ) : ℤ)
        ≤ lim.word := le_trans (by exact_mod_cast h1) hbigτ
    exact_mod_cast h2
  · intro c hc'
    exact g.Rs_sum_le τ c

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop, one round (`ModSr2Hub2PlanQCoreFRamKTau11`)

Prefix `sr2h2qcfkt`. `round_meets`: the procedure `sr2h2qcfktrBody` does tuple `τ` in time `RT τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

set_option maxHeartbeats 16000000 in
theorem round_meets (hok : g.Ok lim) {τ : ℕ} (hτ : τ < g.nT) {lb pb kc : ℕ}
    (hlb : lb = (g.cur τ).1) (hpb : pb = (g.cur τ).2.1) (hkc : kc = (g.cur τ).2.2)
    {μ : ℕ → ℤ} (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a)
    {P : Program} {d pi pN pQ pB pT pL pI pZ pM pW pC pK pP pF : ℕ}
    (hp : P[pi]? = some (sr2h2qcfktrBody pN pQ pB pT pL))
    (hL : P[pL]? = some (sr2h2qcllBody pI)) (hI : P[pI]? = some sr2h2qcliBody)
    (hN : P[pN]? = some sr2h2qcfktnBody) (hQ : P[pQ]? = some sr2h2qcfkqBody)
    (hB : P[pB]? = some sr2h2qcfbBody) (hT : P[pT]? = some (sr2h2qcfktcBody pZ))
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 3 ≤ lim.depth) :
    Meets lim P pi d [(g.RD : ℤ), g.RO, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB,
      g.KEYS, g.PRW, g.LAY, g.SCR, τ, lb, pb, kc, g.LAYI] μ (g.RT τ)
      fun r μ' => r = 0 ∧ μ' g.SCR = (((g.cur (τ + 1)).1 : ℕ) : ℤ) ∧
        μ' (g.SCR + 1) = (((g.cur (τ + 1)).2.1 : ℕ) : ℤ) ∧
        μ' (g.SCR + 2) = (((g.cur (τ + 1)).2.2 : ℕ) : ℤ) ∧
        SegN μ' (g.LAY + 4 * lb) (g.layT τ) ∧ SegN μ' (g.PRW + 3 * pb) (g.prwT τ lb) ∧
        SegN μ' (g.KEYS + 6 * kc) (g.keyT τ pb) ∧
        (g.layT τ).length = 4 * ((g.cur (τ + 1)).1 - lb) ∧
        (g.prwT τ lb).length = 3 * ((g.cur (τ + 1)).2.1 - pb) ∧
        (g.keyT τ pb).length = 6 * ((g.cur (τ + 1)).2.2 - kc) ∧
        SegN μ' (g.LAYI + lb) (g.layIT τ) ∧
        ∀ a, ¬ g.WR τ lb pb kc a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfktrBody
  rw [RT_eq]
  have hfit := hok.fit τ hτ
  have hbigτ := hok.hword τ hτ
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hm := hok.hmonoR τ hτ
  have hmC := hok.hmonoC τ hτ
  have hsw := hok.sw
  have h100 := hok.c100
  have hspSCR := hok.spSCR
  have hspRD := hok.spRD
  have hspOB := hok.spOB
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  rw [show frame [(g.RD : ℤ), g.RO, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB,
      g.KEYS, g.PRW, g.LAY, g.SCR, τ, lb, pb, kc, g.LAYI] = frame ([(g.RD : ℤ), g.RO, g.PAR, g.CW, g.COFF,
      g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB, g.KEYS, g.PRW, g.LAY, g.SCR, τ, lb, pb, kc, g.LAYI] ++
      List.replicate 16 0) from (frame_append_zeros _ 16).symm]
  have hPA : ∀ k, 6 ≤ k → k < 10 → g.InpR (g.PAR + (10 * τ + k)) := by
    intro k hk6 hk; unfold InpR; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have iRO : g.InpR (g.RO + τ) := by unfold InpR; exact Or.inl ⟨by omega, by omega⟩
  have iRO1 : g.InpR (g.RO + (τ + 1)) := by unfold InpR; exact Or.inl ⟨by omega, by omega⟩
  have iCO : g.InpR (g.COFF + τ) := by unfold InpR; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  have iCO1 : g.InpR (g.COFF + (τ + 1)) := by unfold InpR; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  have tRO : μ (g.RO + τ) = (g.ro τ : ℤ) := g.mem_inp hok hμ iRO
  have tRO1 : μ (g.RO + (τ + 1)) = (g.ro (τ + 1) : ℤ) := g.mem_inp hok hμ iRO1
  have tCO : μ (g.COFF + τ) = (g.lo τ : ℤ) := g.mem_inp hok hμ iCO
  have tCO1 : μ (g.COFF + (τ + 1)) = ((g.len τ + g.lo τ : ℕ) : ℤ) := by
    rw [g.mem_inp hok hμ iCO1]
    have : g.len τ + g.lo τ = g.rd (g.COFF + (τ + 1)) := by
      have := hok.hmonoC τ hτ
      simp only [len, lo] at *
      omega
    rw [this]
  have tPA : ∀ k, 6 ≤ k → k < 10 → μ (g.PAR + (10 * τ + k)) = (g.PA τ k : ℤ) := fun k hk6 hk =>
    g.mem_inp hok hμ (hPA k hk6 hk)
  have wRO := hok.hlt _ iRO
  have wRO1 := hok.hlt _ iRO1
  have wCO := hok.hlt _ iCO
  have wCO1 := hok.hlt _ iCO1
  have sRO := hok.hsp _ iRO.inpA
  have sRO1 := hok.hsp _ iRO1.inpA
  have sCO := hok.hsp _ iCO.inpA
  have sCO1 := hok.hsp _ iCO1.inpA
  have sPA : ∀ k, 6 ≤ k → k < 10 → g.PAR + (10 * τ + k) < lim.space := fun k hk6 hk => hok.hsp _ (hPA k hk6 hk).inpA
  have wPA : ∀ k, 6 ≤ k → k < 10 → ((g.PA τ k : ℕ) : ℤ) + 1 ≤ lim.word := fun k hk6 hk => hok.hlt _ (hPA k hk6 hk)
  have eRO : g.ro τ = g.rd (g.RO + τ) := rfl
  have eRO1 : g.ro (τ + 1) = g.rd (g.RO + (τ + 1)) := rfl
  have eCO : g.lo τ = g.rd (g.COFF + τ) := rfl
  have eCO1 : g.lo (τ + 1) = g.rd (g.COFF + (τ + 1)) := rfl
  have tRO1' : μ (g.RO + τ + 1) = (g.ro (τ + 1) : ℤ) := tRO1
  have tCO1' : μ (g.COFF + τ + 1) = ((g.len τ + g.lo τ : ℕ) : ℤ) := tCO1
  have tPA' : ∀ k, 6 ≤ k → k < 10 → μ (g.PAR + 10 * τ + k) = (g.PA τ k : ℤ) := fun k hk6 hk => by
    rw [Nat.add_assoc]; exact tPA k hk6 hk
  have tRO1t : μ (((g.RO : ℤ) + τ + 1).toNat) = (g.ro (τ + 1) : ℤ) := by
    rw [show ((g.RO : ℤ) + τ + 1).toNat = g.RO + τ + 1 by omega]; exact tRO1'
  have tCO1t : μ (((g.COFF : ℤ) + τ + 1).toNat) = ((g.len τ + g.lo τ : ℕ) : ℤ) := by
    rw [show ((g.COFF : ℤ) + τ + 1).toNat = g.COFF + τ + 1 by omega]; exact tCO1'
  have tPt : ∀ k : ℕ, 6 ≤ k → k < 10 → μ (((g.PAR : ℤ) + 10 * τ + (k : ℤ)).toNat) = (g.PA τ k : ℤ) := fun k hk6 hk => by
    rw [show ((g.PAR : ℤ) + 10 * τ + k).toNat = g.PAR + 10 * τ + k by omega]; exact tPA' k hk6 hk
  have tPt2 : ∀ k : ℕ, 6 ≤ k → k < 10 → μ ((((g.PAR + 10 * τ : ℕ) : ℤ) + (k : ℤ)).toNat) = (g.PA τ k : ℤ) := fun k hk6 hk => by
    rw [show (((g.PAR + 10 * τ : ℕ) : ℤ) + (k : ℤ)).toNat = g.PAR + 10 * τ + k by omega]; exact tPA' k hk6 hk
  have tQ6 : μ ((((g.PAR + 10 * τ : ℕ) : ℤ) + 6).toNat) = (g.PA τ 6 : ℤ) := by
    rw [show (((g.PAR + 10 * τ : ℕ) : ℤ) + 6).toNat = g.PAR + 10 * τ + 6 by omega]; exact tPA' 6 (by omega) (by omega)
  have tR6 : μ (((g.PAR : ℤ) + 10 * τ + 6).toNat) = (g.PA τ 6 : ℤ) := by
    rw [show ((g.PAR : ℤ) + 10 * τ + 6).toNat = g.PAR + 10 * τ + 6 by omega]; exact tPA' 6 (by omega) (by omega)
  have tQ7 : μ ((((g.PAR + 10 * τ : ℕ) : ℤ) + 7).toNat) = (g.PA τ 7 : ℤ) := by
    rw [show (((g.PAR + 10 * τ : ℕ) : ℤ) + 7).toNat = g.PAR + 10 * τ + 7 by omega]; exact tPA' 7 (by omega) (by omega)
  have tR7 : μ (((g.PAR : ℤ) + 10 * τ + 7).toNat) = (g.PA τ 7 : ℤ) := by
    rw [show ((g.PAR : ℤ) + 10 * τ + 7).toNat = g.PAR + 10 * τ + 7 by omega]; exact tPA' 7 (by omega) (by omega)
  have tQ8 : μ ((((g.PAR + 10 * τ : ℕ) : ℤ) + 8).toNat) = (g.PA τ 8 : ℤ) := by
    rw [show (((g.PAR + 10 * τ : ℕ) : ℤ) + 8).toNat = g.PAR + 10 * τ + 8 by omega]; exact tPA' 8 (by omega) (by omega)
  have tR8 : μ (((g.PAR : ℤ) + 10 * τ + 8).toNat) = (g.PA τ 8 : ℤ) := by
    rw [show ((g.PAR : ℤ) + 10 * τ + 8).toNat = g.PAR + 10 * τ + 8 by omega]; exact tPA' 8 (by omega) (by omega)
  have tQ9 : μ ((((g.PAR + 10 * τ : ℕ) : ℤ) + 9).toNat) = (g.PA τ 9 : ℤ) := by
    rw [show (((g.PAR + 10 * τ : ℕ) : ℤ) + 9).toNat = g.PAR + 10 * τ + 9 by omega]; exact tPA' 9 (by omega) (by omega)
  have tR9 : μ (((g.PAR : ℤ) + 10 * τ + 9).toNat) = (g.PA τ 9 : ℤ) := by
    rw [show ((g.PAR : ℤ) + 10 * τ + 9).toNat = g.PAR + 10 * τ + 9 by omega]; exact tPA' 9 (by omega) (by omega)
  have sP6 := sPA 6 (by omega) (by omega)
  have wP6 := wPA 6 (by omega) (by omega)
  have sP7 := sPA 7 (by omega) (by omega)
  have wP7 := wPA 7 (by omega) (by omega)
  have sP8 := sPA 8 (by omega) (by omega)
  have wP8 := wPA 8 (by omega) (by omega)
  have sP9 := sPA 9 (by omega) (by omega)
  have wP9 := wPA 9 (by omega) (by omega)
  have hnR : ((g.nR τ : ℕ) : ℤ) = (g.ro (τ + 1) : ℤ) - g.ro τ := by simp only [nR]; omega
  light_set ((g.ro τ : ℕ) : ℤ) using tRO
  light_set ((g.RD0 τ : ℕ) : ℤ) using RD0
  light_set ((g.nR τ : ℕ) : ℤ) using tRO1t, tRO, hnR
  light_set ((g.lo τ : ℕ) : ℤ) using tCO
  light_set ((g.len τ : ℕ) : ℤ) using tCO1t, tCO
  light_set ((g.PAR + 10 * τ : ℕ) : ℤ)
  light_set ((g.bC τ : ℕ) : ℤ) using bC, tQ6, tQ7, tQ8, tQ9, tR6, tR7, tR8, tR9
  light_set ((g.cap τ : ℕ) : ℤ) using cap, tQ6, tQ7, tQ8, tQ9, tR6, tR7, tR8, tR9
  light_set ((g.BR τ : ℕ) : ℤ) using BR, tQ6, tQ7, tQ8, tQ9, tR6, tR7, tR8, tR9
  light_set ((g.nCh τ : ℕ) : ℤ) using nCh, tQ6, tQ7, tQ8, tQ9, tR6, tR7, tR8, tR9
  have hNm := g.tn_meets hok hτ hμ (P := P) (d := d + 1) hN
  light_call hNm with r μ1 ⟨hr, hμ1⟩
  subst hμ1
  rename' μ1 => μm
  subst hr
  light_set ((g.CHKa : ℕ) : ℤ) using CHKa
  light_set ((g.STa τ : ℕ) : ℤ) using STa, CHKa
  light_set ((g.PSa τ : ℕ) : ℤ) using PSa, STa, CHKa
  light_set ((g.RIa τ : ℕ) : ℤ) using RIa, PSa, STa, CHKa
  light_set ((g.MSa τ : ℕ) : ℤ) using MSa, RIa, PSa, STa, CHKa
  light_set ((g.SCa τ : ℕ) : ℤ) using SCa, MSa, RIa, PSa, STa, CHKa
  have hQm := g.chk_meets hok hτ hμ (P := P) (d := d + 1) hQ
  light_call hQm with r μ1 ⟨hr, hch, hfr⟩
  have hcoln := hok.hcoln τ hτ
  have hμ1 : ∀ a, ¬ g.Wg a → μ1 a = g.μ0 a := by
    intro a ha
    rw [hfr a (fun i hi hh => ha (by
      unfold Wg
      have := hcoln i hi
      simp only [CHKa] at hh
      omega)), hμ a ha]
  have hμ1I : ∀ a, g.InpA a → μ1 a = g.μ0 a := fun a ha => hμ1 a (hok.hInW a ha)
  have hbok := g.bP_ok hok hτ hμ1I hch
  have hBm : Meets lim P pB (d + 1) [((g.RD0 τ : ℕ) : ℤ), g.nR τ, g.CO, g.CJ, g.CM, g.nSub, g.CHKa,
      g.nCh τ, g.STa τ, g.RIa τ, g.MSa τ, g.PSa τ] μ1
      (sr2h2qcfkm2SortT (g.nCh τ) (g.nR τ) (g.lenR τ))
      fun r μ' => r = 0 ∧ ((g.bP (lim := lim) τ μ1).S (g.ET τ)).FillI
        ((g.bP (lim := lim) τ μ1).off (g.nR τ)) μ' := by
    have := sr2h2qcfb_meets (P := P) (d := d + 1) (g.bP (lim := lim) τ μ1) hbok hB
    rw [bT_eq] at this
    exact this
  light_call hBm with r μS ⟨hr0, hFill⟩
  have hOutW : ∀ a, ((g.bP (lim := lim) τ μ1).S (g.ET τ)).Out a → g.Wg a := by
    intro a hO
    have hT := g.bP_off_nR (lim := lim) τ μ1
    have hO' : (g.STa τ ≤ a ∧ a < g.STa τ + g.nCh τ + 1) ∨ (g.PSa τ ≤ a ∧ a < g.PSa τ + g.nCh τ) ∨
        (g.RIa τ ≤ a ∧ a < g.RIa τ + ((g.bP (lim := lim) τ μ1).off (g.nR τ))) ∨
        (g.MSa τ ≤ a ∧ a < g.MSa τ + ((g.bP (lim := lim) τ μ1).off (g.nR τ))) := hO
    rw [hT] at hO'
    simp only [STa, PSa, RIa, MSa] at hO'
    unfold Wg
    omega
  have hS0 : ∀ a, g.InpA a → μS a = g.μ0 a := fun a ha => by
    rw [hFill.1 a (fun hO => hok.hInW a ha (hOutW a hO))]
    exact hμ1I a ha
  have hzz := g.zOk hok hτ hlb hpb hkc hFill hS0
  have hqok := g.tcP_ok hok hτ hlb hpb hkc hFill hzz
  have hL1 : (g.tcP (lim := lim) τ lb pb kc μS).lbc (g.nCh τ) = (g.cur (τ + 1)).1 := by subst hlb; rfl
  have hP1 : (g.tcP (lim := lim) τ lb pb kc μS).pbc (g.nCh τ) = (g.cur (τ + 1)).2.1 := by subst hpb; rfl
  have hK1 : (g.tcP (lim := lim) τ lb pb kc μS).kcc (g.nCh τ) = (g.cur (τ + 1)).2.2 := by subst hkc; rfl
  have hTm : Meets lim P pT (d + 1) [((g.RIa τ : ℕ) : ℤ), g.MSa τ, g.STa τ, g.nCh τ, g.RD0 τ, g.cap τ,
      g.BR τ, g.OB, g.nSub, τ, g.LAY, g.PRW, g.KEYS, ((2 * g.nTot τ : ℕ) : ℤ), g.SCa τ, lb, pb, kc, g.SCR]
      μS (sr2h2qcfkm2CT (g.nCh τ) (fun c => (g.Ds τ c).nE) (fun c => (g.Ds τ c).nCs))
      fun r μ' => r = 0 ∧ μ' g.SCR = (((g.cur (τ + 1)).1 : ℕ) : ℤ) ∧
        μ' (g.SCR + 1) = (((g.cur (τ + 1)).2.1 : ℕ) : ℤ) ∧
        μ' (g.SCR + 2) = (((g.cur (τ + 1)).2.2 : ℕ) : ℤ) ∧
        SegN μ' (g.LAY + 4 * lb) (g.layT τ) ∧ SegN μ' (g.PRW + 3 * pb) (g.prwT τ lb) ∧
        SegN μ' (g.KEYS + 6 * kc) (g.keyT τ pb) ∧
        ∀ a, ¬ (g.tcP (lim := lim) τ lb pb kc μS).W a → μ' a = μS a := by
    have := Sr2h2qcfktcP.meets (P := P) (d := d + 1) (g.tcP (lim := lim) τ lb pb kc μS) hqok hT hz hM hW
      hC hK hP hF (by omega)
    rw [tcT_eq] at this
    refine this.mono le_rfl ?_
    rintro r μ' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hL1' : (g.tcP (lim := lim) τ lb pb kc μS).lbc (g.tcP (lim := lim) τ lb pb kc μS).nCh =
      (g.cur (τ + 1)).1 := hL1
    have hP1' : (g.tcP (lim := lim) τ lb pb kc μS).pbc (g.tcP (lim := lim) τ lb pb kc μS).nCh =
      (g.cur (τ + 1)).2.1 := hP1
    have hK1' : (g.tcP (lim := lim) τ lb pb kc μS).kcc (g.tcP (lim := lim) τ lb pb kc μS).nCh =
      (g.cur (τ + 1)).2.2 := hK1
    rw [hL1'] at h2
    rw [hP1'] at h3
    rw [hK1'] at h4
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hLen1 := Sr2h2qcfktcP.layAll_len (g.tcP (lim := lim) τ lb pb kc μS) hqok (g.nCh τ) le_rfl
  have hLen2 := Sr2h2qcfktcP.prwAll_len (g.tcP (lim := lim) τ lb pb kc μS) hqok (g.nCh τ) le_rfl
  have hLen3 := Sr2h2qcfktcP.keyAll_len (g.tcP (lim := lim) τ lb pb kc μS) hqok (g.nCh τ) le_rfl
  have hLen1' : (g.layT τ).length = 4 * ((g.cur (τ + 1)).1 - lb) := by
    rw [hL1] at hLen1
    exact hLen1
  have hLen2' : (g.prwT τ lb).length = 3 * ((g.cur (τ + 1)).2.1 - pb) := by
    rw [hP1] at hLen2
    exact hLen2
  have hLen3' : (g.keyT τ pb).length = 6 * ((g.cur (τ + 1)).2.2 - kc) := by
    rw [hK1] at hLen3
    exact hLen3
  light_call hTm with r μ2 ⟨hr1, h1, h2, h3, h4, h5, h6, hf⟩
  have hfr2 : ∀ a, ¬ g.WR τ lb pb kc a → μ2 a = μm a := by
    intro a ha
    obtain ⟨n1, n2, n3⟩ := g.notWR hok hτ hlb hpb hkc (μS := μS) ha
    rw [hf a n1]
    have e1 : μS a = μ1 a := hFill.1 a n2
    rw [e1, hfr a n3]
  have hpok := g.llP_ok hok hτ hlb hqok hf
  have hPm := (g.llP (lim := lim) τ lb μ2).meets P (d + 1) hpok hL hI (by omega)
  have hRO2 : μ2 (g.RO + τ) = (g.ro τ : ℤ) := by
    rw [hfr2 _ (fun hw => hok.hInW _ iRO.inpA (g.WR_sub_Wg hok hτ hlb hpb hkc hw))]
    exact tRO
  have hRO2' : μ2 (((g.RO : ℤ) + τ).toNat) = (g.ro τ : ℤ) := by
    rw [show ((g.RO : ℤ) + τ).toNat = g.RO + τ by omega]; exact hRO2
  have hpn := g.pre_le_nTot τ (g.nCh τ)
  have hspLI := hok.spLI
  have hcL0 := hok.capL
  have hcm0 := g.cur_mono (show τ ≤ g.nT from hτ.le)
  light_set ((g.ro τ : ℕ) : ℤ) using hRO2, hRO2', LT
  have hT3 : (g.llP (lim := lim) τ lb μ2).T =
      110 * sr2h2qcfcPre (g.ET τ) (g.nTot τ) (g.nCh τ) + 210 * g.nCh τ + 40 := rfl
  light_call hPm using Sr2h2qcllP.T, LT, llP with r3 μ3 ⟨hr3, hS3, hf3⟩
  light_set ((0 : ℕ) : ℤ) using LT
  have hlt := g.llP_tot (lim := lim) τ lb μ2
  have hc1 := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have hcs : (g.cur (τ + 1)).1 = lb + g.nLτ τ := by rw [cur_succ, hlb]
  have hcL := hok.capL
  have hcnt := g.cur_mono (show τ + 1 ≤ g.nT from hτ)
  have hdSI := hok.dSI
  have hdIL := hok.dIL
  have hdIP := hok.dIP
  have hdIK := hok.dIK
  have hdCI := hok.dCI
  have hcP := hok.capP
  have hcK := hok.capK
  have hout : ∀ a, (a < g.LAYI + lb ∨ g.LAYI + lb + g.nLτ τ ≤ a) → μ3 a = μ2 a :=
    fun a ha => hf3 a (by rw [hlt]; exact ha)
  refine ⟨by simp [frame, setLocal], ?_, ?_, ?_, ?_, ?_, ?_, hLen1', hLen2', hLen3', ?_, ?_⟩
  · show μ3 g.SCR = _
    rw [hout _ (by omega)]; exact h1
  · show μ3 (g.SCR + 1) = _
    rw [hout _ (by omega)]; exact h2
  · show μ3 (g.SCR + 2) = _
    rw [hout _ (by omega)]; exact h3
  · exact sr2h2qcl_segN_congr h4 (fun i hi => hout _ (by omega))
  · exact sr2h2qcl_segN_congr h5 (fun i hi => hout _ (by omega))
  · exact sr2h2qcl_segN_congr h6 (fun i hi => hout _ (by omega))
  · rw [← g.llP_acc (lim := lim) τ lb μ2]; exact hS3
  · intro a ha
    show μ3 a = _
    rw [hout a (by unfold WR at ha; push Not at ha; omega)]
    exact hfr2 a ha

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the tau loop (`ModSr2Hub2PlanQCoreFRamKTau12`)

Prefix `sr2h2qcfkt`. `sr2h2qcfktBody pR` is the body of part K: args `[0 RD, 1 RO, 2 nT, 3 PAR, 4 CW, 5 COFF,
6 CO, 7 CJ, 8 CM, 9 n, 10 nSub, 11 OB, 12 KEYS, 13 PRW, 14 LAY, 15 CNT, 16 SCR, 17 LAYI]`, locals `18 tau, 19 lb,
20 pb, 21 kc, 22 r`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfktLoopBody (pR : ℕ) : Stmt :=
  .call pR [v 0, v 1, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 16, v 18, v 19,
    v 20, v 21, v 17] 22 ;;
  .set 19 (M (v 16)) ;;
  .set 20 (M (v 16 +' k 1)) ;;
  .set 21 (M (v 16 +' k 2))

def sr2h2qcfktBody (pR : ℕ) : Stmt :=
  .set 19 (k 0) ;;
  .set 20 (k 0) ;;
  .set 21 (k 0) ;;
  .for 18 (v 2) (sr2h2qcfktLoopBody pR) ;;
  .store (v 15) (v 21) ;;
  .set 0 (k 0)

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

/-- The local variables of the body. -/
def Lm (τ lb pb kc x : ℤ) : List ℤ :=
  [(g.RD : ℤ), g.RO, g.nT, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB, g.KEYS, g.PRW, g.LAY,
    g.CNT, g.SCR, g.LAYI, τ, lb, pb, kc, x]

/-- The loop invariant. -/
def Inv (j : ℕ) (σ : State) : Prop :=
  (∃ x, σ.loc = frame (g.Lm j (g.cur j).1 (g.cur j).2.1 (g.cur j).2.2 x)) ∧
  (∀ a, ¬ g.Wg a → σ.mem a = g.μ0 a) ∧ SegN σ.mem g.LAY (g.layG j) ∧
  SegN σ.mem g.PRW (g.prwG j) ∧ SegN σ.mem g.KEYS (g.keyG j) ∧ SegN σ.mem g.LAYI (g.layIG j) ∧
  (g.layG j).length = 4 * (g.cur j).1 ∧ (g.prwG j).length = 3 * (g.cur j).2.1 ∧
  (g.keyG j).length = 6 * (g.cur j).2.2 ∧ (g.layIG j).length = (g.cur j).1

set_option maxHeartbeats 16000000 in
theorem loop_round (hok : g.Ok lim) {j : ℕ} (hj : j < g.nT)
    {P : Program} {d pR pN pQ pB pT pL pI pZ pM pW pC pK pP pF : ℕ}
    (hR : P[pR]? = some (sr2h2qcfktrBody pN pQ pB pT pL))
    (hL : P[pL]? = some (sr2h2qcllBody pI)) (hI : P[pI]? = some sr2h2qcliBody)
    (hN : P[pN]? = some sr2h2qcfktnBody) (hQ : P[pQ]? = some sr2h2qcfkqBody)
    (hB : P[pB]? = some sr2h2qcfbBody) (hT : P[pT]? = some (sr2h2qcfktcBody pZ))
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 4 ≤ lim.depth) (σ : State) (hI : g.Inv j σ) :
    Ends lim P d (sr2h2qcfktLoopBody pR) σ (g.RT j + 100) fun σ' =>
      σ'.loc 18 = j ∧ g.Inv (j + 1) { σ' with loc := Function.update σ'.loc 18 ((j : ℤ) + 1) } := by
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨⟨x, hl⟩, F1, F2, F3, F4, F5, G1, G2, G3, G4⟩ := hI
  dsimp only at hl F1 F2 F3 F4
  subst hl
  unfold sr2h2qcfktLoopBody
  have hbigτ := hok.hword j hj
  unfold BIG at hbigτ
  push_cast at hbigτ
  have hnn : (0 : ℤ) ≤ (g.n : ℤ) * g.nSub := by positivity
  have hsw := hok.sw
  have h100 := hok.c100
  have hfit := hok.fit j hj
  have hc := g.cur_mono (show j + 1 ≤ g.nT from hj)
  have hcL := hok.capL
  have hcP := hok.capP
  have hcK := hok.capK
  have hspS := hok.spSCR
  have hm1 := g.cur_mono (show j ≤ j + 1 by omega)
  have hc0 := g.cur_mono (show j ≤ g.nT by omega)
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  have hRm := g.round_meets hok hj (lb := (g.cur j).1) (pb := (g.cur j).2.1) (kc := (g.cur j).2.2)
    rfl rfl rfl F1 (P := P) (d := d + 1) hR hL hI hN hQ hB hT hz hM hW hC hK hP hF (by omega)
  light_call hRm using Lm with r μ1 ⟨hr, h1, h2, h3, S1, S2, S3, L1, L2, L3, S4, hf⟩
  have e1 : μ1 (((g.SCR : ℤ) + 1).toNat) = (((g.cur (j + 1)).2.1 : ℕ) : ℤ) := by
    rw [show ((g.SCR : ℤ) + 1).toNat = g.SCR + 1 by omega]; exact h2
  have e2 : μ1 (((g.SCR : ℤ) + 2).toNat) = (((g.cur (j + 1)).2.2 : ℕ) : ℤ) := by
    rw [show ((g.SCR : ℤ) + 2).toNat = g.SCR + 2 by omega]; exact h3
  have wc : (g.cur (j + 1)).1 ≤ g.LayCap := (hc.1).trans hcL
  have wc2 : (g.cur (j + 1)).2.1 ≤ g.PrwCap := (hc.2.1).trans hcP
  have wc3 : (g.cur (j + 1)).2.2 ≤ g.KeyCap := (hc.2.2).trans hcK
  light_set (((g.cur (j + 1)).1 : ℕ) : ℤ) using Lm, h1
  light_set (((g.cur (j + 1)).2.1 : ℕ) : ℤ) using Lm, e1
  light_set (((g.cur (j + 1)).2.2 : ℕ) : ℤ) using Lm, e2
  subst hr
  have dSI := hok.dSI
  have dIL := hok.dIL
  have dIP := hok.dIP
  have dIK := hok.dIK
  refine ⟨by simp [frame, setLocal, Lm], ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]
    simp [setLocal, Lm]
  · intro a ha
    show μ1 a = _
    rw [hf a (fun hw => ha (g.WR_sub_Wg hok hj rfl rfl rfl hw))]
    exact F1 a ha
  · show SegN μ1 g.LAY (g.layG (j + 1))
    rw [layG_succ]
    refine sr2h2qcfkz_segN_append (sr2h2qcfw_segN_congr F2 (fun i hi => ?_)) ?_
    · rw [G1] at hi
      have := hok.dSL
      have := hok.dLP
      have := hok.dLK
      rw [hf _ (by unfold WR; omega)]
    · rw [G1]; exact S1
  · show SegN μ1 g.PRW (g.prwG (j + 1))
    rw [prwG_succ]
    refine sr2h2qcfkz_segN_append (sr2h2qcfw_segN_congr F3 (fun i hi => ?_)) ?_
    · rw [G2] at hi
      have := hok.dSP
      have := hok.dLP
      have := hok.dPK
      rw [hf _ (by unfold WR; omega)]
    · rw [G2]; exact S2
  · show SegN μ1 g.KEYS (g.keyG (j + 1))
    rw [keyG_succ]
    refine sr2h2qcfkz_segN_append (sr2h2qcfw_segN_congr F4 (fun i hi => ?_)) ?_
    · rw [G3] at hi
      have := hok.dSK
      have := hok.dLK
      have := hok.dPK
      rw [hf _ (by unfold WR; omega)]
    · rw [G3]; exact S3
  · show SegN μ1 g.LAYI (g.layIG (j + 1))
    rw [layIG_succ]
    refine sr2h2qcfkz_segN_append (sr2h2qcl_segN_congr F5 (fun i hi => ?_)) ?_
    · rw [G4] at hi
      rw [hf _ (by unfold WR; omega)]
    · rw [G4]; exact S4
  · rw [layG_succ, List.length_append, G1, L1]; omega
  · rw [prwG_succ, List.length_append, G2, L2]; omega
  · rw [keyG_succ, List.length_append, G3, L3]; omega
  · rw [layIG_succ, List.length_append, G4, g.layIT_length, cur_succ]

end Sr2h2qcfkG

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
# Hub planner core, stage F, part K: the body (`ModSr2Hub2PlanQCoreFRamKTau13`)

Prefix `sr2h2qcfkt`. `body_meets`: the program `sr2h2qcfktBody` writes the three output arrays and `CNT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfkG
variable {lim : Limits} (g : Sr2h2qcfkG)

/-- The time of the body. -/
def BT : ℕ := ∑ τ ∈ Finset.range g.nT, (g.RT τ + 108) + 100

set_option maxHeartbeats 16000000 in
theorem body_meets (hok : g.Ok lim) (hnT : (g.nT : ℤ) ≤ lim.word)
    {P : Program} {d pi pR pN pQ pB pT pL pI pZ pM pW pC pK pP pF : ℕ}
    (hp : P[pi]? = some (sr2h2qcfktBody pR))
    (hR : P[pR]? = some (sr2h2qcfktrBody pN pQ pB pT pL))
    (hL : P[pL]? = some (sr2h2qcllBody pI)) (hI : P[pI]? = some sr2h2qcliBody)
    (hN : P[pN]? = some sr2h2qcfktnBody) (hQ : P[pQ]? = some sr2h2qcfkqBody)
    (hB : P[pB]? = some sr2h2qcfbBody) (hT : P[pT]? = some (sr2h2qcfktcBody pZ))
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 4 ≤ lim.depth) {μ : ℕ → ℤ} (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a) :
    Meets lim P pi d [(g.RD : ℤ), g.RO, g.nT, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB,
      g.KEYS, g.PRW, g.LAY, g.CNT, g.SCR, g.LAYI] μ g.BT
      fun r μ' => r = 0 ∧ μ' g.CNT = (((g.cur g.nT).2.2 : ℕ) : ℤ) ∧
        SegN μ' g.LAY (g.layG g.nT) ∧ SegN μ' g.PRW (g.prwG g.nT) ∧ SegN μ' g.KEYS (g.keyG g.nT) ∧
        SegN μ' g.LAYI (g.layIG g.nT) ∧ ∀ a, ¬ g.Wg a → μ' a = g.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfktBody
  have hsw := hok.sw
  have h100 := hok.c100
  rw [show frame [(g.RD : ℤ), g.RO, g.nT, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB,
      g.KEYS, g.PRW, g.LAY, g.CNT, g.SCR, g.LAYI] = frame (g.Lm 0 0 0 0 0) from by
    funext j
    simp only [frame, Lm]
    by_cases hj : j < 23
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]]
  light_set ((0 : ℕ) : ℤ) using BT
  light_set ((0 : ℕ) : ℤ) using BT
  light_set ((0 : ℕ) : ℤ) using BT
  have hst : frame (setLocal (setLocal (setLocal (g.Lm 0 0 0 0 0) 19 ((0 : ℕ) : ℤ)) 20 ((0 : ℕ) : ℤ)) 21
      ((0 : ℕ) : ℤ)) = frame (g.Lm ((0 : ℕ) : ℤ) (g.cur 0).1 (g.cur 0).2.1 (g.cur 0).2.2 0) := by
    simp [Lm, setLocal, cur]
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 18 (v 2) (sr2h2qcfktLoopBody pR))
      ⟨frame (g.Lm ((0 : ℕ) : ℤ) (g.cur 0).1 (g.cur 0).2.1 (g.cur 0).2.2 0), μ⟩
      (∑ τ ∈ Finset.range g.nT, (g.RT τ + 108) + 6)
      (fun σ => g.Inv g.nT σ ∧ σ.loc 18 = g.nT) := by
    refine sr2h2qcfkl_forVar (fun j σ => g.Inv j σ ∧ j ≤ g.nT) g.nT (fun j => g.RT j + 100) ?_ ?_ ?_ ?_ hnT ?_
    rotate_left 4
    · have h1 : ∑ j ∈ Finset.range g.nT, ((v 2).cost + (g.RT j + 100) + 7) ≤
          ∑ τ ∈ Finset.range g.nT, (g.RT τ + 108) :=
        Finset.sum_le_sum (fun j _ => by simp [Expr.cost]; omega)
      simp only [Expr.cost] at h1 ⊢
      omega
    · refine ⟨⟨⟨0, ?_⟩, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Nat.zero_le _⟩
      · rw [update_frame_setLocal]
        simp [setLocal, Lm, cur]
      · intro i hi; simp [layG] at hi
      · intro i hi; simp [prwG] at hi
      · intro i hi; simp [keyG] at hi
      · intro i hi; simp [layIG] at hi
      · simp [layG, cur]
      · simp [prwG, cur]
      · simp [keyG, cur]
      · simp [layIG, cur]
    · rintro j σ hj h18 ⟨hIv, hjn⟩
      refine ((g.loop_round hok hj hR hL hI hN hQ hB hT hz hM hW hC hK hP hF hd σ hIv).mono le_rfl ?_)
      rintro σ' ⟨h1, h2⟩
      exact ⟨h1, h2, by omega⟩
    · rintro σ h18 ⟨hIv, -⟩
      exact ⟨hIv, h18⟩
    · rintro j σ hj h18 ⟨⟨⟨x, hl⟩, -⟩, -⟩
      have h3 : σ.loc 2 = (g.nT : ℤ) := by rw [hl]; simp [frame, Lm]
      simp [Expr.Safe, Expr.val, h3]
  light_piece hloop using BT with σ ⟨⟨⟨x, hl⟩, F1, F2, F3, F4, F5, G1, G2, G3, G4⟩, h18⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl F1 F2 F3 F4 F5
  subst hl
  have dCI := hok.dCI
  have dCS := hok.dCS
  have dCL := hok.dCL
  have dCP := hok.dCP
  have dCK := hok.dCK
  have hspC := hok.spC
  have hcK := hok.capK
  have hcL := hok.capL
  have hcP := hok.capP
  have hbigτ : ∀ τ < g.nT, ((g.BIG τ : ℕ) : ℤ) ≤ lim.word := hok.hword
  light_store g.CNT (((g.cur g.nT).2.2 : ℕ) : ℤ) using BT, Lm
  light_set ((0 : ℕ) : ℤ) using BT
  refine ⟨by simp [frame, Lm], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
  · refine sr2h2qcfw_segN_congr F2 (fun i hi => ?_)
    rw [G1] at hi
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · rfl
  · refine sr2h2qcfw_segN_congr F3 (fun i hi => ?_)
    rw [G2] at hi
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · rfl
  · refine sr2h2qcfw_segN_congr F4 (fun i hi => ?_)
    rw [G3] at hi
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · rfl
  · refine sr2h2qcfw_segN_congr F5 (fun i hi => ?_)
    rw [G4] at hi
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · rfl
  · intro a ha
    simp only [Function.update_apply]
    have : a ≠ g.CNT := fun h => ha (by unfold Wg; omega)
    rw [if_neg (by simpa using this)]
    exact F1 a ha

end Sr2h2qcfkG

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
# Part K, the bridge: the tag of a layer (`ModSr2Hub2PlanQCoreFRamKM12`)

Prefix `sr2h2qcfkm2`. `Sr2h2qcfkm2Blk.tg_eq`: `D.tg t = Fr.outer (layer t).1`, for `t < nL`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem Sr2h2qcfkm2Blk.acc_lays {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    D.acc.map (fun p => (sr2hpcRows E sub Fr lab τ)[p.1]?) =
      (sr2h2qcfkLays E sub Fr lab τ c).map some := by
  rw [sr2h2qcfkl2_lays_eq E sub Fr lab τ c h.hs]
  set R := sr2hpcRows E sub Fr lab τ
  have e1 : D.acc.map (fun p => R[p.1]?) = D.acc.flatMap fun p => [R[p.1]?] := by
    rw [List.map_eq_flatMap]
  have e2 : (R.filter fun x => decide (0 < sr2hp2cMass E sub Fr lab τ c x)).map some =
      (R.filter fun x => decide (0 < sr2hp2cMass E sub Fr lab τ c x)).flatMap fun x => [some x] := by
    rw [List.map_eq_flatMap]
  rw [e1, e2, h.acc_eq, sr2h2qcfkm2_flatMap_filter, List.flatMap_map,
    sr2h2qcfkm2_flatMap_filter]
  have h2 := sr2h2qcfkm2_range_flatMap R (fun o => o.elim [] fun x =>
    if 0 < sr2hp2cMass E sub Fr lab τ c x then [some x] else [])
  simp only [Option.elim_some] at h2
  simp only [decide_eq_true_eq]
  refine Eq.trans ?_ h2
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [show R[i]? = some (R[i]'hi') from List.getElem?_eq_getElem hi', Option.elim_some,
    h.mass_eq i hi']

theorem Sr2h2qcfkm2Blk.tg_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (t : ℕ) (ht : t < (sr2h2qcfkLays E sub Fr lab τ c).length) :
    D.tg t = Fr.outer ((sr2h2qcfkLays E sub Fr lab τ c)[t]'ht).1 := by
  have ha := h.acc_lays
  have hnL := h.lays_len
  have hta : t < D.acc.length := by simpa [Sr2h2qcfkzD.nL] using (by omega : t < D.nL)
  have h1 := congrArg (fun l => l[t]?) ha
  simp only [List.getElem?_map, List.getElem?_eq_getElem hta, List.getElem?_eq_getElem ht,
    Option.map_some] at h1
  have h2 := Option.some.inj h1
  have hm2 : ∀ p ∈ D.acc, p.1 < (sr2hpcRows E sub Fr lab τ).length := by
    intro p hp
    rw [h.acc_eq] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    obtain ⟨⟨i, hi, he⟩, -⟩ := hp
    rw [← he]; exact hi
  have hi : (D.acc[t]'hta).1 < (sr2hpcRows E sub Fr lab τ).length := hm2 _ (List.getElem_mem hta)
  rw [List.getElem?_eq_getElem hi] at h2
  unfold Sr2h2qcfkzD.tg
  rw [List.getD_eq_getElem _ _ hta, h.htg _ hi]
  have := Option.some.inj h2
  rw [this]

end Geo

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
# Part K, the bridge: the key words of a block (`ModSr2Hub2PlanQCoreFRamKM14`)

Prefix `sr2h2qcfkm2`. `sr2h2qcfkm2KW τ cc pb`: the key words (6 per key) of the keys `(τ, b, cr, cc)` of the
Spec (`sr2h2qcfk_keys_eq`) with `rowLo = pb + cr * bR`; `Sr2h2qcfkm2Blk.k6_eq`: `D.K6 pb = KW τ (2c) pb ++ KW τ (2c+1) pb`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The tag of chunk `cr` of the half `cc` (as in `sr2h2qcfk_keys_eq`). -/
noncomputable def sr2h2qcfkm2Tag (τ cc cr : ℕ) : Option (Fin Fr.F.nOut) :=
  (if (((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).drop (cr * sr2hpcBR (sr2hpcParT E lab τ))).take
      (sr2hpcBR (sr2hpcParT E lab τ))).sum = 0 then none else
    ((sr2h2qcfkLays E sub Fr lab τ (cc / 2)).drop
      ((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).take (cr * sr2hpcBR (sr2hpcParT E lab τ))).sum).head?).map
    fun x => Fr.outer x.1

/-- The key words of `(τ, cc)` with the packed-row offset `pb`. -/
noncomputable def sr2h2qcfkm2KW (τ cc pb : ℕ) : List ℕ :=
  (List.range (sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ (cc / 2)) (sr2hpcBR (sr2hpcParT E lab τ)))).flatMap
    fun cr => (sr2h2qcfkm2Tag E sub Fr lab τ cc cr).elim []
      fun b => [τ, b.val, cr, cc, pb + cr * sr2hpcBR (sr2hpcParT E lab τ),
        (sr2hp2cRowsK E sub Fr lab τ cr cc).length]

variable {E sub Fr lab}

theorem Sr2h2qcfkm2Blk.rowsK_len {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (cr cc : ℕ) (hcc : cc / 2 = c) :
    (sr2hp2cRowsK E sub Fr lab τ cr cc).length = min D.BR (D.nCs - cr * D.BR) := by
  unfold sr2hp2cRowsK sr2hpcCh
  rw [hcc, List.length_take, List.length_drop, h.hBR]
  have h1 := sr2h2qcfk_cs_eq E sub Fr lab τ c
  have h2 : (sr2hp2cRowPcs E sub Fr lab τ c).length = D.nCs := by
    unfold Sr2h2qcfkzD.nCs; rw [h.Cs_eq, ← h1]; simp
  rw [h2]

theorem Sr2h2qcfkm2Blk.W_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (cc ccw : ℕ) (hcc : cc / 2 = c) (hcd : ccw = cc) (pb : ℕ) :
    sr2h2qcfkzK6 (sr2h2qcfkeWords D.Cs D.BR D.tg D.τ ccw D.nCh) pb D.BR D.nCs =
      sr2h2qcfkm2KW E sub Fr lab τ cc pb := by
  subst hcc
  rw [sr2h2qcfkm2_k6_words]
  unfold sr2h2qcfkm2KW
  have hn : D.nCh = sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ (cc / 2)) (sr2hpcBR (sr2hpcParT E lab τ)) := by
    unfold Sr2h2qcfkzD.nCh sr2hpcNCh Sr2h2qcfkzD.nCs
    rw [h.Cs_eq, h.hBR]
  rw [hn]
  refine List.flatMap_congr fun cr _ => ?_
  have hcs : D.Cs = sr2h2qcfkCs E sub Fr lab τ (cc / 2) := h.Cs_eq
  unfold sr2h2qcfkm2Tag
  rw [h.hτ, hcd, h.hBR, hcs]
  by_cases hw : sr2h2qcfkeWin (sr2h2qcfkCs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ)) cr = 0
  · have hw' : (((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).drop (cr * sr2hpcBR (sr2hpcParT E lab τ))).take
      (sr2hpcBR (sr2hpcParT E lab τ))).sum = 0 := hw
    simp [hw, hw']
  · have hw' : ¬ (((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).drop (cr * sr2hpcBR (sr2hpcParT E lab τ))).take
      (sr2hpcBR (sr2hpcParT E lab τ))).sum = 0 := hw
    have hle := sr2h2qcfke_pre_win_le (sr2h2qcfkCs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ)) cr
    have hsum : (sr2h2qcfkCs E sub Fr lab τ (cc / 2)).sum = D.nL := by rw [← hcs]; exact D.Cs_sum h.good
    have hlen := h.lays_len
    have hpre : ((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).take (cr * sr2hpcBR (sr2hpcParT E lab τ))).sum <
        (sr2h2qcfkLays E sub Fr lab τ (cc / 2)).length := by
      simp only [sr2h2qcfkeWin, sr2h2qcfkePre] at hle
      have : 0 < (((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).drop (cr * sr2hpcBR (sr2hpcParT E lab τ))).take
        (sr2hpcBR (sr2hpcParT E lab τ))).sum := Nat.pos_of_ne_zero hw'
      omega
    simp only [hw', if_false, sr2h2qcfkePre]
    rw [List.head?_drop, List.getElem?_eq_getElem hpre]
    simp only [Option.map_some, Option.elim_some]
    rw [if_neg hw, h.tg_eq _ hpre, h.rowsK_len cr cc rfl, h.hBR]

theorem Sr2h2qcfkm2Blk.k6_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (pb : ℕ) :
    D.K6 pb = sr2h2qcfkm2KW E sub Fr lab τ (2 * c) pb ++ sr2h2qcfkm2KW E sub Fr lab τ (2 * c + 1) pb := by
  unfold Sr2h2qcfkzD.K6 Sr2h2qcfkzD.W0 Sr2h2qcfkzD.W1
  rw [h.W_eq (2 * c) D.cc (by omega) h.hcc pb, h.W_eq (2 * c + 1) (D.cc + 1) (by omega) (by rw [h.hcc]) pb]

end Geo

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
# Part K, the bridge: keys (`ModSr2Hub2PlanQCoreFRamKM16`)

Prefix `sr2h2qcfkm2`. `sr2h2qcfkm2_bridge_key`, `sr2h2qcfkm2_bridge_cnt`, and the combined `sr2h2qcfkm2_bridge`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_filterMap_flatMap {α β γ : Type*} (g : α → Option β) (w : β → List γ) :
    ∀ l : List α, (l.filterMap g).flatMap w = l.flatMap fun x => (g x).elim [] w
  | [] => by simp
  | x :: t => by
    cases hg : g x <;> simp [List.filterMap_cons, hg, sr2h2qcfkm2_filterMap_flatMap g w t]

theorem sr2h2qcfkm2_range_two {β : Type*} (F : ℕ → List β) (n : ℕ) :
    (List.range (2 * n)).flatMap F = (List.range n).flatMap fun c => F (2 * c) ++ F (2 * c + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ (n := 2 * n + 1), List.range_succ (n := 2 * n),
      List.flatMap_append, List.flatMap_append, ih, List.range_succ (n := n), List.flatMap_append]
    simp

theorem sr2h2qcfkm2_finRange_flatMap {β : Type*} (n : ℕ) (G : ℕ → List β) :
    (List.finRange n).flatMap (fun τ : Fin n => G τ.val) = (List.range n).flatMap G := by
  have : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [← this, List.flatMap_map]

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

variable {E sub Fr lab}

/-- **Bridge, keys.** -/
theorem sr2h2qcfkm2_bridge_key (Ds : ℕ → ℕ → Sr2h2qcfkzD)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)) :
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c =>
        (Ds τ c).K6 (sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nCs) τ c)) =
      sr2h2qcfkKeyW E sub Fr lab := by
  set Cur := sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nCs) with hCur
  -- the RHS in terms of `KW`
  have hrow : ∀ τ < lab.nT, ∀ cc < 2 * sr2h2qcfkm2N E sub Fr lab τ,
      sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (τ, cc / 2)) = Cur τ (cc / 2) := by
    intro τ hτ cc hcc
    unfold sr2h2qcfkRowOff
    rw [sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_idxOf _ _ τ (cc / 2) hτ (by omega)]
    rw [← sr2h2qcfkm2_TC_eq]
    exact sr2h2qcfkm2_cur_eq Ds _ (fun τ c => (Ds τ c).nCs) hblk
      (fun τ hτ c hc => sr2h2qcfkm2_NR_eq (hblk τ hτ c hc)) τ (cc / 2) hτ (by omega)
  have hkey : ∀ τ : Fin lab.nT, ∀ cc < 2 * sr2h2qcfkm2N E sub Fr lab τ.val,
      ((List.range (sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ.val (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ.val)))).filterMap fun cr =>
        (sr2h2qcfkm2Tag E sub Fr lab τ.val cc cr).map fun b => (τ, b, cr, cc)).flatMap (fun k =>
        [k.1.val, k.2.1.val, k.2.2.1, k.2.2.2,
         sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2)) +
           k.2.2.1 * sr2hpcBR (sr2hpcParT E lab k.1.val),
         (sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2).length]) =
      sr2h2qcfkm2KW E sub Fr lab τ.val cc (Cur τ.val (cc / 2)) := by
    intro τ cc hcc
    rw [sr2h2qcfkm2_filterMap_flatMap]
    unfold sr2h2qcfkm2KW
    refine List.flatMap_congr fun cr _ => ?_
    cases hT : sr2h2qcfkm2Tag E sub Fr lab τ.val cc cr with
    | none => simp
    | some b => simp [hrow τ.val τ.isLt cc hcc]
  have e : (List.finRange lab.nT).flatMap (fun τ : Fin lab.nT =>
      (List.range (2 * sr2h2qcfkm2N E sub Fr lab τ.val)).flatMap fun cc =>
        ((List.range (sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ.val (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ.val)))).filterMap fun cr =>
        (sr2h2qcfkm2Tag E sub Fr lab τ.val cc cr).map fun b => (τ, b, cr, cc)).flatMap (fun k =>
        [k.1.val, k.2.1.val, k.2.2.1, k.2.2.2,
         sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2)) +
           k.2.2.1 * sr2hpcBR (sr2hpcParT E lab k.1.val),
         (sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2).length])) =
      (List.finRange lab.nT).flatMap fun τ : Fin lab.nT =>
        (List.range (2 * sr2h2qcfkm2N E sub Fr lab τ.val)).flatMap fun cc =>
          sr2h2qcfkm2KW E sub Fr lab τ.val cc (Cur τ.val (cc / 2)) :=
    List.flatMap_congr fun τ _ => List.flatMap_congr fun cc hcc => hkey τ cc (List.mem_range.1 hcc)
  unfold sr2h2qcfkKeyW
  rw [sr2h2qcfk_keys_eq]
  simp only [List.flatMap_assoc]
  refine Eq.trans ?_ e.symm
  rw [sr2h2qcfkm2_finRange_flatMap lab.nT (fun τ => (List.range (2 * sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun cc =>
    sr2h2qcfkm2KW E sub Fr lab τ cc (Cur τ (cc / 2)))]
  refine List.flatMap_congr fun τ hτ => ?_
  rw [sr2h2qcfkm2_range_two]
  refine List.flatMap_congr fun c hc => ?_
  rw [(hblk τ (List.mem_range.1 hτ) c (List.mem_range.1 hc)).k6_eq]
  have h1 : 2 * c / 2 = c := by omega
  have h2 : (2 * c + 1) / 2 = c := by omega
  rw [h1, h2]

end Geo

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
# Part K, the bridge: the key count and the combined statement (`ModSr2Hub2PlanQCoreFRamKM17`)

Prefix `sr2h2qcfkm2`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_len_dbl (m : ℕ) (N : ℕ → ℕ) (f : ℕ → ℕ → List ℕ) :
    ((List.range m).flatMap fun τ => (List.range (N τ)).flatMap fun c => f τ c).length =
      ∑ τ ∈ Finset.range m, ∑ c ∈ Finset.range (N τ), (f τ c).length := by
  simp only [List.length_flatMap, List.map_map, Function.comp_def, sr2h2qcfkm2_list_sum_range]

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

/-- **Bridge, key count.** -/
theorem sr2h2qcfkm2_bridge_cnt (Ds : ℕ → ℕ → Sr2h2qcfkzD)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)) :
    ∑ τ ∈ Finset.range lab.nT, ∑ c ∈ Finset.range (sr2h2qcfkm2N E sub Fr lab τ), 2 * (Ds τ c).nk0 =
      (sr2hp2cKeys E sub Fr lab).length := by
  have h := congrArg List.length (sr2h2qcfkm2_bridge_key Ds hblk)
  rw [sr2h2qcfkm2_len_dbl] at h
  have h2 : (sr2h2qcfkKeyW E sub Fr lab).length = 6 * (sr2hp2cKeys E sub Fr lab).length := by
    unfold sr2h2qcfkKeyW
    rw [List.length_flatMap]
    simp [List.sum_const_nat, mul_comm]
  have h3 : ∑ τ ∈ Finset.range lab.nT, ∑ c ∈ Finset.range (sr2h2qcfkm2N E sub Fr lab τ),
      ((Ds τ c).K6 (sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nCs) τ c)).length =
      6 * ∑ τ ∈ Finset.range lab.nT, ∑ c ∈ Finset.range (sr2h2qcfkm2N E sub Fr lab τ), 2 * (Ds τ c).nk0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold Sr2h2qcfkzD.K6
    rw [List.length_append, sr2h2qcfkz_k6_len, sr2h2qcfkz_k6_len]
    have h0 : (Ds τ c).W0.length = 4 * (Ds τ c).nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
    have h1 : (Ds τ c).W1.length = 4 * (Ds τ c).nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
    rw [h0, h1]; omega
  omega

/-- **THE BRIDGE** (`sr2h2qcfkm2_bridge`). Let `N τ = sr2h2qcfkm2N E sub Fr lab τ` (`= NCh cols bC`), `Ds τ c : Sr2h2qcfkzD`
the pure block data of the tau-loop program, with `Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)` for all `τ < lab.nT`,
`c < N τ` (fields: row order sorted, `0 < bC`, `D.Good`, `D.Rs.zip D.Ms = sr2h2qcfkpBucket cells nR` where
`cells i = sr2h2qcfkm2Cells ..` are the masses of the cells of row `i` in chunk `c`, `D.rw i 0..3` the row words
`(R.1, R.2, D.1, D.2)`, `D.tgR i = Fr.outer (R, D)`, `cap`, `BR`, `τ`, `cc = 2c`). Then with the cursors
`Cur f τ c = Σ_{τ'<τ} Σ_{c'<N τ'} f τ' c' + Σ_{c'<c} f τ c'` (`sr2h2qcfkm2Cur`):
the appended lists `(range nT).flatMap fun τ => (range (N τ)).flatMap fun c => X τ c` of
`(Ds τ c).Ly`, `(Ds τ c).Prw (Cur nL τ c)`, `(Ds τ c).K6 (Cur nCs τ c)` equal `sr2h2qcfkLayW`, `sr2h2qcfkPrwW`,
`sr2h2qcfkKeyW`, and `Σ_τ Σ_c 2 nk0 = |sr2hp2cKeys|`. -/
theorem sr2h2qcfkm2_bridge (Ds : ℕ → ℕ → Sr2h2qcfkzD)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)) :
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c => (Ds τ c).Ly) =
      sr2h2qcfkLayW E sub Fr lab ∧
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c =>
        (Ds τ c).Prw (sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nL) τ c)) =
      sr2h2qcfkPrwW E sub Fr lab ∧
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c =>
        (Ds τ c).K6 (sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nCs) τ c)) =
      sr2h2qcfkKeyW E sub Fr lab ∧
    ∑ τ ∈ Finset.range lab.nT, ∑ c ∈ Finset.range (sr2h2qcfkm2N E sub Fr lab τ), 2 * (Ds τ c).nk0 =
      (sr2hp2cKeys E sub Fr lab).length :=
  ⟨sr2h2qcfkm2_bridge_lay Ds hblk, sr2h2qcfkm2_bridge_prw Ds hblk, sr2h2qcfkm2_bridge_key Ds hblk,
    sr2h2qcfkm2_bridge_cnt Ds hblk⟩

end Geo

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
# Hub planner core, stage F, part K: the final statement (`ModSr2Hub2PlanQCoreFRamKTau14`)

Prefix `sr2h2qcfkt`. Cursors against `sr2h2qcfkm2Cur`, the three output lists against the spec through the bridge.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Fin
variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

/-- The geometry-tied hypotheses of the body. -/
structure Sr2h2qcfkBodyOK (lim : Limits) (g : Sr2h2qcfkG) (E : Sr2PlanEnv) {nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub) : Prop where
  ok : g.Ok lim
  hnT : g.nT = lab.nT
  hnTw : (g.nT : ℤ) ≤ lim.word
  hN : ∀ τ < g.nT, g.nCh τ = sr2h2qcfkm2N E sub Fr lab τ
  hblk : ∀ τ < g.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ,
    Sr2h2qcfkm2Blk E sub Fr lab τ c (g.Ds τ c)

namespace Sr2h2qcfkG

theorem cur_eq (g : Sr2h2qcfkG) (N : ℕ → ℕ) (hN : ∀ τ < g.nT, g.nCh τ = N τ) :
    ∀ t ≤ g.nT, (g.cur t).1 = ∑ τ' ∈ Finset.range t, ∑ c ∈ Finset.range (N τ'), (g.Ds τ' c).nL ∧
      (g.cur t).2.1 = ∑ τ' ∈ Finset.range t, ∑ c ∈ Finset.range (N τ'), (g.Ds τ' c).nCs ∧
      (g.cur t).2.2 = ∑ τ' ∈ Finset.range t, ∑ c ∈ Finset.range (N τ'), 2 * (g.Ds τ' c).nk0
  | 0, _ => by simp [cur]
  | t + 1, h => by
    obtain ⟨h1, h2, h3⟩ := cur_eq g N hN t (by omega)
    have e := hN t (by omega)
    rw [cur_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [nLτ, nCsτ, nkτ, e]
    omega

theorem layG_eq (g : Sr2h2qcfkG) (N : ℕ → ℕ) (hN : ∀ τ < g.nT, g.nCh τ = N τ) :
    g.layG g.nT = (List.range g.nT).flatMap fun τ => (List.range (N τ)).flatMap fun c => (g.Ds τ c).Ly := by
  unfold layG layT
  refine List.flatMap_congr (fun τ hτ => ?_)
  rw [hN τ (List.mem_range.1 hτ)]

theorem prwG_eq (g : Sr2h2qcfkG) (N : ℕ → ℕ) (hN : ∀ τ < g.nT, g.nCh τ = N τ) :
    g.prwG g.nT = (List.range g.nT).flatMap fun τ => (List.range (N τ)).flatMap fun c =>
      (g.Ds τ c).Prw (sr2h2qcfkm2Cur N (fun τ c => (g.Ds τ c).nL) τ c) := by
  unfold prwG prwT
  refine List.flatMap_congr (fun τ hτ => ?_)
  have hτ' := List.mem_range.1 hτ
  rw [hN τ hτ']
  have := (g.cur_eq N hN τ hτ'.le).1
  refine List.flatMap_congr (fun c _ => ?_)
  unfold sr2h2qcfkm2Cur
  rw [this]

theorem keyG_eq (g : Sr2h2qcfkG) (N : ℕ → ℕ) (hN : ∀ τ < g.nT, g.nCh τ = N τ) :
    g.keyG g.nT = (List.range g.nT).flatMap fun τ => (List.range (N τ)).flatMap fun c =>
      (g.Ds τ c).K6 (sr2h2qcfkm2Cur N (fun τ c => (g.Ds τ c).nCs) τ c) := by
  unfold keyG keyT
  refine List.flatMap_congr (fun τ hτ => ?_)
  have hτ' := List.mem_range.1 hτ
  rw [hN τ hτ']
  have := (g.cur_eq N hN τ hτ'.le).2.1
  refine List.flatMap_congr (fun c _ => ?_)
  unfold sr2h2qcfkm2Cur
  rw [this]

theorem BT_eq (g : Sr2h2qcfkG) : g.BT = ∑ τ ∈ Finset.range g.nT,
    (sr2h2qcfkm2TauT (g.len τ) (g.nR τ) (g.nCh τ) (g.lenR τ) (fun c => (g.Ds τ c).nE)
      (fun c => (g.Ds τ c).nCs) 60 608 + (110 * g.nTot τ + 210 * g.nCh τ + 600)) + 100 := by
  unfold BT
  refine congrArg (· + 100) (Finset.sum_congr rfl fun τ _ => ?_)
  simp only [RT, Sr2h2qcfkG.LT, sr2h2qcfkm2TauT]
  omega

theorem body_final {lim : Limits} (g : Sr2h2qcfkG) (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab)
    {P : Program} {d pi pR pN pQ pB pT pL pI pZ pM pW pC pK pP pF : ℕ}
    (hp : P[pi]? = some (sr2h2qcfktBody pR))
    (hR : P[pR]? = some (sr2h2qcfktrBody pN pQ pB pT pL))
    (hL : P[pL]? = some (sr2h2qcllBody pI)) (hI : P[pI]? = some sr2h2qcliBody)
    (hN : P[pN]? = some sr2h2qcfktnBody) (hQ : P[pQ]? = some sr2h2qcfkqBody)
    (hB : P[pB]? = some sr2h2qcfbBody) (hT : P[pT]? = some (sr2h2qcfktcBody pZ))
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK' : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 4 ≤ lim.depth) {μ : ℕ → ℤ} (hμ : ∀ a, ¬ g.Wg a → μ a = g.μ0 a) :
    Meets lim P pi d [(g.RD : ℤ), g.RO, g.nT, g.PAR, g.CW, g.COFF, g.CO, g.CJ, g.CM, g.n, g.nSub, g.OB,
      g.KEYS, g.PRW, g.LAY, g.CNT, g.SCR, g.LAYI] μ g.BT
      fun r μ' => r = 0 ∧ μ' g.CNT = (((sr2hp2cKeys E sub Fr lab).length : ℕ) : ℤ) ∧
        SegN μ' g.KEYS (sr2h2qcfkKeyW E sub Fr lab) ∧ SegN μ' g.PRW (sr2h2qcfkPrwW E sub Fr lab) ∧
        SegN μ' g.LAY (sr2h2qcfkLayW E sub Fr lab) ∧ SegN μ' g.LAYI (g.layIG g.nT) ∧ ∀ a, ¬ g.Wg a → μ' a = g.μ0 a := by
  have hb := sr2h2qcfkm2_bridge (E := E) (sub := sub) (Fr := Fr) (lab := lab) g.Ds
    (fun τ hτ c hc => hK.hblk τ (by rw [hK.hnT]; exact hτ) c hc)
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hcur := (g.cur_eq _ hK.hN g.nT le_rfl).2.2
  have eL := g.layG_eq _ hK.hN
  have eP := g.prwG_eq _ hK.hN
  have eK := g.keyG_eq _ hK.hN
  refine (g.body_meets hK.ok hK.hnTw hp hR hL hI hN hQ hB hT hz hM hW hC hK' hP hF hd hμ).mono le_rfl ?_
  rintro r μ' ⟨h0, h1, h2, h3, h4, h4', h5⟩
  refine ⟨h0, ?_, ?_, ?_, ?_, h4', h5⟩
  · rw [h1]
    have := hK.hnT
    rw [hcur]
    rw [this] at *
    exact_mod_cast b4
  · have := hK.hnT
    rw [this] at eK h4
    rw [← b3, ← eK]; exact h4
  · have := hK.hnT
    rw [this] at eP h3
    rw [← b2, ← eP]; exact h3
  · have := hK.hnT
    rw [this] at eL h2
    rw [← b1, ← eL]; exact h2

end Sr2h2qcfkG

end Fin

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


namespace APSPResearch.Modular.SharedRows

open Light

/-- K's procedures at `kb + k`: 0 entry, 1 tau (`ktr`), 2 `ll`, 3 `li`, 4 `ktn`, 5 `kq`, 6 `b`, 7 `ktc`, 8 `kz`, 9 `km`, 10 `w`, 11 `kd`, 12 `ke`, 13 `kw`, 14 `kx`. -/
def sr2h2qcfzkLib (kb : ℕ) : List Stmt :=
  [sr2h2qcfktBody (kb + 1), sr2h2qcfktrBody (kb + 4) (kb + 5) (kb + 6) (kb + 7) (kb + 2),
   sr2h2qcllBody (kb + 3), sr2h2qcliBody, sr2h2qcfktnBody, sr2h2qcfkqBody, sr2h2qcfbBody,
   sr2h2qcfktcBody (kb + 8), sr2h2qcfkzBody (kb + 9) (kb + 10) (kb + 11) (kb + 12) (kb + 13) (kb + 14),
   sr2h2qcfkmBody, sr2h2qcfwBody, sr2h2qcfkdBody, sr2h2qcfkeBody, sr2h2qcfkwBody, sr2h2qcfkxBody]


/-- Placement facts of K's procedures. -/
structure Sr2h2qcfzkPl (P : Program) (kb : ℕ) : Prop where
  hp : P[kb + 0]? = some (sr2h2qcfktBody (kb + 1))
  hR : P[kb + 1]? = some (sr2h2qcfktrBody (kb + 4) (kb + 5) (kb + 6) (kb + 7) (kb + 2))
  hL : P[kb + 2]? = some (sr2h2qcllBody (kb + 3))
  hI : P[kb + 3]? = some sr2h2qcliBody
  hN : P[kb + 4]? = some sr2h2qcfktnBody
  hQ : P[kb + 5]? = some sr2h2qcfkqBody
  hB : P[kb + 6]? = some sr2h2qcfbBody
  hT : P[kb + 7]? = some (sr2h2qcfktcBody (kb + 8))
  hz : P[kb + 8]? = some (sr2h2qcfkzBody (kb + 9) (kb + 10) (kb + 11) (kb + 12) (kb + 13) (kb + 14))
  hM : P[kb + 9]? = some sr2h2qcfkmBody
  hW : P[kb + 10]? = some sr2h2qcfwBody
  hC : P[kb + 11]? = some sr2h2qcfkdBody
  hK : P[kb + 12]? = some sr2h2qcfkeBody
  hP : P[kb + 13]? = some sr2h2qcfkwBody
  hF : P[kb + 14]? = some sr2h2qcfkxBody

theorem sr2h2qcfzk_pl {P : Program} {kb : ℕ} (h : sr2hbAt P kb (sr2h2qcfzkLib kb)) : Sr2h2qcfzkPl P kb := by
  have key : ∀ k (hk : k < (sr2h2qcfzkLib kb).length), P[kb + k]? = some ((sr2h2qcfzkLib kb)[k]'hk) := h
  exact ⟨key 0 (by simp [sr2h2qcfzkLib]), key 1 (by simp [sr2h2qcfzkLib]), key 2 (by simp [sr2h2qcfzkLib]),
    key 3 (by simp [sr2h2qcfzkLib]), key 4 (by simp [sr2h2qcfzkLib]), key 5 (by simp [sr2h2qcfzkLib]),
    key 6 (by simp [sr2h2qcfzkLib]), key 7 (by simp [sr2h2qcfzkLib]), key 8 (by simp [sr2h2qcfzkLib]),
    key 9 (by simp [sr2h2qcfzkLib]), key 10 (by simp [sr2h2qcfzkLib]), key 11 (by simp [sr2h2qcfzkLib]),
    key 12 (by simp [sr2h2qcfzkLib]), key 13 (by simp [sr2h2qcfzkLib]), key 14 (by simp [sr2h2qcfzkLib])⟩

/-- K's call with all 18 arguments (`LAYI = v 72` last); the LAYI pass is inside K. -/
def sr2h2qcfzkCallK (kb : ℕ) : Stmt :=
  .call kb [v 39, v 40, v 25, v 53, v 59, v 60, v 48, v 49, v 51, v 9, v 15, v 67, v 70, v 71, v 69, v 74, v 68, v 72] 76

/-- The stage body with the corrected K call (and no `lc`). `zr` = the JINV/PAR+7 initialisation statement of ZE2 (`sr2h2qcfzqZero o`),
run right after the copies: body = Pro ;; Copies ;; zr ;; P ;; R ;; G ;; C ;; OB ;; K ;; W ;; `0 := μ[RE+3]`. -/
def sr2h2qcfzkBody (o : ℕ) (zr : Stmt) : Stmt :=
  sr2h2qcfzpPro ;; sr2h2qcfzpCopies o ;; zr ;; sr2h2qcfzpCallP o ;; sr2h2qcfzpCallR o ;; sr2h2qcfzpCallG o ;;
  sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o ;; sr2h2qcfzkCallK (o + 2 + 37) ;; sr2h2qcfzpCallW o ;;
  .set 0 (M (v 8 +' k 3))

/-- The data record of K at the layout `z` and the memory `μ`. -/
def sr2h2qcfzkG (z : Sr2h2qcfzlLay) (μ : ℕ → ℤ) : Sr2h2qcfkG :=
  ⟨z.RD, z.RO, z.nT, z.PAR, z.CW, z.COFF, z.CO, z.CJ, z.CM, z.n, z.nSub, z.OB, z.KEYS, z.PRW, z.LAY, z.LAYI,
    z.CNT, z.SCR, z.SCRsz, z.LayCap, z.PrwCap, z.KeyCap, μ⟩

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **The K call piece.** From `frame (regs ++ [0])`; `hK` is K's hypothesis bundle at the data `sr2h2qcfzkG z μ`. -/
theorem sr2h2qcfzk_callK {o : ℕ} {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
    {lab : Sr2lvtLab E.x.n E.x.n nSub} (hStd : Std lim) (hl : Sr2h2qcfzkPl P (o + 2 + 37))
    (hd : d + 5 ≤ lim.depth) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hz : Sr2h2qcfzpZ lim z)
    (hK : Sr2h2qcfkBodyOK lim (sr2h2qcfzkG z μ) E sub Fr lab) :
    Ends lim P d (sr2h2qcfzkCallK (o + 2 + 37)) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩ ((sr2h2qcfzkG z μ).BT + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        μ' z.CNT = (((sr2hp2cKeys E sub Fr lab).length : ℕ) : ℤ) ∧
        SegN μ' z.KEYS (sr2h2qcfkKeyW E sub Fr lab) ∧ SegN μ' z.PRW (sr2h2qcfkPrwW E sub Fr lab) ∧
        SegN μ' z.LAY (sr2h2qcfkLayW E sub Fr lab) ∧ SegN μ' z.LAYI ((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT) ∧
        ∀ x, ¬ (sr2h2qcfzkG z μ).Wg x → μ' x = μ x := by
  have hnTw := hK.hnTw
  have := hz.b_RD; have := hz.b_RO; have := hz.b_PAR; have := hz.b_CW; have := hz.b_COFF; have := hz.b_CO
  have := hz.b_CJ; have := hz.b_CM; have := hz.b_OB; have := hz.b_KEYS; have := hz.b_PRW; have := hz.b_LAY
  have := hz.b_CNT; have := hz.b_SCR; have := hz.b_LAYI
  unfold sr2h2qcfzkCallK sr2h2qcfzpRegs
  light_call (Sr2h2qcfkG.body_final (d := d + 1) (sr2h2qcfzkG z μ) hK hl.hp hl.hR hl.hL hl.hI hl.hN hl.hQ hl.hB hl.hT
    hl.hz hl.hM hl.hW hl.hC hl.hK hl.hP hl.hF (by omega) (μ := μ) (fun x _ => rfl))
    using Sr2h2qcfkG.BT, sr2h2qcfzkG with r μ1 ⟨hr, h1, h2, h3, h4, h5, h6⟩
  refine ⟨μ1, ?_, h1, h2, h3, h4, h5, h6⟩
  subst hr
  simp [setLocal]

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
With `g = sr2h2qcfzkG z μ` and `H : Sr2h2qcfzkIn ..`: `g.ro τ = Ro τ`, `g.nR τ = |rows τ|`, the words of row `i` of tuple `τ`
(`g.rw τ i t`, `g.d1`, `g.d2`) are those of `(rows τ)[i]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rd

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_ro (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ ≤ lab.nT) :
    (sr2h2qcfzkG z μ).ro τ = sr2h2qcfzkRo sub Fr lab τ := by
  have h := H.hRO τ hτ
  rw [sr2h2qcfzk_lt_eq sub Fr lab hτ] at h
  simp only [Sr2h2qcfkG.ro, Sr2h2qcfkG.rd, sr2h2qcfzkG]
  rw [h]; simp

theorem sr2h2qcfzk_nR (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).nR τ = (sr2hpcRows E sub Fr lab τ).length := by
  unfold Sr2h2qcfkG.nR
  rw [sr2h2qcfzk_ro H (by omega), sr2h2qcfzk_ro H hτ.le]
  unfold sr2h2qcfzkRo
  rw [Finset.sum_range_succ]; omega

/-- The word `f < 6` of row `i` of tuple `τ`. -/
theorem sr2h2qcfzk_word (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) {f : ℕ} (hf : f < 6) :
    μ ((sr2h2qcfzkG z μ).RD0 τ + 6 * i + f) =
      (sr2h2qcfrrRec τ ((sr2hpcRows E sub Fr lab τ)[i])).getD f 0 := by
  have hq : sr2h2qcfzkRo sub Fr lab τ + i < (sr2h2qcfzbAll E sub Fr lab).length := by
    have := sr2h2qcfzk_all_get sub Fr lab hτ hi
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at this
    simp [sr2h2qcfrrRec] at this
  have e : (sr2h2qcfzkG z μ).RD0 τ + 6 * i + f = z.RD + 6 * (sr2h2qcfzkRo sub Fr lab τ + i) + f := by
    show z.RD + 6 * (sr2h2qcfzkG z μ).ro τ + 6 * i + f = _
    rw [sr2h2qcfzk_ro H hτ.le]; ring
  rw [e, H.hRD _ hq f hf, sr2h2qcfzk_all_get sub Fr lab hτ hi]

theorem sr2h2qcfzk_rw (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfzkG z μ).rw τ i 0 = ((sr2hpcRows E sub Fr lab τ)[i]).1.1.val ∧
    (sr2h2qcfzkG z μ).rw τ i 1 = ((sr2hpcRows E sub Fr lab τ)[i]).1.2.val ∧
    (sr2h2qcfzkG z μ).rw τ i 2 = ((sr2hpcRows E sub Fr lab τ)[i]).2.1.val ∧
    (sr2h2qcfzkG z μ).rw τ i 3 = ((sr2hpcRows E sub Fr lab τ)[i]).2.2.val := by
  have w1 := sr2h2qcfzk_word H hτ hi (f := 1) (by norm_num)
  have w2 := sr2h2qcfzk_word H hτ hi (f := 2) (by norm_num)
  have w3 := sr2h2qcfzk_word H hτ hi (f := 3) (by norm_num)
  have w4 := sr2h2qcfzk_word H hτ hi (f := 4) (by norm_num)
  simp [sr2h2qcfrrRec] at w1 w2 w3 w4
  have key : ∀ t, (sr2h2qcfzkG z μ).rw τ i t = (μ ((sr2h2qcfzkG z μ).RD0 τ + 6 * i + (t + 1))).toNat := by
    intro t
    show (μ ((sr2h2qcfzkG z μ).RD0 τ + 6 * i + 1 + t)).toNat = _
    rw [Nat.add_assoc, Nat.add_comm 1 t]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key 0, w1]; simp
  · rw [key 1, w2]; simp
  · rw [key 2, w3]; simp
  · rw [key 3, w4]; simp

end Rd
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
`g.lo τ = C0 τ`, `g.len τ = |cols τ|`, `g.col τ i = (cols τ)[i]`, `g.colsL τ = (cols τ).map val`, `g.bC/BR/cap/nCh τ` are the parameters of `τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Col

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}


theorem sr2h2qcfzk_lo (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ ≤ lab.nT) :
    (sr2h2qcfzkG z μ).lo τ = sr2h2qcfzbC0 sub Fr lab τ := by
  have h := H.hCP.coff τ hτ
  show (μ (z.COFF + τ)).toNat = _
  rw [h]; simp

theorem sr2h2qcfzk_len (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).len τ = (sr2hpcCols E sub Fr lab τ).length := by
  unfold Sr2h2qcfkG.len
  rw [sr2h2qcfzk_lo H hτ.le]
  have h := H.hCP.coff (τ + 1) hτ
  show (μ (z.COFF + (τ + 1))).toNat - _ = _
  rw [h, sr2h2qcfzb_C0_succ]; simp

theorem sr2h2qcfzk_col (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcCols E sub Fr lab τ).length) :
    (sr2h2qcfzkG z μ).col τ i = ((sr2hpcCols E sub Fr lab τ)[i]).val := by
  have h := H.hCP.cw τ hτ i hi
  unfold Sr2h2qcfkG.col
  rw [sr2h2qcfzk_lo H hτ.le]
  show (μ (z.CW + (6 * (sr2h2qcfzbC0 sub Fr lab τ + i) + 1))).toNat = _
  rw [← Nat.add_assoc, h]; simp

theorem sr2h2qcfzk_colsL (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).colsL τ = (sr2hpcCols E sub Fr lab τ).map Fin.val := by
  unfold Sr2h2qcfkG.colsL
  apply List.ext_getElem
  · simp [sr2h2qcfzk_len H hτ]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < (sr2hpcCols E sub Fr lab τ).length := by simpa [sr2h2qcfzk_len H hτ] using h1
    exact sr2h2qcfzk_col H hτ hi

theorem sr2h2qcfzk_par (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).bC τ = sr2hpcBC (sr2hpcParT E lab τ) ∧
    (sr2h2qcfzkG z μ).BR τ = sr2hpcBR (sr2hpcParT E lab τ) ∧
    (sr2h2qcfzkG z μ).cap τ = sr2hp2cCap E (sr2hpcParT E lab τ) ∧
    (sr2h2qcfzkG z μ).nCh τ = sr2h2qcfkm2N E sub Fr lab τ := by
  have p7 := H.hCP.par7 τ hτ
  have p6 := H.hpar6 τ hτ
  have p8 := H.hpar8 τ hτ
  have p9 := H.hpar9 τ hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (μ (z.PAR + (10 * τ + 7))).toNat = _
    rw [← Nat.add_assoc, p7]; simp
  · show (μ (z.PAR + (10 * τ + 6))).toNat = _
    rw [← Nat.add_assoc, p6]; simp
  · show (μ (z.PAR + (10 * τ + 8))).toNat = _
    rw [← Nat.add_assoc, p8]; simp
  · show (μ (z.PAR + (10 * τ + 9))).toNat = _
    rw [← Nat.add_assoc, p9]; simp

end Col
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
`sr2h2qcfzk_cl_cells`: G's cell list of the key `d1 nSub + d2` (`sr2h2qcfgCl`), with the names `% n` and masses `gD`,
is the spec list `sr2h2qcfkpCells` (names ascending, with their sizes).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Cells

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)

theorem sr2h2qcfzk_cl_cells (clo sb : ℕ → ℕ) (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    (hcard : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      sr2h2qcfgD clo (d1 * E.x.n + j) = ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).card)
    (d1 d2 : ℕ) (h1 : d1 < E.x.n) (h2 : d2 < nSub) :
    (sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2)).map
        (fun q => (q % E.x.n, sr2h2qcfgD clo q)) =
      (sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩).map (fun p => (p.1.val, p.2)) := by
  have hn : 0 < E.x.n := by omega
  set Cl := sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2) with hCl
  have hmemCl : ∀ q, q ∈ Cl ↔
      q < E.x.n * E.x.n ∧ 0 < sr2h2qcfgD clo q ∧ q / E.x.n * nSub + sb (q % E.x.n) = d1 * nSub + d2 := by
    intro q
    rw [hCl]; unfold sr2h2qcfgCl
    simp only [List.mem_filter, List.mem_range, sr2h2qcfgKey]
    exact and_congr_right fun _ => decide_eq_true_iff
  have hq1 : ∀ q ∈ Cl, q = d1 * E.x.n + q % E.x.n ∧ sb (q % E.x.n) = d2 := by
    intro q hq
    obtain ⟨-, -, hk⟩ := (hmemCl q).1 hq
    obtain ⟨e1, e2⟩ := sr2h2qcfzb_key_inj (hsbl _) h2 hk
    refine ⟨?_, e2⟩
    have := Nat.div_add_mod q E.x.n
    rw [e1] at this
    linarith [Nat.mul_comm E.x.n d1]
  obtain ⟨hnd, hmem⟩ := sr2h2qcfzb_run_spec E sub clo sb hsbl hsb hpos d1 d2 h1 h2
  -- names
  have hA : Cl.map (· % E.x.n) = (sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩).map (fun p => p.1.val) := by
    have pA : (Cl.map (· % E.x.n)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      have hp : Cl.Pairwise (· < ·) := (List.pairwise_lt_range).sublist List.filter_sublist
      refine hp.imp_of_mem fun {a b} ha hb hab => ?_
      have := (hq1 a ha).1; have := (hq1 b hb).1
      omega
    have pB : ((sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩).map (fun p => p.1.val)).Pairwise (· < ·) := by
      unfold sr2h2qcfkpCells
      simp only [List.map_map]
      rw [List.pairwise_map]
      have := (List.pairwise_lt_finRange E.x.n).sublist (List.filter_sublist
        (p := fun j => decide (sub j = (⟨d2, h2⟩ : Fin nSub) ∧ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ j).Nonempty)))
      exact this.imp fun h => h
    refine pA.eq_of_mem_iff pB fun j => ?_
    rw [hmem j]
    unfold sr2h2qcfkpCells
    simp only [List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Function.comp]
    constructor
    · rintro ⟨hj, _, _, he⟩
      refine ⟨⟨j, hj⟩, ?_, rfl⟩
      unfold sr2hpcEn at he
      simpa using he
    · rintro ⟨j', hj', rfl⟩
      refine ⟨j'.isLt, h1, h2, ?_⟩
      unfold sr2hpcEn
      simpa using hj'
  -- pairs
  apply List.ext_getElem
  · have := congrArg List.length hA
    simpa using this
  · intro u hu1 hu2
    have hu : u < Cl.length := by simpa using hu1
    have hn1 := congrArg (fun l => l[u]?) hA
    simp only [List.getElem?_map, List.getElem?_eq_getElem hu] at hn1
    have hv : u < (sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩).length := by simpa using hu2
    rw [List.getElem?_eq_getElem hv] at hn1
    simp only [Option.map_some, Option.some.injEq] at hn1
    simp only [List.getElem_map]
    have hqm := hq1 _ (List.getElem_mem hu)
    have hjlt : Cl[u] % E.x.n < E.x.n := Nat.mod_lt _ hn
    -- mass
    have hmass : sr2h2qcfgD clo Cl[u] = ((sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩)[u]).2 := by
      have hc := hcard d1 (Cl[u] % E.x.n) h1 hjlt
      rw [← hqm.1] at hc
      rw [hc]
      have hfin : (sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩)[u].1 = ⟨Cl[u] % E.x.n, hjlt⟩ :=
        Fin.ext (by simpa using hn1.symm)
      have hm := List.getElem_mem hv
      have hcc : ∀ p ∈ sr2h2qcfkpCells E sub ⟨d1, h1⟩ ⟨d2, h2⟩,
          p.2 = ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ p.1).card := by
        intro p hp
        unfold sr2h2qcfkpCells at hp
        simp only [List.mem_map] at hp
        obtain ⟨j0, _, rfl⟩ := hp
        rfl
      rw [hcc _ hm, hfin]
    exact Prod.ext hn1 hmass

end Cells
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
`sr2h2qcfzk_cells_read`: for row `i` of tuple `τ` with donor point `x.2`, `g.lenR τ i = |cells x.2|` and the cell `jj` read at
`CJ/CM + coF (kr τ i) + jj` is `(name, size)` of the `jj`-th cell of `sr2h2qcfkpCells`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section CellsRead

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_d12 (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfzkG z μ).d1 τ i = ((sr2hpcRows E sub Fr lab τ)[i]).2.1.val ∧
    (sr2h2qcfzkG z μ).d2 τ i = ((sr2hpcRows E sub Fr lab τ)[i]).2.2.val := by
  have w3 := sr2h2qcfzk_word H hτ hi (f := 3) (by norm_num)
  have w4 := sr2h2qcfzk_word H hτ hi (f := 4) (by norm_num)
  simp [sr2h2qcfrrRec] at w3 w4
  exact ⟨by show (μ _).toNat = _; rw [w3]; simp, by show (μ _).toNat = _; rw [w4]; simp⟩

theorem sr2h2qcfzk_cells_read (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfzkG z μ).lenR τ i =
      (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1 ((sr2hpcRows E sub Fr lab τ)[i]).2.2).length ∧
    ∀ (jj : ℕ) (hj : jj < (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1
        ((sr2hpcRows E sub Fr lab τ)[i]).2.2).length),
      (sr2h2qcfzkG z μ).cj ((sr2h2qcfzkG z μ).coF ((sr2h2qcfzkG z μ).kr τ i) + jj) =
        ((sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1 ((sr2hpcRows E sub Fr lab τ)[i]).2.2)[jj]).1.val ∧
      (sr2h2qcfzkG z μ).cm ((sr2h2qcfzkG z μ).coF ((sr2h2qcfzkG z μ).kr τ i) + jj) =
        ((sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1 ((sr2hpcRows E sub Fr lab τ)[i]).2.2)[jj]).2 := by
  obtain ⟨hd1, hd2⟩ := sr2h2qcfzk_d12 H hτ hi
  generalize hx : (sr2hpcRows E sub Fr lab τ)[i] = x at hd1 hd2 ⊢
  have hn := H.hn
  have hnS := H.hnSub
  have hkr : (sr2h2qcfzkG z μ).kr τ i = x.2.1.val * nSub + x.2.2.val := by
    show (sr2h2qcfzkG z μ).d1 τ i * z.nSub + (sr2h2qcfzkG z μ).d2 τ i = _
    rw [hd1, hd2, hnS]
  have h1 := x.2.1.isLt
  have h2 := x.2.2.isLt
  have hlt : x.2.1.val * nSub + x.2.2.val + 1 ≤ E.x.n * nSub := by
    have : (x.2.1.val + 1) * nSub ≤ E.x.n * nSub := Nat.mul_le_mul_right _ h1
    nlinarith
  have hcl := sr2h2qcfzk_cl_cells sub clo sb H.hsbl H.hsb H.hpos H.hcard x.2.1.val x.2.2.val h1 h2
  simp only [Fin.eta] at hcl
  set Cl := sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (x.2.1.val * nSub + x.2.2.val) with hCl
  have hcoF : ∀ k ≤ E.x.n * nSub, (sr2h2qcfzkG z μ).coF k = sr2h2qcfgPre clo E.x.n nSub sb k := by
    intro k hk
    show (μ (z.CO + k)).toNat = _
    rw [H.hCO k hk]; simp
  have hpre : sr2h2qcfgPre clo E.x.n nSub sb (x.2.1.val * nSub + x.2.2.val + 1) =
      sr2h2qcfgPre clo E.x.n nSub sb (x.2.1.val * nSub + x.2.2.val) + Cl.length := by
    unfold sr2h2qcfgPre
    rw [Finset.sum_range_succ]
    rfl
  have hlen : Cl.length = (sr2h2qcfkpCells E sub x.2.1 x.2.2).length := by
    have := congrArg List.length hcl
    simpa using this
  refine ⟨?_, fun jj hj => ?_⟩
  · unfold Sr2h2qcfkG.lenR
    rw [hkr, hcoF (x.2.1.val * nSub + x.2.2.val + 1) hlt, hcoF (x.2.1.val * nSub + x.2.2.val) (by omega), hpre]
    omega
  · have hjj : jj < Cl.length := by omega
    have hg := congrArg (fun l => l[jj]?) hcl
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjj, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at hg
    have hk : x.2.1.val * nSub + x.2.2.val < E.x.n * nSub := by omega
    have hSeg : SegN μ (z.CJ + sr2h2qcfgPre clo E.x.n nSub sb (x.2.1.val * nSub + x.2.2.val))
        (Cl.map (· % E.x.n)) := H.hSeg _ hk
    have hSegM : SegN μ (z.CM + sr2h2qcfgPre clo E.x.n nSub sb (x.2.1.val * nSub + x.2.2.val))
        (Cl.map (sr2h2qcfgD clo)) := H.hSegM _ hk
    obtain ⟨g1, g2⟩ := Prod.mk.inj hg
    constructor
    · show (μ (z.CJ + _)).toNat = _
      rw [hkr, hcoF _ hk.le, ← Nat.add_assoc, hSeg.getElem (i := jj) (by simpa using hjj)]
      simp [g1]
    · show (μ (z.CM + _)).toNat = _
      rw [hkr, hcoF _ hk.le, ← Nat.add_assoc, hSegM.getElem (i := jj) (by simpa using hjj)]
      simp [g2]

end CellsRead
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
From `H : Sr2h2qcfzkIn` and `g = sr2h2qcfzkG z μ`: `hnT`, `hN`, `bCpos capPos BRpos`, `hcoln`, `hcolinj`, `hkr`, `hd12`, `hmonoCO`, `hmonoC`, `hmonoR`, `hOBr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Simple

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_pos (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    0 < (sr2h2qcfzkG z μ).bC τ ∧ 0 < (sr2h2qcfzkG z μ).cap τ ∧ 0 < (sr2h2qcfzkG z μ).BR τ := by
  obtain ⟨h1, h2, h3, -⟩ := sr2h2qcfzk_par H hτ
  exact ⟨by rw [h1]; exact sr2hpc_BC_pos _, by rw [h3]; exact sr2h2mn_cap_pos E _,
    by rw [h2]; exact sr2hpc_BR_pos _⟩

theorem sr2h2qcfzk_coln (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∀ i < (sr2h2qcfzkG z μ).len τ, (sr2h2qcfzkG z μ).col τ i < (sr2h2qcfzkG z μ).n ∧
      ∀ i' < (sr2h2qcfzkG z μ).len τ, (sr2h2qcfzkG z μ).col τ i = (sr2h2qcfzkG z μ).col τ i' → i = i' := by
  intro i hi
  have hl := sr2h2qcfzk_len H hτ
  have hi' : i < (sr2hpcCols E sub Fr lab τ).length := by rw [← hl]; exact hi
  refine ⟨?_, fun i' hi'' he => ?_⟩
  · rw [sr2h2qcfzk_col H hτ hi']
    show _ < z.n
    rw [H.hn]; exact (sr2hpcCols E sub Fr lab τ)[i].isLt
  · have hj' : i' < (sr2hpcCols E sub Fr lab τ).length := by rw [← hl]; exact hi''
    rw [sr2h2qcfzk_col H hτ hi', sr2h2qcfzk_col H hτ hj'] at he
    have hnd := sr2h2qcfzb_cols_nodup sub Fr lab τ
    have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by simpa using hi')
      (hj := by simpa using hj')).1 (by simpa using he)
    exact this

theorem sr2h2qcfzk_kr (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∀ i < (sr2h2qcfzkG z μ).nR τ, (sr2h2qcfzkG z μ).kr τ i < (sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub ∧
      (sr2h2qcfzkG z μ).d1 τ i < (sr2h2qcfzkG z μ).n ∧ (sr2h2qcfzkG z μ).d2 τ i < (sr2h2qcfzkG z μ).nSub ∧
      (sr2h2qcfzkG z μ).rw τ i 0 * (sr2h2qcfzkG z μ).nSub + (sr2h2qcfzkG z μ).rw τ i 1 <
        (sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub := by
  intro i hi
  rw [sr2h2qcfzk_nR H hτ] at hi
  obtain ⟨d1, d2⟩ := sr2h2qcfzk_d12 H hτ hi
  obtain ⟨r0, r1, -, -⟩ := sr2h2qcfzk_rw H hτ hi
  have hn := H.hn; have hnS := H.hnSub
  have e1 : (sr2h2qcfzkG z μ).n = E.x.n := hn
  have e2 : (sr2h2qcfzkG z μ).nSub = nSub := hnS
  have x1 := ((sr2hpcRows E sub Fr lab τ)[i]).2.1.isLt
  have x2 := ((sr2hpcRows E sub Fr lab τ)[i]).2.2.isLt
  have x3 := ((sr2hpcRows E sub Fr lab τ)[i]).1.1.isLt
  have x4 := ((sr2hpcRows E sub Fr lab τ)[i]).1.2.isLt
  rw [e1, e2]
  have m1 : ((sr2hpcRows E sub Fr lab τ)[i]).2.1.val * nSub + ((sr2hpcRows E sub Fr lab τ)[i]).2.2.val < E.x.n * nSub := by
    have : (((sr2hpcRows E sub Fr lab τ)[i]).2.1.val + 1) * nSub ≤ E.x.n * nSub := Nat.mul_le_mul_right _ x1
    nlinarith
  have m2 : ((sr2hpcRows E sub Fr lab τ)[i]).1.1.val * nSub + ((sr2hpcRows E sub Fr lab τ)[i]).1.2.val < E.x.n * nSub := by
    have : (((sr2hpcRows E sub Fr lab τ)[i]).1.1.val + 1) * nSub ≤ E.x.n * nSub := Nat.mul_le_mul_right _ x3
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (sr2h2qcfzkG z μ).d1 τ i * (sr2h2qcfzkG z μ).nSub + (sr2h2qcfzkG z μ).d2 τ i < _
    rw [d1, d2, e2]; exact m1
  · rw [d1]; exact x1
  · rw [d2]; exact x2
  · rw [r0, r1]; exact m2

theorem sr2h2qcfzk_monoCO (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ∀ k < (sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub,
      (sr2h2qcfzkG z μ).coF k ≤ (sr2h2qcfzkG z μ).coF (k + 1) := by
  intro k hk
  have hn := H.hn; have hnS := H.hnSub
  have e : (sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub = E.x.n * nSub := by
    show z.n * z.nSub = _; rw [hn, hnS]
  rw [e] at hk
  have c1 : (sr2h2qcfzkG z μ).coF k = sr2h2qcfgPre clo E.x.n nSub sb k := by
    show (μ (z.CO + k)).toNat = _; rw [H.hCO k (by omega)]; simp
  have c2 : (sr2h2qcfzkG z μ).coF (k + 1) = sr2h2qcfgPre clo E.x.n nSub sb (k + 1) := by
    show (μ (z.CO + (k + 1))).toNat = _; rw [H.hCO (k + 1) (by omega)]; simp
  rw [c1, c2]
  unfold sr2h2qcfgPre
  rw [Finset.sum_range_succ]; omega

theorem sr2h2qcfzk_monoC_gen (a b : ℕ) (h : a ≤ b) :
    sr2h2qcfzbC0 sub Fr lab a ≤ sr2h2qcfzbC0 sub Fr lab b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [sr2h2qcfzb_C0_succ]; omega

theorem sr2h2qcfzk_monoR_gen (a b : ℕ) (h : a ≤ b) :
    sr2h2qcfzkRo sub Fr lab a ≤ sr2h2qcfzkRo sub Fr lab b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem sr2h2qcfzk_mono (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    (∀ τ < lab.nT, (sr2h2qcfzkG z μ).lo τ ≤ (sr2h2qcfzkG z μ).lo (τ + 1) ∧
      (sr2h2qcfzkG z μ).lo (τ + 1) ≤ (sr2h2qcfzkG z μ).lo z.nT) ∧
    (∀ τ < lab.nT, (sr2h2qcfzkG z μ).ro τ ≤ (sr2h2qcfzkG z μ).ro (τ + 1) ∧
      (sr2h2qcfzkG z μ).ro (τ + 1) ≤ (sr2h2qcfzkG z μ).ro z.nT) := by
  have hnT := H.hnT
  constructor
  · intro τ hτ
    rw [sr2h2qcfzk_lo H (by omega), sr2h2qcfzk_lo H (by omega), hnT, sr2h2qcfzk_lo H le_rfl]
    exact ⟨sr2h2qcfzk_monoC_gen (sub := sub) (Fr := Fr) (lab := lab) _ _ (by omega), sr2h2qcfzk_monoC_gen (sub := sub) (Fr := Fr) (lab := lab) _ _ (by omega)⟩
  · intro τ hτ
    rw [sr2h2qcfzk_ro H (by omega), sr2h2qcfzk_ro H (by omega), hnT, sr2h2qcfzk_ro H le_rfl]
    exact ⟨sr2h2qcfzk_monoR_gen (sub := sub) (Fr := Fr) (lab := lab) _ _ (by omega), sr2h2qcfzk_monoR_gen (sub := sub) (Fr := Fr) (lab := lab) _ _ (by omega)⟩

end Simple
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2h2qcfzkEx {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (lim : Limits) (z : Sr2h2qcfzlLay) : Prop where
  hcapC : sr2h2qcfzbC0 sub Fr lab lab.nT ≤ z.capC
  hnTw : (lab.nT : ℤ) ≤ lim.word

section Cnt

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_ro_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    (sr2h2qcfzkG z μ).ro z.nT ≤ z.nE := by
  have h1 : (sr2h2qcfzkG z μ).ro z.nT = (sr2h2qcfzkG z μ).ro lab.nT := by
    show (sr2h2qcfzkG z μ).ro z.nT = _
    rw [H.hnT]
  rw [h1, sr2h2qcfzk_ro H le_rfl]
  have e : (sr2h2qcfzbAll E sub Fr lab).length = sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
    rw [List.length_flatMap, sr2h2qcfzk_lsum]
    simp
  rw [← e]; exact H.hAll

theorem sr2h2qcfzk_lo_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx sub Fr lab lim z) :
    (sr2h2qcfzkG z μ).lo z.nT ≤ z.capC := by
  have h := H.hCP.coff lab.nT le_rfl
  have h1 : (sr2h2qcfzkG z μ).lo z.nT = sr2h2qcfzbC0 sub Fr lab lab.nT := by
    show (μ (z.COFF + z.nT)).toNat = _
    rw [H.hnT, h]; simp
  rw [h1]; exact X.hcapC

theorem sr2h2qcfzk_coF_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    (sr2h2qcfzkG z μ).coF (z.n * z.nSub) ≤ z.n * z.n := by
  have h := H.hCO (E.x.n * nSub) le_rfl
  have hp := H.hPre
  have e1 : (sr2h2qcfzkG z μ).coF (z.n * z.nSub) =
      sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) := by
    show (μ (z.CO + z.n * z.nSub)).toNat = _
    rw [H.hn, H.hnSub, h]; simp
  rw [e1, H.hn]
  rw [H.hn] at *
  exact hp

end Cnt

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
`sr2h2qcfzk_ok_words`: `Ok.sw`, `Ok.c100`, and `BodyOK.hnT`, `BodyOK.hnTw`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section W

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_c100 (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) : (100 : ℤ) ≤ lim.word := by
  have h := H.hWd
  have h1 : 1 ≤ (E.x.n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : (100 : ℕ) ≤ 10 ^ 11 * (E.x.n + 1) ^ 4 := by nlinarith
  have h3 : ((100 : ℕ) : ℤ) ≤ ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) := by exact_mod_cast h2
  have h4 : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h
  have : (100 : ℤ) ≤ lim.word := by exact_mod_cast h3.trans h4
  exact this

theorem sr2h2qcfzk_nTw (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx sub Fr lab lim z) :
    ((sr2h2qcfzkG z μ).nT : ℤ) ≤ lim.word := by
  have : (sr2h2qcfzkG z μ).nT = lab.nT := H.hnT
  rw [this]; exact X.hnTw

end W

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
`sr2h2qcfzk_ok_lay`: the layout-only fields of `Sr2h2qcfkG.Ok` for `g = sr2h2qcfzkG z μ`, from the layout record and three counts
(`g.ro nT ≤ nE`, `g.lo nT ≤ capC`, `g.coF (n nSub) ≤ n n`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_ok_lay {lim : Limits} (z : Sr2h2qcfzlLay) (μ : ℕ → ℤ) (hsp : z.space = lim.space)
    (hro : (sr2h2qcfzkG z μ).ro z.nT ≤ z.nE) (hlo : (sr2h2qcfzkG z μ).lo z.nT ≤ z.capC)
    (hcoF : (sr2h2qcfzkG z μ).coF (z.n * z.nSub) ≤ z.n * z.n) :
    let g := sr2h2qcfzkG z μ
    g.RO + (g.nT + 1) ≤ lim.space ∧ g.COFF + (g.nT + 1) ≤ lim.space ∧ g.PAR + 10 * g.nT ≤ lim.space ∧
    g.RD + 6 * g.ro g.nT ≤ lim.space ∧ g.CW + 6 * g.lo g.nT ≤ lim.space ∧
    g.CO + (g.n * g.nSub + 1) ≤ lim.space ∧ g.CJ + g.coF (g.n * g.nSub) ≤ lim.space ∧
    g.CM + g.coF (g.n * g.nSub) ≤ lim.space ∧ g.OB + g.n * g.nSub ≤ lim.space ∧
    g.SCR + g.SCRsz ≤ lim.space ∧ g.LAY + 4 * g.LayCap ≤ lim.space ∧ g.PRW + 3 * g.PrwCap ≤ lim.space ∧
    g.KEYS + 6 * g.KeyCap ≤ lim.space ∧ g.CNT < lim.space ∧ g.LAYI + g.LayCap ≤ lim.space := by
  intro g
  obtain ⟨lp1, lp2⟩ := z.lay_p
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := z.lay_r
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := z.lay_c
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := z.lay_g
  obtain ⟨o1, o2⟩ := z.lay_ob
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := z.lay_k
  have a1 : g.RO = z.RO := rfl
  have a2 : g.RD = z.RD := rfl
  have a3 : g.nT = z.nT := rfl
  have a4 : g.PAR = z.PAR := rfl
  have a5 : g.CW = z.CW := rfl
  have a6 : g.COFF = z.COFF := rfl
  have a7 : g.CO = z.CO := rfl
  have a8 : g.n = z.n := rfl
  have a9 : g.nSub = z.nSub := rfl
  have a10 : g.CJ = z.CJ := rfl
  have a11 : g.CM = z.CM := rfl
  have a12 : g.OB = z.OB := rfl
  have a13 : g.SCR = z.SCR := rfl
  have a14 : g.SCRsz = z.SCRsz := rfl
  have a15 : g.LAY = z.LAY := rfl
  have a16 : g.LayCap = z.LayCap := rfl
  have a17 : g.PRW = z.PRW := rfl
  have a18 : g.PrwCap = z.PrwCap := rfl
  have a19 : g.KEYS = z.KEYS := rfl
  have a20 : g.KeyCap = z.KeyCap := rfl
  have a21 : g.CNT = z.CNT := rfl
  have a22 : g.LAYI = z.LAYI := rfl
  rw [← hsp]
  have hro' : g.ro z.nT ≤ z.nE := hro
  have hlo' : g.lo z.nT ≤ z.capC := hlo
  have hco' : g.coF (z.n * z.nSub) ≤ z.n * z.n := hcoF
  refine ⟨?_, ?_, lp1, ?_, ?_, g5, ?_, ?_, o1, k9, k8, k6, k7, k10, ?_⟩
  · show z.RO + (z.nT + 1) ≤ z.space; omega
  · show z.COFF + (z.nT + 1) ≤ z.space; omega
  · show z.RD + 6 * g.ro z.nT ≤ z.space; omega
  · show z.CW + 6 * g.lo z.nT ≤ z.space; omega
  · show z.CJ + g.coF (z.n * z.nSub) ≤ z.space; omega
  · show z.CM + g.coF (z.n * z.nSub) ≤ z.space; omega
  · show z.LAYI + z.LayCap ≤ z.space; omega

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


namespace APSPResearch.Modular.SharedRows

open Light

/-- Extra stage facts beside `Sr2h2qcfzkIn` / `Sr2h2qcfzkEx` (per-value word bounds and size bounds). -/
structure Sr2h2qcfzkEx2 {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (lim : Limits) (z : Sr2h2qcfzlLay) (clo : ℕ → ℕ) : Prop where
  ex : Sr2h2qcfzkEx sub Fr lab lim z
  hNn : ∀ τ < lab.nT, (sr2hpcParT E lab τ).N ≤ E.x.n
  hE : z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100)
  /-- the size of a root `L` set (`gD` = `lOff (q+1) - lOff q`) is below the word limit -/
  hDw : ∀ q, q < E.x.n * E.x.n → ((sr2h2qcfgD clo q : ℕ) : ℤ) + 1 ≤ lim.word
  /-- the outer bin of every point is below the word limit -/
  hOBw : ∀ p : Fin E.x.n × Fin nSub, (((Fr.outer p).val : ℕ) : ℤ) + 1 ≤ lim.word

section W

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_nw (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {v : ℕ} (hv : v ≤ E.x.n + 1) :
    ((v : ℕ) : ℤ) + 1 ≤ lim.word := by
  have h := H.hWd
  have h1 : E.x.n + 1 ≤ (E.x.n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h2 : v + 1 ≤ 10 ^ 11 * (E.x.n + 1) ^ 4 := by omega
  have h3 : ((v + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((v + 1 : ℕ) : ℤ) ≤ ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) := by exact_mod_cast h2
    have h4 : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h
    omega
  push_cast at h3; exact h3

theorem sr2h2qcfzk_srExp_le (N : ℕ) {r : ℚ} (hr : r ≤ 1) : srExpSizeExact N r ≤ N + 1 := by
  unfold srExpSizeExact
  have h := sr2h2qcfzb_dyad_le (Nat.log2 N) hr
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have h' : srDyadicExpExact (Nat.log2 0) r = 0 := by simpa using h
    rw [h']; simp
  · calc 2 ^ srDyadicExpExact (Nat.log2 N) r ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by norm_num) h
      _ ≤ N := Nat.log2_self_le (by omega)
      _ ≤ N + 1 := by omega

theorem sr2h2qcfzk_BR_le (P : Sr2hpyPar E) : sr2hpcBR P ≤ P.N + 1 := by
  unfold sr2hpcBR
  apply sr2h2qcfzk_srExp_le
  have : 0 ≤ srExchRate P.N P.e := by unfold srExchRate; positivity
  linarith

theorem sr2h2qcfzk_cap_le (P : Sr2hpyPar E) : sr2hp2cCap E P ≤ P.N + 1 := by
  unfold sr2hp2cCap
  apply sr2h2qcfzk_srExp_le
  have : (0 : ℚ) ≤ srNu2 := by unfold srNu2; norm_num
  linarith

theorem sr2h2qcfzk_nch_le {α : Type _} (l : List α) {b : ℕ} (hb : 0 < b) : sr2hpcNCh l b ≤ l.length := by
  unfold sr2hpcNCh
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [h0]; simp [Nat.div_eq_of_lt (show b - 1 < b by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    subst hc
    have e : l.length + c.succ - 1 = l.length + c := by omega
    rw [e]; nlinarith

theorem sr2h2qcfzk_nch_bd (τ : ℕ) :
    sr2h2qcfkm2N E sub Fr lab τ ≤ E.x.n := by
  unfold sr2h2qcfkm2N
  refine (sr2h2qcfzk_nch_le _ (sr2hpc_BC_pos _)).trans ?_
  have h : (sr2hpcCols E sub Fr lab τ).length ≤ E.x.n := by
    unfold sr2hpcCols
    exact (List.length_filter_le _ _).trans (by simp)
  exact h

theorem sr2h2qcfzk_BC_le' (P : Sr2hpyPar E) : sr2hpcBC P ≤ P.N + 1 := by
  unfold sr2hpcBC
  split_ifs with ht
  · omega
  · apply sr2h2qcfzk_srExp_le
    have h1 : 0 ≤ srExchRate P.N P.e := by unfold srExchRate; positivity
    have h2 : (0 : ℚ) ≤ srNu2 := by unfold srNu2; norm_num
    linarith

/-- A natural word of the memory below the word limit. -/
def Sr2h2qcfzkGood (lim : Limits) (μ : ℕ → ℤ) (a : ℕ) : Prop :=
  ∃ v : ℕ, μ a = (v : ℤ) ∧ ((v : ℕ) : ℤ) + 1 ≤ lim.word

theorem sr2h2qcfzk_good_par (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx2 sub Fr lab lim z clo)
    {τ : ℕ} (hτ : τ < lab.nT) {k : ℕ} (hk6 : 6 ≤ k) (hk : k < 10) :
    Sr2h2qcfzkGood lim μ (z.PAR + 10 * τ + k) := by
  have hb := X.hNn τ hτ
  interval_cases k
  · exact ⟨_, H.hpar6 τ hτ, sr2h2qcfzk_nw H (by have := sr2h2qcfzk_BR_le (sr2hpcParT E lab τ); omega)⟩
  · exact ⟨_, H.hCP.par7 τ hτ, sr2h2qcfzk_nw H (by have := sr2h2qcfzk_BC_le' (sr2hpcParT E lab τ); omega)⟩
  · exact ⟨_, H.hpar8 τ hτ, sr2h2qcfzk_nw H (by have := sr2h2qcfzk_cap_le (E := E) (sr2hpcParT E lab τ); omega)⟩
  · exact ⟨_, H.hpar9 τ hτ, sr2h2qcfzk_nw H (by have := sr2h2qcfzk_nch_bd (E := E) (sub := sub) (Fr := Fr) (lab := lab) τ; omega)⟩

theorem sr2h2qcfzk_good_RO (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb)
    (hRDsp : 6 * sr2h2qcfzkRo sub Fr lab lab.nT ≤ lim.space) {τ : ℕ} (hτ : τ ≤ lab.nT) :
    Sr2h2qcfzkGood lim μ (z.RO + τ) := by
  have h := H.hRO τ hτ
  rw [sr2h2qcfzk_lt_eq sub Fr lab hτ] at h
  refine ⟨_, h, ?_⟩
  have h1 := sr2h2qcfzk_monoR_gen (sub := sub) (Fr := Fr) (lab := lab) τ lab.nT hτ
  have h2 := H.hsw
  have h3 := sr2h2qcfzk_c100 H
  have : ((6 * sr2h2qcfzkRo sub Fr lab lab.nT : ℕ) : ℤ) ≤ lim.word := by
    have : ((6 * sr2h2qcfzkRo sub Fr lab lab.nT : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRDsp
    omega
  push_cast at this
  omega

theorem sr2h2qcfzk_good_COFF (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb)
    (hCWsp : 6 * sr2h2qcfzbC0 sub Fr lab lab.nT ≤ lim.space) {τ : ℕ} (hτ : τ ≤ lab.nT) :
    Sr2h2qcfzkGood lim μ (z.COFF + τ) := by
  have h := H.hCP.coff τ hτ
  refine ⟨_, h, ?_⟩
  have h1 := sr2h2qcfzk_monoC_gen (sub := sub) (Fr := Fr) (lab := lab) τ lab.nT hτ
  have h2 := H.hsw
  have h3 := sr2h2qcfzk_c100 H
  have : ((6 * sr2h2qcfzbC0 sub Fr lab lab.nT : ℕ) : ℤ) ≤ lim.word := by
    have : ((6 * sr2h2qcfzbC0 sub Fr lab lab.nT : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hCWsp
    omega
  push_cast at this
  omega

end W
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
`Sr2h2qcfzkGood lim μ a` for the words of `RD` (1..4), `CW` (word 1), `CO`, `CJ`, `CM`, `OB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section W2

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_nw2 (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {v : ℕ} (hv : v ≤ E.x.n * E.x.n + 1) :
    ((v : ℕ) : ℤ) + 1 ≤ lim.word := by
  have h := H.hWd
  have h1 : (E.x.n + 1) ^ 2 ≤ (E.x.n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h0 : E.x.n * E.x.n + 2 ≤ 2 * (E.x.n + 1) ^ 2 := by nlinarith
  have h2 : v + 1 ≤ 10 ^ 11 * (E.x.n + 1) ^ 4 := by nlinarith
  have h3 : ((v + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((v + 1 : ℕ) : ℤ) ≤ ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) := by exact_mod_cast h2
    have h4 : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h
    omega
  push_cast at h3; exact h3

theorem sr2h2qcfzk_nSubw (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (hOB : E.x.n * nSub ≤ lim.space)
    (hn : 0 < E.x.n) {d : ℕ} (hd : d < nSub) : ((d : ℕ) : ℤ) + 1 ≤ lim.word := by
  have h1 : nSub ≤ E.x.n * nSub := Nat.le_mul_of_pos_left _ hn
  have h2 := H.hsw
  have : ((E.x.n * nSub : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hOB
  omega

/-- Membership in the record list. -/
theorem sr2h2qcfzk_all_mem {r : List ℤ} (hr : r ∈ sr2h2qcfzbAll E sub Fr lab) :
    ∃ τ, ∃ x ∈ sr2hpcRows E sub Fr lab τ, r = sr2h2qcfrrRec τ x := by
  unfold sr2h2qcfzbAll sr2h2qcfrrAll at hr
  rw [List.mem_flatMap] at hr
  obtain ⟨τ, -, h⟩ := hr
  rw [List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨τ, x, hx, rfl⟩

theorem sr2h2qcfzk_good_RD (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (hOB : E.x.n * nSub ≤ lim.space)
    {a : ℕ} (ha : z.RD ≤ a) (hq : (a - z.RD) / 6 < (sr2h2qcfzbAll E sub Fr lab).length)
    (h1 : 1 ≤ (a - z.RD) % 6) (h4 : (a - z.RD) % 6 ≤ 4) : Sr2h2qcfzkGood lim μ a := by
  have ea : a = z.RD + 6 * ((a - z.RD) / 6) + (a - z.RD) % 6 := by omega
  have hw := H.hRD ((a - z.RD) / 6) hq ((a - z.RD) % 6) (by omega)
  rw [← ea] at hw
  have hm : (sr2h2qcfzbAll E sub Fr lab).getD ((a - z.RD) / 6) [] ∈ sr2h2qcfzbAll E sub Fr lab := by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _
  obtain ⟨τ, x, -, hx⟩ := sr2h2qcfzk_all_mem hm
  rw [hx] at hw
  have hn : 0 < E.x.n := lt_of_le_of_lt (Nat.zero_le _) x.1.1.isLt
  have b1 := x.1.1.isLt; have b2 := x.1.2.isLt; have b3 := x.2.1.isLt; have b4 := x.2.2.isLt
  generalize (a - z.RD) % 6 = f at h1 h4 hw
  interval_cases f
  · exact ⟨_, by simpa [sr2h2qcfrrRec] using hw, sr2h2qcfzk_nw H (by omega)⟩
  · exact ⟨_, by simpa [sr2h2qcfrrRec] using hw, sr2h2qcfzk_nSubw H hOB hn b2⟩
  · exact ⟨_, by simpa [sr2h2qcfrrRec] using hw, sr2h2qcfzk_nw H (by omega)⟩
  · exact ⟨_, by simpa [sr2h2qcfrrRec] using hw, sr2h2qcfzk_nSubw H hOB hn b4⟩

theorem sr2h2qcfzk_locC : ∀ m u, u < sr2h2qcfzbC0 sub Fr lab m →
    ∃ τ < m, ∃ u', u' < (sr2hpcCols E sub Fr lab τ).length ∧ u = sr2h2qcfzbC0 sub Fr lab τ + u' := by
  intro m
  induction m with
  | zero => intro u hu; simp [sr2h2qcfzbC0] at hu
  | succ m ih =>
    intro u hu
    rw [sr2h2qcfzb_C0_succ] at hu
    by_cases h : u < sr2h2qcfzbC0 sub Fr lab m
    · obtain ⟨τ, hτ, u', h1, h2⟩ := ih u h
      exact ⟨τ, by omega, u', h1, h2⟩
    · exact ⟨m, by omega, u - sr2h2qcfzbC0 sub Fr lab m, by omega, by omega⟩

theorem sr2h2qcfzk_good_CW (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {a : ℕ} (ha : z.CW ≤ a)
    (hu : (a - z.CW) / 6 < sr2h2qcfzbC0 sub Fr lab lab.nT) (h1 : (a - z.CW) % 6 = 1) :
    Sr2h2qcfzkGood lim μ a := by
  obtain ⟨τ, hτ, u', hu', he⟩ := sr2h2qcfzk_locC (sub := sub) (Fr := Fr) (lab := lab) _ _ hu
  have ea : a = z.CW + 6 * (sr2h2qcfzbC0 sub Fr lab τ + u') + 1 := by omega
  have hw := H.hCP.cw τ hτ u' hu'
  rw [← ea] at hw
  exact ⟨_, hw, sr2h2qcfzk_nw H (by have := ((sr2hpcCols E sub Fr lab τ)[u']).isLt; omega)⟩

theorem sr2h2qcfzk_pre_mono (clo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    sr2h2qcfgPre clo n nSub sb a ≤ sr2h2qcfgPre clo n nSub sb b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem sr2h2qcfzk_good_CO (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {i : ℕ} (hi : i ≤ E.x.n * nSub) :
    Sr2h2qcfzkGood lim μ (z.CO + i) := by
  refine ⟨_, H.hCO i hi, sr2h2qcfzk_nw2 H ?_⟩
  have := sr2h2qcfzk_pre_mono clo E.x.n nSub sb hi
  have := H.hPre
  omega

theorem sr2h2qcfzk_pre_succ (clo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (k : ℕ) :
    sr2h2qcfgPre clo n nSub sb (k + 1) =
      sr2h2qcfgPre clo n nSub sb k + (sr2h2qcfgCl clo n nSub sb (n * n) k).length := by
  unfold sr2h2qcfgPre
  rw [Finset.sum_range_succ]; rfl

theorem sr2h2qcfzk_locPre (clo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) : ∀ m p, p < sr2h2qcfgPre clo n nSub sb m →
    ∃ k < m, ∃ t, t < (sr2h2qcfgCl clo n nSub sb (n * n) k).length ∧ p = sr2h2qcfgPre clo n nSub sb k + t := by
  intro m
  induction m with
  | zero => intro p hp; simp [sr2h2qcfgPre] at hp
  | succ m ih =>
    intro p hp
    rw [sr2h2qcfzk_pre_succ] at hp
    by_cases h : p < sr2h2qcfgPre clo n nSub sb m
    · obtain ⟨k, hk, t, h1, h2⟩ := ih p h
      exact ⟨k, by omega, t, h1, h2⟩
    · exact ⟨m, by omega, p - sr2h2qcfgPre clo n nSub sb m, by omega, by omega⟩

theorem sr2h2qcfzk_good_CJ (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {a : ℕ} (ha : z.CJ ≤ a)
    (hp : a - z.CJ < sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub)) : Sr2h2qcfzkGood lim μ a := by
  obtain ⟨k, hk, t, ht, he⟩ := sr2h2qcfzk_locPre clo E.x.n nSub sb _ _ hp
  have ea : a = z.CJ + sr2h2qcfgPre clo E.x.n nSub sb k + t := by omega
  have hn : 0 < E.x.n := by
    rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
    · rw [h0] at ht; simp [sr2h2qcfgCl] at ht
    · exact h0
  have hs := H.hSeg k hk t (by simpa using ht)
  rw [← ea] at hs
  refine ⟨(sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k)[t] % E.x.n, ?_, sr2h2qcfzk_nw H ?_⟩
  · simpa using hs
  · have := Nat.mod_lt ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k)[t]) hn
    omega

theorem sr2h2qcfzk_good_CM {X : Sr2h2qcfzkEx2 sub Fr lab lim z clo}
    (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {a : ℕ} (ha : z.CM ≤ a)
    (hp : a - z.CM < sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub)) : Sr2h2qcfzkGood lim μ a := by
  obtain ⟨k, hk, t, ht, he⟩ := sr2h2qcfzk_locPre clo E.x.n nSub sb _ _ hp
  have ea : a = z.CM + sr2h2qcfgPre clo E.x.n nSub sb k + t := by omega
  have hs := H.hSegM k hk t (by simpa using ht)
  rw [← ea] at hs
  refine ⟨sr2h2qcfgD clo (sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k)[t], ?_, X.hDw _ ?_⟩
  · simpa using hs
  · have hm := List.getElem_mem (l := sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k) ht
    unfold sr2h2qcfgCl at hm
    rw [List.mem_filter, List.mem_range] at hm
    exact hm.1

theorem sr2h2qcfzk_good_OB (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx2 sub Fr lab lim z clo)
    {a : ℕ} (ha : z.OB ≤ a) (hp : a - z.OB < E.x.n * nSub) : Sr2h2qcfzkGood lim μ a := by
  have hS : 0 < nSub := by
    rcases Nat.eq_zero_or_pos nSub with h0 | h0
    · rw [h0] at hp; simp at hp
    · exact h0
  have hv : (a - z.OB) / nSub < E.x.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  have hs : (a - z.OB) % nSub < nSub := Nat.mod_lt _ hS
  have hw := H.hOB ⟨(a - z.OB) / nSub, hv⟩ ⟨(a - z.OB) % nSub, hs⟩
  have ea : a = z.OB + (a - z.OB) / nSub * nSub + (a - z.OB) % nSub := by
    have := Nat.div_add_mod (a - z.OB) nSub
    have e2 : (a - z.OB) / nSub * nSub = nSub * ((a - z.OB) / nSub) := Nat.mul_comm _ _
    omega
  simp only at hw
  rw [← ea] at hw
  exact ⟨_, hw, X.hOBw _⟩

end W2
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
`sr2h2qcfzk_ok_nat`: for every `a` in the read set `InpR`, `0 ≤ μ a` and `rd a + 1 ≤ word`.
Hypotheses: `Sr2h2qcfzkIn`, `Sr2h2qcfzkEx2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Nat

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_good_of {a b : ℕ} (h : a = b) (hg : Sr2h2qcfzkGood lim μ b) : Sr2h2qcfzkGood lim μ a := h ▸ hg

theorem sr2h2qcfzk_ok_nat (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx2 sub Fr lab lim z clo) :
    ∀ a, (sr2h2qcfzkG z μ).InpR a → 0 ≤ (sr2h2qcfzkG z μ).μ0 a ∧
      (((sr2h2qcfzkG z μ).rd a : ℕ) : ℤ) + 1 ≤ lim.word := by
  have hlay := sr2h2qcfzk_ok_lay z μ H.hspace (sr2h2qcfzk_ro_le H) (sr2h2qcfzk_lo_le H X.ex) (sr2h2qcfzk_coF_le H)
  obtain ⟨sRO, sCOFF, sPAR, sRD, sCW, sCO, sCJ, sCM, sOB, -⟩ := hlay
  have hnT := H.hnT
  have hro : (sr2h2qcfzkG z μ).ro (sr2h2qcfzkG z μ).nT = sr2h2qcfzkRo sub Fr lab lab.nT := by
    show (sr2h2qcfzkG z μ).ro z.nT = _
    rw [hnT]; exact sr2h2qcfzk_ro H le_rfl
  have hlo : (sr2h2qcfzkG z μ).lo (sr2h2qcfzkG z μ).nT = sr2h2qcfzbC0 sub Fr lab lab.nT := by
    show (sr2h2qcfzkG z μ).lo z.nT = _
    rw [hnT]; exact sr2h2qcfzk_lo H le_rfl
  have hall : (sr2h2qcfzbAll E sub Fr lab).length = sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
    rw [List.length_flatMap, sr2h2qcfzk_lsum]
    simp
  have hRDsp : 6 * sr2h2qcfzkRo sub Fr lab lab.nT ≤ lim.space := by
    have : z.RD + 6 * (sr2h2qcfzkG z μ).ro (sr2h2qcfzkG z μ).nT ≤ lim.space := sRD
    rw [hro] at this; omega
  have hCWsp : 6 * sr2h2qcfzbC0 sub Fr lab lab.nT ≤ lim.space := by
    have : z.CW + 6 * (sr2h2qcfzkG z μ).lo (sr2h2qcfzkG z μ).nT ≤ lim.space := sCW
    rw [hlo] at this; omega
  have hOBsp : E.x.n * nSub ≤ lim.space := by
    have : z.OB + z.n * z.nSub ≤ lim.space := sOB
    rw [H.hn, H.hnSub] at this; omega
  have fin : ∀ a, Sr2h2qcfzkGood lim μ a → 0 ≤ (sr2h2qcfzkG z μ).μ0 a ∧
      (((sr2h2qcfzkG z μ).rd a : ℕ) : ℤ) + 1 ≤ lim.word := by
    intro a ⟨v, hv, hw⟩
    have e : (sr2h2qcfzkG z μ).μ0 a = μ a := rfl
    have e2 : (sr2h2qcfzkG z μ).rd a = v := by
      show (μ a).toNat = v
      rw [hv]; simp
    rw [e, e2, hv]
    exact ⟨by positivity, hw⟩
  have hcoF : (sr2h2qcfzkG z μ).coF (z.n * z.nSub) = sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) := by
    show (μ (z.CO + z.n * z.nSub)).toNat = _
    rw [H.hn, H.hnSub, H.hCO _ le_rfl]; simp
  intro a ha
  apply fin
  have hsp1 : (sr2h2qcfzkG z μ).RO = z.RO := rfl
  unfold Sr2h2qcfkG.InpR at ha
  rcases ha with h | h | h | h | h | h | h | h | h
  · have h1 : z.RO ≤ a ∧ a < z.RO + (lab.nT + 1) := by
      have : (sr2h2qcfzkG z μ).nT = lab.nT := hnT
      rw [this] at h; exact h
    exact sr2h2qcfzk_good_of (b := z.RO + (a - z.RO)) (by omega)
      (sr2h2qcfzk_good_RO H hRDsp (by omega))
  · have h1 : z.COFF ≤ a ∧ a < z.COFF + (lab.nT + 1) := by
      have : (sr2h2qcfzkG z μ).nT = lab.nT := hnT
      rw [this] at h; exact h
    exact sr2h2qcfzk_good_of (b := z.COFF + (a - z.COFF)) (by omega)
      (sr2h2qcfzk_good_COFF H hCWsp (by omega))
  · have h1 : z.PAR ≤ a ∧ a < z.PAR + 10 * lab.nT ∧ 6 ≤ (a - z.PAR) % 10 := by
      have : (sr2h2qcfzkG z μ).nT = lab.nT := hnT
      rw [this] at h; exact h
    obtain ⟨h2, h3, h4⟩ := h1
    exact sr2h2qcfzk_good_of (b := z.PAR + 10 * ((a - z.PAR) / 10) + (a - z.PAR) % 10) (by omega)
      (sr2h2qcfzk_good_par H X (τ := (a - z.PAR) / 10) (by omega) h4 (by omega))
  · change z.RD ≤ a ∧ a < z.RD + 6 * (sr2h2qcfzkG z μ).ro (sr2h2qcfzkG z μ).nT ∧ 1 ≤ (a - z.RD) % 6 ∧
      (a - z.RD) % 6 ≤ 4 at h
    obtain ⟨h2, h3, h4, h5⟩ := h
    rw [hro] at h3
    have h3' : (a - z.RD) / 6 < (sr2h2qcfzbAll E sub Fr lab).length := by rw [hall]; omega
    exact sr2h2qcfzk_good_RD H hOBsp h2 h3' h4 h5
  · change z.CW ≤ a ∧ a < z.CW + 6 * (sr2h2qcfzkG z μ).lo (sr2h2qcfzkG z μ).nT ∧ (a - z.CW) % 6 = 1 at h
    obtain ⟨h2, h3, h4⟩ := h
    rw [hlo] at h3
    exact sr2h2qcfzk_good_CW H h2 (by omega) h4
  · change z.CO ≤ a ∧ a < z.CO + (z.n * z.nSub + 1) at h
    rw [H.hn, H.hnSub] at h
    exact sr2h2qcfzk_good_of (b := z.CO + (a - z.CO)) (by omega) (sr2h2qcfzk_good_CO H (by omega))
  · change z.CJ ≤ a ∧ a < z.CJ + (sr2h2qcfzkG z μ).coF (z.n * z.nSub) at h
    rw [hcoF] at h
    exact sr2h2qcfzk_good_CJ H h.1 (by omega)
  · change z.CM ≤ a ∧ a < z.CM + (sr2h2qcfzkG z μ).coF (z.n * z.nSub) at h
    rw [hcoF] at h
    exact sr2h2qcfzk_good_CM (X := X) H h.1 (by omega)
  · change z.OB ≤ a ∧ a < z.OB + z.n * z.nSub at h
    rw [H.hn, H.hnSub] at h
    exact sr2h2qcfzk_good_OB H X h.1 (by omega)

end Nat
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
`sr2h2qcfzk_ok_dis`: `dSI dIL dIP dIK dCI dSL dSP dSK dLP dLK dPK dCS dCL dCP dCK` of `Sr2h2qcfkG.Ok` for `g = sr2h2qcfzkG z μ` (layout only).
`sr2h2qcfzk_ok_inw`: `hInW` (inputs are never written), from `g.ro nT ≤ nE`, `g.lo nT ≤ capC`, `g.coF (n nSub) ≤ n n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_ok_dis (z : Sr2h2qcfzlLay) (μ : ℕ → ℤ) :
    let g := sr2h2qcfzkG z μ
    (g.SCR + g.SCRsz ≤ g.LAYI ∨ g.LAYI + g.LayCap ≤ g.SCR) ∧
    (g.LAYI + g.LayCap ≤ g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.LAYI) ∧
    (g.LAYI + g.LayCap ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.LAYI) ∧
    (g.LAYI + g.LayCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.LAYI) ∧
    (g.CNT < g.LAYI ∨ g.LAYI + g.LayCap ≤ g.CNT) ∧
    (g.SCR + g.SCRsz ≤ g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.SCR) ∧
    (g.SCR + g.SCRsz ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.SCR) ∧
    (g.SCR + g.SCRsz ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.SCR) ∧
    (g.LAY + 4 * g.LayCap ≤ g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.LAY) ∧
    (g.LAY + 4 * g.LayCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.LAY) ∧
    (g.PRW + 3 * g.PrwCap ≤ g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.PRW) ∧
    (g.CNT < g.SCR ∨ g.SCR + g.SCRsz ≤ g.CNT) ∧
    (g.CNT < g.LAY ∨ g.LAY + 4 * g.LayCap ≤ g.CNT) ∧
    (g.CNT < g.PRW ∨ g.PRW + 3 * g.PrwCap ≤ g.CNT) ∧
    (g.CNT < g.KEYS ∨ g.KEYS + 6 * g.KeyCap ≤ g.CNT) := by
  intro g
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := z.lay_k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · left; show z.SCR + z.SCRsz ≤ z.LAYI; omega
  · right; show z.LAY + 4 * z.LayCap ≤ z.LAYI; omega
  · right; show z.PRW + 3 * z.PrwCap ≤ z.LAYI; omega
  · right; show z.KEYS + 6 * z.KeyCap ≤ z.LAYI; omega
  · right; show z.LAYI + z.LayCap ≤ z.CNT; omega
  · left; show z.SCR + z.SCRsz ≤ z.LAY; omega
  · left; show z.SCR + z.SCRsz ≤ z.PRW; omega
  · left; show z.SCR + z.SCRsz ≤ z.KEYS; omega
  · left; show z.LAY + 4 * z.LayCap ≤ z.PRW; omega
  · left; show z.LAY + 4 * z.LayCap ≤ z.KEYS; omega
  · right; show z.KEYS + 6 * z.KeyCap ≤ z.PRW; omega
  · right; show z.SCR + z.SCRsz ≤ z.CNT; omega
  · right; show z.LAY + 4 * z.LayCap ≤ z.CNT; omega
  · right; show z.PRW + 3 * z.PrwCap ≤ z.CNT; omega
  · right; show z.KEYS + 6 * z.KeyCap ≤ z.CNT; omega

theorem sr2h2qcfzk_ok_inw (z : Sr2h2qcfzlLay) (μ : ℕ → ℤ)
    (hro : (sr2h2qcfzkG z μ).ro z.nT ≤ z.nE) (hlo : (sr2h2qcfzkG z μ).lo z.nT ≤ z.capC)
    (hcoF : (sr2h2qcfzkG z μ).coF (z.n * z.nSub) ≤ z.n * z.n) :
    ∀ a, (sr2h2qcfzkG z μ).InpA a → ¬ (sr2h2qcfzkG z μ).Wg a := by
  intro a hi hw
  have hro' : (sr2h2qcfzkG z μ).ro z.nT ≤ z.nE := hro
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := z.lay_k
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := z.lay_r
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := z.lay_c
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := z.lay_g
  have hA : z.CNTR + 2 ≤ z.CO := by
    have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO
    omega
  have hB : z.CO ≤ z.PAR := by
    have := z.hPAR
    omega
  have hC : z.PAR ≤ z.COFF := by omega
  have hD : z.COFF + z.nT + 1 ≤ z.SCR := by omega
  have hCW : z.CW + 6 * z.capC ≤ z.SCR := by omega
  have hRD : z.RD + 6 * z.nE ≤ z.SCR := by omega
  have hRO : z.RO + z.nT + 1 ≤ z.SCR := by omega
  have hP : z.PAR + 10 * z.nT ≤ z.SCR := by omega
  have hCO : z.CO + (z.n * z.nSub + 1) ≤ z.SCR := by omega
  have hCJ : z.CJ + z.n * z.n ≤ z.SCR := by omega
  have hCM : z.CM + z.n * z.n ≤ z.SCR := by have := z.hPAR; omega
  unfold Sr2h2qcfkG.InpA at hi
  unfold Sr2h2qcfkG.Wg at hw
  have e1 : (sr2h2qcfzkG z μ).RO = z.RO := rfl
  have e2 : (sr2h2qcfzkG z μ).COFF = z.COFF := rfl
  have e3 : (sr2h2qcfzkG z μ).PAR = z.PAR := rfl
  have e4 : (sr2h2qcfzkG z μ).RD = z.RD := rfl
  have e5 : (sr2h2qcfzkG z μ).CW = z.CW := rfl
  have e6 : (sr2h2qcfzkG z μ).CO = z.CO := rfl
  have e7 : (sr2h2qcfzkG z μ).CJ = z.CJ := rfl
  have e8 : (sr2h2qcfzkG z μ).CM = z.CM := rfl
  have e9 : (sr2h2qcfzkG z μ).OB = z.OB := rfl
  have e10 : (sr2h2qcfzkG z μ).nT = z.nT := rfl
  have e11 : (sr2h2qcfzkG z μ).n = z.n := rfl
  have e12 : (sr2h2qcfzkG z μ).nSub = z.nSub := rfl
  have f1 : (sr2h2qcfzkG z μ).SCR = z.SCR := rfl
  have f2 : (sr2h2qcfzkG z μ).LAY = z.LAY := rfl
  have f3 : (sr2h2qcfzkG z μ).PRW = z.PRW := rfl
  have f4 : (sr2h2qcfzkG z μ).KEYS = z.KEYS := rfl
  have f5 : (sr2h2qcfzkG z μ).LAYI = z.LAYI := rfl
  have f6 : (sr2h2qcfzkG z μ).CNT = z.CNT := rfl
  have f7 : (sr2h2qcfzkG z μ).LayCap = z.LayCap := rfl
  have f8 : (sr2h2qcfzkG z μ).PrwCap = z.PrwCap := rfl
  have f9 : (sr2h2qcfzkG z μ).KeyCap = z.KeyCap := rfl
  have f10 : (sr2h2qcfzkG z μ).SCRsz = z.SCRsz := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at hi
  rw [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at hw
  rcases hi with h | h | h | h | h | h | h | h | h <;>
  rcases hw with w | w | w | w | w | w <;> omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part K, layer masses are at most the cap (`ModSr2Hub2PlanQCoreFRamKM18`)

Prefix `sr2h2qcfkm2`. `Sr2h2qcfkm2Blk.acc_le_cap`: every merged group has mass `≤ cap` (needed by `sr2h2qcfkm2_nCs_le`).
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem sr2h2qcfkm2_bC_le_cap (τ : ℕ) :
    sr2hpcBC (sr2hpcParT E lab τ) ≤ sr2hp2cCap E (sr2hpcParT E lab τ) := by
  by_cases ht : (sr2hpcParT E lab τ).tail = false
  · exact sr2h2qm_bC_le_cap E lab τ ht
  · have ht' : (sr2hpcParT E lab τ).tail = true := by simpa using ht
    have e : sr2hpcBC (sr2hpcParT E lab τ) = 1 := by unfold sr2hpcBC; rw [if_pos ht']
    rw [e]; exact sr2h2mn_cap_pos E _

theorem Sr2h2qcfkm2Blk.acc_le_cap {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    ∀ p ∈ D.acc, p.2 ≤ D.cap := by
  intro p hp
  rw [h.acc_eq] at hp
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := hp
  simp only
  rw [h.mass_eq i hi, h.hcap]
  exact (sr2h2qm_mass_le E sub Fr lab τ c _).trans (sr2h2qcfkm2_bC_le_cap τ)

theorem Sr2h2qcfkm2Blk.nCs_le {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    D.nCs ≤ 2 * D.nE := by
  have := sr2h2qcfkm2_nCs_le D h.good h.acc_le_cap
  have := D.nL_le h.good
  omega

end Geo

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
Per tuple `τ`: `lenR τ i = |cells of row i|`, `nTot τ = Σ_rows zcG`, `hcellcol`, `hcmpos`, `hlenCh`, `hnCs`, chunk partition.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Geo20

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_sum_getD {α : Type _} (f : α → ℕ) :
    ∀ l : List α, ∑ i ∈ Finset.range l.length, (l[i]?.map f).getD 0 = (l.map f).sum
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [sr2h2qcfzk_sum_getD f l]; omega

theorem sr2h2qcfzk_cells_le (v : Fin E.x.n) (s : Fin nSub) : (sr2h2qcfkpCells E sub v s).length ≤ E.x.n := by
  unfold sr2h2qcfkpCells
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2h2qcfzk_lenR_eq (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfzkG z μ).lenR τ i = sr2h2qcfzcG E sub ((sr2hpcRows E sub Fr lab τ)[i]) := by
  rw [(sr2h2qcfzk_cells_read H hτ hi).1]
  exact sr2h2qcfkm2_cells_len E sub _

theorem sr2h2qcfzk_nTot_eq (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).nTot τ = ((sr2hpcRows E sub Fr lab τ).map (sr2h2qcfzcG E sub)).sum := by
  rw [Sr2h2qcfkG.nTot_eq, sr2h2qcfzk_nR H hτ]
  have : ∀ i ∈ Finset.range (sr2hpcRows E sub Fr lab τ).length, (sr2h2qcfzkG z μ).lenR τ i =
      ((sr2hpcRows E sub Fr lab τ)[i]?.map (sr2h2qcfzcG E sub)).getD 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [sr2h2qcfzk_lenR_eq H hτ hi, List.getElem?_eq_getElem hi]; rfl
  rw [Finset.sum_congr rfl this, sr2h2qcfzk_sum_getD]

theorem sr2h2qcfzk_lenR_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ}
    (hi : i < (sr2hpcRows E sub Fr lab τ).length) : (sr2h2qcfzkG z μ).lenR τ i ≤ E.x.n := by
  rw [(sr2h2qcfzk_cells_read H hτ hi).1]
  exact sr2h2qcfzk_cells_le _ _

theorem sr2h2qcfzk_nTot_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).nTot τ ≤ (sr2hpcRows E sub Fr lab τ).length * E.x.n := by
  rw [Sr2h2qcfkG.nTot_eq, sr2h2qcfzk_nR H hτ]
  calc ∑ i ∈ Finset.range (sr2hpcRows E sub Fr lab τ).length, (sr2h2qcfzkG z μ).lenR τ i
      ≤ ∑ i ∈ Finset.range (sr2hpcRows E sub Fr lab τ).length, E.x.n :=
        Finset.sum_le_sum fun i hi => sr2h2qcfzk_lenR_le H hτ (Finset.mem_range.1 hi)
    _ = _ := by simp

theorem sr2h2qcfzk_sum_nTot_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ∀ m ≤ lab.nT, ∑ τ ∈ Finset.range m, (sr2h2qcfzkG z μ).nTot τ ≤ sr2h2qcfzkRo sub Fr lab m * E.x.n := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := sr2h2qcfzk_nTot_le H (τ := m) (by omega)
    have : sr2h2qcfzkRo sub Fr lab (m + 1) = sr2h2qcfzkRo sub Fr lab m + (sr2hpcRows E sub Fr lab m).length := by
      unfold sr2h2qcfzkRo; rw [Finset.sum_range_succ]
    rw [this]; nlinarith

theorem sr2h2qcfzk_cellcol (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∀ i < (sr2h2qcfzkG z μ).nR τ, ∀ jj < (sr2h2qcfzkG z μ).lenR τ i,
      ∃ i' < (sr2h2qcfzkG z μ).len τ, (sr2h2qcfzkG z μ).col τ i' =
        (sr2h2qcfzkG z μ).cj ((sr2h2qcfzkG z μ).coF ((sr2h2qcfzkG z μ).kr τ i) + jj) := by
  intro i hi jj hjj
  rw [sr2h2qcfzk_nR H hτ] at hi
  obtain ⟨hl, hc⟩ := sr2h2qcfzk_cells_read H hτ hi
  rw [hl] at hjj
  obtain ⟨e1, -⟩ := hc jj hjj
  rw [e1]
  have hm := sr2h2qcfkm2_cells_in_cols E sub Fr lab τ ((sr2hpcRows E sub Fr lab τ)[i]) (List.getElem_mem _) _
    (List.getElem_mem hjj)
  obtain ⟨k, hk, hkk⟩ := List.getElem_of_mem hm
  have hlen := sr2h2qcfzk_len H hτ
  refine ⟨k, by rw [hlen]; exact hk, ?_⟩
  rw [sr2h2qcfzk_col H hτ hk, hkk]

theorem sr2h2qcfzk_cmpos (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∀ i < (sr2h2qcfzkG z μ).nR τ, ∀ jj < (sr2h2qcfzkG z μ).lenR τ i,
      0 < (sr2h2qcfzkG z μ).cm ((sr2h2qcfzkG z μ).coF ((sr2h2qcfzkG z μ).kr τ i) + jj) := by
  intro i hi jj hjj
  rw [sr2h2qcfzk_nR H hτ] at hi
  obtain ⟨hl, hc⟩ := sr2h2qcfzk_cells_read H hτ hi
  rw [hl] at hjj
  obtain ⟨-, e2⟩ := hc jj hjj
  rw [e2]
  have hm := List.getElem_mem hjj
  generalize (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1 ((sr2hpcRows E sub Fr lab τ)[i]).2.2)[jj] = p at hm ⊢
  unfold sr2h2qcfkpCells at hm
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨j, ⟨-, -, hne⟩, rfl⟩ := hm
  exact Finset.card_pos.2 hne

end Geo20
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
`sr2h2qcfzk_hbucket`: `((sr2h2qcfzkG z μ).Ds τ c).Rs.zip ((sr2h2qcfzkG z μ).Ds τ c).Ms` is the bucket of the chunk-`c` cell sizes of the rows of `τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_idxOf_map {α β : Type _} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases h : x = a
    · subst h; simp
    · have : f x ≠ f a := fun e => h (hf e)
      simp [List.idxOf_cons, h, this, ih]

theorem sr2h2qcfzk_bucket_congr (f f' : ℕ → List ℕ) (N : ℕ) (h : ∀ i < N, f i = f' i) :
    sr2h2qcfkpBucket f N = sr2h2qcfkpBucket f' N := by
  unfold sr2h2qcfkpBucket sr2h2qcfkpFlat
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

section Buck

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_hbucket (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    ((sr2h2qcfzkG z μ).Ds τ c).Rs.zip ((sr2h2qcfzkG z μ).Ds τ c).Ms =
      sr2h2qcfkpBucket (sr2h2qcfkm2Cells E sub Fr lab τ c) (sr2hpcRows E sub Fr lab τ).length := by
  obtain ⟨hbC, -, -, -⟩ := sr2h2qcfzk_par H hτ
  have hcolsL := sr2h2qcfzk_colsL H hτ
  have hnR := sr2h2qcfzk_nR H hτ
  let cellsF : ℕ → List (ℕ × ℕ) := fun i =>
    (((sr2hpcRows E sub Fr lab τ)[i]?).map fun x => (sr2h2qcfkpCells E sub x.2.1 x.2.2).map fun p => (p.1.val, p.2)).getD []
  have hitems : (sr2h2qcfzkG z μ).itemsT τ = (List.range (sr2hpcRows E sub Fr lab τ).length).flatMap fun i =>
      (cellsF i).map fun p => ((sr2h2qcfzkG z μ).chkF τ p.1, i, p.2) := by
    unfold Sr2h2qcfkG.itemsT
    rw [hnR]
    refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    obtain ⟨hlen, hrd⟩ := sr2h2qcfzk_cells_read H hτ hi'
    have hcf : cellsF i = (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1
        ((sr2hpcRows E sub Fr lab τ)[i]).2.2).map fun p => (p.1.val, p.2) := by
      simp [cellsF, List.getElem?_eq_getElem hi']
    rw [hcf]
    apply List.ext_getElem
    · simp [hlen]
    · intro jj h1 h2
      have hj : jj < (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1
        ((sr2hpcRows E sub Fr lab τ)[i]).2.2).length := by simpa [hlen] using h1
      obtain ⟨e1, e2⟩ := hrd jj hj
      simp only [List.getElem_map, List.getElem_range, Sr2h2qcfkG.item]
      rw [e1, e2]
  have hD : (((sr2h2qcfzkG z μ).Ds τ c).Rs.zip ((sr2h2qcfzkG z μ).Ds τ c).Ms) =
      ((((sr2h2qcfzkG z μ).itemsT τ).filter fun x => decide (x.1 = c)).map (fun x => x.2.1)).zip
      ((((sr2h2qcfzkG z μ).itemsT τ).filter fun x => decide (x.1 = c)).map fun x => x.2.2) := rfl
  rw [hD, hitems, sr2h2qcfzk_bucket_pure]
  refine sr2h2qcfzk_bucket_congr _ _ _ fun i hi => ?_
  have hcf : cellsF i = (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1
      ((sr2hpcRows E sub Fr lab τ)[i]).2.2).map fun p => (p.1.val, p.2) := by
    simp [cellsF, List.getElem?_eq_getElem hi]
  show ((cellsF i).filter fun p => decide ((sr2h2qcfzkG z μ).chkF τ p.1 = c)).map Prod.snd = _
  rw [hcf]
  unfold sr2h2qcfkm2Cells sr2h2qcfkpCellsC
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some, List.filter_map, List.map_map]
  have hp : ∀ p : Fin E.x.n × ℕ, ((sr2h2qcfzkG z μ).chkF τ p.1.val = c) ↔
      ((sr2hpcCols E sub Fr lab τ).idxOf p.1 / sr2hpcBC (sr2hpcParT E lab τ) = c) := by
    intro p
    simp only [Sr2h2qcfkG.chkF, hcolsL, hbC]
    rw [sr2h2qcfzk_idxOf_map Fin.val Fin.val_injective]
  congr 1
  refine List.filter_congr fun p _ => ?_
  simpa using hp p

end Buck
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
`sr2h2qcfzk_hs` (blocks of the rows are sorted), `sr2h2qcfzk_blk`: `Sr2h2qcfkm2Blk E sub Fr lab τ c (g.Ds τ c)` from `Sr2h2qcfzkIn`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_hs (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (τ : ℕ) :
    ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (sr2h2qcf_rows_sorted E sub Fr lab τ).imp fun {x y} h => ?_
  unfold sr2h2qcfKey sr2h2qcfPKey at h
  have hx := x.2.2.isLt
  have hy := y.2.2.isLt
  have hx2 : x.2.1.val * nSub + x.2.2.val < E.x.n * nSub := by
    have h3 : (x.2.1.val + 1) * nSub ≤ E.x.n * nSub := Nat.mul_le_mul_right _ x.2.1.isLt
    nlinarith
  have hy2 : y.2.1.val * nSub + y.2.2.val < E.x.n * nSub := by
    have h3 : (y.2.1.val + 1) * nSub ≤ E.x.n * nSub := Nat.mul_le_mul_right _ y.2.1.isLt
    nlinarith
  have hPK : x.1.1.val * nSub + x.1.2.val ≤ y.1.1.val * nSub + y.1.2.val := by
    by_contra hc
    have hc' : y.1.1.val * nSub + y.1.2.val + 1 ≤ x.1.1.val * nSub + x.1.2.val := by omega
    have h4 : (y.1.1.val * nSub + y.1.2.val + 1) * (E.x.n * nSub) ≤
        (x.1.1.val * nSub + x.1.2.val) * (E.x.n * nSub) := Nat.mul_le_mul_right _ hc'
    nlinarith
  by_contra hc
  have hc' : y.1.1.val + 1 ≤ x.1.1.val := by omega
  have h5 : (y.1.1.val + 1) * nSub ≤ x.1.1.val * nSub := Nat.mul_le_mul_right _ hc'
  have := y.1.2.isLt
  nlinarith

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
`sr2h2qcfzk_blk`: the block hypotheses `hblk` of `Sr2h2qcfkBodyOK` for every `(τ, c)`, `τ < lab.nT`, from `Sr2h2qcfzkIn`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Blk

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_ms_pos (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    ∀ m ∈ ((sr2h2qcfzkG z μ).Ds τ c).Ms, 0 < m := by
  intro m hm
  have hb := sr2h2qcfzk_hbucket H hτ c
  have hlen : ((sr2h2qcfzkG z μ).Ds τ c).Ms.length = ((sr2h2qcfzkG z μ).Ds τ c).Rs.length := by
    simp [Sr2h2qcfkG.Ds]
  have e : (((sr2h2qcfzkG z μ).Ds τ c).Rs.zip ((sr2h2qcfzkG z μ).Ds τ c).Ms).map Prod.snd =
      ((sr2h2qcfzkG z μ).Ds τ c).Ms := List.map_snd_zip (by omega)
  rw [← e, hb] at hm
  unfold sr2h2qcfkpBucket sr2h2qcfkpFlat at hm
  simp only [List.map_flatMap, List.mem_flatMap, List.mem_map, List.mem_range] at hm
  obtain ⟨b, ⟨i, hi, rfl⟩, m', hm', rfl⟩ := hm
  have hcf : sr2h2qcfkm2Cells E sub Fr lab τ c i =
      (sr2h2qcfkpCellsC E sub Fr lab τ c ((sr2hpcRows E sub Fr lab τ)[i])) := by
    unfold sr2h2qcfkm2Cells
    rw [List.getElem?_eq_getElem hi]; rfl
  rw [hcf] at hm'
  obtain ⟨a, ha, rfl⟩ := hm'
  exact sr2h2qcfkp_cellsC_pos E sub Fr lab τ c _ _ ha

theorem sr2h2qcfzk_blk (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    Sr2h2qcfkm2Blk E sub Fr lab τ c ((sr2h2qcfzkG z μ).Ds τ c) := by
  obtain ⟨hbC, hBR, hcap, -⟩ := sr2h2qcfzk_par H hτ
  have hlen : ((sr2h2qcfzkG z μ).Ds τ c).Ms.length = ((sr2h2qcfzkG z μ).Ds τ c).Rs.length := by
    simp [Sr2h2qcfkG.Ds]
  refine ⟨sr2h2qcfzk_hs E sub Fr lab τ, sr2hpc_BC_pos _, sr2h2qcfzk_hbucket H hτ c,
    ⟨hlen, sr2h2qcfzk_ms_pos H hτ c, ?_, ?_⟩, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · show 0 < (sr2h2qcfzkG z μ).cap τ
    rw [hcap]; exact sr2h2mn_cap_pos E _
  · show 0 < (sr2h2qcfzkG z μ).BR τ
    rw [hBR]; exact sr2hpc_BR_pos _
  · intro i h; exact (sr2h2qcfzk_rw H hτ h).1
  · intro i h; exact (sr2h2qcfzk_rw H hτ h).2.1
  · intro i h; exact (sr2h2qcfzk_rw H hτ h).2.2.1
  · intro i h; exact (sr2h2qcfzk_rw H hτ h).2.2.2
  · intro i h
    obtain ⟨r0, r1, -, -⟩ := sr2h2qcfzk_rw H hτ h
    show (μ (z.OB + (sr2h2qcfzkG z μ).rw τ i 0 * z.nSub + (sr2h2qcfzkG z μ).rw τ i 1)).toNat = _
    rw [r0, r1, H.hnSub, H.hOB]
    simp
  · exact hcap
  · exact hBR

end Blk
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
`hlenCh`, `hnCh`, `hlc`, `hsum` (time geometry), `hnCs`, per-tuple cursor bounds, `capL capP capK`, `fit`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Part21

theorem sr2h2qcfzk_ceil_le (k b : ℕ) (hb : 0 < b) : (k + b - 1) / b ≤ k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp [Nat.div_eq_of_lt (show 0 + b - 1 < b by omega)]; omega
  · apply Nat.div_le_of_le_mul
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    subst hc
    have e : k + c.succ - 1 = k + c := by omega
    rw [e]; nlinarith

theorem sr2h2qcfzk_kp_le (Cs : List ℕ) (BR : ℕ) : ∀ m, sr2h2qcfkeKp Cs BR m ≤ m
  | 0 => le_rfl
  | m + 1 => by
    unfold sr2h2qcfkeKp
    have := sr2h2qcfzk_kp_le Cs BR m
    split_ifs <;> omega

theorem sr2h2qcfzk_part (m : ℕ) : ∀ L : List (ℕ × ℕ × ℕ), (∀ x ∈ L, x.1 < m) →
    ∑ c ∈ Finset.range m, (L.filter fun x => decide (x.1 = c)).length = L.length
  | [], _ => by simp
  | x :: L, h => by
    have hx : x.1 < m := h x (List.mem_cons_self)
    have ih := sr2h2qcfzk_part m L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have : ∀ c, ((x :: L).filter fun y => decide (y.1 = c)).length =
        (L.filter fun y => decide (y.1 = c)).length + (if x.1 = c then 1 else 0) := by
      intro c
      by_cases hc : x.1 = c
      · simp [List.filter_cons, hc]
      · simp [List.filter_cons, hc]
    simp only [this, Finset.sum_add_distrib, ih, List.length_cons]
    rw [Finset.sum_ite_eq]
    simp [hx]

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_lenCh (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).len τ ≤ (sr2h2qcfzkG z μ).nCh τ * (sr2h2qcfzkG z μ).bC τ := by
  obtain ⟨hbC, -, -, hnCh⟩ := sr2h2qcfzk_par H hτ
  rw [hbC, hnCh, sr2h2qcfzk_len H hτ]
  unfold sr2h2qcfkm2N sr2hpcNCh
  have hb := sr2hpc_BC_pos (sr2hpcParT E lab τ)
  generalize sr2hpcBC (sr2hpcParT E lab τ) = b at hb ⊢
  generalize (sr2hpcCols E sub Fr lab τ).length = l
  have hk : l + b - 1 + 1 = l + b := by omega
  generalize l + b - 1 = k at hk ⊢
  have h1 := Nat.div_add_mod k b
  have h2 := Nat.mod_lt k hb
  generalize k / b = q at h1 ⊢
  generalize k % b = r at h1 h2
  rw [Nat.mul_comm] at h1
  nlinarith

theorem sr2h2qcfzk_nCh_le_len (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).nCh τ ≤ (sr2h2qcfzkG z μ).len τ := by
  obtain ⟨-, -, -, hnCh⟩ := sr2h2qcfzk_par H hτ
  rw [hnCh, sr2h2qcfzk_len H hτ]
  exact sr2h2qcfzk_nch_le _ (sr2hpc_BC_pos _)

theorem sr2h2qcfzk_len_le_nTot (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).len τ ≤ (sr2h2qcfzkG z μ).nTot τ := by
  rw [sr2h2qcfzk_len H hτ, sr2h2qcfzk_nTot_eq H hτ]
  exact sr2h2qcfkm2_cols_le E sub Fr lab τ

/-- Every item of tuple `τ` lies in a chunk below `nCh`. -/
theorem sr2h2qcfzk_item_chunk (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∀ x ∈ (sr2h2qcfzkG z μ).itemsT τ, x.1 < (sr2h2qcfzkG z μ).nCh τ := by
  intro x hx
  obtain ⟨i, hi, jj, hj, rfl⟩ := ((sr2h2qcfzkG z μ).mem_itemsT τ x).1 hx
  obtain ⟨i', hi', hc⟩ := sr2h2qcfzk_cellcol H hτ i hi jj hj
  have hlc := sr2h2qcfzk_lenCh H hτ
  have hbp := (sr2h2qcfzk_pos H hτ).1
  show (sr2h2qcfzkG z μ).chkF τ _ < _
  unfold Sr2h2qcfkG.chkF
  rw [← hc]
  have hmem : (sr2h2qcfzkG z μ).col τ i' ∈ (sr2h2qcfzkG z μ).colsL τ := by
    unfold Sr2h2qcfkG.colsL
    exact List.mem_map.2 ⟨i', List.mem_range.2 hi', rfl⟩
  have hidx : ((sr2h2qcfzkG z μ).colsL τ).idxOf ((sr2h2qcfzkG z μ).col τ i') < (sr2h2qcfzkG z μ).len τ := by
    have := List.idxOf_lt_length_iff.2 hmem
    simpa [Sr2h2qcfkG.colsL] using this
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  omega

theorem sr2h2qcfzk_hsum (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), ((sr2h2qcfzkG z μ).Ds τ c).nE =
      ∑ i ∈ Finset.range ((sr2h2qcfzkG z μ).nR τ), (sr2h2qcfzkG z μ).lenR τ i := by
  rw [← Sr2h2qcfkG.nTot_eq]
  unfold Sr2h2qcfkG.nTot
  rw [← sr2h2qcfzk_part _ _ (sr2h2qcfzk_item_chunk H hτ)]
  apply Finset.sum_congr rfl
  intro c _
  unfold Sr2h2qcfkzD.nE Sr2h2qcfkG.Ds
  simp

theorem sr2h2qcfzk_hCs (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    ((sr2h2qcfzkG z μ).Ds τ c).nCs ≤ 2 * ((sr2h2qcfzkG z μ).Ds τ c).nE :=
  (sr2h2qcfzk_blk H hτ c).nCs_le

theorem sr2h2qcfzk_hnCs (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    ((sr2h2qcfzkG z μ).Ds τ c).nCs ≤ 2 * (sr2h2qcfzkG z μ).nTot τ := by
  have := sr2h2qcfzk_hCs H hτ c
  have := (sr2h2qcfzkG z μ).nE_le τ c
  omega

end Part21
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
`sr2h2qcfzk_caps` (the `Ok` fields `capL capP capK`) and `sr2h2qcfzk_fit`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Part22

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_nk0_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (c : ℕ) :
    ((sr2h2qcfzkG z μ).Ds τ c).nk0 ≤ ((sr2h2qcfzkG z μ).Ds τ c).nCs := by
  have hBR : 0 < ((sr2h2qcfzkG z μ).Ds τ c).BR := by
    show 0 < (sr2h2qcfzkG z μ).BR τ
    exact (sr2h2qcfzk_pos H hτ).2.2
  unfold Sr2h2qcfkzD.nk0
  refine (sr2h2qcfzk_kp_le _ _ _).trans ?_
  unfold Sr2h2qcfkzD.nCh
  exact sr2h2qcfzk_ceil_le _ _ hBR

theorem sr2h2qcfzk_step (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).nLτ τ ≤ (sr2h2qcfzkG z μ).nTot τ ∧
    (sr2h2qcfzkG z μ).nCsτ τ ≤ 2 * (sr2h2qcfzkG z μ).nTot τ ∧
    (sr2h2qcfzkG z μ).nkτ τ ≤ 4 * (sr2h2qcfzkG z μ).nTot τ := by
  have hs := sr2h2qcfzk_hsum H hτ
  rw [← Sr2h2qcfkG.nTot_eq] at hs
  refine ⟨?_, ?_, ?_⟩
  · calc (sr2h2qcfzkG z μ).nLτ τ ≤ ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), ((sr2h2qcfzkG z μ).Ds τ c).nE :=
          Finset.sum_le_sum fun c _ => (Sr2h2qcfkzD.nL_le _ (sr2h2qcfzk_blk H hτ c).good)
      _ = _ := hs
  · calc (sr2h2qcfzkG z μ).nCsτ τ ≤ ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), 2 * ((sr2h2qcfzkG z μ).Ds τ c).nE :=
          Finset.sum_le_sum fun c _ => sr2h2qcfzk_hCs H hτ c
      _ = 2 * ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), ((sr2h2qcfzkG z μ).Ds τ c).nE := by rw [Finset.mul_sum]
      _ = _ := by rw [hs]
  · calc (sr2h2qcfzkG z μ).nkτ τ ≤ ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), 4 * ((sr2h2qcfzkG z μ).Ds τ c).nE :=
          Finset.sum_le_sum fun c _ => by
            have := sr2h2qcfzk_nk0_le H hτ c
            have := sr2h2qcfzk_hCs H hτ c
            omega
      _ = 4 * ∑ c ∈ Finset.range ((sr2h2qcfzkG z μ).nCh τ), ((sr2h2qcfzkG z μ).Ds τ c).nE := by rw [Finset.mul_sum]
      _ = _ := by rw [hs]

theorem sr2h2qcfzk_cur_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ∀ m ≤ lab.nT, ((sr2h2qcfzkG z μ).cur m).1 ≤ ∑ τ ∈ Finset.range m, (sr2h2qcfzkG z μ).nTot τ ∧
      ((sr2h2qcfzkG z μ).cur m).2.1 ≤ 2 * ∑ τ ∈ Finset.range m, (sr2h2qcfzkG z μ).nTot τ ∧
      ((sr2h2qcfzkG z μ).cur m).2.2 ≤ 4 * ∑ τ ∈ Finset.range m, (sr2h2qcfzkG z μ).nTot τ := by
  intro m
  induction m with
  | zero => intro _; simp [Sr2h2qcfkG.cur]
  | succ m ih =>
    intro hm
    obtain ⟨a, b, c⟩ := ih (by omega)
    obtain ⟨s1, s2, s3⟩ := sr2h2qcfzk_step H (τ := m) (by omega)
    rw [Sr2h2qcfkG.cur_succ, Finset.sum_range_succ]
    simp only
    refine ⟨by omega, by omega, by omega⟩

theorem sr2h2qcfzk_Itot (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ∑ τ ∈ Finset.range lab.nT, (sr2h2qcfzkG z μ).nTot τ ≤ z.Itot := by
  have h1 := sr2h2qcfzk_sum_nTot_le H lab.nT le_rfl
  have hall : (sr2h2qcfzbAll E sub Fr lab).length = sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
    rw [List.length_flatMap, sr2h2qcfzk_lsum]
    simp
  have h2 := H.hAll
  rw [hall] at h2
  have h3 : sr2h2qcfzkRo sub Fr lab lab.nT * E.x.n ≤ z.nE * E.x.n := Nat.mul_le_mul_right _ h2
  rw [z.hItot, H.hn]
  omega

theorem sr2h2qcfzk_caps (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ((sr2h2qcfzkG z μ).cur (sr2h2qcfzkG z μ).nT).1 ≤ (sr2h2qcfzkG z μ).LayCap ∧
    ((sr2h2qcfzkG z μ).cur (sr2h2qcfzkG z μ).nT).2.1 ≤ (sr2h2qcfzkG z μ).PrwCap ∧
    ((sr2h2qcfzkG z μ).cur (sr2h2qcfzkG z μ).nT).2.2 ≤ (sr2h2qcfzkG z μ).KeyCap := by
  have hnT : (sr2h2qcfzkG z μ).nT = lab.nT := H.hnT
  rw [hnT]
  obtain ⟨a, b, c⟩ := sr2h2qcfzk_cur_le H lab.nT le_rfl
  have hI := sr2h2qcfzk_Itot H
  have e1 : (sr2h2qcfzkG z μ).LayCap = z.Itot := z.hLayCap
  have e2 : (sr2h2qcfzkG z μ).PrwCap = 2 * z.Itot := z.hPrwCap
  have e3 : (sr2h2qcfzkG z μ).KeyCap = 4 * z.Itot := z.hKeyCap
  rw [e1, e2, e3]
  exact ⟨by omega, by omega, by omega⟩

theorem sr2h2qcfzk_fit (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    6 + (sr2h2qcfzkG z μ).n + 2 * (sr2h2qcfzkG z μ).nCh τ + 19 * (sr2h2qcfzkG z μ).nTot τ ≤
      (sr2h2qcfzkG z μ).SCRsz := by
  have hI := sr2h2qcfzk_Itot H
  have hle : (sr2h2qcfzkG z μ).nTot τ ≤ ∑ τ ∈ Finset.range lab.nT, (sr2h2qcfzkG z μ).nTot τ :=
    Finset.single_le_sum (f := fun τ => (sr2h2qcfzkG z μ).nTot τ) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hτ)
  have h1 := sr2h2qcfzk_nCh_le_len H hτ
  have h2 := sr2h2qcfzk_len_le_nTot H hτ
  have e : (sr2h2qcfzkG z μ).SCRsz = z.SCRsz := rfl
  have e2 : (sr2h2qcfzkG z μ).n = z.n := rfl
  rw [e, e2, z.hSCRsz, z.hcapC]
  have := z.hItot
  omega

end Part22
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
NEED-WORD POLYNOMIAL (exact): `sr2h2qcfzk_needWord n = 10^11 * (n+1)^7`. `BIG τ ≤ 3000 (n+1)^7` using only
`nE, nT ≤ (n+1)^3`, `nSub ≤ n`, `2^w ≤ 16 n` and the geometry (cell mass `≤ 2^w`, row index `< nR`):
`msumT τ ≤ nTot τ * 2^w ≤ 16 (n+1)^5`, `rsumT τ ≤ nTot τ * nR τ ≤ (n+1)^7` (the degree 7 comes only from `rsumT`).
`Sr2h2qcfzkEx3` = `Sr2h2qcfzkEx2` + `hSub`, `hqn`, `hWd7`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The word polynomial: `K k` are the constants of `sr2h2qcfznt_exists` (nT ≤ K (L+1)^k 2^(246 L/100) ≤ K (n+1)^(k+3)). -/
def sr2h2qcfzk_needWord (K k n : ℕ) : ℕ := 10 ^ 11 * ((n + 1) ^ 7 + K * (n + 1) ^ (k + 3))

structure Sr2h2qcfzkEx3 (K k : ℕ) {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (lim : Limits) (z : Sr2h2qcfzlLay) (clo : ℕ → ℕ) : Prop where
  ex2 : Sr2h2qcfzkEx2 sub Fr lab lim z clo
  hSub : nSub ≤ 64 * E.x.n
  hqn : 2 ^ E.w ≤ 16 * E.x.n
  hT : lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100)
  hWd7 : (sr2h2qcfzk_needWord K k E.x.n : ℤ) ≤ lim.word

section Part23

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_mass_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) (X : ℕ)
    (hX : 2 ^ E.w ≤ X) :
    (sr2h2qcfzkG z μ).msumT τ ≤ (sr2h2qcfzkG z μ).nTot τ * X := by
  unfold Sr2h2qcfkG.msumT Sr2h2qcfkG.nTot
  have : ∀ y ∈ ((sr2h2qcfzkG z μ).itemsT τ).map (fun x => x.2.2), y ≤ X := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi, jj, hj, rfl⟩ := ((sr2h2qcfzkG z μ).mem_itemsT τ x).1 hx
    rw [sr2h2qcfzk_nR H hτ] at hi
    obtain ⟨hl, hc⟩ := sr2h2qcfzk_cells_read H hτ hi
    rw [hl] at hj
    obtain ⟨-, e2⟩ := hc jj hj
    show (sr2h2qcfzkG z μ).cm _ ≤ X
    rw [e2]
    have hm := List.getElem_mem hj
    generalize (sr2h2qcfkpCells E sub ((sr2hpcRows E sub Fr lab τ)[i]).2.1 ((sr2hpcRows E sub Fr lab τ)[i]).2.2)[jj] = p at hm ⊢
    unfold sr2h2qcfkpCells at hm
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨j, -, rfl⟩ := hm
    refine le_trans ?_ hX
    have := Finset.card_le_univ ((rootInstOfListInst E.x E.w).L ((sr2hpcRows E sub Fr lab τ)[i]).2.1 j)
    simpa [ZMod.card] using this
  have h2 := List.sum_le_card_nsmul _ _ this
  simpa [mul_comm] using h2

theorem sr2h2qcfzk_rsum_le (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).rsumT τ ≤ (sr2h2qcfzkG z μ).nTot τ * (sr2h2qcfzkG z μ).nR τ := by
  unfold Sr2h2qcfkG.rsumT Sr2h2qcfkG.nTot
  have : ∀ y ∈ ((sr2h2qcfzkG z μ).itemsT τ).map (fun x => x.2.1), y ≤ (sr2h2qcfzkG z μ).nR τ := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi, jj, hj, rfl⟩ := ((sr2h2qcfzkG z μ).mem_itemsT τ x).1 hx
    show i ≤ _
    omega
  have h2 := List.sum_le_card_nsmul _ _ this
  simpa [mul_comm] using h2

theorem sr2h2qcfzk_E3 (n m : ℕ) (h : m ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100)) : m ≤ (n + 1) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp at h; omega
  · have h1 : 2 ^ (Nat.log2 n * 38 / 100) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
    have h2 : n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) ≤ n ^ 2 * n := Nat.mul_le_mul_left _ h1
    have h3 : n ^ 2 * n ≤ (n + 1) ^ 3 := by nlinarith [Nat.zero_le n]
    omega

theorem sr2h2qcfzk_BIG_le {K k : ℕ} (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx3 K k sub Fr lab lim z clo)
    {τ : ℕ} (hτ : τ < lab.nT) :
    (sr2h2qcfzkG z μ).BIG τ ≤ 3000 * (E.x.n + 1) ^ 7 + 90 * (K * (E.x.n + 1) ^ (k + 3)) := by
  have hA : 1 ≤ E.x.n + 1 := by omega
  have p3 := sr2h2qcfzk_E3 _ _ X.ex2.hE
  have pT : lab.nT ≤ K * (E.x.n + 1) ^ (k + 3) := by
    have h1 := X.hT
    have hL : Nat.log2 E.x.n + 1 ≤ E.x.n + 1 := by
      rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
      · simp [h0]
      · have := Nat.lt_two_pow_self (n := Nat.log2 E.x.n)
        have := Nat.log2_self_le (n := E.x.n) (by omega)
        omega
    have h2 : 2 ^ (246 * Nat.log2 E.x.n / 100) ≤ (E.x.n + 1) ^ 3 := by
      calc 2 ^ (246 * Nat.log2 E.x.n / 100) ≤ 2 ^ (3 * Nat.log2 E.x.n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ Nat.log2 E.x.n) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ (E.x.n + 1) ^ 3 := by
          apply Nat.pow_le_pow_left
          rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
          · simp [h0]
          · have := Nat.log2_self_le (n := E.x.n) (by omega); omega
    have h3 : (Nat.log2 E.x.n + 1) ^ k ≤ (E.x.n + 1) ^ k := Nat.pow_le_pow_left hL _
    calc lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100) := h1
      _ ≤ K * (E.x.n + 1) ^ k * (E.x.n + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
      _ = K * (E.x.n + 1) ^ (k + 3) := by ring
  have a1 : E.x.n + 1 ≤ (E.x.n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have a3 : (E.x.n + 1) ^ 3 ≤ (E.x.n + 1) ^ 4 := Nat.pow_le_pow_right hA (by norm_num)
  have a4 : (E.x.n + 1) ^ 4 ≤ (E.x.n + 1) ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have a5 : (E.x.n + 1) ^ 4 * (E.x.n + 1) = (E.x.n + 1) ^ 5 := by ring
  have a5' : (E.x.n + 1) ^ 5 ≤ (E.x.n + 1) ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have a7 : (E.x.n + 1) ^ 4 * (E.x.n + 1) ^ 3 = (E.x.n + 1) ^ 7 := by ring
  have hI : z.Itot ≤ (E.x.n + 1) ^ 4 := by
    rw [z.hItot]
    have : z.nE * z.n ≤ (E.x.n + 1) ^ 3 * (E.x.n + 1) := by
      rw [H.hn]; exact Nat.mul_le_mul p3 (by omega)
    have e : (E.x.n + 1) ^ 3 * (E.x.n + 1) = (E.x.n + 1) ^ 4 := by ring
    omega
  have hn : (sr2h2qcfzkG z μ).n = E.x.n := H.hn
  have hnT : (sr2h2qcfzkG z μ).nT = lab.nT := H.hnT
  have hnS : (sr2h2qcfzkG z μ).nSub ≤ 64 * E.x.n := by
    have : (sr2h2qcfzkG z μ).nSub = nSub := H.hnSub
    have := X.hSub
    omega
  have hnn : (sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub ≤ 64 * (E.x.n + 1) ^ 4 := by
    rw [hn]
    have s2 : (E.x.n + 1) ^ 2 ≤ (E.x.n + 1) ^ 4 := Nat.pow_le_pow_right hA (by norm_num)
    have : E.x.n * (sr2h2qcfzkG z μ).nSub ≤ E.x.n * (64 * E.x.n) := Nat.mul_le_mul_left _ hnS
    nlinarith [Nat.zero_le E.x.n]
  have hSCR : (sr2h2qcfzkG z μ).SCRsz ≤ 22 * (E.x.n + 1) ^ 4 + 8 := by
    have e : (sr2h2qcfzkG z μ).SCRsz = z.SCRsz := rfl
    rw [e, z.hSCRsz, z.hcapC]
    have := z.hItot
    have : z.n = E.x.n := H.hn
    omega
  have hL : (sr2h2qcfzkG z μ).LayCap ≤ (E.x.n + 1) ^ 4 := by
    have : (sr2h2qcfzkG z μ).LayCap = z.Itot := z.hLayCap
    omega
  have hP : (sr2h2qcfzkG z μ).PrwCap ≤ 2 * (E.x.n + 1) ^ 4 := by
    have : (sr2h2qcfzkG z μ).PrwCap = 2 * z.Itot := z.hPrwCap
    omega
  have hK : (sr2h2qcfzkG z μ).KeyCap ≤ 4 * (E.x.n + 1) ^ 4 := by
    have : (sr2h2qcfzkG z μ).KeyCap = 4 * z.Itot := z.hKeyCap
    omega
  have hro : (sr2h2qcfzkG z μ).ro (sr2h2qcfzkG z μ).nT ≤ (E.x.n + 1) ^ 4 := by
    have := sr2h2qcfzk_ro_le H
    show (sr2h2qcfzkG z μ).ro z.nT ≤ _
    omega
  have hlo : (sr2h2qcfzkG z μ).lo (sr2h2qcfzkG z μ).nT ≤ (E.x.n + 1) ^ 4 := by
    have := sr2h2qcfzk_lo_le H X.ex2.ex
    have h2 : z.capC = z.nE * z.n := z.hcapC
    have : z.nE * z.n ≤ (E.x.n + 1) ^ 3 * (E.x.n + 1) := by
      rw [H.hn]; exact Nat.mul_le_mul p3 (by omega)
    have e : (E.x.n + 1) ^ 3 * (E.x.n + 1) = (E.x.n + 1) ^ 4 := by ring
    show (sr2h2qcfzkG z μ).lo z.nT ≤ _
    omega
  have hcoF : (sr2h2qcfzkG z μ).coF ((sr2h2qcfzkG z μ).n * (sr2h2qcfzkG z μ).nSub) ≤ (E.x.n + 1) ^ 4 := by
    have := sr2h2qcfzk_coF_le H
    have e : (sr2h2qcfzkG z μ).n = z.n := rfl
    have e2 : (sr2h2qcfzkG z μ).nSub = z.nSub := rfl
    have h3 : z.n * z.n ≤ (E.x.n + 1) ^ 4 := by
      rw [H.hn]; nlinarith [Nat.zero_le E.x.n]
    rw [e, e2]; omega
  have hT : (sr2h2qcfzkG z μ).nT ≤ K * (E.x.n + 1) ^ (k + 3) := by rw [hnT]; exact pT
  have hTot : (sr2h2qcfzkG z μ).nTot τ ≤ (E.x.n + 1) ^ 4 := by
    have hle : (sr2h2qcfzkG z μ).nTot τ ≤ ∑ τ ∈ Finset.range lab.nT, (sr2h2qcfzkG z μ).nTot τ :=
      Finset.single_le_sum (f := fun τ => (sr2h2qcfzkG z μ).nTot τ) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hτ)
    have := sr2h2qcfzk_Itot H
    omega
  have hR : (sr2h2qcfzkG z μ).nR τ ≤ (E.x.n + 1) ^ 3 := by
    have h1 := (sr2h2qcfzk_mono H).2 τ hτ
    have e : (sr2h2qcfzkG z μ).nR τ ≤ (sr2h2qcfzkG z μ).ro (τ + 1) := by unfold Sr2h2qcfkG.nR; omega
    have h2 := sr2h2qcfzk_ro_le H
    omega
  have hLen : (sr2h2qcfzkG z μ).len τ ≤ (E.x.n + 1) ^ 4 := by
    have := sr2h2qcfzk_len_le_nTot H hτ
    omega
  have hCh : (sr2h2qcfzkG z μ).nCh τ ≤ (E.x.n + 1) ^ 4 := by
    have := sr2h2qcfzk_nCh_le_len H hτ
    omega
  have hτK : τ ≤ K * (E.x.n + 1) ^ (k + 3) := by omega
  obtain ⟨hbC, hBR, hcap, hnCh⟩ := sr2h2qcfzk_par H hτ
  have hN := X.ex2.hNn τ hτ
  have hcp : (sr2h2qcfzkG z μ).cap τ ≤ (E.x.n + 1) ^ 4 := by
    rw [hcap]; have := sr2h2qcfzk_cap_le (E := E) (sr2hpcParT E lab τ); omega
  have hbr : (sr2h2qcfzkG z μ).BR τ ≤ (E.x.n + 1) ^ 4 := by
    rw [hBR]; have := sr2h2qcfzk_BR_le (E := E) (sr2hpcParT E lab τ); omega
  have hbc : (sr2h2qcfzkG z μ).bC τ ≤ (E.x.n + 1) ^ 4 := by
    rw [hbC]; have := sr2h2qcfzk_BC_le' (E := E) (sr2hpcParT E lab τ); omega
  have hms : (sr2h2qcfzkG z μ).msumT τ ≤ 16 * (E.x.n + 1) ^ 5 := by
    have h1 := sr2h2qcfzk_mass_le H hτ (16 * E.x.n) X.hqn
    have h2 : (sr2h2qcfzkG z μ).nTot τ * (16 * E.x.n) ≤ (E.x.n + 1) ^ 4 * (16 * (E.x.n + 1)) :=
      Nat.mul_le_mul hTot (by omega)
    have e : (E.x.n + 1) ^ 4 * (16 * (E.x.n + 1)) = 16 * (E.x.n + 1) ^ 5 := by ring
    omega
  have hrs : (sr2h2qcfzkG z μ).rsumT τ ≤ (E.x.n + 1) ^ 7 := by
    have h1 := sr2h2qcfzk_rsum_le H hτ
    have h2 : (sr2h2qcfzkG z μ).nTot τ * (sr2h2qcfzkG z μ).nR τ ≤ (E.x.n + 1) ^ 4 * (E.x.n + 1) ^ 3 :=
      Nat.mul_le_mul hTot hR
    omega
  unfold Sr2h2qcfkG.BIG
  omega

end Part23
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzk_bodyOK H X : Sr2h2qcfkBodyOK lim (sr2h2qcfzkG z μ) E sub Fr lab` from `Sr2h2qcfzkIn` and `Sr2h2qcfzkEx3`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Part24

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_hword {K k : ℕ} (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx3 K k sub Fr lab lim z clo) :
    ∀ τ < (sr2h2qcfzkG z μ).nT, (((sr2h2qcfzkG z μ).BIG τ : ℕ) : ℤ) ≤ lim.word := by
  intro τ hτ
  have hg : (sr2h2qcfzkG z μ).nT = lab.nT := H.hnT
  rw [hg] at hτ
  have h1 := sr2h2qcfzk_BIG_le H X hτ
  have h2 : (((sr2h2qcfzkG z μ).BIG τ : ℕ) : ℤ) ≤ ((3000 * (E.x.n + 1) ^ 7 + 90 * (K * (E.x.n + 1) ^ (k + 3)) : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h3 := X.hWd7
  unfold sr2h2qcfzk_needWord at h3
  have h4 : ((3000 * (E.x.n + 1) ^ 7 + 90 * (K * (E.x.n + 1) ^ (k + 3)) : ℕ) : ℤ) ≤
      ((10 ^ 11 * ((E.x.n + 1) ^ 7 + K * (E.x.n + 1) ^ (k + 3)) : ℕ) : ℤ) := by
    have : 3000 * (E.x.n + 1) ^ 7 + 90 * (K * (E.x.n + 1) ^ (k + 3)) ≤
        10 ^ 11 * ((E.x.n + 1) ^ 7 + K * (E.x.n + 1) ^ (k + 3)) := by
      generalize (E.x.n + 1) ^ 7 = a; generalize K * (E.x.n + 1) ^ (k + 3) = b; omega
    exact_mod_cast this
  omega

theorem sr2h2qcfzk_bodyOK {K k : ℕ} (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) (X : Sr2h2qcfzkEx3 K k sub Fr lab lim z clo) :
    Sr2h2qcfkBodyOK lim (sr2h2qcfzkG z μ) E sub Fr lab := by
  have hg : (sr2h2qcfzkG z μ).nT = lab.nT := H.hnT
  have hlay := sr2h2qcfzk_ok_lay z μ H.hspace (sr2h2qcfzk_ro_le H) (sr2h2qcfzk_lo_le H X.ex2.ex) (sr2h2qcfzk_coF_le H)
  obtain ⟨sRO, sCOFF, sPAR, sRD, sCW, sCO, sCJ, sCM, sOB, sSCR, sL, sP, sK, sC, sLI⟩ := hlay
  obtain ⟨dSI, dIL, dIP, dIK, dCI, dSL, dSP, dSK, dLP, dLK, dPK, dCS, dCL, dCP, dCK⟩ := sr2h2qcfzk_ok_dis z μ
  obtain ⟨hmC, hmR⟩ := sr2h2qcfzk_mono H
  have hnat := sr2h2qcfzk_ok_nat H X.ex2
  have hcaps := sr2h2qcfzk_caps H
  refine ⟨⟨H.hsw, sr2h2qcfzk_c100 H, fun a ha => (hnat a ha).1, fun a ha => (hnat a ha).2,
    sRO, sCOFF, sPAR, sRD, sCW, sCO, sCJ, sCM, sOB,
    sr2h2qcfzk_ok_inw z μ (sr2h2qcfzk_ro_le H) (sr2h2qcfzk_lo_le H X.ex2.ex) (sr2h2qcfzk_coF_le H),
    sSCR, sL, sP, sK, sC, sLI, dSI, dIL, dIP, dIK, dCI, dSL, dSP, dSK, dLP, dLK, dPK, dCS, dCL, dCP, dCK,
    hcaps.1, hcaps.2.1, hcaps.2.2, sr2h2qcfzk_hword H X,
    fun τ hτ => by rw [hg] at hτ; exact hmC τ hτ, fun τ hτ => by rw [hg] at hτ; exact hmR τ hτ,
    fun τ hτ => by rw [hg] at hτ; exact sr2h2qcfzk_fit H hτ,
    fun τ hτ => by rw [hg] at hτ; exact (sr2h2qcfzk_pos H hτ).1,
    fun τ hτ => by rw [hg] at hτ; exact (sr2h2qcfzk_pos H hτ).2.1,
    fun τ hτ => by rw [hg] at hτ; exact (sr2h2qcfzk_pos H hτ).2.2,
    fun τ hτ i hi => by rw [hg] at hτ; exact (sr2h2qcfzk_coln H hτ i hi).1,
    fun τ hτ i hi i' hi' he => by rw [hg] at hτ; exact (sr2h2qcfzk_coln H hτ i hi).2 i' hi' he,
    fun τ hτ => by rw [hg] at hτ; exact sr2h2qcfzk_lenCh H hτ,
    fun τ hτ i hi => by rw [hg] at hτ; exact (sr2h2qcfzk_kr H hτ i hi).1,
    fun τ hτ i hi => by rw [hg] at hτ; exact ⟨(sr2h2qcfzk_kr H hτ i hi).2.1, (sr2h2qcfzk_kr H hτ i hi).2.2.1⟩,
    sr2h2qcfzk_monoCO H,
    fun τ hτ => by rw [hg] at hτ; exact sr2h2qcfzk_cellcol H hτ,
    fun τ hτ => by rw [hg] at hτ; exact sr2h2qcfzk_cmpos H hτ,
    fun τ hτ i hi => by rw [hg] at hτ; exact (sr2h2qcfzk_kr H hτ i hi).2.2.2,
    fun τ hτ c _ => by rw [hg] at hτ; exact sr2h2qcfzk_hnCs H hτ c⟩, hg,
    sr2h2qcfzk_nTw H X.ex2.ex, fun τ hτ => by rw [hg] at hτ; exact (sr2h2qcfzk_par H hτ).2.2.2,
    fun τ hτ c _ => by rw [hg] at hτ; exact sr2h2qcfzk_blk H hτ c⟩

end Part24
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
# Stage F RAM, prefix bridge, part 1: stable regions give read ranges (`ModSr2Hub2PlanQCoreFRamZP6`), prefix `sr2h2qcfzp`
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Range lemma.** If `P` holds in every memory agreeing with `μ` on `[S, R)`, and `P μ'` forces `0 ≤ μ' x` whenever `μ'`
agrees with `μ` away from `x`, then `x ∈ [S, R)` (otherwise set `μ' x := -1`). -/
theorem sr2h2qcfzp_loc_nn {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R x : ℕ}
    (h : Sr2h2qcLoc P μ S R)
    (hx : ∀ μ' : ℕ → ℤ, P μ' → (∀ y, y ≠ x → μ' y = μ y) → 0 ≤ μ' x) : S ≤ x ∧ x < R := by
  by_contra hc
  have hP := h (Function.update μ x (-1)) (fun a h1 h2 => by
    rw [Function.update_of_ne]
    intro hax; apply hc; subst hax; exact ⟨h1, h2⟩)
  have := hx _ hP (fun y hy => Function.update_of_ne hy _ _)
  simp at this

/-- A word of `μ'` that equals a natural number and is read at an address other than `x`. -/
theorem sr2h2qcfzp_ptr {μ μ' : ℕ → ℤ} {x y c c' : ℕ} (hag : ∀ y', y' ≠ x → μ' y' = μ y')
    (hy : y ≠ x) (h1 : μ y = (c : ℤ)) (h2 : μ' y = (c' : ℤ)) : c' = c := by
  have := hag y hy
  rw [h1, h2] at this
  exact_mod_cast this

/-- Region A: header and arrays lie in `[S, R)`. -/
theorem sr2h2qcfzp_regA {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ} {S R : ℕ}
    (hA : Sr2h2qcLoc (Sr2h2qcSubAt A S) μ S R) :
    ∃ SUB SRK ORIG : ℕ, μ S = (A.nSub : ℤ) ∧ μ (S + 1) = (SUB : ℤ) ∧ μ (S + 3) = (ORIG : ℤ) ∧
      (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
      (∀ s : Fin A.nSub, μ (ORIG + s.val) = ((A.orig s).val : ℤ)) ∧
      S + 4 ≤ R ∧ SUB + E.x.n ≤ R ∧ ORIG + A.nSub ≤ R := by
  obtain ⟨SUB, SRK, ORIG, h0, h1, h2, h3, hS, hK, hO⟩ := sr2h2qc_loc_now hA
  have hn := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  have r3 : S + 3 < R := (sr2h2qcfzp_loc_nn hA (x := S + 3) (fun μ' hP _ => by
    obtain ⟨_, _, _, _, _, _, h3', -⟩ := hP
    rw [h3']; exact Int.natCast_nonneg _)).2
  refine ⟨SUB, SRK, ORIG, h0, h1, h3, hS, hO, by omega, ?_, ?_⟩
  · have := (sr2h2qcfzp_loc_nn hA (x := SUB + (E.x.n - 1)) (fun μ' hP hag => by
      obtain ⟨SUB', SRK', ORIG', _, h1', _, _, hS', -⟩ := hP
      by_cases hx : S + 1 = SUB + (E.x.n - 1)
      · rw [← hx, h1']; exact Int.natCast_nonneg _
      · have e := sr2h2qcfzp_ptr hag (y := S + 1) hx h1 h1'
        subst e
        rw [hS' ⟨E.x.n - 1, by omega⟩]; exact Int.natCast_nonneg _)).2
    omega
  · have := (sr2h2qcfzp_loc_nn hA (x := ORIG + (A.nSub - 1)) (fun μ' hP hag => by
      obtain ⟨SUB', SRK', ORIG', _, _, _, h3', _, _, hO'⟩ := hP
      by_cases hx : S + 3 = ORIG + (A.nSub - 1)
      · rw [← hx, h3']; exact Int.natCast_nonneg _
      · have e := sr2h2qcfzp_ptr hag (y := S + 3) hx h3 h3'
        subst e
        rw [hO' ⟨A.nSub - 1, by omega⟩]; exact Int.natCast_nonneg _)).2
    omega


/-- Region C: the frame header, `nCls`, the class map and `BIN` lie in `[S, R)`. -/
theorem sr2h2qcfzp_regC {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ : ℕ → ℤ} {S R : ℕ}
    (hn : 0 < E.x.n) (hnS : 0 < nSub)
    (hC : Sr2h2qcLoc (Sr2h2qcFrmAt Fr S) μ S R) :
    ∃ FRM : ℕ, μ S = (FRM : ℤ) ∧ S + 9 ≤ R ∧ FRM + 11 ≤ R ∧ μ (FRM + 9) = (Fr.F.nCls : ℤ) ∧
      (∃ PCL : ℕ, μ (FRM + 10) = (PCL : ℤ) ∧
        (∀ (v : Fin E.x.n) (a : Fin nSub), μ (PCL + v.val * nSub + a.val) = ((Fr.F.cls (v, a)).val : ℤ)) ∧
        PCL + E.x.n * nSub ≤ R) ∧
      (∃ BIN : ℕ, μ (FRM + 5) = (BIN : ℤ) ∧
        (∀ (v : Fin E.x.n) (a : Fin nSub), μ (BIN + v.val * nSub + a.val) = ((Fr.F.bin (v, a)).val : ℤ)) ∧
        BIN + E.x.n * nSub ≤ R) := by
  obtain ⟨FRM, DEC, h0, h1, h2, h3, h4, h5, h6, h7, h8, hF, hD⟩ := sr2h2qc_loc_now hC
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, hmenu, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hcls, hbin, hrow, hmid, hphi⟩ := hF
  obtain ⟨k, hk⟩ : ∃ k, E.x.n = k + 1 := ⟨E.x.n - 1, by omega⟩
  have r8 : S + 8 < R := (sr2h2qcfzp_loc_nn hC (x := S + 8) (fun μ' hP _ => by
    obtain ⟨_, _, h0', h1', h2', h3', h4', h5', h6', h7', h8', -⟩ := hP
    rw [h8']; exact Int.natCast_nonneg _)).2
  have rS : S < R := (sr2h2qcfzp_loc_nn hC (x := S) (fun μ' hP _ => by
    obtain ⟨_, _, h0', -⟩ := hP
    rw [h0']; exact Int.natCast_nonneg _)).2
  have r10 : FRM + 10 < R := (sr2h2qcfzp_loc_nn hC (x := FRM + 10) (fun μ' hP hag => by
    obtain ⟨FRM', DEC', h0', _, _, _, _, _, _, _, _, hF', -⟩ := hP
    obtain ⟨ie', BIN', ROW', MID', PHI', PCL', hm', f0', f1', f2', f3', f4', f5', f6', f7', f8', f9', f10', f11', hcls', hbin', hrow', hmid', hphi'⟩ := hF'
    by_cases hx : S = FRM + 10
    · rw [← hx, h0']; exact Int.natCast_nonneg _
    · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
      subst e
      rw [f10']; exact Int.natCast_nonneg _)).2
  have rP : PCL + E.x.n * nSub ≤ R := by
    have := (sr2h2qcfzp_loc_nn hC (x := PCL + k * nSub + (nSub - 1)) (fun μ' hP hag => by
      obtain ⟨FRM', DEC', h0', _, _, _, _, _, _, _, _, hF', -⟩ := hP
      obtain ⟨ie', BIN', ROW', MID', PHI', PCL', hm', f0', f1', f2', f3', f4', f5', f6', f7', f8', f9', f10', f11', hcls', hbin', hrow', hmid', hphi'⟩ := hF'
      by_cases hx : S = PCL + k * nSub + (nSub - 1)
      · rw [← hx, h0']; exact Int.natCast_nonneg _
      · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
        subst e
        by_cases hx2 : FRM' + 10 = PCL + k * nSub + (nSub - 1)
        · rw [← hx2, f10']; exact Int.natCast_nonneg _
        · have e2 := sr2h2qcfzp_ptr hag (y := FRM' + 10) hx2 e10 f10'
          subst e2
          rw [(hcls' ⟨k, by omega⟩ ⟨nSub - 1, by omega⟩ : μ' (PCL' + k * nSub + (nSub - 1)) = _)]
          exact Int.natCast_nonneg _)).2
    rw [hk, Nat.succ_mul]; omega
  have rB : BIN + E.x.n * nSub ≤ R := by
    have := (sr2h2qcfzp_loc_nn hC (x := BIN + k * nSub + (nSub - 1)) (fun μ' hP hag => by
      obtain ⟨FRM', DEC', h0', _, _, _, _, _, _, _, _, hF', -⟩ := hP
      obtain ⟨ie', BIN', ROW', MID', PHI', PCL', hm', f0', f1', f2', f3', f4', f5', f6', f7', f8', f9', f10', f11', hcls', hbin', hrow', hmid', hphi'⟩ := hF'
      by_cases hx : S = BIN + k * nSub + (nSub - 1)
      · rw [← hx, h0']; exact Int.natCast_nonneg _
      · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
        subst e
        by_cases hx2 : FRM' + 5 = BIN + k * nSub + (nSub - 1)
        · rw [← hx2, f5']; exact Int.natCast_nonneg _
        · have e2 := sr2h2qcfzp_ptr hag (y := FRM' + 5) hx2 e5 f5'
          subst e2
          rw [(hbin' ⟨k, by omega⟩ ⟨nSub - 1, by omega⟩ : μ' (BIN' + k * nSub + (nSub - 1)) = _)]
          exact Int.natCast_nonneg _)).2
    rw [hk, Nat.succ_mul]; omega
  refine ⟨FRM, h0, by omega, by omega, e9, ⟨PCL, e10, hcls, rP⟩, ⟨BIN, e5, hbin, rB⟩⟩

/-- The class-table word of a tuple in region D (`nb = 1`: `(pop, sig)`; `sig τ` has one entry). -/
theorem sr2h2qcfzp_cls_get {E : Sr2PlanEnv} {M : ℕ} (Sl : Sr2hpySel E sr2hrdD.rg M) {μ : ℕ → ℤ} {CLS : ℕ}
    (hclsn : μ CLS = (((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ)).length : ℤ))
    (hcls : ∀ τ (hτ : τ < ((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ)).length),
      μ (CLS + 1 + (1 + 1) * τ) = ((((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ))[τ]).1 : ℤ) ∧
      ((((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ))[τ]).2.length = 1) ∧
      ∀ r (hr : r < ((((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ))[τ]).2.length)),
        μ (CLS + 1 + (1 + 1) * τ + 1 + r) =
          ((((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ))[τ]).2[r] : ℕ)) :
    μ CLS = (Sl.dat.lab.nT : ℤ) ∧ ∀ τ < Sl.dat.lab.nT, ∃ x : ℕ, Sl.dat.lab.sig τ = [x] ∧
      μ (CLS + 2 + 2 * τ) = (x : ℤ) := by
  refine ⟨by simpa using hclsn, fun τ hτ => ?_⟩
  have hτ' : τ < ((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ)).length := by simpa using hτ
  obtain ⟨-, hl, hw⟩ := hcls τ hτ'
  have hsg : (Sl.dat.lab.sig τ).length = 1 := by simpa using hl
  obtain ⟨x, hx⟩ : ∃ x, Sl.dat.lab.sig τ = [x] := by
    match h : Sl.dat.lab.sig τ, hsg with
    | [x], _ => exact ⟨x, rfl⟩
  refine ⟨x, hx, ?_⟩
  have := hw 0 (by rw [hl]; norm_num)
  have e : CLS + 1 + (1 + 1) * τ + 1 + 0 = CLS + 2 + 2 * τ := by omega
  rw [e] at this
  rw [this]
  simp [hx]

/-- Region D: header, edge table and class table, and their extents. -/
theorem sr2h2qcfzp_regD {E : Sr2PlanEnv} {M : ℕ} (Sl : Sr2hpySel E sr2hrdD.rg M) {μ : ℕ → ℤ} {S R : ℕ}
    (hD : Sr2h2qcLoc (Sr2h2qcLabAt Sl S) μ S R) :
    ∃ (EDG CLS : ℕ) (lst : List (Sr2lcEdge E.x.n E.x.n Sl.nSub)),
      μ S = (EDG : ℤ) ∧ μ (S + 1) = (CLS : ℤ) ∧ S + 3 ≤ R ∧
      lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) Sl.sub Sl.Fr.F ∧
      μ EDG = (lst.length : ℤ) ∧
      (∀ q (hq : q < lst.length),
        μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 4) = (Sl.dat.lab.etup lst[q] : ℤ)) ∧
      μ CLS = (Sl.dat.lab.nT : ℤ) ∧
      (∀ τ < Sl.dat.lab.nT, ∃ x : ℕ, Sl.dat.lab.sig τ = [x] ∧ μ (CLS + 2 + 2 * τ) = (x : ℤ)) ∧
      EDG + 1 + 5 * lst.length ≤ R ∧ CLS + 1 + 2 * Sl.dat.lab.nT ≤ R := by
  obtain ⟨EDG, CLS, nb, h0, h1, h2, ⟨lst, hnd, hfin, hlen, hedge, hclsn, hcls⟩, hnb⟩ := sr2h2qc_loc_now hD
  subst hnb
  obtain ⟨hcn, hsg⟩ := sr2h2qcfzp_cls_get Sl hclsn hcls
  have rS : S < R := (sr2h2qcfzp_loc_nn hD (x := S) (fun μ' hP _ => by
    obtain ⟨_, _, _, h0', -⟩ := hP; rw [h0']; exact Int.natCast_nonneg _)).2
  have rS1 : S + 1 < R := (sr2h2qcfzp_loc_nn hD (x := S + 1) (fun μ' hP _ => by
    obtain ⟨_, _, _, _, h1', -⟩ := hP; rw [h1']; exact Int.natCast_nonneg _)).2
  have rS2 : S + 2 < R := (sr2h2qcfzp_loc_nn hD (x := S + 2) (fun μ' hP _ => by
    obtain ⟨_, _, _, _, _, h2', -⟩ := hP; rw [h2']; exact Int.natCast_nonneg _)).2
  have rE0 : EDG < R := (sr2h2qcfzp_loc_nn hD (x := EDG) (fun μ' hP hag => by
    obtain ⟨EDG', CLS', nb', h0', _, _, ⟨lst', _, _, hlen', _⟩, -⟩ := hP
    by_cases hx : S = EDG
    · rw [← hx, h0']; exact Int.natCast_nonneg _
    · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
      subst e; rw [hlen']; exact Int.natCast_nonneg _)).2
  have rEd : EDG + 1 + 5 * lst.length ≤ R := by
    rcases Nat.eq_zero_or_pos lst.length with h | h
    · omega
    · have := (sr2h2qcfzp_loc_nn hD (x := EDG + 1 + 5 * (lst.length - 1) + 4) (fun μ' hP hag => by
        obtain ⟨EDG', CLS', nb', h0', _, _, ⟨lst', _, _, hlen', hedge', _⟩, -⟩ := hP
        by_cases hx : S = EDG + 1 + 5 * (lst.length - 1) + 4
        · rw [← hx, h0']; exact Int.natCast_nonneg _
        · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
          subst e
          have hx2 : EDG' ≠ EDG' + 1 + 5 * (lst.length - 1) + 4 := by omega
          have e2 := sr2h2qcfzp_ptr hag (y := EDG') hx2 hlen hlen'
          have hq : lst.length - 1 < lst'.length := by omega
          rw [(hedge' _ hq).2.2.2.2]; exact Int.natCast_nonneg _)).2
      omega
  have rC0 : CLS < R := (sr2h2qcfzp_loc_nn hD (x := CLS) (fun μ' hP hag => by
    obtain ⟨EDG', CLS', nb', h0', h1', _, ⟨lst', _, _, _, _, hclsn', _⟩, -⟩ := hP
    by_cases hx : S + 1 = CLS
    · rw [← hx, h1']; exact Int.natCast_nonneg _
    · have e := sr2h2qcfzp_ptr hag (y := S + 1) hx h1 h1'
      subst e; rw [hclsn']; exact Int.natCast_nonneg _)).2
  have rCl : CLS + 1 + 2 * Sl.dat.lab.nT ≤ R := by
    rcases Nat.eq_zero_or_pos Sl.dat.lab.nT with h | h
    · omega
    · have := (sr2h2qcfzp_loc_nn hD (x := CLS + 2 + 2 * (Sl.dat.lab.nT - 1)) (fun μ' hP hag => by
        obtain ⟨EDG', CLS', nb', h0', h1', _, ⟨lst', _, _, _, _, hclsn', hcls'⟩, hnb'⟩ := hP
        by_cases hx : S + 1 = CLS + 2 + 2 * (Sl.dat.lab.nT - 1)
        · rw [← hx, h1']; exact Int.natCast_nonneg _
        · have e := sr2h2qcfzp_ptr hag (y := S + 1) hx h1 h1'
          subst e
          subst hnb'
          obtain ⟨-, hsg'⟩ := sr2h2qcfzp_cls_get Sl hclsn' hcls'
          obtain ⟨x, -, hxw⟩ := hsg' (Sl.dat.lab.nT - 1) (by omega)
          rw [hxw]; exact Int.natCast_nonneg _)).2
      omega
  exact ⟨EDG, CLS, lst, h0, h1, by omega, hfin, hlen, hedge, hcn, hsg, rEd, rCl⟩

/-- Region E: the phase pointer and the phase array. -/
theorem sr2h2qcfzp_regE {E : Sr2PlanEnv} {nCls : ℕ} {ξ : ℕ → ZMod (2 ^ E.w)} {μ : ℕ → ℤ} {S R : ℕ}
    (hnC : 0 < nCls) (hP : Sr2h2qcLoc (Sr2h2qcPhAt (E := E) nCls ξ S) μ S R) :
    ∃ PH : ℕ, μ S = (PH : ℤ) ∧ S + 1 ≤ R ∧ PH + nCls ≤ R := by
  obtain ⟨PH, h0, hph⟩ := sr2h2qc_loc_now hP
  have rS : S < R := (sr2h2qcfzp_loc_nn hP (x := S) (fun μ' hP' _ => by
    obtain ⟨_, h0', -⟩ := hP'; rw [h0']; exact Int.natCast_nonneg _)).2
  refine ⟨PH, h0, by omega, ?_⟩
  have := (sr2h2qcfzp_loc_nn hP (x := PH + (nCls - 1)) (fun μ' hP' hag => by
    obtain ⟨PH', h0', hph'⟩ := hP'
    by_cases hx : S = PH + (nCls - 1)
    · rw [← hx, h0']; exact Int.natCast_nonneg _
    · have e := sr2h2qcfzp_ptr hag (y := S) hx h0 h0'
      subst e
      rw [hph' (nCls - 1) (by omega)]; exact Int.natCast_nonneg _)).2
  omega

/-! ## Static context words -/

/-- The context words read by the prologue (`TALLY_CTX + 0, 7, 8, 16, 20, 21`), at any memory agreeing with the static block. -/
theorem sr2h2qcfzp_ctxw {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {μ : ℕ → ℤ} (hst : ∀ a, E.tallyStatic a → μ a = E.μ2 a) :
    μ E.ctx.TALLY_CTX = (E.R : ℤ) ∧ μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) ∧
      μ (E.ctx.TALLY_CTX + 8) = (E.x.q : ℤ) ∧ μ (E.ctx.TALLY_CTX + 9) = (E.w : ℤ) + 1 ∧ μ (E.ctx.TALLY_CTX + 16) = (E.csr.L_OFF : ℤ) ∧
      μ (E.ctx.TALLY_CTX + 20) = (E.READ_BLK : ℤ) ∧ μ (E.ctx.TALLY_CTX + 21) = (E.READ_I : ℤ) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25⟩ := hOk.hctx
  have hs : ∀ k, k < 32 → μ (E.ctx.TALLY_CTX + k) = E.μ2 (E.ctx.TALLY_CTX + k) := fun k hk =>
    hst _ ((hOk.hstat _).2 (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hs 0 (by norm_num); simpa using this.trans c0
  · exact (hs 7 (by norm_num)).trans c7
  · exact (hs 8 (by norm_num)).trans c8
  · have := (hs 9 (by norm_num)).trans c9; simpa using this
  · exact (hs 16 (by norm_num)).trans c16
  · exact (hs 20 (by norm_num)).trans c20
  · exact (hs 21 (by norm_num)).trans c21

/-- Static addresses lie below `TALLY_CTX`, which lies below `BASE` (`PLAN_SCR ≤ BASE`). -/
theorem sr2h2qcfzp_statrng {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {BASE : ℕ} (hB : E.PLAN_SCR ≤ BASE) :
    E.csr.L_OFF + E.x.n * E.x.n + 1 ≤ E.ctx.TALLY_CTX ∧ E.READ_BLK + E.x.n * E.x.n ≤ E.ctx.TALLY_CTX ∧
      E.READ_I + E.x.n * E.x.n ≤ E.ctx.TALLY_CTX ∧ E.csr.L_VAL + E.x.n * E.x.n * E.x.q ≤ E.ctx.TALLY_CTX ∧
      E.ctx.TALLY_CTX + 32 ≤ BASE := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hOk.hcsrLay
  have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
  have := hOk.hl6; have := hOk.hl7
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## The read values of the prologue -/

/-- The values the prologue reads, defined from the entry memory (`μ`) and the stage arguments. -/
def sr2h2qcfzqVals (E : Sr2PlanEnv) (nPools POOL_IN BASE RA RB RC RD RE : ℕ) (μ : ℕ → ℤ) : Sr2h2qcfzpVals where
  TC := E.ctx.TALLY_CTX
  nPools := nPools
  POOLIN := POOL_IN
  BASE := BASE
  RA := RA
  RB := RB
  RC := RC
  RD := RD
  RE := RE
  MW := E.x.q
  LOFF := E.csr.L_OFF
  RBLK := E.READ_BLK
  RI := E.READ_I
  SUB := (μ (BASE + 6)).toNat
  ORIGs := (μ (BASE + 8)).toNat
  FRM := (μ RB).toNat
  clsS := (μ ((μ RB).toNat + 10)).toNat
  EDGh := (μ RC).toNat
  CLS := (μ (RC + 1)).toNat
  PHs := (μ RD).toNat
  w := E.w

theorem sr2h2qcfzq_toNat {μ : ℕ → ℤ} {x c : ℕ} (h : μ x = (c : ℤ)) : (μ x).toNat = c := by
  rw [h]; simp

/-- **The prologue reads.** `Sr2h2qcfzpRd` at the values `sr2h2qcfzqVals`, from the entry context. -/
theorem sr2h2qcfzq_rd {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {nPools POOL_IN BASE : ℕ} {p : ℕ → Fin nPools}
    {μ0 μ : ℕ → ℤ} {M : ℕ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)}
    (hst : ∀ a, E.tallyStatic a → μ a = E.μ2 a) (hB : E.PLAN_SCR ≤ BASE)
    (hC : Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ) (z : Sr2h2qcfzlLay)
    (hRE : z.RE = RE) (hsp : E.lim.space = z.space) (hzn : z.n = E.x.n) (hzSub : z.nSub = A.nSub)
    (hzRd : z.nRd = E.R) (hzCls : z.nCls = Fr.F.nCls)
    (hzE : μ ((μ RC).toNat) = (z.nE : ℤ)) (hzT : μ ((μ (RC + 1)).toNat) = (z.nT : ℤ)) :
    Sr2h2qcfzpRd E.lim μ z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  obtain ⟨c0, c7, c8, c9, c16, c20, c21⟩ := sr2h2qcfzp_ctxw hOk hst
  obtain ⟨-, -, -, -, hTC⟩ := sr2h2qcfzp_statrng hOk hB
  obtain ⟨SUB, SRK, ORIG, a0, a1, a3, aS, aO, aR, aSUB, aORIG⟩ := sr2h2qcfzp_regA hLocA
  obtain ⟨FRM, f0, fR, fFRM, fnC, ⟨PCL, fc, -, -⟩, -⟩ := sr2h2qcfzp_regC hn hnS hLocC
  obtain ⟨EDG, CLS, lst, d0, d1, dR, -, dlen, -, -, -, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
  obtain ⟨PH, e0, eR, ePH⟩ := sr2h2qcfzp_regE (E := E) (nCls := Fr.F.nCls) (ξ := ξ)
    (Fin.pos (Fr.F.cls (⟨0, hn⟩, ⟨0, hnS⟩))) hLocE
  have vSUB : (μ (BASE + 6)).toNat = SUB := sr2h2qcfzq_toNat a1
  have vORIG : (μ (BASE + 8)).toNat = ORIG := sr2h2qcfzq_toNat a3
  have vFRM : (μ RB).toNat = FRM := sr2h2qcfzq_toNat f0
  have vcls : (μ (FRM + 10)).toNat = PCL := sr2h2qcfzq_toNat fc
  have vEDG : (μ RC).toNat = EDG := sr2h2qcfzq_toNat d0
  have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
  have vPH : (μ RD).toNat = PH := sr2h2qcfzq_toNat e0
  refine ⟨hRE.symm, hsp, ?_, ?_, ?_, c8, c16, ?_, c20, c21, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzE, ?_, ?_, hzT, ?_, ?_, ?_⟩
  · rw [hzn]; exact hn
  · show E.ctx.TALLY_CTX + 22 ≤ z.RE
    omega
  · rw [hzn]; exact c7
  · rw [hzRd]; exact c0
  · show BASE + 9 ≤ z.RE
    omega
  · rw [hzSub]; exact a0
  · show μ (BASE + 6) = (((μ (BASE + 6)).toNat : ℕ) : ℤ)
    rw [vSUB]; exact a1
  · show μ (BASE + 8) = (((μ (BASE + 8)).toNat : ℕ) : ℤ)
    rw [vORIG]; exact a3
  · show RB < z.RE
    omega
  · show μ RB = (((μ RB).toNat : ℕ) : ℤ)
    rw [vFRM]; exact f0
  · show (μ RB).toNat + 11 ≤ z.RE
    rw [vFRM]; omega
  · show μ ((μ RB).toNat + 9) = (z.nCls : ℤ)
    rw [vFRM, hzCls]; exact fnC
  · show μ ((μ RB).toNat + 10) = (((μ ((μ RB).toNat + 10)).toNat : ℕ) : ℤ)
    rw [vFRM, vcls]; exact fc
  · show RC + 2 ≤ z.RE
    omega
  · show μ RC = (((μ RC).toNat : ℕ) : ℤ)
    rw [vEDG]; exact d0
  · show (μ RC).toNat + 1 ≤ z.RE
    rw [vEDG]; omega
  · show μ (RC + 1) = (((μ (RC + 1)).toNat : ℕ) : ℤ)
    rw [vCLS]; exact d1
  · show (μ (RC + 1)).toNat + 1 ≤ z.RE
    rw [vCLS]; omega
  · show RD < z.RE
    omega
  · show μ RD = (((μ RD).toNat : ℕ) : ℤ)
    rw [vPH]; exact e0
  · exact c9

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
# Stage F, final composition, piece 3: `hpos` from the root CSR (`ModSr2Hub2PlanQCoreFRamZC3`), prefix `sr2h2qcfzc`

`sr2h2qcfzc_hpos`: the second assembler fact left by BR (`hpos`) is derivable from `Sr2PlanEnv.Ok` (`hLR` with the CSR's
`hl_mem_iff`) when G's `lo` is the root CSR offset array `E.csr.lOff` (read at `E.csr.L_OFF` in memory by `hlOff_mem`),
so nothing new has to be added to `Sr2PlanEnv.Ok`. `hsb` is not a fact either: take G's `SB` := the region A array `SUB`
(`Sr2h2qcSubAt`: `μ (SUB + j) = sub j`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzc_hpos {N0 kT : ℕ} {planNeed : List ℕ → Light.Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n) :
    0 < sr2h2qcfgD E.csr.lOff (d1 * E.x.n + j) ↔
      ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty := by
  have hq : d1 * E.x.n + j < E.x.n * E.x.n := by
    calc d1 * E.x.n + j < d1 * E.x.n + E.x.n := by omega
      _ = (d1 + 1) * E.x.n := by ring
      _ ≤ E.x.n * E.x.n := Nat.mul_le_mul_right _ h1
  have hmono : ∀ a b, a ≤ b → b ≤ E.x.n * E.x.n → E.csr.lOff a ≤ E.csr.lOff b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (E.csr.hlOff_mono b (by omega))
  have hmem := E.csr.hl_mem_iff ⟨d1, h1⟩ ⟨j, hj⟩
  unfold sr2h2qcfgD
  constructor
  · intro hd
    have hlt : E.csr.lOff (d1 * E.x.n + j) < E.csr.lOff (d1 * E.x.n + j + 1) := by omega
    set p := E.csr.lOff (d1 * E.x.n + j)
    have hp : p < E.csr.lOff (E.x.n * E.x.n) :=
      lt_of_lt_of_le hlt (hmono _ _ (by omega) (by omega))
    obtain ⟨h0, h2⟩ := hOk.hLR p hp
    refine ⟨((E.μ2 (E.csr.L_VAL + p)).toNat : ZMod (2 ^ E.w)), (hmem _).2 ⟨p, le_rfl, hlt, ?_⟩⟩
    rw [ZMod.val_natCast_of_lt]
    · exact (Int.toNat_of_nonneg h0).symm
    · have : ((E.μ2 (E.csr.L_VAL + p)).toNat : ℤ) < ((2 ^ E.w : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; exact h2
      exact_mod_cast this
  · rintro ⟨l, hl⟩
    obtain ⟨p, h1', h2', -⟩ := (hmem l).1 hl
    simp only [Fin.val_mk] at h1' h2'
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, prefix bridge, part 2: math context and parts P, R, G (`ModSr2Hub2PlanQCoreFRamZP7`), prefix `sr2h2qcfzp`
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The word bound the prefix needs (one polynomial in `n`). -/
def sr2h2qcfzqWd (n : ℕ) : ℕ := 10 ^ 11 * (n + 1) ^ 4

/-- The math context: from the stage's contexts, the selection is `OK`, its labelling valid. -/
theorem sr2h2qcfzq_math {M : ℕ} (hM : 10 ^ 98 ≤ M) : ∃ N1 : ℕ, ∀ (N0 : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools),
      S.OK orig → Sr2h2sPhase S orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      Sr2hrb2Ctx M E p S orig ∧ S.LabOK := by
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max N2 16, fun N0 planNeed E hN hOk nPools p S orig hS hPh hsub => ?_⟩
  have hN2 : N2 ≤ N0 := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N0 := le_trans (le_max_right _ _) hN
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab := sr2hrp_lab M hM E S orig hS hT
  have hG : (S.geo2 orig S.Fr.ξ).Ok p := sr2h2y_ok S orig p hS hlab hsub
  exact ⟨⟨hS, hPh, hG, hT⟩, hlab⟩

/-- `nSub ≤ 64 n`. -/
theorem sr2h2qcfzq_nSub_le {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {p : ℕ → Fin nPools} (A : Sr2h2qcSub E nPools) (hA : A.OK p) :
    A.nSub ≤ 64 * E.x.n := by
  have h := hA.hnSub
  have h1 : 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ 2 ^ Nat.log2 E.x.n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : 0 < E.x.n := A.hn
  have h2 : 2 ^ Nat.log2 E.x.n ≤ E.x.n := Nat.log2_self_le (by omega)
  omega

theorem sr2h2qcfzq_wn {n : ℕ} {w : ℤ} (hW : (sr2h2qcfzqWd n : ℤ) ≤ w) :
    2 * (10 ^ 10 : ℤ) * ((n : ℤ) * n + 1) ≤ w := by
  refine le_trans ?_ hW
  unfold sr2h2qcfzqWd
  push_cast
  have h1 : (n : ℤ) * n + 1 ≤ ((n : ℤ) + 1) ^ 4 := by
    have : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this, mul_nonneg (mul_nonneg this this) (mul_nonneg this this)]
  nlinarith

/-- **The entry bundle** of the prefix: the stage's hypotheses with the layout record `z` tied to the values read. -/
structure Sr2h2qcfzqEnt (M N0 : ℕ) {kT : ℕ} (planNeed : List ℕ → Need) (E : Sr2PlanEnv) {nPools : ℕ}
    (POOL_IN BASE : ℕ) (p : ℕ → Fin nPools) (μ0 μ : ℕ → ℤ) (RA RB RC RD RE : ℕ) (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)) (z : Sr2h2qcfzlLay) : Prop where
  hM : 10 ^ 98 ≤ M
  hOk : Sr2PlanEnv.Ok N0 kT planNeed E
  hN100 : 2 ^ 100 ≤ N0
  hNM : 4 * M ≤ N0
  hStd : Std E.lim
  hst : ∀ a, E.tallyStatic a → μ a = E.μ2 a
  hB : E.PLAN_SCR ≤ BASE
  hC : Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ
  hWd : (sr2h2qcfzqWd E.x.n : ℤ) ≤ E.lim.word
  hLab : (A.sel M φ { Fr with ξ := ξ }).LabOK
  hRE : z.RE = RE
  hsp : E.lim.space = z.space
  hzn : z.n = E.x.n
  hzSub : z.nSub = A.nSub
  hzRd : z.nRd = E.R
  hzCls : z.nCls = Fr.F.nCls
  hzE : μ ((μ RC).toNat) = (z.nE : ℤ)
  hzT : μ ((μ (RC + 1)).toNat) = (z.nT : ℤ)

theorem sr2h2qcfzq_rd' {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    Sr2h2qcfzpRd E.lim μ z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) :=
  sr2h2qcfzq_rd H.hOk H.hst H.hB H.hC z H.hRE H.hsp H.hzn H.hzSub H.hzRd H.hzCls H.hzE H.hzT

/-- **Part P.** -/
theorem sr2h2qcfzq_P {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * z.nT ≤ z.RE ∧
    2 * (10 ^ 10 : ℤ) * ((z.n : ℤ) * z.n + 1) ≤ E.lim.word ∧
    ∀ τ < z.nT, 0 ≤ μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * τ) ∧
      μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * τ) ≤ z.n := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  obtain ⟨EDG, CLS, lst, d0, d1, dR, -, dlen, -, hcn, hsg, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
  obtain ⟨PH, e0, eR, ePH⟩ := sr2h2qcfzp_regE (E := E) (nCls := Fr.F.nCls) (ξ := ξ)
    (Fin.pos (Fr.F.cls (⟨0, hn⟩, ⟨0, hnS⟩))) hLocE
  have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
  have hT := H.hzT
  rw [vCLS, hcn] at hT
  have hnT : z.nT = (A.sel M φ Fr).dat.lab.nT := by exact_mod_cast hT.symm
  have hn100 : 2 ^ 100 ≤ E.x.n := le_trans H.hN100 H.hOk.hN0
  have hnM : 4 * M ≤ E.x.n := le_trans H.hNM H.hOk.hN0
  have hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have h1 := H.hOk.hq; have h2 := H.hOk.hwinHi
    unfold srQWinLo2 at h2
    omega
  refine ⟨?_, by rw [H.hzn]; exact sr2h2qcfzq_wn H.hWd, fun τ hτ => ?_⟩
  · show (μ (RC + 1)).toNat + 2 + 2 * z.nT ≤ z.RE
    rw [vCLS, hnT]; have := H.hRE; omega
  · obtain ⟨x, hx, hw⟩ := hsg τ (by omega)
    show 0 ≤ μ ((μ (RC + 1)).toNat + 2 + 2 * τ) ∧ μ ((μ (RC + 1)).toNat + 2 + 2 * τ) ≤ z.n
    rw [vCLS, hw, H.hzn]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have := (sr2h2qcfzb_par_le H.hM (A.sel M φ Fr) hn100 hnM hqw τ).2.1
    have e : (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).e = x := by
      show ((A.sel M φ Fr).dat.lab.sig τ).sum = x
      rw [hx]; simp
    rw [e] at this
    exact_mod_cast this

theorem sr2h2qcfzq_kw {n s : ℕ} {w : ℤ} (hs : s ≤ 64 * n) (hW : (sr2h2qcfzqWd n : ℤ) ≤ w) :
    (((n * s) * (n * s) : ℕ) : ℤ) ≤ w ∧ (n : ℤ) + s + n * n + n * s + 100 ≤ w := by
  have h1 : n * s ≤ 64 * n * n := by nlinarith
  have h2 : (n * s) * (n * s) ≤ (64 * n * n) * (64 * n * n) := Nat.mul_le_mul h1 h1
  have h3 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h4 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : (n * s) * (n * s) ≤ sr2h2qcfzqWd n := by
    unfold sr2h2qcfzqWd
    calc (n * s) * (n * s) ≤ (64 * n * n) * (64 * n * n) := h2
      _ = 4096 * n ^ 4 := by ring
      _ ≤ 10 ^ 11 * (n + 1) ^ 4 := by nlinarith
  have h6 : n + s + n * n + n * s + 100 ≤ sr2h2qcfzqWd n := by
    unfold sr2h2qcfzqWd
    have : n + s + n * n + n * s + 100 ≤ 100 * (n + 1) ^ 2 := by nlinarith
    nlinarith
  constructor
  · exact le_trans (by exact_mod_cast h5) hW
  · exact le_trans (by exact_mod_cast h6) hW

theorem sr2h2qcfzq_nT_w {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    (z.nT : ℤ) ≤ E.lim.word := by
  have h := z.lay_r
  have hw : (E.lim.space : ℤ) ≤ E.lim.word := H.hStd.space_le
  have := H.hsp
  have : z.nT ≤ E.lim.space := by omega
  exact le_trans (by exact_mod_cast this) hw

/-- `w + 1 ≤ word` (`w < 2^w = q ≤ TALLY_CTX ≤ space ≤ word`): the hypothesis `hww` of part P. -/
theorem sr2h2qcfzq_ww {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    (E.w : ℤ) + 1 ≤ E.lim.word := by
  obtain ⟨-, -, -, h4, h5⟩ := sr2h2qcfzp_statrng H.hOk H.hB
  have hrd := sr2h2qcfzq_rd' H
  have hw : (E.lim.space : ℤ) ≤ E.lim.word := H.hStd.space_le
  have h1 := hrd.hTCb
  have h2 := hrd.hRE
  have h3 := H.hsp
  have hl := z.lay_p
  have hq : E.x.q = 2 ^ E.w := H.hOk.hq
  have hlt : E.w < 2 ^ E.w := Nat.lt_two_pow_self
  have hn : 0 < E.x.n := by have := hrd.hn1; have := H.hzn; omega
  have hq1 : E.x.q ≤ E.x.n * E.x.n * E.x.q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hn)
  have hRs : z.RE ≤ z.space := by have := hl.1; omega
  have hTC : E.ctx.TALLY_CTX + 22 ≤ z.RE := h1
  have : E.w + 1 ≤ E.lim.space := by omega
  exact le_trans (by exact_mod_cast this) hw

/-- **Part R.** -/
theorem sr2h2qcfzq_R {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    ∃ lst : List (Sr2lcEdge E.x.n E.x.n A.nSub), z.nE = lst.length ∧
      (∀ q < z.nE, ∀ f < 5, μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).EDGh + 1 + 5 * q + f) =
        (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q f : ℤ)) ∧
      (∀ q < z.nE, μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).SUB +
          sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 1) = (sr2h2qczSb A.sub lst q : ℤ)) ∧
      (∀ q < z.nE, sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 2 < z.n ∧
        sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 3 < z.nSub ∧
        sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 0 < z.n ∧ sr2h2qczSb A.sub lst q < z.nSub ∧
        (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 4 : ℤ) ≤ E.lim.word) ∧
      (∀ q < z.nE, sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 4 < z.nT) ∧
      (∀ q < z.nE, sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q 1 < z.n) ∧
      (((z.n * z.nSub) * (z.n * z.nSub) : ℕ) : ℤ) ≤ E.lim.word ∧
      (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).EDGh + 1 + 5 * z.nE ≤ z.RE ∧
      (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).SUB + z.n ≤ z.RE ∧
      sr2h2qcfrrDl z.n z.nSub z.nE (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) =
        sr2h2qcfrrAll (A.sel M φ Fr).dat.lab.nT (sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab) ∧
      sr2h2qcfrrBl z.n z.nSub z.nE (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) =
        sr2h2qcfrrBlk (A.sel M φ Fr).dat.lab.nT (sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab) ∧
      (sr2h2qcfrrAll (A.sel M φ Fr).dat.lab.nT (sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab)).length ≤ z.nE := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  obtain ⟨SUB, SRK, ORIG, a0, a1, a3, aS, aO, aR, aSUB, aORIG⟩ := sr2h2qcfzp_regA hLocA
  obtain ⟨EDG, CLS, lst, d0, d1, dR, hfin, dlen, hedge, hcn, hsg, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
  obtain ⟨PH, e0, eR, ePH⟩ := sr2h2qcfzp_regE (E := E) (nCls := Fr.F.nCls) (ξ := ξ)
    (Fin.pos (Fr.F.cls (⟨0, hn⟩, ⟨0, hnS⟩))) hLocE
  have vSUB : (μ (BASE + 6)).toNat = SUB := sr2h2qcfzq_toNat a1
  have vEDG : (μ RC).toNat = EDG := sr2h2qcfzq_toNat d0
  have hE := H.hzE
  rw [vEDG, dlen] at hE
  have hnE : z.nE = lst.length := by exact_mod_cast hE.symm
  have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
  have hT := H.hzT
  rw [vCLS, hcn] at hT
  have hnT_eq : z.nT = (A.sel M φ Fr).dat.lab.nT := by exact_mod_cast hT.symm
  have hOKs := hselOK ξ
  have hτ : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) A.sub Fr.F,
      (A.sel M φ Fr).dat.lab.etup x < (A.sel M φ Fr).dat.lab.nT := by
    have hlab := H.hLab
    unfold Sr2hpySel.LabOK at hlab
    intro x hx
    have hx' : x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) A.sub ((A.sel M φ { Fr with ξ := ξ }).dat.frame A.sub) := by
      have hf : (A.sel M φ { Fr with ξ := ξ }).dat.frame A.sub = Fr.F := hOKs.frame.symm
      rw [hf]; exact hx
    exact (hlab x hx').1
  have hedm : ∀ q < lst.length, ∀ f < 5, μ (EDG + 1 + 5 * q + f) =
      (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst q f : ℤ) := by
    intro q hq f hf
    obtain ⟨w0, w1, w2, w3, w4⟩ := hedge q hq
    have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
    interval_cases f <;> simp [sr2h2qczEd, hg] <;> assumption
  have hbr := sr2h2qcfza_brR E A.sub Fr (A.sel M φ Fr).dat.lab lst hfin hτ (μ := μ) (EDG := EDG + 1) (SB := SUB)
    (lim := E.lim) hedm aS (by rw [← hnT_eq]; exact sr2h2qcfzq_nT_w H)
  obtain ⟨bed, bsb, bbd, bτ, bj, bDl, bBl, bAll⟩ := hbr
  have hsub64 := sr2h2qcfzq_nSub_le H.hOk A hAOK
  have hRE := H.hRE
  refine ⟨lst, hnE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq f hf
    rw [hnE] at hq
    show μ ((μ RC).toNat + 1 + 5 * q + f) = _
    rw [vEDG]; exact bed q hq f hf
  · intro q hq
    rw [hnE] at hq
    show μ ((μ (BASE + 6)).toNat + _) = _
    rw [vSUB]; exact bsb q hq
  · intro q hq
    rw [hnE] at hq
    rw [H.hzn, H.hzSub]; exact bbd q hq
  · intro q hq
    rw [hnE] at hq
    rw [hnT_eq]; exact bτ q hq
  · intro q hq
    rw [hnE] at hq
    rw [H.hzn]; exact bj q hq
  · rw [H.hzn, H.hzSub]; exact (sr2h2qcfzq_kw hsub64 H.hWd).1
  · show (μ RC).toNat + 1 + 5 * z.nE ≤ z.RE
    rw [vEDG, hnE]; omega
  · show (μ (BASE + 6)).toNat + z.n ≤ z.RE
    rw [vSUB, H.hzn]; omega
  · rw [H.hzn, H.hzSub, hnE]; exact bDl
  · rw [H.hzn, H.hzSub, hnE]; exact bBl
  · rw [hnE]; exact bAll

theorem sr2h2qcfzq_lOff_le {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (hn : 0 < E.x.n) :
    ∀ t ≤ E.x.n * E.x.n, E.csr.lOff t ≤ t * 2 ^ E.w := by
  intro t
  induction t with
  | zero => intro _; simp [E.csr.hlOff_zero]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hlt : t < E.x.n * E.x.n := by omega
    have hv : t / E.x.n < E.x.n := (Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; exact hlt)
    have hj : t % E.x.n < E.x.n := Nat.mod_lt _ hn
    have hl := E.csr.hl_len ⟨t / E.x.n, hv⟩ ⟨t % E.x.n, hj⟩
    have he : (t / E.x.n) * E.x.n + t % E.x.n = t := by
      have := Nat.div_add_mod t E.x.n
      rw [Nat.mul_comm] at this; exact this
    simp only [] at hl
    rw [he] at hl
    have hm := E.csr.hlOff_mono t hlt
    rw [Nat.succ_mul]
    omega

/-- **Part G.** -/
theorem sr2h2qcfzq_G {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    (∀ t ≤ z.n * z.n, μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).LOFF + t) = (E.csr.lOff t : ℤ)) ∧
    (∀ t < z.n * z.n, E.csr.lOff t ≤ E.csr.lOff (t + 1)) ∧
    (∀ t ≤ z.n * z.n, (E.csr.lOff t : ℤ) ≤ E.lim.word) ∧
    (∀ j < z.n, μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).SUB + j) =
      ((if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) : ℤ)) ∧
    (∀ j, (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) < z.nSub) ∧
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).LOFF + z.n * z.n + 1 ≤ z.RE ∧
    (z.n : ℤ) + z.nSub + z.n * z.n + z.n * z.nSub + 100 ≤ E.lim.word := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  obtain ⟨SUB, SRK, ORIG, a0, a1, a3, aS, aO, aR, aSUB, aORIG⟩ := sr2h2qcfzp_regA hLocA
  have vSUB : (μ (BASE + 6)).toNat = SUB := sr2h2qcfzq_toNat a1
  obtain ⟨-, -, -, -, -, -, -⟩ := sr2h2qcfzp_ctxw H.hOk H.hst
  obtain ⟨sL, -, -, sV, sT⟩ := sr2h2qcfzp_statrng H.hOk H.hB
  have hsub64 := sr2h2qcfzq_nSub_le H.hOk A hAOK
  have hRE := H.hRE
  have hREsp := z.lay_p.2
  have hPAR := z.lay_p.1
  have hlay : z.RE + 4 ≤ z.space := by have := z.hLO; have := z.hPAR; omega
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := H.hStd.space_le
  have hsp := H.hsp
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [H.hzn] at ht
    show μ (E.csr.L_OFF + t) = _
    have h1 := H.hst (E.csr.L_OFF + t) ((H.hOk.hstat _).2 (by omega))
    rw [h1]; exact E.csr.hlOff_mem t ht
  · intro t ht
    rw [H.hzn] at ht
    exact E.csr.hlOff_mono t ht
  · intro t ht
    rw [H.hzn] at ht
    have h1 := sr2h2qcfzq_lOff_le H.hOk hn t ht
    have h2 : t * 2 ^ E.w ≤ E.x.n * E.x.n * E.x.q := by
      rw [H.hOk.hq]; exact Nat.mul_le_mul_right _ ht
    have h3 : E.csr.lOff t ≤ E.lim.space := by omega
    exact le_trans (by exact_mod_cast h3) hsw
  · intro j hj
    rw [H.hzn] at hj
    show μ ((μ (BASE + 6)).toNat + j) = _
    rw [vSUB, dif_pos hj]; exact aS ⟨j, hj⟩
  · intro j
    by_cases hj : j < E.x.n
    · rw [dif_pos hj, H.hzSub]; exact (A.sub ⟨j, hj⟩).isLt
    · rw [dif_neg hj, H.hzSub]; exact hnS
  · show E.csr.L_OFF + z.n * z.n + 1 ≤ z.RE
    rw [H.hzn]; omega
  · rw [H.hzn, H.hzSub]; exact (sr2h2qcfzq_kw hsub64 H.hWd).2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
* `sr2h2qcfzk_hqn_of`: `2^w ≤ 16 n` from `Sr2PlanEnv.Ok` (field `hqn`).
* `sr2h2qcfzk_hDw_of`: `gD E.csr.lOff q + 1 ≤ word` for `q < n n` from `hqn` and `hWd` (field `hDw`).
* `sr2h2qcfzk_hOBw_of`: `outer + 1 ≤ word` from `2 nBin + 2 ≤ word` (field `hOBw`).
* `sr2h2qcfzk_hNn_of`: `ParT.N ≤ n` from `sr2h2qcfzb_par_le` (field `hNn`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_hqn_of {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (hn : 1 ≤ E.x.n) : 2 ^ E.w ≤ 16 * E.x.n := by
  have h1 := hOk.hq; have h2 := hOk.hwinHi
  unfold srQWinLo2 at h2
  have h0 := hn
  have h3 : 2 ^ srQWinExp2 E.x.n ≤ E.x.n :=
      (Nat.pow_le_pow_right (by norm_num) (by unfold srQWinExp2; omega)).trans (Nat.log2_self_le (by omega))
  omega

theorem sr2h2qcfzk_hDw_of {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (hn : 1 ≤ E.x.n) (hWd : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ E.lim.word) :
    ∀ q, q < E.x.n * E.x.n → ((sr2h2qcfgD E.csr.lOff q : ℕ) : ℤ) + 1 ≤ E.lim.word := by
  intro q hq
  have hqn := sr2h2qcfzk_hqn_of hOk hn
  have h1 := sr2h2q_lOff_le E.csr (q + 1) (by omega)
  have h2 : (q + 1) * 2 ^ E.w ≤ (E.x.n * E.x.n) * (16 * E.x.n) :=
    Nat.mul_le_mul (by omega) hqn
  have h3 : sr2h2qcfgD E.csr.lOff q ≤ (E.x.n * E.x.n) * (16 * E.x.n) := by
    unfold sr2h2qcfgD; omega
  have h4 : (E.x.n * E.x.n) * (16 * E.x.n) + 1 ≤ 10 ^ 11 * (E.x.n + 1) ^ 4 := by
    have a : E.x.n * E.x.n * (16 * E.x.n) ≤ 16 * (E.x.n + 1) ^ 3 := by nlinarith [Nat.zero_le E.x.n]
    have b : (E.x.n + 1) ^ 3 + 1 ≤ 2 * (E.x.n + 1) ^ 4 := by
      have : (E.x.n + 1) ^ 3 ≤ (E.x.n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 1 ≤ (E.x.n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    have : 16 * (E.x.n + 1) ^ 3 + 1 ≤ 32 * (E.x.n + 1) ^ 4 := by omega
    omega
  have h5 : ((sr2h2qcfgD E.csr.lOff q + 1 : ℕ) : ℤ) ≤ ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : sr2h2qcfgD E.csr.lOff q + 1 ≤ 10 ^ 11 * (E.x.n + 1) ^ 4)
  push_cast at h5 ⊢
  push_cast at hWd
  omega

theorem sr2h2qcfzk_hOBw_of {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) {w : ℤ}
    (hnb : 2 * (Fr.F.nBin : ℤ) + 2 ≤ w) : ∀ p : Fin E.x.n × Fin nSub, (((Fr.outer p).val : ℕ) : ℤ) + 1 ≤ w := by
  intro p
  have h1 : (Fr.outer p).val ≤ (Fr.F.bin p).val := Nat.div_le_self _ _
  have h2 := (Fr.F.bin p).isLt
  omega

theorem sr2h2qcfzk_hNn_of {M : ℕ} {E : Sr2PlanEnv} (hM : 10 ^ 98 ≤ M) (S : Sr2hpySel E sr2hrdD.rg M)
    (hn : 2 ^ 100 ≤ E.x.n) (hnM : 4 * M ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n) :
    ∀ τ < S.dat.lab.nT, (sr2hpcParT E S.dat.lab τ).N ≤ E.x.n :=
  fun τ _ => (sr2h2qcfzb_par_le hM S hn hnM hqw τ).1

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part K, the budget (`ModSr2Hub2PlanQCoreFRamKM5`)

Prefix `sr2h2qcfkm2`. A time linear in `nT + nE + G + 1` (`G` the total run length, `nT` tuples, `nE` rows)
fits the stage F budget, with the same side conditions as `sr2h2qcfzc_time_le`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_budget {n nE nT nG K k kW T A : ℕ}
    (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hG : nG ≤ (Nat.log2 n + 1) ^ kW * srExpSizeExact n srCeilExp2Q)
    (hTK : T ≤ A * (nT + nE + nG + 1)) :
    T ≤ sr2plBudget (A * (K + 4)) (k + kW) srCeilExp2Q n := by
  set lg := Nat.log2 n with hlg
  set s := srExpSizeExact n srCeilExp2Q with hs
  have hB : 1 ≤ n ^ 2 * 2 ^ (lg * 38 / 100) :=
    Nat.mul_pos (Nat.pow_pos hn) (Nat.two_pow_pos _)
  have hb := sr2h2qcfz_edge_bud n hL
  have h1 : n ^ 2 * 2 ^ (lg * 38 / 100) ≤ s :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hb
  have hs2 : 2 ^ (246 * lg / 100) ≤ s := by
    show _ ≤ srExpSizeExact n srCeilExp2Q
    unfold srExpSizeExact
    exact Nat.pow_le_pow_right (by norm_num) (sr2h2qcfz_expo_bounds _).1
  set Q := (lg + 1) ^ k
  set P := (lg + 1) ^ kW
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h2 : nT ≤ K * Q * s := hT.trans (Nat.mul_le_mul_left _ hs2)
  have h3 : nT + nE + nG + 1 ≤ (K + 4) * (Q * P) * s := by
    have e1 : K * Q * s ≤ K * (Q * P) * s := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
      exact Nat.le_mul_of_pos_right _ hP
    have e2 : P * s ≤ (Q * P) * s := by
      apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_left _ hQ
    have e3 : s ≤ (Q * P) * s := Nat.le_mul_of_pos_left _ (by positivity)
    have e4 : nE + 1 ≤ 2 * s := by omega
    have e5 : nG ≤ P * s := hG
    nlinarith
  unfold sr2plBudget
  have hpow : (lg + 1) ^ (k + kW) = Q * P := by simp only [Q, P]; ring
  rw [hpow]
  calc T ≤ A * (nT + nE + nG + 1) := hTK
    _ ≤ A * ((K + 4) * (Q * P) * s) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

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
# Part K, the total time with the `LAYI` pass (`ModSr2Hub2PlanQCoreFRamKL5`)

Prefix `sr2h2qcfkl`. The pass adds `110 L + 210 nCh + 600` to a tuple (`L` the total run length of the tuple, `nCh` the
chunks). `sr2h2qcfkl_time` = `sr2h2qcfkm2_time` with the same constants (`c0 + c1 + 6000 + c2`, no change of `c2`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkl_tau_le (lc nR nCh : ℕ) (len nE nCs : ℕ → ℕ) (c1 c0 : ℕ)
    (hCs : ∀ c < nCh, nCs c ≤ 2 * nE c)
    (hsum : ∑ c ∈ Finset.range nCh, nE c = ∑ i ∈ Finset.range nR, len i)
    (hnCh : nCh ≤ lc) (hlc : lc ≤ ∑ i ∈ Finset.range nR, len i) :
    sr2h2qcfkm2TauT lc nR nCh len nE nCs c1 c0 + (110 * ∑ i ∈ Finset.range nR, len i + 210 * nCh + 600) ≤
      (c0 + c1 + 6000) * (1 + nR + ∑ i ∈ Finset.range nR, len i) := by
  unfold sr2h2qcfkm2TauT
  have h1 := sr2h2qcfkm2_sort_le nCh nR len
  have h2 := sr2h2qcfkm2_ct_le nCh nE nCs hCs
  rw [hsum] at h2
  set L := ∑ i ∈ Finset.range nR, len i
  nlinarith [Nat.zero_le (c0 * nR), Nat.zero_le (c1 * L), Nat.zero_le (c0 * L), Nat.zero_le (c1 * nR)]

theorem sr2h2qcfkl_sum_tau (nT : ℕ) (nR : ℕ → ℕ) (len : ℕ → ℕ → ℕ) (lc nCh : ℕ → ℕ)
    (nEc nCsc : ℕ → ℕ → ℕ) (c1 c0 : ℕ)
    (hCs : ∀ τ < nT, ∀ c < nCh τ, nCsc τ c ≤ 2 * nEc τ c)
    (hsum : ∀ τ < nT, ∑ c ∈ Finset.range (nCh τ), nEc τ c = ∑ i ∈ Finset.range (nR τ), len τ i)
    (hnCh : ∀ τ < nT, nCh τ ≤ lc τ)
    (hlc : ∀ τ < nT, lc τ ≤ ∑ i ∈ Finset.range (nR τ), len τ i) :
    ∑ τ ∈ Finset.range nT, (sr2h2qcfkm2TauT (lc τ) (nR τ) (nCh τ) (len τ) (nEc τ) (nCsc τ) c1 c0 +
        (110 * ∑ i ∈ Finset.range (nR τ), len τ i + 210 * nCh τ + 600)) ≤
      (c0 + c1 + 6000) * (nT + ∑ τ ∈ Finset.range nT, nR τ +
        ∑ τ ∈ Finset.range nT, ∑ i ∈ Finset.range (nR τ), len τ i) := by
  calc _ ≤ ∑ τ ∈ Finset.range nT, (c0 + c1 + 6000) *
        (1 + nR τ + ∑ i ∈ Finset.range (nR τ), len τ i) :=
        Finset.sum_le_sum fun τ hτ => by
          have hτ' := Finset.mem_range.1 hτ
          exact sr2h2qcfkl_tau_le _ _ _ _ _ _ c1 c0 (hCs τ hτ') (hsum τ hτ') (hnCh τ hτ')
            (hlc τ hτ')
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- **Part K time with the `LAYI` pass.** The constant `c2` and the budget constant are those of `sr2h2qcfkm2_time`. -/
theorem sr2h2qcfkl_time {n nE nT nG K k kW c0 c1 c2 : ℕ}
    (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hG : nG ≤ (Nat.log2 n + 1) ^ kW * srExpSizeExact n srCeilExp2Q)
    (nR : ℕ → ℕ) (len : ℕ → ℕ → ℕ) (lc nCh : ℕ → ℕ) (nEc nCsc : ℕ → ℕ → ℕ)
    (hCs : ∀ τ < nT, ∀ c < nCh τ, nCsc τ c ≤ 2 * nEc τ c)
    (hsum : ∀ τ < nT, ∑ c ∈ Finset.range (nCh τ), nEc τ c = ∑ i ∈ Finset.range (nR τ), len τ i)
    (hnCh : ∀ τ < nT, nCh τ ≤ lc τ)
    (hlc : ∀ τ < nT, lc τ ≤ ∑ i ∈ Finset.range (nR τ), len τ i)
    (hnR : ∑ τ ∈ Finset.range nT, nR τ ≤ nE)
    (hlen : ∑ τ ∈ Finset.range nT, ∑ i ∈ Finset.range (nR τ), len τ i ≤ nG) :
    ∑ τ ∈ Finset.range nT, (sr2h2qcfkm2TauT (lc τ) (nR τ) (nCh τ) (len τ) (nEc τ) (nCsc τ) c1 c0 +
        (110 * ∑ i ∈ Finset.range (nR τ), len τ i + 210 * nCh τ + 600)) + c2 ≤
      sr2plBudget ((c0 + c1 + 6000 + c2) * (K + 4)) (k + kW) srCeilExp2Q n := by
  have h1 := sr2h2qcfkl_sum_tau nT nR len lc nCh nEc nCsc c1 c0 hCs hsum hnCh hlc
  refine sr2h2qcfkm2_budget hL hn hE hT hG ?_
  have h2 : (c0 + c1 + 6000) * (nT + ∑ τ ∈ Finset.range nT, nR τ +
        ∑ τ ∈ Finset.range nT, ∑ i ∈ Finset.range (nR τ), len τ i) + c2 ≤
      (c0 + c1 + 6000 + c2) * (nT + nE + nG + 1) := by
    nlinarith [Nat.zero_le (c2 * nT), Nat.zero_le (c0 + c1 + 6000)]
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_time {n nE nT nG K k kW : ℕ} (g : Sr2h2qcfkG) (hnT : g.nT = nT)
    (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hG : nG ≤ (Nat.log2 n + 1) ^ kW * srExpSizeExact n srCeilExp2Q)
    (hCs : ∀ τ < nT, ∀ c < g.nCh τ, (g.Ds τ c).nCs ≤ 2 * (g.Ds τ c).nE)
    (hsum : ∀ τ < nT, ∑ c ∈ Finset.range (g.nCh τ), (g.Ds τ c).nE = ∑ i ∈ Finset.range (g.nR τ), g.lenR τ i)
    (hnCh : ∀ τ < nT, g.nCh τ ≤ g.len τ)
    (hlc : ∀ τ < nT, g.len τ ≤ ∑ i ∈ Finset.range (g.nR τ), g.lenR τ i)
    (hnR : ∑ τ ∈ Finset.range nT, g.nR τ ≤ nE)
    (hlen : ∑ τ ∈ Finset.range nT, ∑ i ∈ Finset.range (g.nR τ), g.lenR τ i ≤ nG) :
    g.BT ≤ sr2plBudget ((60 + 608 + 6000 + 100) * (K + 4)) (k + kW) srCeilExp2Q n := by
  have h := sr2h2qcfkl_time (c0 := 608) (c1 := 60) (c2 := 100) hL hn hE hT hG g.nR g.lenR g.len g.nCh
    (fun τ c => (g.Ds τ c).nE) (fun τ c => (g.Ds τ c).nCs) hCs hsum hnCh hlc hnR hlen
  rw [g.BT_eq, hnT]
  simp only [Sr2h2qcfkG.nTot_eq]
  exact h

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzk_time_g`: `g.BT ≤ sr2plBudget ((60+608+6000+100)(K+4)) (k+kW) srCeilExp2Q n`; all geometry hypotheses of `sr2h2qcfzk_time`
(`hCs hsum hnCh hlc hnR`) are discharged; the only remaining hypotheses are the size facts
`hL : 100 ≤ log2 n`, `hG : nG ≤ (L+1)^kW * srExpSizeExact n srCeilExp2Q` and `hlen : Σ_τ Σ_i lenR τ i ≤ nG` (total cell count, math fact).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Part26

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}

theorem sr2h2qcfzk_sumR (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb) :
    ∑ τ ∈ Finset.range lab.nT, (sr2h2qcfzkG z μ).nR τ ≤ z.nE := by
  have h1 : ∑ τ ∈ Finset.range lab.nT, (sr2h2qcfzkG z μ).nR τ = sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzkRo
    refine Finset.sum_congr rfl fun τ hτ => sr2h2qcfzk_nR H (Finset.mem_range.1 hτ)
  have hall : (sr2h2qcfzbAll E sub Fr lab).length = sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
    rw [List.length_flatMap, sr2h2qcfzk_lsum]
    simp
  have := H.hAll
  omega

theorem sr2h2qcfzk_time_g {n K k kW nG : ℕ} (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb)
    (hn1 : n = E.x.n) (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : z.nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : lab.nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hG : nG ≤ (Nat.log2 n + 1) ^ kW * srExpSizeExact n srCeilExp2Q)
    (hlen : ∑ τ ∈ Finset.range lab.nT, ∑ i ∈ Finset.range ((sr2h2qcfzkG z μ).nR τ), (sr2h2qcfzkG z μ).lenR τ i ≤ nG) :
    (sr2h2qcfzkG z μ).BT ≤ sr2plBudget ((60 + 608 + 6000 + 100) * (K + 4)) (k + kW) srCeilExp2Q n := by
  refine sr2h2qcfzk_time (nE := z.nE) (nT := lab.nT) (sr2h2qcfzkG z μ) H.hnT hL hn hE hT hG
    (fun τ hτ c _ => sr2h2qcfzk_hCs H hτ c) (fun τ hτ => sr2h2qcfzk_hsum H hτ)
    (fun τ hτ => sr2h2qcfzk_nCh_le_len H hτ) ?_ (sr2h2qcfzk_sumR H) hlen
  intro τ hτ
  rw [← Sr2h2qcfkG.nTot_eq]
  exact sr2h2qcfzk_len_le_nTot H hτ

end Part26
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, final assembly, part 1: the procedure library (`ModSr2Hub2PlanQCoreFRamZA1`)

Prefix `sr2h2qcfza`. The helper list `sr2h2qcfzaH o` is placed at index `o + 1` (index `o` is the stage body,
written in a later ZA file). Every procedure of parts P, R, C, G, W sits at a fixed offset; part K is a black
box library `Kc : ℕ → List Stmt` placed after the helpers (`o + 1 + (H o).length`).
`sr2h2qcfzaPl Prog o` bundles all the facts `P[idx]? = some stmt` that the `Meets` theorems of the parts need.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The helper procedures, at `o + 1 + k`. Offsets (k): 0 hiLog2, 1 Q, 2 Pow2, 3 Tup, 4 Edge, 5 Recs, 6 Sort, 7 Dd, 8 Roff,
9 Prj, 10 RdRecs, 11 Rb, 12 Sdo, 13 ColRow, 14 LoopC, 15 SlRow, 16 LoopS, 17 Nch, 18 G, 19 P top, 20 R body, 21 C body,
22 ParB, 23 Pc, 24 Sz1, 25 Half, 26 Min, 27 IncPass, 28 JSet, 29 Rows, 30 Lay, 31 LB, 32 PcB, 33 Copy, 34 SlabF,
35 Hdr, 36 W body. -/
def sr2h2qcfzaH (o : ℕ) : List Stmt :=
  [hiLog2Body, a1sKQBody, niPow2Body,
   sr2h2qcfrpTup (o + 1 + 1) (o + 1 + 2), sr2h2qcfrrEdge, sr2h2qcfrrRecs (o + 1 + 4),
   APSPResearch.Frontier.h2q3sSortBody, sr2h2qcfrrDdBody, sr2h2qcfrrRoffBody, sr2h2qcfrrPrjBody,
   sr2h2qcfcRdRecs, sr2h2qcfcRb (o + 1 + 10) (o + 1 + 6) (o + 1 + 8),
   sr2h2qcfcSdo (o + 1 + 6) (o + 1 + 7) (o + 1 + 8),
   sr2h2qcfcColRow, sr2h2qcfcLoop (o + 1 + 13), sr2h2qcfcSlRow, sr2h2qcfcLoop (o + 1 + 15),
   sr2h2qcfcNch (o + 1 + 1), sr2h2qcfgBody,
   sr2h2qcfrpBody (o + 1 + 0) (o + 1 + 1) (o + 1 + 2) (o + 1 + 3),
   sr2h2qcfrrBody (o + 1 + 5) (o + 1 + 6) (o + 1 + 7) (o + 1 + 8) (o + 1 + 9),
   sr2h2qcfcBody (o + 1 + 11) (o + 1 + 14) (o + 1 + 16) (o + 1 + 12) (o + 1 + 17),
   sr2h2qcfw2ParB, sr2h2qcfw2Pc (o + 1 + 25) (o + 1 + 26) (o + 1 + 27) (o + 1 + 32), sr2h2qcfw2Sz1,
   sr2h2qcfw2Half, sr2h2qcfw2Min, sr2h2qcfwbsIncPass (o + 1 + 28) (o + 1 + 29),
   sr2h2qcfw2JSet, sr2h2qcfwbsRows (o + 1 + 30), sr2h2qcfwbsLay (o + 1 + 31), sr2h2qcfwbsLB,
   sr2h2qcfw2PcB (o + 1 + 33) (o + 1 + 34) (o + 1 + 35), sr2h2qcfw2Copy, sr2h2qcfw2SlabF, sr2h2qcfw2Hdr,
   sr2h2qcfw2Body (o + 1 + 22) (o + 1 + 23) (o + 1 + 24)]


/-- Procedure index of helper `k`. -/
abbrev sr2h2qcfzaIx (o k : ℕ) : ℕ := o + 1 + k

/-- All placement facts of the helpers. -/
structure Sr2h2qcfzaPl (P : Program) (o : ℕ) : Prop where
  hLog : P[o + 1 + 0]? = some hiLog2Body
  hQ : P[o + 1 + 1]? = some a1sKQBody
  hPow : P[o + 1 + 2]? = some niPow2Body
  hTup : P[o + 1 + 3]? = some (sr2h2qcfrpTup (o + 1 + 1) (o + 1 + 2))
  hEdge : P[o + 1 + 4]? = some sr2h2qcfrrEdge
  hRecs : P[o + 1 + 5]? = some (sr2h2qcfrrRecs (o + 1 + 4))
  hSort : P[o + 1 + 6]? = some APSPResearch.Frontier.h2q3sSortBody
  hDd : P[o + 1 + 7]? = some sr2h2qcfrrDdBody
  hRoff : P[o + 1 + 8]? = some sr2h2qcfrrRoffBody
  hPrj : P[o + 1 + 9]? = some sr2h2qcfrrPrjBody
  hRdRecs : P[o + 1 + 10]? = some sr2h2qcfcRdRecs
  hRb : P[o + 1 + 11]? = some (sr2h2qcfcRb (o + 1 + 10) (o + 1 + 6) (o + 1 + 8))
  hSdo : P[o + 1 + 12]? = some (sr2h2qcfcSdo (o + 1 + 6) (o + 1 + 7) (o + 1 + 8))
  hColRow : P[o + 1 + 13]? = some sr2h2qcfcColRow
  hLoopC : P[o + 1 + 14]? = some (sr2h2qcfcLoop (o + 1 + 13))
  hSlRow : P[o + 1 + 15]? = some sr2h2qcfcSlRow
  hLoopS : P[o + 1 + 16]? = some (sr2h2qcfcLoop (o + 1 + 15))
  hNch : P[o + 1 + 17]? = some (sr2h2qcfcNch (o + 1 + 1))
  hG : P[o + 1 + 18]? = some sr2h2qcfgBody
  hPtop : P[o + 1 + 19]? = some (sr2h2qcfrpBody (o + 1 + 0) (o + 1 + 1) (o + 1 + 2) (o + 1 + 3))
  hRbody : P[o + 1 + 20]? = some (sr2h2qcfrrBody (o + 1 + 5) (o + 1 + 6) (o + 1 + 7) (o + 1 + 8) (o + 1 + 9))
  hCbody : P[o + 1 + 21]? = some
    (sr2h2qcfcBody (o + 1 + 11) (o + 1 + 14) (o + 1 + 16) (o + 1 + 12) (o + 1 + 17))
  hParB : P[o + 1 + 22]? = some sr2h2qcfw2ParB
  hPc : P[o + 1 + 23]? = some (sr2h2qcfw2Pc (o + 1 + 25) (o + 1 + 26) (o + 1 + 27) (o + 1 + 32))
  hSz : P[o + 1 + 24]? = some sr2h2qcfw2Sz1
  hHalf : P[o + 1 + 25]? = some sr2h2qcfw2Half
  hMin : P[o + 1 + 26]? = some sr2h2qcfw2Min
  hInc : P[o + 1 + 27]? = some (sr2h2qcfwbsIncPass (o + 1 + 28) (o + 1 + 29))
  hJ : P[o + 1 + 28]? = some sr2h2qcfw2JSet
  hRows : P[o + 1 + 29]? = some (sr2h2qcfwbsRows (o + 1 + 30))
  hLay : P[o + 1 + 30]? = some (sr2h2qcfwbsLay (o + 1 + 31))
  hLB : P[o + 1 + 31]? = some sr2h2qcfwbsLB
  hPcB : P[o + 1 + 32]? = some (sr2h2qcfw2PcB (o + 1 + 33) (o + 1 + 34) (o + 1 + 35))
  hCopy : P[o + 1 + 33]? = some sr2h2qcfw2Copy
  hSlab : P[o + 1 + 34]? = some sr2h2qcfw2SlabF
  hHdr : P[o + 1 + 35]? = some sr2h2qcfw2Hdr
  hWbody : P[o + 1 + 36]? = some (sr2h2qcfw2Body (o + 1 + 22) (o + 1 + 23) (o + 1 + 24))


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
Prefix `sr2h2qcfzc3`. Fix of a design bug: `sr2h2qcfcNch` used ONE chunk size `bC` (argument 3) for all tuples, but
`sr2hpcBC (parT τ)` depends on the tuple. `sr2h2qcfzc3Nch pQ` (args `[nT, COFF, PAR, x]`, `x` is IGNORED, so the C body text
`sr2h2qcfcBody` is unchanged; locals `4` counter, `5` numerator, `6` quotient) reads the chunk size from
the word `PAR[10 τ + 7]` of tuple τ and writes `PAR[10 τ + 9] = (COFF[τ+1] - COFF[τ] + bCf τ - 1) / bCf τ`.
The times `sr2h2qcfcNchRoundT`, `sr2h2qcfcNchT` are REUSED (the extra reads fit in the slack of 200), so all the existing
time lemmas (ZP13, ZC time, ...) apply verbatim.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2h2qcfzc3Nch (pQ : ℕ) : Stmt :=
  Stmt.for 4 (v 0) (
    .set 5 (M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4) +' M (v 2 +' k 10 *' v 4 +' k 7) -' k 1) ;;
    .call pQ [v 5, M (v 2 +' k 10 *' v 4 +' k 7)] 6 ;;
    .store (v 2 +' k 10 *' v 4 +' k 9) (v 6)) ;;
  .set 0 (k 0)

/-- The per-tuple chunk count. -/
def sr2h2qcfzc3NchVal (off bCf : ℕ → ℕ) (τ : ℕ) : ℕ := (off (τ + 1) - off τ + bCf τ - 1) / bCf τ

/-- The invariant (`x` is the ignored fourth argument). -/
def sr2h2qcfzc3NchInv (μ : ℕ → ℤ) (nT COFF PAR : ℕ) (x : ℤ) (off bCf : ℕ → ℕ) (u : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (a b : ℤ), σ = ⟨frame [(nT : ℤ), COFF, PAR, x, u, a, b], μc⟩ ∧
    (∀ τ < u, μc (PAR + 10 * τ + 9) = (sr2h2qcfzc3NchVal off bCf τ : ℕ)) ∧
    ∀ y, (∀ τ < u, y ≠ PAR + 10 * τ + 9) → μc y = μ y

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfzc3Nch_round {pQ : ℕ} (hQ : P[pQ]? = some a1sKQBody)
    {μ : ℕ → ℤ} {nT COFF PAR : ℕ} {x : ℤ} {off bCf : ℕ → ℕ} {Lm u : ℕ} {σ : State}
    (hoff : ∀ τ ≤ nT, μ (COFF + τ) = off τ) (hmono : ∀ τ < nT, off τ ≤ off (τ + 1))
    (hLm : ∀ τ < nT, off (τ + 1) - off τ ≤ Lm)
    (hbf : ∀ τ < nT, μ (PAR + 10 * τ + 7) = (bCf τ : ℕ)) (hb : ∀ τ < nT, 1 ≤ bCf τ)
    (OM Bm : ℕ) (hOM : ∀ τ ≤ nT, off τ ≤ OM) (hBm : ∀ τ < nT, bCf τ ≤ Bm)
    (hdis : ∀ τ < nT, ∀ τ' ≤ nT, PAR + 10 * τ + 9 ≠ COFF + τ')
    (hsp : PAR + 10 * nT ≤ lim.space) (hCs : COFF + nT + 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (2 * ((off 0 + OM + Bm : ℕ) : ℤ) + 2) ≤ lim.word)
    (hd : d + 1 ≤ lim.depth) (hu : u < nT)
    (h : sr2h2qcfzc3NchInv μ nT COFF PAR x off bCf u σ) :
    Ends lim P d (.set 5 (M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4) +' M (v 2 +' k 10 *' v 4 +' k 7) -' k 1) ;;
    .call pQ [v 5, M (v 2 +' k 10 *' v 4 +' k 7)] 6 ;;
    .store (v 2 +' k 10 *' v 4 +' k 9) (v 6)) σ (sr2h2qcfcNchRoundT Lm) fun σ' =>
      σ'.loc 4 = ↑u ∧ sr2h2qcfzc3NchInv μ nT COFF PAR x off bCf (u + 1)
        { loc := Function.update σ'.loc 4 (↑u + 1), mem := σ'.mem } := by
  obtain ⟨μc, a0, b0, rfl, h1, h2⟩ := h
  have g0 : μc (COFF + u) = off u := by
    rw [h2 _ (fun τ hτ => by have := hdis τ (by omega) u (by omega); omega)]; exact hoff u (by omega)
  have g1 : μc (COFF + u + 1) = off (u + 1) := by
    rw [h2 _ (fun τ hτ => by have := hdis τ (by omega) (u + 1) (by omega); omega)]
    exact hoff (u + 1) (by omega)
  have gB : μc (PAR + 10 * u + 7) = (bCf u : ℕ) := by
    rw [h2 _ (fun τ hτ => by omega)]; exact hbf u hu
  have hm := hmono u hu
  have hl := hLm u hu
  have hbb := hb u hu
  have hBu := hBm u hu
  have hsp1 : PAR + 10 * u + 9 < lim.space := by omega
  have hq : (off (u + 1) - off u + bCf u - 1) / bCf u ≤ Lm := by
    have h3 : (off (u + 1) - off u + bCf u - 1) / bCf u ≤ off (u + 1) - off u := by
      have : (off (u + 1) - off u + bCf u - 1) / bCf u < off (u + 1) - off u + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).2 (by
          generalize off (u + 1) - off u = len
          have : len ≤ len * bCf u := Nat.le_mul_of_pos_right _ hbb
          rw [Nat.add_mul, one_mul]; omega)
      omega
    omega
  have hTL : a1sKQT (Nat.size ((off (u + 1) - off u + bCf u - 1) / bCf u)) ≤ a1sKQT (Nat.size Lm) :=
    a1sKQT_size_mono hq
  have hO1 := hOM (u + 1) (by omega)
  have hO0 := hOM u (by omega)
  have g0' : μc (((COFF : ℤ) + u).toNat) = off u := by
    have : ((COFF : ℤ) + u).toNat = COFF + u := by omega
    rw [this]; exact g0
  have g1' : μc (((COFF : ℤ) + u + 1).toNat) = off (u + 1) := by
    have : ((COFF : ℤ) + u + 1).toNat = COFF + u + 1 := by omega
    rw [this]; exact g1
  have gB' : μc (((PAR : ℤ) + 10 * u + 7).toNat) = (bCf u : ℕ) := by
    have : ((PAR : ℤ) + 10 * u + 7).toNat = PAR + 10 * u + 7 := by omega
    rw [this]; exact gB
  have hw2 : (2 * ((off (u + 1) - off u + bCf u - 1 : ℕ) : ℤ) + 2) ≤ lim.word := by
    have : off (u + 1) - off u + bCf u - 1 ≤ off 0 + OM + Bm := by omega
    have : ((off (u + 1) - off u + bCf u - 1 : ℕ) : ℤ) ≤ ((off 0 + OM + Bm : ℕ) : ℤ) := by
      exact_mod_cast this
    omega
  light_set ((off (u + 1) - off u + bCf u - 1 : ℕ) : ℤ) using g0', g1', g0, g1, gB', gB, sr2h2qcfcNchRoundT
  light_call (a1sKQ_meets (d := d + 1) hQ μc (a := off (u + 1) - off u + bCf u - 1) (b := bCf u) hbb hw2)
    using gB', gB, sr2h2qcfcNchRoundT with r μ' ⟨hr, hμ⟩
  subst hr hμ
  light_store (PAR + 10 * u + 9) (((off (u + 1) - off u + bCf u - 1) / bCf u : ℕ) : ℤ)
    using sr2h2qcfcNchRoundT
  refine ⟨by simp [setLocal, frame], Function.update μ' (PAR + 10 * u + 9)
    (((off (u + 1) - off u + bCf u - 1) / bCf u : ℕ) : ℤ), ((off (u + 1) - off u + bCf u - 1 : ℕ) : ℤ),
    (((off (u + 1) - off u + bCf u - 1) / bCf u : ℕ) : ℤ), ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal]
  · intro τ hτ
    by_cases e : τ = u
    · subst e
      rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (by omega), h1 τ (by omega)]
  · intro y hy
    rw [Function.update_of_ne (hy u (by omega))]
    exact h2 y (fun τ hτ => hy τ (by omega))

set_option maxHeartbeats 8000000 in
/-- **The per-tuple chunk counts.** -/
theorem sr2h2qcfzc3Nch_meets {p pQ : ℕ} (hp : P[p]? = some (sr2h2qcfzc3Nch pQ))
    (hQ : P[pQ]? = some a1sKQBody)
    {μ : ℕ → ℤ} {nT COFF PAR : ℕ} {x : ℤ} {off bCf : ℕ → ℕ} {Lm : ℕ}
    (hoff : ∀ τ ≤ nT, μ (COFF + τ) = off τ) (hmono : ∀ τ < nT, off τ ≤ off (τ + 1))
    (hLm : ∀ τ < nT, off (τ + 1) - off τ ≤ Lm)
    (hbf : ∀ τ < nT, μ (PAR + 10 * τ + 7) = (bCf τ : ℕ)) (hb : ∀ τ < nT, 1 ≤ bCf τ)
    (OM Bm : ℕ) (hOM : ∀ τ ≤ nT, off τ ≤ OM) (hBm : ∀ τ < nT, bCf τ ≤ Bm)
    (hdis : ∀ τ < nT, ∀ τ' ≤ nT, PAR + 10 * τ + 9 ≠ COFF + τ')
    (hsp : PAR + 10 * nT ≤ lim.space) (hCs : COFF + nT + 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (2 * ((off 0 + OM + Bm : ℕ) : ℤ) + 2) ≤ lim.word)
    (hd : d + 2 ≤ lim.depth) :
    Meets lim P p d [(nT : ℤ), COFF, PAR, x] μ (sr2h2qcfcNchT nT Lm) fun r μ' => r = 0 ∧
      (∀ τ < nT, μ' (PAR + 10 * τ + 9) = (sr2h2qcfzc3NchVal off bCf τ : ℕ)) ∧
      ∀ y, (∀ τ < nT, y ≠ PAR + 10 * τ + 9) → μ' y = μ y := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfzc3Nch sr2h2qcfcNchT
  rw [show frame [(nT : ℤ), COFF, PAR, x] = frame [(nT : ℤ), COFF, PAR, x, 0, 0, 0] from
    (frame_append_zeros _ 3).symm]
  have hnw : (nT : ℤ) ≤ lim.word := by
    have : (nT : ℤ) ≤ lim.space := by exact_mod_cast (by omega : nT ≤ lim.space)
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
    (T := nT * (sr2h2qcfcNchRoundT Lm + 10) + 10)
    (Q := fun σ => sr2h2qcfzc3NchInv μ nT COFF PAR x off bCf nT σ)
    (sr2h2qcfzc3NchInv μ nT COFF PAR x off bCf) nT (fun _ => sr2h2qcfcNchRoundT Lm) ?s ?r ?dn ?b hnw ?tt) ?_ ?_
  case s =>
    refine ⟨μ, 0, 0, ?_, fun k hk => absurd hk (by omega), fun y hy => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfzc3Nch_round hQ hoff hmono hLm hbf hb OM Bm hOM hBm hdis hsp hCs hsw hw (by omega) hj hI
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, a0, b0, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case tt =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, a0, b0, rfl, hm1, hm2⟩
    light_set (0 : ℤ)
    exact ⟨by simp [setLocal, frame], hm1, hm2⟩
  · omega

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
Prefix `sr2h2qcfzc3`. `sr2h2qcfzc3Body_meets` = `sr2h2qcfcBody_meets` with the Nch procedure `sr2h2qcfzc3Nch pQ`
(`hNch : P[pNch]? = some (sr2h2qcfzc3Nch pQ)`; the body TEXT `sr2h2qcfcBody ... pNch` and the time `sr2h2qcfcBodyT` are unchanged)
and the hypotheses `hPAR7 hbC hbCw` replaced by the per-tuple `hbf : ∀ τ < nT, μ (PAR + 10 τ + 7) = bCf τ`, `hbp : 1 ≤ bCf τ`,
`hBm : bCf τ ≤ Bm`, `hbCw : 2 (capC + capC + Bm) + 2 ≤ word`; post: `μ' (PAR + 10 τ + 9) = sr2h2qcfzc3NchVal off bCf τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **Part C.** -/
theorem sr2h2qcfzc3Body_meets {p pRb pRd pSort pRoff pDd pSdo pLoopC pColRow pLoopS pSlRow pNch pQ : ℕ}
    (hp : P[p]? = some (sr2h2qcfcBody pRb pLoopC pLoopS pSdo pNch))
    (hRb : P[pRb]? = some (sr2h2qcfcRb pRd pSort pRoff)) (hRd : P[pRd]? = some sr2h2qcfcRdRecs)
    (hSort : P[pSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hRoff : P[pRoff]? = some sr2h2qcfrrRoffBody) (hDd : P[pDd]? = some sr2h2qcfrrDdBody)
    (hSdo : P[pSdo]? = some (sr2h2qcfcSdo pSort pDd pRoff))
    (hLoopC : P[pLoopC]? = some (sr2h2qcfcLoop pColRow)) (hColRow : P[pColRow]? = some sr2h2qcfcColRow)
    (hLoopS : P[pLoopS]? = some (sr2h2qcfcLoop pSlRow)) (hSlRow : P[pSlRow]? = some sr2h2qcfcSlRow)
    (hNch : P[pNch]? = some (sr2h2qcfzc3Nch pQ)) (hQ : P[pQ]? = some a1sKQBody)
    (hStd : Std lim) (hd : d + 4 ≤ lim.depth)
    {μ : ℕ → ℤ} {nR RD nT CO CJ nSub nRd RBLK RI n CB WSC CW COFF SB WSS SW SOFF RS WSR RBO PAR
      CNTC CNTS : ℕ}
    (tq : ℕ → ℤ) (d1 d2 lo blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ)
    (capC capS nCO nCJ Bm : ℕ) (bCf : ℕ → ℕ)
    -- the rows and the cell index
    (hτ : ∀ q < nR, μ (RD + 6 * q) = tq q) (hD1 : ∀ q < nR, μ (RD + 6 * q + 3) = d1 q)
    (hD2 : ∀ q < nR, μ (RD + 6 * q + 4) = d2 q) (hblk : ∀ q < nR, μ (RD + 6 * q + 1) = blk q)
    (hlo : ∀ q < nR, μ (CO + (d1 q * nSub + d2 q)) = lo q)
    (hhi : ∀ q < nR, μ (CO + (d1 q * nSub + d2 q) + 1) = ((lo q + (run q).length : ℕ) : ℤ))
    (hrun : ∀ q < nR, ∀ k < (run q).length, μ (CJ + lo q + k) = ((run q).getD k 0 : ℕ))
    (hkey : ∀ q < nR, d1 q * nSub + d2 q + 1 < nCO) (hlob : ∀ q < nR, lo q + (run q).length ≤ nCJ)
    (htg : ∀ q < nR, 0 ≤ tq q ∧ tq q < nT) (hbq : ∀ q < nR, blk q < n)
    -- the reads
    (hbl : ∀ k < nRd, μ (RBLK + k) = bl k) (hri : ∀ k < nRd, μ (RI + k) = ri k)
    (hbn : ∀ k < nRd, bl k < n)
    -- capacities
    (hcapC : (sr2h2qcfcColL nR tq run).length ≤ capC)
    (hcapS : (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)).length ≤ capS)
    -- layout: inputs, read index, column block, slab block
    (lRD : RD + 6 * nR ≤ RS) (lCO : CO + nCO ≤ RS) (lCJ : CJ + nCJ ≤ RS)
    (lBL : RBLK + nRd ≤ RS) (lRI : RI + nRd ≤ RS) (lPAR : PAR + 10 * nT + 8 ≤ RS)
    (l1 : RS + 6 * nRd ≤ WSR) (l2 : WSR + 6 * nRd ≤ RBO) (l3 : RBO + n + 1 ≤ CB)
    (c1 : CB + 6 * capC ≤ WSC) (c2 : WSC + 6 * capC ≤ CW) (c3 : CW + 6 * capC ≤ COFF)
    (c4 : COFF + nT + 1 ≤ CNTC) (c5 : CNTC + 1 ≤ SB)
    (s1 : SB + 6 * capS ≤ WSS) (s2 : WSS + 6 * capS ≤ SW) (s3 : SW + 6 * capS ≤ SOFF)
    (s4 : SOFF + nT + 1 ≤ CNTS) (s5 : CNTS + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    -- word bounds
    (hjw : ∀ q < nR, ∀ k < (run q).length, ((run q).getD k 0 : ℤ) ≤ lim.word)
    (htw : ∀ q < nR, |tq q| ≤ lim.word) (hKw : ∀ q < nR, (d1 q * nSub + d2 q : ℕ) ≤ lim.word)
    (hD2w : ∀ q < nR, (d2 q : ℤ) ≤ lim.word) (hbw : ∀ q < nR, (blk q : ℤ) ≤ lim.word)
    (hrw : ∀ k < nRd, (ri k : ℤ) ≤ lim.word) (hnR : (nR : ℤ) ≤ lim.word)
    (hbf : ∀ τ < nT, μ (PAR + 10 * τ + 7) = (bCf τ : ℕ)) (hbp : ∀ τ < nT, 1 ≤ bCf τ)
    (hBm : ∀ τ < nT, bCf τ ≤ Bm) (hbCw : 2 * ((capC + capC + Bm : ℕ) : ℤ) + 2 ≤ lim.word) :
    Meets lim P p d [(nR : ℤ), RD, nT, CO, CJ, nSub, nRd, RBLK, RI, n, CB, WSC, CW, COFF, SB, WSS, SW,
      SOFF, RS, WSR, RBO, PAR, CNTC, CNTS] μ
      (sr2h2qcfcBodyT nT n nRd nR capC (sr2h2qcfcColL nR tq run).length
        (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)).length
        (fun q => (run q).length) (fun q => (sr2h2qcfcSlRd tq blk (sr2h2qcfcRdq nRd bl ri blk) q).length))
      fun r μ' => r = 0 ∧
        sr2h2qcfrrRows μ' CW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcColL nR tq run))) ∧
        (∀ τ ≤ nT, μ' (COFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ : ℕ)) ∧
        μ' CNTC = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcColL nR tq run))).length ∧
        sr2h2qcfrrRows μ' SW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)))) ∧
        (∀ τ ≤ nT, μ' (SOFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk))) τ : ℕ)) ∧
        μ' CNTS = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)))).length ∧
        (∀ τ < nT, μ' (PAR + 10 * τ + 9) = (sr2h2qcfzc3NchVal
          (fun τ => sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ) bCf τ : ℕ)) ∧
        ∀ x, (x < RS ∨ CNTS + 1 ≤ x) → (∀ τ < nT, x ≠ PAR + 10 * τ + 9) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcBody
  rw [show frame [(nR : ℤ), RD, nT, CO, CJ, nSub, nRd, RBLK, RI, n, CB, WSC, CW, COFF, SB, WSS, SW,
      SOFF, RS, WSR, RBO, PAR, CNTC, CNTS] = frame [(nR : ℤ), RD, nT, CO, CJ, nSub, nRd, RBLK, RI, n,
      CB, WSC, CW, COFF, SB, WSS, SW, SOFF, RS, WSR, RBO, PAR, CNTC, CNTS, 0, 0, 0] from
    (frame_append_zeros _ 3).symm]
  have hPARb : ∀ τ < nT, PAR + 10 * τ + 9 < RS := fun τ hτ => by omega
  have hsw0 : (RS : ℤ) ≤ lim.word := by
    have : (RS : ℤ) ≤ lim.space := by exact_mod_cast (by omega : RS ≤ lim.space)
    omega
  -- Step 1: the read index
  light_call (sr2h2qcfcRb_meets (d := d + 1) hRb hRd hSort hRoff hStd (by omega) hbl hri hbn
    (by omega) (by omega) l1 l2 (by omega) hsw hrw) using sr2h2qcfcBodyT
    with r μ1 ⟨hr1, hrows1, hoffs1, hf1⟩
  subst hr1
  have hin : ∀ x, x < RS → μ1 x = μ x := fun x hx => hf1 x (Or.inl hx)
  have hcapC' : 0 + (sr2h2qcfcColL nR tq run).length ≤ capC := by omega
  -- Step 2: the column emit
  light_call (sr2h2qcfcColPass_meets (d := d + 1) hLoopC hColRow (μ := μ1) (cnt0 := 0) (buf := CB)
    (RD := RD) (CO := CO) (CJ := CJ) (nSub := nSub) (RB := RBO) (RS := RS) (EY := 0) (n := n)
    tq d1 d2 lo run capC nCO nCJ
    (fun q hq => by rw [hin _ (by omega)]; exact hτ q hq)
    (fun q hq => by rw [hin _ (by omega)]; exact hD1 q hq)
    (fun q hq => by rw [hin _ (by omega)]; exact hD2 q hq)
    (fun q hq => by have := hkey q hq; rw [hin _ (by omega)]; exact hlo q hq)
    (fun q hq => by have := hkey q hq; rw [hin _ (by omega)]; exact hhi q hq)
    (fun q hq k hk => by have := hlob q hq; rw [hin _ (by omega)]; exact hrun q hq k hk)
    (by omega) (by omega) (by omega) hkey hlob hcapC' (by omega) hsw hjw htw hKw hD2w (by omega) hnR)
    using sr2h2qcfcBodyT with r μ2 ⟨hr2, hrows2, hf2⟩
  subst hr2
  have eC : (List.range nR).flatMap (sr2h2qcfcColApp tq run) = sr2h2qcfcColL nR tq run := rfl
  rw [eC]
  simp only [Nat.zero_add]
  have hP := sr2h2qcfc_emit_props nR nT tq run htg
  have hrowsC : sr2h2qcfrrRows μ2 CB (sr2h2qcfcColL nR tq run) := fun k hk f hf => by
    have := hrows2 k hk f hf
    rwa [Nat.zero_add] at this
  -- Step 3: sort, dedup, offsets of the columns
  have hSdoC := (sr2h2qcfcSdo_meets (d := d + 1) hSdo hSort hDd hRoff hStd (by omega)
    (S := sr2h2qcfcColL nR tq run) (A := CB) (WS := WSC) (OUT := CW) (nT := nT) (OFF := COFF)
    (CNT := CNTC) (μ := μ2) hP.1 (sr2h2qcfrr_seg_of_rows hP.1 hrowsC) hP.2
    (by omega) (by omega) (by omega) (by omega) (by omega) hsw)
  light_call hSdoC
    using sr2h2qcfcBodyT, Nat.zero_add with r μ3 ⟨hr3, hrows3, hoffs3, hcnt3, hf3⟩
  have hin31 : ∀ x, x < CB → μ3 x = μ1 x := fun x hx => by
    rw [hf3 x (Or.inl hx), hf2 x (Or.inl (by omega))]
  have hin3 : ∀ x, x < RS → μ3 x = μ x := fun x hx => by
    rw [hin31 x (by omega), hin x hx]
  -- Step 4: the slab emit
  set Ssort := sr2h2qcfcRsort nRd bl ri with hSs
  set tagsR := Ssort.map (fun r => r.getD 0 0) with htagsR
  have hoffs1' : ∀ v ≤ n, μ1 (RBO + v) = (sr2h2qcfrrLt tagsR v : ℕ) := hoffs1
  have hrows1' : sr2h2qcfrrRows μ1 RS Ssort := hrows1
  have hSslen : Ssort.length = nRd := by
    simp [hSs, sr2h2qcfcRsort, APSPResearch.Frontier.h2q3ngk_sorted_length, sr2h2qcfcRdList]
  have hSsorted : Ssort.Pairwise (· ≤ ·) := sr2h2qcfc_rsort_sorted nRd bl ri
  have hSlen6 : ∀ r ∈ Ssort, r.length = 6 := sr2h2qcfc_rsort_len6 nRd bl ri
  have hlohi : ∀ q < nR, sr2h2qcfrrLt tagsR (blk q : ℕ) ≤ sr2h2qcfrrLt tagsR ((blk q : ℤ) + 1) := by
    intro q hq
    rw [sr2h2qcfrrLt_succ]; omega
  have hLtle : ∀ b : ℤ, sr2h2qcfrrLt tagsR b ≤ Ssort.length := fun b => by
    have : sr2h2qcfrrLt tagsR b ≤ tagsR.length := List.countP_le_length
    simpa [htagsR] using this
  have hcapS' : 0 + (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)).length ≤ capS := by omega
  have hrdlen : ∀ q, (sr2h2qcfcRdq nRd bl ri blk q).length =
      sr2h2qcfrrLt tagsR ((blk q : ℤ) + 1) - sr2h2qcfrrLt tagsR (blk q : ℕ) := fun q =>
    sr2h2qcfc_rdb_len Ssort (blk q)
  have hrdmem : ∀ q, ∀ i ∈ sr2h2qcfcRdq nRd bl ri blk q, ∃ r < nRd, ri r = i := by
    intro q i hi
    obtain ⟨r, hr, -, h2⟩ := (sr2h2qcfc_rdb_iff nRd bl ri (blk q) i).1 hi
    exact ⟨r, hr, h2⟩
  have hslab := sr2h2qcfcSlPass_meets (d := d + 1) hLoopS hSlRow (μ := μ3) (cnt0 := 0) (buf := SB)
    (RD := RD) (CO := CO) (CJ := CJ) (nSub := nSub) (RB := RBO) (RS := RS) (EY := 0) (n := n)
    tq blk (fun q => sr2h2qcfrrLt tagsR (blk q : ℕ)) (sr2h2qcfcRdq nRd bl ri blk) capS nRd
    (fun q hq => by rw [hin3 _ (by omega)]; exact hτ q hq)
    (fun q hq => by rw [hin3 _ (by omega)]; exact hblk q hq)
    (fun q hq => by
      have := hbq q hq
      rw [hin31 _ (by omega)]
      exact hoffs1' _ (by omega))
    (fun q hq => by
      have := hbq q hq
      rw [hin31 _ (by omega), show RBO + blk q + 1 = RBO + (blk q + 1) by ring]
      rw [hoffs1' _ (by omega)]
      have h1 := hlohi q hq
      rw [hrdlen q]
      have : ((blk q + 1 : ℕ) : ℤ) = (blk q : ℤ) + 1 := by push_cast; ring
      rw [this]
      congr 1
      omega)
    (fun q hq k hk => by
      have hk' := hrdlen q
      have h1 := hlohi q hq
      have h2 := hLtle ((blk q : ℤ) + 1)
      have hj : sr2h2qcfrrLt tagsR (blk q : ℕ) + k < Ssort.length := by omega
      rw [hin31 _ (by omega), hrows1' _ (by omega) 1 (by norm_num)]
      obtain ⟨r, hr, hw⟩ := sr2h2qcfc_rsort_w1 nRd bl ri hj
      have hw' : ((Ssort.getD (sr2h2qcfrrLt tagsR (blk q : ℕ) + k) []).getD 1 0) = (ri r : ℤ) := hw
      rw [show sr2h2qcfcRdq nRd bl ri blk q = sr2h2qcfcRdB Ssort (blk q) from rfl,
        sr2h2qcfc_rdb_getD _ _ _ hk, hw']
      simp)
    (by omega) (by omega) (by omega) hbq (fun q hq => by
      have h1 := hlohi q hq
      have h2 := hLtle ((blk q : ℤ) + 1)
      have h3 := hrdlen q
      omega) hcapS' (by omega) hsw
    (fun q hq k hk => by
      have hmem : (sr2h2qcfcRdq nRd bl ri blk q).getD k 0 ∈ sr2h2qcfcRdq nRd bl ri blk q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
      obtain ⟨r, hr, hr2⟩ := hrdmem q _ hmem
      rw [← hr2]; exact hrw r hr) htw hbw (by omega) hnR
  light_call hslab using sr2h2qcfcBodyT with r μ4 ⟨hr4, hrows4, hf4⟩
  subst hr4
  have eS : (List.range nR).flatMap (sr2h2qcfcSlApp tq blk (sr2h2qcfcRdq nRd bl ri blk)) =
      sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk) := rfl
  rw [eS]
  simp only [Nat.zero_add]
  have hP2 : (∀ r ∈ sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk), r.length = 6) ∧
      (∀ r ∈ sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk), 0 ≤ r.getD 0 0 ∧ r.getD 0 0 < nT) :=
    sr2h2qcfc_emit_props nR nT tq _ htg
  have hrowsS : sr2h2qcfrrRows μ4 SB (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)) :=
    fun k hk f hf => by
      have := hrows4 k hk f hf
      rwa [Nat.zero_add] at this
  -- Step 5: sort, dedup, offsets of the slab
  have hSdoS := (sr2h2qcfcSdo_meets (d := d + 1) hSdo hSort hDd hRoff hStd (by omega)
    (S := sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq nRd bl ri blk)) (A := SB) (WS := WSS) (OUT := SW)
    (nT := nT) (OFF := SOFF) (CNT := CNTS) (μ := μ4) hP2.1 (sr2h2qcfrr_seg_of_rows hP2.1 hrowsS)
    hP2.2 (by omega) (by omega) (by omega) (by omega) (by omega) hsw)
  light_call hSdoS using sr2h2qcfcBodyT with r μ5 ⟨hr5, hrows5, hoffs5, hcnt5, hf5⟩
  have hin5 : ∀ x, x < RS → μ5 x = μ x := fun x hx => by
    rw [hf5 x (Or.inl (by omega)), hf4 x (Or.inl (by omega)), hin3 x hx]
  have hpar : μ5 (((PAR : ℤ) + 7).toNat) = μ5 (PAR + 7) := by
    have : ((PAR : ℤ) + 7).toNat = PAR + 7 := by omega
    rw [this]
  -- Step 6, 7: the chunk counts
  light_set (μ5 (PAR + 7)) using hpar, sr2h2qcfcBodyT
  set Dc := sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcColL nR tq run)) with hDc
  have hDclen : Dc.length ≤ capC := by
    refine le_trans (sr2h2qcfrr_dd_length_le _) ?_
    rw [APSPResearch.Frontier.h2q3ngk_sorted_length]; exact hcapC
  have hLtc : ∀ τ : ℤ, sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ ≤ capC := fun τ => by
    have : sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ ≤
        (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)).length := List.countP_le_length
    simp only [sr2h2qcfcTags, List.length_map] at this
    exact le_trans this hDclen
  have hmono : ∀ τ < nT, sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) (τ : ℕ) ≤
      sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) ((τ + 1 : ℕ) : ℤ) := fun τ _ => by
    rw [show ((τ + 1 : ℕ) : ℤ) = (τ : ℤ) + 1 by push_cast; ring, sr2h2qcfrrLt_succ]; omega
  have hoffC : ∀ τ ≤ nT, μ5 (COFF + τ) =
      ((sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) (τ : ℕ) : ℕ) : ℤ) := fun τ hτ => by
    rw [hf5 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega))]
    exact hoffs3 τ hτ
  have hbf5 : ∀ τ < nT, μ5 (PAR + 10 * τ + 7) = (bCf τ : ℕ) := fun τ hτ => by
    rw [hin5 _ (by omega)]; exact hbf τ hτ
  have hNch := sr2h2qcfzc3Nch_meets (d := d + 1) hNch hQ (μ := μ5) (nT := nT) (COFF := COFF)
    (PAR := PAR) (x := μ5 (PAR + 7)) (bCf := bCf)
    (off := fun τ => sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) (τ : ℕ))
    (Lm := capC) hoffC hmono (fun τ _ => by have := hLtc ((τ + 1 : ℕ) : ℤ); omega) hbf5 hbp capC Bm
    (fun τ _ => hLtc _) hBm
    (fun τ hτ τ' hτ' => by omega) (by omega) (by omega) hsw
    (by
      have h0 := hLtc ((0 : ℕ) : ℤ)
      have h3 : sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) ((0 : ℕ) : ℤ) + capC + Bm
          ≤ capC + capC + Bm := by omega
      have : ((sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) ((0 : ℕ) : ℤ) + capC + Bm : ℕ) : ℤ)
          ≤ ((capC + capC + Bm : ℕ) : ℤ) := by exact_mod_cast h3
      show 2 * ((sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) ((0 : ℕ) : ℤ) + capC + Bm : ℕ) : ℤ) + 2 ≤ _
      omega) (by omega)
  light_call hNch using sr2h2qcfcBodyT with r μ6 ⟨hr6, hpar6, hf6⟩
  subst hr6
  light_set (0 : ℤ) using sr2h2qcfcBodyT
  have hm6 : ∀ x, RS ≤ x → μ6 x = μ5 x := fun x hx =>
    hf6 x (fun τ hτ => by have := hPARb τ hτ; omega)
  refine ⟨by simp [setLocal], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk f hf
    have hk' : k < capC := lt_of_lt_of_le hk hDclen
    show μ6 _ = _
    rw [hm6 _ (by omega), hf5 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega))]
    exact hrows3 k hk f hf
  · intro τ hτ
    show μ6 _ = _
    rw [hm6 _ (by omega), hf5 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega))]
    exact hoffs3 τ hτ
  · show μ6 _ = _
    rw [hm6 _ (by omega), hf5 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega))]
    exact hcnt3
  · intro k hk f hf
    show μ6 _ = _
    rw [hm6 _ (by omega)]
    exact hrows5 k hk f hf
  · intro τ hτ
    show μ6 _ = _
    rw [hm6 _ (by omega)]
    exact hoffs5 τ hτ
  · show μ6 _ = _
    rw [hm6 _ (by omega)]
    exact hcnt5
  · exact hpar6
  · intro x hx hxP
    show μ6 _ = _
    rcases hx with hx | hx
    · rw [hf6 x hxP, hf5 x (Or.inl (by omega)), hf4 x (Or.inl (by omega)),
        hf3 x (Or.inl (by omega)), hf2 x (Or.inl (by omega)), hin x hx]
    · have hlenS : ((List.range nR).flatMap (sr2h2qcfcSlApp tq blk (sr2h2qcfcRdq nRd bl ri blk))).length ≤ capS := hcapS
      have hlenC : ((List.range nR).flatMap (sr2h2qcfcColApp tq run)).length ≤ capC := hcapC
      rw [hf6 x hxP, hf5 x (Or.inr hx), hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega)),
        hf2 x (Or.inr (by omega)), hf1 x (Or.inr (by omega))]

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
Variants of ZP3/ZP4: `Sr2h2qcfzc3Pl` (= `Sr2h2qcfzpPl` with `hNch` for `sr2h2qcfzc3Nch`), `sr2h2qcfzc3_callC`,
`Sr2h2qcfzc3CIn / CPost / CT` (`bC : ℕ` replaced by `bCf : ℕ → ℕ`; the three fields `hPAR7 hbC hbCw` replaced by
`∀ τ < nT, μ (PAR+10τ+7) = bCf τ`, `∀ τ < nT, 1 ≤ bCf τ`, `∀ τ < nT, bCf τ ≤ n + 1`, `2 (capC+capC+(n+1)) + 2 ≤ word`),
`sr2h2qcfzc3_callC'`, the helper list `sr2h2qcfzc3H o` (= `sr2h2qcfzaH o` with entry 17 replaced) and `sr2h2qcfzc3_pl`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `Sr2h2qcfzpPl` with the per-tuple Nch procedure `sr2h2qcfzc3Nch` at `o+1+17` (ZC3). -/
structure Sr2h2qcfzc3Pl (P : Program) (o : ℕ) : Prop where
  hLog : P[o + 1 + 0]? = some hiLog2Body
  hQ : P[o + 1 + 1]? = some a1sKQBody
  hPow : P[o + 1 + 2]? = some niPow2Body
  hTup : P[o + 1 + 3]? = some (sr2h2qcfrpTup (o + 1 + 1) (o + 1 + 2))
  hEdge : P[o + 1 + 4]? = some sr2h2qcfrrEdge
  hRecs : P[o + 1 + 5]? = some (sr2h2qcfrrRecs (o + 1 + 4))
  hSort : P[o + 1 + 6]? = some APSPResearch.Frontier.h2q3sSortBody
  hDd : P[o + 1 + 7]? = some sr2h2qcfrrDdBody
  hRoff : P[o + 1 + 8]? = some sr2h2qcfrrRoffBody
  hPrj : P[o + 1 + 9]? = some sr2h2qcfrrPrjBody
  hRdRecs : P[o + 1 + 10]? = some sr2h2qcfcRdRecs
  hRb : P[o + 1 + 11]? = some (sr2h2qcfcRb (o + 1 + 10) (o + 1 + 6) (o + 1 + 8))
  hSdo : P[o + 1 + 12]? = some (sr2h2qcfcSdo (o + 1 + 6) (o + 1 + 7) (o + 1 + 8))
  hColRow : P[o + 1 + 13]? = some sr2h2qcfcColRow
  hLoopC : P[o + 1 + 14]? = some (sr2h2qcfcLoop (o + 1 + 13))
  hSlRow : P[o + 1 + 15]? = some sr2h2qcfcSlRow
  hLoopS : P[o + 1 + 16]? = some (sr2h2qcfcLoop (o + 1 + 15))
  hNch : P[o + 1 + 17]? = some (sr2h2qcfzc3Nch (o + 1 + 1))
  hG : P[o + 1 + 18]? = some sr2h2qcfgBody
  hPtop : P[o + 1 + 19]? = some (sr2h2qcfrpBody (o + 1 + 0) (o + 1 + 1) (o + 1 + 2) (o + 1 + 3))
  hRbody : P[o + 1 + 20]? = some (sr2h2qcfrrBody (o + 1 + 5) (o + 1 + 6) (o + 1 + 7) (o + 1 + 8) (o + 1 + 9))
  hCbody : P[o + 1 + 21]? = some
    (sr2h2qcfcBody (o + 1 + 11) (o + 1 + 14) (o + 1 + 16) (o + 1 + 12) (o + 1 + 17))
  hOB : P[o + 1 + 37]? = some (sr2h2qcfobBody (o + 1 + 1))

set_option maxHeartbeats 16000000 in
/-- Part C as a body piece (`nR` is read from `μ[CNTR]`; all data hypotheses are those of `sr2h2qcfcBody_meets`,
supplied by the bridges `sr2h2qcfza_brR/brC`). -/
theorem sr2h2qcfzc3_callC {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 5 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) {nR : ℕ}
    (hnRm : μ z.CNTR = (nR : ℤ)) (hnRle : nR ≤ z.nE)
    (tq : ℕ → ℤ) (d1 d2 lo blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) (bCf : ℕ → ℕ)
    (hτ : ∀ q < nR, μ (z.RD + 6 * q) = tq q) (hD1 : ∀ q < nR, μ (z.RD + 6 * q + 3) = d1 q)
    (hD2 : ∀ q < nR, μ (z.RD + 6 * q + 4) = d2 q) (hblk : ∀ q < nR, μ (z.RD + 6 * q + 1) = blk q)
    (hlo : ∀ q < nR, μ (z.CO + (d1 q * z.nSub + d2 q)) = lo q)
    (hhi : ∀ q < nR, μ (z.CO + (d1 q * z.nSub + d2 q) + 1) = ((lo q + (run q).length : ℕ) : ℤ))
    (hrun : ∀ q < nR, ∀ k < (run q).length, μ (z.CJ + lo q + k) = ((run q).getD k 0 : ℕ))
    (hkey : ∀ q < nR, d1 q * z.nSub + d2 q + 1 < z.n * z.nSub + 1)
    (hlob : ∀ q < nR, lo q + (run q).length ≤ z.n * z.n)
    (htg : ∀ q < nR, 0 ≤ tq q ∧ tq q < z.nT) (hbq : ∀ q < nR, blk q < z.n)
    (hbl : ∀ k < z.nRd, μ (a.RBLK + k) = bl k) (hri : ∀ k < z.nRd, μ (a.RI + k) = ri k)
    (hbn : ∀ k < z.nRd, bl k < z.n)
    (hcapC : (sr2h2qcfcColL nR tq run).length ≤ z.capC)
    (hcapS : (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)).length ≤ z.capS)
    (hBLe : a.RBLK + z.nRd ≤ z.RE) (hRIe : a.RI + z.nRd ≤ z.RE)
    (hjw : ∀ q < nR, ∀ k < (run q).length, ((run q).getD k 0 : ℤ) ≤ lim.word)
    (htw : ∀ q < nR, |tq q| ≤ lim.word) (hKw : ∀ q < nR, (d1 q * z.nSub + d2 q : ℕ) ≤ lim.word)
    (hD2w : ∀ q < nR, (d2 q : ℤ) ≤ lim.word) (hbw : ∀ q < nR, (blk q : ℤ) ≤ lim.word)
    (hrw : ∀ k < z.nRd, (ri k : ℤ) ≤ lim.word) (hnRw : (nR : ℤ) ≤ lim.word)
    (hbf : ∀ τ < z.nT, μ (z.PAR + 10 * τ + 7) = (bCf τ : ℕ)) (hbp : ∀ τ < z.nT, 1 ≤ bCf τ)
    (hBm : ∀ τ < z.nT, bCf τ ≤ z.n + 1) (hbCw : 2 * ((z.capC + z.capC + (z.n + 1) : ℕ) : ℤ) + 2 ≤ lim.word) :
    Ends lim P d (sr2h2qcfzpCallC o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩
      (sr2h2qcfcBodyT z.nT z.n z.nRd nR z.capC (sr2h2qcfcColL nR tq run).length
        (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)).length
        (fun q => (run q).length) (fun q => (sr2h2qcfcSlRd tq blk (sr2h2qcfcRdq z.nRd bl ri blk) q).length) + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        sr2h2qcfrrRows μ' z.CW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcColL nR tq run))) ∧
        (∀ τ ≤ z.nT, μ' (z.COFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ : ℕ)) ∧
        μ' z.CNTC = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcColL nR tq run))).length ∧
        sr2h2qcfrrRows μ' z.SW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)))) ∧
        (∀ τ ≤ z.nT, μ' (z.SOFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk))) τ : ℕ)) ∧
        μ' z.CNTS = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)))).length ∧
        (∀ τ < z.nT, μ' (z.PAR + 10 * τ + 9) = (sr2h2qcfzc3NchVal
          (fun τ => sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ) bCf τ : ℕ)) ∧
        ∀ x, (x < z.RS ∨ z.CNTS + 1 ≤ x) → (∀ τ < z.nT, x ≠ z.PAR + 10 * τ + 9) → μ' x = μ x := by
  have h2 := hrd.hsp
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hn1 := hrd.hn1
  obtain ⟨lRD, lCO, lCJ, lPAR, l1, l2, l3, c1, c2, c3, c4, c5, s1, s2, s3, s4, s5⟩ := z.lay_c
  have hREsp := hz.hREsp
  have eRS := z.hRS; have eWSR := z.hWSR; have eRD := z.hRD
  have hREb : z.RE + 4 ≤ z.RS := by
    have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRO; have := z.hPRJ; have := z.hBLK
    have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO
    have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR
    omega
  have := hz.b_RD; have := hz.b_CO; have := hz.b_CJ; have := hz.b_RS; have := hz.b_WSR; have := hz.b_RBO
  have := hz.b_CB; have := hz.b_WSC; have := hz.b_CW; have := hz.b_COFF; have := hz.b_SB; have := hz.b_WSS
  have := hz.b_SW; have := hz.b_SOFF; have := hz.b_PAR; have := hz.b_CNTC; have := hz.b_CNTS
  have hnw : (z.n : ℤ) ≤ lim.word := by
    have := hz.b_B; have := hz.hnn
    have h3 : ((z.B : ℕ) : ℤ) = (z.n : ℤ) * z.n * z.n := hz.e_hB
    omega
  have hnS : z.nSub ≤ z.n * z.nSub := Nat.le_mul_of_pos_left _ hn1
  have hCNTRs : z.CNTR + 2 ≤ z.space := z.lay_r.2.2.2.2.2.2.2.1
  have lRD' : z.RD + 6 * nR ≤ z.RS := by omega
  have lBL' : a.RBLK + z.nRd ≤ z.RS := by omega
  have lRI' : a.RI + z.nRd ≤ z.RS := by omega
  have s5' : z.CNTS + 1 ≤ lim.space := by omega
  have hd' : d + 1 + 4 ≤ lim.depth := by omega
  unfold sr2h2qcfzpCallC sr2h2qcfzpRegs
  light_call (sr2h2qcfzc3Body_meets (d := d + 1) hl.hCbody hl.hRb hl.hRdRecs hl.hSort hl.hRoff hl.hDd hl.hSdo
    hl.hLoopC hl.hColRow hl.hLoopS hl.hSlRow hl.hNch hl.hQ hStd hd' (μ := μ) (nR := nR)
    (RD := z.RD) (nT := z.nT) (CO := z.CO) (CJ := z.CJ) (nSub := z.nSub) (nRd := z.nRd) (RBLK := a.RBLK)
    (RI := a.RI) (n := z.n) (CB := z.CB) (WSC := z.WSC) (CW := z.CW) (COFF := z.COFF) (SB := z.SB)
    (WSS := z.WSS) (SW := z.SW) (SOFF := z.SOFF) (RS := z.RS) (WSR := z.WSR) (RBO := z.RBO)
    (PAR := z.PAR) (CNTC := z.CNTC) (CNTS := z.CNTS) tq d1 d2 lo blk run bl ri z.capC z.capS
    (z.n * z.nSub + 1) (z.n * z.n) (z.n + 1) bCf hτ hD1 hD2 hblk hlo hhi hrun hkey hlob htg hbq hbl hri hbn hcapC hcapS
    lRD' lCO lCJ lBL' lRI' lPAR l1 l2 l3 c1 c2 c3 c4 c5 s1 s2 s3 s4 s5' hsw
    hjw htw hKw hD2w hbw hrw hnRw hbf hbp hBm hbCw)
    using sr2h2qcfcBodyT, hnRm with r μ1 ⟨hr, h1, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨μ1, ?_, h1, h3, h4, h5, h6, h7, h8, h9⟩
  subst hr
  simp [setLocal]

/-- The data hypotheses of part C (bundled; supplied by the bridges `sr2h2qcfza_brR`/`brC`). -/
def Sr2h2qcfzc3CIn (lim : Limits) (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) (μ : ℕ → ℤ) (nR : ℕ)
    (tq : ℕ → ℤ) (d1 d2 lo blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) (bCf : ℕ → ℕ) : Prop :=
  (∀ q < nR, μ (z.RD + 6 * q) = tq q) ∧
  (∀ q < nR, μ (z.RD + 6 * q + 3) = d1 q) ∧
  (∀ q < nR, μ (z.RD + 6 * q + 4) = d2 q) ∧
  (∀ q < nR, μ (z.RD + 6 * q + 1) = blk q) ∧
  (∀ q < nR, μ (z.CO + (d1 q * z.nSub + d2 q)) = lo q) ∧
  (∀ q < nR, μ (z.CO + (d1 q * z.nSub + d2 q) + 1) = ((lo q + (run q).length : ℕ) : ℤ)) ∧
  (∀ q < nR, ∀ k < (run q).length, μ (z.CJ + lo q + k) = ((run q).getD k 0 : ℕ)) ∧
  (∀ q < nR, d1 q * z.nSub + d2 q + 1 < z.n * z.nSub + 1) ∧
  (∀ q < nR, lo q + (run q).length ≤ z.n * z.n) ∧
  (∀ q < nR, 0 ≤ tq q ∧ tq q < z.nT) ∧
  (∀ q < nR, blk q < z.n) ∧
  (∀ k < z.nRd, μ (a.RBLK + k) = bl k) ∧
  (∀ k < z.nRd, μ (a.RI + k) = ri k) ∧
  (∀ k < z.nRd, bl k < z.n) ∧
  ((sr2h2qcfcColL nR tq run).length ≤ z.capC) ∧
  ((sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)).length ≤ z.capS) ∧
  (a.RBLK + z.nRd ≤ z.RE) ∧
  (a.RI + z.nRd ≤ z.RE) ∧
  (∀ q < nR, ∀ k < (run q).length, ((run q).getD k 0 : ℤ) ≤ lim.word) ∧
  (∀ q < nR, |tq q| ≤ lim.word) ∧
  (∀ q < nR, (d1 q * z.nSub + d2 q : ℕ) ≤ lim.word) ∧
  (∀ q < nR, (d2 q : ℤ) ≤ lim.word) ∧
  (∀ q < nR, (blk q : ℤ) ≤ lim.word) ∧
  (∀ k < z.nRd, (ri k : ℤ) ≤ lim.word) ∧
  ((nR : ℤ) ≤ lim.word) ∧
  (∀ τ < z.nT, μ (z.PAR + 10 * τ + 7) = (bCf τ : ℕ)) ∧
  (∀ τ < z.nT, 1 ≤ bCf τ) ∧
  (∀ τ < z.nT, bCf τ ≤ z.n + 1) ∧
  (2 * ((z.capC + z.capC + (z.n + 1) : ℕ) : ℤ) + 2 ≤ lim.word)

/-- The post of part C. -/
def Sr2h2qcfzc3CPost (z : Sr2h2qcfzlLay) (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) (bCf : ℕ → ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  sr2h2qcfrrRows μ' z.CW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
    (sr2h2qcfcColL nR tq run))) ∧
  (∀ τ ≤ z.nT, μ' (z.COFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ : ℕ)) ∧
  μ' z.CNTC = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
    (sr2h2qcfcColL nR tq run))).length ∧
  sr2h2qcfrrRows μ' z.SW (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
    (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)))) ∧
  (∀ τ ≤ z.nT, μ' (z.SOFF + τ) = (sr2h2qcfrrLt (sr2h2qcfcTags
    (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk))) τ : ℕ)) ∧
  μ' z.CNTS = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
    (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)))).length ∧
  (∀ τ < z.nT, μ' (z.PAR + 10 * τ + 9) = (sr2h2qcfzc3NchVal
    (fun τ => sr2h2qcfrrLt (sr2h2qcfcTags (sr2h2qcfcColL nR tq run)) τ) bCf τ : ℕ)) ∧
  ∀ x, (x < z.RS ∨ z.CNTS + 1 ≤ x) → (∀ τ < z.nT, x ≠ z.PAR + 10 * τ + 9) → μ' x = μ x

/-- Time of part C (without slack). -/
def Sr2h2qcfzc3CT (z : Sr2h2qcfzlLay) (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) : ℕ :=
  sr2h2qcfcBodyT z.nT z.n z.nRd nR z.capC (sr2h2qcfcColL nR tq run).length
        (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)).length
        (fun q => (run q).length) (fun q => (sr2h2qcfcSlRd tq blk (sr2h2qcfcRdq z.nRd bl ri blk) q).length) 

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfzc3_callC' {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 5 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) {nR : ℕ}
    (tq : ℕ → ℤ) (d1 d2 lo blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) (bCf : ℕ → ℕ)
    (hnRm : μ z.CNTR = (nR : ℤ)) (hnRle : nR ≤ z.nE)
    (hin : Sr2h2qcfzc3CIn lim z a μ nR tq d1 d2 lo blk run bl ri bCf) :
    Ends lim P d (sr2h2qcfzpCallC o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩
      (Sr2h2qcfzc3CT z nR tq blk run bl ri + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        Sr2h2qcfzc3CPost z nR tq blk run bl ri bCf μ μ' := by
  obtain ⟨hτ, hD1, hD2, hblk, hlo, hhi, hrun, hkey, hlob, htg, hbq, hbl, hri, hbn, hcapC, hcapS, hBLe, hRIe, hjw, htw, hKw, hD2w, hbw, hrw, hnRw, hbf, hbp, hBm, hbCw⟩ := hin
  exact sr2h2qcfzc3_callC hStd hl hd z a hrd hz hnRm hnRle tq d1 d2 lo blk run bl ri bCf hτ hD1 hD2 hblk hlo hhi hrun hkey hlob htg hbq hbl hri hbn hcapC hcapS hBLe hRIe hjw htw hKw hD2w hbw hrw hnRw hbf hbp hBm hbCw

/-- The 37 helper procedures with the per-tuple Nch at `o+1+17` (replaces `sr2h2qcfzaH o`; OB body still goes at `o+1+37`). -/
def sr2h2qcfzc3H (o : ℕ) : List Stmt :=
  (sr2h2qcfzaH o).set 17 (sr2h2qcfzc3Nch (o + 1 + 1))

theorem sr2h2qcfzc3H_len (o : ℕ) : (sr2h2qcfzc3H o).length = 37 := by
  simp [sr2h2qcfzc3H, sr2h2qcfzaH]

/-- Placement of the helper list `sr2h2qcfzc3H o` at `o+1` and OB at `o+1+37` gives the placement structure. -/
theorem sr2h2qcfzc3_pl {P : Program} {o : ℕ} (h : sr2hbAt P (o + 1) (sr2h2qcfzc3H o))
    (hOB : P[o + 1 + 37]? = some (sr2h2qcfobBody (o + 1 + 1))) : Sr2h2qcfzc3Pl P o := by
  have key : ∀ k (hk : k < (sr2h2qcfzc3H o).length), P[o + 1 + k]? = some ((sr2h2qcfzc3H o)[k]'hk) := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOB⟩ <;>
  first
  | exact key 0 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 1 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 2 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 3 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 4 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 5 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 6 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 7 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 8 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 9 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 10 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 11 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 12 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 13 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 14 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 15 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 16 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 17 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 18 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 19 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 20 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 21 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])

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
Verbatim copies of ZP3's `sr2h2qcfzp_callP/R/G/OB` with `Sr2h2qcfzpPl` replaced by `Sr2h2qcfzc3Pl`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- Part P as a body piece: from `frame (regs ++ [0])`, P writes the tuple parameter words at `PAR`. -/
theorem sr2h2qcfzc3_callP {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 4 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    (hCe : a.CLS + 2 + 2 * z.nT ≤ z.RE)
    (hWn : 2 * (10 ^ 10 : ℤ) * ((z.n : ℤ) * z.n + 1) ≤ lim.word) (hww : (a.w : ℤ) + 1 ≤ lim.word)
    (hE : ∀ τ < z.nT, 0 ≤ μ (a.CLS + 2 + 2 * τ) ∧ μ (a.CLS + 2 + 2 * τ) ≤ z.n) :
    Ends lim P d (sr2h2qcfzpCallP o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩ (sr2h2qcfrpT z.n z.nT + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        (∀ τ < z.nT, ∀ j < 9, μ' (z.PAR + 10 * τ + j) =
          ((sr2h2qcfrpWords z.n a.w (μ (a.CLS + 2 + 2 * τ)).toNat).getD j 0 : ℕ)) ∧
        ∀ x, (x < z.PAR ∨ z.PAR + 10 * z.nT ≤ x ∨ (z.PAR ≤ x ∧ (x - z.PAR) % 10 = 9)) → μ' x = μ x := by
  have h2 := hrd.hsp
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hn1 := hrd.hn1
  have lp := z.lay_p
  have sPAR := hz.s_PAR
  have bPAR := hz.b_PAR
  unfold sr2h2qcfzpCallP sr2h2qcfzpRegs
  have hW : (10 ^ 10 : ℤ) * ((z.n : ℤ) * z.n + 1) ≤ lim.word := by nlinarith
  have hTC9 : a.TC + 9 < lim.space := by
    have := hrd.hTCb; have := hrd.hRE; have := hz.hREsp; have := hrd.hsp; omega
  light_call (sr2h2qcfrpTop_meets (d := d + 1) hl.hPtop hl.hLog hl.hQ hl.hPow hl.hTup (μ := μ)
    (n := z.n) (w := a.w) (nT := z.nT) (CLS := a.CLS) (PAR := z.PAR) hn1 (by omega) hW
    (fun τ hτ => by
      obtain ⟨h1, h3⟩ := hE τ hτ
      refine ⟨h1, ?_⟩
      have : (z.n : ℤ) ≤ (z.n : ℤ) * z.n := by nlinarith
      nlinarith)
    (by omega) (by omega) hsw (Or.inl (by omega)))
    using sr2h2qcfrpT, hrd.hw, sr2h2qcfzp_tn9 with r μ1 ⟨hr, hwp, hf⟩
  refine ⟨μ1, ?_, hwp, hf⟩
  subst hr
  simp [setLocal]

set_option maxHeartbeats 16000000 in
/-- Part R as a body piece. The edge words (`ed`, `sb` abstract; the bridge `sr2h2qcfza_brR` rewrites `Dl`/`Bl` afterwards). -/
theorem sr2h2qcfzc3_callR {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 5 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hed : ∀ q < z.nE, ∀ f < 5, μ (a.EDGh + 1 + 5 * q + f) = (ed q f : ℤ))
    (hsb : ∀ q < z.nE, μ (a.SUB + ed q 1) = (sb q : ℤ))
    (hbd : ∀ q < z.nE, ed q 2 < z.n ∧ ed q 3 < z.nSub ∧ ed q 0 < z.n ∧ sb q < z.nSub ∧
      (ed q 4 : ℤ) ≤ lim.word)
    (hτ : ∀ q < z.nE, ed q 4 < z.nT) (hj : ∀ q < z.nE, ed q 1 < z.n)
    (hKw : (((z.n * z.nSub) * (z.n * z.nSub) : ℕ) : ℤ) ≤ lim.word)
    (hEn : a.EDGh + 1 + 5 * z.nE ≤ z.RE) (hSUBe : a.SUB + z.n ≤ z.RE) :
    Ends lim P d (sr2h2qcfzpCallR o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩ (sr2h2qcfrrBodyT z.nT z.nE + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        sr2h2qcfrrRows μ' z.RD (sr2h2qcfrrDl z.n z.nSub z.nE ed sb) ∧
        (∀ τ ≤ z.nT, μ' (z.RO + τ) =
          (sr2h2qcfrrLt ((sr2h2qcfrrDl z.n z.nSub z.nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
        sr2h2qcfrrRows μ' z.BLK (sr2h2qcfrrBl z.n z.nSub z.nE ed sb) ∧
        (∀ τ ≤ z.nT, μ' (z.BO + τ) =
          (sr2h2qcfrrLt ((sr2h2qcfrrBl z.n z.nSub z.nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
        μ' z.CNTR = (sr2h2qcfrrDl z.n z.nSub z.nE ed sb).length ∧
        μ' (z.CNTR + 1) = (sr2h2qcfrrBl z.n z.nSub z.nE ed sb).length ∧
        ∀ x, (x < z.RW ∨ z.CNTR + 2 ≤ x) → μ' x = μ x := by
  have h2 := hrd.hsp
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hn1 := hrd.hn1
  have lr := z.lay_r
  have hREsp := hz.hREsp
  have hnw : (z.n : ℤ) ≤ lim.word := by
    have := hz.b_B; have := hz.hnn; have := z.hB
    have h3 : ((z.B : ℕ) : ℤ) = (z.n : ℤ) * z.n * z.n := hz.e_hB
    omega
  unfold sr2h2qcfzpCallR sr2h2qcfzpRegs
  light_call (sr2h2qcfrrBody_meets (d := d + 1) hl.hRbody hl.hRecs hl.hEdge hl.hSort hl.hDd hl.hRoff hl.hPrj
    hStd (by omega) (μ := μ) (nE := z.nE) (EDG := a.EDGh + 1) (SB := a.SUB) (n := z.n) (nSub := z.nSub)
    (nT := z.nT) (RW := z.RW) (WS := z.WS) (RD := z.RD) (RO := z.RO) (PRJ := z.PRJ) (BLK := z.BLK)
    (BO := z.BO) (CNT := z.CNTR) ed sb hed hsb hbd hτ hnw hKw (by omega)
    (fun q hq => Or.inl (by have := hj q hq; omega))
    (fun q hq => by have := hj q hq; omega)
    lr.1 lr.2.1 lr.2.2.1 lr.2.2.2.1 lr.2.2.2.2.1 lr.2.2.2.2.2.1 lr.2.2.2.2.2.2.1 (by have := lr.2.2.2.2.2.2.2.1; omega) hsw)
    using sr2h2qcfrrBodyT with r μ1 ⟨hr, h1, h2', h3, h4, h5, h6, h7⟩
  refine ⟨μ1, ?_, h1, h2', h3, h4, h5, h6, h7⟩
  subst hr
  simp [setLocal]

set_option maxHeartbeats 16000000 in
/-- Part G as a body piece. `lo` is the root CSR offset array (read at `LOFF`), `sb` the sub-pool map (`SUB`). -/
theorem sr2h2qcfzc3_callG {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 1 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    (lo sb : ℕ → ℕ)
    (mLo : ∀ t ≤ z.n * z.n, μ (a.LOFF + t) = (lo t : ℤ))
    (mono : ∀ t < z.n * z.n, lo t ≤ lo (t + 1))
    (loW : ∀ t ≤ z.n * z.n, (lo t : ℤ) ≤ lim.word)
    (mSb : ∀ j < z.n, μ (a.SUB + j) = (sb j : ℤ)) (sbl : ∀ j, sb j < z.nSub)
    (hLOe : a.LOFF + z.n * z.n + 1 ≤ z.RE) (hSUBe : a.SUB + z.n ≤ z.RE)
    (hGw : (z.n : ℤ) + z.nSub + z.n * z.n + z.n * z.nSub + 100 ≤ lim.word) :
    Ends lim P d (sr2h2qcfzpCallG o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩ (sr2h2qcfgT z.n z.nSub + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        (∀ i ≤ z.n * z.nSub, μ' (z.CO + i) = (sr2h2qcfgPre lo z.n z.nSub sb i : ℕ)) ∧
        sr2h2qcfgPre lo z.n z.nSub sb (z.n * z.nSub) ≤ z.n * z.n ∧
        (∀ k < z.n * z.nSub, SegN μ' (z.CJ + sr2h2qcfgPre lo z.n z.nSub sb k)
          ((sr2h2qcfgCl lo z.n z.nSub sb (z.n * z.n) k).map (· % z.n)) ∧
          SegN μ' (z.CM + sr2h2qcfgPre lo z.n z.nSub sb k)
            ((sr2h2qcfgCl lo z.n z.nSub sb (z.n * z.n) k).map (sr2h2qcfgD lo))) ∧
        ∀ x, ¬ ((z.CO ≤ x ∧ x < z.CO + z.n * z.nSub + 1) ∨ (z.POS ≤ x ∧ x < z.POS + z.n * z.nSub) ∨
          (z.CJ ≤ x ∧ x < z.CJ + z.n * z.n) ∨ (z.CM ≤ x ∧ x < z.CM + z.n * z.n)) → μ' x = μ x := by
  have h2 := hrd.hsp
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hn1 := hrd.hn1
  have lg := z.lay_g
  have hREsp := hz.hREsp
  have eCO := z.hCO; have eCJ := z.hCJ; have eCM := z.hCM; have ePOS := z.hPOS
  have eRW := z.hRW; have eLO := z.hLO; have eWS := z.hWS; have eRD := z.hRD; have eRO := z.hRO
  have ePRJ := z.hPRJ; have eBLK := z.hBLK; have eBO := z.hBO; have eCNTR := z.hCNTR
  have ePCL := z.hPCL; have ePH := z.hPH; have eORIG := z.hORIG; have eJINV := z.hJINV
  have hRECO : z.RE + 4 ≤ z.CO := by omega
  have hnn : 0 ≤ z.n * z.nSub := Nat.zero_le _
  have hq : Sr2h2qcfgP.Ok (sr2h2qcfzpGq lim z a lo sb μ) :=
    { sw := hsw
      c100 := by have : (0 : ℤ) ≤ z.n + z.nSub + z.n * z.n + z.n * z.nSub := by positivity
                 linarith
      mLo := mLo, mono := mono, loW := loW, mSb := mSb, sbl := sbl
      spLO := by show a.LOFF + z.n * z.n + 1 ≤ lim.space; omega
      spSB := by show a.SUB + z.n ≤ lim.space; omega
      spCO := by show z.CO + z.n * z.nSub + 1 ≤ lim.space; omega
      spPOS := by show z.POS + z.n * z.nSub ≤ lim.space; omega
      spCJ := by show z.CJ + z.n * z.n ≤ lim.space; omega
      spCM := by show z.CM + z.n * z.n ≤ lim.space; omega
      dLO := by
        intro x h1 h3 h4
        simp only [sr2h2qcfzpGq, Sr2h2qcfgP.Out, Sr2h2qcfgP.nK, Sr2h2qcfgP.N] at h1 h3 h4
        omega
      dSB := by
        intro x h1 h3 h4
        simp only [sr2h2qcfzpGq, Sr2h2qcfgP.Out, Sr2h2qcfgP.nK, Sr2h2qcfgP.N] at h1 h3 h4
        omega
      dCP := Or.inl (by show z.CO + z.n * z.nSub + 1 ≤ z.POS; omega)
      dCJ := Or.inl (by show z.CO + z.n * z.nSub + 1 ≤ z.CJ; omega)
      dCM := Or.inl (by show z.CO + z.n * z.nSub + 1 ≤ z.CM; omega)
      dPJ := Or.inr (by show z.CJ + z.n * z.n ≤ z.POS; omega)
      dPM := Or.inr (by show z.CM + z.n * z.n ≤ z.POS; omega)
      dJM := Or.inl (by show z.CJ + z.n * z.n ≤ z.CM; omega)
      hW := hGw }
  unfold sr2h2qcfzpCallG sr2h2qcfzpRegs
  light_call (sr2h2qcfg_meets (d := d + 1) (sr2h2qcfzpGq lim z a lo sb μ) hq hl.hG) using sr2h2qcfgT, sr2h2qcfglT, sr2h2qcfzpGq with r μ1 ⟨hr, h1, h3, h4, h5⟩
  refine ⟨μ1, ?_, h1, h3, h4, fun x hx => h5 x hx⟩
  subst hr
  simp [setLocal]

set_option maxHeartbeats 16000000 in
/-- Part OB (the outer table) as a body piece. `Fr : Sr2hpxFr E z.nSub` with `z.n = E.x.n`; region C at `a.RB` in the current memory. -/
theorem sr2h2qcfzc3_callOB {o : ℕ} {E : Sr2PlanEnv} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 3 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    (hnE : z.n = E.x.n) (Fr : Sr2hpxFr E z.nSub) (hC : Sr2h2qcFrmAt Fr a.RB μ)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ lim.word) (htw : (Fr.F.t : ℤ) ≤ lim.word)
    (hBIN : sr2h2qcfobBin μ a.RB + z.n * z.nSub ≤ z.RE) (hRB7 : a.RB + 7 ≤ z.RE) :
    Ends lim P d (sr2h2qcfzpCallOB o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩
      (sr2h2qcfobT (E.x.n * z.nSub) Fr.F.t (Nat.size Fr.F.nBin) + 100)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        (∀ (v : Fin E.x.n) (s : Fin z.nSub), μ' (z.OB + v.val * z.nSub + s.val) = ((Fr.outer (v, s)).val : ℤ)) ∧
        ∀ y, (y < z.OB ∨ z.OB + E.x.n * z.nSub ≤ y) → μ' y = μ y := by
  have h2 := hrd.hsp
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hn1 := hrd.hn1
  have lo := z.lay_ob
  have hREsp := hz.hREsp
  have hFRM : sr2h2qcfobFrm μ a.RB = a.FRM := by simp [sr2h2qcfobFrm, hrd.hFRM]
  have hFRMb := hrd.hFRMb
  have hbOB := hz.b_OB
  have hbRB : (a.RB : ℤ) ≤ lim.word := by
    have : a.RB ≤ z.space := by omega
    have : (a.RB : ℤ) ≤ z.space := by exact_mod_cast this
    have hw : (z.space : ℤ) ≤ lim.word := by rw [← h2]; exact hsw
    omega
  have hnn : z.n ≤ z.n * z.nSub ∨ z.nSub = 0 := by
    rcases Nat.eq_zero_or_pos z.nSub with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_right _ h)
  have hBIN' : sr2h2qcfobBin μ a.RB + E.x.n * z.nSub ≤ z.RE := by rw [← hnE]; exact hBIN
  have lo1 : z.OB + E.x.n * z.nSub ≤ z.space := by rw [← hnE]; exact lo.1
  unfold sr2h2qcfzpCallOB sr2h2qcfzpRegs
  light_call (sr2h2qcfob_meets (d := d + 1) (E := E) (nSub := z.nSub) Fr hl.hOB hl.hQ (μ := μ) (RB := a.RB)
    (OB := z.OB) hC hpw hnb htw (Or.inr (by have := lo.2; omega)) (by omega) (by omega) (by omega)
    (by omega) hsw (by omega))
    using sr2h2qcfobT, hnE with r μ1 ⟨hr, h1, h3⟩
  refine ⟨μ1, ?_, h1, h3⟩
  subst hr
  simp [setLocal]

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
`sr2h2qcfzc3_chain2` = ZP11 `sr2h2qcfzq_chain2` for `Sr2h2qcfzc3Pl`, `Sr2h2qcfzc3CIn/CPost/CT` (C's witness `bCf : ℕ → ℕ`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 32000000 in
/-- **The chain P;;R;;G;;C;;OB.** All inputs are stated at the entry memory `μ` (every read lies below `RE`, and the parts write only at or
above `RE + 4`), except the C data, which is supplied by `hCin` from the posts of R and G (the bridges `sr2h2qcfza_brR/brC`). -/
theorem sr2h2qcfzc3_chain2 {o : ℕ} {E : Sr2PlanEnv} (hStd : Std lim) (hl : Sr2h2qcfzc3Pl P o) (hd : d + 5 ≤ lim.depth)
    {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    -- P
    (hCe : a.CLS + 2 + 2 * z.nT ≤ z.RE)
    (hWn : 2 * (10 ^ 10 : ℤ) * ((z.n : ℤ) * z.n + 1) ≤ lim.word) (hww : (a.w : ℤ) + 1 ≤ lim.word)
    (hE : ∀ τ < z.nT, 0 ≤ μ (a.CLS + 2 + 2 * τ) ∧ μ (a.CLS + 2 + 2 * τ) ≤ z.n)
    -- R
    (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hed : ∀ q < z.nE, ∀ f < 5, μ (a.EDGh + 1 + 5 * q + f) = (ed q f : ℤ))
    (hsb : ∀ q < z.nE, μ (a.SUB + ed q 1) = (sb q : ℤ))
    (hbd : ∀ q < z.nE, ed q 2 < z.n ∧ ed q 3 < z.nSub ∧ ed q 0 < z.n ∧ sb q < z.nSub ∧
      (ed q 4 : ℤ) ≤ lim.word)
    (hτ : ∀ q < z.nE, ed q 4 < z.nT) (hj : ∀ q < z.nE, ed q 1 < z.n)
    (hKw : (((z.n * z.nSub) * (z.n * z.nSub) : ℕ) : ℤ) ≤ lim.word)
    (hEn : a.EDGh + 1 + 5 * z.nE ≤ z.RE) (hSUBe : a.SUB + z.n ≤ z.RE)
    -- G
    (lo gsb : ℕ → ℕ)
    (mLo : ∀ t ≤ z.n * z.n, μ (a.LOFF + t) = (lo t : ℤ))
    (mono : ∀ t < z.n * z.n, lo t ≤ lo (t + 1))
    (loW : ∀ t ≤ z.n * z.n, (lo t : ℤ) ≤ lim.word)
    (mSb : ∀ j < z.n, μ (a.SUB + j) = (gsb j : ℤ)) (sbl : ∀ j, gsb j < z.nSub)
    (hLOe : a.LOFF + z.n * z.n + 1 ≤ z.RE)
    (hGw : (z.n : ℤ) + z.nSub + z.n * z.n + z.n * z.nSub + 100 ≤ lim.word)
    -- C
    (TC : ℕ) (nR : ℕ) (tq : ℕ → ℤ) (d1 d2 lo' blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) (bCf : ℕ → ℕ)
    (hCin : ∀ μ1 μ2 μ3 : ℕ → ℤ, Sr2h2qcfzpPPost z a μ μ1 → Sr2h2qcfzpRPost z ed sb μ1 μ2 → Sr2h2qcfzpGPost z lo gsb μ2 μ3 →
      (∀ x, x < z.RE + 4 → μ3 x = μ x) →
        μ3 z.CNTR = (nR : ℤ) ∧ nR ≤ z.nE ∧ Sr2h2qcfzc3CIn lim z a μ3 nR tq d1 d2 lo' blk run bl ri bCf ∧
        Sr2h2qcfzc3CT z nR tq blk run bl ri + 100 ≤ TC)
    -- OB
    (hnE : z.n = E.x.n) (Fr : Sr2hpxFr E z.nSub)
    (hCloc : Sr2h2qcLoc (Sr2h2qcFrmAt Fr a.RB) μ a.RB a.RC) (hRCle : a.RC ≤ z.RE)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ lim.word) (htw : (Fr.F.t : ℤ) ≤ lim.word)
    (hBIN : sr2h2qcfobBin μ a.RB + z.n * z.nSub ≤ z.RE) (hRB7 : a.RB + 7 ≤ z.RE) :
    Ends lim P d (sr2h2qcfzpCallP o ;; sr2h2qcfzpCallR o ;; sr2h2qcfzpCallG o ;; sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o)
      ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩
      ((sr2h2qcfrpT z.n z.nT + 100) + (sr2h2qcfrrBodyT z.nT z.nE + 100) + (sr2h2qcfgT z.n z.nSub + 100) + TC +
        (sr2h2qcfobT (E.x.n * z.nSub) Fr.F.t (Nat.size Fr.F.nBin) + 100))
      fun σ => ∃ μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ5⟩ ∧
        Sr2h2qcfzpPPost z a μ μ1 ∧ Sr2h2qcfzpRPost z ed sb μ1 μ2 ∧ Sr2h2qcfzpGPost z lo gsb μ2 μ3 ∧
        μ3 z.CNTR = (nR : ℤ) ∧ Sr2h2qcfzc3CIn lim z a μ3 nR tq d1 d2 lo' blk run bl ri bCf ∧
          Sr2h2qcfzc3CPost z nR tq blk run bl ri bCf μ3 μ4 ∧
        Sr2h2qcfzpOBPost z Fr μ4 μ5 := by
  have hREw := hz.hREw
  have lp := z.lay_p
  have lr := z.lay_r
  have lc := z.lay_c
  have lg := z.lay_g
  have lobd := z.lay_ob
  have hPAR := lp.2
  have hRW := lr.2.2.2.2.2.2.2.2
  have hRECO : z.RE + 4 ≤ z.CO := by
    have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
    have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
    have := z.hCO
    omega
  have hCJ' : z.CO ≤ z.CJ := by have := lg.1; omega
  have hCM' : z.CO ≤ z.CM := by have := lg.1; have := lg.2.1; omega
  have hPOS' : z.CO ≤ z.POS := by have := lg.1; have := lg.2.1; have := lg.2.2.1; omega
  have hRE4PAR : z.RE + 4 ≤ z.PAR := hPAR
  -- P
  have hpP := sr2h2qcfzc3_callP hStd hl (by omega : d + 4 ≤ lim.depth) z a hrd hz hCe hWn hww hE
  light_piece hpP with σ ⟨μ1, rfl, hP⟩
  have hk1 : ∀ x, x < z.RE → μ1 x = μ x := fun x hx => hP.2 x (Or.inl (by omega))
  have hrd1 := sr2h2qcfzp_rd_keep hrd hk1
  -- R
  have hpR := sr2h2qcfzc3_callR hStd hl hd z a hrd1 hz ed sb
    (fun q hq f hf => by rw [hk1 _ (by omega)]; exact hed q hq f hf)
    (fun q hq => by have := hj q hq; rw [hk1 _ (by omega)]; exact hsb q hq)
    hbd hτ hj hKw hEn hSUBe
  light_piece hpR with σ ⟨μ2, rfl, hR⟩
  have hk2 : ∀ x, x < z.RE → μ2 x = μ x := fun x hx => by
    rw [hR.2.2.2.2.2.2 x (Or.inl (by omega)), hk1 x hx]
  have hrd2 := sr2h2qcfzp_rd_keep hrd hk2
  -- G
  have hpG := sr2h2qcfzc3_callG hStd hl (by omega : d + 1 ≤ lim.depth) z a hrd2 hz lo gsb
    (fun t ht => by rw [hk2 _ (by omega)]; exact mLo t ht) mono loW
    (fun j hj' => by rw [hk2 _ (by omega)]; exact mSb j hj') sbl hLOe hSUBe hGw
  light_piece hpG with σ ⟨μ3, rfl, hG⟩
  have hk3 : ∀ x, x < z.RE + 4 → μ3 x = μ x := fun x hx => by
    rw [sr2h2qcfzp_G_below z (show Sr2h2qcfzpGPost z lo gsb μ2 μ3 from hG) hCJ' hCM' hPOS' x (by omega),
      hR.2.2.2.2.2.2 x (Or.inl (by omega)), hP.2 x (Or.inl (by omega))]
  have hrd3 := sr2h2qcfzp_rd_keep hrd (fun x hx => hk3 x (by omega))
  -- C
  obtain ⟨hnRm, hnRle, hin, hTCle⟩ :=
    hCin μ1 μ2 μ3 hP hR hG hk3
  have hpC := sr2h2qcfzc3_callC' hStd hl hd z a hrd3 hz tq d1 d2 lo' blk run bl ri bCf hnRm hnRle hin
  light_piece hpC with σ ⟨μ4, rfl, hC⟩
  have hk4 : ∀ x, x < z.RE → μ4 x = μ x := fun x hx => by
    rw [hC.2.2.2.2.2.2.2 x (Or.inl (by omega)) (fun τ _ => by omega), hk3 x (by omega)]
  have hrd4 := sr2h2qcfzp_rd_keep hrd hk4
  -- OB
  have hC4 : Sr2h2qcFrmAt Fr a.RB μ4 :=
    hCloc μ4 (fun x h1 h2 => hk4 x (by omega))
  have hBIN4 : sr2h2qcfobBin μ4 a.RB = sr2h2qcfobBin μ a.RB := by
    have h0 := hrd.hFRM
    have h5 := hrd.hFRMb
    have hr0 := hrd.hRBb
    simp only [sr2h2qcfobBin, sr2h2qcfobFrm]
    rw [hk4 a.RB hr0, h0, Int.toNat_natCast, hk4 (a.FRM + 5) (by omega)]
  have hpOB := sr2h2qcfzc3_callOB (E := E) hStd hl (by omega : d + 3 ≤ lim.depth) z a hrd4 hz hnE Fr hC4 hpw hnb htw
    (by rw [hBIN4]; exact hBIN) hRB7
  refine Ends.pieceLast hpOB (fun σ h => ?_) ?_
  · obtain ⟨μ5, rfl, hO⟩ := h
    exact ⟨μ1, μ2, μ3, μ4, μ5, rfl, hP, hR, hG, hnRm, hin, hC, hO⟩
  · light_time



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

/-- Transport of a frame along `k = k'`. -/
def sr2h2qcfzqCast {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) : Sr2hpxFr E k' := h ▸ Fr

theorem sr2h2qcfzqCast_t {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) :
    (sr2h2qcfzqCast h Fr).F.t = Fr.F.t := by subst h; rfl

theorem sr2h2qcfzqCast_nBin {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) :
    (sr2h2qcfzqCast h Fr).F.nBin = Fr.F.nBin := by subst h; rfl

theorem sr2h2qcfzqCast_acu {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) :
    (sr2h2qcfzqCast h Fr).F.dims.ACU = Fr.F.dims.ACU := by subst h; rfl

theorem sr2h2qcfzqCast_at {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) (S : ℕ) (μ : ℕ → ℤ) :
    Sr2h2qcFrmAt (sr2h2qcfzqCast h Fr) S μ ↔ Sr2h2qcFrmAt Fr S μ := by subst h; rfl

theorem sr2h2qcfzqCast_outer {E : Sr2PlanEnv} {k k' : ℕ} (h : k = k') (Fr : Sr2hpxFr E k) (v : Fin E.x.n) (s : Fin k') :
    ((sr2h2qcfzqCast h Fr).outer (v, s)).val = (Fr.outer (v, Fin.cast h.symm s)).val := by subst h; rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lakas_C_done : stub_pi% @sr2lakas_C.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  exact sr2lakrca_C hk hL (sr2lakas_Csz_done S L hk hL hset har hF hlam hbd)
end APSPResearch.Modular.SharedRows

end
end

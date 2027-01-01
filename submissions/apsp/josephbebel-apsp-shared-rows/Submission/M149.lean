module

public import Submission.M10
public import Submission.M120
public import Submission.M125
public import Submission.M148
public import Submission.M17
public meta import Submission.M3
public import Submission.M32
public import Submission.M34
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
# W7 RAM: a valid CSR from per-row lists in memory (`ModSr2BatchRamCsrOf`)

The batch CSR builder writes, for every row `r`, a list of `E` records `eR r` (pairs of words
`(i, d)`) and for every cell `idx = r·numJ + j` a list of `L` values `lR idx`, concatenated in
row order, with offset tables holding the prefix sums of the lengths. `sr2bCsrOfLists` turns these
memory facts plus the per-row semantics (`E` lists duplicate-free with the right members, `L` lists
strictly increasing with the right members) into an `SrListCsr inst μ`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- Prefix sum `Σ_{r' < r} f r'` (offset of row `r` in a concatenation of rows of length `f`). -/
def sr2bOff (f : ℕ → ℕ) (r : ℕ) : ℕ := ∑ r' ∈ Finset.range r, f r'

@[simp] lemma sr2bOff_zero (f : ℕ → ℕ) : sr2bOff f 0 = 0 := by simp [sr2bOff]

lemma sr2bOff_succ (f : ℕ → ℕ) (r : ℕ) : sr2bOff f (r + 1) = sr2bOff f r + f r := by
  simp [sr2bOff, Finset.sum_range_succ]

lemma sr2bOff_mono (f : ℕ → ℕ) {r r' : ℕ} (h : r ≤ r') : sr2bOff f r ≤ sr2bOff f r' := by
  induction r' with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ r' ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [sr2bOff_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Every position below the total lies in some row. -/
lemma sr2bOff_row (f : ℕ → ℕ) : ∀ (n p : ℕ), p < sr2bOff f n →
    ∃ r < n, sr2bOff f r ≤ p ∧ p < sr2bOff f (r + 1)
  | 0, p, hp => by simp at hp
  | n + 1, p, hp => by
    by_cases h : p < sr2bOff f n
    · obtain ⟨r, hr, h1, h2⟩ := sr2bOff_row f n p h
      exact ⟨r, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hp⟩

/-- Length bound of a strictly increasing list of numbers below `m`. -/
lemma sr2b_pairwise_length_le {m : ℕ} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, x < m) → L.length ≤ m := by
  intro L hL hB
  have hnd : L.Nodup := hL.imp (fun h => Nat.ne_of_lt h)
  have := List.toFinset_card_of_nodup hnd
  rw [← this]
  calc L.toFinset.card ≤ (Finset.range m).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.mpr (hB x (List.mem_toFinset.mp hx))
    _ = m := Finset.card_range m

section CsrOf
variable {numR numI numJ w : ℕ}

/-- **CSR from lists.** `eR r` are the `E` records of row `r` as word pairs, `lR idx` the `L`
values of cell `idx = r·numJ + j`; memory holds the prefix-sum offsets and the concatenations. -/
noncomputable def sr2bCsrOfLists (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ)
    (TT EO EI ED LO LV : ℕ) (eR : ℕ → List (ℕ × ℕ)) (lR : ℕ → List ℕ) (hnI : 0 < numI)
    (hT : ∀ (i : Fin numI) (j : Fin numJ), μ (TT + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hEO : ∀ r ≤ numR, μ (EO + r) = (sr2bOff (fun r => (eR r).length) r : ℤ))
    (hEW : ∀ r < numR, ∀ t (ht : t < (eR r).length),
      μ (EI + (sr2bOff (fun r => (eR r).length) r + t)) = (((eR r)[t]'ht).1 : ℤ) ∧
      μ (ED + (sr2bOff (fun r => (eR r).length) r + t)) = (((eR r)[t]'ht).2 : ℤ))
    (hEB : ∀ r < numR, ∀ x ∈ eR r, x.1 < numI ∧ x.2 < 2 ^ w)
    (hEnd : ∀ v : Fin numR, (eR v.val).Nodup)
    (hEmem : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      (i.val, d.val) ∈ eR v.val ↔ d ∈ inst.E v i)
    (hLO : ∀ idx ≤ numR * numJ, μ (LO + idx) = (sr2bOff (fun r => (lR r).length) idx : ℤ))
    (hLW : ∀ idx < numR * numJ, ∀ t (ht : t < (lR idx).length),
      μ (LV + (sr2bOff (fun r => (lR r).length) idx + t)) = (((lR idx)[t]'ht) : ℤ))
    (hLB : ∀ idx < numR * numJ, ∀ x ∈ lR idx, x < 2 ^ w)
    (hLs : ∀ idx < numR * numJ, (lR idx).Pairwise (· < ·))
    (hLmem : ∀ (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ w)),
      l.val ∈ lR (v.val * numJ + j.val) ↔ l ∈ inst.L v j) :
    SrListCsr inst μ where
  T_TAB := TT
  E_OFF := EO
  E_I := EI
  E_D := ED
  L_OFF := LO
  L_VAL := LV
  eOff := sr2bOff fun r => (eR r).length
  eI p := ⟨(μ (EI + p)).toNat % numI, Nat.mod_lt _ hnI⟩
  eD p := ((μ (ED + p)).toNat : ZMod (2 ^ w))
  lOff := sr2bOff fun r => (lR r).length
  hT := hT
  heOff_zero := sr2bOff_zero _
  heOff_mono := fun v _ => sr2bOff_mono _ (Nat.le_succ v)
  heOff_mem := hEO
  he_mem := by
    intro p hp
    obtain ⟨r, hr, h1, h2⟩ := sr2bOff_row _ numR p hp
    rw [sr2bOff_succ] at h2
    have ht : p - sr2bOff (fun r => (eR r).length) r < (eR r).length := by omega
    have hpe : p = sr2bOff (fun r => (eR r).length) r + (p - sr2bOff (fun r => (eR r).length) r) :=
      by omega
    obtain ⟨hi, hd⟩ := hEW r hr _ ht
    rw [← hpe] at hi hd
    have hb := hEB r hr _ (List.getElem_mem ht)
    refine ⟨?_, ?_⟩
    · simp only [hi, Int.toNat_natCast, Nat.mod_eq_of_lt hb.1]
    · simp only [hd, Int.toNat_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb.2]
  he_sound := by
    intro v p h1 h2
    rw [sr2bOff_succ] at h2
    have ht : p - sr2bOff (fun r => (eR r).length) v.val < (eR v.val).length := by omega
    have hpe : p = sr2bOff (fun r => (eR r).length) v.val +
        (p - sr2bOff (fun r => (eR r).length) v.val) := by omega
    obtain ⟨hi, hd⟩ := hEW v.val v.isLt _ ht
    rw [← hpe] at hi hd
    have hmem := List.getElem_mem ht
    have hb := hEB v.val v.isLt _ hmem
    refine (hEmem v _ _).mp ?_
    simp only [hi, hd, Int.toNat_natCast, Nat.mod_eq_of_lt hb.1, ZMod.val_natCast,
      Nat.mod_eq_of_lt hb.2]
    exact hmem
  he_nodup := by
    intro v p₁ p₂ a1 a2 b1 b2 hI hD
    rw [sr2bOff_succ] at a2 b2
    set o := sr2bOff (fun r => (eR r).length) v.val
    have ht₁ : p₁ - o < (eR v.val).length := by omega
    have ht₂ : p₂ - o < (eR v.val).length := by omega
    obtain ⟨hi₁, hd₁⟩ := hEW v.val v.isLt _ ht₁
    obtain ⟨hi₂, hd₂⟩ := hEW v.val v.isLt _ ht₂
    rw [show o + (p₁ - o) = p₁ by omega] at hi₁ hd₁
    rw [show o + (p₂ - o) = p₂ by omega] at hi₂ hd₂
    have hb₁ := hEB v.val v.isLt _ (List.getElem_mem ht₁)
    have hb₂ := hEB v.val v.isLt _ (List.getElem_mem ht₂)
    have eI' := congrArg Fin.val hI
    simp only [hi₁, hi₂, Int.toNat_natCast, Nat.mod_eq_of_lt hb₁.1, Nat.mod_eq_of_lt hb₂.1] at eI'
    have eD' := congrArg ZMod.val hD
    simp only [hd₁, hd₂, Int.toNat_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb₁.2,
      Nat.mod_eq_of_lt hb₂.2] at eD'
    have heq : (eR v.val)[p₁ - o] = (eR v.val)[p₂ - o] := Prod.ext eI' eD'
    have := (List.Nodup.getElem_inj_iff (hEnd v)).mp heq
    omega
  he_complete := by
    intro v i d hd
    obtain ⟨t, ht, hget⟩ := List.getElem_of_mem ((hEmem v i d).mpr hd)
    obtain ⟨hi, hd'⟩ := hEW v.val v.isLt t ht
    refine ⟨sr2bOff (fun r => (eR r).length) v.val + t, by omega, by rw [sr2bOff_succ]; omega,
      ?_, ?_⟩
    · apply Fin.ext
      simp only [hi, hget, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]
    · simp only [hd', hget, Int.toNat_natCast, ZMod.natCast_zmod_val]
  hlOff_zero := sr2bOff_zero _
  hlOff_mono := fun idx _ => sr2bOff_mono _ (Nat.le_succ idx)
  hlOff_mem := hLO
  hl_len := by
    intro v j
    have hidx : v.val * numJ + j.val < numR * numJ := sr2ma_cell_lt v.isLt j.isLt
    rw [sr2bOff_succ, Nat.add_sub_cancel_left]
    exact sr2b_pairwise_length_le _ (hLs _ hidx) (hLB _ hidx)
  hl_sorted := by
    intro v j p₁ p₂ h1 h12 h2
    have hidx : v.val * numJ + j.val < numR * numJ := sr2ma_cell_lt v.isLt j.isLt
    rw [sr2bOff_succ] at h2
    set o := sr2bOff (fun r => (lR r).length) (v.val * numJ + j.val)
    have ht₁ : p₁ - o < (lR (v.val * numJ + j.val)).length := by omega
    have ht₂ : p₂ - o < (lR (v.val * numJ + j.val)).length := by omega
    have e₁ := hLW _ hidx _ ht₁
    have e₂ := hLW _ hidx _ ht₂
    rw [show o + (p₁ - o) = p₁ by omega] at e₁
    rw [show o + (p₂ - o) = p₂ by omega] at e₂
    rw [e₁, e₂]
    exact_mod_cast List.pairwise_iff_getElem.mp (hLs _ hidx) _ _ ht₁ ht₂ (by omega)
  hl_mem_iff := by
    intro v j l
    have hidx : v.val * numJ + j.val < numR * numJ := sr2ma_cell_lt v.isLt j.isLt
    set o := sr2bOff (fun r => (lR r).length) (v.val * numJ + j.val)
    rw [← hLmem]
    constructor
    · intro hl
      obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hl
      refine ⟨o + t, by omega, by rw [sr2bOff_succ]; omega, ?_⟩
      rw [hLW _ hidx t ht, hget]
    · rintro ⟨p, h1, h2, hp⟩
      rw [sr2bOff_succ] at h2
      have ht : p - o < (lR (v.val * numJ + j.val)).length := by omega
      have e := hLW _ hidx _ ht
      rw [show o + (p - o) = p by omega, hp] at e
      have : l.val = (lR (v.val * numJ + j.val))[p - o] := by exact_mod_cast e
      rw [this]; exact List.getElem_mem ht

end CsrOf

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
# Shared-rows 2.8532298, S1c: row-split instances (`ModSr2CapRecSplit`)

A **row split** of a list instance: new rows `ρ < nRows`, each a copy of a source row `rv ρ`
restricted to the names `j` with `lo ρ ≤ j < hi ρ` and `hs j = hsel ρ`. It is used twice by S1c:
mass chunks (`hs ≡ 0`, intervals from the greedy planner) and virtual groups (one interval, `hs`
the high pool bits). Here: the copy procedure `sr2crCopyBody` and the `E` part of the builder.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Copying a segment -/

/-- `copy(SRC, DST, n)`: `DST[t] := SRC[t]` for `t < n`; returns `0`. -/
def sr2crCopyBody : Stmt :=
  Stmt.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3))) ;;
  .set 0 (k 0)

/-- Steps of `copy`. -/
def sr2crCopySteps (n : ℕ) : ℕ := 20 * n + 20

theorem sr2crCopy_meets {lim : Limits} {P : Program} {p d : ℕ} {SRC DST n : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some sr2crCopyBody)
    (hsS : SRC + n ≤ lim.space) (hsD : DST + n ≤ lim.space) (hap : SRC + n ≤ DST ∨ DST + n ≤ SRC)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(SRC : ℤ), (DST : ℤ), (n : ℤ)] μ (sr2crCopySteps n)
      (fun r μ' => r = 0 ∧ μ' = wrote μ DST (fun t => μ (SRC + t)) n) := by
  refine Meets.of_body hp ?_
  unfold sr2crCopyBody sr2crCopySteps
  have hnw : (n : ℤ) ≤ lim.word := by omega
  have hloop : Ends lim P d (Stmt.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3))))
      ⟨frame [(SRC : ℤ), (DST : ℤ), (n : ℤ)], μ⟩ (20 * n + 15) fun σ =>
        σ.loc = frame (setLocal [(SRC : ℤ), (DST : ℤ), (n : ℤ)] 3 n) ∧
        σ.mem = wrote μ DST (fun t => μ (SRC + t)) n := by
    refine Ends.forFrame (fun j μ' => μ' = wrote μ DST (fun t => μ (SRC + t)) j) n
      (by rw [wrote_zero]) ?_ (fun μ' h => ⟨rfl, h⟩) ?_ hnw (by light_time)
    · intro j μ' hj hI
      subst hI
      have hsrc : wrote μ DST (fun t => μ (SRC + t)) j (SRC + j) = μ (SRC + j) :=
        wrote_rest (by unfold Outside; omega)
      refine Ends.storeTo (DST + j) (μ (SRC + j)) ⟨rfl, ?_⟩ (by light_side [hsrc]) (by light_time)
      exact wrote_succ
    · intro j μ' hj _; light_side
  refine sr_next _ hloop (by omega) ?_
  rintro ⟨loc', μ'⟩ ⟨hloc', hμ'⟩
  dsimp only at hloc' hμ'
  subst hloc' hμ'
  exact Ends.setTo (0 : ℤ) ⟨by simp [frame], rfl⟩ (by light_side) (by light_time)

/-! ## 2. The `E` part of a split -/

section SplitE
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- `eOff` is monotone below `numR`. -/
theorem sr2cr_eOff_mono (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR) :
    csr.eOff a ≤ csr.eOff b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (csr.heOff_mono b (by omega))

/-- Pointwise disjointness of two intervals gives interval disjointness. -/
theorem sr2cr_apart_of_pt {a la b lb : ℕ} (h : ∀ x, a ≤ x ∧ x < a + la → x < b ∨ b + lb ≤ x) :
    a + la ≤ b ∨ b + lb ≤ a ∨ la = 0 ∨ lb = 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rcases Nat.lt_or_ge b a with hb | hb
  · have := h a ⟨le_rfl, by omega⟩; omega
  · have := h b ⟨hb, by omega⟩; omega

/-- Length of the `E` segment of source row `rv ρ`. -/
def sr2crELen (eo : ℕ → ℕ) (rv : ℕ → ℕ) (ρ : ℕ) : ℕ := eo (rv ρ + 1) - eo (rv ρ)

end SplitE

/-- The `E` part of a split. Args `[nRows, ROWS, E_OFF, E_I, E_D, EO, EI, ED]`; for every new row
`ρ` (source row `ROWS[4ρ]`), `EO[ρ] := cur` and the source `E_I`/`E_D` segment is copied to
`EI`/`ED` at `cur`. Returns the total. -/
def sr2crSplitEBody (pCopy : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  .set 8 (k 0) ;;
  .while (v 8 <' v 0)
    (.set 10 (M (v 1 +' k 4 *' v 8)) ;;
     .set 11 (M (v 2 +' v 10)) ;;
     .set 12 (M (v 2 +' v 10 +' k 1) -' v 11) ;;
     .store (v 5 +' v 8) (v 9) ;;
     .call pCopy [v 3 +' v 11, v 6 +' v 9, v 12] 13 ;;
     .call pCopy [v 4 +' v 11, v 7 +' v 9, v 12] 13 ;;
     .set 9 (v 9 +' v 12) ;;
     .set 8 (v 8 +' k 1)) ;;
  .store (v 5 +' v 0) (v 9) ;;
  .set 0 (v 9)

/-- Steps of the `E` part. -/
def sr2crSplitESteps (nRows tot : ℕ) : ℕ := 120 * nRows + 40 * tot + 40

/-- Memory invariant of the `E` part after `ρ` rows. -/
def Sr2crEInv (μ μ' : ℕ → ℤ) (E_I E_D EO EI ED : ℕ) (eo rv off : ℕ → ℕ) (ρ : ℕ) : Prop :=
  (∀ ρ' < ρ, μ' (EO + ρ') = (off ρ' : ℤ)) ∧
  (∀ ρ' < ρ, ∀ t < sr2crELen eo rv ρ',
    μ' (EI + (off ρ' + t)) = μ (E_I + (eo (rv ρ') + t)) ∧
    μ' (ED + (off ρ' + t)) = μ (E_D + (eo (rv ρ') + t))) ∧
  (∀ a, (a < EO ∨ EO + ρ ≤ a) → (a < EI ∨ EI + off ρ ≤ a) → (a < ED ∨ ED + off ρ ≤ a) →
    μ' a = μ a)

/-- What the `E` part wrote: row offsets and the copied segments of the first `ρ` new rows. -/
def Sr2crEOut (μ μ' : ℕ → ℤ) (E_I E_D EO EI ED : ℕ) (eo rv off : ℕ → ℕ) (ρ : ℕ) : Prop :=
  (∀ ρ' < ρ, μ' (EO + ρ') = (off ρ' : ℤ)) ∧
  (∀ ρ' < ρ, ∀ t < sr2crELen eo rv ρ',
    μ' (EI + (off ρ' + t)) = μ (E_I + (eo (rv ρ') + t)) ∧
    μ' (ED + (off ρ' + t)) = μ (E_D + (eo (rv ρ') + t)))

set_option maxHeartbeats 1600000 in
theorem sr2crSplitE_meets {lim : Limits} {P : Program} {p pCopy d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nRows ROWS EO EI ED : ℕ} (rv : ℕ → ℕ)
    (hp : P[p]? = some (sr2crSplitEBody pCopy)) (hpc : P[pCopy]? = some sr2crCopyBody)
    (hd : d + 1 < lim.depth)
    (hrows : ∀ ρ < nRows, μ (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ rv ρ < numR)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hROWS : ROWS + 4 * nRows ≤ lim.space)
    (hEOsp : csr.E_OFF + numR + 1 ≤ lim.space)
    (hEIsp : csr.E_I + csr.eOff numR ≤ lim.space) (hEDsp : csr.E_D + csr.eOff numR ≤ lim.space)
    (hO1 : EO + nRows + 1 ≤ lim.space)
    (hO2 : EI + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ lim.space)
    (hO3 : ED + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ lim.space)
    (hdisj : ∀ a, ((EO ≤ a ∧ a < EO + nRows + 1) ∨
        (EI ≤ a ∧ a < EI + sr2bOff (sr2crELen csr.eOff rv) nRows) ∨
        (ED ≤ a ∧ a < ED + sr2bOff (sr2crELen csr.eOff rv) nRows)) →
      (a < ROWS ∨ ROWS + 4 * nRows ≤ a) ∧ (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧ (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a))
    (hOO : EO + nRows + 1 ≤ EI ∧ EI + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ ED) :
    Meets lim P p d [(nRows : ℤ), (ROWS : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
        (EO : ℤ), (EI : ℤ), (ED : ℤ)] μ
      (sr2crSplitESteps nRows (sr2bOff (sr2crELen csr.eOff rv) nRows))
      (fun r μ' => r = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ) ∧
        Sr2crEOut μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv (sr2bOff (sr2crELen csr.eOff rv))
          nRows ∧ μ' (EO + nRows) = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ) ∧
        ∀ a, (a < EO ∨ EO + nRows + 1 ≤ a) →
          (a < EI ∨ EI + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ a) →
          (a < ED ∨ ED + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ a) → μ' a = μ a) := by
  set off := sr2bOff (sr2crELen csr.eOff rv) with hoff
  have heoM : ∀ v ≤ numR, μ (csr.E_OFF + v) = (csr.eOff v : ℤ) := csr.heOff_mem
  have hoffM : ∀ ρ ≤ nRows, off ρ ≤ off nRows := fun ρ h => sr2bOff_mono _ h
  have hoffS : ∀ ρ, off (ρ + 1) = off ρ + sr2crELen csr.eOff rv ρ := fun ρ => sr2bOff_succ _ ρ
  have hrow_le : ∀ ρ < nRows, csr.eOff (rv ρ) + sr2crELen csr.eOff rv ρ ≤ csr.eOff numR ∧
      csr.eOff (rv ρ) ≤ csr.eOff (rv ρ + 1) := by
    intro ρ hρ
    have h1 := (hrows ρ hρ).2
    have := sr2cr_eOff_mono csr (show rv ρ ≤ rv ρ + 1 by omega) (by omega)
    have := sr2cr_eOff_mono csr (show rv ρ + 1 ≤ numR by omega) le_rfl
    unfold sr2crELen; omega
  refine Meets.of_body hp ?_
  unfold sr2crSplitEBody
  let L0 : List ℤ := [(nRows : ℤ), (ROWS : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (EO : ℤ),
    (EI : ℤ), (ED : ℤ)]
  let I (ρ : ℕ) (σ : State) : Prop := ∃ (a b c e : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(ρ : ℤ), (off ρ : ℤ), a, b, c, e]), μ'⟩ ∧
    Sr2crEInv μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv off ρ
  have hloop : Ends lim P d (.while (v 8 <' v 0)
    (.set 10 (M (v 1 +' k 4 *' v 8)) ;;
     .set 11 (M (v 2 +' v 10)) ;;
     .set 12 (M (v 2 +' v 10 +' k 1) -' v 11) ;;
     .store (v 5 +' v 8) (v 9) ;;
     .call pCopy [v 3 +' v 11, v 6 +' v 9, v 12] 13 ;;
     .call pCopy [v 4 +' v 11, v 7 +' v 9, v 12] 13 ;;
     .set 9 (v 9 +' v 12) ;;
     .set 8 (v 8 +' k 1)))
      ⟨frame (L0 ++ [0, 0, 0, 0, 0, 0]), μ⟩
      (∑ ρ ∈ Finset.range nRows, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) + 4) (I nRows) := by
    refine Ends.while I nRows (fun ρ => 100 + 40 * sr2crELen csr.eOff rv ρ)
      ⟨0, 0, 0, 0, μ, by simp [off], ?_⟩ ?_ ?_
    · refine ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun a _ _ _ => rfl⟩
    · intro ρ σ hρ hI
      obtain ⟨a, b, c, e, μ', rfl, hinv⟩ := hI
      obtain ⟨hi1, hi2, hi3⟩ := hinv
      have hρn := hoffM ρ (by omega)
      have hρ1 := hoffM (ρ + 1) (by omega)
      have hS := hoffS ρ
      obtain ⟨hrl, hrm⟩ := hrow_le ρ hρ
      obtain ⟨hR0, hRlt⟩ := hrows ρ hρ
      have hlen' : csr.eOff (rv ρ + 1) = csr.eOff (rv ρ) + sr2crELen csr.eOff rv ρ := by
        simp only [sr2crELen]; omega
      generalize hlenG : sr2crELen csr.eOff rv ρ = len at hS hrl hlen' ⊢
      have hOO1 := hOO.1
      have hOO2 := hOO.2
      have hkeep : ∀ x, ¬ ((EO ≤ x ∧ x < EO + nRows + 1) ∨
          (EI ≤ x ∧ x < EI + off nRows) ∨ (ED ≤ x ∧ x < ED + off nRows)) → μ' x = μ x := by
        intro x hx
        exact hi3 x (by omega) (by omega) (by omega)
      have hAp1 := sr2cr_apart_of_pt (fun x hx => (hdisj x (Or.inr (Or.inl hx))).2.2.1)
      have hAp2 := sr2cr_apart_of_pt (fun x hx => (hdisj x (Or.inr (Or.inl hx))).2.2.2)
      have hAp3 := sr2cr_apart_of_pt (fun x hx => (hdisj x (Or.inr (Or.inr hx))).2.2.1)
      have hAp4 := sr2cr_apart_of_pt (fun x hx => (hdisj x (Or.inr (Or.inr hx))).2.2.2)
      have hR : μ' (ROWS + 4 * ρ) = (rv ρ : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hR0
      have hA : μ' (csr.E_OFF + rv ρ) = (csr.eOff (rv ρ) : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]; exact heoM _ (by omega)
      have hB : μ' (csr.E_OFF + rv ρ + 1) = (csr.eOff (rv ρ + 1) : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]
        rw [show csr.E_OFF + rv ρ + 1 = csr.E_OFF + (rv ρ + 1) by omega]
        exact heoM _ (by omega)
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0]; exact_mod_cast hρ, ?_⟩
      have hR' : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = (rv ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = ROWS + 4 * ρ by omega]; exact hR
      have hA' : μ' ((csr.E_OFF : ℤ) + (rv ρ : ℤ)).toNat = (csr.eOff (rv ρ) : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (rv ρ : ℤ)).toNat = csr.E_OFF + rv ρ by omega]; exact hA
      have hB' : μ' ((csr.E_OFF : ℤ) + (rv ρ : ℤ) + 1).toNat = (csr.eOff (rv ρ + 1) : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (rv ρ : ℤ) + 1).toNat = csr.E_OFF + rv ρ + 1 by omega]; exact hB
      light_set (rv ρ : ℤ) using hR', L0
      light_set (csr.eOff (rv ρ) : ℤ) using hA', L0
      light_set (len : ℤ) using hB', hA', hlen', L0
      light_store (EO + ρ) (off ρ : ℤ) using L0
      set μ1 := Function.update μ' (EO + ρ) (off ρ : ℤ) with hμ1
      have hμ1o : ∀ x, x ≠ EO + ρ → μ1 x = μ' x := fun x hx => Function.update_of_ne hx _ _
      refine Ends.callToThen (sr2crCopy_meets (d := d + 1) (SRC := csr.E_I + csr.eOff (rv ρ))
        (DST := EI + off ρ) (n := len) (μ := μ1) hpc (by omega) (by omega)
        (by rcases hAp1 with h | h | h | h <;> omega) hsw) ?_
        (by light_side [L0]) (by omega) (by simp [sr2crCopySteps]; omega)
      rintro r μ2 ⟨rfl, hμ2⟩
      refine Ends.callToThen (sr2crCopy_meets (d := d + 1) (SRC := csr.E_D + csr.eOff (rv ρ))
        (DST := ED + off ρ) (n := len) (μ := μ2) hpc (by omega) (by omega)
        (by rcases hAp4 with h | h | h | h <;> omega) hsw) ?_
        (by light_side [L0]) (by omega) (by simp [sr2crCopySteps]; omega)
      rintro r μ3 ⟨rfl, hμ3⟩
      light_set ((off ρ + len : ℕ) : ℤ) using L0, sr2crCopySteps
      refine Ends.setTo ((ρ + 1 : ℕ) : ℤ) ?_ (by light_side [L0]) (by simp [sr2crCopySteps]; omega)
      refine ⟨(rv ρ : ℤ), (csr.eOff (rv ρ) : ℤ), (len : ℤ), 0, μ3, ?_, ?_⟩
      · simp only [L0, setLocal, List.cons_append, List.nil_append, hS]
      · -- memory invariant
        have h3o : ∀ x, (x < ED + off ρ ∨ ED + off ρ + len ≤ x) → μ3 x = μ2 x := fun x hx => by
          rw [hμ3]; exact wrote_rest (by unfold Outside; omega)
        have h2o : ∀ x, (x < EI + off ρ ∨ EI + off ρ + len ≤ x) → μ2 x = μ1 x := fun x hx => by
          rw [hμ2]; exact wrote_rest (by unfold Outside; omega)
        have hall : ∀ x, (x < EI + off ρ ∨ EI + off ρ + len ≤ x) →
            (x < ED + off ρ ∨ ED + off ρ + len ≤ x) → x ≠ EO + ρ → μ3 x = μ' x := by
          intro x h1 h2 h3
          rw [h3o x h2, h2o x h1, hμ1o x h3]
        refine ⟨?_, ?_, ?_⟩
        · intro ρ' hρ'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hρ' with h | h
          · rw [hall (EO + ρ') (by omega) (by omega) (by omega)]; exact hi1 ρ' h
          · subst h
            rw [h3o (EO + ρ') (by omega), h2o (EO + ρ') (by omega), hμ1, Function.update_self]
        · intro ρ' hρ' t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp hρ' with h | h
          · have hx1 := hoffS ρ'
            have hx3 : off (ρ' + 1) ≤ off ρ := sr2bOff_mono _ (by omega)
            have hy : off ρ' + t < off ρ := by omega
            rw [hall (EI + (off ρ' + t)) (by omega) (by omega) (by omega),
              hall (ED + (off ρ' + t)) (by omega) (by omega) (by omega)]
            exact hi2 ρ' h t ht
          · subst h
            rw [hlenG] at ht
            have hsrc1 : μ' (csr.E_I + (csr.eOff (rv ρ') + t)) = μ (csr.E_I + (csr.eOff (rv ρ') + t)) :=
              hkeep _ (fun h => by have := hdisj _ h; omega)
            have hsrc2 : μ' (csr.E_D + (csr.eOff (rv ρ') + t)) = μ (csr.E_D + (csr.eOff (rv ρ') + t)) :=
              hkeep _ (fun h => by have := hdisj _ h; omega)
            have e2 : μ2 (EI + off ρ' + t) = μ1 (csr.E_I + csr.eOff (rv ρ') + t) := by
              rw [hμ2]; exact wrote_done ht
            have e3 : μ3 (ED + off ρ' + t) = μ2 (csr.E_D + csr.eOff (rv ρ') + t) := by
              rw [hμ3]; exact wrote_done ht
            have hEOx := (hdisj (EO + ρ') (Or.inl ⟨by omega, by omega⟩)).2.2
            refine ⟨?_, ?_⟩
            · rw [← Nat.add_assoc EI, h3o (EI + off ρ' + t) (by omega), e2,
                hμ1o (csr.E_I + csr.eOff (rv ρ') + t) (by omega), Nat.add_assoc, hsrc1]
            · rw [← Nat.add_assoc ED, e3, h2o (csr.E_D + csr.eOff (rv ρ') + t)
                  (by rcases hAp2 with h | h | h | h <;> omega),
                hμ1o (csr.E_D + csr.eOff (rv ρ') + t) (by omega), Nat.add_assoc, hsrc2]
        · intro x h1 h2 h3
          rw [hall x (by omega) (by omega) (by omega)]
          exact hi3 x (by omega) (by omega) (by omega)
    · intro σ hI
      obtain ⟨a, b, c, e, μ', rfl, hinv⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0], ⟨a, b, c, e, μ', rfl, hinv⟩⟩
  have hsum : ∑ ρ ∈ Finset.range nRows, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) + 4 =
      104 * nRows + 40 * off nRows + 4 := by
    have : ∀ n, ∑ ρ ∈ Finset.range n, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) =
        104 * n + 40 * off n := by
      intro n
      induction n with
      | zero => simp [hoff]
      | succ n ih => rw [Finset.sum_range_succ, ih, hoffS n]; ring
    rw [this]
  have hL : frame (L0 ++ [0, 0, 0, 0, 0, 0]) = frame (setLocal (setLocal L0 9 0) 8 0) := by
    rw [show L0 ++ [0, 0, 0, 0, 0, 0] = (L0 ++ [0, 0]) ++ List.replicate 4 0 by simp [L0],
      frame_append_zeros]
    simp [L0, setLocal]
  unfold sr2crSplitESteps
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  rw [← hL]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨a, b, c, e, μ', rfl, hinv⟩
  have hO := hOO.1
  light_store (EO + nRows) (off nRows : ℤ) using L0
  refine Ends.setTo (off nRows : ℤ) ?_ (by light_side [L0]) (by rw [hsum]; simp only [Expr.cost]; omega)
  obtain ⟨hi1, hi2, hi3⟩ := hinv
  refine ⟨by simp [L0], ⟨fun ρ' h => ?_, fun ρ' h t ht => ?_⟩,
    Function.update_self _ _ _, fun x h1 h2 h3 => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (show EO + ρ' ≠ EO + nRows by omega)]; exact hi1 ρ' h
  · have hx1 := hoffS ρ'
    have hx3 : off (ρ' + 1) ≤ off nRows := sr2bOff_mono _ (by omega)
    dsimp only
    rw [Function.update_of_ne (show EI + (off ρ' + t) ≠ EO + nRows by omega),
      Function.update_of_ne (show ED + (off ρ' + t) ≠ EO + nRows by omega)]
    exact hi2 ρ' h t ht
  · dsimp only
    rw [Function.update_of_ne (show x ≠ EO + nRows by omega)]; exact hi3 x (by omega) h2 h3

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
# Shared-rows 2.8532298, S1c: the `L` part of a row split (`ModSr2CapRecSplitL`)

For new rows `ρ < nRows` with records `(rv, lo, hi, hsel)` at `ROWS + 4ρ`, the flat index
`x = ρ·numJ + j` gets the source list of `(rv ρ, j)` when `lo ρ ≤ j < hi ρ ∧ HS[j] = hsel ρ`, and
the empty list otherwise.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The test of the `L` part, at flat index `x`. -/
def Sr2crLKeep (numJ : ℕ) (lo hi hsel hs : ℕ → ℕ) (x : ℕ) : Prop :=
  lo (x / numJ) ≤ x % numJ ∧ x % numJ < hi (x / numJ) ∧ hs (x % numJ) = hsel (x / numJ)

instance (numJ : ℕ) (lo hi hsel hs : ℕ → ℕ) (x : ℕ) :
    Decidable (Sr2crLKeep numJ lo hi hsel hs x) := by
  unfold Sr2crLKeep; infer_instance

/-- Source flat index of `x`. -/
def sr2crLSrc (numJ : ℕ) (rv : ℕ → ℕ) (x : ℕ) : ℕ := rv (x / numJ) * numJ + x % numJ

/-- Length of the new list at `x`. -/
def sr2crLLen (lOff : ℕ → ℕ) (numJ : ℕ) (rv lo hi hsel hs : ℕ → ℕ) (x : ℕ) : ℕ :=
  if Sr2crLKeep numJ lo hi hsel hs x then
    lOff (sr2crLSrc numJ rv x + 1) - lOff (sr2crLSrc numJ rv x) else 0

theorem sr2cr_divmod {n ρ j : ℕ} (hj : j < n) : (ρ * n + j) / n = ρ ∧ (ρ * n + j) % n = j := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem sr2cr_lt_mul {a R j J : ℕ} (ha : a < R) (hj : j < J) : a * J + j < R * J := by
  have : (a + 1) * J ≤ R * J := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem sr2cr_lt_of_mul {a R j J : ℕ} (h : a * J + j < R * J) : a < R := by
  by_contra hc
  have : R * J ≤ a * J := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `lOff` is monotone below `numR * numJ`. -/
theorem sr2cr_lOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR * numJ) :
    csr.lOff a ≤ csr.lOff b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))

/-- The `L` part. Args `[nRows, ROWS, L_OFF, L_VAL, HS, LO, LV, numJ]`. Returns the total. -/
def sr2crSplitLBody (pCopy : ℕ) : Stmt :=
  .set 19 (v 0 *' v 7) ;;
  .set 9 (k 0) ;; .set 8 (k 0) ;; .set 10 (k 0) ;; .set 11 (k 0) ;;
  .while (v 8 <' v 19)
    (.set 14 (M (v 1 +' k 4 *' v 10)) ;;
     .set 15 (M (v 1 +' k 4 *' v 10 +' k 1)) ;;
     .set 16 (M (v 1 +' k 4 *' v 10 +' k 2)) ;;
     .set 17 (M (v 1 +' k 4 *' v 10 +' k 3)) ;;
     .store (v 5 +' v 8) (v 9) ;;
     .ite (v 11 <' v 15) (.set 12 (k 0) ;; .set 13 (k 0))
       (.ite (v 11 <' v 16)
         (.ite (M (v 4 +' v 11) =' v 17)
           (.set 12 (M (v 2 +' v 14 *' v 7 +' v 11)) ;;
            .set 13 (M (v 2 +' v 14 *' v 7 +' v 11 +' k 1) -' v 12))
           (.set 12 (k 0) ;; .set 13 (k 0)))
         (.set 12 (k 0) ;; .set 13 (k 0))) ;;
     .call pCopy [v 3 +' v 12, v 6 +' v 9, v 13] 18 ;;
     .set 9 (v 9 +' v 13) ;;
     .set 8 (v 8 +' k 1) ;;
     .set 11 (v 11 +' k 1) ;;
     .ite (v 11 =' v 7) (.set 11 (k 0) ;; .set 10 (v 10 +' k 1)) .skip) ;;
  .store (v 5 +' v 19) (v 9) ;;
  .set 0 (v 9)

/-- Steps of the `L` part. -/
def sr2crSplitLSteps (tot offTot : ℕ) : ℕ := 300 * tot + 20 * offTot + 80

/-- What the `L` part wrote, for flat indices below `x`. -/
def Sr2crLOut (μ μ' : ℕ → ℤ) (L_VAL LO LV : ℕ) (lOff src len off : ℕ → ℕ) (x : ℕ) : Prop :=
  (∀ x' < x, μ' (LO + x') = (off x' : ℤ)) ∧
  (∀ x' < x, ∀ t < len x', μ' (LV + (off x' + t)) = μ (L_VAL + (lOff (src x') + t)))

set_option maxHeartbeats 4000000 in
theorem sr2crSplitL_meets {lim : Limits} {P : Program} {p pCopy d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nRows ROWS HS LO LV : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hp : P[p]? = some (sr2crSplitLBody pCopy)) (hpc : P[pCopy]? = some sr2crCopyBody)
    (hd : d + 1 < lim.depth)
    (hrows : ∀ ρ < nRows, μ (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 1) = (lo ρ : ℤ) ∧
      μ (ROWS + 4 * ρ + 2) = (hi ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) ∧ rv ρ < numR)
    (hhs : ∀ j < numJ, μ (HS + j) = (hs j : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hROWS : ROWS + 4 * nRows ≤ lim.space) (hHS : HS + numJ ≤ lim.space)
    (hLOsp : csr.L_OFF + numR * numJ + 1 ≤ lim.space)
    (hLVsp : csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space)
    (hO1 : LO + nRows * numJ + 1 ≤ lim.space)
    (hO2 : LV + sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) ≤ lim.space)
    (hdisj : ∀ a, ((LO ≤ a ∧ a < LO + nRows * numJ + 1) ∨
        (LV ≤ a ∧ a < LV + sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ))) →
      (a < ROWS ∨ ROWS + 4 * nRows ≤ a) ∧ (a < HS ∨ HS + numJ ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a))
    (hOO : LO + nRows * numJ + 1 ≤ LV) :
    Meets lim P p d [(nRows : ℤ), (ROWS : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (HS : ℤ),
        (LO : ℤ), (LV : ℤ), (numJ : ℤ)] μ
      (sr2crSplitLSteps (nRows * numJ)
        (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ)))
      (fun r μ' => r = (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) : ℤ) ∧
        Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
          (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
          (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ) ∧
        μ' (LO + nRows * numJ) =
          (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) : ℤ) ∧
        ∀ a, (a < LO ∨ LO + nRows * numJ + 1 ≤ a) →
          (a < LV ∨ LV + sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) ≤ a) →
          μ' a = μ a) := by
  set len := sr2crLLen csr.lOff numJ rv lo hi hsel hs with hlenD
  set off := sr2bOff len with hoff
  set tot := nRows * numJ with htot
  have hoffM : ∀ x ≤ tot, off x ≤ off tot := fun x h => sr2bOff_mono _ h
  have hoffS : ∀ x, off (x + 1) = off x + len x := fun x => sr2bOff_succ _ x
  have hLOm : ∀ x ≤ numR * numJ, μ (csr.L_OFF + x) = (csr.lOff x : ℤ) := csr.hlOff_mem
  have hAp1 := sr2cr_apart_of_pt (a := LV) (la := off tot)
    (fun x hx => (hdisj x (Or.inr hx)).2.2.2)
  refine Meets.of_body hp ?_
  unfold sr2crSplitLBody
  let L0 : List ℤ := [(nRows : ℤ), (ROWS : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (HS : ℤ),
    (LO : ℤ), (LV : ℤ), (numJ : ℤ)]
  let I (x : ℕ) (σ : State) : Prop := ∃ (ρ j : ℕ) (a b c e f g h : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(x : ℤ), (off x : ℤ), (ρ : ℤ), (j : ℤ), a, b, c, e, f, g, h,
      (tot : ℤ)]), μ'⟩ ∧ x = ρ * numJ + j ∧ (x < tot → j < numJ) ∧
    Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv) len off x ∧
    (∀ a, (a < LO ∨ LO + x ≤ a) → (a < LV ∨ LV + off x ≤ a) → μ' a = μ a)
  have hloop : Ends lim P d (.while (v 8 <' v 19)
    (.set 14 (M (v 1 +' k 4 *' v 10)) ;;
     .set 15 (M (v 1 +' k 4 *' v 10 +' k 1)) ;;
     .set 16 (M (v 1 +' k 4 *' v 10 +' k 2)) ;;
     .set 17 (M (v 1 +' k 4 *' v 10 +' k 3)) ;;
     .store (v 5 +' v 8) (v 9) ;;
     .ite (v 11 <' v 15) (.set 12 (k 0) ;; .set 13 (k 0))
       (.ite (v 11 <' v 16)
         (.ite (M (v 4 +' v 11) =' v 17)
           (.set 12 (M (v 2 +' v 14 *' v 7 +' v 11)) ;;
            .set 13 (M (v 2 +' v 14 *' v 7 +' v 11 +' k 1) -' v 12))
           (.set 12 (k 0) ;; .set 13 (k 0)))
         (.set 12 (k 0) ;; .set 13 (k 0))) ;;
     .call pCopy [v 3 +' v 12, v 6 +' v 9, v 13] 18 ;;
     .set 9 (v 9 +' v 13) ;;
     .set 8 (v 8 +' k 1) ;;
     .set 11 (v 11 +' k 1) ;;
     .ite (v 11 =' v 7) (.set 11 (k 0) ;; .set 10 (v 10 +' k 1)) .skip))
      ⟨frame (L0 ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (tot : ℤ)]), μ⟩
      (∑ x ∈ Finset.range tot, (3 + 1 + (280 + 20 * len x)) + 4) (I tot) := by
    refine Ends.while I tot (fun x => 280 + 20 * len x)
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, μ, by simp [off], by simp, fun hpos => ?_,
        ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩, fun _ _ _ => rfl⟩ ?_ ?_
    · rcases Nat.eq_zero_or_pos numJ with h0 | h0
      · rw [htot, h0, Nat.mul_zero] at hpos; omega
      · exact h0
    · intro x σ hx hI
      obtain ⟨ρ, j, a, b, c, e, f, g, h, μ', rfl, hxe, hjx, ⟨hi1, hi2⟩, hi3⟩ := hI
      have hj : j < numJ := hjx hx
      have hρ : ρ < nRows := sr2cr_lt_of_mul (by rw [← hxe]; exact hx)
      obtain ⟨hdiv, hmod⟩ := sr2cr_divmod (ρ := ρ) hj
      rw [← hxe] at hdiv hmod
      obtain ⟨hr0, hr1, hr2, hr3, hrv⟩ := hrows ρ hρ
      have hsrc : sr2crLSrc numJ rv x = rv ρ * numJ + j := by simp [sr2crLSrc, hdiv, hmod]
      have hsrcl : rv ρ * numJ + j < numR * numJ := sr2cr_lt_mul hrv hj
      have hxo := hoffM x (by omega)
      have hx1 := hoffM (x + 1) (by omega)
      have hS := hoffS x
      have hkeep : ∀ y, ¬ ((LO ≤ y ∧ y < LO + tot + 1) ∨ (LV ≤ y ∧ y < LV + off tot)) →
          μ' y = μ y := fun y hy => hi3 y (by omega) (by omega)
      have hl1 := sr2cr_lOff_mono csr (show rv ρ * numJ + j ≤ rv ρ * numJ + j + 1 by omega)
        (by omega)
      have hl2 := sr2cr_lOff_mono csr (show rv ρ * numJ + j + 1 ≤ numR * numJ by omega) le_rfl
      have m0 : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = (rv ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = ROWS + 4 * ρ by omega,
          hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hr0
      have m1 : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ) + 1).toNat = (lo ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ) + 1).toNat = ROWS + 4 * ρ + 1 by omega,
          hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hr1
      have m2 : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ) + 2).toNat = (hi ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ) + 2).toNat = ROWS + 4 * ρ + 2 by omega,
          hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hr2
      have m3 : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ) + 3).toNat = (hsel ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ) + 3).toNat = ROWS + 4 * ρ + 3 by omega,
          hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hr3
      set μ1 := Function.update μ' (LO + x) (off x : ℤ) with hμ1
      have hμ1o : ∀ y, y ≠ LO + x → μ1 y = μ' y := fun y hy => Function.update_of_ne hy _ _
      have mH : μ1 ((HS : ℤ) + (j : ℤ)).toNat = (hs j : ℤ) := by
        rw [show ((HS : ℤ) + (j : ℤ)).toNat = HS + j by omega]
        have := (hdisj (LO + x) (Or.inl ⟨by omega, by omega⟩)).2.1
        rw [hμ1o _ (by omega), hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hhs j hj
      have mH2 : Function.update μ' (LO + x) (off x : ℤ) (HS + j) = (hs j : ℤ) := by
        rw [← hμ1, ← mH, show ((HS : ℤ) + (j : ℤ)).toNat = HS + j by omega]
      have mA : μ1 ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ)).toNat =
          (csr.lOff (rv ρ * numJ + j) : ℤ) := by
        rw [show ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ)) =
          ((csr.L_OFF + (rv ρ * numJ + j) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have := (hdisj (LO + x) (Or.inl ⟨by omega, by omega⟩)).2.2.1
        rw [hμ1o _ (by omega), hkeep _ (fun h => by have := hdisj _ h; omega)]
        exact hLOm _ (by omega)
      have mB : μ1 ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ) + 1).toNat =
          (csr.lOff (rv ρ * numJ + j + 1) : ℤ) := by
        rw [show ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ) + 1) =
          ((csr.L_OFF + (rv ρ * numJ + j + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have := (hdisj (LO + x) (Or.inl ⟨by omega, by omega⟩)).2.2.1
        rw [hμ1o _ (by omega), hkeep _ (fun h => by have := hdisj _ h; omega)]
        exact hLOm _ (by omega)
      have hkp : Sr2crLKeep numJ lo hi hsel hs x ↔ lo ρ ≤ j ∧ j < hi ρ ∧ hs j = hsel ρ := by
        simp only [Sr2crLKeep, hdiv, hmod]
      obtain ⟨aS, haS⟩ : ∃ aS : ℕ, aS = if Sr2crLKeep numJ lo hi hsel hs x then
          csr.lOff (rv ρ * numJ + j) else 0 := ⟨_, rfl⟩
      have mA2 : Function.update μ' (LO + x) (off x : ℤ)
          ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ)).toNat =
          (csr.lOff (rv ρ * numJ + j) : ℤ) := mA
      have mB2 : Function.update μ' (LO + x) (off x : ℤ)
          ((csr.L_OFF : ℤ) + (rv ρ : ℤ) * (numJ : ℤ) + (j : ℤ) + 1).toNat =
          (csr.lOff (rv ρ * numJ + j + 1) : ℤ) := mB
      have hlen : len x = if Sr2crLKeep numJ lo hi hsel hs x then
          csr.lOff (rv ρ * numJ + j + 1) - csr.lOff (rv ρ * numJ + j) else 0 := by
        simp only [hlenD, sr2crLLen, hsrc]
      have hsB : aS + len x ≤ csr.lOff (numR * numJ) := by
        rw [hlen, haS]; split_ifs <;> omega
      have haS' : 0 < len x → aS = csr.lOff (sr2crLSrc numJ rv x) := by
        rw [hlen, haS, hsrc]; split_ifs <;> omega
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0]; exact_mod_cast hx, ?_⟩
      light_set (rv ρ : ℤ) using m0, L0
      light_set (lo ρ : ℤ) using m1, L0
      light_set (hi ρ : ℤ) using m2, L0
      light_set (hsel ρ : ℤ) using m3, L0
      light_store (LO + x) (off x : ℤ) using L0
      light_if c1 nc1 : (j < lo ρ) using L0
      on_goal 2 => light_if c2 nc2 : (j < hi ρ) using L0
      on_goal 2 => light_if c3 nc3 : (hs j = hsel ρ) using mH, mH2, L0
      on_goal 1 => 
        have hk : ¬ Sr2crLKeep numJ lo hi hsel hs x := by rw [hkp]; omega
        have ha0 : aS = 0 := by rw [haS, if_neg hk]
        have hb0 : len x = 0 := by rw [hlen, if_neg hk]
        light_set (aS : ℤ) using ha0, L0
        light_set (len x : ℤ) using hb0, L0
      on_goal 3 => 
        have hk : ¬ Sr2crLKeep numJ lo hi hsel hs x := by rw [hkp]; omega
        have ha0 : aS = 0 := by rw [haS, if_neg hk]
        have hb0 : len x = 0 := by rw [hlen, if_neg hk]
        light_set (aS : ℤ) using ha0, L0
        light_set (len x : ℤ) using hb0, L0
      on_goal 4 => 
        have hk : ¬ Sr2crLKeep numJ lo hi hsel hs x := by rw [hkp]; omega
        have ha0 : aS = 0 := by rw [haS, if_neg hk]
        have hb0 : len x = 0 := by rw [hlen, if_neg hk]
        light_set (aS : ℤ) using ha0, L0
        light_set (len x : ℤ) using hb0, L0
      on_goal 2 =>
        have hk : Sr2crLKeep numJ lo hi hsel hs x := by rw [hkp]; omega
        have ha0 : aS = csr.lOff (rv ρ * numJ + j) := by rw [haS, if_pos hk]
        have hb0 : len x = csr.lOff (rv ρ * numJ + j + 1) - csr.lOff (rv ρ * numJ + j) := by
          rw [hlen, if_pos hk]
        light_set (aS : ℤ) using ha0, mA, mA2, L0
        light_set (len x : ℤ) using hb0, mA, mB, mA2, mB2, L0
      all_goals
        light_call (sr2crCopy_meets (lim := lim) (P := P) (p := pCopy) (d := d + 1)
          (SRC := csr.L_VAL + aS) (DST := LV + off x) (n := len x)
          (μ := Function.update μ' (LO + x) (off x : ℤ)) hpc
          (by omega) (by omega) (by rcases hAp1 with h | h | h | h <;> omega) hsw)
          using L0, sr2crCopySteps with r μ2 ⟨rfl, hμ2⟩
        have hM : Sr2crLOut μ μ2 csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv) len off (x + 1) ∧
            (∀ y, (y < LO ∨ LO + (x + 1) ≤ y) → (y < LV ∨ LV + off (x + 1) ≤ y) → μ2 y = μ y) := by
          have h2o : ∀ y, (y < LV + off x ∨ LV + off x + len x ≤ y) →
              μ2 y = Function.update μ' (LO + x) (off x : ℤ) y := fun y hy => by
            rw [hμ2]; exact wrote_rest (by unfold Outside; omega)
          refine ⟨⟨fun x' hx' => ?_, fun x' hx' t ht => ?_⟩, fun y h1 h2 => ?_⟩
          · rw [h2o (LO + x') (by omega)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with h | h
            · rw [Function.update_of_ne (show LO + x' ≠ LO + x by omega)]; exact hi1 x' h
            · rw [h]; exact Function.update_self _ _ _
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with h | h
            · have hy1 := hoffS x'
              have hy2 : off (x' + 1) ≤ off x := sr2bOff_mono _ (by omega)
              rw [h2o (LV + (off x' + t)) (by omega),
                Function.update_of_ne (show LV + (off x' + t) ≠ LO + x by omega)]
              exact hi2 x' h t ht
            · rw [h] at ht ⊢
              have hpos : 0 < len x := by omega
              have hEq := haS' hpos
              have hdl := (hdisj (LO + x) (Or.inl ⟨by omega, by omega⟩)).2.2.2
              have e2 : μ2 (LV + off x + t) =
                  Function.update μ' (LO + x) (off x : ℤ) (csr.L_VAL + aS + t) := by
                rw [hμ2]; exact wrote_done ht
              rw [← Nat.add_assoc, e2,
                Function.update_of_ne (show csr.L_VAL + aS + t ≠ LO + x by omega),
                hkeep _ (fun h => by have := hdisj _ h; omega), hEq, Nat.add_assoc]
          · rw [h2o y (by omega), Function.update_of_ne (show y ≠ LO + x by omega)]
            exact hi3 y (by omega) (by omega)
        light_set ((off x + len x : ℕ) : ℤ) using L0, sr2crCopySteps
        light_set ((x + 1 : ℕ) : ℤ) using L0, sr2crCopySteps
        light_set ((j + 1 : ℕ) : ℤ) using L0, sr2crCopySteps
        light_if w1 w2 : (j + 1 = numJ) using L0, sr2crCopySteps
        · light_set (0 : ℤ) using L0, sr2crCopySteps
          light_set ((ρ + 1 : ℕ) : ℤ) using L0, sr2crCopySteps
          exact ⟨ρ + 1, 0, (aS : ℤ), (len x : ℤ), (rv ρ : ℤ), (lo ρ : ℤ), (hi ρ : ℤ),
            (hsel ρ : ℤ), 0, μ2, by simp [L0, setLocal, hS],
            by rw [hxe, Nat.add_mul, Nat.one_mul]; omega, fun _ => by omega, hM.1, hM.2⟩
        · light_skip
          exact ⟨ρ, j + 1, (aS : ℤ), (len x : ℤ), (rv ρ : ℤ), (lo ρ : ℤ), (hi ρ : ℤ),
            (hsel ρ : ℤ), 0, μ2, by simp [L0, setLocal, hS], by omega, fun _ => by omega,
            hM.1, hM.2⟩
    · intro σ hI
      obtain ⟨ρ, j, a, b, c, e, f, g, h, μ', rfl, hI⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0],
        ⟨ρ, j, a, b, c, e, f, g, h, μ', rfl, hI⟩⟩
  have hsum : ∑ x ∈ Finset.range tot, (3 + 1 + (280 + 20 * len x)) + 4 =
      284 * tot + 20 * off tot + 4 := by
    have : ∀ n, ∑ x ∈ Finset.range n, (3 + 1 + (280 + 20 * len x)) = 284 * n + 20 * off n := by
      intro n
      induction n with
      | zero => simp [hoff]
      | succ n ih => rw [Finset.sum_range_succ, ih, hoffS n]; ring
    rw [this]
  have hL : frame (L0 ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (tot : ℤ)]) =
      frame (setLocal (setLocal (setLocal (setLocal (setLocal L0 19 (tot : ℤ)) 9 0) 8 0) 10 0)
        11 0) := by
    simp [L0, setLocal]
  unfold sr2crSplitLSteps
  have htw : ((tot : ℕ) : ℤ) ≤ lim.word := by omega
  light_set (tot : ℤ) using L0, htot
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  rw [← hL]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨ρ, j, a, b, c, e, f, g, h, μ', rfl, -, -, ⟨hi1, hi2⟩, hi3⟩
  have hO := hOO
  light_store (LO + tot) (off tot : ℤ) using L0
  refine Ends.setTo (off tot : ℤ) ?_ (by light_side [L0]) (by rw [hsum]; simp only [Expr.cost]; omega)
  refine ⟨by simp [L0], ⟨fun x' h => ?_, fun x' h t ht => ?_⟩,
    Function.update_self _ _ _, fun y h1 h2 => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (show LO + x' ≠ LO + tot by omega)]; exact hi1 x' h
  · have hx1 := hoffS x'
    have hx3 : off (x' + 1) ≤ off tot := sr2bOff_mono _ (by omega)
    dsimp only
    rw [Function.update_of_ne (show LV + (off x' + t) ≠ LO + tot by omega)]
    exact hi2 x' h t ht
  · dsimp only
    rw [Function.update_of_ne (show y ≠ LO + tot by omega)]; exact hi3 y (by omega) h2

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
# Shared-rows 2.8532298, S1c: the split instance and its CSR (`ModSr2CapRecSplitCsr`)

The instance written by `sr2crSplitE` + `sr2crSplitL`: row `ρ` is source row `rv ρ`, with `E`
unchanged and `L(ρ, j) = L(rv ρ, j)` if `lo ρ ≤ j < hi ρ ∧ hs j = hsel ρ`, else `∅`. The new CSR
lives in the memory after both parts.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- Keep test, by row and name. -/
def Sr2crKeepRJ (lo hi hsel hs : ℕ → ℕ) (ρ j : ℕ) : Prop := lo ρ ≤ j ∧ j < hi ρ ∧ hs j = hsel ρ

instance (lo hi hsel hs : ℕ → ℕ) (ρ j : ℕ) : Decidable (Sr2crKeepRJ lo hi hsel hs ρ j) := by
  unfold Sr2crKeepRJ; infer_instance

theorem sr2cr_keep_flat {numJ : ℕ} {lo hi hsel hs : ℕ → ℕ} {ρ j : ℕ} (hj : j < numJ) :
    Sr2crLKeep numJ lo hi hsel hs (ρ * numJ + j) ↔ Sr2crKeepRJ lo hi hsel hs ρ j := by
  obtain ⟨h1, h2⟩ := sr2cr_divmod (ρ := ρ) hj
  simp only [Sr2crLKeep, Sr2crKeepRJ, h1, h2]

theorem sr2cr_src_flat {numJ : ℕ} {rv : ℕ → ℕ} {ρ j : ℕ} (hj : j < numJ) :
    sr2crLSrc numJ rv (ρ * numJ + j) = rv ρ * numJ + j := by
  obtain ⟨h1, h2⟩ := sr2cr_divmod (ρ := ρ) hj
  simp only [sr2crLSrc, h1, h2]

section
variable {numR numI numJ w : ℕ}

/-- The split instance. `capB'` bounds the new row masses. -/
def sr2crSplitInst (inst : SrListInst numR numI numJ w) (nRows : ℕ) (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nRows, rv ρ < numR) (capB' : ℕ)
    (hcapB : ∀ ρ : Fin nRows, ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ capB') :
    SrListInst nRows numI numJ w where
  T := inst.T
  E ρ i := inst.E ⟨rv ρ.val, hrv _ ρ.2⟩ i
  L ρ j := if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j else ∅
  capA := inst.capA
  capB := capB'
  hcapA ρ := inst.hcapA _
  hcapB ρ := le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by split_ifs <;> simp))
    (hcapB ρ)

end

section csr
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}

theorem sr2cr_eD_cast (z : ZMod (2 ^ w)) : (((z.val : ℤ)).toNat : ZMod (2 ^ w)) = z := by
  rw [Int.toNat_natCast, ZMod.natCast_zmod_val]


/-- A copied `E` entry of the split. -/
theorem sr2cr_split_e_at (csr : SrListCsr inst μ) {nRows EO EI ED : ℕ} {rv : ℕ → ℕ}
    (hrv : ∀ ρ < nRows, rv ρ < numR)
    (hE : Sr2crEOut μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv
      (sr2bOff (sr2crELen csr.eOff rv)) nRows)
    {ρ t : ℕ} (hρ : ρ < nRows) (ht : t < sr2crELen csr.eOff rv ρ) :
    csr.eOff (rv ρ) ≤ csr.eOff (rv ρ) + t ∧ csr.eOff (rv ρ) + t < csr.eOff (rv ρ + 1) ∧
    μ' (EI + (sr2bOff (sr2crELen csr.eOff rv) ρ + t)) =
      ((csr.eI (csr.eOff (rv ρ) + t)).val : ℤ) ∧
    μ' (ED + (sr2bOff (sr2crELen csr.eOff rv) ρ + t)) =
      ((csr.eD (csr.eOff (rv ρ) + t)).val : ℤ) := by
  have h1 := hrv ρ hρ
  have hm := sr2cr_eOff_mono csr (show rv ρ ≤ rv ρ + 1 by omega) (by omega)
  have hm2 := sr2cr_eOff_mono csr (show rv ρ + 1 ≤ numR by omega) le_rfl
  have ht' : csr.eOff (rv ρ) + t < csr.eOff (rv ρ + 1) := by unfold sr2crELen at ht; omega
  obtain ⟨hA, hB⟩ := hE.2 ρ hρ t ht
  obtain ⟨hC, hD⟩ := csr.he_mem (csr.eOff (rv ρ) + t) (by omega)
  exact ⟨by omega, ht', hA.trans hC, hB.trans hD⟩

/-- A copied `L` entry of the split. -/
theorem sr2cr_split_l_at (csr : SrListCsr inst μ) {nRows LO LV : ℕ} {rv lo hi hsel hs : ℕ → ℕ}
    (hrv : ∀ ρ < nRows, rv ρ < numR)
    (hL : Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
      (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ))
    {ρ j t : ℕ} (hρ : ρ < nRows) (hj : j < numJ)
    (ht : t < sr2crLLen csr.lOff numJ rv lo hi hsel hs (ρ * numJ + j)) :
    Sr2crKeepRJ lo hi hsel hs ρ j ∧
    sr2crLLen csr.lOff numJ rv lo hi hsel hs (ρ * numJ + j) =
      csr.lOff (rv ρ * numJ + j + 1) - csr.lOff (rv ρ * numJ + j) ∧
    csr.lOff (rv ρ * numJ + j) ≤ csr.lOff (rv ρ * numJ + j + 1) ∧
    μ' (LV + (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (ρ * numJ + j) + t)) =
      μ (csr.L_VAL + (csr.lOff (rv ρ * numJ + j) + t)) := by
  have hx : ρ * numJ + j < nRows * numJ := sr2cr_lt_mul hρ hj
  have hsl : rv ρ * numJ + j < numR * numJ := sr2cr_lt_mul (hrv ρ hρ) hj
  have hm := sr2cr_lOff_mono csr (show rv ρ * numJ + j ≤ rv ρ * numJ + j + 1 by omega)
    (by omega)
  have hk : Sr2crKeepRJ lo hi hsel hs ρ j := by
    by_contra hk
    have : sr2crLLen csr.lOff numJ rv lo hi hsel hs (ρ * numJ + j) = 0 := by
      unfold sr2crLLen; rw [if_neg (by rwa [sr2cr_keep_flat hj])]
    omega
  have hlen : sr2crLLen csr.lOff numJ rv lo hi hsel hs (ρ * numJ + j) =
      csr.lOff (rv ρ * numJ + j + 1) - csr.lOff (rv ρ * numJ + j) := by
    unfold sr2crLLen; rw [if_pos (by rwa [sr2cr_keep_flat hj]), sr2cr_src_flat hj]
  refine ⟨hk, hlen, hm, ?_⟩
  have := hL.2 _ hx t ht
  rwa [sr2cr_src_flat hj] at this

theorem sr2cr_split_l_zero (csr : SrListCsr inst μ) {rv lo hi hsel hs : ℕ → ℕ} {ρ j : ℕ}
    (hj : j < numJ) (hk : ¬ Sr2crKeepRJ lo hi hsel hs ρ j) :
    sr2crLLen csr.lOff numJ rv lo hi hsel hs (ρ * numJ + j) = 0 := by
  unfold sr2crLLen; rw [if_neg (by rwa [sr2cr_keep_flat hj])]

/-- The CSR of the split instance, in the memory after the two parts. -/
noncomputable def sr2crSplitCsr (csr : SrListCsr inst μ) {nRows : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nRows, rv ρ < numR) (capB' : ℕ)
    (hcapB : ∀ ρ : Fin nRows, ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ capB')
    (EO EI ED LO LV : ℕ)
    (hT : ∀ (i : Fin numI) (j : Fin numJ),
      μ' (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hE : Sr2crEOut μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv
      (sr2bOff (sr2crELen csr.eOff rv)) nRows)
    (hEend : μ' (EO + nRows) = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ))
    (hL : Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
      (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ))
    (hLend : μ' (LO + nRows * numJ) =
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) : ℤ)) :
    SrListCsr (sr2crSplitInst inst nRows rv lo hi hsel hs hrv capB' hcapB) μ' where
  T_TAB := csr.T_TAB
  E_OFF := EO
  E_I := EI
  E_D := ED
  L_OFF := LO
  L_VAL := LV
  eOff := sr2bOff (sr2crELen csr.eOff rv)
  eI p := ⟨(μ' (EI + p)).toNat % numI, Nat.mod_lt _ (csr.eI 0).pos⟩
  eD p := ((μ' (ED + p)).toNat : ZMod (2 ^ w))
  lOff := sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
  hT := hT
  heOff_zero := sr2bOff_zero _
  heOff_mono := fun v _ => sr2bOff_mono _ (Nat.le_succ v)
  heOff_mem := by
    intro v hv
    rcases Nat.lt_or_ge v nRows with h | h
    · exact hE.1 v h
    · rw [show v = nRows by omega]; exact hEend
  he_mem := by
    intro p hp
    obtain ⟨r, hr, h1, h2⟩ := sr2bOff_row _ nRows p hp
    rw [sr2bOff_succ] at h2
    obtain ⟨-, -, hA, hB⟩ := sr2cr_split_e_at csr hrv hE hr
      (t := p - sr2bOff (sr2crELen csr.eOff rv) r) (by omega)
    rw [show sr2bOff (sr2crELen csr.eOff rv) r + (p - sr2bOff (sr2crELen csr.eOff rv) r) = p
      by omega] at hA hB
    refine ⟨?_, ?_⟩
    · rw [hA]; simp [Nat.mod_eq_of_lt (csr.eI _).2]
    · rw [hB, sr2cr_eD_cast]
  he_sound := by
    intro v p h1 h2
    rw [sr2bOff_succ] at h2
    obtain ⟨hq1, hq2, hA, hB⟩ := sr2cr_split_e_at csr hrv hE v.2
      (t := p - sr2bOff (sr2crELen csr.eOff rv) v.val) (by omega)
    rw [show sr2bOff (sr2crELen csr.eOff rv) v.val +
      (p - sr2bOff (sr2crELen csr.eOff rv) v.val) = p by omega] at hA hB
    have hs := csr.he_sound ⟨rv v.val, hrv _ v.2⟩ _ hq1 hq2
    have e1 : (⟨(μ' (EI + p)).toNat % numI, Nat.mod_lt _ (csr.eI 0).pos⟩ : Fin numI) =
        csr.eI (csr.eOff (rv v.val) + (p - sr2bOff (sr2crELen csr.eOff rv) v.val)) := by
      ext; rw [hA]; simp [Nat.mod_eq_of_lt (csr.eI _).2]
    have e2 : ((μ' (ED + p)).toNat : ZMod (2 ^ w)) =
        csr.eD (csr.eOff (rv v.val) + (p - sr2bOff (sr2crELen csr.eOff rv) v.val)) := by
      rw [hB, sr2cr_eD_cast]
    show ((μ' (ED + p)).toNat : ZMod (2 ^ w)) ∈
      inst.E ⟨rv v.val, hrv _ v.2⟩ ⟨(μ' (EI + p)).toNat % numI, Nat.mod_lt _ (csr.eI 0).pos⟩
    rw [e1, e2]; exact hs
  he_nodup := by
    intro v p₁ p₂ h1 h2 h3 h4 hi hd
    rw [sr2bOff_succ] at h2 h4
    obtain ⟨hq1, hq2, hA1, hB1⟩ := sr2cr_split_e_at csr hrv hE v.2
      (t := p₁ - sr2bOff (sr2crELen csr.eOff rv) v.val) (by omega)
    obtain ⟨hq3, hq4, hA2, hB2⟩ := sr2cr_split_e_at csr hrv hE v.2
      (t := p₂ - sr2bOff (sr2crELen csr.eOff rv) v.val) (by omega)
    rw [show sr2bOff (sr2crELen csr.eOff rv) v.val +
      (p₁ - sr2bOff (sr2crELen csr.eOff rv) v.val) = p₁ by omega] at hA1 hB1
    rw [show sr2bOff (sr2crELen csr.eOff rv) v.val +
      (p₂ - sr2bOff (sr2crELen csr.eOff rv) v.val) = p₂ by omega] at hA2 hB2
    have hi' := congrArg Fin.val hi
    simp only [hA1, hA2, Int.toNat_natCast, Nat.mod_eq_of_lt (csr.eI _).2] at hi'
    rw [hB1, hB2, sr2cr_eD_cast, sr2cr_eD_cast] at hd
    have := csr.he_nodup ⟨rv v.val, hrv _ v.2⟩ _ _ hq1 hq2 hq3 hq4 (Fin.ext hi') hd
    omega
  he_complete := by
    intro v i d hd
    obtain ⟨q, hq1, hq2, hqi, hqd⟩ := csr.he_complete ⟨rv v.val, hrv _ v.2⟩ i d hd
    dsimp only at hq1 hq2
    have hlenq : q - csr.eOff (rv v.val) < sr2crELen csr.eOff rv v.val := by
      unfold sr2crELen; omega
    obtain ⟨-, -, hA, hB⟩ := sr2cr_split_e_at csr hrv hE v.2 hlenq
    rw [show csr.eOff (rv v.val) + (q - csr.eOff (rv v.val)) = q by omega] at hA hB
    refine ⟨sr2bOff (sr2crELen csr.eOff rv) v.val + (q - csr.eOff (rv v.val)), by omega,
      by rw [sr2bOff_succ]; omega, ?_, ?_⟩
    · ext; rw [hA, hqi]; simp [Nat.mod_eq_of_lt i.2]
    · rw [hB, sr2cr_eD_cast, hqd]
  hlOff_zero := sr2bOff_zero _
  hlOff_mono := fun idx _ => sr2bOff_mono _ (Nat.le_succ idx)
  hlOff_mem := by
    intro idx hidx
    rcases Nat.lt_or_ge idx (nRows * numJ) with h | h
    · exact hL.1 idx h
    · rw [show idx = nRows * numJ by omega]; exact hLend
  hl_len := by
    intro v j
    rw [sr2bOff_succ, Nat.add_sub_cancel_left]
    by_cases hk : Sr2crKeepRJ lo hi hsel hs v.val j.val
    · unfold sr2crLLen
      rw [if_pos (by rwa [sr2cr_keep_flat j.2]), sr2cr_src_flat j.2]
      exact csr.hl_len ⟨rv v.val, hrv _ v.2⟩ j
    · rw [sr2cr_split_l_zero csr j.2 hk]; exact Nat.zero_le _
  hl_sorted := by
    intro v j p₁ p₂ h1 h12 h2
    rw [sr2bOff_succ] at h2
    have hpos : 0 < sr2crLLen csr.lOff numJ rv lo hi hsel hs (v.val * numJ + j.val) := by omega
    obtain ⟨-, hlen, hm, hA1⟩ := sr2cr_split_l_at csr hrv hL v.2 j.2
      (t := p₁ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val))
      (by omega)
    obtain ⟨-, -, -, hA2⟩ := sr2cr_split_l_at csr hrv hL v.2 j.2
      (t := p₂ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val))
      (by omega)
    rw [show sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val) +
      (p₁ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)) = p₁
      by omega] at hA1
    rw [show sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val) +
      (p₂ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)) = p₂
      by omega] at hA2
    rw [hA1, hA2]
    exact csr.hl_sorted ⟨rv v.val, hrv _ v.2⟩ j
      (csr.lOff (rv v.val * numJ + j.val) +
        (p₁ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)))
      (csr.lOff (rv v.val * numJ + j.val) +
        (p₂ - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)))
      (by dsimp only; omega) (by omega) (by dsimp only; omega)
  hl_mem_iff := by
    intro v j l
    show l ∈ (if Sr2crKeepRJ lo hi hsel hs v.val j.val then
      inst.L ⟨rv v.val, hrv _ v.2⟩ j else ∅) ↔ _
    by_cases hk : Sr2crKeepRJ lo hi hsel hs v.val j.val
    · rw [if_pos hk, csr.hl_mem_iff]
      have hlen : sr2crLLen csr.lOff numJ rv lo hi hsel hs (v.val * numJ + j.val) =
          csr.lOff (rv v.val * numJ + j.val + 1) - csr.lOff (rv v.val * numJ + j.val) := by
        unfold sr2crLLen; rw [if_pos (by rwa [sr2cr_keep_flat j.2]), sr2cr_src_flat j.2]
      have hm := sr2cr_lOff_mono csr
        (show rv v.val * numJ + j.val ≤ rv v.val * numJ + j.val + 1 by omega)
        (by have := sr2cr_lt_mul (hrv _ v.2) j.2; omega)
      constructor
      · rintro ⟨q, hq1, hq2, hqv⟩
        dsimp only at hq1 hq2
        obtain ⟨-, -, -, hA⟩ := sr2cr_split_l_at csr hrv hL v.2 j.2
          (t := q - csr.lOff (rv v.val * numJ + j.val)) (by omega)
        rw [show csr.lOff (rv v.val * numJ + j.val) + (q - csr.lOff (rv v.val * numJ + j.val))
          = q by omega] at hA
        refine ⟨_, Nat.le_add_right _ _, by rw [sr2bOff_succ]; omega, hA.trans hqv⟩
      · rintro ⟨p, hp1, hp2, hpv⟩
        rw [sr2bOff_succ] at hp2
        obtain ⟨-, -, -, hA⟩ := sr2cr_split_l_at csr hrv hL v.2 j.2
          (t := p - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val))
          (by omega)
        rw [show sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val) +
          (p - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)) = p
          by omega] at hA
        exact ⟨csr.lOff (rv v.val * numJ + j.val) +
          (p - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (v.val * numJ + j.val)),
          Nat.le_add_right _ _, by dsimp only; omega, hA.symm.trans hpv⟩
    · rw [if_neg hk]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro p hp1 hp2
      rw [sr2bOff_succ, sr2cr_split_l_zero csr j.2 hk] at hp2
      omega

end csr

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
# Shared-rows 2.8532298, S1c step 2: the math of the tally wrapper (`ModSr2CapRecTallyMath`)

A call of the recovery loop's tally has an admissible pool map `p` with `nP = 2^t` values. The
Sr2 tally has `Mx = 2^m` pools. The wrapper uses
* the virtual pool `π j = p j mod 2^m + 2^t·((j / 2^t) mod 2^(m−t))` (`sr2ctPi`), and
* the virtual group `hs j = p j / 2^m` (`sr2ctHs`, `< 2^(t−m)`),
so that `hs j · 2^m + π j mod 2^t = p j` (`sr2ctPi_recon`) and `(π j, j / 2^m)` determines `j`
(`sr2ctPi_tri`). Split records `(rv, lo, hi, hsel)` partition each `(v, j)`, and a scatter of the
virtual buckets back to the original reads gives the original buckets (`sr2ct_scatter_math`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Virtual pools -/

/-- The virtual pool of name `j`. -/
def sr2ctPi (t m : ℕ) (p : ℕ → ℕ) (j : ℕ) : ℕ := p j % 2 ^ m + 2 ^ t * (j / 2 ^ t % 2 ^ (m - t))

/-- The virtual group of name `j`. -/
def sr2ctHs (m : ℕ) (p : ℕ → ℕ) (j : ℕ) : ℕ := p j / 2 ^ m

theorem sr2ct_pow_mul_sub {t m : ℕ} (h : t ≤ m) : 2 ^ t * 2 ^ (m - t) = 2 ^ m := by
  rw [← pow_add, Nat.add_sub_cancel' h]

theorem sr2ctPi_lt {t m : ℕ} {p : ℕ → ℕ} {j : ℕ} (hp : p j < 2 ^ t) : sr2ctPi t m p j < 2 ^ m := by
  unfold sr2ctPi
  rcases le_or_gt t m with h | h
  · have e := sr2ct_pow_mul_sub h
    have h1 : p j % 2 ^ m = p j :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) h))
    have h2 : j / 2 ^ t % 2 ^ (m - t) < 2 ^ (m - t) := Nat.mod_lt _ (by positivity)
    rw [h1]
    calc p j + 2 ^ t * (j / 2 ^ t % 2 ^ (m - t)) < 2 ^ t + 2 ^ t * (j / 2 ^ t % 2 ^ (m - t)) := by
          omega
      _ = 2 ^ t * (j / 2 ^ t % 2 ^ (m - t) + 1) := by ring
      _ ≤ 2 ^ t * 2 ^ (m - t) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ m := e
  · rw [show m - t = 0 by omega, pow_zero, Nat.mod_one, mul_zero, add_zero]
    exact Nat.mod_lt _ (by positivity)

theorem sr2ctHs_lt {t m : ℕ} {p : ℕ → ℕ} {j : ℕ} (hp : p j < 2 ^ t) :
    sr2ctHs m p j < 2 ^ (t - m) := by
  unfold sr2ctHs
  rcases le_or_gt t m with h | h
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) h))]
    positivity
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel h.le]; exact hp

/-- **Reconstruction**: `hs j · 2^m + π j mod 2^t = p j`. -/
theorem sr2ctPi_recon {t m : ℕ} {p : ℕ → ℕ} {j : ℕ} (hp : p j < 2 ^ t) :
    sr2ctHs m p j * 2 ^ m + sr2ctPi t m p j % 2 ^ t = p j := by
  unfold sr2ctHs sr2ctPi
  rcases le_or_gt t m with h | h
  · have hlt : p j < 2 ^ m := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hp]
  · rw [show m - t = 0 by omega, pow_zero, Nat.mod_one, mul_zero, add_zero]
    have : p j % 2 ^ m < 2 ^ t :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h.le)
    rw [Nat.mod_eq_of_lt this, Nat.div_add_mod']

/-- **Triangularity**: `(π j, j / 2^m)` determines `j` for an admissible `p`. -/
theorem sr2ctPi_tri {n t m : ℕ} {p : ℕ → ℕ} (hadm : Sr2crAdmT n t p) (hp : ∀ u < n, p u < 2 ^ t)
    {j j' : ℕ} (hj : j < n) (hj' : j' < n) (hπ : sr2ctPi t m p j = sr2ctPi t m p j')
    (hd : j / 2 ^ m = j' / 2 ^ m) : j = j' := by
  unfold sr2ctPi at hπ
  rcases le_or_gt t m with h | h
  · have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
    have e1 : p j % 2 ^ m = p j := Nat.mod_eq_of_lt (lt_of_lt_of_le (hp j hj) hle)
    have e2 : p j' % 2 ^ m = p j' := Nat.mod_eq_of_lt (lt_of_lt_of_le (hp j' hj') hle)
    rw [e1, e2] at hπ
    have hpos : 0 < 2 ^ t := by positivity
    have hm1 := congrArg (· % 2 ^ t) hπ
    have hd1 := congrArg (· / 2 ^ t) hπ
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp j hj),
      Nat.mod_eq_of_lt (hp j' hj')] at hm1
    simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hp j hj),
      Nat.div_eq_of_lt (hp j' hj'), zero_add] at hd1
    have hq : ∀ x, x / 2 ^ t = x / 2 ^ m * 2 ^ (m - t) + x / 2 ^ t % 2 ^ (m - t) := fun x => by
      rw [← sr2ct_pow_mul_sub h, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']
    have hdt : j / 2 ^ t = j' / 2 ^ t := by rw [hq j, hq j', hd, hd1]
    exact hadm t le_rfl j hj j' hj' (by rw [hm1]) hdt
  · simp only [show m - t = 0 by omega, pow_zero, Nat.mod_one, mul_zero, add_zero] at hπ
    exact hadm m h.le j hj j' hj' hπ hd

/-! ## 2. Sums over concatenations -/

theorem sr2ct_sum_off {M : Type*} [AddCommMonoid M] (len : ℕ → ℕ) (G : ℕ → M) :
    ∀ n, ∑ x ∈ range (sr2bOff len n), G x =
      ∑ ρ ∈ range n, ∑ t ∈ range (len ρ), G (sr2bOff len ρ + t)
  | 0 => by simp
  | n + 1 => by
    rw [sr2bOff_succ, Finset.sum_range_add, sr2ct_sum_off len G n, Finset.sum_range_succ]

theorem sr2ct_sum_mul {M : Type*} [AddCommMonoid M] (G : ℕ → M) (Mx : ℕ) :
    ∀ P, ∑ x ∈ range (P * Mx), G x = ∑ p ∈ range P, ∑ b ∈ range Mx, G (p * Mx + b)
  | 0 => by simp
  | P + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sr2ct_sum_mul G Mx P, Finset.sum_range_succ]

/-! ## 3. The scatter identity -/

section scatter
variable {numR numI numJ w : ℕ}

/-- Row `u` of `L`, empty out of range. -/
def sr2ctLm (inst : SrListInst numR numI numJ w) (u : ℕ) (j : Fin numJ) : Finset (ZMod (2 ^ w)) :=
  if h : u < numR then inst.L ⟨u, h⟩ j else ∅

/-- A read `q` of row `u` has a solution at `j`. -/
def Sr2ctSol {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ) (u q : ℕ)
    (j : Fin numJ) : Prop :=
  inst.T (csr.eI q) j - csr.eD q ∈ sr2ctLm inst u j

instance {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ) (u q : ℕ)
    (j : Fin numJ) : Decidable (Sr2ctSol csr u q j) := by
  unfold Sr2ctSol; infer_instance

/-- Collapse of the read sum of one record. -/
theorem sr2ct_t_collapse {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ)
    {u v r : ℕ} (hu : u < numR) (hv : v < numR) (hr1 : csr.eOff v ≤ r) (hr2 : r < csr.eOff (v + 1))
    (G : ℕ → ℕ) :
    ∑ t ∈ range (csr.eOff (u + 1) - csr.eOff u), (if csr.eOff u + t = r then G t else 0) =
      if u = v then G (r - csr.eOff v) else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, Finset.sum_eq_single (r - csr.eOff u)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hn; simp only [Finset.mem_range] at hn; omega
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_range] at ht
    rw [if_neg]
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · have := sr2cr_eOff_mono csr (show u + 1 ≤ v by omega) hv.le; omega
    · have := sr2cr_eOff_mono csr (show v + 1 ≤ u by omega) hu.le; omega

/-- **The scatter identity.** The weighted virtual counts of all copies of read `r` (row `v`),
scattered to pool `hsel·Mx + b mod nP`, give the weighted count of the solutions of `r` in pool
`a` of `p`. -/
theorem sr2ct_scatter_math {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ) {nR' : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nR', rv ρ < numR)
    (hpart : ∀ v < numR, ∀ j < numJ,
      ((range nR').filter fun ρ => rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j).card = 1)
    {Mx nP : ℕ} (πv pv : Fin numJ → ℕ) (hπ : ∀ j, πv j < Mx)
    (hrec : ∀ j : Fin numJ, hs j * Mx + πv j % nP = pv j)
    (f : Fin numJ → ℕ) {v r : ℕ} (hv : v < numR) (hr1 : csr.eOff v ≤ r) (hr2 : r < csr.eOff (v + 1))
    (a : ℕ) :
    ∑ ρ ∈ range nR', ∑ t ∈ range (csr.eOff (rv ρ + 1) - csr.eOff (rv ρ)), ∑ b ∈ range Mx,
      (if csr.eOff (rv ρ) + t = r ∧ hsel ρ * Mx + b % nP = a then
        ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then f j else 0) else 0) =
    ∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then f j else 0) := by
  -- collapse `t`
  have h1 : ∀ ρ ∈ range nR', ∑ t ∈ range (csr.eOff (rv ρ + 1) - csr.eOff (rv ρ)), ∑ b ∈ range Mx,
      (if csr.eOff (rv ρ) + t = r ∧ hsel ρ * Mx + b % nP = a then
        ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then f j else 0) else 0) =
      if rv ρ = v then ∑ b ∈ range Mx, (if hsel ρ * Mx + b % nP = a then
        ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr v r j then f j else 0) else 0) else 0 := by
    intro ρ hρ
    simp only [Finset.mem_range] at hρ
    have hrw : ∀ t, (∑ b ∈ range Mx,
        (if csr.eOff (rv ρ) + t = r ∧ hsel ρ * Mx + b % nP = a then
          ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
            Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then f j else 0) else 0)) =
        if csr.eOff (rv ρ) + t = r then ∑ b ∈ range Mx, (if hsel ρ * Mx + b % nP = a then
          ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
            Sr2ctSol csr (rv ρ) r j then f j else 0) else 0) else 0 := by
      intro t
      by_cases ht : csr.eOff (rv ρ) + t = r
      · rw [if_pos ht]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [ht]; by_cases hb : hsel ρ * Mx + b % nP = a
        · rw [if_pos ⟨rfl, hb⟩, if_pos hb]
        · rw [if_neg (fun h => hb h.2), if_neg hb]
      · rw [if_neg ht]; exact Finset.sum_eq_zero fun b _ => if_neg (fun h => ht h.1)
    rw [Finset.sum_congr rfl fun t _ => hrw t,
      sr2ct_t_collapse csr (hrv ρ hρ) hv hr1 hr2
        (fun _ => ∑ b ∈ range Mx, (if hsel ρ * Mx + b % nP = a then
          ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
            Sr2ctSol csr (rv ρ) r j then f j else 0) else 0))]
    by_cases hrv' : rv ρ = v
    · rw [if_pos hrv', if_pos hrv', hrv']
    · rw [if_neg hrv', if_neg hrv']
  rw [Finset.sum_congr rfl h1]
  -- bring `j` outside
  have h2 : ∀ ρ, (if rv ρ = v then ∑ b ∈ range Mx, (if hsel ρ * Mx + b % nP = a then
        ∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr v r j then f j else 0) else 0) else 0) =
      ∑ j : Fin numJ, ∑ b ∈ range Mx, (if rv ρ = v ∧ hsel ρ * Mx + b % nP = a ∧ πv j = b ∧
        Sr2crKeepRJ lo hi hsel hs ρ j ∧ Sr2ctSol csr v r j then f j else 0) := by
    intro ρ
    rw [Finset.sum_comm]
    by_cases hrv' : rv ρ = v
    · rw [if_pos hrv']; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : hsel ρ * Mx + b % nP = a
      · rw [if_pos hb]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧ Sr2ctSol csr v r j
        · rw [if_pos hc, if_pos ⟨hrv', hb, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2.2)]
      · rw [if_neg hb]; exact (Finset.sum_eq_zero fun j _ => if_neg (fun h => hb h.2.1)).symm
    · rw [if_neg hrv']
      exact (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ =>
        if_neg (fun h => hrv' h.1)).symm
  rw [Finset.sum_congr rfl fun ρ _ => h2 ρ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- per name
  have h3 : ∀ ρ, ∑ b ∈ range Mx, (if rv ρ = v ∧ hsel ρ * Mx + b % nP = a ∧ πv j = b ∧
        Sr2crKeepRJ lo hi hsel hs ρ j ∧ Sr2ctSol csr v r j then f j else 0) =
      if (rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j) ∧ (Sr2ctSol csr v r j ∧ pv j = a) then f j
        else 0 := by
    intro ρ
    rw [Finset.sum_eq_single (πv j)]
    · by_cases hk : rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j
      · have hsl : hsel ρ = hs j := hk.2.2.2.symm
        have hre := hrec j
        rw [hsl, hre]
        by_cases hc : Sr2ctSol csr v r j ∧ pv j = a
        · rw [if_pos ⟨hk.1, hc.2, rfl, hk.2, hc.1⟩, if_pos ⟨hk, hc⟩]
        · rw [if_neg (fun h => hc ⟨h.2.2.2.2, h.2.1⟩), if_neg (fun h => hc h.2)]
      · rw [if_neg (fun h => hk ⟨h.1, h.2.2.2.1⟩), if_neg (fun h => hk h.1)]
    · intro b _ hb; exact if_neg (fun h => hb h.2.2.1.symm)
    · intro hn; exact absurd (Finset.mem_range.mpr (hπ j)) hn
  rw [Finset.sum_congr rfl fun ρ _ => h3 ρ]
  by_cases hc : Sr2ctSol csr v r j ∧ pv j = a
  · rw [if_pos hc]
    simp only [hc, and_true]
    rw [← Finset.sum_filter, Finset.sum_const, hpart v hv j j.isLt, one_smul]
  · rw [if_neg hc]; exact Finset.sum_eq_zero fun ρ _ => if_neg (fun h => hc h.2)

end scatter

/-! ## 4. Sizes of the split instance -/

section sizes
variable {numR numI numJ w : ℕ}

theorem sr2ct_off_le (f : ℕ → ℕ) {c : ℕ} : ∀ n, (∀ ρ < n, f ρ ≤ c) → sr2bOff f n ≤ n * c
  | 0, _ => by simp
  | n + 1, h => by
    rw [sr2bOff_succ, Nat.succ_mul]
    have := sr2ct_off_le f n (fun ρ hρ => h ρ (by omega))
    have := h n (by omega)
    omega

theorem sr2ct_tele {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ) :
    ∀ n ≤ numR * numJ, ∑ y ∈ range n, (csr.lOff (y + 1) - csr.lOff y) = csr.lOff n
  | 0, _ => by simp [csr.hlOff_zero]
  | n + 1, h => by
    rw [Finset.sum_range_succ, sr2ct_tele csr n (by omega)]
    have := csr.hlOff_mono n (by omega)
    omega

/-- The split `L` part has the size of the source `L` part. -/
theorem sr2ct_L_total {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ)
    {nR' : ℕ} (rv lo hi hsel hs : ℕ → ℕ) (hrv : ∀ ρ < nR', rv ρ < numR)
    (hpart : ∀ v < numR, ∀ j < numJ,
      ((range nR').filter fun ρ => rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j).card = 1) :
    sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nR' * numJ) = csr.lOff (numR * numJ) := by
  set g : ℕ → ℕ := fun y => csr.lOff (y + 1) - csr.lOff y with hg
  have h1 : sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nR' * numJ) =
      ∑ ρ ∈ range nR', ∑ j ∈ range numJ,
        (if Sr2crKeepRJ lo hi hsel hs ρ j then g (rv ρ * numJ + j) else 0) := by
    unfold sr2bOff
    rw [sr2ct_sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold sr2crLLen
    by_cases hk : Sr2crKeepRJ lo hi hsel hs ρ j
    · rw [if_pos ((sr2cr_keep_flat hj').mpr hk), if_pos hk, sr2cr_src_flat hj']
    · rw [if_neg (fun h => hk ((sr2cr_keep_flat hj').mp h)), if_neg hk]
  have h2 : ∀ ρ ∈ range nR', ∑ j ∈ range numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ j then g (rv ρ * numJ + j) else 0) =
      ∑ v ∈ range numR, ∑ j ∈ range numJ,
        (if rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j then g (v * numJ + j) else 0) := by
    intro ρ hρ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (rv ρ)]
    · by_cases hk : Sr2crKeepRJ lo hi hsel hs ρ j
      · rw [if_pos hk, if_pos ⟨rfl, hk⟩]
      · rw [if_neg hk, if_neg (fun h => hk h.2)]
    · intro b _ hb; exact if_neg (fun h => hb h.1.symm)
    · intro hn; exact absurd (Finset.mem_range.mpr (hrv ρ (Finset.mem_range.mp hρ))) hn
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have h3 : ∀ v ∈ range numR, ∑ ρ ∈ range nR', ∑ j ∈ range numJ,
      (if rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j then g (v * numJ + j) else 0) =
      ∑ j ∈ range numJ, g (v * numJ + j) := by
    intro v hv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter, Finset.sum_const,
      hpart v (Finset.mem_range.mp hv) j (Finset.mem_range.mp hj), one_smul]
  rw [Finset.sum_congr rfl h3, ← sr2ct_sum_mul g numJ numR]
  exact sr2ct_tele csr _ le_rfl

/-- A list has at most its CSR length many keys. -/
theorem sr2ct_card_le {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ)
    (v : Fin numR) (j : Fin numJ) :
    (inst.L v j).card ≤ csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val) := by
  have hsub : inst.L v j ⊆ (Finset.Ico (csr.lOff (v.val * numJ + j.val))
      (csr.lOff (v.val * numJ + j.val + 1))).image
        (fun p => (((μ (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w))) := by
    intro l hl
    obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff v j l).mp hl
    refine Finset.mem_image.mpr ⟨p, Finset.mem_Ico.mpr ⟨h1, h2⟩, ?_⟩
    simp only [h3]; exact sr2cr_eD_cast l
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  simp

end sizes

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
# Shared-rows 2.8532298, S1c: greedy mass chunks (`ModSr2CapRecChunk`)

The pure planner for one source row. Names `j < n` have masses `m j ≤ C0`. The greedy pass cuts
before `j` when `cur + m j > C0`. The result is a list of consecutive intervals covering
`[0, n)`, each of mass ≤ C0, with `(#chunks − 1)·C0 ≤ 2·mass`.
-/

namespace APSPResearch.Modular.SharedRows

/-- State after the first `j` names: `(lo, cur, cuts)`. -/
def sr2crChSt (m : ℕ → ℕ) (C0 : ℕ) : ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | 0 => (0, 0, [])
  | j + 1 =>
    let s := sr2crChSt m C0 j
    if C0 < s.2.1 + m j then (j, m j, s.2.2 ++ [(s.1, j)]) else (s.1, s.2.1 + m j, s.2.2)

/-- The chunks of a row with `n` names. -/
def sr2crChunks (m : ℕ → ℕ) (C0 n : ℕ) : List (ℕ × ℕ) :=
  (sr2crChSt m C0 n).2.2 ++ [((sr2crChSt m C0 n).1, n)]

/-- Invariant of the greedy pass. -/
theorem sr2crChSt_inv (m : ℕ → ℕ) (C0 : ℕ) (hm : ∀ j, m j ≤ C0) (j : ℕ) :
    (sr2crChSt m C0 j).1 ≤ j ∧
    (sr2crChSt m C0 j).2.1 + sr2bOff m (sr2crChSt m C0 j).1 = sr2bOff m j ∧
    (sr2crChSt m C0 j).2.1 ≤ C0 ∧
    ((sr2crChSt m C0 j).2.2.map Prod.fst ++ [(sr2crChSt m C0 j).1] =
      0 :: (sr2crChSt m C0 j).2.2.map Prod.snd) ∧
    (∀ c ∈ (sr2crChSt m C0 j).2.2, c.1 ≤ c.2 ∧ sr2bOff m c.2 - sr2bOff m c.1 ≤ C0 ∧
      sr2bOff m c.1 ≤ sr2bOff m c.2) ∧
    (sr2crChSt m C0 j).2.2.length * C0 + (sr2crChSt m C0 j).2.1 ≤ 2 * sr2bOff m j := by
  induction j with
  | zero => simp [sr2crChSt]
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have hS := sr2bOff_succ m j
    have hmo := sr2bOff_mono m h1
    have hmj := hm j
    simp only [sr2crChSt]
    split_ifs with hc
    · dsimp only
      refine ⟨by omega, by omega, hmj, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [h4]
        simp
      · intro c hcm
        rcases List.mem_append.mp hcm with h | h
        · exact h5 c h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨h1, by dsimp only; omega, hmo⟩
      · rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega
    · dsimp only
      refine ⟨by omega, by omega, by omega, h4, h5, by omega⟩

/-- Properties of the chunks of a row. -/
theorem sr2crChunks_spec (m : ℕ → ℕ) (C0 n : ℕ) (hm : ∀ j, m j ≤ C0) :
    ((sr2crChunks m C0 n).map Prod.fst ++ [n] = 0 :: (sr2crChunks m C0 n).map Prod.snd) ∧
    (∀ c ∈ sr2crChunks m C0 n, c.1 ≤ c.2 ∧ sr2bOff m c.2 - sr2bOff m c.1 ≤ C0) ∧
    ((sr2crChunks m C0 n).length - 1) * C0 ≤ 2 * sr2bOff m n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2crChSt_inv m C0 hm n
  refine ⟨?_, ?_, ?_⟩
  · simp only [sr2crChunks, List.map_append, List.map_cons, List.map_nil]
    rw [h4]
    simp
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ⟨(h5 c h).1, (h5 c h).2.1⟩
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨h1, by dsimp only; omega⟩
  · simp only [sr2crChunks, List.length_append, List.length_singleton, Nat.add_sub_cancel]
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
# Shared-rows 2.8532298, S1c: the chunk planner (`ModSr2CapRecPlan`)

Virtual rows `y = v·H + h` (`v < numR`, `h < H`). The mass of name `j` in virtual row `(v, h)` is
the `L`-length of `(v, j)` if `hs j = h`, else `0`. Each virtual row is cut greedily into chunks of
mass `≤ C0` (`sr2crChunks`). The records `(v, lo, hi, h)` of all virtual rows, in the order of `y`,
are `sr2crRecs`; they are the split records of `ModSr2CapRecSplit` (`rv, lo, hi, hsel`).
With `H = 1`, `hs ≡ 0` this is plain mass chunking.

This file: the math (each `(v, h, j)` with `hs j = h` lies in exactly one record; record masses;
the number of records).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. One row: the cover is a partition -/

/-- The generalized cover of a row starting at `a`. -/
theorem sr2cr_cover_bounds : ∀ (l : List (ℕ × ℕ)) (a n : ℕ),
    l.map Prod.fst ++ [n] = a :: l.map Prod.snd → (∀ c ∈ l, c.1 ≤ c.2) →
    a ≤ n ∧ (∀ c ∈ l, a ≤ c.1 ∧ c.2 ≤ n) ∧ l.Pairwise (fun c c' => c.2 ≤ c'.1) ∧
      ∀ j, a ≤ j → j < n → ∃ c ∈ l, c.1 ≤ j ∧ j < c.2
  | [], a, n, h, _ => by
    simp at h
    subst h
    refine ⟨le_rfl, by simp, List.Pairwise.nil, fun j h1 h2 => absurd h2 (by omega)⟩
  | c :: l, a, n, h, hle => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hca, h⟩ := h
    have ih := sr2cr_cover_bounds l c.2 n h (fun c' hc' => hle c' (List.mem_cons_of_mem _ hc'))
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hc := hle c (List.mem_cons_self ..)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with h' | h'
      · subst h'; omega
      · have := i2 c' h'; have := hle c' (List.mem_cons_of_mem _ h'); omega
    · refine List.Pairwise.cons (fun c' hc' => (i2 c' hc').1) i3
    · intro j hj1 hj2
      by_cases hjc : j < c.2
      · exact ⟨c, List.mem_cons_self .., by omega, hjc⟩
      · obtain ⟨c', hc', h1, h2⟩ := i4 j (by omega) hj2
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Two chunks of a pairwise-ordered list that share a point are at the same index. -/
theorem sr2cr_pairwise_idx {l : List (ℕ × ℕ)} (hp : l.Pairwise (fun c c' => c.2 ≤ c'.1))
    {k1 k2 j : ℕ} (hk1 : k1 < l.length) (hk2 : k2 < l.length)
    (h1 : l[k1].1 ≤ j ∧ j < l[k1].2) (h2 : l[k2].1 ≤ j ∧ j < l[k2].2) : k1 = k2 := by
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := hp k1 k2 hk1 hk2 h; omega
  · exact h
  · have := hp k2 k1 hk2 hk1 h; omega

/-- The chunks of a row: bounds, order, and cover. -/
theorem sr2crChunks_part (m : ℕ → ℕ) (C0 n : ℕ) (hm : ∀ j, m j ≤ C0) :
    (∀ c ∈ sr2crChunks m C0 n, c.1 ≤ c.2 ∧ c.2 ≤ n) ∧
    (sr2crChunks m C0 n).Pairwise (fun c c' => c.2 ≤ c'.1) ∧
    ∀ j < n, ∃ c ∈ sr2crChunks m C0 n, c.1 ≤ j ∧ j < c.2 := by
  obtain ⟨h1, h2, _⟩ := sr2crChunks_spec m C0 n hm
  obtain ⟨_, b2, b3, b4⟩ := sr2cr_cover_bounds _ 0 n h1 (fun c hc => (h2 c hc).1)
  exact ⟨fun c hc => ⟨(h2 c hc).1, (b2 c hc).2⟩, b3, fun j hj => b4 j (Nat.zero_le _) hj⟩

/-! ## 2. All virtual rows -/

/-- Mass of name `j` in virtual row `(v, h)`. -/
def sr2crMass (lOff hs : ℕ → ℕ) (numR numJ v h j : ℕ) : ℕ :=
  if v < numR ∧ j < numJ ∧ hs j = h then lOff (v * numJ + j + 1) - lOff (v * numJ + j) else 0

/-- The chunks of virtual row `(v, h)`. -/
def sr2crRowCh (lOff hs : ℕ → ℕ) (numR numJ C0 v h : ℕ) : List (ℕ × ℕ) :=
  sr2crChunks (sr2crMass lOff hs numR numJ v h) C0 numJ

/-- The records of virtual row `y = v·H + h`. -/
def sr2crRowRecs (lOff hs : ℕ → ℕ) (numR numJ C0 H y : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (sr2crRowCh lOff hs numR numJ C0 (y / H) (y % H)).map fun c => (y / H, c.1, c.2, y % H)

/-- The records of the first `x` virtual rows. -/
def sr2crRecs (lOff hs : ℕ → ℕ) (numR numJ C0 H : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0 => []
  | x + 1 => sr2crRecs lOff hs numR numJ C0 H x ++ sr2crRowRecs lOff hs numR numJ C0 H x

section recs
variable {lOff hs : ℕ → ℕ} {numR numJ C0 H : ℕ}

theorem sr2crRecs_succ (x : ℕ) :
    sr2crRecs lOff hs numR numJ C0 H (x + 1) =
      sr2crRecs lOff hs numR numJ C0 H x ++ sr2crRowRecs lOff hs numR numJ C0 H x := rfl

/-- Records of earlier virtual rows have a smaller row index. -/
theorem sr2crRecs_lt (hH : 0 < H) : ∀ (x : ℕ), ∀ r ∈ sr2crRecs lOff hs numR numJ C0 H x,
    r.1 * H + r.2.2.2 < x ∧ r.2.2.2 < H
  | 0, r, hr => by simp [sr2crRecs] at hr
  | x + 1, r, hr => by
    rw [sr2crRecs_succ] at hr
    rcases List.mem_append.mp hr with h | h
    · have := sr2crRecs_lt hH x r h; omega
    · simp only [sr2crRowRecs, List.mem_map] at h
      obtain ⟨c, _, rfl⟩ := h
      dsimp only
      have := Nat.div_add_mod x H
      have := Nat.mod_lt x hH
      refine ⟨?_, this⟩
      rw [Nat.mul_comm]; omega

/-- Is `j` in the interval of record `r`. -/
def Sr2crIn (r : ℕ × ℕ × ℕ × ℕ) (j : ℕ) : Prop := r.2.1 ≤ j ∧ j < r.2.2.1

/-- Index uniqueness survives appending a block of a new key. -/
theorem sr2cr_uniq_append (G W : List (ℕ × ℕ × ℕ × ℕ)) (key : ℕ × ℕ × ℕ × ℕ → ℕ) (x j : ℕ)
    (hG : ∀ r ∈ G, key r < x) (hW : ∀ r ∈ W, key r = x)
    (uG : ∀ ρ1 ρ2 (h1 : ρ1 < G.length) (h2 : ρ2 < G.length), key G[ρ1] = key G[ρ2] →
      Sr2crIn G[ρ1] j → Sr2crIn G[ρ2] j → ρ1 = ρ2)
    (uW : ∀ k1 k2 (h1 : k1 < W.length) (h2 : k2 < W.length),
      Sr2crIn W[k1] j → Sr2crIn W[k2] j → k1 = k2) :
    ∀ ρ1 ρ2 (h1 : ρ1 < (G ++ W).length) (h2 : ρ2 < (G ++ W).length),
      key (G ++ W)[ρ1] = key (G ++ W)[ρ2] → Sr2crIn (G ++ W)[ρ1] j → Sr2crIn (G ++ W)[ρ2] j →
      ρ1 = ρ2 := by
  intro ρ1 ρ2 h1 h2 hk i1 i2
  rw [List.length_append] at h1 h2
  by_cases c1 : ρ1 < G.length <;> by_cases c2 : ρ2 < G.length
  · rw [List.getElem_append_left c1] at hk i1
    rw [List.getElem_append_left c2] at hk i2
    exact uG ρ1 ρ2 c1 c2 hk i1 i2
  · exfalso
    rw [List.getElem_append_left c1, List.getElem_append_right (by omega)] at hk
    have e1 := hG _ (List.getElem_mem c1)
    have e2 := hW _ (List.getElem_mem (l := W) (n := ρ2 - G.length) (by omega))
    omega
  · exfalso
    rw [List.getElem_append_left c2, List.getElem_append_right (by omega)] at hk
    have e1 := hG _ (List.getElem_mem c2)
    have e2 := hW _ (List.getElem_mem (l := W) (n := ρ1 - G.length) (by omega))
    omega
  · rw [List.getElem_append_right (by omega)] at i1
    rw [List.getElem_append_right (by omega)] at i2
    have := uW _ _ (by omega) (by omega) i1 i2
    omega

/-- **Uniqueness**: two records of the same virtual row containing the same name are equal
(by index). -/
theorem sr2crRecs_unique (hH : 0 < H) (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0) :
    ∀ (x j ρ1 ρ2 : ℕ) (h1 : ρ1 < (sr2crRecs lOff hs numR numJ C0 H x).length)
      (h2 : ρ2 < (sr2crRecs lOff hs numR numJ C0 H x).length),
      (sr2crRecs lOff hs numR numJ C0 H x)[ρ1].1 * H + (sr2crRecs lOff hs numR numJ C0 H x)[ρ1].2.2.2 =
        (sr2crRecs lOff hs numR numJ C0 H x)[ρ2].1 * H + (sr2crRecs lOff hs numR numJ C0 H x)[ρ2].2.2.2 →
      Sr2crIn (sr2crRecs lOff hs numR numJ C0 H x)[ρ1] j →
      Sr2crIn (sr2crRecs lOff hs numR numJ C0 H x)[ρ2] j → ρ1 = ρ2
  | 0, _, ρ1, _, h1, _, _, _, _ => by simp [sr2crRecs] at h1
  | x + 1, j, ρ1, ρ2, h1, h2, hv, a1, a2 => by
    simp only [sr2crRecs_succ] at h1 h2 hv a1 a2 ⊢
    refine sr2cr_uniq_append _ _ (fun r => r.1 * H + r.2.2.2) x j
      (fun r hr => (sr2crRecs_lt hH x r hr).1) ?_
      (fun ρ1 ρ2 h1 h2 hk i1 i2 => sr2crRecs_unique hH hm x j ρ1 ρ2 h1 h2 hk i1 i2) ?_
      ρ1 ρ2 h1 h2 hv a1 a2
    · intro r hr
      simp only [sr2crRowRecs, List.mem_map] at hr
      obtain ⟨c, _, rfl⟩ := hr
      dsimp only
      have := Nat.div_add_mod x H
      rw [Nat.mul_comm]; omega
    · intro k1 k2 hk1 hk2 i1 i2
      have hp := (sr2crChunks_part (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ
        (fun j => hm _ _ j)).2.1
      simp only [sr2crRowRecs, List.getElem_map, List.length_map, Sr2crIn] at hk1 hk2 i1 i2
      exact sr2cr_pairwise_idx hp hk1 hk2 i1 i2

/-- **Existence**: every name of virtual row `(v, h)` lies in a record of it. -/
theorem sr2crRecs_exists (hH : 0 < H) (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0) :
    ∀ (x v h j : ℕ), v * H + h < x → h < H → j < numJ →
      ∃ (ρ : ℕ) (hρ : ρ < (sr2crRecs lOff hs numR numJ C0 H x).length),
        (sr2crRecs lOff hs numR numJ C0 H x)[ρ].1 = v ∧
        (sr2crRecs lOff hs numR numJ C0 H x)[ρ].2.2.2 = h ∧
        (sr2crRecs lOff hs numR numJ C0 H x)[ρ].2.1 ≤ j ∧ j < (sr2crRecs lOff hs numR numJ C0 H x)[ρ].2.2.1
  | 0, v, h, j, hx, _, _ => absurd hx (by omega)
  | x + 1, v, h, j, hx, hh, hj => by
    simp only [sr2crRecs_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
    · obtain ⟨ρ, hρ, e1, e2, e3, e4⟩ := sr2crRecs_exists hH hm x v h j hlt hh hj
      refine ⟨ρ, by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left hρ]
      exact ⟨e1, e2, e3, e4⟩
    · have hxv : x / H = v := by
        rw [← heq, Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt hh, Nat.add_zero]
      have hxh : x % H = h := by
        rw [← heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
      obtain ⟨_, _, h3⟩ := sr2crChunks_part (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ
        (fun j => hm _ _ j)
      obtain ⟨c, hc, hc1, hc2⟩ := h3 j hj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      refine ⟨(sr2crRecs lOff hs numR numJ C0 H x).length + k,
        by simp only [List.length_append, sr2crRowRecs, List.length_map, sr2crRowCh]; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp only [sr2crRowRecs, List.getElem_map, Nat.add_sub_cancel_left]
      exact ⟨hxv, hxh, hc1, hc2⟩

/-- **Record masses**: each record has mass `≤ C0` in its virtual row. -/
theorem sr2crRecs_mass (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0) :
    ∀ (x : ℕ), ∀ r ∈ sr2crRecs lOff hs numR numJ C0 H x,
      r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ numJ ∧
      sr2bOff (sr2crMass lOff hs numR numJ r.1 r.2.2.2) r.2.2.1 -
        sr2bOff (sr2crMass lOff hs numR numJ r.1 r.2.2.2) r.2.1 ≤ C0
  | 0, r, hr => by simp [sr2crRecs] at hr
  | x + 1, r, hr => by
    rw [sr2crRecs_succ] at hr
    rcases List.mem_append.mp hr with h | h
    · exact sr2crRecs_mass hm x r h
    · simp only [sr2crRowRecs, List.mem_map] at h
      obtain ⟨c, hc, rfl⟩ := h
      have hb := (sr2crChunks_part (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ
        (fun j => hm _ _ j)).1 c hc
      have hs2 := (sr2crChunks_spec (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ
        (fun j => hm _ _ j)).2.1 c hc
      exact ⟨hb.1, hb.2, hs2.2⟩

/-- **Number of records**: `#records · C0 ≤ x · C0 + 2 · (total mass)`. -/
theorem sr2crRecs_count (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0) :
    ∀ (x : ℕ), (sr2crRecs lOff hs numR numJ C0 H x).length * C0 ≤
      x * C0 + 2 * ∑ y ∈ Finset.range x, sr2bOff (sr2crMass lOff hs numR numJ (y / H) (y % H)) numJ
  | 0 => by simp [sr2crRecs]
  | x + 1 => by
    rw [sr2crRecs_succ, List.length_append, Finset.sum_range_succ]
    have ih := sr2crRecs_count hm x
    have h3 := (sr2crChunks_spec (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ
        (fun j => hm _ _ j)).2.2
    have hne : 0 < (sr2crRowRecs lOff hs numR numJ C0 H x).length := by
      simp [sr2crRowRecs, sr2crRowCh, sr2crChunks]
    simp only [sr2crRowRecs, List.length_map, sr2crRowCh] at hne ⊢
    generalize (sr2crChunks (sr2crMass lOff hs numR numJ (x / H) (x % H)) C0 numJ).length = L at hne h3
    have : L * C0 ≤ C0 + 2 * sr2bOff (sr2crMass lOff hs numR numJ (x / H) (x % H)) numJ := by
      have : L * C0 = (L - 1) * C0 + C0 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hne]
      omega
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

end recs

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
# Shared-rows 2.8532298, S1c: the chunk planner, one virtual row (`ModSr2CapRecPlanRow`)

`planRow(v, numJ, L_OFF, C0, ROWS, cnt, HS, h)` runs the greedy pass `sr2crChSt` over the names of
virtual row `(v, h)` and writes the records `(v, lo, hi, h)` of `sr2crRowCh` at `ROWS + 4·(cnt + k)`.
It returns `cnt + #chunks`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The cut list only grows. -/
theorem sr2crChSt_len_mono (m : ℕ → ℕ) (C0 : ℕ) {j j' : ℕ} (h : j ≤ j') :
    (sr2crChSt m C0 j).2.2.length ≤ (sr2crChSt m C0 j').2.2.length := by
  induction j' with
  | zero => have : j = 0 := by omega
            subst this; exact le_rfl
  | succ j' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · refine le_trans (ih (by omega)) ?_
      simp only [sr2crChSt]
      split_ifs <;> simp
    · rw [h']

/-- Records `(v, cs[k].1, cs[k].2, h)` at `ROWS + 4·(cnt + k)`. -/
def Sr2crRecW (μ : ℕ → ℤ) (ROWS cnt v h : ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  ∀ k (hk : k < cs.length), μ (ROWS + 4 * (cnt + k)) = (v : ℤ) ∧
    μ (ROWS + 4 * (cnt + k) + 1) = (cs[k].1 : ℤ) ∧ μ (ROWS + 4 * (cnt + k) + 2) = (cs[k].2 : ℤ) ∧
    μ (ROWS + 4 * (cnt + k) + 3) = (h : ℤ)

/-- One virtual row. Args `[v, numJ, L_OFF, C0, ROWS, cnt, HS, h]`. -/
def sr2crPlanRowBody : Stmt :=
  .set 8 (k 0) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  .set 12 (v 2 +' v 0 *' v 1) ;;
  .while (v 8 <' v 1)
    (.ite (M (v 6 +' v 8) =' v 7)
       (.set 11 (M (v 12 +' v 8 +' k 1) -' M (v 12 +' v 8)))
       (.set 11 (k 0)) ;;
     .ite (v 3 <' v 10 +' v 11)
       (.store (v 4 +' k 4 *' v 5) (v 0) ;;
        .store (v 4 +' k 4 *' v 5 +' k 1) (v 9) ;;
        .store (v 4 +' k 4 *' v 5 +' k 2) (v 8) ;;
        .store (v 4 +' k 4 *' v 5 +' k 3) (v 7) ;;
        .set 5 (v 5 +' k 1) ;; .set 9 (v 8) ;; .set 10 (v 11))
       (.set 10 (v 10 +' v 11)) ;;
     .set 8 (v 8 +' k 1)) ;;
  .store (v 4 +' k 4 *' v 5) (v 0) ;;
  .store (v 4 +' k 4 *' v 5 +' k 1) (v 9) ;;
  .store (v 4 +' k 4 *' v 5 +' k 2) (v 1) ;;
  .store (v 4 +' k 4 *' v 5 +' k 3) (v 7) ;;
  .set 0 (v 5 +' k 1)

/-- Steps of one virtual row. -/
def sr2crPlanRowSteps (numJ : ℕ) : ℕ := 120 * numJ + 80

set_option maxHeartbeats 4000000 in
theorem sr2crPlanRow_meets {lim : Limits} {P : Program} {p d : ℕ}
    {numR numJ L_OFF C0 ROWS cnt HS vr h : ℕ} {μ : ℕ → ℤ} (lOff hs : ℕ → ℕ)
    (hp : P[p]? = some sr2crPlanRowBody)
    (hv : vr < numR)
    (hL : ∀ j ≤ numJ, μ (L_OFF + (vr * numJ + j)) = (lOff (vr * numJ + j) : ℤ))
    (hLm : ∀ j < numJ, lOff (vr * numJ + j) ≤ lOff (vr * numJ + j + 1))
    (hLw : ∀ j ≤ numJ, (lOff (vr * numJ + j) : ℤ) ≤ lim.word)
    (hHS : ∀ j < numJ, μ (HS + j) = (hs j : ℤ))
    (hm : ∀ vr' h' j, sr2crMass lOff hs numR numJ vr' h' j ≤ C0)
    (hC : (2 * C0 : ℤ) ≤ lim.word) (hh : (h : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hLsp : L_OFF + numR * numJ + 1 ≤ lim.space) (hHSsp : HS + numJ ≤ lim.space)
    (hRsp : ROWS + 4 * (cnt + (sr2crRowCh lOff hs numR numJ C0 vr h).length) ≤ lim.space)
    (hdisj : ∀ a, ROWS + 4 * cnt ≤ a →
      a < ROWS + 4 * (cnt + (sr2crRowCh lOff hs numR numJ C0 vr h).length) →
      (a < L_OFF ∨ L_OFF + numR * numJ + 1 ≤ a) ∧ (a < HS ∨ HS + numJ ≤ a)) :
    Meets lim P p d [(vr : ℤ), (numJ : ℤ), (L_OFF : ℤ), (C0 : ℤ), (ROWS : ℤ), (cnt : ℤ),
        (HS : ℤ), (h : ℤ)] μ (sr2crPlanRowSteps numJ)
      (fun r μ' => r = ((cnt + (sr2crRowCh lOff hs numR numJ C0 vr h).length : ℕ) : ℤ) ∧
        Sr2crRecW μ' ROWS cnt vr h (sr2crRowCh lOff hs numR numJ C0 vr h) ∧
        ∀ a, (a < ROWS + 4 * cnt ∨
          ROWS + 4 * (cnt + (sr2crRowCh lOff hs numR numJ C0 vr h).length) ≤ a) → μ' a = μ a) := by
  obtain ⟨ms, hms⟩ : ∃ f : ℕ → ℕ, f = sr2crMass lOff hs numR numJ vr h := ⟨_, rfl⟩
  have hmle : ∀ j, ms j ≤ C0 := fun j => hms ▸ hm vr h j
  obtain ⟨st, hst⟩ : ∃ f : ℕ → ℕ × ℕ × List (ℕ × ℕ), f = sr2crChSt ms C0 := ⟨_, rfl⟩
  have hch : sr2crRowCh lOff hs numR numJ C0 vr h = (st numJ).2.2 ++ [((st numJ).1, numJ)] := by
    rw [hst, hms]; rfl
  obtain ⟨LN, hLN⟩ : ∃ n, n = (st numJ).2.2.length := ⟨_, rfl⟩
  have hchl : (sr2crRowCh lOff hs numR numJ C0 vr h).length = LN + 1 := by
    rw [hch, List.length_append, List.length_singleton, hLN]
  rw [hchl] at hRsp hdisj ⊢
  have hinv := fun j => sr2crChSt_inv ms C0 hmle j
  simp only [← hst] at hinv
  have hlenM : ∀ j ≤ numJ, (st j).2.2.length ≤ LN := fun j hj => by
    rw [hLN, hst]; exact sr2crChSt_len_mono ms C0 hj
  have hvJ : vr * numJ + numJ ≤ numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show vr + 1 ≤ numR by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  refine Meets.of_body hp ?_
  unfold sr2crPlanRowBody sr2crPlanRowSteps
  let base : ℕ := L_OFF + vr * numJ
  let F (c j lo cur : ℕ) (mm : ℤ) : List ℤ := [(vr : ℤ), (numJ : ℤ), (L_OFF : ℤ), (C0 : ℤ),
    (ROWS : ℤ), (c : ℤ), (HS : ℤ), (h : ℤ), (j : ℤ), (lo : ℤ), (cur : ℤ), mm, (base : ℤ)]
  let I (j : ℕ) (σ : State) : Prop := ∃ (mm : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (F (cnt + (st j).2.2.length) j (st j).1 (st j).2.1 mm), μ'⟩ ∧
    Sr2crRecW μ' ROWS cnt vr h (st j).2.2 ∧
    ∀ a, (a < ROWS + 4 * cnt ∨ ROWS + 4 * (cnt + (st j).2.2.length) ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (.while (v 8 <' v 1)
    (.ite (M (v 6 +' v 8) =' v 7)
       (.set 11 (M (v 12 +' v 8 +' k 1) -' M (v 12 +' v 8)))
       (.set 11 (k 0)) ;;
     .ite (v 3 <' v 10 +' v 11)
       (.store (v 4 +' k 4 *' v 5) (v 0) ;;
        .store (v 4 +' k 4 *' v 5 +' k 1) (v 9) ;;
        .store (v 4 +' k 4 *' v 5 +' k 2) (v 8) ;;
        .store (v 4 +' k 4 *' v 5 +' k 3) (v 7) ;;
        .set 5 (v 5 +' k 1) ;; .set 9 (v 8) ;; .set 10 (v 11))
       (.set 10 (v 10 +' v 11)) ;;
     .set 8 (v 8 +' k 1)))
      ⟨frame (F cnt 0 0 0 0), μ⟩ (∑ j ∈ Finset.range numJ, (3 + 1 + 100) + 4) (I numJ) := by
    refine Ends.while I numJ (fun _ => 100)
      ⟨0, μ, by simp [hst, sr2crChSt], fun k hk => by simp [hst, sr2crChSt] at hk,
        fun _ _ => rfl⟩ ?_ ?_
    · intro j σ hj hI
      obtain ⟨mm, μ', rfl, hrec, hout⟩ := hI
      obtain ⟨lj, hlj_def⟩ : ∃ n, n = (st j).2.2.length := ⟨_, rfl⟩
      rw [← hlj_def] at hout ⊢
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hinv j
      have hlj := hlenM j (by omega)
      rw [← hlj_def] at hlj
      have hlj1 := hlenM (j + 1) (by omega)
      have hkeep : ∀ a, (a < ROWS + 4 * cnt ∨ ROWS + 4 * (cnt + LN + 1) ≤ a) → μ' a = μ a :=
        fun a ha => hout a (by omega)
      have mH : μ' ((HS : ℤ) + (j : ℤ)).toNat = (hs j : ℤ) := by
        rw [show ((HS : ℤ) + (j : ℤ)).toNat = HS + j by omega,
          hkeep _ (by by_contra hc; have := hdisj (HS + j) (by omega) (by omega); omega)]
        exact hHS j hj
      have mA : μ' ((base : ℤ) + (j : ℤ)).toNat = (lOff (vr * numJ + j) : ℤ) := by
        rw [show ((base : ℤ) + (j : ℤ)).toNat = L_OFF + (vr * numJ + j) by omega,
          hkeep _ (by by_contra hc; have := hdisj (L_OFF + (vr * numJ + j)) (by omega) (by omega); omega)]
        exact hL j (by omega)
      have mB : μ' ((base : ℤ) + (j : ℤ) + 1).toNat = (lOff (vr * numJ + j + 1) : ℤ) := by
        rw [show ((base : ℤ) + (j : ℤ) + 1).toNat = L_OFF + (vr * numJ + (j + 1)) by omega,
          hkeep _ (by by_contra hc; have := hdisj (L_OFF + (vr * numJ + (j + 1))) (by omega) (by omega); omega)]
        exact hL (j + 1) (by omega)
      have mH2 : μ' (HS + j) = (hs j : ℤ) := by
        rw [← mH, show ((HS : ℤ) + (j : ℤ)).toNat = HS + j by omega]
      have mA2 : μ' (L_OFF + vr * numJ + j) = (lOff (vr * numJ + j) : ℤ) := by
        rw [← mA, show ((base : ℤ) + (j : ℤ)).toNat = L_OFF + vr * numJ + j by omega]
      have mB2 : μ' (L_OFF + vr * numJ + j + 1) = (lOff (vr * numJ + j + 1) : ℤ) := by
        rw [← mB, show ((base : ℤ) + (j : ℤ) + 1).toNat = L_OFF + vr * numJ + j + 1 by omega]
      have mA3 : μ' (base + j) = (lOff (vr * numJ + j) : ℤ) := by
        rw [← mA, show ((base : ℤ) + (j : ℤ)).toNat = base + j by omega]
      have mB3 : μ' (base + j + 1) = (lOff (vr * numJ + j + 1) : ℤ) := by
        rw [← mB, show ((base : ℤ) + (j : ℤ) + 1).toNat = base + j + 1 by omega]
      have hwA := hLw j (by omega)
      have hwB := hLw (j + 1) (by omega)
      rw [← Nat.add_assoc] at hwB
      have hmono := hLm j hj
      have hmsj : ms j = if hs j = h then lOff (vr * numJ + j + 1) - lOff (vr * numJ + j) else 0 := by
        rw [hms]; simp only [sr2crMass]
        by_cases e : hs j = h <;> simp [e, hv, hj]
      have hmC : ms j ≤ C0 := hmle j
      have hrest : Ends lim P d
          (.ite (v 3 <' v 10 +' v 11)
            (.store (v 4 +' k 4 *' v 5) (v 0) ;;
             .store (v 4 +' k 4 *' v 5 +' k 1) (v 9) ;;
             .store (v 4 +' k 4 *' v 5 +' k 2) (v 8) ;;
             .store (v 4 +' k 4 *' v 5 +' k 3) (v 7) ;;
             .set 5 (v 5 +' k 1) ;; .set 9 (v 8) ;; .set 10 (v 11))
            (.set 10 (v 10 +' v 11)) ;;
           .set 8 (v 8 +' k 1))
          ⟨frame (setLocal (F (cnt + lj) j (st j).1 (st j).2.1 mm) 11 (ms j : ℤ)), μ'⟩ 70
          (I (j + 1)) := by
        light_if c2 nc2 : (C0 < (st j).2.1 + ms j) using F
        · have hsj : st (j + 1) = (j, ms j, (st j).2.2 ++ [((st j).1, j)]) := by
            rw [hst] at c2 ⊢; simp only [sr2crChSt]; rw [if_pos c2]
          have hl1 : (st (j + 1)).2.2.length = lj + 1 := by
            rw [hsj, List.length_append, List.length_singleton, hlj_def]
          have hsp : ROWS + 4 * (cnt + lj) + 3 < lim.space := by omega
          light_store (ROWS + 4 * (cnt + lj)) (vr : ℤ) using F
          light_store (ROWS + 4 * (cnt + lj) + 1) ((st j).1 : ℤ) using F
          light_store (ROWS + 4 * (cnt + lj) + 2) (j : ℤ) using F
          light_store (ROWS + 4 * (cnt + lj) + 3) (h : ℤ) using F
          light_set ((cnt + lj + 1 : ℕ) : ℤ) using F
          light_set (j : ℤ) using F
          light_set (ms j : ℤ) using F
          refine Ends.setTo ((j + 1 : ℕ) : ℤ) ?_ (by light_side [F]) (by light_time)
          refine ⟨(ms j : ℤ), Function.update (Function.update (Function.update
            (Function.update μ' (ROWS + 4 * (cnt + lj)) (vr : ℤ)) (ROWS + 4 * (cnt + lj) + 1)
              ((st j).1 : ℤ)) (ROWS + 4 * (cnt + lj) + 2) (j : ℤ)) (ROWS + 4 * (cnt + lj) + 3) (h : ℤ),
            ?_, ?_, ?_⟩
          · simp only [F, setLocal, hsj, List.length_append, List.length_singleton, hlj_def,
              Nat.add_assoc]
          · rw [hsj]
            intro k hk
            simp only [List.length_append, List.length_singleton, ← hlj_def] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
            · have hk'' : k < (st j).2.2.length := by rw [← hlj_def]; exact hk'
              obtain ⟨r0, r1, r2, r3⟩ := hrec k hk''
              rw [List.getElem_append_left hk'']
              have hne : ∀ t < 4, ROWS + 4 * (cnt + k) + t < ROWS + 4 * (cnt + lj) := by
                intro t ht; omega
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
              · simp only [Function.update_apply]
                split_ifs <;> first | omega | assumption
            · rw [List.getElem_append_right (by omega)]
              simp only [List.getElem_singleton]
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
              · simp only [Function.update_apply]
                split_ifs <;> first | omega | rfl
          · intro a ha
            rw [hl1] at ha
            simp only [Function.update_apply]
            split_ifs <;> first | omega | exact hout a (by omega)
        · have hsj : st (j + 1) = ((st j).1, (st j).2.1 + ms j, (st j).2.2) := by
            rw [hst] at nc2 ⊢; simp only [sr2crChSt]; rw [if_neg nc2]
          light_set (((st j).2.1 + ms j : ℕ) : ℤ) using F
          refine Ends.setTo ((j + 1 : ℕ) : ℤ) ?_ (by light_side [F]) (by light_time)
          refine ⟨(ms j : ℤ), μ', ?_, ?_, ?_⟩
          · simp only [F, setLocal, hsj, ← hlj_def]
          · rw [hsj]; exact hrec
          · rw [hsj, ← hlj_def]; exact hout
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, F]; exact_mod_cast hj, ?_⟩
      light_if c1 nc1 : (hs j = h) using mH, mH2, F
      · have hmz : ((ms j : ℕ) : ℤ) = (lOff (vr * numJ + j + 1) : ℤ) - (lOff (vr * numJ + j) : ℤ) := by
          rw [hmsj, if_pos c1, Nat.cast_sub hmono]
        light_set (ms j : ℤ) using mA, mB, mA2, mB2, mA3, mB3, hmz, F
        exact hrest.mono (by light_time) (fun _ h => h)
      · have hmz : ms j = 0 := by rw [hmsj, if_neg nc1]
        light_set (ms j : ℤ) using hmz, F
        exact hrest.mono (by light_time) (fun _ h => h)
    · intro σ hI
      obtain ⟨mm, μ', rfl, hI⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, F], ⟨mm, μ', rfl, hI⟩⟩
  have hsum : ∑ j ∈ Finset.range numJ, (3 + 1 + 100) + 4 = 104 * numJ + 4 := by
    simp [Finset.sum_const]; ring
  have hL0 : frame (F cnt 0 0 0 0) = frame (setLocal (setLocal (setLocal (setLocal
      [(vr : ℤ), (numJ : ℤ), (L_OFF : ℤ), (C0 : ℤ), (ROWS : ℤ), (cnt : ℤ), (HS : ℤ), (h : ℤ)]
      8 0) 9 0) 10 0) 12 (base : ℤ)) := by
    simp [F, setLocal]
  have hbw : (base : ℤ) ≤ lim.word := by omega
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (base : ℤ)
  rw [← hL0]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨mm, μ', rfl, hrec, hout⟩
  obtain ⟨i1, _, _, _, _, _⟩ := hinv numJ
  have hsp : ROWS + 4 * (cnt + LN) + 3 < lim.space := by omega
  light_store (ROWS + 4 * (cnt + LN)) (vr : ℤ) using F
  light_store (ROWS + 4 * (cnt + LN) + 1) ((st numJ).1 : ℤ) using F
  light_store (ROWS + 4 * (cnt + LN) + 2) (numJ : ℤ) using F
  light_store (ROWS + 4 * (cnt + LN) + 3) (h : ℤ) using F
  refine Ends.setTo ((cnt + (LN + 1) : ℕ) : ℤ) ?_ (by light_side [F])
    (by rw [hsum]; simp only [Expr.cost]; omega)
  refine ⟨by simp [F, setLocal], ?_, ?_⟩
  · rw [hch]
    intro k hk
    simp only [List.length_append, List.length_singleton, ← hLN] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
    · have hk'' : k < (st numJ).2.2.length := by rw [← hLN]; exact hk'
      obtain ⟨r0, r1, r2, r3⟩ := hrec k hk''
      rw [List.getElem_append_left hk'']
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [Function.update_apply]
        split_ifs <;> first | omega | assumption
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [Function.update_apply]
        split_ifs <;> first | omega | rfl
  · intro a ha
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact hout a (by omega)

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
# Shared-rows 2.8532298, S1c: the planner records as split data (`ModSr2CapRecPlanFacts`)

The records `G = sr2crRecs … (numR·H)` as functions `rv, lo, hi, hsel` (`sr2crRv` …), and the
facts the split needs: partition (each `(v, j)` with `hs j < H` is kept by exactly one record of
row `v`), record mass `≤ C0`, and `#G · C0 ≤ numR·H·C0 + 2·lOff(numR·numJ)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- Field functions of a record list. -/
def sr2crRv (G : List (ℕ × ℕ × ℕ × ℕ)) (ρ : ℕ) : ℕ := (G.getD ρ (0, 0, 0, 0)).1
def sr2crLo (G : List (ℕ × ℕ × ℕ × ℕ)) (ρ : ℕ) : ℕ := (G.getD ρ (0, 0, 0, 0)).2.1
def sr2crHi (G : List (ℕ × ℕ × ℕ × ℕ)) (ρ : ℕ) : ℕ := (G.getD ρ (0, 0, 0, 0)).2.2.1
def sr2crHsel (G : List (ℕ × ℕ × ℕ × ℕ)) (ρ : ℕ) : ℕ := (G.getD ρ (0, 0, 0, 0)).2.2.2

section facts
variable {lOff hs : ℕ → ℕ} {numR numJ C0 H : ℕ}

theorem sr2crRecs_rv_lt (hH : 0 < H) {ρ : ℕ}
    (hρ : ρ < (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length) :
    sr2crRv (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ρ < numR ∧
      sr2crHsel (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ρ < H := by
  obtain ⟨t1, t2⟩ := sr2crRecs_lt (lOff := lOff) (hs := hs) (numR := numR) (numJ := numJ) (C0 := C0) hH
    (numR * H) _ (List.getElem_mem hρ)
  simp only [sr2crRv, sr2crHsel, List.getD_eq_getElem _ _ hρ]
  refine ⟨?_, t2⟩
  by_contra hc
  have t3 : numR * H ≤ (sr2crRecs lOff hs numR numJ C0 H (numR * H))[ρ].1 * H :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Partition.** -/
theorem sr2crRecs_part (hH : 0 < H) (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0)
    {v j : ℕ} (hv : v < numR) (hj : j < numJ) (hsj : hs j < H) :
    ((Finset.range (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length).filter fun ρ =>
      sr2crRv (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ρ = v ∧
      Sr2crKeepRJ (sr2crLo (sr2crRecs lOff hs numR numJ C0 H (numR * H)))
        (sr2crHi (sr2crRecs lOff hs numR numJ C0 H (numR * H)))
        (sr2crHsel (sr2crRecs lOff hs numR numJ C0 H (numR * H))) hs ρ j).card = 1 := by
  obtain ⟨ρ0, hρ0, e1, e2, e3, e4⟩ := sr2crRecs_exists (lOff := lOff) (hs := hs) (numR := numR)
    (numJ := numJ) (C0 := C0) hH hm (numR * H) v (hs j) j
    (by have := Nat.mul_le_mul_right H (show v + 1 ≤ numR by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega) hsj hj
  refine Finset.card_eq_one.mpr ⟨ρ0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hρ0, ?_⟩
    simp only [Sr2crKeepRJ, sr2crRv, sr2crLo, sr2crHi, sr2crHsel, List.getD_eq_getElem _ _ hρ0]
    exact ⟨e1, e3, e4, e2.symm⟩
  · intro ρ hρm
    obtain ⟨hρ, hk⟩ := Finset.mem_filter.mp hρm
    rw [Finset.mem_range] at hρ
    simp only [Sr2crKeepRJ, sr2crRv, sr2crLo, sr2crHi, sr2crHsel, List.getD_eq_getElem _ _ hρ] at hk
    obtain ⟨a1, a2, a3, a4⟩ := hk
    exact sr2crRecs_unique hH hm (numR * H) j ρ ρ0 hρ hρ0 (by rw [a1, ← a4, e1, e2])
      ⟨a2, a3⟩ ⟨e3, e4⟩

/-- Sum of a function over an interval of `range n`. -/
theorem sr2cr_sum_ite_Ico (f : ℕ → ℕ) {lo hi n : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ n) :
    ∑ j ∈ Finset.range n, (if lo ≤ j ∧ j < hi then f j else 0) = sr2bOff f hi - sr2bOff f lo := by
  have e : ∀ m, ∑ j ∈ Finset.range m, (if lo ≤ j ∧ j < hi then f j else 0) =
      sr2bOff f (min m hi) - sr2bOff f (min m lo) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hmo := sr2bOff_mono f (show min m lo ≤ min m hi by omega)
      by_cases c : lo ≤ m ∧ m < hi
      · rw [if_pos c, show min (m + 1) hi = min m hi + 1 by omega,
          show min (m + 1) lo = min m lo by omega, sr2bOff_succ, show min m hi = m by omega]
        have hmo2 : sr2bOff f (min m lo) ≤ sr2bOff f m := sr2bOff_mono f (by omega)
        omega
      · rw [if_neg c]
        by_cases c2 : m < lo
        · rw [show min (m + 1) hi = min m hi + 1 by omega, show min (m + 1) lo = min m lo + 1 by omega,
            sr2bOff_succ, sr2bOff_succ, show min m hi = m by omega, show min m lo = m by omega]
          omega
        · rw [show min (m + 1) hi = min m hi by omega, show min (m + 1) lo = min m lo by omega]
          omega
  rw [e, show min n hi = hi by omega, show min n lo = lo by omega]

/-- **Record mass.** -/
theorem sr2crRecs_massRow (hH : 0 < H) (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0)
    {ρ : ℕ} (hρ : ρ < (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length) :
    ∑ j ∈ Finset.range numJ,
      (if Sr2crKeepRJ (sr2crLo (sr2crRecs lOff hs numR numJ C0 H (numR * H)))
          (sr2crHi (sr2crRecs lOff hs numR numJ C0 H (numR * H)))
          (sr2crHsel (sr2crRecs lOff hs numR numJ C0 H (numR * H))) hs ρ j then
        lOff (sr2crRv (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ρ * numJ + j + 1) -
          lOff (sr2crRv (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ρ * numJ + j)
      else 0) ≤ C0 := by
  have hrv := sr2crRecs_rv_lt (lOff := lOff) (hs := hs) (numJ := numJ) (C0 := C0) hH hρ
  obtain ⟨b1, b2, b3⟩ := sr2crRecs_mass (lOff := lOff) (hs := hs) (numR := numR) (numJ := numJ)
    (C0 := C0) (H := H) hm (numR * H) _ (List.getElem_mem hρ)
  simp only [sr2crRv, sr2crHsel, List.getD_eq_getElem _ _ hρ] at hrv
  simp only [Sr2crKeepRJ, sr2crRv, sr2crLo, sr2crHi, sr2crHsel, List.getD_eq_getElem _ _ hρ]
  set r := (sr2crRecs lOff hs numR numJ C0 H (numR * H))[ρ]
  have e : ∀ j ∈ Finset.range numJ,
      (if r.2.1 ≤ j ∧ j < r.2.2.1 ∧ hs j = r.2.2.2 then
        lOff (r.1 * numJ + j + 1) - lOff (r.1 * numJ + j) else 0) =
      (if r.2.1 ≤ j ∧ j < r.2.2.1 then sr2crMass lOff hs numR numJ r.1 r.2.2.2 j else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [sr2crMass]
    by_cases c1 : r.2.1 ≤ j ∧ j < r.2.2.1 <;> by_cases c2 : hs j = r.2.2.2 <;> simp [c1, c2, hj, hrv.1]
  rw [Finset.sum_congr rfl e, sr2cr_sum_ite_Ico _ b1 b2]
  exact b3

/-- Masses of the virtual rows of one source row sum to at most its `L`-length. -/
theorem sr2cr_mass_h_le (v : ℕ) (hv : v < numR)
    (hLm : ∀ x < numR * numJ, lOff x ≤ lOff (x + 1)) :
    ∑ h ∈ Finset.range H, sr2bOff (sr2crMass lOff hs numR numJ v h) numJ ≤
      lOff (v * numJ + numJ) - lOff (v * numJ) := by
  have hvJ : v * numJ + numJ ≤ numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show v + 1 ≤ numR by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have e : ∀ h, sr2bOff (sr2crMass lOff hs numR numJ v h) numJ =
      ∑ j ∈ Finset.range numJ, (if hs j = h then lOff (v * numJ + j + 1) - lOff (v * numJ + j) else 0) := by
    intro h
    unfold sr2bOff
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [sr2crMass]
    by_cases c : hs j = h <;> simp [c, hv, hj]
  simp only [e]
  rw [Finset.sum_comm]
  have tel : ∀ m ≤ numJ, ∑ j ∈ Finset.range m, (lOff (v * numJ + j + 1) - lOff (v * numJ + j)) =
      lOff (v * numJ + m) - lOff (v * numJ) := by
    intro m hm'
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hLm (v * numJ + m) (by omega)
      have hmo : ∀ a ≤ m, lOff (v * numJ) ≤ lOff (v * numJ + a) := by
        intro a ha
        induction a with
        | zero => simp
        | succ a iha => have := hLm (v * numJ + a) (by omega); rw [← Nat.add_assoc]; omega
      have := hmo m le_rfl
      rw [← Nat.add_assoc]; omega
  rw [← tel numJ le_rfl]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> omega

/-- Total mass of all virtual rows. -/
theorem sr2cr_mass_total (hH : 0 < H) (hl0 : lOff 0 = 0)
    (hLm : ∀ x < numR * numJ, lOff x ≤ lOff (x + 1)) :
    ∑ y ∈ Finset.range (numR * H), sr2bOff (sr2crMass lOff hs numR numJ (y / H) (y % H)) numJ ≤
      lOff (numR * numJ) := by
  have key : ∀ n ≤ numR, ∑ y ∈ Finset.range (n * H),
      sr2bOff (sr2crMass lOff hs numR numJ (y / H) (y % H)) numJ ≤ lOff (n * numJ) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add,
        show (n + 1) * numJ = n * numJ + numJ by ring]
      have h1 := ih (by omega)
      have e : ∀ h ∈ Finset.range H, sr2bOff (sr2crMass lOff hs numR numJ ((n * H + h) / H)
          ((n * H + h) % H)) numJ = sr2bOff (sr2crMass lOff hs numR numJ n h) numJ := by
        intro h hh
        rw [Finset.mem_range] at hh
        rw [Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt hh, Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hh]
      rw [Finset.sum_congr rfl e]
      have h2 := sr2cr_mass_h_le (lOff := lOff) (hs := hs) (numJ := numJ) (H := H) n (by omega) hLm
      have hmo : lOff (n * numJ) ≤ lOff (n * numJ + numJ) := by
        have : ∀ a ≤ numJ, lOff (n * numJ) ≤ lOff (n * numJ + a) := by
          intro a ha
          induction a with
          | zero => simp
          | succ a iha =>
            have hb : n * numJ + a < numR * numJ := by
              have := Nat.mul_le_mul_right numJ (show n + 1 ≤ numR by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have := hLm (n * numJ + a) hb; rw [← Nat.add_assoc]; omega
        exact this numJ le_rfl
      omega
  exact key numR le_rfl

/-- **Number of records.** -/
theorem sr2crRecs_count_le (hH : 0 < H) (hm : ∀ v h j, sr2crMass lOff hs numR numJ v h j ≤ C0)
    (hl0 : lOff 0 = 0) (hLm : ∀ x < numR * numJ, lOff x ≤ lOff (x + 1)) :
    (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length * C0 ≤
      numR * H * C0 + 2 * lOff (numR * numJ) := by
  have := sr2crRecs_count (lOff := lOff) (hs := hs) (numR := numR) (numJ := numJ) (C0 := C0)
    (H := H) hm (numR * H)
  have := sr2cr_mass_total (lOff := lOff) (hs := hs) (numR := numR) (numJ := numJ) hH hl0 hLm
  omega

end facts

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
# Shared-rows 2.8532298, S1c: the chunk planner, all virtual rows (`ModSr2CapRecPlanAll`)

`plan(numR, numJ, L_OFF, C0, ROWS, HS, H)` calls `planRow` for the virtual rows `y = v·H + h`,
`y < numR·H`, and writes the records `sr2crRecs … (numR·H)` at `ROWS + 4ρ`. It returns their number.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Records of the list `G` at `ROWS + 4ρ`. -/
def Sr2crRecsAt (μ : ℕ → ℤ) (ROWS : ℕ) (G : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ ρ (hρ : ρ < G.length), μ (ROWS + 4 * ρ) = (G[ρ].1 : ℤ) ∧
    μ (ROWS + 4 * ρ + 1) = (G[ρ].2.1 : ℤ) ∧ μ (ROWS + 4 * ρ + 2) = (G[ρ].2.2.1 : ℤ) ∧
    μ (ROWS + 4 * ρ + 3) = (G[ρ].2.2.2 : ℤ)

/-- All virtual rows. Args `[numR, numJ, L_OFF, C0, ROWS, HS, H]`. -/
def sr2crPlanBody (pRow : ℕ) : Stmt :=
  .set 10 (v 0 *' v 6) ;; .set 7 (k 0) ;; .set 8 (k 0) ;; .set 9 (k 0) ;; .set 11 (k 0) ;;
  .while (v 11 <' v 10)
    (.call pRow [v 7, v 1, v 2, v 3, v 4, v 9, v 5, v 8] 9 ;;
     .set 8 (v 8 +' k 1) ;;
     .ite (v 8 =' v 6) (.set 8 (k 0) ;; .set 7 (v 7 +' k 1)) .skip ;;
     .set 11 (v 11 +' k 1)) ;;
  .set 0 (v 9)

/-- Steps of the planner. -/
def sr2crPlanSteps (numR numJ H : ℕ) : ℕ := numR * H * (120 * numJ + 140) + 40

/-- The records list is a prefix-growing sequence. -/
theorem sr2crRecs_len_mono {lOff hs : ℕ → ℕ} {numR numJ C0 H : ℕ} {x x' : ℕ} (h : x ≤ x') :
    (sr2crRecs lOff hs numR numJ C0 H x).length ≤ (sr2crRecs lOff hs numR numJ C0 H x').length := by
  induction x' with
  | zero => have : x = 0 := by omega
            subst this; exact le_rfl
  | succ x' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · refine le_trans (ih (by omega)) ?_
      rw [sr2crRecs_succ, List.length_append]; omega
    · rw [h']

set_option maxHeartbeats 4000000 in
theorem sr2crPlan_meets {lim : Limits} {P : Program} {p pRow d : ℕ}
    {numR numJ L_OFF C0 ROWS HS H : ℕ} {μ : ℕ → ℤ} (lOff hs : ℕ → ℕ)
    (hp : P[p]? = some (sr2crPlanBody pRow)) (hpr : P[pRow]? = some sr2crPlanRowBody)
    (hd : d + 1 < lim.depth) (hH : 0 < H)
    (hL : ∀ x ≤ numR * numJ, μ (L_OFF + x) = (lOff x : ℤ))
    (hLm : ∀ x < numR * numJ, lOff x ≤ lOff (x + 1))
    (hLw : ∀ x ≤ numR * numJ, (lOff x : ℤ) ≤ lim.word)
    (hHS : ∀ j < numJ, μ (HS + j) = (hs j : ℤ))
    (hm : ∀ v' h' j, sr2crMass lOff hs numR numJ v' h' j ≤ C0)
    (hC : (2 * C0 : ℤ) ≤ lim.word) (hHw : (H : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hRH : ((numR * H : ℕ) : ℤ) ≤ lim.word)
    (hLsp : L_OFF + numR * numJ + 1 ≤ lim.space) (hHSsp : HS + numJ ≤ lim.space)
    (hRsp : ROWS + 4 * (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length ≤ lim.space)
    (hdisj : ∀ a, ROWS ≤ a → a < ROWS + 4 * (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length →
      (a < L_OFF ∨ L_OFF + numR * numJ + 1 ≤ a) ∧ (a < HS ∨ HS + numJ ≤ a)) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (L_OFF : ℤ), (C0 : ℤ), (ROWS : ℤ), (HS : ℤ), (H : ℤ)]
      μ (sr2crPlanSteps numR numJ H)
      (fun r μ' => r = ((sr2crRecs lOff hs numR numJ C0 H (numR * H)).length : ℤ) ∧
        Sr2crRecsAt μ' ROWS (sr2crRecs lOff hs numR numJ C0 H (numR * H)) ∧
        ∀ a, (a < ROWS ∨ ROWS + 4 * (sr2crRecs lOff hs numR numJ C0 H (numR * H)).length ≤ a) →
          μ' a = μ a) := by
  set G := sr2crRecs lOff hs numR numJ C0 H with hG
  obtain ⟨NT, hNT⟩ : ∃ n, n = (G (numR * H)).length := ⟨_, rfl⟩
  rw [← hNT] at hRsp hdisj ⊢
  have hGle : ∀ x ≤ numR * H, (G x).length ≤ NT := fun x hx => by
    rw [hNT]; exact sr2crRecs_len_mono hx
  refine Meets.of_body hp ?_
  unfold sr2crPlanBody sr2crPlanSteps
  let L0 : List ℤ := [(numR : ℤ), (numJ : ℤ), (L_OFF : ℤ), (C0 : ℤ), (ROWS : ℤ), (HS : ℤ), (H : ℤ)]
  let I (x : ℕ) (σ : State) : Prop := ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (L0 ++ [((x / H : ℕ) : ℤ), ((x % H : ℕ) : ℤ), ((G x).length : ℤ),
      ((numR * H : ℕ) : ℤ), (x : ℤ)]), μ'⟩ ∧
    Sr2crRecsAt μ' ROWS (G x) ∧ ∀ a, (a < ROWS ∨ ROWS + 4 * (G x).length ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (.while (v 11 <' v 10)
    (.call pRow [v 7, v 1, v 2, v 3, v 4, v 9, v 5, v 8] 9 ;;
     .set 8 (v 8 +' k 1) ;;
     .ite (v 8 =' v 6) (.set 8 (k 0) ;; .set 7 (v 7 +' k 1)) .skip ;;
     .set 11 (v 11 +' k 1)))
      ⟨frame (L0 ++ [0, 0, 0, ((numR * H : ℕ) : ℤ), 0]), μ⟩
      (∑ x ∈ Finset.range (numR * H), (3 + 1 + (120 * numJ + 130)) + 4) (I (numR * H)) := by
    refine Ends.while I (numR * H) (fun _ => 120 * numJ + 130)
      ⟨μ, by simp [hG, sr2crRecs], fun ρ hρ => by simp [hG, sr2crRecs] at hρ,
        fun _ _ => rfl⟩ ?_ ?_
    · intro x σ hx hI
      obtain ⟨μ', rfl, hrec, hout⟩ := hI
      have hxv : x / H < numR := by
        rw [Nat.div_lt_iff_lt_mul hH]; exact hx
      have hxh : x % H < H := Nat.mod_lt x hH
      have hnRw : (numR : ℤ) ≤ lim.word := by
        have : numR ≤ numR * H := Nat.le_mul_of_pos_right _ hH
        omega
      have hz2 : (x : ℤ) % (H : ℤ) < H := by rw [← Int.natCast_mod]; exact_mod_cast hxh
      have hz2' : 0 ≤ (x : ℤ) % (H : ℤ) := by rw [← Int.natCast_mod]; positivity
      have hz3 : (x : ℤ) / (H : ℤ) < numR := by rw [← Int.natCast_div]; exact_mod_cast hxv
      have hz3' : 0 ≤ (x : ℤ) / (H : ℤ) := by rw [← Int.natCast_div]; positivity
      have hl1 := hGle (x + 1) (by omega)
      have hGs : G (x + 1) = G x ++ sr2crRowRecs lOff hs numR numJ C0 H x := by
        rw [hG, sr2crRecs_succ]
      have hlenS : (G (x + 1)).length =
          (G x).length + (sr2crRowCh lOff hs numR numJ C0 (x / H) (x % H)).length := by
        rw [hGs, List.length_append]; simp [sr2crRowRecs]
      have hvJ : (x / H) * numJ + numJ ≤ numR * numJ := by
        have := Nat.mul_le_mul_right numJ (show x / H + 1 ≤ numR by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hkeep : ∀ a, ¬ (ROWS ≤ a ∧ a < ROWS + 4 * NT) → μ' a = μ a := fun a ha =>
        hout a (by omega)
      have hcall := sr2crPlanRow_meets (lim := lim) (P := P) (p := pRow) (d := d + 1)
        (numR := numR) (numJ := numJ) (L_OFF := L_OFF) (C0 := C0) (ROWS := ROWS)
        (cnt := (G x).length) (HS := HS) (vr := x / H) (h := x % H) (μ := μ') lOff hs hpr hxv
        (fun j hj => by
          rw [hkeep _ (fun h => by have := hdisj _ h.1 h.2; omega)]
          exact hL _ (by omega))
        (fun j hj => hLm _ (by omega)) (fun j hj => hLw _ (by omega))
        (fun j hj => by
          rw [hkeep _ (fun h => by have := hdisj _ h.1 h.2; omega)]
          exact hHS j hj)
        hm hC (by omega) hsw hLsp hHSsp (by omega)
        (fun a h1 h2 => hdisj a (by omega) (by omega))
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0]; exact_mod_cast hx, ?_⟩
      light_call hcall using L0, sr2crPlanRowSteps with r μ2 ⟨rfl, hW, hO⟩
      light_set ((x % H + 1 : ℕ) : ℤ) using L0, sr2crPlanRowSteps
      have hrecN : Sr2crRecsAt μ2 ROWS (G (x + 1)) := by
        rw [hGs]
        intro ρ hρ
        rw [List.length_append] at hρ
        by_cases c : ρ < (G x).length
        · rw [List.getElem_append_left c]
          rw [hO _ (Or.inl (by omega)), hO _ (Or.inl (by omega)), hO _ (Or.inl (by omega)),
            hO _ (Or.inl (by omega))]
          exact hrec ρ c
        · rw [List.getElem_append_right (by omega)]
          have hk : ρ - (G x).length < (sr2crRowCh lOff hs numR numJ C0 (x / H) (x % H)).length := by
            simp only [sr2crRowRecs, List.length_map] at hρ; omega
          obtain ⟨r0, r1, r2, r3⟩ := hW _ hk
          have he : ROWS + 4 * ((G x).length + (ρ - (G x).length)) = ROWS + 4 * ρ := by omega
          rw [he] at r0 r1 r2 r3
          simp only [sr2crRowRecs, List.getElem_map]
          exact ⟨r0, r1, r2, r3⟩
      have houtN : ∀ a, (a < ROWS ∨ ROWS + 4 * (G (x + 1)).length ≤ a) → μ2 a = μ a := by
        intro a ha
        rw [hO a (by omega)]; exact hout a (by omega)
      light_if c1 nc1 : (x % H + 1 = H) using L0, sr2crPlanRowSteps
      · light_set (0 : ℤ) using L0, sr2crPlanRowSteps
        light_set ((x / H + 1 : ℕ) : ℤ) using L0, sr2crPlanRowSteps
        refine Ends.setTo ((x + 1 : ℕ) : ℤ) ?_ (by light_side [L0]) (by light_time [sr2crPlanRowSteps])
        refine ⟨μ2, ?_, hrecN, houtN⟩
        have hd1 : (x + 1) / H = x / H + 1 := by
          have := Nat.div_add_mod' x H
          have e : x + 1 = (x / H + 1) * H := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [e, Nat.mul_div_cancel _ hH]
        have hm1 : (x + 1) % H = 0 := by
          have := Nat.div_add_mod' x H
          have e : x + 1 = (x / H + 1) * H := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [e, Nat.mul_mod_left]
        simp only [L0, setLocal, hd1, hm1, hlenS, List.cons_append, List.nil_append]
        try (push_cast; ring_nf)
      · refine Ends.setTo ((x + 1 : ℕ) : ℤ) ?_ (by light_side [L0]) (by light_time [sr2crPlanRowSteps])
        refine ⟨μ2, ?_, hrecN, houtN⟩
        have hd1 : (x + 1) / H = x / H := by
          rw [Nat.succ_div]; rw [if_neg]; · omega
          intro hdv
          have := Nat.mod_add_mod x H 1
          rw [Nat.dvd_iff_mod_eq_zero] at hdv
          rw [Nat.mod_eq_of_lt (show x % H + 1 < H by omega)] at this
          omega
        have hm1 : (x + 1) % H = x % H + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show x % H + 1 < H by omega)]
        simp only [L0, setLocal, hd1, hm1, hlenS, List.cons_append, List.nil_append]
        try (push_cast; ring_nf)
    · intro σ hI
      obtain ⟨μ', rfl, hI⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0], ⟨μ', rfl, hI⟩⟩
  have hsum : ∑ x ∈ Finset.range (numR * H), (3 + 1 + (120 * numJ + 130)) + 4 =
      numR * H * (120 * numJ + 134) + 4 := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hL0 : frame (L0 ++ [0, 0, 0, ((numR * H : ℕ) : ℤ), 0]) =
      frame (setLocal (setLocal (setLocal (setLocal (setLocal L0 10 ((numR * H : ℕ) : ℤ)) 7 0) 8 0)
        9 0) 11 0) := by
    simp [L0, setLocal]
  have htm : numR * H * (120 * numJ + 134) + 30 ≤ numR * H * (120 * numJ + 140) + 40 := by
    have := Nat.mul_le_mul_left (numR * H) (show 120 * numJ + 134 ≤ 120 * numJ + 140 by omega)
    omega
  light_set ((numR * H : ℕ) : ℤ) using L0
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  rw [← hL0]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨μ', rfl, hrec, hout⟩
  refine Ends.setTo ((G (numR * H)).length : ℤ) ?_ (by light_side [L0])
    (by rw [hsum]; simp only [Expr.cost]; omega)
  refine ⟨by simp [L0, setLocal, hNT], ?_, ?_⟩
  · exact hrec
  · rw [hNT]; exact hout

/-- The records in the `hrows` shape of `sr2crSplitE_meets` / `sr2crSplitL_meets`. -/
theorem sr2crRecsAt_rows {μ : ℕ → ℤ} {ROWS : ℕ} {G : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Sr2crRecsAt μ ROWS G) : ∀ ρ < G.length,
      μ (ROWS + 4 * ρ) = (sr2crRv G ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 1) = (sr2crLo G ρ : ℤ) ∧
      μ (ROWS + 4 * ρ + 2) = (sr2crHi G ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 3) = (sr2crHsel G ρ : ℤ) := by
  intro ρ hρ
  simp only [sr2crRv, sr2crLo, sr2crHi, sr2crHsel, List.getD_eq_getElem _ _ hρ]
  exact h ρ hρ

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
# Shared-rows 2.8532298, S1c: the planner contract for the tally wrapper (`ModSr2CapRecPlanHyp`)

`Sr2crPlanHypC` is the tally wrapper's planner contract `Sr2ctPlanHyp` (ModSr2CapRecTally) with
the premises it was missing (it quantifies over every `C0`, so it is false as stated: for `C0 = 0`
no record has mass `≤ C0` and the count is unbounded):
* `2^w ≤ C0` (every single name has `L`-length `≤ 2^w` by `hl_len`, so it fits in one chunk);
* `numR·Hmax·C0 + 2·lOff(numR·numJ) ≤ NRmax·C0` (the count bound `sr2crRecs_count_le`);
* word bounds `2·C0 ≤ word`, `lOff(numR·numJ) ≤ word`.
`sr2crPlan_hypC` proves it for `sr2crPlanBody`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The planner contract (`Sr2ctPlanHyp` plus the missing premises). -/
def Sr2crPlanHypC {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (lim : Limits)
    (Prog : Program) (iPlan TP NRmax Hmax : ℕ) : Prop :=
  ∀ (dp : ℕ) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (C0 ROWS HS H : ℕ) (hs : ℕ → ℕ),
    dp + 3 ≤ lim.depth → 0 < H → H ≤ Hmax →
    (∀ j < numJ, μ (HS + j) = (hs j : ℤ) ∧ hs j < H) →
    2 ^ w ≤ C0 → numR * Hmax * C0 + 2 * csr.lOff (numR * numJ) ≤ NRmax * C0 →
    (2 * C0 : ℤ) ≤ lim.word → (csr.lOff (numR * numJ) : ℤ) ≤ lim.word →
    ROWS + 4 * NRmax ≤ lim.space → HS + numJ ≤ lim.space →
    csr.L_OFF + numR * numJ + 1 ≤ lim.space →
    (∀ a, ROWS ≤ a → a < ROWS + 4 * NRmax →
      (a < HS ∨ HS + numJ ≤ a) ∧ (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a)) →
    Meets lim Prog iPlan dp [(numR : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ), (C0 : ℤ), (ROWS : ℤ),
        (HS : ℤ), (H : ℤ)] μ TP
      (fun r μ' => ∃ (nR' : ℕ) (rv lo hi hsel : ℕ → ℕ), r = (nR' : ℤ) ∧ nR' ≤ NRmax ∧
        (∀ ρ < nR', μ' (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ μ' (ROWS + 4 * ρ + 1) = (lo ρ : ℤ) ∧
          μ' (ROWS + 4 * ρ + 2) = (hi ρ : ℤ) ∧ μ' (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) ∧
          rv ρ < numR ∧ hsel ρ < H) ∧
        (∀ v < numR, ∀ j < numJ,
          ((Finset.range nR').filter fun ρ => rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j).card = 1) ∧
        (∀ ρ < nR', ∑ j ∈ Finset.range numJ, (if Sr2crKeepRJ lo hi hsel hs ρ j then
          csr.lOff (rv ρ * numJ + j + 1) - csr.lOff (rv ρ * numJ + j) else 0) ≤ C0) ∧
        ∀ a, (a < ROWS ∨ ROWS + 4 * NRmax ≤ a) → μ' a = μ a)

/-- **The planner meets the contract.** -/
theorem sr2crPlan_hypC {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) {lim : Limits}
    {Prog : Program} {iPlan iRow NRmax Hmax : ℕ}
    (hp : Prog[iPlan]? = some (sr2crPlanBody iRow)) (hpr : Prog[iRow]? = some sr2crPlanRowBody)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hHw : ((numR * Hmax : ℕ) : ℤ) ≤ lim.word)
    (hHw' : (Hmax : ℤ) ≤ lim.word) :
    Sr2crPlanHypC inst lim Prog iPlan (sr2crPlanSteps numR numJ Hmax) NRmax Hmax := by
  intro dp μ csr C0 ROWS HS H hs hdp hH hHm hHS h2w hNR hCw hLtw hRsp hHSsp hLsp hdisj
  have hlen : ∀ x < numR * numJ, csr.lOff (x + 1) - csr.lOff x ≤ 2 ^ w := by
    intro x hx
    have hv : x / numJ < numR := by
      rcases Nat.eq_zero_or_pos numJ with h0 | h0
      · subst h0; simp at hx
      · exact (Nat.div_lt_iff_lt_mul h0).mpr hx
    have hj : x % numJ < numJ := Nat.mod_lt _ (by rcases Nat.eq_zero_or_pos numJ with h0 | h0 <;> [simp [h0] at hx; exact h0])
    have := csr.hl_len ⟨x / numJ, hv⟩ ⟨x % numJ, hj⟩
    simp only at this
    rwa [Nat.div_add_mod' x numJ] at this
  have hm : ∀ v h j, sr2crMass csr.lOff hs numR numJ v h j ≤ C0 := by
    intro v h j
    unfold sr2crMass
    split_ifs with hc
    · have hx : v * numJ + j < numR * numJ := by
        have := Nat.mul_le_mul_right numJ (show v + 1 ≤ numR by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact le_trans (hlen _ hx) h2w
    · exact Nat.zero_le _
  have hLm : ∀ x < numR * numJ, csr.lOff x ≤ csr.lOff (x + 1) := csr.hlOff_mono
  have hLw : ∀ x ≤ numR * numJ, (csr.lOff x : ℤ) ≤ lim.word := fun x hx => by
    have := sr2cr_lOff_mono csr hx le_rfl
    omega
  have hC0 : 0 < C0 := lt_of_lt_of_le (Nat.two_pow_pos w) h2w
  obtain ⟨G, hG⟩ : ∃ G, G = sr2crRecs csr.lOff hs numR numJ C0 H (numR * H) := ⟨_, rfl⟩
  have hcnt := sr2crRecs_count_le (lOff := csr.lOff) (hs := hs) (numR := numR) (numJ := numJ)
    (C0 := C0) (H := H) hH hm csr.hlOff_zero hLm
  rw [← hG] at hcnt
  have hle : G.length ≤ NRmax := by
    have h1 : numR * H * C0 ≤ numR * Hmax * C0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHm)
    have h2 : G.length * C0 ≤ NRmax * C0 := by omega
    exact Nat.le_of_mul_le_mul_right h2 hC0
  have hRH : ((numR * H : ℕ) : ℤ) ≤ lim.word := by
    have : numR * H ≤ numR * Hmax := Nat.mul_le_mul_left _ hHm
    omega
  have hmeet := sr2crPlan_meets (lim := lim) (P := Prog) (p := iPlan) (pRow := iRow) (d := dp)
    (numR := numR) (numJ := numJ) (L_OFF := csr.L_OFF) (C0 := C0) (ROWS := ROWS) (HS := HS)
    (H := H) (μ := μ) csr.lOff hs hp hpr (by omega) hH csr.hlOff_mem hLm hLw
    (fun j hj => (hHS j hj).1) hm hCw (by omega) hsw hRH hLsp hHSsp (by rw [← hG]; omega)
    (fun a h1 h2 => by rw [← hG] at h2; exact ⟨(hdisj a h1 (by omega)).2, (hdisj a h1 (by omega)).1⟩)
  have hT : sr2crPlanSteps numR numJ H ≤ sr2crPlanSteps numR numJ Hmax := by
    unfold sr2crPlanSteps
    have : numR * H ≤ numR * Hmax := Nat.mul_le_mul_left _ hHm
    have := Nat.mul_le_mul_right (120 * numJ + 140) this
    omega
  refine hmeet.mono hT ?_
  rintro r μ' ⟨hr, hrec, hout⟩
  rw [← hG] at hr hrec hout
  have hrows := sr2crRecsAt_rows hrec
  refine ⟨G.length, sr2crRv G, sr2crLo G, sr2crHi G, sr2crHsel G, hr, hle, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨a1, a2, a3, a4⟩ := hrows ρ hρ
    refine ⟨a1, a2, a3, a4, ?_⟩
    rw [hG] at hρ ⊢
    exact sr2crRecs_rv_lt hH hρ
  · intro v hv j hj
    rw [hG]
    exact sr2crRecs_part hH hm hv hj (hHS j hj).2
  · intro ρ hρ
    rw [hG] at hρ ⊢
    exact sr2crRecs_massRow hH hm hρ
  · intro a ha
    exact hout a (by omega)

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
# W7 RAM: the plan realized by the RAM batcher (`ModSr2BatchRamPlan`)

The RAM batcher (`ModSr2BatchRam*`) does not use the abstract enumeration of `sr2CPlan`; it
realizes the following concrete `Sr2BatchPlan`, defined from the input CSR `csr`:

* **E side.** Position `e < eOff numR` of the CSR `E` arrays gets the key
  `sr2bKey e = row(e)·P + eI(e)/nI` (`P = ⌈numI/nI⌉`). A stable counting sort by key groups the
  records of (row `v`, first-name interval `p`) into the bucket of key `v·P + p`; the rank of `e`
  in its bucket is `cntEq kf (kf e) e`. First piece `k` of `(v, p)` = ranks `[k·a, (k+1)·a)`.
* **L side.** The records of row `v` in second-name interval `q` are the contiguous CSR range
  `[lOff(v·numJ + q·nJ), lOff(v·numJ + min((q+1)·nJ, numJ)))`; second piece `m` = the positions
  `[base + m·b, base + (m+1)·b)` of that range.
* **Batches.** For interval pair `(p, q)` the piece pairs `(v, k, m)` are listed in lexicographic
  order (`sr2bPairs`); batch `t` of `(p, q)` holds the pairs `t·S, …, t·S + S - 1`.

`sr2bPlan` is the resulting `Sr2BatchPlan inst S nI nJ a b (sr2bIdx …)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open ThreeSumApsp

/-- A monotone offset function starting at `0`: every position below `f n` lies in a row. -/
lemma sr2b_mono_row (f : ℕ → ℕ) (h0 : f 0 = 0) : ∀ (n e : ℕ), e < f n →
    ∃ v < n, f v ≤ e ∧ e < f (v + 1)
  | 0, e, he => by rw [h0] at he; omega
  | n + 1, e, he => by
    by_cases h : e < f n
    · obtain ⟨v, hv, h1, h2⟩ := sr2b_mono_row f h0 n e h
      exact ⟨v, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, he⟩

section RamPlan
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

/-! ## 1. Rows and keys of the `E` positions -/

/-- Row of CSR `E` position `e`: the number of rows ending at or before `e`. -/
def sr2bRow (e : ℕ) : ℕ := ((Finset.range numR).filter fun v => csr.eOff (v + 1) ≤ e).card

lemma sr2bRow_eq {v e : ℕ} (hv : v < numR) (h1 : csr.eOff v ≤ e) (h2 : e < csr.eOff (v + 1)) :
    sr2bRow csr e = v := by
  unfold sr2bRow
  have : (Finset.range numR).filter (fun v' => csr.eOff (v' + 1) ≤ e) = Finset.range v := by
    ext v'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv', hle⟩
      by_contra hc
      have := csr.eOff_mono_le (show v + 1 ≤ v' + 1 by omega) (by omega)
      omega
    · intro hv'
      exact ⟨by omega, le_trans (csr.eOff_mono_le (show v' + 1 ≤ v by omega) hv.le) h1⟩
  rw [this, Finset.card_range]

lemma sr2bRow_exists {e : ℕ} (he : e < csr.eOff numR) :
    ∃ v < numR, csr.eOff v ≤ e ∧ e < csr.eOff (v + 1) :=
  sr2b_mono_row csr.eOff csr.heOff_zero numR e he

/-- Key of `E` position `e`: `row(e)·P + eI(e)/nI`. -/
def sr2bKey (nI P : ℕ) (e : ℕ) : ℕ := sr2bRow csr e * P + (csr.eI e).val / nI

lemma sr2bKey_eq {nI P v e : ℕ} (hv : v < numR) (h1 : csr.eOff v ≤ e)
    (h2 : e < csr.eOff (v + 1)) : sr2bKey csr nI P e = v * P + (csr.eI e).val / nI := by
  rw [sr2bKey, sr2bRow_eq csr hv h1 h2]

lemma sr2b_key_lt {P x p : ℕ} (hx : x < numR) (hp : p < P) : x * P + p < numR * P := by
  have : (x + 1) * P ≤ numR * P := Nat.mul_le_mul_right P hx
  rw [Nat.succ_mul] at this; omega

lemma sr2bKey_lt {nI : ℕ} (hnI : 0 < nI) {e : ℕ} (he : e < csr.eOff numR) :
    sr2bKey csr nI (sr2CP numI nI) e < numR * sr2CP numI nI := by
  obtain ⟨v, hv, h1, h2⟩ := sr2bRow_exists csr he
  rw [sr2bKey_eq csr hv h1 h2]
  exact sr2b_key_lt hv (sr2_lt_ceil hnI (csr.eI e).isLt)

/-- The key determines the row and the first-name interval. -/
lemma sr2b_key_inj {P v v' p p' : ℕ} (hp : p < P) (hp' : p' < P) (h : v * P + p = v' * P + p') :
    v = v' ∧ p = p' := by
  have h1 := sr2_div_mod (m := P) (p := v) hp
  have h2 := sr2_div_mod (m := P) (p := v') hp'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-! ## 2. Positions of records -/

/-- CSR `E` position of the record `(i, d)` of row `v` (`0` if absent). -/
noncomputable def sr2bPosE (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) : ℕ :=
  open Classical in
  if h : d ∈ inst.E v i then Classical.choose (csr.he_complete v i d h) else 0

lemma sr2bPosE_spec {v : Fin numR} {i : Fin numI} {d : ZMod (2 ^ w)} (h : d ∈ inst.E v i) :
    csr.eOff v.val ≤ sr2bPosE csr v i d ∧ sr2bPosE csr v i d < csr.eOff (v.val + 1) ∧
      csr.eI (sr2bPosE csr v i d) = i ∧ csr.eD (sr2bPosE csr v i d) = d := by
  unfold sr2bPosE; rw [dif_pos h]; exact Classical.choose_spec (csr.he_complete v i d h)

lemma sr2bPosE_eq {v : Fin numR} {e : ℕ} (h1 : csr.eOff v.val ≤ e) (h2 : e < csr.eOff (v.val + 1)) :
    sr2bPosE csr v (csr.eI e) (csr.eD e) = e := by
  have hm := csr.he_sound v e h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := sr2bPosE_spec csr hm
  exact csr.he_nodup v _ _ a1 a2 h1 h2 a3 a4

/-- CSR `L` position of the record `(j, l)` of row `v` (`0` if absent). -/
noncomputable def sr2bPosL (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ w)) : ℕ :=
  open Classical in
  if h : l ∈ inst.L v j then Classical.choose ((csr.hl_mem_iff v j l).mp h) else 0

lemma sr2bPosL_spec {v : Fin numR} {j : Fin numJ} {l : ZMod (2 ^ w)} (h : l ∈ inst.L v j) :
    csr.lOff (v.val * numJ + j.val) ≤ sr2bPosL csr v j l ∧
      sr2bPosL csr v j l < csr.lOff (v.val * numJ + j.val + 1) ∧
      μ (csr.L_VAL + sr2bPosL csr v j l) = (l.val : ℤ) := by
  unfold sr2bPosL; rw [dif_pos h]; exact Classical.choose_spec ((csr.hl_mem_iff v j l).mp h)

/-- Within one CSR `L` list the positions are determined by the values (strict sorting). -/
lemma sr2b_lpos_unique {v : Fin numR} {j : Fin numJ} {x y : ℕ}
    (hx1 : csr.lOff (v.val * numJ + j.val) ≤ x) (hx2 : x < csr.lOff (v.val * numJ + j.val + 1))
    (hy1 : csr.lOff (v.val * numJ + j.val) ≤ y) (hy2 : y < csr.lOff (v.val * numJ + j.val + 1))
    (h : μ (csr.L_VAL + x) = μ (csr.L_VAL + y)) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have := csr.hl_sorted v j x y hx1 hxy hy2; omega
  · rfl
  · have := csr.hl_sorted v j y x hy1 hxy hx2; omega

lemma sr2bPosL_eq {v : Fin numR} {j : Fin numJ} {l : ZMod (2 ^ w)} {x : ℕ}
    (h1 : csr.lOff (v.val * numJ + j.val) ≤ x) (h2 : x < csr.lOff (v.val * numJ + j.val + 1))
    (hx : μ (csr.L_VAL + x) = (l.val : ℤ)) : sr2bPosL csr v j l = x := by
  have hl : l ∈ inst.L v j := (csr.hl_mem_iff v j l).mpr ⟨x, h1, h2, hx⟩
  obtain ⟨a1, a2, a3⟩ := sr2bPosL_spec csr hl
  exact sr2b_lpos_unique csr a1 a2 h1 h2 (a3.trans hx.symm)

/-! ## 3. Piece maps -/

variable (S nI nJ a b : ℕ)

/-- The sort key function of the counting sort (`P = ⌈numI/nI⌉`). -/
def sr2bKf : ℕ → ℕ := sr2bKey csr nI (sr2CP numI nI)

/-- Rank of `E` position `e` among the positions with its key. -/
def sr2bRankE (e : ℕ) : ℕ := cntEq (sr2bKf csr nI) (sr2bKf csr nI e) e

/-- First piece map: rank in the bucket, divided by `a`. -/
noncomputable def sr2bPE (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) : ℕ :=
  sr2bRankE csr nI (sr2bPosE csr v i d) / a

/-- Start of the `L` records of row `v` in second-name interval `q`. -/
def sr2bLBase (v q : ℕ) : ℕ := csr.lOff (v * numJ + q * nJ)

/-- End of the `L` records of row `v` in second-name interval `q`. -/
def sr2bLEnd (v q : ℕ) : ℕ := csr.lOff (v * numJ + min ((q + 1) * nJ) numJ)

/-- Second piece map: offset in the interval range, divided by `b`. -/
noncomputable def sr2bPL (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ w)) : ℕ :=
  (sr2bPosL csr v j l - sr2bLBase csr nJ v.val (j.val / nJ)) / b

/-- Size of the bucket `(v, p)`. -/
def sr2bCntE (v p : ℕ) : ℕ := cntEq (sr2bKf csr nI) (v * sr2CP numI nI + p) (csr.eOff numR)

/-- Number of first pieces of `(v, p)`. -/
def sr2bNE (v p : ℕ) : ℕ := (sr2bCntE csr nI v p + a - 1) / a

/-- Number of second pieces of `(v, q)`. -/
def sr2bNL (v q : ℕ) : ℕ := (sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q + b - 1) / b

/-- Piece pairs of interval pair `(p, q)` in lexicographic order. -/
def sr2bPairs (p q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range numR).flatMap fun v =>
    (List.range (sr2bNE csr nI a v p)).flatMap fun k =>
      (List.range (sr2bNL csr nJ b v q)).map fun m => (v, k, m)

lemma mem_sr2bPairs {p q : ℕ} (x : ℕ × ℕ × ℕ) :
    x ∈ sr2bPairs csr nI nJ a b p q ↔
      x.1 < numR ∧ x.2.1 < sr2bNE csr nI a x.1 p ∧ x.2.2 < sr2bNL csr nJ b x.1 q := by
  obtain ⟨v, k, m⟩ := x
  simp only [sr2bPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv', k', hk', m', hm', rfl, rfl, rfl⟩; exact ⟨hv', hk', hm'⟩
  · rintro ⟨hv, hk, hm⟩; exact ⟨v, hv, k, hk, m, hm, rfl, rfl, rfl⟩

lemma sr2bPairs_nodup (p q : ℕ) : (sr2bPairs csr nI nJ a b p q).Nodup := by
  unfold sr2bPairs
  refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
    · exact (List.nodup_range).map fun m m' h => by simpa using h
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro k k' _ _ hne x hx hx'
      simp only [List.mem_map] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'
      simp only [Prod.mk.injEq] at h; exact hne h.2.1.symm
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro v v' _ _ hne x hx hx'
    simp only [List.mem_flatMap, List.mem_map] at hx hx'
    obtain ⟨_, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h; exact hne h.1.symm

/-- Number of batches of `(p, q)`. -/
def sr2bNB (p q : ℕ) : ℕ := ((sr2bPairs csr nI nJ a b p q).length + S - 1) / S

/-- Batch index type of the RAM plan. -/
abbrev sr2bIdx : Type :=
  Σ pq : Fin (sr2CP numI nI) × Fin (sr2CP numJ nJ),
    Fin (sr2bNB csr S nI nJ a b pq.1.val pq.2.val)

/-- Slot `s` of batch `⟨(p, q), t⟩`: pair number `t·S + s` of `(p, q)`. -/
def sr2bSlot (β : sr2bIdx csr S nI nJ a b) (s : Fin S) : Option (Fin numR × ℕ × ℕ) :=
  match (sr2bPairs csr nI nJ a b β.1.1.val β.1.2.val)[β.2.val * S + s.val]? with
  | some x => if h : x.1 < numR then some (⟨x.1, h⟩, x.2.1, x.2.2) else none
  | none => none

lemma sr2bSlot_eq_some {β : sr2bIdx csr S nI nJ a b} {s : Fin S} {x : Fin numR × ℕ × ℕ} :
    sr2bSlot csr S nI nJ a b β s = some x ↔
      (sr2bPairs csr nI nJ a b β.1.1.val β.1.2.val)[β.2.val * S + s.val]? =
        some (x.1.val, x.2.1, x.2.2) := by
  unfold sr2bSlot
  cases h : (sr2bPairs csr nI nJ a b β.1.1.val β.1.2.val)[β.2.val * S + s.val]? with
  | none => simp
  | some y =>
    obtain ⟨v, k, m⟩ := y
    obtain ⟨⟨xv, hxv⟩, xk, xm⟩ := x
    simp only [Option.some.injEq, Prod.mk.injEq]
    split_ifs with hv
    · simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
    · simp only [reduceCtorEq, false_iff, not_and]
      intro h1; exact absurd (h1 ▸ hxv) hv

/-! ## 4. The plan -/

variable {S nI nJ a b}

lemma sr2bRankE_lt {e : ℕ} (he : e < csr.eOff numR) :
    sr2bRankE csr nI e < cntEq (sr2bKf csr nI) (sr2bKf csr nI e) (csr.eOff numR) :=
  cntEq_lt_of_lt he

lemma sr2bPE_lt (ha : 0 < a) {v : Fin numR} {i : Fin numI} {d : ZMod (2 ^ w)}
    (hd : d ∈ inst.E v i) : sr2bPE csr nI a v i d < sr2bNE csr nI a v.val (i.val / nI) := by
  obtain ⟨a1, a2, a3, -⟩ := sr2bPosE_spec csr hd
  have he : sr2bPosE csr v i d < csr.eOff numR :=
    lt_of_lt_of_le a2 (csr.eOff_mono_le v.isLt le_rfl)
  have hk : sr2bKf csr nI (sr2bPosE csr v i d) = v.val * sr2CP numI nI + i.val / nI := by
    unfold sr2bKf; rw [sr2bKey_eq csr v.isLt a1 a2, a3]
  have := sr2bRankE_lt csr (nI := nI) he
  rw [hk] at this
  exact sr2_lt_ceil ha this

lemma sr2bPosL_ge_base {v : Fin numR} {j : Fin numJ} {l : ZMod (2 ^ w)} (hl : l ∈ inst.L v j) :
    sr2bLBase csr nJ v.val (j.val / nJ) ≤ sr2bPosL csr v j l := by
  obtain ⟨a1, -, -⟩ := sr2bPosL_spec csr hl
  refine le_trans (csr.lOff_mono_le ?_ ?_) a1
  · have := Nat.div_mul_le_self j.val nJ; omega
  · exact (sr2ma_cell_lt v.isLt j.isLt).le

lemma sr2b_min_cell {numJ nJ j : ℕ} (hnJ : 0 < nJ) (hj : j < numJ) :
    j + 1 ≤ min ((j / nJ + 1) * nJ) numJ := by
  have := Nat.lt_div_mul_add (a := j) hnJ
  rw [Nat.succ_mul]; omega

lemma sr2bPosL_lt_end (hnJ : 0 < nJ) {v : Fin numR} {j : Fin numJ} {l : ZMod (2 ^ w)}
    (hl : l ∈ inst.L v j) : sr2bPosL csr v j l < sr2bLEnd csr nJ v.val (j.val / nJ) := by
  obtain ⟨-, a2, -⟩ := sr2bPosL_spec csr hl
  refine lt_of_lt_of_le a2 (csr.lOff_mono_le ?_ ?_)
  · have := sr2b_min_cell hnJ j.isLt; omega
  · have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this
    have := min_le_right ((j.val / nJ + 1) * nJ) numJ; omega

lemma sr2bPL_lt (hnJ : 0 < nJ) (hb : 0 < b) {v : Fin numR} {j : Fin numJ} {l : ZMod (2 ^ w)}
    (hl : l ∈ inst.L v j) : sr2bPL csr nJ b v j l < sr2bNL csr nJ b v.val (j.val / nJ) := by
  have h1 := sr2bPosL_ge_base csr (nJ := nJ) hl
  have h2 := sr2bPosL_lt_end csr hnJ hl
  exact sr2_lt_ceil hb (by omega)

/-- Positions of one bucket with ranks in one piece are at most `a`. -/
lemma sr2b_rank_piece_card (ha : 0 < a) (key k : ℕ) (T : Finset ℕ)
    (hT : ∀ e ∈ T, sr2bKf csr nI e = key ∧ sr2bRankE csr nI e / a = k) : T.card ≤ a := by
  calc T.card ≤ (Finset.Ico (k * a) (k * a + a)).card := by
        refine Finset.card_le_card_of_injOn (sr2bRankE csr nI) ?_ ?_
        · intro e he
          obtain ⟨_, hk⟩ := hT e he
          have h1 := Nat.div_add_mod (sr2bRankE csr nI e) a
          have h2 := Nat.mod_lt (sr2bRankE csr nI e) ha
          rw [hk] at h1
          simp only [Finset.coe_Ico, Set.mem_Ico]
          rw [mul_comm k a]; constructor <;> omega
        · intro e he e' he' h
          obtain ⟨k1, _⟩ := hT e he
          obtain ⟨k2, _⟩ := hT e' he'
          unfold sr2bRankE at h
          rw [k1, k2] at h
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have := Nat.count_strict_mono (p := fun i => sr2bKf csr nI i = key)
              (by simpa using k1) hlt
            simp only [cntEq] at h; omega
          · have := Nat.count_strict_mono (p := fun i => sr2bKf csr nI i = key)
              (by simpa using k2) hlt
            simp only [cntEq] at h; omega
    _ = a := by simp

lemma sr2bPE_card (ha : 0 < a) (v : Fin numR) (p k : ℕ) :
    (sr2PieceRecE inst nI (sr2bPE csr nI a) v p k).card ≤ a := by
  have hle : (sr2PieceRecE inst nI (sr2bPE csr nI a) v p k).card ≤
      ((sr2PieceRecE inst nI (sr2bPE csr nI a) v p k).image
        fun x => sr2bPosE csr v x.1 x.2).card := by
    refine le_of_eq (Finset.card_image_of_injOn ?_).symm
    intro x hx y hy h
    simp only [Finset.coe_filter, sr2PieceRecE, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hx hy
    obtain ⟨-, -, hx3, hx4⟩ := sr2bPosE_spec csr hx.2.1
    obtain ⟨-, -, hy3, hy4⟩ := sr2bPosE_spec csr hy.2.1
    simp only at h
    rw [h] at hx3 hx4
    exact Prod.ext (hx3.symm.trans hy3) (hx4.symm.trans hy4)
  refine le_trans hle (sr2b_rank_piece_card csr (nI := nI) ha (v.val * sr2CP numI nI + p) k _ ?_)
  intro e he
  simp only [Finset.mem_image, sr2PieceRecE, Finset.mem_filter, Finset.mem_univ,
    true_and] at he
  obtain ⟨x, ⟨hp, hd, hk⟩, rfl⟩ := he
  obtain ⟨a1, a2, a3, -⟩ := sr2bPosE_spec csr hd
  refine ⟨?_, hk⟩
  unfold sr2bKf; rw [sr2bKey_eq csr v.isLt a1 a2, a3, hp]

lemma sr2bPL_card (hb : 0 < b) (v : Fin numR) (q m : ℕ) :
    (sr2PieceRecL inst nJ (sr2bPL csr nJ b) v q m).card ≤ b := by
  set R := sr2PieceRecL inst nJ (sr2bPL csr nJ b) v q m
  calc R.card ≤ (Finset.Ico (m * b) (m * b + b)).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => sr2bPosL csr v x.1 x.2 - sr2bLBase csr nJ v.val q) ?_ ?_
        · intro x hx
          simp only [R, Finset.coe_filter, sr2PieceRecL, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hx
          obtain ⟨hq, hl, hm⟩ := hx
          unfold sr2bPL at hm; rw [hq] at hm
          have h1 := Nat.div_add_mod (sr2bPosL csr v x.1 x.2 - sr2bLBase csr nJ v.val q) b
          have h2 := Nat.mod_lt (sr2bPosL csr v x.1 x.2 - sr2bLBase csr nJ v.val q) hb
          rw [hm] at h1
          simp only [Finset.coe_Ico, Set.mem_Ico]
          rw [mul_comm m b]; constructor <;> omega
        · intro x hx y hy h
          simp only [R, Finset.coe_filter, sr2PieceRecL, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hx hy
          obtain ⟨hxq, hxl, -⟩ := hx
          obtain ⟨hyq, hyl, -⟩ := hy
          have gx := sr2bPosL_ge_base csr (nJ := nJ) hxl
          have gy := sr2bPosL_ge_base csr (nJ := nJ) hyl
          rw [hxq] at gx; rw [hyq] at gy
          simp only at h
          have hpos : sr2bPosL csr v x.1 x.2 = sr2bPosL csr v y.1 y.2 := by omega
          obtain ⟨x1, x2, x3⟩ := sr2bPosL_spec csr hxl
          obtain ⟨y1, y2, y3⟩ := sr2bPosL_spec csr hyl
          rw [hpos] at x1 x2 x3
          have hj : x.1 = y.1 := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · have := csr.lOff_mono_le (show v.val * numJ + x.1.val + 1 ≤ v.val * numJ + y.1.val
                by omega) (sr2ma_cell_lt v.isLt y.1.isLt).le
              omega
            · have := csr.lOff_mono_le (show v.val * numJ + y.1.val + 1 ≤ v.val * numJ + x.1.val
                by omega) (sr2ma_cell_lt v.isLt x.1.isLt).le
              omega
          have hl : x.2 = y.2 := by
            have := x3.symm.trans y3
            exact ZMod.val_injective _ (by exact_mod_cast this)
          exact Prod.ext hj hl
    _ = b := by simp

variable (S nI nJ a b) in
/-- **The RAM batch plan.** -/
noncomputable def sr2bPlan (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a) (hb : 0 < b) :
    Sr2BatchPlan inst S nI nJ a b (sr2bIdx csr S nI nJ a b) where
  hnI := hnI
  hnJ := hnJ
  pE := sr2bPE csr nI a
  pL := sr2bPL csr nJ b
  bP β := β.1.1.val
  bQ β := β.1.2.val
  slot := sr2bSlot csr S nI nJ a b
  hslot_inj := by
    rintro ⟨⟨p, q⟩, t⟩ ⟨⟨p', q'⟩, t'⟩ s s' x h h' hP hQ
    simp only at hP hQ
    have hp : p = p' := Fin.ext hP
    have hq : q = q' := Fin.ext hQ
    subst hp; subst hq
    rw [sr2bSlot_eq_some] at h h'
    simp only at h h'
    obtain ⟨i₁, hi₁⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨i₂, hi₂⟩ := List.getElem?_eq_some_iff.mp h'
    have he := (List.Nodup.getElem_inj_iff (sr2bPairs_nodup csr nI nJ a b p.val q.val)).mp
      (hi₁.trans hi₂.symm)
    have d1 := sr2_div_mod (p := t.val) s.isLt
    have d2 := sr2_div_mod (p := t'.val) s'.isLt
    rw [he] at d1
    have ht : t = t' := Fin.ext (d1.1.symm.trans d2.1)
    have hs : s = s' := Fin.ext (d1.2.symm.trans d2.2)
    subst ht; subst hs
    exact ⟨rfl, rfl⟩
  hcover := by
    intro v i d j l hd hl
    have hiP : i.val / nI < sr2CP numI nI := sr2_lt_ceil hnI i.isLt
    have hjQ : j.val / nJ < sr2CP numJ nJ := sr2_lt_ceil hnJ j.isLt
    set Pr := sr2bPairs csr nI nJ a b (i.val / nI) (j.val / nJ) with hPr
    have hx : (v.val, sr2bPE csr nI a v i d, sr2bPL csr nJ b v j l) ∈ Pr :=
      (mem_sr2bPairs csr nI nJ a b _).mpr
        ⟨v.isLt, sr2bPE_lt csr ha hd, sr2bPL_lt csr hnJ hb hl⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
    have hr : idx / S < sr2bNB csr S nI nJ a b (i.val / nI) (j.val / nJ) := sr2_lt_ceil hS hidx
    refine ⟨⟨(⟨i.val / nI, hiP⟩, ⟨j.val / nJ, hjQ⟩), ⟨idx / S, hr⟩⟩,
      ⟨idx % S, Nat.mod_lt _ hS⟩, rfl, rfl, ?_⟩
    rw [sr2bSlot_eq_some]
    simp only
    rw [Nat.div_add_mod' idx S]
    exact List.getElem?_eq_some_iff.mpr ⟨hidx, hget⟩
  hcapE := sr2bPE_card csr ha
  hcapL := sr2bPL_card csr hb

end RamPlan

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
# W7 RAM: the lists the batch CSR builder writes (`ModSr2BatchRamLists`)

For a batch `β` of the RAM plan `sr2bPlan` (`ModSr2BatchRamPlan`), slot `s` holding the piece pair
`(v, k, m)` of the interval pair `(p, q)`:

* `sr2bERow v k p`: the `E` records of the first piece, read from the sorted positions
  `[st + k·a, min(st + k·a + a, en))` of the bucket `v·P + p` (`st`, `en` its start and end), as
  word pairs `(eI − p·nI, eD)`;
* `sr2bLRow v m q j'`: the `L` values of cell `j = q·nJ + j'` inside the second piece, the CSR
  positions `[max(lOff(v·numJ + j), base + m·b), min(lOff(v·numJ + j + 1), base + m·b + b))`.

`sr2bBatch_csr` shows that memory holding these lists in CSR form (with the sub-table and the
prefix-sum offsets) is a valid `SrListCsr (sr2BatchChild plan β)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open ThreeSumApsp

section Lists
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ) {S nI nJ a b : ℕ}

/-! ## 1. The sorted order of the `E` positions -/

variable (nI) in
/-- The `E` position at sorted place `x` (the inverse of `sortPos`). -/
noncomputable def sr2bInv (x : ℕ) : ℕ :=
  open Classical in
  if h : ∃ j < csr.eOff numR, sortPos (sr2bKf csr nI) (csr.eOff numR) j = x then Classical.choose h
  else 0

lemma sr2bInv_spec {x : ℕ} (hx : x < csr.eOff numR) :
    sr2bInv csr nI x < csr.eOff numR ∧
      sortPos (sr2bKf csr nI) (csr.eOff numR) (sr2bInv csr nI x) = x := by
  have h := exists_sortPos_eq (sr2bKf csr nI) hx
  unfold sr2bInv; rw [dif_pos h]; exact Classical.choose_spec h

lemma sr2bInv_sortPos {e : ℕ} (he : e < csr.eOff numR) :
    sr2bInv csr nI (sortPos (sr2bKf csr nI) (csr.eOff numR) e) = e := by
  have hx := sortPos_lt (sr2bKf csr nI) he
  obtain ⟨h1, h2⟩ := sr2bInv_spec csr (nI := nI) hx
  exact eq_of_sortPos_eq h1 he h2

variable (nI) in
/-- Start of bucket `key` in the sorted order. -/
def sr2bSt (key : ℕ) : ℕ := cntLt (sr2bKf csr nI) key (csr.eOff numR)

lemma sr2bSt_succ (key : ℕ) :
    sr2bSt csr nI (key + 1) = sr2bSt csr nI key +
      cntEq (sr2bKf csr nI) key (csr.eOff numR) := cntLt_succ_left _ _ _

/-- The sorted places of bucket `key` hold exactly the positions with that key, by rank. -/
lemma sr2bInv_bucket {key x : ℕ} (h1 : sr2bSt csr nI key ≤ x) (h2 : x < sr2bSt csr nI (key + 1)) :
    sr2bInv csr nI x < csr.eOff numR ∧ sr2bKf csr nI (sr2bInv csr nI x) = key ∧
      sr2bRankE csr nI (sr2bInv csr nI x) = x - sr2bSt csr nI key := by
  have hx : x < csr.eOff numR := lt_of_lt_of_le h2 (cntLt_le _ _ _)
  obtain ⟨hj, hs⟩ := sr2bInv_spec csr (nI := nI) hx
  set j := sr2bInv csr nI x
  have hk : sr2bKf csr nI j = key := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := sortPos_lt_cntLt_succ (kf := sr2bKf csr nI) hj
      have := cntLt_mono_left (sr2bKf csr nI) (show sr2bKf csr nI j + 1 ≤ key by omega)
        (csr.eOff numR)
      unfold sr2bSt at h1; omega
    · have : cntLt (sr2bKf csr nI) (key + 1) (csr.eOff numR) ≤
          cntLt (sr2bKf csr nI) (sr2bKf csr nI j) (csr.eOff numR) :=
        cntLt_mono_left _ (by omega) _
      unfold sr2bSt at h2; unfold sortPos at hs; omega
  refine ⟨hj, hk, ?_⟩
  unfold sr2bRankE; unfold sortPos at hs; unfold sr2bSt; rw [hk] at hs ⊢; omega

lemma sr2b_sortPos_bucket {e : ℕ} (he : e < csr.eOff numR) :
    sortPos (sr2bKf csr nI) (csr.eOff numR) e =
      sr2bSt csr nI (sr2bKf csr nI e) + sr2bRankE csr nI e := rfl

/-! ## 2. Row lists -/

variable (nI a) in
/-- `E` word pairs of first piece `k` of `(v, p)`. -/
noncomputable def sr2bERow (v k p : ℕ) : List (ℕ × ℕ) :=
  let st := sr2bSt csr nI (v * sr2CP numI nI + p)
  let en := sr2bSt csr nI (v * sr2CP numI nI + p + 1)
  (List.range' (st + k * a) (min (st + k * a + a) en - (st + k * a))).map fun x =>
    ((csr.eI (sr2bInv csr nI x)).val - p * nI, (csr.eD (sr2bInv csr nI x)).val)

variable (nJ b) in
/-- `L` values of cell `q·nJ + j'` inside second piece `m` of `(v, q)`. -/
def sr2bLRow (v m q j' : ℕ) : List ℕ :=
  if q * nJ + j' < numJ then
    let base := sr2bLBase csr nJ v q
    let lo := max (csr.lOff (v * numJ + (q * nJ + j'))) (base + m * b)
    let hi := min (csr.lOff (v * numJ + (q * nJ + j') + 1)) (base + m * b + b)
    (List.range' lo (hi - lo)).map fun x => (μ (csr.L_VAL + x)).toNat
  else []

/-- Membership in a `range'` with a `min` end. -/
lemma sr2b_mem_range'_min {x lo h1 h2 : ℕ} :
    x ∈ List.range' lo (min h1 h2 - lo) ↔ lo ≤ x ∧ x < h1 ∧ x < h2 := by
  rw [List.mem_range'_1]; omega

lemma sr2b_mem_range'_maxmin {x l1 l2 h1 h2 : ℕ} :
    x ∈ List.range' (max l1 l2) (min h1 h2 - max l1 l2) ↔ l1 ≤ x ∧ l2 ≤ x ∧ x < h1 ∧ x < h2 := by
  rw [List.mem_range'_1]; omega

/-- **E row semantics.** -/
lemma sr2bERow_mem (ha : 0 < a) (hnI : 0 < nI) {v : Fin numR} {k p : ℕ}
    (hp : p < sr2CP numI nI) (i' : Fin nI) (d : ZMod (2 ^ w)) :
    (i'.val, d.val) ∈ sr2bERow csr nI a v.val k p ↔
      ∃ i : Fin numI, i.val = p * nI + i'.val ∧ d ∈ inst.E v i ∧ sr2bPE csr nI a v i d = k := by
  unfold sr2bERow
  simp only [List.mem_map, Prod.mk.injEq, sr2b_mem_range'_min]
  constructor
  · rintro ⟨x, ⟨hx1, hx2, hx3⟩, hi, hd⟩
    obtain ⟨hj, hk, hr⟩ := sr2bInv_bucket csr (key := v.val * sr2CP numI nI + p) (by omega) hx3
    set j := sr2bInv csr nI x
    obtain ⟨u, hu, hu1, hu2⟩ := sr2bRow_exists csr hj
    have hkey := sr2bKey_eq csr (nI := nI) (P := sr2CP numI nI) hu hu1 hu2
    unfold sr2bKf at hk; rw [hk] at hkey
    obtain ⟨huv, hpj⟩ := sr2b_key_inj hp (sr2_lt_ceil hnI (csr.eI j).isLt) hkey
    have hge : p * nI ≤ (csr.eI j).val := by
      have := Nat.div_mul_le_self (csr.eI j).val nI; rw [← hpj] at this; exact this
    have hu' : u = v.val := huv.symm
    subst hu'
    refine ⟨csr.eI j, by omega, ?_, ?_⟩
    · have hdd : csr.eD j = d := ZMod.val_injective _ hd
      rw [← hdd]; exact csr.he_sound v j hu1 hu2
    · have hdd : csr.eD j = d := ZMod.val_injective _ hd
      unfold sr2bPE
      rw [← hdd, sr2bPosE_eq csr hu1 hu2, hr]
      have := Nat.div_add_mod (x - sr2bSt csr nI (v.val * sr2CP numI nI + p)) a
      have := Nat.mod_lt (x - sr2bSt csr nI (v.val * sr2CP numI nI + p)) ha
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]; omega
  · rintro ⟨i, hi, hd, hk⟩
    obtain ⟨a1, a2, a3, a4⟩ := sr2bPosE_spec csr hd
    set e := sr2bPosE csr v i d
    have he : e < csr.eOff numR := lt_of_lt_of_le a2 (csr.eOff_mono_le v.isLt le_rfl)
    have hpi : i.val / nI = p := by
      rw [hi]; exact (sr2_div_mod i'.isLt).1
    have hke : sr2bKf csr nI e = (v.val * sr2CP numI nI + p) := by
      unfold sr2bKf; rw [sr2bKey_eq csr v.isLt a1 a2, a3, hpi]
    have hrk := sr2bRankE_lt csr (nI := nI) he
    rw [hke] at hrk
    have hsucc := sr2bSt_succ csr (nI := nI) (v.val * sr2CP numI nI + p)
    unfold sr2bPE at hk
    have h1 := Nat.div_add_mod (sr2bRankE csr nI e) a
    have h2 := Nat.mod_lt (sr2bRankE csr nI e) ha
    rw [hk] at h1
    refine ⟨sortPos (sr2bKf csr nI) (csr.eOff numR) e, ?_, ?_, ?_⟩
    · rw [sr2b_sortPos_bucket csr he, hke, mul_comm k a]; omega
    · rw [sr2bInv_sortPos csr he, a3, hi]; omega
    · rw [sr2bInv_sortPos csr he, a4]

lemma sr2bERow_bound (hnI : 0 < nI) {v : Fin numR} {k p : ℕ} (hp : p < sr2CP numI nI) :
    ∀ x ∈ sr2bERow csr nI a v.val k p, x.1 < nI ∧ x.2 < 2 ^ w := by
  intro x hx
  unfold sr2bERow at hx
  simp only [List.mem_map, sr2b_mem_range'_min] at hx
  obtain ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩ := hx
  obtain ⟨hj, hk, -⟩ := sr2bInv_bucket csr (by omega) hy3
  set j := sr2bInv csr nI y
  obtain ⟨u, hu, hu1, hu2⟩ := sr2bRow_exists csr hj
  have hkey := sr2bKey_eq csr (nI := nI) (P := sr2CP numI nI) hu hu1 hu2
  unfold sr2bKf at hk; rw [hk] at hkey
  obtain ⟨-, hpj⟩ := sr2b_key_inj hp (sr2_lt_ceil hnI (csr.eI j).isLt) hkey
  refine ⟨?_, ZMod.val_lt _⟩
  have := Nat.lt_div_mul_add (a := (csr.eI j).val) hnI
  rw [← hpj] at this; simp only; omega

lemma sr2bERow_nodup (hnI : 0 < nI) {v : Fin numR} {k p : ℕ} (hp : p < sr2CP numI nI) :
    (sr2bERow csr nI a v.val k p).Nodup := by
  unfold sr2bERow
  refine List.Nodup.map_on ?_ List.nodup_range'
  intro x hx y hy hxy
  rw [sr2b_mem_range'_min] at hx hy
  obtain ⟨hjx, hkx, -⟩ := sr2bInv_bucket csr (by omega) hx.2.2
  obtain ⟨hjy, hky, -⟩ := sr2bInv_bucket csr (by omega) hy.2.2
  have rowOf : ∀ j, j < csr.eOff numR →
      sr2bKf csr nI j = v.val * sr2CP numI nI + p →
      csr.eOff v.val ≤ j ∧ j < csr.eOff (v.val + 1) ∧ p * nI ≤ (csr.eI j).val := by
    intro j hj hk
    obtain ⟨u, hu, hu1, hu2⟩ := sr2bRow_exists csr hj
    have hkey := sr2bKey_eq csr (nI := nI) (P := sr2CP numI nI) hu hu1 hu2
    unfold sr2bKf at hk; rw [hk] at hkey
    obtain ⟨huv, hpj⟩ := sr2b_key_inj hp (sr2_lt_ceil hnI (csr.eI j).isLt) hkey
    subst huv
    refine ⟨hu1, hu2, ?_⟩
    have := Nat.div_mul_le_self (csr.eI j).val nI; rw [← hpj] at this; exact this
  obtain ⟨x1, x2, x3⟩ := rowOf _ hjx hkx
  obtain ⟨y1, y2, y3⟩ := rowOf _ hjy hky
  simp only [Prod.mk.injEq] at hxy
  have hI : csr.eI (sr2bInv csr nI x) = csr.eI (sr2bInv csr nI y) := Fin.ext (by omega)
  have hD : csr.eD (sr2bInv csr nI x) = csr.eD (sr2bInv csr nI y) :=
    ZMod.val_injective _ hxy.2
  have hj := csr.he_nodup v _ _ x1 x2 y1 y2 hI hD
  have := (sr2bInv_spec csr (nI := nI) (lt_of_lt_of_le hx.2.2 (cntLt_le _ _ _))).2
  have := (sr2bInv_spec csr (nI := nI) (lt_of_lt_of_le hy.2.2 (cntLt_le _ _ _))).2
  rw [hj] at *; omega

/-- **L row semantics.** -/
lemma sr2bLRow_mem (hnJ : 0 < nJ) (hb : 0 < b)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    {v : Fin numR} {m q : ℕ} (j' : Fin nJ) (l : ZMod (2 ^ w)) :
    l.val ∈ sr2bLRow csr nJ b v.val m q j'.val ↔
      ∃ j : Fin numJ, j.val = q * nJ + j'.val ∧ l ∈ inst.L v j ∧ sr2bPL csr nJ b v j l = m := by
  unfold sr2bLRow
  split_ifs with hj
  · set j : Fin numJ := ⟨q * nJ + j'.val, hj⟩
    have hqj : j.val / nJ = q := (sr2_div_mod j'.isLt).1
    have hcell : v.val * numJ + j.val + 1 ≤ numR * numJ := sr2ma_cell_lt v.isLt j.isLt
    simp only [List.mem_map, sr2b_mem_range'_maxmin]
    constructor
    · rintro ⟨x, ⟨hx1, hx2, hx3, hx4⟩, hl⟩
      have hxr : x < csr.lOff (numR * numJ) :=
        lt_of_lt_of_le hx3 (csr.lOff_mono_le hcell le_rfl)
      obtain ⟨h0, h1⟩ := hLV x hxr
      have hval : μ (csr.L_VAL + x) = (l.val : ℤ) := by rw [← hl]; omega
      have hpos := sr2bPosL_eq csr (v := v) (j := j) hx1 hx3 hval
      refine ⟨j, rfl, (csr.hl_mem_iff v j l).mpr ⟨x, hx1, hx3, hval⟩, ?_⟩
      unfold sr2bPL; rw [hpos, hqj]
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]; omega
    · rintro ⟨j₀, hj₀, hl, hm⟩
      have hjj : j₀ = j := Fin.ext hj₀
      subst hjj
      obtain ⟨a1, a2, a3⟩ := sr2bPosL_spec csr hl
      have hge := sr2bPosL_ge_base csr (nJ := nJ) hl
      unfold sr2bPL at hm
      rw [hqj] at hm hge
      have h1 := Nat.div_add_mod (sr2bPosL csr v j l - sr2bLBase csr nJ v.val q) b
      have h2 := Nat.mod_lt (sr2bPosL csr v j l - sr2bLBase csr nJ v.val q) hb
      rw [hm] at h1
      refine ⟨sr2bPosL csr v j l, ⟨a1, ?_, a2, ?_⟩, ?_⟩
      · rw [mul_comm m b]; omega
      · rw [mul_comm m b]; omega
      · rw [a3, Int.toNat_natCast]
  · simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro j hj'; have := j.isLt; omega

lemma sr2bLRow_bound
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    {v : Fin numR} {m q j' : ℕ} : ∀ x ∈ sr2bLRow csr nJ b v.val m q j', x < 2 ^ w := by
  intro x hx
  unfold sr2bLRow at hx
  split_ifs at hx with hj
  · simp only [List.mem_map, sr2b_mem_range'_maxmin] at hx
    obtain ⟨y, ⟨-, -, hy3, -⟩, rfl⟩ := hx
    have hcell : v.val * numJ + (q * nJ + j') + 1 ≤ numR * numJ := sr2ma_cell_lt v.isLt hj
    obtain ⟨h0, h1⟩ := hLV y (lt_of_lt_of_le hy3 (csr.lOff_mono_le hcell le_rfl))
    have h1' : μ (csr.L_VAL + y) < ((2 ^ w : ℕ) : ℤ) := by push_cast; exact h1
    omega
  · simp at hx

lemma sr2bLRow_sorted
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    {v : Fin numR} {m q j' : ℕ} : (sr2bLRow csr nJ b v.val m q j').Pairwise (· < ·) := by
  unfold sr2bLRow
  split_ifs with hj
  · have hcell : v.val * numJ + (q * nJ + j') + 1 ≤ numR * numJ := sr2ma_cell_lt v.isLt hj
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := max _ _) (n := _))
    intro x y hx hy hxy
    rw [sr2b_mem_range'_maxmin] at hx hy
    have := csr.hl_sorted v ⟨q * nJ + j', hj⟩ x y hx.1 hxy hy.2.2.1
    have := hLV x (lt_of_lt_of_le hx.2.2.1 (csr.lOff_mono_le hcell le_rfl))
    omega
  · exact List.Pairwise.nil

/-! ## 3. The batch lists and the batch CSR -/

variable (S nI nJ a b) in
/-- `E` row list of slot `r` of batch `β`. -/
noncomputable def sr2bBE (β : sr2bIdx csr S nI nJ a b) (r : ℕ) : List (ℕ × ℕ) :=
  if h : r < S then
    match sr2bSlot csr S nI nJ a b β ⟨r, h⟩ with
    | some x => sr2bERow csr nI a x.1.val x.2.1 β.1.1.val
    | none => []
  else []

variable (S nI nJ a b) in
/-- `L` list of cell `idx = r·nJ + j'` of batch `β`. -/
def sr2bBL (β : sr2bIdx csr S nI nJ a b) (idx : ℕ) : List ℕ :=
  if h : idx / nJ < S then
    match sr2bSlot csr S nI nJ a b β ⟨idx / nJ, h⟩ with
    | some x => sr2bLRow csr nJ b x.1.val x.2.2 β.1.2.val (idx % nJ)
    | none => []
  else []

lemma sr2bBE_of_slot {β : sr2bIdx csr S nI nJ a b} {s : Fin S} :
    sr2bBE csr S nI nJ a b β s.val =
      match sr2bSlot csr S nI nJ a b β s with
      | some x => sr2bERow csr nI a x.1.val x.2.1 β.1.1.val
      | none => [] := by
  unfold sr2bBE; rw [dif_pos s.isLt]

lemma sr2bBL_of_slot (hnJ : 0 < nJ) {β : sr2bIdx csr S nI nJ a b} {s : Fin S} (j' : Fin nJ) :
    sr2bBL csr S nI nJ a b β (s.val * nJ + j'.val) =
      match sr2bSlot csr S nI nJ a b β s with
      | some x => sr2bLRow csr nJ b x.1.val x.2.2 β.1.2.val j'.val
      | none => [] := by
  have hd := sr2_div_mod (p := s.val) j'.isLt
  unfold sr2bBL
  rw [dif_pos (by rw [hd.1]; exact s.isLt)]
  have : (⟨(s.val * nJ + j'.val) / nJ, by rw [hd.1]; exact s.isLt⟩ : Fin S) = s := Fin.ext hd.1
  rw [this, hd.2]

/-- **The batch CSR.** Memory holding the sub-table, the prefix-sum offsets and the concatenated
batch lists `sr2bBE`, `sr2bBL` is a valid CSR of the batch instance. -/
noncomputable def sr2bBatchCsr (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a)
    (hb : 0 < b)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    (β : sr2bIdx csr S nI nJ a b) (μ' : ℕ → ℤ) (TT EO EI ED LO LV : ℕ)
    (hT : ∀ (i : Fin nI) (j : Fin nJ), μ' (TT + i.val * nJ + j.val) =
      ((sr2BatchT (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β i j).val : ℤ))
    (hEO : ∀ r ≤ S, μ' (EO + r) = (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r : ℤ))
    (hEW : ∀ r < S, ∀ t (ht : t < (sr2bBE csr S nI nJ a b β r).length),
      μ' (EI + (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r + t)) =
        (((sr2bBE csr S nI nJ a b β r)[t]'ht).1 : ℤ) ∧
      μ' (ED + (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r + t)) =
        (((sr2bBE csr S nI nJ a b β r)[t]'ht).2 : ℤ))
    (hLO : ∀ idx ≤ S * nJ,
      μ' (LO + idx) = (sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) idx : ℤ))
    (hLW : ∀ idx < S * nJ, ∀ t (ht : t < (sr2bBL csr S nI nJ a b β idx).length),
      μ' (LV + (sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) idx + t)) =
        (((sr2bBL csr S nI nJ a b β idx)[t]'ht) : ℤ)) :
    SrListCsr (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β) μ' :=
  sr2bCsrOfLists _ μ' TT EO EI ED LO LV (sr2bBE csr S nI nJ a b β)
    (sr2bBL csr S nI nJ a b β) hnI hT hEO hEW
    (by
      intro r hr x hx
      rw [show r = (⟨r, hr⟩ : Fin S).val from rfl, sr2bBE_of_slot] at hx
      split at hx
      · exact sr2bERow_bound csr hnI β.1.1.isLt _ hx
      · simp at hx)
    (by
      intro s
      rw [sr2bBE_of_slot]
      split
      · exact sr2bERow_nodup csr hnI β.1.1.isLt
      · exact List.nodup_nil)
    (by
      intro s i' d
      change _ ↔ d ∈ sr2BatchE (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β s i'
      rw [mem_sr2BatchE, sr2bBE_of_slot]
      change _ ↔ ∃ x i, sr2bSlot csr S nI nJ a b β s = some x ∧ _
      cases hx : sr2bSlot csr S nI nJ a b β s with
      | none => simp
      | some x =>
        simp only [Option.some.injEq, exists_eq_left']
        rw [sr2bERow_mem csr ha hnI β.1.1.isLt]
        simp only [sr2Glob_eq_some]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨x, i, rfl, h1, h2, h3⟩
        · rintro ⟨x', i, rfl, h1, h2, h3⟩; exact ⟨i, h1, h2, h3⟩)
    hLO hLW
    (by
      intro idx hidx x hx
      unfold sr2bBL at hx
      split_ifs at hx with h
      · split at hx
        · exact sr2bLRow_bound csr hLV _ hx
        · simp at hx
      · simp at hx)
    (by
      intro idx hidx
      unfold sr2bBL
      split_ifs with h
      · split
        · exact sr2bLRow_sorted csr hLV
        · exact List.Pairwise.nil
      · exact List.Pairwise.nil)
    (by
      intro s j' l
      change _ ↔ l ∈ sr2BatchL (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β s j'
      rw [mem_sr2BatchL, sr2bBL_of_slot csr hnJ j']
      change _ ↔ ∃ x j, sr2bSlot csr S nI nJ a b β s = some x ∧ _
      cases hx : sr2bSlot csr S nI nJ a b β s with
      | none => simp
      | some x =>
        simp only [Option.some.injEq, exists_eq_left']
        rw [sr2bLRow_mem csr hnJ hb hLV]
        simp only [sr2Glob_eq_some]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨x, i, rfl, h1, h2, h3⟩
        · rintro ⟨x', i, rfl, h1, h2, h3⟩; exact ⟨i, h1, h2, h3⟩)

end Lists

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
# W7 RAM, step 1: the sub-table and the mask of an interval pair (`ModSr2BatchRamSub`)

For the interval pair with offsets `OI = p·nI`, `OJ = q·nJ`, `sr2bSubStmt` writes the `nI × nJ`
buffers

* `BT[i'·nJ + j'] = T[(OI+i')·numJ + (OJ+j')]` if `OI + i' < numI ∧ OJ + j' < numJ`, else `0`;
* `BM[i'·nJ + j'] = 1` if in range and the mask cell `MASK + (OI+i')·mI + (OJ+j')·mJ` holds `1`,
  else `0`.

There is no division: the range tests are comparisons. `sr2bSub_ends` is the RAM contract
(template: `sr2maTable_ends`), `sr2bSub_T`/`sr2bSub_M` read the result back as the batch table
`sr2BatchT` and the child mask layout of `sr2BatchMask`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Cell values and memory -/

/-- New table cell `c = i'·nJ + j'`. -/
def sr2bSubT (μ : ℕ → ℤ) (nJ numI numJ TT OI OJ c : ℕ) : ℤ :=
  if OI + c / nJ < numI ∧ OJ + c % nJ < numJ then
    μ (TT + (OI + c / nJ) * numJ + (OJ + c % nJ)) else 0

/-- New mask cell `c = i'·nJ + j'`. -/
def sr2bSubM (μ : ℕ → ℤ) (nJ numI numJ MASK mI mJ OI OJ c : ℕ) : ℤ :=
  if OI + c / nJ < numI ∧ OJ + c % nJ < numJ ∧
      μ (MASK + (OI + c / nJ) * mI + (OJ + c % nJ) * mJ) = 1 then 1 else 0

/-- Memory after writing the first `c` cells of both buffers. -/
def sr2bSubMem (μ : ℕ → ℤ) (nJ numI numJ TT MASK mI mJ OI OJ BT BM c : ℕ) : ℕ → ℤ :=
  fun x => if BT ≤ x ∧ x < BT + c then sr2bSubT μ nJ numI numJ TT OI OJ (x - BT)
    else if BM ≤ x ∧ x < BM + c then sr2bSubM μ nJ numI numJ MASK mI mJ OI OJ (x - BM)
    else μ x

lemma sr2bSubMem_zero (μ : ℕ → ℤ) (nJ numI numJ TT MASK mI mJ OI OJ BT BM : ℕ) :
    sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM 0 = μ := by
  funext x; simp only [sr2bSubMem]; split_ifs <;> first | rfl | omega

lemma sr2bSubMem_succ (μ : ℕ → ℤ) (nJ numI numJ TT MASK mI mJ OI OJ BT BM c : ℕ)
    (hd : BT + c < BM ∨ BM + c + 1 ≤ BT) (hd' : BM + c < BT ∨ BT + c + 1 ≤ BM) :
    Function.update (Function.update (sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM c)
        (BT + c) (sr2bSubT μ nJ numI numJ TT OI OJ c)) (BM + c)
        (sr2bSubM μ nJ numI numJ MASK mI mJ OI OJ c) =
      sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM (c + 1) := by
  funext x
  by_cases e2 : x = BM + c
  · subst e2; rw [Function.update_self]; simp only [sr2bSubMem]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [Function.update_of_ne e2]
  by_cases e1 : x = BT + c
  · subst e1; rw [Function.update_self]; simp only [sr2bSubMem]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [Function.update_of_ne e1]
  simp only [sr2bSubMem]
  split_ifs <;> first | rfl | omega

lemma sr2bSubMem_out {μ : ℕ → ℤ} {nJ numI numJ TT MASK mI mJ OI OJ BT BM c x : ℕ}
    (h1 : x < BT ∨ BT + c ≤ x) (h2 : x < BM ∨ BM + c ≤ x) :
    sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM c x = μ x := by
  simp only [sr2bSubMem]; split_ifs <;> first | rfl | omega

/-! ## 2. The statement -/

/-- Locals: `1: nI, 2: nJ, 3: numI, 4: numJ, 5: TT, 6: MASK, 7: mI, 8: mJ, 9: OI, 10: OJ,
11: BT, 12: BM`; scratch `13: i'`, `14: j'`. -/
def sr2bSubCell : Stmt :=
  .ite (v 9 +' v 13 <' v 3)
    (.ite (v 10 +' v 14 <' v 4)
      (.store (v 11 +' v 13 *' v 2 +' v 14) (M (v 5 +' (v 9 +' v 13) *' v 4 +' (v 10 +' v 14))) ;;
       .ite (M (v 6 +' (v 9 +' v 13) *' v 7 +' (v 10 +' v 14) *' v 8) =' k 1)
         (.store (v 12 +' v 13 *' v 2 +' v 14) (k 1))
         (.store (v 12 +' v 13 *' v 2 +' v 14) (k 0)))
      (.store (v 11 +' v 13 *' v 2 +' v 14) (k 0) ;; .store (v 12 +' v 13 *' v 2 +' v 14) (k 0)))
    (.store (v 11 +' v 13 *' v 2 +' v 14) (k 0) ;; .store (v 12 +' v 13 *' v 2 +' v 14) (k 0))

def sr2bSubStmt : Stmt :=
  .set 13 (k 0) ;;
  .while (v 13 <' v 1)
    (.set 14 (k 0) ;;
     .while (v 14 <' v 2) (sr2bSubCell ;; .set 14 (v 14 +' k 1)) ;;
     .set 13 (v 13 +' k 1))

def sr2bSubSteps (nI nJ : ℕ) : ℕ := 120 * (nI * nJ) + 20 * nI + 10

/-- Layout of the sub-table stage. -/
structure Sr2bSubLay (lim : Limits) (nI nJ numI numJ TT MASK mI mJ BT BM : ℕ) : Prop where
  spBT : BT + nI * nJ ≤ lim.space
  spBM : BM + nI * nJ ≤ lim.space
  spT : TT + numI * numJ ≤ lim.space
  spM : ∀ i < numI, ∀ j < numJ, MASK + i * mI + j * mJ < lim.space
  dBB : BT + nI * nJ ≤ BM ∨ BM + nI * nJ ≤ BT
  dTB : TT + numI * numJ ≤ BT ∨ BT + nI * nJ ≤ TT
  dTM : TT + numI * numJ ≤ BM ∨ BM + nI * nJ ≤ TT
  dMB : ∀ i < numI, ∀ j < numJ, MASK + i * mI + j * mJ < BT ∨ BT + nI * nJ ≤ MASK + i * mI + j * mJ
  dMM : ∀ i < numI, ∀ j < numJ, MASK + i * mI + j * mJ < BM ∨ BM + nI * nJ ≤ MASK + i * mI + j * mJ
  hsw : (lim.space : ℤ) ≤ lim.word
  hw1 : (1 : ℤ) ≤ lim.word
  hnI : (nI : ℤ) ≤ lim.word
  hnJ : (nJ : ℤ) ≤ lim.word
  hnumI : ((numI + nI : ℕ) : ℤ) ≤ lim.word
  hnumJ : ((numJ + nJ : ℕ) : ℤ) ≤ lim.word

set_option maxHeartbeats 2000000 in
lemma sr2bSubCell_ends {lim : Limits} {P : Program} {d : ℕ}
    {nI nJ numI numJ TT MASK mI mJ OI OJ BT BM i j : ℕ} {loc μ0 μ : ℕ → ℤ}
    (L : Sr2bSubLay lim nI nJ numI numJ TT MASK mI mJ BT BM) (hOI : OI ≤ numI) (hOJ : OJ ≤ numJ)
    (hi : i < nI) (hj : j < nJ)
    (h1 : loc 1 = (nI : ℤ)) (h2 : loc 2 = (nJ : ℤ)) (h3 : loc 3 = (numI : ℤ))
    (h4 : loc 4 = (numJ : ℤ)) (h5 : loc 5 = (TT : ℤ)) (h6 : loc 6 = (MASK : ℤ))
    (h7 : loc 7 = (mI : ℤ)) (h8 : loc 8 = (mJ : ℤ)) (h9 : loc 9 = (OI : ℤ))
    (h10 : loc 10 = (OJ : ℤ)) (h11 : loc 11 = (BT : ℤ)) (h12 : loc 12 = (BM : ℤ))
    (h13 : loc 13 = (i : ℤ)) (h14 : loc 14 = (j : ℤ))
    (hμ : μ = sr2bSubMem μ0 nJ numI numJ TT MASK mI mJ OI OJ BT BM (i * nJ + j)) :
    Ends lim P d sr2bSubCell ⟨loc, μ⟩ 80 fun σ =>
      σ = ⟨loc, sr2bSubMem μ0 nJ numI numJ TT MASK mI mJ OI OJ BT BM (i * nJ + j + 1)⟩ := by
  have hc : i * nJ + j < nI * nJ := sr2ma_cell_lt hi hj
  have hcd := sr2ma_cell_div (i := i) hj
  have hcm := sr2ma_cell_mod (i := i) hj
  have hsw := L.hsw
  have hw1 := L.hw1
  have dBB := L.dBB
  have spBT := L.spBT
  have spBM := L.spBM
  set c := i * nJ + j with hcdef
  have aBT : SrGives lim ⟨loc, μ⟩ (v 11 +' v 13 *' v 2 +' v 14) ((BT + c : ℕ) : ℤ) := by
    have := sr_gv_addN (sr_gv_addN (sr_gv_var (μ := μ) (lim := lim) h11)
      (sr_gv_mulN (sr_gv_var h13) (sr_gv_var h2) (by omega)) (by omega)) (sr_gv_var h14) (by omega)
    rwa [Nat.add_assoc] at this
  have aBM : ∀ μ' : ℕ → ℤ, SrGives lim ⟨loc, μ'⟩ (v 12 +' v 13 *' v 2 +' v 14) ((BM + c : ℕ) : ℤ) := by
    intro μ'
    have := sr_gv_addN (sr_gv_addN (sr_gv_var (μ := μ') (lim := lim) h12)
      (sr_gv_mulN (sr_gv_var h13) (sr_gv_var h2) (by omega)) (by omega)) (sr_gv_var h14) (by omega)
    rwa [Nat.add_assoc] at this
  have hd1 : BT + c < BM ∨ BM + c + 1 ≤ BT := by omega
  have hd2 : BM + c < BT ∨ BT + c + 1 ≤ BM := by omega
  have hnumI := L.hnumI
  have hnumJ := L.hnumJ
  have cI : SrGives lim ⟨loc, μ⟩ (v 9 +' v 13) ((OI + i : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var h9) (sr_gv_var h13) (by push_cast; omega)
  have cJ : ∀ μ' : ℕ → ℤ, SrGives lim ⟨loc, μ'⟩ (v 10 +' v 14) ((OJ + j : ℕ) : ℤ) :=
    fun μ' => sr_gv_addN (sr_gv_var h10) (sr_gv_var h14) (by push_cast; omega)
  -- the outside branch: both cells 0
  have outB : ¬ (OI + i < numI ∧ OJ + j < numJ) →
      Ends lim P d (.store (v 11 +' v 13 *' v 2 +' v 14) (k 0) ;;
        .store (v 12 +' v 13 *' v 2 +' v 14) (k 0)) ⟨loc, μ⟩ 40 fun σ =>
        σ = ⟨loc, sr2bSubMem μ0 nJ numI numJ TT MASK mI mJ OI OJ BT BM (c + 1)⟩ := by
    intro hno
    refine sr_storeThen (BT + c) 0 ?_ ⟨aBT, sr_gv_const (c := 0) (by omega), by omega⟩
      (by light_time)
    refine sr_store (BM + c) 0 ?_ ⟨aBM _, sr_gv_const (c := 0) (by omega), by omega⟩
      (by light_time)
    rw [← sr2bSubMem_succ _ _ _ _ _ _ _ _ _ _ _ _ _ hd1 hd2, ← hμ]
    have eT : sr2bSubT μ0 nJ numI numJ TT OI OJ c = 0 := by
      unfold sr2bSubT; rw [hcd, hcm, if_neg hno]
    have eM : sr2bSubM μ0 nJ numI numJ MASK mI mJ OI OJ c = 0 := by
      unfold sr2bSubM; rw [hcd, hcm, if_neg (by tauto)]
    rw [eT, eM]
  unfold sr2bSubCell
  refine Ends.ite 70 ⟨cI.1, trivial⟩ (fun hyI => ?_) (fun hnI => ?_) (by simp only [Cond.cost, Expr.cost]; omega)
  · have hI : OI + i < numI := by
      have := hyI; simp only [Cond.Holds, Expr.val, Op.eval, h3, h9, h13] at this; omega
    refine Ends.ite 60 ⟨(cJ μ).1, trivial⟩ (fun hyJ => ?_) (fun hnJ => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hJ : OJ + j < numJ := by
        have := hyJ; simp only [Cond.Holds, Expr.val, Op.eval, h4, h10, h14] at this; omega
      have hcellT : (OI + i) * numJ + (OJ + j) < numI * numJ := sr2ma_cell_lt hI hJ
      have spT := L.spT
      have dTB := L.dTB
      have dTM := L.dTM
      have aT : SrGives lim ⟨loc, μ⟩ (v 5 +' (v 9 +' v 13) *' v 4 +' (v 10 +' v 14))
          ((TT + (OI + i) * numJ + (OJ + j) : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var h5) (sr_gv_mulN cI (sr_gv_var h4) (by omega))
          (by omega)) (cJ μ) (by omega)
      have vT : μ (TT + (OI + i) * numJ + (OJ + j)) = μ0 (TT + (OI + i) * numJ + (OJ + j)) := by
        rw [hμ]; exact sr2bSubMem_out (by omega) (by omega)
      have eT : sr2bSubT μ0 nJ numI numJ TT OI OJ c = μ0 (TT + (OI + i) * numJ + (OJ + j)) := by
        unfold sr2bSubT; rw [hcd, hcm, if_pos ⟨hI, hJ⟩]
      refine sr_storeThen (BT + c) (μ0 (TT + (OI + i) * numJ + (OJ + j))) ?_
        ⟨aBT, sr_gv_load aT (by omega) vT, by omega⟩ (by light_time)
      set μ1 := Function.update μ (BT + c) (μ0 (TT + (OI + i) * numJ + (OJ + j)))
      have spM := L.spM _ hI _ hJ
      have dMB := L.dMB _ hI _ hJ
      have dMM := L.dMM _ hI _ hJ
      have aM : SrGives lim ⟨loc, μ1⟩ (v 6 +' (v 9 +' v 13) *' v 7 +' (v 10 +' v 14) *' v 8)
          ((MASK + (OI + i) * mI + (OJ + j) * mJ : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var h6) (sr_gv_mulN (sr_gv_addN (sr_gv_var h9)
          (sr_gv_var h13) (by push_cast; omega)) (sr_gv_var h7) (by omega)) (by omega))
          (sr_gv_mulN (cJ μ1) (sr_gv_var h8) (by omega)) (by omega)
      have vM : μ1 (MASK + (OI + i) * mI + (OJ + j) * mJ) =
          μ0 (MASK + (OI + i) * mI + (OJ + j) * mJ) := by
        show Function.update μ (BT + c) _ _ = _
        rw [Function.update_of_ne (by omega), hμ]; exact sr2bSubMem_out (by omega) (by omega)
      have gM := sr_gv_load aM spM vM
      have fin : ∀ z : ℕ, z ≤ 1 → (z : ℤ) = sr2bSubM μ0 nJ numI numJ MASK mI mJ OI OJ c →
          Ends lim P d (.store (v 12 +' v 13 *' v 2 +' v 14) (k z)) ⟨loc, μ1⟩ 22 fun σ =>
            σ = ⟨loc, sr2bSubMem μ0 nJ numI numJ TT MASK mI mJ OI OJ BT BM (c + 1)⟩ := by
        intro z hz1 hz
        refine sr_store (BM + c) (z : ℤ) ?_ ⟨aBM _, sr_gv_const (by omega), by omega⟩
          (by simp [Expr.cost])
        rw [← sr2bSubMem_succ _ _ _ _ _ _ _ _ _ _ _ _ _ hd1 hd2, ← hμ, eT, ← hz]
      refine Ends.ite 22 ⟨gM.1, (sr_gv_const (c := 1) hw1).1⟩ (fun hy => ?_) (fun hn => ?_)
        (by simp only [Cond.cost, Expr.cost]; omega)
      · have hy' : μ0 (MASK + (OI + i) * mI + (OJ + j) * mJ) = 1 := by
          have := hy; simp only [Cond.Holds] at this; rw [gM.2] at this; simpa using this
        exact fin 1 le_rfl (by unfold sr2bSubM; rw [hcd, hcm, if_pos ⟨hI, hJ, hy'⟩]; rfl)
      · have hn' : μ0 (MASK + (OI + i) * mI + (OJ + j) * mJ) ≠ 1 := by
          have := hn; simp only [Cond.Holds] at this; rw [gM.2] at this; simpa using this
        exact fin 0 (by omega) (by unfold sr2bSubM; rw [hcd, hcm, if_neg (by tauto)]; rfl)
    · have hJ : ¬ OJ + j < numJ := by
        have := hnJ; simp only [Cond.Holds, Expr.val, Op.eval, h4, h10, h14] at this; omega
      exact (outB (by tauto)).mono (by omega) fun _ h => h
  · have hI : ¬ OI + i < numI := by
      have := hnI; simp only [Cond.Holds, Expr.val, Op.eval, h3, h9, h13] at this; omega
    exact (outB (by tauto)).mono (by omega) fun _ h => h

set_option maxHeartbeats 1000000 in
/-- **RAM contract of the sub-table stage.** -/
theorem sr2bSub_ends {lim : Limits} {P : Program} {d : ℕ}
    {nI nJ numI numJ TT MASK mI mJ OI OJ BT BM : ℕ} {loc μ : ℕ → ℤ}
    (L : Sr2bSubLay lim nI nJ numI numJ TT MASK mI mJ BT BM) (hOI : OI ≤ numI) (hOJ : OJ ≤ numJ)
    (h1 : loc 1 = (nI : ℤ)) (h2 : loc 2 = (nJ : ℤ)) (h3 : loc 3 = (numI : ℤ))
    (h4 : loc 4 = (numJ : ℤ)) (h5 : loc 5 = (TT : ℤ)) (h6 : loc 6 = (MASK : ℤ))
    (h7 : loc 7 = (mI : ℤ)) (h8 : loc 8 = (mJ : ℤ)) (h9 : loc 9 = (OI : ℤ))
    (h10 : loc 10 = (OJ : ℤ)) (h11 : loc 11 = (BT : ℤ)) (h12 : loc 12 = (BM : ℤ)) :
    Ends lim P d sr2bSubStmt ⟨loc, μ⟩ (sr2bSubSteps nI nJ) fun σ =>
      (∀ r < 13, σ.loc r = loc r) ∧
      σ.mem = sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM (nI * nJ) := by
  have hw1 := L.hw1
  have hnI := L.hnI
  have hnJ := L.hnJ
  unfold sr2bSubStmt sr2bSubSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ nI ∧ (∀ r < 13, σ.loc r = loc r) ∧ σ.loc 13 = (i : ℤ) ∧
    σ.mem = sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM (i * nJ)
  refine Ends.whileConst I nI (88 * nJ + 14)
    ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 13)], by simp,
      by simp [sr2bSubMem_zero]⟩ ?_ ?_ ?_
  · intro i ⟨loci, μi⟩ hi ⟨_, hloci, h13i, hμi⟩
    dsimp only at hloci h13i hμi
    have h1i : loci 1 = (nI : ℤ) := by rw [hloci 1 (by omega), h1]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13i, h1i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    let J (j : ℕ) (σ : State) : Prop :=
      j ≤ nJ ∧ (∀ r < 13, σ.loc r = loc r) ∧ σ.loc 13 = (i : ℤ) ∧ σ.loc 14 = (j : ℤ) ∧
      σ.mem = sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM (i * nJ + j)
    refine sr_next (nJ * (3 + 1 + 84) + (3 + 1))
      (Ends.whileConst (Q := J nJ) J nJ 84
        ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hloci r hr],
          by simp [h13i], by simp, by simp [hμi]⟩ ?_ ?_ le_rfl)
      (by light_time) fun ⟨locf, μf⟩ ⟨_, hlocf, h13f, _, hμf⟩ => ?_
    · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h13j, h14j, hμj⟩
      dsimp only at hlocj h13j h14j hμj
      have g : ∀ r, r < 13 → locj r = loc r := hlocj
      have h2j : locj 2 = (nJ : ℤ) := by rw [g 2 (by omega), h2]
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14j, h2j]; omega, ?_⟩
      refine sr_next 80 (sr2bSubCell_ends L hOI hOJ hi hj (by rw [g 1 (by omega), h1]) h2j
        (by rw [g 3 (by omega), h3]) (by rw [g 4 (by omega), h4]) (by rw [g 5 (by omega), h5])
        (by rw [g 6 (by omega), h6]) (by rw [g 7 (by omega), h7]) (by rw [g 8 (by omega), h8])
        (by rw [g 9 (by omega), h9]) (by rw [g 10 (by omega), h10])
        (by rw [g 11 (by omega), h11]) (by rw [g 12 (by omega), h12]) h13j h14j hμj)
        (by omega) fun σ' hσ' => ?_
      subst hσ'
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var h14j) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      exact ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocj r hr],
        by simp [h13j], by simp, by simp [Nat.add_assoc]⟩
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, h14f, _⟩ := hJ
      dsimp only at hlocf h14f
      have h2f : locf 2 = (nJ : ℤ) := by rw [hlocf 2 (by omega), h2]
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, h2f]; omega, hJ⟩
    · dsimp only at hlocf h13f hμf
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var h13f) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 13), hlocf r hr],
        by simp, ?_⟩
      dsimp only
      rw [hμf, Nat.succ_mul]
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h13f, hμf⟩ := hI
    dsimp only at hlocf h13f hμf
    have h1f : locf 1 = (nI : ℤ) := by rw [hlocf 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13f, h1f]; omega, hlocf, hμf⟩
  · simp only [Cond.cost, Expr.cost]
    have : nI * (1 + 1 + 1 + 1 + (88 * nJ + 14)) = 88 * (nI * nJ) + 18 * nI := by ring
    omega

/-! ## 3. Reading the result back -/

section Read
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {S nI nJ a b : ℕ}
  {ι : Type}

/-- The table buffer is the batch table. -/
lemma sr2bSub_T {μ0 : ℕ → ℤ} {TT MASK mI mJ BT BM : ℕ}
    (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι)
    (hT0 : ∀ (i : Fin numI) (j : Fin numJ), μ0 (TT + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (i' : Fin nI) (j' : Fin nJ) :
    sr2bSubT μ0 nJ numI numJ TT (plan.bP β * nI) (plan.bQ β * nJ) (i'.val * nJ + j'.val) =
      ((sr2BatchT plan β i' j').val : ℤ) := by
  unfold sr2bSubT sr2BatchT
  rw [sr2ma_cell_div j'.isLt, sr2ma_cell_mod j'.isLt]
  unfold sr2Glob
  by_cases hI : plan.bP β * nI + i'.val < numI
  · by_cases hJ : plan.bQ β * nJ + j'.val < numJ
    · rw [if_pos ⟨hI, hJ⟩, dif_pos hI, dif_pos hJ]
      exact hT0 ⟨_, hI⟩ ⟨_, hJ⟩
    · rw [if_neg (by tauto), dif_neg hJ]
      split
      · next h => exact absurd h (by simp)
      · simp
  · rw [if_neg (by tauto), dif_neg hI]; simp

/-- The mask buffer is the batch mask in the child layout (`1` enabled, `0` disabled). -/
lemma sr2bSub_M {μ0 : ℕ → ℤ} {MASK mI mJ : ℕ}
    (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (i' : Fin nI) (j' : Fin nJ) :
    sr2bSubM μ0 nJ numI numJ MASK mI mJ (plan.bP β * nI) (plan.bQ β * nJ) (i'.val * nJ + j'.val) =
      if sr2BatchMask plan (sr2maMemMask μ0 MASK mI mJ) β i' j' then 1 else 0 := by
  unfold sr2bSubM sr2BatchMask
  rw [sr2ma_cell_div j'.isLt, sr2ma_cell_mod j'.isLt]
  unfold sr2Glob
  by_cases hI : plan.bP β * nI + i'.val < numI
  · by_cases hJ : plan.bQ β * nJ + j'.val < numJ
    · rw [dif_pos hI, dif_pos hJ]
      simp only [sr2maMemMask, hI, hJ, true_and, decide_eq_true_eq]
    · rw [if_neg (by tauto), dif_neg hJ]
      split
      · next h => exact absurd h (by simp)
      · simp
  · rw [if_neg (by tauto), dif_neg hI]; simp

end Read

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
# W7 RAM, step 2a: keys of the `E` positions and the bucket sort (`ModSr2BatchRamKey`)

Three pieces, run once before the batch loop:

1. `sr2bDivStmt`: `DIVT[i] = i / nI` for `i < numI` (two counters, no division);
2. `sr2bKeyStmt`: for every row `v` and CSR position `e ∈ [eOff v, eOff (v+1))`,
   `KEY[e] = v·P + DIVT[E_I[e]]` (`= sr2bKf csr nI e`) and `SRC[e] = e`;
3. a call of the library `countSort` (`countSort_meets`) on the `eOff numR` items of `SRC` with the
   keys in `KEY`: afterwards `DST[sortPos kf N e] = e` and `CNT[t] = cntLt kf t N`, i.e. the
   bucket of `(v, p)` is `[sr2bSt (v·P + p), sr2bSt (v·P + p + 1))` and `DST[x] = sr2bInv x`.

Locals: `0: numR, 1: numI, 2: nI, 3: P, 4: E_OFF, 5: E_I, 6: DIVT, 7: KEY, 8: SRC`;
scratch `9..13`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. The division table -/

def sr2bDivStmt : Stmt :=
  .set 9 (k 0) ;; .set 10 (k 0) ;; .set 11 (k 0) ;;
  .while (v 9 <' v 1)
    (.store (v 6 +' v 9) (v 10) ;;
     .set 11 (v 11 +' k 1) ;;
     .ite (v 11 =' v 2) (.set 11 (k 0) ;; .set 10 (v 10 +' k 1)) .skip ;;
     .set 9 (v 9 +' k 1))

lemma sr2b_divmod_succ {i n : ℕ} (hn : 0 < n) :
    (i % n + 1 = n → (i + 1) / n = i / n + 1 ∧ (i + 1) % n = 0) ∧
    (i % n + 1 ≠ n → (i + 1) / n = i / n ∧ (i + 1) % n = i % n + 1) := by
  have h1 := Nat.div_add_mod i n
  have h2 := Nat.mod_lt i hn
  constructor
  · intro h
    have e : i + 1 = n * (i / n + 1) + 0 := by rw [Nat.mul_add, mul_one]; omega
    exact ⟨by rw [e, Nat.add_zero, Nat.mul_div_cancel_left _ hn],
      by rw [e, Nat.add_zero, Nat.mul_mod_right]⟩
  · intro h
    have e : i + 1 = (i % n + 1) + n * (i / n) := by omega
    have hlt : i % n + 1 < n := by omega
    refine ⟨?_, ?_⟩
    · rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt, Nat.zero_add]
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

set_option maxHeartbeats 1000000 in
lemma sr2bDiv_ends {lim : Limits} {P : Program} {d numI nI DIVT : ℕ} {loc μ : ℕ → ℤ}
    (hnI : 0 < nI) (h1 : loc 1 = (numI : ℤ)) (h2 : loc 2 = (nI : ℤ)) (h6 : loc 6 = (DIVT : ℤ))
    (hsp : DIVT + numI ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((numI + nI + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2bDivStmt ⟨loc, μ⟩ (30 * numI + 20) fun σ =>
      (∀ r, (r < 9 ∨ 13 < r) → σ.loc r = loc r) ∧ σ.mem = wrote μ DIVT (fun i => ((i / nI : ℕ) : ℤ)) numI := by
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold sr2bDivStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ numI ∧ (∀ r, (r < 9 ∨ 13 < r) → σ.loc r = loc r) ∧ σ.loc 9 = (i : ℤ) ∧ σ.loc 10 = ((i / nI : ℕ) : ℤ) ∧
      σ.loc 11 = ((i % nI : ℕ) : ℤ) ∧ σ.mem = wrote μ DIVT (fun i => ((i / nI : ℕ) : ℤ)) i
  refine (Ends.whileConst (T := 30 * numI + 8) (Q := I numI) I numI 26
    ⟨Nat.zero_le _, fun r hr => by
      simp [Function.update_of_ne (show r ≠ 9 by omega), Function.update_of_ne (show r ≠ 10 by omega),
        Function.update_of_ne (show r ≠ 11 by omega)],
      by simp [Function.update_of_ne (show (9 : ℕ) ≠ 10 by omega),
        Function.update_of_ne (show (9 : ℕ) ≠ 11 by omega)],
      by simp [Function.update_of_ne (show (10 : ℕ) ≠ 11 by omega)], by simp, wrote_zero.symm⟩
    ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)).mono (by simp only [Expr.cost, Light.k, Light.v]; omega) fun σ h => ⟨h.2.1, h.2.2.2.2.2⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, h9, h10, h11, hμ⟩
    dsimp only at hloc h9 h10 h11 hμ
    subst hμ
    have h1i : loci 1 = (numI : ℤ) := by rw [hloc 1 (by omega), h1]
    have h2i : loci 2 = (nI : ℤ) := by rw [hloc 2 (by omega), h2]
    have h6i : loci 6 = (DIVT : ℤ) := by rw [hloc 6 (by omega), h6]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9, h1i]; omega, ?_⟩
    have hdl : i / nI ≤ i := Nat.div_le_self i nI
    have hml := Nat.mod_lt i hnI
    refine sr_storeThen (DIVT + i) ((i / nI : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var h6i) (sr_gv_var h9) (by omega), sr_gv_var h10, by omega⟩
      (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
    rw [wrote_succ]
    refine sr_setThen ((i % nI + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h11) (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
    set l1 := Function.update loci 11 ((i % nI + 1 : ℕ) : ℤ)
    have hds := sr2b_divmod_succ (i := i) hnI
    have hc : (v 11 =' v 2).Holds ⟨l1, wrote μ DIVT (fun i => ((i / nI : ℕ) : ℤ)) (i + 1)⟩ ↔
        i % nI + 1 = nI := by
      simp only [Cond.Holds, Expr.val, l1, Function.update_self,
        Function.update_of_ne (show (2 : ℕ) ≠ 11 by omega), h2i]; omega
    refine sr_next 12 (Q1 := fun σ => σ.mem = wrote μ DIVT (fun i => ((i / nI : ℕ) : ℤ)) (i + 1) ∧
        (∀ r, (r < 9 ∨ 13 < r) → σ.loc r = loc r) ∧ σ.loc 9 = (i : ℤ) ∧ σ.loc 10 = (((i + 1) / nI : ℕ) : ℤ) ∧
        σ.loc 11 = (((i + 1) % nI : ℕ) : ℤ))
      (Ends.ite 8 ⟨trivial, trivial⟩ (fun hy => ?_) (fun hn => ?_)
        (by simp only [Cond.cost, Expr.cost]; omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega) ?_
    · have hy' := hc.mp hy
      refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
      refine sr_set ((i / nI + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
        simp [l1, Function.update_of_ne (show (10 : ℕ) ≠ 11 by omega), h10]))
        (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
      refine ⟨rfl, fun r hr => ?_, ?_, ?_, ?_⟩
      · simp [l1, Function.update_of_ne (show r ≠ 10 by omega),
          Function.update_of_ne (show r ≠ 11 by omega), hloc r hr]
      · simp [l1, h9]
      · simp [(hds.1 hy').1]
      · simp [(hds.1 hy').2]
    · have hn' : i % nI + 1 ≠ nI := fun h => hn (hc.mpr h)
      refine Ends.skip ⟨rfl, fun r hr => ?_, ?_, ?_, ?_⟩
      · simp [l1, Function.update_of_ne (show r ≠ 11 by omega), hloc r hr]
      · simp [l1, h9]
      · simp [l1, (hds.2 hn').1, h10]
      · simp [l1, (hds.2 hn').2]
    · rintro ⟨l2, μ2⟩ ⟨hμ2, hl2, h92, h102, h112⟩
      dsimp only at hμ2 hl2 h92 h102 h112
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var h92) (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost, Cond.cost, Light.k, Light.v, Light.M]; omega)
      refine ⟨by omega, fun r hr => ?_, by simp, ?_, ?_, hμ2⟩
      · simp [Function.update_of_ne (show r ≠ 9 by omega), hl2 r hr]
      · simp [h102]
      · simp [h112]
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hloc, h9, _⟩ := hI
    dsimp only at hloc h9
    have h1f : locf 1 = (numI : ℤ) := by rw [hloc 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9, h1f]; omega, hI⟩

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 2. Keys -/

def sr2bKeyStmt : Stmt :=
  .set 9 (k 0) ;;
  .while (v 9 <' v 0)
    (.set 12 (M (v 4 +' v 9)) ;; .set 13 (M (v 4 +' v 9 +' k 1)) ;;
     .while (v 12 <' v 13)
       (.store (v 7 +' v 12) (v 9 *' v 3 +' M (v 6 +' M (v 5 +' v 12))) ;;
        .store (v 8 +' v 12) (v 12) ;;
        .set 12 (v 12 +' k 1)) ;;
     .set 9 (v 9 +' k 1))

/-- Memory after the keys and items of the first `n` positions are written. -/
def sr2bKeyMem (μ : ℕ → ℤ) (KEY SRC : ℕ) (kf : ℕ → ℕ) (n : ℕ) : ℕ → ℤ :=
  wrote (wrote μ KEY (fun e => (kf e : ℤ)) n) SRC (fun e => (e : ℤ)) n

lemma sr2bKeyMem_succ {μ : ℕ → ℤ} {KEY SRC : ℕ} {kf : ℕ → ℕ} {n N : ℕ} (hn : n < N)
    (hd : KEY + N ≤ SRC ∨ SRC + N ≤ KEY) :
    Function.update (Function.update (sr2bKeyMem μ KEY SRC kf n) (KEY + n) (kf n : ℤ)) (SRC + n)
      (n : ℤ) = sr2bKeyMem μ KEY SRC kf (n + 1) := by
  funext a
  unfold sr2bKeyMem wrote
  by_cases e2 : a = SRC + n
  · subst e2; rw [Function.update_self, if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne e2]
    by_cases e1 : a = KEY + n
    · subst e1
      rw [Function.update_self, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne e1]; split_ifs <;> first | rfl | omega

lemma sr2bKeyMem_out {μ : ℕ → ℤ} {KEY SRC : ℕ} {kf : ℕ → ℕ} {n a : ℕ}
    (h1 : a < KEY ∨ KEY + n ≤ a) (h2 : a < SRC ∨ SRC + n ≤ a) :
    sr2bKeyMem μ KEY SRC kf n a = μ a := by
  unfold sr2bKeyMem wrote; split_ifs <;> first | rfl | omega


lemma sr2b_sum_tele (f : ℕ → ℕ) (n : ℕ) (hm : ∀ u < n, f u ≤ f (u + 1)) :
    ∑ u ∈ Finset.range n, (f (u + 1) - f u) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih fun u hv => hm u (by omega)]
    have : f 0 ≤ f n := by
      clear ih
      induction n with
      | zero => exact le_rfl
      | succ m ihm => exact le_trans (ihm fun u hv => hm u (by omega)) (hm m (by omega))
    have := hm n (by omega)
    omega

set_option maxHeartbeats 2000000 in
/-- **RAM contract of the key stage.** -/
lemma sr2bKey_ends {lim : Limits} {P : Program} {d : ℕ}
    {numR numI nI P' EO EI DIVT KEY SRC : ℕ} {loc μ : ℕ → ℤ}
    (eOff eIv kf : ℕ → ℕ) (h00 : eOff 0 = 0)
    (hmono : ∀ u < numR, eOff u ≤ eOff (u + 1))
    (hkf : ∀ u < numR, ∀ e, eOff u ≤ e → e < eOff (u + 1) → kf e = u * P' + eIv e / nI)
    (hEO : ∀ u ≤ numR, μ (EO + u) = (eOff u : ℤ))
    (hEI : ∀ e < eOff numR, μ (EI + e) = (eIv e : ℤ) ∧ eIv e < numI)
    (hDV : ∀ i < numI, μ (DIVT + i) = ((i / nI : ℕ) : ℤ))
    (spEO : EO + numR + 1 ≤ lim.space) (spEI : 0 < eOff numR → EI + eOff numR ≤ lim.space)
    (spD : DIVT + numI ≤ lim.space) (spK : KEY + eOff numR ≤ lim.space)
    (spS : SRC + eOff numR ≤ lim.space)
    (dKS : KEY + eOff numR ≤ SRC ∨ SRC + eOff numR ≤ KEY)
    (dEO : ∀ a, EO ≤ a → a < EO + numR + 1 →
      (a < KEY ∨ KEY + eOff numR ≤ a) ∧ (a < SRC ∨ SRC + eOff numR ≤ a))
    (dEI : ∀ a, EI ≤ a → a < EI + eOff numR →
      (a < KEY ∨ KEY + eOff numR ≤ a) ∧ (a < SRC ∨ SRC + eOff numR ≤ a))
    (dDV : ∀ a, DIVT ≤ a → a < DIVT + numI →
      (a < KEY ∨ KEY + eOff numR ≤ a) ∧ (a < SRC ∨ SRC + eOff numR ≤ a))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((numR * P' + numI + numR + 1 : ℕ) : ℤ) ≤ lim.word)
    (h0 : loc 0 = (numR : ℤ)) (h3 : loc 3 = (P' : ℤ)) (h4 : loc 4 = (EO : ℤ))
    (h5 : loc 5 = (EI : ℤ)) (h6 : loc 6 = (DIVT : ℤ)) (h7 : loc 7 = (KEY : ℤ))
    (h8 : loc 8 = (SRC : ℤ)) :
    Ends lim P d sr2bKeyStmt ⟨loc, μ⟩ (40 * numR + 40 * eOff numR + 10) fun σ =>
      (∀ r, (r < 9 ∨ 13 < r) → σ.loc r = loc r) ∧ σ.mem = sr2bKeyMem μ KEY SRC kf (eOff numR) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by push_cast at hW; omega
  set N := eOff numR with hN
  have hmle : ∀ u ≤ numR, eOff u ≤ N := by
    intro u hv
    induction hv using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact le_trans (hmono k hk) ih
  have hvP : ∀ u < numR, u * P' ≤ numR * P' := fun u hv => Nat.mul_le_mul_right _ hv.le
  unfold sr2bKeyStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega))
    (by simp only [Expr.cost, Light.k]; omega)
  let I (u : ℕ) (σ : State) : Prop :=
    u ≤ numR ∧ (∀ r, (r < 9 ∨ 13 < r) → σ.loc r = loc r) ∧ σ.loc 9 = (u : ℤ) ∧
      σ.mem = sr2bKeyMem μ KEY SRC kf (eOff u)
  let b (u : ℕ) : ℕ := 40 * (eOff (u + 1) - eOff u) + 30
  have hsum : ∑ u ∈ Finset.range numR, ((v 9 <' v 0).cost + 1 + b u) + ((v 9 <' v 0).cost + 1) ≤
      40 * numR + 40 * N + 8 := by
    have hc : (v 9 <' v 0).cost = 3 := rfl
    rw [hc]
    have : ∑ u ∈ Finset.range numR, (3 + 1 + b u) =
        34 * numR + 40 * ∑ u ∈ Finset.range numR, (eOff (u + 1) - eOff u) := by
      simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul]; ring
    rw [this, sr2b_sum_tele eOff numR hmono, h00]; omega
  refine (Ends.while (Q := I numR) I numR b
    ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (show r ≠ 9 by omega)], by simp,
      by simp [h00, sr2bKeyMem, wrote_zero]⟩ ?_ ?_).mono (by simp only [Expr.cost, Light.k] at hsum ⊢; omega)
      fun σ h => ⟨h.2.1, h.2.2.2⟩
  · intro u ⟨locv, μv⟩ hv ⟨_, hloc, h9, hμ⟩
    dsimp only at hloc h9 hμ
    subst hμ
    have g : ∀ r, (r < 9 ∨ 13 < r) → locv r = loc r := hloc
    have h0v : locv 0 = (numR : ℤ) := by rw [g 0 (by omega), h0]
    have h3v : locv 3 = (P' : ℤ) := by rw [g 3 (by omega), h3]
    have h4v : locv 4 = (EO : ℤ) := by rw [g 4 (by omega), h4]
    have h5v : locv 5 = (EI : ℤ) := by rw [g 5 (by omega), h5]
    have h6v : locv 6 = (DIVT : ℤ) := by rw [g 6 (by omega), h6]
    have h7v : locv 7 = (KEY : ℤ) := by rw [g 7 (by omega), h7]
    have h8v : locv 8 = (SRC : ℤ) := by rw [g 8 (by omega), h8]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9, h0v]; omega, ?_⟩
    have hm := hmono u hv
    have hlo := hmle u hv.le
    have hhi := hmle (u + 1) hv
    have mEO : ∀ w' ≤ numR, sr2bKeyMem μ KEY SRC kf (eOff u) (EO + w') = (eOff w' : ℤ) := by
      intro w' hw'
      obtain ⟨d1, d2⟩ := dEO (EO + w') (by omega) (by omega)
      rw [sr2bKeyMem_out (by omega) (by omega), hEO w' hw']
    have aEO : SrGives lim ⟨locv, sr2bKeyMem μ KEY SRC kf (eOff u)⟩ (v 4 +' v 9) ((EO + u : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h4v) (sr_gv_var h9) (by omega)
    refine sr_setThen (eOff u : ℤ) ?_ (sr_gv_load aEO (by omega) (mEO u hv.le))
      (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
    set l1 := Function.update locv 12 (eOff u : ℤ)
    refine sr_setThen (eOff (u + 1) : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var
      (by simp [l1, h4v] : l1 4 = (EO : ℤ))) (sr_gv_var (by simp [l1, h9] : l1 9 = (u : ℤ)))
        (by omega)) (sr_gv_const (c := 1) hw1) (by omega)) (by omega)
        (by rw [Nat.add_assoc]; exact mEO (u + 1) hv))
      (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
    set l2 := Function.update l1 13 (eOff (u + 1) : ℤ)
    let J (t : ℕ) (σ : State) : Prop :=
      σ.loc = Function.update l2 12 ((eOff u + t : ℕ) : ℤ) ∧
        σ.mem = sr2bKeyMem μ KEY SRC kf (eOff u + t)
    refine sr_next ((eOff (u + 1) - eOff u) * (3 + 1 + 30) + (3 + 1))
      (Ends.whileConst (Q := J (eOff (u + 1) - eOff u)) J (eOff (u + 1) - eOff u) 30
        ⟨by simp [l2, l1, Function.update_comm (show (12 : ℕ) ≠ 13 by omega)], by simp⟩ ?_ ?_
        le_rfl) (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega) ?_
    · intro t ⟨lt, μt⟩ ht ⟨hlt, hμt⟩
      dsimp only at hlt hμt
      subst hlt hμt
      set e := eOff u + t with he
      have hl : ∀ r, r ≠ 12 → r ≠ 13 → Function.update l2 12 (e : ℤ) r = locv r := by
        intro r h1 h2
        simp [l2, l1, Function.update_of_ne h1, Function.update_of_ne h2]
      have g12 : Function.update l2 12 (e : ℤ) 12 = (e : ℤ) := by simp
      have g13 : Function.update l2 12 (e : ℤ) 13 = (eOff (u + 1) : ℤ) := by
        simp [l2, Function.update_of_ne (show (13 : ℕ) ≠ 12 by omega)]
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, g12, g13]; omega, ?_⟩
      have heN : e < N := by omega
      have spEI' := spEI (by omega)
      obtain ⟨hEIe, hlt⟩ := hEI e heN
      have hk := hkf u hv e (by omega) (by omega)
      have hdl : eIv e / nI ≤ eIv e := Nat.div_le_self _ _
      have mEI : (sr2bKeyMem μ KEY SRC kf e) (EI + e) = (eIv e : ℤ) := by
        obtain ⟨d1, d2⟩ := dEI (EI + e) (by omega) (by omega)
        rw [sr2bKeyMem_out (by omega) (by omega), hEIe]
      have mDV : (sr2bKeyMem μ KEY SRC kf e) (DIVT + eIv e) = ((eIv e / nI : ℕ) : ℤ) := by
        obtain ⟨d1, d2⟩ := dDV (DIVT + eIv e) (by omega) (by omega)
        rw [sr2bKeyMem_out (by omega) (by omega), hDV _ hlt]
      have g9 := hl 9 (by omega) (by omega)
      have aK : SrGives lim ⟨Function.update l2 12 (e : ℤ), (sr2bKeyMem μ KEY SRC kf e)⟩ (v 7 +' v 12) ((KEY + e : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by rw [hl 7 (by omega) (by omega), h7v])) (sr_gv_var g12) (by omega)
      have hvP' := hvP u hv
      have vK : SrGives lim ⟨Function.update l2 12 (e : ℤ), (sr2bKeyMem μ KEY SRC kf e)⟩
          (v 9 *' v 3 +' M (v 6 +' M (v 5 +' v 12))) ((kf e : ℕ) : ℤ) := by
        rw [hk]
        refine sr_gv_addN (sr_gv_mulN (sr_gv_var (by rw [g9, h9])) (sr_gv_var
          (by rw [hl 3 (by omega) (by omega), h3v])) (by push_cast at hW ⊢; omega))
          (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl 6 (by omega) (by omega), h6v]))
            (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl 5 (by omega) (by omega), h5v]))
              (sr_gv_var g12) (by omega)) (by omega) mEI) (by omega)) (by omega) mDV)
          (by push_cast at hW ⊢; omega)
      refine sr_storeThen (KEY + e) ((kf e : ℕ) : ℤ) ?_ ⟨aK, vK, by omega⟩
        (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
      refine sr_storeThen (SRC + e) (e : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var
        (by rw [hl 8 (by omega) (by omega), h8v])) (sr_gv_var g12) (by omega), sr_gv_var g12,
        by omega⟩ (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
      refine sr_set ((e + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g12) (sr_gv_const (c := 1) hw1)
        (by omega)) (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
      refine ⟨by simp [he, Nat.add_assoc], ?_⟩
      dsimp only
      rw [show eOff u + (t + 1) = e + 1 by omega]
      exact sr2bKeyMem_succ heN dKS
    · intro ⟨lf, μf⟩ hJ
      have ⟨hlf, _⟩ := hJ
      dsimp only at hlf
      subst hlf
      refine ⟨⟨trivial, trivial⟩, ?_, hJ⟩
      simp only [Cond.Holds, Expr.val, Function.update_self,
        Function.update_of_ne (show (13 : ℕ) ≠ 12 by omega), l2]
      simp; omega
    · rintro ⟨lf, μf⟩ ⟨hlf, hμf⟩
      dsimp only at hlf hμf
      subst hlf
      have g9 : Function.update l2 12 ((eOff u + (eOff (u + 1) - eOff u) : ℕ) : ℤ) 9 = (u : ℤ) := by
        simp [l2, l1, h9]
      refine sr_set ((u + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g9) (sr_gv_const (c := 1) hw1)
        (by omega)) (by simp only [b, Expr.cost, Light.k, Light.v, Light.M]; omega)
      refine ⟨by omega, fun r hr => ?_, by simp, ?_⟩
      · simp [Function.update_of_ne (show r ≠ 9 by omega), Function.update_of_ne (show r ≠ 12 by omega),
          Function.update_of_ne (show r ≠ 13 by omega), l2, l1, g r hr]
      · dsimp only; rw [hμf, show eOff u + (eOff (u + 1) - eOff u) = eOff (u + 1) by omega]
  · intro ⟨lf, μf⟩ hI
    have ⟨_, hloc, h9, _⟩ := hI
    dsimp only at hloc h9
    have h0f : lf 0 = (numR : ℤ) := by rw [hloc 0 (by omega), h0]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9, h0f]; omega, hI⟩


/-! ## 3. Division table, keys and the counting sort -/

/-- The preparation stage. Extra locals: `14: DST`, `15: CNT`; the sort's result goes to `16`. -/
def sr2bPrepStmt (iCS : ℕ) : Stmt :=
  sr2bDivStmt ;; sr2bKeyStmt ;;
  .call iCS [M (v 4 +' v 0), v 8, v 14, v 7, k 1, k 0, v 0 *' v 3, v 15] 16

/-- Time of the preparation stage. -/
def sr2bPrepSteps (numR numI P N : ℕ) : ℕ :=
  30 * numI + 40 * numR + 40 * N + 68 * N + 58 * (numR * P) + 120

/-- Region layout of the preparation stage. -/
structure Sr2bPrepLay (lim : Limits) (numR numI nI0 P N EO EI DIVT KEY SRC DST CNT : ℕ) : Prop where
  spEO : EO + numR + 1 ≤ lim.space
  spEI : 0 < N → EI + N ≤ lim.space
  spD : DIVT + numI ≤ lim.space
  spK : KEY + N ≤ lim.space
  spS : SRC + N ≤ lim.space
  spT : DST + N ≤ lim.space
  spC : CNT + (numR * P + 1) ≤ lim.space
  dDK : Apart DIVT numI KEY N
  dDS : Apart DIVT numI SRC N
  dKS : Apart KEY N SRC N
  dKT : Apart KEY N DST N
  dKC : Apart KEY N CNT (numR * P + 1)
  dST : Apart SRC N DST N
  dSC : Apart SRC N CNT (numR * P + 1)
  dTC : Apart DST N CNT (numR * P + 1)
  dEOD : Apart EO (numR + 1) DIVT numI
  dEOK : Apart EO (numR + 1) KEY N
  dEOS : Apart EO (numR + 1) SRC N
  dEID : 0 < N → Apart EI N DIVT numI
  dEIK : Apart EI N KEY N
  dEIS : Apart EI N SRC N
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((numR * P + numI + numR + nI0 + 1 : ℕ) : ℤ) ≤ lim.word

set_option maxHeartbeats 2000000 in
/-- **RAM contract of the preparation stage**: afterwards `DST[x] = sr2bInv x` and
`CNT[t] = sr2bSt t`. -/
theorem sr2bPrep_ends {lim : Limits} {Prog : Program} {d iCS : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nI DIVT KEY SRC DST CNT : ℕ} {loc : ℕ → ℤ} (hnI : 0 < nI)
    (hCS : Prog[iCS]? = some countSortBody) (hd : d < lim.depth)
    (L : Sr2bPrepLay lim numR numI nI (sr2CP numI nI) (csr.eOff numR) csr.E_OFF csr.E_I
      DIVT KEY SRC DST CNT)
    (h0 : loc 0 = (numR : ℤ)) (h1 : loc 1 = (numI : ℤ)) (h2 : loc 2 = (nI : ℤ))
    (h3 : loc 3 = (sr2CP numI nI : ℤ)) (h4 : loc 4 = (csr.E_OFF : ℤ))
    (h5 : loc 5 = (csr.E_I : ℤ)) (h6 : loc 6 = (DIVT : ℤ)) (h7 : loc 7 = (KEY : ℤ))
    (h8 : loc 8 = (SRC : ℤ)) (h14 : loc 14 = (DST : ℤ)) (h15 : loc 15 = (CNT : ℤ)) :
    Ends lim Prog d (sr2bPrepStmt iCS) ⟨loc, μ⟩
      (sr2bPrepSteps numR numI (sr2CP numI nI) (csr.eOff numR)) fun σ =>
      (∀ r, (r < 9 ∨ 13 < r) → r ≠ 16 → σ.loc r = loc r) ∧
      (∀ x < csr.eOff numR, σ.mem (DST + x) = (sr2bInv csr nI x : ℤ)) ∧
      (∀ t ≤ numR * sr2CP numI nI, σ.mem (CNT + t) = (sr2bSt csr nI t : ℤ)) ∧
      (∀ a, Outside DIVT numI a → Outside KEY (csr.eOff numR) a → Outside SRC (csr.eOff numR) a →
        Outside DST (csr.eOff numR) a → Outside CNT (numR * sr2CP numI nI + 1) a →
        σ.mem a = μ a) := by
  set N := csr.eOff numR with hN
  set Pn := sr2CP numI nI with hPn
  have hsw := L.hsw
  have hW := L.hW
  have hWn : ∀ m : ℕ, m ≤ numR * Pn + numI + numR + nI + 1 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hEO : ∀ u ≤ numR, μ (csr.E_OFF + u) = (csr.eOff u : ℤ) := csr.heOff_mem
  have hEI : ∀ e < N, μ (csr.E_I + e) = ((csr.eI e).val : ℤ) ∧ (csr.eI e).val < numI :=
    fun e he => ⟨(csr.he_mem e he).1, (csr.eI e).isLt⟩
  unfold sr2bPrepStmt sr2bPrepSteps
  refine sr_next (30 * numI + 20) (sr2bDiv_ends hnI h1 h2 h6 L.spD hsw
    (hWn _ (by omega))) (by omega) ?_
  rintro ⟨l1, μ1⟩ ⟨hl1, hμ1⟩
  dsimp only at hl1 hμ1
  subst hμ1
  have hD1 : Apart DIVT numI KEY N := L.dDK
  have hD2 : Apart DIVT numI SRC N := L.dDS
  have hD3 : Apart csr.E_OFF (numR + 1) DIVT numI := L.dEOD
  have hD5 := L.dEOK
  have hD6 := L.dEOS
  have hD7 := L.dEIK
  have hD8 := L.dEIS
  have hD9 := L.dKS
  refine sr_next (40 * numR + 40 * N + 10)
    (sr2bKey_ends (P' := Pn) (nI := nI) (numI := numI) csr.eOff (fun e => (csr.eI e).val)
      (sr2bKf csr nI) csr.heOff_zero (fun u hu => csr.heOff_mono u hu)
      (fun u hu e h1 h2 => by unfold sr2bKf; exact sr2bKey_eq csr hu h1 h2)
      (fun u hu => by rw [wrote_rest (by unfold Outside; omega)]; exact hEO u hu)
      (fun e he => by have hD4 := L.dEID (by omega); rw [wrote_rest (by unfold Outside; omega)]; exact hEI e he)
      (fun i hi => by rw [show DIVT + i = DIVT + i from rfl, wrote_done hi])
      L.spEO L.spEI L.spD L.spK L.spS hD9
      (fun a h1 h2 => ⟨by omega, by omega⟩) (fun a h1 h2 => ⟨by omega, by omega⟩)
      (fun a h1 h2 => ⟨by omega, by omega⟩) hsw (hWn _ (by omega))
      (by rw [hl1 0 (by omega), h0]) (by rw [hl1 3 (by omega), h3]) (by rw [hl1 4 (by omega), h4])
      (by rw [hl1 5 (by omega), h5]) (by rw [hl1 6 (by omega), h6]) (by rw [hl1 7 (by omega), h7])
      (by rw [hl1 8 (by omega), h8])) (by omega) ?_
  rintro ⟨l2, μ2⟩ ⟨hl2, hμ2⟩
  dsimp only at hl2 hμ2
  subst hμ2
  have g : ∀ r, (r < 9 ∨ 13 < r) → l2 r = loc r := fun r hr => (hl2 r hr).trans (hl1 r hr)
  set μ2 := sr2bKeyMem (wrote μ DIVT (fun i => ((i / nI : ℕ) : ℤ)) numI) KEY SRC (sr2bKf csr nI) N
  let A : CountSort.Args := ⟨N, SRC, DST, KEY, 1, 0, numR * Pn, CNT⟩
  have pre : CountSort.Pre lim μ2 A (fun i => i) (sr2bKf csr nI) := by
    refine ⟨hsw, L.spS, L.spT, by simpa using L.spC, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, L.dST, by simpa using L.dSC, by simpa using L.dTC, fun i hi => ?_,
      fun i hi => ?_⟩
    · change i < N at hi
      change sr2bKeyMem _ KEY SRC _ N (SRC + i) = ((i : ℕ) : ℤ)
      unfold sr2bKeyMem; rw [wrote_done hi]
    · change i < N at hi
      change KEY + i * 1 + 0 < lim.space
      have := L.spK; omega
    · change i < N at hi
      change sr2bKeyMem _ KEY SRC _ N (KEY + i * 1 + 0) = ((sr2bKf csr nI i : ℕ) : ℤ)
      rw [mul_one, add_zero]; unfold sr2bKeyMem
      rw [wrote_rest (by unfold Outside; omega), wrote_done hi]
    · exact sr2bKey_lt csr hnI hi
    · change i < N at hi
      change Outside DST N (KEY + i * 1 + 0)
      have := L.dKT; unfold Outside; unfold Apart at this; omega
    · change i < N at hi
      change Outside CNT (numR * Pn + 1) (KEY + i * 1 + 0)
      have := L.dKC; unfold Outside; unfold Apart at this; omega
  have hMeets := countSort_meets (d := d + 1) hCS pre
  have hEtot : μ2 (csr.E_OFF + numR) = (N : ℤ) := by
    simp only [μ2, sr2bKeyMem]
    rw [wrote_rest (by unfold Outside; omega), wrote_rest (by unfold Outside; omega),
      wrote_rest (by unfold Outside; omega)]
    exact hEO numR le_rfl
  have hPnw : numR * Pn ≤ numR * Pn + numI + numR + nI + 1 := by omega
  refine Ends.callLast hMeets ?_ ⟨?_, ?_⟩ hd ?_
  · intro r μ3 post
    refine ⟨fun r' hr' hr16 => ?_, fun x hx => ?_, fun t ht => ?_, fun a o1 o2 o3 o4 o5 => ?_⟩
    · show Function.update l2 16 r r' = loc r'
      rw [Function.update_of_ne hr16]; exact g r' hr'
    · obtain ⟨hj, hs⟩ := sr2bInv_spec csr (nI := nI) hx
      have := post.placed _ hj
      simp only [A] at this; rw [hs] at this; exact this
    · have := post.starts t ht; simp only [A] at this; show μ3 (CNT + t) = _; rw [this]; rfl
    · have e1 := post.same a ⟨o4, o5⟩
      show μ3 a = μ a
      rw [e1]; simp only [μ2, sr2bKeyMem]
      rw [wrote_rest o3, wrote_rest o2, wrote_rest o1]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have g0 : l2 0 = (numR : ℤ) := by rw [g 0 (by omega), h0]
    have g3 : l2 3 = (Pn : ℤ) := by rw [g 3 (by omega), h3]
    have g4 : l2 4 = (csr.E_OFF : ℤ) := by rw [g 4 (by omega), h4]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (sr_gv_load (sr_gv_addN (sr_gv_var g4) (sr_gv_var g0) (by have := L.spEO; omega))
        (by have := L.spEO; omega) hEtot).1
    all_goals first
      | trivial
      | exact (sr_gv_const (hWn _ (by omega))).1
      | exact (sr_gv_mulN (sr_gv_var g0) (sr_gv_var g3) (hWn _ (by omega))).1
  · have g0 : l2 0 = (numR : ℤ) := by rw [g 0 (by omega), h0]
    have g3 : l2 3 = (Pn : ℤ) := by rw [g 3 (by omega), h3]
    have g4 : l2 4 = (csr.E_OFF : ℤ) := by rw [g 4 (by omega), h4]
    simp only [List.map, Expr.val, Op.eval, g0, g3, g4, g 7 (by omega), g 8 (by omega),
      g 14 (by omega), g 15 (by omega), h7, h8, h14, h15, A]
    have hc : ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR := by omega
    rw [hc, hEtot]; push_cast; rfl
  · simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Light.k, Light.v, Light.M,
      countSortTime, A]
    omega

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
# W7 RAM, step 2b: listing the piece pairs of an interval pair (`ModSr2BatchRamPairs`)

`sr2bPairsStmt` writes the piece pairs `(v, k, m)` of the interval pair `(p, q)` in lexicographic
order as word triples at `PAIRS`, and their number to local `18`. Row `v` has
`⌈ce v / a⌉` first pieces (`ce v` = bucket size, read from `CNT`) and `⌈ll v / b⌉` second pieces
(`ll v` = `L` records of `v` in interval `q`, read from `L_OFF`). There is no division: the loops
run while `k·a < ce v` and `m·b < ll v`.

Locals: `0: p, 1: q, 2: numR, 3: numJ, 4: P, 5: a, 6: b, 7: nJ, 8: CNT, 9: L_OFF, 10: PAIRS`;
scratch `11: v, 12: st, 13: ce, 14: lb, 15: ll, 16: k, 17: m, 18: cnt, 19: idx`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The list -/

/-- Piece pairs of the first `n` rows. -/
def sr2bGen (nE nL : ℕ → ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun v =>
    (List.range (nE v)).flatMap fun k => (List.range (nL v)).map fun m => (v, k, m)

/-- The pairs of row `v` with first piece below `k`. -/
def sr2bGenRow (nL : ℕ → ℕ) (v k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun k' => (List.range (nL v)).map fun m => (v, k', m)

/-- Pairs written before `(v, k, m)`. -/
def sr2bGenPre (nE nL : ℕ → ℕ) (v k m : ℕ) : List (ℕ × ℕ × ℕ) :=
  sr2bGen nE nL v ++ sr2bGenRow nL v k ++ (List.range m).map fun m' => (v, k, m')

lemma sr2bGen_succ (nE nL : ℕ → ℕ) (n : ℕ) :
    sr2bGen nE nL (n + 1) = sr2bGen nE nL n ++ sr2bGenRow nL n (nE n) := by
  simp [sr2bGen, sr2bGenRow, List.range_succ, List.flatMap_append]

lemma sr2bGenRow_succ (nL : ℕ → ℕ) (v k : ℕ) :
    sr2bGenRow nL v (k + 1) = sr2bGenRow nL v k ++ (List.range (nL v)).map fun m => (v, k, m) := by
  simp [sr2bGenRow, List.range_succ, List.flatMap_append]

lemma sr2bGenPre_succ_m (nE nL : ℕ → ℕ) (v k m : ℕ) :
    sr2bGenPre nE nL v k (m + 1) = sr2bGenPre nE nL v k m ++ [(v, k, m)] := by
  simp [sr2bGenPre, List.range_succ]

lemma sr2bGenPre_end_m (nE nL : ℕ → ℕ) (v k : ℕ) :
    sr2bGenPre nE nL v k (nL v) = sr2bGenPre nE nL v (k + 1) 0 := by
  simp [sr2bGenPre, sr2bGenRow_succ]

lemma sr2bGenPre_end_k (nE nL : ℕ → ℕ) (v : ℕ) :
    sr2bGenPre nE nL v (nE v) 0 = sr2bGen nE nL (v + 1) := by
  simp [sr2bGenPre, sr2bGen_succ]

lemma sr2bGen_prefix (nE nL : ℕ → ℕ) {v n : ℕ} (h : v ≤ n) :
    sr2bGen nE nL v <+: sr2bGen nE nL n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [sr2bGen_succ]; exact ih.trans (List.prefix_append _ _)

lemma sr2bGenRow_prefix (nL : ℕ → ℕ) (v : ℕ) {k k' : ℕ} (h : k ≤ k') :
    sr2bGenRow nL v k <+: sr2bGenRow nL v k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [sr2bGenRow_succ]; exact ih.trans (List.prefix_append _ _)

/-- The pair written at position `|pre|` is `(v, k, m)`. -/
lemma sr2bGenPre_prefix (nE nL : ℕ → ℕ) {n v k m : ℕ} (hv : v < n) (hk : k < nE v)
    (hm : m < nL v) : sr2bGenPre nE nL v k m ++ [(v, k, m)] <+: sr2bGen nE nL n := by
  rw [← sr2bGenPre_succ_m]
  refine List.IsPrefix.trans ?_ (sr2bGen_prefix nE nL (show v + 1 ≤ n by omega))
  rw [sr2bGen_succ]
  unfold sr2bGenPre
  rw [List.append_assoc]
  refine List.prefix_append_right_inj _ |>.mpr ?_
  refine List.IsPrefix.trans ?_ (sr2bGenRow_prefix nL v (show k + 1 ≤ nE v by omega))
  rw [sr2bGenRow_succ]
  refine List.prefix_append_right_inj _ |>.mpr ?_
  rw [List.range_eq_range'] ; rw [List.range_eq_range']
  have : List.range' 0 (nL v) = List.range' 0 (m + 1) ++ List.range' (m + 1) (nL v - (m + 1)) := by
    have := List.range'_append_1 (s := 0) (m := m + 1) (n := nL v - (m + 1))
    rw [Nat.zero_add] at this; rw [this]; congr 1; omega
  rw [this, List.map_append]
  exact List.prefix_append _ _

lemma sr2bGenPre_prefix_le (nE nL : ℕ → ℕ) {n v k m : ℕ} (hv : v < n) (hk : k < nE v)
    (hm : m ≤ nL v) : sr2bGenPre nE nL v k m <+: sr2bGen nE nL n := by
  refine List.IsPrefix.trans ?_ (sr2bGen_prefix nE nL (show v + 1 ≤ n by omega))
  rw [sr2bGen_succ]
  unfold sr2bGenPre
  rw [List.append_assoc]
  refine List.prefix_append_right_inj _ |>.mpr ?_
  refine List.IsPrefix.trans ?_ (sr2bGenRow_prefix nL v (show k + 1 ≤ nE v by omega))
  rw [sr2bGenRow_succ]
  refine List.prefix_append_right_inj _ |>.mpr ?_
  rw [List.range_eq_range', List.range_eq_range']
  have : List.range' 0 (nL v) = List.range' 0 m ++ List.range' m (nL v - m) := by
    have := List.range'_append_1 (s := 0) (m := m) (n := nL v - m)
    rw [Nat.zero_add] at this; rw [this]; congr 1; omega
  rw [this, List.map_append]
  exact List.prefix_append _ _

/-- Word list of the pairs. -/
def sr2bTriples (L : List (ℕ × ℕ × ℕ)) : List ℕ := L.flatMap fun x => [x.1, x.2.1, x.2.2]

lemma sr2bTriples_length (L : List (ℕ × ℕ × ℕ)) : (sr2bTriples L).length = 3 * L.length := by
  induction L with
  | nil => simp [sr2bTriples]
  | cons x L ih =>
    simp only [sr2bTriples, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

lemma sr2bTriples_getD (L : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : L ++ [x] <+: R) :
    (sr2bTriples R).getD (3 * L.length) 0 = x.1 ∧
      (sr2bTriples R).getD (3 * L.length + 1) 0 = x.2.1 ∧
      (sr2bTriples R).getD (3 * L.length + 2) 0 = x.2.2 := by
  obtain ⟨T, rfl⟩ := h
  have e : sr2bTriples ((L ++ [x]) ++ T) = sr2bTriples L ++ [x.1, x.2.1, x.2.2] ++ sr2bTriples T := by
    simp [sr2bTriples, List.flatMap_append]
  rw [e]
  have hl := sr2bTriples_length L
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    rw [hl]; simp

/-- `k < ⌈c/a⌉ ↔ k·a < c`. -/
lemma sr2b_lt_ceil_iff {k c a : ℕ} (ha : 0 < a) : k < (c + a - 1) / a ↔ k * a < c := by
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le ha, Nat.succ_mul]
  omega


/-! ## 2. The statement -/

def sr2bPairsInner : Stmt :=
  .while (v 17 *' v 6 <' v 15)
    (.store (v 10 +' k 3 *' v 18) (v 11) ;;
     .store (v 10 +' k 3 *' v 18 +' k 1) (v 16) ;;
     .store (v 10 +' k 3 *' v 18 +' k 2) (v 17) ;;
     .set 18 (v 18 +' k 1) ;;
     .set 17 (v 17 +' k 1))

def sr2bPairsMid : Stmt :=
  .while (v 16 *' v 5 <' v 13)
    (.set 17 (k 0) ;; sr2bPairsInner ;; .set 16 (v 16 +' k 1))

def sr2bPairsStmt : Stmt :=
  .set 18 (k 0) ;; .set 11 (k 0) ;;
  .while (v 11 <' v 2)
    (.set 12 (M (v 8 +' v 11 *' v 4 +' v 0)) ;;
     .set 13 (M (v 8 +' v 11 *' v 4 +' v 0 +' k 1) -' v 12) ;;
     .set 14 (M (v 9 +' v 11 *' v 3 +' v 1 *' v 7)) ;;
     .set 19 (v 1 *' v 7 +' v 7) ;;
     .ite (v 3 <' v 19) (.set 19 (v 3)) .skip ;;
     .set 15 (M (v 9 +' v 11 *' v 3 +' v 19) -' v 14) ;;
     .set 16 (k 0) ;;
     sr2bPairsMid ;;
     .set 11 (v 11 +' k 1))

/-- Time of the pair listing. -/
def sr2bPairsSteps (numR : ℕ) (nE nL : ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range numR, (140 + nE u * (nL u * 50 + 40)) + 20

/-- The memory with the first `c` pairs of `L` written as triples at `PAIRS`. -/
def sr2bPairsMem (μ : ℕ → ℤ) (PAIRS : ℕ) (L : List (ℕ × ℕ × ℕ)) (c : ℕ) : ℕ → ℤ :=
  wrote μ PAIRS (fun t => ((sr2bTriples L).getD t 0 : ℤ)) (3 * c)

set_option maxHeartbeats 2000000 in
/-- The inner loop: the pairs `(u, kp, m)`, `m < nL u`, of one first piece. -/
lemma sr2bPairsInner_ends {lim : Limits} {Prog : Program} {d : ℕ} {numR PAIRS u kp : ℕ}
    {nE nL : ℕ → ℕ} {l0 : ℕ → ℤ} {μ : ℕ → ℤ} {b ll : ℕ} (hb : 0 < b)
    (hnL : nL u = (ll + b - 1) / b) (hu : u < numR) (hk : kp < nE u)
    (h6 : l0 6 = (b : ℤ)) (h10 : l0 10 = (PAIRS : ℤ)) (h11 : l0 11 = (u : ℤ))
    (h15 : l0 15 = (ll : ℤ)) (h16 : l0 16 = (kp : ℤ)) (h17 : l0 17 = 0)
    (h18 : l0 18 = ((sr2bGenPre nE nL u kp 0).length : ℤ))
    (hsp : PAIRS + 3 * (sr2bGen nE nL numR).length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwb : ((ll + b : ℕ) : ℤ) ≤ lim.word)
    (hwu : ((numR + nE u : ℕ) : ℤ) ≤ lim.word) :
    Ends lim Prog d sr2bPairsInner
      ⟨l0, sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGenPre nE nL u kp 0).length⟩
      (nL u * 50 + 10) fun σ =>
      (∀ r, r ≠ 17 → r ≠ 18 → σ.loc r = l0 r) ∧
      σ.loc 18 = ((sr2bGenPre nE nL u (kp + 1) 0).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGenPre nE nL u (kp + 1) 0).length := by
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hlenPre : ∀ m ≤ nL u, (sr2bGenPre nE nL u kp m).length ≤ (sr2bGen nE nL numR).length :=
    fun m hm => (sr2bGenPre_prefix_le nE nL hu hk hm).length_le
  have hnLw : nL u ≤ ll + b := by rw [hnL]; exact le_trans (Nat.div_le_self _ _) (by omega)
  let K (m : ℕ) (σ : State) : Prop :=
    σ.loc = Function.update (Function.update l0 17 (m : ℤ)) 18
        ((sr2bGenPre nE nL u kp m).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGenPre nE nL u kp m).length
  have hcond : ∀ m, m ≤ nL u → (m < nL u ↔ m * b < ll) := by
    intro m _; rw [hnL]; exact sr2b_lt_ceil_iff hb
  refine (Ends.whileConst (Q := K (nL u)) K (nL u) 40
    ⟨by funext r; by_cases r17 : r = 17
        · subst r17; simp [h17]
        · by_cases r18 : r = 18
          · subst r18; simp [h18]
          · simp [Function.update_of_ne r17, Function.update_of_ne r18], rfl⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost, Light.k, Light.v]; omega)).mono le_rfl ?_
  · intro m ⟨lm, μm⟩ hm ⟨hlm, hμm⟩
    dsimp only at hlm hμm
    subst hlm hμm
    set c := (sr2bGenPre nE nL u kp m).length with hc
    have hcl := hlenPre (m + 1) hm
    rw [sr2bGenPre_succ_m] at hcl; simp at hcl
    have g : ∀ r, r ≠ 17 → r ≠ 18 →
        Function.update (Function.update l0 17 (m : ℤ)) 18 (c : ℤ) r = l0 r := by
      intro r a1 a2; simp [Function.update_of_ne a1, Function.update_of_ne a2]
    have g17 : Function.update (Function.update l0 17 (m : ℤ)) 18 (c : ℤ) 17 = (m : ℤ) := by simp
    have g18 : Function.update (Function.update l0 17 (m : ℤ)) 18 (c : ℤ) 18 = (c : ℤ) := by simp
    have hmb' := (hcond m hm.le).mp hm
    have g6 : Function.update (Function.update l0 17 (m : ℤ)) 18 (c : ℤ) 6 = (b : ℤ) := by
      rw [g 6 (by omega) (by omega), h6]
    refine ⟨⟨(sr_gv_mulN (sr_gv_var g17) (sr_gv_var g6)
      (le_trans (by exact_mod_cast (show m * b ≤ ll + b by omega)) hwb)).1, trivial⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, g17, g 6 (by omega) (by omega), h6,
        g 15 (by omega) (by omega), h15]
      have := (hcond m hm.le).mp hm; exact_mod_cast this
    have pre := sr2bTriples_getD _ _ _ (sr2bGenPre_prefix nE nL hu hk hm)
    rw [← hc] at pre
    obtain ⟨w0, w1, w2⟩ := pre
    simp only at w0 w1 w2
    have a0 : ∀ μ', SrGives lim ⟨Function.update (Function.update l0 17 (m : ℤ)) 18 (c : ℤ), μ'⟩
        (v 10 +' Light.k 3 *' v 18) ((PAIRS + 3 * c : ℕ) : ℤ) := fun μ' =>
      sr_gv_addN (sr_gv_var (by rw [g 10 (by omega) (by omega), h10]))
        (sr_gv_mulN (sr_gv_const (c := 3) (by omega)) (sr_gv_var g18) (by omega)) (by omega)
    refine sr_storeThen (PAIRS + 3 * c) (u : ℤ) ?_ ⟨a0 _, sr_gv_var (by
      rw [g 11 (by omega) (by omega), h11]), by omega⟩
      (by simp only [Expr.cost, Light.k, Light.v]; omega)
    refine sr_storeThen (PAIRS + 3 * c + 1) (kp : ℤ) ?_ ⟨sr_gv_addN (a0 _)
      (sr_gv_const (c := 1) hw1) (by omega), sr_gv_var (by
      rw [g 16 (by omega) (by omega), h16]), by omega⟩
      (by simp only [Expr.cost, Light.k, Light.v]; omega)
    refine sr_storeThen (PAIRS + 3 * c + 2) (m : ℤ) ?_ ⟨sr_gv_addN (a0 _)
      (sr_gv_const (c := 2) (by omega)) (by omega), sr_gv_var g17, by omega⟩
      (by simp only [Expr.cost, Light.k, Light.v]; omega)
    refine sr_setThen ((c + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g18)
      (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost, Light.k, Light.v]; omega)
    refine sr_set ((m + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
      rw [Function.update_of_ne (show (17 : ℕ) ≠ 18 by omega), g17]))
      (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost, Light.k, Light.v]; omega)
    have hlen : (sr2bGenPre nE nL u kp (m + 1)).length = c + 1 := by
      rw [sr2bGenPre_succ_m]; simp [hc]
    refine ⟨?_, ?_⟩
    · funext r
      by_cases r17 : r = 17
      · subst r17; simp
      · by_cases r18 : r = 18
        · subst r18; simp [hlen]
        · simp [Function.update_of_ne r17, Function.update_of_ne r18]
    · dsimp only
      rw [hlen]
      unfold sr2bPairsMem
      rw [show 3 * (c + 1) = 3 * c + 1 + 1 + 1 by ring, ← wrote_succ, ← wrote_succ, ← wrote_succ]
      simp only [w0, w1, w2, Nat.add_assoc]
  · intro ⟨lf, μf⟩ hK
    have ⟨hlf, _⟩ := hK
    dsimp only at hlf
    subst hlf
    have hge : ¬ nL u * b < ll := fun h => by have := (hcond (nL u) le_rfl).mpr h; omega
    have hmb : nL u * b ≤ ll + b := by
      rw [hnL]; have := Nat.div_mul_le_self (ll + b - 1) b; omega
    have g17 : Function.update (Function.update l0 17 (nL u : ℤ)) 18
        ((sr2bGenPre nE nL u kp (nL u)).length : ℤ) 17 = (nL u : ℤ) := by simp
    have g6 : Function.update (Function.update l0 17 (nL u : ℤ)) 18
        ((sr2bGenPre nE nL u kp (nL u)).length : ℤ) 6 = (b : ℤ) := by simp [h6]
    refine ⟨⟨(sr_gv_mulN (sr_gv_var g17) (sr_gv_var g6)
      (le_trans (by exact_mod_cast hmb) hwb)).1, trivial⟩, ?_, hK⟩
    simp only [Cond.Holds, Expr.val, Op.eval, Function.update_self,
      Function.update_of_ne (show (17 : ℕ) ≠ 18 by omega),
      Function.update_of_ne (show (6 : ℕ) ≠ 18 by omega),
      Function.update_of_ne (show (6 : ℕ) ≠ 17 by omega),
      Function.update_of_ne (show (15 : ℕ) ≠ 18 by omega),
      Function.update_of_ne (show (15 : ℕ) ≠ 17 by omega), h6, h15]
    exact_mod_cast hge
  · rintro σ ⟨hl, hm⟩
    refine ⟨fun r a1 a2 => by rw [hl]; simp [Function.update_of_ne a1, Function.update_of_ne a2],
      by rw [hl]; simp [sr2bGenPre_end_m], by rw [hm, sr2bGenPre_end_m]⟩


lemma sr2bGenPre_zero (nE nL : ℕ → ℕ) (u : ℕ) : sr2bGenPre nE nL u 0 0 = sr2bGen nE nL u := by
  simp [sr2bGenPre, sr2bGenRow]

set_option maxHeartbeats 2000000 in
/-- The middle loop: all pairs of row `u`. -/
lemma sr2bPairsMid_ends {lim : Limits} {Prog : Program} {d : ℕ} {numR PAIRS u : ℕ}
    {nE nL : ℕ → ℕ} {l0 : ℕ → ℤ} {μ : ℕ → ℤ} {a b ce ll : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hnE : nE u = (ce + a - 1) / a) (hnL : nL u = (ll + b - 1) / b) (hu : u < numR)
    (h5 : l0 5 = (a : ℤ)) (h6 : l0 6 = (b : ℤ)) (h10 : l0 10 = (PAIRS : ℤ))
    (h11 : l0 11 = (u : ℤ)) (h13 : l0 13 = (ce : ℤ)) (h15 : l0 15 = (ll : ℤ))
    (h16 : l0 16 = 0) (h18 : l0 18 = ((sr2bGen nE nL u).length : ℤ))
    (hsp : PAIRS + 3 * (sr2bGen nE nL numR).length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwb : ((ll + b : ℕ) : ℤ) ≤ lim.word)
    (hwa : ((ce + a : ℕ) : ℤ) ≤ lim.word) (hwu : ((numR + nE u : ℕ) : ℤ) ≤ lim.word) :
    Ends lim Prog d sr2bPairsMid
      ⟨l0, sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGen nE nL u).length⟩
      (nE u * (nL u * 50 + 40) + 10) fun σ =>
      (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ.loc r = l0 r) ∧
      σ.loc 18 = ((sr2bGen nE nL (u + 1)).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGen nE nL (u + 1)).length := by
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hnEw : nE u ≤ ce + a := by rw [hnE]; exact le_trans (Nat.div_le_self _ _) (by omega)
  have hcond : ∀ kp, kp ≤ nE u → (kp < nE u ↔ kp * a < ce) := by
    intro kp _; rw [hnE]; exact sr2b_lt_ceil_iff ha
  let K (kp : ℕ) (σ : State) : Prop :=
    (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ.loc r = l0 r) ∧ σ.loc 16 = (kp : ℤ) ∧
      σ.loc 18 = ((sr2bGenPre nE nL u kp 0).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGenPre nE nL u kp 0).length
  refine (Ends.whileConst (Q := K (nE u)) K (nE u) (nL u * 50 + 30)
    ⟨fun r _ _ _ => rfl, by simp [h16], by simp [h18, sr2bGenPre_zero],
      by simp [sr2bGenPre_zero]⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; nlinarith)).mono le_rfl ?_
  · intro kp ⟨lk, μk⟩ hk ⟨hl, h16k, h18k, hμk⟩
    dsimp only at hl h16k h18k hμk
    subst hμk
    have g5 : lk 5 = (a : ℤ) := by rw [hl 5 (by omega) (by omega) (by omega), h5]
    have hka := (hcond kp hk.le).mp hk
    refine ⟨⟨(sr_gv_mulN (sr_gv_var h16k) (sr_gv_var g5)
      (le_trans (by exact_mod_cast (show kp * a ≤ ce + a by omega)) hwa)).1, trivial⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, h16k, g5, hl 13 (by omega) (by omega) (by omega),
        h13]
      exact_mod_cast hka
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega))
      (by simp only [Expr.cost]; omega)
    set l1 := Function.update lk 17 (0 : ℤ) with hl1
    have g : ∀ r, r ≠ 16 → r ≠ 17 → r ≠ 18 → l1 r = l0 r := by
      intro r a1 a2 a3; rw [hl1, Function.update_of_ne a2]; exact hl r a1 a2 a3
    refine sr_next (nL u * 50 + 10) (sr2bPairsInner_ends (kp := kp) (u := u) (numR := numR) hb hnL hu
      (lt_of_lt_of_le hk le_rfl) (by rw [g 6 (by omega) (by omega) (by omega), h6])
      (by rw [g 10 (by omega) (by omega) (by omega), h10])
      (by rw [g 11 (by omega) (by omega) (by omega), h11])
      (by rw [g 15 (by omega) (by omega) (by omega), h15])
      (by rw [hl1, Function.update_of_ne (by omega), h16k]) (by rw [hl1]; simp)
      (by rw [hl1, Function.update_of_ne (by omega), h18k]) hsp hsw hwb hwu)
      (by simp only [Expr.cost]; omega) ?_
    rintro ⟨l2, μ2⟩ ⟨hl2, h18', hμ2⟩
    dsimp only at hl2 h18' hμ2
    subst hμ2
    have g16 : l2 16 = (kp : ℤ) := by rw [hl2 16 (by omega) (by omega), hl1,
      Function.update_of_ne (by omega), h16k]
    refine sr_set ((kp + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g16) (sr_gv_const (c := 1) hw1)
      (by push_cast at hwu ⊢; omega)) (by simp only [Expr.cost]; omega)
    refine ⟨fun r a1 a2 a3 => ?_, by simp, ?_, rfl⟩
    · simp only [Function.update_of_ne a1]
      rw [hl2 r a2 a3]; exact g r a1 a2 a3
    · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 16 by omega)]; exact h18'
  · intro ⟨lf, μf⟩ hK
    have ⟨hl, h16f, _, _⟩ := hK
    dsimp only at hl h16f
    have g5 : lf 5 = (a : ℤ) := by rw [hl 5 (by omega) (by omega) (by omega), h5]
    have hge : ¬ nE u * a < ce := fun h => by have := (hcond (nE u) le_rfl).mpr h; omega
    have hma : nE u * a ≤ ce + a := by
      rw [hnE]; have := Nat.div_mul_le_self (ce + a - 1) a; omega
    refine ⟨⟨(sr_gv_mulN (sr_gv_var h16f) (sr_gv_var g5)
      (le_trans (by exact_mod_cast hma) hwa)).1, trivial⟩, ?_, hK⟩
    simp only [Cond.Holds, Expr.val, Op.eval, h16f, g5, hl 13 (by omega) (by omega) (by omega),
      h13]
    exact_mod_cast hge
  · rintro σ ⟨hl, _, h18f, hμf⟩
    refine ⟨hl, ?_, ?_⟩
    · rw [h18f, sr2bGenPre_end_k]
    · rw [hμf, sr2bGenPre_end_k]


lemma sr2bPairsMem_out {μ : ℕ → ℤ} {PAIRS : ℕ} {L : List (ℕ × ℕ × ℕ)} {c x : ℕ}
    (h : Outside PAIRS (3 * c) x) : sr2bPairsMem μ PAIRS L c x = μ x := wrote_rest h

/-- Region layout of the pair listing. -/
structure Sr2bPairsLay (lim : Limits) (numR numJ P nJ q Wd a b CNT LO PAIRS G : ℕ) : Prop where
  spC : CNT + numR * P + 1 ≤ lim.space
  spL : LO + numR * numJ + 1 ≤ lim.space
  spP : PAIRS + 3 * G ≤ lim.space
  dPC : Apart PAIRS (3 * G) CNT (numR * P + 1)
  dPL : Apart PAIRS (3 * G) LO (numR * numJ + 1)
  hq : q * nJ ≤ numJ
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((numR * P + numR * numJ + numJ + nJ + numR + Wd + a + b + 1 : ℕ) : ℤ) ≤ lim.word

set_option maxHeartbeats 4000000 in
/-- **RAM contract of the pair listing** (generic in the bucket starts `st` and the `L` offsets
`lo`). -/
theorem sr2bPairs_ends {lim : Limits} {Prog : Program} {d : ℕ}
    {numR numJ P nJ p q a b Wd CNT LO PAIRS : ℕ} {nE nL st lo : ℕ → ℕ} {loc μ : ℕ → ℤ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < P)
    (L : Sr2bPairsLay lim numR numJ P nJ q Wd a b CNT LO PAIRS (sr2bGen nE nL numR).length)
    (hst : ∀ u < numR, st (u * P + p) ≤ st (u * P + p + 1))
    (hnE : ∀ u < numR, nE u = (st (u * P + p + 1) - st (u * P + p) + a - 1) / a)
    (hlo : ∀ u < numR, lo (u * numJ + q * nJ) ≤ lo (u * numJ + min (q * nJ + nJ) numJ))
    (hnL : ∀ u < numR,
      nL u = (lo (u * numJ + min (q * nJ + nJ) numJ) - lo (u * numJ + q * nJ) + b - 1) / b)
    (hstW : ∀ t ≤ numR * P, st t ≤ Wd) (hloW : ∀ t ≤ numR * numJ, lo t ≤ Wd)
    (hC : ∀ t ≤ numR * P, μ (CNT + t) = (st t : ℤ))
    (hL : ∀ t ≤ numR * numJ, μ (LO + t) = (lo t : ℤ))
    (h0 : loc 0 = (p : ℤ)) (h1 : loc 1 = (q : ℤ)) (h2 : loc 2 = (numR : ℤ))
    (h3 : loc 3 = (numJ : ℤ)) (h4 : loc 4 = (P : ℤ)) (h5 : loc 5 = (a : ℤ))
    (h6 : loc 6 = (b : ℤ)) (h7 : loc 7 = (nJ : ℤ)) (h8 : loc 8 = (CNT : ℤ))
    (h9 : loc 9 = (LO : ℤ)) (h10 : loc 10 = (PAIRS : ℤ)) :
    Ends lim Prog d sr2bPairsStmt ⟨loc, μ⟩ (sr2bPairsSteps numR nE nL) fun σ =>
      (∀ r, (r < 11 ∨ 19 < r) → σ.loc r = loc r) ∧
      σ.loc 18 = ((sr2bGen nE nL numR).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bGen nE nL numR) (sr2bGen nE nL numR).length := by
  have hsw := L.hsw
  have hW := L.hW
  have hq := L.hq
  have hWn : ∀ m : ℕ, m ≤ numR * P + numR * numJ + numJ + nJ + numR + Wd + a + b + 1 →
      (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hW
  have hw1 : (1 : ℤ) ≤ lim.word := hWn 1 (by omega)
  have spC := L.spC
  have spL := L.spL
  have spP := L.spP
  have dPC := L.dPC
  have dPL := L.dPL
  set G := sr2bGen nE nL numR with hG
  have hGu : ∀ u ≤ numR, (sr2bGen nE nL u).length ≤ G.length :=
    fun u hu => (sr2bGen_prefix nE nL hu).length_le
  unfold sr2bPairsStmt sr2bPairsSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  let I (u : ℕ) (σ : State) : Prop :=
    u ≤ numR ∧ (∀ r, (r < 11 ∨ 19 < r) → σ.loc r = loc r) ∧ σ.loc 11 = (u : ℤ) ∧
      σ.loc 18 = ((sr2bGen nE nL u).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS G (sr2bGen nE nL u).length
  let bb (u : ℕ) : ℕ := 130 + nE u * (nL u * 50 + 40)
  have hsum : ∑ u ∈ Finset.range numR, ((v 11 <' v 2).cost + 1 + bb u) + ((v 11 <' v 2).cost + 1)
      ≤ ∑ u ∈ Finset.range numR, (140 + nE u * (nL u * 50 + 40)) + 20 - 2 - 2 := by
    have hc : (v 11 <' v 2).cost = 3 := rfl
    rw [hc]
    have : ∀ u ∈ Finset.range numR, 3 + 1 + bb u ≤ 140 + nE u * (nL u * 50 + 40) := by
      intro u _; simp only [bb]; omega
    have := Finset.sum_le_sum this
    omega
  refine (Ends.while (Q := I numR) I numR bb
    ⟨Nat.zero_le _, fun r hr => ?_, by simp, by simp [sr2bGen], by simp [sr2bGen, sr2bPairsMem, wrote_zero]⟩
    ?_ ?_).mono (by simp only [Expr.cost] at hsum ⊢; omega) fun σ h => ⟨h.2.1, h.2.2.2⟩
  · simp only [Function.update_of_ne (show r ≠ 11 by omega), Function.update_of_ne (show r ≠ 18 by omega)]
  · intro u ⟨lu, μu⟩ hu ⟨_, hl, h11, h18, hμ⟩
    dsimp only at hl h11 h18 hμ
    subst hμ
    have g : ∀ r, (r < 11 ∨ 19 < r) → lu r = loc r := hl
    have g0 : lu 0 = (p : ℤ) := by rw [g 0 (by omega), h0]
    have g1 : lu 1 = (q : ℤ) := by rw [g 1 (by omega), h1]
    have g2 : lu 2 = (numR : ℤ) := by rw [g 2 (by omega), h2]
    have g3 : lu 3 = (numJ : ℤ) := by rw [g 3 (by omega), h3]
    have g4 : lu 4 = (P : ℤ) := by rw [g 4 (by omega), h4]
    have g7 : lu 7 = (nJ : ℤ) := by rw [g 7 (by omega), h7]
    have g8 : lu 8 = (CNT : ℤ) := by rw [g 8 (by omega), h8]
    have g9 : lu 9 = (LO : ℤ) := by rw [g 9 (by omega), h9]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11, g2]; omega, ?_⟩
    have hGl := hGu u hu.le
    set μu := sr2bPairsMem μ PAIRS G (sr2bGen nE nL u).length with hμu
    have uP : u * P + p + 1 ≤ numR * P := by
      have : (u + 1) * P ≤ numR * P := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, one_mul] at this; omega
    have uJ : u * numJ + numJ ≤ numR * numJ := by
      have : (u + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, one_mul] at this; omega
    have mC : ∀ t ≤ numR * P, μu (CNT + t) = (st t : ℤ) := by
      intro t ht
      rw [hμu, sr2bPairsMem_out (by unfold Outside; unfold Apart at dPC; omega), hC t ht]
    have mL : ∀ t ≤ numR * numJ, μu (LO + t) = (lo t : ℤ) := by
      intro t ht
      rw [hμu, sr2bPairsMem_out (by unfold Outside; unfold Apart at dPL; omega), hL t ht]
    have s1 := hstW (u * P + p) (by omega)
    have s2 := hstW (u * P + p + 1) uP
    have hstu := hst u hu
    have aC : SrGives lim ⟨lu, μu⟩ (v 8 +' v 11 *' v 4 +' v 0) ((CNT + u * P + p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_addN (sr_gv_var g8) (sr_gv_mulN (sr_gv_var h11) (sr_gv_var g4)
        (hWn _ (by omega))) (by omega)) (sr_gv_var g0) (by omega)
    refine sr_setThen (st (u * P + p) : ℤ) ?_ (sr_gv_load aC (by omega)
      (by rw [show CNT + u * P + p = CNT + (u * P + p) by ring]; exact mC (u * P + p) (by omega)))
      (by simp only [bb, Expr.cost]; omega)
    -- step 2: bucket size
    set ce := st (u * P + p + 1) - st (u * P + p) with hce
    refine sr_setThen (ce : ℤ) ?_ (sr_gv_subN (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_addN
      (sr_gv_var (w := ((CNT : ℕ) : ℤ)) (by simp [Function.update_apply, g8])) (sr_gv_mulN
        (sr_gv_var (w := ((u : ℕ) : ℤ)) (by simp [Function.update_apply, h11])) (sr_gv_var (w := ((P : ℕ) : ℤ))
          (by simp [Function.update_apply, g4])) (hWn _ (by omega))) (by omega))
      (sr_gv_var (w := ((p : ℕ) : ℤ)) (by simp [Function.update_apply, g0])) (by omega)) (sr_gv_const (c := 1) hw1)
      (by omega)) (by omega)
      (by rw [show CNT + u * P + p + 1 = CNT + (u * P + p + 1) by ring]; exact mC _ uP)) (sr_gv_var (by simp [Function.update_apply]))
      hstu (hWn _ (by omega))) (by simp only [bb, Expr.cost]; omega)
    -- step 3: start of the `L` records
    have hqJ : u * numJ + q * nJ ≤ numR * numJ := by omega
    have aL : ∀ (l' : ℕ → ℤ), l' 9 = (LO : ℤ) → l' 11 = (u : ℤ) → l' 3 = (numJ : ℤ) →
        SrGives lim ⟨l', μu⟩ (v 9 +' v 11 *' v 3) ((LO + u * numJ : ℕ) : ℤ) := by
      intro l' a9 a11 a3
      exact sr_gv_addN (sr_gv_var a9) (sr_gv_mulN (sr_gv_var a11) (sr_gv_var a3)
        (hWn _ (by omega))) (by omega)
    refine sr_setThen (lo (u * numJ + q * nJ) : ℤ) ?_ (sr_gv_load (sr_gv_addN
      (aL _ (by simp [Function.update_apply, g9]) (by simp [Function.update_apply, h11])
        (by simp [Function.update_apply, g3]))
      (sr_gv_mulN (sr_gv_var (w := ((q : ℕ) : ℤ)) (by simp [Function.update_apply, g1]))
        (sr_gv_var (w := ((nJ : ℕ) : ℤ)) (by simp [Function.update_apply, g7])) (hWn _ (by omega))) (by omega))
      (by omega) (by rw [Nat.add_assoc]; exact mL _ hqJ))
      (by simp only [bb, Expr.cost]; omega)
    -- step 4/5: end index `min (q nJ + nJ) numJ`
    refine sr_setThen ((q * nJ + nJ : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_mulN
      (sr_gv_var (w := ((q : ℕ) : ℤ)) (by simp [Function.update_apply, g1]))
      (sr_gv_var (w := ((nJ : ℕ) : ℤ)) (by simp [Function.update_apply, g7])) (hWn _ (by omega)))
      (sr_gv_var (w := ((nJ : ℕ) : ℤ)) (by simp [Function.update_apply, g7])) (hWn _ (by omega)))
      (by simp only [bb, Expr.cost]; omega)
    set l4 := Function.update (Function.update (Function.update (Function.update lu 12
      (st (u * P + p) : ℤ)) 13 (ce : ℤ)) 14 (lo (u * numJ + q * nJ) : ℤ)) 19
        ((q * nJ + nJ : ℕ) : ℤ) with hl4
    have l4_3 : l4 3 = (numJ : ℤ) := by simp [hl4, Function.update_apply, g3]
    have l4_19 : l4 19 = ((q * nJ + nJ : ℕ) : ℤ) := by simp [hl4]
    set mn := min (q * nJ + nJ) numJ with hmn
    refine sr_next 10 (Q1 := fun σ => σ.loc = Function.update l4 19 (mn : ℤ) ∧ σ.mem = μu)
      (Ends.ite 5 ⟨trivial, trivial⟩ (fun hy => ?_) (fun hn => ?_)
        (by simp only [Cond.cost, Expr.cost]; omega)) (by simp only [bb, Expr.cost]; omega) ?_
    · have : numJ < q * nJ + nJ := by
        have := hy; simp only [Cond.Holds, Expr.val, l4_3, l4_19] at this; omega
      refine sr_set (numJ : ℤ) ⟨by rw [hmn, min_eq_right (by omega)], rfl⟩ (sr_gv_var l4_3)
        (by simp only [Expr.cost]; omega)
    · have : q * nJ + nJ ≤ numJ := by
        have := hn; simp only [Cond.Holds, Expr.val, l4_3, l4_19] at this; omega
      refine Ends.skip ⟨?_, rfl⟩
      rw [hmn, min_eq_left this]
      funext r; by_cases hr : r = 19
      · subst hr; simp [l4_19]
      · simp [Function.update_of_ne hr]
    rintro ⟨l5, μ5⟩ ⟨hl5, hμ5⟩
    dsimp only at hl5 hμ5
    subst hl5 hμ5
    -- step 6: number of `L` records
    have hmJ : u * numJ + mn ≤ numR * numJ := by omega
    have hlou := hlo u hu
    have lw1 := hloW _ hmJ
    have lw2 := hloW _ hqJ
    set ll := lo (u * numJ + mn) - lo (u * numJ + q * nJ) with hll
    refine sr_setThen (ll : ℤ) ?_ (sr_gv_subN (sr_gv_load (sr_gv_addN
      (aL _ (by simp [hl4, Function.update_apply, g9]) (by simp [hl4, Function.update_apply, h11])
        (by simp [hl4, Function.update_apply, g3]))
      (sr_gv_var (w := ((mn : ℕ) : ℤ)) (by simp)) (by omega)) (by omega)
      (by rw [Nat.add_assoc]; exact mL _ hmJ))
      (sr_gv_var (by simp [hl4, Function.update_apply])) hlou (hWn _ (by omega)))
      (by simp only [bb, Expr.cost]; omega)
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega))
      (by simp only [bb, Expr.cost]; omega)
    -- step 8: the middle loop
    have hnEu := hnE u hu
    have hnLu := hnL u hu
    rw [← hce] at hnEu
    rw [← hll] at hnLu
    have hnEw : nE u ≤ ce + a := by rw [hnEu]; exact le_trans (Nat.div_le_self _ _) (by omega)
    refine sr_next (nE u * (nL u * 50 + 40) + 10) (sr2bPairsMid_ends (numR := numR) (u := u)
      (PAIRS := PAIRS) (μ := μ) ha hb hnEu hnLu hu
      (by simp [hl4, Function.update_apply, g 5 (by omega), h5])
      (by simp [hl4, Function.update_apply, g 6 (by omega), h6])
      (by simp [hl4, Function.update_apply, g 10 (by omega), h10])
      (by simp [hl4, Function.update_apply, h11])
      (by simp [hl4, Function.update_apply])
      (by simp [Function.update_apply])
      (by simp)
      (by simp [hl4, Function.update_apply, h18])
      spP hsw (hWn _ (by omega)) (hWn _ (by omega)) (hWn _ (by omega)))
      (by simp only [bb, Expr.cost]; omega) ?_
    rintro ⟨l8, μ8⟩ ⟨hl8, h18', hμ8⟩
    dsimp only at hl8 h18' hμ8
    have l8_11 : l8 11 = (u : ℤ) := by
      rw [hl8 11 (by omega) (by omega) (by omega)]; simp [hl4, Function.update_apply, h11]
    refine sr_set ((u + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var l8_11) (sr_gv_const (c := 1) hw1)
      (hWn _ (by omega))) (by simp only [bb, Expr.cost]; omega)
    refine ⟨by omega, fun r hr => ?_, by simp, ?_, ?_⟩
    · dsimp only
      rw [Function.update_of_ne (by omega), hl8 r (by omega) (by omega) (by omega)]
      have n1 : r ≠ 12 := by omega
      have n2 : r ≠ 13 := by omega
      have n3 : r ≠ 14 := by omega
      have n4 : r ≠ 15 := by omega
      have n5 : r ≠ 16 := by omega
      have n6 : r ≠ 19 := by omega
      simp [hl4, Function.update_apply, n1, n2, n3, n4, n5, n6]
      exact g r hr
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact h18'
    · exact hμ8
  · intro ⟨lf, μf⟩ hI
    have ⟨_, hl, h11, _⟩ := hI
    dsimp only at hl h11
    have g2 : lf 2 = (numR : ℤ) := by rw [hl 2 (by omega), h2]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11, g2]; omega, hI⟩


/-- `sr2bPairs` is the generic list at the plan's piece counts. -/
lemma sr2bPairs_eq_gen {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (nI nJ a b p q : ℕ) :
    sr2bPairs csr nI nJ a b p q =
      sr2bGen (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) numR := rfl

set_option maxHeartbeats 2000000 in
/-- **The pair listing on the CSR data**: with `CNT[t] = sr2bSt t` (from `sr2bPrep_ends`) and
the input `L_OFF`, the RAM writes `sr2bPairs … p q` as triples at `PAIRS`. -/
theorem sr2bPairsCsr_ends {lim : Limits} {Prog : Program} {d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nI nJ a b p q CNT PAIRS : ℕ} {loc : ℕ → ℤ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < sr2CP numI nI)
    (L : Sr2bPairsLay lim numR numJ (sr2CP numI nI) nJ q
      (csr.eOff numR + csr.lOff (numR * numJ)) a b CNT csr.L_OFF PAIRS
      (sr2bPairs csr nI nJ a b p q).length)
    (hC : ∀ t ≤ numR * sr2CP numI nI, μ (CNT + t) = (sr2bSt csr nI t : ℤ))
    (h0 : loc 0 = (p : ℤ)) (h1 : loc 1 = (q : ℤ)) (h2 : loc 2 = (numR : ℤ))
    (h3 : loc 3 = (numJ : ℤ)) (h4 : loc 4 = (sr2CP numI nI : ℤ)) (h5 : loc 5 = (a : ℤ))
    (h6 : loc 6 = (b : ℤ)) (h7 : loc 7 = (nJ : ℤ)) (h8 : loc 8 = (CNT : ℤ))
    (h9 : loc 9 = (csr.L_OFF : ℤ)) (h10 : loc 10 = (PAIRS : ℤ)) :
    Ends lim Prog d sr2bPairsStmt ⟨loc, μ⟩
      (sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q))
      fun σ =>
      (∀ r, (r < 11 ∨ 19 < r) → σ.loc r = loc r) ∧
      σ.loc 18 = ((sr2bPairs csr nI nJ a b p q).length : ℤ) ∧
      σ.mem = sr2bPairsMem μ PAIRS (sr2bPairs csr nI nJ a b p q)
        (sr2bPairs csr nI nJ a b p q).length := by
  have hq := L.hq
  rw [sr2bPairs_eq_gen] at L ⊢
  refine sr2bPairs_ends ha hb hp L (st := sr2bSt csr nI) (lo := csr.lOff)
    (fun u _ => by rw [sr2bSt_succ]; omega)
    (fun u _ => by
      simp only [sr2bNE, sr2bCntE]; rw [sr2bSt_succ]; congr 2; omega)
    (fun u hu => csr.lOff_mono_le (by omega) (by
      have : (u + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, one_mul] at this; omega))
    (fun u _ => by
      simp only [sr2bNL, sr2bLEnd, sr2bLBase, Nat.add_mul, one_mul])
    (fun t _ => by unfold sr2bSt; have := ThreeSumApsp.cntLt_le (sr2bKf csr nI) t (csr.eOff numR); omega)
    (fun t ht => by have := csr.lOff_mono_le ht le_rfl; omega)
    hC csr.hlOff_mem h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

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
# W7 RAM, step 3a: the `E` side of a batch (`ModSr2BatchRamBuildE`)

`sr2bCopyStmt` copies one first piece: for sorted places `x ∈ [lo, hi)` it reads
`e = DST[x]` (the record position, `sr2bInv x`) and appends `E_I[e] − p·nI`, `E_D[e]` at
`BEI + pos`, `BED + pos`.

Locals (shared with `sr2bBuildEStmt`): `8: DST, 9: E_I, 10: E_D, 11: p·nI, 13: BEI, 14: BED,
17: pos, 22: hi, 24: x, 25: e`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Two interleaved writes -/

/-- Memory after writing `f t` at `A + t` and `g t` at `B + t` for `t < n`. -/
def sr2bWW (μ : ℕ → ℤ) (A B : ℕ) (f g : ℕ → ℤ) (n : ℕ) : ℕ → ℤ :=
  wrote (wrote μ A f n) B g n

lemma sr2bWW_zero (μ : ℕ → ℤ) (A B : ℕ) (f g : ℕ → ℤ) : sr2bWW μ A B f g 0 = μ := by
  simp [sr2bWW, wrote_zero]

lemma sr2bWW_succ {μ : ℕ → ℤ} {A B : ℕ} {f g : ℕ → ℤ} {n N : ℕ} (hn : n < N)
    (hd : A + N ≤ B ∨ B + N ≤ A) :
    Function.update (Function.update (sr2bWW μ A B f g n) (A + n) (f n)) (B + n) (g n) =
      sr2bWW μ A B f g (n + 1) := by
  funext x
  unfold sr2bWW wrote
  by_cases e2 : x = B + n
  · subst e2; rw [Function.update_self, if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne e2]
    by_cases e1 : x = A + n
    · subst e1
      rw [Function.update_self, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne e1]; split_ifs <;> first | rfl | omega

lemma sr2bWW_out {μ : ℕ → ℤ} {A B : ℕ} {f g : ℕ → ℤ} {n x : ℕ}
    (h1 : Outside A n x) (h2 : Outside B n x) : sr2bWW μ A B f g n x = μ x := by
  unfold sr2bWW; rw [wrote_rest h2, wrote_rest h1]

lemma sr2bWW_A {μ : ℕ → ℤ} {A B : ℕ} {f g : ℕ → ℤ} {n t : ℕ} (ht : t < n)
    (hd : Apart A n B n) : sr2bWW μ A B f g n (A + t) = f t := by
  unfold sr2bWW; rw [wrote_rest (by unfold Outside; unfold Apart at hd; omega), wrote_done ht]

lemma sr2bWW_B {μ : ℕ → ℤ} {A B : ℕ} {f g : ℕ → ℤ} {n t : ℕ} (ht : t < n) :
    sr2bWW μ A B f g n (B + t) = g t := by
  unfold sr2bWW; rw [wrote_done ht]

/-! ## 2. Copying one first piece -/

def sr2bCopyStmt : Stmt :=
  .while (v 24 <' v 22)
    (.set 25 (M (v 8 +' v 24)) ;;
     .store (v 13 +' v 17) (M (v 9 +' v 25) -' v 11) ;;
     .store (v 14 +' v 17) (M (v 10 +' v 25)) ;;
     .set 17 (v 17 +' k 1) ;; .set 24 (v 24 +' k 1))

set_option maxHeartbeats 2000000 in
/-- **Copy loop.** -/
lemma sr2bCopy_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {lo hi pos DST EI ED pnI BEI BED Wd : ℕ} (inv eIv eDv : ℕ → ℕ)
    (hR : ∀ x, lo ≤ x → x < hi →
      μ (DST + x) = (inv x : ℤ) ∧ μ (EI + inv x) = (eIv (inv x) : ℤ) ∧
        μ (ED + inv x) = (eDv (inv x) : ℤ) ∧ DST + x < lim.space ∧ EI + inv x < lim.space ∧
        ED + inv x < lim.space ∧ pnI ≤ eIv (inv x) ∧ eIv (inv x) ≤ Wd ∧ eDv (inv x) ≤ Wd)
    (hO : ∀ x, lo ≤ x → x < hi →
      (Outside (BEI + pos) (hi - lo) (DST + x) ∧ Outside (BED + pos) (hi - lo) (DST + x)) ∧
      (Outside (BEI + pos) (hi - lo) (EI + inv x) ∧ Outside (BED + pos) (hi - lo) (EI + inv x)) ∧
      (Outside (BEI + pos) (hi - lo) (ED + inv x) ∧ Outside (BED + pos) (hi - lo) (ED + inv x)))
    (hdW : Apart (BEI + pos) (hi - lo) (BED + pos) (hi - lo))
    (spW : BEI + pos + (hi - lo) ≤ lim.space ∧ BED + pos + (hi - lo) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((hi + Wd + 1 : ℕ) : ℤ) ≤ lim.word)
    (h8 : loc 8 = (DST : ℤ)) (h9 : loc 9 = (EI : ℤ)) (h10 : loc 10 = (ED : ℤ))
    (h11 : loc 11 = (pnI : ℤ)) (h13 : loc 13 = (BEI : ℤ)) (h14 : loc 14 = (BED : ℤ))
    (h17 : loc 17 = (pos : ℤ)) (h22 : loc 22 = (hi : ℤ)) (h24 : loc 24 = (lo : ℤ)) :
    Ends lim Prog d sr2bCopyStmt ⟨loc, μ⟩ ((hi - lo) * 50 + 10) fun σ =>
      (∀ r, r ≠ 17 → r ≠ 24 → r ≠ 25 → σ.loc r = loc r) ∧
      σ.loc 17 = ((pos + (hi - lo) : ℕ) : ℤ) ∧
      σ.mem = sr2bWW μ (BEI + pos) (BED + pos)
        (fun t => ((eIv (inv (lo + t)) - pnI : ℕ) : ℤ)) (fun t => (eDv (inv (lo + t)) : ℤ))
        (hi - lo) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by push_cast at hW; omega
  set n := hi - lo with hn
  set F := fun t => ((eIv (inv (lo + t)) - pnI : ℕ) : ℤ)
  set G := fun t => (eDv (inv (lo + t)) : ℤ)
  let K (t : ℕ) (σ : State) : Prop :=
    (∀ r, r ≠ 17 → r ≠ 24 → r ≠ 25 → σ.loc r = loc r) ∧ σ.loc 17 = ((pos + t : ℕ) : ℤ) ∧
      σ.loc 24 = ((lo + t : ℕ) : ℤ) ∧ σ.mem = sr2bWW μ (BEI + pos) (BED + pos) F G t
  refine (Ends.whileConst (Q := K n) K n 40
    ⟨fun r _ _ _ => rfl, by simp [h17], by simp [h24], by simp [sr2bWW_zero]⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl
    (fun σ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  · intro t ⟨lt, μt⟩ ht ⟨hl, h17t, h24t, hμt⟩
    dsimp only at hl h17t h24t hμt
    subst hμt
    have g : ∀ r, r ≠ 17 → r ≠ 24 → r ≠ 25 → lt r = loc r := hl
    have g22 : lt 22 = (hi : ℤ) := by rw [g 22 (by omega) (by omega) (by omega), h22]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h24t, g22]; omega, ?_⟩
    set x := lo + t with hx
    obtain ⟨r1, r2, r3, s1, s2, s3, hp, w1, w2⟩ := hR x (by omega) (by omega)
    obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, ⟨o5, o6⟩⟩ := hO x (by omega) (by omega)
    have hp1 : pos + t < pos + n := by omega
    have m1 : (sr2bWW μ (BEI + pos) (BED + pos) F G t) (DST + x) = (inv x : ℤ) := by
      rw [sr2bWW_out (by unfold Outside at o1 ⊢; omega) (by unfold Outside at o2 ⊢; omega), r1]
    have m2 : (sr2bWW μ (BEI + pos) (BED + pos) F G t) (EI + inv x) = (eIv (inv x) : ℤ) := by
      rw [sr2bWW_out (by unfold Outside at o3 ⊢; omega) (by unfold Outside at o4 ⊢; omega), r2]
    have m3 : (sr2bWW μ (BEI + pos) (BED + pos) F G t) (ED + inv x) = (eDv (inv x) : ℤ) := by
      rw [sr2bWW_out (by unfold Outside at o5 ⊢; omega) (by unfold Outside at o6 ⊢; omega), r3]
    have hsp1 := spW.1
    have hsp2 := spW.2
    refine sr_setThen (inv x : ℤ) ?_ (sr_gv_load (sr_gv_addN
      (sr_gv_var (by rw [g 8 (by omega) (by omega) (by omega), h8])) (sr_gv_var h24t) (by omega))
      (by omega) m1) (by simp only [Expr.cost]; omega)
    have l25 : Function.update lt 25 (inv x : ℤ) 25 = ((inv x : ℕ) : ℤ) := by simp
    have lr : ∀ r, r ≠ 17 → r ≠ 24 → r ≠ 25 → Function.update lt 25 (inv x : ℤ) r = loc r := by
      intro r a1 a2 a3; rw [Function.update_of_ne a3]; exact g r a1 a2 a3
    have l17 : Function.update lt 25 (inv x : ℤ) 17 = ((pos + t : ℕ) : ℤ) := by simp [h17t]
    set W0 := sr2bWW μ (BEI + pos) (BED + pos) F G t with hW0
    set l1 := Function.update lt 25 (inv x : ℤ) with hl1
    have v9 : l1 9 = ((EI : ℕ) : ℤ) := by rw [lr 9 (by omega) (by omega) (by omega), h9]
    have v10 : l1 10 = ((ED : ℕ) : ℤ) := by rw [lr 10 (by omega) (by omega) (by omega), h10]
    have v11 : l1 11 = ((pnI : ℕ) : ℤ) := by rw [lr 11 (by omega) (by omega) (by omega), h11]
    have v13 : l1 13 = ((BEI : ℕ) : ℤ) := by rw [lr 13 (by omega) (by omega) (by omega), h13]
    have v14 : l1 14 = ((BED : ℕ) : ℤ) := by rw [lr 14 (by omega) (by omega) (by omega), h14]
    have hEIw : ((EI + inv x : ℕ) : ℤ) ≤ lim.word := by
      have : ((EI + inv x : ℕ) : ℤ) < lim.space := by exact_mod_cast s2
      omega
    have hEDw : ((ED + inv x : ℕ) : ℤ) ≤ lim.word := by
      have : ((ED + inv x : ℕ) : ℤ) < lim.space := by exact_mod_cast s3
      omega
    have hBIw : ((BEI + (pos + t) : ℕ) : ℤ) ≤ lim.word := by
      have : ((BEI + (pos + t) : ℕ) : ℤ) < lim.space := by exact_mod_cast (show BEI + (pos + t) < lim.space by omega)
      omega
    have hBDw : ((BED + (pos + t) : ℕ) : ℤ) ≤ lim.word := by
      have : ((BED + (pos + t) : ℕ) : ℤ) < lim.space := by exact_mod_cast (show BED + (pos + t) < lim.space by omega)
      omega
    have hWdw : ((eIv (inv x) - pnI : ℕ) : ℤ) ≤ lim.word := by push_cast at hW ⊢; omega
    have aI : SrGives lim ⟨l1, W0⟩ (M (v 9 +' v 25) -' v 11) (F t) :=
      sr_gv_subN (sr_gv_load (sr_gv_addN (sr_gv_var v9) (sr_gv_var l25) hEIw) s2 m2)
        (sr_gv_var v11) hp hWdw
    have aD : SrGives lim ⟨l1, Function.update W0 (BEI + (pos + t)) (F t)⟩ (M (v 10 +' v 25)) (G t) :=
      sr_gv_load (sr_gv_addN (sr_gv_var v10) (sr_gv_var l25) hEDw) s3 (by
        show Function.update W0 (BEI + (pos + t)) (F t) (ED + inv x) = _
        rw [Function.update_of_ne (by unfold Outside at o5; omega)]; exact m3)
    refine sr_storeThen (BEI + (pos + t)) (F t) ?_
      ⟨sr_gv_addN (sr_gv_var v13) (sr_gv_var l17) hBIw, aI, by omega⟩
      (by simp only [Expr.cost]; omega)
    refine sr_storeThen (BED + (pos + t)) (G t) ?_
      ⟨sr_gv_addN (sr_gv_var v14) (sr_gv_var l17) hBDw, aD, by omega⟩
      (by simp only [Expr.cost]; omega)
    refine sr_setThen ((pos + t + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var l17)
      (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost]; omega)
    refine sr_set ((x + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
      rw [Function.update_of_ne (by omega), hl1, Function.update_of_ne (by omega), h24t]))
      (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost]; omega)
    refine ⟨fun r a1 a2 a3 => ?_, ?_, by simp [hx, Nat.add_assoc], ?_⟩
    · simp only [Function.update_of_ne a1, Function.update_of_ne a2]; exact lr r a1 a2 a3
    · simp only [Function.update_of_ne (show (17 : ℕ) ≠ 24 by omega), Function.update_self]
      push_cast; ring
    · dsimp only
      rw [← sr2bWW_succ (N := n) ht (by unfold Apart at hdW; omega), ← Nat.add_assoc,
        ← Nat.add_assoc]
  · intro ⟨lf, μf⟩ hK
    have ⟨hl, _, h24f, _⟩ := hK
    dsimp only at hl h24f
    have g22 : lf 22 = (hi : ℤ) := by rw [hl 22 (by omega) (by omega) (by omega), h22]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h24f, g22]; omega, hK⟩


/-! ## 3. The slot loop -/

def sr2bSlotEBody : Stmt :=
  .store (v 12 +' v 16) (v 17) ;;
  .ite (v 0 +' v 16 <' v 2)
    (.set 18 (k 3 *' (v 0 +' v 16)) ;;
     .set 19 (M (v 3 +' v 18)) ;;
     .set 20 (M (v 3 +' v 18 +' k 1)) ;;
     .store (v 15 +' v 16) (v 19) ;;
     .set 21 (M (v 4 +' v 19 *' v 5 +' v 6) +' v 20 *' v 7) ;;
     .set 23 (M (v 4 +' v 19 *' v 5 +' v 6 +' k 1)) ;;
     .set 22 (v 21 +' v 7) ;;
     .ite (v 23 <' v 22) (.set 22 (v 23)) .skip ;;
     .set 24 (v 21) ;;
     sr2bCopyStmt)
    (.store (v 15 +' v 16) (k 0)) ;;
  .set 16 (v 16 +' k 1)

/-- The `E` side of one batch. Locals: `0: c·S, 1: S, 2: #pairs, 3: PAIRS, 4: CNT, 5: P, 6: p,
7: a, 8: DST, 9: E_I, 10: E_D, 11: p·nI, 12: BEO, 13: BEI, 14: BED, 15: BP`; scratch `16–25`. -/
def sr2bBuildEStmt : Stmt :=
  .set 17 (k 0) ;; .set 16 (k 0) ;;
  .while (v 16 <' v 1) sr2bSlotEBody ;;
  .store (v 12 +' v 1) (v 17)

/-- Start of the sorted places of slot `r`'s first piece. -/
def sr2bELo (st uu kk : ℕ → ℕ) (P p a t : ℕ) : ℕ := st (uu t * P + p) + kk t * a

/-- End of the sorted places of slot `r`'s first piece. -/
def sr2bEHi (st uu kk : ℕ → ℕ) (P p a t : ℕ) : ℕ :=
  min (sr2bELo st uu kk P p a t + a) (st (uu t * P + p + 1))

/-- Generic `E` list of slot `r`. -/
def sr2bER (st uu kk inv eIv eDv : ℕ → ℕ) (CS NP P p a pnI r : ℕ) : List (ℕ × ℕ) :=
  if CS + r < NP then
    (List.range' (sr2bELo st uu kk P p a (CS + r))
      (sr2bEHi st uu kk P p a (CS + r) - sr2bELo st uu kk P p a (CS + r))).map
        fun x => (eIv (inv x) - pnI, eDv (inv x))
  else []

/-- Generic back-pointer of slot `r`. -/
def sr2bBPv (uu : ℕ → ℕ) (CS NP r : ℕ) : ℕ := if CS + r < NP then uu (CS + r) else 0

/-- Region layout of the `E` builder. -/
structure Sr2bBuildELay (lim : Limits) (S NP PAIRS CNT NC DST NDST EI ED NE BEO BEI BED BP TOT
    Wd : ℕ) : Prop where
  spP : PAIRS + 3 * NP ≤ lim.space
  spC : CNT + NC ≤ lim.space
  spD : DST + NDST ≤ lim.space
  spI : EI + NE ≤ lim.space
  spE : ED + NE ≤ lim.space
  spO : BEO + (S + 1) ≤ lim.space
  spBI : BEI + TOT ≤ lim.space
  spBD : BED + TOT ≤ lim.space
  spBP : BP + S ≤ lim.space
  dOI : Apart BEO (S + 1) BEI TOT
  dOD : Apart BEO (S + 1) BED TOT
  dOP : Apart BEO (S + 1) BP S
  dID : Apart BEI TOT BED TOT
  dIP : Apart BEI TOT BP S
  dDP : Apart BED TOT BP S
  /-- Inputs lie outside the outputs. -/
  dIn : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (CNT ≤ y ∧ y < CNT + NC) ∨
      (DST ≤ y ∧ y < DST + NDST) ∨ (EI ≤ y ∧ y < EI + NE) ∨ (ED ≤ y ∧ y < ED + NE)) →
    Outside BEO (S + 1) y ∧ Outside BEI TOT y ∧ Outside BED TOT y ∧ Outside BP S y
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((Wd + Wd + 1 : ℕ) : ℤ) ≤ lim.word


/-- Memory invariant of the `E` builder after `r` slots. -/
def Sr2bEInv (μ0 μ : ℕ → ℤ) (BEO BEI BED BP S TOT : ℕ) (ER : ℕ → List (ℕ × ℕ))
    (bpv : ℕ → ℕ) (r : ℕ) : Prop :=
  (∀ r' < r, μ (BEO + r') = (sr2bOff (fun r => (ER r).length) r' : ℤ) ∧
    μ (BP + r') = (bpv r' : ℤ)) ∧
  (∀ r' < r, ∀ t (ht : t < (ER r').length),
    μ (BEI + (sr2bOff (fun r => (ER r).length) r' + t)) = (((ER r')[t]'ht).1 : ℤ) ∧
    μ (BED + (sr2bOff (fun r => (ER r).length) r' + t)) = (((ER r')[t]'ht).2 : ℤ)) ∧
  (∀ y, Outside BEO (S + 1) y → Outside BEI TOT y → Outside BED TOT y → Outside BP S y →
    μ y = μ0 y)

lemma sr2bEInv_zero (μ0 : ℕ → ℤ) (BEO BEI BED BP S TOT : ℕ) (ER : ℕ → List (ℕ × ℕ))
    (bpv : ℕ → ℕ) : Sr2bEInv μ0 μ0 BEO BEI BED BP S TOT ER bpv 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma sr2bEInv_step {μ0 μ : ℕ → ℤ} {BEO BEI BED BP S TOT r : ℕ} {ER : ℕ → List (ℕ × ℕ)}
    {bpv : ℕ → ℕ} (hI : Sr2bEInv μ0 μ BEO BEI BED BP S TOT ER bpv r) (hr : r < S)
    (hT : sr2bOff (fun r => (ER r).length) (r + 1) ≤ TOT)
    (dOI : Apart BEO (S + 1) BEI TOT) (dOD : Apart BEO (S + 1) BED TOT)
    (dOP : Apart BEO (S + 1) BP S) (dID : Apart BEI TOT BED TOT) (dIP : Apart BEI TOT BP S)
    (dDP : Apart BED TOT BP S) (f g : ℕ → ℕ)
    (hfg : ∀ t (ht : t < (ER r).length), (ER r)[t]'ht = (f t, g t)) :
    Sr2bEInv μ0 (sr2bWW (Function.update (Function.update μ (BEO + r)
      (sr2bOff (fun r => (ER r).length) r : ℤ)) (BP + r) (bpv r : ℤ))
      (BEI + sr2bOff (fun r => (ER r).length) r) (BED + sr2bOff (fun r => (ER r).length) r)
      (fun t => (f t : ℤ)) (fun t => (g t : ℤ)) (ER r).length) BEO BEI BED BP S TOT ER bpv
      (r + 1) := by
  obtain ⟨hA, hB, hD⟩ := hI
  set off := sr2bOff (fun r => (ER r).length) with hoff
  have hs : off (r + 1) = off r + (ER r).length := sr2bOff_succ _ r
  have hmono : ∀ r' ≤ r, off r' ≤ off r := fun r' h => sr2bOff_mono _ h
  unfold Apart at dOI dOD dOP dID dIP dDP
  refine ⟨fun r' hr' => ?_, fun r' hr' t ht => ?_, fun y o1 o2 o3 o4 => ?_⟩
  · rw [sr2bWW_out (by unfold Outside; omega) (by unfold Outside; omega),
      sr2bWW_out (by unfold Outside; omega) (by unfold Outside; omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hA r' h
    · refine ⟨?_, by simp⟩
      rw [Function.update_of_ne (by omega), Function.update_self]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
    · have h1 : off r' + t < off r := by
        have := sr2bOff_succ (fun r => (ER r).length) r'
        have := hmono (r' + 1) (by omega)
        simp only [hoff] at *; omega
      have e1 := hT
      rw [hs] at e1
      rw [sr2bWW_out (x := BEI + (off r' + t)) (by unfold Outside; omega)
          (by unfold Outside; omega),
        sr2bWW_out (x := BED + (off r' + t)) (by unfold Outside; omega)
          (by unfold Outside; omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hB r' h t ht
    · rw [← Nat.add_assoc, ← Nat.add_assoc, sr2bWW_A ht (by unfold Apart; omega), sr2bWW_B ht,
        hfg t ht]
      exact ⟨rfl, rfl⟩
  · unfold Outside at o1 o2 o3 o4
    rw [sr2bWW_out (by unfold Outside; omega) (by unfold Outside; omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hD y (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)
      (by unfold Outside; omega)


private theorem sr2bE_out {B T pos len y : ℕ} (h : y < B ∨ B + T ≤ y) (hn : pos + len ≤ T) :
    y < B + pos ∨ B + pos + len ≤ y := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

set_option maxHeartbeats 8000000 in
/-- **One slot of the `E` builder.** -/
lemma sr2bSlotE_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 μ : ℕ → ℤ}
    {st uu kk inv eIv eDv : ℕ → ℕ}
    {CS S NP PAIRS CNT NC P p a DST NDST EI ED NE pnI BEO BEI BED BP TOT Wd r : ℕ}
    (L : Sr2bBuildELay lim S NP PAIRS CNT NC DST NDST EI ED NE BEO BEI BED BP TOT Wd)
    (hPm : ∀ t < NP, μ0 (PAIRS + 3 * t) = (uu t : ℤ) ∧ μ0 (PAIRS + 3 * t + 1) = (kk t : ℤ))
    (hCm : ∀ i < NC, μ0 (CNT + i) = (st i : ℤ))
    (hDm : ∀ x < NDST, μ0 (DST + x) = (inv x : ℤ))
    (hEm : ∀ e < NE, μ0 (EI + e) = (eIv e : ℤ) ∧ μ0 (ED + e) = (eDv e : ℤ))
    (hK : ∀ t < NP, uu t * P + p + 1 < NC ∧ st (uu t * P + p + 1) ≤ NDST ∧
      sr2bELo st uu kk P p a t + a ≤ Wd ∧ uu t * P + p + 1 ≤ Wd ∧ kk t * a ≤ Wd)
    (hX : ∀ t < NP, ∀ x, sr2bELo st uu kk P p a t ≤ x → x < st (uu t * P + p + 1) →
      inv x < NE ∧ pnI ≤ eIv (inv x) ∧ eIv (inv x) ≤ Wd ∧ eDv (inv x) ≤ Wd)
    (hTOT : sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length) S ≤ TOT)
    (hCSW : CS + S ≤ Wd) (hSW : S + 1 ≤ Wd) (hr : r < S)
    (hI : Sr2bEInv μ0 μ BEO BEI BED BP S TOT (sr2bER st uu kk inv eIv eDv CS NP P p a pnI)
      (sr2bBPv uu CS NP) r)
    (h0 : loc 0 = (CS : ℤ)) (h1 : loc 1 = (S : ℤ)) (h2 : loc 2 = (NP : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (CNT : ℤ)) (h5 : loc 5 = (P : ℤ))
    (h6 : loc 6 = (p : ℤ)) (h7 : loc 7 = (a : ℤ)) (h8 : loc 8 = (DST : ℤ))
    (h9 : loc 9 = (EI : ℤ)) (h10 : loc 10 = (ED : ℤ)) (h11 : loc 11 = (pnI : ℤ))
    (h12 : loc 12 = (BEO : ℤ)) (h13 : loc 13 = (BEI : ℤ)) (h14 : loc 14 = (BED : ℤ))
    (h15 : loc 15 = (BP : ℤ)) (h16 : loc 16 = (r : ℤ))
    (h17 : loc 17 = (sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length) r
      : ℤ)) :
    Ends lim Prog d sr2bSlotEBody ⟨loc, μ⟩
      (130 + (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length * 50) fun σ =>
      (∀ i, (i < 16 ∨ 25 < i) → σ.loc i = loc i) ∧ σ.loc 16 = ((r + 1 : ℕ) : ℤ) ∧
      σ.loc 17 = (sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length)
        (r + 1) : ℤ) ∧
      Sr2bEInv μ0 σ.mem BEO BEI BED BP S TOT (sr2bER st uu kk inv eIv eDv CS NP P p a pnI)
        (sr2bBPv uu CS NP) (r + 1) := by
  set ER := sr2bER st uu kk inv eIv eDv CS NP P p a pnI with hER
  set off := sr2bOff (fun r => (ER r).length) with hoff
  have hsw := L.hsw
  have hW := L.hW
  have hWn : ∀ m : ℕ, m ≤ Wd + Wd + 1 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hw1 : (1 : ℤ) ≤ lim.word := hWn 1 (by omega)
  have hspw : ∀ m : ℕ, m < lim.space → (m : ℤ) ≤ lim.word := fun m hm => by
    have : (m : ℤ) < lim.space := by exact_mod_cast hm
    omega
  have spO := L.spO
  have spBP := L.spBP
  have spP := L.spP
  have spC := L.spC
  have spD := L.spD
  have spI := L.spI
  have spE := L.spE
  have spBI := L.spBI
  have spBD := L.spBD
  have dOP := L.dOP
  unfold Apart at dOP
  have hs : off (r + 1) = off r + (ER r).length := sr2bOff_succ _ r
  have hoffS : off (r + 1) ≤ TOT := le_trans (sr2bOff_mono _ (by omega)) hTOT
  have inp : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (CNT ≤ y ∧ y < CNT + NC) ∨
      (DST ≤ y ∧ y < DST + NDST) ∨ (EI ≤ y ∧ y < EI + NE) ∨ (ED ≤ y ∧ y < ED + NE)) →
      y ≠ BEO + r ∧ y ≠ BP + r ∧ μ y = μ0 y := by
    intro y hy
    obtain ⟨o1, o2, o3, o4⟩ := L.dIn y hy
    refine ⟨by unfold Outside at o1; omega, by unfold Outside at o4; omega,
      hI.2.2 y o1 o2 o3 o4⟩
  unfold sr2bSlotEBody
  refine sr_storeThen (BEO + r) (off r : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var h12) (sr_gv_var h16)
    (hspw _ (by omega)), sr_gv_var h17, by omega⟩ (by simp only [Expr.cost]; omega)
  set μ1 := Function.update μ (BEO + r) (off r : ℤ) with hμ1
  let Q1 : State → Prop := fun σ =>
    (∀ i, (i < 16 ∨ 25 < i) → σ.loc i = loc i) ∧ σ.loc 16 = (r : ℤ) ∧
      σ.loc 17 = (off (r + 1) : ℤ) ∧
      Sr2bEInv μ0 σ.mem BEO BEI BED BP S TOT ER (sr2bBPv uu CS NP) (r + 1)
  refine sr_next (115 + (ER r).length * 50) (Q1 := Q1)
    (Ends.ite (105 + (ER r).length * 50) ⟨(sr_gv_addN (sr_gv_var h0) (sr_gv_var h16)
      (hWn _ (by omega))).1, trivial⟩ (fun hy => ?_) (fun hn => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega))
    (by simp only [Expr.cost]; omega) ?_
  rotate_left
  · -- no pair in this slot
    have hnp : ¬ CS + r < NP := by
      have := hn; simp only [Cond.Holds, Expr.val, Op.eval, h0, h16, h2] at this; push_cast at this
      omega
    have hlen : (ER r).length = 0 := by simp [hER, sr2bER, hnp]
    have hbp : sr2bBPv uu CS NP r = 0 := by simp [sr2bBPv, hnp]
    refine sr_store (BP + r) (0 : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var h15) (sr_gv_var h16)
      (hspw _ (by omega)), sr_gv_const (c := 0) (by omega), by omega⟩
      (by simp only [Expr.cost]; omega)
    have hstep := sr2bEInv_step hI hr (by rw [← hoff]; exact hoffS) L.dOI L.dOD L.dOP L.dID L.dIP
      L.dDP (fun _ => 0) (fun _ => 0) (fun t ht => by omega)
    rw [hlen, sr2bWW_zero, hbp] at hstep
    refine ⟨fun i _ => rfl, h16, by show loc 17 = _; rw [h17, hs, hlen]; rfl, ?_⟩
    simpa using hstep
  · rintro ⟨lf, μf⟩ ⟨hl, hl16, hl17, hinv⟩
    refine sr_set ((r + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var hl16) (sr_gv_const (c := 1) hw1)
      (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
    refine ⟨fun i hi => ?_, by simp, ?_, hinv⟩
    · simp only [Function.update_of_ne (show i ≠ 16 by omega)]; exact hl i hi
    · simp only [Function.update_of_ne (show (17 : ℕ) ≠ 16 by omega)]; exact hl17
  -- the slot holds pair `t = CS + r`
  have ht : CS + r < NP := by
    have := hy; simp only [Cond.Holds, Expr.val, Op.eval, h0, h16, h2] at this; push_cast at this
    omega
  set t := CS + r with htdef
  obtain ⟨mU, mK⟩ := hPm t ht
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK t ht
  have hlen : (ER r).length = sr2bEHi st uu kk P p a t - sr2bELo st uu kk P p a t := by
    rw [hER]; unfold sr2bER
    rw [if_pos (show CS + r < NP from ht), List.length_map, List.length_range']
  have hbp : sr2bBPv uu CS NP r = uu t := by
    unfold sr2bBPv; rw [if_pos (show CS + r < NP from ht)]
  set lo := sr2bELo st uu kk P p a t with hlo
  set en := st (uu t * P + p + 1) with hen
  set hi := sr2bEHi st uu kk P p a t with hhi
  have hhi' : hi = min (lo + a) en := rfl
  have hlo' : lo = st (uu t * P + p) + kk t * a := rfl
  have r1 : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (CNT ≤ y ∧ y < CNT + NC) ∨
      (DST ≤ y ∧ y < DST + NDST) ∨ (EI ≤ y ∧ y < EI + NE) ∨ (ED ≤ y ∧ y < ED + NE)) →
      y ≠ BP + r ∧ μ1 y = μ0 y := by
    intro y hy
    obtain ⟨a1, a2, a3⟩ := inp y hy
    exact ⟨a2, by rw [hμ1, Function.update_of_ne a1, a3]⟩
  -- 1: 3t
  refine sr_setThen ((3 * t : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_const (c := 3) (by omega))
    (sr_gv_addN (sr_gv_var h0) (sr_gv_var h16) (hWn _ (by omega))) (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  -- 2: uu t
  have rU : μ1 (PAIRS + 3 * t) = (uu t : ℤ) := by rw [(r1 _ (Or.inl ⟨by omega, by omega⟩)).2, mU]
  have rK : μ1 (PAIRS + 3 * t + 1) = (kk t : ℤ) := by
    rw [(r1 _ (Or.inl ⟨by omega, by omega⟩)).2, mK]
  refine sr_setThen (uu t : ℤ) ?_ (sr_gv_load (sr_gv_addN
    (sr_gv_var (w := ((PAIRS : ℕ) : ℤ)) (by simp [Function.update_apply, h3]))
    (sr_gv_var (w := ((3 * t : ℕ) : ℤ)) (by simp)) (hspw _ (by omega))) (by omega) rU)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (kk t : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var (w := ((PAIRS : ℕ) : ℤ)) (by simp [Function.update_apply, h3]))
    (sr_gv_var (w := ((3 * t : ℕ) : ℤ)) (by simp [Function.update_apply]))
      (hspw _ (by omega))) (sr_gv_const (c := 1) hw1) (hspw _ (by omega))) (by omega) rK)
    (by simp only [Expr.cost]; omega)
  -- 4: BP + r
  refine sr_storeThen (BP + r) (uu t : ℤ) ?_ ⟨sr_gv_addN
    (sr_gv_var (w := ((BP : ℕ) : ℤ)) (by simp [Function.update_apply, h15]))
    (sr_gv_var (w := ((r : ℕ) : ℤ)) (by simp [Function.update_apply, h16])) (hspw _ (by omega)),
    sr_gv_var (by simp [Function.update_apply]), by omega⟩ (by simp only [Expr.cost]; omega)
  set μ2 := Function.update μ1 (BP + r) (uu t : ℤ) with hμ2
  have r2 : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (CNT ≤ y ∧ y < CNT + NC) ∨
      (DST ≤ y ∧ y < DST + NDST) ∨ (EI ≤ y ∧ y < EI + NE) ∨ (ED ≤ y ∧ y < ED + NE)) →
      μ2 y = μ0 y := by
    intro y hy
    obtain ⟨a1, a2⟩ := r1 y hy
    rw [hμ2, Function.update_of_ne a1, a2]
  -- 5: lo
  have uP : uu t * P ≤ Wd := by omega
  have rS : μ2 (CNT + (uu t * P + p)) = (st (uu t * P + p) : ℤ) := by
    rw [r2 _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hCm _ (by omega)]
  have rE : μ2 (CNT + (uu t * P + p) + 1) = (en : ℤ) := by
    rw [r2 _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), Nat.add_assoc, hCm _ (by omega)]
  have aC : ∀ (l' : ℕ → ℤ), l' 4 = (CNT : ℤ) → l' 19 = (uu t : ℤ) → l' 5 = (P : ℤ) →
      l' 6 = (p : ℤ) → SrGives lim ⟨l', μ2⟩ (v 4 +' v 19 *' v 5 +' v 6)
        ((CNT + (uu t * P) + p : ℕ) : ℤ) := fun l' a4 a19 a5 a6 =>
    sr_gv_addN (sr_gv_addN (sr_gv_var a4) (sr_gv_mulN (sr_gv_var a19) (sr_gv_var a5)
      (hWn _ (by omega))) (hspw _ (by omega))) (sr_gv_var a6) (hspw _ (by omega))
  refine sr_setThen (lo : ℤ) ?_ (by
    rw [hlo']
    exact sr_gv_addN (sr_gv_load (aC _ (by simp [Function.update_apply, h4])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, h5])
      (by simp [Function.update_apply, h6])) (by omega) (by rw [Nat.add_assoc]; exact rS))
      (sr_gv_mulN (sr_gv_var (w := ((kk t : ℕ) : ℤ)) (by simp [Function.update_apply]))
        (sr_gv_var (w := ((a : ℕ) : ℤ)) (by simp [Function.update_apply, h7]))
        (hWn _ (by omega))) (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
  -- 6: en
  refine sr_setThen (en : ℤ) ?_ (sr_gv_load (sr_gv_addN (aC _ (by simp [Function.update_apply, h4])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, h5])
      (by simp [Function.update_apply, h6])) (sr_gv_const (c := 1) hw1) (hspw _ (by omega)))
      (by omega) (by
        show μ2 _ = _
        rw [show CNT + uu t * P + p + 1 = CNT + (uu t * P + p) + 1 by ring]; exact rE))
      (by simp only [Expr.cost]; omega)
  -- 7: lo + a
  refine sr_setThen ((lo + a : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (w := ((lo : ℕ) : ℤ)) (by simp [Function.update_apply]))
    (sr_gv_var (w := ((a : ℕ) : ℤ)) (by simp [Function.update_apply, h7])) (hWn _ (by omega)))
    (by simp only [Expr.cost]; omega)
  set L6 := Function.update (Function.update (Function.update (Function.update (Function.update
    loc 18 ((3 * t : ℕ) : ℤ)) 19 (uu t : ℤ)) 20 (kk t : ℤ)) 21 (lo : ℤ)) 23 (en : ℤ) with hL6
  have L6v : ∀ i, (i < 16 ∨ 25 < i) → L6 i = loc i := by
    intro i hi'
    have n1 : i ≠ 18 := by omega
    have n2 : i ≠ 19 := by omega
    have n3 : i ≠ 20 := by omega
    have n4 : i ≠ 21 := by omega
    have n5 : i ≠ 23 := by omega
    simp [hL6, Function.update_apply, n1, n2, n3, n4, n5]
  have L6_21 : L6 21 = (lo : ℤ) := by simp [hL6, Function.update_apply]
  have L6_23 : L6 23 = (en : ℤ) := by simp [hL6, Function.update_apply]
  -- 8: hi
  refine sr_next 10 (Q1 := fun σ => σ.loc = Function.update L6 22 (hi : ℤ) ∧ σ.mem = μ2)
    (Ends.ite 5 ⟨trivial, trivial⟩ (fun hy' => ?_) (fun hn' => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)) (by simp only [Expr.cost]; omega) ?_
  · have hlt : en < lo + a := by
      have := hy'; simp only [Cond.Holds, Expr.val, Function.update_self,
        Function.update_of_ne (show (23 : ℕ) ≠ 22 by omega), L6_23] at this
      push_cast at this; omega
    have hhv : hi = en := by rw [hhi']; exact min_eq_right (by omega)
    refine sr_set (en : ℤ) ⟨by rw [Function.update_idem, hhv], rfl⟩ (sr_gv_var (by
      rw [Function.update_of_ne (show (23 : ℕ) ≠ 22 by omega), L6_23]))
      (by simp only [Expr.cost]; omega)
  · have hge : ¬ en < lo + a := by
      have := hn'; simp only [Cond.Holds, Expr.val, Function.update_self,
        Function.update_of_ne (show (23 : ℕ) ≠ 22 by omega), L6_23] at this
      push_cast at this; omega
    have hhv : hi = lo + a := by rw [hhi']; exact min_eq_left (by omega)
    exact Ends.skip ⟨by rw [hhv], rfl⟩
  rintro ⟨l8, μ8⟩ ⟨hl8, hμ8⟩
  dsimp only at hl8 hμ8
  subst hl8 hμ8
  have hhile : hi ≤ en := by rw [hhi']; exact min_le_right _ _
  have hhila : hi ≤ lo + a := by rw [hhi']; exact min_le_left _ _
  -- 9: x := lo
  refine sr_setThen (lo : ℤ) ?_ (sr_gv_var (by
    rw [Function.update_of_ne (show (21 : ℕ) ≠ 22 by omega), L6_21]))
    (by simp only [Expr.cost]; omega)
  -- 10: copy
  have hn' : off r + (hi - lo) ≤ TOT := by rw [← hlen, ← hs]; exact hoffS
  have dID := L.dID
  have dIn := L.dIn
  unfold Apart at dID
  have l9 : ∀ i, (i < 16 ∨ 25 < i) →
      Function.update (Function.update L6 22 (hi : ℤ)) 24 (lo : ℤ) i = loc i := by
    intro i hi'
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact L6v i hi'
  have l17 : Function.update (Function.update L6 22 (hi : ℤ)) 24 (lo : ℤ) 17 = (off r : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hL6]
    simp only [Function.update_apply]; simp [h17]
  refine (sr2bCopy_ends (lo := lo) (hi := hi) (pos := off r) (Wd := Wd) (BEI := BEI) (BED := BED)
    (DST := DST) (EI := EI) (ED := ED) (pnI := pnI) inv eIv eDv
    (fun x hx1 hx2 => ?_) (fun x hx1 hx2 => ?_) (by unfold Apart; omega) ⟨by omega, by omega⟩
    hsw (hWn _ (by omega)) (by rw [l9 8 (by omega), h8]) (by rw [l9 9 (by omega), h9])
    (by rw [l9 10 (by omega), h10]) (by rw [l9 11 (by omega), h11])
    (by rw [l9 13 (by omega), h13]) (by rw [l9 14 (by omega), h14]) (by rw [l17])
    (by rw [Function.update_of_ne (by omega), Function.update_self])
    (by rw [Function.update_self])).mono (by simp only [Expr.cost]; omega) ?_
  · obtain ⟨x1, x2, x3, x4⟩ := hX t ht x hx1 (by omega)
    obtain ⟨e1, e2⟩ := hEm _ x1
    refine ⟨by rw [r2 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))), hDm _ (by omega)],
      by rw [r2 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))), e1],
      by rw [r2 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))), e2],
      by omega, by omega, by omega, x2, x3, x4⟩
  · obtain ⟨x1, -, -, -⟩ := hX t ht x hx1 (by omega)
    have o1 := dIn (DST + x) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have o2 := dIn (EI + inv x) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    have o3 := dIn (ED + inv x) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    unfold Outside at o1 o2 o3 ⊢
    obtain ⟨-, o1a, o1b, -⟩ := o1
    obtain ⟨-, o2a, o2b, -⟩ := o2
    obtain ⟨-, o3a, o3b, -⟩ := o3
    exact ⟨⟨sr2bE_out o1a hn', sr2bE_out o1b hn'⟩, ⟨sr2bE_out o2a hn', sr2bE_out o2b hn'⟩,
      ⟨sr2bE_out o3a hn', sr2bE_out o3b hn'⟩⟩
  · rintro ⟨lf, μf⟩ ⟨hlf, hlf17, hμf⟩
    dsimp only at hlf hlf17 hμf
    have e : ER r = (List.range' lo (hi - lo)).map fun x => (eIv (inv x) - pnI, eDv (inv x)) := by
      rw [hER]; unfold sr2bER; rw [if_pos (show CS + r < NP from ht)]
    have hstep := sr2bEInv_step hI hr (by rw [← hoff]; exact hoffS) L.dOI L.dOD L.dOP L.dID
      L.dIP L.dDP (fun t' => eIv (inv (lo + t')) - pnI) (fun t' => eDv (inv (lo + t')))
      (fun t' ht' => by
        rw [List.getElem_of_eq e]; simp [List.getElem_map, List.getElem_range'])
    rw [hlen, hbp] at hstep
    refine ⟨fun i hi' => ?_, ?_, ?_, ?_⟩
    · change lf i = loc i
      rw [hlf i (by omega) (by omega) (by omega)]; exact l9 i hi'
    · change lf 16 = _
      rw [hlf 16 (by omega) (by omega) (by omega)]; simp [hL6, Function.update_apply, h16]
    · change lf 17 = _
      rw [hlf17, hs, hlen]
    · rw [hμf]; exact hstep


set_option maxHeartbeats 4000000 in
/-- **RAM contract of the `E` builder** (generic): afterwards `BEO`, `BEI`, `BED` hold the CSR
of the lists `sr2bER … r`, `r < S`, and `BP[r]` the slot's row. -/
theorem sr2bBuildE_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 : ℕ → ℤ}
    {st uu kk inv eIv eDv : ℕ → ℕ}
    {CS S NP PAIRS CNT NC P p a DST NDST EI ED NE pnI BEO BEI BED BP TOT Wd : ℕ}
    (L : Sr2bBuildELay lim S NP PAIRS CNT NC DST NDST EI ED NE BEO BEI BED BP TOT Wd)
    (hPm : ∀ t < NP, μ0 (PAIRS + 3 * t) = (uu t : ℤ) ∧ μ0 (PAIRS + 3 * t + 1) = (kk t : ℤ))
    (hCm : ∀ i < NC, μ0 (CNT + i) = (st i : ℤ))
    (hDm : ∀ x < NDST, μ0 (DST + x) = (inv x : ℤ))
    (hEm : ∀ e < NE, μ0 (EI + e) = (eIv e : ℤ) ∧ μ0 (ED + e) = (eDv e : ℤ))
    (hK : ∀ t < NP, uu t * P + p + 1 < NC ∧ st (uu t * P + p + 1) ≤ NDST ∧
      sr2bELo st uu kk P p a t + a ≤ Wd ∧ uu t * P + p + 1 ≤ Wd ∧ kk t * a ≤ Wd)
    (hX : ∀ t < NP, ∀ x, sr2bELo st uu kk P p a t ≤ x → x < st (uu t * P + p + 1) →
      inv x < NE ∧ pnI ≤ eIv (inv x) ∧ eIv (inv x) ≤ Wd ∧ eDv (inv x) ≤ Wd)
    (hTOT : sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length) S ≤ TOT)
    (hCSW : CS + S ≤ Wd) (hSW : S + 1 ≤ Wd)
    (h0 : loc 0 = (CS : ℤ)) (h1 : loc 1 = (S : ℤ)) (h2 : loc 2 = (NP : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (CNT : ℤ)) (h5 : loc 5 = (P : ℤ))
    (h6 : loc 6 = (p : ℤ)) (h7 : loc 7 = (a : ℤ)) (h8 : loc 8 = (DST : ℤ))
    (h9 : loc 9 = (EI : ℤ)) (h10 : loc 10 = (ED : ℤ)) (h11 : loc 11 = (pnI : ℤ))
    (h12 : loc 12 = (BEO : ℤ)) (h13 : loc 13 = (BEI : ℤ)) (h14 : loc 14 = (BED : ℤ))
    (h15 : loc 15 = (BP : ℤ)) :
    Ends lim Prog d sr2bBuildEStmt ⟨loc, μ0⟩
      (140 * S + 50 * sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length) S
        + 30) fun σ =>
      (∀ i, (i < 16 ∨ 25 < i) → σ.loc i = loc i) ∧
      (∀ r ≤ S, σ.mem (BEO + r) =
        (sr2bOff (fun r => (sr2bER st uu kk inv eIv eDv CS NP P p a pnI r).length) r : ℤ)) ∧
      Sr2bEInv μ0 σ.mem BEO BEI BED BP S TOT (sr2bER st uu kk inv eIv eDv CS NP P p a pnI)
        (sr2bBPv uu CS NP) S := by
  set ER := sr2bER st uu kk inv eIv eDv CS NP P p a pnI with hER
  set off := sr2bOff (fun r => (ER r).length) with hoff
  have hsw := L.hsw
  have hW := L.hW
  have hWn : ∀ m : ℕ, m ≤ Wd + Wd + 1 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hw1 : (1 : ℤ) ≤ lim.word := hWn 1 (by omega)
  have spO := L.spO
  unfold sr2bBuildEStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  let I (r : ℕ) (σ : State) : Prop :=
    r ≤ S ∧ (∀ i, (i < 16 ∨ 25 < i) → σ.loc i = loc i) ∧ σ.loc 16 = (r : ℤ) ∧
      σ.loc 17 = (off r : ℤ) ∧ Sr2bEInv μ0 σ.mem BEO BEI BED BP S TOT ER (sr2bBPv uu CS NP) r
  let bb (r : ℕ) : ℕ := 130 + (ER r).length * 50
  have hsum : ∑ r ∈ Finset.range S, ((v 16 <' v 1).cost + 1 + bb r) + ((v 16 <' v 1).cost + 1)
      = 134 * S + 50 * off S + 4 := by
    have hc : (v 16 <' v 1).cost = 3 := rfl
    rw [hc, hoff]
    simp only [bb, sr2bOff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.sum_mul]
    ring
  refine sr_next (134 * S + 50 * off S + 4) (Ends.while (Q := I S) I S bb
    ⟨Nat.zero_le _, fun i hi => ?_, by simp, by simp [hoff], ?_⟩ ?_ ?_ |>.mono (le_of_eq hsum)
      fun σ h => h) (by simp only [Expr.cost]; omega) ?_
  · simp only [Function.update_of_ne (show i ≠ 16 by omega),
      Function.update_of_ne (show i ≠ 17 by omega)]
  · exact sr2bEInv_zero μ0 BEO BEI BED BP S TOT ER _
  · intro r ⟨lr, μr⟩ hr ⟨_, hl, hl16, hl17, hinv⟩
    dsimp only at hl hl16 hl17 hinv
    have g1 : lr 1 = (S : ℤ) := by rw [hl 1 (by omega), h1]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl16, g1]; omega, ?_⟩
    refine (sr2bSlotE_ends L hPm hCm hDm hEm hK hX hTOT hCSW hSW hr hinv
      (by rw [hl 0 (by omega), h0]) g1 (by rw [hl 2 (by omega), h2])
      (by rw [hl 3 (by omega), h3]) (by rw [hl 4 (by omega), h4]) (by rw [hl 5 (by omega), h5])
      (by rw [hl 6 (by omega), h6]) (by rw [hl 7 (by omega), h7]) (by rw [hl 8 (by omega), h8])
      (by rw [hl 9 (by omega), h9]) (by rw [hl 10 (by omega), h10])
      (by rw [hl 11 (by omega), h11]) (by rw [hl 12 (by omega), h12])
      (by rw [hl 13 (by omega), h13]) (by rw [hl 14 (by omega), h14])
      (by rw [hl 15 (by omega), h15]) hl16 hl17).mono le_rfl ?_
    rintro σ ⟨a1, a2, a3, a4⟩
    exact ⟨by omega, fun i hi => (a1 i hi).trans (hl i hi), a2, a3, a4⟩
  · intro ⟨lf, μf⟩ hI
    have ⟨_, hl, hl16, _⟩ := hI
    dsimp only at hl hl16
    have g1 : lf 1 = (S : ℤ) := by rw [hl 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl16, g1]; omega, hI⟩
  · rintro ⟨lf, μf⟩ ⟨_, hl, _, hl17, hinv⟩
    dsimp only at hl hl17 hinv
    refine sr_store (BEO + S) (off S : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var (by rw [hl 12 (by omega), h12]))
      (sr_gv_var (by rw [hl 1 (by omega), h1])) (by
        have : ((BEO + S : ℕ) : ℤ) < lim.space := by exact_mod_cast (show BEO + S < lim.space by omega)
        omega), sr_gv_var hl17, by omega⟩ (by simp only [Expr.cost]; omega)
    obtain ⟨hA, hB, hD⟩ := hinv
    have dOI := L.dOI
    have dOD := L.dOD
    have dOP := L.dOP
    unfold Apart at dOI dOD dOP
    have off_le : ∀ r ≤ S, off r ≤ TOT := fun r hr => le_trans (sr2bOff_mono _ hr) hTOT
    dsimp only
    simp only [← hoff] at hA hB ⊢
    refine ⟨hl, fun r hr => ?_, fun r hr => ?_, fun r hr t ht => ?_, fun y o1 o2 o3 o4 => ?_⟩
    · rcases Nat.lt_or_ge r S with h | h
      · rw [Function.update_of_ne (by omega)]; exact (hA r h).1
      · rw [show r = S by omega, Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA r hr
    · have h1 : off r + t < off S := by
        have := sr2bOff_succ (fun r => (ER r).length) r
        have := sr2bOff_mono (fun r => (ER r).length) (show r + 1 ≤ S by omega)
        simp only [hoff] at *; omega
      have := off_le S le_rfl
      have n1 : BEI + (off r + t) ≠ BEO + S := by omega
      have n2 : BED + (off r + t) ≠ BEO + S := by omega
      rw [Function.update_of_ne n1, Function.update_of_ne n2]
      exact hB r hr t ht
    · rw [Function.update_of_ne (by unfold Outside at o1; omega)]; exact hD y o1 o2 o3 o4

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
# W7 RAM, step 3a on the CSR: the `E` side of a batch (`ModSr2BatchRamECsr`)

`sr2bBuildECsr_ends` instantiates the generic `E` builder `sr2bBuildE_ends`
(`ModSr2BatchRamBuildE`) at the CSR: bucket starts `sr2bSt` (in `CNT`, from `sr2bPrep_ends`),
sorted order `sr2bInv` (in `DST`), the pairs `sr2bPairs … p q` as word triples at `PAIRS`
(from `sr2bPairsCsr_ends`). The lists written are exactly the batch lists `sr2bBE … β`
(`sr2bER_eq_BE`), of total length at most `S·a`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Reading the triples -/

lemma sr2bTriples_at (L : List (ℕ × ℕ × ℕ)) {t : ℕ} (ht : t < L.length) :
    (sr2bTriples L).getD (3 * t) 0 = (L[t]).1 ∧ (sr2bTriples L).getD (3 * t + 1) 0 = (L[t]).2.1 ∧
      (sr2bTriples L).getD (3 * t + 2) 0 = (L[t]).2.2 := by
  have hp : L.take t ++ [L[t]] <+: L := by
    rw [List.take_append_getElem ht]; exact List.take_prefix _ _
  have := sr2bTriples_getD (L.take t) L[t] L hp
  rwa [List.length_take_of_le ht.le] at this

/-- Row of pair `t` read from the triples. -/
def sr2bTU (Pr : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℕ := (sr2bTriples Pr).getD (3 * t) 0

/-- First piece of pair `t` read from the triples. -/
def sr2bTK (Pr : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℕ := (sr2bTriples Pr).getD (3 * t + 1) 0

/-- Second piece of pair `t` read from the triples. -/
def sr2bTM (Pr : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℕ := (sr2bTriples Pr).getD (3 * t + 2) 0

lemma sr2bOff_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ r < n, f r = g r) : sr2bOff f n = sr2bOff g n :=
  Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.mp hr)

lemma sr2bOff_le_mul {f : ℕ → ℕ} {c : ℕ} (h : ∀ r, f r ≤ c) : ∀ n, sr2bOff f n ≤ n * c
  | 0 => by simp
  | n + 1 => by rw [sr2bOff_succ, Nat.succ_mul]; have := sr2bOff_le_mul h n; have := h n; omega

lemma sr2bEInv_congr {μ0 μ : ℕ → ℤ} {BEO BEI BED BP S TOT : ℕ} {ER ER' : ℕ → List (ℕ × ℕ)}
    {bpv : ℕ → ℕ} (h : ∀ r < S, ER r = ER' r)
    (hI : Sr2bEInv μ0 μ BEO BEI BED BP S TOT ER bpv S) :
    Sr2bEInv μ0 μ BEO BEI BED BP S TOT ER' bpv S := by
  obtain ⟨hA, hB, hD⟩ := hI
  have ho : ∀ r ≤ S, sr2bOff (fun r => (ER r).length) r = sr2bOff (fun r => (ER' r).length) r :=
    fun r hr => sr2bOff_congr fun r' hr' => by rw [h r' (by omega)]
  refine ⟨fun r' hr' => ?_, fun r' hr' t ht => ?_, hD⟩
  · rw [← ho r' hr'.le]; exact hA r' hr'
  · have e := h r' hr'
    have ht' : t < (ER r').length := by rw [e]; exact ht
    rw [← ho r' hr'.le, ← List.getElem_of_eq e ht']
    exact hB r' hr' t ht'

section ECsr
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ) {S nI nJ a b : ℕ}

/-! ## 2. The generic lists at the CSR are the batch lists -/

variable (S nI nJ a b) in
/-- The pairs of batch `β`'s interval pair. -/
abbrev sr2bPrOf (β : sr2bIdx csr S nI nJ a b) : List (ℕ × ℕ × ℕ) :=
  sr2bPairs csr nI nJ a b β.1.1.val β.1.2.val

variable (S nI nJ a b) in
/-- The generic `E` list `sr2bER` at the CSR data of batch `β`. -/
noncomputable def sr2bERc (β : sr2bIdx csr S nI nJ a b) : ℕ → List (ℕ × ℕ) :=
  sr2bER (sr2bSt csr nI) (sr2bTU (sr2bPrOf csr S nI nJ a b β))
    (sr2bTK (sr2bPrOf csr S nI nJ a b β)) (sr2bInv csr nI) (fun e => (csr.eI e).val)
    (fun e => (csr.eD e).val) (β.2.val * S) (sr2bPrOf csr S nI nJ a b β).length (sr2CP numI nI)
    β.1.1.val a (β.1.1.val * nI)

lemma sr2bPr_get {p q t : ℕ} (ht : t < (sr2bPairs csr nI nJ a b p q).length) :
    ((sr2bPairs csr nI nJ a b p q)[t]).1 < numR ∧
      ((sr2bPairs csr nI nJ a b p q)[t]).2.1 < sr2bNE csr nI a ((sr2bPairs csr nI nJ a b p q)[t]).1 p ∧
      ((sr2bPairs csr nI nJ a b p q)[t]).2.2 < sr2bNL csr nJ b ((sr2bPairs csr nI nJ a b p q)[t]).1 q :=
  (mem_sr2bPairs csr nI nJ a b _).mp (List.getElem_mem ht)

lemma sr2bER_eq_BE (β : sr2bIdx csr S nI nJ a b) {r : ℕ} (hr : r < S) :
    sr2bERc csr S nI nJ a b β r = sr2bBE csr S nI nJ a b β r := by
  unfold sr2bBE; rw [dif_pos hr]
  unfold sr2bERc sr2bER
  cases hx : (sr2bPrOf csr S nI nJ a b β)[β.2.val * S + r]? with
  | none =>
    have hs : sr2bSlot csr S nI nJ a b β ⟨r, hr⟩ = none := by
      unfold sr2bSlot; simp only at hx ⊢; rw [hx]
    rw [hs, if_neg]
    have := List.getElem?_eq_none_iff.mp hx; omega
  | some y =>
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hv, -, -⟩ := sr2bPr_get csr hidx
    rw [hget] at hv
    have hs : sr2bSlot csr S nI nJ a b β ⟨r, hr⟩ = some (⟨y.1, hv⟩, y.2.1, y.2.2) :=
      (sr2bSlot_eq_some csr S nI nJ a b).mpr hx
    rw [hs, if_pos hidx]
    obtain ⟨e1, e2, -⟩ := sr2bTriples_at _ hidx
    rw [hget] at e1 e2
    simp only [sr2bERow, sr2bEHi, sr2bELo, sr2bTU, sr2bTK, e1, e2]

lemma sr2bBE_length_le (β : sr2bIdx csr S nI nJ a b) (r : ℕ) :
    (sr2bBE csr S nI nJ a b β r).length ≤ a := by
  unfold sr2bBE
  split_ifs with h
  · split
    · simp only [sr2bERow, List.length_map, List.length_range']; omega
    · simp
  · simp

lemma sr2bBE_off_le (β : sr2bIdx csr S nI nJ a b) (n : ℕ) :
    sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) n ≤ n * a :=
  sr2bOff_le_mul (sr2bBE_length_le csr β) n

lemma sr2bBPv_slot (β : sr2bIdx csr S nI nJ a b) (s : Fin S) (x : Fin numR × ℕ × ℕ)
    (h : sr2bSlot csr S nI nJ a b β s = some x) :
    sr2bBPv (sr2bTU (sr2bPrOf csr S nI nJ a b β)) (β.2.val * S)
      (sr2bPrOf csr S nI nJ a b β).length s.val = x.1.val := by
  rw [sr2bSlot_eq_some] at h
  obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp h
  unfold sr2bBPv; rw [if_pos hidx]
  have := (sr2bTriples_at _ hidx).1
  rw [hget] at this; exact this

/-! ## 3. The `E` builder on the CSR -/

set_option maxHeartbeats 4000000 in
/-- **The `E` side of batch `β` on the CSR**: afterwards `BEO/BEI/BED` hold the CSR of the batch
lists `sr2bBE … β`, and `BP[r]` the row of slot `r`. -/
theorem sr2bBuildECsr_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 : ℕ → ℤ}
    (ha : 0 < a) (hnI : 0 < nI) (β : sr2bIdx csr S nI nJ a b)
    {PAIRS CNT DST BEO BEI BED BP Wd : ℕ}
    (L : Sr2bBuildELay lim S (sr2bPrOf csr S nI nJ a b β).length PAIRS CNT
      (numR * sr2CP numI nI + 1) DST (csr.eOff numR) csr.E_I csr.E_D (csr.eOff numR)
      BEO BEI BED BP (S * a) Wd)
    (hWd : csr.eOff numR + numR * sr2CP numI nI + numI + 2 ^ w + a + β.2.val * S + S + 1 ≤ Wd)
    (hPm : ∀ x < 3 * (sr2bPrOf csr S nI nJ a b β).length,
      μ0 (PAIRS + x) = ((sr2bTriples (sr2bPrOf csr S nI nJ a b β)).getD x 0 : ℤ))
    (hCm : ∀ t ≤ numR * sr2CP numI nI, μ0 (CNT + t) = (sr2bSt csr nI t : ℤ))
    (hDm : ∀ x < csr.eOff numR, μ0 (DST + x) = (sr2bInv csr nI x : ℤ))
    (hEm : ∀ e < csr.eOff numR,
      μ0 (csr.E_I + e) = ((csr.eI e).val : ℤ) ∧ μ0 (csr.E_D + e) = ((csr.eD e).val : ℤ))
    (h0 : loc 0 = ((β.2.val * S : ℕ) : ℤ)) (h1 : loc 1 = (S : ℤ))
    (h2 : loc 2 = ((sr2bPrOf csr S nI nJ a b β).length : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (CNT : ℤ)) (h5 : loc 5 = (sr2CP numI nI : ℤ))
    (h6 : loc 6 = (β.1.1.val : ℤ)) (h7 : loc 7 = (a : ℤ)) (h8 : loc 8 = (DST : ℤ))
    (h9 : loc 9 = (csr.E_I : ℤ)) (h10 : loc 10 = (csr.E_D : ℤ))
    (h11 : loc 11 = ((β.1.1.val * nI : ℕ) : ℤ))
    (h12 : loc 12 = (BEO : ℤ)) (h13 : loc 13 = (BEI : ℤ)) (h14 : loc 14 = (BED : ℤ))
    (h15 : loc 15 = (BP : ℤ)) :
    Ends lim Prog d sr2bBuildEStmt ⟨loc, μ0⟩ (140 * S + 50 * (S * a) + 30) fun σ =>
      (∀ i, (i < 16 ∨ 25 < i) → σ.loc i = loc i) ∧
      (∀ r ≤ S, σ.mem (BEO + r) =
        (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r : ℤ)) ∧
      Sr2bEInv μ0 σ.mem BEO BEI BED BP S (S * a) (sr2bBE csr S nI nJ a b β)
        (sr2bBPv (sr2bTU (sr2bPrOf csr S nI nJ a b β)) (β.2.val * S)
          (sr2bPrOf csr S nI nJ a b β).length) S := by
  generalize hW2 : 2 ^ w = W2 at hWd
  set Pr := sr2bPrOf csr S nI nJ a b β with hPr
  set P := sr2CP numI nI with hP
  set N := csr.eOff numR with hN
  have hp : β.1.1.val < P := β.1.1.isLt
  have hWd' : N + numR * P + numI + W2 + a + β.2.val * S + S + 1 ≤ Wd := hWd
  clear hWd
  have hEq : ∀ r < S, sr2bERc csr S nI nJ a b β r = sr2bBE csr S nI nJ a b β r :=
    fun r hr => sr2bER_eq_BE csr β hr
  have hoff : ∀ r ≤ S, sr2bOff (fun r => (sr2bERc csr S nI nJ a b β r).length) r =
      sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r :=
    fun r hr => sr2bOff_congr fun r' hr' => by rw [hEq r' (by omega)]
  -- per-pair facts
  have pair : ∀ t < Pr.length, sr2bTU Pr t < numR ∧
      sr2bTK Pr t * a < sr2bCntE csr nI (sr2bTU Pr t) β.1.1.val := by
    intro t ht
    obtain ⟨hv, hk, -⟩ := sr2bPr_get csr ht
    obtain ⟨e1, e2, -⟩ := sr2bTriples_at Pr ht
    refine ⟨by unfold sr2bTU; rw [e1]; exact hv, ?_⟩
    unfold sr2bTU sr2bTK; rw [e1, e2]
    exact (sr2b_lt_ceil_iff ha).mp hk
  have stN : ∀ t, sr2bSt csr nI t ≤ N := fun t => cntLt_le _ _ _
  have stS : ∀ t, sr2bSt csr nI (t + 1) = sr2bSt csr nI t + cntEq (sr2bKf csr nI) t N :=
    fun t => sr2bSt_succ csr t
  refine (sr2bBuildE_ends (Wd := Wd) (TOT := S * a) (NC := numR * P + 1) (NDST := N) (NE := N)
    (st := sr2bSt csr nI) (uu := sr2bTU Pr) (kk := sr2bTK Pr) (inv := sr2bInv csr nI)
    (eIv := fun e => (csr.eI e).val) (eDv := fun e => (csr.eD e).val) (CS := β.2.val * S)
    (pnI := β.1.1.val * nI) (P := P) (p := β.1.1.val) (NP := Pr.length) L
    (fun t ht => by
      refine ⟨by rw [hPm _ (by omega)]; rfl, by rw [Nat.add_assoc, hPm _ (by omega)]; rfl⟩)
    (fun i hi => hCm i (by omega)) hDm hEm
    (fun t ht => by
      obtain ⟨hu, hk⟩ := pair t ht
      have hkey := sr2b_key_lt hu hp
      have := stS (sr2bTU Pr t * P + β.1.1.val)
      have := stN (sr2bTU Pr t * P + β.1.1.val + 1)
      unfold sr2bCntE at hk
      simp only [← hP, ← hN] at hk
      refine ⟨by omega, stN _, ?_, by omega, by omega⟩
      unfold sr2bELo; omega)
    (fun t ht x hx1 hx2 => by
      obtain ⟨hu, -⟩ := pair t ht
      have hlo : sr2bSt csr nI (sr2bTU Pr t * P + β.1.1.val) ≤ x := by
        unfold sr2bELo at hx1; omega
      obtain ⟨hj, hk, -⟩ := sr2bInv_bucket csr hlo hx2
      set j := sr2bInv csr nI x
      obtain ⟨u, hu', hu1, hu2⟩ := sr2bRow_exists csr hj
      have hkey := sr2bKey_eq csr (nI := nI) (P := P) hu' hu1 hu2
      unfold sr2bKf at hk; rw [hk] at hkey
      obtain ⟨-, hpj⟩ := sr2b_key_inj hp (sr2_lt_ceil hnI (csr.eI j).isLt) hkey
      have hge : β.1.1.val * nI ≤ (csr.eI j).val := by
        have := Nat.div_mul_le_self (csr.eI j).val nI; rw [← hpj] at this; exact this
      have := (csr.eI j).isLt
      have : (csr.eD j).val < W2 := by rw [← hW2]; exact ZMod.val_lt _
      exact ⟨hj, hge, by omega, by omega⟩)
    ((hoff S le_rfl).trans_le (sr2bBE_off_le csr β S)) (by omega) (by omega)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).mono ?_ ?_
  · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 50
      ((hoff S le_rfl).trans_le (sr2bBE_off_le csr β S))) _) _
  · rintro σ ⟨g1, g2, g3⟩
    exact ⟨g1, fun r hr => (g2 r hr).trans (congrArg (fun n : ℕ => (n : ℤ)) (hoff r hr)),
      sr2bEInv_congr hEq g3⟩

end ECsr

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
# W7 RAM, step 3b: the `L` side of a batch (`ModSr2BatchRamBuildL`)

`sr2bBuildLStmt` runs over the `NC = S·nJ` cells `idx = r·nJ + j'` of a batch in one flat loop
(counters `j' = idx % nJ`, `r = idx / nJ`, no division). For a cell whose slot holds pair
`t = CS + r < NP` (row `u = uu t`, second piece `m = mm t`) and whose name `qnJ + j' < numJ`, it
copies the `L` values at positions
`[max(lo(row + j'), ps), min(lo(row + j' + 1), ps + b))` (`row = u·numJ + qnJ`,
`ps = lo(row) + m·b`) to `BLV + pos`, after writing `BLO[idx] = pos`. Finally `BLO[NC] = pos`.

Locals: `0: CS, 1: NC, 2: NP, 3: PAIRS, 4: L_OFF, 5: L_VAL, 6: numJ, 7: qnJ, 8: nJ, 9: b,
10: BLO, 11: BLV`; scratch `12: idx, 13: j', 14: r, 15: pos, 16: 3t, 17: u, 18: m, 19: row,
20: ps, 21: pe, 22: x, 23: hi`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. The copy loop -/

def sr2bCopyLStmt : Stmt :=
  .while (v 22 <' v 23)
    (.store (v 11 +' v 15) (M (v 5 +' v 22)) ;;
     .set 15 (v 15 +' k 1) ;; .set 22 (v 22 +' k 1))

set_option maxHeartbeats 1000000 in
/-- **Copy loop** of the `L` side. -/
lemma sr2bCopyL_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {lo hi pos LV BLV : ℕ} (lv : ℕ → ℕ)
    (hR : ∀ x, lo ≤ x → x < hi → μ (LV + x) = (lv x : ℤ) ∧ LV + x < lim.space ∧
      Outside (BLV + pos) (hi - lo) (LV + x))
    (spW : BLV + pos + (hi - lo) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((hi + 1 : ℕ) : ℤ) ≤ lim.word)
    (h5 : loc 5 = (LV : ℤ)) (h11 : loc 11 = (BLV : ℤ)) (h15 : loc 15 = (pos : ℤ))
    (h22 : loc 22 = (lo : ℤ)) (h23 : loc 23 = (hi : ℤ)) :
    Ends lim Prog d sr2bCopyLStmt ⟨loc, μ⟩ ((hi - lo) * 30 + 10) fun σ =>
      (∀ r, r ≠ 15 → r ≠ 22 → σ.loc r = loc r) ∧
      σ.loc 15 = ((pos + (hi - lo) : ℕ) : ℤ) ∧
      σ.mem = wrote μ (BLV + pos) (fun t => (lv (lo + t) : ℤ)) (hi - lo) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by push_cast at hW; omega
  set n := hi - lo with hn
  let K (t : ℕ) (σ : State) : Prop :=
    (∀ r, r ≠ 15 → r ≠ 22 → σ.loc r = loc r) ∧ σ.loc 15 = ((pos + t : ℕ) : ℤ) ∧
      σ.loc 22 = ((lo + t : ℕ) : ℤ) ∧ σ.mem = wrote μ (BLV + pos) (fun t => (lv (lo + t) : ℤ)) t
  refine (Ends.whileConst (Q := K n) K n 20
    ⟨fun r _ _ => rfl, by simp [h15], by simp [h22], by simp [wrote_zero]⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl
    (fun σ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  · intro t ⟨lt, μt⟩ ht ⟨hl, h15t, h22t, hμt⟩
    dsimp only at hl h15t h22t hμt
    subst hμt
    have g23 : lt 23 = (hi : ℤ) := by rw [hl 23 (by omega) (by omega), h23]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h22t, g23]; omega, ?_⟩
    obtain ⟨r1, s1, o1⟩ := hR (lo + t) (by omega) (by omega)
    have m1 : wrote μ (BLV + pos) (fun t => (lv (lo + t) : ℤ)) t (LV + (lo + t)) =
        (lv (lo + t) : ℤ) := by
      rw [wrote_rest (by unfold Outside at o1 ⊢; omega), r1]
    have hsp : BLV + (pos + t) < lim.space := by omega
    have hBw : ((BLV + (pos + t) : ℕ) : ℤ) ≤ lim.word := by
      have : ((BLV + (pos + t) : ℕ) : ℤ) < lim.space := by exact_mod_cast hsp
      omega
    have hLw : ((LV + (lo + t) : ℕ) : ℤ) ≤ lim.word := by
      have : ((LV + (lo + t) : ℕ) : ℤ) < lim.space := by exact_mod_cast s1
      omega
    refine sr_storeThen (BLV + (pos + t)) (lv (lo + t) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var (by rw [hl 11 (by omega) (by omega), h11])) (sr_gv_var h15t) hBw,
        sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl 5 (by omega) (by omega), h5]))
          (sr_gv_var h22t) hLw) s1 m1, hsp⟩ (by simp only [Expr.cost]; omega)
    refine sr_setThen ((pos + t + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h15t)
      (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost]; omega)
    refine sr_set ((lo + t + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
      rw [Function.update_of_ne (by omega), h22t]))
      (sr_gv_const (c := 1) hw1) (by push_cast at hW ⊢; omega)) (by simp only [Expr.cost]; omega)
    refine ⟨fun r a1 a2 => ?_, ?_, by simp [Nat.add_assoc], ?_⟩
    · simp only [Function.update_of_ne a1, Function.update_of_ne a2]; exact hl r a1 a2
    · simp only [Function.update_of_ne (show (15 : ℕ) ≠ 22 by omega), Function.update_self]
      push_cast; ring
    · dsimp only
      rw [← Nat.add_assoc, ← wrote_succ]
  · intro ⟨lf, μf⟩ hK
    have ⟨hl, _, h22f, _⟩ := hK
    dsimp only at hl h22f
    have g23 : lf 23 = (hi : ℤ) := by rw [hl 23 (by omega) (by omega), h23]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h22f, g23]; omega, hK⟩

/-! ## 2. The lists and the invariant -/

/-- Start of the second piece of pair `t` (CSR position). -/
def sr2bLPs (uu mm lo : ℕ → ℕ) (numJ qnJ b t : ℕ) : ℕ := lo (uu t * numJ + qnJ) + mm t * b

/-- First copied position of cell `idx`. -/
def sr2bLLo (uu mm lo : ℕ → ℕ) (CS numJ qnJ nJ b idx : ℕ) : ℕ :=
  max (lo (uu (CS + idx / nJ) * numJ + qnJ + idx % nJ)) (sr2bLPs uu mm lo numJ qnJ b (CS + idx / nJ))

/-- End of the copied positions of cell `idx`. -/
def sr2bLHi (uu mm lo : ℕ → ℕ) (CS numJ qnJ nJ b idx : ℕ) : ℕ :=
  min (lo (uu (CS + idx / nJ) * numJ + qnJ + idx % nJ + 1))
    (sr2bLPs uu mm lo numJ qnJ b (CS + idx / nJ) + b)

/-- Generic `L` list of cell `idx`. -/
def sr2bLR (uu mm lo lv : ℕ → ℕ) (CS NP numJ qnJ nJ b idx : ℕ) : List ℕ :=
  if CS + idx / nJ < NP ∧ qnJ + idx % nJ < numJ then
    (List.range' (sr2bLLo uu mm lo CS numJ qnJ nJ b idx)
      (sr2bLHi uu mm lo CS numJ qnJ nJ b idx - sr2bLLo uu mm lo CS numJ qnJ nJ b idx)).map lv
  else []

/-- Memory invariant of the `L` builder after `n` cells. -/
def Sr2bLInv (μ0 μ : ℕ → ℤ) (BLO BLV NC TOT : ℕ) (LR : ℕ → List ℕ) (n : ℕ) : Prop :=
  (∀ i < n, μ (BLO + i) = (sr2bOff (fun r => (LR r).length) i : ℤ)) ∧
  (∀ i < n, ∀ t (ht : t < (LR i).length),
    μ (BLV + (sr2bOff (fun r => (LR r).length) i + t)) = (((LR i)[t]'ht) : ℤ)) ∧
  (∀ y, Outside BLO (NC + 1) y → Outside BLV TOT y → μ y = μ0 y)

lemma sr2bLInv_zero (μ0 : ℕ → ℤ) (BLO BLV NC TOT : ℕ) (LR : ℕ → List ℕ) :
    Sr2bLInv μ0 μ0 BLO BLV NC TOT LR 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma sr2bLInv_step {μ0 μ : ℕ → ℤ} {BLO BLV NC TOT n : ℕ} {LR : ℕ → List ℕ}
    (hI : Sr2bLInv μ0 μ BLO BLV NC TOT LR n) (hn : n < NC)
    (hT : sr2bOff (fun r => (LR r).length) (n + 1) ≤ TOT) (dOV : Apart BLO (NC + 1) BLV TOT)
    (f : ℕ → ℕ) (hf : ∀ t (ht : t < (LR n).length), (LR n)[t]'ht = f t) :
    Sr2bLInv μ0 (wrote (Function.update μ (BLO + n) (sr2bOff (fun r => (LR r).length) n : ℤ))
      (BLV + sr2bOff (fun r => (LR r).length) n) (fun t => (f t : ℤ)) (LR n).length)
      BLO BLV NC TOT LR (n + 1) := by
  obtain ⟨hA, hB, hD⟩ := hI
  set off := sr2bOff (fun r => (LR r).length) with hoff
  have hs : off (n + 1) = off n + (LR n).length := sr2bOff_succ _ n
  have hmono : ∀ r' ≤ n, off r' ≤ off n := fun r' h => sr2bOff_mono _ h
  unfold Apart at dOV
  refine ⟨fun i hi => ?_, fun i hi t ht => ?_, fun y o1 o2 => ?_⟩
  · rw [wrote_rest (by unfold Outside; omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [Function.update_of_ne (by omega)]; exact hA i h
    · rw [Function.update_self]
  · simp only [← hoff] at ht ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · have h1 : off i + t < off n := by
        have := sr2bOff_succ (fun r => (LR r).length) i
        have := hmono (i + 1) (by omega)
        simp only [← hoff] at *; omega
      rw [wrote_rest (by unfold Outside; omega), Function.update_of_ne (by omega)]
      exact hB i h t ht
    · rw [← Nat.add_assoc, wrote_done ht, hf t ht]
  · unfold Outside at o1 o2
    rw [wrote_rest (by unfold Outside; omega), Function.update_of_ne (by omega)]
    exact hD y (by unfold Outside; omega) (by unfold Outside; omega)

/-! ## 3. One cell -/

def sr2bCellLBody : Stmt :=
  .store (v 10 +' v 12) (v 15) ;;
  .ite (v 0 +' v 14 <' v 2)
    (.ite (v 7 +' v 13 <' v 6)
      (.set 16 (k 3 *' (v 0 +' v 14)) ;;
       .set 17 (M (v 3 +' v 16)) ;;
       .set 18 (M (v 3 +' v 16 +' k 2)) ;;
       .set 19 (v 17 *' v 6 +' v 7) ;;
       .set 20 (M (v 4 +' v 19) +' v 18 *' v 9) ;;
       .set 21 (v 20 +' v 9) ;;
       .set 22 (M (v 4 +' v 19 +' v 13)) ;;
       .ite (v 22 <' v 20) (.set 22 (v 20)) .skip ;;
       .set 23 (M (v 4 +' v 19 +' v 13 +' k 1)) ;;
       .ite (v 21 <' v 23) (.set 23 (v 21)) .skip ;;
       sr2bCopyLStmt)
      .skip)
    .skip ;;
  .set 12 (v 12 +' k 1) ;;
  .set 13 (v 13 +' k 1) ;;
  .ite (v 13 =' v 8) (.set 13 (k 0) ;; .set 14 (v 14 +' k 1)) .skip

/-- The `L` side of one batch. -/
def sr2bBuildLStmt : Stmt :=
  .set 15 (k 0) ;; .set 12 (k 0) ;; .set 13 (k 0) ;; .set 14 (k 0) ;;
  .while (v 12 <' v 1) sr2bCellLBody ;;
  .store (v 10 +' v 1) (v 15)

/-- Region layout of the `L` builder. -/
structure Sr2bBuildLLay (lim : Limits) (NP PAIRS NLO LO NLV LV NC BLO BLV TOT Wd : ℕ) : Prop where
  spP : PAIRS + 3 * NP ≤ lim.space
  spLO : LO + NLO + 1 ≤ lim.space
  spLV : LV + NLV ≤ lim.space
  spO : BLO + (NC + 1) ≤ lim.space
  spV : BLV + TOT ≤ lim.space
  dOV : Apart BLO (NC + 1) BLV TOT
  dIn : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (LO ≤ y ∧ y < LO + NLO + 1) ∨
      (LV ≤ y ∧ y < LV + NLV)) → Outside BLO (NC + 1) y ∧ Outside BLV TOT y
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((Wd + Wd + 1 : ℕ) : ℤ) ≤ lim.word

set_option maxHeartbeats 8000000 in
/-- **One cell of the `L` builder.** -/
lemma sr2bCellL_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 μ : ℕ → ℤ}
    {uu mm lo lv : ℕ → ℕ}
    {CS NC NP PAIRS LO NLO LV NLV numJ qnJ nJ b BLO BLV TOT Wd n : ℕ}
    (L : Sr2bBuildLLay lim NP PAIRS NLO LO NLV LV NC BLO BLV TOT Wd)
    (hPm : ∀ t < NP, μ0 (PAIRS + 3 * t) = (uu t : ℤ) ∧ μ0 (PAIRS + 3 * t + 2) = (mm t : ℤ))
    (hLO : ∀ y ≤ NLO, μ0 (LO + y) = (lo y : ℤ) ∧ lo y ≤ NLV ∧ lo y ≤ Wd)
    (hLV : ∀ x < NLV, μ0 (LV + x) = (lv x : ℤ))
    (hK : ∀ t < NP, uu t * numJ + numJ ≤ NLO ∧ sr2bLPs uu mm lo numJ qnJ b t + b ≤ Wd ∧
      mm t * b ≤ Wd)
    (hTOT : sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) NC ≤ TOT)
    (hnJ : 0 < nJ) (hq : qnJ ≤ numJ) (hWd : CS + NC + numJ + nJ + NLO + 1 ≤ Wd) (hn : n < NC)
    (hI : Sr2bLInv μ0 μ BLO BLV NC TOT (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b) n)
    (h0 : loc 0 = (CS : ℤ)) (h1 : loc 1 = (NC : ℤ)) (h2 : loc 2 = (NP : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (LO : ℤ)) (h5 : loc 5 = (LV : ℤ))
    (h6 : loc 6 = (numJ : ℤ)) (h7 : loc 7 = (qnJ : ℤ)) (h8 : loc 8 = (nJ : ℤ))
    (h9 : loc 9 = (b : ℤ)) (h10 : loc 10 = (BLO : ℤ)) (h11 : loc 11 = (BLV : ℤ))
    (h12 : loc 12 = (n : ℤ)) (h13 : loc 13 = ((n % nJ : ℕ) : ℤ))
    (h14 : loc 14 = ((n / nJ : ℕ) : ℤ))
    (h15 : loc 15 =
      (sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) n : ℤ)) :
    Ends lim Prog d sr2bCellLBody ⟨loc, μ⟩
      (200 + (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b n).length * 30) fun σ =>
      (∀ i, (i < 12 ∨ 23 < i) → σ.loc i = loc i) ∧ σ.loc 12 = ((n + 1 : ℕ) : ℤ) ∧
      σ.loc 13 = (((n + 1) % nJ : ℕ) : ℤ) ∧ σ.loc 14 = (((n + 1) / nJ : ℕ) : ℤ) ∧
      σ.loc 15 = (sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) (n + 1)
        : ℤ) ∧
      Sr2bLInv μ0 σ.mem BLO BLV NC TOT (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b) (n + 1) := by
  set LR := sr2bLR uu mm lo lv CS NP numJ qnJ nJ b with hLR
  set off := sr2bOff (fun r => (LR r).length) with hoff
  have hsw := L.hsw
  have hW := L.hW
  have hWn : ∀ m : ℕ, m ≤ Wd + Wd + 1 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hw1 : (1 : ℤ) ≤ lim.word := hWn 1 (by omega)
  have hspw : ∀ m : ℕ, m < lim.space → (m : ℤ) ≤ lim.word := fun m hm => by
    have : (m : ℤ) < lim.space := by exact_mod_cast hm
    omega
  have spP := L.spP
  have spLO := L.spLO
  have spLV := L.spLV
  have spO := L.spO
  have spV := L.spV
  have dOV := L.dOV
  unfold Apart at dOV
  have hs : off (n + 1) = off n + (LR n).length := sr2bOff_succ _ n
  have hoffS : off (n + 1) ≤ TOT := le_trans (sr2bOff_mono _ (by omega)) hTOT
  have hjlt : n % nJ < nJ := Nat.mod_lt _ hnJ
  have hrle : n / nJ ≤ n := Nat.div_le_self _ _
  have inp : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (LO ≤ y ∧ y < LO + NLO + 1) ∨
      (LV ≤ y ∧ y < LV + NLV)) → y ≠ BLO + n ∧ μ y = μ0 y := by
    intro y hy
    obtain ⟨o1, o2⟩ := L.dIn y hy
    exact ⟨by unfold Outside at o1; omega, hI.2.2 y o1 o2⟩
  -- the tail: counters
  have tail : ∀ (l : ℕ → ℤ) (μf : ℕ → ℤ), (∀ i, (i < 15 ∨ 23 < i) → l i = loc i) →
      l 15 = (off (n + 1) : ℤ) → Sr2bLInv μ0 μf BLO BLV NC TOT LR (n + 1) →
      Ends lim Prog d (.set 12 (v 12 +' k 1) ;; .set 13 (v 13 +' k 1) ;;
        .ite (v 13 =' v 8) (.set 13 (k 0) ;; .set 14 (v 14 +' k 1)) .skip) ⟨l, μf⟩ 30
        fun σ => (∀ i, (i < 12 ∨ 23 < i) → σ.loc i = loc i) ∧ σ.loc 12 = ((n + 1 : ℕ) : ℤ) ∧
          σ.loc 13 = (((n + 1) % nJ : ℕ) : ℤ) ∧ σ.loc 14 = (((n + 1) / nJ : ℕ) : ℤ) ∧
          σ.loc 15 = (off (n + 1) : ℤ) ∧ Sr2bLInv μ0 σ.mem BLO BLV NC TOT LR (n + 1) := by
    intro l μf hl hl15 hinv
    obtain ⟨dA, dB⟩ := sr2b_divmod_succ (i := n) hnJ
    refine sr_setThen ((n + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by rw [hl 12 (by omega), h12]))
      (sr_gv_const (c := 1) hw1) (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
    refine sr_setThen ((n % nJ + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
      rw [Function.update_of_ne (by omega), hl 13 (by omega), h13]))
      (sr_gv_const (c := 1) hw1) (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
    have g8 : Function.update (Function.update l 12 ((n + 1 : ℕ) : ℤ)) 13
        ((n % nJ + 1 : ℕ) : ℤ) 8 = (nJ : ℤ) := by
      simp only [Function.update_apply]; simp [hl 8 (by omega), h8]
    refine Ends.ite 10 ⟨trivial, trivial⟩ (fun hy => ?_) (fun hn' => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have he : n % nJ + 1 = nJ := by
        have := hy; simp only [Cond.Holds, Expr.val, Function.update_self, g8] at this
        exact_mod_cast this
      obtain ⟨e1, e2⟩ := dA he
      refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega))
        (by simp only [Expr.cost]; omega)
      refine sr_set ((n / nJ + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
        simp only [Function.update_apply]; simp [hl 14 (by omega), h14]))
        (sr_gv_const (c := 1) hw1) (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
      refine ⟨fun i hi => ?_, by simp [Function.update_apply], ?_, ?_, ?_, hinv⟩
      · have n1 : i ≠ 12 := by omega
        have n2 : i ≠ 13 := by omega
        have n3 : i ≠ 14 := by omega
        simp only [Function.update_apply, n1, n2, n3, if_false]; exact hl i (by omega)
      · simp [Function.update_apply, e2]
      · simp [Function.update_apply, e1]
      · simp only [Function.update_apply]; simp [hl15]
    · have he : n % nJ + 1 ≠ nJ := by
        intro h; apply hn'
        simp only [Cond.Holds, Expr.val, Function.update_self, g8]; exact_mod_cast h
      obtain ⟨e1, e2⟩ := dB he
      refine Ends.skip ⟨fun i hi => ?_, by simp [Function.update_apply], ?_, ?_, ?_, hinv⟩
      · have n1 : i ≠ 12 := by omega
        have n2 : i ≠ 13 := by omega
        simp only [Function.update_apply, n1, n2, if_false]; exact hl i (by omega)
      · simp [Function.update_apply, e2]
      · simp only [Function.update_apply]; simp [hl 14 (by omega), h14, e1]
      · simp only [Function.update_apply]; simp [hl15]
  unfold sr2bCellLBody
  refine sr_storeThen (BLO + n) (off n : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var h10) (sr_gv_var h12)
    (hspw _ (by omega)), sr_gv_var h15, by omega⟩ (by simp only [Expr.cost]; omega)
  set μ1 := Function.update μ (BLO + n) (off n : ℤ) with hμ1
  have r1 : ∀ y, ((PAIRS ≤ y ∧ y < PAIRS + 3 * NP) ∨ (LO ≤ y ∧ y < LO + NLO + 1) ∨
      (LV ≤ y ∧ y < LV + NLV)) → μ1 y = μ0 y := by
    intro y hy
    obtain ⟨a1, a2⟩ := inp y hy
    rw [hμ1, Function.update_of_ne a1, a2]
  -- empty cell
  have empty : (LR n) = [] → Ends lim Prog d .skip ⟨loc, μ1⟩ 0 fun σ =>
      (∀ i, (i < 15 ∨ 23 < i) → σ.loc i = loc i) ∧ σ.loc 15 = (off (n + 1) : ℤ) ∧
        Sr2bLInv μ0 σ.mem BLO BLV NC TOT LR (n + 1) := by
    intro he
    have hlen : (LR n).length = 0 := by rw [he]; rfl
    have hstep := sr2bLInv_step hI hn (by rw [← hoff]; exact hoffS) L.dOV (fun _ => 0)
      (fun t ht => by omega)
    rw [hlen, wrote_zero] at hstep
    refine Ends.skip ⟨fun i _ => rfl, by show loc 15 = _; rw [h15, hs, hlen]; rfl, hstep⟩
  let Q1 : State → Prop := fun σ =>
    (∀ i, (i < 15 ∨ 23 < i) → σ.loc i = loc i) ∧ σ.loc 15 = (off (n + 1) : ℤ) ∧
      Sr2bLInv μ0 σ.mem BLO BLV NC TOT LR (n + 1)
  refine sr_next (130 + (LR n).length * 30) (Q1 := Q1)
    (Ends.ite (124 + (LR n).length * 30) ⟨(sr_gv_addN (sr_gv_var h0) (sr_gv_var h14)
      (hWn _ (by omega))).1, trivial⟩ (fun hy => ?_) (fun hn' => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega))
    (by simp only [Expr.cost]; omega) (fun σ hσ => (tail σ.loc σ.mem hσ.1 hσ.2.1 hσ.2.2).mono
      (by simp only [Expr.cost]; omega) fun _ h => h)
  rotate_left
  · have hnp : ¬ CS + n / nJ < NP := by
      have := hn'; simp only [Cond.Holds, Expr.val, Op.eval, h0, h14, h2] at this; push_cast at this
      omega
    exact (empty (by rw [hLR]; unfold sr2bLR; rw [if_neg (by tauto)])).mono (Nat.zero_le _)
      fun _ h => h
  have ht : CS + n / nJ < NP := by
    have := hy; simp only [Cond.Holds, Expr.val, Op.eval, h0, h14, h2] at this; push_cast at this
    omega
  refine Ends.ite (118 + (LR n).length * 30) ⟨(sr_gv_addN (sr_gv_var h7) (sr_gv_var h13)
      (hWn _ (by omega))).1, trivial⟩ (fun hy' => ?_) (fun hn' => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
  rotate_left
  · have hnj : ¬ qnJ + n % nJ < numJ := by
      have := hn'; simp only [Cond.Holds, Expr.val, Op.eval, h7, h13, h6] at this
      push_cast at this; omega
    exact (empty (by rw [hLR]; unfold sr2bLR; rw [if_neg (by tauto)])).mono (Nat.zero_le _)
      fun _ h => h
  have hj : qnJ + n % nJ < numJ := by
    have := hy'; simp only [Cond.Holds, Expr.val, Op.eval, h7, h13, h6] at this
    push_cast at this; omega
  set t := CS + n / nJ with htdef
  set j := n % nJ with hjdef
  obtain ⟨mU, mM⟩ := hPm t ht
  obtain ⟨k1, k2, k3⟩ := hK t ht
  set row := uu t * numJ + qnJ with hrow
  set ps := sr2bLPs uu mm lo numJ qnJ b t with hps
  have hps' : ps = lo row + mm t * b := rfl
  have hrowj : row + j + 1 ≤ NLO := by omega
  obtain ⟨lr1, lr2, lr3⟩ := hLO row (by omega)
  obtain ⟨lc1, lc2, lc3⟩ := hLO (row + j) (by omega)
  obtain ⟨le1, le2, le3⟩ := hLO (row + j + 1) hrowj
  set l0 := sr2bLLo uu mm lo CS numJ qnJ nJ b n with hl0
  set h0' := sr2bLHi uu mm lo CS numJ qnJ nJ b n with hh0
  have hl0' : l0 = max (lo (row + j)) ps := rfl
  have hh0' : h0' = min (lo (row + j + 1)) (ps + b) := rfl
  have hLRn : LR n = (List.range' l0 (h0' - l0)).map lv := by
    rw [hLR]; unfold sr2bLR; rw [if_pos ⟨ht, hj⟩]
  have hlen : (LR n).length = h0' - l0 := by rw [hLRn, List.length_map, List.length_range']
  -- 1: 3t
  refine sr_setThen ((3 * t : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_const (c := 3) (by omega))
    (sr_gv_addN (sr_gv_var h0) (sr_gv_var h14) (hWn _ (by omega))) (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  -- 2: u
  have rU : μ1 (PAIRS + 3 * t) = (uu t : ℤ) := by rw [r1 _ (Or.inl ⟨by omega, by omega⟩), mU]
  have rM : μ1 (PAIRS + 3 * t + 2) = (mm t : ℤ) := by
    rw [r1 _ (Or.inl ⟨by omega, by omega⟩), mM]
  refine sr_setThen (uu t : ℤ) ?_ (sr_gv_load (sr_gv_addN
    (sr_gv_var (w := ((PAIRS : ℕ) : ℤ)) (by simp [Function.update_apply, h3]))
    (sr_gv_var (w := ((3 * t : ℕ) : ℤ)) (by simp)) (hspw _ (by omega))) (by omega) rU)
    (by simp only [Expr.cost]; omega)
  -- 3: m
  refine sr_setThen (mm t : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var (w := ((PAIRS : ℕ) : ℤ)) (by simp [Function.update_apply, h3]))
    (sr_gv_var (w := ((3 * t : ℕ) : ℤ)) (by simp [Function.update_apply]))
      (hspw _ (by omega))) (sr_gv_const (c := 2) (by omega)) (hspw _ (by omega))) (by omega) rM)
    (by simp only [Expr.cost]; omega)
  -- 4: row
  refine sr_setThen ((uu t * numJ + qnJ : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_mulN
    (sr_gv_var (w := ((uu t : ℕ) : ℤ)) (by simp [Function.update_apply]))
    (sr_gv_var (w := ((numJ : ℕ) : ℤ)) (by simp [Function.update_apply, h6])) (hWn _ (by omega)))
    (sr_gv_var (w := ((qnJ : ℕ) : ℤ)) (by simp [Function.update_apply, h7])) (hWn _ (by omega)))
    (by simp only [Expr.cost]; omega)
  -- 5: ps
  have rR : μ1 (LO + row) = (lo row : ℤ) := by
    rw [r1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), lr1]
  have rC : μ1 (LO + row + j) = (lo (row + j) : ℤ) := by
    rw [r1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), Nat.add_assoc, lc1]
  have rE : μ1 (LO + row + j + 1) = (lo (row + j + 1) : ℤ) := by
    rw [r1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      show LO + row + j + 1 = LO + (row + j + 1) by omega, le1]
  refine sr_setThen ((lo row + mm t * b : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_load (sr_gv_addN (sr_gv_var (w := ((LO : ℕ) : ℤ)) (by simp [Function.update_apply, h4]))
      (sr_gv_var (w := ((row : ℕ) : ℤ)) (by simp [Function.update_apply, hrow]))
      (hspw _ (by omega))) (by omega) rR)
    (sr_gv_mulN (sr_gv_var (w := ((mm t : ℕ) : ℤ)) (by simp [Function.update_apply]))
      (sr_gv_var (w := ((b : ℕ) : ℤ)) (by simp [Function.update_apply, h9])) (hWn _ (by omega)))
    (hWn _ (by omega))) (by simp only [Expr.cost]; omega)
  -- 6: pe
  refine sr_setThen ((ps + b : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (w := ((ps : ℕ) : ℤ)) (by simp [Function.update_apply, hps']))
    (sr_gv_var (w := ((b : ℕ) : ℤ)) (by simp [Function.update_apply, h9])) (hWn _ (by omega)))
    (by simp only [Expr.cost]; omega)
  -- 7: cs
  refine sr_setThen (lo (row + j) : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var (w := ((LO : ℕ) : ℤ)) (by simp [Function.update_apply, h4]))
    (sr_gv_var (w := ((row : ℕ) : ℤ)) (by simp [Function.update_apply, hrow]))
      (hspw _ (by omega)))
    (sr_gv_var (w := ((j : ℕ) : ℤ)) (by simp [Function.update_apply, h13])) (hspw _ (by omega)))
    (by omega) rC) (by simp only [Expr.cost]; omega)
  set L7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update loc 16 ((3 * t : ℕ) : ℤ)) 17 (uu t : ℤ)) 18 (mm t : ℤ)) 19
    ((uu t * numJ + qnJ : ℕ) : ℤ)) 20 ((lo row + mm t * b : ℕ) : ℤ)) 21 ((ps + b : ℕ) : ℤ)) 22
    (lo (row + j) : ℤ) with hL7
  have L7v : ∀ i, (i < 16 ∨ 23 < i) → L7 i = loc i := by
    intro i hi'
    have n1 : i ≠ 16 := by omega
    have n2 : i ≠ 17 := by omega
    have n3 : i ≠ 18 := by omega
    have n4 : i ≠ 19 := by omega
    have n5 : i ≠ 20 := by omega
    have n6 : i ≠ 21 := by omega
    have n7 : i ≠ 22 := by omega
    simp [hL7, Function.update_apply, n1, n2, n3, n4, n5, n6, n7]
  have L7_19 : L7 19 = ((row : ℕ) : ℤ) := by simp [hL7, Function.update_apply, hrow]
  have L7_20 : L7 20 = ((ps : ℕ) : ℤ) := by simp [hL7, Function.update_apply, hps']
  have L7_21 : L7 21 = ((ps + b : ℕ) : ℤ) := by simp [hL7, Function.update_apply]
  have L7_22 : L7 22 = (lo (row + j) : ℤ) := by simp [hL7, Function.update_apply]
  -- 8: l0 = max
  refine sr_next 6 (Q1 := fun σ => σ.loc = Function.update L7 22 (l0 : ℤ) ∧ σ.mem = μ1)
    (Ends.ite 2 ⟨trivial, trivial⟩ (fun hy2 => ?_) (fun hn2 => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)) (by simp only [Expr.cost]; omega) ?_
  · have hlt : lo (row + j) < ps := by
      have := hy2; simp only [Cond.Holds, Expr.val, L7_22, L7_20] at this; exact_mod_cast this
    have hv : l0 = ps := by rw [hl0']; exact max_eq_right hlt.le
    refine sr_set ((ps : ℕ) : ℤ) ⟨by show Function.update L7 22 _ = _; rw [hv], rfl⟩ (sr_gv_var L7_20)
      (by simp only [Expr.cost]; omega)
  · have hge : ¬ lo (row + j) < ps := by
      intro h; apply hn2; simp only [Cond.Holds, Expr.val, L7_22, L7_20]; exact_mod_cast h
    have hv : l0 = lo (row + j) := by rw [hl0']; exact max_eq_left (by omega)
    refine Ends.skip ⟨?_, rfl⟩
    rw [hv]; funext i; by_cases hi : i = 22
    · subst hi; simp [L7_22]
    · simp [Function.update_apply, hi]
  rintro ⟨l8, μ8⟩ ⟨hl8, hμ8⟩
  dsimp only at hl8 hμ8
  subst hl8 hμ8
  -- 9: ce
  refine sr_setThen (lo (row + j + 1) : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_addN
    (sr_gv_var (w := ((LO : ℕ) : ℤ)) (by simp [Function.update_apply, hL7, h4]))
    (sr_gv_var (w := ((row : ℕ) : ℤ)) (by
      rw [Function.update_of_ne (by omega), L7_19])) (hspw _ (by omega)))
    (sr_gv_var (w := ((j : ℕ) : ℤ)) (by simp [Function.update_apply, hL7, h13]))
      (hspw _ (by omega))) (sr_gv_const (c := 1) hw1) (hspw _ (by omega))) (by omega) rE)
    (by simp only [Expr.cost]; omega)
  set L9 := Function.update (Function.update L7 22 (l0 : ℤ)) 23 (lo (row + j + 1) : ℤ) with hL9
  have L9_21 : L9 21 = ((ps + b : ℕ) : ℤ) := by
    rw [hL9, Function.update_of_ne (by omega), Function.update_of_ne (by omega), L7_21]
  have L9_23 : L9 23 = (lo (row + j + 1) : ℤ) := by rw [hL9, Function.update_self]
  -- 10: h0 = min
  refine sr_next 6 (Q1 := fun σ => σ.loc = Function.update L9 23 (h0' : ℤ) ∧ σ.mem = μ1)
    (Ends.ite 2 ⟨trivial, trivial⟩ (fun hy3 => ?_) (fun hn3 => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)) (by simp only [Expr.cost]; omega) ?_
  · have hlt : ps + b < lo (row + j + 1) := by
      have := hy3; simp only [Cond.Holds, Expr.val, L9_21, L9_23] at this; exact_mod_cast this
    have hv : h0' = ps + b := by rw [hh0']; exact min_eq_right hlt.le
    refine sr_set ((ps + b : ℕ) : ℤ) ⟨by show Function.update L9 23 _ = _; rw [hv], rfl⟩ (sr_gv_var L9_21)
      (by simp only [Expr.cost]; omega)
  · have hge : ¬ ps + b < lo (row + j + 1) := by
      intro h; apply hn3; simp only [Cond.Holds, Expr.val, L9_21, L9_23]; exact_mod_cast h
    have hv : h0' = lo (row + j + 1) := by rw [hh0']; exact min_eq_left (by omega)
    refine Ends.skip ⟨?_, rfl⟩
    rw [hv]; funext i; by_cases hi : i = 23
    · subst hi; simp [L9_23]
    · simp [Function.update_apply, hi]
  rintro ⟨l10, μ10⟩ ⟨hl10, hμ10⟩
  dsimp only at hl10 hμ10
  subst hl10 hμ10
  -- 11: copy
  have hh0le : h0' ≤ lo (row + j + 1) := by rw [hh0']; exact min_le_left _ _
  have hh0pe : h0' ≤ ps + b := by rw [hh0']; exact min_le_right _ _
  have hn1 : off n + (h0' - l0) ≤ TOT := by rw [← hlen, ← hs]; exact hoffS
  have l11 : ∀ i, (i < 16 ∨ 23 < i) → Function.update L9 23 (h0' : ℤ) i = loc i := by
    intro i hi'
    rw [Function.update_of_ne (by omega), hL9, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact L7v i hi'
  refine (sr2bCopyL_ends (lo := l0) (hi := h0') (pos := off n) (LV := LV) (BLV := BLV) lv
    (fun x hx1 hx2 => ?_) (by omega) hsw (hWn _ (by omega))
    (by rw [l11 5 (by omega), h5]) (by rw [l11 11 (by omega), h11])
    (by rw [l11 15 (by omega), h15])
    (by rw [Function.update_of_ne (by omega), hL9, Function.update_of_ne (by omega),
      Function.update_self])
    (by rw [Function.update_self])).mono (by simp only [Expr.cost]; omega) ?_
  · have hxv : x < NLV := by omega
    have o1 := (L.dIn (LV + x) (Or.inr (Or.inr ⟨by omega, by omega⟩))).2
    refine ⟨by rw [r1 _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), hLV x hxv], by omega, ?_⟩
    unfold Outside at o1 ⊢; omega
  · rintro ⟨lf, μf⟩ ⟨hlf, hlf15, hμf⟩
    dsimp only at hlf hlf15 hμf
    have hstep := sr2bLInv_step hI hn (by rw [← hoff]; exact hoffS) L.dOV
      (fun t' => lv (l0 + t'))
      (fun t' ht' => by
        rw [List.getElem_of_eq hLRn]; simp [List.getElem_map, List.getElem_range'])
    rw [hlen] at hstep
    refine ⟨fun i hi' => ?_, ?_, ?_⟩
    · change lf i = loc i
      rw [hlf i (by omega) (by omega)]; exact l11 i (by omega)
    · change lf 15 = _
      rw [hlf15, hs, hlen]
    · rw [hμf]; exact hstep

set_option maxHeartbeats 4000000 in
/-- **RAM contract of the `L` builder** (generic): afterwards `BLO`, `BLV` hold the CSR of the
lists `sr2bLR … idx`, `idx < NC`. -/
theorem sr2bBuildL_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 : ℕ → ℤ}
    {uu mm lo lv : ℕ → ℕ}
    {CS NC NP PAIRS LO NLO LV NLV numJ qnJ nJ b BLO BLV TOT Wd : ℕ}
    (L : Sr2bBuildLLay lim NP PAIRS NLO LO NLV LV NC BLO BLV TOT Wd)
    (hPm : ∀ t < NP, μ0 (PAIRS + 3 * t) = (uu t : ℤ) ∧ μ0 (PAIRS + 3 * t + 2) = (mm t : ℤ))
    (hLO : ∀ y ≤ NLO, μ0 (LO + y) = (lo y : ℤ) ∧ lo y ≤ NLV ∧ lo y ≤ Wd)
    (hLV : ∀ x < NLV, μ0 (LV + x) = (lv x : ℤ))
    (hK : ∀ t < NP, uu t * numJ + numJ ≤ NLO ∧ sr2bLPs uu mm lo numJ qnJ b t + b ≤ Wd ∧
      mm t * b ≤ Wd)
    (hTOT : sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) NC ≤ TOT)
    (hnJ : 0 < nJ) (hq : qnJ ≤ numJ) (hWd : CS + NC + numJ + nJ + NLO + 1 ≤ Wd)
    (h0 : loc 0 = (CS : ℤ)) (h1 : loc 1 = (NC : ℤ)) (h2 : loc 2 = (NP : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (LO : ℤ)) (h5 : loc 5 = (LV : ℤ))
    (h6 : loc 6 = (numJ : ℤ)) (h7 : loc 7 = (qnJ : ℤ)) (h8 : loc 8 = (nJ : ℤ))
    (h9 : loc 9 = (b : ℤ)) (h10 : loc 10 = (BLO : ℤ)) (h11 : loc 11 = (BLV : ℤ)) :
    Ends lim Prog d sr2bBuildLStmt ⟨loc, μ0⟩
      (210 * NC + 30 * sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) NC
        + 30) fun σ =>
      (∀ i, (i < 12 ∨ 23 < i) → σ.loc i = loc i) ∧
      (∀ i ≤ NC, σ.mem (BLO + i) =
        (sr2bOff (fun r => (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b r).length) i : ℤ)) ∧
      Sr2bLInv μ0 σ.mem BLO BLV NC TOT (sr2bLR uu mm lo lv CS NP numJ qnJ nJ b) NC := by
  set LR := sr2bLR uu mm lo lv CS NP numJ qnJ nJ b with hLR
  set off := sr2bOff (fun r => (LR r).length) with hoff
  have hsw := L.hsw
  have hW := L.hW
  have hWn : ∀ m : ℕ, m ≤ Wd + Wd + 1 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have spO := L.spO
  unfold sr2bBuildLStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  let I (n : ℕ) (σ : State) : Prop :=
    n ≤ NC ∧ (∀ i, (i < 12 ∨ 23 < i) → σ.loc i = loc i) ∧ σ.loc 12 = (n : ℤ) ∧
      σ.loc 13 = ((n % nJ : ℕ) : ℤ) ∧ σ.loc 14 = ((n / nJ : ℕ) : ℤ) ∧
      σ.loc 15 = (off n : ℤ) ∧ Sr2bLInv μ0 σ.mem BLO BLV NC TOT LR n
  let bb (n : ℕ) : ℕ := 200 + (LR n).length * 30
  have hsum : ∑ n ∈ Finset.range NC, ((v 12 <' v 1).cost + 1 + bb n) + ((v 12 <' v 1).cost + 1)
      = 204 * NC + 30 * off NC + 4 := by
    have hc : (v 12 <' v 1).cost = 3 := rfl
    rw [hc, hoff]
    simp only [bb, sr2bOff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.sum_mul]
    ring
  refine sr_next (204 * NC + 30 * off NC + 4) (Ends.while (Q := I NC) I NC bb
    ⟨Nat.zero_le _, fun i hi => ?_, by simp, by simp, by simp, by simp [hoff], ?_⟩ ?_ ?_
      |>.mono (le_of_eq hsum) fun σ h => h) (by simp only [Expr.cost]; omega) ?_
  · have n1 : i ≠ 12 := by omega
    have n2 : i ≠ 13 := by omega
    have n3 : i ≠ 14 := by omega
    have n4 : i ≠ 15 := by omega
    simp only [Function.update_apply, n1, n2, n3, n4, if_false]
  · exact sr2bLInv_zero μ0 BLO BLV NC TOT LR
  · intro n ⟨ln, μn⟩ hn ⟨_, hl, hl12, hl13, hl14, hl15, hinv⟩
    dsimp only at hl hl12 hl13 hl14 hl15 hinv
    have g1 : ln 1 = (NC : ℤ) := by rw [hl 1 (by omega), h1]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl12, g1]; omega, ?_⟩
    refine (sr2bCellL_ends L hPm hLO hLV hK hTOT hnJ hq hWd hn hinv
      (by rw [hl 0 (by omega), h0]) g1 (by rw [hl 2 (by omega), h2])
      (by rw [hl 3 (by omega), h3]) (by rw [hl 4 (by omega), h4]) (by rw [hl 5 (by omega), h5])
      (by rw [hl 6 (by omega), h6]) (by rw [hl 7 (by omega), h7]) (by rw [hl 8 (by omega), h8])
      (by rw [hl 9 (by omega), h9]) (by rw [hl 10 (by omega), h10])
      (by rw [hl 11 (by omega), h11]) hl12 hl13 hl14 hl15).mono le_rfl ?_
    rintro σ ⟨a1, a2, a3, a4, a5, a6⟩
    exact ⟨by omega, fun i hi => (a1 i hi).trans (hl i hi), a2, a3, a4, a5, a6⟩
  · intro ⟨lf, μf⟩ hI
    have ⟨_, hl, hl12, _⟩ := hI
    dsimp only at hl hl12
    have g1 : lf 1 = (NC : ℤ) := by rw [hl 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl12, g1]; omega, hI⟩
  · rintro ⟨lf, μf⟩ ⟨_, hl, _, _, _, hl15, hinv⟩
    dsimp only at hl hl15 hinv
    refine sr_store (BLO + NC) (off NC : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var (by
      rw [hl 10 (by omega), h10])) (sr_gv_var (by rw [hl 1 (by omega), h1])) (by
        have : ((BLO + NC : ℕ) : ℤ) < lim.space := by
          exact_mod_cast (show BLO + NC < lim.space by omega)
        omega), sr_gv_var hl15, by omega⟩ (by simp only [Expr.cost]; omega)
    obtain ⟨hA, hB, hD⟩ := hinv
    have dOV := L.dOV
    unfold Apart at dOV
    have off_le : ∀ r ≤ NC, off r ≤ TOT := fun r hr => le_trans (sr2bOff_mono _ hr) hTOT
    dsimp only
    simp only [← hoff] at hA hB ⊢
    refine ⟨hl, fun r hr => ?_, fun r hr => ?_, fun r hr t ht => ?_, fun y o1 o2 => ?_⟩
    · rcases Nat.lt_or_ge r NC with h | h
      · rw [Function.update_of_ne (by omega)]; exact hA r h
      · rw [show r = NC by omega, Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hA r hr
    · have h1 : off r + t < off NC := by
        have := sr2bOff_succ (fun r => (LR r).length) r
        have := sr2bOff_mono (fun r => (LR r).length) (show r + 1 ≤ NC by omega)
        simp only [hoff] at *; omega
      have := off_le NC le_rfl
      have n1 : BLV + (off r + t) ≠ BLO + NC := by omega
      rw [Function.update_of_ne n1]
      exact hB r hr t ht
    · rw [Function.update_of_ne (by unfold Outside at o1; omega)]; exact hD y o1 o2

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
# W7 RAM, step 3b on the CSR: the `L` side of a batch (`ModSr2BatchRamLCsr`)

`sr2bBuildLCsr_ends` instantiates the generic `L` builder `sr2bBuildL_ends`
(`ModSr2BatchRamBuildL`) at the CSR: offsets `csr.lOff` (in `L_OFF`), values
`(μ (L_VAL + x)).toNat`, pairs `sr2bPairs … p q` as triples at `PAIRS`. The lists written are
exactly the batch lists `sr2bBL … β` (`sr2bLR_eq_BL`); each has length at most `b`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

lemma sr2bLInv_congr {μ0 μ : ℕ → ℤ} {BLO BLV NC TOT : ℕ} {LR LR' : ℕ → List ℕ}
    (h : ∀ r < NC, LR r = LR' r) (hI : Sr2bLInv μ0 μ BLO BLV NC TOT LR NC) :
    Sr2bLInv μ0 μ BLO BLV NC TOT LR' NC := by
  obtain ⟨hA, hB, hD⟩ := hI
  have ho : ∀ r ≤ NC, sr2bOff (fun r => (LR r).length) r = sr2bOff (fun r => (LR' r).length) r :=
    fun r hr => sr2bOff_congr fun r' hr' => by rw [h r' (by omega)]
  refine ⟨fun r' hr' => ?_, fun r' hr' t ht => ?_, hD⟩
  · rw [← ho r' hr'.le]; exact hA r' hr'
  · have e := h r' hr'
    have ht' : t < (LR r').length := by rw [e]; exact ht
    rw [← ho r' hr'.le, ← List.getElem_of_eq e ht']
    exact hB r' hr' t ht'


/-! ## The `L` lists of one slot fit in `b` -/

lemma sr2bOff_blocks (f : ℕ → ℕ) (nJ : ℕ) : ∀ S, sr2bOff f (S * nJ) =
    ∑ r ∈ Finset.range S, sr2bOff (fun j => f (r * nJ + j)) nJ
  | 0 => by simp
  | S + 1 => by
    rw [Finset.sum_range_succ, ← sr2bOff_blocks f nJ S, Nat.succ_mul]
    unfold sr2bOff; exact Finset.sum_range_add _ _ _

/-- Telescoping: the parts of consecutive ranges `[lo (R+j), lo (R+j+1))` inside `[ps, ps + b)`. -/
lemma sr2b_tele_le (lo : ℕ → ℕ) (R J ps b : ℕ) (hmono : ∀ j < J, lo (R + j) ≤ lo (R + j + 1)) :
    ∀ n, sr2bOff (fun j => if j < J then min (lo (R + j + 1)) (ps + b) - max (lo (R + j)) ps
      else 0) n ≤ min (max (lo (R + min n J)) ps) (ps + b) - ps
  | 0 => by simp
  | n + 1 => by
    rw [sr2bOff_succ]
    have ih := sr2b_tele_le lo R J ps b hmono n
    by_cases h : n < J
    · rw [if_pos h, show min (n + 1) J = n + 1 by omega, show R + (n + 1) = R + n + 1 by omega]
      rw [show min n J = n by omega] at ih
      have := hmono n h
      omega
    · rw [if_neg h, show min (n + 1) J = min n J by omega]; omega

section LCsr
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ) {S nI nJ a b : ℕ}

variable (S nI nJ a b) in
/-- The generic `L` list `sr2bLR` at the CSR data of batch `β`. -/
def sr2bLRc (β : sr2bIdx csr S nI nJ a b) : ℕ → List ℕ :=
  sr2bLR (sr2bTU (sr2bPrOf csr S nI nJ a b β)) (sr2bTM (sr2bPrOf csr S nI nJ a b β)) csr.lOff
    (fun x => (μ (csr.L_VAL + x)).toNat) (β.2.val * S) (sr2bPrOf csr S nI nJ a b β).length numJ
    (β.1.2.val * nJ) nJ b

lemma sr2bLR_eq_BL (hnJ : 0 < nJ) (β : sr2bIdx csr S nI nJ a b) {idx : ℕ} (hidx : idx < S * nJ) :
    sr2bLRc csr S nI nJ a b β idx = sr2bBL csr S nI nJ a b β idx := by
  have hr : idx / nJ < S := by
    rw [Nat.div_lt_iff_lt_mul hnJ]; exact hidx
  unfold sr2bBL; rw [dif_pos hr]
  unfold sr2bLRc sr2bLR
  cases hx : (sr2bPrOf csr S nI nJ a b β)[β.2.val * S + idx / nJ]? with
  | none =>
    have hs : sr2bSlot csr S nI nJ a b β ⟨idx / nJ, hr⟩ = none := by
      unfold sr2bSlot; simp only at hx ⊢; rw [hx]
    rw [hs, if_neg]
    have := List.getElem?_eq_none_iff.mp hx; omega
  | some y =>
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hv, -, -⟩ := sr2bPr_get csr hi
    rw [hget] at hv
    have hs : sr2bSlot csr S nI nJ a b β ⟨idx / nJ, hr⟩ = some (⟨y.1, hv⟩, y.2.1, y.2.2) :=
      (sr2bSlot_eq_some csr S nI nJ a b).mpr hx
    rw [hs]
    obtain ⟨e1, -, e3⟩ := sr2bTriples_at _ hi
    rw [hget] at e1 e3
    simp only [sr2bLRow, sr2bLBase, sr2bLLo, sr2bLHi, sr2bLPs, sr2bTU, sr2bTM, e1, e3]
    by_cases hj : β.1.2.val * nJ + idx % nJ < numJ
    · rw [if_pos ⟨hi, hj⟩, if_pos hj]
      simp only [Nat.add_assoc]
    · rw [if_neg (by tauto), if_neg hj]



lemma sr2bBL_slot_le (hnJ : 0 < nJ) (β : sr2bIdx csr S nI nJ a b) (s : Fin S) :
    sr2bOff (fun j => (sr2bBL csr S nI nJ a b β (s.val * nJ + j)).length) nJ ≤ b := by
  cases hx : sr2bSlot csr S nI nJ a b β s with
  | none =>
    have : sr2bOff (fun j => (sr2bBL csr S nI nJ a b β (s.val * nJ + j)).length) nJ =
        sr2bOff (fun _ => 0) nJ := sr2bOff_congr fun j hj => by
      rw [sr2bBL_of_slot csr hnJ ⟨j, hj⟩, hx]; rfl
    rw [this]; have := sr2bOff_le_mul (f := fun _ => 0) (c := 0) (fun _ => le_rfl) nJ; omega
  | some x =>
    set q := β.1.2.val
    set R := x.1.val * numJ + q * nJ
    set ps := sr2bLBase csr nJ x.1.val q + x.2.2 * b
    have e : sr2bOff (fun j => (sr2bBL csr S nI nJ a b β (s.val * nJ + j)).length) nJ =
        sr2bOff (fun j => if j < numJ - q * nJ then
          min (csr.lOff (R + j + 1)) (ps + b) - max (csr.lOff (R + j)) ps else 0) nJ :=
      sr2bOff_congr fun j hj => by
        rw [sr2bBL_of_slot csr hnJ ⟨j, hj⟩, hx]
        simp only [sr2bLRow]
        by_cases hc : q * nJ + j < numJ
        · rw [if_pos hc, if_pos (by omega), List.length_map, List.length_range']
          simp only [R, ps, Nat.add_assoc]; rfl
        · rw [if_neg hc, if_neg (by omega)]; rfl
    rw [e]
    refine le_trans (sr2b_tele_le csr.lOff R (numJ - q * nJ) ps b (fun j hj => ?_) nJ) (by omega)
    refine csr.lOff_mono_le (by omega) ?_
    have : (x.1.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ x.1.isLt
    rw [Nat.succ_mul] at this; omega

/-- **The `L` lists of a batch total at most `S·b`.** -/
lemma sr2bBL_off_tight (hnJ : 0 < nJ) (β : sr2bIdx csr S nI nJ a b) :
    sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) (S * nJ) ≤ S * b := by
  rw [sr2bOff_blocks]
  calc ∑ r ∈ Finset.range S, sr2bOff (fun j => (sr2bBL csr S nI nJ a b β (r * nJ + j)).length) nJ
      ≤ ∑ r ∈ Finset.range S, b := Finset.sum_le_sum fun r hr =>
        sr2bBL_slot_le csr hnJ β ⟨r, Finset.mem_range.mp hr⟩
    _ = S * b := by simp

set_option maxHeartbeats 4000000 in
/-- **The `L` side of batch `β` on the CSR**: afterwards `BLO/BLV` hold the CSR of the batch
lists `sr2bBL … β`. -/
theorem sr2bBuildLCsr_ends {lim : Limits} {Prog : Program} {d : ℕ} {loc μ0 : ℕ → ℤ}
    (hnJ : 0 < nJ) (hb : 0 < b) (β : sr2bIdx csr S nI nJ a b)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    {PAIRS BLO BLV Wd : ℕ}
    (L : Sr2bBuildLLay lim (sr2bPrOf csr S nI nJ a b β).length PAIRS (numR * numJ) csr.L_OFF
      (csr.lOff (numR * numJ)) csr.L_VAL (S * nJ) BLO BLV (S * b) Wd)
    (hWd : csr.lOff (numR * numJ) + b + β.2.val * S + S * nJ + numJ + nJ + numR * numJ + 1 ≤ Wd)
    (hPm : ∀ x < 3 * (sr2bPrOf csr S nI nJ a b β).length,
      μ0 (PAIRS + x) = ((sr2bTriples (sr2bPrOf csr S nI nJ a b β)).getD x 0 : ℤ))
    (hLOm : ∀ y ≤ numR * numJ, μ0 (csr.L_OFF + y) = (csr.lOff y : ℤ))
    (hLVm : ∀ x < csr.lOff (numR * numJ), μ0 (csr.L_VAL + x) = μ (csr.L_VAL + x))
    (h0 : loc 0 = ((β.2.val * S : ℕ) : ℤ)) (h1 : loc 1 = ((S * nJ : ℕ) : ℤ))
    (h2 : loc 2 = ((sr2bPrOf csr S nI nJ a b β).length : ℤ))
    (h3 : loc 3 = (PAIRS : ℤ)) (h4 : loc 4 = (csr.L_OFF : ℤ)) (h5 : loc 5 = (csr.L_VAL : ℤ))
    (h6 : loc 6 = (numJ : ℤ)) (h7 : loc 7 = ((β.1.2.val * nJ : ℕ) : ℤ)) (h8 : loc 8 = (nJ : ℤ))
    (h9 : loc 9 = (b : ℤ)) (h10 : loc 10 = (BLO : ℤ)) (h11 : loc 11 = (BLV : ℤ)) :
    Ends lim Prog d sr2bBuildLStmt ⟨loc, μ0⟩ (210 * (S * nJ) + 30 * (S * b) + 30) fun σ =>
      (∀ i, (i < 12 ∨ 23 < i) → σ.loc i = loc i) ∧
      (∀ i ≤ S * nJ, σ.mem (BLO + i) =
        (sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) i : ℤ)) ∧
      Sr2bLInv μ0 σ.mem BLO BLV (S * nJ) (S * b) (sr2bBL csr S nI nJ a b β) (S * nJ) := by
  set Pr := sr2bPrOf csr S nI nJ a b β with hPr
  set NLV := csr.lOff (numR * numJ) with hNLV
  have hEq : ∀ r < S * nJ, sr2bLRc csr S nI nJ a b β r = sr2bBL csr S nI nJ a b β r :=
    fun r hr => sr2bLR_eq_BL csr hnJ β hr
  have hoff : ∀ r ≤ S * nJ, sr2bOff (fun r => (sr2bLRc csr S nI nJ a b β r).length) r =
      sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) r :=
    fun r hr => sr2bOff_congr fun r' hr' => by rw [hEq r' (by omega)]
  have hq : β.1.2.val * nJ ≤ numJ := ((sr2b_lt_ceil_iff hnJ).mp β.1.2.isLt).le
  have hNLVle : ∀ y ≤ numR * numJ, csr.lOff y ≤ NLV := fun y hy => csr.lOff_mono_le hy le_rfl
  refine (sr2bBuildL_ends (uu := sr2bTU Pr) (mm := sr2bTM Pr) (lo := csr.lOff)
    (lv := fun x => (μ (csr.L_VAL + x)).toNat) (CS := β.2.val * S) (NP := Pr.length)
    (numJ := numJ) (qnJ := β.1.2.val * nJ) (nJ := nJ) (b := b) (NC := S * nJ)
    (TOT := S * b) (Wd := Wd) (NLO := numR * numJ) (NLV := NLV) L
    (fun t ht => ⟨by rw [hPm _ (by omega)]; rfl, by rw [Nat.add_assoc, hPm _ (by omega)]; rfl⟩)
    (fun y hy => ⟨hLOm y hy, hNLVle y hy, by have := hNLVle y hy; omega⟩)
    (fun x hx => by
      rw [hLVm x hx]
      exact (Int.toNat_of_nonneg (hLV x hx).1).symm)
    (fun t ht => by
      obtain ⟨hv, -, hm⟩ := sr2bPr_get csr ht
      obtain ⟨e1, -, e3⟩ := sr2bTriples_at Pr ht
      have hmb := (sr2b_lt_ceil_iff hb).mp hm
      unfold sr2bNL sr2bLEnd sr2bLBase at hmb
      set u := (Pr[t]).1
      have hu1 : u * numJ + numJ ≤ numR * numJ := by
        have : (u + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
        rw [Nat.succ_mul] at this; exact this
      have hmb' : Pr[t].2.2 * b < csr.lOff (u * numJ + min ((β.1.2.val + 1) * nJ) numJ) -
          csr.lOff (u * numJ + β.1.2.val * nJ) := hmb
      clear hmb
      have hmin := min_le_right ((β.1.2.val + 1) * nJ) numJ
      have hend := hNLVle (u * numJ + min ((β.1.2.val + 1) * nJ) numJ) (by omega)
      refine ⟨by unfold sr2bTU; rw [e1]; exact hu1, ?_, ?_⟩
      · unfold sr2bLPs sr2bTU sr2bTM; rw [e1, e3]; omega
      · unfold sr2bTM; rw [e3]; omega)
    ((hoff _ le_rfl).trans_le (sr2bBL_off_tight csr hnJ β)) hnJ hq (by omega)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).mono ?_ ?_
  · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 30
      ((hoff _ le_rfl).trans_le (sr2bBL_off_tight csr hnJ β))) _) _
  · rintro σ ⟨g1, g2, g3⟩
    exact ⟨g1, fun r hr => (g2 r hr).trans (congrArg (fun n : ℕ => (n : ℤ)) (hoff r hr)),
      sr2bLInv_congr hEq g3⟩

end LCsr

end APSPResearch.Modular.SharedRows

end
end

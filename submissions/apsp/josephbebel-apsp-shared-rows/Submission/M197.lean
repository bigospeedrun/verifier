module

public import Submission.M134
public import Submission.M136
public meta import Submission.M3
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
# Shared-rows 2.8532298: kind RAM library, the labels of `sr2lvlLab` as slot sums
(`ModSr2LayKindRamLibTupsAdM`)

Prefix `sr2lkrta`. With the membership rows `m₁ = sr2lkreM (SF λ₁)`, `m₂ = sr2lkreM (SF λ₂)` (and
the same for `SO`), every slot class of a tag pair is a filter `sr2lkrtaCd m₁ m₂ p q` of the slot
range, its rank is `sr2lkrtaRk`, and packs and bit words are slot sums `sr2lkrtaSSRv`
(ModSr2LayKindRamLibTupsAdX):
* generic: `sr2lkrta_rank_filter`, `sr2lkrta_card_filter`, `sr2lkrta_pack_filter`,
  `sr2lkrta_enc_filter`, `sr2lkrta_ssrv_shift`;
* the classes: `sr2lkrta_cF_eq` … (`cF = (0,0)`, `bF = (1,1)`, `xF = (1,0)`, complement of
  `SF λ₂` = `(2,0)`, `SF λ₁ = (1,2)`);
* **`sr2lkrta_rowOf`**, **`sr2lkrta_nmOf`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic -/

theorem sr2lkrta_rk_card (m₁ m₂ : ℕ → Bool) (p q s : ℕ) :
    sr2lkrtaRk m₁ m₂ p q s = ((range s).filter fun x => sr2lkrtaCd m₁ m₂ p q x = true).card := by
  unfold sr2lkrtaRk
  rw [card_filter]
  refine sum_congr rfl fun x _ => ?_
  show (sr2lkrtaCd m₁ m₂ p q x).toNat = _
  cases sr2lkrtaCd m₁ m₂ p q x <;> rfl

/-- The class as a filter of the slot range. -/
abbrev sr2lkrtaC (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q : ℕ) : Finset ℕ :=
  (range n).filter fun x => sr2lkrtaCd m₁ m₂ p q x = true

theorem sr2lkrta_rank_filter {n s : ℕ} (m₁ m₂ : ℕ → Bool) (p q : ℕ) (hs : s ≤ n) :
    sr2lvgRank (sr2lkrtaC n m₁ m₂ p q) s = sr2lkrtaRk m₁ m₂ p q s := by
  unfold sr2lvgRank
  rw [sr2lkrta_rk_card]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨by omega, h⟩, h'⟩

theorem sr2lkrta_card_filter (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q : ℕ) :
    (sr2lkrtaC n m₁ m₂ p q).card = sr2lkrtaRk m₁ m₂ p q n := (sr2lkrta_rk_card _ _ _ _ _).symm

theorem sr2lkrta_pack_filter (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q : ℕ) (f : ℕ → Bool) :
    sr2lvgPack (sr2lkrtaC n m₁ m₂ p q) f = ∑ s ∈ range n,
      (sr2lkrtaCd m₁ m₂ p q s).toNat * (f s).toNat * 2 ^ sr2lkrtaRk m₁ m₂ p q s := by
  rw [sr2lkrl_pack_range (filter_subset _ _)]
  refine sum_congr rfl fun s hs => ?_
  rw [sr2lkrta_rank_filter m₁ m₂ p q (mem_range.1 hs).le]
  have hs' := mem_range.1 hs
  by_cases hc : sr2lkrtaCd m₁ m₂ p q s = true <;> by_cases hf : f s = true <;>
    simp [hc, hf, hs']

theorem sr2lkrta_enc_filter (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q : ℕ) (F : ℕ → Bool) :
    sr2lvgEnc (sr2lkrtaC n m₁ m₂ p q).card F = ∑ s ∈ range n,
      (sr2lkrtaCd m₁ m₂ p q s).toNat * (F (sr2lkrtaRk m₁ m₂ p q s)).toNat *
        2 ^ sr2lkrtaRk m₁ m₂ p q s := by
  have e : sr2lvgEnc (sr2lkrtaC n m₁ m₂ p q).card F =
      sr2lvgPack (sr2lkrtaC n m₁ m₂ p q) fun s => F (sr2lvgRank (sr2lkrtaC n m₁ m₂ p q) s) := by
    unfold sr2lvgPack
    exact sr2lkrl_enc_ext fun r hr => by beta_reduce; rw [(sr2lvg_unrank_mem hr).2]
  rw [e, sr2lkrta_pack_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [sr2lkrta_rank_filter m₁ m₂ p q (mem_range.1 hs).le]


/-- The selector `(2, 2)` is always on. -/
theorem sr2lkrta_cd22 (m₁ m₂ : ℕ → Bool) (s : ℕ) : sr2lkrtaCd m₁ m₂ 2 2 s = true := rfl

/-- A class pack whose bits are rank-indexed bits of one word, shifted, as a slot sum. -/
theorem sr2lkrta_pack_ssrv {n w x o a b p q : ℕ} {m₁ m₂ : ℕ → Bool} {f : ℕ → Bool}
    (hf : ∀ s < n, sr2lkrtaCd m₁ m₂ p q s = true →
      f s = x.testBit (o + sr2lkrtaRk m₁ m₂ a b s)) :
    2 ^ w * sr2lvgPack (sr2lkrtaC n m₁ m₂ p q) f =
      sr2lkrtaSSRv n m₁ m₂ p q w 2 2 x o a b x o a b := by
  rw [sr2lkrta_pack_filter, mul_sum]
  unfold sr2lkrtaSSRv
  refine sum_congr rfl fun s hs => ?_
  simp only [sr2lkrta_cd22, ite_true]
  by_cases hc : sr2lkrtaCd m₁ m₂ p q s = true
  · rw [hf s (mem_range.1 hs) hc, pow_add]; ring
  · simp [Bool.eq_false_iff.2 hc]

/-- An encoded class word whose bits are rank-indexed bits (with a selector), shifted, as a slot
sum. -/
theorem sr2lkrta_enc_ssrv {n w p q sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ : ℕ} {m₁ m₂ : ℕ → Bool}
    {F : ℕ → Bool}
    (hf : ∀ s < n, sr2lkrtaCd m₁ m₂ p q s = true → F (sr2lkrtaRk m₁ m₂ p q s) =
      if sr2lkrtaCd m₁ m₂ sp sq s then x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)
        else x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s)) :
    2 ^ w * sr2lvgEnc (sr2lkrtaRk m₁ m₂ p q n) F =
      sr2lkrtaSSRv n m₁ m₂ p q w sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ := by
  rw [← sr2lkrta_card_filter, sr2lkrta_enc_filter, mul_sum]
  unfold sr2lkrtaSSRv
  refine sum_congr rfl fun s hs => ?_
  by_cases hc : sr2lkrtaCd m₁ m₂ p q s = true
  · rw [hf s (mem_range.1 hs) hc, pow_add]; ring
  · simp [Bool.eq_false_iff.2 hc]

/-! ## 2. The slot classes -/

theorem sr2lkrta_C_eq {n : ℕ} {A B : Finset ℕ} (p q : ℕ) (T : Finset ℕ)
    (h : ∀ s < n, s ∈ T ↔ (sr2lkrtaFl p (decide (s ∈ A)) && sr2lkrtaFl q (decide (s ∈ B))) = true)
    (hT : T ⊆ range n) : T = sr2lkrtaC n (sr2lkreM A) (sr2lkreM B) p q := by
  ext s
  simp only [mem_filter, mem_range, sr2lkrtaCd, sr2lkreM]
  constructor
  · intro hs; have := mem_range.1 (hT hs); exact ⟨this, (h s this).1 hs⟩
  · rintro ⟨h1, h2⟩; exact (h s h1).2 h2

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

theorem sr2lkrta_cF (l₁ l₂ : ℕ) :
    g.cF l₁ l₂ = sr2lkrtaC g.NF (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂)) 0 0 :=
  sr2lkrta_C_eq 0 0 _ (fun s _ => by by_cases h1 : s ∈ g.SF l₁ <;> by_cases h2 : s ∈ g.SF l₂ <;>
    simp [cF, sr2lkrtaFl, h1, h2, *]) (by intro s hs; simp [cF] at hs; simp; omega)

theorem sr2lkrta_cO (l₁ l₂ : ℕ) :
    g.cO l₁ l₂ = sr2lkrtaC g.NO (sr2lkreM (g.SO l₁)) (sr2lkreM (g.SO l₂)) 0 0 :=
  sr2lkrta_C_eq 0 0 _ (fun s _ => by by_cases h1 : s ∈ g.SO l₁ <;> by_cases h2 : s ∈ g.SO l₂ <;>
    simp [cO, sr2lkrtaFl, h1, h2, *]) (by intro s hs; simp [cO] at hs; simp; omega)

theorem sr2lkrta_bF (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.bF l₁ l₂ = sr2lkrtaC g.NF (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂)) 1 1 :=
  sr2lkrta_C_eq 1 1 _ (fun s _ => by by_cases h1 : s ∈ g.SF l₁ <;> by_cases h2 : s ∈ g.SF l₂ <;>
    simp [bF, sr2lkrtaFl, h1, h2]) (fun s hs => (hOK l₁).1 (mem_inter.1 hs).1)

theorem sr2lkrta_bO (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.bO l₁ l₂ = sr2lkrtaC g.NO (sr2lkreM (g.SO l₁)) (sr2lkreM (g.SO l₂)) 1 1 :=
  sr2lkrta_C_eq 1 1 _ (fun s _ => by by_cases h1 : s ∈ g.SO l₁ <;> by_cases h2 : s ∈ g.SO l₂ <;>
    simp [bO, sr2lkrtaFl, h1, h2]) (fun s hs => (hOK l₁).2.2.1 (mem_inter.1 hs).1)

theorem sr2lkrta_xF (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.xF l₁ l₂ = sr2lkrtaC g.NF (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂)) 1 0 :=
  sr2lkrta_C_eq 1 0 _ (fun s _ => by by_cases h1 : s ∈ g.SF l₁ <;> by_cases h2 : s ∈ g.SF l₂ <;>
    simp [xF, sr2lkrtaFl, h1, h2]) (fun s hs => (hOK l₁).1 (mem_sdiff.1 hs).1)

theorem sr2lkrta_xO (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.xO l₁ l₂ = sr2lkrtaC g.NO (sr2lkreM (g.SO l₁)) (sr2lkreM (g.SO l₂)) 1 0 :=
  sr2lkrta_C_eq 1 0 _ (fun s _ => by by_cases h1 : s ∈ g.SO l₁ <;> by_cases h2 : s ∈ g.SO l₂ <;>
    simp [xO, sr2lkrtaFl, h1, h2]) (fun s hs => (hOK l₁).2.2.1 (mem_sdiff.1 hs).1)

theorem sr2lkrta_compF (l₁ l₂ : ℕ) :
    range g.NF \ g.SF l₂ = sr2lkrtaC g.NF (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂)) 2 0 :=
  sr2lkrta_C_eq 2 0 _ (fun s hs => by by_cases h2 : s ∈ g.SF l₂ <;>
    simp [sr2lkrtaFl, h2, hs]) sdiff_subset

theorem sr2lkrta_compO (l₁ l₂ : ℕ) :
    range g.NO \ g.SO l₂ = sr2lkrtaC g.NO (sr2lkreM (g.SO l₁)) (sr2lkreM (g.SO l₂)) 2 0 :=
  sr2lkrta_C_eq 2 0 _ (fun s hs => by by_cases h2 : s ∈ g.SO l₂ <;>
    simp [sr2lkrtaFl, h2, hs]) sdiff_subset

theorem sr2lkrta_SF1 (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.SF l₁ = sr2lkrtaC g.NF (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂)) 1 2 :=
  sr2lkrta_C_eq 1 2 _ (fun s _ => by by_cases h1 : s ∈ g.SF l₁ <;> simp [sr2lkrtaFl, h1])
    (hOK l₁).1

theorem sr2lkrta_SO1 (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.SO l₁ = sr2lkrtaC g.NO (sr2lkreM (g.SO l₁)) (sr2lkreM (g.SO l₂)) 1 2 :=
  sr2lkrta_C_eq 1 2 _ (fun s _ => by by_cases h1 : s ∈ g.SO l₁ <;> simp [sr2lkrtaFl, h1])
    (hOK l₁).2.2.1

/-! ## 3. Child rows and names -/

/-- Shorthands for the four membership rows of a tag pair. -/
abbrev sr2lkrtaF₁ (l : ℕ) : ℕ → Bool := sr2lkreM (g.SF l)
abbrev sr2lkrtaO₁ (l : ℕ) : ℕ → Bool := sr2lkreM (g.SO l)

/-- The class count of the fixed slots. -/
abbrev sr2lkrtaKF (l₁ l₂ p q : ℕ) : ℕ := sr2lkrtaRk (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) p q g.NF
/-- The class count of the omitted slots. -/
abbrev sr2lkrtaKO (l₁ l₂ p q : ℕ) : ℕ := sr2lkrtaRk (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) p q g.NO

theorem sr2lkrta_fw_out {l v a s : ℕ} (h : s ∉ g.SF l) :
    g.fw l v a s = v.testBit (sr2lvgRank (range g.NF \ g.SF l) s) := by
  simp [fw, h]

theorem sr2lkrta_fw_in {l v a s : ℕ} (h : s ∈ g.SF l) :
    g.fw l v a s = a.testBit (g.nK + sr2lvgRank (g.SF l) s) := by
  simp [fw, sbit, h]

theorem sr2lkrta_ow_out {l v a s : ℕ} (h : s ∉ g.SO l) :
    g.ow l v a s = v.testBit (g.MF + sr2lvgRank (range g.NO \ g.SO l) s) := by
  simp [ow, h]

theorem sr2lkrta_ow_in {l v a s : ℕ} (h : s ∈ g.SO l) :
    g.ow l v a s = a.testBit (g.nK + (g.FF + sr2lvgRank (g.SO l) s)) := by
  simp [ow, sbit, h]


theorem sr2lkrta_card_xF (hOK : g.OK) {l₁ l₂ : ℕ} : (g.xF l₁ l₂).card = g.sr2lkrtaKF l₁ l₂ 1 0 := by
  rw [g.sr2lkrta_xF hOK, sr2lkrta_card_filter]
theorem sr2lkrta_card_cF {l₁ l₂ : ℕ} : (g.cF l₁ l₂).card = g.sr2lkrtaKF l₁ l₂ 0 0 := by
  rw [g.sr2lkrta_cF, sr2lkrta_card_filter]
theorem sr2lkrta_card_cO {l₁ l₂ : ℕ} : (g.cO l₁ l₂).card = g.sr2lkrtaKO l₁ l₂ 0 0 := by
  rw [g.sr2lkrta_cO, sr2lkrta_card_filter]
theorem sr2lkrta_card_bF (hOK : g.OK) {l₁ l₂ : ℕ} : (g.bF l₁ l₂).card = g.sr2lkrtaKF l₁ l₂ 1 1 := by
  rw [g.sr2lkrta_bF hOK, sr2lkrta_card_filter]
theorem sr2lkrta_card_bO (hOK : g.OK) {l₁ l₂ : ℕ} : (g.bO l₁ l₂).card = g.sr2lkrtaKO l₁ l₂ 1 1 := by
  rw [g.sr2lkrta_bO hOK, sr2lkrta_card_filter]
theorem sr2lkrta_card_xO (hOK : g.OK) {l₁ l₂ : ℕ} : (g.xO l₁ l₂).card = g.sr2lkrtaKO l₁ l₂ 1 0 := by
  rw [g.sr2lkrta_xO hOK, sr2lkrta_card_filter]

/-- **The child row** as two slot sums. -/
theorem sr2lkrta_rowOf (l₁ l₂ v a : ℕ) :
    g.rowOf l₁ l₂ v a =
      sr2lkrtaSSRv g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 0 0 0 2 2 v 0 2 0 v 0 2 0 +
      sr2lkrtaSSRv g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 0 0 (g.sr2lkrtaKF l₁ l₂ 0 0) 2 2
        v g.MF 2 0 v g.MF 2 0 +
      2 ^ (g.sr2lkrtaKF l₁ l₂ 0 0 + g.sr2lkrtaKO l₁ l₂ 0 0) * (v / 2 ^ (g.MF + g.MO)) := by
  have h1 := sr2lkrta_pack_ssrv (w := 0) (x := v) (o := 0) (a := 2) (b := 0)
    (f := g.fw l₂ v a) (m₁ := g.sr2lkrtaF₁ l₁) (m₂ := g.sr2lkrtaF₁ l₂) (p := 0) (q := 0)
    (n := g.NF) fun s hs hc => by
      have h2 : s ∉ g.SF l₂ := by
        simp [sr2lkrtaCd, sr2lkrtaFl, sr2lkreM] at hc; exact hc.2
      rw [g.sr2lkrta_fw_out h2, g.sr2lkrta_compF l₁ l₂, sr2lkrta_rank_filter _ _ _ _ hs.le,
        zero_add]
  have h2 := sr2lkrta_pack_ssrv (w := g.sr2lkrtaKF l₁ l₂ 0 0) (x := v) (o := g.MF) (a := 2)
    (b := 0) (f := g.ow l₂ v a) (m₁ := g.sr2lkrtaO₁ l₁) (m₂ := g.sr2lkrtaO₁ l₂) (p := 0) (q := 0)
    (n := g.NO) fun s hs hc => by
      have h2 : s ∉ g.SO l₂ := by
        simp [sr2lkrtaCd, sr2lkrtaFl, sr2lkreM] at hc; exact hc.2
      rw [g.sr2lkrta_ow_out h2, g.sr2lkrta_compO l₁ l₂, sr2lkrta_rank_filter _ _ _ _ hs.le]
  rw [← h1, ← h2]
  unfold rowOf unT
  rw [g.sr2lkrta_cF, g.sr2lkrta_cO, sr2lkrta_card_filter, sr2lkrta_card_filter, pow_add]
  ring

/-- **The child name** (without slot) as two slot sums. -/
theorem sr2lkrta_nmOf (hOK : g.OK) (l₁ l₂ v' a₁ : ℕ) :
    g.nmOf l₁ l₂ v' a₁ =
      sr2lkrtaSSRv g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 1 0 2 2 a₁ g.nK 1 2 a₁ g.nK 1 2 +
      sr2lkrtaSSRv g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 1 (g.sr2lkrtaKF l₁ l₂ 1 1) 2 2
        a₁ (g.nK + g.FF) 1 2 a₁ (g.nK + g.FF) 1 2 +
      2 ^ (g.sr2lkrtaKF l₁ l₂ 1 1 + g.sr2lkrtaKO l₁ l₂ 1 1) *
        (a₁ / 2 ^ (g.nK + g.FF + g.FO)) := by
  have h1 := sr2lkrta_pack_ssrv (w := 0) (x := a₁) (o := g.nK) (a := 1) (b := 2)
    (f := g.fw l₁ v' a₁) (m₁ := g.sr2lkrtaF₁ l₁) (m₂ := g.sr2lkrtaF₁ l₂) (p := 1) (q := 1)
    (n := g.NF) fun s hs hc => by
      have h1 : s ∈ g.SF l₁ := by
        simp [sr2lkrtaCd, sr2lkrtaFl, sr2lkreM] at hc; exact hc.1
      rw [g.sr2lkrta_fw_in h1]
      conv_lhs => rw [g.sr2lkrta_SF1 hOK l₁ l₂]
      rw [sr2lkrta_rank_filter _ _ _ _ hs.le]
  have h2 := sr2lkrta_pack_ssrv (w := g.sr2lkrtaKF l₁ l₂ 1 1) (x := a₁) (o := g.nK + g.FF)
    (a := 1) (b := 2) (f := g.ow l₁ v' a₁) (m₁ := g.sr2lkrtaO₁ l₁) (m₂ := g.sr2lkrtaO₁ l₂)
    (p := 1) (q := 1) (n := g.NO) fun s hs hc => by
      have h1 : s ∈ g.SO l₁ := by
        simp [sr2lkrtaCd, sr2lkrtaFl, sr2lkreM] at hc; exact hc.1
      rw [g.sr2lkrta_ow_in h1]
      conv_lhs => rw [g.sr2lkrta_SO1 hOK l₁ l₂]
      rw [sr2lkrta_rank_filter _ _ _ _ hs.le, add_assoc]
  rw [← h1, ← h2]
  unfold nmOf unS
  rw [g.sr2lkrta_bF hOK, g.sr2lkrta_bO hOK, sr2lkrta_card_filter, sr2lkrta_card_filter, pow_add]
  ring


/-! ## 4. The decoders -/

theorem sr2lkrta_cd_iff {A B : Finset ℕ} {p q s : ℕ} :
    sr2lkrtaCd (sr2lkreM A) (sr2lkreM B) p q s = true ↔
      sr2lkrtaFl p (decide (s ∈ A)) = true ∧ sr2lkrtaFl q (decide (s ∈ B)) = true := by
  simp [sr2lkrtaCd, sr2lkreM]


theorem sr2lkrta_MF (hOK : g.OK) (l₁ l₂ : ℕ) : g.sr2lkrtaKF l₁ l₂ 2 0 = g.MF := by
  unfold sr2lkrtaKF; rw [← sr2lkrta_card_filter, ← g.sr2lkrta_compF l₁ l₂, card_sdiff_of_subset (hOK l₂).1,
    card_range, (hOK l₂).2.1]; rfl

theorem sr2lkrta_MO (hOK : g.OK) (l₁ l₂ : ℕ) : g.sr2lkrtaKO l₁ l₂ 2 0 = g.MO := by
  unfold sr2lkrtaKO; rw [← sr2lkrta_card_filter, ← g.sr2lkrta_compO l₁ l₂, card_sdiff_of_subset (hOK l₂).2.2.1,
    card_range, (hOK l₂).2.2.2]; rfl

theorem sr2lkrta_FF (hOK : g.OK) (l₁ l₂ : ℕ) : g.sr2lkrtaKF l₁ l₂ 1 2 = g.FF := by
  unfold sr2lkrtaKF; rw [← sr2lkrta_card_filter, ← g.sr2lkrta_SF1 hOK l₁ l₂, (hOK l₁).2.1]

theorem sr2lkrta_FO (hOK : g.OK) (l₁ l₂ : ℕ) : g.sr2lkrtaKO l₁ l₂ 1 2 = g.FO := by
  unfold sr2lkrtaKO; rw [← sr2lkrta_card_filter, ← g.sr2lkrta_SO1 hOK l₁ l₂, (hOK l₁).2.2.2]

/-- Ranks inside the classes. -/
theorem sr2lkrta_rkF {l₁ l₂ s : ℕ} (p q : ℕ) (T : Finset ℕ)
    (hT : T = sr2lkrtaC g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) p q) (hs : s < g.NF) :
    sr2lvgRank T s = sr2lkrtaRk (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) p q s := by
  rw [hT, sr2lkrta_rank_filter _ _ _ _ hs.le]

theorem sr2lkrta_rkO {l₁ l₂ s : ℕ} (p q : ℕ) (T : Finset ℕ)
    (hT : T = sr2lkrtaC g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) p q) (hs : s < g.NO) :
    sr2lvgRank T s = sr2lkrtaRk (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) p q s := by
  rw [hT, sr2lkrta_rank_filter _ _ _ _ hs.le]

/-- **The receiving row** as two slot sums. -/
theorem sr2lkrta_vNum (hOK : g.OK) (l₁ l₂ z ρ : ℕ) :
    g.vNum l₁ l₂ z ρ =
      sr2lkrtaSSRv g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 2 0 0 1 0 z 0 1 0 ρ 0 0 0 +
      sr2lkrtaSSRv g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 2 0 g.MF 1 0
        z (g.sr2lkrtaKF l₁ l₂ 1 0) 1 0 ρ (g.sr2lkrtaKF l₁ l₂ 0 0) 0 0 +
      2 ^ (g.MF + g.MO) * (ρ / 2 ^ (g.sr2lkrtaKF l₁ l₂ 0 0 + g.sr2lkrtaKO l₁ l₂ 0 0)) := by
  have h1 := sr2lkrta_enc_ssrv (w := 0) (n := g.NF) (m₁ := g.sr2lkrtaF₁ l₁)
    (m₂ := g.sr2lkrtaF₁ l₂) (p := 2) (q := 0) (sp := 1) (sq := 0) (x₁ := z) (o₁ := 0) (a₁ := 1)
    (b₁ := 0) (x₂ := ρ) (o₂ := 0) (a₂ := 0) (b₂ := 0) (F := g.vBit l₁ l₂ z ρ) fun s hs hc => by
      have h2 : s ∉ g.SF l₂ := by rw [sr2lkrta_cd_iff] at hc; simpa [sr2lkrtaFl] using hc
      have hcm : s ∈ range g.NF \ g.SF l₂ := by simp [hs, h2]
      have hr := g.sr2lkrta_rkF 2 0 _ (g.sr2lkrta_compF l₁ l₂) hs
      have hlt : sr2lvgRank (range g.NF \ g.SF l₂) s < g.MF := by
        have := sr2lvg_rank_lt hcm
        rwa [card_sdiff_of_subset (hOK l₂).1, card_range, (hOK l₂).2.1] at this
      rw [← hr]
      unfold vBit
      rw [if_pos hlt, sr2lvg_unrank_rank hcm]
      by_cases h1 : s ∈ g.SF l₁
      · have hx : s ∈ g.xF l₁ l₂ := by simp [xF, h1, h2]
        have hsel : sr2lkrtaCd (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 0 s = true := by
          rw [sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1, h2]
        rw [if_pos h1, if_pos hsel, Nat.testBit_mod_two_pow, decide_eq_true (sr2lvg_rank_lt hx),
          Bool.true_and, g.sr2lkrta_rkF 1 0 _ (g.sr2lkrta_xF hOK l₁ l₂) hs, zero_add]
      · have hcF : s ∈ g.cF l₁ l₂ := by simp [cF, hs, h1, h2]
        have hsel : sr2lkrtaCd (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 0 s = false := by
          rw [Bool.eq_false_iff, Ne, sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1]
        rw [if_neg h1, hsel, if_neg (by simp), g.sr2lkrta_rkF 0 0 _ (g.sr2lkrta_cF l₁ l₂) hs,
          zero_add]
  have h2 := sr2lkrta_enc_ssrv (w := g.MF) (n := g.NO) (m₁ := g.sr2lkrtaO₁ l₁)
    (m₂ := g.sr2lkrtaO₁ l₂) (p := 2) (q := 0) (sp := 1) (sq := 0) (x₁ := z)
    (o₁ := g.sr2lkrtaKF l₁ l₂ 1 0) (a₁ := 1) (b₁ := 0) (x₂ := ρ) (o₂ := g.sr2lkrtaKF l₁ l₂ 0 0)
    (a₂ := 0) (b₂ := 0) (F := fun i => g.vBit l₁ l₂ z ρ (g.MF + i)) fun s hs hc => by
      have h2 : s ∉ g.SO l₂ := by rw [sr2lkrta_cd_iff] at hc; simpa [sr2lkrtaFl] using hc
      have hcm : s ∈ range g.NO \ g.SO l₂ := by simp [hs, h2]
      have hr := g.sr2lkrta_rkO 2 0 _ (g.sr2lkrta_compO l₁ l₂) hs
      have hlt : sr2lvgRank (range g.NO \ g.SO l₂) s < g.MO := by
        have := sr2lvg_rank_lt hcm
        rwa [card_sdiff_of_subset (hOK l₂).2.2.1, card_range, (hOK l₂).2.2.2] at this
      rw [← hr]
      show g.vBit l₁ l₂ z ρ (g.MF + _) = _
      unfold vBit
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, sr2lvg_unrank_rank hcm]
      by_cases h1 : s ∈ g.SO l₁
      · have hsel : sr2lkrtaCd (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 0 s = true := by
          rw [sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1, h2]
        rw [if_pos h1, if_pos hsel, Nat.testBit_div_two_pow,
          g.sr2lkrta_rkO 1 0 _ (g.sr2lkrta_xO hOK l₁ l₂) hs, g.sr2lkrta_card_xF hOK, add_comm]
      · have hsel : sr2lkrtaCd (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 0 s = false := by
          rw [Bool.eq_false_iff, Ne, sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1]
        rw [if_neg h1, hsel, if_neg (by simp), Nat.testBit_div_two_pow,
          g.sr2lkrta_rkO 0 0 _ (g.sr2lkrta_cO l₁ l₂) hs, g.sr2lkrta_card_cF, add_comm]
  unfold vNum
  rw [sr2lkrl_enc_add, ← h2, ← g.sr2lkrta_MF hOK l₁ l₂, ← g.sr2lkrta_MO hOK l₁ l₂, ← h1,
    Nat.div_div_eq_div_mul, ← pow_add, g.sr2lkrta_card_cF, g.sr2lkrta_card_cO]
  ring

/-- **The donor pool** as two slot sums. -/
theorem sr2lkrta_aNum (hOK : g.OK) (l₁ l₂ z nm : ℕ) :
    g.aNum l₁ l₂ z nm = l₁ % 2 ^ g.nK +
      sr2lkrtaSSRv g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 2 g.nK 1 1 nm 0 1 1 z 0 1 0 +
      sr2lkrtaSSRv g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 2 (g.nK + g.FF) 1 1
        nm (g.sr2lkrtaKF l₁ l₂ 1 1) 1 1 z (g.sr2lkrtaKF l₁ l₂ 1 0) 1 0 +
      2 ^ (g.nK + g.FF + g.FO) * (nm / 2 ^ (g.sr2lkrtaKF l₁ l₂ 1 1 + g.sr2lkrtaKO l₁ l₂ 1 1)) := by
  have h1 := sr2lkrta_enc_ssrv (w := g.nK) (n := g.NF) (m₁ := g.sr2lkrtaF₁ l₁)
    (m₂ := g.sr2lkrtaF₁ l₂) (p := 1) (q := 2) (sp := 1) (sq := 1) (x₁ := nm) (o₁ := 0) (a₁ := 1)
    (b₁ := 1) (x₂ := z) (o₂ := 0) (a₂ := 1) (b₂ := 0) (F := g.aFBit l₁ l₂ z nm) fun s hs hc => by
      have h1 : s ∈ g.SF l₁ := by rw [sr2lkrta_cd_iff] at hc; simpa [sr2lkrtaFl] using hc
      have hr := g.sr2lkrta_rkF 1 2 _ (g.sr2lkrta_SF1 hOK l₁ l₂) hs
      rw [← hr]
      unfold aFBit
      rw [sr2lvg_unrank_rank h1]
      by_cases h2 : s ∈ g.SF l₂
      · have hsel : sr2lkrtaCd (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 1 s = true := by
          rw [sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1, h2]
        rw [if_pos h2, if_pos hsel, g.sr2lkrta_rkF 1 1 _ (g.sr2lkrta_bF hOK l₁ l₂) hs, zero_add]
      · have hx : s ∈ g.xF l₁ l₂ := by simp [xF, h1, h2]
        have hsel : sr2lkrtaCd (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 1 s = false := by
          rw [Bool.eq_false_iff, Ne, sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h2]
        rw [if_neg h2, hsel, if_neg (by simp), Nat.testBit_mod_two_pow,
          decide_eq_true (sr2lvg_rank_lt hx), Bool.true_and,
          g.sr2lkrta_rkF 1 0 _ (g.sr2lkrta_xF hOK l₁ l₂) hs, zero_add]
  have h2 := sr2lkrta_enc_ssrv (w := g.nK + g.FF) (n := g.NO) (m₁ := g.sr2lkrtaO₁ l₁)
    (m₂ := g.sr2lkrtaO₁ l₂) (p := 1) (q := 2) (sp := 1) (sq := 1) (x₁ := nm)
    (o₁ := g.sr2lkrtaKF l₁ l₂ 1 1) (a₁ := 1) (b₁ := 1) (x₂ := z) (o₂ := g.sr2lkrtaKF l₁ l₂ 1 0)
    (a₂ := 1) (b₂ := 0) (F := g.aOBit l₁ l₂ z nm) fun s hs hc => by
      have h1 : s ∈ g.SO l₁ := by rw [sr2lkrta_cd_iff] at hc; simpa [sr2lkrtaFl] using hc
      have hr := g.sr2lkrta_rkO 1 2 _ (g.sr2lkrta_SO1 hOK l₁ l₂) hs
      rw [← hr]
      unfold aOBit
      rw [sr2lvg_unrank_rank h1]
      by_cases h2 : s ∈ g.SO l₂
      · have hsel : sr2lkrtaCd (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 1 s = true := by
          rw [sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h1, h2]
        rw [if_pos h2, if_pos hsel, Nat.testBit_div_two_pow,
          g.sr2lkrta_rkO 1 1 _ (g.sr2lkrta_bO hOK l₁ l₂) hs, g.sr2lkrta_card_bF hOK, add_comm]
      · have hsel : sr2lkrtaCd (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 1 s = false := by
          rw [Bool.eq_false_iff, Ne, sr2lkrta_cd_iff]; simp [sr2lkrtaFl, h2]
        rw [if_neg h2, hsel, if_neg (by simp), Nat.testBit_div_two_pow,
          g.sr2lkrta_rkO 1 0 _ (g.sr2lkrta_xO hOK l₁ l₂) hs, g.sr2lkrta_card_xF hOK, add_comm]
  unfold aNum
  rw [Nat.div_div_eq_div_mul, ← pow_add, g.sr2lkrta_card_bF hOK, g.sr2lkrta_card_bO hOK]
  rw [← g.sr2lkrta_FF hOK l₁ l₂, ← g.sr2lkrta_FO hOK l₁ l₂]
  rw [← g.sr2lkrta_FF hOK l₁ l₂] at h2
  unfold sr2lkrtaKF sr2lkrtaKO at *
  rw [← h1, ← h2]
  ring

end Sr2lvgPar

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
# Shared-rows 2.8532298: kind RAM library, the label expressions of `sr2lvlLab`
(`ModSr2LayKindRamLibTupsAdE`)

Prefix `sr2lkrta`. Expressions of the verified compiler (ModSr2LayNestedKindRamPeEx) for the labels
of a tag pair `(λ₁, λ₂)`, over the **tuple environment** `sr2lkrtaEnv` (18 levels):

`0 λ₁, 1 A₁F, 2 A₂F, 3 A₁O, 4 A₂O, 5 NF, 6 NO, 7 nK, 8 FF, 9 FO, 10 numR, 11 nP, 12 SL, 13 INV,
14 z, 15 x, 16 y, 17 PB`

where `AᵢF = SFT + λᵢ·NF` and `AᵢO = SOT + λᵢ·NO` are the membership rows of the parameter block
(`Sr2lkrlParAt`). Each expression has a rule (`Sr2lnkrexG`) with the value of the label and the
uniform time bound `sr2lkrtaET B` (`B`: bit width, `NF + NO < B`, word `2^(2B+8)`):
* `sr2lkrtaVNumE` (`x = ρ`): `g.vNum λ₁ λ₂ z ρ` — `sr2lkrta_vNumE`;
* `sr2lkrtaRowE` (`x = v`): `g.rowOf λ₁ λ₂ v a` — `sr2lkrta_rowE`;
* `sr2lkrtaNmE` (`x = a₁`): `g.nmOf λ₁ λ₂ v' a₁` — `sr2lkrta_nmE`;
* `sr2lkrtaANumE` (`x = nm`): `g.aNum λ₁ λ₂ z nm` — `sr2lkrta_aNumE` (`λ₁ < 2^nK`);
* `sr2lkrtaCRE`, `sr2lkrtaCJE`, `sr2lkrtaSigE`: `g.nRowP numR λ₁ λ₂`, `SL · g.nNmP nP λ₁ λ₂`,
  `g.sigma λ₁ λ₂` — `sr2lkrta_cRE`, `sr2lkrta_cJE`, `sr2lkrta_sigE`.
All share the prefix `sr2lkrtaPreE` (rule `sr2lkrta_pre`); hypotheses bundled in `Sr2lkrtaH`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The tuple environment. -/
def sr2lkrtaEnv (g : Sr2lvgPar) (l₁ A1F A2F A1O A2O numR nP SL INV z x y PB : ℕ) : List ℕ :=
  [l₁, A1F, A2F, A1O, A2O, g.NF, g.NO, g.nK, g.FF, g.FO, numR, nP, SL, INV, z, x, y, PB]

/-- The four membership rows of a tag pair, in the expression memory. -/
def Sr2lkrtaRows (S PB D : ℕ) (ν : ℕ → ℤ) (g : Sr2lvgPar) (l₁ l₂ A1F A2F A1O A2O : ℕ) : Prop :=
  Sr2lkrtaRow S PB D ν A1F g.NF (fun s => (g.sr2lkrtaF₁ l₁ s).toNat) ∧
  Sr2lkrtaRow S PB D ν A2F g.NF (fun s => (g.sr2lkrtaF₁ l₂ s).toNat) ∧
  Sr2lkrtaRow S PB D ν A1O g.NO (fun s => (g.sr2lkrtaO₁ l₁ s).toNat) ∧
  Sr2lkrtaRow S PB D ν A2O g.NO (fun s => (g.sr2lkrtaO₁ l₂ s).toNat)

/-- The uniform time bound of a label expression. -/
def sr2lkrtaET (B : ℕ) : ℕ := 20000 * (B + 2) ^ 3

theorem sr2lkrta_ssrT_le {n B : ℕ} (hn : n ≤ B) : sr2lkrtaSSRT n B ≤ 4000 * (B + 2) ^ 3 := by
  unfold sr2lkrtaSSRT sr2lkrtaTbT
  have h1 : n * (2000 + 900 * n + 30 * B + 3000 * (B + 2) ^ 2) ≤
      B * (2000 + 900 * B + 30 * B + 3000 * (B + 2) ^ 2) := by
    apply Nat.mul_le_mul hn; nlinarith
  nlinarith

theorem sr2lkrta_ldT_le {x y B : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B) :
    sr2lnkrexmLdT x y ≤ 1000 * (B + 2) ^ 2 := by
  have lx : Nat.log2 x < B ∨ x = 0 := by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl ((Nat.log2_lt h).2 hx)
  have ly : Nat.log2 y < B ∨ y = 0 := by
    by_cases h : y = 0
    · exact Or.inr h
    · exact Or.inl ((Nat.log2_lt h).2 hy)
  have lx' : Nat.log2 x ≤ B := by
    rcases lx with h | h
    · omega
    · subst h; simp [Nat.log2_zero]
  have ly' : Nat.log2 y ≤ B := by
    rcases ly with h | h
    · omega
    · subst h; simp [Nat.log2_zero]
  unfold sr2lnkrexmLdT srLog2Steps
  have : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤ (B + 2) * (30 * B + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ## 1. The shared prefix -/

/-- The prefix: `18 KF10, 19 KF00, 20 KO00, 21 KF11, 22 KO11, 23 KO10, 24 MF, 25 MO, 26 0,
27 nK+FF, 28 nK+FF+FO`; the body is evaluated at length 29. -/
def sr2lkrtaPreE (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lkrtaRkE 5 18 1 2 1 0) (lett (sr2lkrtaRkE 5 19 1 2 0 0)
  (lett (sr2lkrtaRkE 6 20 3 4 0 0) (lett (sr2lkrtaRkE 5 21 1 2 1 1)
  (lett (sr2lkrtaRkE 6 22 3 4 1 1) (lett (sr2lkrtaRkE 6 23 3 4 1 0)
  (lett (sub (v 5) (v 8)) (lett (sub (v 6) (v 9)) (lett (c 0)
  (lett (add (v 7) (v 8)) (lett (add (v 27) (v 9)) b))))))))))

/-- The three-part form `s₁ + s₂ + 2^(u+u') · (X / 2^(w+w'))`. -/
def sr2lkrtaTriE (s₁ s₂ : Sr2lnkrexE) (i j kx k l : ℕ) : Sr2lnkrexE :=
  Sr2lnkrexE.add (Sr2lnkrexE.add s₁ s₂) (Sr2lnkrexE.mul
    (Sr2lnkrexE.pow2 (Sr2lnkrexE.add (Sr2lnkrexE.v i) (Sr2lnkrexE.v j)))
    (sr2lnkrexmLdiv 29 (Sr2lnkrexE.v kx)
      (Sr2lnkrexE.pow2 (Sr2lnkrexE.add (Sr2lnkrexE.v k) (Sr2lnkrexE.v l)))))

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- The prefix values. -/
def sr2lkrtaPreEnv (e0 : List ℕ) (l₁ l₂ : ℕ) : List ℕ :=
  e0 ++ [g.sr2lkrtaKF l₁ l₂ 1 0] ++ [g.sr2lkrtaKF l₁ l₂ 0 0] ++ [g.sr2lkrtaKO l₁ l₂ 0 0] ++
    [g.sr2lkrtaKF l₁ l₂ 1 1] ++ [g.sr2lkrtaKO l₁ l₂ 1 1] ++ [g.sr2lkrtaKO l₁ l₂ 1 0] ++
    [g.NF - g.FF] ++ [g.NO - g.FO] ++ [0] ++ [g.nK + g.FF] ++ [g.nK + g.FF + g.FO]

end Sr2lvgPar

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- `lett` over an environment `E ++ xs`. -/
theorem lettA {a b : Sr2lnkrexE} {E xs : List ℕ} {x ta y tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a (E ++ xs) x ta) (hb : Sr2lnkrexG W S PB D ν b (E ++ (xs ++ [x])) y tb) :
    Sr2lnkrexG W S PB D ν (.lett a b) (E ++ xs) y (ta + tb + 15) :=
  lett ha (by rw [List.append_assoc]; exact hb)

theorem sr2lkrta_pow8 (B : ℕ) : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := by
  rw [show 2 * B + 8 = B + B + 8 by ring, pow_add, pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num]

set_option maxHeartbeats 4000000 in
/-- **The prefix rule.** -/
theorem sr2lkrta_pre {g : Sr2lvgPar} (hOK : g.OK) {b : Sr2lnkrexE} {val t : ℕ}
    {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z x y PB' B : ℕ}
    (hr : Sr2lkrtaRows S PB D ν g l₁ l₂ A1F A2F A1O A2O) (hSW : (S : ℤ) ≤ W)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν b
      (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z x y PB') l₁ l₂) val t) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaPreE b)
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z x y PB') val (t + 3000 * (B + 1)) := by
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hB2 : B + 1 ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hNF : ((g.NF : ℕ) : ℤ) + 1 ≤ W := by
    have := hWn (g.NF + 1) (by omega); push_cast at this; exact this
  have hNO : ((g.NO : ℕ) : ℤ) + 1 ≤ W := by
    have := hWn (g.NO + 1) (by omega); push_cast at this; exact this
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  generalize hE0 : sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z x y PB' = E0 at hb ⊢
  have hl0 : E0.length = 18 := by rw [← hE0]; rfl
  have gE : ∀ (k : ℕ) (xs : List ℕ), k < 18 → (E0 ++ xs).getD k 0 = E0.getD k 0 :=
    fun k xs hk => sr2lnkrexm_getD_left xs (by omega)
  have e1 : E0.getD 1 0 = A1F := by rw [← hE0]; rfl
  have e2 : E0.getD 2 0 = A2F := by rw [← hE0]; rfl
  have e3 : E0.getD 3 0 = A1O := by rw [← hE0]; rfl
  have e4 : E0.getD 4 0 = A2O := by rw [← hE0]; rfl
  have e5 : E0.getD 5 0 = g.NF := by rw [← hE0]; rfl
  have e6 : E0.getD 6 0 = g.NO := by rw [← hE0]; rfl
  have e7 : E0.getD 7 0 = g.nK := by rw [← hE0]; rfl
  have e8 : E0.getD 8 0 = g.FF := by rw [← hE0]; rfl
  have e9 : E0.getD 9 0 = g.FO := by rw [← hE0]; rfl
  set K1 := g.sr2lkrtaKF l₁ l₂ 1 0
  set K2 := g.sr2lkrtaKF l₁ l₂ 0 0
  set K3 := g.sr2lkrtaKO l₁ l₂ 0 0
  set K4 := g.sr2lkrtaKF l₁ l₂ 1 1
  set K5 := g.sr2lkrtaKO l₁ l₂ 1 1
  set K6 := g.sr2lkrtaKO l₁ l₂ 1 0
  have rk : ∀ (xs : List ℕ) (hx : xs.length < 6) (k₁ k₂ ℓ n γ δ : ℕ) (m₁ m₂ : ℕ → Bool)
      (A₁ A₂ : ℕ), k₁ < 18 → k₂ < 18 → ℓ < 18 → E0.getD k₁ 0 = A₁ → E0.getD k₂ 0 = A₂ →
      E0.getD ℓ 0 = n → Sr2lkrtaRow S PB D ν A₁ n (fun s => (m₁ s).toNat) →
      Sr2lkrtaRow S PB D ν A₂ n (fun s => (m₂ s).toNat) → n ≤ B →
      Sr2lnkrexG W S PB D ν (sr2lkrtaRkE ℓ (18 + xs.length) k₁ k₂ γ δ) (E0 ++ xs)
        (sr2lkrtaRk m₁ m₂ γ δ n) (55 + B * 300) := by
    intro xs hx k₁ k₂ ℓ n γ δ m₁ m₂ A₁ A₂ hk1 hk2 hℓ h1 h2 h3 r r' hn
    refine (rkE (n := n) (by simp [hl0]) (by omega) (by omega) (by omega)
      (by rw [gE _ _ hk1, h1]) (by rw [gE _ _ hk2, h2]) (by rw [gE _ _ hℓ, h3]) le_rfl r r' hSW
      (by have := hWn (n + 1) (by omega); push_cast at this; exact this)).mono ?_
    have := Nat.mul_le_mul_right 300 hn; omega
  have k1 := rk [] (by simp) 1 2 5 g.NF 1 0 _ _ A1F A2F (by omega) (by omega) (by omega) e1 e2 e5
    r1 r2 (by omega)
  have k2 := rk [K1] (by simp) 1 2 5 g.NF 0 0 _ _ A1F A2F (by omega) (by omega) (by omega) e1 e2
    e5 r1 r2 (by omega)
  have k3 := rk [K1, K2] (by simp) 3 4 6 g.NO 0 0 _ _ A1O A2O (by omega) (by omega) (by omega) e3
    e4 e6 r3 r4 (by omega)
  have k4 := rk [K1, K2, K3] (by simp) 1 2 5 g.NF 1 1 _ _ A1F A2F (by omega) (by omega) (by omega)
    e1 e2 e5 r1 r2 (by omega)
  have k5 := rk [K1, K2, K3, K4] (by simp) 3 4 6 g.NO 1 1 _ _ A1O A2O (by omega) (by omega)
    (by omega) e3 e4 e6 r3 r4 (by omega)
  have k6 := rk [K1, K2, K3, K4, K5] (by simp) 3 4 6 g.NO 1 0 _ _ A1O A2O (by omega) (by omega)
    (by omega) e3 e4 e6 r3 r4 (by omega)
  set E6 := E0 ++ [K1, K2, K3, K4, K5, K6] with hE6
  have hl6 : E6.length = 24 := by simp [hE6, hl0]
  have g6 : ∀ k, k < 18 → E6.getD k 0 = E0.getD k 0 := fun k hk => gE k _ hk
  have va : ∀ (xs : List ℕ) (k y : ℕ), k < 18 → E0.getD k 0 = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (.v k) (E0 ++ xs) y 15 := fun xs k y hk h hy =>
    vat (by simp; omega) (by rw [gE _ _ hk, h]) (hWn _ (by omega))
  have m1 := sub (va [K1, K2, K3, K4, K5, K6] 5 _ (by omega) e5 (by omega))
    (va [K1, K2, K3, K4, K5, K6] 8 _ (by omega) e8 (by omega))
  have m2 := sub (va [K1, K2, K3, K4, K5, K6, g.NF - g.FF] 6 _ (by omega) e6 (by omega))
    (va [K1, K2, K3, K4, K5, K6, g.NF - g.FF] 9 _ (by omega) e9 (by omega))
  have z0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E0 ++ [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO]) (n := 0) (by omega)
  have a1 := add (va [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO, 0] 7 _ (by omega) e7
    (by omega)) (va [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO, 0] 8 _ (by omega) e8
    (by omega)) (hWn _ (by omega))
  have a2 := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E0 ++ [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO, 0, g.nK + g.FF]) (k := 27)
    (y := g.nK + g.FF) (by simp [hl0])
    (by rw [show 27 = E0.length + 9 by omega, sr2lnkrexm_getD_app]; rfl)
    (hWn _ (by omega)))
    (va [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO, 0, g.nK + g.FF] 9 _ (by omega) e9
    (by omega)) (hWn _ (by omega))
  have hb' : Sr2lnkrexG W S PB D ν b
      (E0 ++ [K1, K2, K3, K4, K5, K6, g.NF - g.FF, g.NO - g.FO, 0, g.nK + g.FF,
        g.nK + g.FF + g.FO]) val t := by
    unfold Sr2lvgPar.sr2lkrtaPreEnv at hb; simpa using hb
  have L := lettA k1 (lettA k2 (lettA k3 (lettA k4 (lettA k5 (lettA k6 (lettA m1 (lettA m2
    (lettA z0 (lettA a1 (lettA a2 hb'))))))))))
  rw [List.append_nil] at L
  refine L.mono ?_
  have : B * 300 ≤ 300 * B := by omega
  omega

set_option maxHeartbeats 2000000 in
/-- **The three-part rule** (at length 29). -/
theorem sr2lkrta_tri {env : List ℕ} {s₁ s₂ : Sr2lnkrexE} {i j kx k l x₁ x₂ t₁ t₂ u u' X w w' B : ℕ}
    (hL : env.length = 29) (h₁ : Sr2lnkrexG W S PB D ν s₁ env x₁ t₁)
    (h₂ : Sr2lnkrexG W S PB D ν s₂ env x₂ t₂) (hk : i < 29 ∧ j < 29 ∧ kx < 29 ∧ k < 29 ∧ l < 29)
    (ei : env.getD i 0 = u) (ej : env.getD j 0 = u') (ex : env.getD kx 0 = X)
    (ek : env.getD k 0 = w) (el : env.getD l 0 = w') (hu : u + u' < B) (hw : w + w' < B)
    (hX : X < 2 ^ B) (hx : x₁ + x₂ ≤ 2 * B * 2 ^ B) (hW : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaTriE s₁ s₂ i j kx k l) env
      (x₁ + x₂ + 2 ^ (u + u') * (X / 2 ^ (w + w'))) (t₁ + t₂ + 1000 * (B + 2) ^ 2 + 400 + 60 * B) := by
  obtain ⟨hi, hj, hkx, hk, hl⟩ := hk
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hpw : ∀ k, k < B → 2 ^ k < 2 ^ B := fun k hk => Nat.pow_lt_pow_right (by norm_num) hk
  have hpu := hpw (u + u') hu
  have hpw' := hpw (w + w') hw
  have hB2 : B + 1 ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have gl : ∀ k, k < 29 → (env ++ [X]).getD k 0 = env.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have va := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := i)
    (by omega) ei (hWn _ (by omega))
  have vb := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := j)
    (by omega) ej (hWn _ (by omega))
  have p1 := pow2 (add va vb (hWn _ (by omega))) (hWn _ (by rw [hp8]; nlinarith))
  have vc := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [X]) (k := k)
    (by simp [hL]; omega) (by rw [gl _ hk, ek]) (hWn _ (by omega))
  have vd := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [X]) (k := l)
    (by simp [hL]; omega) (by rw [gl _ hl, el]) (hWn _ (by omega))
  have p2 := pow2 (add vc vd (hWn _ (by omega))) (hWn _ (by rw [hp8]; nlinarith))
  have vx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := kx)
    (by omega) ex (hWn _ (by omega))
  have dv := ldiv hL vx p2 Nat.one_le_two_pow (hWn _ (by rw [hp8]; nlinarith))
  have hq : X / 2 ^ (w + w') ≤ X := Nat.div_le_self _ _
  have hmt : 2 ^ (u + u') * (X / 2 ^ (w + w')) ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul hpu.le (by omega)
  have mt := mul p1 dv (hWn _ (by omega))
  have hB2 : 2 * B * 2 ^ B ≤ 2 ^ B * 2 ^ B * 2 := by nlinarith
  have a1 := add h₁ h₂ (hWn _ (by omega))
  have a2 := add a1 mt (hWn _ (by omega))
  refine a2.mono ?_
  have t3 := sr2lkrta_ldT_le (x := X) (y := 2 ^ (w + w')) hX hpw'
  omega

/-! ## 2. The label expressions -/

end Sr2lnkrexG

/-- `g.vNum λ₁ λ₂ z ρ` (`ρ` at level 15). -/
def sr2lkrtaVNumE : Sr2lnkrexE :=
  sr2lkrtaPreE (sr2lkrtaTriE (sr2lkrtaSSR 29 5 1 2 2 0 26 1 0 14 26 1 0 15 26 0 0)
    (sr2lkrtaSSR 29 6 3 4 2 0 24 1 0 14 18 1 0 15 19 0 0) 24 25 15 19 20)

/-- `g.rowOf λ₁ λ₂ v a` (`v` at level 15). -/
def sr2lkrtaRowE : Sr2lnkrexE :=
  sr2lkrtaPreE (sr2lkrtaTriE (sr2lkrtaSSR 29 5 1 2 0 0 26 2 2 15 26 2 0 15 26 2 0)
    (sr2lkrtaSSR 29 6 3 4 0 0 19 2 2 15 24 2 0 15 24 2 0) 19 20 15 24 25)

/-- `g.nmOf λ₁ λ₂ v' a₁` (`a₁` at level 15). -/
def sr2lkrtaNmE : Sr2lnkrexE :=
  sr2lkrtaPreE (sr2lkrtaTriE (sr2lkrtaSSR 29 5 1 2 1 1 26 2 2 15 7 1 2 15 7 1 2)
    (sr2lkrtaSSR 29 6 3 4 1 1 21 2 2 15 27 1 2 15 27 1 2) 21 22 15 28 26)

/-- `g.aNum λ₁ λ₂ z nm` (`nm` at level 15). -/
def sr2lkrtaANumE : Sr2lnkrexE :=
  sr2lkrtaPreE (add (v 0) (sr2lkrtaTriE (sr2lkrtaSSR 29 5 1 2 1 2 7 1 1 15 26 1 1 14 26 1 0)
    (sr2lkrtaSSR 29 6 3 4 1 2 27 1 1 15 21 1 1 14 18 1 0) 28 26 15 21 22))

/-- The child row count `g.nRowP numR λ₁ λ₂`. -/
def sr2lkrtaCRE : Sr2lnkrexE :=
  sr2lkrtaPreE (mul (pow2 (v 19)) (mul (pow2 (v 20))
    (add (sr2lnkrexmLdiv 29 (v 10) (pow2 (add (v 24) (v 25)))) (c 1))))

/-- The child name count `SL · g.nNmP nP λ₁ λ₂`. -/
def sr2lkrtaCJE : Sr2lnkrexE :=
  sr2lkrtaPreE (mul (v 12) (mul (pow2 (v 21)) (mul (pow2 (v 22))
    (add (sr2lnkrexmLdiv 29 (v 11) (pow2 (add (v 28) (v 26)))) (c 1)))))

/-- The crossing count `g.sigma λ₁ λ₂`. -/
def sr2lkrtaSigE : Sr2lnkrexE := sr2lkrtaPreE (add (v 18) (v 23))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The common hypotheses of the label rules. -/
structure Sr2lkrtaH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (g : Sr2lvgPar) (l₁ l₂ A1F A2F A1O A2O B : ℕ) :
    Prop where
  ok : g.OK
  rows : Sr2lkrtaRows S PB D ν g l₁ l₂ A1F A2F A1O A2O
  sw : (S : ℤ) ≤ W
  b : g.nK + g.NF + g.NO < B
  w : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W

theorem sr2lkrta_ET_le {B t₁ t₂ e : ℕ} (h₁ : t₁ ≤ 4000 * (B + 2) ^ 3)
    (h₂ : t₂ ≤ 4000 * (B + 2) ^ 3) (he : e ≤ 1000) :
    t₁ + t₂ + 1000 * (B + 2) ^ 2 + 400 + 60 * B + e + 3000 * (B + 1) ≤ sr2lkrtaET B := by
  unfold sr2lkrtaET
  have c1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have c2 : B + 2 ≤ (B + 2) ^ 2 := by nlinarith
  omega

set_option maxHeartbeats 4000000 in
/-- **The receiving row expression.** -/
theorem sr2lkrta_vNumE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z ρ y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hz : z < 2 ^ B) (hρ : ρ < 2 ^ B) :
    Sr2lnkrexG W S PB D ν sr2lkrtaVNumE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z ρ y PB') (g.vNum l₁ l₂ z ρ)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z ρ y PB')
    l₁ l₂).length = 29 := rfl
  have s1 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 5)
    (k₁ := 1) (k₂ := 2) (p := 2) (q := 0) (kwo := 26) (sp := 1) (sq := 0) (kx₁ := 14) (ko₁ := 26)
    (a₁ := 1) (b₁ := 0) (kx₂ := 15) (ko₂ := 26) (a₂ := 0) (b₂ := 0) (B := B) (x₁ := z) (x₂ := ρ) (n := g.NF) (wo := 0) (o₁ := 0) (o₂ := 0) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r1 r2 hSW hz hρ (by omega) (by omega)
    (by omega) hW
  have s2 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 6)
    (k₁ := 3) (k₂ := 4) (p := 2) (q := 0) (kwo := 24) (sp := 1) (sq := 0) (kx₁ := 14) (ko₁ := 18)
    (a₁ := 1) (b₁ := 0) (kx₂ := 15) (ko₂ := 19) (a₂ := 0) (b₂ := 0) (B := B) (x₁ := z) (x₂ := ρ) (n := g.NO) (wo := (g.NF - g.FF)) (o₁ := (g.sr2lkrtaKF l₁ l₂ 1 0)) (o₂ := (g.sr2lkrtaKF l₁ l₂ 0 0)) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r3 r4 hSW hz hρ (by omega) (by omega)
    (by omega) hW
  have b1 := sr2lkrta_ssrv_le g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 2 0 0 1 0 z 0 1 0 ρ 0 0 0 B
    (by omega)
  have b2 := sr2lkrta_ssrv_le g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 2 0 (g.NF - g.FF) 1 0 z
    (g.sr2lkrtaKF l₁ l₂ 1 0) 1 0 ρ (g.sr2lkrtaKF l₁ l₂ 0 0) 0 0 B (by omega)
  have t := sr2lkrta_tri (i := 24) (j := 25) (kx := 15) (k := 19) (l := 20)
    (u := (g.NF - g.FF)) (u' := (g.NO - g.FO)) (X := ρ) (w := (g.sr2lkrtaKF l₁ l₂ 0 0))
    (w' := (g.sr2lkrtaKO l₁ l₂ 0 0)) hl s1 s2 (by norm_num) rfl rfl rfl rfl rfl (by omega) (by omega) hρ
    (by
      have := Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
      rw [Nat.add_mul] at this; omega) hW
  have P := sr2lkrta_pre hOK hr hSW hB hW t
  rw [g.sr2lkrta_vNum hOK]
  exact P.mono (le_trans (by omega)
    (sr2lkrta_ET_le (e := 0) (sr2lkrta_ssrT_le (n := g.NF) (by omega))
      (sr2lkrta_ssrT_le (n := g.NO) (by omega)) (by norm_num)))

set_option maxHeartbeats 4000000 in
/-- **The child row expression.** -/
theorem sr2lkrta_rowE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hX : X < 2 ^ B) (a : ℕ) :
    Sr2lnkrexG W S PB D ν sr2lkrtaRowE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (g.rowOf l₁ l₂ X a)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have s1 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 5)
    (k₁ := 1) (k₂ := 2) (p := 0) (q := 0) (kwo := 26) (sp := 2) (sq := 2) (kx₁ := 15) (ko₁ := 26)
    (a₁ := 2) (b₁ := 0) (kx₂ := 15) (ko₂ := 26) (a₂ := 2) (b₂ := 0) (B := B) (x₁ := X) (x₂ := X) (n := g.NF) (wo := 0) (o₁ := 0) (o₂ := 0) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r1 r2 hSW hX hX (by omega) (by omega)
    (by omega) hW
  have s2 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 6)
    (k₁ := 3) (k₂ := 4) (p := 0) (q := 0) (kwo := 19) (sp := 2) (sq := 2) (kx₁ := 15) (ko₁ := 24)
    (a₁ := 2) (b₁ := 0) (kx₂ := 15) (ko₂ := 24) (a₂ := 2) (b₂ := 0) (B := B) (x₁ := X) (x₂ := X) (n := g.NO) (wo := (g.sr2lkrtaKF l₁ l₂ 0 0)) (o₁ := (g.NF - g.FF)) (o₂ := (g.NF - g.FF)) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r3 r4 hSW hX hX (by omega) (by omega)
    (by omega) hW
  have b1 := sr2lkrta_ssrv_le g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 0 0 0 2 2 X 0 2 0 X 0 2 0 B
    (by omega)
  have b2 := sr2lkrta_ssrv_le g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 0 0
    (g.sr2lkrtaKF l₁ l₂ 0 0) 2 2 X (g.NF - g.FF) 2 0 X (g.NF - g.FF) 2 0 B (by omega)
  have t := sr2lkrta_tri (i := 19) (j := 20) (kx := 15) (k := 24) (l := 25)
    (u := (g.sr2lkrtaKF l₁ l₂ 0 0)) (u' := (g.sr2lkrtaKO l₁ l₂ 0 0)) (X := X) (w := (g.NF - g.FF))
    (w' := (g.NO - g.FO)) hl s1 s2 (by norm_num) rfl rfl rfl rfl rfl (by omega) (by omega) hX
    (by omega) hW
  have P := sr2lkrta_pre hOK hr hSW hB hW t
  rw [g.sr2lkrta_rowOf]
  exact P.mono (le_trans (by omega)
    (sr2lkrta_ET_le (e := 0) (sr2lkrta_ssrT_le (n := g.NF) (by omega))
      (sr2lkrta_ssrT_le (n := g.NO) (by omega)) (by norm_num)))

set_option maxHeartbeats 4000000 in
/-- **The child name expression.** -/
theorem sr2lkrta_nmE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hX : X < 2 ^ B) (v' : ℕ) :
    Sr2lnkrexG W S PB D ν sr2lkrtaNmE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (g.nmOf l₁ l₂ v' X)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have s1 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 5)
    (k₁ := 1) (k₂ := 2) (p := 1) (q := 1) (kwo := 26) (sp := 2) (sq := 2) (kx₁ := 15) (ko₁ := 7)
    (a₁ := 1) (b₁ := 2) (kx₂ := 15) (ko₂ := 7) (a₂ := 1) (b₂ := 2) (B := B) (x₁ := X) (x₂ := X) (n := g.NF) (wo := 0) (o₁ := g.nK) (o₂ := g.nK) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r1 r2 hSW hX hX (by omega) (by omega)
    (by omega) hW
  have s2 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 6)
    (k₁ := 3) (k₂ := 4) (p := 1) (q := 1) (kwo := 21) (sp := 2) (sq := 2) (kx₁ := 15) (ko₁ := 27)
    (a₁ := 1) (b₁ := 2) (kx₂ := 15) (ko₂ := 27) (a₂ := 1) (b₂ := 2) (B := B) (x₁ := X) (x₂ := X) (n := g.NO) (wo := (g.sr2lkrtaKF l₁ l₂ 1 1)) (o₁ := (g.nK + g.FF)) (o₂ := (g.nK + g.FF)) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r3 r4 hSW hX hX (by omega) (by omega)
    (by omega) hW
  have b1 := sr2lkrta_ssrv_le g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 1 0 2 2 X g.nK 1 2 X
    g.nK 1 2 B (by omega)
  have b2 := sr2lkrta_ssrv_le g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 1
    (g.sr2lkrtaKF l₁ l₂ 1 1) 2 2 X (g.nK + g.FF) 1 2 X (g.nK + g.FF) 1 2 B (by omega)
  have t := sr2lkrta_tri (i := 21) (j := 22) (kx := 15) (k := 28) (l := 26)
    (u := (g.sr2lkrtaKF l₁ l₂ 1 1)) (u' := (g.sr2lkrtaKO l₁ l₂ 1 1)) (X := X) (w := (g.nK + g.FF + g.FO))
    (w' := 0) hl s1 s2 (by norm_num) rfl rfl rfl rfl rfl (by omega) (by omega) hX
    (by omega) hW
  have P := sr2lkrta_pre hOK hr hSW hB hW t
  rw [g.sr2lkrta_nmOf hOK]
  exact P.mono (le_trans (by omega)
    (sr2lkrta_ET_le (e := 0) (sr2lkrta_ssrT_le (n := g.NF) (by omega))
      (sr2lkrta_ssrT_le (n := g.NO) (by omega)) (by norm_num)))

set_option maxHeartbeats 4000000 in
/-- **The donor pool expression** (`λ₁` a tag). -/
theorem sr2lkrta_aNumE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hz : z < 2 ^ B) (hX : X < 2 ^ B)
    (hl₁ : l₁ < 2 ^ g.nK) :
    Sr2lnkrexG W S PB D ν sr2lkrtaANumE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (g.aNum l₁ l₂ z X)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have s1 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 5)
    (k₁ := 1) (k₂ := 2) (p := 1) (q := 2) (kwo := 7) (sp := 1) (sq := 1) (kx₁ := 15) (ko₁ := 26)
    (a₁ := 1) (b₁ := 1) (kx₂ := 14) (ko₂ := 26) (a₂ := 1) (b₂ := 0) (B := B) (x₁ := X) (x₂ := z) (n := g.NF) (wo := g.nK) (o₁ := 0) (o₂ := 0) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r1 r2 hSW hX hz (by omega) (by omega)
    (by omega) hW
  have s2 := ssR (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 29) (kn := 6)
    (k₁ := 3) (k₂ := 4) (p := 1) (q := 2) (kwo := 27) (sp := 1) (sq := 1) (kx₁ := 15) (ko₁ := 21)
    (a₁ := 1) (b₁ := 1) (kx₂ := 14) (ko₂ := 18) (a₂ := 1) (b₂ := 0) (B := B) (x₁ := X) (x₂ := z) (n := g.NO) (wo := (g.nK + g.FF)) (o₁ := (g.sr2lkrtaKF l₁ l₂ 1 1)) (o₂ := (g.sr2lkrtaKF l₁ l₂ 1 0)) hl
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl r3 r4 hSW hX hz (by omega) (by omega)
    (by omega) hW
  have b1 := sr2lkrta_ssrv_le g.NF (g.sr2lkrtaF₁ l₁) (g.sr2lkrtaF₁ l₂) 1 2 g.nK 1 1 X 0 1 1 z 0 1 0
    B (by omega)
  have b2 := sr2lkrta_ssrv_le g.NO (g.sr2lkrtaO₁ l₁) (g.sr2lkrtaO₁ l₂) 1 2 (g.nK + g.FF) 1 1 X
    (g.sr2lkrtaKF l₁ l₂ 1 1) 1 1 z (g.sr2lkrtaKF l₁ l₂ 1 0) 1 0 B (by omega)
  have t := sr2lkrta_tri (i := 28) (j := 26) (kx := 15) (k := 21) (l := 22)
    (u := (g.nK + g.FF + g.FO)) (u' := 0) (X := X) (w := (g.sr2lkrtaKF l₁ l₂ 1 1))
    (w' := (g.sr2lkrtaKO l₁ l₂ 1 1)) hl s1 s2 (by norm_num) rfl rfl rfl rfl rfl (by omega) (by omega) hX
    (by omega) hW
  have hp8 := sr2lkrta_pow8 B
  have hpK : 2 ^ g.nK ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpu : 2 ^ (g.nK + g.FF + g.FO + 0) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : X / 2 ^ (g.sr2lkrtaKF l₁ l₂ 1 1 + g.sr2lkrtaKO l₁ l₂ 1 1) ≤ X := Nat.div_le_self _ _
  have hmt : 2 ^ (g.nK + g.FF + g.FO + 0) *
      (X / 2 ^ (g.sr2lkrtaKF l₁ l₂ 1 1 + g.sr2lkrtaKO l₁ l₂ 1 1)) ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul hpu (by omega)
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hB2 : 2 * B * 2 ^ B ≤ 2 ^ B * 2 ^ B * 2 := by nlinarith
  have v0 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') l₁ l₂)
    (k := 0) (y := l₁) (by rw [hl]; norm_num) rfl (le_trans (by exact_mod_cast (show l₁ ≤ 2 ^ (2 * B + 8)
      by rw [hp8]; nlinarith)) hW)
  have hBsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (by positivity)
  have a := add v0 t (le_trans (by exact_mod_cast (show _ ≤ 2 ^ (2 * B + 8) by rw [hp8]; omega)) hW)
  have P := sr2lkrta_pre hOK hr hSW hB hW a
  rw [g.sr2lkrta_aNum hOK, Nat.mod_eq_of_lt hl₁,
    show ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
  exact P.mono (le_trans (by omega)
    (sr2lkrta_ET_le (e := 35) (sr2lkrta_ssrT_le (n := g.NF) (by omega))
      (sr2lkrta_ssrT_le (n := g.NO) (by omega))
      (by norm_num)))

set_option maxHeartbeats 4000000 in
/-- **The child row count expression.** -/
theorem sr2lkrta_cRE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hR : numR < 2 ^ B) :
    Sr2lnkrexG W S PB D ν sr2lkrtaCRE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (g.nRowP numR l₁ l₂)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hpw : ∀ k, k < B → 2 ^ k < 2 ^ B := fun k hk => Nat.pow_lt_pow_right (by norm_num) hk
  have hB2 : B + 1 ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hBsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (by positivity)
  set E := g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') l₁ l₂
  set a := g.sr2lkrtaKF l₁ l₂ 0 0
  set b := g.sr2lkrtaKO l₁ l₂ 0 0
  have hab := hpw (a + b) (by omega)
  have ha := hpw a (by omega)
  have hb := hpw b (by omega)
  have hMM := hpw (g.NF - g.FF + (g.NO - g.FO)) (by omega)
  have gl : ∀ k, k < 29 → (E ++ [numR]).getD k 0 = E.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have p1 := pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 19)
    (y := a) (by omega) rfl (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have p2 := pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 20)
    (y := b) (by omega) rfl (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have p3 := pow2 (add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [numR])
    (k := 24) (y := g.NF - g.FF) (by simp [hl]) (by rw [gl _ (by omega)]; rfl) (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [numR])
    (k := 25) (y := g.NO - g.FO) (by simp [hl]) (by rw [gl _ (by omega)]; rfl) (hWn _ (by omega)))
    (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have dv := ldiv hl (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 10)
    (y := numR) (by omega) rfl (hWn _ (by omega))) p3 Nat.one_le_two_pow
    (hWn _ (by rw [hp8]; omega))
  have hq : numR / 2 ^ (g.NF - g.FF + (g.NO - g.FO)) ≤ numR := Nat.div_le_self _ _
  have ad := add dv (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 1)
    (hWn _ (by omega))) (hWn _ (by omega))
  have e1 : 2 ^ b * (numR / 2 ^ (g.NF - g.FF + (g.NO - g.FO)) + 1) ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul hb.le (by omega)
  have m1 := mul p2 ad (hWn _ (by omega))
  have e2 : 2 ^ a * (2 ^ b * (numR / 2 ^ (g.NF - g.FF + (g.NO - g.FO)) + 1)) ≤ 2 ^ B * 2 ^ B := by
    rw [← mul_assoc, ← pow_add]; exact Nat.mul_le_mul hab.le (by omega)
  have m2 := mul p1 m1 (hWn _ (by omega))
  have P := sr2lkrta_pre hOK hr hSW hB hW m2
  have hv : g.nRowP numR l₁ l₂ =
      2 ^ a * (2 ^ b * (numR / 2 ^ (g.NF - g.FF + (g.NO - g.FO)) + 1)) := by
    unfold Sr2lvgPar.nRowP Sr2lvgPar.unT
    rw [g.sr2lkrta_card_cF, g.sr2lkrta_card_cO]; rfl
  rw [hv]
  refine P.mono ?_
  have t3 := sr2lkrta_ldT_le (x := numR) (y := 2 ^ (g.NF - g.FF + (g.NO - g.FO))) hR hMM
  have c1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have c2 : B + 2 ≤ (B + 2) ^ 2 := by nlinarith
  unfold sr2lkrtaET
  omega

set_option maxHeartbeats 4000000 in
/-- **The child name count expression** (`SL` at level 12). -/
theorem sr2lkrta_cJE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hP : nP < 2 ^ B)
    (hSL : SL * (2 ^ (g.NF + g.NO) * (nP + 1)) ≤ 2 ^ B * 2 ^ B) :
    Sr2lnkrexG W S PB D ν sr2lkrtaCJE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (SL * g.nNmP nP l₁ l₂)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hpw : ∀ k, k < B → 2 ^ k < 2 ^ B := fun k hk => Nat.pow_lt_pow_right (by norm_num) hk
  have hB2 : B + 1 ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hBsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (by positivity)
  set E := g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') l₁ l₂
  set a := g.sr2lkrtaKF l₁ l₂ 1 1
  set b := g.sr2lkrtaKO l₁ l₂ 1 1
  have hab := hpw (a + b) (by omega)
  have ha := hpw a (by omega)
  have hb := hpw b (by omega)
  have hMM := hpw (g.nK + g.FF + g.FO + 0) (by omega)
  have hNN : 2 ^ (a + b) ≤ 2 ^ (g.NF + g.NO) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have gl : ∀ k, k < 29 → (E ++ [nP]).getD k 0 = E.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have p1 := pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 21)
    (y := a) (by omega) rfl (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have p2 := pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 22)
    (y := b) (by omega) rfl (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have p3 := pow2 (add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [nP])
    (k := 28) (y := g.nK + g.FF + g.FO) (by simp [hl]) (by rw [gl _ (by omega)]; rfl)
    (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [nP])
    (k := 26) (y := 0) (by simp [hl]) (by rw [gl _ (by omega)]; rfl) (hWn _ (by omega)))
    (hWn _ (by omega))) (hWn _ (by rw [hp8]; omega))
  have dv := ldiv hl (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 11)
    (y := nP) (by omega) rfl (hWn _ (by omega))) p3 Nat.one_le_two_pow
    (hWn _ (by rw [hp8]; omega))
  have hq : nP / 2 ^ (g.nK + g.FF + g.FO + 0) ≤ nP := Nat.div_le_self _ _
  have ad := add dv (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 1)
    (hWn _ (by omega))) (hWn _ (by omega))
  have e1 : 2 ^ b * (nP / 2 ^ (g.nK + g.FF + g.FO + 0) + 1) ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul hb.le (by omega)
  have m1 := mul p2 ad (hWn _ (by omega))
  have e2 : 2 ^ a * (2 ^ b * (nP / 2 ^ (g.nK + g.FF + g.FO + 0) + 1)) ≤
      2 ^ (g.NF + g.NO) * (nP + 1) := by
    rw [← mul_assoc, ← pow_add]; exact Nat.mul_le_mul hNN (by omega)
  have e2' : 2 ^ (g.NF + g.NO) * (nP + 1) ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul (hpw _ (by omega)).le (by omega)
  have m2 := mul p1 m1 (hWn _ (by omega))
  have e3 : SL * (2 ^ a * (2 ^ b * (nP / 2 ^ (g.nK + g.FF + g.FO + 0) + 1))) ≤ 2 ^ B * 2 ^ B :=
    le_trans (Nat.mul_le_mul_left _ e2) hSL
  have hSLB : SL ≤ 2 ^ B * 2 ^ B := le_trans (Nat.le_mul_of_pos_right SL
    (by positivity)) hSL
  have m3 := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 12)
    (y := SL) (by omega) rfl (hWn _ (by omega))) m2 (hWn _ (by omega))
  have P := sr2lkrta_pre hOK hr hSW hB hW m3
  have hv : SL * g.nNmP nP l₁ l₂ =
      SL * (2 ^ a * (2 ^ b * (nP / 2 ^ (g.nK + g.FF + g.FO + 0) + 1))) := by
    unfold Sr2lvgPar.nNmP Sr2lvgPar.unS
    rw [g.sr2lkrta_card_bF hOK, g.sr2lkrta_card_bO hOK]; rfl
  rw [hv]
  refine P.mono ?_
  have t3 := sr2lkrta_ldT_le (x := nP) (y := 2 ^ (g.nK + g.FF + g.FO + 0)) hP hMM
  have c1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have c2 : B + 2 ≤ (B + 2) ^ 2 := by nlinarith
  unfold sr2lkrtaET
  omega

set_option maxHeartbeats 4000000 in
/-- **The crossing count expression.** -/
theorem sr2lkrta_sigE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X y PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) :
    Sr2lnkrexG W S PB D ν sr2lkrtaSigE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') (g.sigma l₁ l₂)
      (sr2lkrtaET B) := by
  obtain ⟨hOK, hr, hSW, hB, hW⟩ := H
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK l₁).1; rw [(hOK l₁).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK l₁).2.2.1; rw [(hOK l₁).2.2.2, card_range] at this; exact this
  have q1 : g.sr2lkrtaKF l₁ l₂ 1 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q2 : g.sr2lkrtaKF l₁ l₂ 0 0 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q3 : g.sr2lkrtaKO l₁ l₂ 0 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q4 : g.sr2lkrtaKF l₁ l₂ 1 1 ≤ g.NF := sr2lkrta_rk_le _ _ _ _ _
  have q5 : g.sr2lkrtaKO l₁ l₂ 1 1 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have q6 : g.sr2lkrtaKO l₁ l₂ 1 0 ≤ g.NO := sr2lkrta_rk_le _ _ _ _ _
  have hl : (g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB')
    l₁ l₂).length = 29 := rfl
  have hsum : (g.NF + g.NO) * 2 ^ B ≤ 2 * B * 2 ^ B :=
    Nat.mul_le_mul_right (2 ^ B) (show g.NF + g.NO ≤ 2 * B by omega)
  rw [Nat.add_mul] at hsum
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hB2 : B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have a := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') l₁ l₂)
    (k := 18) (y := g.sr2lkrtaKF l₁ l₂ 1 0) (by omega) rfl (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := g.sr2lkrtaPreEnv (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X y PB') l₁ l₂)
    (k := 23) (y := g.sr2lkrtaKO l₁ l₂ 1 0) (by omega) rfl (hWn _ (by omega)))
    (hWn _ (by omega))
  have P := sr2lkrta_pre hOK hr hSW hB hW a
  have hv : g.sigma l₁ l₂ = g.sr2lkrtaKF l₁ l₂ 1 0 + g.sr2lkrtaKO l₁ l₂ 1 0 := by
    unfold Sr2lvgPar.sigma; rw [g.sr2lkrta_card_xF hOK, g.sr2lkrta_card_xO hOK]
  rw [hv]
  refine P.mono ?_
  have c1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have c2 : B + 2 ≤ (B + 2) ^ 2 := by nlinarith
  unfold sr2lkrtaET
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, shifting an expression (`ModSr2LayKindRamLibTupsAdS`)

Prefix `sr2lkrta`. `sr2lkrtaSh n e` adds `n` to every level of `e`.
This lets an expression written for the tuple environment `sr2lkrtaEnv`
(18 levels) run inside a call-fill, whose environment starts with `[H, PB, i]` and some
temporaries.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Add `n` to every level. -/
def sr2lkrtaSh (n : ℕ) : Sr2lnkrexE → Sr2lnkrexE
  | .c m => .c m
  | .v k => .v (k + n)
  | .add a b => .add (sr2lkrtaSh n a) (sr2lkrtaSh n b)
  | .mul a b => .mul (sr2lkrtaSh n a) (sr2lkrtaSh n b)
  | .sub a b => .sub (sr2lkrtaSh n a) (sr2lkrtaSh n b)
  | .div a b => .div (sr2lkrtaSh n a) (sr2lkrtaSh n b)
  | .pow2 a => .pow2 (sr2lkrtaSh n a)
  | .log2 a => .log2 (sr2lkrtaSh n a)
  | .tab l a => .tab l (sr2lkrtaSh n a)
  | .ld a => .ld (sr2lkrtaSh n a)
  | .lt a b x y => .lt (sr2lkrtaSh n a) (sr2lkrtaSh n b) (sr2lkrtaSh n x) (sr2lkrtaSh n y)
  | .eq a b x y => .eq (sr2lkrtaSh n a) (sr2lkrtaSh n b) (sr2lkrtaSh n x) (sr2lkrtaSh n y)
  | .red k m z b => .red k (sr2lkrtaSh n m) (sr2lkrtaSh n z) (sr2lkrtaSh n b)
  | .lett a b => .lett (sr2lkrtaSh n a) (sr2lkrtaSh n b)


theorem sr2lkrta_getD_pre {pre env : List ℕ} (k : ℕ) :
    (pre ++ env).getD (k + pre.length) 0 = env.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

theorem sr2lkrta_BE_pre (k : Sr2lnkrexK) (pre env : List ℕ) (j a : ℕ) :
    sr2lnkrexBE k (pre ++ env) j a = pre ++ sr2lnkrexBE k env j a := by
  cases k <;> simp [sr2lnkrexBE]

theorem sr2lkrta_it_pre {k : Sr2lnkrexK} {f g : List ℕ → ℕ} {pre : List ℕ}
    (hfg : ∀ env, f (pre ++ env) = g env) (env : List ℕ) (z : ℕ) :
    ∀ j, sr2lnkrexIt k f (pre ++ env) z j = sr2lnkrexIt k g env z j
  | 0 => rfl
  | j + 1 => by
    simp only [sr2lnkrexIt, sr2lkrta_it_pre hfg env z j, sr2lkrta_BE_pre, hfg]

variable (ν : ℕ → ℤ)

theorem sr2lkrta_sh_ev (pre : List ℕ) :
    ∀ (e : Sr2lnkrexE) (env : List ℕ),
      sr2lnkrexEv ν (sr2lkrtaSh pre.length e) (pre ++ env) = sr2lnkrexEv ν e env
  | .c _, _ => rfl
  | .v k, env => sr2lkrta_getD_pre k
  | .add a b, env | .mul a b, env | .sub a b, env | .div a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexEv, sr2lkrta_sh_ev pre a, sr2lkrta_sh_ev pre b]
  | .pow2 a, env | .log2 a, env | .tab _ a, env | .ld a, env => by
    simp only [sr2lkrtaSh, sr2lnkrexEv, sr2lkrta_sh_ev pre a]
  | .lt a b x y, env | .eq a b x y, env => by
    simp only [sr2lkrtaSh, sr2lnkrexEv, sr2lkrta_sh_ev pre a, sr2lkrta_sh_ev pre b,
      sr2lkrta_sh_ev pre x, sr2lkrta_sh_ev pre y]
  | .red k m z b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexEv, sr2lkrta_sh_ev pre m, sr2lkrta_sh_ev pre z]
    exact sr2lkrta_it_pre (fun e => sr2lkrta_sh_ev pre b e) env _ _
  | .lett a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexEv, sr2lkrta_sh_ev pre a, List.append_assoc]
    exact sr2lkrta_sh_ev pre b _

theorem sr2lkrta_sh_ok {W : ℤ} {S PB D : ℕ} (pre : List ℕ) :
    ∀ (e : Sr2lnkrexE) (env : List ℕ),
      sr2lnkrexOk W S PB D ν (sr2lkrtaSh pre.length e) (pre ++ env) ↔ sr2lnkrexOk W S PB D ν e env
  | .c _, _ => Iff.rfl
  | .v k, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_getD_pre, List.length_append]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | .add a b, env | .mul a b, env | .div a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ev, sr2lkrta_sh_ok pre a, sr2lkrta_sh_ok pre b]
  | .sub a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ok pre a, sr2lkrta_sh_ok pre b]
  | .pow2 a, env | .log2 a, env | .tab _ a, env | .ld a, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ev, sr2lkrta_sh_ok pre a]
  | .lt a b x y, env | .eq a b x y, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ev, sr2lkrta_sh_ok pre a,
      sr2lkrta_sh_ok pre b, sr2lkrta_sh_ok pre x, sr2lkrta_sh_ok pre y]
  | .red k m z b, env => by
    have hit := sr2lkrta_it_pre (k := k) (fun e => sr2lkrta_sh_ev ν pre b e) env
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ev, sr2lkrta_sh_ok pre m,
      sr2lkrta_sh_ok pre z, hit, sr2lkrta_BE_pre, sr2lkrta_sh_ok pre b]
  | .lett a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexOk, sr2lkrta_sh_ev, sr2lkrta_sh_ok pre a, List.append_assoc]
    rw [sr2lkrta_sh_ok pre b]

theorem sr2lkrta_sh_T (pre : List ℕ) :
    ∀ (e : Sr2lnkrexE) (env : List ℕ),
      sr2lnkrexT ν (sr2lkrtaSh pre.length e) (pre ++ env) = sr2lnkrexT ν e env
  | .c _, _ => rfl
  | .v _, _ => rfl
  | .add a b, env | .mul a b, env | .sub a b, env | .div a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexT, sr2lkrta_sh_ev, sr2lkrta_sh_T pre a, sr2lkrta_sh_T pre b]
  | .pow2 a, env | .log2 a, env | .tab _ a, env | .ld a, env => by
    simp only [sr2lkrtaSh, sr2lnkrexT, sr2lkrta_sh_ev, sr2lkrta_sh_T pre a]
  | .lt a b x y, env | .eq a b x y, env => by
    simp only [sr2lkrtaSh, sr2lnkrexT, sr2lkrta_sh_ev, sr2lkrta_sh_T pre a,
      sr2lkrta_sh_T pre b, sr2lkrta_sh_T pre x, sr2lkrta_sh_T pre y]
  | .red k m z b, env => by
    have hit := sr2lkrta_it_pre (k := k) (fun e => sr2lkrta_sh_ev ν pre b e) env
    simp only [sr2lkrtaSh, sr2lnkrexT, sr2lkrta_sh_ev, sr2lkrta_sh_T pre m,
      sr2lkrta_sh_T pre z, hit, sr2lkrta_BE_pre, sr2lkrta_sh_T pre b]
  | .lett a b, env => by
    simp only [sr2lkrtaSh, sr2lnkrexT, sr2lkrta_sh_ev, sr2lkrta_sh_T pre a, List.append_assoc]
    rw [sr2lkrta_sh_T pre b]

namespace Sr2lnkrexG

/-- **Shifting.** An expression at `env` runs, shifted by `|pre|`, at `pre ++ env`. -/
theorem sh {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {e : Sr2lnkrexE} {env pre : List ℕ} {n y t : ℕ}
    (hn : pre.length = n) (h : Sr2lnkrexG W S PB D ν e env y t) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaSh n e) (pre ++ env) y t := by
  subst hn
  exact ⟨by rw [sr2lkrta_sh_ev]; exact h.1, (sr2lkrta_sh_ok ν pre e env).2 h.2.1,
    by rw [sr2lkrta_sh_T]; exact h.2.2⟩

end Sr2lnkrexG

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
# Shared-rows 2.8532298: kind RAM library, the per-tuple context of a fill (`ModSr2LayKindRamLibTupsAdC`)

Prefix `sr2lkrta`. A call-fill expression runs at `[H, PB, i] ++ hdr ++ temps`, where
`hdr` is the common header (bound by `sr2lake3Pre 0 0 K`, word `s` at level `3 + s`):

`0 SFT, 1 SOT, 2 NF, 3 NO, 4 nK, 5 FF, 6 FO, 7 numR, 8 nP, 9 SL, 10 INV, 11 LT, …`

(`LT` is the tuple table, three words `(λ₁, λ₂, z)` per tuple). `sr2lkrtaCtxE ℓ k1 k2 kz kx ky e`
binds the 18 values of the tuple environment `sr2lkrtaEnv` of `(λ₁, λ₂, z)` (levels
`k1, k2, kz`), with `x, y` at levels `kx, ky`. It then runs `e`, shifted by `ℓ` (the environment length), so `e`
sees exactly `sr2lkrtaEnv` (**`Sr2lnkrexG.sr2lkrta_ctx`**). `sr2lkrtaLets`/**`Sr2lnkrexG.lets`**: a
chain of `lett`s whose bound expressions read only the starting environment.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- A chain of `lett`s. -/
def sr2lkrtaLets : List Sr2lnkrexE → Sr2lnkrexE → Sr2lnkrexE
  | [], b => b
  | a :: as, b => lett a (sr2lkrtaLets as b)

/-- The 18 bound expressions of the tuple context (`λ₁, λ₂, z` at levels `k1, k2, kz`). -/
def sr2lkrtaCtxL (k1 k2 kz kx ky : ℕ) : List Sr2lnkrexE :=
  [v k1, add (v 3) (mul (v k1) (v 5)), add (v 3) (mul (v k2) (v 5)),
   add (v 4) (mul (v k1) (v 6)), add (v 4) (mul (v k2) (v 6)),
   v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v kz, v kx, v ky, v 1]

/-- **The tuple context**, then `e` (written for `sr2lkrtaEnv`). -/
def sr2lkrtaCtxE (ℓ k1 k2 kz kx ky : ℕ) (e : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lkrtaLets (sr2lkrtaCtxL k1 k2 kz kx ky) (sr2lkrtaSh ℓ e)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **A `lett` chain** whose bound expressions read only the starting environment. -/
theorem lets {b : Sr2lnkrexE} {y tb tA : ℕ} :
    ∀ (as : List Sr2lnkrexE) (vals : List ℕ) (E : List ℕ), as.length = vals.length →
      (∀ i (hi : i < as.length) (xs : List ℕ),
        Sr2lnkrexG W S PB D ν as[i] (E ++ xs) (vals.getD i 0) tA) →
      Sr2lnkrexG W S PB D ν b (E ++ vals) y tb →
      Sr2lnkrexG W S PB D ν (sr2lkrtaLets as b) E y (tb + as.length * (tA + 15))
  | [], vals, E, hl, _, hb => by
    have : vals = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst this; simpa [sr2lkrtaLets] using hb
  | a :: as, vals, E, hl, ha, hb => by
    obtain ⟨x, vs, rfl⟩ : ∃ x vs, vals = x :: vs := by
      cases vals with
      | nil => simp at hl
      | cons x vs => exact ⟨x, vs, rfl⟩
    simp only [List.length_cons, add_left_inj] at hl
    have h0 := ha 0 (by simp) []
    simp only [List.getElem_cons_zero, List.getD_cons_zero, List.append_nil] at h0
    have ih := lets as vs (E ++ [x]) hl
      (fun i hi xs => by
        have := ha (i + 1) (by simp; omega) ([x] ++ xs)
        simpa [List.append_assoc] using this)
      (by simpa [List.append_assoc] using hb)
    simp only [sr2lkrtaLets, List.length_cons]
    exact (lett h0 ih).mono (by nlinarith)

/-- The common header of the fills at levels `3 … 14`. -/
structure Sr2lkrtaHdr (env : List ℕ) (g : Sr2lvgPar) (SFT SOT numR nP SL INV LT : ℕ) : Prop where
  len : 15 ≤ env.length
  e3 : env.getD 3 0 = SFT
  e4 : env.getD 4 0 = SOT
  e5 : env.getD 5 0 = g.NF
  e6 : env.getD 6 0 = g.NO
  e7 : env.getD 7 0 = g.nK
  e8 : env.getD 8 0 = g.FF
  e9 : env.getD 9 0 = g.FO
  e10 : env.getD 10 0 = numR
  e11 : env.getD 11 0 = nP
  e12 : env.getD 12 0 = SL
  e13 : env.getD 13 0 = INV
  e14 : env.getD 14 0 = LT

set_option maxHeartbeats 4000000 in
/-- **The tuple context rule.** `M` bounds every value that is read or formed. -/
theorem sr2lkrta_ctx {env : List ℕ} {g : Sr2lvgPar} {SFT SOT numR nP SL INV LT ℓ k1 k2 kz kx ky x y PB'
      l₁ l₂ z M val tb : ℕ} {e : Sr2lnkrexE}
    (hH : Sr2lkrtaHdr env g SFT SOT numR nP SL INV LT) (hℓ : env.length = ℓ)
    (hk : k1 < ℓ ∧ k2 < ℓ ∧ kz < ℓ ∧ kx < ℓ ∧ ky < ℓ) (e1' : env.getD k1 0 = l₁)
    (e2' : env.getD k2 0 = l₂) (ez : env.getD kz 0 = z) (ex : env.getD kx 0 = x)
    (ey : env.getD ky 0 = y) (e1 : env.getD 1 0 = PB')
    (hM : SFT ≤ S ∧ SOT ≤ S ∧ g.NF ≤ M ∧ g.NO ≤ M ∧ g.nK ≤ M ∧ g.FF ≤ M ∧ g.FO ≤ M ∧
      numR ≤ M ∧ nP ≤ M ∧ SL ≤ M ∧ INV ≤ S ∧ x ≤ M ∧ y ≤ M ∧ PB' ≤ S ∧ l₁ ≤ M ∧ l₂ ≤ M ∧
      z ≤ M)
    (hW : ((S + M * M : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν e
      (sr2lkrtaEnv g l₁ (SFT + l₁ * g.NF) (SFT + l₂ * g.NF) (SOT + l₁ * g.NO) (SOT + l₂ * g.NO)
        numR nP SL INV z x y PB') val tb) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaCtxE ℓ k1 k2 kz kx ky e) env val (tb + 18 * 100) := by
  obtain ⟨hl, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := hH
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hk
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ := hM
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have hWn : ∀ a : ℕ, a ≤ S + M * M → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have va : ∀ (xs : List ℕ) (k u : ℕ), k < ℓ → env.getD k 0 = u → u ≤ S + M * M →
      Sr2lnkrexG W S PB D ν (.v k) (env ++ xs) u 15 := fun xs k u hk h hu =>
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), h]) (hWn _ hu)
  have am : ∀ (xs : List ℕ) (kb ku ka B u A : ℕ), kb < ℓ → ku < ℓ → ka < ℓ →
      env.getD kb 0 = B → env.getD ku 0 = u → env.getD ka 0 = A → B ≤ S → u ≤ M → A ≤ M →
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.add (Sr2lnkrexE.v kb)
        (Sr2lnkrexE.mul (Sr2lnkrexE.v ku) (Sr2lnkrexE.v ka))) (env ++ xs) (B + u * A) 85 := by
    intro xs kb ku ka B u A hkb hku hka eb eu ea hB hu hA
    have huA : u * A ≤ M * M := Nat.mul_le_mul hu hA
    have hBA : ((B + u * A : ℕ) : ℤ) ≤ W :=
      le_trans (by exact_mod_cast (show B + u * A ≤ S + M * M by omega)) hW
    have mu := mul (va xs ku u hku eu (by omega)) (va xs ka A hka ea (by omega))
      (le_trans (by exact_mod_cast (show u * A ≤ B + u * A by omega)) hBA)
    exact (add (va xs kb B hkb eb (by omega)) mu hBA).mono (by omega)
  refine lets (tA := 85) (sr2lkrtaCtxL k1 k2 kz kx ky)
    [l₁, SFT + l₁ * g.NF, SFT + l₂ * g.NF, SOT + l₁ * g.NO, SOT + l₂ * g.NO, g.NF, g.NO, g.nK,
      g.FF, g.FO, numR, nP, SL, INV, z, x, y, PB'] env rfl ?_ ?_
  · intro i hi xs
    simp only [sr2lkrtaCtxL, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact (va xs k1 _ hk1 e1' (by omega)).mono (by omega)
    · exact am xs 3 k1 5 _ _ _ (by omega) hk1 (by omega) h3 e1' h5 m1 m15 m3
    · exact am xs 3 k2 5 _ _ _ (by omega) hk2 (by omega) h3 e2' h5 m1 m16 m3
    · exact am xs 4 k1 6 _ _ _ (by omega) hk1 (by omega) h4 e1' h6 m2 m15 m4
    · exact am xs 4 k2 6 _ _ _ (by omega) hk2 (by omega) h4 e2' h6 m2 m16 m4
    · exact (va xs 5 _ (by omega) h5 (by omega)).mono (by omega)
    · exact (va xs 6 _ (by omega) h6 (by omega)).mono (by omega)
    · exact (va xs 7 _ (by omega) h7 (by omega)).mono (by omega)
    · exact (va xs 8 _ (by omega) h8 (by omega)).mono (by omega)
    · exact (va xs 9 _ (by omega) h9 (by omega)).mono (by omega)
    · exact (va xs 10 _ (by omega) h10 (by omega)).mono (by omega)
    · exact (va xs 11 _ (by omega) h11 (by omega)).mono (by omega)
    · exact (va xs 12 _ (by omega) h12 (by omega)).mono (by omega)
    · exact (va xs 13 _ (by omega) h13 (by omega)).mono (by omega)
    · exact (va xs kz _ hk3 ez (by omega)).mono (by omega)
    · exact (va xs kx _ hk4 ex (by omega)).mono (by omega)
    · exact (va xs ky _ hk5 ey (by omega)).mono (by omega)
    · exact (va xs 1 _ (by omega) e1 (by omega)).mono (by omega)
  · exact sh hℓ hb

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

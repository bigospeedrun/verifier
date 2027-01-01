module

public import Submission.M109
public import Submission.M35
public import Submission.M39
public import Submission.M51
public import Submission.M55
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Light-RAM 3-Key Producer Base (`ModSrRuntime3KeyBase`)

1. **`srThreeKeyLeftBinMid` & `srThreeKeyLeftBinMid_eq_leftEntry`**:
   Functional suffix routing (`ThreeKeyProducer.route_leftMiddle`) collapses the `(bin, row, mid)`
   left entry to `(bin, mid)`.
2. **`srThreeKeyIncInst`, `srThreeKeyIncInst_split`, `srThreeKeyIncInst_rawProductAnswer`**:
   Encodes any `ThreeKeyProducer` over `M = ℤ × ℤ` as an `IncProdInst` (`t = 1, L = 2`,
   `d = ⟨nQueries, 1, 1, nBin, nMid, nRow⟩`, `us = [(nBin, nMid, nRow)]`) satisfying
   `IncPhiSplit`, and proves `incProdList` at `Q_POS[q] + {0, 1}` equals
   `rawProductAnswer P (qRead q) (qPool q)`.
3. **`srPackThreeKeyXBody` / `srPackThreeKeyX_ends`**:
   Zeroes `X_OUT[0 .. nBin * nMid * 2)` and accumulates `nDonors` enabled donor entries into
   `X_OUT` in `O(nBin * nMid + nDonors)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

local instance {Block Pool Slot J Bin FullRow Mid Read Phase M : Type*}
    [AddCommGroup M] [AddCommGroup Phase]
    (P : ThreeKeyProducer Block Pool Slot J Bin FullRow Mid Read Phase M)
    (b : Block) (j : J) : Decidable (P.enabled b j) := P.decEnabled (b, j)

/-- Left-array `X` entry accumulated over enabled donors `(b, j)` landing at `(bin, mid)`. -/
def srThreeKeyLeftBinMid {nB nP nS nJ nBin nRow nMid nR qPh : ℕ}
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (bin : Fin nBin) (mid : Fin nMid) : ℤ × ℤ :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
      P.enabled bj.1 bj.2 ∧ P.pointBin (bj.1, P.pool bj.2) = bin ∧ P.leftMiddle bj.1 bj.2 = mid),
    P.donorVal bj.1 bj.2


def srThreeKeyIncInst {nB nP nS nJ nBin nRow nMid nR qPh nQueries : ℕ}
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (rightW : Fin nR → Fin nJ → ZMod (qPh + 1) → ℤ)
    (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst where
  d := ⟨nQueries, 1, 1, nBin, nMid, nRow⟩
  us := [(nBin, nMid, nRow)]
  t := 1
  L := 2
  Bd := Bd
  f := PHI
  a := X_OUT
  b := Y_OUT
  c := Z_OUT
  Φ := (List.range (nBin * nMid * nRow)).map fun k =>
    let row := k % nRow
    let mid := (k / nRow) % nMid
    let bin := k / nRow / nMid
    if h : bin < nBin ∧ mid < nMid ∧ row < nRow then
      if P.route ⟨bin, h.1⟩ ⟨mid, h.2.1⟩ = some ⟨row, h.2.2⟩ then 1 else 0
    else 0
  X := (List.range (nBin * nMid * 2)).map fun k =>
    let e := k % 2
    let mid := (k / 2) % nMid
    let bin := k / 2 / nMid
    if h : bin < nBin ∧ mid < nMid then
      let val := srThreeKeyLeftBinMid P ⟨bin, h.1⟩ ⟨mid, h.2⟩
      if e = 0 then val.1 else val.2
    else 0
  Y := (List.range (nQueries * nMid * 2)).map fun k =>
    let e := k % 2
    let mid := (k / 2) % nMid
    let q := k / 2 / nMid
    if h : q < nQueries ∧ mid < nMid ∧ e = 0 then
      let r := qRead ⟨q, h.1⟩; let a := qPool ⟨q, h.1⟩
      let pR := (P.readBlock r, a)
      match P.decode (P.pointBin pR) ⟨mid, h.2.1⟩ with
      | some j => rightW r j (P.pointPhase pR)
      | none => 0
    else 0



/-! ## 2. Left-Array `X` Packer (`srPackThreeKeyXBody`) -/








/-! ## 3. `RAW_OUT` Extractor (`srExtractRawOutBody`) -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows `ThreeKeyProducer` Constructor & Light-RAM Sub-Procedures (`ModSrRuntimeProducerSub`)

1. **Pure-Math `ThreeKeyProducer` Constructor (`srPoolSlot`, `srEnabledDonors`,
   `srBuildThreeKeyProducer`)**: proves `pool_slot_inj`, `decode_leftMiddle`, `route_leftMiddle`.
2. **Light-RAM Sub-Procedures**: `srCopyArrBody`, `srFillIdBody`, `srFillQReadPoolBody`,
   `srBuildSlotBody`, and `srBuildDonorsDecodeBody` with verified `Ends` specifications.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Pure-Math `ThreeKeyProducer` Construction from `SrListInst` + Pool Layout -/

/-- Number of indices `j' < k` assigned to pool `a`. -/
def srPoolPrefCnt {nJ nP : ℕ} (pool : Fin nJ → Fin nP) (k : ℕ) (a : Fin nP) : ℕ :=
  (Finset.univ.filter fun j : Fin nJ => j.val < k ∧ pool j = a).card

lemma srPoolPrefCnt_zero {nJ nP : ℕ} (pool : Fin nJ → Fin nP) (a : Fin nP) :
    srPoolPrefCnt pool 0 a = 0 := by simp [srPoolPrefCnt]

lemma srPoolPrefCnt_succ {nJ nP : ℕ} (pool : Fin nJ → Fin nP) {idx : ℕ} (hj : idx < nJ) (a : Fin nP) :
    srPoolPrefCnt pool (idx + 1) a =
      srPoolPrefCnt pool idx a + if pool ⟨idx, hj⟩ = a then 1 else 0 := by
  unfold srPoolPrefCnt
  let jK : Fin nJ := ⟨idx, hj⟩
  by_cases ha : pool jK = a
  · have hfilt : Finset.univ.filter (fun j : Fin nJ => j.val < idx + 1 ∧ pool j = a) =
        insert jK (Finset.univ.filter fun j : Fin nJ => j.val < idx ∧ pool j = a) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jK]
      constructor
      · rintro ⟨hlt, hp⟩
        exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h => Or.inr ⟨h, hp⟩) (fun h => Or.inl (Fin.ext h))
      · rintro (rfl | ⟨hlt, hp⟩)
        · exact ⟨Nat.lt_succ_self idx, ha⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    rw [hfilt, Finset.card_insert_of_notMem (by simp [jK])]; simp only [jK] at ha; simp only [ha, ↓reduceIte]
  · have hfilt : Finset.univ.filter (fun j : Fin nJ => j.val < idx + 1 ∧ pool j = a) =
        Finset.univ.filter fun j : Fin nJ => j.val < idx ∧ pool j = a := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hlt, hp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h => ⟨h, hp⟩)
          (fun h => absurd (by have : j = jK := Fin.ext h; subst this; exact hp) ha),
        fun ⟨hlt, hp⟩ => ⟨Nat.lt_succ_of_lt hlt, hp⟩⟩
    rw [hfilt]; simp only [jK] at ha; simp only [ha, ↓reduceIte, add_zero]

lemma srPoolPrefCnt_lt_card {nJ nP : ℕ} (pool : Fin nJ → Fin nP) (j : Fin nJ) :
    srPoolPrefCnt pool j.val (pool j) < (Finset.univ.filter fun j' : Fin nJ => pool j' = pool j).card := by
  unfold srPoolPrefCnt
  refine Finset.card_lt_card ⟨fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2,
    fun hsub => ?_⟩
  have hj := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  simp only [Finset.mem_filter] at hj; exact lt_irrefl _ hj.2.1

/-- Slot index of `j` within its pool `pool j` (assuming pool size `≤ nS`). -/
def srPoolSlot {nJ nP nS : ℕ} (pool : Fin nJ → Fin nP)
    (hcap : ∀ a : Fin nP, (Finset.univ.filter fun j : Fin nJ => pool j = a).card ≤ nS)
    (j : Fin nJ) : Fin nS :=
  ⟨srPoolPrefCnt pool j.val (pool j), lt_of_lt_of_le (srPoolPrefCnt_lt_card pool j) (hcap (pool j))⟩

/-- Injectivity of `j ↦ (pool j, srPoolSlot pool hcap j)`. -/
theorem srPoolSlot_inj {nJ nP nS : ℕ} (pool : Fin nJ → Fin nP)
    (hcap : ∀ a : Fin nP, (Finset.univ.filter fun j : Fin nJ => pool j = a).card ≤ nS) :
    Function.Injective (fun j : Fin nJ => (pool j, srPoolSlot pool hcap j)) := by
  intro j₁ j₂ heq
  have hp : pool j₁ = pool j₂ := congrArg Prod.fst heq
  have hs : srPoolPrefCnt pool j₁.val (pool j₁) = srPoolPrefCnt pool j₂.val (pool j₁) := by
    have := congrArg (fun p => p.2.val) heq; dsimp only [srPoolSlot] at this; rwa [← hp] at this
  have hstrict : ∀ a b : Fin nJ, pool a = pool j₁ → a.val < b.val →
      srPoolPrefCnt pool a.val (pool j₁) < srPoolPrefCnt pool b.val (pool j₁) := by
    intro a b ha hab; unfold srPoolPrefCnt
    refine Finset.card_lt_card ⟨fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact ⟨lt_trans hx.1 hab, hx.2⟩,
      fun hsub => ?_⟩
    have ha_mem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, ha⟩)
    simp only [Finset.mem_filter] at ha_mem; exact lt_irrefl _ ha_mem.2.1
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ne_of_lt (hstrict j₁ j₂ rfl hlt) hs
  · exact ne_of_gt (hstrict j₂ j₁ hp.symm hgt) hs

/-- Lexicographic list of enabled `(b, j)` donors (`inst.L b j ≠ ∅`) up to flat index `m ≤ nB * nJ`. -/
def srEnabledDonorsPref {nB numI nJ w : ℕ} (inst : SrListInst nB numI nJ w) (m : ℕ) :
    List (Fin nB × Fin nJ) :=
  (List.range m).filterMap fun idx =>
    if h : idx / nJ < nB ∧ idx % nJ < nJ then
      if (inst.L ⟨idx / nJ, h.1⟩ ⟨idx % nJ, h.2⟩).Nonempty then some (⟨idx / nJ, h.1⟩, ⟨idx % nJ, h.2⟩) else none
    else none

/-- Full deduplicated list of enabled `(b, j)` donors of `inst`. -/
def srEnabledDonors {nB numI nJ w : ℕ} (inst : SrListInst nB numI nJ w) :
    List (Fin nB × Fin nJ) :=
  srEnabledDonorsPref inst (nB * nJ)

lemma srEnabledDonorsPref_succ {nB numI nJ w : ℕ} (inst : SrListInst nB numI nJ w)
    {b : Fin nB} {j : Fin nJ} :
    srEnabledDonorsPref inst (b.val * nJ + j.val + 1) =
      srEnabledDonorsPref inst (b.val * nJ + j.val) ++
        if (inst.L b j).Nonempty then [(b, j)] else [] := by
  have hmod : (b.val * nJ + j.val) % nJ = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hdiv : (b.val * nJ + j.val) / nJ = b.val := by rw [mul_comm, Nat.mul_add_div (by omega : 0 < nJ), Nat.div_eq_of_lt j.isLt, add_zero]
  unfold srEnabledDonorsPref
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hcond : (b.val * nJ + j.val) / nJ < nB ∧ (b.val * nJ + j.val) % nJ < nJ :=
    ⟨by rw [hdiv]; exact b.isLt, by rw [hmod]; exact j.isLt⟩
  have hb' : (⟨(b.val * nJ + j.val) / nJ, hcond.1⟩ : Fin nB) = b := Fin.ext hdiv
  have hj' : (⟨(b.val * nJ + j.val) % nJ, hcond.2⟩ : Fin nJ) = j := Fin.ext hmod
  split_ifs with h1 h2
  · congr 1; simp only [List.cons.injEq, and_true]; exact Prod.ext hb' hj'
  · rw [hb', hj'] at h1; exact absurd h1 h2
  · rw [hb', hj'] at h1; exact absurd (by assumption) h1
  · simp


lemma srEnabledDonors_mem_iff {nB numI nJ w : ℕ} (inst : SrListInst nB numI nJ w)
    (bj : Fin nB × Fin nJ) :
    bj ∈ srEnabledDonors inst ↔ (inst.L bj.1 bj.2).Nonempty := by
  unfold srEnabledDonors srEnabledDonorsPref
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨idx, _, h⟩
    split_ifs at h with h1 h2
    have hEq := Option.some.inj h; subst hEq; exact h2
  · intro hne
    have hidx : bj.1.val * nJ + bj.2.val < nB * nJ := by
      have := Nat.mul_le_mul_right nJ bj.1.isLt; rw [Nat.succ_mul] at this; have := bj.2.isLt; omega
    have hmod : (bj.1.val * nJ + bj.2.val) % nJ = bj.2.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bj.2.isLt]
    have hdiv : (bj.1.val * nJ + bj.2.val) / nJ = bj.1.val := by rw [mul_comm, Nat.mul_add_div (by omega : 0 < nJ), Nat.div_eq_of_lt bj.2.isLt, add_zero]
    refine ⟨bj.1.val * nJ + bj.2.val, List.mem_range.mpr hidx, ?_⟩
    have hcond : (bj.1.val * nJ + bj.2.val) / nJ < nB ∧ (bj.1.val * nJ + bj.2.val) % nJ < nJ :=
      ⟨by rw [hdiv]; exact bj.1.isLt, by rw [hmod]; exact bj.2.isLt⟩
    have hb' : (⟨(bj.1.val * nJ + bj.2.val) / nJ, hcond.1⟩ : Fin nB) = bj.1 := Fin.ext hdiv
    have hj' : (⟨(bj.1.val * nJ + bj.2.val) % nJ, hcond.2⟩ : Fin nJ) = bj.2 := Fin.ext hmod
    split_ifs with h1
    · exact congrArg some (Prod.ext hb' hj')
    · rw [hb', hj'] at h1; exact absurd hne h1

/-- Functional collision-free layout condition on enabled donors of `inst`:
two enabled donors landing in the same `(bin, mid)` have the same `j` and `fullRow`. -/
def SrLayoutSound {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointRow : Fin nB × Fin nP → Fin nRow)
    (leftMid : Fin nB → Fin nJ → Fin nMid) : Prop :=
  ∀ (b₁ b₂ : Fin nB) (j₁ j₂ : Fin nJ),
    (inst.L b₁ j₁).Nonempty → (inst.L b₂ j₂).Nonempty →
    pointBin (b₁, pool j₁) = pointBin (b₂, pool j₂) →
    leftMid b₁ j₁ = leftMid b₂ j₂ →
    j₁ = j₂ ∧ pointRow (b₁, pool j₁) = pointRow (b₂, pool j₂)

/-- Row-independent decoder `decode : Fin nBin → Fin nMid → Option (Fin nJ)`. -/
def srDecodeFn {nB numI nJ w nP nBin nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (leftMid : Fin nB → Fin nJ → Fin nMid)
    (bin : Fin nBin) (mid : Fin nMid) : Option (Fin nJ) :=
  ((srEnabledDonors inst).find? fun bj => pointBin (bj.1, pool bj.2) = bin ∧ leftMid bj.1 bj.2 = mid).map Prod.snd

/-- Functional suffix router `route : Fin nBin → Fin nMid → Option (Fin nRow)`. -/
def srRouteFn {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointRow : Fin nB × Fin nP → Fin nRow)
    (leftMid : Fin nB → Fin nJ → Fin nMid)
    (bin : Fin nBin) (mid : Fin nMid) : Option (Fin nRow) :=
  ((srEnabledDonors inst).find? fun bj => pointBin (bj.1, pool bj.2) = bin ∧ leftMid bj.1 bj.2 = mid).map
    fun bj => pointRow (bj.1, pool bj.2)

/-- **Constructed `ThreeKeyProducer`** from `SrListInst`, `pool`, `pointBin`, `pointRow`,
`pointPhase`, `leftMid`, `readBlock`, and `rightW`. -/
def srBuildThreeKeyProducer {nB numI nJ w nP nS nBin nRow nMid nR qPh : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (hcap : ∀ a : Fin nP, (Finset.univ.filter fun j : Fin nJ => pool j = a).card ≤ nS)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (qPh + 1)) (leftMid : Fin nB → Fin nJ → Fin nMid)
    (hsound : SrLayoutSound inst pool pointBin pointRow leftMid)
    (readBlock : Fin nR → Fin nB) (rightW : Fin nR → Fin nJ → ZMod (qPh + 1) → ℤ) :
    ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ) where
  pool := pool
  slot := srPoolSlot pool hcap
  pool_slot_inj := srPoolSlot_inj pool hcap
  pointBin := pointBin
  pointFullRow := pointRow
  pointPhase := pointPhase
  enabled b j := (inst.L b j).Nonempty
  decEnabled bj := inferInstanceAs (Decidable (inst.L bj.1 bj.2).Nonempty)
  leftMiddle := leftMid
  decode := srDecodeFn inst pool pointBin leftMid
  route := srRouteFn inst pool pointBin pointRow leftMid
  decode_leftMiddle b j hne := by
    unfold srDecodeFn
    have hmem : (b, j) ∈ srEnabledDonors inst := (srEnabledDonors_mem_iff inst (b, j)).mpr hne
    have hex : ∃ bj ∈ srEnabledDonors inst, decide (pointBin (bj.1, pool bj.2) = pointBin (b, pool j) ∧
        leftMid bj.1 bj.2 = leftMid b j) = true := ⟨(b, j), hmem, by simp⟩
    obtain ⟨bj₀, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hbj₀_mem := List.mem_of_find?_eq_some hfind
    have hbj₀_pred := List.find?_some hfind; simp only [decide_eq_true_eq] at hbj₀_pred
    have hne₀ := (srEnabledDonors_mem_iff inst bj₀).mp hbj₀_mem
    have hEq := (hsound bj₀.1 b bj₀.2 j hne₀ hne hbj₀_pred.1 hbj₀_pred.2).1
    rw [hfind]; exact congrArg some hEq
  route_leftMiddle b j hne := by
    unfold srRouteFn
    have hmem : (b, j) ∈ srEnabledDonors inst := (srEnabledDonors_mem_iff inst (b, j)).mpr hne
    have hex : ∃ bj ∈ srEnabledDonors inst, decide (pointBin (bj.1, pool bj.2) = pointBin (b, pool j) ∧
        leftMid bj.1 bj.2 = leftMid b j) = true := ⟨(b, j), hmem, by simp⟩
    obtain ⟨bj₀, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hbj₀_mem := List.mem_of_find?_eq_some hfind
    have hbj₀_pred := List.find?_some hfind; simp only [decide_eq_true_eq] at hbj₀_pred
    have hne₀ := (srEnabledDonors_mem_iff inst bj₀).mp hbj₀_mem
    have hEq := (hsound bj₀.1 b bj₀.2 j hne₀ hne hbj₀_pred.1 hbj₀_pred.2).2
    rw [hfind]; exact congrArg some hEq
  readBlock := readBlock
  donorVal _ j := (1, (j.val : ℤ))
  rightScale r j ph cs := (rightW r j ph * cs.1, rightW r j ph * cs.2)
  rightScale_zero r j ph := by ext <;> simp
  rightScale_add r j ph x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-! ## 2. Light-RAM Sub-Procedures for Building All `ThreeKeyProducer` Tables -/

/-- Fill `Q_READ[r * nP + a] := r` and `Q_POOL[r * nP + a] := a` for `r < nR, a < nP`. -/
def srFillQReadPoolBody : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0)
    (.set 5 (k 0) ;;
     .while (v 5 <' v 1)
       (.set 6 (v 4 *' v 1 +' v 5) ;;
        .store (v 2 +' v 6) (v 4) ;;
        .store (v 3 +' v 6) (v 5) ;;
        .set 5 (v 5 +' k 1)) ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 0 *' v 1)

def srFillQReadPoolSteps (nR nP : ℕ) : ℕ := 38 * (nR * nP) + 25 * nR + 30

/-- Build `SLOT[j] := srPoolSlot pool j` from `POOL[0..nJ)` using scratch `POOL_CNT[0..nP)`. -/
def srBuildSlotBody : Stmt :=
  .set 5 (k 0) ;;
  .while (v 5 <' v 0) (.store (v 3 +' v 5) (k 0) ;; .set 5 (v 5 +' k 1)) ;;
  .set 5 (k 0) ;;
  .while (v 5 <' v 1)
    (.set 6 (M (v 2 +' v 5)) ;; .set 7 (M (v 3 +' v 6)) ;;
     .store (v 4 +' v 5) (v 7) ;; .store (v 3 +' v 6) (v 7 +' k 1) ;; .set 5 (v 5 +' k 1)) ;;
  .set 0 (v 1)

def srBuildSlotSteps (nP nJ : ℕ) : ℕ := 22 * nP + 46 * nJ + 35

/-- Build `DECODE[0..nBin * nMid)` and `DONORS[0..4 * nDonors)` from `SrListCsr.L_OFF`, `POOL`,
`POINT_BIN`, and `LEFT_MID`, returning `nDonors` in `v 0`. -/
def srBuildDonorsDecodeBody : Stmt :=
  .set 11 (v 3 *' v 4) ;; .set 12 (k 0) ;;
  .while (v 12 <' v 11) (.store (v 10 +' v 12) (k 0 -' k 1) ;; .set 12 (v 12 +' k 1)) ;;
  .set 13 (k 0) ;; .set 12 (k 0) ;;
  .while (v 12 <' v 0)
    (.set 14 (k 0) ;;
     .while (v 14 <' v 1)
       (.set 15 (v 12 *' v 1 +' v 14) ;;
        .ite (M (v 5 +' v 15) <' M (v 5 +' v 15 +' k 1))
          (.set 16 (v 9 +' k 4 *' v 13) ;;
           .store (v 16) (v 12) ;; .store (v 16 +' k 1) (v 14) ;;
           .store (v 16 +' k 2) (k 1) ;; .store (v 16 +' k 3) (v 14) ;;
           .set 13 (v 13 +' k 1) ;; .set 17 (M (v 6 +' v 14)) ;;
           .set 18 (M (v 7 +' v 12 *' v 2 +' v 17)) ;; .set 19 (M (v 8 +' v 15)) ;;
           .store (v 10 +' v 18 *' v 4 +' v 19) (v 14))
          .skip ;;
        .set 14 (v 14 +' k 1)) ;;
     .set 12 (v 12 +' k 1)) ;;
  .set 0 (v 13)

def srBuildDonorsDecodeSteps (nBin nMid nB nJ : ℕ) : ℕ :=
  28 * (nBin * nMid) + 120 * (nB * nJ) + 25 * nB + 50

set_option maxHeartbeats 600000 in
lemma srFillQReadPool_ends {lim : Limits} {Prog : Program} {dp nR nP Q_READ Q_POOL : ℕ} {μ : ℕ → ℤ}
    (hsp_qr : Q_READ + nR * nP ≤ lim.space) (hsp_qp : Q_POOL + nR * nP ≤ lim.space)
    (hnR_w : (nR : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : ∀ a, (Q_READ ≤ a ∧ a < Q_READ + nR * nP) → ¬ (Q_POOL ≤ a ∧ a < Q_POOL + nR * nP)) :
    Ends lim Prog dp srFillQReadPoolBody ⟨frame [(nR : ℤ), nP, Q_READ, Q_POOL], μ⟩
      (srFillQReadPoolSteps nR nP) fun σ =>
      σ.loc 0 = ((nR * nP : ℕ) : ℤ) ∧
      (∀ (r : Fin nR) (a : Fin nP),
        σ.mem (Q_READ + (r.val * nP + a.val)) = (r.val : ℤ) ∧
        σ.mem (Q_POOL + (r.val * nP + a.val)) = (a.val : ℤ)) ∧
      (∀ x, (x < Q_READ ∨ Q_READ + nR * nP ≤ x) → (x < Q_POOL ∨ Q_POOL + nR * nP ≤ x) → σ.mem x = μ x) := by
  unfold srFillQReadPoolBody srFillQReadPoolSteps
  let initL : List ℤ := [(nR : ℤ), nP, Q_READ, Q_POOL]
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (r : ℕ) (σ : State) : Prop :=
    r ≤ nR ∧ (∀ idx < 4, σ.loc idx = frame initL idx) ∧ σ.loc 4 = (r : ℤ) ∧
    (∀ (rF : Fin nR) (aF : Fin nP), rF.val < r →
      σ.mem (Q_READ + (rF.val * nP + aF.val)) = (rF.val : ℤ) ∧
      σ.mem (Q_POOL + (rF.val * nP + aF.val)) = (aF.val : ℤ)) ∧
    (∀ x, (x < Q_READ ∨ Q_READ + nR * nP ≤ x) → (x < Q_POOL ∨ Q_POOL + nR * nP ≤ x) → σ.mem x = μ x)
  refine sr_next (nR * (38 * nP + 22) + 8)
    ((Ends.while (Q := I nR) I nR (fun _ => 38 * nP + 18) ?_ ?_ ?_).mono (by
        have hcc : (v 4 <' v 0).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have h1 : nR * (3 + 1 + (38 * nP + 18)) = nR * (38 * nP + 22) := by ring
        rw [h1]; omega) (fun _ h => h))
    (by have h1 : nR * (38 * nP + 22) = 38 * (nR * nP) + 22 * nR := (by ring); simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun idx hidx => by simp [initL, Function.update_of_ne (by omega : idx ≠ 4)], by simp, fun _ _ hr => by omega, fun _ _ _ => rfl⟩
  · intro r ⟨locr, μr⟩ hr ⟨_, hloc, h4, hdone, hpres⟩; dsimp only at hloc h4 hdone hpres
    have h0r : locr 0 = (nR : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1r : locr 1 = (nP : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    have h2r : locr 2 = (Q_READ : ℤ) := by simpa [initL, frame] using hloc 2 (by omega)
    have h3r : locr 3 = (Q_POOL : ℤ) := by simpa [initL, frame] using hloc 3 (by omega)
    have hrP_le : r * nP + nP ≤ nR * nP := by have := Nat.mul_le_mul_right nP hr; rw [Nat.succ_mul] at this; exact this
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4, h0r]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    let J (a : ℕ) (σ : State) : Prop :=
      a ≤ nP ∧ (∀ idx < 5, σ.loc idx = locr idx) ∧ σ.loc 5 = (a : ℤ) ∧
      (∀ aF : Fin nP, aF.val < a →
        σ.mem (Q_READ + (r * nP + aF.val)) = (r : ℤ) ∧ σ.mem (Q_POOL + (r * nP + aF.val)) = (aF.val : ℤ)) ∧
      (∀ x, (x < Q_READ + r * nP ∨ Q_READ + r * nP + a ≤ x) →
            (x < Q_POOL + r * nP ∨ Q_POOL + r * nP + a ≤ x) → σ.mem x = μr x)
    refine sr_next (36 * nP + 6) ((Ends.while (Q := J nP) J nP (fun _ => 32) ?_ ?_ ?_).mono (by
        have hcc : (v 5 <' v 1).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun idx hidx => by simp [Function.update_of_ne (by omega : idx ≠ 5)], by simp, fun _ ha => by omega, fun _ _ _ => rfl⟩
    · intro a ⟨loca, μa⟩ ha ⟨_, hloca, h5, hadone, hapres⟩; dsimp only at hloca h5 hadone hapres
      have h1a : loca 1 = (nP : ℤ) := (hloca 1 (by omega)).trans h1r
      have h2a : loca 2 = (Q_READ : ℤ) := (hloca 2 (by omega)).trans h2r
      have h3a : loca 3 = (Q_POOL : ℤ) := (hloca 3 (by omega)).trans h3r
      have h4a : loca 4 = (r : ℤ) := (hloca 4 (by omega)).trans h4
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, h1a]; omega, ?_⟩
      refine sr_setThen ((r * nP + a : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h4a) (sr_gv_var h1a) (by omega)) (sr_gv_var h5) (by omega)) (by light_time)
      set l1 := Function.update loca 6 ((r * nP + a : ℕ) : ℤ)
      refine sr_storeThen (Q_READ + (r * nP + a)) (r : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var (show l1 2 = (Q_READ : ℤ) by simp [l1, h2a]))
          (sr_gv_var (show l1 6 = ((r * nP + a : ℕ) : ℤ) by simp [l1])) (by omega),
         sr_gv_var (show l1 4 = (r : ℤ) by simp [l1, h4a]), by omega⟩ (by light_time)
      refine sr_storeThen (Q_POOL + (r * nP + a)) (a : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var (show l1 3 = (Q_POOL : ℤ) by simp [l1, h3a]))
          (sr_gv_var (show l1 6 = ((r * nP + a : ℕ) : ℤ) by simp [l1])) (by omega),
         sr_gv_var (show l1 5 = (a : ℤ) by simp [l1, h5]), by omega⟩ (by light_time)
      refine sr_set ((a + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (show l1 5 = (a : ℤ) by simp [l1, h5])) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
      refine ⟨ha, fun idx hidx => by simp [l1, Function.update_of_ne (by omega : idx ≠ 5), Function.update_of_ne (by omega : idx ≠ 6), hloca idx hidx],
        by simp, fun aF haF => by
          dsimp only; by_cases haeq : aF.val = a
          · rw [haeq]; refine ⟨?_, Function.update_self _ _ _⟩
            rw [Function.update_of_ne (fun h => hdisj (Q_READ + (r * nP + a)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩), Function.update_self]
          · rw [Function.update_of_ne (fun h => hdisj (Q_READ + (r * nP + aF.val)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (fun h => hdisj (Q_READ + (r * nP + a)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)]
            exact hadone aF (by omega),
        fun x hx1 hx2 => by dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hapres x (by omega) (by omega)⟩
    · intro ⟨locf, μf⟩ hJ; have ⟨_, hlocf, h5, _, _⟩ := hJ; dsimp only at hlocf h5
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, (hlocf 1 (by omega)).trans h1r]; omega, hJ⟩
    · rintro ⟨locJ, μJ⟩ ⟨_, hlocJ, _, hJdone, hJpres⟩; dsimp only at hlocJ hJdone hJpres
      refine sr_set ((r + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocJ 4 (by omega)).trans h4)) (sr_gv_const (c := 1) (by omega)) (by omega))
        (by simp only [Expr.cost]; omega)
      refine ⟨hr, fun idx hidx => by dsimp only; rw [Function.update_of_ne (by omega : idx ≠ 4), hlocJ idx (by omega), hloc idx hidx],
        by simp, fun rF aF hrF => by
          dsimp only; by_cases hreq : rF.val = r
          · rw [hreq]; exact hJdone aF aF.isLt
          · have hlt : rF.val * nP + aF.val < r * nP := by
              have := Nat.mul_le_mul_right nP (by omega : rF.val + 1 ≤ r); rw [Nat.succ_mul] at this; have := aF.isLt; omega
            have hne1 : Q_READ + (rF.val * nP + aF.val) < Q_POOL + r * nP ∨ Q_POOL + r * nP + nP ≤ Q_READ + (rF.val * nP + aF.val) := by
              by_contra h; exact hdisj (Q_READ + (rF.val * nP + aF.val)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hne2 : Q_POOL + (rF.val * nP + aF.val) < Q_READ + r * nP ∨ Q_READ + r * nP + nP ≤ Q_POOL + (rF.val * nP + aF.val) := by
              by_contra h; exact hdisj (Q_POOL + (rF.val * nP + aF.val)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            rw [hJpres _ (Or.inl (by omega)) hne1, hJpres _ hne2 (Or.inl (by omega))]; exact hdone rF aF (by omega),
        fun x hx1 hx2 => by dsimp only; rw [hJpres x (by omega) (by omega)]; exact hpres x hx1 hx2⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, h4, _, _⟩ := hI; dsimp only at hloc h4
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4, show locf 0 = (nR : ℤ) by simpa [initL, frame] using hloc 0 (by omega)]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, hloc, _, hdone, hpres⟩; dsimp only at hloc hdone hpres
    have h0f : locf 0 = (nR : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1f : locf 1 = (nP : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    refine sr_set ((nR * nP : ℕ) : ℤ) ⟨by simp, fun r a => hdone r a r.isLt, hpres⟩
      (sr_gv_mulN (sr_gv_var h0f) (sr_gv_var h1f) (by omega))
      (by have h1 : nR * (38 * nP + 22) = 38 * (nR * nP) + 22 * nR := (by ring); simp only [Expr.cost]; omega)

set_option maxHeartbeats 600000 in
lemma srBuildSlot_ends {lim : Limits} {Prog : Program} {dp nP nS nJ POOL POOL_CNT SLOT : ℕ}
    (pool : Fin nJ → Fin nP)
    (hcap : ∀ a : Fin nP, (Finset.univ.filter fun j : Fin nJ => pool j = a).card ≤ nS) {μ : ℕ → ℤ}
    (hPOOL : ∀ j : Fin nJ, μ (POOL + j.val) = ((pool j).val : ℤ))
    (hsp_p : POOL + nJ ≤ lim.space) (hsp_c : POOL_CNT + nP ≤ lim.space) (hsp_s : SLOT + nJ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : ∀ a,
      let rP := POOL ≤ a ∧ a < POOL + nJ; let wC := POOL_CNT ≤ a ∧ a < POOL_CNT + nP; let wS := SLOT ≤ a ∧ a < SLOT + nJ
      ¬ (rP ∧ (wC ∨ wS)) ∧ ¬ (wC ∧ wS)) :
    Ends lim Prog dp srBuildSlotBody ⟨frame [(nP : ℤ), nJ, POOL, POOL_CNT, SLOT], μ⟩
      (srBuildSlotSteps nP nJ) fun σ =>
      σ.loc 0 = (nJ : ℤ) ∧
      (∀ j : Fin nJ, σ.mem (SLOT + j.val) = ((srPoolSlot pool hcap j).val : ℤ)) ∧
      (∀ x, (x < POOL_CNT ∨ POOL_CNT + nP ≤ x) → (x < SLOT ∨ SLOT + nJ ≤ x) → σ.mem x = μ x) := by
  unfold srBuildSlotBody srBuildSlotSteps
  let initL : List ℤ := [(nP : ℤ), nJ, POOL, POOL_CNT, SLOT]
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I1 (a : ℕ) (σ : State) : Prop :=
    a ≤ nP ∧ (∀ r < 5, σ.loc r = frame initL r) ∧ σ.loc 5 = (a : ℤ) ∧
    (∀ b < a, σ.mem (POOL_CNT + b) = 0) ∧ (∀ x, x < POOL_CNT ∨ POOL_CNT + a ≤ x → σ.mem x = μ x)
  refine sr_next (nP * 18 + 6) ((Ends.while (Q := I1 nP) I1 nP (fun _ => 14) ?_ ?_ ?_).mono (by
      have hcc : (v 5 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by light_time) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [initL, Function.update_of_ne (by omega : r ≠ 5)], by simp, fun _ h => by omega, fun _ _ => rfl⟩
  · intro a ⟨loca, μa⟩ ha ⟨_, hloc, h5, hzero, hpres⟩; dsimp only at hloc h5 hzero hpres
    have h0a : loca 0 = (nP : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h3a : loca 3 = (POOL_CNT : ℤ) := by simpa [initL, frame] using hloc 3 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, h0a]; omega, ?_⟩
    refine sr_storeThen (POOL_CNT + a) 0 ?_ ⟨sr_gv_addN (sr_gv_var h3a) (sr_gv_var h5) (by omega), sr_gv_const (c := 0) (by omega), by omega⟩ (by light_time)
    refine sr_set ((a + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h5) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    refine ⟨ha, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 5), hloc r hr], by simp,
      fun b hb => by dsimp only; by_cases hba : b = a
                     · subst hba; simp
                     · rw [Function.update_of_ne (by omega)]; exact hzero b (by omega),
      fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres x (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, h5, _, _⟩ := hI; dsimp only at hloc h5
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, show locf 0 = (nP : ℤ) by simpa [initL, frame] using hloc 0 (by omega)]; omega, hI⟩
  · rintro ⟨loc1, μ1⟩ ⟨_, hloc1, _, hzero1, hpres1⟩; dsimp only at hloc1 hzero1 hpres1
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
    let I2 (idx : ℕ) (σ : State) : Prop :=
      idx ≤ nJ ∧ (∀ r < 5, σ.loc r = frame initL r) ∧ σ.loc 5 = (idx : ℤ) ∧
      (∀ a : Fin nP, σ.mem (POOL_CNT + a.val) = (srPoolPrefCnt pool idx a : ℤ)) ∧
      (∀ j : Fin nJ, j.val < idx → σ.mem (SLOT + j.val) = ((srPoolSlot pool hcap j).val : ℤ)) ∧
      (∀ x, (x < POOL_CNT ∨ POOL_CNT + nP ≤ x) → (x < SLOT ∨ SLOT + nJ ≤ x) → σ.mem x = μ x)
    refine sr_next (nJ * 40 + 6) ((Ends.while (Q := I2 nJ) I2 nJ (fun _ => 36) ?_ ?_ ?_).mono (by
        have hcc : (v 5 <' v 1).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 5), hloc1 r hr], by simp,
        fun a => by rw [srPoolPrefCnt_zero]; exact hzero1 a.val a.isLt, fun _ h => by omega, fun x hx _ => hpres1 x hx⟩
    · intro idx ⟨loci, μi⟩ hi ⟨_, hloc, h5, hcnt, hslot, hpres⟩; dsimp only at hloc h5 hcnt hslot hpres
      have h1i : loci 1 = (nJ : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
      have h2i : loci 2 = (POOL : ℤ) := by simpa [initL, frame] using hloc 2 (by omega)
      have h3i : loci 3 = (POOL_CNT : ℤ) := by simpa [initL, frame] using hloc 3 (by omega)
      have h4i : loci 4 = (SLOT : ℤ) := by simpa [initL, frame] using hloc 4 (by omega)
      let jF : Fin nJ := ⟨idx, hi⟩; set aF := pool jF; set sVal := srPoolPrefCnt pool idx aF
      have ha_lt : aF.val < nP := aF.isLt
      have hs_le : sVal + 1 ≤ nJ := by
        have h1 : srPoolPrefCnt pool (idx + 1) aF ≤ nJ := by unfold srPoolPrefCnt; exact le_trans (Finset.card_le_univ _) (by simp)
        rw [srPoolPrefCnt_succ pool hi aF] at h1; simpa [jF, aF, sVal] using h1
      have hmP : μi (POOL + idx) = (aF.val : ℤ) := by
        rw [hpres _ (by by_contra h; exact (hdisj (POOL + idx)).1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
          (by by_contra h; exact (hdisj (POOL + idx)).1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]; exact hPOOL jF
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, h1i]; omega, ?_⟩
      refine sr_setThen (aF.val : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var h2i) (sr_gv_var h5) (by omega)) (by omega) hmP) (by light_time)
      set l1 := Function.update loci 6 (aF.val : ℤ)
      refine sr_setThen (sVal : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var (show l1 3 = (POOL_CNT : ℤ) by simp [l1, h3i]))
        (sr_gv_var (show l1 6 = (aF.val : ℤ) by simp [l1])) (by omega)) (by omega) (hcnt aF)) (by light_time)
      set l2 := Function.update l1 7 (sVal : ℤ)
      refine sr_storeThen (SLOT + idx) (sVal : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var (show l2 4 = (SLOT : ℤ) by simp [l2, l1, h4i])) (sr_gv_var (show l2 5 = (idx : ℤ) by simp [l2, l1, h5])) (by omega),
         sr_gv_var (show l2 7 = (sVal : ℤ) by simp [l2]), by omega⟩ (by light_time)
      refine sr_storeThen (POOL_CNT + aF.val) ((sVal + 1 : ℕ) : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var (show l2 3 = (POOL_CNT : ℤ) by simp [l2, l1, h3i])) (sr_gv_var (show l2 6 = (aF.val : ℤ) by simp [l2, l1])) (by omega),
         sr_gv_addN (sr_gv_var (show l2 7 = (sVal : ℤ) by simp [l2])) (sr_gv_const (c := 1) (by omega)) (by omega), by omega⟩ (by light_time)
      refine sr_set ((idx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (show l2 5 = (idx : ℤ) by simp [l2, l1, h5])) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
      refine ⟨hi, fun r hr => by simp [l2, l1, Function.update_of_ne (by omega : r ≠ 5), Function.update_of_ne (by omega : r ≠ 7),
          Function.update_of_ne (by omega : r ≠ 6), hloc r hr], by simp,
        fun a => by
          dsimp only; rw [srPoolPrefCnt_succ pool hi a]
          by_cases haeq : a = aF
          · subst haeq; rw [Function.update_self]; simp [jF, aF, sVal]
          · have hane : a.val ≠ aF.val := fun h => haeq (Fin.ext h)
            have hne_pa : pool ⟨idx, hi⟩ ≠ a := fun h => haeq h.symm
            rw [Function.update_of_ne (by omega), Function.update_of_ne (fun h => (hdisj (POOL_CNT + a.val)).2 ⟨⟨by omega, by have := a.isLt; omega⟩, ⟨by omega, by omega⟩⟩)]
            simp only [hne_pa, ↓reduceIte, add_zero]; exact hcnt a,
        fun j hj => by
          dsimp only; rw [Function.update_of_ne (fun h => (hdisj (POOL_CNT + aF.val)).2 ⟨⟨by omega, by omega⟩, ⟨by omega, by have := j.isLt; omega⟩⟩)]
          by_cases hji : j.val = idx
          · have heq : j = jF := Fin.ext hji; subst heq; rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by omega)]; exact hslot j (by omega),
        fun x hx1 hx2 => by dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hpres x hx1 hx2⟩
    · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, h5, _, _, _⟩ := hI; dsimp only at hloc h5
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5, show locf 1 = (nJ : ℤ) by simpa [initL, frame] using hloc 1 (by omega)]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hloc, _, _, hslot, hpres⟩; dsimp only at hloc hslot hpres
      refine sr_set (nJ : ℤ) ⟨by simp, fun j => hslot j j.isLt, hpres⟩
        (sr_gv_var (by simpa [initL, frame] using hloc 1 (by omega))) (by simp only [Expr.cost]; omega)

set_option maxHeartbeats 1200000 in
lemma srBuildDonorsDecode_ends {lim : Limits} {Prog : Program}
    {dp nB numI nJ w nP nBin nRow nMid L_OFF POOL POINT_BIN LEFT_MID DONORS DECODE : ℕ}
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hLOFF : csr.L_OFF = L_OFF)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP) (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointRow : Fin nB × Fin nP → Fin nRow) (leftMid : Fin nB → Fin nJ → Fin nMid)
    (hsound : SrLayoutSound inst pool pointBin pointRow leftMid)
    (hPOOL : ∀ j : Fin nJ, μ (POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (LEFT_MID + b.val * nJ + j.val) = ((leftMid b j).val : ℤ))
    (hsp_lo : L_OFF + nB * nJ + 1 ≤ lim.space) (hsp_p : POOL + nJ ≤ lim.space)
    (hsp_pb : POINT_BIN + nB * nP ≤ lim.space) (hsp_lm : LEFT_MID + nB * nJ ≤ lim.space)
    (hsp_don : DONORS + 4 * (nB * nJ) ≤ lim.space) (hsp_dec : DECODE + nBin * nMid ≤ lim.space)
    (hnB_w : (nB : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hdisj : ∀ a,
      let inR := (L_OFF ≤ a ∧ a < L_OFF + nB * nJ + 1) ∨ (POOL ≤ a ∧ a < POOL + nJ) ∨
                 (POINT_BIN ≤ a ∧ a < POINT_BIN + nB * nP) ∨ (LEFT_MID ≤ a ∧ a < LEFT_MID + nB * nJ)
      let oD := DONORS ≤ a ∧ a < DONORS + 4 * (nB * nJ)
      let oE := DECODE ≤ a ∧ a < DECODE + nBin * nMid
      ¬ (inR ∧ (oD ∨ oE)) ∧ ¬ (oD ∧ oE)) :
    Ends lim Prog dp srBuildDonorsDecodeBody
      ⟨frame [(nB : ℤ), nJ, nP, nBin, nMid, L_OFF, POOL, POINT_BIN, LEFT_MID, DONORS, DECODE], μ⟩
      (srBuildDonorsDecodeSteps nBin nMid nB nJ) fun σ =>
      σ.loc 0 = ((srEnabledDonors inst).length : ℤ) ∧
      (∀ idx (hk : idx < (srEnabledDonors inst).length),
        let bj := (srEnabledDonors inst)[idx]'hk
        σ.mem (DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ σ.mem (DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
        σ.mem (DONORS + 4 * idx + 2) = 1 ∧ σ.mem (DONORS + 4 * idx + 3) = (bj.2.val : ℤ)) ∧
      (∀ (bin : Fin nBin) (mid : Fin nMid),
        σ.mem (DECODE + bin.val * nMid + mid.val) =
          match srDecodeFn inst pool pointBin leftMid bin mid with | some j => (j.val : ℤ) | none => -1) ∧
      (∀ x, (x < DONORS ∨ DONORS + 4 * (nB * nJ) ≤ x) → (x < DECODE ∨ DECODE + nBin * nMid ≤ x) → σ.mem x = μ x) := by
  unfold srBuildDonorsDecodeBody srBuildDonorsDecodeSteps
  let initL : List ℤ := [(nB : ℤ), nJ, nP, nBin, nMid, L_OFF, POOL, POINT_BIN, LEFT_MID, DONORS, DECODE]
  have hlOff_le : ∀ a b, a ≤ b → b ≤ nB * nJ → csr.lOff a ≤ csr.lOff b := by
    intro a b hab hb; induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))
  have hLO_iff : ∀ (b : Fin nB) (j : Fin nJ),
      csr.lOff (b.val * nJ + j.val) < csr.lOff (b.val * nJ + j.val + 1) ↔ (inst.L b j).Nonempty := by
    intro b j; constructor
    · intro hlt
      have hidx_lt : b.val * nJ + j.val < nB * nJ := by
        have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
      have hp_lt : csr.lOff (b.val * nJ + j.val) < csr.lOff (nB * nJ) :=
        lt_of_lt_of_le hlt (hlOff_le _ _ hidx_lt le_rfl)
      obtain ⟨h0, hhi⟩ := hL_val _ hp_lt
      let l : ZMod (2 ^ w) := ((μ (csr.L_VAL + csr.lOff (b.val * nJ + j.val))).toNat : ZMod (2 ^ w))
      refine ⟨l, (csr.hl_mem_iff b j l).mpr ⟨csr.lOff (b.val * nJ + j.val), le_rfl, hlt, ?_⟩⟩
      have hnat : (μ (csr.L_VAL + csr.lOff (b.val * nJ + j.val))).toNat < 2 ^ w := by omega
      simp only [l, ZMod.val_natCast, Nat.mod_eq_of_lt hnat]; omega
    · rintro ⟨l, hl⟩; obtain ⟨p, hlo, hhi, _⟩ := (csr.hl_mem_iff b j l).mp hl; omega
  have hpref_len_le : ∀ m ≤ nB * nJ, (srEnabledDonorsPref inst m).length ≤ m := fun m _ => by
    unfold srEnabledDonorsPref; exact (List.length_filterMap_le _ _).trans (by simp)
  let decPref (m : ℕ) (bin : Fin nBin) (mid : Fin nMid) : ℤ :=
    match ((srEnabledDonorsPref inst m).find? fun bj => pointBin (bj.1, pool bj.2) = bin ∧ leftMid bj.1 bj.2 = mid).map Prod.snd with
    | some j => (j.val : ℤ)
    | none => -1
  have hdecPref_succ : ∀ (b : Fin nB) (j : Fin nJ) (bin : Fin nBin) (mid : Fin nMid),
      decPref (b.val * nJ + j.val + 1) bin mid =
        if (inst.L b j).Nonempty ∧ pointBin (b, pool j) = bin ∧ leftMid b j = mid then (j.val : ℤ)
        else decPref (b.val * nJ + j.val) bin mid := by
    intro b j bin mid; dsimp only [decPref]
    rw [srEnabledDonorsPref_succ inst (b := b) (j := j)]
    by_cases hne : (inst.L b j).Nonempty
    · simp only [hne, ↓reduceIte, List.find?_append]
      cases hf : (srEnabledDonorsPref inst (b.val * nJ + j.val)).find?
          (fun bj => pointBin (bj.1, pool bj.2) = bin ∧ leftMid bj.1 bj.2 = mid) with
      | none =>
        simp only [Option.none_or, List.find?_cons, List.find?_nil]
        by_cases hm : pointBin (b, pool j) = bin ∧ leftMid b j = mid <;> simp [hm]
      | some bj₀ =>
        simp only [Option.some_or]
        by_cases hm : pointBin (b, pool j) = bin ∧ leftMid b j = mid
        · have hmem₀ := List.mem_of_find?_eq_some hf
          have hpred₀ := List.find?_some hf; simp only [decide_eq_true_eq] at hpred₀
          have hne₀ : (inst.L bj₀.1 bj₀.2).Nonempty := by
            unfold srEnabledDonorsPref at hmem₀; rw [List.mem_filterMap] at hmem₀
            rcases hmem₀ with ⟨idx, _, hidx⟩; split_ifs at hidx with h1 h2
            have hEq := Option.some.inj hidx; subst hEq; exact h2
          have hjEq := (hsound bj₀.1 b bj₀.2 j hne₀ hne (hpred₀.1.trans hm.1.symm) (hpred₀.2.trans hm.2.symm)).1
          simp [hm, hjEq]
        · simp [hm]
    · simp [hne]
  refine sr_setThen ((nBin * nMid : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (show frame initL 3 = (nBin : ℤ) by simp [initL, frame]))
      (sr_gv_var (show frame initL 4 = (nMid : ℤ) by simp [initL, frame])) (by omega)) (by light_time)
  set l0 := Function.update (frame initL) 11 ((nBin * nMid : ℕ) : ℤ)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I0 (idx : ℕ) (σ : State) : Prop :=
    idx ≤ nBin * nMid ∧ (∀ r < 11, σ.loc r = frame initL r) ∧ σ.loc 11 = ((nBin * nMid : ℕ) : ℤ) ∧
    σ.loc 12 = (idx : ℤ) ∧ (∀ t < idx, σ.mem (DECODE + t) = -1) ∧
    (∀ x, x < DECODE ∨ DECODE + idx ≤ x → σ.mem x = μ x)
  refine sr_next (26 * (nBin * nMid) + 6) ((Ends.while (Q := I0 (nBin * nMid)) I0 (nBin * nMid) (fun _ => 22) ?_ ?_ ?_).mono (by
      have hcc : (v 12 <' v 11).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [l0, initL, Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 11)],
      by simp [l0], by simp, fun _ h => by omega, fun _ _ => rfl⟩
  · intro idx ⟨loci, μi⟩ hi ⟨_, hloc, h11, h12, hdec, hpres⟩; dsimp only at hloc h11 h12 hdec hpres
    have h10i : loci 10 = (DECODE : ℤ) := by simpa [initL, frame] using hloc 10 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h11]; omega, ?_⟩
    have hm1 : SrGives lim ⟨loci, μi⟩ (k 0 -' k 1) (-1 : ℤ) :=
      ⟨⟨by simp [Expr.Safe]; omega, by simp [Expr.Safe]; omega, by simp [Op.eval]; omega⟩, by simp [Expr.val, Op.eval]⟩
    refine sr_storeThen (DECODE + idx) (-1 : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var h10i) (sr_gv_var h12) (by omega), hm1, by omega⟩ (by light_time)
    refine sr_set ((idx + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h12) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hloc r hr], by simp [h11], by simp,
      fun t ht => by dsimp only; by_cases hti : t = idx
                     · subst hti; simp
                     · rw [Function.update_of_ne (by omega)]; exact hdec t (by omega),
      fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres x (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, _, h11, h12, _, _⟩ := hI; dsimp only at h11 h12
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h11]; omega, hI⟩
  · rintro ⟨loc1, μ1⟩ ⟨_, hloc1, _, _, hdec1, hpres1⟩; dsimp only at hloc1 hdec1 hpres1
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
    set loc2 := Function.update loc1 13 (0 : ℤ)
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
    let Ib (b : ℕ) (σ : State) : Prop :=
      b ≤ nB ∧ (∀ r < 11, σ.loc r = frame initL r) ∧ σ.loc 12 = (b : ℤ) ∧
      σ.loc 13 = ((srEnabledDonorsPref inst (b * nJ)).length : ℤ) ∧
      (∀ idx (hk : idx < (srEnabledDonorsPref inst (b * nJ)).length),
        let bj := (srEnabledDonorsPref inst (b * nJ))[idx]'hk
        σ.mem (DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ σ.mem (DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
        σ.mem (DONORS + 4 * idx + 2) = 1 ∧ σ.mem (DONORS + 4 * idx + 3) = (bj.2.val : ℤ)) ∧
      (∀ (bin : Fin nBin) (mid : Fin nMid), σ.mem (DECODE + bin.val * nMid + mid.val) = decPref (b * nJ) bin mid) ∧
      (∀ x, (x < DONORS ∨ DONORS + 4 * (nB * nJ) ≤ x) → (x < DECODE ∨ DECODE + nBin * nMid ≤ x) → σ.mem x = μ x)
    refine sr_next (nB * (118 * nJ + 22) + 8)
      ((Ends.while (Q := Ib nB) Ib nB (fun _ => 118 * nJ + 18) ?_ ?_ ?_).mono (by
          have hcc : (v 12 <' v 0).cost = 3 := rfl
          simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have h1 : nB * (3 + 1 + (118 * nJ + 18)) = nB * (118 * nJ + 22) := by ring
          rw [h1]; omega) (fun _ h => h))
      (by have h1 : nB * (118 * nJ + 22) = 118 * (nB * nJ) + 22 * nB := (by ring); simp only [Expr.cost]; omega) ?_
    · refine ⟨Nat.zero_le _, fun r hr => by simp [loc2, Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 13), hloc1 r hr],
        by simp, by simp [loc2, srEnabledDonorsPref], fun _ hk => by simp [srEnabledDonorsPref] at hk,
        fun bin mid => by
          have hbm : bin.val * nMid + mid.val < nBin * nMid := by
            have := Nat.mul_le_mul_right nMid bin.isLt; rw [Nat.succ_mul] at this; have := mid.isLt; omega
          rw [add_assoc]; simpa [decPref, srEnabledDonorsPref] using hdec1 _ hbm,
        fun x _ hx2 => hpres1 x hx2⟩
    · intro b ⟨locb, μb⟩ hb ⟨_, hlocb, h12b, h13b, hdonb, hdecb, hpresb⟩
      dsimp only at hlocb h12b h13b hdonb hdecb hpresb
      have h0b : locb 0 = (nB : ℤ) := by simpa [initL, frame] using hlocb 0 (by omega)
      let bF : Fin nB := ⟨b, hb⟩
      have hbJ_le : b * nJ + nJ ≤ nB * nJ := by have := Nat.mul_le_mul_right nJ hb; rw [Nat.succ_mul] at this; exact this
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12b, h0b]; omega, ?_⟩
      refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
      let Ij (j : ℕ) (σ : State) : Prop :=
        j ≤ nJ ∧ (∀ r < 11, σ.loc r = frame initL r) ∧ σ.loc 12 = (b : ℤ) ∧
        σ.loc 13 = ((srEnabledDonorsPref inst (b * nJ + j)).length : ℤ) ∧ σ.loc 14 = (j : ℤ) ∧
        (∀ idx (hk : idx < (srEnabledDonorsPref inst (b * nJ + j)).length),
          let bj := (srEnabledDonorsPref inst (b * nJ + j))[idx]'hk
          σ.mem (DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ σ.mem (DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
          σ.mem (DONORS + 4 * idx + 2) = 1 ∧ σ.mem (DONORS + 4 * idx + 3) = (bj.2.val : ℤ)) ∧
        (∀ (bin : Fin nBin) (mid : Fin nMid), σ.mem (DECODE + bin.val * nMid + mid.val) = decPref (b * nJ + j) bin mid) ∧
        (∀ x, (x < DONORS ∨ DONORS + 4 * (nB * nJ) ≤ x) → (x < DECODE ∨ DECODE + nBin * nMid ≤ x) → σ.mem x = μ x)
      refine sr_next (116 * nJ + 6) ((Ends.while (Q := Ij nJ) Ij nJ (fun _ => 112) ?_ ?_ ?_).mono (by
          have hcc : (v 14 <' v 1).cost = 3 := rfl
          simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by simp only [Expr.cost]; omega) ?_
      · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocb r hr],
          by simp [h12b], by simp [h13b], by simp, by simpa using hdonb, by simpa using hdecb, hpresb⟩
      · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h12j, h13j, h14j, hdonj, hdecj, hpresj⟩
        dsimp only at hlocj h12j h13j h14j hdonj hdecj hpresj
        have h1j : locj 1 = (nJ : ℤ) := by simpa [initL, frame] using hlocj 1 (by omega)
        have h2j : locj 2 = (nP : ℤ) := by simpa [initL, frame] using hlocj 2 (by omega)
        have h4j : locj 4 = (nMid : ℤ) := by simpa [initL, frame] using hlocj 4 (by omega)
        have h5j : locj 5 = (L_OFF : ℤ) := by simpa [initL, frame] using hlocj 5 (by omega)
        have h6j : locj 6 = (POOL : ℤ) := by simpa [initL, frame] using hlocj 6 (by omega)
        have h7j : locj 7 = (POINT_BIN : ℤ) := by simpa [initL, frame] using hlocj 7 (by omega)
        have h8j : locj 8 = (LEFT_MID : ℤ) := by simpa [initL, frame] using hlocj 8 (by omega)
        have h9j : locj 9 = (DONORS : ℤ) := by simpa [initL, frame] using hlocj 9 (by omega)
        have h10j : locj 10 = (DECODE : ℤ) := by simpa [initL, frame] using hlocj 10 (by omega)
        let jF : Fin nJ := ⟨j, hj⟩; set flat := b * nJ + j
        have hflat_lt : flat < nB * nJ := by omega
        have hin_j : ∀ a, ((L_OFF ≤ a ∧ a < L_OFF + nB * nJ + 1) ∨ (POOL ≤ a ∧ a < POOL + nJ) ∨
            (POINT_BIN ≤ a ∧ a < POINT_BIN + nB * nP) ∨ (LEFT_MID ≤ a ∧ a < LEFT_MID + nB * nJ)) → μj a = μ a := fun a ha =>
          hpresj a (by by_contra h; exact (hdisj a).1 ⟨ha, Or.inl ⟨by omega, by omega⟩⟩)
            (by by_contra h; exact (hdisj a).1 ⟨ha, Or.inr ⟨by omega, by omega⟩⟩)
        refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14j, h1j]; omega, ?_⟩
        refine sr_setThen (flat : ℤ) ?_
          (sr_gv_addN (sr_gv_mulN (sr_gv_var h12j) (sr_gv_var h1j) (by omega)) (sr_gv_var h14j) (by omega)) (by light_time)
        set l1 := Function.update locj 15 (flat : ℤ)
        have hlo0 : SrGives lim ⟨l1, μj⟩ (M (v 5 +' v 15)) (csr.lOff flat : ℤ) :=
          sr_gv_load (sr_gv_addN (sr_gv_var (show l1 5 = (L_OFF : ℤ) by simp [l1, h5j]))
            (sr_gv_var (show l1 15 = (flat : ℤ) by simp [l1])) (by omega)) (by omega)
            (by dsimp only; rw [hin_j _ (Or.inl ⟨by omega, by omega⟩), ← hLOFF]; exact csr.hlOff_mem flat (le_of_lt hflat_lt))
        have hlo1 : SrGives lim ⟨l1, μj⟩ (M (v 5 +' v 15 +' k 1)) (csr.lOff (flat + 1) : ℤ) :=
          sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (show l1 5 = (L_OFF : ℤ) by simp [l1, h5j]))
            (sr_gv_var (show l1 15 = (flat : ℤ) by simp [l1])) (by omega)) (sr_gv_const (c := 1) (by omega)) (by omega))
            (by omega) (by dsimp only; rw [hin_j _ (Or.inl ⟨by omega, by omega⟩), ← hLOFF, add_assoc]; exact csr.hlOff_mem (flat + 1) hflat_lt)
        let Qite (σ : State) : Prop :=
          (∀ r < 11, σ.loc r = frame initL r) ∧ σ.loc 12 = (b : ℤ) ∧
          σ.loc 13 = ((srEnabledDonorsPref inst (flat + 1)).length : ℤ) ∧ σ.loc 14 = (j : ℤ) ∧
          (∀ idx (hk : idx < (srEnabledDonorsPref inst (flat + 1)).length),
            let bj := (srEnabledDonorsPref inst (flat + 1))[idx]'hk
            σ.mem (DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ σ.mem (DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
            σ.mem (DONORS + 4 * idx + 2) = 1 ∧ σ.mem (DONORS + 4 * idx + 3) = (bj.2.val : ℤ)) ∧
          (∀ (bin : Fin nBin) (mid : Fin nMid), σ.mem (DECODE + bin.val * nMid + mid.val) = decPref (flat + 1) bin mid) ∧
          (∀ x, (x < DONORS ∨ DONORS + 4 * (nB * nJ) ≤ x) → (x < DECODE ∨ DECODE + nBin * nMid ≤ x) → σ.mem x = μ x)
        refine sr_next (Q1 := Qite) 96 (Ends.ite 84 ⟨hlo0.1, hlo1.1⟩ (fun hlt => ?_) (fun hge => ?_) (by light_time)) (by light_time) ?_
        · have hne : (inst.L bF jF).Nonempty := (hLO_iff bF jF).mp (by simp only [Cond.Holds, hlo0.2, hlo1.2] at hlt; exact_mod_cast hlt)
          set nCur := (srEnabledDonorsPref inst flat).length
          have hnCur_lt : nCur < nB * nJ := lt_of_le_of_lt (hpref_len_le flat (le_of_lt hflat_lt)) hflat_lt
          have hpref_eq : srEnabledDonorsPref inst (flat + 1) = srEnabledDonorsPref inst flat ++ [(bF, jF)] := by
            simpa [flat, bF, jF, hne] using srEnabledDonorsPref_succ inst (b := bF) (j := jF)
          refine sr_setThen ((DONORS + 4 * nCur : ℕ) : ℤ) ?_
            (sr_gv_addN (sr_gv_var (show l1 9 = (DONORS : ℤ) by simp [l1, h9j]))
              (sr_gv_mulN (sr_gv_const (c := 4) (by omega)) (sr_gv_var (show l1 13 = (nCur : ℤ) by simp [l1, h13j])) (by omega)) (by omega)) (by light_time)
          set l2 := Function.update l1 16 ((DONORS + 4 * nCur : ℕ) : ℤ)
          refine sr_storeThen (DONORS + 4 * nCur) (b : ℤ) ?_
            ⟨sr_gv_var (show l2 16 = ((DONORS + 4 * nCur : ℕ) : ℤ) by simp [l2]), sr_gv_var (show l2 12 = (b : ℤ) by simp [l2, l1, h12j]), by omega⟩ (by light_time)
          set μa := Function.update μj (DONORS + 4 * nCur) (b : ℤ)
          refine sr_storeThen (DONORS + 4 * nCur + 1) (j : ℤ) ?_
            ⟨sr_gv_addN (sr_gv_var (show l2 16 = ((DONORS + 4 * nCur : ℕ) : ℤ) by simp [l2])) (sr_gv_const (c := 1) (by omega)) (by omega),
             sr_gv_var (show l2 14 = (j : ℤ) by simp [l2, l1, h14j]), by omega⟩ (by light_time)
          set μb' := Function.update μa (DONORS + 4 * nCur + 1) (j : ℤ)
          refine sr_storeThen (DONORS + 4 * nCur + 2) (1 : ℤ) ?_
            ⟨sr_gv_addN (sr_gv_var (show l2 16 = ((DONORS + 4 * nCur : ℕ) : ℤ) by simp [l2])) (sr_gv_const (c := 2) (by omega)) (by omega),
             sr_gv_const (c := 1) (by omega), by omega⟩ (by light_time)
          set μc := Function.update μb' (DONORS + 4 * nCur + 2) (1 : ℤ)
          refine sr_storeThen (DONORS + 4 * nCur + 3) (j : ℤ) ?_
            ⟨sr_gv_addN (sr_gv_var (show l2 16 = ((DONORS + 4 * nCur : ℕ) : ℤ) by simp [l2])) (sr_gv_const (c := 3) (by omega)) (by omega),
             sr_gv_var (show l2 14 = (j : ℤ) by simp [l2, l1, h14j]), by omega⟩ (by light_time)
          set μd := Function.update μc (DONORS + 4 * nCur + 3) (j : ℤ)
          refine sr_setThen ((nCur + 1 : ℕ) : ℤ) ?_
            (sr_gv_addN (sr_gv_var (show l2 13 = (nCur : ℤ) by simp [l2, l1, h13j])) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
          set l3 := Function.update l2 13 ((nCur + 1 : ℕ) : ℤ)
          have hμd_in : ∀ a, ((POOL ≤ a ∧ a < POOL + nJ) ∨ (POINT_BIN ≤ a ∧ a < POINT_BIN + nB * nP) ∨
              (LEFT_MID ≤ a ∧ a < LEFT_MID + nB * nJ)) → μd a = μ a := fun a ha => by
            dsimp only [μd, μc, μb', μa]
            have hneD : ∀ off < 4, a ≠ DONORS + 4 * nCur + off := fun off hoff heq => (hdisj a).1 ⟨Or.inr ha, Or.inl ⟨by omega, by omega⟩⟩
            rw [Function.update_of_ne (hneD 3 (by omega)), Function.update_of_ne (hneD 2 (by omega)),
              Function.update_of_ne (hneD 1 (by omega)), Function.update_of_ne (by simpa using hneD 0 (by omega))]
            exact hin_j a (Or.inr ha)
          set aF := pool jF; set binF := pointBin (bF, aF); set midF := leftMid bF jF
          have hba_lt : b * nP + aF.val < nB * nP := by have := Nat.mul_le_mul_right nP hb; rw [Nat.succ_mul] at this; have := aF.isLt; omega
          have hbm_lt : binF.val * nMid + midF.val < nBin * nMid := by have := Nat.mul_le_mul_right nMid binF.isLt; rw [Nat.succ_mul] at this; have := midF.isLt; omega
          refine sr_setThen (aF.val : ℤ) ?_
            (sr_gv_load (sr_gv_addN (sr_gv_var (show l3 6 = (POOL : ℤ) by simp [l3, l2, l1, h6j]))
              (sr_gv_var (show l3 14 = (j : ℤ) by simp [l3, l2, l1, h14j])) (by omega)) (by omega)
              (by dsimp only; rw [hμd_in _ (Or.inl ⟨by omega, by omega⟩)]; exact hPOOL jF)) (by light_time)
          set l4 := Function.update l3 17 (aF.val : ℤ)
          refine sr_setThen (binF.val : ℤ) ?_
            (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (show l4 7 = (POINT_BIN : ℤ) by simp [l4, l3, l2, l1, h7j]))
              (sr_gv_mulN (sr_gv_var (show l4 12 = (b : ℤ) by simp [l4, l3, l2, l1, h12j]))
                (sr_gv_var (show l4 2 = (nP : ℤ) by simp [l4, l3, l2, l1, h2j])) (by omega)) (by omega))
              (sr_gv_var (show l4 17 = (aF.val : ℤ) by simp [l4])) (by omega)) (by omega)
              (by dsimp only; rw [hμd_in _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hPB bF aF)) (by light_time)
          set l5 := Function.update l4 18 (binF.val : ℤ)
          refine sr_setThen (midF.val : ℤ) ?_
            (sr_gv_load (sr_gv_addN (sr_gv_var (show l5 8 = (LEFT_MID : ℤ) by simp [l5, l4, l3, l2, l1, h8j]))
              (sr_gv_var (show l5 15 = (flat : ℤ) by simp [l5, l4, l3, l2, l1])) (by omega)) (by omega)
              (by dsimp only; rw [hμd_in _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), ← add_assoc]; exact hLM bF jF)) (by light_time)
          set l6 := Function.update l5 19 (midF.val : ℤ)
          refine sr_store (DECODE + binF.val * nMid + midF.val) (j : ℤ) ?_
            ⟨sr_gv_addN (sr_gv_addN (sr_gv_var (show l6 10 = (DECODE : ℤ) by simp [l6, l5, l4, l3, l2, l1, h10j]))
              (sr_gv_mulN (sr_gv_var (show l6 18 = (binF.val : ℤ) by simp [l6, l5]))
                (sr_gv_var (show l6 4 = (nMid : ℤ) by simp [l6, l5, l4, l3, l2, l1, h4j])) (by omega)) (by omega))
              (sr_gv_var (show l6 19 = (midF.val : ℤ) by simp [l6])) (by omega),
             sr_gv_var (show l6 14 = (j : ℤ) by simp [l6, l5, l4, l3, l2, l1, h14j]), by omega⟩ (by light_time)
          refine ⟨fun r hr => by
              simp [l6, l5, l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 19), Function.update_of_ne (by omega : r ≠ 18),
                Function.update_of_ne (by omega : r ≠ 17), Function.update_of_ne (by omega : r ≠ 13),
                Function.update_of_ne (by omega : r ≠ 16), Function.update_of_ne (by omega : r ≠ 15), hlocj r hr],
            by simp [l6, l5, l4, l3, l2, l1, h12j], by simp [l6, l5, l4, l3, hpref_eq, nCur], by simp [l6, l5, l4, l3, l2, l1, h14j],
            fun idx hidx => by
              dsimp only
              have hneDE : ∀ off < 4, DONORS + 4 * idx + off ≠ DECODE + binF.val * nMid + midF.val := fun off hoff heq => by
                have hidx_le : idx < nB * nJ := by rw [hpref_eq, List.length_append] at hidx; simp only [List.length_singleton] at hidx; omega
                exact (hdisj (DECODE + binF.val * nMid + midF.val)).2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
              rw [Function.update_of_ne (by simpa using hneDE 0 (by omega)), Function.update_of_ne (hneDE 1 (by omega)),
                Function.update_of_ne (hneDE 2 (by omega)), Function.update_of_ne (hneDE 3 (by omega))]
              by_cases hlast : idx = nCur
              · subst hlast
                have hget : (srEnabledDonorsPref inst (flat + 1))[nCur]'hidx = (bF, jF) := by simp [hpref_eq, nCur]
                rw [hget]; dsimp only [μd, μc, μb', μa]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_of_ne (by omega), Function.update_self], Function.update_self _ _ _⟩
              · have hlt_n : idx < nCur := by rw [hpref_eq, List.length_append] at hidx; simp only [List.length_singleton] at hidx; omega
                have hget : (srEnabledDonorsPref inst (flat + 1))[idx]'hidx = (srEnabledDonorsPref inst flat)[idx]'hlt_n := by
                  simp [hpref_eq, List.getElem_append_left hlt_n]
                rw [hget]; dsimp only [μd, μc, μb', μa]; have hd := hdonj idx hlt_n
                refine ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hd.1,
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hd.2.1,
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hd.2.2.1,
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hd.2.2.2⟩,
            fun bin mid => by
              dsimp only; rw [hdecPref_succ bF jF bin mid]
              by_cases hbm : bin = binF ∧ mid = midF
              · rcases hbm with ⟨rfl, rfl⟩; rw [Function.update_self]; simp [hne, binF, midF, aF, bF, jF]
              · have hbm_lt2 : bin.val * nMid + mid.val < nBin * nMid := by have := Nat.mul_le_mul_right nMid bin.isLt; rw [Nat.succ_mul] at this; have := mid.isLt; omega
                have hne_addr : DECODE + bin.val * nMid + mid.val ≠ DECODE + binF.val * nMid + midF.val := by
                  intro h; apply hbm
                  have h1 : bin.val * nMid + mid.val = binF.val * nMid + midF.val := by omega
                  have hm0 : 0 < nMid := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hbm_lt2
                  exact ⟨Fin.ext (by have := congrArg (· / nMid) h1; simpa [mul_comm _ nMid, Nat.mul_add_div hm0, Nat.div_eq_of_lt mid.isLt, Nat.div_eq_of_lt midF.isLt] using this),
                    Fin.ext (by have := congrArg (· % nMid) h1; simpa [mul_comm _ nMid, Nat.mul_add_mod, Nat.mod_eq_of_lt mid.isLt, Nat.mod_eq_of_lt midF.isLt] using this)⟩
                rw [Function.update_of_ne hne_addr]; dsimp only [μd, μc, μb', μa]
                have hneED : ∀ off < 4, DECODE + bin.val * nMid + mid.val ≠ DONORS + 4 * nCur + off := fun off hoff heq =>
                  (hdisj (DECODE + bin.val * nMid + mid.val)).2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
                rw [Function.update_of_ne (hneED 3 (by omega)), Function.update_of_ne (hneED 2 (by omega)),
                  Function.update_of_ne (hneED 1 (by omega)), Function.update_of_ne (by simpa using hneED 0 (by omega))]
                have hneg : ¬ ((inst.L bF jF).Nonempty ∧ pointBin (bF, pool jF) = bin ∧ leftMid bF jF = mid) :=
                  fun h => hbm ⟨h.2.1.symm, h.2.2.symm⟩
                simp only [hneg, ↓reduceIte]; exact hdecj bin mid,
            fun x hx1 hx2 => by
              dsimp only; rw [Function.update_of_ne (by omega)]; dsimp only [μd, μc, μb', μa]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpresj x hx1 hx2⟩
        · have hne : ¬ (inst.L bF jF).Nonempty := fun h => hge (by simp only [Cond.Holds, hlo0.2, hlo1.2]; exact_mod_cast (hLO_iff bF jF).mpr h)
          have hpref_eq : srEnabledDonorsPref inst (flat + 1) = srEnabledDonorsPref inst flat := by
            simpa [flat, bF, jF, hne] using srEnabledDonorsPref_succ inst (b := bF) (j := jF)
          refine Ends.skip ⟨fun r hr => by simp [l1, Function.update_of_ne (by omega : r ≠ 15), hlocj r hr],
            by simp [l1, h12j], by simp [l1, h13j, hpref_eq], by simp [l1, h14j],
            by simpa [hpref_eq] using hdonj,
            fun bin mid => by rw [hdecPref_succ bF jF bin mid]; simp only [hne, false_and, ↓reduceIte]; exact hdecj bin mid, hpresj⟩
        · rintro ⟨l7, μ7⟩ ⟨hl7, h12_7, h13_7, h14_7, hdon7, hdec7, hpres7⟩
          dsimp only at hl7 h12_7 h13_7 h14_7 hdon7 hdec7 hpres7
          refine sr_set ((j + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h14_7) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
          exact ⟨hj, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hl7 r hr],
            by simp [h12_7], by simp [h13_7, flat, add_assoc], by simp,
            by simpa [flat, add_assoc] using hdon7, by simpa [flat, add_assoc] using hdec7, hpres7⟩
      · intro ⟨locf, μf⟩ hJ; have ⟨_, hlocf, _, _, h14, _, _, _⟩ := hJ; dsimp only at hlocf h14
        exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14, show locf 1 = (nJ : ℤ) by simpa [initL, frame] using hlocf 1 (by omega)]; omega, hJ⟩
      · rintro ⟨locJ, μJ⟩ ⟨_, hlocJ, h12J, h13J, _, hdonJ, hdecJ, hpresJ⟩
        dsimp only at hlocJ h12J h13J hdonJ hdecJ hpresJ
        refine sr_set ((b + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h12J) (sr_gv_const (c := 1) (by omega)) (by omega)) (by simp only [Expr.cost]; omega)
        have hmul_eq : b * nJ + nJ = (b + 1) * nJ := by ring
        exact ⟨hb, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hlocJ r hr], by simp,
          by simp [h13J, hmul_eq], by simpa [hmul_eq] using hdonJ, by simpa [hmul_eq] using hdecJ, hpresJ⟩
    · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h12f, _, _, _, _⟩ := hI; dsimp only at hlocf h12f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12f, show locf 0 = (nB : ℤ) by simpa [initL, frame] using hlocf 0 (by omega)]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, _, _, h13f, hdonf, hdecf, hpresf⟩; dsimp only at h13f hdonf hdecf hpresf
      refine sr_set ((srEnabledDonors inst).length : ℤ) ⟨by simp, hdonf, hdecf, hpresf⟩
        (sr_gv_var h13f) (by have h1 : nB * (118 * nJ + 22) = 118 * (nB * nJ) + 22 * nB := (by ring); simp only [Expr.cost]; omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical


local macro "sr_cost" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  clear * -; omega))











end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical


local macro "sr_cost" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  clear * -; omega))



end Modular
end APSPResearch

end
end

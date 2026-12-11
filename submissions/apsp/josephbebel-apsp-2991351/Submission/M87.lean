import Submission.M39
import Submission.M4
import Submission.M64
import Submission.M70
import Submission.M72
import Submission.M77
import Submission.M78
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorGoodCatalogReaderKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Decode the little-endian physical mask, then compute the distinct
Horner key used by the reader's binary search. ABI [mask,powers,digits,
bits,radices], with the radices table filled with 2. -/
def selectorGoodCatalogReaderKeyBody (pBits pRank : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3] 5 ;;
  .call pRank [v 3,v 4,v 2] 0

def selectorGoodCatalogReaderKeyTime (bits : ℕ) : ℕ :=
  walshPackedSelectorBitsTime bits+(40*bits+20)+60

set_option maxHeartbeats 1400000 in
theorem selectorGoodCatalogReaderKey_meets
    {lim : Limits} {P : Program} {d entry pBits pRank M k powers digits radices : ℕ}
    {μ : ℕ → ℤ} (Q : WalshBandBlock M k)
    (he : P[entry]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPr : powers+(M+k) ≤ lim.space) (hDr : digits+(M+k) ≤ lim.space)
    (hRr : radices+(M+k) ≤ lim.space)
    (hPD : Apart powers (M+k) digits (M+k)) (hDR : Apart digits (M+k) radices (M+k))
    (hPower : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2) :
    Meets lim P entry d [(selectorPhysicalGoodMask Q : ℕ), powers,digits,((M+k : ℕ) : ℤ),radices]
      μ (selectorGoodCatalogReaderKeyTime (M+k))
      (fun ret out => ret = selectorFiniteMaskKey Q.val ∧ SameOutside μ out digits (M+k)) := by
  let bits := M+k
  let word : Fin bits → Bool := fun i => decide (i ∈ Q.val)
  let digit (i : ℕ) := if hi : i < bits then if (⟨i,hi⟩ : Fin bits) ∈ Q.val then 1 else 0 else 0
  have hKey : (selectorPhysicalGoodMask Q : ℕ) = (walshWordIndex bits word).val := rfl
  have hKeyWord : ((selectorPhysicalGoodMask Q : ℕ) : ℤ) ≤ lim.word := by
    rw [hKey]
    exact (Nat.cast_le.mpr (walshWordIndex bits word).isLt.le).trans hWord
  apply Meets.of_body he
  unfold selectorGoodCatalogReaderKeyBody selectorGoodCatalogReaderKeyTime
  refine Ends.callToThen (walshPackedSelectorBits_meets (d := d+1) word hBits hPower hPr hDr
    hPD hSpace (by omega) hWord) ?_ (by light_side [hKey]) hDepth (by light_time [bits])
  rintro ret mem ⟨_,hDigits,hFrame⟩
  have hRead (j : ℕ) (hj : j < bits) : mem (digits+j) = (digit j : ℤ) := by
    have hh := hDigits ⟨j,hj⟩
    by_cases h : (⟨j,hj⟩ : Fin bits) ∈ Q.val <;> simpa [word,digit,hj,h,walshLocatorBitWord] using hh
  have hR (j : ℕ) (hj : j < bits) : mem (radices+j) = ((2 : ℕ) : ℤ) := by
    exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hRadix j hj)
  have hCap (j : ℕ) (hj : j ≤ bits) : (selectorKeySpace (fun _ => 2) j : ℤ) ≤ lim.word := by
    rw [selectorBinaryKeySpace]
    exact (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj)).trans hWord
  refine Ends.callTo (selectorKeyRank_meets (d := d+1) hRank hR hRead ?_ hCap
    (fun _ _ => by exact_mod_cast hTwo) hRr hDr hSpace) ?_ (by light_side) hDepth (by light_time [bits])
  · intro j hj
    dsimp [digit]
    split <;> split <;> decide
  · rintro _ out ⟨hret,rfl⟩
    exact ⟨hret,hFrame⟩


/-- Convert all physical masks in place-order into search keys. The
unmodified position is the payload that must travel through the next sort.
ABI [physical masks, count, powers, scratch digits, bits, radices, output keys]. -/
def selectorGoodCatalogReaderKeysBody (pKey : ℕ) : Stmt :=
  .for 7 (v 1)
    (.call pKey [M (v 0 +' v 7),v 2,v 3,v 4,v 5] 8 ;;
      .store (v 6 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorGoodCatalogReaderKeysTime (count bits : ℕ) :=
  count*(selectorGoodCatalogReaderKeyTime bits+70)+25

set_option maxHeartbeats 2200000 in
theorem selectorGoodCatalogReaderKeys_meets
    {lim : Limits} {P : Program} {d entry pKey pBits pRank M k masks powers digits radices keys : ℕ}
    {μ : ℕ → ℤ} (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (selectorGoodCatalogReaderKeysBody pKey))
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskEnd : masks+good.card ≤ digits) (hPowEnd : powers+(M+k) ≤ digits)
    (hRadEnd : radices+(M+k) ≤ digits) (hScratchEnd : digits+(M+k) ≤ keys)
    (hEnd : keys+good.card ≤ lim.space)
    (hMask : ∀ j : Fin good.card, μ (masks+j.val) =
      (selectorPhysicalGoodMask ((selectorPhysicalGoodRank good).symm j).val : ℤ))
    (hPower : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2) :
    Meets lim P entry d [masks,good.card,powers,digits,((M+k : ℕ) : ℤ),radices,keys] μ
      (selectorGoodCatalogReaderKeysTime good.card (M+k))
      (fun ret out => ret = 0 ∧
        (∀ j : Fin good.card, out (keys+j.val) =
          selectorFiniteMaskKey ((selectorPhysicalGoodRank good).symm j).val.val) ∧
        ∀ z, Outside digits (M+k) z → Outside keys good.card z → out z = μ z) := by
  let bits := M+k
  let inv (seen : ℕ) (mem : ℕ → ℤ) := (∀ j : Fin good.card, j.val < seen →
    mem (keys+j.val) = selectorFiniteMaskKey ((selectorPhysicalGoodRank good).symm j).val.val) ∧
    ∀ z, Outside digits bits z → Outside keys good.card z → mem z = μ z
  have hCount : (good.card : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodCatalogReaderKeysBody selectorGoodCatalogReaderKeysTime
  refine Ends.next (good.card*(selectorGoodCatalogReaderKeyTime bits+70)+12)
    (Ends.forScratch [8] inv good.card (selectorGoodCatalogReaderKeyTime bits+60)
      ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    let ix : Fin good.card := ⟨j,hj⟩
    let Q := ((selectorPhysicalGoodRank good).symm ix).val
    have hRead : mem (masks+j) = (selectorPhysicalGoodMask Q : ℤ) :=
      (hInv.2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hMask ix)
    have hPow' a (ha : a < bits) : mem (powers+a) = ((2^a : ℕ) : ℤ) :=
      (hInv.2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hPower a ha)
    have hRad' a (ha : a < bits) : mem (radices+a) = 2 :=
      (hInv.2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hRadix a ha)
    have hRawFit : ((selectorPhysicalGoodMask Q : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).isLt.le).trans hWord
    have hValFit : 0 ≤ selectorFiniteMaskKey Q.val ∧ selectorFiniteMaskKey Q.val ≤ lim.word := by
      unfold selectorFiniteMaskKey
      refine ⟨by positivity,?_⟩
      have hkey := selectorKeyRank_lt (fun _ => 2)
        (fun i => if h : i < bits then if (⟨i,h⟩ : Fin bits) ∈ Q.val then 1 else 0 else 0) bits
        (fun i hi => by simp only [dif_pos hi]; split <;> decide)
      rw [selectorBinaryKeySpace] at hkey
      exact (Nat.cast_le.mpr hkey.le).trans hWord
    refine Ends.callToThen (selectorGoodCatalogReaderKey_meets (d := d+1) Q hKey hBits hRank
      hDepth hSpace hTwo hWord (by omega) (by omega) (by omega)
      (Or.inl hPowEnd) (Or.inr hRadEnd) hPow' hRad')
      ?_ (by light_side [hRead,hRawFit,bits]) (by omega) (by light_time [bits])
    rintro key out ⟨hKeyValue,hSame⟩
    refine Ends.storeTo (keys+j) key ?_ (by light_side [hKeyValue,bits]) (by light_time [bits])
    refine ⟨?_,?_⟩
    · intro a ha
      by_cases hh : a.val = j
      · have heq : a = ix := Fin.ext hh
        subst a
        simp [ix,hKeyValue,Q]
      · have haddr : keys+a.val ≠ keys+j := by omega
        change Function.update out (keys+j) key (keys+a.val) = _
        rw [Function.update_of_ne haddr,hSame _ (Or.inr (by omega))]
        exact hInv.1 a (by omega)
    · intro z hd hk
      have haddr : z ≠ keys+j := by unfold Outside at hk; omega
      exact (Function.update_of_ne haddr key out).trans ((hSame z hd).trans (hInv.2 z hd hk))
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time [bits])
  · intros
    light_side
  · light_time [bits]
  · light_time [bits]


/-- The sorted physical catalog places the correct mask at every
original one-based reader payload position. -/
theorem selectorGoodCatalogReaderKeys_input_of_sorted
    {M k masks : ℕ} {μ : ℕ → ℤ} (good : Finset (WalshBandBlock M k))
    (hSorted : ∀ i (hi : i < (good.map selectorPhysicalGoodMask).sort.length),
      μ (masks+i) = (((good.map selectorPhysicalGoodMask).sort[i]) : ℤ)) :
    ∀ j : Fin good.card, μ (masks+j.val) =
      (selectorPhysicalGoodMask ((selectorPhysicalGoodRank good).symm j).val : ℤ) := by
  intro j
  let Q := (selectorPhysicalGoodRank good).symm j
  have hRank : selectorPhysicalGoodRank good Q = j := (selectorPhysicalGoodRank good).apply_symm_apply j
  have hRead := selectorPhysicalGoodRank_read good Q
  dsimp only at hRead
  simp only [hRank] at hRead
  have hj : j.val < (good.map selectorPhysicalGoodMask).sort.length := by
    rw [Finset.length_sort,Finset.card_map]
    exact j.isLt
  exact (hSorted j.val hj).trans (congrArg (fun z : ℕ => (z : ℤ)) hRead)

/-- A permutation sort must use the original physical position as the
payload, rather than its new position in the Horner-key ordering. -/
theorem selectorGoodCatalogReaderKeys_sound_of_permutation
    {M k keys payload : ℕ} {μ : ℕ → ℤ} (good : Finset (WalshBandBlock M k))
    (perm : Fin good.card ≃ Fin good.card)
    (hKeys : ∀ i, μ (keys+i.val) =
      selectorFiniteMaskKey ((selectorPhysicalGoodRank good).symm (perm i)).val.val)
    (hPayload : ∀ i, μ (payload+i.val) = ((perm i).val : ℤ)+1) :
    (∀ i < good.card, ∃ Q : ↥good,
      μ (keys+i) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+i) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1) ∧
    (∀ Q : ↥good, ∃ i < good.card, μ (keys+i) = selectorFiniteMaskKey Q.val.val) := by
  constructor
  · intro i hi
    let v : Fin good.card := ⟨i,hi⟩
    exact ⟨(selectorPhysicalGoodRank good).symm (perm v),hKeys v,by simpa using hPayload v⟩
  · intro Q
    let v := perm.symm (selectorPhysicalGoodRank good Q)
    exact ⟨v.val,v.isLt,by simpa [v] using hKeys v⟩

end APSPResearch

end

/-! ### merged from `SelectorGoodReaderCatalogPublish` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Decode untagged reader keys into little-endian radix digits. -/
def selectorGoodReaderCatalogDigitsBody (pBits : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pBits [M (v 1 +' v 5),v 4,v 2 +' v 5 *' v 3,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodReaderCatalogDigitsTime (count bits : ℕ) :=
  count*(walshPackedSelectorBitsTime bits+50)+25

set_option maxHeartbeats 1700000 in
theorem selectorGoodReaderCatalogDigits_meets
    {lim : Limits} {P : Program} {d entry pBits count tags digits bits powers : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → Fin bits → Bool)
    (he : P[entry]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hb : P[pBits]? = some walshPackedSelectorBitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hTags : tags+count ≤ lim.space) (hDigits : digits+count*bits ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space)
    (hTagSep : Apart digits (count*bits) tags count)
    (hPowerSep : Apart digits (count*bits) powers bits)
    (hRead : ∀ i < count, μ (tags+i) = ((walshWordIndex bits (word i)).val : ℤ))
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [count,tags,digits,bits,powers] μ (selectorGoodReaderCatalogDigitsTime count bits)
      (fun ret out => ret = 0 ∧ (∀ i < count, ∀ j : Fin bits,
        out (digits+i*bits+j.val) = if word i j then 1 else 0) ∧
        SameOutside μ out digits (count*bits)) := by
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < seen, ∀ j : Fin bits, mem (digits+i*bits+j.val) = if word i j then 1 else 0) ∧
    SameOutside μ mem digits (count*bits)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hTagsW : (tags : ℤ) ≤ lim.word := by omega
  have hDigitsW : (digits : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  have hPowersW : (powers : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogDigitsBody selectorGoodReaderCatalogDigitsTime
  refine Ends.next (count*(walshPackedSelectorBitsTime bits+50)+15)
    (Ends.forScratch [6] inv count (walshPackedSelectorBitsTime bits+40)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    have hOff : i*bits+bits ≤ count*bits := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hProd : ((i*bits : ℕ) : ℤ) ≤ lim.word := by omega
    have hAddress : ((tags : ℤ)+i).toNat = tags+i := by omega
    have hValue : mem (tags+i) = ((walshWordIndex bits (word i)).val : ℤ) :=
      (hInv.2 _ (by unfold Apart Outside at *; omega)).trans (hRead i hi)
    have hValueW : ((walshWordIndex bits (word i)).val : ℤ) ≤ lim.word := by
      have h := (walshWordIndex bits (word i)).isLt
      omega
    have hPow' (j : ℕ) (hj : j < bits) : mem (powers+j) = ((2^j : ℕ) : ℤ) :=
      (hInv.2 _ (by unfold Apart Outside at *; omega)).trans (hPow j hj)
    have hRun := walshPackedSelectorBits_meets (d := d+1) (dst := digits+i*bits) (word i)
      hb hPow' hPowers (by omega) (by unfold Apart at *; omega) hSpace hOne hWord
    refine Ends.callTo hRun ?_ (by light_side [hAddress,hValue,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨_,hRow,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro r hr j
    by_cases hh : r = i
    · subst r
      exact hRow j
    · have hR : r < i := by omega
      have hEnd : r*bits+bits ≤ i*bits := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hR
      exact (hFrame _ (Or.inl (by have := j.isLt; omega))).trans (hInv.1 r hR j)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Publish a sorted search key together with its original one-based
physical rank. The same sorted permutation selects both output words. -/
def selectorGoodReaderCatalogGatherBody : Stmt :=
  .for 5 (v 0)
    (.set 6 (M (v 1 +' v 5)) ;;
      .store (v 3 +' v 5) (M (v 2 +' v 6)) ;;
      .store (v 4 +' v 5) (v 6 +' k 1)) ;;
  .set 0 (k 0)

def selectorGoodReaderCatalogGatherTime (n : ℕ) : ℕ := n*60+25

set_option maxHeartbeats 1900000 in
theorem selectorGoodReaderCatalogGather_meets
    {lim : Limits} {P : Program} {d entry n order source keys payload : ℕ}
    {μ : ℕ → ℤ} (item : ℕ → ℕ) (key : ℕ → ℤ)
    (he : P[entry]? = some selectorGoodReaderCatalogGatherBody)
    (hOrder : ∀ i < n, μ (order+i) = (item i : ℤ) ∧ item i < n)
    (hKey : ∀ i < n, μ (source+i) = key i ∧ |key i| ≤ lim.word)
    (hOrderEnd : order+n ≤ keys) (hSourceEnd : source+n ≤ keys)
    (hKeysEnd : keys+n ≤ payload) (hPayloadEnd : payload+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [n,order,source,keys,payload] μ (selectorGoodReaderCatalogGatherTime n)
      (fun ret out => ret = 0 ∧
        (∀ i < n, out (keys+i) = key (item i) ∧ out (payload+i) = ((item i : ℕ) : ℤ)+1) ∧
        ∀ z, Outside keys n z → Outside payload n z → out z = μ z) := by
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < seen, mem (keys+i) = key (item i) ∧ mem (payload+i) = ((item i : ℕ) : ℤ)+1) ∧
    ∀ z, Outside keys n z → Outside payload n z → mem z = μ z
  have hn : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogGatherBody selectorGoodReaderCatalogGatherTime
  refine Ends.next (n*60+12) (Ends.forScratch [6] inv n 50
    ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hn ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hRead,hItem⟩ := hOrder i hi
    obtain ⟨hValue,hValueFit⟩ := hKey _ hItem
    have hRead' := (hInv.2 (order+i) (Or.inl (by omega)) (Or.inl (by omega))).trans hRead
    have hVal' := (hInv.2 (source+item i) (Or.inl (by omega)) (Or.inl (by omega))).trans hValue
    have hReadCast : mem ((order : ℤ)+i).toNat = (item i : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hRead']
    have hValCast : mem ((source : ℤ)+item i).toNat = key (item i) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hVal']
    light_set (item i : ℤ) using hReadCast
    light_store (keys+i) (key (item i)) using hValCast,Nat.cast_add
    refine Ends.storeTo (payload+i) ((item i : ℤ)+1) ?_ (by light_side [Nat.cast_add]) (by light_time)
    refine ⟨?_,?_⟩
    · intro j hj
      change Function.update (Function.update mem (keys+i) (key (item i)))
          (payload+i) ((item i : ℤ)+1) (keys+j) = key (item j) ∧
        Function.update (Function.update mem (keys+i) (key (item i)))
          (payload+i) ((item i : ℤ)+1) (payload+j) = (item j : ℤ)+1
      rw [Function.update_of_ne (show keys+j ≠ payload+i by omega)]
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne (show keys+j ≠ keys+i by omega),
          Function.update_of_ne (show payload+j ≠ payload+i by omega),
          Function.update_of_ne (show payload+j ≠ keys+i by omega)]
        exact hInv.1 j (by omega)
    · intro z hk hp
      change Function.update (Function.update mem (keys+i) (key (item i)))
        (payload+i) ((item i : ℤ)+1) z = _
      have hK : z ≠ keys+i := by unfold Outside at hk; omega
      have hP : z ≠ payload+i := by unfold Outside at hp; omega
      rw [Function.update_of_ne hP,Function.update_of_ne hK]
      exact hInv.2 z hk hp
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Stable binary radix with the original row IDs kept through the two
published columns. ABI [count, source keys, digits, bits, powers,
permutation, counters, sorted keys, one-based payload]. -/
def selectorGoodReaderCatalogPublishBody (pDigits pRadix pGather : ℕ) : Stmt :=
  .call pDigits [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pRadix [v 0,v 2,v 3,v 6,k 0,v 5] 9 ;;
  .call pGather [v 0,v 5,v 1,v 7,v 8] 0

def selectorGoodReaderCatalogPublishTime (n bits : ℕ) : ℕ :=
  selectorGoodReaderCatalogDigitsTime n bits+selectorGoodCatalogRadixTime n bits+
    selectorGoodReaderCatalogGatherTime n+95

set_option maxHeartbeats 3200000 in
theorem selectorGoodReaderCatalogPublish_meets
    {lim : Limits} {P : Program}
    {d entry pDigits pBits pRadix pCount pCopy pGather n bits src digits powers order cnt keys payload : ℕ}
    {μ : ℕ → ℤ} (key : ℕ → ℕ)
    (he : P[entry]? = some (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorGoodReaderCatalogGatherBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hSrc : src+n ≤ digits) (hPowers : powers+bits ≤ digits)
    (hDigitSpace : digits+n*bits ≤ order) (hOrder : order+2*n ≤ cnt)
    (hCnt : cnt+3 ≤ keys) (hKeys : keys+n ≤ payload) (hEnd : payload+n ≤ lim.space)
    (hRead : ∀ i < n, μ (src+i) = (key i : ℤ) ∧ key i < 2^bits)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [n,src,digits,bits,powers,order,cnt,keys,payload] μ
      (selectorGoodReaderCatalogPublishTime n bits)
      (fun ret out => ret = 0 ∧ ∃ perm : List ℕ, perm.Perm (List.range n) ∧
        (perm.map key).Pairwise (· ≤ ·) ∧
        (∀ i (hi : i < perm.length), out (keys+i) = (key perm[i] : ℤ) ∧
          out (payload+i) = (perm[i] : ℤ)+1) ∧
        ∀ z < digits, out z = μ z) := by
  let word (i : ℕ) : Fin bits → Bool :=
    if hi : key i < 2^bits then (walshWordIndex bits).symm ⟨key i,hi⟩ else fun _ => false
  have hKey i (hi : i < n) : (walshWordIndex bits (word i)).val = key i := by
    simp [word,(hRead i hi).2]
  have hWordRead i (hi : i < n) : μ (src+i) = ((walshWordIndex bits (word i)).val : ℤ) := by
    rw [hKey i hi]
    exact (hRead i hi).1
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogPublishBody selectorGoodReaderCatalogPublishTime
  refine Ends.callToThen
    (selectorGoodReaderCatalogDigits_meets (d := d+1) word hDigitsCode hBitsCode (by omega)
      hSpace (by omega) hWord (by omega) (by omega) (by omega)
      (Or.inr hSrc) (Or.inr hPowers) hWordRead hPow)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ first ⟨_,hDigit,hFirst⟩
  refine Ends.callToThen
    (selectorGoodCatalogRadix_meets (d := d+1) word hRadixCode hCount hCopy (by omega)
      hSpace hTwo hBits hDigitSpace hOrder (by omega) hDigit)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ middle ⟨_,perm,hPerm,hLoaded,hSorted,hMiddle⟩
  have hLen : perm.length = n := hPerm.length_eq.trans List.length_range
  let item (i : ℕ) := perm.getD i 0
  have hItem i (hi : i < n) : item i < n := by
    have hh : i < perm.length := by omega
    dsimp [item]
    rw [List.getD_eq_getElem _ _ hh]
    exact List.mem_range.mp (hPerm.mem_iff.mp (List.getElem_mem hh))
  have hOrd i (hi : i < n) : middle (order+i) = (item i : ℤ) ∧ item i < n := by
    have hh : i < perm.length := by omega
    refine ⟨?_,hItem i hi⟩
    have hl : i < (perm.map (fun (x : ℕ) => (x : ℤ))).length := by simpa using hh
    have h := hLoaded.get (i := i) hl
    simpa only [item,List.getD_eq_getElem _ _ hh,List.getElem_map] using h
  have hKeysLoaded i (hi : i < n) : middle (src+i) = (key i : ℤ) ∧ |(key i : ℤ)| ≤ lim.word := by
    refine ⟨(hMiddle _ (by omega)).trans ((hFirst _ (Or.inl (by omega))).trans (hRead i hi).1),?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr (hRead i hi).2.le).trans hWord
  have hSort : (perm.map key).Pairwise (· ≤ ·) := by
    have hMap : perm.map key = perm.map (fun i => (walshWordIndex bits (word i)).val) := by
      apply List.map_congr_left
      intro i hi
      exact (hKey i (List.mem_range.mp (hPerm.mem_iff.mp hi))).symm
    rwa [hMap]
  refine Ends.callTo
    (selectorGoodReaderCatalogGather_meets (d := d+1) item (fun i => (key i : ℤ))
      hGather hOrd hKeysLoaded (by omega) (by omega) hKeys hEnd hSpace (by omega))
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hPublished,hFrame⟩
  refine ⟨hRet,perm,hPerm,hSort,?_,?_⟩
  · intro i hi
    have hh := hPublished i (by omega)
    dsimp only [item] at hh
    rwa [List.getD_eq_getElem _ _ hi] at hh
  · intro z hz
    exact (hFrame z (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((hMiddle z (by omega)).trans (hFirst z (Or.inl hz)))


/-- Convert physical masks, sort by Horner key, and publish both reader
columns. ABI [count, physical masks, bits, powers, bit scratch, radices,
rekeyed words, radix digit bank, permutation, counters, keys, payload]. -/
def selectorGoodReaderCatalogBody (pRekey pPublish : ℕ) : Stmt :=
  .call pRekey [v 1,v 0,v 3,v 4,v 2,v 5,v 6] 12 ;;
  .call pPublish [v 0,v 6,v 7,v 2,v 3,v 8,v 9,v 10,v 11] 0

set_option maxHeartbeats 3400000 in
theorem selectorGoodReaderCatalog_meets
    {lim : Limits} {P : Program}
    {d entry pRekey pKey pRank pPublish pDigits pBits pRadix pCount pCopy pGather
      M k masks powers scratch radices source digits order cnt keys payload : ℕ}
    {μ : ℕ → ℤ} (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (selectorGoodReaderCatalogBody pRekey pPublish))
    (hRekey : P[pRekey]? = some (selectorGoodCatalogReaderKeysBody pKey))
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hPublish : P[pPublish]? = some (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorGoodReaderCatalogGatherBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskEnd : masks+good.card ≤ scratch) (hPowEnd : powers+(M+k) ≤ scratch)
    (hRadEnd : radices+(M+k) ≤ scratch) (hScratchEnd : scratch+(M+k) ≤ source)
    (hSrc : source+good.card ≤ digits)
    (hDigitSpace : digits+good.card*(M+k) ≤ order) (hOrder : order+2*good.card ≤ cnt)
    (hCnt : cnt+3 ≤ keys) (hKeys : keys+good.card ≤ payload) (hEnd : payload+good.card ≤ lim.space)
    (hMasks : ∀ i (hi : i < (good.map selectorPhysicalGoodMask).sort.length),
      μ (masks+i) = (((good.map selectorPhysicalGoodMask).sort[i]) : ℤ))
    (hPower : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2) :
    Meets lim P entry d
      [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,digits,order,cnt,keys,payload] μ
      (selectorGoodCatalogReaderKeysTime good.card (M+k)+
        selectorGoodReaderCatalogPublishTime good.card (M+k)+70)
      (fun ret out => ret = 0 ∧
        (∀ a b, a ≤ b → b < good.card → out (keys+a) ≤ out (keys+b)) ∧
        (∀ i < good.card, ∃ Q : ↥good,
          out (keys+i) = selectorFiniteMaskKey Q.val.val ∧
          out (payload+i) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1) ∧
        (∀ Q : ↥good, ∃ i < good.card, out (keys+i) = selectorFiniteMaskKey Q.val.val) ∧
        (∀ i < good.card, |out (keys+i)| ≤ lim.word ∧ |out (payload+i)| ≤ lim.word) ∧
        ∀ z < scratch, out z = μ z) := by
  let n := good.card
  let bits := M+k
  have hCountW : (n : ℤ) ≤ lim.word := by dsimp [n]; omega
  have hMask := selectorGoodCatalogReaderKeys_input_of_sorted good hMasks
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogBody
  refine Ends.callToThen (selectorGoodCatalogReaderKeys_meets (d := d+1) good hRekey hKey hBitsCode hRank
    (by omega) hSpace hTwo hWord hMaskEnd hPowEnd hRadEnd hScratchEnd (by omega) hMask hPower hRadix)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨_,hRekeyed,hFrame⟩
  let key (j : ℕ) := (mid (source+j)).toNat
  have hRead (i : ℕ) (hi : i < n) : mid (source+i) = (key i : ℤ) ∧ key i < 2^bits := by
    let Q := ((selectorPhysicalGoodRank good).symm ⟨i,hi⟩).val
    have hh : mid (source+i) = selectorFiniteMaskKey Q.val := hRekeyed ⟨i,hi⟩
    have hNon : 0 ≤ mid (source+i) := by rw [hh]; unfold selectorFiniteMaskKey; positivity
    have hEq : mid (source+i) = (key i : ℤ) := (Int.toNat_of_nonneg hNon).symm
    refine ⟨hEq,?_⟩
    have ht : key i = (selectorFiniteMaskKey Q.val).toNat := congrArg Int.toNat hh
    rw [ht]
    unfold selectorFiniteMaskKey
    rw [Int.toNat_natCast,← selectorBinaryKeySpace]
    exact selectorKeyRank_lt _ _ _ (fun j hj => by simp only [dif_pos hj]; split <;> decide)
  have hPow (j : ℕ) (hj : j < bits) : mid (powers+j) = ((2^j : ℕ) : ℤ) :=
    (hFrame _ (Or.inl (by dsimp [bits] at hj; omega)) (Or.inl (by dsimp [bits] at hj; omega))).trans
      (hPower j hj)
  refine Ends.callTo (selectorGoodReaderCatalogPublish_meets (d := d+1) key hPublish hDigitsCode
    hBitsCode hRadixCode hCount hCopy hGather (by omega) hSpace hTwo hWord hSrc
    (by omega) hDigitSpace hOrder hCnt hKeys hEnd hRead hPow)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,perm,hPerm,hSorted,hCols,hBefore⟩
  dsimp only
  have hLen : perm.length = n := hPerm.length_eq.trans List.length_range
  have hRange i (hi : i < perm.length) : perm[i] < n :=
    List.mem_range.mp (hPerm.mem_iff.mp (List.getElem_mem hi))
  refine ⟨hRet,?_,?_,?_,?_,?_⟩
  · intro a b hab hb
    have ha : a < perm.length := by dsimp [n] at hLen; omega
    have hb' : b < perm.length := by dsimp [n] at hLen; omega
    rw [(hCols a ha).1,(hCols b hb').1]
    by_cases heq : a = b
    · subst b
      exact le_rfl
    · have hh : a < b := lt_of_le_of_ne hab heq
      have hSorted' := List.pairwise_iff_getElem.mp hSorted
        a b (by simpa using ha) (by simpa using hb') hh
      exact_mod_cast (show key perm[a] ≤ key perm[b] by simpa only [List.getElem_map] using hSorted')
  · intro i hi
    have h := show i < perm.length by dsimp [n] at hLen; omega
    let ix : Fin good.card := ⟨perm[i],hRange i h⟩
    let Q := (selectorPhysicalGoodRank good).symm ix
    refine ⟨Q,?_,?_⟩
    · rw [(hCols i h).1,← (hRead perm[i] (hRange i h)).1]
      exact hRekeyed ix
    · simpa [Q,ix] using (hCols i h).2
  · intro Q
    let ix := selectorPhysicalGoodRank good Q
    have hm : ix.val ∈ perm := hPerm.mem_iff.mpr (List.mem_range.mpr ix.isLt)
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hm
    refine ⟨i,by dsimp [n] at hLen; omega,?_⟩
    rw [(hCols i hi).1,heq,← (hRead ix.val ix.isLt).1]
    simpa [ix] using hRekeyed ix
  · intro i hi
    have h := show i < perm.length by dsimp [n] at hLen; omega
    rw [(hCols i h).1,(hCols i h).2,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact ⟨(Nat.cast_le.mpr (hRead perm[i] (hRange i h)).2.le).trans hWord,by
      have hh := hRange i h
      omega⟩
  · intro z hz
    exact (hBefore z (by omega)).trans (hFrame z (Or.inl hz) (Or.inl (by omega)))


/-- Install the binary-search context for the published dictionary
columns. ABI [destination, levels, count, keys, powers, payload]. -/
def selectorGoodReaderCatalogContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4,v 5]

theorem selectorGoodReaderCatalogContext_meets
    {lim : Limits} {P : Program} {d entry dst levels count keys powers payload : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorGoodReaderCatalogContextBody)
    (hDst : dst+5 ≤ lim.space)
    (hBounds : ∀ z ∈ ([levels,count,keys,powers,payload] : List ℤ), |z| ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,levels,count,keys,powers,payload] μ 30
      (fun _ out => Seg out dst [levels,count,keys,powers,payload] ∧
        SameOutside μ out dst 5) := by
  let words : List ℤ := [levels,count,keys,powers,payload]
  let exprs : List Expr := [v 1,v 2,v 3,v 4,v 5]
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogContextBody
  have hGives (i : ℕ) (hi : i < exprs.length) mem :
      exprs[i].Gives lim ⟨frame ((dst : ℤ)::words),mem⟩ (words.get ⟨i,by omega⟩) := by
    have hw := hBounds (words.get ⟨i,hi⟩) (List.get_mem _ _)
    have hi' : i < 5 := hi
    interval_cases i <;> simp [exprs,words,Expr.Gives,Expr.val,frame,Expr.Safe] at *
  have hBase (mem : ℕ → ℤ) : (v 0).Gives lim ⟨frame ((dst : ℤ)::words),mem⟩ (dst : ℤ) := by
    light_side
  exact (selectorArenaEmit_ends ((dst : ℤ)::words) (v 0) dst 0 exprs words μ
    rfl hDst hSpace hBase hGives).mono (by decide) (fun _ h => h)


/-- Finish catalog publication by installing its reader context. The
catalog ABI is followed by the context destination and binary search levels. -/
def selectorGoodReaderCatalogWithContextBody (pCatalog pContext : ℕ) : Stmt :=
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 14 ;;
  .call pContext [v 12,v 13,v 0,v 10,v 3,v 11] 0

set_option maxHeartbeats 1800000 in
theorem selectorGoodReaderCatalogWithContext_meets
    {lim : Limits} {P : Program}
    {d entry pCatalog pContext n masks bits powers scratch radices source digits order cnt keys payload
      ctx levels fuel : ℕ}
    {μ : ℕ → ℤ} {post : ℕ → ℤ → Prop}
    (he : P[entry]? = some (selectorGoodReaderCatalogWithContextBody pCatalog pContext))
    (hContext : P[pContext]? = some selectorGoodReaderCatalogContextBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx+5 ≤ lim.space) (hLevel : (levels : ℤ) ≤ lim.word)
    (hFits : ∀ x ∈ [n,masks,bits,powers,scratch,radices,source,digits,order,cnt,keys,payload],
      (x : ℤ) ≤ lim.word)
    (hCatalog : Meets lim P pCatalog (d+1)
      [n,masks,bits,powers,scratch,radices,source,digits,order,cnt,keys,payload] μ fuel
      (fun _ mem => ∀ z, Outside ctx 5 z → post z (mem z))) :
    Meets lim P entry d
      [n,masks,bits,powers,scratch,radices,source,digits,order,cnt,keys,payload,ctx,levels] μ
      (fuel+100) (fun _ out =>
        Seg out ctx [levels,n,keys,powers,payload] ∧
        ∀ z, Outside ctx 5 z → post z (out z)) := by
  have hn := hFits n (by simp)
  have hm := hFits masks (by simp)
  have hb := hFits bits (by simp)
  have hp := hFits powers (by simp)
  have hs := hFits scratch (by simp)
  have hr := hFits radices (by simp)
  have hf := hFits source (by simp)
  have hd := hFits digits (by simp)
  have ho := hFits order (by simp)
  have hc := hFits cnt (by simp)
  have hk := hFits keys (by simp)
  have hv := hFits payload (by simp)
  apply Meets.of_body he
  unfold selectorGoodReaderCatalogWithContextBody
  refine Ends.callToThen hCatalog ?_ (by light_side) hDepth (by light_time)
  rintro r mid hPost
  refine Ends.callTo (selectorGoodReaderCatalogContext_meets (d := d+1) (μ := mid) (levels := levels) (count := n) (keys := keys) (powers := powers) (payload := payload)
    hContext hCtx ?_ hSpace) ?_ (by light_side) hDepth (by light_time)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [abs_of_nonneg] <;> omega
  · rintro ret out ⟨hSeg,hFrame⟩
    refine ⟨hSeg,?_⟩
    intro z hz
    change post z (out z)
    rw [hFrame z hz]
    exact hPost z hz

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogRadixInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem oracleLightGoodCatalogRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ A.nb = 2)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) a b t ready final ∧
      OracleWalshInitializedRange final A.perm A.w ∧
      (∃ π', IsStablePass kd π π' ∧ SegN b.mem A.perm π') ∧
      ∀ z < A.perm, b.mem z = a.mem z := by
  obtain ⟨hN,hP,hK,hS,hO,hC,hNb⟩ := hABI
  have hAllKeys (i : ℕ) (hi : i < A.sort.n) :
      (A.sort.keyCell (π.getD i 0) : ℤ) ∈ ready := by
    have hl : i < π.length := by rw [hPre.len]; exact hi
    have hlt : π.getD i 0 < A.w := by
      rw [List.getD_eq_getElem _ _ hl]
      exact hPre.lt _ (List.getElem_mem hl)
    exact hKeys _ hlt
  unfold radixPass at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ counted _ _ _ _ _ hSafe hCode hDepth hRun =>
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  have hStart :
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,k 2,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,k 2,v 3] =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] from hStart] at hRun
  obtain ⟨rCount,hTrack,hTemp,_,hPost,_⟩ :=
    oracleLightCountSort_initialized hCount hPre.sort hPerm hAllKeys hRun
  have hPlaced (j : ℕ) (hj : j < π.length) :
      counted.mem (A.perm+A.w+sortPos (keyAt kd π) π.length j) = (π[j] : ℤ) := by
    have hh : j < A.sort.n := by rw [hPre.len] at hj; exact hj
    have hp := hPost.placed j hh
    simpa only [← hPre.len,List.getD_eq_getElem _ _ hj] using hp
  obtain ⟨π',hStable,hSorted⟩ := exists_stablePass hPlaced
  cases hSecond with | @call _ _ copied _ _ _ _ _ hSafe' hCode' hDepth' hRun' =>
  rw [hCopy,Option.some.injEq] at hCode'
  cases hCode'
  have hCopyArgs :
      ([v 5 +' v 0,v 5,v 0] : List Expr).map
        (Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩) =
        [↑(A.perm+A.w),↑A.perm,↑A.w] := by
    simp [Expr.val,Op.eval,Function.update_of_ne,hP,hN,Nat.cast_add]
  rw [show List.map
      (fun x => Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩ x)
      [v 5 +' v 0,v 5,v 0] = [↑(A.perm+A.w),↑A.perm,↑A.w] from hCopyArgs] at hRun'
  obtain ⟨final,hTrackCopy,hLive⟩ := oracleLightCopy_initialized hRun'
    (by simpa [frame] using hTemp)
  have hDisj : Apart (A.perm+A.w) A.w A.perm A.w := Or.inr le_rfl
  have hW : A.perm+2*A.w ≤ lim.space := by
    have hh := hPre.cntAfter
    have hi := hPre.cntIn
    have hj := hPre.space
    omega
  obtain ⟨_,hCode,ref,_,hRef,_,hCopied,hCopyFrame⟩ := copy_meets (d := d+1) (μ := counted.mem)
    hCopy hPre.hw (show A.perm+A.w+A.w ≤ lim.space by omega)
    (show A.perm+A.w ≤ lim.space by omega) hDisj
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  rw [(oracleNativeExec_unique hRef hRun').1] at hCopied hCopyFrame
  refine ⟨final,.seq (.call (r' := rCount) hSafe (by simp [OracleNativeExpressionReads,radixPass]) hCount hDepth ?_)
    (.call (r := rCount) hSafe' (by simp [OracleNativeExpressionReads,radixPass]) hCopy hDepth' ?_),?_,?_,?_⟩
  · rw [hStart]
    exact hTrack
  · rw [hCopyArgs]
    exact hTrackCopy
  · simpa [OracleWalshInitializedRange,frame] using hLive
  · refine ⟨π',hStable,?_⟩
    intro j hj
    have hlen : π'.length = A.w := hStable.perm.length_eq.trans hPre.len
    have hlt : j < A.w := by simpa [hlen] using hj
    exact (hCopied j hlt).trans (hSorted j hj)
  · intro z hz
    have h1 : Outside A.sort.dst A.sort.n z := by
      change Outside (A.perm+A.w) A.w z
      exact Or.inl (by omega)
    have h2 : Outside A.sort.cnt (A.sort.nb+1) z := by
      change Outside A.cnt (A.nb+1) z
      exact Or.inl (by have := hPre.cntAfter; omega)
    exact (hCopyFrame z (Or.inl hz)).trans (hPost.same z ⟨h1,h2⟩)


private theorem oracleGoodCatalogRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy n digits bits cnt perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (word : ℕ → Fin bits → Bool)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' v 2)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = digits ∧ a.loc 2 = bits ∧ a.loc 3 = cnt ∧ a.loc 5 = perm)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDigitEnd : digits+n*bits ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+3 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (hFrame : ∀ z < perm, a.mem z = μ z)
    (hPermLive : OracleWalshInitializedRange ready perm n)
    (hPerm : ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN a.mem perm π) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hStop ⟨trivial,trivial⟩,hPermLive,hPerm⟩
  | @whileTrue dep a mid _ _ _ _ _ hSafe hOn hRun hTail _ ihTail =>
    cases hCode
    have hj : a.loc 6 < bits := by simpa [Cond.Holds,Expr.val,hLoc.2.2.1] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < bits := by exact_mod_cast (show (j : ℤ) < bits by simpa [hjEq] using hj)
    let J : Fin bits := ⟨j,hj'⟩
    let A : RadixPass.Args := ⟨n,perm,digits,bits,j,2,cnt,cnt+3-perm⟩
    let kd (i : ℕ) : ℕ := if word i J then 1 else 0
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : digits+i*bits+j < perm := by
      have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (digits+i*bits+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi J]
        cases h : word i J <;> simp [kd,h]
      · intro i hi
        change kd i < 2
        cases h : word i J <;> simp [kd,h]
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      oracleLightGoodCatalogRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,rfl⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi J)) hPass
    have hElse : ∀ i, i ≠ 7 → passOut.loc i = a.loc i := by
      intro i hi
      unfold radixPass at hPass
      cases hPass with | seq h1 h2 =>
      cases h1 with | call =>
      cases h2 with | call =>
      simpa [Function.update_of_ne,hi]
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail',hFinal,hPerm'⟩ := ihTail (ready := next) rfl
      (by simpa [Function.update_of_ne,hElse] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; rw [hElse 6 (by decide)]; omega)
      (hKnown.trans hTrack.keeps)
      (fun z hz => (hStableFrame z hz).trans (hFrame z hz))
      hSpan ⟨π',hStable.perm.trans hπ,hSeg'⟩
    exact ⟨final,.whileTrue hSafe hOn ⟨trivial,trivial⟩
      (.seq hTrack (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hFinal,hPerm'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode


private def goodCatalogIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem goodCatalogIdentity_ends
    {lim : Limits} {P : Program} {d n digits bits cnt perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([digits,bits,cnt] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d goodCatalogIdentity ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,digits,bits,cnt,0,perm,n] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hDigits := hMisc digits (by simp)
  have hBits := hMisc bits (by simp)
  have hCnt := hMisc cnt (by simp)
  unfold goodCatalogIdentity
  refine Ends.forScratch [] (fun j mem => mem = wrote μ perm (fun i => (i : ℤ)) j) n 16
    wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm)
      (f := fun i => (i : ℤ)) (j := j)) (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time

/-- Initialize the identity permutation and track every actual binary
pass. The final permutation has no uninitialized cells. -/
theorem oracleLightGoodCatalogRadix_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy n digits bits cnt perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (word : ℕ → Fin bits → Bool)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDigitEnd : digits+n*bits ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (h : Exec lim P d (selectorGoodCatalogRadixBody pCount pCopy)
      ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogRadixBody pCount pCopy)
      ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  unfold selectorGoodCatalogRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d goodCatalogIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    goodCatalogIdentity_ends (P := P) (d := d) (n := n) (digits := digits) (bits := bits)
      (cnt := cnt) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl <;> omega)
  rw [(oracleNativeExec_unique hRef hInit).1] at hLoc hWrote
  obtain ⟨first,hInitTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(perm : ℤ)+i} : Set ℤ)) hInit (ready := ready) (by
      intro next live hLoc' _ _ _
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc' 5 (by decide)]
      exact Set.mem_insert _ _)
  have hInitReady : OracleWalshInitializedRange first perm n := by
    intro i hi hlt
    simpa [frame] using hWrites i hi (by simpa [frame] using hlt) (Set.mem_singleton _)
  have hInitSeg : SegN initOut.mem perm (List.range n) := by
    intro i hi
    have hi' : i < n := by simpa using hi
    simpa [hWrote] using (wrote_done (μ := μ) (dst := perm) (f := fun i => (i : ℤ)) hi')
  cases hRest with | seq hFor hRet =>
  unfold Stmt.for at hFor
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hLive,hPerm⟩ := oracleGoodCatalogRadixLoop_initialized word hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hDigitEnd hCnt hRoom
    hInitTrack.keeps hDigits hData (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),
    hLive,hPerm⟩


/-- The five reader metadata words are initialized without reading the heap. -/
theorem oracleLightGoodReaderCatalogContext_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodReaderCatalogContextBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodReaderCatalogContextBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 5 := by
  unfold selectorGoodReaderCatalogContextBody at h ⊢
  obtain ⟨final,hTrack,hLive⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  exact ⟨final,hTrack,by simpa using hLive⟩

/-- Link the real catalog publisher to the actual lookup context writer.
Both sorted data columns and the five-word context stay initialized. -/
theorem oracleLightGoodReaderCatalogWithContext_initialized
    {lim : Limits} {P : Program} {d t pCatalog pContext : ℕ} {a b : State}
    {ready : Set ℤ} {catalog : Stmt}
    (hCode : P[pCatalog]? = some catalog)
    (hContext : P[pContext]? = some selectorGoodReaderCatalogContextBody)
    (h : Exec lim P d (selectorGoodReaderCatalogWithContextBody pCatalog pContext) a b t)
    (hCatalog : ∀ start out work,
      Exec lim P (d+1) catalog start out work →
      start.loc = frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,
        a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11] → start.mem = a.mem →
      ∃ next, OracleNativeInitializedExec lim P (d+1) catalog start out work ready next ∧
      oracleLightDenseSpan next (a.loc 10) (a.loc 0) ∧ oracleLightDenseSpan next (a.loc 11) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodReaderCatalogWithContextBody pCatalog pContext)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) (a.loc 0) ∧
        oracleLightDenseSpan final (a.loc 11) (a.loc 0) ∧ oracleLightDenseSpan final (a.loc 12) 5 := by
  unfold selectorGoodReaderCatalogWithContextBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafe hEntry hDepth hRun =>
  rw [hCode,Option.some.injEq] at hEntry
  cases hEntry
  obtain ⟨next,hTrack,hKeys,hPayload⟩ := hCatalog _ _ _ hRun rfl rfl
  cases hSecond with | call hSafe' hEntry' hDepth' hRun' =>
  rw [hContext,Option.some.injEq] at hEntry'
  cases hEntry'
  obtain ⟨final,hTrack',hCtx⟩ := oracleLightGoodReaderCatalogContext_initialized (ready := next) hRun'
  refine ⟨final,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hCode hDepth hTrack)
    (.call hSafe' (by simp [OracleNativeExpressionReads]) hContext hDepth' hTrack'),?_,?_,?_⟩
  · exact fun i hi hlt => hTrack'.keeps (hKeys i hi hlt)
  · exact fun i hi hlt => hTrack'.keeps (hPayload i hi hlt)
  · simpa [frame,Expr.val,Function.update_of_ne] using hCtx


private def goodReaderGatherStep : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .store (v 3 +' v 5) (M (v 2 +' v 6)) ;;
  .store (v 4 +' v 5) (v 6 +' k 1)

private theorem goodReaderGatherLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 0) (.seq goodReaderGatherStep (.set 5 (v 5 +' k 1))))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = origin.loc i)
    (hLo : 0 ≤ a.loc 5) (hKeep : known ⊆ ready)
    (hOrder : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hKeys : oracleLightDenseSpan known (origin.loc 2) (origin.loc 0))
    (hAddress : ∀ mem : ℕ → ℤ, (∀ z : ℕ, (z : ℤ) < origin.loc 3 → mem z = origin.mem z) →
      ∀ j, 0 ≤ j → j < origin.loc 0 →
      0 ≤ mem (origin.loc 1+j).toNat ∧ mem (origin.loc 1+j).toNat < origin.loc 0)
    (hFrame : ∀ z : ℕ, (z : ℤ) < origin.loc 3 → a.mem z = origin.mem z)
    (hBase : 0 ≤ origin.loc 3 ∧ origin.loc 3 ≤ origin.loc 4) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ i : ℤ, a.loc 5 ≤ i → i < origin.loc 0 →
        origin.loc 3+i ∈ final ∧ origin.loc 4+i ∈ final := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,fun i hi hj => (hStop (hi.trans_lt hj)).elim⟩
  | @whileTrue dep a mid _ _ _ _ _ hs hTrue hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hTrue
    cases hStep with | seq hGather hInc =>
    unfold goodReaderGatherStep at hGather
    cases hGather with | seq hLoad hStores =>
    cases hLoad with | set hSafe =>
    cases hStores with | seq hKeysStore hPayloadStore =>
    cases hKeysStore with | store hKA hKV hKF =>
    cases hPayloadStore with | store hPA hPV hPF =>
    cases hInc with | set hIncSafe =>
    let item := a.mem (origin.loc 1+a.loc 5).toNat
    let keyAddr := origin.loc 3+a.loc 5
    let payloadAddr := origin.loc 4+a.loc 5
    let r₁ := insert keyAddr ready
    let r₂ := insert payloadAddr r₁
    have hItem := hAddress a.mem hFrame (a.loc 5) hLo hj
    have hRead : OracleNativeExpressionReads a ready (M (v 1 +' v 5)) := by
      change (True ∧ True) ∧ _ ∈ ready
      refine ⟨⟨trivial,trivial⟩,?_⟩
      simpa [Expr.val,Op.eval,hLoc] using hKeep (hOrder _ hLo hj)
    have hKeyTrack := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready) hKA hKV hKF
      (by simp [OracleNativeExpressionReads]) (by
        change (True ∧ True) ∧ _ ∈ ready
        refine ⟨⟨trivial,trivial⟩,?_⟩
        simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc,item] using hKeep (hKeys _ hItem.1 hItem.2))
    have hPayloadTrack := OracleNativeInitializedExec.store (P := P) (d := dep) (r := r₁) hPA hPV hPF
      (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    have hKeySet : insert ((v 3 +' v 5).val ⟨Function.update a.loc 6
        ((M (v 1 +' v 5)).val a),a.mem⟩) ready = r₁ := by
      simp [r₁,keyAddr,Expr.val,Op.eval,Function.update_of_ne,hLoc]
    rw [hKeySet] at hKeyTrack
    have hPayloadSet (mem : ℕ → ℤ) :
        insert ((v 4 +' v 5).val ⟨Function.update a.loc 6
          ((M (v 1 +' v 5)).val a),mem⟩) r₁ = r₂ := by
      simp [r₂,payloadAddr,Expr.val,Op.eval,Function.update_of_ne,hLoc]
    rw [hPayloadSet] at hPayloadTrack
    have hAfterFrame (z : ℕ) (hz : (z : ℤ) < origin.loc 3) (u w : ℤ) :
        Function.update (Function.update a.mem keyAddr.toNat u) payloadAddr.toNat w z =
          origin.mem z := by
      have h1 : z ≠ keyAddr.toNat := by dsimp [keyAddr]; omega
      have h2 : z ≠ payloadAddr.toNat := by dsimp [payloadAddr]; omega
      rw [Function.update_of_ne h2,Function.update_of_ne h1]
      exact hFrame z hz
    obtain ⟨final,hTail',hSpan⟩ := ihTail (ready := r₂) rfl
      (by intro i hi h6; simp [Function.update_of_ne,hi,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKeep.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))) (by
        intro z hz
        simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc,keyAddr,payloadAddr] using
          hAfterFrame z hz _ _)
    refine ⟨final,.whileTrue hs hTrue ⟨trivial,trivial⟩
      (.seq (.seq (.set hSafe hRead) (.seq hKeyTrack hPayloadTrack))
        (.set hIncSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro i hlo hhi
    by_cases heq : i = a.loc 5
    · subst i
      exact ⟨hTail'.keeps ((Set.subset_insert _ _) (Set.mem_insert _ _)),
        hTail'.keeps (Set.mem_insert _ _)⟩
    · exact hSpan i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode


/-- The gathered columns read only the initialized permutation and source
keys, and every key/payload cell becomes initialized. -/
theorem oracleLightGoodReaderCatalogGather_initialized
    {lim : Limits} {P : Program} {d t n order source keys payload : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodReaderCatalogGatherBody
      ⟨frame [n,order,source,keys,payload],μ⟩ out t)
    (hOrd : oracleLightDenseSpan ready order n) (hKeys : oracleLightDenseSpan ready source n)
    (hBefore : order+n ≤ keys) (hPayload : keys ≤ payload)
    (hItem : ∀ i < n, 0 ≤ μ (order+i) ∧ μ (order+i) < n) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodReaderCatalogGatherBody
      ⟨frame [n,order,source,keys,payload],μ⟩ out t ready final ∧
      oracleLightDenseSpan final keys n ∧ oracleLightDenseSpan final payload n := by
  let origin : State := ⟨frame [n,order,source,keys,payload],μ⟩
  unfold selectorGoodReaderCatalogGatherBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hRet =>
  have hAddress (mem : ℕ → ℤ) (hFrame : ∀ z : ℕ, (z : ℤ) < origin.loc 3 → mem z = origin.mem z)
      (i : ℤ) (hi : 0 ≤ i) (hj : i < origin.loc 0) :
      0 ≤ mem (origin.loc 1+i).toNat ∧ mem (origin.loc 1+i).toNat < origin.loc 0 := by
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hj' : j < n := by exact_mod_cast (show (j : ℤ) < n by simpa [origin,frame] using hj)
    have hEq := hFrame (order+j) (by simp [origin,frame]; omega)
    change 0 ≤ mem ((order : ℤ)+(j : ℤ)).toNat ∧ mem ((order : ℤ)+(j : ℤ)).toNat < (n : ℤ)
    rw [← Nat.cast_add,Int.toNat_natCast,hEq]
    exact hItem j hj'
  obtain ⟨final,hTrack,hBoth⟩ := goodReaderGatherLoop_initialized
    (origin := origin) (known := ready) (ready := ready) hLoop rfl
    (by intro i hi _; simp [origin,Function.update_of_ne,hi])
    (by simp [Expr.val]) Set.Subset.rfl (by simpa [origin,frame] using hOrd)
    (by simpa [origin,frame] using hKeys) hAddress (by intro z _; rfl)
    (by dsimp [origin]; simp; exact_mod_cast hPayload)
  have hh : ∀ i : ℤ, 0 ≤ i → i < n → (keys : ℤ)+i ∈ final ∧ (payload : ℤ)+i ∈ final := by
    simpa [origin,frame,Expr.val] using hBoth
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hRet trivial),
    fun i hi hj => (hh i hi hj).1,fun i hi hj => (hh i hi hj).2⟩


set_option maxHeartbeats 3000000 in
/-- Track the native reader-key publisher from digit decoding through
radix and the final two-column gather. -/
theorem oracleLightGoodReaderCatalogPublish_initialized
    {lim : Limits} {P : Program}
    {d t pDigits pBits pRadix pCount pCopy pGather n bits source digits powers order cnt keys payload : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (word : ℕ → Fin bits → Bool)
    (hDigitsCode : P[pDigits]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorGoodReaderCatalogGatherBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hSrc : source+n ≤ digits) (hPowers : powers+bits ≤ digits)
    (hDigitSpace : digits+n*bits ≤ order) (hOrder : order+2*n ≤ cnt)
    (hCnt : cnt+3 ≤ keys) (hKeys : keys+n ≤ payload) (hEnd : payload+n ≤ lim.space)
    (hRead : ∀ i < n, μ (source+i) = ((walshWordIndex bits (word i)).val : ℤ))
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hSrcLive : oracleLightDenseSpan ready source n)
    (h : Exec lim P d (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather)
      ⟨frame [n,source,digits,bits,powers,order,cnt,keys,payload],μ⟩ out t)
    (hDecode : ∀ middle work,
      Exec lim P (d+1) (selectorGoodReaderCatalogDigitsBody pBits)
        ⟨frame [n,source,digits,bits,powers],μ⟩ middle work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) (selectorGoodReaderCatalogDigitsBody pBits)
        ⟨frame [n,source,digits,bits,powers],μ⟩ middle work ready next ∧
      ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ next) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather)
      ⟨frame [n,source,digits,bits,powers,order,cnt,keys,payload],μ⟩ out t ready final ∧
      oracleLightDenseSpan final keys n ∧ oracleLightDenseSpan final payload n := by
  unfold selectorGoodReaderCatalogPublishBody at h ⊢
  cases h with | seq hFirst hRest =>
  have hSpec := selectorGoodReaderCatalogDigits_meets (d := d+1) word hDigitsCode hBitsCode
    hDepth hSpace hOne hWord (by omega) (by omega) (by omega) (Or.inr hSrc) (Or.inr hPowers) hRead hPow
  have hPost := oracleLightNativeCall_post (by simpa [frame,Expr.val] using hSpec) hFirst
  cases hFirst with | call hSafe hCode hDepth' hRun =>
  rw [hDigitsCode,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r₁,hTrackDigits,hDigits⟩ := hDecode _ _ (by simpa [frame,Expr.val] using hRun)
  cases hRest with | seq hSecond hThird =>
  cases hSecond with | call hSafe' hCode' hDepth'' hRun' =>
  rw [hRadixCode,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨r₂,hTrackRadix,hOrderLive,π,hPerm,hSeg⟩ := oracleLightGoodCatalogRadix_initialized
    word hCount hCopy (by omega) hSpace hDigitSpace hOrder (by omega) hDigits hPost.2.1
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRun')
  have hLen : π.length = n := hPerm.length_eq.trans List.length_range
  cases hThird with | call hSafe'' hCode'' hDepth''' hRun'' =>
  rw [hGather,Option.some.injEq] at hCode''
  cases hCode''
  obtain ⟨final,hTrackGather,hKeysLive,hPayloadLive⟩ := oracleLightGoodReaderCatalogGather_initialized
    (by simpa [Expr.val,frame,Function.update_of_ne] using hRun'')
    hOrderLive (fun i hi hj => hTrackRadix.keeps (hTrackDigits.keeps (hSrcLive i hi hj)))
    (by omega) (by omega) (by
      intro i hi
      have hh : i < π.length := by omega
      have hl : i < (π.map (fun (x : ℕ) => (x : ℤ))).length := by simpa using hh
      have hWord := hSeg.get (i := i) hl
      simp only [List.getElem_map] at hWord
      have hItem := List.mem_range.mp (hPerm.mem_iff.mp (List.getElem_mem hh))
      rw [hWord]
      exact ⟨by positivity,by exact_mod_cast hItem⟩)
  refine ⟨final,.seq (.call (r' := r₁) hSafe (by simp [OracleNativeExpressionReads])
    hDigitsCode hDepth' ?_) (.seq (.call (r' := r₂) hSafe' (by simp [OracleNativeExpressionReads])
      hRadixCode hDepth'' ?_) (.call hSafe'' (by simp [OracleNativeExpressionReads]) hGather hDepth''' ?_)),
      hKeysLive,hPayloadLive⟩
  · simpa [frame,Expr.val] using hTrackDigits
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrackRadix
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrackGather

end APSPResearch

end

/-! ### merged from `OracleLightPackedCoordinateInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A binary digit writes its destination in both control-flow branches. -/
theorem oracleLightSelectorLowPackedCoordinateBit_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowPackedCoordinateBitBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowPackedCoordinateBitBody a b t r ready ∧
      a.loc 2 ∈ ready := by
  unfold selectorLowPackedCoordinateBitBody at h ⊢
  cases h with
  | iteTrue hs hc h =>
    cases h with | store ha hv hf =>
    exact ⟨insert (a.loc 2) r,.iteTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) (.store ha hv hf trivial trivial),Set.mem_insert ..⟩
  | iteFalse hs hc h =>
    cases h with | seq hStore hSet =>
    cases hStore with | store ha hv hf =>
    cases hSet with | set hs' =>
    exact ⟨insert (a.loc 2) r,.iteFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) (.seq (.store ha hv hf trivial trivial)
      (.set hs' (by simp [OracleNativeExpressionReads]))),Set.mem_insert ..⟩

/-- Track the actual descending power loads and the strided digit stores. -/
theorem oracleLightSelectorLowPackedCoordinateLane_initialized
    {lim : Limits} {P : Program} {d t pBit dim powers dst : ℕ} {packed : ℤ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hPowers : OracleWalshInitializedRange r powers dim)
    (hExec : Exec lim P d (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [packed,dim,powers,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [packed,dim,powers,dst],μ⟩ out t r ready ∧
      ∀ i : ℤ, 0 ≤ i → i < dim → (dst : ℤ)+4*i ∈ ready := by
  let call := Stmt.call pBit [v 0,M (v 2 +' (v 1 -' (v 4 +' k 1))),v 3 +' k 4 *' v 4] 0
  let body := Stmt.while (v 4 <' v 1) (call ;; .set 4 (v 4 +' k 1))
  have hLoop {u : ℕ} {s : Stmt} {a b : State} (h : Exec lim P d s a b u)
      (hCode : s = body) (known : Set ℤ) (hLive : r ⊆ known)
      (hDim : a.loc 1 = dim) (hPow : a.loc 2 = powers) (hDst : a.loc 3 = dst)
      (hIndex : 0 ≤ a.loc 4)
      (hPrefix : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 → (dst : ℤ)+4*i ∈ known) :
      ∃ ready, OracleNativeInitializedExec lim P d s a b u known ready ∧
        ∀ i : ℤ, 0 ≤ i → i < dim → (dst : ℤ)+4*i ∈ ready := by
    clear hExec
    dsimp [body] at hCode
    induction h generalizing known with
    | @whileFalse dep a c step hs hc =>
      cases hCode
      refine ⟨known,.whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]),fun i hi hlt => hPrefix i hi ?_⟩
      change ¬ a.loc 4 < a.loc 1 at hc
      omega
    | @whileTrue dep a afterLoop _ _ _ _ _ hs hc hRound _ _ ih =>
      cases hCode
      have hLt : a.loc 4 < a.loc 1 := hc
      cases hRound with | seq hCall hInc =>
      dsimp [call] at hCall
      cases hCall with | @call _ _ digit _ _ _ _ cost hArgs hCode hDep hRun =>
      rw [hBit,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨written,hDigit,hCell⟩ := oracleLightSelectorLowPackedCoordinateBit_initialized hRun
      have hCell' : (dst : ℤ)+4*a.loc 4 ∈ written := by
        simpa [frame,Expr.val,Op.eval,hDst] using hCell
      cases hInc with | set hInc =>
      obtain ⟨ready,hTail,hAll⟩ := ih rfl written (hLive.trans hDigit.keeps)
        (by simp [Function.update_of_ne,hDim]) (by simp [Function.update_of_ne,hPow])
        (by simp [Function.update_of_ne,hDst]) (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
        (by
          intro i hi hlt
          simp [Expr.val,Op.eval,Function.update_of_ne] at hlt
          by_cases he : i = a.loc 4
          · rwa [he]
          · exact hDigit.keeps (hPrefix i hi (by omega)))
      refine ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq (.call (σ' := digit) hArgs ?_ hBit hDep hDigit) (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hAll⟩
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · trivial
      · refine ⟨⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩,?_⟩
        change a.loc 2+(a.loc 1-(a.loc 4+1)) ∈ known
        rw [hPow,hDim]
        exact hLive (hPowers _ (by omega) (by omega))
      · simp [OracleNativeExpressionReads]
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorLowPackedCoordinateLaneBody Stmt.for at hExec ⊢
  cases hExec with | seq hInit hRest =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hRest,hAll⟩ := hLoop hRest rfl r Set.Subset.rfl
    (by simp [frame,Function.update_of_ne]) (by simp [frame,Function.update_of_ne])
    (by simp [frame,Function.update_of_ne]) (by simp [Expr.val]) (by intro i hi hn; simp [Expr.val] at hn; omega)
  exact ⟨ready,.seq (.set hInit trivial) hRest,hAll⟩

/-- All four actual lane calls cover the interleaved coordinate buffer. -/
theorem oracleLightSelectorLowPackedCoordinateRows_initialized
    {lim : Limits} {P : Program} {d t pLane pBit dim powers dst : ℕ} {k0 k1 k2 k3 : ℤ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hPowers : OracleWalshInitializedRange r powers dim)
    (h : Exec lim P d (selectorLowPackedCoordinateRowsBody pLane)
      ⟨frame [k0,k1,k2,k3,dim,powers,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedCoordinateRowsBody pLane)
      ⟨frame [k0,k1,k2,k3,dim,powers,dst],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (4*(dim : ℤ)) := by
  unfold selectorLowPackedCoordinateRowsBody at h ⊢
  cases h with | seq h0 h =>
  cases h with | seq h1 h =>
  cases h with | seq h2 h3 =>
  cases h0 with | @call _ _ a0 _ _ _ _ t0 hA0 hC0 hD0 h0 =>
  cases h1 with | @call _ _ a1 _ _ _ _ t1 hA1 hC1 hD1 h1 =>
  cases h2 with | @call _ _ a2 _ _ _ _ t2 hA2 hC2 hD2 h2 =>
  cases h3 with | @call _ _ a3 _ _ _ _ t3 hA3 hC3 hD3 h3 =>
  rw [hLane,Option.some.injEq] at hC0 hC1 hC2 hC3
  cases hC0
  cases hC1
  cases hC2
  cases hC3
  have h0' : Exec lim P (d+1) (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [k0,dim,powers,dst],μ⟩ a0 t0 := by simpa [frame,Expr.val] using h0
  have h1' : Exec lim P (d+1) (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [k1,dim,powers,((dst+1 : ℕ) : ℤ)],a0.mem⟩ a1 t1 := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using h1
  have h2' : Exec lim P (d+1) (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [k2,dim,powers,((dst+2 : ℕ) : ℤ)],a1.mem⟩ a2 t2 := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using h2
  have h3' : Exec lim P (d+1) (selectorLowPackedCoordinateLaneBody pBit)
      ⟨frame [k3,dim,powers,((dst+3 : ℕ) : ℤ)],a2.mem⟩ a3 t3 := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using h3
  obtain ⟨r0,hr0,hL0⟩ := oracleLightSelectorLowPackedCoordinateLane_initialized hBit hPowers h0'
  obtain ⟨r1,hr1,hL1⟩ := oracleLightSelectorLowPackedCoordinateLane_initialized hBit
    (fun j hj hl => hr0.keeps (hPowers j hj hl)) h1'
  obtain ⟨r2,hr2,hL2⟩ := oracleLightSelectorLowPackedCoordinateLane_initialized hBit
    (fun j hj hl => hr1.keeps (hr0.keeps (hPowers j hj hl))) h2'
  obtain ⟨r3,hr3,hL3⟩ := oracleLightSelectorLowPackedCoordinateLane_initialized hBit
    (fun j hj hl => hr2.keeps (hr1.keeps (hr0.keeps (hPowers j hj hl)))) h3'
  refine ⟨r3,.seq (r' := r0) (.call (σ' := a0) hA0 (by simp [OracleNativeExpressionReads]) hLane hD0 ?_)
    (.seq (r' := r1) (.call (σ' := a1) hA1 (by simp [OracleNativeExpressionReads]) hLane hD1 ?_)
    (.seq (r' := r2) (.call (σ' := a2) hA2 (by simp [OracleNativeExpressionReads]) hLane hD2 ?_)
      (.call (σ' := a3) hA3 (by simp [OracleNativeExpressionReads]) hLane hD3 ?_))),?_⟩
  · simpa [frame,Expr.val] using hr0
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hr1
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hr2
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hr3
  · intro offset hn hl
    have hN : 0 ≤ offset/4 := by omega
    have hD : offset/4 < dim := by omega
    have h0 := hr3.keeps (hr2.keeps (hr1.keeps (hL0 _ hN hD)))
    have h1 := hr3.keeps (hr2.keeps (hL1 _ hN hD))
    have h2 := hr3.keeps (hL2 _ hN hD)
    have h3 := hL3 _ hN hD
    have hc : offset%4 = 0 ∨ offset%4 = 1 ∨ offset%4 = 2 ∨ offset%4 = 3 := by omega
    rcases hc with hc|hc|hc|hc
    · rwa [show (dst : ℤ)+offset = (dst : ℤ)+4*(offset/4) by omega]
    · rwa [show (dst : ℤ)+offset = (((dst+1 : ℕ) : ℤ))+4*(offset/4) by push_cast; omega]
    · rwa [show (dst : ℤ)+offset = (((dst+2 : ℕ) : ℤ))+4*(offset/4) by push_cast; omega]
    · rwa [show (dst : ℤ)+offset = (((dst+3 : ℕ) : ℤ))+4*(offset/4) by push_cast; omega]

/-- The packed window source initializes its power scratch before
decoding all four coordinate columns. -/
theorem oracleLightSelectorLowPackedWindowSource_initialized
    {lim : Limits} {P : Program} {d t pPower pRows pLane pBit dim powers dst : ℕ}
    {k0 k1 k2 k3 : ℤ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (h : Exec lim P d (selectorLowPackedWindowSourceBody pPower pRows)
      ⟨frame [k0,k1,k2,k3,dim,powers,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedWindowSourceBody pPower pRows)
      ⟨frame [k0,k1,k2,k3,dim,powers,dst],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (4*(dim : ℤ)) := by
  unfold selectorLowPackedWindowSourceBody at h ⊢
  cases h with | seq hP hR =>
  cases hP with | @call _ _ ap _ _ _ _ tp hPA hPC hPD hP =>
  cases hR with | @call _ _ ar _ _ _ _ tr hRA hRC hRD hR =>
  rw [hPower,Option.some.injEq] at hPC
  rw [hRows,Option.some.injEq] at hRC
  cases hPC
  cases hRC
  have hp : Exec lim P (d+1) powTableBody ⟨frame [powers,dim,2],μ⟩ ap tp := by
    simpa [frame,Expr.val] using hP
  obtain ⟨pr,hPr,hPrLive⟩ := oracleLightPowTable_initialized (r := r) hp
  have hr : Exec lim P (d+1) (selectorLowPackedCoordinateRowsBody pLane)
      ⟨frame [k0,k1,k2,k3,dim,powers,dst],ap.mem⟩ ar tr := by
    simpa [frame,Expr.val,Function.update_of_ne] using hR
  obtain ⟨ready,hReady,hLive⟩ := oracleLightSelectorLowPackedCoordinateRows_initialized
    hLane hBit (by intro i hi hl; simpa [frame] using hPrLive i hi (by simpa [frame] using hl)) hr
  refine ⟨ready,.seq (r' := pr) (.call (σ' := ap) hPA (by simp [OracleNativeExpressionReads])
    hPower hPD ?_) (.call (σ' := ar) hRA (by simp [OracleNativeExpressionReads]) hRows hRD ?_),hLive⟩
  · simpa [frame,Expr.val] using hPr
  · simpa [frame,Expr.val,Function.update_of_ne] using hReady

/-- The packed-source job reads just its initialized headers, row and key
record, then passes a fully initialized coordinate buffer to its gather. -/
theorem oracleLightSelectorLowSharedPackedSourceJob_initialized
    {lim : Limits} {P : Program} {d t pSource pPower pRows pLane pBit pJob
      context row dst keys powers src k : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {job : Stmt}
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hJob : P[pJob]? = some job)
    (hContext : 2 ≤ context)
    (hHeaderPow : μ (context-2) = (powers : ℤ))
    (hHeaderKeys : μ (context-1) = (keys : ℤ))
    (hRowSrc : μ (context+19*row) = (src : ℤ))
    (hRowDim : μ (context+19*row+3) = (k : ℤ))
    (hLivePow : (((context-2 : ℕ) : ℤ)) ∈ r) (hLiveKeys : (((context-1 : ℕ) : ℤ)) ∈ r)
    (hLiveRow : OracleWalshInitializedRange r (((context+19*row : ℕ) : ℤ)) 19)
    (hLivePacked : OracleWalshInitializedRange r (((keys+4*row : ℕ) : ℤ)) 4)
    (h : Exec lim P d (selectorLowSharedPackedSourceJobBody pSource pJob)
      ⟨frame [context,row,dst],μ⟩ out t)
    (hContinue : ∀ (mid after : State) prep work ready, r ⊆ ready →
      Exec lim P (d+1) (selectorLowPackedWindowSourceBody pPower pRows)
        ⟨frame [μ (keys+4*row),μ (keys+4*row+1),μ (keys+4*row+2),μ (keys+4*row+3),
          ((k+k : ℕ) : ℤ),powers,src],μ⟩ mid prep →
      OracleWalshInitializedRange ready src (4*((k+k : ℕ) : ℤ)) →
      Exec lim P (d+1) job ⟨frame [context,row,dst],mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [context,row,dst],mid.mem⟩ after work ready final ∧ (dst : ℤ) ∈ final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowSharedPackedSourceJobBody pSource pJob)
      ⟨frame [context,row,dst],μ⟩ out t r final ∧ (dst : ℤ) ∈ final := by
  have hH1 : ((context : ℤ)-1).toNat = context-1 := by omega
  have hH2 : ((context : ℤ)-2).toNat = context-2 := by omega
  have hS0 : ((context : ℤ)+19*(row : ℤ)).toNat = context+19*row := by omega
  have hS3 : ((context : ℤ)+19*(row : ℤ)+3).toNat = context+19*row+3 := by omega
  have hKey (j : ℤ) (hj : 0 ≤ j) :
      ((keys : ℤ)+4*(row : ℤ)+j).toNat = keys+4*row+j.toNat := by omega
  have hK0 : ((keys : ℤ)+4*(row : ℤ)).toNat = keys+4*row := by omega
  have hDim : (2 : ℤ)*(k : ℤ) = (((k+k : ℕ) : ℤ)) := by omega
  unfold selectorLowSharedPackedSourceJobBody at h ⊢
  cases h with | seq hs3 h =>
  cases h with | seq hs4 h =>
  cases h with | seq hs5 h =>
  cases h with | seq hs6 h =>
  cases h with | seq hPrep hGather =>
  cases hs3 with | set hs3 =>
  cases hs4 with | set hs4 =>
  cases hs5 with | set hs5 =>
  cases hs6 with | set hs6 =>
  cases hPrep with | @call _ _ mid _ _ _ _ prep hPrepArgs hPrepCode hPrepDep hPrep =>
  cases hGather with | @call _ _ after _ _ _ _ work hGatherArgs hGatherCode hGatherDep hGather =>
  rw [hSource,Option.some.injEq] at hPrepCode
  rw [hJob,Option.some.injEq] at hGatherCode
  cases hPrepCode
  cases hGatherCode
  have hPrep' : Exec lim P (d+1) (selectorLowPackedWindowSourceBody pPower pRows)
      ⟨frame [μ (keys+4*row),μ (keys+4*row+1),μ (keys+4*row+2),μ (keys+4*row+3),
        ((k+k : ℕ) : ℤ),powers,src],μ⟩ mid prep := by
    simpa (disch := decide) [frame,Expr.val,Op.eval,Function.update_of_ne,List.getElem?_cons_zero,Option.getD_some,hH1,hH2,hS0,hS3,hK0,hKey,
      hHeaderPow,hHeaderKeys,hRowSrc,hRowDim,hDim] using hPrep
  obtain ⟨ready,hInit,hRowsInit⟩ := oracleLightSelectorLowPackedWindowSource_initialized
    (r := r) hPower hRows hLane hBit hPrep'
  have hGather' : Exec lim P (d+1) job ⟨frame [context,row,dst],mid.mem⟩ after work := by
    simpa [frame,Expr.val,Function.update_of_ne] using hGather
  obtain ⟨final,hTrack,hDst⟩ := hContinue mid after prep work ready hInit.keeps hPrep' hRowsInit hGather'
  refine ⟨final,.seq (.set hs3 (by simp [OracleNativeExpressionReads])) (.seq (.set hs4 ?_)
    (.seq (.set hs5 ?_) (.seq (.set hs6 ?_)
      (.seq (r' := ready) (.call (σ' := mid) hPrepArgs ?_ hSource hPrepDep ?_)
        (.call (σ' := after) hGatherArgs (by simp [OracleNativeExpressionReads]) hJob hGatherDep ?_))))),hDst⟩
  · refine ⟨⟨trivial,trivial⟩,?_⟩
    change (context : ℤ)-2 ∈ r
    have he : (((context-2 : ℕ) : ℤ)) = (context : ℤ)-2 := by omega
    exact he ▸ hLivePow
  · refine ⟨⟨⟨trivial,trivial⟩,?_⟩,⟨trivial,trivial⟩⟩
    change (context : ℤ)-1 ∈ r
    have he : (((context-1 : ℕ) : ℤ)) = (context : ℤ)-1 := by omega
    exact he ▸ hLiveKeys
  · refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using
      hLiveRow 3 (by decide) (by decide)
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨trivial,?_⟩
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hH1,hHeaderKeys,Nat.cast_add,Nat.cast_mul] using
        hLivePacked 0 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hH1,hHeaderKeys,Nat.cast_add,Nat.cast_mul] using
        hLivePacked 1 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hH1,hHeaderKeys,Nat.cast_add,Nat.cast_mul] using
        hLivePacked 2 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hH1,hHeaderKeys,Nat.cast_add,Nat.cast_mul] using
        hLivePacked 3 (by decide) (by decide)
    · simp [OracleNativeExpressionReads]
    · trivial
    · refine ⟨trivial,?_⟩
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using
        hLiveRow 0 (by decide) (by decide)
  · simpa (disch := decide) [frame,Expr.val,Op.eval,Function.update_of_ne,List.getElem?_cons_zero,Option.getD_some,hH1,hH2,hS0,hS3,hK0,hKey,
      hHeaderPow,hHeaderKeys,hRowSrc,hRowDim,hDim] using hInit
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrack

/-- Expand the grouped job's packed window keys and connect their exact
decoded coordinates to the native canonical coefficient call. -/
theorem oracleLightSelectorLowCanonicalPackedSourceJob_initialized
    {lim : Limits} {P : Program} {d t pSource pPower pRows pLane pBit pJob context row dst
      keys powers M k base stride : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hContext : 2 ≤ context)
    (hHeaderPow : μ (context-2) = (powers : ℤ))
    (hHeaderKeys : μ (context-1) = (keys : ℤ))
    (hLivePow : (((context-2 : ℕ) : ℤ)) ∈ r) (hLiveKeys : (((context-1 : ℕ) : ℤ)) ∈ r)
    (hLiveRow : OracleWalshInitializedRange r (((context+19*row : ℕ) : ℤ)) 19)
    (hLivePacked : OracleWalshInitializedRange r (((keys+4*row : ℕ) : ℤ)) 4)
    (hRow : Seg μ (context+19*row) (A.args q side base stride))
    (hPacked : Seg μ (keys+4*row) (selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+9 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hFit : (((2^(k+k) : ℕ) : ℤ)) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcBase : q.src+3 ≤ lim.space)
    (hSep : Apart powers (k+k) q.src (4*(k+k))) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hRowSep : ∀ z < 19, Outside powers (k+k) (context+19*row+z) ∧
      Outside q.src (4*(k+k)) (context+19*row+z))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity)
    (hRoots : ∀ i : Fin q.terms, (((base+q.Offset side stride (q.outer i) : ℕ) : ℤ)) ∈ r)
    (h : Exec lim P d (selectorLowSharedPackedSourceJobBody pSource pJob)
      ⟨frame [context,row,dst],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowSharedPackedSourceJobBody pSource pJob)
      ⟨frame [context,row,dst],μ⟩ out t r final ∧ (dst : ℤ) ∈ final := by
  have src := hRow.get (i := 0) (by change 0 < 19; decide)
  have dim := hRow.get (i := 3) (by change 3 < 19; decide)
  have hSrcWord : μ (context+19*row) = (q.src : ℤ) := by
    simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs] using src
  have hDimWord : μ (context+19*row+3) = (k : ℤ) := by
    simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs] using dim
  refine oracleLightSelectorLowSharedPackedSourceJob_initialized hSource hPower hRows hLane hBit hJob
    hContext hHeaderPow hHeaderKeys hSrcWord hDimWord hLivePow hLiveKeys hLiveRow hLivePacked h ?_
  intro mid after prep work ready hKeep hPrep hCoordinates hRun
  have hKeys :
      [μ (keys+4*row),μ (keys+4*row+1),μ (keys+4*row+2),μ (keys+4*row+3)] =
        selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot := by
    unfold selectorLowPackedWindowSourceKeys
    simp only [List.cons.injEq,and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [selectorLowPackedWindowSourceKeys] using hPacked.get (i := 0) (by change 0 < 4; decide)
    · simpa [selectorLowPackedWindowSourceKeys] using hPacked.get (i := 1) (by change 1 < 4; decide)
    · simpa [selectorLowPackedWindowSourceKeys] using hPacked.get (i := 2) (by change 2 < 4; decide)
    · simpa [selectorLowPackedWindowSourceKeys] using hPacked.get (i := 3) (by change 3 < 4; decide)
  have hPrep' : Exec lim P (d+1) (selectorLowPackedWindowSourceBody pPower pRows)
      ⟨frame (selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot ++
        [((k+k : ℕ) : ℤ),powers,q.src]),μ⟩ mid prep := by rw [← hKeys]; exact hPrep
  have hStrideFit := selectorLowPackedWindowSource_meets (μ := μ) (d := d+1) q.inside q.cap q.group q.slot
    hSource hPower hRows hLane hBit (by omega) hSpace (by omega) hFit hPow hSrc hSrcBase hSep
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hStrideFit
  rw [hSource,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique hRef hPrep').1
  subst reference
  have hRow' : Seg mid.mem (context+19*row) (A.args q side base stride) := by
    intro j hj
    have hj' : j < 19 := hj
    exact (hPost.2 _ (hRowSep j hj').1 (hRowSep j hj').2).trans (hRow j hj)
  exact oracleLightSelectorLowCanonicalSharedRootJobSpec_initialized C A q side hSpace hSmall (by omega)
    hBase hSrc hSrcFlags hPost.1 hDegree hTerms
    (by simpa [Nat.cast_mul] using hCoordinates) (fun i => hKeep (hRoots i)) hRow'
    (fun i hi hl => hKeep (hLiveRow i hi hl)) hRun

end APSPResearch

end

/-! ### merged from `OracleLightPackedSourceSweepInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light
set_option maxHeartbeats 1600000 in
theorem oracleLightSelectorLowSharedPackedSourceSweep_initialized {lim : Limits} {P : Program}
    {d t entry pPacked pSource pPower pRows pLane pBit pJob jobs dst count powers keys base stride M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*count ≤ lim.space)
    (hKeys : keys+4*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin count, ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hRoots : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcBase : ∀ i, (request i).src+3 ≤ lim.space)
    (hSep : ∀ i, Apart powers (k+k) (request i).src (4*(k+k)))
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ i, ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst count z →
      Outside powers (k+k) z ∧ Outside (request i).src (4*(k+k)) z)
    (hPacked : ∀ i : Fin count, Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot))
    (hLivePow : (((jobs-2 : ℕ) : ℤ)) ∈ live)
    (hLiveKeys : (((jobs-1 : ℕ) : ℤ)) ∈ live)
    (hLiveKeyRows : ∀ i : Fin count, OracleWalshInitializedRange live (((keys+4*i.val : ℕ) : ℤ)) 4)
    (hLiveJobRows : ∀ i : Fin count, OracleWalshInitializedRange live (((jobs+19*i.val : ℕ) : ℤ)) 19)
    (hLiveRoots : OracleWalshInitializedRange live base (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride))
    (h : Exec lim P d (selectorLowOuterBlocksBody pPacked) ⟨frame [jobs,dst,count,1,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pPacked)
      ⟨frame [jobs,dst,count,1,0],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready dst count ∧
      t ≤ (155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+count*(1537*(k+k)+1113)+5 ∧
      (∀ i : Fin count, out.mem (dst+i.val) = (request i).value right raw) ∧
      SelectorLowSharedRootsLoaded right raw opposite base stride out.mem ∧
      ∀ z, keep z → out.mem z = μ z := by
  have hSem := selectorLowSharedPackedSourceSweep_meets right raw opposite C request keep A he hPackedJob
    hJob hSource hPower hRows hLane hBit hDepth hSpace hSmall hJobsBase hJobsFit hKeys hDst hRoot
    hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys hHeaderPow hHeaderKeys hKeepKeys hKeepRecord
    hPow hRoots hOpp hDegree hTerms hSum hSrc hSrcBase hSep hSrcFlags hKeepPrepare hPacked hRow
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  let rootSpan := (4^k*3^k)*(2^M*stride)
  let protect := fun z => keep z ∨ base ≤ z ∧ z < base+rootSpan
  have hSub (z : ℕ) (hz : protect z) : selectorLowCanonicalBatchKeep keep base rootSpan dst count z :=
    hz.elim Or.inl (fun hp => Or.inr (Or.inl hp))
  let B := A.restrictKeep hSub
  let stable := fun (mem : ℕ → ℤ) => ∀ z, protect z → mem z = μ z
  have hSweep := oracleLightSelectorLowOuterBlocksIndexed_initialized (r := live) (remaining := count)
    (context := jobs) (dst := dst) 1 stable hPackedJob h (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (fun _ _ => rfl)
  obtain ⟨ready,hTrack,hOutput,_⟩ := hSweep (by
    intro before after work ready hLive hStable j hj hCtx hIdx hAt hRun
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hArgs : [before.loc 0,before.loc 4,before.loc 1] = [(jobs : ℤ),↑j,↑(dst+j)] := by
      simp [hCtx,hIdx,hAt,Nat.cast_add]
    rw [hArgs] at hRun
    have hPowHeader := (hStable _ (Or.inl hKeepHeaderPow)).trans hHeaderPow
    have hKeysHeader := (hStable _ (Or.inl hKeepHeaderKeys)).trans hHeaderKeys
    have hPacked' : Seg before.mem (keys+4*j) (selectorLowPackedWindowSourceKeys q.inside q.cap q.group q.slot) := by
      intro b hb
      exact (hStable _ (Or.inl (hKeepKeys i b hb))).trans (hPacked i b hb)
    have hRow' : Seg before.mem (jobs+19*j) (B.args q right base stride) := by
      intro b hb
      exact (hStable _ (Or.inl (hKeepRecord i b hb))).trans (hRow i b hb)
    have hFit := selectorLowPackedSourceKeys_fit (by have := hDegree i; omega) hRoot hSpace
    have hRootCells (a : Fin q.terms) :
        (((base+q.Offset right stride (q.outer a) : ℕ) : ℤ)) ∈ ready := by
      have hOff := selectorLowRootWindowOffset_lt (q.normalRare right) (hDegree i)
        (selectorLowOuterWordRank (q.outer a)).isLt
      apply hLive
      simpa only [Nat.cast_add] using hLiveRoots (q.Offset right stride (q.outer a))
        (by positivity) (by exact_mod_cast hOff)
    obtain ⟨next,hJobTrack,hCell⟩ := oracleLightSelectorLowCanonicalPackedSourceJob_initialized C B q right
      hSource hPower hRows hLane hBit hJob hJobsBase hPowHeader hKeysHeader
      (hLive hLivePow) (hLive hLiveKeys) (fun a ha hl => hLive (hLiveJobRows i a ha hl))
      (fun a ha hl => hLive (hLiveKeyRows i a ha hl)) hRow' hPacked'
      hSpace (by omega) (by omega) hRoot hFit hPow (hSrc i) (hSrcBase i) (hSep i) (hSrcFlags i)
      (fun a ha => hKeepPrepare i _ (Or.inl (hKeepRecord i a ha))) (hDegree i) (hTerms i) hRootCells hRun
    have hRootMid := hRoots.frame (fun z hz hu => hStable z (Or.inr ⟨hz,hu⟩))
    have hNoDst : ¬ protect (dst+j) := by
      rintro (hp | hp)
      · exact hKeepDst j hj hp
      · unfold Apart at hRootDst
        change base ≤ dst+j ∧ dst+j < base+rootSpan at hp
        dsimp [rootSpan] at hp
        omega
    have hJobSem := selectorLowCanonicalPackedSourceJob_meets (d := d+1) C B q right raw opposite
      hPackedJob hJob hSource hPower hRows hLane hBit (by omega) hSpace hSmall (by omega)
      hNoDst hJobsBase (by omega) (by omega) hPowHeader hKeysHeader hPacked' hFit hPow (hSrc i)
      (hSrcBase i) (hSep i) (hSrcFlags i) (fun z hz => hKeepPrepare i z (hSub z hz))
      (fun a ha => Or.inl (hKeepRecord i a ha)) (fun z hz hu => Or.inr ⟨hz,hu⟩) hRootMid (hOpp i)
      hRoot (hDegree i) (hTerms i) (hSum i) hRow'
    obtain ⟨jobCode,hJobCode,jobRef,_,hJobRef,_,hFrame⟩ := hJobSem
    rw [hPackedJob,Option.some.injEq] at hJobCode
    subst jobCode
    have hEq := (oracleNativeExec_unique hJobRef hRun).1
    subst jobRef
    refine ⟨next,by rwa [hArgs],?_,fun z hz => (hFrame.2 z hz).trans (hStable z hz)⟩
    intro a ha hl
    have ha0 : a = 0 := by omega
    simpa [ha0,hAt,Nat.cast_add] using hCell)
  exact ⟨ready,hTrack,by simpa [frame] using hOutput,hTime,hPost⟩

set_option maxHeartbeats 1600000 in
/-- The actual packed panel computation produces its shared roots once,
then executes the packed-coordinate coefficient sweep at the verified cost. -/
theorem oracleLightSelectorLowSharedPackedSourceBatch_initialized {lim : Limits} {P : Program}
    {d t entry pBins pSweep context binTime pPacked pSource pPower pRows pLane pBit pJob jobs dst count powers keys base stride M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {bins : Stmt}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pSweep))
    (hSweep : P[pSweep]? = some (selectorLowOuterBlocksBody pPacked))
    (hPackedJob : P[pPacked]? = some (selectorLowSharedPackedSourceJobBody pSource pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSource : P[pSource]? = some (selectorLowPackedWindowSourceBody pPower pRows))
    (hPower : P[pPower]? = some powTableBody)
    (hRows : P[pRows]? = some (selectorLowPackedCoordinateRowsBody pLane))
    (hLane : P[pLane]? = some (selectorLowPackedCoordinateLaneBody pBit))
    (hBit : P[pBit]? = some selectorLowPackedCoordinateBitBody)
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsBase : 2 ≤ jobs) (hJobsFit : jobs+19*count ≤ lim.space)
    (hKeys : keys+4*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hKeepHeaderPow : keep (jobs-2)) (hKeepHeaderKeys : keep (jobs-1))
    (hHeaderPow : μ (jobs-2) = (powers : ℤ)) (hHeaderKeys : μ (jobs-1) = (keys : ℤ))
    (hKeepKeys : ∀ i : Fin count, ∀ j < 4, keep (keys+4*i.val+j))
    (hKeepRecord : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hPow : powers+(k+k) ≤ lim.space)
    (hBins : Meets lim P pBins (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ binTime
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z))
    (hBinsCode : P[pBins]? = some bins)
    (hBinsLive : ∀ mid work,
      Exec lim P (d+1) bins
        ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) bins
        ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid work live ready ∧
        OracleWalshInitializedRange ready base (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcBase : ∀ i, (request i).src+3 ≤ lim.space)
    (hSep : ∀ i, Apart powers (k+k) (request i).src (4*(k+k)))
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hKeepPrepare : ∀ i, ∀ z, selectorLowCanonicalBatchKeep keep base
        ((4^k*3^k)*(2^M*stride)) dst count z →
      Outside powers (k+k) z ∧ Outside (request i).src (4*(k+k)) z)
    (hPacked : ∀ i : Fin count, Seg μ (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot))
    (hLivePow : (((jobs-2 : ℕ) : ℤ)) ∈ live)
    (hLiveKeys : (((jobs-1 : ℕ) : ℤ)) ∈ live)
    (hLiveKeyRows : ∀ i : Fin count, OracleWalshInitializedRange live (((keys+4*i.val : ℕ) : ℤ)) 4)
    (hLiveJobRows : ∀ i : Fin count, OracleWalshInitializedRange live (((jobs+19*i.val : ℕ) : ℤ)) 19)
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride))
    (h : Exec lim P d (selectorLowSharedRootsBatchBody pBins pSweep)
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSharedRootsBatchBody pBins pSweep)
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready dst count ∧
      t ≤ binTime+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+count*(1537*(k+k)+1113)+5)+40 ∧
      (∀ i : Fin count, out.mem (dst+i.val) = (request i).value right raw) ∧
      SelectorLowSharedRootsLoaded right raw opposite base stride out.mem ∧
      ∀ z, keep z → out.mem z = μ z := by
  have hSem := selectorLowSharedPackedSourceBatch_meets right raw opposite C request keep A he hSweep hPackedJob
    hJob hSource hPower hRows hLane hBit hDepth hSpace hSmall hJobsBase hJobsFit hKeys hDst hRoot
    hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys hHeaderPow hHeaderKeys hKeepKeys hKeepRecord
    hPow hBins hOpp hDegree hTerms hSum hSrc hSrcBase hSep hSrcFlags hKeepPrepare hPacked hRow
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  unfold selectorLowSharedRootsBatchBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ firstTime hFirstArgs hFirstCode hFirstDep hFirst =>
  rw [hBinsCode,Option.some.injEq] at hFirstCode
  cases hFirstCode
  have hFirst' : Exec lim P (d+1) bins
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid firstTime := by
    simpa [frame,Expr.val] using hFirst
  obtain ⟨rootLive,hRootRun,hRootLive⟩ := hBinsLive mid firstTime hFirst'
  obtain ⟨binCode,hBinCode,binRef,_,hBinRef,_,hBinPost⟩ := hBins
  rw [hBinsCode,Option.some.injEq] at hBinCode
  subst binCode
  have hBinEq := (oracleNativeExec_unique hBinRef hFirst').1
  subst binRef
  cases hSecond with | @call _ _ after _ _ _ _ secondTime hSecondArgs hSecondCode hSecondDep hSecond =>
  rw [hSweep,Option.some.injEq] at hSecondCode
  cases hSecondCode
  have hSecond' : Exec lim P (d+1) (selectorLowOuterBlocksBody pPacked)
      ⟨frame [jobs,dst,count,1,0],mid.mem⟩ after secondTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hSecond
  have hPacked' (i : Fin count) : Seg mid.mem (keys+4*i.val)
      (selectorLowPackedWindowSourceKeys (request i).inside (request i).cap (request i).group (request i).slot) := by
    intro j hj
    exact (hBinPost.2 _ (hKeepKeys i j hj)).trans (hPacked i j hj)
  have hRow' (i : Fin count) : Seg mid.mem (jobs+19*i.val) (A.args (request i) right base stride) := by
    intro j hj
    exact (hBinPost.2 _ (hKeepRecord i j hj)).trans (hRow i j hj)
  obtain ⟨ready,hTrack,hOut,_⟩ := oracleLightSelectorLowSharedPackedSourceSweep_initialized
    right raw opposite C request keep A hSweep hPackedJob hJob hSource hPower hRows hLane hBit (by omega)
    hSpace hSmall hJobsBase hJobsFit hKeys hDst hRoot hRootDst hKeepDst hKeepHeaderPow hKeepHeaderKeys
    ((hBinPost.2 _ hKeepHeaderPow).trans hHeaderPow) ((hBinPost.2 _ hKeepHeaderKeys).trans hHeaderKeys)
    hKeepKeys hKeepRecord hPow hBinPost.1 hOpp hDegree hTerms hSum hSrc hSrcBase hSep hSrcFlags hKeepPrepare
    hPacked' (hRootRun.keeps hLivePow) (hRootRun.keeps hLiveKeys)
    (fun i j hj hl => hRootRun.keeps (hLiveKeyRows i j hj hl))
    (fun i j hj hl => hRootRun.keeps (hLiveJobRows i j hj hl)) hRootLive hRow' hSecond'
  refine ⟨ready,.seq (r' := rootLive)
    (.call (σ' := mid) hFirstArgs (by simp [OracleNativeExpressionReads]) hBinsCode hFirstDep ?_)
    (.call (σ' := after) hSecondArgs (by simp [OracleNativeExpressionReads]) hSweep hSecondDep ?_),
      hOut,hTime,hPost⟩
  · simpa [frame,Expr.val] using hRootRun
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrack

end APSPResearch

end

/-! ### merged from `OracleLightPackedKeyInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem packedKeyReadLoop_initialized
    {lim : Limits} {P : Program} {d t bound : ℕ} {a b : State} {r : Set ℤ} {s : Stmt} {value : Expr}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v bound) (.set 3 value ;; .set 4 (v 4 +' k 1)))
    (hStart : 0 ≤ a.loc 4)
    (hRead : ∀ next : State, (∀ j < 3, next.loc j = a.loc j) →
      0 ≤ next.loc 4 → next.loc 4 < next.loc bound → OracleNativeExpressionReads next r value) :
    OracleNativeInitializedExec lim P d s a b t r r := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
  | @whileTrue dep a next _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hlt : a.loc 4 < a.loc bound := hc
    cases hRound with | seq hValue hInc =>
    cases hValue with | set hValue =>
    cases hInc with | set hInc =>
    refine .whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
      (.seq (.set hValue (hRead a (fun _ _ => rfl) hStart hlt))
        (.set hInc (by simp [OracleNativeExpressionReads]))) ?_
    apply ih rfl
    · simp [Expr.val,Op.eval,Function.update_of_ne]
      omega
    · intro later hLoc hIndex hEnd
      exact hRead later (fun j hj => (hLoc j hj).trans (by
        simp [Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 4 by omega)]))
        hIndex hEnd
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The packed key rank routine reads only the declared radix and digit
intervals and writes no heap cells. -/
theorem oracleLightSelectorKeyRank_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hRadices : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (hDigits : OracleWalshInitializedRange r (a.loc 2) (a.loc 0))
    (h : Exec lim P d selectorKeyRankBody a b t) :
    OracleNativeInitializedExec lim P d selectorKeyRankBody a b t r r := by
  unfold selectorKeyRankBody Stmt.for at h ⊢
  cases h with | seq hZero h =>
  cases hZero with | set hZero =>
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  refine .seq (.set hZero trivial) (.seq (.seq (.set hIdx trivial) ?_) (.set hRet trivial))
  refine packedKeyReadLoop_initialized hLoop rfl (by simp [Expr.val]) ?_
  intro s hLoc hi hl
  have h0 := hLoc 0 (by decide)
  have h1 := hLoc 1 (by decide)
  have h2 := hLoc 2 (by decide)
  simp [Function.update_of_ne] at h0 h1 h2
  change s.loc 4 < s.loc 0 at hl
  rw [h0] at hl
  refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
  · simpa [Expr.val,Op.eval,h1] using hRadices _ hi hl
  · simpa [Expr.val,Op.eval,h2] using hDigits _ hi hl

/-- The masked anchor routine reads the live label and inside-mask
intervals and writes no heap cells. -/
theorem oracleLightSelectorLowMaskedAnchorLane_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hLabels : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hWindow : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (h : Exec lim P d selectorLowMaskedAnchorLaneBody a b t) :
    OracleNativeInitializedExec lim P d selectorLowMaskedAnchorLaneBody a b t r r := by
  unfold selectorLowMaskedAnchorLaneBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  refine .seq (.seq (.set hIdx trivial) ?_) (.set hRet trivial)
  refine packedKeyReadLoop_initialized hLoop rfl (by simp [Expr.val]) ?_
  intro s hLoc hi hl
  have h0 := hLoc 0 (by decide)
  have h1 := hLoc 1 (by decide)
  have h2 := hLoc 2 (by decide)
  simp [Function.update_of_ne] at h0 h1 h2
  change s.loc 4 < s.loc 2 at hl
  rw [h2] at hl
  refine ⟨⟨trivial,trivial⟩,⟨⟨⟨trivial,trivial⟩,?_⟩,⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩⟩⟩
  · simpa [Expr.val,Op.eval,h0] using hLabels _ hi hl
  · simpa [Expr.val,Op.eval,h1] using hWindow _ hi hl

/-- The sparse slot routine reads each authenticated site and then the
power selected by that site. -/
theorem oracleLightSelectorLowSparseSlotKey_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hSites : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hPowers : OracleWalshInitializedRange r (a.loc 3) (a.loc 2))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 1 →
      0 ≤ a.mem (a.loc 0+i).toNat ∧ a.mem (a.loc 0+i).toNat < a.loc 2)
    (h : Exec lim P d selectorLowSparseSlotKeyBody a b t) :
    OracleNativeInitializedExec lim P d selectorLowSparseSlotKeyBody a b t r r := by
  let body := Stmt.while (v 5 <' v 1)
    ((.set 6 (M (v 0 +' v 5)) ;;
      .set 4 (v 4 +' M (v 3 +' (v 2 -' k 1 -' v 6)))) ;; .set 5 (v 5 +' k 1))
  have hLoop {time : ℕ} {s : Stmt} {first last : State} (run : Exec lim P d s first last time)
      (hCode : s = body) (hIndex : 0 ≤ first.loc 5)
      (hLoc : ∀ j < 4, first.loc j = a.loc j) (hMem : first.mem = a.mem) :
      OracleNativeInitializedExec lim P d s first last time r r := by
    clear h
    dsimp [body] at hCode
    induction run with
    | whileFalse hs hc =>
      cases hCode
      exact .whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
    | @whileTrue dep first next _ _ _ _ _ hs hc hRound _ _ ih =>
      cases hCode
      have hLt : first.loc 5 < first.loc 1 := hc
      have h0 := hLoc 0 (by decide)
      have h1 := hLoc 1 (by decide)
      have h2 := hLoc 2 (by decide)
      have h3 := hLoc 3 (by decide)
      rw [h1] at hLt
      have hSiteLive : first.loc 0+first.loc 5 ∈ r := by
        rw [h0]
        exact hSites _ hIndex hLt
      have hSite := hValues _ hIndex hLt
      cases hRound with | seq hRead hInc =>
      cases hRead with | seq hSiteRead hPowerRead =>
      cases hSiteRead with | set hSiteSafe =>
      cases hPowerRead with | set hPowerSafe =>
      cases hInc with | set hInc =>
      refine .whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq (.seq (.set hSiteSafe ⟨⟨trivial,trivial⟩,hSiteLive⟩) (.set hPowerSafe ?_))
          (.set hInc (by simp [OracleNativeExpressionReads]))) ?_
      · refine ⟨trivial,⟨⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,?_⟩⟩
        simp [Expr.val,Op.eval,Function.update_of_ne,h0,h2,h3,hMem]
        exact hPowers _ (by omega) (by omega)
      · apply ih rfl
        · simp [Expr.val,Op.eval,Function.update_of_ne]
          omega
        · intro j hj
          simpa [Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega),
            Function.update_of_ne (show j ≠ 6 by omega)] using hLoc j hj
        · exact hMem
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorLowSparseSlotKeyBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hWhile =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  refine .seq (.seq (.set hIdx trivial) (hLoop hWhile rfl (by simp [Expr.val]) ?_ rfl)) (.set hRet trivial)
  intro j hj
  simp [Function.update_of_ne (show j ≠ 5 by omega)]

private def packedKeyReadOnly : Stmt → Bool
  | .skip | .set _ _ => true
  | .seq x y | .ite _ x y => packedKeyReadOnly x && packedKeyReadOnly y
  | .while _ x => packedKeyReadOnly x
  | .store _ _ | .call _ _ _ => false

private theorem packedKeyReadOnly_keeps
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {s : Stmt}
    (h : Exec lim P d s a b t) (hReadOnly : packedKeyReadOnly s = true) :
    b.mem = a.mem := by
  induction h with
  | skip | set | whileFalse => rfl
  | store | call => cases hReadOnly
  | seq _ _ i₁ i₂ =>
    simp only [packedKeyReadOnly,Bool.and_eq_true] at hReadOnly
    exact (i₂ hReadOnly.2).trans (i₁ hReadOnly.1)
  | iteTrue _ _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp hReadOnly).1
  | iteFalse _ _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp hReadOnly).2
  | whileTrue _ _ _ _ i₁ i₂ =>
    exact (i₂ hReadOnly).trans (i₁ hReadOnly)

/-- The packed key producer tracks every rank, sparse slot and anchor
call and initializes the four-word key record. -/
theorem oracleLightSelectorLowPackedKeyProducer_initialized
    {lim : Limits} {P : Program} {d t pRank pSlot pMasked pEmit : ℕ} {a b : State} {r : Set ℤ}
    (hRank : P[pRank]? = some selectorKeyRankBody) (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hK : 0 ≤ a.loc 5)
    (hA : OracleWalshInitializedRange r (a.loc 0) (2*a.loc 5))
    (hB : OracleWalshInitializedRange r (a.loc 1) (2*a.loc 5))
    (hWindow : OracleWalshInitializedRange r (a.loc 2) (2*a.loc 5))
    (hSites : OracleWalshInitializedRange r (a.loc 3) (a.loc 4))
    (hPowers : OracleWalshInitializedRange r (a.loc 6) (2*a.loc 5+1))
    (hRadices : OracleWalshInitializedRange r (a.loc 7) (2*a.loc 5))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      0 ≤ a.mem (a.loc 3+i).toNat ∧ a.mem (a.loc 3+i).toNat < 2*a.loc 5)
    (h : Exec lim P d (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 8) 4 := by
  have hLower {addr : ℤ} (hs : OracleWalshInitializedRange r addr (2*a.loc 5)) :
      OracleWalshInitializedRange r addr (a.loc 5) :=
    fun i hi hl => hs i hi (by omega)
  have hUpper {addr : ℤ} (hs : OracleWalshInitializedRange r addr (2*a.loc 5)) :
      OracleWalshInitializedRange r (addr+a.loc 5) (a.loc 5) :=
    fun i hi hl => by simpa [add_assoc] using hs (a.loc 5+i) (by omega) (by omega)
  have hPowerSpan : OracleWalshInitializedRange r (a.loc 6) (2*a.loc 5) :=
    fun i hi hl => hPowers i hi (by omega)
  unfold selectorLowPackedKeyProducerBody at h ⊢
  cases h with | seq hR0 h =>
  cases h with | seq hSl h =>
  cases h with | seq hR1 h =>
  cases h with | seq hM0 h =>
  cases h with | seq hM1 h =>
  cases h with | seq hR2 h =>
  cases h with | seq hJoin hE =>
  cases hR0 with | @call _ _ r0 _ _ _ _ t0 hA0 hC0 hD0 hR0 =>
  cases hSl with | @call _ _ sl _ _ _ _ ts hAS hCS hDS hSl =>
  cases hR1 with | @call _ _ r1 _ _ _ _ t1 hA1 hC1 hD1 hR1 =>
  cases hM0 with | @call _ _ m0 _ _ _ _ tm0 hAM0 hCM0 hDM0 hM0 =>
  cases hM1 with | @call _ _ m1 _ _ _ _ tm1 hAM1 hCM1 hDM1 hM1 =>
  cases hR2 with | @call _ _ r2 _ _ _ _ t2 hA2 hC2 hD2 hR2 =>
  cases hJoin with | set hJoin =>
  cases hE with | @call _ _ eo _ _ _ _ te hAE hCE hDE hE =>
  rw [hRank,Option.some.injEq] at hC0 hC1 hC2
  rw [hSlot,Option.some.injEq] at hCS
  rw [hMasked,Option.some.injEq] at hCM0 hCM1
  rw [hEmit,Option.some.injEq] at hCE
  cases hC0
  cases hCS
  cases hC1
  cases hCM0
  cases hCM1
  cases hC2
  cases hCE
  have hr0 := oracleLightSelectorKeyRank_initialized
    (by simpa [frame,Expr.val,Op.eval] using hRadices)
    (by simpa [frame,Expr.val,Op.eval] using hWindow) hR0
  have hm := packedKeyReadOnly_keeps hR0 (by decide)
  have hsl := oracleLightSelectorLowSparseSlotKey_initialized
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hSites)
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hPowerSpan)
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hm] using hValues) hSl
  have hr1 := oracleLightSelectorKeyRank_initialized
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLower hRadices)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLower hA) hR1
  have hm0 := oracleLightSelectorLowMaskedAnchorLane_initialized
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hUpper hA)
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hUpper hWindow) hM0
  have hm1 := oracleLightSelectorLowMaskedAnchorLane_initialized
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLower hB)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLower hWindow) hM1
  have hr2 := oracleLightSelectorKeyRank_initialized
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hLower hRadices)
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hUpper hB) hR2
  unfold selectorLowPackedKeyEmitBody at hE
  obtain ⟨ready,he,hSpan⟩ := oracleLightArenaEmit_initialized (r := r) hE (by decide)
  refine ⟨ready,.seq (.call hA0 (by simp [OracleNativeExpressionReads]) hRank hD0 hr0)
    (.seq (.call hAS (by simp [OracleNativeExpressionReads]) hSlot hDS hsl)
    (.seq (.call hA1 (by simp [OracleNativeExpressionReads]) hRank hD1 hr1)
    (.seq (.call hAM0 (by simp [OracleNativeExpressionReads]) hMasked hDM0 hm0)
    (.seq (.call hAM1 (by simp [OracleNativeExpressionReads]) hMasked hDM1 hm1)
    (.seq (.call hA2 (by simp [OracleNativeExpressionReads]) hRank hD2 hr2)
    (.seq (.set hJoin ?_) (.call hAE (by simp [OracleNativeExpressionReads]) hEmit hDE he))))))),?_⟩
  · refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hPowers (a.loc 5) hK (by omega)
  · intro i hi hl
    simpa [frame,Expr.val,Function.update_of_ne] using hSpan i hi hl

/-- The packed key row loader authenticates its eight input fields before
running the concrete key producer against the live label and site data. -/
theorem oracleLightSelectorLowPackedKeyJob_initialized
    {lim : Limits} {P : Program} {d t pKeys pRank pSlot pMasked pEmit context row dst k powers radices : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (q : SelectorLowPackedKeyInput k)
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody) (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hContext : OracleWalshInitializedRange r (((context+8*row : ℕ) : ℤ)) 8)
    (hRow : Seg μ (context+8*row) (q.args powers radices))
    (hA : OracleWalshInitializedRange r q.labelsA (((k+k : ℕ) : ℤ)))
    (hB : OracleWalshInitializedRange r q.labelsB (((k+k : ℕ) : ℤ)))
    (hWindow : OracleWalshInitializedRange r q.window (((k+k : ℕ) : ℤ)))
    (hSites : OracleWalshInitializedRange r q.sites q.slots)
    (hPowers : OracleWalshInitializedRange r powers (((k+k+1 : ℕ) : ℤ)))
    (hRadices : OracleWalshInitializedRange r radices (((k+k : ℕ) : ℤ)))
    (hLoaded : q.Loaded μ)
    (h : Exec lim P d (selectorLowPackedKeyJobBody pKeys) ⟨frame [context,row,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedKeyJobBody pKeys)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst 4 := by
  unfold selectorLowPackedKeyJobBody at h ⊢
  cases h with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ keyOut _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hKeys,Option.some.injEq] at hCode
  cases hCode
  let keysInput : List Expr := (List.range 9).map fun j => if j = 8 then v 2 else M (v 3 +' Light.k j)
  let caller := State.mk (Function.update (frame [context,row,dst]) 3 ((context : ℤ)+8*row)) μ
  have hArgsEq : keysInput.map (·.val caller) = selectorLowPackedKeyJobArgs μ context row dst := by
    simp only [keysInput,selectorLowPackedKeyJobArgs,List.map_map]
    apply List.map_congr_left
    intro j _
    by_cases hJ : j = 8
    · simp [hJ,caller,frame,Expr.val,Function.update_of_ne]
    · have hAddr : ((context : ℤ)+8*row+j).toNat = context+8*row+j := by omega
      simp [hJ,caller,Expr.val,Op.eval,hAddr]
  have hRun' : Exec lim P (d+1) (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit)
      ⟨frame (keysInput.map (·.val caller)),μ⟩ keyOut work := hRun
  rw [hArgsEq,selectorLowPackedKeyJobArgs_of_seg q hRow] at hRun'
  have hDim : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  obtain ⟨ready,hTrack,hSpan⟩ := oracleLightSelectorLowPackedKeyProducer_initialized hRank hSlot hMasked hEmit
    (by simp [frame]) (by simpa [frame,hDim] using hA) (by simpa [frame,hDim] using hB)
    (by simpa [frame,hDim] using hWindow) (by simpa [frame] using hSites)
    (by simpa [frame,hDim] using hPowers) (by simpa [frame,hDim] using hRadices) (by
      intro i hi hl
      simp [frame,hDim] at hl ⊢
      let j : Fin q.slots := ⟨i.toNat,by omega⟩
      have hJ : ((j.val : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi
      have hAddress : ((q.sites : ℤ)+i).toNat = q.sites+j.val := by rw [← hJ]; norm_cast
      rw [hAddress,hLoaded.2 j]
      exact ⟨by positivity,by exact_mod_cast ((selectorLowSparseSlotSites q.slot q.enumerate) j).isLt⟩) hRun'
  refine ⟨ready,.seq (.set hSet (by simp [OracleNativeExpressionReads]))
    (.call (σ' := keyOut) hArgs ?_ hKeys hDepth ?_),by simpa [frame] using hSpan⟩
  · intro e he
    change e ∈ keysInput at he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    by_cases hLast : j = 8
    · simp [hLast,OracleNativeExpressionReads]
    · simp only [hLast,ite_false]
      refine ⟨⟨trivial,trivial⟩,?_⟩
      have hj' := List.mem_range.mp hj
      simp only [Expr.val,Op.eval,Function.update_self]
      change (context : ℤ)+8*(row : ℤ)+(j : ℤ) ∈ r
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hContext j (by positivity) (by omega)
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame (keysInput.map (·.val caller)),μ⟩ _ _ _ _
    rwa [hArgsEq,selectorLowPackedKeyJobArgs_of_seg q hRow]

set_option maxHeartbeats 1500000 in
theorem oracleLightSelectorLowCanonicalPackedKeyBatch_initialized {lim : Limits} {P : Program}
    {d t entry pJob pKeys pRank pSlot pMasked pEmit context base count k powers radices : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (request : Fin count → SelectorLowPackedKeyInput k) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pKeys))
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+2 < lim.depth)
    (hContext : context+8*count ≤ lim.space) (hTable : base+4*count ≤ lim.space)
    (hPowers : powers+(k+k)+1 ≤ lim.space) (hRadices : radices+(k+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hKeepOut : ∀ z, keep z → Outside base (4*count) z)
    (hKeepRecord : ∀ i : Fin count, ∀ j<8, keep (context+8*i.val+j))
    (hKeepInput : ∀ i z, (request i).InputCell z → keep z)
    (hKeepPowers : ∀ j ≤ k+k, keep (powers+j))
    (hKeepRadices : ∀ j < k+k, keep (radices+j))
    (hLoaded : ∀ i, (request i).Loaded μ)
    (hRow : ∀ i : Fin count, Seg μ (context+8*i.val) ((request i).args powers radices))
    (hInputFit : ∀ i, (request i).Fits lim)
    (hPowerRead : ∀ j ≤ k+k, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hLiveRecords : ∀ i : Fin count, OracleWalshInitializedRange live (((context+8*i.val : ℕ) : ℤ)) 8)
    (hLiveA : ∀ i, OracleWalshInitializedRange live (request i).labelsA (((k+k : ℕ) : ℤ)))
    (hLiveB : ∀ i, OracleWalshInitializedRange live (request i).labelsB (((k+k : ℕ) : ℤ)))
    (hLiveWindow : ∀ i, OracleWalshInitializedRange live (request i).window (((k+k : ℕ) : ℤ)))
    (hLiveSites : ∀ i, OracleWalshInitializedRange live (request i).sites (request i).slots)
    (hLivePowers : OracleWalshInitializedRange live powers (((k+k+1 : ℕ) : ℤ)))
    (hLiveRadices : OracleWalshInitializedRange live radices (((k+k : ℕ) : ℤ)))
    (hRadixRead : ∀ j < k+k, μ (radices+j) = 2)
    (h : Exec lim P d (selectorLowOuterBlocksBody pJob) ⟨frame [context,base,count,4,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,base,count,4,0],μ⟩ out t live ready ∧ OracleWalshInitializedRange ready base (4*(count : ℤ)) ∧
      t ≤ selectorLowCanonicalPackedKeyBatchTime request ∧
      (∀ i : Fin count, Seg out.mem (base+4*i.val) (request i).keys) ∧
      ∀ z, keep z → out.mem z = μ z := by
  have hSem := selectorLowCanonicalPackedKeyBatch_meets request keep he hJob hKeys hRank hSlot hMasked
    hEmit hDepth hContext hTable hPowers hRadices hSpace hSmall hFit hKeepOut hKeepRecord
    hKeepInput hKeepPowers hKeepRadices hLoaded hRow hInputFit hPowerRead hRadixRead
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  let stable := fun (mem : ℕ → ℤ) => ∀ z, keep z → mem z = μ z
  have hSweep := oracleLightSelectorLowOuterBlocksIndexed_initialized (r := live) (remaining := count)
    (context := context) (dst := base) 4 stable hJob h (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (fun _ _ => rfl)
  obtain ⟨ready,hTrack,hOutput,_⟩ := hSweep (by
    intro before after work ready hLive hStable j hj hCtx hIdx hDst hRun
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hArgs : [before.loc 0,before.loc 4,before.loc 1] = [(context : ℤ),↑j,↑(base+4*j)] := by
      simp [hCtx,hIdx,hDst,Nat.cast_add,Nat.cast_mul,mul_comm]
    rw [hArgs] at hRun
    have hRow' : Seg before.mem (context+8*j) (q.args powers radices) := by
      intro c hc
      exact (hStable _ (hKeepRecord i c hc)).trans (hRow i c hc)
    have hNow := (hLoaded i).frame (fun z hz => hStable z (hKeepInput i z hz))
    have hP' (c : ℕ) (hc : c≤k+k) : before.mem (powers+c) = ((2^c : ℕ) : ℤ) :=
      (hStable _ (hKeepPowers c hc)).trans (hPowerRead c hc)
    have hR' (c : ℕ) (hc : c<k+k) : before.mem (radices+c) = 2 :=
      (hStable _ (hKeepRadices c hc)).trans (hRadixRead c hc)
    obtain ⟨next,hKeyTrack,hKeySpan⟩ := oracleLightSelectorLowPackedKeyJob_initialized
      q hKeys hRank hSlot hMasked hEmit (fun c hc hl => hLive (hLiveRecords i c hc hl)) hRow'
      (fun c hc hl => hLive (hLiveA i c hc hl)) (fun c hc hl => hLive (hLiveB i c hc hl))
      (fun c hc hl => hLive (hLiveWindow i c hc hl)) (fun c hc hl => hLive (hLiveSites i c hc hl))
      (fun c hc hl => hLive (hLivePowers c hc hl)) (fun c hc hl => hLive (hLiveRadices c hc hl))
      hNow hRun
    obtain ⟨hA,hB,hWindow,hSites⟩ := hInputFit i
    have hProducer := selectorLowPackedKeyProducer_meets (d := d+2) (μ := before.mem) (dst := base+4*j)
      q.inside q.cap q.labels q.slot q.enumerate hKeys hRank hSlot hMasked hEmit hDepth hSpace hSmall
      hA hB hWindow hSites hPowers hRadices (by omega) hFit hNow.1 hNow.2 hP' hR'
    have hKeySem := selectorLowPackedKeyJob_meets (d := d+1) (dst := base+4*j) (context := context) (row := j)
      hJob (by omega) (by omega) (by omega) hSpace
      (by rw [selectorLowPackedKeyJobArgs_of_seg q hRow']; exact hProducer)
    obtain ⟨jobCode,hJobCode,jobRef,_,hJobRef,_,hKeep⟩ := hKeySem
    rw [hJob,Option.some.injEq] at hJobCode
    subst jobCode
    have hEq := (oracleNativeExec_unique hJobRef hRun).1
    subst jobRef
    refine ⟨next,by rwa [hArgs],?_,fun z hz => (hKeep.2 z ?_).trans (hStable z hz)⟩
    · rw [hDst]
      simpa [Nat.cast_add,Nat.cast_mul,mul_comm] using hKeySpan
    · have ho := hKeepOut z hz
      unfold Outside at *
      omega)
  exact ⟨ready,hTrack,by simpa [frame,mul_comm] using hOutput,hTime,hPost⟩

set_option maxHeartbeats 1600000 in
theorem oracleLightSelectorLowCanonicalPackedKeyBatchSetup_initialized {lim : Limits} {P : Program}
    {d t entry pPower pFill pBatch pJob pKeys pRank pSlot pMasked pEmit context base count k powers radices : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (request : Fin count → SelectorLowPackedKeyInput k) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowCanonicalPackedKeyBatchSetupBody pPower pFill pBatch))
    (hPower : P[pPower]? = some powTableBody) (hFill : P[pFill]? = some fillBody)
    (hBatch : P[pBatch]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pKeys))
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+3 < lim.depth)
    (hContext : context+8*count ≤ lim.space) (hTable : base+4*count ≤ lim.space)
    (hPowers : powers+(k+k)+1 ≤ lim.space) (hRadices : radices+(k+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hFit : ((2^(k+k+1) : ℕ) : ℤ) ≤ lim.word)
    (hTableSep : Apart powers (k+k+1) radices (k+k))
    (hPowersOut : Apart powers (k+k+1) base (4*count))
    (hRadicesOut : Apart radices (k+k) base (4*count))
    (hKeepScratch : ∀ z, keep z → Outside powers (k+k+1) z ∧ Outside radices (k+k) z)
    (hKeepOut : ∀ z, keep z → Outside base (4*count) z)
    (hKeepRecord : ∀ i : Fin count, ∀ j<8, keep (context+8*i.val+j))
    (hKeepInput : ∀ i z, (request i).InputCell z → keep z)
    (hLoaded : ∀ i, (request i).Loaded μ)
    (hRow : ∀ i : Fin count, Seg μ (context+8*i.val) ((request i).args powers radices))
    (hLiveRecords : ∀ i : Fin count, OracleWalshInitializedRange live (((context+8*i.val : ℕ) : ℤ)) 8)
    (hLiveA : ∀ i, OracleWalshInitializedRange live (request i).labelsA (((k+k : ℕ) : ℤ)))
    (hLiveB : ∀ i, OracleWalshInitializedRange live (request i).labelsB (((k+k : ℕ) : ℤ)))
    (hLiveWindow : ∀ i, OracleWalshInitializedRange live (request i).window (((k+k : ℕ) : ℤ)))
    (hLiveSites : ∀ i, OracleWalshInitializedRange live (request i).sites (request i).slots)
    (hInputFit : ∀ i, (request i).Fits lim)
    (h : Exec lim P d (selectorLowCanonicalPackedKeyBatchSetupBody pPower pFill pBatch)
      ⟨frame [context,base,count,k,powers,radices],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCanonicalPackedKeyBatchSetupBody pPower pFill pBatch)
      ⟨frame [context,base,count,k,powers,radices],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready base (4*(count : ℤ)) ∧
      t ≤ selectorLowCanonicalPackedKeyBatchSetupTime request ∧
      (∀ i : Fin count, Seg out.mem (base+4*i.val) (request i).keys) ∧
      (∀ j ≤ k+k, out.mem (powers+j) = ((2^j : ℕ) : ℤ)) ∧
      (∀ j < k+k, out.mem (radices+j) = 2) ∧
      ∀ z, keep z → out.mem z = μ z := by
  have hSem := selectorLowCanonicalPackedKeyBatchSetup_meets request keep he hPower hFill hBatch hJob
    hKeys hRank hSlot hMasked hEmit hDepth hContext hTable hPowers hRadices hSpace hSmall hFit
    hTableSep hPowersOut hRadicesOut hKeepScratch hKeepOut hKeepRecord hKeepInput hLoaded hRow hInputFit
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  have hPowWord (j : ℕ) (hj : j≤k+k+1) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hFit
  have hPowSpace : powers+(k+k+1) ≤ lim.space := by omega
  have hDim : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  have hDim1 : (2 : ℤ)*(k : ℤ)+1 = ((k+k+1 : ℕ) : ℤ) := by omega
  unfold selectorLowCanonicalPackedKeyBatchSetupBody at h ⊢
  cases h with | seq hP h =>
  cases h with | seq hF hB =>
  cases hP with | @call _ _ mid _ _ _ _ tp hPA hPC hPD hP =>
  cases hF with | @call _ _ setup _ _ _ _ tf hFA hFC hFD hF =>
  cases hB with | @call _ _ final _ _ _ _ tb hBA hBC hBD hB =>
  rw [hPower,Option.some.injEq] at hPC
  rw [hFill,Option.some.injEq] at hFC
  rw [hBatch,Option.some.injEq] at hBC
  cases hPC
  cases hFC
  cases hBC
  have hp : Exec lim P (d+1) powTableBody ⟨frame [powers,((k+k+1 : ℕ) : ℤ),2],μ⟩ mid tp := by
    simpa [frame,Expr.val,Op.eval,hDim1] using hP
  have hf : Exec lim P (d+1) fillBody ⟨frame [radices,((k+k : ℕ) : ℤ),2],mid.mem⟩ setup tf := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hDim] using hF
  have hb : Exec lim P (d+1) (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,base,count,4,0],setup.mem⟩ final tb := by
    simpa [frame,Expr.val,Function.update_of_ne] using hB
  obtain ⟨pLive,hPowerTrack,hPowerLive⟩ := oracleLightPowTable_initialized (r := live) hp
  obtain ⟨fLive,hFillTrack,hFillLive⟩ := oracleLightFill_initialized (r := pLive) hf
  have hPowMeet := powTable_meets (d := d+1) (μ := μ) (b := 2) hPower hSpace hPowSpace hPowWord
  obtain ⟨pCode,hPCode,pRef,_,hPRef,_,hPPost⟩ := hPowMeet
  rw [hPower,Option.some.injEq] at hPCode
  subst pCode
  have hPEq := (oracleNativeExec_unique hPRef hp).1
  subst pRef
  have hFillMeet := fill_meets (d := d+1) (μ := mid.mem) (x := 2) hFill hSpace hRadices
  obtain ⟨fCode,hFCode,fRef,_,hFRef,_,hFPost⟩ := hFillMeet
  rw [hFill,Option.some.injEq] at hFCode
  subst fCode
  have hFEq := (oracleNativeExec_unique hFRef hf).1
  subst fRef
  let keep' (z : ℕ) := keep z ∨ ¬ Outside powers (k+k+1) z ∨ ¬ Outside radices (k+k) z
  have hFrame (z : ℕ) (hz : keep z) : setup.mem z = μ z :=
    (hFPost.2 z (hKeepScratch z hz).2).trans (hPPost.2 z (hKeepScratch z hz).1)
  have hPowerRead (i : ℕ) (hi : i≤k+k) : setup.mem (powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hFPost.2 _ (by unfold Apart Outside at *; omega)]
    have hLt : i < (powList 2 (k+k+1)).length := by simpa [length_powList] using Nat.lt_succ_of_le hi
    simpa [powList] using hPPost.1.get hLt
  have hRadixRead (i : ℕ) (hi : i<k+k) : setup.mem (radices+i) = 2 := by
    have hLt : i < (List.replicate (k+k) (2 : ℤ)).length := by simpa using hi
    simpa using hFPost.1.get hLt
  have hProtectOut (z : ℕ) (hz : keep' z) : Outside base (4*count) z := by
    rcases hz with h | h | h
    · exact hKeepOut z h
    · unfold Apart at hPowersOut
      unfold Outside at h ⊢
      omega
    · unfold Apart at hRadicesOut
      unfold Outside at h ⊢
      omega
  have hKeepPow (i : ℕ) (hi : i≤k+k) : keep' (powers+i) :=
    Or.inr (Or.inl (by unfold Outside; omega))
  have hKeepRad (i : ℕ) (hi : i<k+k) : keep' (radices+i) :=
    Or.inr (Or.inr (by unfold Outside; omega))
  have hRow' (i : Fin count) : Seg setup.mem (context+8*i.val) ((request i).args powers radices) := by
    intro j hj
    exact (hFrame _ (hKeepRecord i j hj)).trans (hRow i j hj)
  have hOld := hPowerTrack.keeps.trans hFillTrack.keeps
  obtain ⟨ready,hTrack,hOutput,_⟩ := oracleLightSelectorLowCanonicalPackedKeyBatch_initialized request keep'
    hBatch hJob hKeys hRank hSlot hMasked hEmit hDepth hContext hTable hPowers hRadices hSpace hSmall
    (hPowWord (k+k) (by omega)) hProtectOut
    (fun i j hj => Or.inl (hKeepRecord i j hj)) (fun i z hz => Or.inl (hKeepInput i z hz))
    hKeepPow hKeepRad (fun i => (hLoaded i).frame (fun z hz => hFrame z (hKeepInput i z hz))) hRow' hInputFit
    hPowerRead (fun i z hz hl => hOld (hLiveRecords i z hz hl))
    (fun i z hz hl => hOld (hLiveA i z hz hl)) (fun i z hz hl => hOld (hLiveB i z hz hl))
    (fun i z hz hl => hOld (hLiveWindow i z hz hl)) (fun i z hz hl => hOld (hLiveSites i z hz hl))
    (fun z hz hl => hFillTrack.keeps (by simpa [frame] using hPowerLive z hz (by simpa [frame] using hl)))
    (fun z hz hl => by simpa [frame] using hFillLive z hz (by simpa [frame] using hl)) hRadixRead hb
  refine ⟨ready,.seq (r' := pLive)
    (.call (σ' := mid) hPA (by simp [OracleNativeExpressionReads]) hPower hPD ?_)
    (.seq (r' := fLive)
      (.call (σ' := setup) hFA (by simp [OracleNativeExpressionReads]) hFill hFD ?_)
      (.call (σ' := final) hBA (by simp [OracleNativeExpressionReads]) hBatch hBD ?_)),hOutput,hTime,hPost⟩
  · simpa [frame,Expr.val,Op.eval,hDim1] using hPowerTrack
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hDim] using hFillTrack
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrack

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogDigitsInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def readerDigitsArgs : List Expr :=
  [M (v 1 +' v 5),v 4,v 2 +' v 5 *' v 3,v 3]

private theorem readerDigitsLoop_initialized
    {lim : Limits} {P : Program} {d t pBits : ℕ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 0) (.seq (.call pBits readerDigitsArgs 6) (.set 5 (v 5 +' k 1))))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 5) (hKnown : known ⊆ ready)
    (hSource : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hPowers : oracleLightDenseSpan known (origin.loc 4) (origin.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 5 ≤ j → j < origin.loc 0 →
        oracleLightDenseSpan final (origin.loc 2+j*origin.loc 3) (origin.loc 3) := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,fun i hi hj => (hStop (hi.trans_lt hj)).elim⟩
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs hC hDepth hRun =>
    rw [hBits,Option.some.injEq] at hC
    cases hC
    have hPow : oracleLightDenseSpan ready (origin.loc 4) (origin.loc 3) :=
      fun i hi hN => hKnown (hPowers i hi hN)
    obtain ⟨live,hTrack,hRow⟩ := oracleLightWalshPackedSelectorBits_initialized hRun
      (by simpa [readerDigitsArgs,frame,Expr.val,hLoc,oracleLightDenseSpan,OracleWalshInitializedRange] using hPow)
    cases hInc with | set hSafe =>
    obtain ⟨final,hRest,hRows⟩ := ihTail (ready := live) rfl
      (by intro i hi h6; simp [Function.update_of_ne,hi,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (hKnown.trans hTrack.keeps)
    have hLoad : a.loc 1+a.loc 5 ∈ ready := by
      rw [hLoc 1 (by decide) (by decide)]
      exact hKnown (hSource _ hStart hj)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs (by simp [readerDigitsArgs,OracleNativeExpressionReads,Expr.val,Op.eval,hLoad])
        hBits hDepth hTrack) (.set hSafe ⟨trivial,trivial⟩)) hRest,?_⟩
    intro j hlo hhi i hi he
    by_cases hEq : j = a.loc 5
    · subst j
      apply hRest.keeps
      have hCurrent : oracleLightDenseSpan live (origin.loc 2+a.loc 5*origin.loc 3) (origin.loc 3) := by
        simpa [readerDigitsArgs,frame,Expr.val,Op.eval,hLoc,oracleLightDenseSpan,OracleWalshInitializedRange] using hRow
      exact hCurrent i hi he
    · exact hRows j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hhi i hi he
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodReaderCatalogDigits_initialized
    {lim : Limits} {P : Program} {d t pBits : ℕ} {a b : State} {ready : Set ℤ}
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (h : Exec lim P d (selectorGoodReaderCatalogDigitsBody pBits) a b t)
    (hSource : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hPowers : oracleLightDenseSpan ready (a.loc 4) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodReaderCatalogDigitsBody pBits)
      a b t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → oracleLightDenseSpan final (a.loc 2+i*a.loc 3) (a.loc 3) := by
  unfold selectorGoodReaderCatalogDigitsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hRows⟩ := readerDigitsLoop_initialized hBits hLoop rfl
    (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) (by simp [Expr.val])
    Set.Subset.rfl hSource hPowers
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hRows⟩


/-- The rekey procedure initializes decoded bits before invoking Horner. -/
theorem oracleLightGoodCatalogReaderKey_initialized
    {lim : Limits} {P : Program} {d t pBits pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (h : Exec lim P d (selectorGoodCatalogReaderKeyBody pBits pRank) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 1) (a.loc 3))
    (hRadices : oracleLightDenseSpan ready (a.loc 4) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogReaderKeyBody pBits pRank)
      a b t ready final := by
  unfold selectorGoodCatalogReaderKeyBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hBits,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hDigits⟩ := oracleLightWalshPackedSelectorBits_initialized hRun
    (by simpa [frame,Expr.val,oracleLightDenseSpan,OracleWalshInitializedRange] using hPowers)
  have hRad : OracleWalshInitializedRange live (a.loc 4) (a.loc 3) :=
    fun i hi hj => hTrack.keeps (hRadices i hi hj)
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hRank,Option.some.injEq] at hCode'
  cases hCode'
  have hTrack' := oracleLightSelectorKeyRank_initialized
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRad)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hDigits) hRun'
  exact ⟨live,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hBits hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hRank hDepth' hTrack')⟩

private def readerRekeyArgs : List Expr := [M (v 0 +' v 7),v 2,v 3,v 4,v 5]

private theorem readerRekeyLoop_initialized
    {lim : Limits} {P : Program} {d t pKey pBits pRank : ℕ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 7 <' v 1)
      (.seq (.seq (.call pKey readerRekeyArgs 8) (.store (v 6 +' v 7) (v 8))) (.set 7 (v 7 +' k 1))))
    (hLoc : ∀ i, i ≠ 7 → i ≠ 8 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 7) (hKnown : known ⊆ ready)
    (hSource : oracleLightDenseSpan known (origin.loc 0) (origin.loc 1))
    (hPowers : oracleLightDenseSpan known (origin.loc 2) (origin.loc 4))
    (hRadices : oracleLightDenseSpan known (origin.loc 5) (origin.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 7 ≤ j → j < origin.loc 1 → origin.loc 6+j ∈ final := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 7 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,fun i hi hj => (hStop (hi.trans_lt hj)).elim⟩
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 7 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hOn
    cases hStep with | seq hRow hInc =>
    cases hRow with | seq hCall hStore =>
    cases hCall with | @call _ _ called _ _ _ _ _ hArgs hC hDepth hRun =>
    rw [hKey,Option.some.injEq] at hC
    cases hC
    have hPow : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 4) :=
      fun i hi hj => hKnown (hPowers i hi hj)
    have hRad : oracleLightDenseSpan ready (origin.loc 5) (origin.loc 4) :=
      fun i hi hj => hKnown (hRadices i hi hj)
    obtain ⟨live,hTrack⟩ := oracleLightGoodCatalogReaderKey_initialized hBits hRank hRun
      (by simpa [readerRekeyArgs,frame,Expr.val,hLoc] using hPow)
      (by simpa [readerRekeyArgs,frame,Expr.val,hLoc] using hRad)
    cases hStore with | store hAddr hValue hFit =>
    let next := insert (origin.loc 6+a.loc 7) live
    have hWrite := OracleNativeInitializedExec.store (P := P) (d := dep) (r := live)
      hAddr hValue hFit ⟨trivial,trivial⟩ trivial
    have hSet : insert ((v 6 +' v 7).val ⟨Function.update a.loc 8 (called.loc 0),called.mem⟩)
        live = next := by simp [next,Expr.val,Op.eval,Function.update_of_ne,hLoc]
    rw [hSet] at hWrite
    cases hInc with | set hSafe =>
    obtain ⟨final,hRest,hRows⟩ := ihTail (ready := next) rfl
      (by intro i hi h8; simp [Function.update_of_ne,hi,h8,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKnown.trans (hTrack.keeps.trans (Set.subset_insert _ _)))
    have hLoad : a.loc 0+a.loc 7 ∈ ready := by
      rw [hLoc 0 (by decide) (by decide)]
      exact hKnown (hSource _ hStart hj)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.seq (.call hArgs (by simp [readerRekeyArgs,OracleNativeExpressionReads,Expr.val,Op.eval,hLoad])
        hKey hDepth hTrack) hWrite) (.set hSafe ⟨trivial,trivial⟩)) hRest,?_⟩
    intro i hlo hhi
    by_cases heq : i = a.loc 7
    · subst i
      exact hRest.keeps (Set.mem_insert _ _)
    · exact hRows i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodCatalogReaderKeys_initialized
    {lim : Limits} {P : Program} {d t pKey pBits pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (h : Exec lim P d (selectorGoodCatalogReaderKeysBody pKey) a b t)
    (hSource : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 4))
    (hRadices : oracleLightDenseSpan ready (a.loc 5) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogReaderKeysBody pKey)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 6) (a.loc 1) := by
  unfold selectorGoodCatalogReaderKeysBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hRows⟩ := readerRekeyLoop_initialized hKey hBits hRank hLoop rfl
    (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) (by simp [Expr.val])
    Set.Subset.rfl hSource hPowers hRadices
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val,oracleLightDenseSpan] using hRows⟩


set_option maxHeartbeats 3400000 in
/-- Execute the real rekey and publisher, carrying ready source and power
spans into the actual digit decoder. -/
theorem oracleLightGoodReaderCatalog_initialized
    {lim : Limits} {P : Program}
    {d t pRekey pKey pRank pPublish pDigits pBits pRadix pCount pCopy pGather
      M k masks powers scratch radices source digits order cnt keys payload : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (good : Finset (WalshBandBlock M k))
    (hRekey : P[pRekey]? = some (selectorGoodCatalogReaderKeysBody pKey))
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hPublish : P[pPublish]? = some (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorGoodReaderCatalogGatherBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskEnd : masks+good.card ≤ scratch) (hPowEnd : powers+(M+k) ≤ scratch)
    (hRadEnd : radices+(M+k) ≤ scratch) (hScratchEnd : scratch+(M+k) ≤ source)
    (hSrc : source+good.card ≤ digits)
    (hDigitSpace : digits+good.card*(M+k) ≤ order) (hOrder : order+2*good.card ≤ cnt)
    (hCnt : cnt+3 ≤ keys) (hKeys : keys+good.card ≤ payload) (hEnd : payload+good.card ≤ lim.space)
    (hMasks : ∀ i (hi : i < (good.map selectorPhysicalGoodMask).sort.length),
      μ (masks+i) = (((good.map selectorPhysicalGoodMask).sort[i]) : ℤ))
    (hPower : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2)
    (hMasksLive : oracleLightDenseSpan ready masks good.card)
    (hPowLive : oracleLightDenseSpan ready powers ((M+k : ℕ) : ℤ))
    (hRadLive : oracleLightDenseSpan ready radices ((M+k : ℕ) : ℤ))
    (h : Exec lim P d (selectorGoodReaderCatalogBody pRekey pPublish)
      ⟨frame [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,digits,order,cnt,keys,payload],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodReaderCatalogBody pRekey pPublish)
      ⟨frame [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,digits,order,cnt,keys,payload],μ⟩
      out t ready final ∧ oracleLightDenseSpan final keys good.card ∧
      oracleLightDenseSpan final payload good.card := by
  let n := good.card
  let bits := M+k
  unfold selectorGoodReaderCatalogBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hSpec := selectorGoodCatalogReaderKeys_meets (d := d+1) good hRekey hKey hBitsCode hRank
    (by omega) hSpace hTwo hWord hMaskEnd hPowEnd hRadEnd hScratchEnd (by omega)
    (selectorGoodCatalogReaderKeys_input_of_sorted good hMasks) hPower hRadix
  have hPost := oracleLightNativeCall_post (by simpa [frame,Expr.val] using hSpec) hFirst
  cases hFirst with | @call _ _ middle _ _ _ _ _ hArgs hCode hDepth' hRun =>
  rw [hRekey,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨next,hTrack,hSource⟩ := oracleLightGoodCatalogReaderKeys_initialized hKey hBitsCode hRank hRun
    (by simpa [frame,Expr.val] using hMasksLive)
    (by simpa [frame,Expr.val] using hPowLive)
    (by simpa [frame,Expr.val] using hRadLive)
  have hSourceReady : oracleLightDenseSpan next source n := by
    simpa [frame,Expr.val,n] using hSource
  let word (i : ℕ) := if hi : (middle.mem (source+i)).toNat < 2^bits then
    (walshWordIndex bits).symm ⟨(middle.mem (source+i)).toNat,hi⟩ else fun _ => false
  have hRead (i : ℕ) (hi : i < n) : middle.mem (source+i) = ((walshWordIndex bits (word i)).val : ℤ) := by
    have hQ := hPost.2.1 ⟨i,hi⟩
    unfold selectorFiniteMaskKey at hQ
    have hNon : 0 ≤ middle.mem (source+i) := by rw [hQ]; positivity
    have hLt : (middle.mem (source+i)).toNat < 2^bits := by
      rw [hQ,Int.toNat_natCast,← selectorBinaryKeySpace]
      exact selectorKeyRank_lt _ _ _ (fun j hj => by simp only [dif_pos hj]; split <;> decide)
    simp only [word,dif_pos hLt,Equiv.apply_symm_apply,Int.toNat_of_nonneg hNon]
  have hPower' (i : ℕ) (hi : i < bits) : middle.mem (powers+i) = ((2^i : ℕ) : ℤ) := by
    refine (hPost.2.2 _ (Or.inl ?_) (Or.inl ?_)).trans (hPower i hi)
    all_goals dsimp [bits] at hi; omega
  cases hSecond with | @call _ _ published _ _ _ _ work hArgs' hCode' hDepth'' hRun' =>
  rw [hPublish,Option.some.injEq] at hCode'
  cases hCode'
  have hRunPublish : Exec lim P (d+1) (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather)
      ⟨frame [n,source,digits,bits,powers,order,cnt,keys,payload],middle.mem⟩ published work := by
    simpa [frame,Expr.val,Function.update_of_ne,n,bits] using hRun'
  have hDecode (dig : State) (work : ℕ)
      (hDig : Exec lim P (d+2) (selectorGoodReaderCatalogDigitsBody pBits)
        ⟨frame [n,source,digits,bits,powers],middle.mem⟩ dig work) :
      ∃ live, OracleNativeInitializedExec lim P (d+2) (selectorGoodReaderCatalogDigitsBody pBits)
        ⟨frame [n,source,digits,bits,powers],middle.mem⟩ dig work next live ∧
      ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ live := by
    obtain ⟨live,hTracked,hDigits⟩ := oracleLightGoodReaderCatalogDigits_initialized hBitsCode hDig
      (by simpa [frame] using hSourceReady)
      (by
        have hp : oracleLightDenseSpan next powers ((M+k : ℕ) : ℤ) :=
          fun i hi hN => hTrack.keeps (hPowLive i hi hN)
        simpa [frame,bits] using hp)
    refine ⟨live,hTracked,?_⟩
    intro i hi j
    have hi' : (i : ℤ) < (n : ℤ) := by exact_mod_cast hi
    have hj' : (j.val : ℤ) < (bits : ℤ) := by exact_mod_cast j.isLt
    have hCell := hDigits i (by positivity) (by simpa [frame] using hi')
      j.val (by positivity) (by simpa [frame] using hj')
    simpa [frame,Nat.cast_add,Nat.cast_mul] using hCell
  obtain ⟨final,hTrack',hKeysLive,hPayloadLive⟩ := oracleLightGoodReaderCatalogPublish_initialized
    word hDigitsCode hBitsCode hRadixCode hCount hCopy hGather (by omega) hSpace (by omega) hWord
    hSrc (by omega) hDigitSpace hOrder hCnt hKeys hEnd hRead hPower' hSourceReady hRunPublish hDecode
  refine ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRekey hDepth' hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hPublish hDepth'' ?_),
    hKeysLive,hPayloadLive⟩
  simpa [frame,Expr.val,Function.update_of_ne,n,bits] using hTrack'

set_option maxHeartbeats 3400000 in
theorem oracleLightGoodReaderCatalogComplete_initialized
    {lim : Limits} {P : Program}
    {d t pCatalog pContext ctx levels pRekey pKey pRank pPublish pDigits pBits pRadix pCount pCopy pGather
      M k masks powers scratch radices source digits order cnt keys payload : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (good : Finset (WalshBandBlock M k))
    (hCatalog : P[pCatalog]? = some (selectorGoodReaderCatalogBody pRekey pPublish))
    (hContext : P[pContext]? = some selectorGoodReaderCatalogContextBody)
    (hRekey : P[pRekey]? = some (selectorGoodCatalogReaderKeysBody pKey))
    (hKey : P[pKey]? = some (selectorGoodCatalogReaderKeyBody pBits pRank))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hPublish : P[pPublish]? = some (selectorGoodReaderCatalogPublishBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodReaderCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorGoodReaderCatalogGatherBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskEnd : masks+good.card ≤ scratch) (hPowEnd : powers+(M+k) ≤ scratch)
    (hRadEnd : radices+(M+k) ≤ scratch) (hScratchEnd : scratch+(M+k) ≤ source)
    (hSrc : source+good.card ≤ digits)
    (hDigitSpace : digits+good.card*(M+k) ≤ order) (hOrder : order+2*good.card ≤ cnt)
    (hCnt : cnt+3 ≤ keys) (hKeys : keys+good.card ≤ payload) (hEnd : payload+good.card ≤ lim.space)
    (hMasks : ∀ i (hi : i < (good.map selectorPhysicalGoodMask).sort.length),
      μ (masks+i) = (((good.map selectorPhysicalGoodMask).sort[i]) : ℤ))
    (hPower : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2)
    (hMasksLive : oracleLightDenseSpan ready masks good.card)
    (hPowLive : oracleLightDenseSpan ready powers ((M+k : ℕ) : ℤ))
    (hRadLive : oracleLightDenseSpan ready radices ((M+k : ℕ) : ℤ))

    (h : Exec lim P d (selectorGoodReaderCatalogWithContextBody pCatalog pContext)
      ⟨frame [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,digits,order,cnt,
        keys,payload,ctx,levels],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorGoodReaderCatalogWithContextBody pCatalog pContext)
      ⟨frame [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,digits,order,cnt,
        keys,payload,ctx,levels],μ⟩ out t ready final ∧
      oracleLightDenseSpan final keys good.card ∧ oracleLightDenseSpan final payload good.card ∧
      oracleLightDenseSpan final ctx 5 := by
  have hTrack := oracleLightGoodReaderCatalogWithContext_initialized (ready := ready)
    hCatalog hContext h (by
      intro state target work hRun hLoc hMem
      have hEq : state = ⟨frame [good.card,masks,((M+k : ℕ) : ℤ),powers,scratch,radices,source,
        digits,order,cnt,keys,payload],μ⟩ := by
        cases state
        simp_all [frame]
      subst state
      simpa [frame] using oracleLightGoodReaderCatalog_initialized good hRekey hKey hRank hPublish
        hDigitsCode hBitsCode hRadixCode hCount hCopy hGather hDepth hSpace hTwo hWord
        hMaskEnd hPowEnd hRadEnd hScratchEnd hSrc hDigitSpace hOrder hCnt hKeys hEnd hMasks hPower
        hRadix hMasksLive hPowLive hRadLive hRun)
  simpa [frame] using hTrack

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogAppendInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Track the two context lookups and the initialized cursor read. Both
the next compact tag and the cursor are live after a native append. -/
theorem oracleLightGoodCatalogAppend_initialized
    {lim : Limits} {P : Program} {d t ctx cursor dst used : ℕ} {tag : ℤ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ)) (hDstPtr : μ (ctx+17) = (dst : ℤ))
    (hCursor : μ cursor = (used : ℤ))
    (hReadyCursorPtr : ((ctx+16 : ℕ) : ℤ) ∈ ready)
    (hReadyDstPtr : ((ctx+17 : ℕ) : ℤ) ∈ ready)
    (hReadyCursor : (cursor : ℤ) ∈ ready)
    (h : Exec lim P d selectorAppendMaskTagBody ⟨frame [tag,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorAppendMaskTagBody
      ⟨frame [tag,ctx],μ⟩ out t ready final ∧ ((dst+used : ℕ) : ℤ) ∈ final ∧
      (cursor : ℤ) ∈ final := by
  unfold selectorAppendMaskTagBody at h ⊢
  cases h with | seq hSet2 hRest =>
  cases hRest with | seq hSet3 hRest =>
  cases hRest with | seq hSet4 hRest =>
  cases hRest with | seq hStore1 hRest =>
  cases hRest with | seq hStore2 hDone =>
  cases hSet2 with | set hs2 =>
  cases hSet3 with | set hs3 =>
  cases hSet4 with | set hs4 =>
  cases hStore1 with | store hAddr1 hVal1 hFit1 =>
  cases hStore2 with | store hAddr2 hVal2 hFit2 =>
  cases hDone with | set hRet =>
  have hCursorZ : μ ((ctx : ℤ)+16).toNat = (cursor : ℤ) := by exact_mod_cast hCursorPtr
  have hDstZ : μ ((ctx : ℤ)+17).toNat = (dst : ℤ) := by exact_mod_cast hDstPtr
  refine ⟨_,.seq (.set hs2 ?_) (.seq (.set hs3 ?_) (.seq (.set hs4 ?_) (.seq
    (.store hAddr1 hVal1 hFit1 ?_ ?_) (.seq (.store hAddr2 hVal2 hFit2 ?_ ?_)
      (.set hRet trivial))))),?_,?_⟩
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Nat.cast_add] using hReadyCursorPtr
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ] using hReadyCursor
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Function.update_of_ne,Nat.cast_add] using hReadyDstPtr
  · simp [OracleNativeExpressionReads]
  · trivial
  · trivial
  · simp [OracleNativeExpressionReads]
  · apply Set.mem_insert_of_mem
    apply Set.mem_insert_iff.mpr
    left
    simp [Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ,hDstZ,hCursor,Nat.cast_add]
  · apply Set.mem_insert_iff.mpr
    left
    simp [Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ,hDstZ,hCursor]


/-- Native visit tracking uses the candidate tester's postcondition to
authenticate the append fields. A rejected candidate leaves the tag span
unchanged, while an accepted candidate initializes its next entry. -/
theorem oracleLightGoodCatalogEmit_initialized
    {lim : Limits} {P : Program} {d t pVisit pSink candidate ptr ctx cursor dst used : ℕ}
    {body : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {tag : ℤ}
    (hVisit : P[pVisit]? = some body) (hSink : P[pSink]? = some selectorAppendMaskTagBody)
    (hCursorPtr : ((ctx+16 : ℕ) : ℤ) ∈ ready)
    (hDstPtr : ((ctx+17 : ℕ) : ℤ) ∈ ready)
    (hCursor : (cursor : ℤ) ∈ ready)
    (h : Exec lim P d (selectorEmitMaskVisitBody pVisit pSink)
      ⟨frame [candidate,ptr,ctx],μ⟩ out t)
    (hTest : ∀ mid steps, Exec lim P (d+1) body ⟨frame [candidate,ptr,ctx],μ⟩ mid steps →
      (mid.loc 0 = tag ∧ mid.mem (ctx+16) = (cursor : ℤ) ∧
        mid.mem (ctx+17) = (dst : ℤ) ∧ mid.mem cursor = (used : ℤ)) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [candidate,ptr,ctx],μ⟩ mid steps ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorEmitMaskVisitBody pVisit pSink)
      ⟨frame [candidate,ptr,ctx],μ⟩ out t ready final ∧
      (0 < tag → ((dst+used : ℕ) : ℤ) ∈ final) := by
  unfold selectorEmitMaskVisitBody at h ⊢
  cases h with | seq hFirst hBranch =>
  cases hFirst with | call hSafe hActual hDepth hRun =>
  rw [hVisit,Option.some.injEq] at hActual
  cases hActual
  obtain ⟨⟨hTag,hCursorPtrVal,hDstPtrVal,hCursorVal⟩,mid,hTrack⟩ :=
    hTest _ _ (by simpa [frame,Expr.val] using hRun)
  have hFirst := OracleNativeInitializedExec.call (x := 3) hSafe
    (by simp [OracleNativeExpressionReads]) hVisit hDepth
    (by simpa [frame,Expr.val] using hTrack)
  cases hBranch with
  | iteTrue hCondition hPositive hCall =>
    cases hCall with | call hArgs hCode hD hAppend =>
    rw [hSink,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hAppendTrack,hNew,_⟩ := oracleLightGoodCatalogAppend_initialized
      hCursorPtrVal hDstPtrVal hCursorVal (hTrack.keeps hCursorPtr) (hTrack.keeps hDstPtr)
      (hTrack.keeps hCursor) (by simp [frame,Expr.val,Function.update_of_ne,hTag] at hAppend ⊢; exact hAppend)
    refine ⟨final,.seq hFirst (.iteTrue hCondition hPositive ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hSink hD ?_)),fun _ => hNew⟩
    simpa [frame,Expr.val,Function.update_of_ne,hTag] using hAppendTrack
  | iteFalse hCondition hNonpositive hRet =>
    cases hRet with | set hSafeRet =>
    have hNeg : ¬ 0 < tag := by simpa [Cond.Holds,Expr.val,hTag] using hNonpositive
    exact ⟨mid,.seq hFirst (.iteFalse hCondition hNonpositive ⟨trivial,trivial⟩ (.set hSafeRet trivial)),
      fun hp => (hNeg hp).elim⟩


/-- The visitor loads exactly the first eight words of the tester context
and calls the linked tester under its certified natural-word ABI. -/
theorem oracleLightGoodCatalogVisitor_initialized
    {lim : Limits} {P : Program}
    {d t pTest m k srcLeft srcRight sites flags omitted powers work scratch ctx : ℕ}
    {body : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hTestCode : P[pTest]? = some body)
    (hContext : Seg μ ctx [srcLeft,srcRight,k,flags,omitted,powers,work,scratch])
    (hLive : oracleLightDenseSpan ready ctx 8)
    (h : Exec lim P d (selectorGoodCatalogVisitorBody pTest) ⟨frame [m,sites,ctx],μ⟩ out t)
    (hTest : ∀ next steps,
      Exec lim P (d+1) body
        ⟨frame [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch],μ⟩ next steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch],μ⟩ next steps ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogVisitorBody pTest)
      ⟨frame [m,sites,ctx],μ⟩ out t ready final := by
  have h0 : μ ctx = (srcLeft : ℤ) := by simpa using hContext 0 (by change 0 < 8; decide)
  have h1 : μ (ctx+1) = (srcRight : ℤ) := hContext 1 (by change 1 < 8; decide)
  have h2 : μ (ctx+2) = (k : ℤ) := hContext 2 (by change 2 < 8; decide)
  have h3 : μ (ctx+3) = (flags : ℤ) := hContext 3 (by change 3 < 8; decide)
  have h4 : μ (ctx+4) = (omitted : ℤ) := hContext 4 (by change 4 < 8; decide)
  have h5 : μ (ctx+5) = (powers : ℤ) := hContext 5 (by change 5 < 8; decide)
  have h6 : μ (ctx+6) = (work : ℤ) := hContext 6 (by change 6 < 8; decide)
  have h7 : μ (ctx+7) = (scratch : ℤ) := hContext 7 (by change 7 < 8; decide)
  have hCtxZ : (((ctx : ℤ)+1).toNat = ctx+1) ∧ (((ctx : ℤ)+2).toNat = ctx+2) ∧
    (((ctx : ℤ)+3).toNat = ctx+3) ∧ (((ctx : ℤ)+4).toNat = ctx+4) ∧
    (((ctx : ℤ)+5).toNat = ctx+5) ∧ (((ctx : ℤ)+6).toNat = ctx+6) ∧
    (((ctx : ℤ)+7).toNat = ctx+7) := by omega
  obtain ⟨hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7⟩ := hCtxZ
  unfold selectorGoodCatalogVisitorBody at h ⊢
  cases h with | call hSafe hActual hD hRun =>
  rw [hTestCode,Option.some.injEq] at hActual
  cases hActual
  obtain ⟨final,hTrack⟩ := hTest _ _ (by
    simpa [frame,Expr.val,Op.eval,hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,
      h0,h1,h2,h3,h4,h5,h6,h7] using hRun)
  refine ⟨final,.call hSafe ?_ hTestCode hD ?_⟩
  · have hCell (i : ℤ) (hi : 0 ≤ i) (hj : i < 8) := hLive i hi hj
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals simp only [OracleNativeExpressionReads, Expr.val,Op.eval,frame,
      List.getD_cons_zero,List.getD_cons_succ,true_and]
    all_goals first | trivial | (apply hCell <;> omega)
  · simpa [frame,Expr.val,Op.eval,hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,
      h0,h1,h2,h3,h4,h5,h6,h7] using hTrack

end APSPResearch

end

/-! ### merged from `OracleLightGoodBinaryInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private theorem goodBinaryForLoop_initialized
    {lim : Limits} {P : Program} {d t idx size : ℕ} {body s : Stmt}
    {a b origin : State} {known ready : Set ℤ}
    (scratch : Finset ℕ)
    (hSize : size ≠ idx) (hKeepSize : size ∉ scratch)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v idx <' v size) (body ;; .set idx (v idx +' k 1)))
    (hLoc : ∀ i, i ≠ idx → i ∉ scratch → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc idx) (hKeep : known ⊆ ready)
    (hBody : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i, i ≠ idx → i ∉ scratch → start.loc i = origin.loc i) →
      0 ≤ start.loc idx → start.loc idx < origin.loc size → known ⊆ live →
      Exec lim P d body start stop work →
      ∃ next, OracleNativeInitializedExec lim P d body start stop work live next ∧
      stop.loc idx = start.loc idx ∧
      ∀ i, i ≠ idx → i ∉ scratch → stop.loc i = start.loc i) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩⟩
  | @whileTrue dep a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc idx < origin.loc size := by
      simpa [Cond.Holds,Expr.val,hLoc size hSize hKeepSize] using ht
    cases hStep with | seq hRun hInc =>
    obtain ⟨next,hTrack,hIdx,hFrame⟩ := hBody hLoc hStart hj hKeep hRun
    cases hInc with | set hInc =>
    obtain ⟨final,hRest⟩ := ihTail (ready := next) rfl
      (by intro i hi hs; simp [Function.update_of_ne,hi,hFrame i hi hs,hLoc i hi hs])
      (by simp [Expr.val,Op.eval,hIdx]; omega) (hKeep.trans hTrack.keeps) hBody
    exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq hTrack (.set hInc ⟨trivial,trivial⟩)) hRest⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem goodBinaryFor_initialized
    {lim : Limits} {P : Program} {d t idx size : ℕ} {body : Stmt}
    {a b : State} {ready : Set ℤ}
    (scratch : Finset ℕ)
    (hSize : size ≠ idx) (hKeepSize : size ∉ scratch)
    (h : Exec lim P d (.for idx (v size) body) a b t)
    (hBody : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i, i ≠ idx → i ∉ scratch → start.loc i = a.loc i) →
      0 ≤ start.loc idx → start.loc idx < a.loc size → ready ⊆ live →
      Exec lim P d body start stop work →
      ∃ next, OracleNativeInitializedExec lim P d body start stop work live next ∧
      stop.loc idx = start.loc idx ∧
      ∀ i, i ≠ idx → i ∉ scratch → stop.loc i = start.loc i) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v size) body) a b t ready final := by
  unfold Stmt.for at h ⊢
  cases h with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  obtain ⟨final,hTrack⟩ := goodBinaryForLoop_initialized (known := ready) (origin := a)
    scratch hSize hKeepSize hLoop rfl
    (by intro i hi _; simp [Function.update_of_ne,hi])
    (by simp [Expr.val]) Set.Subset.rfl hBody
  exact ⟨final,.seq (.set hSafe trivial) hTrack⟩

/-- Row addition reads only the two live row spans. -/
theorem oracleLightGoodBinaryRowAdd_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodBinaryRowAddBody a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodBinaryRowAddBody a b t ready final := by
  unfold selectorGoodBinaryRowAddBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized ∅ (by decide) (by simp) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    have hReads : OracleNativeConditionReads start live (M (v 0 +' v 3) =' M (v 1 +' v 3)) := by
      refine ⟨⟨⟨trivial,trivial⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide) (by simp)] using hKeep (hLeft _ hi hj)
      · simpa [Expr.val,Op.eval,hLoc 1 (by decide) (by simp)] using hKeep (hRight _ hi hj)
    cases hRun with
    | iteTrue hSafe hOn hStore =>
      cases hStore with | store ha hv hf =>
      exact ⟨_,.iteTrue hSafe hOn hReads (.store ha hv hf ⟨trivial,trivial⟩ trivial),rfl,fun _ _ _ => rfl⟩
    | iteFalse hSafe hOff hStore =>
      cases hStore with | store ha hv hf =>
      exact ⟨_,.iteFalse hSafe hOff hReads (.store ha hv hf ⟨trivial,trivial⟩ trivial),rfl,fun _ _ _ => rfl⟩)
  exact ⟨final,.seq hTrack (.set hDone trivial)⟩

/-- Pivot search is read-only on an initialized strided column. -/
theorem oracleLightGoodBinaryPivot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodBinaryPivotBody a b t)
    (hColumn : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 0+i*a.loc 1 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodBinaryPivotBody a b t ready final := by
  unfold selectorGoodBinaryPivotBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | set hInit =>
  cases hRest with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {4} (by decide) (by decide) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    cases hRun with
    | iteFalse hs hf hSkip =>
      cases hSkip
      exact ⟨live,.iteFalse hs hf ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
    | iteTrue hs ht hCheck =>
      have hRead : OracleNativeConditionReads start live (M (v 0 +' v 5 *' v 1) =' k 1) := by
        refine ⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,?_⟩,trivial⟩
        have hAt (i : ℕ) (h4 : i ≠ 4) (h5 : i ≠ 5) := hLoc i h5 (by simpa using h4)
        simpa [Expr.val,Op.eval,hAt 0 (by decide) (by decide),hAt 1 (by decide) (by decide),
          Function.update_of_ne] using hKeep (hColumn _ hi (by simpa [Function.update_of_ne] using hj))
      cases hCheck with
      | iteFalse hs' hf hSkip =>
        cases hSkip
        exact ⟨live,.iteTrue hs ht ⟨trivial,trivial⟩ (.iteFalse hs' hf hRead .skip),rfl,fun _ _ _ => rfl⟩
      | iteTrue hs' ht' hSet =>
        cases hSet with | set hSet =>
        refine ⟨live,.iteTrue hs ht ⟨trivial,trivial⟩ (.iteTrue hs' ht' hRead (.set hSet trivial)),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h4
        simp [Function.update_of_ne (show i ≠ 4 by simpa using h4)])
  exact ⟨final,.seq (.set hInit trivial) (.seq hTrack (.set hRet trivial))⟩


private theorem goodBinaryCopyCall_initialized
    {lim : Limits} {P : Program} {d t pCopy x : ℕ} {a b : State}
    {args : List Expr} {ready : Set ℤ}
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (.call pCopy args x) a b t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads a ready e)
    (hSource : oracleLightDenseSpan ready (frame (args.map (·.val a)) 0) (frame (args.map (·.val a)) 2)) :
    ∃ final, OracleNativeInitializedExec lim P d (.call pCopy args x) a b t ready final ∧
      oracleLightDenseSpan final (frame (args.map (·.val a)) 1) (frame (args.map (·.val a)) 2) := by
  cases h with | call hSafe hCode hDepth hRun =>
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack,hDst⟩ := oracleLightCopy_initialized hRun hSource
  exact ⟨final,.call hSafe hArgs hCopy hDepth hTrack,hDst⟩

/-- Swapping rows initializes temporary storage on its first copy, before
the third copy reads it. No prior scratch initialization is required. -/
theorem oracleLightGoodBinarySwap_initialized
    {lim : Limits} {P : Program} {d t pCopy : ℕ} {a b : State} {ready : Set ℤ}
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (selectorGoodBinarySwapBody pCopy) a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 3))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinarySwapBody pCopy) a b t ready final := by
  unfold selectorGoodBinarySwapBody at h ⊢
  cases h with | seq hFirst hRest =>
  obtain ⟨r₁,hFirstTrack,hTmp⟩ := goodBinaryCopyCall_initialized hCopy hFirst
    (by simp [OracleNativeExpressionReads]) (by simpa [frame,Expr.val] using hLeft)
  cases hFirst with | call hSafe hCode hD hRun =>
  cases hRest with | seq hSecond hRest =>
  obtain ⟨r₂,hSecondTrack,_⟩ := goodBinaryCopyCall_initialized hCopy hSecond
    (by simp [OracleNativeExpressionReads]) (by
      simpa [frame,Expr.val,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 1) (a.loc 3) from fun i hi hj => hFirstTrack.keeps (hRight i hi hj)))
  cases hSecond with | call hSafe' hCode' hD' hRun' =>
  cases hRest with | seq hThird hDone =>
  obtain ⟨final,hThirdTrack,_⟩ := goodBinaryCopyCall_initialized hCopy hThird
    (by simp [OracleNativeExpressionReads]) (by
      have hTmp' : oracleLightDenseSpan r₁ (a.loc 2) (a.loc 3) := by simpa [frame,Expr.val] using hTmp
      simpa [frame,Expr.val,Function.update_of_ne] using
        (show oracleLightDenseSpan r₂ (a.loc 2) (a.loc 3) from fun i hi hj => hSecondTrack.keeps (hTmp' i hi hj)))
  cases hDone with | set hRet =>
  exact ⟨final,.seq hFirstTrack (.seq hSecondTrack (.seq hThirdTrack (.set hRet trivial)))⟩

theorem oracleLightGoodBinaryMaybeSwap_initialized
    {lim : Limits} {P : Program} {d t pSwap pCopy : ℕ} {a b : State} {ready : Set ℤ}
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (selectorGoodBinaryMaybeSwapBody pSwap) a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 3))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryMaybeSwapBody pSwap) a b t ready final := by
  unfold selectorGoodBinaryMaybeSwapBody at h ⊢
  cases h with
  | iteTrue hs ht hSet =>
    cases hSet with | set hRet =>
    exact ⟨ready,.iteTrue hs ht ⟨trivial,trivial⟩ (.set hRet trivial)⟩
  | iteFalse hs hf hCall =>
    cases hCall with | call hArgs hCode hD hRun =>
    rw [hSwap,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack⟩ := oracleLightGoodBinarySwap_initialized hCopy hRun
      (by simpa [frame,Expr.val] using hLeft) (by simpa [frame,Expr.val] using hRight)
    exact ⟨final,.iteFalse hs hf ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hSwap hD hTrack)⟩


private theorem goodBinaryRowSpan {ready : Set ℤ} {base n row : ℤ}
    (hMatrix : oracleLightDenseSpan ready base (n*n)) (hRow : 0 ≤ row) (hRowEnd : row < n) :
    oracleLightDenseSpan ready (base+row*n) n := by
  have hn : 0 ≤ n := by omega
  have hEnd := mul_le_mul_of_nonneg_right (show row+1 ≤ n by omega) hn
  rw [add_mul,one_mul] at hEnd
  intro i hi hj
  simpa [add_assoc] using hMatrix (row*n+i)
    (by have hp := mul_nonneg hRow hn; omega) (by omega)

/-- Each elimination iteration reads the current pivot-column cell and
conditionally adds the initialized pivot row to the initialized current row. -/
theorem oracleLightGoodBinaryEliminate_initialized
    {lim : Limits} {P : Program} {d t pAdd : ℕ} {a b : State} {ready : Set ℤ}
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryEliminateBody pAdd) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1))
    (hPivot : 0 ≤ a.loc 2) (hPivotEnd : a.loc 2 < a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryEliminateBody pAdd)
      a b t ready final := by
  unfold selectorGoodBinaryEliminateBody at h ⊢
  cases h with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {4} (by decide) (by decide) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    have hAt (i : ℕ) (h3 : i ≠ 3) (h4 : i ≠ 4) := hLoc i h3 (by simpa using h4)
    have hLoc0 := hAt 0 (by decide) (by decide)
    have hLoc1 := hAt 1 (by decide) (by decide)
    have hLoc2 := hAt 2 (by decide) (by decide)
    have hTarget : oracleLightDenseSpan live (a.loc 0+start.loc 3*a.loc 1) (a.loc 1) :=
      fun j hj₀ hjEnd => hKeep (goodBinaryRowSpan hMatrix hi hj j hj₀ hjEnd)
    have hSrc : oracleLightDenseSpan live (a.loc 0+a.loc 2*a.loc 1) (a.loc 1) :=
      fun j hj₀ hjEnd => hKeep (goodBinaryRowSpan hMatrix hPivot hPivotEnd j hj₀ hjEnd)
    cases hRun with
    | iteTrue hSafe hEq hSkip =>
      cases hSkip
      exact ⟨live,.iteTrue hSafe hEq ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
    | iteFalse hSafe hNe hInner =>
      have hRead : OracleNativeConditionReads start live
        (M (v 0 +' v 3 *' v 1 +' v 2) =' k 1) := by
        refine ⟨⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩,?_⟩,trivial⟩
        simpa [Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hTarget _ hPivot hPivotEnd
      cases hInner with
      | iteFalse hCond hSkip hRun =>
        cases hRun
        exact ⟨live,.iteFalse hSafe hNe ⟨trivial,trivial⟩
          (.iteFalse hCond hSkip hRead .skip),rfl,fun _ _ _ => rfl⟩
      | iteTrue hCond hAddNow hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hAdd,Option.some.injEq] at hCode
        cases hCode
        obtain ⟨next,hAddTrack⟩ := oracleLightGoodBinaryRowAdd_initialized hRun
          (by simpa [frame,Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hTarget)
          (by simpa [frame,Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hSrc)
        refine ⟨next,.iteFalse hSafe hNe ⟨trivial,trivial⟩ (.iteTrue hCond hAddNow hRead
          (.call hArgs (by simp [OracleNativeExpressionReads]) hAdd hDepth hAddTrack)),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h4
        simp [Function.update_of_ne (show i ≠ 4 by simpa using h4)])
  exact ⟨final,.seq hTrack (.set hRet trivial)⟩


private def goodBinaryPivotStep : Stmt :=
  .ite (v 4 =' v 2)
    (.ite (M (v 0 +' v 5 *' v 1) =' k 1) (.set 4 (v 5)) .skip) .skip

private theorem goodBinaryPivotLoop_bound
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State} {rows : ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (goodBinaryPivotStep ;; .set 5 (v 5 +' k 1)))
    (hRows : a.loc 2 = rows) (hStart : 0 ≤ a.loc 5)
    (hBest : 0 ≤ a.loc 4 ∧ a.loc 4 ≤ rows) :
    0 ≤ b.loc 4 ∧ b.loc 4 ≤ rows := by
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact hBest
  | @whileTrue _ a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hIndex : a.loc 5 < rows := by simpa [Cond.Holds,Expr.val,hRows] using ht
    cases hStep with | seq hBranch hNext =>
    unfold goodBinaryPivotStep at hBranch
    cases hBranch with
    | iteFalse hs hf hSkip =>
      cases hSkip
      cases hNext with | set hNext =>
      exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
        (by simp [Expr.val,Op.eval]; omega) (by simpa [Function.update_of_ne] using hBest)
    | iteTrue hs ht hInner =>
      cases hInner with
      | iteFalse hs hf hSkip =>
        cases hSkip
        cases hNext with | set hNext =>
        exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
          (by simp [Expr.val,Op.eval]; omega) (by simpa [Function.update_of_ne] using hBest)
      | iteTrue hs ht hSet =>
        cases hSet with | set hSet =>
        cases hNext with | set hNext =>
        exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
          (by simpa [Expr.val,Function.update_of_ne] using And.intro hStart hIndex.le)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodBinaryPivot_bound
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State}
    (h : Exec lim P d selectorGoodBinaryPivotBody a b t) (hRows : 0 ≤ a.loc 2) :
    0 ≤ b.loc 0 ∧ b.loc 0 ≤ a.loc 2 := by
  unfold selectorGoodBinaryPivotBody Stmt.for at h
  cases h with | seq hInit hRest =>
  cases hInit with | set hInit =>
  cases hRest with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hRet =>
  have hBound := goodBinaryPivotLoop_bound (rows := a.loc 2) hLoop rfl
    (by simp [Function.update_of_ne]) (by simp [Expr.val])
    (by simpa [Expr.val,Function.update_of_ne] using hRows)
  simpa [Expr.val] using hBound

theorem oracleLightGoodBinaryStage_initialized
    {lim : Limits} {P : Program} {d t pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ}
    {a b : State} {ready : Set ℤ}
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1))
    (hCurrent : 0 ≤ a.loc 3) (hCurrentEnd : a.loc 3 < a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate) a b t ready final := by
  unfold selectorGoodBinaryStageBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | @call _ _ pivot _ _ _ _ _ hArgs hCode hDepth hRun =>
  rw [hFind,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r₁,hFindTrack⟩ := oracleLightGoodBinaryPivot_initialized hRun (ready := ready) (by
    intro i hi hj
    simp [frame,Expr.val,Op.eval] at hj ⊢
    have hRow := goodBinaryRowSpan hMatrix (row := a.loc 3+i) (by omega) (by omega)
      (a.loc 3) hCurrent hCurrentEnd
    simpa [add_mul,add_assoc,add_left_comm,add_comm] using hRow)
  have hPivot := oracleLightGoodBinaryPivot_bound hRun (by simp [frame,Expr.val,Op.eval]; omega)
  have hPivot' : 0 ≤ pivot.loc 0 ∧ pivot.loc 0 ≤ a.loc 1-a.loc 3 := by
    simpa [frame,Expr.val,Op.eval] using hPivot
  have hFirst := OracleNativeInitializedExec.call (x := 4) hArgs
    (by simp [OracleNativeExpressionReads]) hFind hDepth hFindTrack
  cases hRest with
  | iteTrue hSafe hEq hSet =>
    cases hSet with | set hRet =>
    exact ⟨r₁,.seq hFirst (.iteTrue hSafe hEq ⟨trivial,⟨trivial,trivial⟩⟩ (.set hRet trivial))⟩
  | iteFalse hSafe hNe hBody =>
    have hNe' : pivot.loc 0 ≠ a.loc 1-a.loc 3 := by
      simpa [Cond.Holds,Expr.val,Op.eval,Function.update_of_ne] using hNe
    have hOther : 0 ≤ a.loc 3+pivot.loc 0 := by omega
    have hOtherEnd : a.loc 3+pivot.loc 0 < a.loc 1 := by omega
    cases hBody with | seq hCall hRest =>
    cases hCall with | call hArgs' hCode' hDepth' hRun' =>
    rw [hMaybeSwap,Option.some.injEq] at hCode'
    cases hCode'
    obtain ⟨r₂,hSwapTrack⟩ := oracleLightGoodBinaryMaybeSwap_initialized hSwap hCopy hRun' (ready := r₁)
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 0+a.loc 3*a.loc 1) (a.loc 1) from
          fun i hi hj => hFindTrack.keeps (goodBinaryRowSpan hMatrix hCurrent hCurrentEnd i hi hj)))
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 0+(a.loc 3+pivot.loc 0)*a.loc 1) (a.loc 1) from
          fun i hi hj => hFindTrack.keeps (goodBinaryRowSpan hMatrix hOther hOtherEnd i hi hj)))
    cases hRest with | seq hCall hDone =>
    cases hCall with | call hArgs'' hCode'' hDepth'' hRun'' =>
    rw [hEliminate,Option.some.injEq] at hCode''
    cases hCode''
    obtain ⟨final,hEliminateTrack⟩ := oracleLightGoodBinaryEliminate_initialized hAdd hRun'' (ready := r₂)
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₂ (a.loc 0) (a.loc 1*a.loc 1) from
          fun i hi hj => hSwapTrack.keeps (hFindTrack.keeps (hMatrix i hi hj))))
      (by simpa [frame,Expr.val,Function.update_of_ne] using hCurrent)
      (by simpa [frame,Expr.val,Function.update_of_ne] using hCurrentEnd)
    cases hDone with | set hDone =>
    exact ⟨final,.seq hFirst (.iteFalse hSafe hNe ⟨trivial,⟨trivial,trivial⟩⟩ (.seq
      (.call hArgs' (by simp [OracleNativeExpressionReads]) hMaybeSwap hDepth' hSwapTrack)
      (.seq (.call hArgs'' (by simp [OracleNativeExpressionReads]) hEliminate hDepth'' hEliminateTrack)
        (.set hDone trivial))))⟩


/-- The actual determinant controller executes only initialized reads.
Its swap scratch needs no initial contents. -/
theorem oracleLightGoodBinaryDeterminant_initialized
    {lim : Limits} {P : Program} {d t pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ}
    {a b : State} {ready : Set ℤ}
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryDeterminantBody pStage) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryDeterminantBody pStage)
      a b t ready final := by
  unfold selectorGoodBinaryDeterminantBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | set hInit =>
  cases hRest with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {3} (by decide) (by decide) hFor
    (ready := ready) (by
      intro work start stop live hLoc hi hj hKeep hRun
      cases hRun with
      | iteFalse hSafe hFail hSkip =>
        cases hSkip
        exact ⟨live,.iteFalse hSafe hFail ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
      | iteTrue hSafe hOn hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hStage,Option.some.injEq] at hCode
        cases hCode
        have hLoc0 : start.loc 0 = a.loc 0 := by
          simpa [Function.update_of_ne] using hLoc 0 (by decide) (by decide)
        have hLoc1 : start.loc 1 = a.loc 1 := by
          simpa [Function.update_of_ne] using hLoc 1 (by decide) (by decide)
        obtain ⟨next,hStageTrack⟩ := oracleLightGoodBinaryStage_initialized
          hFind hMaybeSwap hSwap hCopy hEliminate hAdd hRun (ready := live)
          (by simpa [Expr.val,frame,hLoc0,hLoc1] using
            (show oracleLightDenseSpan live (a.loc 0) (a.loc 1*a.loc 1) from
              fun i hi hj => hKeep (hMatrix i hi hj)))
          (by simpa [Expr.val,frame] using hi) (by simpa [Expr.val,frame,hLoc1,Function.update_of_ne] using hj)
        refine ⟨next,.iteTrue hSafe hOn ⟨trivial,trivial⟩
          (.call hArgs (by simp [OracleNativeExpressionReads]) hStage hDepth hStageTrack),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h3
        simp [Function.update_of_ne (show i ≠ 3 by simpa using h3)])
  exact ⟨final,.seq (.set hInit trivial) (.seq hTrack (.set hRet trivial))⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorPrefixRank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A coefficient vector supported on the assigned prefix cannot express
a nontrivial column dependence. -/
def SelectorLocatorPrefixIndependent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (count : ℕ) : Prop :=
  ∀ w : Fin n → ZMod 2, (∀ j, count ≤ j.val → w j = 0) →
    (∀ i, ∑ j, A i j*w j = 0) → ∀ j, w j = 0

theorem selectorLocatorPrefixIndependent_swap {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : Fin n) (count : ℕ) :
    SelectorLocatorPrefixIndependent (A.submatrix (Equiv.swap a b) id) count ↔
      SelectorLocatorPrefixIndependent A count := by
  constructor
  · intro h w hs hz
    exact h w hs fun i => hz (Equiv.swap a b i)
  · intro h w hs hz
    apply h w hs
    intro i
    simpa using hz (Equiv.swap a b i)

private theorem selectorLocatorElimination_row {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p i : Fin n) (seen : ℕ)
    (w : Fin n → ZMod 2) :
    (∑ j, selectorGoodBinaryEliminatePrefix A p seen i j*w j) =
      if i.val < seen ∧ i ≠ p ∧ A i p = 1
      then (∑ j, A i j*w j)+(∑ j, A p j*w j)
      else ∑ j, A i j*w j := by
  split <;> rename_i h <;>
    simp [selectorGoodBinaryEliminatePrefix,h,add_mul,Finset.sum_add_distrib]

theorem selectorLocatorPrefixIndependent_eliminate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (seen count : ℕ) :
    SelectorLocatorPrefixIndependent (selectorGoodBinaryEliminatePrefix A p seen) count ↔
      SelectorLocatorPrefixIndependent A count := by
  constructor
  · intro h w hs hz
    apply h w hs
    intro i
    rw [selectorLocatorElimination_row,hz i,hz p]
    simp
  · intro h w hs hz
    apply h w hs
    have hp := hz p
    rw [selectorLocatorElimination_row] at hp
    simp at hp
    intro i
    have hi := hz i
    rw [selectorLocatorElimination_row,hp,add_zero] at hi
    simpa using hi

theorem selectorLocatorPrefixIndependent_of_reduced {n count : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : SelectorGoodBinaryReduced A count) :
    SelectorLocatorPrefixIndependent A count := by
  classical
  intro w hw hker i
  by_cases hi : i.val < count
  · have hsum := hker i
    have heq : (∑ j, A i j*w j) = A i i*w i := by
      apply Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      by_cases hj' : j.val < count
      · rw [h j hj' i, if_neg hj.symm]
        simp
      · simp [hw j (by omega)]
    rw [heq,h i hi i,if_pos rfl,one_mul] at hsum
    exact hsum
  · exact hw i (by omega)

theorem selectorLocatorPrefixIndependent_missing {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (h : SelectorGoodBinaryReduced A p.val)
    (hMissing : ∀ i : Fin n, p.val ≤ i.val → A i p = 0) :
    ¬ SelectorLocatorPrefixIndependent A (p.val+1) := by
  classical
  intro hInd
  let w : Fin n → ZMod 2 := fun j =>
    (if j = p then 1 else 0) + (if j < p then -A j p else 0)
  have hSupport : ∀ j : Fin n, p.val+1 ≤ j.val → w j = 0 := by
    intro j hj
    have hNe : j ≠ p := by intro hh; subst j; omega
    have hGe : ¬ j < p := by change ¬ j.val < p.val; omega
    simp [w,hNe,hGe]
  have hKer : ∀ i : Fin n, ∑ j, A i j*w j = 0 := by
    intro i
    simp only [w,mul_add,Finset.sum_add_distrib]
    have hPivot : (∑ j, A i j*(if j = p then 1 else 0)) = A i p := by
      simp
    rw [hPivot]
    by_cases hi : i < p
    · have hSum : (∑ j, A i j*(if j < p then -A j p else 0)) = -A i p := by
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
        · simp [hi,h i hi i]
        · by_cases hj' : j < p
          · simp [hj',h j hj' i,hj.symm]
          · simp [hj']
      rw [hSum,add_neg_cancel]
    · rw [hMissing i (le_of_not_gt hi),zero_add]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j < p
      · have hNe : i ≠ j := by intro he; subst i; exact hi hj
        simp [hj,h j hj i,hNe]
      · simp [hj]
  have hz := hInd w hSupport hKer p
  simp [w] at hz

open APSP.PriceCertificate in
/-- The executable prefix test checks exactly the assigned-column list used
by the conditional expectation score. The unassigned suffix is unrestricted. -/
theorem selectorLocatorPrefixIndependent_list {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (cols : List (Fin n → ZMod 2))
    (hCount : cols.length ≤ n)
    (hCols : ∀ (j : Fin cols.length) i, A i (Fin.castLE hCount j) = cols.get j i) :
    SelectorLocatorPrefixIndependent A cols.length ↔ binaryIndependent cols = true := by
  classical
  rw [binaryIndependent_correct,Fintype.linearIndependent_iff]
  let emb : Fin cols.length ↪ Fin n := ⟨Fin.castLE hCount,fun a b h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  have hSum (w : Fin n → ZMod 2) (hw : ∀ j, cols.length ≤ j.val → w j = 0) (i : Fin n) :
      (∑ j, A i j*w j) = ∑ j : Fin cols.length, w (emb j)*cols.get j i := by
    let t := Finset.univ.map emb
    calc
      _ = ∑ j ∈ t, A i j*w j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hGe : cols.length ≤ j.val := by
          apply Nat.le_of_not_gt
          intro hl
          apply hj
          exact Finset.mem_map.mpr ⟨⟨j.val,hl⟩,Finset.mem_univ _,Fin.ext rfl⟩
        simp [hw j hGe]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        rw [show A i (emb j) = cols.get j i from hCols j i,mul_comm]
  constructor
  · intro h w hz j
    let ext : Fin n → ZMod 2 := fun i => if hi : i.val < cols.length then w ⟨i.val,hi⟩ else 0
    have hZero : ∀ i, cols.length ≤ i.val → ext i = 0 := by
      intro i hi
      simp [ext,not_lt_of_ge hi]
    have hExt (i : Fin cols.length) : ext (emb i) = w i := by
      have hVal : (emb i).val < cols.length := i.isLt
      rw [show ext (emb i) = w ⟨(emb i).val,hVal⟩ by exact dif_pos hVal]
      rfl
    have hKer : ∀ i, ∑ j, A i j*ext j = 0 := by
      intro i
      rw [hSum ext hZero i]
      have hz' := congrFun hz i
      simpa [hExt,Finset.sum_apply] using hz'
    rw [← hExt j]
    exact h ext hZero hKer (emb j)
  · intro h w hw hz j
    by_cases hj : j.val < cols.length
    · let j' : Fin cols.length := ⟨j.val,hj⟩
      have hh : ∑ j : Fin cols.length, w (emb j) • cols.get j = 0 := by
        funext i
        simpa [Finset.sum_apply] using (hSum w hw i).symm.trans (hz i)
      exact h _ hh j'
    · exact hw j (by omega)

end APSPResearch

end

/-! ### merged from `SelectorLocatorPrefixRankRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem selectorLocatorPrefixIndependent_mono {n a b : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : SelectorLocatorPrefixIndependent A b) (hab : a ≤ b) :
    SelectorLocatorPrefixIndependent A a :=
  fun w hs hz => h w (fun j hj => hs j (hab.trans hj)) hz

/-- Test independence of the first count loaded columns.
ABI [matrix base, square dimension, swap scratch, assigned column count]. -/
def selectorLocatorPrefixRankBody (pStage : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 3)
    (.ite (v 4 =' k 1) (.call pStage [v 0,v 1,v 2,v 5] 4) .skip) ;;
  .set 0 (v 4)

def selectorLocatorPrefixRankTime (n count : ℕ) :=
  count*(selectorGoodBinaryStageTime n+50)+35

set_option maxHeartbeats 1700000 in
theorem selectorLocatorPrefixRank_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n count : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (he : P[entry]? = some (selectorLocatorPrefixRankBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hCount : count ≤ n) (hDepth : d+3 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,scratch,count] μ (selectorLocatorPrefixRankTime n count) (fun ret out =>
      ret = (if SelectorLocatorPrefixIndependent A count then 1 else 0) ∧
      ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  classical
  let state (j : ℕ) (ok : ℤ) (mem : ℕ → ℤ) := State.mk (frame [base,n,scratch,count,ok,j]) mem
  let survivor (j : ℕ) (mem : ℕ → ℤ) := ∃ B : Matrix (Fin n) (Fin n) (ZMod 2),
    SelectorGoodBinaryMatrixLoaded mem base B ∧ (∀ c, SelectorLocatorPrefixIndependent B c ↔ SelectorLocatorPrefixIndependent A c) ∧ SelectorGoodBinaryReduced B j
  let frameMem (mem : ℕ → ℤ) := ∀ z, Outside base (n*n) z → Outside scratch n z → mem z = μ z
  let inv (j : ℕ) (σ : State) := ∃ ok mem, σ = state j ok mem ∧ frameMem mem ∧
    ((ok = 0 ∧ ¬ SelectorLocatorPrefixIndependent A count) ∨ (ok = 1 ∧ survivor j mem))
  have hb : (base : ℤ) ≤ lim.word := by omega
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hs : (scratch : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorPrefixRankBody selectorLocatorPrefixRankTime
  have hc : (count : ℤ) ≤ lim.word := by omega
  light_set (1 : ℤ)
  refine Ends.next (count*(selectorGoodBinaryStageTime n+50)+15)
    (Ends.for inv count (selectorGoodBinaryStageTime n+40) ?_ ?_ ?_ ?_ hc ?_) ?_
  · refine ⟨1,μ,?_,fun _ _ _ => rfl,Or.inr ⟨rfl,A,hLoad,(fun _ => Iff.rfl),by simp [SelectorGoodBinaryReduced]⟩⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j σ hj _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hfit : |ok| ≤ lim.word := hState.elim (fun h => h.1.symm ▸ by simp; omega)
      (fun h => h.1.symm ▸ by simp; omega)
    have hLow := abs_le.mp hfit
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hOn
      have hOk : ok = 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOn
      subst ok
      have hSurvive : survivor j mem := hState.elim (fun h => by omega) (·.2)
      obtain ⟨B,hB,hDet,hRed⟩ := hSurvive
      let p : Fin n := ⟨j,lt_of_lt_of_le hj hCount⟩
      have hCall := selectorGoodBinaryStage_structural_meets (d := d+1) B p hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) hRoom hScratch hApart hSpace hOne hB hRed
      refine Ends.callTo hCall ?_ (by light_side [state,p]) (by omega) (by light_time)
      intro ret out hPost
      rcases hPost with ⟨rfl,_,rfl,hMissing⟩ | ⟨rfl,C,hC,_,hCRed,hCFrame,q,rfl⟩
      · refine ⟨by rfl,0,out,?_,hFrame,Or.inl ⟨rfl,fun hGood => selectorLocatorPrefixIndependent_missing B p hRed hMissing
            (selectorLocatorPrefixIndependent_mono ((hDet count).mpr hGood) (by show j+1 ≤ count; omega))⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
      · refine ⟨by rfl,1,out,?_,fun z h1 h2 => (hCFrame z h1 h2).trans (hFrame z h1 h2),
          Or.inr ⟨rfl,_,hC,fun c => (selectorLocatorPrefixIndependent_eliminate _ _ _ _).trans
            ((selectorLocatorPrefixIndependent_swap B p q c).trans (hDet c)),hCRed⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
    · intro hOff
      have hNot : ok ≠ 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOff
      obtain ⟨rfl,hDet⟩ := hState.elim id (fun h => (hNot h.1).elim)
      refine Ends.skip ⟨by rfl,0,mem,?_,hFrame,Or.inl ⟨rfl,hDet⟩⟩
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
  · rintro _ _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hVal : ok = if SelectorLocatorPrefixIndependent A count then 1 else 0 := by
      rcases hState with ⟨rfl,hZero⟩ | ⟨rfl,B,_,hDet,hRed⟩
      · simp [hZero]
      · exact (if_pos ((hDet count).mp (selectorLocatorPrefixIndependent_of_reduced B hRed))).symm
    have hfit : |ok| ≤ lim.word := by rw [hVal]; split <;> simp <;> omega
    have hLow := abs_le.mp hfit
    exact Ends.setTo ok ⟨hVal,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ok,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


end

end APSPResearch

end

/-! ### merged from `SelectorLocatorScoreCompareRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Compare two equally long little-endian nonnegative score vectors.
The last differing limb is the most significant difference. -/
def selectorLocatorScoreCompareBody : Stmt :=
  .for 4 (v 2)
    (.ite (M (v 0 +' v 4) <' M (v 1 +' v 4)) (.set 3 (k 0 -' k 1))
      (.ite (M (v 1 +' v 4) <' M (v 0 +' v 4)) (.set 3 (k 1)) .skip)) ;;
  .set 0 (v 3)

def selectorLocatorScoreCompareTime (limbs : ℕ) : ℕ := 52*limbs+20

def selectorLocatorScorePrefix (radix : ℕ) (digits : ℕ → ℕ) (len : ℕ) : ℕ :=
  ∑ j ∈ Finset.range len, digits j*radix^j

def selectorLocatorScoreComparison (a b : ℕ) : ℤ :=
  if a < b then -1 else if b < a then 1 else 0

theorem selectorLocatorScorePrefix_lt (radix : ℕ) (digits : ℕ → ℕ) (len : ℕ)
    (hDigits : ∀ i < len, digits i < radix) :
    selectorLocatorScorePrefix radix digits len < radix^len := by
  induction len with
  | zero => simp [selectorLocatorScorePrefix]
  | succ i ih =>
    have hPre := ih (fun j hj => hDigits j (Nat.lt_succ_of_lt hj))
    have hDigit := Nat.mul_le_mul_right (radix^i) (hDigits i (by omega))
    rw [Nat.succ_mul] at hDigit
    unfold selectorLocatorScorePrefix at hPre ⊢
    rw [Finset.sum_range_succ,pow_succ,Nat.mul_comm (radix^i) radix]
    omega

private theorem scoreCompare_step (radix : ℕ) (a b : ℕ → ℕ) (j : ℕ)
    (ha : ∀ i < j, a i < radix) (hb : ∀ i < j, b i < radix) :
    selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a (j+1))
      (selectorLocatorScorePrefix radix b (j+1)) =
      if a j < b j then -1 else if b j < a j then 1 else
        selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a j) (selectorLocatorScorePrefix radix b j) := by
  have ha' := selectorLocatorScorePrefix_lt radix a j ha
  have hb' := selectorLocatorScorePrefix_lt radix b j hb
  have step (c : ℕ → ℕ) :
      selectorLocatorScorePrefix radix c (j+1) = selectorLocatorScorePrefix radix c j+c j*radix^j :=
    Finset.sum_range_succ _ _
  rw [step a,step b]
  unfold selectorLocatorScoreComparison
  by_cases hab : a j < b j
  · have hMul := Nat.mul_le_mul_right (radix^j) hab
    rw [Nat.succ_mul] at hMul
    simp [hab,show selectorLocatorScorePrefix radix a j+a j*radix^j <
      selectorLocatorScorePrefix radix b j+b j*radix^j by omega]
  · by_cases hba : b j < a j
    · have hMul := Nat.mul_le_mul_right (radix^j) hba
      rw [Nat.succ_mul] at hMul
      have hlt : selectorLocatorScorePrefix radix b j+b j*radix^j <
          selectorLocatorScorePrefix radix a j+a j*radix^j := by omega
      simp [hab,hba,hlt,not_lt_of_ge hlt.le]
    · have hEq : a j = b j := by omega
      simp [hEq]

set_option maxHeartbeats 1600000 in
theorem selectorLocatorScoreCompare_meets
    {lim : Limits} {P : Program} {d entry left right len radix : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → ℕ) (he : P[entry]? = some selectorLocatorScoreCompareBody)
    (hLeft : left+len ≤ lim.space) (hRight : right+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRadix : (radix : ℤ) ≤ lim.word)
    (hA : ∀ i < len, a i < radix ∧ μ (left+i) = (a i : ℤ))
    (hB : ∀ i < len, b i < radix ∧ μ (right+i) = (b i : ℤ)) :
    Meets lim P entry d [left,right,len] μ (selectorLocatorScoreCompareTime len) (fun ret out =>
      ret = selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a len)
        (selectorLocatorScorePrefix radix b len) ∧ out = μ) := by
  let cmp (j : ℕ) := selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a j)
    (selectorLocatorScorePrefix radix b j)
  let state (j : ℕ) := State.mk (frame [left,right,len,cmp j,j]) μ
  let inv (j : ℕ) (σ : State) := σ = state j
  have hCmp (j : ℕ) : |cmp j| ≤ lim.word := by
    dsimp [cmp,selectorLocatorScoreComparison]
    split <;> (try split) <;> simp <;> omega
  have hLen : (len : ℤ) ≤ lim.word := by omega
  have hL : (left : ℤ) ≤ lim.word := by omega
  have hR : (right : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorScoreCompareBody selectorLocatorScoreCompareTime
  refine Ends.next (52*len+10) (Ends.for inv len 42 ?_ ?_ ?_ ?_ hLen ?_) ?_
  · change (⟨Function.update (frame [↑left,↑right,↑len]) 4 0,μ⟩ : State) = state 0
    congr 1
    funext i
    have hh := frame_append_zeros [↑left,↑right,↑len] 2
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      rfl
    · simpa [state,hi,cmp,selectorLocatorScoreComparison,selectorLocatorScorePrefix] using congrFun hh.symm i
  · rintro j _ hj _ rfl
    obtain ⟨ha,haRead⟩ := hA j hj
    obtain ⟨hb,hbRead⟩ := hB j hj
    have haW : (a j : ℤ) ≤ lim.word := by omega
    have hbW : (b j : ℤ) ≤ lim.word := by omega
    have hAddr (p : ℕ) : ((p : ℤ)+j).toNat = p+j := by omega
    have hStep := scoreCompare_step radix a b j (fun i hi => (hA i (hi.trans hj)).1)
      (fun i hi => (hB i (hi.trans hj)).1)
    change cmp (j+1) = _ at hStep
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,haRead,hbRead]) (by light_time)
    · intro h
      have hab : a j < b j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h
      have hNew : cmp (j+1) = -1 := by simp [hStep,hab]
      refine Ends.setTo (-1) ⟨by rfl,?_⟩ (by light_side [state]) (by light_time)
      simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]
    · intro h
      have hab : ¬ a j < b j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h
      refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,haRead,hbRead]) (by light_time)
      · intro h'
        have hba : b j < a j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h'
        have hNew : cmp (j+1) = 1 := by simp [hStep,hab,hba]
        refine Ends.setTo 1 ⟨by rfl,?_⟩ (by light_side [state]) (by light_time)
        simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]
      · intro h'
        have hba : ¬ b j < a j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h'
        have hNew : cmp (j+1) = cmp j := by simp [hStep,hab,hba,cmp]
        apply Ends.skip
        exact ⟨by rfl,by simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]⟩
  · rintro _ _ rfl
    have hw := abs_le.mp (hCmp len)
    exact Ends.setTo (cmp len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLocatorScoreAddRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Add two binary-limb scores in place and return the outgoing carry.
ABI [accumulator, addend, limb count]. -/
def selectorLocatorScoreAddBody : Stmt :=
  .for 4 (v 2)
    (.set 5 (M (v 0 +' v 4) +' M (v 1 +' v 4) +' v 3) ;;
      .ite (v 5 <' k 2)
        (.store (v 0 +' v 4) (v 5) ;; .set 3 (k 0))
        (.store (v 0 +' v 4) (v 5 -' k 2) ;; .set 3 (k 1))) ;;
  .set 0 (v 3)

def selectorLocatorScoreAddTime (len : ℕ) : ℕ := 62*len+20

def selectorLocatorCarry (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (a j+b j+selectorLocatorCarry a b j)/2

def selectorLocatorAddDigit (a b : ℕ → ℕ) (j : ℕ) :=
  (a j+b j+selectorLocatorCarry a b j)%2

theorem selectorLocatorCarry_le (a b : ℕ → ℕ) (len : ℕ)
    (ha : ∀ j < len, a j < 2) (hb : ∀ j < len, b j < 2) :
    selectorLocatorCarry a b len ≤ 1 := by
  induction len with
  | zero => simp [selectorLocatorCarry]
  | succ j ih =>
    have h := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hA := ha j (by omega)
    have hB := hb j (by omega)
    simp only [selectorLocatorCarry]
    omega

theorem selectorLocatorAdd_value (a b : ℕ → ℕ) (len : ℕ) :
    selectorLocatorScorePrefix 2 (selectorLocatorAddDigit a b) len +
      2^len * selectorLocatorCarry a b len =
      selectorLocatorScorePrefix 2 a len + selectorLocatorScorePrefix 2 b len := by
  induction len with
  | zero => simp [selectorLocatorCarry,selectorLocatorScorePrefix]
  | succ j ih =>
    have hSplit := Nat.mod_add_div (a j+b j+selectorLocatorCarry a b j) 2
    simp only [selectorLocatorScorePrefix,Finset.sum_range_succ,selectorLocatorAddDigit,
      selectorLocatorCarry,pow_succ] at ⊢
    simp only [selectorLocatorScorePrefix] at ih
    calc
      _ = (∑ q ∈ Finset.range j, selectorLocatorAddDigit a b q * 2^q) +
          ((a j+b j+selectorLocatorCarry a b j)%2+2*((a j+b j+selectorLocatorCarry a b j)/2))*2^j := by unfold selectorLocatorAddDigit; ring
      _ = _ := by
        rw [hSplit]
        have hI := ih
        change (∑ q ∈ Finset.range j, selectorLocatorAddDigit a b q * 2^q) +
          2^j*selectorLocatorCarry a b j = _ at hI
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (selectorLocatorCarry a b j)]
        omega

set_option maxHeartbeats 1700000 in
theorem selectorLocatorScoreAdd_meets
    {lim : Limits} {P : Program} {d entry dst src len : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → ℕ)
    (he : P[entry]? = some selectorLocatorScoreAddBody)
    (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space) (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hA : ∀ j < len, a j < 2 ∧ μ (dst+j) = (a j : ℤ))
    (hB : ∀ j < len, b j < 2 ∧ μ (src+j) = (b j : ℤ)) :
    Meets lim P entry d [dst,src,len] μ (selectorLocatorScoreAddTime len) (fun ret out =>
      ret = (selectorLocatorCarry a b len : ℤ) ∧
      (∀ j < len, out (dst+j) = (selectorLocatorAddDigit a b j : ℤ)) ∧ SameOutside μ out dst len) := by
  let carry := selectorLocatorCarry a b
  let f (j : ℕ) : ℤ := selectorLocatorAddDigit a b j
  let state (j : ℕ) (tmp : ℤ) := State.mk (frame [dst,src,len,carry j,j,tmp]) (wrote μ dst f j)
  let inv (j : ℕ) (σ : State) := ∃ tmp, σ = state j tmp
  have hLen : (len : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hSrcW : (src : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorScoreAddBody selectorLocatorScoreAddTime
  refine Ends.next (62*len+10) (Ends.for inv len 52 ?_ ?_ ?_ ?_ hLen ?_) ?_
  · refine ⟨0,?_⟩
    have hh := frame_append_zeros [↑dst,↑src,↑len] 3
    simp only [state,wrote_zero]
    congr 1
    funext i
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      rfl
    · simpa [hi,carry,selectorLocatorCarry] using congrFun hh.symm i
  · rintro j _ hj _ ⟨tmp,rfl⟩
    let s := a j+b j+carry j
    have hCarr : carry j ≤ 1 := selectorLocatorCarry_le _ _ _ (fun i hi => (hA i (hi.trans hj)).1)
      (fun i hi => (hB i (hi.trans hj)).1)
    obtain ⟨ha,hReadA⟩ := hA j hj
    obtain ⟨hb,hReadB⟩ := hB j hj
    have hs : s < 4 := by dsimp [s]; omega
    have hA' : wrote μ dst f j (dst+j) = (a j : ℤ) :=
      (wrote_rest (by unfold Outside; omega)).trans hReadA
    have hB' : wrote μ dst f j (src+j) = (b j : ℤ) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans hReadB
    have hAddr (base : ℕ) : ((base : ℤ)+j).toNat = base+j := by omega
    have haW : (a j : ℤ) ≤ lim.word := by omega
    have hbW : (b j : ℤ) ≤ lim.word := by omega
    have hcW : (carry j : ℤ) ≤ lim.word := by omega
    have hsW : (s : ℤ) ≤ lim.word := by omega
    have hSum : (a j : ℤ)+b j+carry j = (s : ℤ) := by rfl
    light_set (s : ℤ) using state,hAddr,hA',hB',hSum
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro h
      have hLt : s < 2 := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,state] using h
      have hf : f j = s := by change ((s%2 : ℕ) : ℤ) = s; rw [Nat.mod_eq_of_lt hLt]
      have hC : carry (j+1) = 0 := by change s/2 = 0; omega
      light_store (dst+j) (s : ℤ) using state
      refine Ends.setTo 0 ⟨by rfl,(s : ℤ),?_⟩ (by light_side [state]) (by light_time)
      rw [← hf,wrote_succ]
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hC]
    · intro h
      have hLe : 2 ≤ s := by
        have hNot : ¬ s < 2 := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,state] using h
        omega
      have hf : f j = (s : ℤ)-2 := by change ((s%2 : ℕ) : ℤ) = _; omega
      have hC : carry (j+1) = 1 := by change s/2 = 1; omega
      light_store (dst+j) ((s : ℤ)-2) using state
      refine Ends.setTo 1 ⟨by rfl,(s : ℤ),?_⟩ (by light_side [state]) (by light_time)
      rw [← hf,wrote_succ]
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hC]
  · rintro _ _ ⟨tmp,rfl⟩
    have hCarry := selectorLocatorCarry_le a b len (fun i hi => (hA i hi).1) (fun i hi => (hB i hi).1)
    have hCarryW : (carry len : ℤ) ≤ lim.word := by change carry len ≤ 1 at hCarry; omega
    exact Ends.setTo (carry len : ℤ)
      ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨tmp,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- Add a binary addend directly into the dyadic shift of the score
buffer. ABI [accumulator, addend, total limbs, binary exponent]. -/
def selectorLocatorShiftedScoreAddBody (pAdd : ℕ) : Stmt :=
  .call pAdd [v 0 +' v 3,v 1,v 2 -' v 3] 0

def selectorLocatorShiftedScoreAddTime (len shift : ℕ) :=
  selectorLocatorScoreAddTime (len-shift)+25

def selectorLocatorShiftedAddedDigit (a b : ℕ → ℕ) (shift i : ℕ) : ℕ :=
  if i < shift then a i else selectorLocatorAddDigit (fun j => a (shift+j)) b (i-shift)

theorem selectorLocatorScorePrefix_split (a : ℕ → ℕ) (shift len : ℕ) :
    selectorLocatorScorePrefix 2 a (shift+len) =
      selectorLocatorScorePrefix 2 a shift+
        2^shift*selectorLocatorScorePrefix 2 (fun j => a (shift+j)) len := by
  unfold selectorLocatorScorePrefix
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

/-- The suffix addition contributes exactly the shifted dyadic
numerator. The outgoing carry measures overflow of the whole score. -/
theorem selectorLocatorShiftedAdd_value (a b : ℕ → ℕ) (len shift : ℕ) (hShift : shift ≤ len) :
    selectorLocatorScorePrefix 2 (selectorLocatorShiftedAddedDigit a b shift) len +
      2^len * selectorLocatorCarry (fun j => a (shift+j)) b (len-shift) =
      selectorLocatorScorePrefix 2 a len + 2^shift * selectorLocatorScorePrefix 2 b (len-shift) := by
  let n := len-shift
  let a' (j : ℕ) := a (shift+j)
  let f := selectorLocatorShiftedAddedDigit a b shift
  have hLen : shift+n = len := Nat.add_sub_of_le hShift
  have hLo : selectorLocatorScorePrefix 2 f shift = selectorLocatorScorePrefix 2 a shift := by
    unfold selectorLocatorScorePrefix
    exact Finset.sum_congr rfl (fun i hi => by simp [f,selectorLocatorShiftedAddedDigit,Finset.mem_range.mp hi])
  have hHi : (fun j => f (shift+j)) = selectorLocatorAddDigit a' b := by
    funext j
    simp [f,selectorLocatorShiftedAddedDigit,a']
  have ha := selectorLocatorScorePrefix_split a shift n
  have hf := selectorLocatorScorePrefix_split f shift n
  rw [hLen] at ha hf
  rw [hLo,hHi] at hf
  change selectorLocatorScorePrefix 2 f len + 2^len*selectorLocatorCarry a' b n = _
  have hPow : 2^len = 2^shift*2^n := by rw [← hLen,pow_add]
  change selectorLocatorScorePrefix 2 a len =
    selectorLocatorScorePrefix 2 a shift+2^shift*selectorLocatorScorePrefix 2 a' n at ha
  change selectorLocatorScorePrefix 2 f len + 2^len*selectorLocatorCarry a' b n =
    selectorLocatorScorePrefix 2 a len+2^shift*selectorLocatorScorePrefix 2 b n
  rw [hf,ha,hPow]
  have hStep := congrArg (fun z : ℕ => 2^shift*z) (selectorLocatorAdd_value a' b n)
  rw [Nat.mul_add,Nat.mul_add] at hStep
  rw [mul_assoc]
  omega

theorem selectorLocatorShiftedScoreAdd_meets
    {lim : Limits} {P : Program} {d entry pAdd dst src len shift : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (ha : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d < lim.depth) (hShift : shift ≤ len)
    (hDst : dst+len ≤ lim.space) (hSrc : src+(len-shift) ≤ lim.space)
    (hApart : Apart dst len src (len-shift))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hA : ∀ j < len, a j < 2 ∧ μ (dst+j) = (a j : ℤ))
    (hB : ∀ j < len-shift, b j < 2 ∧ μ (src+j) = (b j : ℤ)) :
    Meets lim P entry d [dst,src,len,shift] μ (selectorLocatorShiftedScoreAddTime len shift)
      (fun ret out => ret = (selectorLocatorCarry (fun j => a (shift+j)) b (len-shift) : ℤ) ∧
      (∀ i < len, out (dst+i) = (selectorLocatorShiftedAddedDigit a b shift i : ℤ)) ∧
      SameOutside μ out dst len) := by
  let n := len-shift
  let a' (j : ℕ) := a (shift+j)
  have hLen : shift+n = len := Nat.add_sub_of_le hShift
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hSrcW : (src : ℤ) ≤ lim.word := by omega
  have hLenW : (len : ℤ) ≤ lim.word := by omega
  have hShiftW : (shift : ℤ) ≤ lim.word := by omega
  have hDstSum : (dst : ℤ)+shift ≤ lim.word := by omega
  have hArg : ((len : ℤ)-shift) = (n : ℤ) := by omega
  have hRead (i : ℕ) (hi : i < n) : a' i < 2 ∧ μ (dst+shift+i) = (a' i : ℤ) := by
    simpa [a',Nat.add_assoc] using hA (shift+i) (by omega)
  have hCall := selectorLocatorScoreAdd_meets (d := d+1) (dst := dst+shift) (len := n)
    a' b ha (by omega) hSrc (by unfold Apart at *; omega) hSpace hSmall hRead hB
  change Meets lim P pAdd (d+1) [((dst+shift : ℕ) : ℤ),src,(n : ℤ)] μ _ _ at hCall
  rw [← hArg] at hCall
  apply Meets.of_body he
  unfold selectorLocatorShiftedScoreAddBody selectorLocatorShiftedScoreAddTime
  refine Ends.callTo hCall ?_ (by light_side [Nat.cast_add]) hDepth (by light_time [n])
  rintro ret out ⟨hRet,hOut,hFrame⟩
  refine ⟨hRet,?_,fun z hz => hFrame z (by unfold Outside at *; omega)⟩
  intro i hi
  by_cases hl : i < shift
  · rw [selectorLocatorShiftedAddedDigit,if_pos hl]
    exact (hFrame _ (Or.inl (by omega))).trans (hA i hi).2
  · rw [selectorLocatorShiftedAddedDigit,if_neg hl]
    have hEq : dst+shift+(i-shift) = dst+i := by omega
    rw [← hEq]
    exact hOut (i-shift) (by omega)

open APSP.PriceCertificate in
/-- Every independent-completion numerator can be obtained by a
cached product indexed only by the number of remaining columns,
followed by one exact binary shift. -/
theorem selectorLocatorScoreNumerator_factor (d assigned remaining : ℕ)
    (h : assigned+remaining = d) (ok : Bool) :
    independentScoreNumerator 2 d assigned remaining ok =
      (if ok then ∏ i ∈ Finset.range remaining, (2^(remaining-i)-1) else 0) *
        2^(∑ i ∈ Finset.range remaining, (assigned+i)) := by
  cases ok
  · simp [independentScoreNumerator]
  · simp only [independentScoreNumerator,ite_true]
    have hTerm (i : ℕ) (hi : i ∈ Finset.range remaining) :
        2^d-2^(assigned+i) = (2^(remaining-i)-1)*2^(assigned+i) := by
      have hi' := Finset.mem_range.mp hi
      have hd : remaining-i+(assigned+i) = d := by omega
      rw [← hd,pow_add,Nat.sub_mul,one_mul]
    rw [Finset.prod_congr rfl hTerm,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_IEnds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized forward rules (`IEnds`, `IMeets`)

`Ends` (resp. `Meets`) asserts the existence of a run. `IEnds` asserts the existence of an
*initialized* run (`OracleNativeInitializedExec`) that starts from the live set `r` and ends in a
live set `r'`. Its rules mirror those of `Ends`, so the functional behaviour, the time and the
initialized reads of a new procedure are proved in one forward pass.

A procedure that already has a `Meets` proof and an initialized lemma on arbitrary runs is
bridged by `IMeets.of_meets`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- An initialized run of `s` from `σ` and live set `r`, within `T` steps, ending in a state and
live set that satisfy `Q`. -/
def IEnds (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (r : Set ℤ) (T : ℕ)
    (Q : State → Set ℤ → Prop) : Prop :=
  ∃ σ' c r', OracleNativeInitializedExec lim P d s σ σ' c r r' ∧ c ≤ T ∧ Q σ' r'

/-- Procedure `p`, called on `vals` in memory `μ` with live set `r`, has an initialized run within
`T` steps whose result, memory and live set satisfy `R`. -/
def IMeets (lim : Limits) (P : Program) (p d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (T : ℕ) (R : ℤ → (ℕ → ℤ) → Set ℤ → Prop) : Prop :=
  ∃ body, P[p]? = some body ∧
    IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r'

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.mono {s : Stmt} {σ : State} {r : Set ℤ} {T T' : ℕ} {Q Q' : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) (hT : T ≤ T') (hQ : ∀ σ' r', Q σ' r' → Q' σ' r') :
    IEnds lim P d s σ r T' Q' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc.trans hT, hQ _ _ hq⟩

theorem IEnds.exec {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) : Ends lim P d s σ T fun σ' => ∃ r', Q σ' r' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, he.exec, hc, r', hq⟩

theorem IEnds.skip {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop} (h : Q σ r) :
    IEnds lim P d .skip σ r T Q :=
  ⟨σ, 0, r, .skip, Nat.zero_le _, h⟩

theorem IEnds.set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  ⟨_, _, r, .set hs hr, hT, h⟩

theorem IEnds.store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  ⟨_, _, _, .store ha he hA hra hre, hT, h⟩

/-- Sequencing: the rest gets the steps that are left. -/
theorem IEnds.seq {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (s₁ ;; s₂) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h₁
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := h₂ σ₁ r₁ hq₁
  exact ⟨σ₂, c₁+c₂, r₂, .seq e₁ e₂, by omega, hq₂⟩

theorem IEnds.ite {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q) (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₁ hc
    exact ⟨σ', _, r', .iteTrue hs hc hr he, by omega, hq⟩
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₂ hc
    exact ⟨σ', _, r', .iteFalse hs hc hr he, by omega, hq⟩

/-- Loops with a counted invariant. -/
theorem IEnds.while {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r b (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (n*(c.cost+1+b)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (j*(c.cost+1+b)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- **Counting loops**, as `Ends.for`. -/
theorem IEnds.for {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r b fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.while (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (b+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : n*(1+hi.cost+1+1+(b+4))+(1+hi.cost+1+1) = n*(hi.cost+b+7)+hi.cost+3 := by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq b ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- Calls, from an `IMeets` of the callee. -/
theorem IEnds.call {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := hp
  subst hv
  exact ⟨_, _, r', .call ha hra hb hd he, by omega, h _ _ _ hq⟩

theorem IMeets.of_body {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {body : Stmt} (hp : P[p]? = some body)
    (h : IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r') :
    IMeets lim P p d vals μ r T R :=
  ⟨body, hp, h⟩

theorem IMeets.mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ ret μ' r', R ret μ' r' → R' ret μ' r') : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, he⟩ := h
  exact ⟨body, hb, he.mono hT fun _ _ h => hR _ _ _ h⟩

/-- A procedure with a `Meets` proof and an initialized lemma for every run. -/
theorem IMeets.of_meets {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} {Rl : (ℕ → ℤ) → Set ℤ → Prop}
    (hM : Meets lim P p d vals μ T R)
    (hI : ∀ body out t, P[p]? = some body → Exec lim P d body ⟨frame vals, μ⟩ out t →
      ∃ r', OracleNativeInitializedExec lim P d body ⟨frame vals, μ⟩ out t r r' ∧ Rl out.mem r') :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' ∧ Rl μ' r') := by
  obtain ⟨body, hb, σ', c, he, hc, hq⟩ := hM
  obtain ⟨r', hI', hl⟩ := hI body σ' c hb he
  exact ⟨body, hb, σ', c, r', hI', hc, hq, hl⟩

/-! ### Frame forms -/

theorem reads_reg {σ : State} {r : Set ℤ} {e : Expr} (h : oracleNativeRegisterExpr e = true) :
    OracleNativeExpressionReads σ r e :=
  oracleNativeRegisterExpr_reads h σ r

theorem condReads_reg {σ : State} {r : Set ℤ} {a b : Expr}
    (ha : oracleNativeRegisterExpr a = true) (hb : oracleNativeRegisterExpr b = true) :
    OracleNativeConditionReads σ r (.lt a b) ∧ OracleNativeConditionReads σ r (.eq a b) :=
  ⟨⟨reads_reg ha, reads_reg hb⟩, ⟨reads_reg ha, reads_reg hb⟩⟩

/-- `x := e` with the locals as a list. -/
theorem IEnds.setTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨frame (setLocal l x z), μ⟩ r) :
    IEnds lim P d (.set x e) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.set he.1 hr hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s` with the locals as a list. -/
theorem IEnds.setToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l x z), μ⟩ ∧ r' = r) z he hr
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e` with the locals as a list. -/
theorem IEnds.storeTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) ⟨frame l, μ⟩ r T Q := by
  obtain ⟨⟨ha, hav⟩, ⟨he', hev⟩, hb⟩ := he
  refine IEnds.store ha he' ?_ hra hre hT ?_
  · rw [hav]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]
    exact h

theorem IEnds.storeToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.storeTo (Q := fun σ' r' => σ' = ⟨frame l, Function.update μ b z⟩ ∧
    r' = insert (b : ℤ) r) b z he hra hre le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `x := p(args)` with the locals as a list. -/
theorem IEnds.callTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨frame (setLocal l x ret), μ'⟩ r') :
    IEnds lim P d (.call p args x) ⟨frame l, μ⟩ r T Q :=
  IEnds.call hp ha.1 ha.2 hra hd hT fun ret μ' r' hR => by
    rw [update_frame_setLocal]
    exact h ret μ' r' hR

theorem IEnds.callToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨frame (setLocal l x ret), μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.callTo (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨frame (setLocal l x ret), μ'⟩) hp ha hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Rules

/-- Side conditions over register equations (and frames). -/
macro "lp_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame, $ts,*] <;> omega))

/-! ## Bridges for existing procedures -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem fill_imeets {p dst n : ℕ} {x : ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst+n ≤ lim.space) :
    IMeets lim P p d [(dst : ℤ), n, x] μ r (fillTime n) fun _ μ' r' =>
      (∀ i < n, μ' (dst+i) = x) ∧ SameOutside μ μ' dst n ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' dst n := by
  have h := IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' dst n)
    (fill_meets (d := d) (μ := μ) (x := x) hp hw hdst) (by
      intro body out t hb he
      rw [hp, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, hw'⟩ := oracleLightFill_initialized (r := r) he
      exact ⟨r', hI, hI.keeps, fun i hi hl => by simpa [frame] using hw' i hi (by simpa [frame] using hl)⟩)
  refine h.mono le_rfl ?_
  rintro _ μ' r' ⟨⟨hSeg, hSame⟩, hk, hl⟩
  refine ⟨fun i hi => ?_, hSame, hk, hl⟩
  have := hSeg i (by simpa using hi)
  simpa using this

theorem copy_imeets {p src dst n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some copyBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : Apart src n dst n) (hlive : oracleLightDenseSpan r src n) :
    IMeets lim P p d [(src : ℤ), dst, n] μ r (copyTime n) fun _ μ' r' =>
      (∀ i < n, μ' (dst+i) = μ (src+i)) ∧ SameOutside μ μ' dst n ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' dst n := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' dst n)
    (copy_meets (d := d) (μ := μ) hp hw hsrc hdst hsep) ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hw'⟩ := oracleLightCopy_initialized (r := r) he
    (fun i hi hl => by simpa [frame] using hlive i hi (by simpa [frame] using hl))
  exact ⟨r', hI, hI.keeps, fun i hi hl => by simpa [frame] using hw' i hi (by simpa [frame] using hl)⟩

end Bridges

end Frontier
end APSPResearch

end

/-! ### merged from `SelectorLocatorScoreAccumulateRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Zero the score and accumulate the loaded two-word records
[addend pointer, dyadic exponent] in order. -/
def selectorLocatorScoreAccumulateBody (pFill pShift : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 6 ;;
  .for 4 (v 3)
    (.set 5 (v 2 +' k 2 *' v 4) ;;
      .call pShift [v 0,M (v 5),v 1,M (v 5 +' k 1)] 6) ;;
  .set 0 (k 0)

def selectorLocatorScoreAccumulateTime (len count : ℕ) :=
  fillTime len+count*(selectorLocatorShiftedScoreAddTime len 0+65)+65

/-- A binary-limb score with an exact represented value. -/
def SelectorLocatorLoadedScore (μ : ℕ → ℤ) (dst len value : ℕ) : Prop :=
  ∃ digits : ℕ → ℕ, (∀ i < len, digits i < 2 ∧ μ (dst+i) = (digits i : ℤ)) ∧
    selectorLocatorScorePrefix 2 digits len = value

/-- Every loaded score has canonical bits determined by its represented value.
This lets score-loop invariants choose one digit function independent of memory. -/
theorem selectorLocatorLoadedScore_canonical {μ : ℕ → ℤ} {base len value : ℕ}
    (h : SelectorLocatorLoadedScore μ base len value) :
    (∀ i < len, μ (base+i) = ((value / 2^i % 2 : ℕ) : ℤ)) ∧
      selectorLocatorScorePrefix 2 (fun i => value / 2^i % 2) len = value := by
  obtain ⟨digits,hDigits,hValue⟩ := h
  have hBit (i : ℕ) (hi : i < len) : value / 2^i % 2 = digits i := by
    let tail := selectorLocatorScorePrefix 2 (fun j => digits (i+1+j)) (len-(i+1))
    have hStep : selectorLocatorScorePrefix 2 digits (i+1) =
        selectorLocatorScorePrefix 2 digits i+digits i*2^i := by
      exact Finset.sum_range_succ _ _
    have hSplit := selectorLocatorScorePrefix_split digits (i+1) (len-(i+1))
    rw [show i+1+(len-(i+1)) = len by omega,hValue,hStep,pow_succ] at hSplit
    change value = _ + 2^i*2*tail at hSplit
    have hForm : value = selectorLocatorScorePrefix 2 digits i+(digits i+2*tail)*2^i := by
      rw [hSplit]
      ring
    have hPre := selectorLocatorScorePrefix_lt 2 digits i (fun j hj => (hDigits j (by omega)).1)
    rw [hForm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hPre,zero_add]
    have hDi := (hDigits i hi).1
    omega
  refine ⟨fun i hi => by rw [hBit i hi]; exact (hDigits i hi).2,?_⟩
  calc
    _ = selectorLocatorScorePrefix 2 digits len := by
      unfold selectorLocatorScorePrefix
      exact Finset.sum_congr rfl (fun i hi => by
        change (value / 2^i % 2)*2^i = digits i*2^i
        rw [hBit i (Finset.mem_range.mp hi)])
    _ = value := hValue

/-- A zero-filled limb range represents the shared inactive cache entry. -/
theorem selectorLocatorLoadedScore_zero_of_fill {μ : ℕ → ℤ} {base len : ℕ}
    (h : Seg μ base (List.replicate len 0)) :
    SelectorLocatorLoadedScore μ base len 0 := by
  refine ⟨fun _ => 0, ?_, by simp [selectorLocatorScorePrefix]⟩
  intro i hi
  have hIndex : i < (List.replicate len (0 : ℤ)).length := by simpa using hi
  refine ⟨Nat.zero_lt_succ 1, ?_⟩
  change μ (base+i) = (0 : ℤ)
  simpa only [List.getElem_replicate] using h i hIndex

set_option maxHeartbeats 2300000 in
theorem selectorLocatorScoreAccumulate_meets
    {lim : Limits} {P : Program} {d entry pFill pShift pAdd dst len desc count : ℕ} {μ : ℕ → ℤ}
    (src shift : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShiftCode : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hDst : dst+len ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSep : Apart dst len desc (2*count))
    (hRecords : ∀ j < count, μ (desc+2*j) = (src j : ℤ) ∧ μ (desc+2*j+1) = (shift j : ℤ))
    (hFit : ∀ j < count, shift j ≤ len ∧ src j+(len-shift j) ≤ lim.space ∧
      Apart dst len (src j) (len-shift j))
    (hB : ∀ j < count, ∀ i < len-shift j, b j i < 2 ∧ μ (src j+i) = (b j i : ℤ))
    (hTotal : (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (b j) (len-shift j)) < 2^len) :
    Meets lim P entry d [dst,len,desc,count] μ (selectorLocatorScoreAccumulateTime len count)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out dst len
        (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (b j) (len-shift j)) ∧
        SameOutside μ out dst len) := by
  let value (j : ℕ) := 2^shift j*selectorLocatorScorePrefix 2 (b j) (len-shift j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, value i
  let inv (j : ℕ) (mem : ℕ → ℤ) := SelectorLocatorLoadedScore mem dst len (sum j) ∧ SameOutside μ mem dst len
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hLenW : (len : ℤ) ≤ lim.word := by omega
  have hDescW : (desc : ℤ) ≤ lim.word := by omega
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorScoreAccumulateBody selectorLocatorScoreAccumulateTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hFill hSpace hDst)
    ?_ (by light_side) (by omega) (by light_time)
  rintro aux zeroed ⟨hZero,hFillFrame⟩
  let input : List ℤ := [dst,len,desc,count,0,0,aux]
  change Ends _ _ _ _ ⟨frame input,zeroed⟩ _ _
  refine Ends.next (count*(selectorLocatorShiftedScoreAddTime len 0+65)+25)
    (Ends.forScratch [5,6] inv count (selectorLocatorShiftedScoreAddTime len 0+55) ?_ ?_ ?_ ?_
      (by simp) (by simp) hCountW ?_) ?_
  · refine ⟨⟨fun _ => 0,?_ ,?_⟩,hFillFrame⟩
    · intro i hi
      exact ⟨by change 0 < 2; decide, (hZero i (by simpa using hi)).trans (List.getElem_replicate ..)⟩
    · simp [selectorLocatorScorePrefix,sum]
  · intro j loc mem hj hInv
    obtain ⟨⟨a,hReadA,hValueA⟩,hFrame⟩ := hInv
    obtain ⟨hShift,hSrcEnd,hApart⟩ := hFit j hj
    have hSrcW : (src j : ℤ) ≤ lim.word := by omega
    have hShiftW : (shift j : ℤ) ≤ lim.word := by omega
    have hAddrW : ((desc+2*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProdW : (2 : ℤ)*j ≤ lim.word := by omega
    have hRead0 : mem (desc+2*j) = (src j : ℤ) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hRecords j hj).1
    have hRead1 : mem (desc+2*j+1) = (shift j : ℤ) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hRecords j hj).2
    have hRead1Z : mem (((desc+2*j : ℕ) : ℤ)+1).toNat = (shift j : ℤ) := by
      rw [← Nat.cast_one,← Nat.cast_add,Int.toNat_natCast]
      exact hRead1
    have hReadB (i : ℕ) (hi : i < len-shift j) : b j i < 2 ∧ mem (src j+i) = (b j i : ℤ) :=
      ⟨(hB j hj i hi).1,(hFrame _ (by unfold Apart Outside at *; omega)).trans (hB j hj i hi).2⟩
    light_set ((desc+2*j : ℕ) : ℤ) using input,Nat.cast_add,Nat.cast_mul
    have hCall := selectorLocatorShiftedScoreAdd_meets (d := d+1) a (b j)
      hShiftCode hAdd (by omega) hShift hDst hSrcEnd hApart hSpace hSmall hReadA hReadB
    have hFuel : selectorLocatorShiftedScoreAddTime len (shift j) ≤ selectorLocatorShiftedScoreAddTime len 0 := by
      simp [selectorLocatorShiftedScoreAddTime,selectorLocatorScoreAddTime]
    have hRead0Z : mem ((desc : ℤ)+2*(j : ℤ)).toNat = (src j : ℤ) := by
      rw [show ((desc : ℤ)+2*(j : ℤ)).toNat = desc+2*j by omega]
      exact hRead0
    have hRead1Z' : mem ((desc : ℤ)+2*(j : ℤ)+1).toNat = (shift j : ℤ) := by
      rw [show ((desc : ℤ)+2*(j : ℤ)+1).toNat = desc+2*j+1 by omega]
      exact hRead1
    refine Ends.callTo hCall ?_ (by light_side [input,hRead0,hRead0Z,hRead1Z,hRead1Z']) (by omega) (by light_time)
    rintro ret out ⟨_,hRead,hKeep⟩
    let f := selectorLocatorShiftedAddedDigit a (b j) (shift j)
    have hStep : sum (j+1) = sum j+value j := Finset.sum_range_succ _ _
    have hTotal' : sum count < 2^len := hTotal
    have hBound : sum (j+1) < 2^len :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (show j+1 ≤ count by omega))).trans_lt hTotal'
    have hValue := selectorLocatorShiftedAdd_value a (b j) len (shift j) hShift
    change selectorLocatorScorePrefix 2 f len + 2^len *
      selectorLocatorCarry (fun i => a (shift j+i)) (b j) (len-shift j) =
      selectorLocatorScorePrefix 2 a len+value j at hValue
    rw [hValueA,← hStep] at hValue
    have hCarry : selectorLocatorCarry (fun i => a (shift j+i)) (b j) (len-shift j) = 0 := by
      by_contra! hNonzero
      have hMul := Nat.le_mul_of_pos_right (2^len) (Nat.pos_of_ne_zero hNonzero)
      omega
    refine ⟨⟨f,?_,by simpa [hCarry] using hValue⟩,fun z hz => (hKeep z hz).trans (hFrame z hz)⟩
    intro i hi
    refine ⟨?_,hRead i hi⟩
    unfold f selectorLocatorShiftedAddedDigit
    split
    · exact (hReadA i hi).1
    · exact Nat.mod_lt _ (by decide)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side [input]
  · light_time
  · light_time

open APSP.PriceCertificate in
/-- The conditional-expectation score is a sum of cached products at exact
binary offsets. A dependent restricted column family contributes zero. -/
theorem selectorLocatorFamilyNumerator_factored {I : Type*} (m k : ℕ)
    (family : Finset I) (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (hLeft : ∀ i ∈ family,
      (assigned i).1.length + (mask.map fun f => (f i).1).count true = m)
    (hRight : ∀ i ∈ family,
      (assigned i).2.length + (mask.map fun f => (f i).2).count true = k) :
    binaryLocatorFamilyNumerator m k family mask assigned =
    ∑ i ∈ family,
      let r := (mask.map fun f => (f i).1).count true
      let s := (mask.map fun f => (f i).2).count true
      (if binaryIndependent (assigned i).1 && binaryIndependent (assigned i).2 then
        (∏ q ∈ Finset.range r, (2^(r-q)-1)) * ∏ q ∈ Finset.range s, (2^(s-q)-1)
        else 0) *
      2^(((m+k)*mask.length-(m*r+k*s)) +
        (∑ q ∈ Finset.range r, ((assigned i).1.length+q)) +
        (∑ q ∈ Finset.range s, ((assigned i).2.length+q))) := by
  unfold binaryLocatorFamilyNumerator
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [selectorLocatorScoreNumerator_factor _ _ _ (hLeft i hi),
    selectorLocatorScoreNumerator_factor _ _ _ (hRight i hi),Nat.shiftLeft_eq]
  cases binaryIndependent (assigned i).1 <;>
    cases binaryIndependent (assigned i).2 <;>
    simp [pow_add] <;> ac_rfl

/-- Write repeated-source descriptors for shifts 0 through count-1,
then accumulate them. This multiplies by the all-ones binary factor. -/
def selectorLocatorMersenneMultiplyBody (pAcc : ℕ) : Stmt :=
  .for 5 (v 4)
    (.store (v 3 +' k 2 *' v 5) (v 2) ;;
     .store (v 3 +' k 2 *' v 5 +' k 1) (v 5)) ;;
  .call pAcc [v 0,v 1,v 3,v 4] 0

theorem selectorLocatorMersenneMultiply_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pAcc pFill pShift pAdd dst len src desc count : ℕ} (digits : ℕ → ℕ) (value : ℕ)
    (he : P[entry]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShiftCode : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hDst : dst+len ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSrc : src+len ≤ lim.space)
    (hDstDesc : Apart dst len desc (2*count))
    (hSrcDesc : Apart src len desc (2*count)) (hSrcDst : Apart src len dst len)
    (hCount : count ≤ len)
    (hDigits : ∀ i < len, digits i < 2 ∧ μ (src+i) = (digits i : ℤ))
    (hValue : ∀ j < count, selectorLocatorScorePrefix 2 digits (len-j) = value)
    (hFit : (2^count-1)*value < 2^len) :
    Meets lim P entry d [dst,len,src,desc,count] μ
      (count*75+selectorLocatorScoreAccumulateTime len count+60) (fun ret out =>
        ret = 0 ∧ SelectorLocatorLoadedScore out dst len ((2^count-1)*value) ∧
        SameOutside2 μ out desc (2*count) dst len) := by
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (desc+2*i) = (src : ℤ) ∧ mem (desc+2*i+1) = (i : ℤ)) ∧
    SameOutside μ mem desc (2*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorMersenneMultiplyBody
  refine Ends.next (count*75+15) (Ends.forScratch [] Inv count 65
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCountW ?_) ?_
  · intro j loc mem hj hInv
    light_store (desc+2*j) (src : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (desc+2*j+1) (j : ℤ) using Nat.cast_add,Nat.cast_mul
    constructor
    · intro i hi
      change Function.update (Function.update mem (desc+2*j) (src : ℤ)) (desc+2*j+1) (j : ℤ)
          (desc+2*i) = _ ∧
        Function.update (Function.update mem (desc+2*j) (src : ℤ)) (desc+2*j+1) (j : ℤ)
          (desc+2*i+1) = _
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (hInv.1 i hlt).1
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (hInv.1 i hlt).2
      · exact ⟨by rw [Function.update_of_ne (by omega),Function.update_self],
          Function.update_self ..⟩
    · exact (hInv.2.write (by unfold Outside; omega) _).write (by unfold Outside; omega) _
  · intro loc mem h
    have hSum : (∑ j ∈ Finset.range count, 2^j*selectorLocatorScorePrefix 2 digits (len-j)) =
        (2^count-1)*value := by
      have hGeom (n : ℕ) : (∑ j ∈ Finset.range n, 2^j) = 2^n-1 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ,ih,pow_succ]
          have := Nat.two_pow_pos n
          omega
      rw [← hGeom count,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hValue j (Finset.mem_range.mp hj)])
    have hRun := selectorLocatorScoreAccumulate_meets (d := d+1) (fun _ => src) (fun j => j)
      (fun _ => digits) hAcc hFill hShiftCode hAdd (by omega) hSpace hSmall hDst hDesc hDstDesc
      (fun j hj => h.1 j hj)
      (fun j hj => ⟨by omega,by omega, by
        unfold Apart at hSrcDst ⊢
        omega⟩)
      (fun j hj i hi => ⟨(hDigits i (by omega)).1,
        (h.2 _ (by unfold Apart at hSrcDesc; unfold Outside; omega)).trans (hDigits i (by omega)).2⟩)
      (by rwa [hSum])
    refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
    intro ret out hOut
    refine ⟨hOut.1, ?_, ?_⟩
    · simpa only [hSum] using hOut.2.1
    · intro x hx
      exact (hOut.2.2 _ hx.2).trans (h.2 _ hx.1)
  · light_time
  · light_time

/-- A represented value that fits in a shorter prefix has no contribution
from the omitted high digits. -/
theorem selectorLocatorScorePrefix_truncate (digits : ℕ → ℕ) {len short value : ℕ}
    (hShort : short ≤ len) (hValue : selectorLocatorScorePrefix 2 digits len = value)
    (hFit : value < 2^short) :
    selectorLocatorScorePrefix 2 digits short = value := by
  have hSplit := selectorLocatorScorePrefix_split digits short (len-short)
  rw [Nat.add_sub_of_le hShort,hValue] at hSplit
  have hZero : selectorLocatorScorePrefix 2 (fun j => digits (short+j)) (len-short) = 0 := by
    by_contra! h
    have hMul := Nat.le_mul_of_pos_right (2^short) (Nat.pos_of_ne_zero h)
    omega
  rw [hZero,Nat.mul_zero,Nat.add_zero] at hSplit
  exact hSplit.symm

/-- A shifted read sees the same canonical digits and the same value when
the value fits in the requested number of limbs. -/
theorem selectorLocatorLoadedScore_canonical_truncate
    {μ : ℕ → ℤ} {base len short value : ℕ}
    (h : SelectorLocatorLoadedScore μ base len value)
    (hShort : short ≤ len) (hFit : value < 2^short) :
    (∀ i < short, value / 2^i % 2 < 2 ∧ μ (base+i) = ((value / 2^i % 2 : ℕ) : ℤ)) ∧
      selectorLocatorScorePrefix 2 (fun i => value / 2^i % 2) short = value := by
  obtain ⟨hDigits,hValue⟩ := selectorLocatorLoadedScore_canonical h
  exact ⟨fun i hi => ⟨Nat.mod_lt _ (by decide),hDigits i (hi.trans_le hShort)⟩,
    selectorLocatorScorePrefix_truncate _ hShort hValue hFit⟩

/-- The product-size check suffices to use a previously loaded score as
the input. No separate invariant for high zero limbs is necessary. -/
theorem selectorLocatorMersenneMultiply_loaded_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pAcc pFill pShift pAdd dst len src desc count value : ℕ}
    (he : P[entry]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShiftCode : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hDst : dst+len ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSrc : src+len ≤ lim.space)
    (hDstDesc : Apart dst len desc (2*count))
    (hSrcDesc : Apart src len desc (2*count)) (hSrcDst : Apart src len dst len)
    (hCount : count ≤ len)
    (hLoaded : SelectorLocatorLoadedScore μ src len value)
    (hFit : (2^count-1)*value < 2^len) :
    Meets lim P entry d [dst,len,src,desc,count] μ
      (count*75+selectorLocatorScoreAccumulateTime len count+60) (fun ret out =>
        ret = 0 ∧ SelectorLocatorLoadedScore out dst len ((2^count-1)*value) ∧
        SameOutside2 μ out desc (2*count) dst len) := by
  obtain ⟨digits,hDigits,hValue⟩ := hLoaded
  refine selectorLocatorMersenneMultiply_meets digits value he hAcc hFill hShiftCode hAdd
    hDepth hSpace hSmall hDst hDesc hSrc hDstDesc hSrcDesc hSrcDst hCount hDigits ?_ hFit
  intro j hj
  apply selectorLocatorScorePrefix_truncate digits (Nat.sub_le _ _) hValue
  have hFactor : 2^j ≤ 2^count-1 := by
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hj
    omega
  have hMul := (Nat.mul_le_mul_right value hFactor).trans_lt hFit
  rw [← Nat.add_sub_of_le (hj.le.trans hCount),pow_add] at hMul
  exact Nat.lt_of_mul_lt_mul_left hMul

/-- Product of the first n all-ones binary factors. -/
def selectorLocatorOddFactorPrefix (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (2^(i+1)-1)

theorem selectorLocatorOddFactorPrefix_succ (n : ℕ) :
    selectorLocatorOddFactorPrefix (n+1) = (2^(n+1)-1)*selectorLocatorOddFactorPrefix n := by
  rw [selectorLocatorOddFactorPrefix,Finset.prod_range_succ,mul_comm]
  rfl

theorem selectorLocatorOddFactorPrefix_eq (n : ℕ) :
    selectorLocatorOddFactorPrefix n = ∏ i ∈ Finset.range n, (2^(n-i)-1) := by
  unfold selectorLocatorOddFactorPrefix
  rw [← Finset.prod_range_reflect (fun j => 2^(j+1)-1) n]
  apply Finset.prod_congr rfl
  intro i hi
  rw [show n-1-i+1 = n-i by have := Finset.mem_range.mp hi; omega]

/-- A simple bit-width bound for the cached all-ones products. -/
theorem selectorLocatorOddFactorPrefix_width (n : ℕ) :
    selectorLocatorOddFactorPrefix n < 2^(n*(n+1)+1) := by
  induction n with
  | zero => simp [selectorLocatorOddFactorPrefix]
  | succ n ih =>
    rw [selectorLocatorOddFactorPrefix_succ]
    have hUpper : (2^(n+1)-1 : ℕ) ≤ 2^(n+1) := Nat.sub_le _ _
    calc
      _ ≤ 2^(n+1) * selectorLocatorOddFactorPrefix n := Nat.mul_le_mul_right _ hUpper
      _ < 2^(n+1) * 2^(n*(n+1)+1) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 2^((n+1)+(n*(n+1)+1)) := (pow_add ..).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith

/-- The pair cache fits in a uniform width determined by its index bounds. -/
theorem selectorLocatorOddFactorPair_width {r s m k len : ℕ}
    (hr : r ≤ m) (hs : s ≤ k) (hlen : m*(m+1)+1+(k*(k+1)+1) ≤ len) :
    selectorLocatorOddFactorPrefix r * selectorLocatorOddFactorPrefix s < 2^len := by
  have hm : r*(r+1) ≤ m*(m+1) := Nat.mul_le_mul hr (by omega)
  have hk : s*(s+1) ≤ k*(k+1) := Nat.mul_le_mul hs (by omega)
  calc
    _ ≤ 2^(r*(r+1)+1) * selectorLocatorOddFactorPrefix s :=
      Nat.mul_le_mul_right _ (selectorLocatorOddFactorPrefix_width r).le
    _ < 2^(r*(r+1)+1) * 2^(s*(s+1)+1) :=
      Nat.mul_lt_mul_of_pos_left (selectorLocatorOddFactorPrefix_width s) (by positivity)
    _ = 2^((r*(r+1)+1)+(s*(s+1)+1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Extend a preloaded score by the successive all-ones factors. -/
def selectorLocatorOddFactorRowBody (pMultiply : ℕ) : Stmt :=
  .for 5 (v 3) (
    .call pMultiply [v 0 +' v 1 *' (v 5 +' k 1),v 1,
      v 0 +' v 1 *' v 5,v 2,v 5 +' k 1] 6) ;;
  .set 0 (k 0)

theorem selectorLocatorOddFactorRow_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pFill pMultiply pAcc pShift pAdd table len desc count seed : ℕ}
    (he : P[entry]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hFill : P[pFill]? = some fillBody)
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hTable : table+len*(count+1) ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSep : Apart table (len*(count+1)) desc (2*count))
    (hCount : count ≤ len)
    (hSeed : SelectorLocatorLoadedScore μ table len seed)
    (hFit : ∀ j ≤ count, selectorLocatorOddFactorPrefix j * seed < 2^len) :
    let stepFuel := count*75+selectorLocatorScoreAccumulateTime len count+60
    Meets lim P entry d [table,len,desc,count] μ
      (count*(stepFuel+90)+25) (fun ret out =>
        ret = 0 ∧
        (∀ j ≤ count, SelectorLocatorLoadedScore out (table+len*j) len (selectorLocatorOddFactorPrefix j * seed)) ∧
        SameOutside2 μ out table (len*(count+1)) desc (2*count)) := by
  intro stepFuel
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ j ≤ t, SelectorLocatorLoadedScore mem (table+len*j) len
      (selectorLocatorOddFactorPrefix j * seed)) ∧
    SameOutside2 μ mem table (len*(count+1)) desc (2*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorOddFactorRowBody
  refine Ends.next (count*(stepFuel+90)+15) (Ends.forScratch [6] Inv count (stepFuel+80)
    ?_ ?_ ?_ (by intros; light_side) (by simp) (by simp) hCountW ?_) ?_
  · constructor
    · intro j hj
      have he : j = 0 := by omega
      subst j
      simpa [selectorLocatorOddFactorPrefix] using hSeed
    · intro x _
      rfl
  · intro j loc mem hj hInv
    let src := table+len*j
    let dst := table+len*(j+1)
    have hMul : len*(j+1) ≤ len*count := Nat.mul_le_mul_left _ (by omega)
    have hLast : len*(j+1)+len ≤ len*(count+1) := by
      rw [Nat.mul_succ len count]
      omega
    have hAddr : src+len = dst := by simp [src,dst,Nat.mul_succ,Nat.add_assoc]
    have hD : desc+2*(j+1) ≤ desc+2*count := by omega
    have sep (base : ℕ) (hb : table ≤ base) (he : base+len ≤ table+len*(count+1)) :
        Apart base len desc (2*(j+1)) := by unfold Apart at hSep ⊢; omega
    have hCall := selectorLocatorMersenneMultiply_loaded_meets (d := d+1) (μ := mem)
      (dst := dst) (src := src) (count := j+1) hMultiply hAcc hFill hShift hAdd
      (by omega) hSpace hSmall (by dsimp [dst]; omega) (hD.trans hDesc)
      (by dsimp [src,dst] at hAddr; dsimp [src]; omega)
      (sep dst (by dsimp [dst]; omega) (by dsimp [dst]; omega))
      (sep src (by dsimp [src]; omega) (by dsimp [src,dst] at hAddr; dsimp [src]; omega))
      (Or.inl hAddr.le) (by omega) (hInv.1 j le_rfl)
      (by rw [← mul_assoc, ← selectorLocatorOddFactorPrefix_succ]; exact hFit _ (by omega))
    have hFuel : (j+1)*75+selectorLocatorScoreAccumulateTime len (j+1)+60 ≤ stepFuel := by
      unfold stepFuel selectorLocatorScoreAccumulateTime
      gcongr <;> omega
    have hRun := hCall.mono hFuel (fun _ _ h => h)
    have hPrev : (len : ℤ)*j ≤ lim.word := by
      have hh : ((len*j : ℕ) : ℤ) ≤ lim.word := by dsimp [src,dst] at hAddr; omega
      exact_mod_cast hh
    have hNext : (len : ℤ)*(j+1) ≤ lim.word := by
      have hh : ((len*(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
      push_cast at hh
      exact hh
    have hNextCast : (len : ℤ)*(j+1) = ((len*(j+1) : ℕ) : ℤ) := by push_cast; rfl
    have hDstW : (table : ℤ) + (len : ℤ)*(j+1) ≤ lim.word := by rw [hNextCast]; omega
    have hNextNonneg : 0 ≤ (len : ℤ)*(j+1) := by positivity
    have hPrevNonneg : 0 ≤ (len : ℤ)*j := by positivity
    light_call hRun using src,dst,Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨_,hNew,hFrame⟩ := hPost
    constructor
    · intro i hi
      obtain hlt | rfl := lt_or_eq_of_le hi
      · obtain ⟨digits,hDigits,hVal⟩ := hInv.1 i (by omega)
        have hBefore := Nat.mul_le_mul_left len (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        refine ⟨digits,fun t ht => ⟨(hDigits t ht).1,?_⟩,hVal⟩
        change out (table + len * i + t) = (digits t : ℤ)
        rw [hFrame _ ⟨?_,?_⟩]
        · exact (hDigits t ht).2
        · unfold Apart at hSep
          unfold Outside
          omega
        · unfold Outside
          dsimp [dst]
          omega
      · simpa only [selectorLocatorOddFactorPrefix_succ, mul_assoc] using hNew
    · intro x hx
      exact (hFrame _ ⟨by unfold Outside at hx ⊢; have := hx.2; omega,
        by have := hx.1; unfold Outside at this ⊢; dsimp [dst]; omega⟩).trans (hInv.2 x hx)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

/-- Initialize a table of fixed-length scores, starting from the empty
product and multiplying the previous row by the next all-ones factor. -/
def selectorLocatorOddFactorTableBody (pFill pRow : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 4 ;;
  .store (v 0) (k 1) ;;
  .call pRow [v 0,v 1,v 2,v 3] 0

theorem selectorLocatorOddFactorTable_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pFill pRow pMultiply pAcc pShift pAdd table len desc count : ℕ}
    (he : P[entry]? = some (selectorLocatorOddFactorTableBody pFill pRow))
    (hFill : P[pFill]? = some fillBody)
    (hRow : P[pRow]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hTable : table+len*(count+1) ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSep : Apart table (len*(count+1)) desc (2*count))
    (hLen : 0 < len) (hCount : count ≤ len)
    (hFit : ∀ j ≤ count, selectorLocatorOddFactorPrefix j < 2^len) :
    let stepFuel := count*75+selectorLocatorScoreAccumulateTime len count+60
    Meets lim P entry d [table,len,desc,count] μ
      (fillTime len+count*(stepFuel+90)+80) (fun ret out =>
        ret = 0 ∧
        (∀ j ≤ count, SelectorLocatorLoadedScore out (table+len*j) len (selectorLocatorOddFactorPrefix j)) ∧
        SameOutside2 μ out table (len*(count+1)) desc (2*count)) := by
  intro stepFuel
  have hLenLe : len ≤ len*(count+1) := by
    simpa using Nat.mul_le_mul_left len (Nat.succ_le_succ (Nat.zero_le count))
  apply Meets.of_body he
  unfold selectorLocatorOddFactorTableBody
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (dst := table) (n := len)
    (x := 0) hFill hSpace (by omega)) ?_ (by light_side) (by omega) (by light_time)
  rintro aux mem ⟨hZero,hKeep⟩
  light_store table (1 : ℤ)
  have hSeed : SelectorLocatorLoadedScore (Function.update mem table 1) table len 1 := by
    let digits (i : ℕ) := if i = 0 then 1 else 0
    refine ⟨digits,?_,?_⟩
    · intro i hi
      change digits i < 2 ∧ Function.update mem table 1 (table+i) = (digits i : ℤ)
      by_cases hi0 : i = 0
      · subst i
        simp [digits]
      · rw [Function.update_of_ne (by omega),hZero i (by simpa using hi),List.getElem_replicate]
        simp [digits,hi0]
    · unfold selectorLocatorScorePrefix
      rw [Finset.sum_eq_single 0]
      · simp [digits]
      · intro i _ hi
        simp [digits,hi]
      · intro h
        exact (h (Finset.mem_range.mpr hLen)).elim
  have hRun := selectorLocatorOddFactorRow_meets (d := d+1) hRow hFill hMultiply
    hAcc hShift hAdd (by omega) hSpace hSmall hTable hDesc hSep hCount hSeed
    (by simpa using hFit)
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by dsimp [stepFuel]; light_time)
  rintro ret out ⟨hret,hvals,hframe⟩
  refine ⟨hret,by simpa using hvals,?_⟩
  intro x hx
  have hxT := hx.1
  unfold Outside at hxT
  change out x = μ x
  rw [hframe x hx,Function.update_of_ne (by omega),hKeep _ (by unfold Outside; omega)]

/-- Copy a left prefix product into a cache row and extend it across right counts. -/
def selectorLocatorOddFactorCopyRowBody (pCopy pRow : ℕ) : Stmt :=
  .call pCopy [v 4,v 0,v 1] 5 ;;
  .call pRow [v 0,v 1,v 2,v 3] 0

theorem selectorLocatorOddFactorCopyRow_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pCopy pRow pFill pMultiply pAcc pShift pAdd table len desc count src seed : ℕ}
    (he : P[entry]? = some (selectorLocatorOddFactorCopyRowBody pCopy pRow))
    (hCopy : P[pCopy]? = some copyBody)
    (hRow : P[pRow]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hFill : P[pFill]? = some fillBody)
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hTable : table+len*(count+1) ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hSep : Apart table (len*(count+1)) desc (2*count))
    (hCount : count ≤ len)
    (hSrc : src+len ≤ table)
    (hSeed : SelectorLocatorLoadedScore μ src len seed)
    (hFit : ∀ j ≤ count, selectorLocatorOddFactorPrefix j * seed < 2^len) :
    let stepFuel := count*75+selectorLocatorScoreAccumulateTime len count+60
    Meets lim P entry d [table,len,desc,count,src] μ
      (copyTime len+count*(stepFuel+90)+70) (fun ret out =>
        ret = 0 ∧
        (∀ j ≤ count, SelectorLocatorLoadedScore out (table+len*j) len (selectorLocatorOddFactorPrefix j * seed)) ∧
        SameOutside2 μ out table (len*(count+1)) desc (2*count)) := by

  intro stepFuel
  have hLenLe : len ≤ len*(count+1) := by
    simpa using Nat.mul_le_mul_left len (Nat.succ_le_succ (Nat.zero_le count))
  apply Meets.of_body he
  unfold selectorLocatorOddFactorCopyRowBody
  refine Ends.callToThen (copy_meets (d := d+1) hCopy hSpace (by omega) (by omega) (Or.inl hSrc))
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨hRead,hKeep⟩
  have hSeed' : SelectorLocatorLoadedScore mid table len seed := by
    obtain ⟨digits,hDigits,hVal⟩ := hSeed
    exact ⟨digits,fun i hi => ⟨(hDigits i hi).1,(hRead i hi).trans (hDigits i hi).2⟩,hVal⟩
  have hRun := selectorLocatorOddFactorRow_meets (d := d+1) hRow hFill hMultiply
    hAcc hShift hAdd (by omega) hSpace hSmall hTable hDesc hSep hCount hSeed' hFit
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by dsimp [stepFuel]; light_time)
  rintro ret out ⟨hRet,hVals,hFrame⟩
  refine ⟨hRet,hVals,fun x hx => (hFrame x hx).trans (hKeep x ?_)⟩
  have hxT := hx.1
  unfold Outside at hxT ⊢
  omega

/-- Write all live factor-cache rows from the initialized left prefix table.
ABI: cache, limb width, descriptor scratch, largest right count, number of left
rows, row stride, prefix table. -/
def selectorLocatorOddFactorGridBody (pCopyRow : ℕ) : Stmt :=
  .for 7 (v 4) (
    .call pCopyRow [v 0 +' v 7 *' v 5,v 1,v 2,v 3,v 6 +' v 7 *' v 1] 8) ;;
  .set 0 (k 0)

theorem selectorLocatorOddFactorGrid_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pCopyRow pCopy pRow pFill pMultiply pAcc pShift pAdd
      table len desc count rows source : ℕ}
    (he : P[entry]? = some (selectorLocatorOddFactorGridBody pCopyRow))
    (hCopyRow : P[pCopyRow]? = some (selectorLocatorOddFactorCopyRowBody pCopy pRow))
    (hCopy : P[pCopy]? = some copyBody)
    (hRow : P[pRow]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hFill : P[pFill]? = some fillBody)
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hLen : 0 < len) (hCount : count ≤ len) (hRows : 0 < rows)
    (hSrc : source+rows*len ≤ table)
    (hGrid : table+rows*(len*(count+1)) ≤ desc) (hDesc : desc+2*count ≤ lim.space)
    (hSeeds : ∀ r < rows, SelectorLocatorLoadedScore μ (source+r*len) len
      (selectorLocatorOddFactorPrefix r))
    (hFit : ∀ r < rows, ∀ s ≤ count,
      selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r < 2^len) :
    let stride := len*(count+1)
    let rowFuel := copyTime len+count*(count*75+selectorLocatorScoreAccumulateTime len count+150)+70
    Meets lim P entry d [table,len,desc,count,rows,stride,source] μ
      (rows*(rowFuel+90)+25) (fun ret out =>
        ret = 0 ∧
        (∀ r < rows, ∀ s ≤ count, SelectorLocatorLoadedScore out (table+r*stride+len*s) len
          (selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r)) ∧
        SameOutside2 μ out table (rows*stride) desc (2*count)) := by
  intro stride rowFuel
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ r < t, ∀ s ≤ count, SelectorLocatorLoadedScore mem (table+r*stride+len*s) len
      (selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r)) ∧
    SameOutside2 μ mem table (rows*stride) desc (2*count)
  have hRowsNat : rows ≤ rows*len := by
    simpa using Nat.mul_le_mul_left rows (show 1 ≤ len by omega)
  have hRowsW : (rows : ℤ) ≤ lim.word := by omega
  have hStrideW : (stride : ℤ) ≤ lim.word := by
    have hs : stride ≤ rows*stride := by simpa using Nat.mul_le_mul_right stride (show 1 ≤ rows by omega)
    change table+rows*stride ≤ desc at hGrid
    omega
  change table+rows*stride ≤ desc at hGrid
  apply Meets.of_body he
  unfold selectorLocatorOddFactorGridBody
  refine Ends.next (rows*(rowFuel+90)+15) (Ends.forScratch [8] Inv rows (rowFuel+80)
    ?_ ?_ ?_ (by intros; light_side) (by simp) (by simp) hRowsW ?_) ?_
  · exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  · intro j loc mem hj hInv
    let dst := table+j*stride
    let src := source+j*len
    have hDstLast : dst+stride ≤ desc := by
      have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h
      dsimp [dst]
      omega
    have hSrcLast : src+len ≤ table := by
      have h := Nat.mul_le_mul_right len (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h
      dsimp [src]
      omega
    have hSeed : SelectorLocatorLoadedScore mem src len (selectorLocatorOddFactorPrefix j) := by
      obtain ⟨digits,hDigits,hVal⟩ := hSeeds j hj
      refine ⟨digits,fun i hi => ⟨(hDigits i hi).1,?_⟩,hVal⟩
      exact (hInv.2 _ ⟨Or.inl (by omega),Or.inl (by omega)⟩).trans (hDigits i hi).2
    have hRun := selectorLocatorOddFactorCopyRow_meets (d := d+1) hCopyRow hCopy hRow
      hFill hMultiply hAcc hShift hAdd (by omega) hSpace hSmall
      (by change dst+stride ≤ lim.space; omega) hDesc
      (Or.inl hDstLast) hCount (hSrcLast.trans (by dsimp [dst]; omega)) hSeed (hFit j hj)
    have hCall := hRun.mono (show _ ≤ rowFuel by simp [rowFuel, Nat.add_assoc]) (fun _ _ h => h)
    have hDstW : (dst : ℤ) ≤ lim.word := by omega
    have hSrcW : (src : ℤ) ≤ lim.word := by omega
    have hDstCast : (dst : ℤ) = (table : ℤ)+(j : ℤ)*stride := by simp [dst]
    have hSrcCast : (src : ℤ) = (source : ℤ)+(j : ℤ)*len := by simp [src]
    have hMulDst : 0 ≤ (j : ℤ)*stride := by positivity
    have hMulSrc : 0 ≤ (j : ℤ)*len := by positivity
    light_call hCall using dst,src,Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨_,hNew,hFrame⟩ := hPost
    constructor
    · intro r hr s hs
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hr
      · obtain ⟨digits,hDigits,hVal⟩ := hInv.1 r hlt s hs
        have hRowEnd : r*stride+stride ≤ j*stride := by
          simpa only [Nat.succ_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hlt)
        have hColEnd : len*s+len ≤ stride := by
          simpa only [stride,Nat.mul_succ] using Nat.mul_le_mul_left len (Nat.succ_le_succ hs)
        refine ⟨digits,fun i hi => ⟨(hDigits i hi).1,?_⟩,hVal⟩
        change out (table+r*stride+len*s+i) = (digits i : ℤ)
        exact (hFrame _ ⟨Or.inl (by change table+r*stride+len*s+i < table+j*stride; omega),
          Or.inl (by dsimp [dst] at hDstLast; omega)⟩).trans (hDigits i hi).2
      · exact hNew s hs
    · intro x hx
      have hRowEnd : dst+stride ≤ table+rows*stride := by
        have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at h
        dsimp [dst]
        omega
      exact (hFrame _ ⟨by have ht := hx.1; unfold Outside at ht ⊢; dsimp only [dst]; omega, hx.2⟩).trans
        (hInv.2 x hx)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

/-- Each pair has an inactive pointer to the shared zero and an active pointer
to its row-major factor product. ABI: directory, grid, zero, width, pairs. -/
def selectorLocatorFactorDirectoryBody : Stmt :=
  .for 5 (v 4) (
    .store (v 0 +' k 2 *' v 5) (v 2) ;;
    .store (v 0 +' k 2 *' v 5 +' k 1) (v 1 +' v 3 *' v 5)) ;;
  .set 0 (k 0)

theorem selectorLocatorFactorDirectory_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry directory grid zero len pairs : ℕ}
    (he : P[entry]? = some selectorLocatorFactorDirectoryBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDir : directory+2*pairs ≤ lim.space)
    (hGrid : grid+len*pairs ≤ lim.space)
    (hLen : len ≤ lim.space) (hZero : zero ≤ lim.space) :
    Meets lim P entry d [directory,grid,zero,len,pairs] μ (pairs*100+25)
      (fun ret out => ret = 0 ∧
        (∀ i < pairs, out (directory+2*i) = (zero : ℤ) ∧
          out (directory+2*i+1) = ((grid+len*i : ℕ) : ℤ)) ∧
        SameOutside μ out directory (2*pairs)) := by
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < t, mem (directory+2*i) = (zero : ℤ) ∧
      mem (directory+2*i+1) = ((grid+len*i : ℕ) : ℤ)) ∧
    SameOutside μ mem directory (2*pairs)
  have hPairs : (pairs : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorFactorDirectoryBody
  refine Ends.next (pairs*100+15) (Ends.forScratch [] Inv pairs 90
    ?_ ?_ ?_ (by intros; light_side) (by simp) (by simp) hPairs ?_) ?_
  · exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  · intro j loc mem hj hInv
    have hProd := Nat.mul_le_mul_left len hj.le
    have hProdW : (len : ℤ)*j ≤ lim.word := by
      have h : ((len*j : ℕ) : ℤ) ≤ lim.word := by omega
      simpa using h
    have hAddrW : (grid : ℤ)+(len : ℤ)*j ≤ lim.word := by
      have h : ((grid+len*j : ℕ) : ℤ) ≤ lim.word := by omega
      simpa using h
    have hProdNN : 0 ≤ (len : ℤ)*j := by positivity
    light_store (directory+2*j) (zero : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (directory+2*j+1) ((grid+len*j : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
    constructor
    · intro i hi
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp hi
      · obtain ⟨hz,hg⟩ := hInv.1 i hlt
        constructor
        · simpa only [Function.update_of_ne (show directory+2*i ≠ directory+2*j+1 by omega),
            Function.update_of_ne (show directory+2*i ≠ directory+2*j by omega)] using hz
        · simpa only [Function.update_of_ne (show directory+2*i+1 ≠ directory+2*j+1 by omega),
            Function.update_of_ne (show directory+2*i+1 ≠ directory+2*j by omega)] using hg
      · subst i
        constructor
        · simp only [Function.update_of_ne (show directory+2*j ≠ directory+2*j+1 by omega),
            Function.update_self]
        · exact Function.update_self ..
    · exact (hInv.2.write (by unfold Outside; omega) _).write (by unfold Outside; omega) _
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLocatorScoreDescriptorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLocatorTriangle (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i+1)

theorem selectorLocatorScoreShift_eq (m k round r s : ℕ)
    (hr : r ≤ m) (hs : s ≤ k) (hr' : r ≤ round) (hs' : s ≤ round) :
    ((m+k)*round-(m*r+k*s)) +
      (∑ q ∈ Finset.range r, (m-r+q)) +
      (∑ q ∈ Finset.range s, (k-s+q)) =
      (m+k)*round-(selectorLocatorTriangle r+selectorLocatorTriangle s) := by
  have hSum (d t : ℕ) (ht : t ≤ d) :
      (∑ q ∈ Finset.range t, (d-t+q)) + selectorLocatorTriangle t = d*t := by
    unfold selectorLocatorTriangle
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    have hPair := Finset.sum_range_id_mul_two t
    have hSub : d-t+t = d := Nat.sub_add_cancel ht
    have hMul := congrArg (t * ·) hSub
    rw [Nat.mul_add] at hMul
    rcases t with _ | t
    · simp
    · simp only [Nat.add_sub_cancel] at hPair
      nlinarith
  have hm := Nat.mul_le_mul_left m hr'
  have hk := Nat.mul_le_mul_left k hs'
  have hL := hSum m r hr
  have hR := hSum k s hs
  rw [Nat.add_mul]
  omega

/-- Build one score descriptor from remaining counts and the joint independence bit.
The cache has two pointer slots per count pair, with the dependent slot pointing at zero.
ABI [destination, pointer directory, triangle table, right radix, left, right, live, round budget]. -/
def selectorLocatorScoreDescriptorBody : Stmt :=
  .set 8 (v 4 *' v 3 +' v 5) ;;
  .set 8 (v 1 +' k 2 *' v 8 +' v 6) ;;
  .set 9 (M (v 2 +' v 4) +' M (v 2 +' v 5)) ;;
  .store (v 0) (M (v 8)) ;;
  .store (v 0 +' k 1) (v 7 -' v 9) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1200000 in
theorem selectorLocatorScoreDescriptor_meets
    {lim : Limits} {P : Program} {d entry dst directory triangle radix r s live budget ptr : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLocatorScoreDescriptorBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 2 ≤ lim.word)
    (hDst : dst+2 ≤ lim.space)
    (hAddr : directory+2*(r*radix+s)+live < lim.space)
    (hTriangleR : triangle+r < lim.space) (hTriangleS : triangle+s < lim.space)
    (hRadix : radix ≤ lim.space) (hLive : live ≤ 1)
    (hBudget : selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget)
    (hBudgetW : (budget : ℤ) ≤ lim.word) (hPtr : ptr ≤ lim.space)
    (hDirectory : μ (directory+2*(r*radix+s)+live) = (ptr : ℤ))
    (hR : μ (triangle+r) = (selectorLocatorTriangle r : ℤ))
    (hS : μ (triangle+s) = (selectorLocatorTriangle s : ℤ)) :
    Meets lim P entry d [dst,directory,triangle,radix,r,s,live,budget] μ 90
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle r+selectorLocatorTriangle s) : ℕ) ∧
        SameOutside μ out dst 2) := by
  have hPairW : (r*radix+s : ℕ) ≤ lim.space := by omega
  have hDirW : directory ≤ lim.space := by omega
  have hPtrW : (ptr : ℤ) ≤ lim.word := by omega
  have hR' : μ ((triangle : ℤ)+r).toNat = (selectorLocatorTriangle r : ℤ) := by
    rw [← Nat.cast_add, Int.toNat_natCast]
    exact hR
  have hS' : μ ((triangle : ℤ)+s).toNat = (selectorLocatorTriangle s : ℤ) := by
    rw [← Nat.cast_add, Int.toNat_natCast]
    exact hS
  let addr := directory+2*(r*radix+s)+live
  have hDirectory' : μ ((addr : ℕ) : ℤ).toNat = (ptr : ℤ) := by
    rw [Int.toNat_natCast]
    exact hDirectory
  have hDirectoryExpanded := hDirectory'
  simp only [addr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hDirectoryExpanded
  apply Meets.of_body he
  unfold selectorLocatorScoreDescriptorBody
  light_set ((r*radix+s : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
  light_set ((selectorLocatorTriangle r+selectorLocatorTriangle s : ℕ) : ℤ)
    using hR',hS',Nat.cast_add
  light_store dst (ptr : ℤ) using hDirectory',hDirectoryExpanded,addr,Nat.cast_add,Nat.cast_mul
  light_store (dst+1) ((budget-(selectorLocatorTriangle r+selectorLocatorTriangle s) : ℕ) : ℤ)
    using Nat.cast_add,Nat.cast_sub hBudget
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_⟩ (by light_side) (by light_time)
  · simp [Function.update_of_ne (show dst ≠ dst+1 by omega)]
  · simp
  · intro z hz
    unfold Outside at hz
    simp [Function.update_of_ne (show z ≠ dst+1 by omega),
      Function.update_of_ne (show z ≠ dst by omega)]

/-- Fill the table at indices 0 through count with prefix sums of 1,2,… . -/
def selectorLocatorTriangleTableBody : Stmt :=
  .store (v 0) (k 0) ;;
  .for 2 (v 1)
    (.store (v 0 +' v 2 +' k 1) (M (v 0 +' v 2) +' v 2 +' k 1)) ;;
  .set 0 (k 0)

theorem selectorLocatorTriangle_mono : Monotone selectorLocatorTriangle := by
  intro a b hab
  unfold selectorLocatorTriangle
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
    (fun _ _ _ => Nat.zero_le _)

theorem selectorLocatorTriangleTable_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {d entry dst count : ℕ}
    (he : P[entry]? = some selectorLocatorTriangleTableBody)
    (hRoom : dst+count+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTriangle : (selectorLocatorTriangle count : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,count] μ (65*count+40) (fun ret out =>
      ret = 0 ∧ (∀ i ≤ count, out (dst+i) = (selectorLocatorTriangle i : ℤ)) ∧
        SameOutside μ out dst (count+1)) := by
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    (∀ i ≤ t, mem (dst+i) = (selectorLocatorTriangle i : ℤ)) ∧
    SameOutside μ mem dst (count+1)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorTriangleTableBody
  light_store dst (0 : ℤ)
  refine Ends.next (65*count+15) (Ends.forScratch [] Inv count 55 ?_ ?_ ?_
    (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · constructor
    · intro i hi
      have h : i = 0 := by omega
      subst i
      simp [selectorLocatorTriangle]
    · intro i hi
      change Function.update μ dst 0 i = _
      rw [Function.update_of_ne (by unfold Outside at hi; omega)]
  · intro j loc mem hj hInv
    have hRead := hInv.1 j le_rfl
    have hSucc : selectorLocatorTriangle (j+1) = selectorLocatorTriangle j + j+1 := by
      unfold selectorLocatorTriangle
      rw [Finset.sum_range_succ,Nat.add_assoc]
    have hPrevFit : (selectorLocatorTriangle j : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (selectorLocatorTriangle_mono hj.le)).trans hTriangle
    have hNextFit : (selectorLocatorTriangle (j+1) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (selectorLocatorTriangle_mono hj)).trans hTriangle
    have hSum : (selectorLocatorTriangle (j+1) : ℤ) = (selectorLocatorTriangle j : ℤ)+j+1 := by
      exact_mod_cast hSucc
    light_store (dst+j+1) (selectorLocatorTriangle (j+1) : ℤ) using Nat.cast_add,hRead,hSum
    constructor
    · intro i hi
      change Function.update mem (dst+j+1) (selectorLocatorTriangle (j+1) : ℤ) (dst+i) = _
      obtain hlt | rfl := Nat.lt_or_eq_of_le hi
      · rw [Function.update_of_ne (by omega)]
        exact hInv.1 i (by omega)
      · exact Function.update_self ..
    · exact hInv.2.write (by unfold Outside; omega) _
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLocatorScoreContributionRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Run the two prefix rank tests, compute the remaining counts, and emit
the contribution descriptor. Both matrices are destructive workspaces.
ABI [left matrix, left width, left count, right matrix, right width, right count,
scratch, descriptor, factor directory, triangle table, right radix, round budget]. -/
def selectorLocatorScoreContributionBody (pRank pDescriptor : ℕ) : Stmt :=
  .call pRank [v 0,v 1,v 6,v 2] 12 ;;
  .call pRank [v 3,v 4,v 6,v 5] 13 ;;
  .call pDescriptor [v 7,v 8,v 9,v 10,v 1 -' v 2,v 4 -' v 5,v 12 *' v 13,v 11] 0

def selectorLocatorScoreContributionTime (m a k b : ℕ) :=
  selectorLocatorPrefixRankTime m a + selectorLocatorPrefixRankTime k b + 180

set_option maxHeartbeats 1800000 in
theorem selectorLocatorScoreContribution_meets
    {lim : Limits} {P : Program}
    {d entry pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin m) (ZMod 2)) (B : Matrix (Fin k) (Fin k) (ZMod 2))
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (ha : colsA.length ≤ m) (hb : colsB.length ≤ k)
    (hColsA : ∀ (j : Fin colsA.length) i, A i (Fin.castLE ha j) = colsA.get j i)
    (hColsB : ∀ (j : Fin colsB.length) i, B i (Fin.castLE hb j) = colsB.get j i)
    (he : P[entry]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hLoadA : SelectorGoodBinaryMatrixLoaded μ left A)
    (hLoadB : SelectorGoodBinaryMatrixLoaded μ right B)
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < left ∧ triangle+r < left ∧ triangle+s < left ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    Meets lim P entry d [left,m,colsA.length,right,k,colsB.length,scratch,dst,directory,
      triangle,radix,budget] μ (selectorLocatorScoreContributionTime m colsA.length k colsB.length)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  classical
  let r := m-colsA.length
  let s := k-colsB.length
  let okA := APSP.PriceCertificate.binaryIndependent colsA
  let okB := APSP.PriceCertificate.binaryIndependent colsB
  let live := (okA && okB).toNat
  let addr := directory+2*(r*radix+s)+live
  change addr < left ∧ triangle+r < left ∧ triangle+s < left ∧
    μ addr = (ptr : ℤ) ∧ μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
    μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
    selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget at hCache
  obtain ⟨hAddr,hTriR,hTriS,hDir,hTriReadR,hTriReadS,hBudget⟩ := hCache
  have hM := Nat.le_max_left m k
  have hK := Nat.le_max_right m k
  have hLW : (left : ℤ) ≤ lim.word := by omega
  have hRW : (right : ℤ) ≤ lim.word := by omega
  have hSW : (scratch : ℤ) ≤ lim.word := by omega
  have hmW : (m : ℤ) ≤ lim.word := by omega
  have hkW : (k : ℤ) ≤ lim.word := by omega
  have hDirW : (directory : ℤ) ≤ lim.word := by dsimp [addr] at hAddr; omega
  have hTriW : (triangle : ℤ) ≤ lim.word := by omega
  have boolBound (u : Bool) : u.toNat ≤ 1 := by cases u <;> decide
  have hLive : live ≤ 1 := boolBound _
  have hProduct : ((okA.toNat : ℕ) : ℤ)*okB.toNat = (live : ℤ) := by
    have h (u v : Bool) : ((u.toNat : ℕ) : ℤ)*v.toNat = ((u && v).toNat : ℤ) := by
      cases u <;> cases v <;> rfl
    exact h okA okB
  have hKeep (z : ℕ) (hz : Outside left (scratch+max m k-left) z) :
      Outside left (m*m) z ∧ Outside right (k*k) z ∧ Outside scratch m z ∧ Outside scratch k z := by
    unfold Outside at *
    omega
  have hRankA := selectorLocatorPrefixRank_meets (d := d+1) (count := colsA.length) (scratch := scratch)
    A hRank hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd ha
    (by omega) (by omega) (by omega) (Or.inl (by omega)) hSpace (by omega) hLoadA
  have boolValue (u : Bool) : (if u = true then (1 : ℤ) else 0) = (u.toNat : ℤ) := by
    cases u <;> simp
  have hBoolA : (if SelectorLocatorPrefixIndependent A colsA.length then (1 : ℤ) else 0) =
      (okA.toNat : ℤ) := by
    simp only [selectorLocatorPrefixIndependent_list A colsA ha hColsA]
    exact boolValue okA
  have hBoolB : (if SelectorLocatorPrefixIndependent B colsB.length then (1 : ℤ) else 0) =
      (okB.toNat : ℤ) := by
    simp only [selectorLocatorPrefixIndependent_list B colsB hb hColsB]
    exact boolValue okB
  apply Meets.of_body he
  unfold selectorLocatorScoreContributionBody selectorLocatorScoreContributionTime
  refine Ends.callToThen hRankA ?_ (by light_side) (by omega) (by light_time)
  rintro retA memA ⟨hRetA,hFrameA⟩
  rw [hBoolA] at hRetA
  subst retA
  have hLoadB' : SelectorGoodBinaryMatrixLoaded memA right B := by
    intro i j
    have hBound : i.val*k+j.val < k*k := by
      have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      omega
    exact (hFrameA _ (Or.inr (by omega)) (Or.inl (by omega))).trans (hLoadB i j)
  have hRankB := selectorLocatorPrefixRank_meets (d := d+1) (count := colsB.length) (scratch := scratch)
    B hRank hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hb
    (by omega) (by omega) (by omega) (Or.inl hRight) hSpace (by omega) hLoadB'
  refine Ends.callToThen hRankB ?_ (by light_side) (by omega) (by light_time)
  rintro retB memB ⟨hRetB,hFrameB⟩
  rw [hBoolB] at hRetB
  subst retB
  have hPreserved (z : ℕ) (hz : Outside left (scratch+max m k-left) z) : memB z = μ z := by
    obtain ⟨h1,h2,h3,h4⟩ := hKeep z hz
    exact (hFrameB z h2 h4).trans (hFrameA z h1 h3)
  have hDescRun := selectorLocatorScoreDescriptor_meets (d := d+1) (μ := memB)
    (dst := dst) (directory := directory) (triangle := triangle) (radix := radix)
    (r := r) (s := s) (live := live) (budget := budget) (ptr := ptr)
    hDesc hSpace hSmall (by omega) (by change addr < lim.space; omega)
    (by omega) (by omega) hRadix hLive hBudget hBudgetWord hPtr
    ((hPreserved addr (Or.inl hAddr)).trans hDir)
    ((hPreserved _ (Or.inl hTriR)).trans hTriReadR)
    ((hPreserved _ (Or.inl hTriS)).trans hTriReadS)
  have hCastR : (r : ℤ) = (m : ℤ)-colsA.length := Nat.cast_sub ha
  have hCastS : (s : ℤ) = (k : ℤ)-colsB.length := Nat.cast_sub hb
  refine Ends.callTo hDescRun ?_ (by light_side [hCastR,hCastS,hProduct]) (by omega) (by light_time)
  rintro ret out ⟨hr,hOut,hShift,hFrame⟩
  exact ⟨hr,hOut,hShift,fun z hz hw => (hFrame z hz).trans (hPreserved z hw)⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorGatherPrefixRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Materialize just the assigned prefix of every row, preserving its
square-strided suffix for the rank-test arena.
ABI [source, source columns, dimension, assigned sites, destination, assigned count]. -/
def selectorLocatorGatherPrefixBody (pRow : ℕ) : Stmt :=
  .for 6 (v 2)
    (.call pRow [v 0 +' v 6 *' v 1,v 4 +' v 6 *' v 2,v 5,v 3] 7) ;;
  .set 0 (k 0)

def selectorLocatorGatherPrefixTime (size count : ℕ) :=
  size*(selectorGoodRestrictionRowTime count+45)+25

set_option maxHeartbeats 1300000 in
theorem selectorLocatorGatherPrefix_meets
    {lim : Limits} {P : Program} {d entry pRow source columns size count sites dst : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin count → Fin columns)
    (he : P[entry]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hCount : count ≤ size) (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size ≤ lim.space)
    (hSites : sites+count ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites count)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin count, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst,count] μ (selectorLocatorGatherPrefixTime size count)
      (fun ret out => ret = 0 ∧ (∀ (i : Fin size) (j : Fin count), out (dst+i.val*size+j.val) = ((A i (select j)).val : ℤ)) ∧
        (∀ (i j : Fin size), count ≤ j.val → out (dst+i.val*size+j.val) = μ (dst+i.val*size+j.val)) ∧
        SameOutside μ out dst (size*size)) := by
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ (i : Fin size) (j : Fin count), i.val < seen →
      mem (dst+i.val*size+j.val) = ((A i (select j)).val : ℤ)) ∧
    (∀ (i j : Fin size), count ≤ j.val → mem (dst+i.val*size+j.val) = μ (dst+i.val*size+j.val)) ∧
    SameOutside μ mem dst (size*size)
  have hSq : size ≤ size*size := by cases size <;> simp [Nat.succ_mul]
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSrc : (source : ℤ) ≤ lim.word := by omega
  have hDst : (dst : ℤ) ≤ lim.word := by omega
  have hSite : (sites : ℤ) ≤ lim.word := by omega
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorGatherPrefixBody selectorLocatorGatherPrefixTime
  refine Ends.next (size*(selectorGoodRestrictionRowTime count+45)+12)
    (Ends.forScratch [7] inv size (selectorGoodRestrictionRowTime count+35)
      ⟨by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi hInv
    let row : Fin size := ⟨i,hi⟩
    let pick (j : ℕ) := if hj : j < count then (select ⟨j,hj⟩).val else 0
    let val (j : ℕ) : ℤ := if hj : j < columns then (A row ⟨j,hj⟩).val else 0
    have hSrcEnd : i*columns+columns ≤ size*columns := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hDstEnd : i*size+size ≤ size*size := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hSrcProd : ((i*columns : ℕ) : ℤ) ≤ lim.word := by omega
    have hDstProd : ((i*size : ℕ) : ℤ) ≤ lim.word := by omega
    have hSiteData (j : ℕ) (hj : j < count) : mem (sites+j) = (pick j : ℤ) := by
      rw [hInv.2.2 _ (by unfold Apart Outside at *; omega)]
      simpa [pick,hj] using hSiteRead ⟨j,hj⟩
    have hSrcData (j : ℕ) (hj : j < columns) : mem (source+i*columns+j) = val j := by
      rw [hInv.2.2 _ (by unfold Apart Outside at *; omega)]
      simpa [val,hj,row] using hA row ⟨j,hj⟩
    have hPick (j : ℕ) (hj : j < count) : pick j < columns := by
      simp [pick,hj]
    have hVal (j : ℕ) (hj : j < columns) : |val j| ≤ lim.word := by
      have hh := (A row ⟨j,hj⟩).val_lt
      simp only [val,dif_pos hj,abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    have hRun := selectorGoodRestrictionRow_meets (d := d+1) (μ := mem) pick val hRow
      (src := source+i*columns) (dst := dst+i*size) (by omega) (by omega) hSites
      (by unfold Apart at *; omega) (by unfold Apart at *; omega) hSpace hSiteData hPick hSrcData hVal
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨_,hRow,hFrame⟩
    refine ⟨?_,?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2.2 z hz)⟩
    · intro r j hr
      by_cases hEq : r = row
      · subst r
        have hp := (select j).isLt
        simpa [pick,val,row,j.isLt,hp] using hRow j.val j.isLt
      · have hR : r.val < i := by
          have hNe : r.val ≠ i := fun he => hEq (Fin.ext he)
          omega
        have hPrev : r.val*size+size ≤ i*size := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hR
        have hj := j.isLt
        exact (hFrame _ (by unfold Outside; omega)).trans (hInv.1 r j hR)
    · intro r j hj
      have hJ := j.isLt
      have hPos : Outside (dst+i*size) count (dst+r.val*size+j.val) := by
        unfold Outside
        rcases lt_trichotomy r.val i with hLt | hEq | hGt
        · have hPrev := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hLt)
          rw [Nat.succ_mul] at hPrev
          omega
        · rw [hEq]
          omega
        · have hNext := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hGt)
          rw [Nat.succ_mul] at hNext
          omega
      exact (hFrame _ hPos).trans (hInv.2.1 r j hj)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i j => h.1 i j i.isLt,h.2.1,h.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Clear the square arena then gather the assigned columns. The suffix
is initialized to zero for destructive row operations. -/
def selectorLocatorLoadPrefixBody (pFill pGather : ℕ) : Stmt :=
  .call pFill [v 4,v 2 *' v 2,k 0] 6 ;;
  .call pGather [v 0,v 1,v 2,v 3,v 4,v 5] 0

def selectorLocatorLoadPrefixTime (size count : ℕ) :=
  fillTime (size*size)+selectorLocatorGatherPrefixTime size count+60

def selectorLocatorLoadedPrefixMatrix {size columns count : ℕ}
    (A : Matrix (Fin size) (Fin columns) (ZMod 2))
    (select : Fin count → Fin columns) : Matrix (Fin size) (Fin size) (ZMod 2) :=
  Matrix.of fun i j => if hj : j.val < count then A i (select ⟨j.val,hj⟩) else 0

set_option maxHeartbeats 1300000 in
theorem selectorLocatorLoadPrefix_meets
    {lim : Limits} {P : Program} {d entry pFill pGather pRow source columns size count sites dst : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin count → Fin columns)
    (he : P[entry]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hCount : count ≤ size) (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size ≤ lim.space)
    (hSites : sites+count ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites count)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin count, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst,count] μ
      (selectorLocatorLoadPrefixTime size count)
      (fun ret out => ret = 0 ∧
        SelectorGoodBinaryMatrixLoaded out dst (selectorLocatorLoadedPrefixMatrix A select) ∧
        SameOutside μ out dst (size*size)) := by
  have hSq : size ≤ size*size := by cases size <;> simp [Nat.succ_mul]
  have hSizeW : (size : ℤ) ≤ lim.word := by omega
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorLoadPrefixBody selectorLocatorLoadPrefixTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hFill hSpace hDest)
    ?_ (by light_side [Nat.cast_mul]) (by omega) (by light_time)
  rintro _ mid ⟨hZero,hKeep⟩
  have hA' (i : Fin size) (j : Fin columns) :
      mid (source+i.val*columns+j.val) = ((A i j).val : ℤ) := by
    have hBound := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hBound
    have hj := j.isLt
    exact (hKeep _ (by unfold Apart Outside at *; omega)).trans (hA i j)
  have hSiteRead' (i : Fin count) : mid (sites+i.val) = ((select i).val : ℤ) := by
    have hi := i.isLt
    exact (hKeep _ (by unfold Apart Outside at *; omega)).trans (hSiteRead i)
  refine Ends.callTo
    (selectorLocatorGatherPrefix_meets (d := d+1) A select hGather hRow hCount hDepth hSpace
      hOne hColumns hSource hDest hSites hSourceSep hSiteSep hA' hSiteRead')
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hr,hPrefix,hSuffix,hFrame⟩
  refine ⟨hr,?_,fun z hz => (hFrame z hz).trans (hKeep z hz)⟩
  intro i j
  by_cases hj : j.val < count
  · simpa [selectorLocatorLoadedPrefixMatrix,hj] using hPrefix i ⟨j.val,hj⟩
  · have hi := Nat.mul_le_mul_right size (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj' := j.isLt
    have hZ := (hZero (i.val*size+j.val) (by rw [List.length_replicate]; omega)).trans
      (List.getElem_replicate ..)
    simpa [selectorLocatorLoadedPrefixMatrix,hj,Nat.add_assoc] using
      (hSuffix i j (by omega)).trans (show mid (dst+i.val*size+j.val) = 0 by simpa [Nat.add_assoc] using hZ)

end APSPResearch

end

/-! ### merged from `SelectorLocatorGatherContributionRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load both assigned prefixes from their source matrices, then emit
one exact score descriptor. Uses contribution ABI plus
[source left, source right, assigned sites left, assigned sites right, source columns]. -/
def selectorLocatorGatherContributionBody (pLoad pContribution : ℕ) : Stmt :=
  .call pLoad [v 12,v 16,v 1,v 14,v 0,v 2] 17 ;;
  .call pLoad [v 13,v 16,v 4,v 15,v 3,v 5] 17 ;;
  .call pContribution [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0

def selectorLocatorGatherContributionTime (m a k b : ℕ) :=
  selectorLocatorLoadPrefixTime m a + selectorLocatorLoadPrefixTime k b +
  selectorLocatorScoreContributionTime m a k b + 120

set_option maxHeartbeats 1800000 in
theorem selectorLocatorGatherContribution_meets
    {lim : Limits} {P : Program}
    {d entry pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr sourceA sourceB sitesA sitesB columns : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (ha : colsA.length ≤ m) (hb : colsB.length ≤ k)
    (selA : Fin colsA.length → Fin columns)
    (hColsA : ∀ j i, A i (selA j) = colsA.get j i)
    (selB : Fin colsB.length → Fin columns)
    (hColsB : ∀ j i, B i (selB j) = colsB.get j i)
    (he : P[entry]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSourceA : sourceA+m*columns ≤ left) (hSourceB : sourceB+k*columns ≤ left)
    (hSitesA : sitesA+colsA.length ≤ left) (hSitesB : sitesB+colsB.length ≤ left)
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hReadA : ∀ i j, μ (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hReadB : ∀ i j, μ (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ))
    (hSelectA : ∀ i, μ (sitesA+i.val) = ((selA i).val : ℤ))
    (hSelectB : ∀ i, μ (sitesB+i.val) = ((selB i).val : ℤ))
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < left ∧ triangle+r < left ∧ triangle+s < left ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    Meets lim P entry d [left,m,colsA.length,right,k,colsB.length,scratch,dst,directory,
      triangle,radix,budget,sourceA,sourceB,sitesA,sitesB,columns] μ
      (selectorLocatorGatherContributionTime m colsA.length k colsB.length)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  have hM := Nat.le_max_left m k
  have hK := Nat.le_max_right m k
  have hLW : (left : ℤ) ≤ lim.word := by omega
  have hRW : (right : ℤ) ≤ lim.word := by omega
  have hSW : (scratch : ℤ) ≤ lim.word := by omega
  have hmW : (m : ℤ) ≤ lim.word := by omega
  have hkW : (k : ℤ) ≤ lim.word := by omega
  have hDirectoryWord : (directory : ℤ) ≤ lim.word := by
    have := hCache.1
    omega
  have hTriangleWord : (triangle : ℤ) ≤ lim.word := by have := hCache.2.1; omega
  have hKeep (z : ℕ) (hz : Outside left (scratch+max m k-left) z) :
      Outside left (m*m) z ∧ Outside right (k*k) z := by
    unfold Outside at *
    omega
  apply Meets.of_body he
  unfold selectorLocatorGatherContributionBody selectorLocatorGatherContributionTime
  refine Ends.callToThen
    (selectorLocatorLoadPrefix_meets (d := d+1) (dst := left) A selA hLoad hFill hGather hRow
      ha (by omega) hSpace (by omega) hColumnWord (by omega) (by omega)
      (by omega) (Or.inr hSourceA) (Or.inr hSitesA) hReadA hSelectA)
    ?_ (by light_side) (by omega) (by light_time)
  rintro retA memA ⟨rfl,hLoadedA,hFrameA⟩
  have hReadB' (i : Fin k) (j : Fin columns) :
      memA (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ) := by
    have hRowEnd := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRowEnd
    have hj := j.isLt
    exact (hFrameA _ (Or.inl (by omega))).trans (hReadB i j)
  have hSelectB' (i : Fin colsB.length) : memA (sitesB+i.val) = ((selB i).val : ℤ) :=
    (hFrameA _ (Or.inl (by have := i.isLt; omega))).trans (hSelectB i)
  refine Ends.callToThen
    (selectorLocatorLoadPrefix_meets (d := d+1) (dst := right) B selB hLoad hFill hGather hRow
      hb (by omega) hSpace (by omega) hColumnWord (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hReadB' hSelectB')
    ?_ (by light_side) (by omega) (by light_time)
  rintro retB memB ⟨rfl,hLoadedB,hFrameB⟩
  have hLoadedA' : SelectorGoodBinaryMatrixLoaded memB left (selectorLocatorLoadedPrefixMatrix A selA) := by
    intro i j
    have hRowEnd := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRowEnd
    have hj := j.isLt
    exact (hFrameB _ (Or.inl (by omega))).trans (hLoadedA i j)
  have hBelow (z : ℕ) (hz : z < left) : memB z = μ z :=
    (hFrameB z (Or.inl (by omega))).trans (hFrameA z (Or.inl hz))
  have hPrefixA (j : Fin colsA.length) (i : Fin m) :
      selectorLocatorLoadedPrefixMatrix A selA i (Fin.castLE ha j) = colsA.get j i := by
    simpa [selectorLocatorLoadedPrefixMatrix,j.isLt] using hColsA j i
  have hPrefixB (j : Fin colsB.length) (i : Fin k) :
      selectorLocatorLoadedPrefixMatrix B selB i (Fin.castLE hb j) = colsB.get j i := by
    simpa [selectorLocatorLoadedPrefixMatrix,j.isLt] using hColsB j i
  refine Ends.callTo
    (selectorLocatorScoreContribution_meets (d := d+1) _ _ colsA colsB ha hb hPrefixA hPrefixB
      hContribution hRank hDesc hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd
      (by omega) hSpace hSmall hLeft hRight hEnd hLoadedA' hLoadedB hDst hRadix hBudgetWord hPtr
      ⟨hCache.1,hCache.2.1,hCache.2.2.1,
      (hBelow _ hCache.1).trans hCache.2.2.2.1,
      (hBelow _ hCache.2.1).trans hCache.2.2.2.2.1,
      (hBelow _ hCache.2.2.1).trans hCache.2.2.2.2.2.1,hCache.2.2.2.2.2.2⟩)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hPtr,hShift,hFrame⟩
  refine ⟨hRet,hPtr,hShift,fun z hd hw => ?_⟩
  exact (hFrame z hd hw).trans ((hFrameB z (hKeep z hw).2).trans (hFrameA z (hKeep z hw).1))

end APSPResearch

end

/-! ### merged from `SelectorLocatorAssignedSitesRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Site indices in the rounds already assigned, in the newest-first order of the conditional-expectation replay. -/
def selectorLocatorAssignedSites (selected : ℕ → Bool) (want : Bool) (rounds : ℕ) :=
  ((List.range rounds).filter (fun i => selected i == want)).reverse

theorem selectorLocatorAssignedSites_length_le (selected : ℕ → Bool) (want : Bool) (rounds : ℕ) :
    (selectorLocatorAssignedSites selected want rounds).length ≤ rounds := by
  simpa [selectorLocatorAssignedSites] using
    List.length_filter_le (fun i => selected i == want) (List.range rounds)

theorem selectorLocatorAssignedSites_lt (selected : ℕ → Bool) (want : Bool)
    (rounds i : ℕ) (hi : i < (selectorLocatorAssignedSites selected want rounds).length) :
    (selectorLocatorAssignedSites selected want rounds)[i] < rounds := by
  exact List.mem_range.mp (List.mem_of_mem_filter (List.mem_reverse.mp (List.getElem_mem hi)))

/-- Scan the actual assigned round prefix of the restriction flags.
ABI [flags, rounds assigned, destination, desired bit]. Returns list length. -/
def selectorLocatorAssignedSitesBody : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' (v 1 -' k 1 -' v 4)) =' v 3)
      (.store (v 2 +' v 5) (v 1 -' k 1 -' v 4) ;; .set 5 (v 5 +' k 1))
      .skip) ;;
  .set 0 (v 5)

def selectorLocatorAssignedSitesTime (rounds : ℕ) := 75*rounds+30

set_option maxHeartbeats 1400000 in
theorem selectorLocatorAssignedSites_meets
    {lim : Limits} {P : Program} {d entry flags rounds dst : ℕ} {μ : ℕ → ℤ}
    (selected : ℕ → Bool) (want : Bool)
    (he : P[entry]? = some selectorLocatorAssignedSitesBody)
    (hFlags : flags+rounds ≤ lim.space) (hDst : dst+rounds ≤ lim.space)
    (hSep : Apart dst rounds flags rounds)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hFlag : ∀ i < rounds, μ (flags+i) = selectorGoodBinaryWord (selected i)) :
    Meets lim P entry d [flags,rounds,dst,selectorGoodBinaryWord want] μ
      (selectorLocatorAssignedSitesTime rounds)
      (fun ret out => ret = ((selectorLocatorAssignedSites selected want rounds).length : ℤ) ∧
        (∀ i (hi : i < (selectorLocatorAssignedSites selected want rounds).length),
          out (dst+i) = ((selectorLocatorAssignedSites selected want rounds)[i] : ℤ)) ∧
        SameOutside μ out dst rounds) := by
  let sites (j : ℕ) :=
    ((List.range' (rounds-j) j).filter (fun i => selected i == want)).reverse
  have hFinished : sites rounds = selectorLocatorAssignedSites selected want rounds := by
    simp [sites,selectorLocatorAssignedSites,List.range_eq_range']
  let state (j : ℕ) (mem : ℕ → ℤ) :=
    State.mk (frame [flags,rounds,dst,selectorGoodBinaryWord want,j,(sites j).length]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i (hi : i < (sites j).length), mem (dst+i) = ((sites j)[i] : ℤ)) ∧
    SameOutside μ mem dst rounds
  have hN : (rounds : ℤ) ≤ lim.word := by omega
  have hF : (flags : ℤ) ≤ lim.word := by omega
  have hD : (dst : ℤ) ≤ lim.word := by omega
  have bitFit (b : Bool) : -lim.word ≤ selectorGoodBinaryWord b ∧ selectorGoodBinaryWord b ≤ lim.word := by
    cases b <;> simp [selectorGoodBinaryWord] <;> omega
  have bitEq (a b : Bool) : selectorGoodBinaryWord a = selectorGoodBinaryWord b ↔ a = b := by
    cases a <;> cases b <;> decide
  have hWant := bitFit want
  apply Meets.of_body he
  unfold selectorLocatorAssignedSitesBody selectorLocatorAssignedSitesTime
  refine Ends.next (75*rounds+18) (Ends.for inv rounds 65 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨μ,?_,by simp [sites],fun _ _ => rfl⟩
    rw [update_frame_setLocal]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 1).symm
  · rintro j _ hj _ ⟨mem,rfl,hPrefix,hFrame⟩
    let i := rounds-1-j
    have hIndex : ((rounds : ℤ)-1-j) = (i : ℤ) := by dsimp [i]; omega
    have hAddr : ((flags : ℤ)+((rounds : ℤ)-1-j)).toNat = flags+i := by omega
    have hi : i < rounds := by dsimp [i]; omega
    have hRead : mem (flags+i) = selectorGoodBinaryWord (selected i) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hFlag i hi)
    have hBit := bitFit (selected i)
    have hLen : (sites j).length ≤ j := by
      simpa [sites] using List.length_filter_le (fun i => selected i == want) (List.range' (rounds-j) j)
    have hStep : sites (j+1) = sites j ++ if selected i = want then [i] else [] := by
      unfold sites
      rw [show rounds-(j+1) = i by dsimp [i]; omega,List.range'_succ,
        show i+1 = rounds-j by dsimp [i]; omega]
      by_cases h : selected i = want <;> simp [h]
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hRead,hIndex]) (by light_time)
    · intro hHit
      have hSel : selected i = want := by
        simpa [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hRead,bitEq] using hHit
      have hAppend : sites (j+1) = sites j++[i] := by simpa [hSel] using hStep
      light_store (dst+(sites j).length) (i : ℤ) using state,hIndex
      refine Ends.setTo (((sites j).length+1 : ℕ) : ℤ)
        ⟨by rfl,Function.update mem (dst+(sites j).length) (i : ℤ),?_,?_,?_⟩
        (by light_side [state,Nat.cast_add]) (by light_time)
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hAppend]
      · intro i hi
        revert hi
        rw [hAppend]
        intro hi
        by_cases hAt : i < (sites j).length
        · rw [List.getElem_append_left hAt,Function.update_of_ne (by omega)]
          exact hPrefix i hAt
        · have hi' : i = (sites j).length := by simp at hi; omega
          subst i
          simp
      · intro z hz
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hFrame z hz
    · intro hMiss
      have hSel : selected i ≠ want := by
        simpa [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hRead,bitEq] using hMiss
      have hSame : sites (j+1) = sites j := by simpa [hSel] using hStep
      refine Ends.skip ⟨by rfl,mem,?_,?_,hFrame⟩
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hSame]
      · simpa [hSame] using hPrefix
  · rintro _ _ ⟨mem,rfl,hPrefix,hFrame⟩
    have hLen := selectorLocatorAssignedSites_length_le selected want rounds
    exact Ends.setTo ((sites rounds).length : ℤ)
      ⟨by change ((sites rounds).length : ℤ) = _; rw [hFinished],by simpa [hFinished] using hPrefix,hFrame⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open APSP.PriceCertificate in
/-- The loaded lists have the order used by the actual assignment replay
on the chosen prefix of ambient sites. -/
theorem selectorLocatorAssignedSites_replay {U V : Type*} [Fintype U] [Fintype V]
    (selected : ℕ → Bool) (value : ℕ → U × V) (rounds : ℕ) :
    replayLocatorColumns
      ((List.range rounds).map fun j (_ : Unit) => (selected j, !(selected j)))
      ((List.range rounds).map value) (fun _ => ([], [])) () =
      ((selectorLocatorAssignedSites selected true rounds).map (fun j => (value j).1),
       (selectorLocatorAssignedSites selected false rounds).map (fun j => (value j).2)) := by
  rw [replayLocatorColumns_indexed]
  simp [selectorLocatorAssignedSites]

/-- The emitted index can be used immediately as a column selector for
the full source matrix. -/
def selectorLocatorAssignedSelect (selected : ℕ → Bool) (want : Bool) {rounds columns : ℕ}
    (hRounds : rounds ≤ columns)
    (j : Fin (selectorLocatorAssignedSites selected want rounds).length) : Fin columns :=
  ⟨(selectorLocatorAssignedSites selected want rounds)[j.val],
    (selectorLocatorAssignedSites_lt selected want rounds j.val j.isLt).trans_le hRounds⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorAssignedContributionRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Derive both site lists and their lengths from the loaded restriction
flags, then run the gathered score contribution. -/
def selectorLocatorAssignedContributionBody (pSites pContribution : ℕ) : Stmt :=
  .call pSites [v 15,v 16,v 12,k 1] 17 ;;
  .call pSites [v 15,v 16,v 13,k 0] 18 ;;
  .call pContribution [v 0,v 1,v 17,v 2,v 3,v 18,v 4,v 5,v 6,v 7,v 8,v 9,
    v 10,v 11,v 12,v 13,v 14] 0

def selectorLocatorAssignedContributionTime (m a k b rounds : ℕ) :=
  2*selectorLocatorAssignedSitesTime rounds+selectorLocatorGatherContributionTime m a k b+125

set_option maxHeartbeats 1800000 in
theorem selectorLocatorAssignedContribution_meets
    {lim : Limits} {P : Program}
    {d entry pSites pGatherContribution pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr sourceA sourceB sitesA sitesB columns flags rounds : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (selected : ℕ → Bool)
    (ha : colsA.length ≤ m) (hb : colsB.length ≤ k)
    (selA : Fin colsA.length → Fin columns)
    (hColsA : ∀ j i, A i (selA j) = colsA.get j i)
    (selB : Fin colsB.length → Fin columns)
    (hColsB : ∀ j i, B i (selB j) = colsB.get j i)
    (he : P[entry]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hFlags : flags+rounds ≤ sitesA)
    (hSourceA' : sourceA+m*columns ≤ sitesA) (hSourceB' : sourceB+k*columns ≤ sitesA)
    (hFlag : ∀ i < rounds, μ (flags+i) = selectorGoodBinaryWord (selected i))
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hReadA : ∀ i j, μ (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hReadB : ∀ i j, μ (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ))
    (hLenA : colsA.length = (selectorLocatorAssignedSites selected true rounds).length)
    (hLenB : colsB.length = (selectorLocatorAssignedSites selected false rounds).length)
    (hSelectA : ∀ i, (selA i).val =
      (selectorLocatorAssignedSites selected true rounds)[i.val]'(hLenA ▸ i.isLt))
    (hSelectB : ∀ i, (selB i).val =
      (selectorLocatorAssignedSites selected false rounds)[i.val]'(hLenB ▸ i.isLt))
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < sitesA ∧ triangle+r < sitesA ∧ triangle+s < sitesA ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    Meets lim P entry d [left,m,right,k,scratch,dst,directory,triangle,radix,budget,sourceA,sourceB,
      sitesA,sitesB,columns,flags,rounds] μ
      (selectorLocatorAssignedContributionTime m colsA.length k colsB.length rounds)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside sitesA (sitesB+rounds-sitesA) z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  have hnA := selectorLocatorAssignedSites_length_le selected true rounds
  have hnB := selectorLocatorAssignedSites_length_le selected false rounds
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hDir : (directory : ℤ) ≤ lim.word := by have := hCache.1; omega
  have hTri : (triangle : ℤ) ≤ lim.word := by have := hCache.2.1; omega
  apply Meets.of_body he
  unfold selectorLocatorAssignedContributionBody selectorLocatorAssignedContributionTime
  refine Ends.callToThen
    (selectorLocatorAssignedSites_meets (d := d+1) (dst := sitesA) selected true hSites
      (by omega) (by omega) (Or.inr hFlags) hSpace (by omega) hFlag)
    ?_ (by light_side [selectorGoodBinaryWord]) (by omega) (by light_time)
  rintro retA memA ⟨hRetA,hDataA,hFrameA⟩
  have hRetA' : retA = (colsA.length : ℤ) := by omega
  subst retA
  have hFlag' (i : ℕ) (hi : i < rounds) : memA (flags+i) = selectorGoodBinaryWord (selected i) :=
    (hFrameA _ (Or.inl (by omega))).trans (hFlag i hi)
  refine Ends.callToThen
    (selectorLocatorAssignedSites_meets (d := d+1) (dst := sitesB) selected false hSites
      (by omega) (by omega) (Or.inr (by omega)) hSpace (by omega) hFlag')
    ?_ (by light_side [selectorGoodBinaryWord]) (by omega) (by light_time)
  rintro retB memB ⟨hRetB,hDataB,hFrameB⟩
  have hRetB' : retB = (colsB.length : ℤ) := by omega
  subst retB
  have hBelow (z : ℕ) (hz : z < sitesA) : memB z = μ z :=
    (hFrameB _ (Or.inl (by omega))).trans (hFrameA _ (Or.inl hz))
  have hReadA' (i : Fin m) (j : Fin columns) :
      memB (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ) := by
    have hRowEnd := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRowEnd
    have hj := j.isLt
    exact (hBelow _ (by omega)).trans (hReadA i j)
  have hReadB' (i : Fin k) (j : Fin columns) :
      memB (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ) := by
    have hRowEnd := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRowEnd
    have hj := j.isLt
    exact (hBelow _ (by omega)).trans (hReadB i j)
  have hDataA' (i : Fin colsA.length) : memB (sitesA+i.val) = ((selA i).val : ℤ) := by
    have hi := i.isLt
    rw [hFrameB _ (Or.inl (by omega)),hSelectA i]
    exact hDataA i.val (hLenA ▸ i.isLt)
  have hDataB' (i : Fin colsB.length) : memB (sitesB+i.val) = ((selB i).val : ℤ) := by
    rw [hSelectB i]
    exact hDataB i.val (hLenB ▸ i.isLt)
  refine Ends.callTo
    (selectorLocatorGatherContribution_meets (d := d+1) A B colsA colsB ha hb selA hColsA selB hColsB
      hGatherContribution hLoad hFill hGather hRow hContribution hRank hDesc hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hSmall hLeft hRight hEnd
      (by omega) (by omega) (by omega) (by omega) hColumnWord hReadA' hReadB' hDataA' hDataB'
      hDst hRadix hBudgetWord hPtr
      ⟨by have := hCache.1; omega,by have := hCache.2.1; omega,by have := hCache.2.2.1; omega,
        (hBelow _ hCache.1).trans hCache.2.2.2.1,
        (hBelow _ hCache.2.1).trans hCache.2.2.2.2.1,
        (hBelow _ hCache.2.2.1).trans hCache.2.2.2.2.2.1,hCache.2.2.2.2.2.2⟩)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hPtr,hShift,hFrame⟩
  refine ⟨hRet,hPtr,hShift,fun z hD hSiteFrame hWork => ?_⟩
  have hA : Outside sitesA rounds z := by unfold Outside at *; omega
  have hB : Outside sitesB rounds z := by unfold Outside at *; omega
  exact (hFrame z hD hWork).trans ((hFrameB z hB).trans (hFrameA z hA))

end APSPResearch

end

/-! ### merged from `SelectorLocatorRestrictionFlagsRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Expand the current sparse restriction into dense binary flags.
ABI [selected sites, selected count, flags, ambient width]. -/
def selectorLocatorRestrictionFlagsBody (pFill pScatter : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 4 ;;
  .call pScatter [v 0,v 1,v 2] 0

def selectorLocatorRestrictionFlagsTime (count width : ℕ) :=
  fillTime width+walshSupportScatterTime count+45

theorem selectorLocatorRestrictionFlags_meets
    {lim : Limits} {P : Program} {d entry pFill pScatter m k sites flags : ℕ}
    {μ : ℕ → ℤ} (s : WalshBandBlock m k) (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hf : P[pFill]? = some fillBody) (hs : P[pScatter]? = some walshSupportScatterBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hSites : sites+m ≤ lim.space) (hFlags : flags+(m+k) ≤ lim.space)
    (hSep : Apart flags (m+k) sites m)
    (hRead : ∀ i < m, rank i < m+k ∧ μ (sites+i) = (rank i : ℤ))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i < m, rank i = j.val) :
    Meets lim P entry d [sites,m,flags,((m+k : ℕ) : ℤ)] μ
      (selectorLocatorRestrictionFlagsTime m (m+k))
      (fun _ out =>
        (∀ i < m+k, out (flags+i) = selectorGoodBinaryWord (selectorGoodSelected s i)) ∧
        SameOutside μ out flags (m+k)) := by
  have hSiteW : (sites : ℤ) ≤ lim.word := by omega
  have hMW : (m : ℤ) ≤ lim.word := by omega
  have hFlagW : (flags : ℤ) ≤ lim.word := by omega
  have hNW : ((m+k : ℕ) : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorRestrictionFlagsBody selectorLocatorRestrictionFlagsTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hf hSpace hFlags) ?_
    (by light_side) hDepth (by light_time)
  rintro _ filled ⟨hZero,hFrame⟩
  have hScatter := walshSupportScatter_meets (d := d+1) (μ := filled) rank hs hSpace hOne
    hSites hFlags hSep.symm (by
      intro i hi
      exact ⟨(hRead i hi).1,(hFrame _ (by unfold Apart Outside at *; omega)).trans (hRead i hi).2⟩)
    (by
      intro i hi
      exact (hZero i (by simpa using hi)).trans (List.getElem_replicate ..))
  refine Ends.callTo hScatter ?_ (by light_side) hDepth (by light_time)
  rintro ret out ⟨hMask,hKeep⟩
  refine ⟨?_,fun z hz => (hKeep z hz).trans (hFrame z hz)⟩
  intro i hi
  change out (flags+i) = selectorGoodBinaryWord (selectorGoodSelected s i)
  rw [hMask i hi]
  simp only [selectorGoodSelected,dif_pos hi,selectorGoodBinaryWord,decide_eq_true_eq]
  simp [hSelected ⟨i,hi⟩]

end APSPResearch

end

/-! ### merged from `SelectorLocatorSparseContributionRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Build restriction flags from the current sparse subset and emit its
conditional-expectation score descriptor. The final ABI word is the sparse
subset pointer. -/
def selectorLocatorSparseContributionBody (pFlags pAssigned : ℕ) : Stmt :=
  .call pFlags [v 17,v 1,v 15,v 1 +' v 3] 18 ;;
  .call pAssigned [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16] 0

def selectorLocatorSparseContributionTime (m a k b rounds : ℕ) :=
  selectorLocatorRestrictionFlagsTime m (m+k)+selectorLocatorAssignedContributionTime m a k b rounds+95

set_option maxHeartbeats 1800000 in
theorem selectorLocatorSparseContribution_meets
    {lim : Limits} {P : Program}
    {d entry pFlags pAssigned pScatter pSites pGatherContribution pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr sourceA sourceB sitesA sitesB columns flags rounds sparse : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (restriction : WalshBandBlock m k) (rank : ℕ → ℕ)
    (ha : colsA.length ≤ m) (hb : colsB.length ≤ k)
    (selA : Fin colsA.length → Fin columns)
    (hColsA : ∀ j i, A i (selA j) = colsA.get j i)
    (selB : Fin colsB.length → Fin columns)
    (hColsB : ∀ j i, B i (selB j) = colsB.get j i)
    (he : P[entry]? = some (selectorLocatorSparseContributionBody pFlags pAssigned))
    (hFlagsCode : P[pFlags]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hAssigned : P[pAssigned]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hRounds : rounds ≤ m+k)
    (hFlags : flags+(m+k) ≤ sitesA)
    (hSparse : sparse+m ≤ lim.space)
    (hSparseSep : Apart flags (m+k) sparse m)
    (hRankRead : ∀ i < m, rank i < m+k ∧ μ (sparse+i) = (rank i : ℤ))
    (hSelected : ∀ j : Fin (m+k), j ∈ restriction.val ↔ ∃ i < m, rank i = j.val)
    (hSourceAFlags : flags+(m+k) ≤ sourceA) (hSourceBFlags : flags+(m+k) ≤ sourceB)
    (hDirFlags : flags+(m+k) ≤ directory) (hTriFlags : flags+(m+k) ≤ triangle)
    (hSourceA' : sourceA+m*columns ≤ sitesA) (hSourceB' : sourceB+k*columns ≤ sitesA)
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hReadA : ∀ i j, μ (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hReadB : ∀ i j, μ (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ))
    (hLenA : colsA.length = (selectorLocatorAssignedSites (selectorGoodSelected restriction) true rounds).length)
    (hLenB : colsB.length = (selectorLocatorAssignedSites (selectorGoodSelected restriction) false rounds).length)
    (hSelectA : ∀ i, (selA i).val =
      (selectorLocatorAssignedSites (selectorGoodSelected restriction) true rounds)[i.val]'(hLenA ▸ i.isLt))
    (hSelectB : ∀ i, (selB i).val =
      (selectorLocatorAssignedSites (selectorGoodSelected restriction) false rounds)[i.val]'(hLenB ▸ i.isLt))
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < sitesA ∧ triangle+r < sitesA ∧ triangle+s < sitesA ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    Meets lim P entry d [left,m,right,k,scratch,dst,directory,triangle,radix,budget,sourceA,sourceB,
      sitesA,sitesB,columns,flags,rounds,sparse] μ
      (selectorLocatorSparseContributionTime m colsA.length k colsB.length rounds)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside flags (m+k) z → Outside sitesA (sitesB+rounds-sitesA) z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hDir : (directory : ℤ) ≤ lim.word := by have := hCache.1; omega
  have hTri : (triangle : ℤ) ≤ lim.word := by have := hCache.2.1; omega
  apply Meets.of_body he
  unfold selectorLocatorSparseContributionBody selectorLocatorSparseContributionTime
  refine Ends.callToThen
    (selectorLocatorRestrictionFlags_meets (d := d+1) restriction rank hFlagsCode hFill hScatter
      (by omega) hSpace (by omega) hSparse (by omega) hSparseSep hRankRead hSelected)
    ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  rintro ret mid ⟨hFlag,hKeep⟩
  have hReadA' (i : Fin m) (j : Fin columns) :
      mid (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ) :=
    (hKeep _ (Or.inr (by omega))).trans (hReadA i j)
  have hReadB' (i : Fin k) (j : Fin columns) :
      mid (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ) :=
    (hKeep _ (Or.inr (by omega))).trans (hReadB i j)
  refine Ends.callTo
    (selectorLocatorAssignedContribution_meets (d := d+1) A B colsA colsB
      (selectorGoodSelected restriction) ha hb selA hColsA selB hColsB hAssigned hSites
      hGatherContribution hLoad hFill hGather hRow hContribution hRank hDesc hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hSmall hLeft hRight hEnd
      hSitesA hSitesB (by omega) hSourceA' hSourceB' (fun i hi => hFlag i (hi.trans_le hRounds))
      hColumnWord hReadA' hReadB' hLenA hLenB hSelectA hSelectB hDst hRadix hBudgetWord hPtr
      ⟨hCache.1,hCache.2.1,hCache.2.2.1,
        (hKeep _ (Or.inr (by omega))).trans hCache.2.2.2.1,
        (hKeep _ (Or.inr (by omega))).trans hCache.2.2.2.2.1,
        (hKeep _ (Or.inr (by omega))).trans hCache.2.2.2.2.2.1,hCache.2.2.2.2.2.2⟩)
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hPtr,hShift,hFrame⟩
  exact ⟨hRet,hPtr,hShift,fun z hd hf hs hw => (hFrame z hd hs hw).trans (hKeep z hf)⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorCatalogTermRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorLocatorAssignedSites_mem {m k rounds : ℕ}
    (restriction : WalshBandBlock m k) (want : Bool) (hRounds : rounds ≤ m+k)
    (j : Fin (selectorLocatorAssignedSites (selectorGoodSelected restriction) want rounds).length) :
    selectorLocatorAssignedSelect (selectorGoodSelected restriction) want hRounds j ∈
      (if want then restriction.val else restriction.valᶜ) := by
  have hj := List.getElem_mem j.isLt
  change _ ∈ ((List.range rounds).filter _).reverse at hj
  have hBit := (List.mem_filter.mp (List.mem_reverse.mp hj)).2
  let ix := selectorLocatorAssignedSelect (selectorGoodSelected restriction) want hRounds j
  change ix ∈ _ 
  have hEq : selectorGoodSelected restriction ix.val = want := beq_iff_eq.mp hBit
  have hBool : decide (ix ∈ restriction.val) = want := by
    simpa [selectorGoodSelected,ix.isLt] using hEq
  cases want <;> simp_all

theorem selectorLocatorAssignedSites_cap {m k rounds : ℕ}
    (restriction : WalshBandBlock m k) (want : Bool) (hRounds : rounds ≤ m+k) :
    (selectorLocatorAssignedSites (selectorGoodSelected restriction) want rounds).length ≤
      if want then m else k := by
  let sites := selectorLocatorAssignedSites (selectorGoodSelected restriction) want rounds
  have hUnique : sites.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
  let atSite : Fin sites.length → (if want then restriction.val else restriction.valᶜ : Finset (Fin (m+k))) :=
    fun j => ⟨selectorLocatorAssignedSelect (selectorGoodSelected restriction) want hRounds j,
      selectorLocatorAssignedSites_mem restriction want hRounds j⟩
  have hInj : Function.Injective atSite := by
    intro a b h
    apply List.nodup_iff_injective_get.mp hUnique
    exact congrArg (fun x => x.val.val) h
  have hCard := Fintype.card_le_of_injective atSite hInj
  cases want <;> simpa [sites,Finset.card_compl,restriction.prop] using hCard

/-- The actual assigned-column list of a matrix for a subset visitor row. -/
noncomputable def selectorLocatorCatalogColumns {m k rounds columns dim : ℕ}
    (A : Matrix (Fin dim) (Fin columns) (ZMod 2)) (restriction : WalshBandBlock m k)
    (want : Bool) (hRounds : rounds ≤ columns) : List (Fin dim → ZMod 2) :=
  List.ofFn fun j => A.col (selectorLocatorAssignedSelect (selectorGoodSelected restriction) want hRounds j)

set_option maxHeartbeats 1800000 in
theorem selectorLocatorCatalogTerm_meets
    {lim : Limits} {P : Program}
    {d entry pFlags pAssigned pScatter pSites pGatherContribution pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr sourceA sourceB sitesA sitesB columns flags rounds sparse : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (j : Fin ((m+k).choose m)) (hRoundsColumns : rounds ≤ columns)
    (he : P[entry]? = some (selectorLocatorSparseContributionBody pFlags pAssigned))
    (hFlagsCode : P[pFlags]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hAssigned : P[pAssigned]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hRounds : rounds ≤ m+k)
    (hFlags : flags+(m+k) ≤ sitesA)
    (hSparse : sparse+m ≤ lim.space)
    (hSparseSep : Apart flags (m+k) sparse m)
    (hRowRead : ∀ i < m, μ (sparse+i) =
      (((selectorSubsetSequence (Nat.le_add_right m k) j.val).coords i) : ℤ))
    (hSourceAFlags : flags+(m+k) ≤ sourceA) (hSourceBFlags : flags+(m+k) ≤ sourceB)
    (hDirFlags : flags+(m+k) ≤ directory) (hTriFlags : flags+(m+k) ≤ triangle)
    (hSourceA' : sourceA+m*columns ≤ sitesA) (hSourceB' : sourceB+k*columns ≤ sitesA)
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hReadA : ∀ i j, μ (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hReadB : ∀ i j, μ (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ))
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let restriction := selectorGoodLocatorRank m k j
              let colsA := selectorLocatorCatalogColumns A restriction true hRoundsColumns
              let colsB := selectorLocatorCatalogColumns B restriction false hRoundsColumns
              let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < sitesA ∧ triangle+r < sitesA ∧ triangle+s < sitesA ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    let restriction := selectorGoodLocatorRank m k j
    let colsA := selectorLocatorCatalogColumns A restriction true hRoundsColumns
    let colsB := selectorLocatorCatalogColumns B restriction false hRoundsColumns
    Meets lim P entry d [left,m,right,k,scratch,dst,directory,triangle,radix,budget,sourceA,sourceB,
      sitesA,sitesB,columns,flags,rounds,sparse] μ
      (selectorLocatorSparseContributionTime m colsA.length k colsB.length rounds)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside flags (m+k) z → Outside sitesA (sitesB+rounds-sitesA) z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  let restriction := selectorGoodLocatorRank m k j
  let colsA := selectorLocatorCatalogColumns A restriction true hRoundsColumns
  let colsB := selectorLocatorCatalogColumns B restriction false hRoundsColumns
  let rank := (selectorSubsetSequence (Nat.le_add_right m k) j.val).coords
  let lenA := (selectorLocatorAssignedSites (selectorGoodSelected restriction) true rounds).length
  let lenB := (selectorLocatorAssignedSites (selectorGoodSelected restriction) false rounds).length
  have hLenA : colsA.length = lenA := List.length_ofFn
  have hLenB : colsB.length = lenB := List.length_ofFn
  let selA (i : Fin colsA.length) :=
    selectorLocatorAssignedSelect (selectorGoodSelected restriction) true hRoundsColumns (Fin.cast hLenA i)
  let selB (i : Fin colsB.length) :=
    selectorLocatorAssignedSelect (selectorGoodSelected restriction) false hRoundsColumns (Fin.cast hLenB i)
  have ha : colsA.length ≤ m := hLenA.trans_le (selectorLocatorAssignedSites_cap restriction true hRounds)
  have hb : colsB.length ≤ k := hLenB.trans_le (selectorLocatorAssignedSites_cap restriction false hRounds)
  have hColsA (i : Fin colsA.length) (r : Fin m) : A r (selA i) = colsA.get i r := by
    unfold colsA selectorLocatorCatalogColumns at i ⊢
    rw [List.get_ofFn]
    rfl
  have hColsB (i : Fin colsB.length) (r : Fin k) : B r (selB i) = colsB.get i r := by
    unfold colsB selectorLocatorCatalogColumns at i ⊢
    rw [List.get_ofFn]
    rfl
  have hRankRead (i : ℕ) (hi : i < m) : rank i < m+k ∧ μ (sparse+i) = (rank i : ℤ) :=
    ⟨(SelectorSubset.coords_valid _).1 i hi,hRowRead i hi⟩
  exact selectorLocatorSparseContribution_meets A B colsA colsB restriction rank ha hb selA hColsA
    selB hColsB he hFlagsCode hScatter hAssigned hSites hGatherContribution hLoad hFill
    hGather hRow hContribution hRank hDesc hStage hFind hChooseSwap hSwap hCopy hEliminate
    hAdd hDepth hSpace hSmall hLeft hRight hEnd hSitesA hSitesB hRounds hFlags hSparse hSparseSep
    hRankRead (selectorGoodLocatorRank_mem (Nat.le_add_right m k) j.isLt)
    hSourceAFlags hSourceBFlags hDirFlags hTriFlags hSourceA' hSourceB' hColumnWord hReadA hReadB
    hLenA hLenB (fun _ => rfl) (fun _ => rfl) hDst hRadix hBudgetWord hPtr hCache

end APSPResearch

end

/-! ### merged from `SelectorLocatorCatalogRowsRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Copy the visitor's current subset to the next compact row.
ABI [width, current subset, cursor cell]. -/
def selectorLocatorCatalogAppendBody (pCopy : ℕ) : Stmt :=
  .set 3 (M (v 2)) ;;
  .call pCopy [v 1,v 3,v 0] 4 ;;
  .store (v 2) (v 3 +' v 0) ;;
  .set 0 (k 0)

def selectorLocatorCatalogAppendTime (width : ℕ) := copyTime width+50

theorem selectorLocatorCatalogAppend_meets
    {lim : Limits} {P : Program} {d entry pCopy width ptr cursor dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLocatorCatalogAppendBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : dst+width ≤ ptr) (hPtr : ptr+width ≤ cursor) (hCursor : cursor < lim.space)
    (hLoad : μ cursor = (dst : ℤ)) :
    Meets lim P entry d [width,ptr,cursor] μ (selectorLocatorCatalogAppendTime width)
      (fun ret out => ret = 0 ∧ out cursor = ((dst+width : ℕ) : ℤ) ∧
        (∀ i < width, out (dst+i) = μ (ptr+i)) ∧
        ∀ z, z ≠ cursor → Outside dst width z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLocatorCatalogAppendBody selectorLocatorCatalogAppendTime
  light_set (dst : ℤ) using hLoad
  refine Ends.callToThen (copy_meets (d := d+1) hCopy hSpace (by omega) (by omega) (Or.inr hDst))
    ?_ (by light_side) hDepth (by light_time)
  rintro ret mid ⟨hRow,hFrame⟩
  light_store cursor ((dst+width : ℕ) : ℤ) using Nat.cast_add
  refine Ends.setTo 0 ⟨rfl,by simp,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    exact (Function.update_of_ne (show dst+i ≠ cursor by omega) _ _).trans (hRow i hi)
  · intro z hz hOut
    exact (Function.update_of_ne hz _ _).trans (hFrame z hOut)

/-- Materialize the full canonical sparse subset catalogue using the same
lexicographic native combination enumerator as the good-catalog visitor. -/
theorem selectorLocatorCatalogRows_meets
    {lim : Limits} {P : Program}
    {d entry pInit pLoop pAppend pStep pPivot pSuffix pCopy n width ptr cursor rows : ℕ}
    {μ : ℕ → ℤ} (hWidth : width ≤ n)
    (he : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pAppend pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hAppend : P[pAppend]? = some (selectorLocatorCatalogAppendBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hLayout : rows+width*(n.choose width) ≤ ptr)
    (hPtr : ptr+width ≤ cursor) (hCursor : cursor < lim.space)
    (hStart : μ cursor = (rows : ℤ)) :
    Meets lim P entry d [width,n,ptr,cursor] μ
      (16*width+n.choose width*(selectorLocatorCatalogAppendTime width+60*width+135)+65)
      (fun _ out =>
        (∀ j < n.choose width, ∀ i < width,
          out (rows+width*j+i) = ((selectorSubsetSequence hWidth j).coords i : ℤ)) ∧
        ∀ z, z ≠ cursor → Outside rows (width*(n.choose width)) z → Outside ptr width z → out z = μ z) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    mem cursor = ((rows+width*j : ℕ) : ℤ) ∧
    (∀ r < j, ∀ i < width, mem (rows+width*r+i) = ((selectorSubsetSequence hWidth r).coords i : ℤ)) ∧
    ∀ z, z ≠ cursor → Outside rows (width*(n.choose width)) z → Outside ptr width z → mem z = μ z
  have hRun := selectorVisitAllSubsets_meets (d := d) (ctx := cursor)
    (fun _ => selectorLocatorCatalogAppendTime width) inv he hInit hLoop hStep hPivot hSuffix
    (by
      intro mem hF
      refine ⟨?_,by simp,fun z _ _ hp => hF z hp⟩
      simpa using (hF _ (Or.inr hPtr)).trans hStart)
    hWidth (by omega) hN (by omega) hSpace hOne hDepth ?_ ?_
  · refine hRun.mono ?_ (fun _ _ h => ⟨h.2.1,h.2.2⟩)
    simp [Nat.add_assoc]
  · intro j hj mem hInv hRows
    have hBound := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hBound
    refine (selectorLocatorCatalogAppend_meets (d := d+2) hAppend hCopy hDepth hSpace
      (by omega) hPtr hCursor hInv.1).mono le_rfl ?_
    rintro _ out ⟨_,hCur,hRow,hRest⟩
    refine ⟨⟨by simpa [Nat.mul_succ,Nat.add_assoc] using hCur,?_,?_⟩,?_⟩
    · intro r hr i hi
      by_cases heq : r = j
      · subst r
        exact (hRow i hi).trans (hRows i hi)
      · have hPrior := Nat.mul_le_mul_left width (show r+1 ≤ j by omega)
        rw [Nat.mul_succ] at hPrior
        exact (hRest _ (by omega) (Or.inl (by omega))).trans (hInv.2.1 r (by omega) i hi)
    · intro z hz hOutside hPtrOut
      exact (hRest z hz (by unfold Outside at *; omega)).trans (hInv.2.2 z hz hOutside hPtrOut)
    · intro i hi
      exact (hRest _ (by omega) (Or.inr (by omega))).trans (hRows i hi)
  · intro j hj mem out hInv hFrame
    refine ⟨(hFrame _ (Or.inr hPtr)).trans hInv.1,?_,fun z hz hd hp =>
      (hFrame z hp).trans (hInv.2.2 z hz hd hp)⟩
    intro r hr i hi
    have hPrior := Nat.mul_le_mul_left width (show r+1 ≤ n.choose width by omega)
    rw [Nat.mul_succ] at hPrior
    exact (hFrame _ (Or.inl (by omega))).trans (hInv.2.1 r hr i hi)

end APSPResearch

end

/-! ### merged from `SelectorLocatorCandidateColumnRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLocatorCandidateBit (rank row : ℕ) := rank / 2^row % 2

/-- Write the candidate rank's bits into one strided binary matrix column.
ABI [first target cell, row stride, rows, powers of two, candidate rank]. -/
def selectorLocatorCandidateColumnBody : Stmt :=
  .for 5 (v 2)
    (.ite (v 4 <' M (v 3 +' (v 2 -' k 1 -' v 5)))
      (.store (v 0 +' (v 2 -' k 1 -' v 5) *' v 1) (k 0))
      (.store (v 0 +' (v 2 -' k 1 -' v 5) *' v 1) (k 1) ;;
        .set 4 (v 4 -' M (v 3 +' (v 2 -' k 1 -' v 5))))) ;;
  .set 0 (k 0)

def selectorLocatorCandidateColumnTime (rows : ℕ) := 105*rows+30

private theorem candidate_bit_mod (rank i : ℕ) :
    selectorLocatorCandidateBit rank i = (rank % 2^(i+1)) / 2^i := by
  rw [pow_succ,Nat.mod_mul_right_div_self]
  rfl

set_option maxHeartbeats 1800000 in
theorem selectorLocatorCandidateColumn_meets
    {lim : Limits} {P : Program} {d entry dst stride rows powers rank : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLocatorCandidateColumnBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hPowers : powers+rows ≤ lim.space) (hDst : dst+rows*stride ≤ lim.space)
    (hStride : 0 < stride) (_hStrideWord : (stride : ℤ) ≤ lim.word)
    (hApart : Apart dst (rows*stride) powers rows)
    (hFit : rank < 2^rows) (hPowWord : ((2^rows : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < rows, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [dst,stride,rows,powers,rank] μ (selectorLocatorCandidateColumnTime rows)
      (fun ret out => ret = 0 ∧
        (∀ i < rows, out (dst+i*stride) = (selectorLocatorCandidateBit rank i : ℤ)) ∧
        ∀ z, (∀ i < rows, z ≠ dst+i*stride) → out z = μ z) := by
  let rem (j : ℕ) := rank % 2^(rows-j)
  let state (j : ℕ) (mem : ℕ → ℤ) := State.mk (frame [dst,stride,rows,powers,rem j,j]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i < rows, rows-j ≤ i → mem (dst+i*stride) = (selectorLocatorCandidateBit rank i : ℤ)) ∧
    (∀ z, (∀ i < rows, z ≠ dst+i*stride) → mem z = μ z)
  have hN : (rows : ℤ) ≤ lim.word := by omega
  have hD : (dst : ℤ) ≤ lim.word := by omega
  have hP : (powers : ℤ) ≤ lim.word := by omega
  have hRem (j : ℕ) : (rem j : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.mod_le ..)).trans ((Nat.cast_le.mpr hFit.le).trans hPowWord)
  apply Meets.of_body he
  unfold selectorLocatorCandidateColumnBody selectorLocatorCandidateColumnTime
  refine Ends.next (105*rows+18) (Ends.for inv rows 95 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨μ,?_,by intro i hi hge; omega,fun _ _ => rfl⟩
    simp only [state,rem,Nat.sub_zero,Nat.mod_eq_of_lt hFit,update_frame_setLocal]
    rfl
  · rintro j _ hj _ ⟨mem,rfl,hDone,hFrame⟩
    let i := rows-1-j
    have hi : i < rows := by unfold i; omega
    have hSucc : rows-j = i+1 := by unfold i; omega
    have hNext : rows-(j+1) = i := by unfold i; omega
    have hIndex : ((rows : ℤ)-1-j) = (i : ℤ) := by unfold i; omega
    have hAddr : ((powers : ℤ)+((rows : ℤ)-1-j)).toNat = powers+i := by omega
    have hEnd (r : ℕ) (hr : r < rows) : r*stride+stride ≤ rows*stride := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hr
    have hEndI := hEnd i hi
    have hRead : mem (powers+i) = ((2^i : ℕ) : ℤ) := by
      rw [hFrame]
      · exact hPow i hi
      · intro r hr
        have hR := hEnd r hr
        unfold Apart at hApart
        omega
    have hPowI : ((2^i : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hi.le)).trans hPowWord
    have hCurrent := hRem j
    have hBit : selectorLocatorCandidateBit rank i = rem j / 2^i := by
      unfold rem
      rw [candidate_bit_mod,hSucc]
    have hBound : rem j < 2^i*2 := by
      unfold rem
      rw [hSucc,← pow_succ]
      exact Nat.mod_lt _ (by positivity)
    have hMod : rem (j+1) = rem j % 2^i := by
      unfold rem
      rw [hNext,hSucc,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : i ≤ i+1))]
    have hKeep (a : ℤ) (z : ℕ) (hz : ∀ r < rows, z ≠ dst+r*stride) :
        Function.update mem (dst+i*stride) a z = μ z := by
      rw [Function.update_of_ne (hz i hi)]
      exact hFrame z hz
    have hRecord (a : ℤ) (ha : a = (selectorLocatorCandidateBit rank i : ℤ)) :
        ∀ r < rows, rows-(j+1) ≤ r →
          Function.update mem (dst+i*stride) a (dst+r*stride) = (selectorLocatorCandidateBit rank r : ℤ) := by
      intro r hr hge
      by_cases heq : r = i
      · subst r
        simp [ha]
      · have hne : dst+r*stride ≠ dst+i*stride := by
          intro h
          exact heq (Nat.eq_of_mul_eq_mul_right hStride (by omega))
        rw [Function.update_of_ne hne]
        exact hDone r hr (by omega)
    refine Ends.iteLast ?_ ?_ (by light_side [state,hIndex,hAddr,hRead]) (by light_time)
    · intro hLo
      have hLt : rem j < 2^i := by
        have hh : (rem j : ℤ) < (2 : ℤ)^i := by
          simpa [state,Cond.Holds,Expr.val,Op.eval,frame,hIndex,hAddr,hRead] using hLo
        exact_mod_cast hh
      have hSame : rem (j+1) = rem j := by rw [hMod,Nat.mod_eq_of_lt hLt]
      have hValue : (0 : ℤ) = (selectorLocatorCandidateBit rank i : ℤ) := by
        rw [hBit,Nat.div_eq_of_lt hLt]
        rfl
      refine Ends.storeTo (dst+i*stride) 0
        ⟨by rfl,_,?_,hRecord 0 hValue,hKeep 0⟩
        (by light_side [state,hIndex,Nat.cast_add,Nat.cast_mul]) (by light_time)
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hSame]
    · intro hHi
      have hGe : 2^i ≤ rem j := by
        have hh : ¬ (rem j : ℤ) < ((2^i : ℕ) : ℤ) := by
          simpa [state,Cond.Holds,Expr.val,Op.eval,frame,hIndex,hAddr,hRead] using hHi
        exact_mod_cast (le_of_not_gt hh)
      have hPowPos : 0 < 2^i := by positivity
      have hRest : rem j-2^i < 2^i := by omega
      have hNew : rem (j+1) = rem j-2^i := by
        rw [hMod,Nat.mod_eq_sub_mod hGe,Nat.mod_eq_of_lt hRest]
      have hQuot : rem j / 2^i = 1 := by
        have hSplit := Nat.mod_add_div (rem j) (2^i)
        have hOne := (Nat.le_div_iff_mul_le hPowPos).mpr (show 1*2^i ≤ rem j by simpa)
        have hTwo := (Nat.div_lt_iff_lt_mul hPowPos).mpr (show rem j < 2*2^i by omega)
        omega
      have hValue : (1 : ℤ) = (selectorLocatorCandidateBit rank i : ℤ) := by rw [hBit,hQuot]; rfl
      have hRead' : Function.update mem (dst+i*stride) 1 (powers+i) = ((2^i : ℕ) : ℤ) := by
        rw [Function.update_of_ne (by unfold Apart at hApart; omega),hRead]
      have hReadInt : Function.update mem (dst+i*stride) 1 (powers+i) = (2 : ℤ)^i := by exact_mod_cast hRead'
      have hNewZ : (rem (j+1) : ℤ) = (rem j : ℤ)-((2^i : ℕ) : ℤ) := by rw [hNew,Nat.cast_sub hGe]
      light_store (dst+i*stride) 1 using state,hIndex,Nat.cast_add,Nat.cast_mul
      refine Ends.setTo ((rem (j+1) : ℕ) : ℤ) ⟨by rfl,_,?_,hRecord 1 hValue,hKeep 1⟩
        (by light_side [state,hIndex,hAddr,hRead',hReadInt,hNewZ]) (by light_time)
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
  · rintro _ _ ⟨mem,rfl,hDone,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,fun i hi => hDone i hi (by omega),hFrame⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

/-- The binary rank enumerates all column vectors, once each. -/
def selectorLocatorCandidateVector {rows : ℕ} (rank : Fin (2^rows)) (row : Fin rows) : ZMod 2 :=
  selectorLocatorCandidateBit rank.val row.val

@[simp] theorem selectorLocatorCandidateVector_val {rows : ℕ}
    (rank : Fin (2^rows)) (i : Fin rows) :
    (selectorLocatorCandidateVector rank i).val = selectorLocatorCandidateBit rank.val i.val := by
  rw [selectorLocatorCandidateVector,ZMod.val_natCast,selectorLocatorCandidateBit,Nat.mod_mod]

theorem selectorLocatorCandidateVector_bijective (rows : ℕ) :
    Function.Bijective (selectorLocatorCandidateVector (rows := rows)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [ZMod.card]⟩
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < rows
  · have hh := congrArg ZMod.val (congrFun h (⟨i,hi⟩ : Fin rows))
    simp only [selectorLocatorCandidateVector_val,selectorLocatorCandidateBit] at hh
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,hh]
  · have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hPow),Nat.testBit_lt_two_pow (b.isLt.trans_le hPow)]

theorem selectorLocatorCandidateColumn_matrix_meets
    {lim : Limits} {P : Program} {d entry base rows columns powers : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin rows) (Fin columns) (ZMod 2)) (column : Fin columns) (rank : Fin (2^rows))
    (he : P[entry]? = some selectorLocatorCandidateColumnBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hPowers : powers+rows ≤ lim.space) (hDst : base+column.val+rows*columns ≤ lim.space)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hApart : Apart (base+column.val) (rows*columns) powers rows)
    (hPowWord : ((2^rows : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < rows, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hLoad : ∀ i j, μ (base+i.val*columns+j.val) = ((A i j).val : ℤ)) :
    Meets lim P entry d [((base+column.val : ℕ) : ℤ),columns,rows,powers,rank.val] μ
      (selectorLocatorCandidateColumnTime rows)
      (fun ret out => ret = 0 ∧
        (∀ i j, out (base+i.val*columns+j.val) =
          (((A.updateCol column (selectorLocatorCandidateVector rank)) i j).val : ℤ)) ∧
        ∀ z, (∀ i < rows, z ≠ base+column.val+i*columns) → out z = μ z) := by
  refine (selectorLocatorCandidateColumn_meets he hSpace hOne hPowers hDst column.isLt.pos
    hColumns hApart rank.isLt hPowWord hPow).mono le_rfl ?_
  rintro ret out ⟨hr,hBits,hFrame⟩
  refine ⟨hr,?_,hFrame⟩
  intro i j
  by_cases hj : j = column
  · subst j
    simpa [Matrix.updateCol,Nat.add_right_comm] using hBits i.val i.isLt
  · have hOther (r : ℕ) (_ : r < rows) :
        base+i.val*columns+j.val ≠ base+column.val+r*columns := by
      intro h
      have heq : i.val*columns+j.val = r*columns+column.val := by omega
      have hh := congrArg (· % columns) heq
      apply hj
      apply Fin.ext
      simpa [Nat.add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt column.isLt] using hh
    rw [hFrame _ hOther,hLoad,Matrix.updateCol_ne hj]

end APSPResearch

end

/-! ### merged from `SelectorLocatorCandidatePairRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Write both candidate columns for the same ambient round.
ABI [left matrix, right matrix, ambient width, left rows, right rows,
round, power table, left candidate rank, right candidate rank]. -/
def selectorLocatorCandidatePairBody (pColumn : ℕ) : Stmt :=
  .call pColumn [v 0 +' v 5,v 2,v 3,v 6,v 7] 9 ;;
  .call pColumn [v 1 +' v 5,v 2,v 4,v 6,v 8] 0

def selectorLocatorCandidatePairTime (m k : ℕ) :=
  selectorLocatorCandidateColumnTime m+selectorLocatorCandidateColumnTime k+70

def SelectorLocatorMatrixWords {rows columns : ℕ} (μ : ℕ → ℤ) (base : ℕ)
    (A : Matrix (Fin rows) (Fin columns) (ZMod 2)) : Prop :=
  ∀ i j, μ (base+i.val*columns+j.val) = ((A i j).val : ℤ)

theorem selectorLocatorCandidatePair_meets
    {lim : Limits} {P : Program} {d entry pColumn sourceA sourceB columns m k powers : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (site : Fin columns) (a : Fin (2^m)) (b : Fin (2^k))
    (he : P[entry]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hRight : sourceB+site.val+k*columns ≤ powers)
    (hEnd : powers+max m k ≤ lim.space)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B) :
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site.val,powers,a.val,b.val] μ
      (selectorLocatorCandidatePairTime m k)
      (fun ret out => ret = 0 ∧
        SelectorLocatorMatrixWords out sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
        SelectorLocatorMatrixWords out sourceB (B.updateCol site (selectorLocatorCandidateVector b)) ∧
        ∀ z, Outside sourceA (powers-sourceA) z → out z = μ z) := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hSite := site.isLt
  have hmPow : ((2^m : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hm)).trans hPowWord
  have hkPow : ((2^k : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hPowWord
  have hAWord : (a.val : ℤ) ≤ lim.word := (Nat.cast_le.mpr a.isLt.le).trans hmPow
  have hBWord : (b.val : ℤ) ≤ lim.word := (Nat.cast_le.mpr b.isLt.le).trans hkPow
  have rowEnd (N i : ℕ) (hi : i < N) : i*columns+columns ≤ N*columns := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have hLeftRun := selectorLocatorCandidateColumn_matrix_meets (d := d+1) A site a hColumn
    hSpace hOne (by omega) (by omega) hColumns (Or.inl (by omega)) hmPow
    (fun i hi => hPow i (hi.trans_le hm)) hA
  apply Meets.of_body he
  unfold selectorLocatorCandidatePairBody selectorLocatorCandidatePairTime
  refine Ends.callToThen hLeftRun ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro retL mid ⟨_,hLeftOut,hFrameL⟩
  have hKeepL (z : ℕ) (hz : sourceB ≤ z) : mid z = μ z := by
    apply hFrameL
    intro i hi
    have hE := rowEnd m i hi
    omega
  have hRightRun := selectorLocatorCandidateColumn_matrix_meets (d := d+1) B site b hColumn
    hSpace hOne (by omega) (by omega) hColumns (Or.inl hRight) hkPow
    (fun i hi => (hKeepL _ (by omega)).trans (hPow i (hi.trans_le hk)))
    (fun i j => (hKeepL _ (by omega)).trans (hB i j))
  refine Ends.callTo hRightRun ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro retR out ⟨hRet,hRightOut,hFrameR⟩
  refine ⟨hRet,?_,hRightOut,?_⟩
  · intro i j
    have hi := rowEnd m i.val i.isLt
    have hj := j.isLt
    exact (hFrameR _ (fun r hr => by omega)).trans (hLeftOut i j)
  · intro z hz
    have hNoL (i : ℕ) (hi : i < m) : z ≠ sourceA+site.val+i*columns := by
      have := rowEnd m i hi
      unfold Outside at hz
      omega
    have hNoR (i : ℕ) (hi : i < k) : z ≠ sourceB+site.val+i*columns := by
      have := rowEnd k i hi
      unfold Outside at hz
      omega
    exact (hFrameR z hNoR).trans (hFrameL z hNoL)

end APSPResearch

end

/-! ### merged from `SelectorLocatorCandidateScoreTermRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install the candidate pair at the trial site and score one sparse
restriction against the resulting matrices. The final four words are
[site, powers, left rank, right rank]. -/
def selectorLocatorCandidateScoreTermBody (pPair pScore : ℕ) : Stmt :=
  .call pPair [v 10,v 11,v 14,v 1,v 3,v 18,v 19,v 20,v 21] 22 ;;
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16,v 17] 0

def selectorLocatorCandidateScoreTermTime (m a k b rounds : ℕ) :=
  selectorLocatorCandidatePairTime m k+selectorLocatorSparseContributionTime m a k b rounds+110

set_option maxHeartbeats 1800000 in
theorem selectorLocatorCandidateScoreTerm_meets
    {lim : Limits} {P : Program}
    {d entry pPair pColumn pSparseScore pFlags pAssigned pScatter pSites pGatherContribution pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle radix budget ptr sourceA sourceB sitesA sitesB columns flags rounds sparse powers : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (site : Fin columns) (a : Fin (2^m)) (b : Fin (2^k))
    (restriction : WalshBandBlock m k) (rank : ℕ → ℕ)
    (ha : colsA.length ≤ m) (hb : colsB.length ≤ k)
    (selA : Fin colsA.length → Fin columns)
    (hColsA : ∀ j i, (A.updateCol site (selectorLocatorCandidateVector a)) i (selA j) = colsA.get j i)
    (selB : Fin colsB.length → Fin columns)
    (hColsB : ∀ j i, (B.updateCol site (selectorLocatorCandidateVector b)) i (selB j) = colsB.get j i)
    (he : P[entry]? = some (selectorLocatorCandidateScoreTermBody pPair pSparseScore))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hSparseScore : P[pSparseScore]? = some (selectorLocatorSparseContributionBody pFlags pAssigned))
    (hFlagsCode : P[pFlags]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hAssigned : P[pAssigned]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+8 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 2 ≤ lim.word)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hRounds : rounds ≤ m+k)
    (hFlags : flags+(m+k) ≤ sitesA)
    (hSparse : sparse+m ≤ sourceA)
    (hPairLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hPairRight : sourceB+site.val+k*columns ≤ powers)
    (hPairEnd : powers+max m k ≤ sitesA)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hSparseSep : Apart flags (m+k) sparse m)
    (hRankRead : ∀ i < m, rank i < m+k ∧ μ (sparse+i) = (rank i : ℤ))
    (hSelected : ∀ j : Fin (m+k), j ∈ restriction.val ↔ ∃ i < m, rank i = j.val)
    (hSourceAFlags : flags+(m+k) ≤ sourceA) (hSourceBFlags : flags+(m+k) ≤ sourceB)
    (hDirFlags : flags+(m+k) ≤ directory) (hTriFlags : flags+(m+k) ≤ triangle)
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hReadA : ∀ i j, μ (sourceA+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hReadB : ∀ i j, μ (sourceB+i.val*columns+j.val) = ((B i j).val : ℤ))
    (hLenA : colsA.length = (selectorLocatorAssignedSites (selectorGoodSelected restriction) true rounds).length)
    (hLenB : colsB.length = (selectorLocatorAssignedSites (selectorGoodSelected restriction) false rounds).length)
    (hSelectA : ∀ i, (selA i).val =
      (selectorLocatorAssignedSites (selectorGoodSelected restriction) true rounds)[i.val]'(hLenA ▸ i.isLt))
    (hSelectB : ∀ i, (selB i).val =
      (selectorLocatorAssignedSites (selectorGoodSelected restriction) false rounds)[i.val]'(hLenB ▸ i.isLt))
    (hDst : dst+2 ≤ left)
    (hRadix : radix ≤ lim.space) (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hPtr : ptr ≤ lim.space)
    (hCache : let r := m-colsA.length
              let s := k-colsB.length
              let live := (APSP.PriceCertificate.binaryIndependent colsA &&
                APSP.PriceCertificate.binaryIndependent colsB).toNat
              let addr := directory+2*(r*radix+s)+live
              addr < sourceA ∧ triangle+r < sourceA ∧ triangle+s < sourceA ∧
              μ addr = (ptr : ℤ) ∧
              μ (triangle+r) = (selectorLocatorTriangle r : ℤ) ∧
              μ (triangle+s) = (selectorLocatorTriangle s : ℤ) ∧
              selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) :
    Meets lim P entry d [left,m,right,k,scratch,dst,directory,triangle,radix,budget,sourceA,sourceB,
      sitesA,sitesB,columns,flags,rounds,sparse,site.val,powers,a.val,b.val] μ
      (selectorLocatorCandidateScoreTermTime m colsA.length k colsB.length rounds)
      (fun ret out => ret = 0 ∧ out dst = (ptr : ℤ) ∧
        out (dst+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
          selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
        ∀ z, Outside dst 2 z → Outside sourceA (powers-sourceA) z → Outside flags (m+k) z → Outside sitesA (sitesB+rounds-sitesA) z → Outside left (scratch+max m k-left) z → out z = μ z) := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hDir : (directory : ℤ) ≤ lim.word := by have := hCache.1; omega
  have hTri : (triangle : ℤ) ≤ lim.word := by have := hCache.2.1; omega
  have hSite := site.isLt
  have hAWord : (a.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (a.isLt.le.trans (Nat.pow_le_pow_right (by decide) hm))).trans hPowWord
  have hBWord : (b.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (b.isLt.le.trans (Nat.pow_le_pow_right (by decide) hk))).trans hPowWord
  apply Meets.of_body he
  unfold selectorLocatorCandidateScoreTermBody selectorLocatorCandidateScoreTermTime
  refine Ends.callToThen
    (selectorLocatorCandidatePair_meets (d := d+1) A B site a b hPair hColumn
      (by omega) hSpace (by omega) hPairLeft hPairRight (by omega) hColumnWord hPowWord hPow hReadA hReadB)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hA',hB',hKeep⟩
  have hRankRead' (i : ℕ) (hi : i < m) : rank i < m+k ∧ mid (sparse+i) = (rank i : ℤ) :=
    ⟨(hRankRead i hi).1,(hKeep _ (Or.inl (by omega))).trans (hRankRead i hi).2⟩
  refine Ends.callTo
    (selectorLocatorSparseContribution_meets (d := d+1) _ _ colsA colsB restriction rank
      ha hb selA hColsA selB hColsB hSparseScore hFlagsCode hScatter hAssigned hSites hGatherContribution
      hLoad hFill hGather hRow hContribution hRank hDesc hStage hFind hChooseSwap hSwap hCopy
      hEliminate hAdd (by omega) hSpace hSmall hLeft hRight hEnd hSitesA hSitesB hRounds hFlags
      (by omega) hSparseSep hRankRead' hSelected hSourceAFlags hSourceBFlags hDirFlags hTriFlags
      (by omega) (by omega) hColumnWord hA' hB' hLenA hLenB hSelectA hSelectB hDst hRadix hBudgetWord hPtr
      ⟨by have := hCache.1; omega,by have := hCache.2.1; omega,by have := hCache.2.2.1; omega,
        (hKeep _ (Or.inl hCache.1)).trans hCache.2.2.2.1,
        (hKeep _ (Or.inl hCache.2.1)).trans hCache.2.2.2.2.1,
        (hKeep _ (Or.inl hCache.2.2.1)).trans hCache.2.2.2.2.2.1,
        hCache.2.2.2.2.2.2⟩)
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hPtr,hShift,hFrame⟩
  exact ⟨hRet,hPtr,hShift,fun z hd hp hf hs hw => (hFrame z hd hf hs hw).trans (hKeep z hp)⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorFamilyScoreRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Traverse a compact family of fixed-width sparse restriction rows and
write one two-word score descriptor per row.
ABI [restriction rows, row width, count, descriptors, context]. -/
def selectorLocatorFamilyTermsBody (pTerm : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pTerm [v 0 +' v 1 *' v 5,v 3 +' k 2 *' v 5,v 4] 6) ;;
  .set 0 (k 0)

def selectorLocatorFamilyTermsTime (count stepFuel : ℕ) :=
  count*(stepFuel+65)+25

set_option maxHeartbeats 1400000 in
theorem selectorLocatorFamilyTerms_meets
    {lim : Limits} {P : Program} {d entry pTerm rows width count desc ctx stepFuel : ℕ}
    {μ : ℕ → ℤ}
    (inv : (ℕ → ℤ) → Prop) (src shift : ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorFamilyTermsBody pTerm))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 2 ≤ lim.word)
    (hRows : rows+width*count ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hWidth : width ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hInit : inv μ)
    (hStep : ∀ j < count, ∀ mem, inv mem →
      Meets lim P pTerm (d+1) [((rows+width*j : ℕ) : ℤ),((desc+2*j : ℕ) : ℤ),ctx] mem stepFuel
        (fun _ out => inv out ∧ out (desc+2*j) = (src j : ℤ) ∧
          out (desc+2*j+1) = (shift j : ℤ) ∧
          ∀ i < j, out (desc+2*i) = mem (desc+2*i) ∧ out (desc+2*i+1) = mem (desc+2*i+1))) :
    Meets lim P entry d [rows,width,count,desc,ctx] μ (selectorLocatorFamilyTermsTime count stepFuel)
      (fun ret out => ret = 0 ∧ inv out ∧ ∀ j < count,
        out (desc+2*j) = (src j : ℤ) ∧ out (desc+2*j+1) = (shift j : ℤ)) := by
  let loopInv (j : ℕ) (mem : ℕ → ℤ) := inv mem ∧ ∀ i < j,
    mem (desc+2*i) = (src i : ℤ) ∧ mem (desc+2*i+1) = (shift i : ℤ)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorFamilyTermsBody selectorLocatorFamilyTermsTime
  refine Ends.next (count*(stepFuel+65)+12)
    (Ends.forScratch [6] loopInv count (stepFuel+55)
      ⟨hInit,by simp⟩ ?_ ?_ ?_ (by simp) (by simp) hCountW ?_) ?_
  · intro j loc mem hj hInv
    have hBound := Nat.mul_le_mul_left width hj.le
    refine Ends.callTo (hStep j hj mem hInv.1) ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨hLocal,hSrc,hShift,hKeep⟩
    refine ⟨hLocal,fun i hi => ?_⟩
    by_cases hEq : i = j
    · subst i
      exact ⟨hSrc,hShift⟩
    · have hLt : i < j := by omega
      exact ⟨(hKeep i hLt).1.trans (hInv.2 i hLt).1,
        (hKeep i hLt).2.trans (hInv.2 i hLt).2⟩
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Produce every descriptor once, then invoke the existing exact
multiword accumulator over the resulting record table.
ABI [restriction rows, row width, count, descriptors, context, score, score limbs]. -/
def selectorLocatorFamilyScoreBody (pTerms pAccumulate : ℕ) : Stmt :=
  .call pTerms [v 0,v 1,v 2,v 3,v 4] 7 ;;
  .call pAccumulate [v 5,v 6,v 3,v 2] 0

def selectorLocatorFamilyScoreTime (count stepFuel len : ℕ) :=
  selectorLocatorFamilyTermsTime count stepFuel+selectorLocatorScoreAccumulateTime len count+70

theorem selectorLocatorFamilyScore_meets
    {lim : Limits} {P : Program}
    {d entry pTerms pAccumulate pTerm pFill pShift pAdd rows width count desc ctx
      stepFuel score len : ℕ} {μ : ℕ → ℤ}
    (inv : (ℕ → ℤ) → Prop) (src shift : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorFamilyScoreBody pTerms pAccumulate))
    (hTerms : P[pTerms]? = some (selectorLocatorFamilyTermsBody pTerm))
    (hAcc : P[pAccumulate]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShiftCode : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hRows : rows+width*count ≤ lim.space) (hDesc : desc+2*count ≤ lim.space)
    (hWidth : width ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hDst : score+len ≤ lim.space) (hSep : Apart score len desc (2*count))
    (hInit : inv μ)
    (hStep : ∀ j < count, ∀ mem, inv mem →
      Meets lim P pTerm (d+2) [((rows+width*j : ℕ) : ℤ),((desc+2*j : ℕ) : ℤ),ctx] mem stepFuel
        (fun _ out => inv out ∧ out (desc+2*j) = (src j : ℤ) ∧
          out (desc+2*j+1) = (shift j : ℤ) ∧
          ∀ i < j, out (desc+2*i) = mem (desc+2*i) ∧ out (desc+2*i+1) = mem (desc+2*i+1)))
    (hFit : ∀ j < count, shift j ≤ len ∧ src j+(len-shift j) ≤ lim.space ∧
      Apart score len (src j) (len-shift j))
    (hB : ∀ mem, inv mem → ∀ j < count, ∀ i < len-shift j,
      b j i < 2 ∧ mem (src j+i) = (b j i : ℤ))
    (hTotal : (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (b j) (len-shift j)) < 2^len) :
    Meets lim P entry d [rows,width,count,desc,ctx,score,len] μ (selectorLocatorFamilyScoreTime count stepFuel len)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out score len
        (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (b j) (len-shift j)) ∧
        ∃ mid, inv mid ∧ SameOutside mid out score len) := by
  apply Meets.of_body he
  unfold selectorLocatorFamilyScoreBody selectorLocatorFamilyScoreTime
  refine Ends.callToThen
    (selectorLocatorFamilyTerms_meets (d := d+1) inv src shift hTerms (by omega) hSpace
      (by omega) hRows hDesc hWidth hCtx hInit hStep)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hInv,hRecords⟩
  refine Ends.callTo
    (selectorLocatorScoreAccumulate_meets (d := d+1) src shift b hAcc hFill hShiftCode hAdd
      (by omega) hSpace hSmall hDst hDesc hSep hRecords hFit (hB mid hInv) hTotal)
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hScore,hKeep⟩
  exact ⟨hRet,hScore,mid,hInv,hKeep⟩

open APSP.PriceCertificate in
/-- Reindex the exact descriptor accumulator by the finite restriction
family. The descriptor cache and offset validity are per restriction. -/
theorem selectorLocatorFamilyScore_sum_eq {I : Type*} (m k count len : ℕ)
    (family : Finset I) (order : Fin count ≃ family)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (shift : ℕ → ℕ) (digits : ℕ → ℕ → ℕ)
    (hContribution : ∀ j : Fin count,
      let i := (order j).val
      let r := (mask.map fun f => (f i).1).count true
      let s := (mask.map fun f => (f i).2).count true
      2^shift j.val*selectorLocatorScorePrefix 2 (digits j.val) (len-shift j.val) =
        (independentScoreNumerator 2 m (assigned i).1.length r (binaryIndependent (assigned i).1) *
          independentScoreNumerator 2 k (assigned i).2.length s (binaryIndependent (assigned i).2)) <<<
          ((m+k)*mask.length-(m*r+k*s))) :
    (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (digits j) (len-shift j)) =
      binaryLocatorFamilyNumerator m k family mask assigned := by
  let value (i : I) :=
    let r := (mask.map fun f => (f i).1).count true
    let s := (mask.map fun f => (f i).2).count true
    (independentScoreNumerator 2 m (assigned i).1.length r (binaryIndependent (assigned i).1) *
      independentScoreNumerator 2 k (assigned i).2.length s (binaryIndependent (assigned i).2)) <<<
      ((m+k)*mask.length-(m*r+k*s))
  calc
    _ = ∑ j : Fin count, 2^shift j.val*selectorLocatorScorePrefix 2
          (digits j.val) (len-shift j.val) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : Fin count, value (order j).val := Finset.sum_congr rfl (fun j _ => hContribution j)
    _ = ∑ i : family, value i.val := Equiv.sum_comp order (fun i => value i.val)
    _ = binaryLocatorFamilyNumerator m k family mask assigned := Finset.sum_attach _ _

end APSPResearch

end

/-! ### merged from `SelectorLocatorCandidateFamilyRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install the candidate once and score every restriction against the
same two matrices. The rest of the ABI matches the family scorer.
ABI [matrix A, matrix B, ambient width, left dimension, right dimension,
site, powers, left rank, right rank, family, row width, family size,
descriptors, context, score, score length]. -/
def selectorLocatorCandidateFamilyBody (pPair pFamily : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 16 ;;
  .call pFamily [v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

theorem selectorLocatorCandidateFamily_meets
    {lim : Limits} {P : Program}
    {d entry pPair pColumn pFamily sourceA sourceB columns m k powers
      rows width count desc ctx score len fuel : ℕ} {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (site : Fin columns) (a : Fin (2^m)) (b : Fin (2^k))
    (he : P[entry]? = some (selectorLocatorCandidateFamilyBody pPair pFamily))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hRight : sourceB+site.val+k*columns ≤ powers)
    (hEnd : powers+max m k ≤ lim.space)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B)
    (hRows : rows+width*count ≤ lim.space) (hWidth : width ≤ lim.space)
    (hDesc : desc+2*count ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hScore : score+len ≤ lim.space)
    (hFamily : ∀ mem,
      SelectorLocatorMatrixWords mem sourceA (A.updateCol site (selectorLocatorCandidateVector a)) →
      SelectorLocatorMatrixWords mem sourceB (B.updateCol site (selectorLocatorCandidateVector b)) →
      (∀ z, Outside sourceA (powers-sourceA) z → mem z = μ z) →
      Meets lim P pFamily (d+1) [rows,width,count,desc,ctx,score,len] mem fuel Q) :
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site.val,powers,a.val,b.val,
      rows,width,count,desc,ctx,score,len] μ (selectorLocatorCandidatePairTime m k+fuel+100) Q := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hSite := site.isLt
  have hAWord : (a.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (a.isLt.le.trans (Nat.pow_le_pow_right (by decide) hm))).trans hPowWord
  have hBWord : (b.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (b.isLt.le.trans (Nat.pow_le_pow_right (by decide) hk))).trans hPowWord
  apply Meets.of_body he
  unfold selectorLocatorCandidateFamilyBody
  refine Ends.callToThen
    (selectorLocatorCandidatePair_meets (d := d+1) A B site a b hPair hColumn hDepth
      hSpace hOne hLeft hRight hEnd hColumns hPowWord hPow hA hB)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hA',hB',hKeep⟩
  exact Ends.callTo (hFamily mid hA' hB' hKeep) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLocatorBuiltCandidateScoreRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Initialize the catalog cursor, materialize every restriction, and
install and score the current candidate. Candidate-family ABI plus
[subset workspace, cursor cell]. -/
def selectorLocatorBuiltCandidateScoreBody (pCatalog pCandidate : ℕ) : Stmt :=
  .store (v 17) (v 9) ;;
  .call pCatalog [v 3,v 3 +' v 4,v 16,v 17] 18 ;;
  .call pCandidate [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

def selectorLocatorCatalogRowsTime (n width : ℕ) :=
  16*width+n.choose width*(selectorLocatorCatalogAppendTime width+60*width+135)+65

def selectorLocatorBuiltCandidateScoreTime (m k stepFuel len : ℕ) :=
  selectorLocatorCatalogRowsTime (m+k) m+selectorLocatorCandidatePairTime m k+
    selectorLocatorFamilyScoreTime ((m+k).choose m) stepFuel len+230

def SelectorLocatorRowsLoaded (mem : ℕ → ℤ) (rows m k : ℕ) : Prop :=
  ∀ j < (m+k).choose m, ∀ i < m,
    mem (rows+m*j+i) = ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ)

set_option maxHeartbeats 2000000 in
theorem selectorLocatorBuiltCandidateScore_meets
    {lim : Limits} {P : Program}
    {d entry pCatalog pInit pLoop pAppend pSubsetStep pPivot pSuffix pCopy
      pCandidate pPair pColumn pFamily pTerms pAcc pTerm pFill pShift pAdd
      sourceA sourceB columns m k powers rows desc ctx score len stepFuel ptr cursor : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (site : Fin columns) (a : Fin (2^m)) (b : Fin (2^k))
    (mask : List (WalshBandBlock m k → Bool × Bool))
    (assigned : WalshBandBlock m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (inv : (ℕ → ℤ) → Prop) (keep : ℕ → Prop) (src shift : ℕ → ℕ) (digits : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLocatorBuiltCandidateScoreBody pCatalog pCandidate))
    (hCatalog : P[pCatalog]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pAppend pSubsetStep))
    (hSubsetStep : P[pSubsetStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hAppend : P[pAppend]? = some (selectorLocatorCatalogAppendBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hCandidate : P[pCandidate]? = some (selectorLocatorCandidateFamilyBody pPair pFamily))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hFamily : P[pFamily]? = some (selectorLocatorFamilyScoreBody pTerms pAcc))
    (hTerms : P[pTerms]? = some (selectorLocatorFamilyTermsBody pTerm))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hN : ((m+k : ℕ) : ℤ) ≤ lim.word)
    (hLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hRight : sourceB+site.val+k*columns ≤ powers)
    (hEnd : powers+max m k ≤ rows) (hColumns : (columns : ℤ) ≤ lim.word)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B)
    (hLayout : rows+m*((m+k).choose m) ≤ ptr)
    (hPtr : ptr+m ≤ cursor) (hCursor : cursor < lim.space)
    (hDesc : desc+2*((m+k).choose m) ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hScore : score+len ≤ lim.space) (hSep : Apart score len desc (2*((m+k).choose m)))
    (hInvariant : ∀ mem, SelectorLocatorRowsLoaded mem rows m k →
      SelectorLocatorMatrixWords mem sourceA (A.updateCol site (selectorLocatorCandidateVector a)) →
      SelectorLocatorMatrixWords mem sourceB (B.updateCol site (selectorLocatorCandidateVector b)) →
      (∀ z, z ≠ cursor → Outside rows (m*((m+k).choose m)) z → Outside ptr m z →
        Outside sourceA (powers-sourceA) z → mem z = μ z) → inv mem)
    (hStep : ∀ j < (m+k).choose m, ∀ mem, inv mem →
      Meets lim P pTerm (d+4) [((rows+m*j : ℕ) : ℤ),((desc+2*j : ℕ) : ℤ),ctx] mem stepFuel
        (fun _ out => inv out ∧ out (desc+2*j) = (src j : ℤ) ∧
          out (desc+2*j+1) = (shift j : ℤ) ∧
          ∀ i < j, out (desc+2*i) = mem (desc+2*i) ∧ out (desc+2*i+1) = mem (desc+2*i+1)))
    (hFit : ∀ j < (m+k).choose m, shift j ≤ len ∧ src j+(len-shift j) ≤ lim.space ∧
      Apart score len (src j) (len-shift j))
    (hBdigits : ∀ mem, inv mem → ∀ j < (m+k).choose m, ∀ i < len-shift j,
      digits j i < 2 ∧ mem (src j+i) = (digits j i : ℤ))
    (hContribution : ∀ j : Fin ((m+k).choose m),
      let i := selectorGoodLocatorRank m k j
      let r := (mask.map fun f => (f i).1).count true
      let s := (mask.map fun f => (f i).2).count true
      2^shift j.val*selectorLocatorScorePrefix 2 (digits j.val) (len-shift j.val) =
        (independentScoreNumerator 2 m (assigned i).1.length r (binaryIndependent (assigned i).1) *
          independentScoreNumerator 2 k (assigned i).2.length s (binaryIndependent (assigned i).2)) <<<
          ((m+k)*mask.length-(m*r+k*s)))
    (hMask : mask.length ≤ m+k) (hLen : (m+k)^2+(m+k)+1 ≤ len)
    (hKeep : ∀ mem, inv mem → ∀ z, keep z → mem z = μ z) :
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site.val,powers,a.val,b.val,
      rows,m,((m+k).choose m : ℕ),desc,ctx,score,len,ptr,cursor] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out score len
          (binaryLocatorFamilyNumerator m k Finset.univ mask assigned) ∧
        (∀ z, keep z → Outside score len z → out z = μ z) ∧
        ∃ mid, inv mid ∧ SameOutside mid out score len) := by
  let count := (m+k).choose m
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hSite := site.isLt
  have hPos := Nat.choose_pos (Nat.le_add_right m k)
  have hRowsBound : rows+m*count ≤ lim.space := by unfold count; omega
  have hCountW : (((m+k).choose m : ℕ) : ℤ) ≤ lim.word := by omega
  have hAWord : (a.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (a.isLt.le.trans (Nat.pow_le_pow_right (by decide) hm))).trans hPowWord
  have hBWord : (b.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (b.isLt.le.trans (Nat.pow_le_pow_right (by decide) hk))).trans hPowWord
  let order : Fin count ≃ (Finset.univ : Finset (WalshBandBlock m k)) :=
    (selectorGoodLocatorRank m k).trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have hExact := selectorLocatorFamilyScore_sum_eq m k count len Finset.univ order mask
    assigned shift digits hContribution
  have hTotal : (∑ j ∈ Finset.range count,
      2^shift j*selectorLocatorScorePrefix 2 (digits j) (len-shift j)) < 2^len := by
    rw [hExact]
    exact (binaryLocatorFamilyNumerator_fits m k Finset.univ mask assigned hMask).trans_le
      (Nat.pow_le_pow_right (by decide) hLen)
  apply Meets.of_body he
  unfold selectorLocatorBuiltCandidateScoreBody selectorLocatorBuiltCandidateScoreTime selectorLocatorCatalogRowsTime
  light_store cursor (rows : ℤ)
  let init := Function.update μ cursor (rows : ℤ)
  have hCat := selectorLocatorCatalogRows_meets (d := d+1) (μ := init) (Nat.le_add_right m k)
    hCatalog hInit hLoop hSubsetStep hPivot hSuffix hAppend hCopy (by omega) hSpace (by omega)
    hN hLayout hPtr hCursor (by simp [init])
  refine Ends.callToThen hCat ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  rintro ret mem ⟨hRows,hCatalogFrame⟩
  have hCatalogKeeps (z : ℕ) (hc : z ≠ cursor) (hr : Outside rows (m*count) z)
      (hp : Outside ptr m z) : mem z = μ z := by
    exact (hCatalogFrame z hc hr hp).trans (Function.update_of_ne hc _ _)
  have keepBelow (z : ℕ) (hz : z < rows) : mem z = μ z :=
    hCatalogKeeps z (by omega) (Or.inl hz) (Or.inl (by omega))
  have rowEnd (dim i : ℕ) (hi : i < dim) : i*columns+columns ≤ dim*columns := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have hA' : SelectorLocatorMatrixWords mem sourceA A := by
    intro i j
    have := rowEnd m i.val i.isLt
    have := j.isLt
    exact (keepBelow _ (by omega)).trans (hA i j)
  have hB' : SelectorLocatorMatrixWords mem sourceB B := by
    intro i j
    have := rowEnd k i.val i.isLt
    have := j.isLt
    exact (keepBelow _ (by omega)).trans (hB i j)
  have hPow' (i : ℕ) (hi : i < max m k) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (keepBelow _ (by omega)).trans (hPow i hi)
  refine Ends.callTo
    (selectorLocatorCandidateFamily_meets (d := d+1)
      (rows := rows) (width := m) (count := count)
      (fuel := selectorLocatorFamilyScoreTime count stepFuel len)
      (Q := fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out score len
        (∑ j ∈ Finset.range count, 2^shift j*selectorLocatorScorePrefix 2 (digits j) (len-shift j)) ∧
        ∃ mid, inv mid ∧ SameOutside mid out score len)
      A B site a b hCandidate hPair hColumn
      (by omega) hSpace (by omega) hLeft hRight (by omega) hColumns hPowWord hPow'
      hA' hB' hRowsBound (by omega) hDesc hCtx hScore ?_)
    ?_ (by light_side [count]) (by omega) (by light_time [count])
  · intro after hNewA hNewB hPairFrame
    have hRows' : SelectorLocatorRowsLoaded after rows m k := by
      intro j hj i hi
      exact (hPairFrame _ (Or.inr (by omega))).trans (hRows j hj i hi)
    have hInv := hInvariant after hRows' hNewA hNewB (fun z hc hr hp hf =>
      (hPairFrame z hf).trans (hCatalogKeeps z hc hr hp))
    exact selectorLocatorFamilyScore_meets (d := d+2) (rows := rows) (width := m) (count := count) inv src shift digits hFamily hTerms hAcc hFill
      hShift hAdd (by omega) hSpace hSmall hRowsBound hDesc (by omega) hCtx hScore hSep
      hInv hStep hFit hBdigits hTotal
  · rintro outRet out ⟨hRet,hLoaded,mid,hInv,hFrame⟩
    rw [hExact] at hLoaded
    exact ⟨hRet,hLoaded,fun z hz hs => (hFrame z hs).trans (hKeep mid hInv z hz),mid,hInv,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorChooseStepRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Keep the first maximizing candidate. A strictly better trial replaces
both the incumbent score and its two ranks.
ABI [trial score, incumbent score, limbs, incumbent ranks, trial left, trial right]. -/
def selectorLocatorChooseStepBody (pCompare pCopy : ℕ) : Stmt :=
  .call pCompare [v 0,v 1,v 2] 6 ;;
  .ite (v 6 =' k 1)
    (.call pCopy [v 0,v 1,v 2] 7 ;;
      .store (v 3) (v 4) ;;
      .store (v 3 +' k 1) (v 5) ;;
      .set 0 (k 1))
    (.set 0 (k 0))

def selectorLocatorChooseStepTime (len : ℕ) :=
  selectorLocatorScoreCompareTime len+copyTime len+100

set_option maxHeartbeats 1800000 in
theorem selectorLocatorChooseStep_meets
    {lim : Limits} {P : Program}
    {d entry pCompare pCopy trial best len record leftRank rightRank oldLeft oldRight trialValue bestValue : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLocatorChooseStepBody pCompare pCopy))
    (hCompare : P[pCompare]? = some selectorLocatorScoreCompareBody)
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 2 ≤ lim.word)
    (hRecord : record+2 ≤ best) (hBest : best+len ≤ trial) (hTrial : trial+len ≤ lim.space)
    (_hLeft : (leftRank : ℤ) ≤ lim.word) (_hRight : (rightRank : ℤ) ≤ lim.word)
    (hOldLeft : μ record = (oldLeft : ℤ)) (hOldRight : μ (record+1) = (oldRight : ℤ))
    (hTrialScore : SelectorLocatorLoadedScore μ trial len trialValue)
    (hBestScore : SelectorLocatorLoadedScore μ best len bestValue) :
    Meets lim P entry d [trial,best,len,record,leftRank,rightRank] μ (selectorLocatorChooseStepTime len)
      (fun ret out =>
        ret = (if bestValue < trialValue then 1 else 0) ∧
        SelectorLocatorLoadedScore out best len (max bestValue trialValue) ∧
        out record = ((if bestValue < trialValue then leftRank else oldLeft : ℕ) : ℤ) ∧
        out (record+1) = ((if bestValue < trialValue then rightRank else oldRight : ℕ) : ℤ) ∧
        SameOutside2 μ out record 2 best len) := by
  obtain ⟨a,hA,hAV⟩ := hTrialScore
  obtain ⟨b,hB,hBV⟩ := hBestScore
  have hCmp := selectorLocatorScoreCompare_meets (d := d+1) a b hCompare hTrial
    (by omega) hSpace (by omega) hSmall hA hB
  apply Meets.of_body he
  unfold selectorLocatorChooseStepBody selectorLocatorChooseStepTime
  refine Ends.callToThen hCmp ?_ (by light_side) hDepth (by light_time)
  rintro compared mid ⟨hCmpVal,hMid⟩
  subst mid
  rw [hAV,hBV] at hCmpVal
  have hCmpWord : |compared| ≤ lim.word := by
    rw [hCmpVal,selectorLocatorScoreComparison]
    split <;> (try split) <;> simp <;> omega
  have hFit := abs_le.mp hCmpWord
  have hWin : compared = 1 ↔ bestValue < trialValue := by
    rw [hCmpVal,selectorLocatorScoreComparison]
    by_cases h : bestValue < trialValue
    · simp [h,not_lt_of_ge h.le]
    · by_cases h' : trialValue < bestValue <;> simp [h,h']
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hOn
    have hBetter : bestValue < trialValue := hWin.mp (by simpa [Cond.Holds,Expr.val,frame] using hOn)
    refine Ends.callToThen (copy_meets (d := d+1) hCopy hSpace hTrial (by omega) (Or.inr hBest))
      ?_ (by light_side) hDepth (by light_time)
    rintro aux copied ⟨hValues,hFrame⟩
    light_store record (leftRank : ℤ)
    light_store (record+1) (rightRank : ℤ)
    refine Ends.setTo 1 ⟨by simp [hBetter],?_,?_,?_,?_⟩ (by light_side) (by light_time)
    · rw [max_eq_right hBetter.le]
      refine ⟨a,?_,hAV⟩
      intro i hi
      refine ⟨(hA i hi).1,?_⟩
      change Function.update (Function.update copied record (leftRank : ℤ)) (record+1) (rightRank : ℤ)
        (best+i) = (a i : ℤ)
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hValues i hi]
      exact (hA i hi).2
    · simp [hBetter]
    · simp [hBetter]
    · intro z hz
      change Function.update (Function.update copied record (leftRank : ℤ)) (record+1) (rightRank : ℤ)
        z = μ z
      have hR := hz.1
      unfold Outside at hR
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame z hz.2
  · intro hOff
    have hNo : ¬ bestValue < trialValue :=
      (fun h => (by simpa [Cond.Holds,Expr.val,frame] using hOff : compared ≠ 1) (hWin.mpr h))
    refine Ends.setTo 0 ⟨by simp [hNo],?_,by simpa [hNo] using hOldLeft,
      by simpa [hNo] using hOldRight,fun _ _ => rfl⟩ (by light_side) (by light_time)
    rw [max_eq_left (Nat.le_of_not_gt hNo)]
    exact ⟨b,hB,hBV⟩

/-- Score one candidate using the built-catalog scorer ABI and immediately
update the incumbent. The last two arguments are its score and rank-record
addresses. -/
def selectorLocatorScoreAndChooseBody (pScore pChoose : ℕ) : Stmt :=
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] 20 ;;
  .call pChoose [v 14,v 18,v 15,v 19,v 7,v 8] 0

open APSP.PriceCertificate in
theorem selectorLocatorScoreAndChoose_meets
    {lim : Limits} {P : Program}
    {d entry pScore pChoose pCompare pCopy sourceA sourceB columns m k site powers leftRank rightRank
      rows desc ctx trial len ptr cursor best record oldLeft oldRight bestValue stepFuel : ℕ}
    {μ : ℕ → ℤ} (mask : List (WalshBandBlock m k → Bool × Bool))
    (assigned : WalshBandBlock m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (keep : ℕ → Prop) (scored : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLocatorScoreAndChooseBody pScore pChoose))
    (hChoose : P[pChoose]? = some (selectorLocatorChooseStepBody pCompare pCopy))
    (hCompare : P[pCompare]? = some selectorLocatorScoreCompareBody)
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 2 ≤ lim.word)
    (hRecord : record+2 ≤ best) (hBest : best+len ≤ trial) (hTrial : trial+len ≤ lim.space)
    (hArgFit : ∀ x ∈ ([sourceA,sourceB,columns,m,k,site,powers,leftRank,rightRank,
      rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor] : List ℕ), (x : ℤ) ≤ lim.word)
    (hOldLeft : μ record = (oldLeft : ℤ)) (hOldRight : μ (record+1) = (oldRight : ℤ))
    (hBestScore : SelectorLocatorLoadedScore μ best len bestValue)
    (hRecordKeep : keep record ∧ keep (record+1))
    (hBestKeep : ∀ i < len, keep (best+i))
    (hScorer : Meets lim P pScore (d+1)
      [sourceA,sourceB,columns,m,k,site,powers,leftRank,rightRank,
        rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len)
      (fun _ out => SelectorLocatorLoadedScore out trial len
          (binaryLocatorFamilyNumerator m k Finset.univ mask assigned) ∧
        (∀ z, keep z → Outside trial len z → out z = μ z) ∧ scored out)) :
    let trialValue := binaryLocatorFamilyNumerator m k Finset.univ mask assigned
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site,powers,leftRank,rightRank,
      rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor,best,record] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len+selectorLocatorChooseStepTime len+85)
      (fun ret out =>
        ret = (if bestValue < trialValue then 1 else 0) ∧
        SelectorLocatorLoadedScore out best len (max bestValue trialValue) ∧
        out record = ((if bestValue < trialValue then leftRank else oldLeft : ℕ) : ℤ) ∧
        out (record+1) = ((if bestValue < trialValue then rightRank else oldRight : ℕ) : ℤ) ∧
        (∀ z, keep z → Outside trial len z → Outside record 2 z → Outside best len z → out z = μ z) ∧
        ∃ mid, scored mid ∧ SameOutside2 mid out record 2 best len) := by
  let value := binaryLocatorFamilyNumerator m k Finset.univ mask assigned
  have hA := hArgFit sourceA (by simp)
  have hB := hArgFit sourceB (by simp)
  have hColumns := hArgFit columns (by simp)
  have hm := hArgFit m (by simp)
  have hk := hArgFit k (by simp)
  have hSite := hArgFit site (by simp)
  have hPowers := hArgFit powers (by simp)
  have hLeft := hArgFit leftRank (by simp)
  have hRight := hArgFit rightRank (by simp)
  have hRows := hArgFit rows (by simp)
  have hCount := hArgFit ((m+k).choose m) (by simp)
  have hDesc := hArgFit desc (by simp)
  have hCtx := hArgFit ctx (by simp)
  have hPtr := hArgFit ptr (by simp)
  have hCursor := hArgFit cursor (by simp)
  clear hArgFit
  apply Meets.of_body he
  unfold selectorLocatorScoreAndChooseBody
  refine Ends.callToThen hScorer ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨hTrialScore,hKeep,hScored⟩
  have hBestScore' : SelectorLocatorLoadedScore mid best len bestValue := by
    obtain ⟨digits,hDigits,hValue⟩ := hBestScore
    exact ⟨digits,fun i hi =>
      ⟨(hDigits i hi).1,(hKeep _ (hBestKeep i hi) (Or.inl (by omega))).trans (hDigits i hi).2⟩,hValue⟩
  refine Ends.callTo
    (selectorLocatorChooseStep_meets (d := d+1) hChoose hCompare hCopy hDepth hSpace hSmall
      hRecord hBest hTrial hLeft hRight
      ((hKeep _ hRecordKeep.1 (Or.inl (by omega))).trans hOldLeft)
      ((hKeep _ hRecordKeep.2 (Or.inl (by omega))).trans hOldRight)
      hTrialScore hBestScore')
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hScore,hLeftRank,hRightRank,hFrame⟩
  exact ⟨hRet,hScore,hLeftRank,hRightRank,
    fun z hz ht hr hb => (hFrame z ⟨hr,hb⟩).trans (hKeep z hz ht),mid,hScored,hFrame⟩

open APSP.PriceCertificate Classical in
/-- The candidate-pair scorer can build each local catalog directly.
Its joint column search has the same density guarantee as the two-pass search. -/
theorem selectorLocatorPairSearch_catalogDensity (m k : ℕ) :
    let matrices := chooseBinaryLocatorMatrices m k Finset.univ (binaryColumnPairCandidates m k)
    let good := Finset.univ.filter (fun q : WalshBandBlock m k => binaryLocatorGood matrices q)
    (81/1024 : ℝ)*((m+k).choose m : ℕ) ≤ good.card := by
  intro matrices good
  have h := chooseBinaryLocatorMatrices_goodCount m k Finset.univ
    (binaryColumnPairCandidates m k) (mem_binaryColumnPairCandidates m k)
  have hQ : (81/1024 : ℚ)*((m+k).choose m : ℕ) ≤ good.card := by
    simpa only [good,matrices,binaryLocatorGood_iff,Finset.card_univ,
      Fintype.card_finset_len,Fintype.card_fin] using h
  have hR : (((81/1024 : ℚ)*((m+k).choose m : ℕ) : ℚ) : ℝ) ≤
      (((good.card : ℕ) : ℚ) : ℝ) := Rat.cast_le.mpr hQ
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hR

/-- The scan begins with candidate zero as incumbent and updates only on
a strict improvement. -/
def selectorLocatorScanWinner (score : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let best := selectorLocatorScanWinner score t
    if score best < score t then t else best

theorem selectorLocatorScanWinner_spec (score : ℕ → ℕ) (count : ℕ) (hCount : 0 < count) :
    let best := selectorLocatorScanWinner score count
    best < count ∧ ∀ i < count, score i ≤ score best ∧
      (score i = score best → best ≤ i) := by
  induction count with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp only [selectorLocatorScanWinner,lt_self_iff_false,ite_false]
      refine ⟨by omega,?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      simp [hi0]
    | succ t =>
      obtain ⟨hBest,hAll⟩ := ih (by omega)
      rw [selectorLocatorScanWinner]
      split
      · rename_i hWin
        refine ⟨by omega,?_⟩
        intro i hi
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
        · have hlt := (hAll i hi').1.trans_lt hWin
          exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩
        · exact ⟨le_rfl,fun _ => le_rfl⟩
      · rename_i hStay
        refine ⟨by omega,?_⟩
        intro i hi
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
        · exact hAll i hi'
        · exact ⟨Nat.le_of_not_gt hStay,fun _ => by omega⟩

/-- Run the score-and-update adapter once per candidate in its native order.
The adapter takes the shared addresses in ctx and the current candidate ordinal. -/
def selectorLocatorCandidateScanBody (pStep : ℕ) : Stmt :=
  .for 2 (v 0) (.call pStep [v 1,v 2] 3) ;;
  .set 0 (k 0)

theorem selectorLocatorCandidateScan_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pStep count ctx best len record fuel : ℕ}
    (score leftRank rightRank : ℕ → ℕ)
    (stable : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLocatorCandidateScanBody pStep))
    (hDepth : d < lim.depth)
    (hCount : (count : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (_hOne : 1 ≤ lim.word)
    (hStable : stable μ)
    (hBest : SelectorLocatorLoadedScore μ best len (score 0))
    (hLeft : μ record = (leftRank 0 : ℤ)) (hRight : μ (record+1) = (rightRank 0 : ℤ))
    (hStep : ∀ t < count, ∀ mem, stable mem →
      let old := selectorLocatorScanWinner score t
      SelectorLocatorLoadedScore mem best len (score old) →
      mem record = (leftRank old : ℤ) → mem (record+1) = (rightRank old : ℤ) →
      Meets lim P pStep (d+1) [ctx,t] mem fuel (fun _ out =>
        stable out ∧ SelectorLocatorLoadedScore out best len (max (score old) (score t)) ∧
        out record = ((if score old < score t then leftRank t else leftRank old : ℕ) : ℤ) ∧
        out (record+1) = ((if score old < score t then rightRank t else rightRank old : ℕ) : ℤ))) :
    Meets lim P entry d [count,ctx] μ (count*(fuel+40)+25) (fun ret out =>
      let winner := selectorLocatorScanWinner score count
      ret = 0 ∧ stable out ∧ SelectorLocatorLoadedScore out best len (score winner) ∧
        out record = (leftRank winner : ℤ) ∧ out (record+1) = (rightRank winner : ℤ)) := by
  let Inv (t : ℕ) (mem : ℕ → ℤ) :=
    let winner := selectorLocatorScanWinner score t
    stable mem ∧ SelectorLocatorLoadedScore mem best len (score winner) ∧
      mem record = (leftRank winner : ℤ) ∧ mem (record+1) = (rightRank winner : ℤ)
  apply Meets.of_body he
  unfold selectorLocatorCandidateScanBody
  refine Ends.next (count*(fuel+40)+15) (Ends.forScratch [3] Inv count (fuel+30)
    ⟨hStable,hBest,hLeft,hRight⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro t loc mem ht hInv
    have hRun := hStep t ht mem hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2
    light_call hRun with aux out h
    change Inv (t+1) out
    dsimp only [Inv,selectorLocatorScanWinner]
    by_cases hWin : score (selectorLocatorScanWinner score t) < score t
    · simpa only [hWin,ite_true,max_eq_right hWin.le] using h
    · simpa only [hWin,ite_false,max_eq_left (Nat.le_of_not_gt hWin)] using h
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open APSP.PriceCertificate in
theorem selectorLocatorScanWinner_eq_bestColumn (score : ℕ → ℕ)
    (count : ℕ) (hCount : 0 < count) :
    selectorLocatorScanWinner score count = bestColumn (List.range count) 0 score := by
  let best := selectorLocatorScanWinner score count
  let entries := (List.range count).map (fun i => (i,score i))
  obtain ⟨hb,hSpec⟩ := selectorLocatorScanWinner_spec score count hCount
  letI : BEq (ℕ × ℕ) := instBEqOfDecidableEq
  have hIdx (i : ℕ) (hi : i < count) : entries.idxOf (i,score i) = i := by
    have hNoDup : entries.Nodup :=
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    have hi' : i < entries.length := by simpa [entries] using hi
    have hGet : entries[i] = (i,score i) := by simp [entries]
    rw [← hGet]
    exact hNoDup.idxOf_getElem i hi'
  have hArg : entries.argmax Prod.snd = some (best,score best) := by
    apply List.argmax_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨best,List.mem_range.mpr hb,rfl⟩,?_,?_⟩
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact (hSpec i (List.mem_range.mp hi)).1
    · intro v hv hScore
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      have hi' := List.mem_range.mp hi
      rw [hIdx best hb,hIdx i hi']
      exact (hSpec i hi').2 (Nat.le_antisymm (hSpec i hi').1 hScore)
  unfold bestColumn
  change best = ((entries.argmax Prod.snd).map Prod.fst).getD 0
  rw [hArg]
  rfl

end APSPResearch

end

/-! ### merged from `SelectorLocatorRankSweepRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Visit each right rank for one left rank. ABI [left rank, right count, context]. -/
def selectorLocatorRightSweepBody (pVisit : ℕ) : Stmt :=
  .for 3 (v 1) (.call pVisit [v 0,v 3,v 2] 4) ;;
  .set 0 (k 0)

def selectorLocatorRightSweepTime (rightCount stepFuel : ℕ) :=
  rightCount*(stepFuel+45)+25

theorem selectorLocatorRightSweep_meets
    {lim : Limits} {P : Program} {d entry pVisit left count ctx stepFuel : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLocatorRightSweepBody pVisit))
    (hDepth : d < lim.depth) (_hLeft : (left : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInit : inv 0 μ)
    (hStep : ∀ j < count, ∀ mem, inv j mem →
      Meets lim P pVisit (d+1) [left,j,ctx] mem stepFuel (fun _ out => inv (j+1) out)) :
    Meets lim P entry d [left,count,ctx] μ (selectorLocatorRightSweepTime count stepFuel)
      (fun ret out => ret = 0 ∧ inv count out) := by
  apply Meets.of_body he
  unfold selectorLocatorRightSweepBody selectorLocatorRightSweepTime
  refine Ends.next (count*(stepFuel+45)+12)
    (Ends.forScratch [4] inv count (stepFuel+35) hInit ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    exact Ends.callTo (hStep j hj mem h) (fun _ _ hp => hp) (by light_side) hDepth (by light_time)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Visit all rank pairs in ascending lexicographic order.
ABI [left count, right count, context]. -/
def selectorLocatorRankSweepBody (pRight : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRight [v 3,v 1,v 2] 4) ;;
  .set 0 (k 0)

def selectorLocatorRankSweepTime (leftCount rightCount stepFuel : ℕ) :=
  leftCount*(selectorLocatorRightSweepTime rightCount stepFuel+45)+25

theorem selectorLocatorRankSweep_meets
    {lim : Limits} {P : Program} {d entry pRight pVisit leftCount rightCount ctx stepFuel : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLocatorRankSweepBody pRight))
    (hRight : P[pRight]? = some (selectorLocatorRightSweepBody pVisit))
    (hDepth : d+1 < lim.depth) (hLeftCount : (leftCount : ℤ) ≤ lim.word)
    (hRightCount : (rightCount : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInit : inv 0 0 μ)
    (hAdvance : ∀ i < leftCount, ∀ mem, inv i rightCount mem → inv (i+1) 0 mem)
    (hStep : ∀ i < leftCount, ∀ j < rightCount, ∀ mem, inv i j mem →
      Meets lim P pVisit (d+2) [i,j,ctx] mem stepFuel (fun _ out => inv i (j+1) out)) :
    Meets lim P entry d [leftCount,rightCount,ctx] μ (selectorLocatorRankSweepTime leftCount rightCount stepFuel)
      (fun ret out => ret = 0 ∧ inv leftCount 0 out) := by
  apply Meets.of_body he
  unfold selectorLocatorRankSweepBody selectorLocatorRankSweepTime
  refine Ends.next (leftCount*(selectorLocatorRightSweepTime rightCount stepFuel+45)+12)
    (Ends.forScratch [4] (fun i => inv i 0) leftCount
      (selectorLocatorRightSweepTime rightCount stepFuel+35) hInit ?_ ?_ ?_ (by simp) (by simp) hLeftCount ?_) ?_
  · intro i loc mem hi h
    refine Ends.callTo
      (selectorLocatorRightSweep_meets (d := d+1) (inv i) hRight hDepth
        (by omega) hRightCount hCtx hOne h (hStep i hi))
      (fun _ out hp => hAdvance i hi out hp.2) (by light_side) (by omega) (by light_time)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Is a rank pair strictly before the sweep cursor? -/
def SelectorLocatorSeenRank (i j a b : ℕ) : Prop := a < i ∨ (a = i ∧ b < j)

/-- Maximum score so far, with ranks bounded by the domain. The proof
tracks the first occurrence among equal maxima. -/
def SelectorLocatorIncumbent (score : ℕ → ℕ → ℕ) (leftCount rightCount i j a b : ℕ) : Prop :=
  a < leftCount ∧ b < rightCount ∧
  (a = 0 ∧ b = 0 ∨ SelectorLocatorSeenRank i j a b) ∧
  ∀ l < leftCount, ∀ r < rightCount, SelectorLocatorSeenRank i j l r →
    score l r ≤ score a b ∧ (score l r = score a b → ¬ SelectorLocatorSeenRank a b l r)

theorem selectorLocatorIncumbent_init (score : ℕ → ℕ → ℕ) {leftCount rightCount : ℕ}
    (hL : 0 < leftCount) (hR : 0 < rightCount) :
    SelectorLocatorIncumbent score leftCount rightCount 0 0 0 0 := by
  simp [SelectorLocatorIncumbent,SelectorLocatorSeenRank,hL,hR]

theorem selectorLocatorIncumbent_advance {score : ℕ → ℕ → ℕ} {L R i a b : ℕ}
    (h : SelectorLocatorIncumbent score L R i R a b) :
    SelectorLocatorIncumbent score L R (i+1) 0 a b := by
  obtain ⟨ha,hb,hs,hm⟩ := h
  refine ⟨ha,hb,?_,?_⟩
  · rcases hs with hStart | hSeen
    · exact Or.inl hStart
    · exact Or.inr (by unfold SelectorLocatorSeenRank at *; omega)
  · intro l hl r hr hSeen
    exact hm l hl r hr (by unfold SelectorLocatorSeenRank at *; omega)

theorem selectorLocatorIncumbent_step {score : ℕ → ℕ → ℕ} {L R i j a b : ℕ}
    (hi : i < L) (hj : j < R)
    (h : SelectorLocatorIncumbent score L R i j a b) :
    let win := score a b < score i j
    SelectorLocatorIncumbent score L R i (j+1) (if win then i else a) (if win then j else b) := by
  obtain ⟨ha,hb,hs,hm⟩ := h
  have splitSeen (l r : ℕ) (hseen : SelectorLocatorSeenRank i (j+1) l r) :
      SelectorLocatorSeenRank i j l r ∨ (l = i ∧ r = j) := by
    unfold SelectorLocatorSeenRank at *
    omega
  by_cases hWin : score a b < score i j
  · simp only [if_pos hWin]
    refine ⟨hi,hj,Or.inr (by unfold SelectorLocatorSeenRank; omega),?_⟩
    intro l hl r hr hSeen
    rcases splitSeen l r hSeen with hOld | ⟨rfl,rfl⟩
    · have hLt := (hm l hl r hr hOld).1.trans_lt hWin
      exact ⟨hLt.le,fun hEq => (hLt.ne hEq).elim⟩
    · exact ⟨le_rfl,fun _ => by unfold SelectorLocatorSeenRank; omega⟩
  · simp only [if_neg hWin]
    refine ⟨ha,hb,?_,?_⟩
    · rcases hs with hStart | hSeen
      · exact Or.inl hStart
      · exact Or.inr (by unfold SelectorLocatorSeenRank at *; omega)
    · intro l hl r hr hSeen
      rcases splitSeen l r hSeen with hOld | ⟨rfl,rfl⟩
      · exact hm l hl r hr hOld
      · refine ⟨Nat.le_of_not_gt hWin,fun _ => ?_⟩
        unfold SelectorLocatorSeenRank at *
        omega

/-- The loaded incumbent circuit invariant at one cursor. -/
def SelectorLocatorRankSweepState (score : ℕ → ℕ → ℕ)
    (inv : (ℕ → ℤ) → Prop) (L R record best len i j : ℕ) (mem : ℕ → ℤ) : Prop :=
  inv mem ∧ ∃ a b, SelectorLocatorIncumbent score L R i j a b ∧
    mem record = (a : ℤ) ∧ mem (record+1) = (b : ℤ) ∧
    SelectorLocatorLoadedScore mem best len (score a b)

theorem selectorLocatorRankSweepChoice_meets
    {lim : Limits} {P : Program} {d entry pRight pVisit L R ctx stepFuel record best len : ℕ}
    {μ : ℕ → ℤ}
    (score : ℕ → ℕ → ℕ) (inv : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLocatorRankSweepBody pRight))
    (hRight : P[pRight]? = some (selectorLocatorRightSweepBody pVisit))
    (hDepth : d+1 < lim.depth) (hL : (L : ℤ) ≤ lim.word)
    (hR : (R : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLPos : 0 < L) (hRPos : 0 < R) (hInit : inv μ)
    (hBestInit : SelectorLocatorLoadedScore μ best len (score 0 0))
    (hLeftInit : μ record = 0) (hRightInit : μ (record+1) = 0)
    (hVisit : ∀ i < L, ∀ j < R, ∀ a < L, ∀ b < R, ∀ mem, inv mem →
      mem record = (a : ℤ) → mem (record+1) = (b : ℤ) →
      SelectorLocatorLoadedScore mem best len (score a b) →
      Meets lim P pVisit (d+2) [i,j,ctx] mem stepFuel
        (fun _ out => inv out ∧
          out record = ((if score a b < score i j then i else a : ℕ) : ℤ) ∧
          out (record+1) = ((if score a b < score i j then j else b : ℕ) : ℤ) ∧
          SelectorLocatorLoadedScore out best len (max (score a b) (score i j)))) :
    Meets lim P entry d [L,R,ctx] μ (selectorLocatorRankSweepTime L R stepFuel)
      (fun ret out => ret = 0 ∧ inv out ∧ ∃ a b, a < L ∧ b < R ∧
        out record = (a : ℤ) ∧ out (record+1) = (b : ℤ) ∧
        SelectorLocatorLoadedScore out best len (score a b) ∧
        ∀ i < L, ∀ j < R, score i j ≤ score a b ∧
          (score i j = score a b → ¬ SelectorLocatorSeenRank a b i j)) := by
  refine (selectorLocatorRankSweep_meets (SelectorLocatorRankSweepState score inv L R record best len)
    he hRight hDepth hL hR hCtx hOne ?_ ?_ ?_).mono le_rfl ?_
  · exact ⟨hInit,0,0,selectorLocatorIncumbent_init score hLPos hRPos,hLeftInit,hRightInit,hBestInit⟩
  · rintro i hi mem ⟨hI,a,b,hMax,hA,hB,hValue⟩
    exact ⟨hI,a,b,selectorLocatorIncumbent_advance hMax,hA,hB,hValue⟩
  · rintro i hi j hj mem ⟨hI,a,b,hMax,hA,hB,hValue⟩
    refine (hVisit i hi j hj a hMax.1 b hMax.2.1 mem hI hA hB hValue).mono le_rfl ?_
    rintro ret out ⟨hPost,hRow,hCol,hLoad⟩
    have hNext := selectorLocatorIncumbent_step hi hj hMax
    by_cases hw : score a b < score i j
    · exact ⟨hPost,i,j,by simpa [hw] using hNext,by simpa [hw] using hRow,
        by simpa [hw] using hCol,by simpa [max_eq_right hw.le] using hLoad⟩
    · exact ⟨hPost,a,b,by simpa [hw] using hNext,by simpa [hw] using hRow,
        by simpa [hw] using hCol,by simpa [max_eq_left (Nat.le_of_not_gt hw)] using hLoad⟩
  · rintro ret out ⟨hr,hI,a,b,hMax,hA,hB,hValue⟩
    exact ⟨hr,hI,a,b,hMax.1,hMax.2.1,hA,hB,hValue,fun i hi j hj =>
      hMax.2.2.2 i hi j hj (Or.inl hi)⟩

end APSPResearch

end

/-! ### merged from `SelectorLocatorFamilyTermRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load only the shared configuration fields. The family loop supplies
the current restriction and exact two-word destination directly. -/
def selectorLocatorFamilyTermBody (pScore : ℕ) : Stmt :=
  let field (i : ℕ) := M (v 2 +' Light.k i)
  .call pScore [field 0,field 1,field 2,field 3,field 4,v 1,field 5,field 6,field 7,field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15,v 0] 0

def selectorLocatorFamilyTermTime (scoreFuel : ℕ) := scoreFuel+115

set_option maxHeartbeats 4000000 in
theorem selectorLocatorFamilyTerm_meets
    {lim : Limits} {P : Program}
    {d entry pScore sparse desc ctx scoreFuel left m right k scratch directory triangle radix budget sourceA sourceB sitesA sitesB columns flags rounds : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLocatorFamilyTermBody pScore))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRoom : ctx+16 ≤ lim.space) (_hSmall : 15 ≤ lim.word)
    (_hSparse : (sparse : ℤ) ≤ lim.word) (_hDesc : (desc : ℤ) ≤ lim.word)
    (hContext : ∀ i < 16, μ (ctx+i) = ([left,m,right,k,scratch,directory,triangle,radix,budget,sourceA,sourceB,sitesA,sitesB,columns,flags,rounds] : List ℤ)[i]!)
    (hRun : Meets lim P pScore (d+1) [left,m,right,k,scratch,desc,directory,triangle,radix,budget,sourceA,sourceB,sitesA,sitesB,columns,flags,rounds,sparse] μ scoreFuel Q) :
    Meets lim P entry d [sparse,desc,ctx] μ (selectorLocatorFamilyTermTime scoreFuel) Q := by
  let st : State := ⟨frame [sparse,desc,ctx],μ⟩
  let field (i : ℕ) := M (v 2 +' Light.k i)
  have hSafe (i : ℕ) (hi : i < 16) : (field i).Safe lim st := by
    simp [st,field,Limits.Addr,abs_le]
    omega
  have hValue (i : ℕ) (hi : i < 16) : (field i).val st =
      ([left,m,right,k,scratch,directory,triangle,radix,budget,sourceA,sourceB,sitesA,sitesB,columns,flags,rounds] : List ℤ)[i]! := by
    have hAddr : ((ctx : ℤ)+i).toNat = ctx+i := by omega
    simpa [st,field,hAddr] using hContext i hi
  clear hContext
  apply Meets.of_body he
  unfold selectorLocatorFamilyTermBody selectorLocatorFamilyTermTime
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth (by light_time)
  change (∀ e ∈ [field 0,field 1,field 2,field 3,field 4,v 1,field 5,field 6,field 7,
    field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15,v 0], e.Safe lim st) ∧
    List.map (fun e => e.val st) [field 0,field 1,field 2,field 3,field 4,v 1,field 5,field 6,field 7,
      field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15,v 0] = _
  constructor
  · intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hSafe _ (by decide) | light_side [st]
  · simp only [List.map_cons,List.map_nil]
    rw [hValue 0 (by decide)]
    rw [hValue 1 (by decide)]
    rw [hValue 2 (by decide)]
    rw [hValue 3 (by decide)]
    rw [hValue 4 (by decide)]
    rw [hValue 5 (by decide)]
    rw [hValue 6 (by decide)]
    rw [hValue 7 (by decide)]
    rw [hValue 8 (by decide)]
    rw [hValue 9 (by decide)]
    rw [hValue 10 (by decide)]
    rw [hValue 11 (by decide)]
    rw [hValue 12 (by decide)]
    rw [hValue 13 (by decide)]
    rw [hValue 14 (by decide)]
    rw [hValue 15 (by decide)]
    rfl

theorem selectorLocatorFamilyTerm_preserves_meets
    {lim : Limits} {P : Program}
    {d entry pScore sparse desc ctx scoreFuel left m right k scratch directory triangle radix budget sourceA sourceB sitesA sitesB columns flags rounds ptr shift base j : ℕ}
    {μ initial : ℕ → ℤ}
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLocatorFamilyTermBody pScore))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRoom : ctx+16 ≤ lim.space) (hSmall : 15 ≤ lim.word)
    (hSparse : (sparse : ℤ) ≤ lim.word) (hDesc : (desc : ℤ) ≤ lim.word)
    (hContext : ∀ i < 16, μ (ctx+i) = ([left,m,right,k,scratch,directory,triangle,radix,budget,sourceA,sourceB,sitesA,sitesB,columns,flags,rounds] : List ℤ)[i]!)
    (hIndex : desc = base+2*j)
    (hTables : base+2*j ≤ flags ∧ base+2*j ≤ sitesA ∧ base+2*j ≤ left)
    (hKeep : ∀ z, keep z → μ z = initial z)
    (hSafe : ∀ z, keep z → Outside desc 2 z ∧ Outside flags (m+k) z ∧
      Outside sitesA (sitesB+rounds-sitesA) z ∧ Outside left (scratch+max m k-left) z)
    (hRun : Meets lim P pScore (d+1) [left,m,right,k,scratch,desc,directory,triangle,radix,budget,
      sourceA,sourceB,sitesA,sitesB,columns,flags,rounds,sparse] μ scoreFuel
      (fun ret out => ret = 0 ∧ out desc = (ptr : ℤ) ∧ out (desc+1) = (shift : ℤ) ∧
        ∀ z, Outside desc 2 z → Outside flags (m+k) z → Outside sitesA (sitesB+rounds-sitesA) z →
          Outside left (scratch+max m k-left) z → out z = μ z)) :
    Meets lim P entry d [sparse,desc,ctx] μ (selectorLocatorFamilyTermTime scoreFuel)
      (fun _ out => (∀ z, keep z → out z = initial z) ∧
        out (base+2*j) = (ptr : ℤ) ∧ out (base+2*j+1) = (shift : ℤ) ∧
        ∀ i < j, out (base+2*i) = μ (base+2*i) ∧ out (base+2*i+1) = μ (base+2*i+1)) := by
  refine (selectorLocatorFamilyTerm_meets he hDepth hSpace hRoom hSmall hSparse hDesc
    hContext hRun).mono le_rfl ?_
  rintro ret out ⟨_,hPtr,hShift,hFrame⟩
  refine ⟨?_,hIndex ▸ hPtr,?_ ,?_⟩
  · intro z hz
    obtain ⟨hD,hF,hS,hL⟩ := hSafe z hz
    exact (hFrame z hD hF hS hL).trans (hKeep z hz)
  · simpa [hIndex] using hShift
  · intro i hi
    exact ⟨hFrame _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      hFrame _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))⟩

end APSPResearch

end

-- ported by pkg/scripts/port.py

import Submission.M39
import Submission.M4
import Submission.M40
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M63
import Submission.M64
import Submission.M67
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M76
import Submission.M77
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightPhysicalRegionalCoverBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate
open scoped Matrix

/-- Once the binary solve has decoded a candidate, the native regional
counter tests precisely the predicate used by the greedy cover scan. -/
theorem oracleLightPhysicalRegionalAccept_iff_count {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift x : Fin M → ZMod 2)
    (hDecode : decodeBinaryAddress (binaryLocatorIndex M k Q) Γ 0 (address+shift) = some x) :
    let word : Fin (M+k) → Fin 2 := fun i =>
      if Sum.elim x (0 : Fin k → ZMod 2) ((binaryLocatorIndex M k Q).symm i) ≠ 0
      then 1 else 0
    walshRegionalTranslationGood Γ Q regions sites cap address shift = true ↔
      ∀ r ∈ regions, walshRegionalCount
        (fun j => if hj : j < M+k then (word ⟨j,hj⟩).val else 0)
        (fun j => if hj : j < M+k then decide (⟨j,hj⟩ ∈ sites r) else false) 1 (M+k) ≤ cap r := by
  intro word
  unfold walshRegionalTranslationGood
  dsimp only
  rw [hDecode]
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
  have hCount (r : Region) :
      walshRegionalCount
        (fun j => if hj : j < M+k then (word ⟨j,hj⟩).val else 0)
        (fun j => if hj : j < M+k then decide (⟨j,hj⟩ ∈ sites r) else false) 1 (M+k) =
      ((sites r).filter (fun i =>
        Sum.elim x (0 : Fin k → ZMod 2) ((binaryLocatorIndex M k Q).symm i) ≠ 0)).card := by
    have hc := walshRegionalCount_eq_card word (1 : Fin 2) (sites r)
    change walshRegionalCount _ _ 1 _ = _ at hc
    rw [hc]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [word]
    split <;> simp_all
  simp only [hCount]

open Light in
/-- Reuse the verified cap loop to decide one candidate across the loaded
regions. The decoded support occupies the normal column, and the zero
opposite column makes the second cap vacuous. -/
theorem oracleLightPhysicalRegionalCandidate_meets
    {M k count d entry pCap pCount nPtr oPtr rows : ℕ} {lim : Limits} {P : Program}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (address shift x : Fin M → ZMod 2)
    (hDecode : decodeBinaryAddress (binaryLocatorIndex M k Q) Γ 0 (address+shift) = some x)
    (he : P[entry]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d+1 < lim.depth) (hNRoom : nPtr+(M+k) ≤ lim.space)
    (hORoom : oPtr+(M+k) ≤ lim.space) (hRows : rows+3*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hNormal : ∀ j : Fin (M+k), μ (nPtr+j.val) =
      if Sum.elim x (0 : Fin k → ZMod 2) ((binaryLocatorIndex M k Q).symm j) ≠ 0
      then 3 else 0)
    (hOpposite : ∀ j : Fin (M+k), μ (oPtr+j.val) = 0)
    (hMasks : ∀ r < count, mask r+(M+k) ≤ lim.space)
    (hMaskData : ∀ r < count, ∀ j : Fin (M+k),
      μ (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+3*r) [mask r,cap r,0])
    (hCapWord : ∀ r < count, (cap r : ℤ) ≤ lim.word) :
    Meets lim P entry d [nPtr,oPtr,count,M+k,rows] μ (selectorLowRegionalCapsTime count (M+k))
      (fun ret out => ret = (if walshRegionalTranslationGood Γ Q (Finset.range count)
        sites cap address shift then 1 else 0) ∧ out = μ) := by
  let active (j : Fin (M+k)) :=
    Sum.elim x (0 : Fin k → ZMod 2) ((binaryLocatorIndex M k Q).symm j) ≠ 0
  let normal (j : Fin (M+k)) : Fin 4 := if active j then 3 else 0
  let opposite : Fin (M+k) → Fin 3 := fun _ => 0
  have hN (j : Fin (M+k)) : μ (nPtr+j.val) = (normal j).val := by
    rw [hNormal]
    change (if active j then (3 : ℤ) else 0) = _
    dsimp only [normal]
    split <;> decide
  have hO (j : Fin (M+k)) : μ (oPtr+j.val) = (opposite j).val := hOpposite j
  have hNormalSet (r : ℕ) :
      alignedNormalRare normal ∩ sites r = (sites r).filter active := by
    ext j
    simp only [alignedNormalRare, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [normal]
    by_cases hj : active j <;> simp [hj]
  have hOppositeSet : alignedOppositeRare opposite = ∅ := by
    ext j
    simp [alignedOppositeRare,opposite]
  have hTest : (∀ r < count, selectorLowRegionalCapPass normal opposite (sites r) (cap r) 0) ↔
      walshRegionalTranslationGood Γ Q (Finset.range count) sites cap address shift = true := by
    unfold walshRegionalTranslationGood
    dsimp only
    rw [hDecode]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, Finset.mem_range,
      selectorLowRegionalCapPass, hNormalSet, hOppositeSet, Finset.empty_inter,
      Finset.card_empty, le_refl, and_true, active]
  exact (selectorLowRegionalCaps_meets normal opposite sites mask cap (fun _ => 0)
    he hCap hCount hDepth hNRoom hORoom hRows hSpace hFour hN hO hMasks hMaskData hRecords
    hCapWord (fun _ _ => by omega)).mono le_rfl (fun _ _ h =>
      ⟨by simpa only [hTest] using h.1,h.2⟩)

open Light in
/-- Once compiled per catalog block, an acceptance table lets the
planner test all requested shifts using the verifier's packed XOR loop. -/
def oracleLightPhysicalRegionalTableTestBody (pXor : ℕ) : Stmt :=
  .call pXor [v 0,v 1,M (v 2 +' k 1),M (v 2)] 3 ;;
  .set 0 (M (M (v 2 +' k 2) +' v 3))

open Light in
theorem oracleLightPhysicalRegionalTableTest_meets
    {lim : Limits} {P : Program} {d entry pXor M k powers table ctx : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space) (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ))
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex M word).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx] μ
      (80*M+75) (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift) ∧
        out = μ) := by
  apply Meets.of_body he
  let w := (walshMiddleShift shift).symm word
  let r := (walshWordIndex M w).val
  let hit := walshLocatorBitWord
    (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift)
  have hPz : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by
    rw [show ((ctx : ℤ)+1).toNat = ctx+1 by omega,hP]
  have hTz : μ ((ctx : ℤ)+2).toNat = (table : ℤ) := by
    rw [show ((ctx : ℤ)+2).toNat = ctx+2 by omega,hT]
  have hShift : walshVectorEquiv M w = walshVectorEquiv M word+shift := by
    have hh := walshMiddleShift_address shift w
    change walshVectorEquiv M w + shift = walshVectorEquiv M ((walshMiddleShift shift) w) at hh
    dsimp only [w] at hh
    rw [Equiv.apply_symm_apply] at hh
    have hss : shift+shift = 0 := by
      funext i
      change shift i + shift i = 0
      generalize shift i = a
      fin_cases a <;> decide
    rw [← hh, add_assoc,hss,add_zero]
  have hCell : μ (table+r) = hit := by
    dsimp only [r,hit]
    rw [hTable]
    simp only [walshRegionalTranslationGood,hShift,add_zero]
  have hCellZ : μ ((table : ℤ)+(r : ℤ)).toNat = hit := by
    rw [show ((table : ℤ)+(r : ℤ)).toNat = table+r by omega,hCell]
  have hRank : r < 2^M := (walshWordIndex M w).isLt
  have hMz : (M : ℤ) ≤ lim.word := by omega
  have hHit : 0 ≤ hit ∧ hit ≤ lim.word := by
    unfold hit walshLocatorBitWord
    split <;> omega
  have hX := walshMiddleInverseShift_meets (d := d+1) word shift hx hPowers hPowersRegion
    hSpace (by omega) hPow
  change Meets lim P pXor (d+1) _ μ _ (fun ret out => ret = (r : ℤ) ∧ out = μ) at hX
  unfold oracleLightPhysicalRegionalTableTestBody
  light_call hX using hM,hP,hPz with ret mem hPost
  obtain ⟨hr,hmem⟩ := hPost
  subst mem ret
  exact Ends.setTo hit ⟨by simp [setLocal,hit],rfl⟩
    (by light_side [hT,hTz,hCell,hCellZ]) (by light_time)

open Light in
/-- Route a request to the first accepting shift using a loaded regional
table and the existing native translation scan. -/
theorem oracleLightPhysicalRegionalFind_meets
    {lim : Limits} {P : Program} {d entry pTest pXor M k powers table ctx shiftTable : ℕ}
    {μ : ℕ → ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (word : Fin M → Bool) (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+1 < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space) (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ))
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hShiftRoom : shiftTable+shifts.length ≤ lim.space)
    (hShifts : ∀ i : Fin shifts.length, μ (shiftTable+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [shifts.length,shiftTable,(walshWordIndex M word).val,ctx] μ
      (walshFindTranslationTime shifts.length (80*M+75))
      (fun ret out => ret = (shifts.findIdx
        (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word)) : ℤ) ∧ out = μ) := by
  let rank (shift : Fin M → ZMod 2) := (walshWordIndex M (fun j => walshBitEquiv.symm (shift j))).val
  refine walshFindTranslation_meets shifts rank _ he (by omega) hShifts ?_ hShiftRoom
    hSpace ?_ (by omega) (by omega) ?_
  · intro i
    have hr : rank (shifts.get i) < 2^M := (walshWordIndex M _).isLt
    omega
  · have hr := (walshWordIndex M word).isLt
    omega
  · intro i
    exact oracleLightPhysicalRegionalTableTest_meets Γ Q regions sites cap word (shifts.get i)
      ht hx hDepth hPowers hPowersRegion hTableRegion hCtx hM hP hT hTable hSpace hThree hPow

open Light in
/-- Use the native rank-ordered table writer to materialize regional
acceptance bits. The evaluator receives the unshifted rank in register 2
and its context in register 3. -/
theorem oracleLightPhysicalRegionalAcceptTable_meets
    {lim : Limits} {P : Program} {d entry pEval M k dst ctx fuel scratch : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (he : P[entry]? = some (walshTranslationTableBody pEval))
    (hDepth : d < lim.depth) (hRoom : dst+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hApart : Apart dst (2^M) scratch M)
    (hEval : ∀ w : Fin M → Bool, ∀ mem, (∀ j, Outside dst (2^M) j → Outside scratch M j → mem j = μ j) →
      Meets lim P pEval (d+1) [1,0,(walshWordIndex M w).val,ctx] mem fuel
        (fun ret out => ret = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0) ∧
          SameOutside mem out scratch M)) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),1,0,ctx] μ ((2^M)*(fuel+35)+25)
      (fun _ out =>
        (∀ w : Fin M → Bool, out (dst+(walshWordIndex M w).val) = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0)) ∧
        ∀ j, Outside dst (2^M) j → Outside scratch M j → out j = μ j) := by
  let accept (w : Fin M → Bool) :=
    walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0
  let wAt (i : ℕ) : Fin M → Bool :=
    if h : i < 2^M then (walshWordIndex M).symm ⟨i,h⟩ else fun _ => false
  let ordinal (i : ℕ) : ℕ := if accept (wAt i) then 1 else 0
  have hOrd (i : ℕ) : ordinal i ≤ 1 := by
    unfold ordinal
    split <;> omega
  have hWord (i : ℕ) : (ordinal i : ℤ) = walshLocatorBitWord (accept (wAt i)) := by
    unfold ordinal walshLocatorBitWord
    split <;> rfl
  have hRank (i : ℕ) (hi : i < 2^M) : (walshWordIndex M (wAt i)).val = i := by
    simp [wAt,hi]
  have hUnrank (w : Fin M → Bool) : wAt (walshWordIndex M w).val = w := by
    simp [wAt,(walshWordIndex M w).isLt]
  apply Meets.of_body he
  unfold walshTranslationTableBody
  let v' : ℕ → ℤ := fun j => ordinal j
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (dst+j) = v' j) ∧
    ∀ j, Outside dst (2^M) j → Outside scratch M j → mem j = μ j
  have hCount : (((2^M : ℕ) : ℤ)) ≤ lim.word := by omega
  refine Ends.next ((2^M)*(fuel+35)+15) (Ends.forScratch [6] inv (2^M) (fuel+25)
    ⟨by omega,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hm
    have hCall := hEval (wAt i) mem hm.2
    rw [hRank i hi] at hCall
    have hFit : (ordinal i : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hOrd i)).trans hOne
    have hCall' := hCall.mono le_rfl fun ret out h =>
      show ret = v' i ∧ SameOutside mem out scratch M from ⟨h.1.trans (hWord i).symm,h.2⟩
    light_call hCall' using v' with ret out hPost
    obtain ⟨hRet,hKeep⟩ := hPost
    subst ret
    light_store (dst+i) (v' i) using v'
    refine ⟨?_,?_⟩
    · intro j hj
      change Function.update out (dst+i) (v' i) (dst+j) = v' j
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · rw [Function.update_of_ne (by omega),hKeep _ ?_,hm.1 _ hlt]
        unfold Apart at hApart
        unfold Outside
        omega
      · exact Function.update_self ..
    · intro j hj hs
      change Function.update out (dst+i) (v' i) j = μ j
      rw [Function.update_of_ne (by unfold Outside at hj; omega),hKeep _ hs,hm.2 _ hj hs]
  · intro loc mem hm
    exact Ends.setTo 0 ⟨fun w => by
      change mem (dst+(walshWordIndex M w).val) = _
      rw [hm.1 _ (walshWordIndex M w).isLt]
      dsimp only [v']
      rw [hWord,hUnrank],hm.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

/-- It suffices to pull each mask back to the decoder's retained
coordinates. This avoids scattering the decoded bits into physical order. -/
theorem oracleLightPhysicalRegionalAccept_retained {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (address shift : Fin M → ZMod 2) :
    let decoded := B *ᵥ (address+shift)
    let e := binaryLocatorIndex M k Q
    walshRegionalTranslationGood Γ Q regions sites cap address shift = true ↔
      ∀ r ∈ regions, (Finset.univ.filter fun j : Fin M =>
        e (.inl j) ∈ sites r ∧ decoded j ≠ 0).card ≤ cap r := by
  intro decoded e
  have hd := decodeBinaryAddress_correct e Γ hGood 0 decoded
  rw [binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero] at hd
  change decodeBinaryAddress e Γ 0 ((walshInnerRestriction Γ Q) *ᵥ decoded) = some decoded at hd
  have hD : decodeBinaryAddress e Γ 0 (address+shift) = some decoded := hInverse (address+shift) ▸ hd
  unfold walshRegionalTranslationGood
  dsimp only
  rw [hD]
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
  have hCard (r : Region) :
      ((sites r).filter (fun i => Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card =
      (Finset.univ.filter fun j : Fin M => e (.inl j) ∈ sites r ∧ decoded j ≠ 0).card := by
    let f : Fin M ↪ Fin (M+k) :=
      ⟨fun j => e (.inl j), fun _ _ h => Sum.inl.inj (e.injective h)⟩
    have hSet : (sites r).filter
        (fun i => Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0) =
        (Finset.univ.filter fun j : Fin M => e (.inl j) ∈ sites r ∧ decoded j ≠ 0).map f := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Sum.elim_inl]
        constructor
        · intro h
          exact ⟨j,h,rfl⟩
        · rintro ⟨l,hl,he⟩
          have hlj : l = j := f.injective he
          simpa [hlj] using hl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false, and_false]
        refine ⟨False.elim,?_⟩
        rintro ⟨l,_,hl⟩
        change e (.inl l) = e (.inr j) at hl
        have hBad : (Sum.inl l : Fin M ⊕ Fin k) = Sum.inr j := e.injective hl
        cases hBad
    rw [hSet,Finset.card_map]
  change (∀ r ∈ regions, ((sites r).filter (fun i =>
    Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r) ↔ _
  simp only [hCard]

open Light in
/-- Gather one physical region bitmap through the catalog's retained
indices. The resulting bitmap has the same layout as the inverse decoder. -/
theorem oracleLightPhysicalRegionalMask_meets
    {M k d entry requests src dst : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : Finset (Fin (M+k)))
    (he : P[entry]? = some walshGatherBody) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRequests : requests+M ≤ lim.space) (hSrc : src+(M+k) ≤ lim.space)
    (hDst : dst+M ≤ lim.space)
    (hApartRequests : Apart requests M dst M) (hApartSrc : Apart src (M+k) dst M)
    (hIndices : ∀ j : Fin M, μ (requests+j.val) =
      ((binaryLocatorIndex M k Q) (.inl j)).val)
    (hSites : ∀ i : Fin (M+k), μ (src+i.val) = walshLocatorBitWord (decide (i ∈ sites)))
    (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [requests,M,src,dst] μ (walshGatherTime M) (fun ret out =>
      ret = (M : ℤ) ∧
      (∀ j : Fin M, out (dst+j.val) =
        walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites))) ∧
      SameOutside μ out dst M) := by
  let e := binaryLocatorIndex M k Q
  let rank (j : ℕ) := if hj : j < M then (e (.inl ⟨j,hj⟩)).val else 0
  have hRead (j : ℕ) (hj : j < M) :
      rank j < M+k ∧ μ (requests+j) = (rank j : ℤ) := by
    simpa only [rank,dif_pos hj] using ⟨(e (.inl ⟨j,hj⟩)).isLt,hIndices ⟨j,hj⟩⟩
  have hValue (j : ℕ) (hj : j < M) : |μ (src+rank j)| ≤ lim.word := by
    rw [show rank j = (e (.inl ⟨j,hj⟩)).val by simp [rank,hj],hSites]
    unfold walshLocatorBitWord
    split <;> simp <;> omega
  refine (walshGather_meets rank he hSpace hRequests hSrc hDst hApartRequests hApartSrc
    hRead hValue).mono le_rfl ?_
  intro ret out h
  refine ⟨h.1,fun j => ?_,h.2.2⟩
  rw [h.2.1 _ j.isLt,show rank j.val = (e (.inl j)).val by simp [rank,j.isLt],hSites]

open Light in
/-- Count the decoded support using the gathered mask and the existing
single-symbol native counter. Both inputs are packed as ordinary bits. -/
theorem oracleLightPhysicalRegionalRetainedCount_meets
    {M k d entry ptr mask : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : Finset (Fin (M+k))) (decoded : Fin M → ZMod 2)
    (he : P[entry]? = some walshRegionalCountBody)
    (hDecoded : ∀ j : Fin M, μ (ptr+j.val) = walshLocatorBitWord (decide (decoded j ≠ 0)))
    (hMask : ∀ j : Fin M, μ (mask+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites)))
    (hPtrRoom : ptr+M ≤ lim.space) (hMaskRoom : mask+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,mask,M,1] μ (walshRegionalCountTime M) (fun ret out =>
      ret = ((Finset.univ.filter fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites ∧ decoded j ≠ 0).card : ℤ) ∧ out = μ) := by
  let region : Finset (Fin M) :=
    Finset.univ.filter fun j => (binaryLocatorIndex M k Q) (.inl j) ∈ sites
  let word (j : Fin M) : Fin 2 := if decoded j ≠ 0 then 1 else 0
  let raw (j : ℕ) := if hj : j < M then (word ⟨j,hj⟩).val else 0
  let bitmap (j : ℕ) := if hj : j < M then decide (⟨j,hj⟩ ∈ region) else false
  have hRaw (j : ℕ) (hj : j < M) : μ (ptr+j) = (raw j : ℤ) := by
    rw [hDecoded ⟨j,hj⟩]
    simp only [raw,dif_pos hj,word]
    by_cases h : decoded ⟨j,hj⟩ ≠ 0 <;> simp [h,walshLocatorBitWord]
  have hBitmap (j : ℕ) (hj : j < M) : μ (mask+j) = walshLocatorBitWord (bitmap j) := by
    simpa [bitmap,region,hj] using hMask ⟨j,hj⟩
  have hFit (j : ℕ) (hj : j < M) : (raw j : ℤ) ≤ lim.word := by
    simp only [raw,dif_pos hj,word]
    split <;> simp <;> omega
  have hc := walshRegionalCount_eq_card word (1 : Fin 2) region
  change walshRegionalCount raw bitmap 1 M = _ at hc
  have hSet : (Finset.univ.filter (fun j => word j = 1)) ∩ region =
      Finset.univ.filter (fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites ∧ decoded j ≠ 0) := by
    ext j
    by_cases h : decoded j ≠ 0 <;> simp [word,region,h]
  rw [hSet] at hc
  exact (walshRegionalCount_meets raw bitmap he hRaw hFit hBitmap hPtrRoom hMaskRoom
    hSpace hOne hOne).mono le_rfl fun _ _ h => ⟨by simpa only [hc] using h.1,h.2⟩

open Light in
/-- Scan (mask pointer, cap) records against one dense decoded bit
column. The accumulator is cleared on the first failing count. -/
def oracleLightPhysicalRegionalRetainedCapsBody (pCount : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 6 (v 1)
    (.call pCount [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1] 5 ;;
      .ite (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) (.set 4 (k 0)) .skip ;;
      .set 5 (k 0)) ;;
  .set 0 (v 4)

open Light in
theorem oracleLightPhysicalRegionalRetainedCaps_meets
    {M k d entry pCount ptr rows count : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (decoded : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d < lim.depth)
    (hDecoded : ∀ j : Fin M, μ (ptr+j.val) = walshLocatorBitWord (decide (decoded j ≠ 0)))
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCaps : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hPtrRoom : ptr+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [ptr,count,M,rows] μ (count*(walshRegionalCountTime M+110)+30)
      (fun ret out => ret = (if ∀ r < count, (Finset.univ.filter fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites r ∧ decoded j ≠ 0).card ≤ cap r then 1 else 0) ∧
        out = μ) := by
  let n (r : ℕ) := (Finset.univ.filter fun j : Fin M =>
    (binaryLocatorIndex M k Q) (.inl j) ∈ sites r ∧ decoded j ≠ 0).card
  let bit (j : ℕ) : ℤ := if ∀ r < j, n r ≤ cap r then 1 else 0
  let state (j : ℕ) := State.mk (frame [ptr,count,M,rows,bit j,0,j]) μ
  have hb (j : ℕ) : 0 ≤ bit j ∧ bit j ≤ 1 := by unfold bit; split <;> omega
  have hs (j : ℕ) : bit (j+1) = if cap j < n j then 0 else bit j := by
    have h : (∀ r < j+1, n r ≤ cap r) ↔ (∀ r < j, n r ≤ cap r) ∧ n j ≤ cap j := by
      constructor
      · exact fun hp => ⟨fun r hr => hp r (by omega),hp j (by omega)⟩
      · rintro ⟨hl,hj⟩ r hr
        obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hr
        · exact hl r hlt
        · exact hj
    unfold bit
    by_cases hlt : cap j < n j
    · rw [if_pos hlt, if_neg (fun hp => (Nat.not_le_of_lt hlt) (h.mp hp).2)]
    · rw [if_neg hlt]
      by_cases hp : ∀ r < j, n r ≤ cap r
      · rw [if_pos hp, if_pos (h.mpr ⟨hp,Nat.le_of_not_gt hlt⟩)]
      · rw [if_neg hp, if_neg (fun hh => hp (h.mp hh).1)]
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRetainedCapsBody
  refine Ends.next 4 (Ends.setVal 1 ?_ (by light_side) (by light_time)) (by light_time)
  refine Ends.next (count*(walshRegionalCountTime M+110)+15)
    (Ends.for (fun j σ => σ = state j) count (walshRegionalCountTime M+100)
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · congr 1
    funext i
    change Function.update (Function.update (frame [↑ptr,↑count,↑M,↑rows]) 4 1) 6 0 i =
      frame [↑ptr,↑count,↑M,↑rows,bit 0,0,↑(0 : ℕ)] i
    have hz : bit 0 = 1 := by simp [bit]
    by_cases h6 : i = 6
    · subst i; rfl
    by_cases h4 : i = 4
    · subst i; simp [hz,frame]
    rw [Function.update_of_ne h6, Function.update_of_ne h4]
    by_cases hi : i < 7
    · interval_cases i <;> simp_all [frame]
    · simp [frame,show 4 ≤ i by omega,show 7 ≤ i by omega]
  · rintro j σ hj _ rfl
    have hRun := oracleLightPhysicalRegionalRetainedCount_meets (d := d+1) Q (sites j)
      decoded hCount hDecoded (hMask j hj) hPtrRoom (hMaskRoom j hj) hSpace (by omega)
    have hR0 : μ (rows+2*j) = (mask j : ℤ) := by simpa using hRecords j hj 0 (by simp)
    have hR1 : μ (rows+2*j+1) = (cap j : ℤ) := hRecords j hj 1 (by simp)
    have hC0 : ((rows : ℤ)+2*j).toNat = rows+2*j := by omega
    have hC1 : ((rows : ℤ)+2*j+1).toNat = rows+2*j+1 := by omega
    have hCap := hCaps j hj
    have hRoom := hMaskRoom j hj
    have hJ := hb j
    have hNext := hb (j+1)
    have hn : n j ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp)
    refine Ends.callToThen hRun ?_ (by light_side [state,hR0,hC0]) (by omega) (by light_time)
    intro ret out ⟨hr,hout⟩
    subst out
    change ret = (n j : ℤ) at hr
    subst ret
    refine Ends.next 20 (Ends.iteLast ?_ ?_ (by light_side [state,hR1,hC1])
      (by light_time)) (by light_time)
    · intro hc
      have hlt : cap j < n j := by
        exact_mod_cast (show (cap j : ℤ) < n j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,setLocal,hR1,hC1] using hc)
      refine Ends.setTo 0 ?_ (by light_side) (by light_time)
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal,hs,hlt])
        (by light_side) (by light_time)
    · intro hc
      have hlt : ¬ cap j < n j := by
        exact_mod_cast (show ¬ (cap j : ℤ) < n j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,setLocal,hR1,hC1] using hc)
      apply Ends.skip
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal,hs,hlt])
        (by light_side) (by light_time)
  · rintro _ _ rfl
    have h := hb count
    exact Ends.setTo (bit count) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · omega

open Light in
/-- Evaluate an unshifted packed address using the inverse decoder and
the retained-coordinate cap loop. Context words are scratch, powers,
middle width, inverse matrix, region count and cap record base. -/
def oracleLightPhysicalRegionalAddressBody (pDecode pCaps : ℕ) : Stmt :=
  .call pDecode [v 2,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3)] 4 ;;
  .call pCaps [M (v 3),M (v 3 +' k 4),M (v 3 +' k 2),M (v 3 +' k 5)] 0

open Light in
theorem oracleLightPhysicalRegionalAddress_meets
    {M k d entry pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      scratch powers matrix count rows ctx : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2)) (word : Fin M → Bool)
    (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d+2 < lim.depth)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRankCode : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (hPowersRoom : powers+M ≤ lim.space) (hMatrixRoom : matrix+M*M ≤ lim.space)
    (hApartPowers : Apart scratch M powers M) (hApartMatrix : Apart scratch M matrix (M*M))
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ i j : Fin M, μ (matrix+i.val*M+j.val) = ((B i j).val : ℤ))
    (hContext : Seg μ ctx [scratch,powers,M,matrix,count,rows])
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCapWords : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hScratch : scratch+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hCtx : ctx+6 ≤ lim.space)
    (hApartRows : Apart scratch M rows (2*count)) (hApartCtx : Apart scratch M ctx 6)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hApartMask : ∀ r < count, Apart scratch M (mask r) M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSix : 6 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : (powers : ℤ) ≤ lim.word) (hMatrix : (matrix : ℤ) ≤ lim.word) :
    Meets lim P entry d [1,0,(walshWordIndex M word).val,ctx] μ
      (walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150)
      (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q (Finset.range count) sites cap (walshVectorEquiv M word) 0) ∧
        SameOutside μ out scratch M) := by
  apply Meets.of_body he
  let addr := (walshWordIndex M word).val
  have hRank : addr < 2^M := (walshWordIndex M word).isLt
  have h0 : μ ctx = (scratch : ℤ) := by simpa using hContext 0 (by simp)
  have h1 : μ (ctx+1) = (powers : ℤ) := hContext 1 (by simp)
  have h2 : μ (ctx+2) = (M : ℤ) := hContext 2 (by simp)
  have h3 : μ (ctx+3) = (matrix : ℤ) := hContext 3 (by simp)
  have h4 : μ (ctx+4) = (count : ℤ) := hContext 4 (by simp)
  have h5 : μ (ctx+5) = (rows : ℤ) := hContext 5 (by simp)
  have hz1 : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by convert h1 using 2 <;> omega
  have hz2 : μ ((ctx : ℤ)+2).toNat = (M : ℤ) := by convert h2 using 2 <;> omega
  have hz3 : μ ((ctx : ℤ)+3).toNat = (matrix : ℤ) := by convert h3 using 2 <;> omega
  have hOutside (i : ℕ) (hi : i < 6) : Outside scratch M (ctx+i) := by
    unfold Apart at hApartCtx
    unfold Outside
    omega
  have hDecode := walshInverseDecode_meets (d := d+1) B word hDecoder hFactors hFactor
    hConvert hRankCode hRow (by omega) hScratch hPowersRoom hMatrixRoom hApartPowers
    hApartMatrix hSpace (by omega) hPow hPowData hMatrixData
  unfold oracleLightPhysicalRegionalAddressBody
  light_call hDecode using h0,h1,h2,h3,hz1,hz2,hz3 with ret out hd
  obtain ⟨hr,hw,hf⟩ := hd
  subst ret
  have h0' : out ctx = (scratch : ℤ) := by rw [hf _ (by simpa using hOutside 0 (by decide)),h0]
  have h2' : out (ctx+2) = (M : ℤ) := (hf _ (hOutside 2 (by decide))).trans h2
  have h4' : out (ctx+4) = (count : ℤ) := (hf _ (hOutside 4 (by decide))).trans h4
  have h5' : out (ctx+5) = (rows : ℤ) := (hf _ (hOutside 5 (by decide))).trans h5
  have hm (r : ℕ) (hr : r < count) (j : Fin M) : out (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)) := by
    have ha := hApartMask r hr
    rw [hf _ (by unfold Apart at ha; unfold Outside; have := j.isLt; omega)]
    exact hMask r hr j
  have hre (r : ℕ) (hr : r < count) : Seg out (rows+2*r) [mask r,cap r] := by
    intro i hi
    have hd : i < 2 := by simpa using hi
    have hi' := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hi'
    rw [hf _ (by unfold Apart at hApartRows; unfold Outside; omega)]
    exact hRecords r hr i hi
  have hRun := oracleLightPhysicalRegionalRetainedCaps_meets (d := d+1) Q sites mask cap
    (B *ᵥ walshVectorEquiv M word) hCaps hCount (by omega) hw hm hre hCapWords
    hScratch hRows hMaskRoom hSpace (by omega)
  have hSpec := oracleLightPhysicalRegionalAccept_retained Γ Q B (Finset.range count)
    sites cap hGood hInverse (walshVectorEquiv M word) 0
  simp only [add_zero,Finset.mem_range] at hSpec
  have hz2' : out ((ctx : ℤ)+2).toNat = (M : ℤ) := by convert h2' using 2 <;> omega
  have hz4' : out ((ctx : ℤ)+4).toNat = (count : ℤ) := by convert h4' using 2 <;> omega
  have hz5' : out ((ctx : ℤ)+5).toNat = (rows : ℤ) := by convert h5' using 2 <;> omega
  refine Ends.callTo hRun ?_ (by light_side [h0',h2',h4',h5',hz2',hz4',hz5']) (by omega) (by light_time)
  intro res mem ⟨hres,hm⟩
  subst mem
  refine ⟨?_,hf⟩
  change res = _
  by_cases h : walshRegionalTranslationGood Γ Q (Finset.range count) sites cap
      (walshVectorEquiv M word) 0 = true
  · rw [hres, if_pos (hSpec.mp h),h]
    rfl
  · have hFalse := Bool.eq_false_iff.mpr h
    rw [hres, if_neg (fun hc => h (hSpec.mpr hc)),hFalse]
    rfl

open Light in
/-- Build the full acceptance table using the concrete decoder and cap loop. -/
theorem oracleLightPhysicalRegionalBuildTable_meets
    {M k d entry pEval dst pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      scratch powers matrix count rows ctx : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (he : P[entry]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d+3 < lim.depth)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRankCode : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (hPowersRoom : powers+M ≤ lim.space) (hMatrixRoom : matrix+M*M ≤ lim.space)
    (hApartPowers : Apart scratch M powers M) (hApartMatrix : Apart scratch M matrix (M*M))
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ i j : Fin M, μ (matrix+i.val*M+j.val) = ((B i j).val : ℤ))
    (hContext : Seg μ ctx [scratch,powers,M,matrix,count,rows])
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCapWords : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hScratch : scratch+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hCtx : ctx+6 ≤ lim.space)
    (hApartRows : Apart scratch M rows (2*count)) (hApartCtx : Apart scratch M ctx 6)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hApartMask : ∀ r < count, Apart scratch M (mask r) M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSix : 6 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : (powers : ℤ) ≤ lim.word) (hMatrix : (matrix : ℤ) ≤ lim.word)
    (hDst : dst+2^M ≤ lim.space)
    (hDstScratch : Apart dst (2^M) scratch M) (hDstCtx : Apart dst (2^M) ctx 6)
    (hDstRows : Apart dst (2^M) rows (2*count))
    (hDstPowers : Apart dst (2^M) powers M) (hDstMatrix : Apart dst (2^M) matrix (M*M))
    (hDstMasks : ∀ r < count, Apart dst (2^M) (mask r) M) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),1,0,ctx] μ
      (2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25)
      (fun _ out =>
        (∀ w : Fin M → Bool, out (dst+(walshWordIndex M w).val) = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q (Finset.range count) sites cap (walshVectorEquiv M w) 0)) ∧
        ∀ j, Outside dst (2^M) j → Outside scratch M j → out j = μ j) := by
  have hCall := oracleLightPhysicalRegionalAcceptTable_meets (d := d) (ctx := ctx) (scratch := scratch) Γ Q (Finset.range count) sites cap he
    (by omega) hDst hSpace (by omega) (by omega) hDstScratch
    (fuel := walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150)
    (fun w mem frame => by
      have keep {base len : ℕ} (hD : Apart dst (2^M) base len) (hS : Apart scratch M base len)
          (i : ℕ) (hi : i < len) : mem (base+i) = μ (base+i) := by
        unfold Apart at hD hS
        apply frame <;> unfold Outside <;> omega
      have hp (j : ℕ) (hj : j < M) : mem (powers+j) = ((2^j : ℕ) : ℤ) :=
        (keep hDstPowers hApartPowers j hj).trans (hPowData j hj)
      have hm (i j : Fin M) : mem (matrix+i.val*M+j.val) = ((B i j).val : ℤ) := by
        have hBound : M*(i.val+1) ≤ M*M := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.mul_succ,Nat.mul_comm M i.val] at hBound
        have hj := j.isLt
        rw [Nat.add_assoc,keep hDstMatrix hApartMatrix _ (by omega),← Nat.add_assoc]
        exact hMatrixData i j
      have hCtx' : Seg mem ctx [scratch,powers,M,matrix,count,rows] := by
        intro i hi
        exact (keep hDstCtx hApartCtx i (by simpa using hi)).trans (hContext i hi)
      have hMasks' (r : ℕ) (hr : r < count) (j : Fin M) :
          mem (mask r+j.val) =
            walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)) :=
        (keep (hDstMasks r hr) (hApartMask r hr) j.val j.isLt).trans (hMask r hr j)
      have hRows' (r : ℕ) (hr : r < count) : Seg mem (rows+2*r) [mask r,cap r] := by
        intro i hi
        have hBound := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
        rw [Nat.mul_succ] at hBound
        have hi' : i < 2 := by simpa using hi
        rw [Nat.add_assoc,keep hDstRows hApartRows _ (by omega),← Nat.add_assoc]
        exact hRecords r hr i hi
      exact oracleLightPhysicalRegionalAddress_meets (d := d+1) (ctx := ctx) (rows := rows) Γ Q B w sites mask cap hEval hCaps hCount
        (by omega) hDecoder hFactors hFactor hConvert hRankCode hRow hGood hInverse hPowersRoom
        hMatrixRoom hApartPowers hApartMatrix hp hm hCtx' hMasks' hRows' hCapWords hScratch
        hRows hCtx hApartRows hApartCtx hMaskRoom hApartMask hSpace hSix hPow hPowers hMatrix)
  exact hCall.mono (by rw [show
    walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150+35 =
    walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185 by omega])
    (fun _ _ h => h)

open Light in
/-- Select a highest-scoring candidate from a nonempty dense score array. -/
def oracleLightPhysicalRegionalBestBody : Stmt :=
  .for 3 (v 1)
    (.ite (M (v 0 +' v 2) <' M (v 0 +' v 3)) (.set 2 (v 3)) .skip) ;;
  .set 0 (v 2)

open Light in
theorem oracleLightPhysicalRegionalBest_meets
    {d entry ptr count : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (score : ℕ → ℕ) (he : P[entry]? = some oracleLightPhysicalRegionalBestBody)
    (hCount : 0 < count) (hRoom : ptr+count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hScore : ∀ i < count, μ (ptr+i) = (score i : ℤ) ∧ (score i : ℤ) ≤ lim.word) :
    Meets lim P entry d [ptr,count] μ (50*count+20) (fun ret out =>
      ∃ best < count, ret = (best : ℤ) ∧ (∀ i < count, score i ≤ score best) ∧ out = μ) := by
  let state (j best : ℕ) := State.mk (frame [ptr,count,best,j]) μ
  let inv (j : ℕ) (σ : State) :=
    ∃ best : ℕ, best < count ∧ σ = state j best ∧ ∀ i < j, score i ≤ score best
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalBestBody
  refine Ends.next (50*count+10) (Ends.for inv count 40 ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · refine ⟨0,hCount,?_,by omega⟩
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑count] 2
    rw [Function.update_apply]
    by_cases hi : i = 3
    · subst i; rfl
    · simpa [state,hi] using congrFun hframe.symm i
  · intro j σ hj _ hInv
    obtain ⟨best,hBest,hState,hMax⟩ := hInv
    rw [hState]
    have hBestWord := hScore best hBest
    have hNewWord := hScore j hj
    have hAddr (i : ℕ) : ((ptr : ℤ)+(i : ℤ)).toNat = ptr+i := by omega
    have hKeep {winner : ℕ} (hw : winner < count) (hle : score j ≤ score winner)
        (hOld : score best ≤ score winner) :
        ∀ i < j+1, score i ≤ score winner := by
      intro i hi
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
      · exact (hMax i hlt).trans hOld
      · exact hle
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hBestWord.1,hNewWord.1])
      (by light_time)
    · intro h
      have hlt : score best < score j := by
        exact_mod_cast (show (score best : ℤ) < score j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,hAddr,hBestWord.1,hNewWord.1] using h)
      refine Ends.setTo (j : ℤ) ?_ (by light_side [state]) (by light_time)
      refine ⟨?_,j,hj,?_,hKeep hj le_rfl hlt.le⟩
      · simp [frame,setLocal]
      · simp [state,setLocal,update_frame_setLocal]
    · intro h
      have hle : score j ≤ score best := by
        exact_mod_cast (show (score j : ℤ) ≤ score best by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,hAddr,hBestWord.1,hNewWord.1,not_lt] using h)
      exact Ends.skip ⟨by simp [state,frame],best,hBest,
        by simp [state,update_frame_setLocal],hKeep hBest hle le_rfl⟩
  · intro σ _ hInv
    obtain ⟨best,hBest,hState,hMax⟩ := hInv
    rw [hState]
    exact Ends.setTo (best : ℤ) ⟨best,hBest,rfl,hMax,rfl⟩ (by light_side [state]) (by light_time)
  · intro j σ hj _ hInv
    obtain ⟨best,hBest,hState,_⟩ := hInv
    rw [hState]
    light_side [state]
  · light_time
  · light_time

/-- A scan may return any maximizing rank. Its residual has the same
contraction guarantee as the mathematical greedy selection. -/
theorem oracleLightPhysicalRegionalBest_contracts {Query : Type*} (alphabet : ℕ)
    (hAlphabet : 0 < alphabet) (requests : Finset Query)
    (accept : Query → Fin alphabet → Bool) (volume : ℕ)
    (hVolume : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card)
    (best : Fin alphabet)
    (hMax : ∀ t, (requests.filter fun q => accept q t = true).card ≤
      (requests.filter fun q => accept q best = true).card) :
    alphabet*(requests.filter fun q => !(accept q best)).card ≤
      (alphabet-volume)*requests.card := by
  let candidates := List.ofFn (fun t : Fin alphabet => t)
  let fallback : Fin alphabet := ⟨0,hAlphabet⟩
  have hAll (t : Fin alphabet) : t ∈ candidates := List.mem_ofFn.mpr ⟨t,rfl⟩
  have hGreedy := bestTranslation_covers_fraction candidates fallback hAll accept requests volume hVolume
  dsimp only at hGreedy
  rw [Fintype.card_fin] at hGreedy
  have hScore := hGreedy.trans (Nat.mul_le_mul_left alphabet
    (hMax (bestTranslation candidates fallback accept requests)))
  have hPart := Finset.card_filter_add_card_filter_not (s := requests) (p := fun q => accept q best = true)
  have hEq : (requests.filter fun q => ¬accept q best = true) =
      (requests.filter fun q => !(accept q best)) := by
    ext q
    cases hq : accept q best <;> simp [hq]
  rw [hEq] at hPart
  have hTotal := congrArg (alphabet * ·) hPart
  rw [Nat.mul_add] at hTotal
  rw [Nat.sub_mul]
  omega

open Light in
/-- Score a candidate by testing only uncovered requests. The caller
provides the request-indexed acceptance lookup and a live bitmap. -/
def oracleLightPhysicalRegionalScoreBody (pTest : ℕ) : Stmt :=
  .for 6 (v 1)
    (.ite (M (v 0 +' v 6) =' k 1)
      (.call pTest [v 6,v 2,v 3] 5 ;;
        .set 4 (v 4 +' v 5) ;;
        .set 5 (k 0)) .skip) ;;
  .set 0 (v 4)

open Light in
theorem oracleLightPhysicalRegionalScore_meets
    {d entry pTest active count shift ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live accept : ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hShift : (shift : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ i < count, live i = true →
      Meets lim P pTest (d+1) [i,shift,ctx] μ fuel
        (fun ret out => ret = walshLocatorBitWord (accept i) ∧ out = μ)) :
    Meets lim P entry d [active,count,shift,ctx] μ (count*(fuel+85)+20)
      (fun ret out => ret = (((Finset.range count).filter fun i => live i && accept i).card : ℤ) ∧
        out = μ) := by
  let score (j : ℕ) := ((Finset.range j).filter fun i => live i && accept i).card
  let state (j : ℕ) := State.mk (frame [active,count,shift,ctx,score j,0,j]) μ
  have hSmall (j : ℕ) : score j ≤ j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hStep (j : ℕ) :
      score (j+1) = score j + if live j && accept j then 1 else 0 := by
    simp only [score, Finset.card_filter, Finset.sum_range_succ]
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalScoreBody
  refine Ends.next (count*(fuel+85)+10)
    (Ends.for (fun j σ => σ = state j) count (fuel+75) ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [↑active,↑count,↑shift,↑ctx]) 6 0, μ⟩ : State) = state 0
    congr 1
    funext i
    have hFrame := frame_append_zeros [↑active,↑count,↑shift,↑ctx] 3
    rw [Function.update_apply]
    by_cases hi : i = 6
    · subst i; rfl
    · simpa [state,score,hi] using congrFun hFrame.symm i
  · rintro j σ hj _ rfl
    have hCell := hLive j hj
    have hAddress : ((active : ℤ)+(j : ℤ)).toNat = active+j := by omega
    have hBit : 0 ≤ walshLocatorBitWord (live j) ∧ walshLocatorBitWord (live j) ≤ 1 := by
      cases live j <;> decide
    refine Ends.iteLast ?_ ?_ (by light_side [state,hCell,hAddress]) (by light_time)
    · intro hc
      have hL : live j = true := by
        cases hh : live j <;>
          simp [state,Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      refine Ends.callToThen (hTest j hj hL) ?_ (by light_side [state]) (by omega) (by light_time)
      intro ret out ⟨hret,hmem⟩
      subst out ret
      have hB : 0 ≤ walshLocatorBitWord (accept j) ∧ walshLocatorBitWord (accept j) ≤ 1 := by
        cases accept j <;> decide
      have hNext : (score (j+1) : ℤ) = (score j : ℤ)+walshLocatorBitWord (accept j) := by
        rw [hStep]
        cases accept j <;> simp [hL,walshLocatorBitWord]
      have hBound := hSmall (j+1)
      refine Ends.next 12 (Ends.setTo (score (j+1) : ℤ) ?_
        (by light_side [state,← hNext]) (by light_time)) (by light_time)
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal])
        (by light_side) (by light_time)
    · intro hc
      have hL : live j = false := by
        cases hh : live j <;>
          simp [state,Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      have hNext : score (j+1) = score j := by simp [hStep,hL]
      exact Ends.skip (by simp [state,update_frame_setLocal,hNext])
  · rintro _ _ rfl
    have hb := hSmall count
    exact Ends.setTo (score count : ℤ) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Dispatch request-indexed lookups through records holding the packed
address and the corresponding acceptance-table context. -/
def oracleLightPhysicalRegionalRequestTestBody (pTable : ℕ) : Stmt :=
  .call pTable [M (v 2 +' k 2 *' v 0),v 1,M (v 2 +' k 2 *' v 0 +' k 1)] 0

open Light in
theorem oracleLightPhysicalRegionalRequestTest_meets
    {d entry pTable req shift records addr ctx fuel : ℕ} {lim : Limits} {P : Program}
    {μ : ℕ → ℤ} (accept : Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hDepth : d < lim.depth)
    (hRecords : records+2*req+2 ≤ lim.space)
    (hData : Seg μ (records+2*req) [addr,ctx])
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hAddr : (addr : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hShift : (shift : ℤ) ≤ lim.word)
    (hRead : Meets lim P pTable (d+1) [addr,shift,ctx] μ fuel
      (fun ret out => ret = walshLocatorBitWord accept ∧ out = μ)) :
    Meets lim P entry d [req,shift,records] μ (fuel+40)
      (fun ret out => ret = walshLocatorBitWord accept ∧ out = μ) := by
  have h0 : μ (records+2*req) = (addr : ℤ) := by simpa using hData 0 (by simp)
  have h1 : μ (records+2*req+1) = (ctx : ℤ) := hData 1 (by simp)
  have hZ0 : ((records : ℤ)+2*req).toNat = records+2*req := by omega
  have hZ1 : ((records : ℤ)+2*req+1).toNat = records+2*req+1 := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRequestTestBody
  exact Ends.callTo hRead (fun _ _ h => h)
    (by light_side [h0,h1,hZ0,hZ1]) (by omega) (by light_time)

open Light in
/-- Build the full candidate score array for one greedy round. The
rank-ordered writer calls the score scan with one shift at a time. -/
theorem oracleLightPhysicalRegionalScoreTable_meets
    {d entry pScore pTest dst alphabet active count ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (walshTranslationTableBody pScore))
    (hScore : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hDepth : d+1 < lim.depth) (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hApart : Apart dst alphabet active count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hActiveWord : (active : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ shift < alphabet, ∀ i < count, live i = true →
      ∀ mem, SameOutside μ mem dst alphabet →
        Meets lim P pTest (d+2) [i,shift,ctx] mem fuel
          (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ
      (alphabet*(count*(fuel+85)+55)+25)
      (fun _ out =>
        (∀ shift < alphabet, out (dst+shift) =
          (((Finset.range count).filter fun i => live i && accept shift i).card : ℤ)) ∧
        SameOutside μ out dst alphabet) := by
  let score (shift : ℕ) := ((Finset.range count).filter fun i => live i && accept shift i).card
  have hc (shift : ℕ) : score shift ≤ count := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  apply Meets.of_body he
  unfold walshTranslationTableBody
  let value (j : ℕ) : ℤ := score j
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  refine Ends.next (alphabet*(count*(fuel+85)+55)+15)
    (Ends.forScratch [6] inv alphabet (count*(fuel+85)+45)
      (by simp [inv,wrote_zero]) ?_ ?_ (by intros; light_side) (by simp) (by simp)
      (by omega) ?_) ?_
  · intro shift loc mem hi hInv
    have hFrame : SameOutside μ mem dst alphabet := hInv.symm ▸ sameOutside_wrote (j := shift) hi.le
    have hShiftWord : (shift : ℤ) ≤ lim.word := by omega
    have hLive' (i : ℕ) (hi : i < count) : mem (active+i) = walshLocatorBitWord (live i) := by
      rw [hFrame _ (by unfold Apart at hApart; unfold Outside; omega)]
      exact hLive i hi
    have hCall := oracleLightPhysicalRegionalScore_meets (d := d+1) (ctx := ctx) live (accept shift)
      hScore hDepth hRoom hSpace hOne hShiftWord hCtx hLive'
      (fun i hi' h => hTest shift hi i hi' h mem hFrame)
    have hFit : (score shift : ℤ) ≤ lim.word := by have := hc shift; omega
    light_call hCall using value with ret out hpost
    obtain ⟨hrt,hMem⟩ := hpost
    change ret = value shift at hrt
    subst out ret
    light_store (dst+shift) (value shift) using value
    change Function.update mem (dst+shift) (value shift) = wrote μ dst value (shift+1)
    rw [hInv,wrote_succ]
  · intro loc mem hInv
    change mem = _ at hInv
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := alphabet) le_rfl⟩
      (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Produce scores and immediately select a maximizing candidate. -/
def oracleLightPhysicalRegionalSelectBody (pScores pBest : ℕ) : Stmt :=
  .call pScores [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pBest [v 0,v 1] 0

open Light in
theorem oracleLightPhysicalRegionalSelect_meets
    {d entry pScores pScore pTest pBest dst alphabet active count ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hScores : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScore : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBest : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hDepth : d+2 < lim.depth) (hAlphabet : 0 < alphabet)
    (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hApart : Apart dst alphabet active count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hActiveWord : (active : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ shift < alphabet, ∀ i < count, live i = true →
      ∀ mem, SameOutside μ mem dst alphabet →
        Meets lim P pTest (d+3) [i,shift,ctx] mem fuel
          (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    let score (shift : ℕ) := ((Finset.range count).filter fun i => live i && accept shift i).card
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ
      (alphabet*(count*(fuel+85)+105)+100)
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, score shift ≤ score best) ∧ SameOutside μ out dst alphabet) := by
  intro score
  have hRun := oracleLightPhysicalRegionalScoreTable_meets (d := d+1) live accept
    hScores hScore (by omega) hDst hRoom hApart hSpace hOne hCtx hActiveWord hLive hTest
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalSelectBody
  light_call hRun with ret out hPost
  obtain ⟨hLoaded,hFrame⟩ := hPost
  have hFit (i : ℕ) (hi : i < alphabet) : out (dst+i) = (score i : ℤ) ∧
      (score i : ℤ) ≤ lim.word := by
    have hBound : score i ≤ count := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact ⟨hLoaded i hi,by omega⟩
  have hFind := oracleLightPhysicalRegionalBest_meets (d := d+1) score hBest hAlphabet
    hDst hSpace hOne hFit
  refine Ends.callTo hFind ?_ (by light_side) (by omega) (by light_time)
  rintro _ _ ⟨best,hbest,hr,hm,rfl⟩
  exact ⟨best,hbest,hr,hm,hFrame⟩

open Light in
/-- Mark each request accepted by this shift as covered in place. -/
def oracleLightPhysicalRegionalResidualBody (pTest : ℕ) : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.call pTest [v 4,v 2,v 3] 5 ;;
        .store (v 0 +' v 4) (k 1 -' v 5)) .skip) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalResidual_meets
    {d entry pTest active count shift ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live accept : ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hShift : (shift : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ i < count, live i = true → ∀ mem, SameOutside μ mem active count →
      Meets lim P pTest (d+1) [i,shift,ctx] mem fuel
        (fun ret out => ret = walshLocatorBitWord (accept i) ∧ out = mem)) :
    Meets lim P entry d [active,count,shift,ctx] μ (count*(fuel+90)+25)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept i))) ∧
        SameOutside μ out active count) := by
  let value (i : ℕ) := walshLocatorBitWord (live i && !(accept i))
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ active value j
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalResidualBody
  refine Ends.next (count*(fuel+90)+15)
    (Ends.forScratch [5] inv count (fuel+80) (by simp [inv,wrote_zero]) ?_ ?_
      (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hInv
    have hFrame : SameOutside μ mem active count := hInv.symm ▸ sameOutside_wrote (j := i) hi.le
    have hCell : mem (active+i) = walshLocatorBitWord (live i) := by
      rw [hInv,wrote_rest (by unfold Outside; omega)]
      exact hLive i hi
    have hAddress : ((active : ℤ)+(i : ℤ)).toNat = active+i := by omega
    have hBit : 0 ≤ walshLocatorBitWord (live i) ∧ walshLocatorBitWord (live i) ≤ 1 := by
      cases live i <;> decide
    refine Ends.iteLast ?_ ?_ (by light_side [hCell,hAddress]) (by light_time)
    · intro hc
      have hL : live i = true := by
        cases hh : live i <;>
          simp [Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      light_call (hTest i hi hL mem hFrame) with ret out hPost
      obtain ⟨hr,hm⟩ := hPost
      subst out ret
      have hVal : 1 - walshLocatorBitWord (accept i) = value i := by
        cases ha : accept i <;> simp [value,hL,ha,walshLocatorBitWord]
      have hFit : 0 ≤ value i ∧ value i ≤ 1 := by
        unfold value walshLocatorBitWord
        split <;> omega
      light_store (active+i) (value i) using hVal
      change Function.update mem (active+i) (value i) = wrote μ active value (i+1)
      rw [hInv,wrote_succ]
    · intro hc
      have hL : live i = false := by
        cases hh : live i <;>
          simp [Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      have hV : mem (active+i) = value i := by simp [hCell,value,hL]
      exact Ends.skip (by
        change mem = wrote μ active value (i+1)
        rw [← wrote_succ,← hInv,← hV]
        exact (Function.update_eq_self _ _).symm)
  · intro _ mem hInv
    change mem = _ at hInv
    subst mem
    exact Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := active) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := active) (f := value) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Select a shift, update the live bitmap, and return the selected rank. -/
def oracleLightPhysicalRegionalRoundBody (pSelect pResidual : ℕ) : Stmt :=
  .call pSelect [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pResidual [v 2,v 3,v 5,v 4] 6 ;;
  .set 0 (v 5)

open Light in
theorem oracleLightPhysicalRegionalRound_meets
    {d entry pSelect pResidual dst alphabet active count ctx selectTime residualTime : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hDepth : d < lim.depth) (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word)
    (hSelect : Meets lim P pSelect (d+1) [dst,alphabet,active,count,ctx] μ selectTime
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, ((Finset.range count).filter fun i => live i && accept shift i).card ≤
          ((Finset.range count).filter fun i => live i && accept best i).card) ∧
        SameOutside μ out dst alphabet))
    (hResidual : ∀ best < alphabet, ∀ mem, SameOutside μ mem dst alphabet →
      Meets lim P pResidual (d+1) [active,count,best,ctx] mem residualTime
        (fun ret out => ret = 0 ∧
          (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept best i))) ∧
          SameOutside mem out active count)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ (selectTime+residualTime+40)
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, ((Finset.range count).filter fun i => live i && accept shift i).card ≤
          ((Finset.range count).filter fun i => live i && accept best i).card) ∧
        (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept best i))) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → out j = μ j) := by
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRoundBody
  light_call hSelect with ret mem hPost
  obtain ⟨best,hBest,hr,hMax,hFrame⟩ := hPost
  subst ret
  have hFit : (best : ℤ) ≤ lim.word := by omega
  light_call (hResidual best hBest mem hFrame) with res out hPost
  obtain ⟨_,hLive,hKeep⟩ := hPost
  exact Ends.setTo (best : ℤ) ⟨best,hBest,rfl,hMax,hLive,
    fun j hd ha => (hKeep j ha).trans (hFrame j hd)⟩ (by light_side) (by light_time)

open Light in
/-- Record the selected rank from each scheduled greedy round. -/
def oracleLightPhysicalRegionalCoverBody (pRound : ℕ) : Stmt :=
  .for 7 (v 6)
    (.call pRound [v 0,v 1,v 2,v 3,v 4] 8 ;;
      .store (v 5 +' v 7) (v 8)) ;;
  .set 0 (v 6)

/-- A request survives precisely when no shift in the recorded prefix
accepts it. -/
def oracleLightPhysicalRegionalLive
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool) (shifts : List ℕ) (i : ℕ) : Bool :=
  initial i && shifts.all (fun shift => !(accept shift i))

open Light in
theorem oracleLightPhysicalRegionalCover_meets
    {d entry pRound dst alphabet active count ctx output rounds fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hDepth : d < lim.depth)
    (hDst : dst+alphabet ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOutputDst : Apart output rounds dst alphabet) (hOutputActive : Apart output rounds active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hRound : ∀ shifts : List ℕ, ∀ mem,
      (∀ i < count, mem (active+i) =
        walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) →
      (∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j) →
      Meets lim P pRound (d+1) [dst,alphabet,active,count,ctx] mem fuel
        (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
          (∀ shift < alphabet, ((Finset.range count).filter fun i =>
            oracleLightPhysicalRegionalLive initial accept shifts i && accept shift i).card ≤
            ((Finset.range count).filter fun i =>
            oracleLightPhysicalRegionalLive initial accept shifts i && accept best i).card) ∧
          (∀ i < count, out (active+i) = walshLocatorBitWord
            (oracleLightPhysicalRegionalLive initial accept shifts i && !(accept best i))) ∧
          ∀ j, Outside dst alphabet j → Outside active count j → out j = mem j)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx,output,rounds] μ (rounds*(fuel+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
        (∀ i : Fin shifts.length, ∀ candidate < alphabet,
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept candidate q).card ≤
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) ∧
        (∀ i < count, out (active+i) =
          walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → out j = μ j) := by
  let live := oracleLightPhysicalRegionalLive initial accept
  let good (shifts : List ℕ) :=
    ∀ i : Fin shifts.length, ∀ candidate < alphabet,
      ((Finset.range count).filter fun q => live (shifts.take i.val) q && accept candidate q).card ≤
      ((Finset.range count).filter fun q => live (shifts.take i.val) q && accept (shifts.get i) q).card
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ shifts : List ℕ, shifts.length = j ∧
    (∀ i : Fin shifts.length, mem (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
    good shifts ∧ (∀ i < count, mem (active+i) = walshLocatorBitWord (live shifts i)) ∧
    ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j
  have hInv : inv 0 μ := by
    refine ⟨[],rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,fun _ _ _ _ => rfl⟩
    simpa [live,oracleLightPhysicalRegionalLive] using hInit
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCoverBody
  refine Ends.next (rounds*(fuel+40)+15)
    (Ends.forScratch [8] inv rounds (fuel+30) hInv ?_ ?_ (by intros; light_side)
      (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hPrev
    obtain ⟨shifts,hLen,hWrites,hGood,hLive,hFrame⟩ := hPrev
    light_call (hRound shifts mem hLive hFrame) with ret out hPost
    obtain ⟨best,hBest,hr,hMax,hBitmap,hKeep⟩ := hPost
    subst ret
    have hFit : (best : ℤ) ≤ lim.word := by omega
    light_store (output+j) (best : ℤ)
    change inv (j+1) (Function.update out (output+j) (best : ℤ))
    have hLen' : (shifts ++ [best]).length = j+1 := by simp [hLen]
    refine ⟨shifts ++ [best],hLen',?_,?_,?_,?_⟩
    · intro i
      by_cases hi : i.val < shifts.length
      · have hOld := hWrites ⟨i.val,hi⟩
        have hD : Outside dst alphabet (output+i.val) := by
          unfold Apart at hOutputDst; unfold Outside
          omega
        have hA : Outside active count (output+i.val) := by
          unfold Apart at hOutputActive; unfold Outside
          omega
        rw [Function.update_of_ne (by omega),hKeep _ hD hA]
        simpa only [List.get_eq_getElem,List.getElem_append_left hi] using hOld
      · have hIj : i.val = j := by have := i.isLt; omega
        have hGet : (shifts ++ [best]).get i = best := by simp [List.get_eq_getElem,List.getElem_append_right,hi,hIj,hLen]
        rw [hIj,Function.update_self,hGet]
        exact ⟨rfl,hBest⟩
    · intro i candidate hc
      by_cases hi : i.val < shifts.length
      · have hOld := hGood ⟨i.val,hi⟩ candidate hc
        simpa only [List.take_append_of_le_length hi.le,List.get_eq_getElem,List.getElem_append_left hi] using hOld
      · have hIj : i.val = shifts.length := by have := i.isLt; omega
        have hGet : (shifts ++ [best]).get i = best := by simp [List.get_eq_getElem,List.getElem_append_right,hi,hIj]
        have hTake : (shifts ++ [best]).take i.val = shifts := by simp [hIj]
        simpa only [hGet,hTake] using hMax candidate hc
    · intro i hi
      rw [Function.update_of_ne (by unfold Apart at hOutputActive; omega),hBitmap i hi]
      simp [live,oracleLightPhysicalRegionalLive,Bool.and_assoc]
    · intro i hd ha ho
      rw [Function.update_of_ne (by unfold Outside at ho; omega),hKeep _ hd ha,hFrame _ hd ha ho]
  · intro loc mem h
    exact Ends.setTo (rounds : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Run the greedy cover using the native scoring, selection and bitmap
update procedures. Request testing sees only the immutable request data. -/
theorem oracleLightPhysicalRegionalCoverConcrete_meets
    {d entry pRound pSelect pResidual pScores pScore pBest pTest
      dst alphabet active count ctx output rounds testTime : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hDepth : d+4 < lim.depth) (hAlphabet : 0 < alphabet)
    (hDst : dst+alphabet ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOutputDst : Apart output rounds dst alphabet) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst alphabet active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hTest : ∀ depth ≤ d+5, ∀ i < count, ∀ shift < alphabet, ∀ mem,
      (∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j) →
      Meets lim P pTest depth [i,shift,ctx] mem testTime
        (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    let roundTime := alphabet*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    Meets lim P entry d [dst,alphabet,active,count,ctx,output,rounds] μ
      (rounds*(roundTime+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
        (∀ i : Fin shifts.length, ∀ candidate < alphabet,
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept candidate q).card ≤
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) ∧
        (∀ i < count, out (active+i) =
          walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → out j = μ j) := by
  intro roundTime
  refine oracleLightPhysicalRegionalCover_meets (d := d) (ctx := ctx) initial accept he (by omega)
    hDst hActive hOutput hSpace hCtx hOutputDst hOutputActive hInit ?_
  intro shifts mem hLive hFrame
  let live := oracleLightPhysicalRegionalLive initial accept shifts
  have hSel := oracleLightPhysicalRegionalSelect_meets (d := d+2) (ctx := ctx) live accept
    hSelectCode hScoresCode hScoreCode hBestCode (by omega) hAlphabet hDst hActive hDstActive
    hSpace hOne hCtx (by omega) hLive (fun shift hs i hi _ mem' hm =>
      hTest (d+5) le_rfl i hi shift hs mem'
        (fun j hd ha ho => (hm j hd).trans (hFrame j hd ha ho)))
  refine oracleLightPhysicalRegionalRound_meets (d := d+1) (ctx := ctx) live accept hRoundCode
    (by omega) hDst hActive hSpace hCtx hSel ?_
  intro best hBest mid hMid
  have hLive' (i : ℕ) (hi : i < count) :
      mid (active+i) = walshLocatorBitWord (live i) := by
    rw [hMid _ (by unfold Apart at hDstActive; unfold Outside; omega)]
    exact hLive i hi
  exact oracleLightPhysicalRegionalResidual_meets (d := d+2) (ctx := ctx) live (accept best)
    hResidualCode (by omega) hActive hSpace hOne (by omega) hCtx hLive'
    (fun i hi _ mem' hm => hTest (d+3) (by omega) i hi best hBest mem'
      (fun j hd ha ho => (hm j ha).trans ((hMid j hd).trans (hFrame j hd ha ho))))

/-- The recorded maximizing trace covers every initially live request
after the same number of rounds as the abstract greedy construction. -/
theorem oracleLightPhysicalRegionalTrace_covers
    {alphabet count volume bits : ℕ} (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (shifts : List ℕ) (hVol : 0 < volume) (hAV : volume ≤ alphabet)
    (hCount : count < 2^bits)
    (hLen : shifts.length = translationCoverRounds alphabet volume bits)
    (hShift : ∀ i : Fin shifts.length, shifts.get i < alphabet)
    (hVolReq : ∀ i < count, initial i = true →
      volume ≤ (Finset.univ.filter fun t : Fin alphabet => accept t.val i = true).card)
    (hMax : ∀ i : Fin shifts.length, ∀ t < alphabet,
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept t q).card ≤
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) :
    ∀ i < count, initial i = true → ∃ shift ∈ shifts, accept shift i = true := by
  let live (j : ℕ) := (Finset.range count).filter
    (fun q => oracleLightPhysicalRegionalLive initial accept (shifts.take j) q = true)
  let ratio : ℚ := ((alphabet-volume : ℕ) : ℚ)/alphabet
  have hAlpha : 0 < alphabet := hVol.trans_le hAV
  have hAlphaQ : (0 : ℚ) < alphabet := by exact_mod_cast hAlpha
  have hRatio : 0 ≤ ratio := by unfold ratio; positivity
  have hStep (j : ℕ) (hj : j < shifts.length) : ((live (j+1)).card : ℚ) ≤ ratio*(live j).card := by
    let ix : Fin shifts.length := ⟨j,hj⟩
    let best : Fin alphabet := ⟨shifts.get ix,hShift ix⟩
    have hlive : live (j+1) = (live j).filter (fun q => !accept best.val q) := by
      ext q
      simp only [live,Finset.mem_filter,oracleLightPhysicalRegionalLive,
        List.take_succ_eq_append_getElem hj,List.all_append,List.all_cons,List.all_nil,
        Bool.and_true,Bool.and_eq_true_iff,List.get_eq_getElem,best,ix,and_assoc]

    have hVolume (q : ℕ) (hq : q ∈ live j) :
        volume ≤ (Finset.univ.filter fun t : Fin alphabet => accept t.val q = true).card := by
      have hh := Finset.mem_filter.mp hq
      have hi : initial q = true := (Bool.and_eq_true_iff.mp hh.2).1
      exact hVolReq q (Finset.mem_range.mp hh.1) hi
    have hScore (t : Fin alphabet) :
        ((live j).filter fun q => accept t.val q = true).card =
        ((Finset.range count).filter fun q =>
          oracleLightPhysicalRegionalLive initial accept (shifts.take j) q && accept t.val q).card := by
      congr 1
      ext q
      simp [live,and_assoc]
    have hc := oracleLightPhysicalRegionalBest_contracts alphabet hAlpha (live j)
      (fun q t => accept t.val q) volume hVolume best (fun t => by
        rw [hScore t,hScore best]
        exact hMax ix t.val t.isLt)
    rw [hlive]
    unfold ratio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hAlphaQ).mpr
    rw [mul_comm ((↑((live j).filter fun q => !accept best.val q).card : ℚ))]
    exact_mod_cast hc
  have hIter (j : ℕ) (hj : j ≤ shifts.length) : ((live j).card : ℚ) ≤ ratio^j*count := by
    induction j with
    | zero =>
      simp only [pow_zero,one_mul]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    | succ j ih =>
      calc
        _ ≤ ratio*(live j).card := hStep j (by omega)
        _ ≤ ratio*(ratio^j*count) := mul_le_mul_of_nonneg_left (ih (by omega)) hRatio
        _ = _ := by rw [pow_succ]; ring
  have hLast := (hIter shifts.length le_rfl).trans_lt
    (by rw [hLen]; exact translationCoverRounds_suffice alphabet volume bits count hVol hAV hCount)
  have hEmpty : (live shifts.length).card = 0 := by
    have hNat : (live shifts.length).card < 1 := by exact_mod_cast hLast
    omega
  intro i hi hInitial
  by_contra h
  have hAll : shifts.all (fun shift => !(accept shift i)) = true := by
    rw [List.all_eq_true]
    intro shift hs
    cases ha : accept shift i
    · rfl
    · exact (h ⟨shift,hs,ha⟩).elim
  have hMem : i ∈ live shifts.length := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hi,?_⟩
    simp only [oracleLightPhysicalRegionalLive,List.take_length,hInitial,hAll,Bool.and_true]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,hMem⟩)) hEmpty

open Light in
/-- The request dispatch and shifted acceptance lookup together provide
the read-only test called by both phases of each greedy round. -/
theorem oracleLightPhysicalRegionalRequestLookup_meets
    {lim : Limits} {P : Program}
    {d entry pTable pXor M k powers table ctx records req : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (ht : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+1 < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space) (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ))
    (hRecords : records+2*req+2 ≤ lim.space)
    (hRecord : Seg μ (records+2*req) [(walshWordIndex M word).val,ctx])
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [req,(walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,records] μ
      (80*M+115) (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift) ∧ out = μ) := by
  have hAddr := (walshWordIndex M word).isLt
  have hShift := (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).isLt
  have hLookup := oracleLightPhysicalRegionalTableTest_meets (d := d+1)
    Γ Q regions sites cap word shift ht hx hDepth hPowers hPowersRegion hTableRegion hCtx hM hP hT
    hTable hSpace hThree hPow
  have hRun := oracleLightPhysicalRegionalRequestTest_meets (ctx := ctx)
    _ he (by omega) hRecords hRecord hSpace (by omega) (by omega) (by omega) (by omega) hLookup
  exact hRun.mono (by omega) fun _ _ h => h

/-- The loaded driver may execute extra rounds after all requests are
covered. Its first alphabet-many ranks already cover every request:
while a request survives, a previously selected rank has zero score. -/
theorem oracleLightPhysicalRegionalTrace_prefix_covers
    {alphabet count : ℕ} (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (shifts : List ℕ)
    (hShift : ∀ i : Fin shifts.length, shifts.get i < alphabet)
    (hMax : ∀ i : Fin shifts.length, ∀ t < alphabet,
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept t q).card ≤
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card)
    (hCover : ∀ i < count, initial i = true → ∃ s ∈ shifts, accept s i = true) :
    ∀ i < count, initial i = true → ∃ s ∈ shifts.take alphabet, accept s i = true := by
  intro q hq hInit
  by_cases hLen : shifts.length ≤ alphabet
  · rw [List.take_of_length_le hLen]
    exact hCover q hq hInit
  · have hLong : alphabet ≤ shifts.length := by omega
    by_contra hMiss
    have hPrefix (s : ℕ) (hs : s ∈ shifts.take alphabet) : accept s q = false :=
      Bool.eq_false_iff.mpr (fun ha => hMiss ⟨s,hs,ha⟩)
    let ix (i : Fin alphabet) : Fin shifts.length := ⟨i.val,i.isLt.trans_le hLong⟩
    let rank (i : Fin alphabet) : Fin alphabet := ⟨shifts.get (ix i),hShift (ix i)⟩
    have hPrefixGet (i : Fin alphabet) : shifts.get (ix i) ∈ shifts.take alphabet := by
      have hi : i.val < (shifts.take alphabet).length := by
        rw [List.length_take,min_eq_left hLong]; exact i.isLt
      simpa only [List.get_eq_getElem,List.getElem_take] using
        List.getElem_mem (l := shifts.take alphabet) hi
    obtain ⟨target,hTarget,hAccept⟩ := hCover q hq hInit
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp hTarget
    have hTargetBound : target < alphabet := ht ▸ hShift t
    have hLivePrefix (i : Fin alphabet) :
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q = true := by
      unfold oracleLightPhysicalRegionalLive
      rw [hInit,Bool.true_and,List.all_eq_true]
      intro s hs
      have hs' : s ∈ (shifts.take alphabet).take i.val := by
        rw [List.take_take,min_eq_left i.isLt.le]
        exact hs
      rw [hPrefix s (List.mem_of_mem_take hs')]
      rfl
    have hPositive (i : Fin alphabet) :
        0 < ((Finset.range count).filter fun r =>
          oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) r &&
            accept (rank i).val r).card := by
      apply lt_of_lt_of_le _ (hMax (ix i) target hTargetBound)
      apply Finset.card_pos.mpr
      refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,?_⟩⟩
      change (oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept target q) = true
      simp only [hLivePrefix i,hAccept,Bool.and_true]
    have hDistinct {i j : Fin alphabet} (hij : i < j) : rank i ≠ rank j := by
      intro he
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (hPositive j)
      have hBoth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hr).2
      have hi : i.val < (shifts.take j.val).length := by
        rw [List.length_take,min_eq_left (j.isLt.le.trans hLong)]
        exact hij
      have hMember : (rank i).val ∈ shifts.take j.val := by
        simpa only [rank,List.get_eq_getElem,List.getElem_take] using
          List.getElem_mem (l := shifts.take j.val) hi
      have hAll := (Bool.and_eq_true_iff.mp hBoth.1).2
      have hOff := List.all_eq_true.mp hAll _ hMember
      rw [he,hBoth.2] at hOff
      contradiction
    have hInjective : Function.Injective rank := by
      intro i j he
      rcases lt_trichotomy i j with hh | rfl | hh
      · exact (hDistinct hh he).elim
      · rfl
      · exact (hDistinct hh he.symm).elim
    have hSurjective := (Finite.injective_iff_surjective (f := rank)).mp hInjective
    obtain ⟨i,hi⟩ := hSurjective ⟨target,hTargetBound⟩
    have heq : shifts.get (ix i) = target := congrArg Fin.val hi
    exact hMiss ⟨target,heq ▸ hPrefixGet i,hAccept⟩

open Light in
/-- The concrete cover driver with its request test discharged by loaded catalog records. -/
theorem oracleLightPhysicalRegionalCoverLoaded_meets
    {d entry pRound pSelect pResidual pScores pScore pBest pTest pTable pXor M k
      dst active count records output rounds powers volume bits : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (block : ℕ → WalshBandBlock M k) (word : ℕ → Fin M → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (initial : ℕ → Bool) (ctx table : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hTableCode : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hXor : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d+6 < lim.depth)
    (hDst : dst+2^M ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hRecords : records+2*count ≤ lim.space)
    (hOutputDst : Apart output rounds dst (2^M)) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst (2^M) active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hPowersRegion : powers+M ≤ lim.space)
    (hCtxRegion : ∀ i < count, ctx i+3 ≤ lim.space)
    (hTableRegion : ∀ i < count, table i+2^M ≤ lim.space)
    (hReadOnly : ∀ j ∈ (Finset.range (2*count)).image (records+·) ∪
      (Finset.range M).image (powers+·) ∪
      (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
        (Finset.range (2^M)).image (table i+·)),
      Outside dst (2^M) j ∧ Outside active count j ∧ Outside output rounds j)
    (hPowerData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hCtxData : ∀ i < count, Seg μ (ctx i) [M,powers,table i])
    (hReqData : ∀ i < count, Seg μ (records+2*i) [(walshWordIndex M (word i)).val,ctx i])
    (hTableData : ∀ i < count, ∀ w : Fin M → Bool, μ (table i+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M w) 0)) :
    let decodeShift := fun rank : ℕ =>
      if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0
    let accept := fun rank i =>
      walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M (word i)) (decodeShift rank)
    0 < volume → volume ≤ 2^M → count < 2^bits →
    rounds = translationCoverRounds (2^M) volume bits →
    (∀ i < count, initial i = true →
      volume ≤ (Finset.univ.filter (fun rank : Fin (2^M) => accept rank.val i = true)).card) →
    let testTime := 80*M+115
    let roundTime := 2^M*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),active,count,records,output,rounds] μ
      (rounds*(roundTime+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = min (2^M) rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < 2^M) ∧
        (∀ i < count, initial i = true → ∃ rank ∈ shifts,
          walshRegionalTranslationGood Γ (block i) regions sites cap
            (walshVectorEquiv M (word i)) (decodeShift rank) = true) ∧
        (∀ i < count, out (active+i) = 0) ∧
        ∀ j, Outside dst (2^M) j → Outside active count j → Outside output rounds j → out j = μ j) := by
  intro decodeShift accept hVol hAV hCount hRounds hVolReq testTime roundTime
  refine (oracleLightPhysicalRegionalCoverConcrete_meets (d := d) (ctx := records) initial accept
    he hRoundCode hSelectCode hResidualCode hScoresCode hScoreCode hBestCode (by omega)
    (by positivity) hDst hActive hOutput hSpace (by omega) (by omega) hOutputDst hOutputActive
    hDstActive hInit ?_).mono le_rfl ?_
  · intro depth hd i hi rank hr mem hFrame
    let addr := (walshWordIndex M).symm ⟨rank,hr⟩
    have hShift : decodeShift rank = walshVectorEquiv M addr := by simp [decodeShift,hr,addr]
    have hRank : (walshWordIndex M (fun j => walshBitEquiv.symm (decodeShift rank j))).val = rank := by
      rw [hShift]
      have heq : (fun j => walshBitEquiv.symm (walshVectorEquiv M addr j)) = addr := by
        funext j
        exact walshBitEquiv.symm_apply_apply (addr j)
      rw [heq]
      simp [addr]
    have hKeep (j : ℕ) (hj : j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun s => (Finset.range 3).image (ctx s+·) ∪
          (Finset.range (2^M)).image (table s+·))) : mem j = μ j := by
      obtain ⟨ha,hb,hc⟩ := hReadOnly j hj
      exact hFrame j ha hb hc
    have hp (j : ℕ) (hj : j < M) : mem (powers+j) = ((2^j : ℕ) : ℤ) := by
      rw [hKeep _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))))]
      exact hPowerData j hj
    have hCtxKeep (j : ℕ) (hj : j < 3) : mem (ctx i+j) = μ (ctx i+j) :=
      hKeep _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩))
    have hReqRoom : records+2*i+2 ≤ lim.space := by omega
    have hRec : Seg mem (records+2*i) [(walshWordIndex M (word i)).val,ctx i] := by
      intro j hj
      have hj' : 2*i+j < 2*count := by simp at hj; omega
      rw [Nat.add_assoc,hKeep _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj')))),← Nat.add_assoc]
      exact hReqData i hi j hj
    have hTab (w : Fin M → Bool) : mem (table i+(walshWordIndex M w).val) =
        walshLocatorBitWord (walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M w) 0) := by
      rw [hKeep _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (walshWordIndex M w).isLt))⟩))]
      exact hTableData i hi w
    have hC0 : mem (ctx i) = (M : ℤ) := by
      simpa using (hCtxKeep 0 (by decide)).trans (hCtxData i hi 0 (by simp))
    have hC1 : mem (ctx i+1) = (powers : ℤ) := (hCtxKeep 1 (by decide)).trans (hCtxData i hi 1 (by simp))
    have hC2 : mem (ctx i+2) = (table i : ℤ) := (hCtxKeep 2 (by decide)).trans (hCtxData i hi 2 (by simp))
    have hRun := oracleLightPhysicalRegionalRequestLookup_meets (d := depth)
      Γ (block i) regions sites cap (word i) (decodeShift rank) hTestCode hTableCode hXor (by omega)
      hp hPowersRegion (hTableRegion i hi) (hCtxRegion i hi) hC0 hC1 hC2 hReqRoom hRec
      hTab hSpace hThree (by omega)
    rw [hRank] at hRun
    exact hRun

  · intro ret out h
    obtain ⟨hRet,shifts,hLen,hStored,hMax,hLive,hFrame⟩ := h
    have hCover := oracleLightPhysicalRegionalTrace_covers initial accept shifts hVol hAV hCount
      (hLen.trans hRounds) (fun i => (hStored i).2) hVolReq hMax
    have hPrefix := oracleLightPhysicalRegionalTrace_prefix_covers initial accept shifts
      (fun i => (hStored i).2) hMax hCover
    refine ⟨hRet,shifts.take (2^M),by rw [List.length_take,hLen],?_,hPrefix,?_,hFrame⟩
    · intro i
      have ht : (shifts.take (2^M)).length ≤ shifts.length := by
        rw [List.length_take]
        exact min_le_right _ _
      have hi : i.val < shifts.length := i.isLt.trans_le ht
      simpa only [List.get_eq_getElem,List.getElem_take] using hStored ⟨i.val,hi⟩
    intro i hi
    rw [hLive i hi]
    have hOff : oracleLightPhysicalRegionalLive initial accept shifts i = false := by
      cases he : initial i
      · simp [oracleLightPhysicalRegionalLive,he]
      · obtain ⟨rank,hMem,hYes⟩ := hCover i hi he
        have hAll : shifts.all (fun r => !(accept r i)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          have hh := List.all_eq_true.mp ht rank hMem
          simp [hYes] at hh
        simp [oracleLightPhysicalRegionalLive,hAll]
    rw [hOff]
    rfl

open Light in
/-- Run the loaded cover driver with the exact finite product volume. -/
theorem oracleLightPhysicalRegionalProductCoverLoaded_meets
    {d entry pRound pSelect pResidual pScores pScore pBest pTest pTable pXor M k
      dst active count records output rounds powers volume bits : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {I : Type*} [Fintype I] [DecidableEq I] {m o : I → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (o i)) ≃ Fin k)
    (ep : (Σ i, Fin (m i+o i)) ≃ Fin (M+k))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (o i)))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (o i))
    (hGood : ∀ i q, q ∈ localCatalog i → binaryLocatorGood (pair i) q = true)
    (block : ℕ → WalshBandBlock M k) (word : ℕ → Fin M → Bool)
    (cap : I → ℕ)
    (hCatalog : ∀ i < count, block i ∈ oracleLightProductCatalog em ek ep localCatalog)
    (hCount : count < 2^bits)
    (hVolume : volume = ∏ i, binaryBallVolume (m i) (cap i))
    (hRounds : rounds = translationCoverRounds (2^M) volume bits)
    (initial : ℕ → Bool) (ctx table : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hTableCode : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hXor : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d+6 < lim.depth)
    (hDst : dst+2^M ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hRecords : records+2*count ≤ lim.space)
    (hOutputDst : Apart output rounds dst (2^M)) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst (2^M) active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hPowersRegion : powers+M ≤ lim.space)
    (hCtxRegion : ∀ i < count, ctx i+3 ≤ lim.space)
    (hTableRegion : ∀ i < count, table i+2^M ≤ lim.space)
    (hReadOnly : ∀ j ∈ (Finset.range (2*count)).image (records+·) ∪
      (Finset.range M).image (powers+·) ∪
      (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
        (Finset.range (2^M)).image (table i+·)),
      Outside dst (2^M) j ∧ Outside active count j ∧ Outside output rounds j)
    (hPowerData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hCtxData : ∀ i < count, Seg μ (ctx i) [M,powers,table i])
    (hReqData : ∀ i < count, Seg μ (records+2*i) [(walshWordIndex M (word i)).val,ctx i])
    (hTableData : ∀ i < count, ∀ w : Fin M → Bool, μ (table i+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood (oracleLightProductLocatorMatrices em ek ep pair).1
        (block i) Finset.univ (oracleLightProductRegionSites ep) cap (walshVectorEquiv M w) 0)) :
    let decodeShift := fun rank : ℕ =>
      if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0
    let testTime := 80*M+115
    let roundTime := 2^M*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),active,count,records,output,rounds] μ
      (rounds*(roundTime+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = min (2^M) rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < 2^M) ∧
        (∀ i < count, initial i = true → ∃ rank ∈ shifts,
          walshRegionalTranslationGood (oracleLightProductLocatorMatrices em ek ep pair).1
        (block i) Finset.univ (oracleLightProductRegionSites ep) cap
            (walshVectorEquiv M (word i)) (decodeShift rank) = true) ∧
        (∀ i < count, out (active+i) = 0) ∧
        ∀ j, Outside dst (2^M) j → Outside active count j → Outside output rounds j → out j = μ j) := by
  have hM : M = ∑ i, m i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr em).symm
  have hPos : 0 < volume := by
    rw [hVolume]
    exact Finset.prod_pos (fun _ _ => binaryBallVolume_pos _ _)
  have hBound : volume ≤ 2^M := by
    rw [hVolume, hM, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => binaryBallVolume_le _ _)
  refine oracleLightPhysicalRegionalCoverLoaded_meets
    (oracleLightProductLocatorMatrices em ek ep pair).1 block word
    Finset.univ (oracleLightProductRegionSites ep) cap initial ctx table
    he hRoundCode hSelectCode hResidualCode hScoresCode hScoreCode hBestCode hTestCode
    hTableCode hXor hDepth hDst hActive hOutput hSpace hThree hRecords hOutputDst
    hOutputActive hDstActive hInit hPowersRegion hCtxRegion hTableRegion hReadOnly
    hPowerData hCtxData hReqData hTableData hPos hBound hCount hRounds ?_
  intro i hi _
  have hv := (oracleLightProductCatalog_packedVolume em ek ep localCatalog pair hGood
    (hCatalog i hi) cap (walshVectorEquiv M (word i))).2.2
  rw [hVolume]
  exact le_of_eq (by simpa only [dif_pos (Fin.isLt _)] using hv.symm)

open Light in
/-- Enumerate all packed addresses of one catalog block. Every request
record points to the same context of that block. -/
def oracleLightPhysicalRegionalRequestRecordsBody : Stmt :=
  .for 3 (v 1)
    (.store (v 0 +' k 2 *' v 3) (v 3) ;;
      .store (v 0 +' k 2 *' v 3 +' k 1) (v 2)) ;;
  .set 0 (v 1)

open Light in
theorem oracleLightPhysicalRegionalRequestRecords_meets
    {d entry dst alphabet ctx : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDst : dst+2*alphabet ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [dst,alphabet,ctx] μ (65*alphabet+20)
      (fun ret out => ret = (alphabet : ℤ) ∧
        (∀ i < alphabet, Seg out (dst+2*i) [i,ctx]) ∧ SameOutside μ out dst (2*alphabet)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+2*i) [i,ctx]) ∧ SameOutside μ mem dst (2*alphabet)
  have hCount : (alphabet : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRequestRecordsBody
  refine Ends.next (65*alphabet+10) (Ends.forScratch [] inv alphabet 55
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    have hRange := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hRange
    light_store (dst+2*j) (j : ℤ)
    light_store (dst+2*j+1) (ctx : ℤ)
    let next := Function.update (Function.update mem (dst+2*j) (j : ℤ)) (dst+2*j+1) (ctx : ℤ)
    change inv (j+1) next
    refine ⟨?_,(hInv.2.write (by unfold Outside; omega) _).write (by unfold Outside; omega) _⟩
    intro i hi offset hOffset
    have hO : offset < 2 := by simpa using hOffset
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
    · change next (dst+2*i+offset) = _
      unfold next
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hInv.1 i hlt offset hOffset
    · interval_cases offset
      · change next (dst+2*i) = (i : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+2*i+1) = (ctx : ℤ)
        exact Function.update_self ..
  · intro _ _ h
    exact Ends.setTo (alphabet : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Write the rectangular catalog-by-address request inventory in block
order. The block contexts occupy equally spaced records. -/
def oracleLightPhysicalRegionalCatalogRequestsBody (pRecords : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pRecords [v 0 +' (k 2 *' v 1) *' v 5,v 1,v 3 +' v 4 *' v 5] 6) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogRequests_meets
    {d entry pRecords dst blocks M contexts stride : ℕ} {lim : Limits}
    {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogRequestsBody pRecords))
    (hRecords : P[pRecords]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDepth : d < lim.depth)
    (hRoom : dst+2*2^M*blocks ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hContext : contexts+stride*blocks ≤ lim.space)
    (hTwo : 2 ≤ lim.word) (hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),blocks,contexts,stride] μ
      (blocks*(65*2^M+90)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool,
          Seg out (dst+2*(2^M*b+(walshWordIndex M w).val)) [(walshWordIndex M w).val,contexts+stride*b]) ∧
        SameOutside μ out dst (2*2^M*blocks)) := by
  let width : ℕ := 2*2^M
  let base (b : ℕ) := dst+width*b
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ i < 2^M, Seg mem (base b+2*i) [i,contexts+stride*b]) ∧
    SameOutside μ mem dst (width*blocks)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogRequestsBody
  refine Ends.next (blocks*(65*2^M+90)+15)
    (Ends.forScratch [6] inv blocks (65*2^M+80)
      ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hBlocks ?_) ?_
  · intro b loc mem hb hInv
    have hW := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hb)
    have hS := Nat.mul_le_mul_left stride hb.le
    rw [Nat.mul_succ] at hW
    have hBase : base b+width ≤ lim.space := by
      change dst+width*b+width ≤ lim.space
      change dst+width*blocks ≤ lim.space at hRoom
      omega
    have hCtx : ((contexts+stride*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hAddr : ((base b : ℕ) : ℤ) = (dst : ℤ)+(2*(2 : ℤ)^M)*b := by
      simp [base,width]
    have hCall := oracleLightPhysicalRegionalRequestRecords_meets (d := d+1)
      (μ := mem) (alphabet := 2^M) (dst := base b) (ctx := contexts+stride*b)
      hRecords hBase hSpace hCtx hTwo
    have hWidthWord : (2 * (2 : ℤ)^M) ≤ lim.word := by exact_mod_cast hStep
    have hPowNonneg : 0 ≤ (2 : ℤ)^M := by positivity
    have hOffsetNonneg : 0 ≤ 2*(2 : ℤ)^M*(b : ℤ) := by positivity
    have hOffsetWord : 2*(2 : ℤ)^M*(b : ℤ) ≤ lim.word := by omega
    have hPowWord : ((2^M : ℕ) : ℤ) ≤ lim.word := by omega
    light_call hCall using hAddr,base,width,hWidthWord,hPowWord with ret out hPost
    obtain ⟨_,hNew,hFrame⟩ := hPost
    refine ⟨?_,?_⟩
    · intro j hj i hi
      obtain hj' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · intro offset ho
        have hoff : offset < 2 := by simpa using ho
        have hBefore := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hj')
        rw [Nat.mul_succ] at hBefore
        change out (base j+2*i+offset) = _
        have hOut : Outside (base b) width (base j+2*i+offset) := by
          dsimp [base]
          unfold Outside
          have hInner : 2*i+offset < width := by dsimp [width]; omega
          omega
        rw [hFrame _ hOut]
        exact hInv.1 j hj' i hi offset ho
      · exact hNew i hi
    · intro x hx
      have hOutside : Outside (base b) width x := by
        dsimp [base]
        unfold Outside at hx ⊢
        omega
      exact (hFrame _ hOutside).trans (hInv.2 x hx)
  · intro loc mem hInv
    refine Ends.setTo 0 ⟨rfl,?_,hInv.2⟩ (by light_side) (by light_time)
    intro b hb w
    have hr := hInv.1 b hb (walshWordIndex M w).val (walshWordIndex M w).isLt
    have hEq : base b+2*(walshWordIndex M w).val =
        dst+2*(2^M*b+(walshWordIndex M w).val) := by
      simp [base,width,Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]
    rw [hEq] at hr
    exact hr
  · light_time
  · light_time

open Light in
/-- Publish one three-word lookup context per catalog block. The table
entries occupy consecutive equal-width slabs. -/
def oracleLightPhysicalRegionalLookupContextsBody : Stmt :=
  .for 6 (v 1)
    (.store (v 0 +' k 3 *' v 6) (v 2) ;;
      .store (v 0 +' k 3 *' v 6 +' k 1) (v 3) ;;
      .store (v 0 +' k 3 *' v 6 +' k 2) (v 4 +' v 5 *' v 6)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalLookupContexts_meets
    {d entry dst count M powers tables : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightPhysicalRegionalLookupContextsBody)
    (hDst : dst+3*count ≤ lim.space)
    (hTable : tables+2^M*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hM : (M : ℤ) ≤ lim.word) (hP : (powers : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word) :
    Meets lim P entry d [dst,count,M,powers,tables,((2^M : ℕ) : ℤ)] μ (95*count+20)
      (fun ret out => ret = 0 ∧
        (∀ b < count, Seg out (dst+3*b) [M,powers,tables+2^M*b]) ∧
        SameOutside μ out dst (3*count)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, Seg mem (dst+3*b) [M,powers,tables+2^M*b]) ∧ SameOutside μ mem dst (3*count)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalLookupContextsBody
  refine Ends.next (95*count+10) (Ends.forScratch [] inv count 85
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hInv
    have hR := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hR
    have hTableIndex := Nat.mul_le_mul_left (2^M) hj.le
    have hz : ((tables+2^M*j : ℕ) : ℤ) = (tables : ℤ)+(2 : ℤ)^M*j := by simp
    have hOffset : 0 ≤ (2 : ℤ)^M*(j : ℤ) := by positivity
    have hOffsetWord : (2 : ℤ)^M*(j : ℤ) ≤ lim.word := by
      have hh : ((2^M*j : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    light_store (dst+3*j) (M : ℤ)
    light_store (dst+3*j+1) (powers : ℤ)
    light_store (dst+3*j+2) ((tables+2^M*j : ℕ) : ℤ) using hz
    let next := Function.update (Function.update (Function.update mem (dst+3*j) (M : ℤ))
      (dst+3*j+1) (powers : ℤ)) (dst+3*j+2) ((tables+2^M*j : ℕ) : ℤ)
    change inv (j+1) next
    refine ⟨?_,((hInv.2.write (by unfold Outside; omega) _).write
      (by unfold Outside; omega) _).write (by unfold Outside; omega) _⟩
    intro b hb offset ho
    have hoff : offset < 3 := by simpa using ho
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hb
    · change next (dst+3*b+offset) = _
      unfold next
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hInv.1 b hlt offset ho
    · interval_cases offset
      · change next (dst+3*b) = (M : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+3*b+1) = (powers : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+3*b+2) = ((tables+2^M*b : ℕ) : ℤ)
        exact Function.update_self ..
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build every block's acceptance table. All calls share decoder scratch
and receive their own six-word evaluator context. -/
def oracleLightPhysicalRegionalCatalogTablesBody (pBuild : ℕ) : Stmt :=
  .for 4 (v 2)
    (.call pBuild [v 0 +' v 1 *' v 4,v 1,k 1,k 0,v 3 +' k 6 *' v 4] 5) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogTables_meets
    {d entry pBuild tables blocks M contexts scratch fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (accept : ℕ → (Fin M → Bool) → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hDepth : d < lim.depth)
    (hTables : tables+2^M*blocks ≤ lim.space)
    (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word)
    (hBuild : ∀ b < blocks, ∀ mem,
      (∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pBuild (d+1) [((tables+2^M*b : ℕ) : ℤ),((2^M : ℕ) : ℤ),1,0,
        ((contexts+6*b : ℕ) : ℤ)] mem fuel
        (fun _ out =>
          (∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
            walshLocatorBitWord (accept b w)) ∧
          ∀ x, Outside (tables+2^M*b) (2^M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [tables,((2^M : ℕ) : ℤ),blocks,contexts] μ (blocks*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (accept b w)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → out x = μ x) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ w : Fin M → Bool, mem (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (accept b w)) ∧
    ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogTablesBody
  refine Ends.next (blocks*(fuel+60)+15)
    (Ends.forScratch [5] inv blocks (fuel+50)
      ⟨by omega,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hBlocks ?_) ?_
  · intro b loc mem hb hInv
    have hW := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hW
    have hLe : (2^M : ℕ)*b ≤ 2^M*blocks := Nat.mul_le_mul_left _ hb.le
    have hTableOffset : ((2^M*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hPowZ : (0 : ℤ) ≤ (2 : ℤ)^M := by positivity
    have hOffsetZ : 0 ≤ (2 : ℤ)^M*(b : ℤ) := by positivity
    have hOffsetWord : (2 : ℤ)^M*(b : ℤ) ≤ lim.word := by exact_mod_cast hTableOffset
    have hTableAddr : ((tables+2^M*b : ℕ) : ℤ) = (tables : ℤ)+(2 : ℤ)^M*b := by simp
    light_call (hBuild b hb mem hInv.2) using hTableAddr with ret out hPost
    obtain ⟨hNew,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro j hj w
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · let i := (walshWordIndex M w).val
        have hi : i < 2^M := (walshWordIndex M w).isLt
        have hBefore := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        have hTableOut : Outside (tables+2^M*b) (2^M) (tables+2^M*j+i) := by
          unfold Outside
          omega
        have hScratchOut : Outside scratch M (tables+2^M*j+i) := by
          unfold Apart at hApart
          unfold Outside
          omega
        change out (tables+2^M*j+i) = _
        rw [hKeep _ hTableOut hScratchOut]
        exact hInv.1 j hlt w
      · exact hNew w
    · intro x ht hs
      have hout : Outside (tables+2^M*b) (2^M) x := by
        unfold Outside at ht ⊢
        omega
      exact (hKeep x hout hs).trans (hInv.2 x ht hs)
  · intro _ _ hInv
    exact Ends.setTo 0 ⟨rfl,hInv⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build the catalog of acceptance tables with the concrete per-block
builder. The inverse matrices, retained masks and cap records are input
segments furnished by catalog preparation. -/
theorem oracleLightPhysicalRegionalCatalogTablesConcrete_meets
    {d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M k tables blocks contexts scratch powers count : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (B : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (matrix rows : ℕ → ℕ) (mask : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hBuild : P[pBuild]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+4 < lim.depth)
    (hGood : ∀ b < blocks, goodRestriction (binaryLocatorIndex M k (Q b)) Γ = true)
    (hInverse : ∀ b < blocks, ∀ z, (walshInnerRestriction Γ (Q b)) *ᵥ (B b *ᵥ z) = z)
    (hTables : tables+2^M*blocks ≤ lim.space) (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hMatrix : ∀ b < blocks, matrix b+M*M ≤ lim.space)
    (hRows : ∀ b < blocks, rows b+2*count ≤ lim.space)
    (hMask : ∀ b < blocks, ∀ r < count, mask b r+M ≤ lim.space)
    (hKeep : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = matrix b ∧ len = M*M) ∨ (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ b < blocks, ∀ i j : Fin M, μ (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ))
    (hCtxData : ∀ b < blocks, Seg μ (contexts+6*b) [scratch,powers,M,matrix b,count,rows b])
    (hMaskData : ∀ b < blocks, ∀ r < count, ∀ j : Fin M, μ (mask b r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r)))
    (hRecords : ∀ b < blocks, ∀ r < count, Seg μ (rows b+2*r) [mask b r,cap r])
    (hCap : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    let fuel := 2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25
    Meets lim P entry d [tables,((2^M : ℕ) : ℤ),blocks,contexts] μ (blocks*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) (Finset.range count) sites cap
            (walshVectorEquiv M w) 0)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  refine oracleLightPhysicalRegionalCatalogTables_meets (scratch := scratch) _ he (by omega)
    hTables hContexts hApart hSpace hWidth hBlocks hSix ?_
  intro b hb mem hFrame
  let dst := tables+2^M*b
  let ctx := contexts+6*b
  have hTbl := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hb)
  have hCtx := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at hTbl hCtx
  have hTbl' : dst+2^M ≤ tables+2^M*blocks := by dsimp [dst]; omega
  have hCtx' : ctx+6 ≤ contexts+6*blocks := by dsimp [ctx]; omega
  have hShrink {a n c m : ℕ} (h : Apart a n c m) {a' n' : ℕ}
      (hL : a ≤ a') (hR : a'+n' ≤ a+n) : Apart a' n' c m := by
    unfold Apart at h ⊢
    omega
  have hSym {a n c m : ℕ} (h : Apart a n c m) : Apart c m a n := by
    unfold Apart at *
    omega
  have hDstKeep {base len : ℕ} (h : Apart tables (2^M*blocks) base len) :
      Apart dst (2^M) base len := hShrink h (by dsimp [dst]; omega) hTbl'
  have hRead {base len : ℕ} (h : Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
      (j : ℕ) (hj : j < len) : mem (base+j) = μ (base+j) := by
    obtain ⟨hd,hs⟩ := h
    unfold Apart at hd hs
    exact hFrame _ (by unfold Outside; omega) (by unfold Outside; omega)
  have hp := hKeep powers M (Or.inl ⟨rfl,rfl⟩)
  have hc := hKeep contexts (6*blocks) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hm := hKeep (matrix b) (M*M) (Or.inr (Or.inr ⟨b,hb,Or.inl ⟨rfl,rfl⟩⟩))
  have hr := hKeep (rows b) (2*count) (Or.inr (Or.inr ⟨b,hb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
  have hMaskKeep (r : ℕ) (hr' : r < count) := hKeep (mask b r) M
    (Or.inr (Or.inr ⟨b,hb,Or.inr (Or.inr ⟨r,hr',rfl,rfl⟩)⟩))
  have hPow (i : ℕ) (hi : i < M) := (hRead hp i hi).trans (hPowData i hi)
  have hMat (i j : Fin M) : mem (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ) := by
    have hBound : M*(i.val+1) ≤ M*M := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm M i.val] at hBound
    have hj := j.isLt
    rw [Nat.add_assoc,hRead hm _ (by omega),← Nat.add_assoc]
    exact hMatrixData b hb i j
  have hCtxData' : Seg mem ctx [scratch,powers,M,matrix b,count,rows b] := by
    intro j hj
    have hj' : j < 6 := by simpa using hj
    change mem (contexts+6*b+j) = _
    rw [Nat.add_assoc,hRead hc _ (by omega),← Nat.add_assoc]
    exact hCtxData b hb j hj
  have hMaskData' (r : ℕ) (hr' : r < count) (j : Fin M) :=
    (hRead (hMaskKeep r hr') j.val j.isLt).trans (hMaskData b hb r hr' j)
  have hRecords' (r : ℕ) (hr' : r < count) : Seg mem (rows b+2*r) [mask b r,cap r] := by
    intro j hj
    have hj' : j < 2 := by simpa using hj
    rw [Nat.add_assoc,hRead hr _ (by omega),← Nat.add_assoc]
    exact hRecords b hb r hr' j hj
  exact oracleLightPhysicalRegionalBuildTable_meets (d := d+1) (ctx := ctx) Γ (Q b) (B b)
    sites (mask b) cap hBuild hEval hCaps hCount (by omega) hDecoder hFactors hFactor hConvert hRank hRow
    (hGood b hb) (hInverse b hb) hPowers (hMatrix b hb) hp.2 hm.2 hPow hMat hCtxData' hMaskData'
    hRecords' hCap hScratch (hRows b hb) (hCtx'.trans hContexts) hr.2
    (hSym (hShrink (hSym hc.2) (by dsimp [ctx]; omega) hCtx')) (hMask b hb)
    (fun r hr' => (hMaskKeep r hr').2) hSpace hSix hWidth (by omega) (by have := hMatrix b hb; omega)
    (hTbl'.trans hTables) (hDstKeep hApart) (hSym (hShrink (hSym (hDstKeep hc.1))
      (by dsimp [ctx]; omega) hCtx')) (hDstKeep hr.1) (hDstKeep hp.1) (hDstKeep hm.1)
    (fun r hr' => hDstKeep (hMaskKeep r hr').1)

open Light in
/-- Publish acceptance tables in the geometric region numbering. -/
theorem oracleLightPhysicalRegionalCatalogTablesNumbered_meets
    {d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M k tables blocks contexts scratch powers count : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (B : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    {I : Type*} [Fintype I] (numbering : Fin count ≃ I)
    (geometricSites : I → Finset (Fin (M+k))) (geometricCap : I → ℕ)
    (hSitesNumbered : ∀ i : Fin count, sites i.val = geometricSites (numbering i))
    (hCapsNumbered : ∀ i : Fin count, cap i.val = geometricCap (numbering i))
    (matrix rows : ℕ → ℕ) (mask : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hBuild : P[pBuild]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+4 < lim.depth)
    (hGood : ∀ b < blocks, goodRestriction (binaryLocatorIndex M k (Q b)) Γ = true)
    (hInverse : ∀ b < blocks, ∀ z, (walshInnerRestriction Γ (Q b)) *ᵥ (B b *ᵥ z) = z)
    (hTables : tables+2^M*blocks ≤ lim.space) (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hMatrix : ∀ b < blocks, matrix b+M*M ≤ lim.space)
    (hRows : ∀ b < blocks, rows b+2*count ≤ lim.space)
    (hMask : ∀ b < blocks, ∀ r < count, mask b r+M ≤ lim.space)
    (hKeep : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = matrix b ∧ len = M*M) ∨ (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ b < blocks, ∀ i j : Fin M, μ (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ))
    (hCtxData : ∀ b < blocks, Seg μ (contexts+6*b) [scratch,powers,M,matrix b,count,rows b])
    (hMaskData : ∀ b < blocks, ∀ r < count, ∀ j : Fin M, μ (mask b r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r)))
    (hRecords : ∀ b < blocks, ∀ r < count, Seg μ (rows b+2*r) [mask b r,cap r])
    (hCap : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    let fuel := 2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25
    Meets lim P entry d [tables,((2^M : ℕ) : ℤ),blocks,contexts] μ (blocks*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) Finset.univ geometricSites geometricCap
            (walshVectorEquiv M w) 0)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  refine (oracleLightPhysicalRegionalCatalogTablesConcrete_meets Γ Q B sites cap matrix rows mask
    he hBuild hEval hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hDepth hGood
    hInverse hTables hContexts hApart hScratch hPowers hMatrix hRows hMask hKeep hPowData
    hMatrixData hCtxData hMaskData hRecords hCap hSpace hWidth hBlocks hSix).mono le_rfl ?_
  intro ret out h
  refine ⟨h.1, ?_, h.2.2⟩
  intro b hb w
  rw [← oracleLightRegionalTranslationGood_of_numbering numbering Γ (Q b)
    geometricSites geometricCap sites cap hSitesNumbered hCapsNumbered]
  exact h.2.1 b hb w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- Bound the actual loaded cover clock for the rectangular
catalog-by-address inventory. The catalog can be bounded by all subsets
of the rounded witness width, so no entropy estimate is needed here. -/
theorem oracleLightPhysicalRegionalCoverClock_le
    {M k blocks rounds K L : ℕ} (hL : 1 ≤ L) (hM : M ≤ L)
    (hDim : M+k ≤ 11*M) (hBlocks : blocks ≤ 2^(M+k)) (hRounds : rounds ≤ K*L) :
    let A : ℕ := 2^M
    let count := blocks*A
    let testTime := 80*M+115
    let roundTime := A*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    rounds*(roundTime+40)+25 ≤ 1000*(K+1)*A^13*L^2 := by
  intro A count testTime roundTime
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hA12 : 1 ≤ A^12 := Nat.one_le_pow _ _ hA
  have hA13 : 1 ≤ A^13 := Nat.one_le_pow _ _ hA
  have hCount : count ≤ A^12 := by
    calc
      _ ≤ 2^(M+k)*A := Nat.mul_le_mul_right _ hBlocks
      _ ≤ 2^(11*M)*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hDim)
      _ = _ := by dsimp [A]; rw [← pow_add,← pow_mul]; congr 1; omega
  have hTest1 : testTime+85 ≤ 285*L := by dsimp [testTime]; omega
  have hTest2 : testTime+90 ≤ 285*L := by dsimp [testTime]; omega
  have hTerm1 : count*(testTime+85)+105 ≤ 390*A^12*L := by
    have h := Nat.mul_le_mul hCount hTest1
    have hOne : 105 ≤ 105*A^12*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 105 hA12) hL
    calc
      _ ≤ A^12*(285*L)+105*A^12*L := Nat.add_le_add h hOne
      _ = _ := by ring
  have hTerm2 : count*(testTime+90)+25 ≤ 310*A^12*L := by
    have h := Nat.mul_le_mul hCount hTest2
    have hOne : 25 ≤ 25*A^12*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 25 hA12) hL
    calc
      _ ≤ A^12*(285*L)+25*A^12*L := Nat.add_le_add h hOne
      _ = _ := by ring
  have hLift : A^12 ≤ A^13 := by
    rw [pow_succ A 12]
    simpa using Nat.mul_le_mul_left (A^12) hA
  have hRound : roundTime+40 ≤ 880*A^13*L := by
    have hConst : 180 ≤ 180*A^13*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 180 hA13) hL
    calc
      _ ≤ A*(390*A^12*L)+310*A^13*L+180*A^13*L := by
        dsimp only [roundTime]
        have ht := Nat.mul_le_mul_left A hTerm1
        have hs := hTerm2.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 310 hLift))
        omega
      _ = _ := by rw [pow_succ A 12]; ring
  have hL2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hConst : 25 ≤ 25*A^13*L^2 := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 25 hA13) hL2
  calc
    _ ≤ (K*L)*(880*A^13*L)+25*A^13*L^2 :=
      Nat.add_le_add (Nat.mul_le_mul hRounds hRound) hConst
    _ = (880*K+25)*(A^13*L^2) := by ring
    _ ≤ (1000*(K+1))*(A^13*L^2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The native fast-branch guard supplies a polynomial bound on the
packed alphabet even after rounding the base-four logarithm. -/
theorem oracleLightPhysicalRegionalAlphabet_pow_le {n s p : ℕ}
    (hPos : 0 < s*p) (hFast : (s*p)^4 ≤ n) :
    (2^Nat.clog 4 (s*p))^13 ≤ 65536*n^2 := by
  let M := Nat.clog 4 (s*p)
  change ((2 : ℕ)^M)^13 ≤ _
  have h4 : (4 : ℕ)^M ≤ 4*(s*p) := by
    by_cases hM : M = 0
    · rw [hM,pow_zero]
      omega
    · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 4)
        (show 1 < s*p by
          by_contra h
          exact hM (Nat.clog_of_right_le_one (by omega) 4))
      change 4^(M-1) < s*p at hp
      calc
        _ = 4*4^(M-1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hp.le
  have h8 : ((2 : ℕ)^M)^8 ≤ 256*n := by
    calc
      _ = (4^M)^4 := by
        rw [← pow_mul (2 : ℕ) M 8, ← pow_mul (4 : ℕ) M 4]
        change 2^(M*8) = ((2 : ℕ)^2)^(M*4)
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ (4*(s*p))^4 := Nat.pow_le_pow_left h4 _
      _ = 256*(s*p)^4 := by rw [mul_pow]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hFast
  calc
    _ ≤ ((2 : ℕ)^M)^16 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ = (((2 : ℕ)^M)^8)^2 := (pow_mul ((2 : ℕ)^M) 8 2)
    _ ≤ (256*n)^2 := Nat.pow_le_pow_left h8 _
    _ = _ := by rw [mul_pow]; norm_num

/-- Charge acceptance-table construction, request materialization and
lookup contexts with the same polynomial envelope as the cover loop. -/
theorem oracleLightPhysicalRegionalSetupClock_le
    {M k blocks regions R L : ℕ} (hL : 1 ≤ L) (hM : M ≤ L)
    (hDim : M+k ≤ 11*M) (hBlocks : blocks ≤ 2^(M+k)) (hRegions : regions ≤ R) :
    let A : ℕ := 2^M
    let tableFuel := A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)+25
    blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) ≤
      (1240+185*R)*A^12*L^2 := by
  intro A tableFuel
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hAL : 1 ≤ A^12 := Nat.one_le_pow _ _ hA
  have hL2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hLL : L ≤ L^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hb : blocks*A ≤ A^12 := by
    calc
      _ ≤ 2^(M+k)*A := Nat.mul_le_mul_right _ hBlocks
      _ ≤ 2^(11*M)*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hDim)
      _ = _ := by dsimp [A]; rw [← pow_add,← pow_mul]; congr 1; omega
  have hDecode : walshInverseDecodeTime M ≤ 650*L^2 := by
    have hSquare : M*M ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul hM hM
    unfold walshInverseDecodeTime walshLocatorRankTime walshLocatorParityRowTime
    have hExpand : M*(60*M+20+55) = 60*(M*M)+75*M := by ring
    rw [hExpand]
    omega
  have hRegion : regions*(walshRegionalCountTime M+110) ≤ (185*R)*L^2 := by
    have hCount : walshRegionalCountTime M+110 ≤ 185*L := by
      unfold walshRegionalCountTime
      omega
    calc
      _ ≤ R*(185*L) := Nat.mul_le_mul hRegions hCount
      _ = (185*R)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hLL
  have hCharge : walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185 ≤
      (835+185*R)*L^2 := by
    have hc := Nat.mul_le_mul_left 185 hL2
    calc
      _ ≤ 650*L^2+(185*R)*L^2+185*L^2 := Nat.add_le_add (Nat.add_le_add hDecode hRegion) (by simpa using hc)
      _ = _ := by ring
  have hBlocks' : blocks ≤ A^12 := by
    have hh : blocks ≤ blocks*A := by simpa using Nat.mul_le_mul_left blocks hA
    exact hh.trans hb
  have hMain : blocks*(A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)) ≤
      (835+185*R)*A^12*L^2 := by
    calc
      _ = (blocks*A)*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185) := by ring
      _ ≤ A^12*((835+185*R)*L^2) := Nat.mul_le_mul hb hCharge
      _ = _ := by ring
  have hExtra : 270*blocks+65*(blocks*A)+70 ≤ 405*A^12*L^2 := by
    have hc := Nat.mul_le_mul_left 70 hAL
    calc
      _ ≤ 270*A^12+65*A^12+70*A^12 := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 270 hBlocks')
          (Nat.mul_le_mul_left 65 hb)) (by simpa using hc)
      _ = 405*A^12 := by ring
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (405*A^12) hL2
  have hExpand :
      blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) =
        blocks*(A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185))+
          (270*blocks+65*(blocks*A)+70) := by dsimp only [tableFuel]; ring
  rw [hExpand]
  calc
    _ ≤ (835+185*R)*A^12*L^2+405*A^12*L^2 := Nat.add_le_add hMain hExtra
    _ = (1240+185*R)*A^12*L^2 := by ring

/-- The verified table, request, context and cover loops together fit
a quadratic input-size bound times a squared logarithm. The parameters
R and K bound the region count and the rounds per logarithmic unit. -/
theorem oracleLightPhysicalRegionalPlannerClock_le
    {n s p k blocks regions rounds R K : ℕ}
    (hPos : 0 < s*p) (hFast : (s*p)^4 ≤ n)
    (hDim : Nat.clog 4 (s*p)+k ≤ 11*Nat.clog 4 (s*p))
    (hBlocks : blocks ≤ 2^(Nat.clog 4 (s*p)+k)) (hRegions : regions ≤ R)
    (hRounds : rounds ≤ K*(Nat.log 2 n+1)) :
    let M := Nat.clog 4 (s*p)
    let A : ℕ := 2^M
    let count := blocks*A
    let tableFuel := A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)+25
    let roundTime := A*(count*(80*M+200)+105)+100+(count*(80*M+205)+25)+40
    blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) +
      (rounds*(roundTime+40)+25) ≤
      65536*(1240+185*R+1000*(K+1))*n^2*(Nat.log 2 n+1)^2 := by
  intro M A count tableFuel roundTime
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos hPos) hFast
  have hsp : s*p ≤ n := by
    have hh : s*p ≤ (s*p)^4 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hPos (by decide : 1 ≤ 4))
    exact hh.trans hFast
  have hM : M ≤ L := by
    change Nat.clog 4 (s*p) ≤ L
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    calc
      s*p ≤ n := hsp
      _ ≤ 2^L := by dsimp [L]; exact Nat.lt_pow_succ_log_self (by decide) n |>.le
      _ ≤ 4^L := Nat.pow_le_pow_left (by decide) _
  have hSetup := oracleLightPhysicalRegionalSetupClock_le hL hM hDim hBlocks hRegions
  have hCover := oracleLightPhysicalRegionalCoverClock_le hL hM hDim hBlocks hRounds
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hLift : A^12 ≤ A^13 := by
    rw [pow_succ A 12]
    simpa using Nat.mul_le_mul_left (A^12) hA
  have hAlphabet : A^13 ≤ 65536*n^2 := oracleLightPhysicalRegionalAlphabet_pow_le hPos hFast
  change blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) ≤
    (1240+185*R)*A^12*L^2 at hSetup
  change rounds*(roundTime+40)+25 ≤ 1000*(K+1)*A^13*L^2 at hCover
  calc
    _ ≤ (1240+185*R)*A^12*L^2+1000*(K+1)*A^13*L^2 := Nat.add_le_add hSetup hCover
    _ ≤ (1240+185*R)*A^13*L^2+1000*(K+1)*A^13*L^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLift)) _
    _ = (1240+185*R+1000*(K+1))*A^13*L^2 := by ring
    _ ≤ (1240+185*R+1000*(K+1))*(65536*n^2)*L^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAlphabet)
    _ = _ := by change _ = 65536*(1240+185*R+1000*(K+1))*n^2*L^2; ring

/-- Over the binary field, an inverse entry is one determinant of a
column replacement. This lets catalog preparation reuse the verified
determinant program for inverse construction. -/
def oracleLightPhysicalRegionalInverse {M : ℕ} (A : Matrix (Fin M) (Fin M) (ZMod 2)) :
    Matrix (Fin M) (Fin M) (ZMod 2) :=
  Matrix.of fun i j => (A.updateCol i (Pi.single j 1)).det

theorem oracleLightPhysicalRegionalInverse_right {M : ℕ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (hA : IsUnit A) :
    ∀ z, A *ᵥ (oracleLightPhysicalRegionalInverse A *ᵥ z) = z := by
  have hDetUnit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hDet : A.det = 1 := by
    have hn := hDetUnit.ne_zero
    generalize A.det = x at hn ⊢
    fin_cases x
    · change (0 : ZMod 2) ≠ 0 at hn
      exact (hn rfl).elim
    · rfl
  have hProduct : A * oracleLightPhysicalRegionalInverse A = 1 := by
    ext i j
    have hCramer := congrFun (Matrix.mulVec_cramer A (Pi.single j 1)) i
    rw [hDet,one_smul] at hCramer
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply] at hCramer
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa [oracleLightPhysicalRegionalInverse,Pi.single_apply,eq_comm] using hCramer
  intro z
  rw [Matrix.mulVec_mulVec,hProduct,Matrix.one_mulVec]

theorem oracleLightPhysicalRegionalInverse_entry {M : ℕ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M) :
    (if (A.updateCol i (Pi.single j 1)).det = 0 then (0 : ℤ) else 1) =
      ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) := by
  change _ = (((A.updateCol i (Pi.single j 1)).det).val : ℤ)
  generalize (A.updateCol i (Pi.single j 1)).det = x
  fin_cases x <;> decide

open Light in
/-- Once a replacement matrix is loaded into the determinant's work
arena, its return value is exactly the requested inverse entry. -/
theorem oracleLightPhysicalRegionalInverseEntry_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M)
    (he : P[entry]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+3 < lim.depth) (hRoom : base+M*M+M ≤ lim.space)
    (hScratch : scratch+M ≤ lim.space) (hApart : Apart base (M*M) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base (A.updateCol i (Pi.single j 1))) :
    Meets lim P entry d [base,M,scratch] μ (selectorGoodBinaryDeterminantTime M) (fun ret out =>
      ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
      ∀ z, Outside base (M*M) z → Outside scratch M z → out z = μ z) := by
  exact (selectorGoodBinaryDeterminant_meets _ he hStage hFind hChooseSwap hSwap hCopy
    hEliminate hAdd hDepth hRoom hScratch hApart hSpace hOne hLoad).mono le_rfl
      (fun _ _ h => ⟨h.1.trans (oracleLightPhysicalRegionalInverse_entry A i j),h.2⟩)

open Light in
/-- Replace one column of a copied matrix by a standard basis vector. -/
def oracleLightPhysicalRegionalBasisColumnBody : Stmt :=
  .for 4 (v 1)
    (.ite (v 4 =' v 3)
      (.store (v 0 +' v 4 *' v 1 +' v 2) (k 1))
      (.store (v 0 +' v 4 *' v 1 +' v 2) (k 0))) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalBasisColumn_meets
    {lim : Limits} {P : Program} {d entry base M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (col basis : Fin M)
    (he : P[entry]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hRoom : base+M*M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,M,col.val,basis.val] μ (65*M+20)
      (fun ret out => ret = 0 ∧
        SelectorGoodBinaryMatrixLoaded out base (A.updateCol col (Pi.single basis 1)) ∧
        SameOutside μ out base (M*M)) := by
  let value (r : ℕ) : ℤ := if r = basis.val then 1 else 0
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r c : Fin M, mem (base+r.val*M+c.val) =
      if r.val < j ∧ c = col then value r.val else ((A r c).val : ℤ)) ∧
    SameOutside μ mem base (M*M)
  have hM : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M col.isLt.pos
    omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalBasisColumnBody
  refine Ends.next (65*M+10) (Ends.forScratch [] inv M 55 ?_ ?_ ?_
    (by intros; light_side) (by simp) (by simp) hM ?_) ?_
  · exact ⟨by simpa [SelectorGoodBinaryMatrixLoaded] using hLoad,SameOn.refl⟩
  · intro j loc mem hj hInv
    have hRowEnd (r : ℕ) (hr : r < M) : r*M+M ≤ M*M := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hr
    have hBound := hRowEnd j hj
    have hCol := col.isLt
    have hBasis := basis.isLt
    have hc (r c : Fin M) :
        base+r.val*M+c.val = base+j*M+col.val ↔ r.val = j ∧ c = col := by
      constructor
      · intro heq
        have hr : r.val = j := by
          by_contra hne
          obtain hlt | hgt := lt_or_gt_of_ne hne
          · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_mul] at hh
            have := c.isLt
            omega
          · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_mul] at hh
            omega
        have hMul := congrArg (fun t : ℕ => t*M) hr
        exact ⟨hr,Fin.ext (by change c.val = col.val; omega)⟩
      · rintro ⟨hr,rfl⟩
        rw [hr]
    have hStep : inv (j+1) (Function.update mem (base+j*M+col.val) (value j)) := by
      refine ⟨?_,hInv.2.write (by unfold Outside; omega) _⟩
      intro r c
      by_cases hNew : r.val = j ∧ c = col
      · rw [(hc r c).mpr hNew,Function.update_self]
        rw [if_pos ⟨by omega,hNew.2⟩,hNew.1]
      · rw [Function.update_of_ne (fun h => hNew ((hc r c).mp h)),hInv.1]
        have hSame : (r.val < j+1 ∧ c = col) ↔ (r.val < j ∧ c = col) := by
          constructor
          · rintro ⟨hr,hcol⟩
            exact ⟨by have := fun h => hNew ⟨h,hcol⟩; omega,hcol⟩
          · exact fun h => ⟨by omega,h.2⟩
        simp only [hSame]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have hjb : j = basis.val := by simpa [Cond.Holds,Expr.val,frame] using h
      exact Ends.storeTo (base+j*M+col.val) 1 (by simpa [value,hjb] using hStep)
        (by light_side) (by light_time)
    · intro h
      have hjb : j ≠ basis.val := by simpa [Cond.Holds,Expr.val,frame] using h
      exact Ends.storeTo (base+j*M+col.val) 0 (by simpa [value,hjb] using hStep)
        (by light_side) (by light_time)
  · intro _ mem hInv
    refine Ends.setTo 0 ⟨rfl,?_,hInv.2⟩ (by light_side) (by light_time)
    intro r c
    change mem (base+r.val*M+c.val) = _
    rw [hInv.1]
    by_cases h : c = col
    · subst c
      simp [r.isLt,value,Matrix.updateCol_apply,Pi.single_apply,Fin.ext_iff,eq_comm]
      split <;> rfl
    · simp [h,Matrix.updateCol_apply]
  · light_time
  · light_time

open Light in
/-- Prepare a Cramer matrix without mutating the catalog restriction. -/
def oracleLightPhysicalRegionalCramerPrepareBody (pCopy pBasis : ℕ) : Stmt :=
  .call pCopy [v 0,v 1,v 2 *' v 2] 5 ;;
  .call pBasis [v 1,v 2,v 3,v 4] 0

open Light in
theorem oracleLightPhysicalRegionalCramerPrepare_meets
    {lim : Limits} {P : Program} {d entry pCopy pBasis src dst M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (col basis : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hCopy : P[pCopy]? = some copyBody)
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDepth : d < lim.depth) (hSrc : src+M*M ≤ lim.space)
    (hDst : dst+M*M ≤ lim.space) (hApart : Apart src (M*M) dst (M*M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ src A) :
    Meets lim P entry d [src,dst,M,col.val,basis.val] μ (copyTime (M*M)+65*M+65)
      (fun ret out => ret = 0 ∧
        SelectorGoodBinaryMatrixLoaded out dst (A.updateCol col (Pi.single basis 1)) ∧
        SameOutside μ out dst (M*M)) := by
  have hWidth : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M col.isLt.pos
    omega
  have hi := col.isLt
  have hj := basis.isLt
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCramerPrepareBody
  refine Ends.callToThen (copy_meets (d := d+1) hCopy hSpace hSrc hDst hApart) ?_
    (by light_side) hDepth (by light_time)
  intro ret mem ⟨hCopyData,hFrame⟩
  have hLoaded : SelectorGoodBinaryMatrixLoaded mem dst A := by
    intro i j
    have hRow := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRow
    have hEnd : i.val*M+j.val < M*M := by have := j.isLt; omega
    rw [Nat.add_assoc,hCopyData _ hEnd,← Nat.add_assoc]
    exact hLoad i j
  have hRewrite := oracleLightPhysicalRegionalBasisColumn_meets (d := d+1) A col basis hBasis
    hDst hSpace hOne hLoaded
  exact Ends.callTo hRewrite (fun _ _ h => ⟨h.1,h.2.1,
    fun x hx => (h.2.2 x hx).trans (hFrame x hx)⟩) (by light_side) hDepth (by light_time)

open Light in
/-- Compute an inverse entry from the original loaded restriction. -/
def oracleLightPhysicalRegionalComputeInverseEntryBody (pPrepare pDet : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .call pDet [v 1,v 2,v 5] 0

open Light in
theorem oracleLightPhysicalRegionalComputeInverseEntry_meets
    {lim : Limits} {P : Program} {d entry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      src base scratch M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+4 < lim.depth) (hRoom : base+M*M+M ≤ lim.space)
    (hScratch : scratch+M ≤ lim.space) (hApart : Apart base (M*M) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : src+M*M ≤ lim.space) (hSep : Apart src (M*M) base (M*M))
    (hLoad : SelectorGoodBinaryMatrixLoaded μ src A) :
    Meets lim P entry d [src,base,M,i.val,j.val,scratch] μ
      (copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120) (fun ret out =>
      ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
      ∀ z, Outside base (M*M) z → Outside scratch M z → out z = μ z) := by
  have hWidth : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M i.isLt.pos
    omega
  have hi := i.isLt
  have hj := j.isLt
  have hRun := oracleLightPhysicalRegionalCramerPrepare_meets (d := d+1) A i j
    hPrep hCopy hBasis (by omega) hSrc (by omega) hSep hSpace hOne hLoad
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalComputeInverseEntryBody
  light_call hRun with ret mem hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  have hEntry := oracleLightPhysicalRegionalInverseEntry_meets (d := d+1) A i j
    hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hRoom hScratch
    hApart hSpace hOne hData
  exact Ends.callTo hEntry (fun _ _ h => ⟨h.1,
    fun z hz hs => (h.2 z hz hs).trans (hFrame z hz)⟩)
    (by light_side) (by omega) (by light_time)

open Light in
/-- Publish one row of inverse entries into a row-major output slab. -/
def oracleLightPhysicalRegionalInverseRowBody (pEntry : ℕ) : Stmt :=
  .for 6 (v 3)
    (.call pEntry [v 1,v 2,v 3,v 4,v 6,v 5] 7 ;;
      .store (v 0 +' v 6) (v 7)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalInverseRow_meets
    {lim : Limits} {P : Program} {d entry pEntry dst src work scratch M fuel : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2)) (row : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hDepth : d < lim.depth) (hDst : dst+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : (src : ℤ) ≤ lim.word) (hWork : (work : ℤ) ≤ lim.word)
    (hScratch : (scratch : ℤ) ≤ lim.word)
    (hApartWork : Apart dst M work (M*M)) (hApartScratch : Apart dst M scratch M)
    (hEntry : ∀ j : Fin M, ∀ mem,
      (∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pEntry (d+1) [src,work,M,row.val,j.val,scratch] mem fuel
        (fun ret out => ret = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ) ∧
          ∀ x, Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,row.val,scratch] μ (M*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin M, out (dst+j.val) = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ)) ∧
        ∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin M, j.val < k → mem (dst+j.val) = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ)) ∧
    ∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  have hRow : row.val < M := row.isLt
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalInverseRowBody
  refine Ends.next (M*(fuel+60)+15) (Ends.forScratch [7] inv M (fuel+50)
    ⟨by omega,fun _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    let col : Fin M := ⟨j,hj⟩
    let v : ℤ := ((oracleLightPhysicalRegionalInverse A row col).val : ℤ)
    have hV : 0 ≤ v ∧ v ≤ lim.word := by
      have h := (oracleLightPhysicalRegionalInverse A row col).val_lt
      change (oracleLightPhysicalRegionalInverse A row col).val < 2 at h
      dsimp only [v]
      omega
    have hRun := hEntry col mem hm.2
    change Meets lim P pEntry (d+1) [src,work,M,row.val,j,scratch] mem fuel
      (fun ret out => ret = v ∧ _) at hRun
    light_call hRun with ret out hPost
    obtain ⟨hr,hKeep⟩ := hPost
    subst ret
    light_store (dst+j) v
    change inv (j+1) (Function.update out (dst+j) v)
    refine ⟨?_,?_⟩
    · intro c hc
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp hc
      · rw [Function.update_of_ne (by omega),hKeep _ ?_ ?_,hm.1 c hlt]
        · unfold Apart at hApartWork; unfold Outside; have := c.isLt; omega
        · unfold Apart at hApartScratch; unfold Outside; have := c.isLt; omega
      · have he' : c = col := Fin.ext heq
        subst c
        exact Function.update_self ..
    · intro x hd hw hs
      rw [Function.update_of_ne (by unfold Outside at hd; omega),hKeep _ hw hs,hm.2 _ hd hw hs]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Assemble every row using a shared determinant work area. -/
def oracleLightPhysicalRegionalInverseMatrixBody (pRow : ℕ) : Stmt :=
  .for 5 (v 3)
    (.call pRow [v 0 +' v 5 *' v 3,v 1,v 2,v 3,v 5,v 4] 6) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalInverseMatrix_meets
    {lim : Limits} {P : Program} {d entry pRow pEntry dst src work scratch M fuel : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hDepth : d+1 < lim.depth) (hDst : dst+M*M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : (src : ℤ) ≤ lim.word) (hWork : (work : ℤ) ≤ lim.word)
    (hScratch : (scratch : ℤ) ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hApartWork : Apart dst (M*M) work (M*M)) (hApartScratch : Apart dst (M*M) scratch M)
    (hEntry : ∀ i j : Fin M, ∀ mem,
      (∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pEntry (d+2) [src,work,M,i.val,j.val,scratch] mem fuel
        (fun ret out => ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
          ∀ x, Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,scratch] μ (M*(M*(fuel+60)+80)+25)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (oracleLightPhysicalRegionalInverse A) ∧
        ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i j : Fin M, i.val < k → mem (dst+i.val*M+j.val) =
      ((oracleLightPhysicalRegionalInverse A i j).val : ℤ)) ∧
    ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalInverseMatrixBody
  refine Ends.next (M*(M*(fuel+60)+80)+15)
    (Ends.forScratch [6] inv M (M*(fuel+60)+70)
      ⟨by omega,fun _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi hm
    let row : Fin M := ⟨i,hi⟩
    have hEnd := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hEnd
    have hWork' : Apart (dst+i*M) M work (M*M) := by
      unfold Apart at hApartWork ⊢; omega
    have hScratch' : Apart (dst+i*M) M scratch M := by
      unfold Apart at hApartScratch ⊢; omega
    have hRun := oracleLightPhysicalRegionalInverseRow_meets (d := d+1)
      (dst := dst+i*M) A row hRowCode (by omega) (by omega) hSpace hOne hSrc hWork hScratch
      hWork' hScratch' (fun j m hm' =>
        hEntry row j m fun x hd hw hs => (hm' x (by unfold Outside at hd ⊢; omega) hw hs).trans (hm.2 x hd hw hs))
    light_call hRun using row with ret out hPost
    obtain ⟨_,hValues,hFrame⟩ := hPost
    refine ⟨?_,?_⟩
    · intro r c hr
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp hr
      · have hBefore := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hBefore
        have hc := c.isLt
        change out (dst+r.val*M+c.val) = _
        rw [hFrame _ (by unfold Outside; omega)
          (by unfold Apart at hApartWork; unfold Outside; omega)
          (by unfold Apart at hApartScratch; unfold Outside; omega)]
        exact hm.1 r c hlt
      · have he' : r = row := Fin.ext heq
        subst r
        exact hValues c
    · intro x hd hw hs
      exact (hFrame x (by unfold Outside at hd ⊢; omega) hw hs).trans (hm.2 x hd hw hs)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i j => h.1 i j i.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build the binary inverse from its loaded restriction without assuming
an entry evaluator. -/
theorem oracleLightPhysicalRegionalInverseMatrixConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+6 < lim.depth) (hDst : dst+M*M ≤ lim.space) (hSrc : src+M*M ≤ lim.space)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M) work (M*M)) (hDstScratch : Apart dst (M*M) scratch M)
    (hSrcDst : Apart src (M*M) dst (M*M)) (hSrcWork : Apart src (M*M) work (M*M))
    (hSrcScratch : Apart src (M*M) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hA : SelectorGoodBinaryMatrixLoaded μ src A) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    Meets lim P entry d [dst,src,work,M,scratch] μ (M*(M*(fuel+60)+80)+25)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (oracleLightPhysicalRegionalInverse A) ∧
        ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  refine oracleLightPhysicalRegionalInverseMatrix_meets (d := d) A he hRowCode (by omega)
    hDst hSpace hOne (by omega) (by omega) (by omega) hWidth hDstWork hDstScratch ?_
  intro i j mem hFrame
  have hData : SelectorGoodBinaryMatrixLoaded mem src A := by
    intro r c
    have hBound := Nat.mul_le_mul_right M (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at hBound
    have hc := c.isLt
    rw [hFrame _ (by unfold Apart at hSrcDst; unfold Outside; omega)
      (by unfold Apart at hSrcWork; unfold Outside; omega)
      (by unfold Apart at hSrcScratch; unfold Outside; omega)]
    exact hA r c
  exact oracleLightPhysicalRegionalComputeInverseEntry_meets (d := d+2) A i j
    hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega)
    hWork hScratch hWorkScratch hSpace hOne hSrc hSrcWork hData

open Light in
/-- Invert a contiguous catalog of loaded binary restrictions into
equally spaced output matrices. -/
def oracleLightPhysicalRegionalCatalogInversesBody (pInverse : ℕ) : Stmt :=
  .set 6 (v 3 *' v 3) ;;
  .for 7 (v 5)
    (.call pInverse [v 0 +' v 6 *' v 7,v 1 +' v 6 *' v 7,v 2,v 3,v 4] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogInverses_meets
    {lim : Limits} {P : Program} {d entry pInverse dst src work scratch M blocks fuel : ℕ}
    {μ : ℕ → ℤ} (A : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hDepth : d < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M))
    (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hWork : work+M*M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hWidth : (M : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hInverse : ∀ b < blocks, ∀ mem,
      (∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pInverse (d+1) [((dst+M*M*b : ℕ) : ℤ),((src+M*M*b : ℕ) : ℤ),work,M,scratch]
        mem fuel (fun ret out => ret = 0 ∧
          SelectorGoodBinaryMatrixLoaded out (dst+M*M*b) (oracleLightPhysicalRegionalInverse (A b)) ∧
          ∀ x, Outside (dst+M*M*b) (M*M) x → Outside work (M*M) x →
            Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,scratch,blocks] μ (blocks*(fuel+65)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (A b))) ∧
        ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [dst,src,work,M,scratch,blocks,((M*M : ℕ) : ℤ),j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, SelectorGoodBinaryMatrixLoaded mem (dst+M*M*b)
      (oracleLightPhysicalRegionalInverse (A b))) ∧
    ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogInversesBody
  refine Ends.next 8 (Ends.setVal (((M*M : ℕ) : ℤ)) ?_ (by light_side [Nat.cast_mul]) (by light_time))
    (by light_time)
  refine Ends.next (blocks*(fuel+65)+15)
    (Ends.for inv blocks (fuel+55) ?_ ?_ ?_ ?_ hBlocks ?_) ?_
  · refine ⟨μ,0,?_,by omega,fun _ _ _ _ => rfl⟩
    congr 1
    funext j
    change Function.update (Function.update (frame [↑dst,↑src,↑work,↑M,↑scratch,↑blocks]) 6
      ((M*M : ℕ) : ℤ)) 7 0 j =
      frame [↑dst,↑src,↑work,↑M,↑scratch,↑blocks,↑(M*M),↑(0 : ℕ),0] j
    by_cases h7 : j = 7
    · subst j; rfl
    by_cases h6 : j = 6
    · subst j; simp [frame]
    rw [Function.update_of_ne h7,Function.update_of_ne h6]
    by_cases hj : j < 9
    · interval_cases j <;> simp_all [frame]
    · simp [frame,show 6 ≤ j by omega,show 9 ≤ j by omega]
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hOffset : ((M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hOffsetExpanded : (M : ℤ)*M*b ≤ lim.word := by exact_mod_cast hOffset
    have hOffsetNonneg : 0 ≤ (M : ℤ)*M*b := by positivity
    have hLoc (x : ℕ) : ((x+M*M*b : ℕ) : ℤ) = (x : ℤ)+(M : ℤ)*M*b := by simp
    have hDWord : (dst : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      rw [← hLoc]; omega
    have hSWord : (src : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      rw [← hLoc]; omega
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    refine Ends.callTo (hInverse b hb mem hFrame) ?_
      (by light_side [state,hLoc,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [state,setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · intro i j
        have hij := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hij
        have hj := j.isLt
        have ha' := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at ha'
        change out (dst+M*M*a+i.val*M+j.val) = _
        rw [hKeep _
          (by unfold Outside; omega)
          (by unfold Apart at hDstWork; unfold Outside; omega)
          (by unfold Apart at hDstScratch; unfold Outside; omega)]
        exact hPrev a hlt i j
      · exact hData
    · intro x hd hw hs
      exact (hKeep x (by unfold Outside at hd ⊢; omega) hw hs).trans (hFrame x hd hw hs)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Build the catalog of inverses using the concrete matrix routine. -/
theorem oracleLightPhysicalRegionalCatalogInversesConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M blocks : ℕ}
    {μ : ℕ → ℤ} (A : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+7 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hA : ∀ b < blocks, SelectorGoodBinaryMatrixLoaded μ (src+M*M*b) (A b)) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    Meets lim P entry d [dst,src,work,M,scratch,blocks] μ (blocks*(M*(M*(fuel+60)+80)+90)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (A b))) ∧
        ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  have hCall := oracleLightPhysicalRegionalCatalogInverses_meets (d := d) (work := work)
    (scratch := scratch) A he (by omega) hDst hSrc hSpace hDstWork hDstScratch (by omega)
    hScratch hWidth hBlocks (by omega) (fun b hb mem hFrame => by
      have hBound := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
      rw [Nat.mul_succ] at hBound
      have hData : SelectorGoodBinaryMatrixLoaded mem (src+M*M*b) (A b) := by
        intro r c
        have hRowEnd := Nat.mul_le_mul_right M (Nat.succ_le_of_lt r.isLt)
        rw [Nat.succ_mul] at hRowEnd
        have hc := c.isLt
        rw [hFrame _ (by unfold Apart at hSrcDst; unfold Outside; omega)
          (by unfold Apart at hSrcWork; unfold Outside; omega)
          (by unfold Apart at hSrcScratch; unfold Outside; omega)]
        exact hA b hb r c
      have hDst' : Apart (dst+M*M*b) (M*M) work (M*M) := by
        unfold Apart at hDstWork ⊢; omega
      have hDstS' : Apart (dst+M*M*b) (M*M) scratch M := by
        unfold Apart at hDstScratch ⊢; omega
      have hSrcD' : Apart (src+M*M*b) (M*M) (dst+M*M*b) (M*M) := by
        unfold Apart at hSrcDst ⊢; omega
      have hSrcW' : Apart (src+M*M*b) (M*M) work (M*M) := by
        unfold Apart at hSrcWork ⊢; omega
      have hSrcS' : Apart (src+M*M*b) (M*M) scratch M := by
        unfold Apart at hSrcScratch ⊢; omega
      exact oracleLightPhysicalRegionalInverseMatrixConcrete_meets (d := d+1) (A b)
        hInverse hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) (by omega) (by omega) hWork hScratch hSpace hOne hWidth
        hDst' hDstS' hSrcD' hSrcW' hSrcS' hWorkScratch hData)
  exact hCall.mono (by
    change blocks*(M*(M*(fuel+60)+80)+25+65)+40 ≤ _
    rw [show M*(M*(fuel+60)+80)+25+65 = M*(M*(fuel+60)+80)+90 by omega])
    (fun _ _ h => h)

open Light in
/-- Invert the restrictions before building their acceptance tables. -/
def oracleLightPhysicalRegionalInverseTablesBody (pInverses pTables : ℕ) : Stmt :=
  .call pInverses [v 4,v 5,v 6,v 7,v 8,v 2] 9 ;;
  .call pTables [v 0,v 1,v 2,v 3] 0

open Light in
theorem oracleLightPhysicalRegionalInverseTables_meets
    {d entry pInverses pTables pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M k tables blocks contexts scratch powers count matrices src work invScratch invTime : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (rows : ℕ → ℕ) (mask : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseTablesBody pInverses pTables))
    (hTablesCode : P[pTables]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hBuild : P[pBuild]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+5 < lim.depth)
    (hGood : ∀ b < blocks, goodRestriction (binaryLocatorIndex M k (Q b)) Γ = true)
    (hMatrices : matrices+M*M*blocks ≤ lim.space)
    (hSrc : (src : ℤ) ≤ lim.word) (hWork : (work : ℤ) ≤ lim.word)
    (hInvScratch : (invScratch : ℤ) ≤ lim.word)
    (hInverses : Meets lim P pInverses (d+1) [matrices,src,work,M,invScratch,blocks] μ invTime
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (matrices+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside matrices (M*M*blocks) x → Outside work (M*M) x →
          Outside invScratch M x → out x = μ x))
    (hTables : tables+2^M*blocks ≤ lim.space) (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hRows : ∀ b < blocks, rows b+2*count ≤ lim.space)
    (hMask : ∀ b < blocks, ∀ r < count, mask b r+M ≤ lim.space)
    (hKeep : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = matrices+M*M*b ∧ len = M*M) ∨ (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
    (hKeepInv : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart matrices (M*M*blocks) base len ∧ Apart work (M*M) base len ∧ Apart invScratch M base len)
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hCtxData : ∀ b < blocks, Seg μ (contexts+6*b) [scratch,powers,M,matrices+M*M*b,count,rows b])
    (hMaskData : ∀ b < blocks, ∀ r < count, ∀ j : Fin M, μ (mask b r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r)))
    (hRecords : ∀ b < blocks, ∀ r < count, Seg μ (rows b+2*r) [mask b r,cap r])
    (hCap : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    let fuel := 2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25
    Meets lim P entry d
      [tables,((2^M : ℕ) : ℤ),blocks,contexts,matrices,src,work,M,invScratch] μ
      (invTime+blocks*(fuel+60)+85)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) (Finset.range count) sites cap
            (walshVectorEquiv M w) 0)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x →
          Outside matrices (M*M*blocks) x → Outside work (M*M) x →
          Outside invScratch M x → out x = μ x) := by
  intro fuel
  have hWidthM : (M : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalInverseTablesBody
  light_call hInverses with ret mid hp
  obtain ⟨_,hMatricesLoaded,hInvFrame⟩ := hp
  let matrix (b : ℕ) := matrices+M*M*b
  let B (b : ℕ) := oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b))
  have hMatrixRoom (b : ℕ) (hb : b < blocks) : matrix b+M*M ≤ lim.space := by
    have hBound := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBound
    dsimp [matrix]
    omega
  have hRight (b : ℕ) (hb : b < blocks) (z : Fin M → ZMod 2) :
      (walshInnerRestriction Γ (Q b)) *ᵥ (B b *ᵥ z) = z := by
    apply oracleLightPhysicalRegionalInverse_right
    change IsUnit (binaryColumnSplit (binaryLocatorIndex M k (Q b)) Γ).1
    simpa only [goodRestriction,decide_eq_true_eq] using hGood b hb
  have hRead {base len : ℕ} (h : Apart matrices (M*M*blocks) base len ∧
      Apart work (M*M) base len ∧ Apart invScratch M base len)
      (i : ℕ) (hi : i < len) : mid (base+i) = μ (base+i) := by
    obtain ⟨h1,h2,h3⟩ := h
    unfold Apart at h1 h2 h3
    exact hInvFrame _ (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)
  have hP (i : ℕ) (hi : i < M) :=
    (hRead (hKeepInv powers M (Or.inl ⟨rfl,rfl⟩)) i hi).trans (hPowData i hi)
  have hC (b : ℕ) (hb : b < blocks) : Seg mid (contexts+6*b) [scratch,powers,M,matrix b,count,rows b] := by
    intro i hi
    have hi' : i < 6 := by simpa using hi
    rw [Nat.add_assoc,hRead (hKeepInv contexts (6*blocks) (Or.inr (Or.inl ⟨rfl,rfl⟩))) _
      (by omega),← Nat.add_assoc]
    exact hCtxData b hb i hi
  have hMask' (b : ℕ) (hb : b < blocks) (r : ℕ) (hr : r < count) (j : Fin M) :=
    (hRead (hKeepInv (mask b r) M (Or.inr (Or.inr ⟨b,hb,Or.inr ⟨r,hr,rfl,rfl⟩⟩)))
      j.val j.isLt).trans (hMaskData b hb r hr j)
  have hR (b : ℕ) (hb : b < blocks) (r : ℕ) (hr : r < count) :
      Seg mid (rows b+2*r) [mask b r,cap r] := by
    intro j hj
    have hj' : j < 2 := by simpa using hj
    rw [Nat.add_assoc,hRead (hKeepInv (rows b) (2*count) (Or.inr (Or.inr ⟨b,hb,Or.inl ⟨rfl,rfl⟩⟩))) _
      (by omega),← Nat.add_assoc]
    exact hRecords b hb r hr j hj
  have hBuildTables := oracleLightPhysicalRegionalCatalogTablesConcrete_meets (d := d+1)
    Γ Q B sites cap matrix rows mask hTablesCode hBuild hEval hCaps hCount hDecoder hFactors hFactor
    hConvert hRank hRow (by omega) hGood hRight hTables hContexts hApart hScratch hPowers
    hMatrixRoom hRows hMask hKeep hP hMatricesLoaded hC hMask' hR hCap hSpace hWidth hBlocks hSix
  exact Ends.callTo hBuildTables (fun _ _ h => ⟨h.1,h.2.1,
    fun x ht hs hm hw hi => (h.2.2 x ht hs).trans (hInvFrame x hm hw hi)⟩)
    (by light_side) (by omega) (by light_time [fuel])

open Light in
/-- The additional inversion pass has polynomial work per catalog
block, with degree five in the number of retained coordinates. -/
theorem oracleLightPhysicalRegionalInverseClock_le {M blocks L : ℕ}
    (hL : 1 ≤ L) (hM : M+1 ≤ L) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    blocks*(M*(M*(fuel+60)+80)+90)+40 ≤ 1200*(blocks+1)*L^5 := by
  intro fuel
  have hPow (e : ℕ) : 1 ≤ L^e := Nat.one_le_pow _ _ hL
  have hMon (a b : ℕ) (h : a ≤ b) : L^a ≤ L^b := Nat.pow_le_pow_right hL h
  have hD : selectorGoodBinaryDeterminantTime M ≤ 700*L^3 :=
    (selectorGoodBinaryDeterminantTime_le M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _))
  have hSquare : M*M ≤ L^3 := by
    calc
      _ ≤ L*L := Nat.mul_le_mul (by omega) (by omega)
      _ = L^2 := (pow_two L).symm
      _ ≤ _ := hMon 2 3 (by decide)
  have hLinear : M ≤ L^3 := (show M ≤ L by omega).trans (by simpa only [pow_one] using hMon 1 3 (by decide))
  have hFuel : fuel+60 ≤ 967*L^3 := by
    dsimp only [fuel]
    unfold copyTime
    have h1 := Nat.mul_le_mul_left 16 hSquare
    have h2 := Nat.mul_le_mul_left 65 hLinear
    have h3 := Nat.mul_le_mul_left 186 (hPow 3)
    omega
  have hRow : M*(fuel+60)+80 ≤ 1047*L^4 := by
    have h1 := Nat.mul_le_mul (show M ≤ L by omega) hFuel
    have hc := Nat.mul_le_mul_left 80 (hPow 4)
    calc
      _ ≤ L*(967*L^3)+80*L^4 := Nat.add_le_add h1 (by simpa using hc)
      _ = _ := by ring
  have hBlock : M*(M*(fuel+60)+80)+90 ≤ 1137*L^5 := by
    have h1 := Nat.mul_le_mul (show M ≤ L by omega) hRow
    have hc := Nat.mul_le_mul_left 90 (hPow 5)
    calc
      _ ≤ L*(1047*L^4)+90*L^5 := Nat.add_le_add h1 (by simpa using hc)
      _ = _ := by ring
  calc
    _ ≤ blocks*(1137*L^5)+40*L^5 :=
      Nat.add_le_add (Nat.mul_le_mul_left blocks hBlock) (by simpa using Nat.mul_le_mul_left 40 (hPow 5))
    _ = (1137*blocks+40)*L^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

open Light in
/-- Materialize the retained restriction of every catalog block using
the existing row-major selected-column reader. -/
def oracleLightPhysicalRegionalRestrictionsBody (pRestrict : ℕ) : Stmt :=
  .set 6 (v 2 *' v 2) ;;
  .for 7 (v 5)
    (.call pRestrict [v 0,v 1,v 2,v 3 +' v 1 *' v 7,v 4 +' v 6 *' v 7] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalRestrictions_meets
    {lim : Limits} {P : Program} {d entry pRestrict pRow source ordered dst M k blocks : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDepth : d+1 < lim.depth)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hDst : dst+M*M*blocks ≤ lim.space)
    (hSourceSep : Apart dst (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart dst (M*M*blocks) ordered ((M+k)*blocks))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hM : (M : ℤ) ≤ lim.word) (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hSites : ∀ b < blocks, ∀ j : Fin M, μ (ordered+(M+k)*b+j.val) =
      ((binaryLocatorIndex M k (Q b)) (.inl j)).val) :
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,dst,blocks] μ
      (blocks*(selectorGoodRestrictionTime M+65)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
        SameOutside μ out dst (M*M*blocks)) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [source,((M+k : ℕ) : ℤ),M,ordered,dst,blocks,((M*M : ℕ) : ℤ),j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, SelectorGoodBinaryMatrixLoaded mem (dst+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
    SameOutside μ mem dst (M*M*blocks)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRestrictionsBody
  refine Ends.next 8 (Ends.setVal (((M*M : ℕ) : ℤ)) ?_ (by light_side [Nat.cast_mul]) (by light_time))
    (by light_time)
  refine Ends.next (blocks*(selectorGoodRestrictionTime M+65)+15)
    (Ends.for inv blocks (selectorGoodRestrictionTime M+55)
      ?_ ?_ ?_ ?_ hBlocks ?_) ?_
  · refine ⟨μ,0,?_,by omega,SameOn.refl⟩
    congr 1
    funext j
    change Function.update (Function.update (frame [↑source,↑(M+k),↑M,↑ordered,↑dst,↑blocks]) 6
      ((M*M : ℕ) : ℤ)) 7 0 j =
      frame [↑source,↑(M+k),↑M,↑ordered,↑dst,↑blocks,↑(M*M),↑(0 : ℕ),0] j
    by_cases h7 : j = 7
    · subst j; rfl
    by_cases h6 : j = 6
    · subst j; simp [frame]
    rw [Function.update_of_ne h7,Function.update_of_ne h6]
    by_cases hj : j < 9
    · interval_cases j <;> simp_all [frame]
    · simp [frame,show 6 ≤ j by omega,show 9 ≤ j by omega]
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hSiteBound := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hSiteBound
    have hDstRoom : dst+M*M*b+M*M ≤ lim.space := by omega
    have hSiteRoom : ordered+(M+k)*b+M ≤ lim.space := by omega
    have hSourceSep' : Apart (dst+M*M*b) (M*M) source (M*(M+k)) := by
      unfold Apart at hSourceSep ⊢; omega
    have hSiteSep : Apart (dst+M*M*b) (M*M) (ordered+(M+k)*b) M := by
      unfold Apart at hOrderSep ⊢; omega
    have hMatrix (i : Fin M) (j : Fin (M+k)) :
        mem (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ) := by
      have hRowEnd := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hRowEnd
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hSourceSep; unfold Outside; omega)]
      exact hΓ i j
    have hSiteData (j : Fin M) : mem (ordered+(M+k)*b+j.val) =
        ((binaryLocatorIndex M k (Q b)) (.inl j)).val := by
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hOrderSep; unfold Outside; omega)]
      exact hSites b hb j
    have hCall := selectorGoodRestriction_meets (d := d+1) Γ
      (fun j => (binaryLocatorIndex M k (Q b)) (.inl j))
      hRestrict hRow (by omega) hSpace hOne hCols hSource hDstRoom hSiteRoom
      hSourceSep' hSiteSep hMatrix hSiteData
    have hD : (dst : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      have hh : ((dst+M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hS : (ordered : ℤ)+((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have hh : ((ordered+(M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hDO : (M : ℤ)*M*b ≤ lim.word := by
      have hh : ((M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hSO : ((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have hh : (((M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hDON : 0 ≤ (M : ℤ)*M*b := by positivity
    have hSON : 0 ≤ ((M+k : ℕ) : ℤ)*b := by positivity
    have hS' : (ordered : ℤ)+(M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hS
    have hSO' : (M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hSO
    have hSON' : 0 ≤ (M+k : ℤ)*b := by positivity
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    refine Ends.callTo hCall ?_ (by light_side [state,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · intro i j
        have hij := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hij
        have hj := j.isLt
        have hBefore := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        change out (dst+M*M*a+i.val*M+j.val) = _
        rw [hKeep _ (by unfold Outside; omega)]
        exact hPrev a hlt i j
      · exact hData
    · intro x hx
      exact (hKeep x (by unfold Outside at hx ⊢; omega)).trans (hFrame x hx)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Hand the freshly materialized catalog restrictions to the native
inversion pass. -/
def oracleLightPhysicalRegionalRestrictInvertBody (pRestrict pInvert : ℕ) : Stmt :=
  .call pRestrict [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pInvert [v 6,v 4,v 7,v 2,v 8,v 5] 0

open Light in
theorem oracleLightPhysicalRegionalRestrictInvert_meets
    {lim : Limits} {P : Program} {d entry pRestrict pInvert source ordered restricted M k blocks
      inverses work scratch restrictTime invertTime : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrict pInvert))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [source,M+k,M,ordered,restricted,blocks,inverses,work,scratch], (x : ℤ) ≤ lim.word)
    (hRestrict : Meets lim P pRestrict (d+1) [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks]
      μ restrictTime (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (restricted+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
        SameOutside μ out restricted (M*M*blocks)))
    (hInvert : ∀ mem,
      (∀ b < blocks, SelectorGoodBinaryMatrixLoaded mem (restricted+M*M*b) (walshInnerRestriction Γ (Q b))) →
      SameOutside μ mem restricted (M*M*blocks) →
      Meets lim P pInvert (d+1) [inverses,restricted,work,M,scratch,blocks] mem invertTime
        (fun ret out => ret = 0 ∧
          (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
            (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
          ∀ x, Outside inverses (M*M*blocks) x → Outside work (M*M) x →
            Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks,inverses,work,scratch]
      μ (restrictTime+invertTime+45)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  have hSource := hArgs source (by simp)
  have hCols := hArgs (M+k) (by simp)
  have hM := hArgs M (by simp)
  have hOrder := hArgs ordered (by simp)
  have hRestricted := hArgs restricted (by simp)
  have hBlocks := hArgs blocks (by simp)
  have hInverses := hArgs inverses (by simp)
  have hWork := hArgs work (by simp)
  have hScratch := hArgs scratch (by simp)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRestrictInvertBody
  light_call hRestrict with ret mid hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  exact Ends.callTo (hInvert mid hData hFrame) (fun _ _ h => ⟨h.1,h.2.1,
    fun x hr hi hw hs => (h.2.2 x hi hw hs).trans (hFrame x hr)⟩)
    (by light_side) hDepth (by light_time)

open Light in
/-- Produce catalog inverses directly from the locator matrix and ordered sites. -/
theorem oracleLightPhysicalRegionalRestrictInvertConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pRestrictCatalog pRestrict pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M k blocks source ordered : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog))
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+8 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hSourceSep : Apart src (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart src (M*M*blocks) ordered ((M+k)*blocks))
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hSites : ∀ b < blocks, ∀ j : Fin M, μ (ordered+(M+k)*b+j.val) =
      ((binaryLocatorIndex M k (Q b)) (.inl j)).val) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    let restrictTime := blocks*(selectorGoodRestrictionTime M+65)+40
    let invertTime := blocks*(M*(M*(fuel+60)+80)+90)+40
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,src,blocks,dst,work,scratch]
      μ (restrictTime+invertTime+45)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside src (M*M*blocks) x → Outside dst (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel restrictTime invertTime
  have hRestrictRun := oracleLightPhysicalRegionalRestrictions_meets (d := d+1) Γ Q
    hRestrictCatalog hRestrict hRestrictRow (by omega) hSource hOrder hSrc hSourceSep hOrderSep
    hSpace hOne hWidth hCols hProduct hBlocks hΓ hSites
  refine oracleLightPhysicalRegionalRestrictInvert_meets (d := d) Γ Q he (by omega) ?_
    hRestrictRun ?_
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro mem hA _
    exact oracleLightPhysicalRegionalCatalogInversesConcrete_meets (d := d+1)
      (fun b => walshInnerRestriction Γ (Q b)) hInvertCatalog hInverse hRowCode hEntry
      hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd
      (by omega) hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth
      hDstWork hDstScratch hSrcDst hSrcWork hSrcScratch hWorkScratch hA

open Light in
/-- Decode the catalog's packed masks into ordered locator arrays.
The first M words of each array are the restriction's retained columns. -/
def oracleLightPhysicalRegionalOrderedSitesBody (pLocator : ℕ) : Stmt :=
  .for 7 (v 6)
    (.call pLocator [M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalOrderedSites_meets
    {lim : Limits} {P : Program}
    {d entry pLocator pBits pLists packed powers scratch ordered M k blocks : ℕ}
    {μ : ℕ → ℤ} (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalOrderedSitesBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPacked : packed+blocks ≤ lim.space)
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart scratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) scratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) scratch (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)) :
    Meets lim P entry d [packed,powers,scratch,ordered,M,k,blocks] μ
      (blocks*(walshPackedMaskLocatorTime M k+65)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ j : Fin M, out (ordered+(M+k)*b+j.val) =
          (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside scratch (M+k) x → out x = μ x) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [packed,powers,scratch,ordered,M,k,blocks,j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, ∀ r : Fin M, mem (ordered+(M+k)*b+r.val) =
      (((binaryLocatorIndex M k (Q b)) (.inl r)).val : ℤ)) ∧
    ∀ x, Outside ordered ((M+k)*blocks) x → Outside scratch (M+k) x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalOrderedSitesBody
  refine Ends.next (blocks*(walshPackedMaskLocatorTime M k+65)+15)
    (Ends.for inv blocks (walshPackedMaskLocatorTime M k+55)
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · refine ⟨μ,0,?_,by omega,fun _ _ _ => rfl⟩
    congr 1
    funext j
    have h := frame_append_zeros [↑packed,↑powers,↑scratch,↑ordered,↑M,↑k,↑blocks] 2
    rw [Function.update_apply]
    by_cases hj : j = 7
    · subst j; rfl
    · simpa [state,hj] using congrFun h.symm j
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hSep : Apart scratch (M+k) (ordered+(M+k)*b) (M+k) := by
      unfold Apart at hOrderScratch ⊢; omega
    have hP (i : ℕ) (hi : i < M+k) : mem (powers+i) = ((2^i : ℕ) : ℤ) := by
      rw [hFrame _ (by unfold Apart at hPowOrder; unfold Outside; omega)
        (by unfold Apart at hPowScratch; unfold Outside; omega)]
      exact hPowers i hi
    have hRank := hMask b hb
    have hr : mem (packed+b) = ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ) := by
      rw [hFrame _ (by unfold Apart at hPackOrder; unfold Outside; omega)
        (by unfold Apart at hPackScratch; unfold Outside; omega)]
      exact hRank
    have hRankFit : |mem (packed+b)| ≤ lim.word := by
      rw [hr]
      have h := (walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).isLt
      rw [abs_of_nonneg (by positivity)]
      omega
    have hZ : ((packed : ℤ)+(b : ℤ)).toNat = packed+b := by omega
    have hOff : ((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have h : (((M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hOffN : 0 ≤ ((M+k : ℕ) : ℤ)*b := by positivity
    have hAddr : (ordered : ℤ)+((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have h : ((ordered+(M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hCall := walshPackedMaskLocator_meets (d := d+1) (dst := ordered+(M+k)*b)
      (Q b) hLocator hBits hLists (by omega) hP hPow hScratch (by omega) hPowScratch hSep hSpace hOne hBound
    have hOff' : (M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hOff
    have hOffN' : 0 ≤ (M+k : ℤ)*b := by positivity
    have hAddr' : (ordered : ℤ)+(M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hAddr
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    have hRankNonneg : 0 ≤ mem (packed+b) := by rw [hr]; positivity
    refine Ends.callTo hCall ?_ (by light_side [state,hZ,hr,Nat.cast_add,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha r
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · have hBefore := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        have hr' := r.isLt
        change out (ordered+(M+k)*a+r.val) = _
        rw [hKeep _ (by unfold Apart at hOrderScratch; unfold Outside; omega)
          (by unfold Outside; omega)]
        exact hPrev a hlt r
      · simpa using hData (finSumFinEquiv (.inl r))
    · intro x ho hs
      exact (hKeep x hs (by unfold Outside at ho ⊢; omega)).trans (hFrame x ho hs)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Decode the packed masks and immediately use the retained arrays to
construct the catalog inverses. -/
def oracleLightPhysicalRegionalPackedInversesBody (pSites pInvert : ℕ) : Stmt :=
  .call pSites [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 12 ;;
  .call pInvert [v 7,v 4 +' v 5,v 4,v 3,v 8,v 6,v 9,v 10,v 11] 0

open Light in
theorem oracleLightPhysicalRegionalPackedInverses_meets
    {lim : Limits} {P : Program}
    {d entry pSites pInvert packed powers siteScratch ordered M k blocks
      source restricted inverses work scratch siteTime invertTime : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalPackedInversesBody pSites pInvert))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [packed,powers,siteScratch,ordered,M,k,blocks,source,restricted,inverses,
      work,scratch,M+k], (x : ℤ) ≤ lim.word)
    (hSites : Meets lim P pSites (d+1) [packed,powers,siteScratch,ordered,M,k,blocks]
      μ siteTime (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ j : Fin M, out (ordered+(M+k)*b+j.val) =
          (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x → out x = μ x))
    (hInvert : ∀ mem,
      (∀ b < blocks, ∀ j : Fin M, mem (ordered+(M+k)*b+j.val) =
        (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) →
      (∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x → mem x = μ x) →
      Meets lim P pInvert (d+1) [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks,inverses,work,scratch]
        mem invertTime (fun ret out => ret = 0 ∧
          (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
            (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
          ∀ x, Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
            Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d
      [packed,powers,siteScratch,ordered,M,k,blocks,source,restricted,inverses,work,scratch] μ
      (siteTime+invertTime+60)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x →
          Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  have hPacked := hArgs packed (by simp)
  have hPowers := hArgs powers (by simp)
  have hSiteScratch := hArgs siteScratch (by simp)
  have hOrdered := hArgs ordered (by simp)
  have hM := hArgs M (by simp)
  have hk := hArgs k (by simp)
  have hBlocks := hArgs blocks (by simp)
  have hSource := hArgs source (by simp)
  have hRestricted := hArgs restricted (by simp)
  have hInverses := hArgs inverses (by simp)
  have hWork := hArgs work (by simp)
  have hScratch := hArgs scratch (by simp)
  have hCols := hArgs (M+k) (by simp)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalPackedInversesBody
  light_call hSites with ret mid hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  exact Ends.callTo (hInvert mid hData hFrame) (fun _ _ h => ⟨h.1,h.2.1,
    fun x ho hss hr hi hw hs => (h.2.2 x hr hi hw hs).trans (hFrame x ho hss)⟩)
    (by light_side [Nat.cast_add]) hDepth (by light_time)

open Light in
/-- Instantiate packed-mask decoding and inversion with all native procedures. -/
theorem oracleLightPhysicalRegionalPackedInversesConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pSites pLocator pBits pLists pRestrictInvert pRestrictCatalog pRestrict pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M k blocks source ordered packed powers siteScratch : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert))
    (hSiteCode : P[pSites]? = some (oracleLightPhysicalRegionalOrderedSitesBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hRestrictInvert : P[pRestrictInvert]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog))
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+9 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hSourceSep : Apart src (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart src (M*M*blocks) ordered ((M+k)*blocks))
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hPacked : packed+blocks ≤ lim.space)
    (hPowerRoom : powers+(M+k) ≤ lim.space) (hSiteScratch : siteScratch+(M+k) ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart siteScratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) siteScratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) siteScratch (M+k))
    (hΓOrder : Apart ordered ((M+k)*blocks) source (M*(M+k)))
    (hΓScratch : Apart siteScratch (M+k) source (M*(M+k)))
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    let restrictTime := blocks*(selectorGoodRestrictionTime M+65)+40
    let invertTime := blocks*(M*(M*(fuel+60)+80)+90)+40
    let siteTime := blocks*(walshPackedMaskLocatorTime M k+65)+25
    Meets lim P entry d [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch] μ
      (siteTime+(restrictTime+invertTime+45)+60)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x →
          Outside src (M*M*blocks) x → Outside dst (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel restrictTime invertTime siteTime
  have hSites := oracleLightPhysicalRegionalOrderedSites_meets (d := d+1) Q
    hSiteCode hLocator hBits hLists (by omega) hPacked hPowerRoom hSiteScratch hOrder
    hPackOrder hPackScratch hPowOrder hPowScratch hOrderScratch hSpace hOne hCols hBound hPowers hMask
  refine oracleLightPhysicalRegionalPackedInverses_meets (d := d) Γ Q he (by omega) ?_ hSites ?_
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro mem hSiteData hFrame
    have hLoaded (i : Fin M) (j : Fin (M+k)) :
        mem (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ) := by
      have hRowEnd := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hRowEnd
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hΓOrder; unfold Outside; omega)
        (by unfold Apart at hΓScratch; unfold Outside; omega)]
      exact hΓ i j
    exact oracleLightPhysicalRegionalRestrictInvertConcrete_meets (d := d+1) Γ Q
      hRestrictInvert hRestrictCatalog hRestrict hRestrictRow hInvertCatalog hInverse
      hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd
      (by omega) hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth hDstWork hDstScratch
      hSrcDst hSrcWork hSrcScratch hWorkScratch hSource hOrder hSourceSep hOrderSep
      hCols hProduct hLoaded hSiteData

open Light in
/-- Prepare one retained region bitmap and publish its pointer and cap. -/
def oracleLightPhysicalRegionalMaskRecordBody (pGather : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3] 6 ;;
  .store (v 4) (v 3) ;;
  .store (v 4 +' k 1) (v 5) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalMaskRecord_meets
    {M k d entry pGather ordered src dst record cap : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : Finset (Fin (M+k)))
    (he : P[entry]? = some (oracleLightPhysicalRegionalMaskRecordBody pGather))
    (hGather : P[pGather]? = some walshGatherBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOrdered : ordered+M ≤ lim.space) (hSrc : src+(M+k) ≤ lim.space)
    (hDst : dst+M ≤ lim.space) (hRecord : record+2 ≤ lim.space)
    (hApartOrdered : Apart ordered M dst M) (hApartSrc : Apart src (M+k) dst M)
    (hApartRecord : Apart dst M record 2) (hCap : (cap : ℤ) ≤ lim.word)
    (hIndices : ∀ j : Fin M, μ (ordered+j.val) = ((binaryLocatorIndex M k Q) (.inl j)).val)
    (hSites : ∀ i : Fin (M+k), μ (src+i.val) = walshLocatorBitWord (decide (i ∈ sites)))
    (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [ordered,M,src,dst,record,cap] μ (walshGatherTime M+70)
      (fun ret out => ret = 0 ∧ Seg out record [dst,cap] ∧
        (∀ j : Fin M, out (dst+j.val) =
          walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites))) ∧
        ∀ x, Outside dst M x → Outside record 2 x → out x = μ x) := by
  have hRun := oracleLightPhysicalRegionalMask_meets (d := d+1) Q sites hGather
    hSpace hOrdered hSrc hDst hApartOrdered hApartSrc hIndices hSites (by omega)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalMaskRecordBody
  light_call hRun with ret mem hp
  obtain ⟨_,hMask,hKeep⟩ := hp
  light_store record (dst : ℤ)
  light_store (record+1) (cap : ℤ)
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    have hi' : i < 2 := by simpa using hi
    interval_cases i <;> simp
  · intro j
    have hj := j.isLt
    change Function.update (Function.update mem record (dst : ℤ)) (record+1) (cap : ℤ)
      (dst+j.val) = _
    rw [Function.update_of_ne (by unfold Apart at hApartRecord; omega),
      Function.update_of_ne (by unfold Apart at hApartRecord; omega)]
    exact hMask j
  · intro x hd hr
    change Function.update (Function.update mem record (dst : ℤ)) (record+1) (cap : ℤ) x = _
    rw [Function.update_of_ne (by unfold Outside at hr; omega),
      Function.update_of_ne (by unfold Outside at hr; omega),hKeep x hd]

open Light in
/-- Build all gathered masks and cap records for one catalog block. -/
def oracleLightPhysicalRegionalMaskBatchBody (pRecord : ℕ) : Stmt :=
  .for 8 (v 7)
    (.call pRecord [v 0,v 1,v 2 +' v 3 *' v 8,v 4 +' v 1 *' v 8,
      v 5 +' k 2 *' v 8,M (v 6 +' v 8)] 9) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalMaskBatch_meets
    {M k d entry pRecord pGather ordered src dst records caps count : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalMaskBatchBody pRecord))
    (hRecord : P[pRecord]? = some (oracleLightPhysicalRegionalMaskRecordBody pGather))
    (hGather : P[pGather]? = some walshGatherBody) (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOrdered : ordered+M ≤ lim.space) (hSrc : src+(M+k)*count ≤ lim.space)
    (hDst : dst+M*count ≤ lim.space) (hRecords : records+2*count ≤ lim.space)
    (hCaps : caps+count ≤ lim.space)
    (hReadOnly : ∀ base len, (base = ordered ∧ len = M) ∨
      (base = src ∧ len = (M+k)*count) ∨ (base = caps ∧ len = count) →
        Apart dst (M*count) base len ∧ Apart records (2*count) base len)
    (hSeparate : Apart dst (M*count) records (2*count))
    (hWidth : ((M+k : ℕ) : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hIndices : ∀ j : Fin M, μ (ordered+j.val) = ((binaryLocatorIndex M k Q) (.inl j)).val)
    (hSites : ∀ r < count, ∀ i : Fin (M+k),
      μ (src+(M+k)*r+i.val) = walshLocatorBitWord (decide (i ∈ sites r)))
    (hCapData : ∀ r < count, μ (caps+r) = (cap r : ℤ) ∧ (cap r : ℤ) ≤ lim.word) :
    Meets lim P entry d [ordered,M,src,((M+k : ℕ) : ℤ),dst,records,caps,count] μ
      (count*(walshGatherTime M+140)+25)
      (fun ret out => ret = 0 ∧
        (∀ r < count, Seg out (records+2*r) [((dst+M*r : ℕ) : ℤ),cap r] ∧
          ∀ j : Fin M, out (dst+M*r+j.val) =
            walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r))) ∧
        ∀ x, Outside dst (M*count) x → Outside records (2*count) x → out x = μ x) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r < j, Seg mem (records+2*r) [((dst+M*r : ℕ) : ℤ),cap r] ∧
      ∀ a : Fin M, mem (dst+M*r+a.val) =
        walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl a) ∈ sites r))) ∧
    ∀ x, Outside dst (M*count) x → Outside records (2*count) x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalMaskBatchBody
  refine Ends.next (count*(walshGatherTime M+140)+15)
    (Ends.forScratch [9] inv count (walshGatherTime M+130) ⟨by omega,fun _ _ _ => rfl⟩
      ?_ ?_ (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro r loc mem hr hm
    have hs := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hr)
    have hd := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hr)
    have hrec := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hs hd hrec
    have readKeep {base len : ℕ} (h : Apart dst (M*count) base len ∧ Apart records (2*count) base len)
        (i : ℕ) (hi : i < len) : mem (base+i) = μ (base+i) := by
      obtain ⟨ha,hb⟩ := h
      unfold Apart at ha hb
      exact hm.2 _ (by unfold Outside; omega) (by unfold Outside; omega)
    have hO := hReadOnly ordered M (Or.inl ⟨rfl,rfl⟩)
    have hS := hReadOnly src ((M+k)*count) (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have hC := hReadOnly caps count (Or.inr (Or.inr ⟨rfl,rfl⟩))
    have hIndices' (j : Fin M) := (readKeep hO j.val j.isLt).trans (hIndices j)
    have hSites' (j : Fin (M+k)) : mem (src+(M+k)*r+j.val) =
        walshLocatorBitWord (decide (j ∈ sites r)) := by
      have hj := j.isLt
      rw [Nat.add_assoc,readKeep hS _ (by omega),← Nat.add_assoc]
      exact hSites r hr j
    have hCapRead : mem (caps+r) = (cap r : ℤ) := (readKeep hC r hr).trans (hCapData r hr).1
    have hCapWord := (hCapData r hr).2
    have hCapZ : ((caps : ℤ)+(r : ℤ)).toNat = caps+r := by omega
    have hSourceSep : Apart (src+(M+k)*r) (M+k) (dst+M*r) M := by
      have h := hS.1
      unfold Apart at h ⊢
      omega
    have hOrderedSep : Apart ordered M (dst+M*r) M := by
      have h := hO.1
      unfold Apart at h ⊢
      omega
    have hRecSep : Apart (dst+M*r) M (records+2*r) 2 := by
      unfold Apart at hSeparate ⊢
      omega
    have hRun := oracleLightPhysicalRegionalMaskRecord_meets (d := d+1) Q (sites r)
      hRecord hGather (by omega) hSpace hOrdered (by omega) (by omega) (by omega)
      hOrderedSep hSourceSep hRecSep hCapWord hIndices' hSites' hTwo
    have hSOff : ((M+k : ℕ) : ℤ)*(r : ℤ) ≤ lim.word := by
      have h : (((M+k)*r : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hSOff' : (M+k : ℤ)*(r : ℤ) ≤ lim.word := by exact_mod_cast hSOff
    have hSN : 0 ≤ (M+k : ℤ)*(r : ℤ) := by positivity
    have hSAddr : (src : ℤ)+(M+k : ℤ)*r ≤ lim.word := by
      have h : ((src+(M+k)*r : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    light_call hRun using hCapRead,hCapZ,Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨_,hNewRec,hNewMask,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro q hq
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hq
      · have hd' := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hlt)
        have hr' := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hd' hr'
        refine ⟨?_,?_⟩
        · intro i hi
          have hi' : i < 2 := by simpa using hi
          change out (records+2*q+i) = _
          rw [hKeep _ (by unfold Apart at hSeparate; unfold Outside; omega)
            (by unfold Outside; omega)]
          exact (hm.1 q hlt).1 i hi
        · intro j
          have hj := j.isLt
          change out (dst+M*q+j.val) = _
          rw [hKeep _ (by unfold Outside; omega)
            (by unfold Apart at hSeparate; unfold Outside; omega)]
          exact (hm.1 q hlt).2 j
      · exact ⟨hNewRec,hNewMask⟩
    · intro x hD hR
      exact (hKeep x (by unfold Outside at hD ⊢; omega)
        (by unfold Outside at hR ⊢; omega)).trans (hm.2 x hD hR)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Materialize the regional cap inputs for the full catalog. -/
def oracleLightPhysicalRegionalMaskCatalogBody (pBatch : ℕ) : Stmt :=
  .for 9 (v 8)
    (.call pBatch [v 0 +' v 3 *' v 9,v 1,v 2,v 3,
      v 4 +' (v 1 *' v 7) *' v 9,v 5 +' (k 2 *' v 7) *' v 9,v 6,v 7] 10) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalMaskCatalog_meets
    {M k d entry pBatch pRecord pGather ordered src dst records caps count blocks : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : ℕ → WalshBandBlock M k) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalMaskCatalogBody pBatch))
    (hBatch : P[pBatch]? = some (oracleLightPhysicalRegionalMaskBatchBody pRecord))
    (hRecord : P[pRecord]? = some (oracleLightPhysicalRegionalMaskRecordBody pGather))
    (hGather : P[pGather]? = some walshGatherBody) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOrdered : ordered+(M+k)*blocks ≤ lim.space) (hSrc : src+(M+k)*count ≤ lim.space)
    (hDst : dst+M*count*blocks ≤ lim.space) (hRecords : records+2*count*blocks ≤ lim.space)
    (hCaps : caps+count ≤ lim.space)
    (hReadOnly : ∀ base len, (base = ordered ∧ len = (M+k)*blocks) ∨
      (base = src ∧ len = (M+k)*count) ∨ (base = caps ∧ len = count) →
        Apart dst (M*count*blocks) base len ∧ Apart records (2*count*blocks) base len)
    (hSeparate : Apart dst (M*count*blocks) records (2*count*blocks))
    (hWidth : ((M+k : ℕ) : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hMaskStride : ((M*count : ℕ) : ℤ) ≤ lim.word)
    (hRecordStride : ((2*count : ℕ) : ℤ) ≤ lim.word)
    (hIndices : ∀ b < blocks, ∀ j : Fin M, μ (ordered+(M+k)*b+j.val) =
      ((binaryLocatorIndex M k (Q b)) (.inl j)).val)
    (hSites : ∀ r < count, ∀ i : Fin (M+k),
      μ (src+(M+k)*r+i.val) = walshLocatorBitWord (decide (i ∈ sites r)))
    (hCapData : ∀ r < count, μ (caps+r) = (cap r : ℤ) ∧ (cap r : ℤ) ≤ lim.word) :
    let fuel := count*(walshGatherTime M+140)+25
    Meets lim P entry d [ordered,M,src,((M+k : ℕ) : ℤ),dst,records,caps,count,blocks] μ
      (blocks*(fuel+85)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ r < count,
          Seg out (records+2*count*b+2*r) [((dst+M*count*b+M*r : ℕ) : ℤ),cap r] ∧
          ∀ j : Fin M, out (dst+M*count*b+M*r+j.val) =
            walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r))) ∧
        ∀ x, Outside dst (M*count*blocks) x → Outside records (2*count*blocks) x → out x = μ x) := by
  intro fuel
  let contents (mem : ℕ → ℤ) (b : ℕ) := ∀ r < count,
    Seg mem (records+2*count*b+2*r) [((dst+M*count*b+M*r : ℕ) : ℤ),cap r] ∧
    ∀ j : Fin M, mem (dst+M*count*b+M*r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r))
  let inv (j : ℕ) (mem : ℕ → ℤ) := (∀ b < j, contents mem b) ∧
    ∀ x, Outside dst (M*count*blocks) x → Outside records (2*count*blocks) x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalMaskCatalogBody
  refine Ends.next (blocks*(fuel+85)+15) (Ends.forScratch [10] inv blocks (fuel+75)
    ⟨by omega,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro b loc mem hb hm
    let orderedB := ordered+(M+k)*b
    let dstB := dst+M*count*b
    let recB := records+2*count*b
    have hO := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hb)
    have hD := Nat.mul_le_mul_left (M*count) (Nat.succ_le_of_lt hb)
    have hR := Nat.mul_le_mul_left (2*count) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hO hD hR
    have hOD : orderedB+M ≤ ordered+(M+k)*blocks := by dsimp [orderedB]; omega
    have hDD : dstB+M*count ≤ dst+M*count*blocks := by dsimp [dstB]; omega
    have hRD : recB+2*count ≤ records+2*count*blocks := by dsimp [recB]; omega
    have sep {a n c m : ℕ} (h : Apart a n c m) {a' n' c' m' : ℕ}
        (ha : a ≤ a') (ha' : a'+n' ≤ a+n) (hc : c ≤ c') (hc' : c'+m' ≤ c+m) :
        Apart a' n' c' m' := by unfold Apart at h ⊢; omega
    have hO' := hReadOnly ordered ((M+k)*blocks) (Or.inl ⟨rfl,rfl⟩)
    have hS' := hReadOnly src ((M+k)*count) (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have hC' := hReadOnly caps count (Or.inr (Or.inr ⟨rfl,rfl⟩))
    have hOD' : ordered ≤ orderedB := by dsimp [orderedB]; omega
    have hDD' : dst ≤ dstB := by dsimp [dstB]; omega
    have hRD' : records ≤ recB := by dsimp [recB]; omega
    have hSep : Apart dstB (M*count) recB (2*count) := sep hSeparate hDD' hDD hRD' hRD
    have readKeep {base len : ℕ} (h : Apart dst (M*count*blocks) base len ∧
        Apart records (2*count*blocks) base len) (i : ℕ) (hi : i < len) :
        mem (base+i) = μ (base+i) := by
      obtain ⟨ha,hb⟩ := h
      unfold Apart at ha hb
      exact hm.2 _ (by unfold Outside; omega) (by unfold Outside; omega)
    have hI (j : Fin M) : mem (orderedB+j.val) =
        ((binaryLocatorIndex M k (Q b)) (.inl j)).val := by
      have hj := j.isLt
      dsimp only [orderedB]
      rw [Nat.add_assoc,readKeep hO' _ (by omega),← Nat.add_assoc]
      exact hIndices b hb j
    have hS (r : ℕ) (hr : r < count) (j : Fin (M+k)) :
        mem (src+(M+k)*r+j.val) = walshLocatorBitWord (decide (j ∈ sites r)) := by
      have hEnd := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hr)
      rw [Nat.mul_succ] at hEnd
      have hj := j.isLt
      rw [Nat.add_assoc,readKeep hS' _ (by omega),← Nat.add_assoc]
      exact hSites r hr j
    have hCap' (r : ℕ) (hr : r < count) : mem (caps+r) = (cap r : ℤ) ∧ (cap r : ℤ) ≤ lim.word := ⟨(readKeep hC' r hr).trans (hCapData r hr).1,(hCapData r hr).2⟩
    have hRun := oracleLightPhysicalRegionalMaskBatch_meets (d := d+1) (Q b) sites cap
      hBatch hRecord hGather (by omega) hSpace (hOD.trans hOrdered) hSrc (hDD.trans hDst)
      (hRD.trans hRecords) hCaps (by
        intro base len h
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨sep hO'.1 hDD' hDD hOD' hOD,sep hO'.2 hRD' hRD hOD' hOD⟩
        · exact ⟨sep hS'.1 hDD' hDD le_rfl le_rfl,sep hS'.2 hRD' hRD le_rfl le_rfl⟩
        · exact ⟨sep hC'.1 hDD' hDD le_rfl le_rfl,sep hC'.2 hRD' hRD le_rfl le_rfl⟩)
      hSep hWidth hTwo hI hS hCap'
    have hX (base stride : ℕ) (h : base+stride*b ≤ lim.space) :
        (stride : ℤ)*b ≤ lim.word ∧ (base : ℤ)+(stride : ℤ)*b ≤ lim.word := by
      have h1 : ((stride*b : ℕ) : ℤ) ≤ lim.word := by omega
      have h2 : ((base+stride*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    have hOW := hX ordered (M+k) (by dsimp [orderedB] at hOD; omega)
    have hDW := hX dst (M*count) (by dsimp [dstB] at hDD; omega)
    have hRW := hX records (2*count) (by dsimp [recB] at hRD; omega)
    have hOW' : (M+k : ℤ)*b ≤ lim.word ∧ (ordered : ℤ)+(M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hOW
    have hDW' : (M : ℤ)*count*b ≤ lim.word ∧ (dst : ℤ)+(M : ℤ)*count*b ≤ lim.word := by exact_mod_cast hDW
    have hRW' : (2 : ℤ)*count*b ≤ lim.word ∧ (records : ℤ)+2*count*b ≤ lim.word := by exact_mod_cast hRW
    have hON : 0 ≤ (M+k : ℤ)*b := by positivity
    have hDN : 0 ≤ (M : ℤ)*count*b := by positivity
    have hRN : 0 ≤ (2 : ℤ)*count*b := by positivity
    light_call hRun using orderedB,dstB,recB,Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨_,hNew,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro a ha
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · have hBeforeD := Nat.mul_le_mul_left (M*count) (Nat.succ_le_of_lt hlt)
        have hBeforeR := Nat.mul_le_mul_left (2*count) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBeforeD hBeforeR
        intro r hr
        have hEndD := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hr)
        have hEndR := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
        rw [Nat.mul_succ] at hEndD hEndR
        refine ⟨?_,?_⟩
        · intro j hj
          have hj' : j < 2 := by simpa using hj
          change out (records+2*count*a+2*r+j) = _
          rw [hKeep _ (by unfold Apart at hSeparate; unfold Outside; dsimp [dstB]; omega)
            (by unfold Outside; dsimp [recB]; omega)]
          exact (hm.1 a hlt r hr).1 j hj
        · intro j
          have hj := j.isLt
          change out (dst+M*count*a+M*r+j.val) = _
          rw [hKeep _ (by unfold Outside; dsimp [dstB]; omega)
            (by unfold Apart at hSeparate; unfold Outside; dsimp [recB]; omega)]
          exact (hm.1 a hlt r hr).2 j
      · exact hNew
    · intro x hd hr
      exact (hKeep x (by unfold Outside at hd ⊢; dsimp [dstB]; omega)
        (by unfold Outside at hr ⊢; dsimp [recB]; omega)).trans (hm.2 x hd hr)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

/-- Decode the natural-number format shared by the cover writer and
the evaluator's packed shift reads. -/
def oracleLightPhysicalRegionalDecodeShift (M rank : ℕ) : Fin M → ZMod 2 :=
  if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0

theorem oracleLightPhysicalRegionalDecodeShift_rank {M rank : ℕ} (hRank : rank < 2^M) :
    (walshWordIndex M (fun i => walshBitEquiv.symm (oracleLightPhysicalRegionalDecodeShift M rank i))).val =
      rank := by
  let w := (walshWordIndex M).symm ⟨rank,hRank⟩
  have he : (fun i => walshBitEquiv.symm (oracleLightPhysicalRegionalDecodeShift M rank i)) = w := by
    funext i
    rw [oracleLightPhysicalRegionalDecodeShift,dif_pos hRank]
    exact walshBitEquiv.symm_apply_apply (w i)
  rw [he]
  simp [w]

/-- Use the packed covers written by both axes as the actual physical
run plan. The same memory cells satisfy the evaluator's shift-table
format and the pair count stays within the logarithmic readout budget. -/
theorem oracleLightPhysicalRegionalPlan_of_packed
    {M k L KL KR blocks leftPtr rightPtr : ℕ} {Region : Type*} {mem : ℕ → ℤ}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    {good : Finset (WalshBandBlock M k)} (catalog : Fin blocks ≃ ↥good)
    (left right : List ℕ)
    (hLeftLength : left.length ≤ 2^M) (hRightLength : right.length ≤ 2^M)
    (hLeftCost : left.length ≤ KL*L) (hRightCost : right.length ≤ KR*L)
    (hLeft : ∀ j : Fin left.length, mem (leftPtr+j.val) = (left.get j : ℤ) ∧ left.get j < 2^M)
    (hRight : ∀ j : Fin right.length, mem (rightPtr+j.val) = (right.get j : ℤ) ∧ right.get j < 2^M)
    (hCoverL : ∀ b : Fin blocks, ∀ q : Fin M → Bool, ∃ rank ∈ left,
      walshRegionalTranslationGood Γ
        (catalog b).val regions sites capL (walshVectorEquiv M q)
        (oracleLightPhysicalRegionalDecodeShift M rank) = true)
    (hCoverR : ∀ b : Fin blocks, ∀ q : Fin M → Bool, ∃ rank ∈ right,
      walshRegionalTranslationGood Γ
        (catalog b).val regions sites capR (walshVectorEquiv M q)
        (oracleLightPhysicalRegionalDecodeShift M rank) = true) :
    ∃ plan : PhysicalFullFoldRunPlan M k Region,
      plan.regions = regions ∧ plan.sites = sites ∧ plan.capL = capL ∧ plan.capR = capR ∧
      plan.shiftsL.length ≤ 2^M ∧ plan.shiftsR.length ≤ 2^M ∧
      plan.shiftsL.length*plan.shiftsR.length ≤ KL*KR*L^2 ∧
      (∀ i : Fin plan.shiftsL.length, mem (leftPtr+i.val) =
        ((walshWordIndex M (fun j => walshBitEquiv.symm (plan.shiftsL.get i j))).val : ℤ)) ∧
      (∀ i : Fin plan.shiftsR.length, mem (rightPtr+i.val) =
        ((walshWordIndex M (fun j => walshBitEquiv.symm (plan.shiftsR.get i j))).val : ℤ)) ∧
      (∀ Q ∈ good, ∀ q, ∃ t ∈ plan.shiftsL,
        walshRegionalTranslationGood Γ
          Q plan.regions plan.sites plan.capL (walshVectorEquiv M q) t = true) ∧
      (∀ Q ∈ good, ∀ q, ∃ t ∈ plan.shiftsR,
        walshRegionalTranslationGood Γ
          Q plan.regions plan.sites plan.capR (walshVectorEquiv M q) t = true) := by
  let decode := oracleLightPhysicalRegionalDecodeShift M
  have hFit (ranks : List ℕ) (ptr : ℕ)
      (h : ∀ j : Fin ranks.length, mem (ptr+j.val) = (ranks.get j : ℤ) ∧ ranks.get j < 2^M)
      (i : Fin (ranks.map decode).length) :
      mem (ptr+i.val) = ((walshWordIndex M
        (fun j => walshBitEquiv.symm ((ranks.map decode).get i j))).val : ℤ) := by
    have hi : i.val < ranks.length := by simpa only [List.length_map] using i.isLt
    let j : Fin ranks.length := ⟨i.val,hi⟩
    have hGet : (ranks.map decode).get i = decode (ranks.get j) := by
      simp only [List.get_eq_getElem,List.getElem_map,j]
    rw [hGet]
    exact (h j).1.trans (congrArg (fun n : ℕ => (n : ℤ))
      (oracleLightPhysicalRegionalDecodeShift_rank (h j).2)).symm
  refine ⟨⟨left.map decode,right.map decode,regions,sites,capL,capR⟩,rfl,rfl,rfl,rfl,
    by simpa using hLeftLength,by simpa using hRightLength,?_,hFit left leftPtr hLeft,
    hFit right rightPtr hRight,?_,?_⟩
  · simp only [List.length_map]
    calc
      _ ≤ (KL*L)*(KR*L) := Nat.mul_le_mul hLeftCost hRightCost
      _ = _ := by ring
  · intro Q hQ q
    let b := catalog.symm ⟨Q,hQ⟩
    obtain ⟨rank,hr,hTest⟩ := hCoverL b q
    exact ⟨decode rank,List.mem_map_of_mem hr,by simpa [b,decode] using hTest⟩
  · intro Q hQ q
    let b := catalog.symm ⟨Q,hQ⟩
    obtain ⟨rank,hr,hTest⟩ := hCoverR b q
    exact ⟨decode rank,List.mem_map_of_mem hr,by simpa [b,decode] using hTest⟩

/-- The catalog-major request order used by the native record writer
is the product of the catalog and packed address orders. -/
def oracleLightPhysicalRegionalRequestIndex (blocks M : ℕ) :
    Fin blocks × (Fin M → Bool) ≃ Fin (blocks*2^M) :=
  (Equiv.prodCongr (Equiv.refl _) (walshWordIndex M)).trans finProdFinEquiv

theorem oracleLightPhysicalRegionalRequestIndex_val {blocks M : ℕ}
    (b : Fin blocks) (word : Fin M → Bool) :
    (oracleLightPhysicalRegionalRequestIndex blocks M (b,word)).val =
      2^M*b.val+(walshWordIndex M word).val := by simp [oracleLightPhysicalRegionalRequestIndex,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

open Light in
/-- The native writer initializes the exact flattened request records
consumed by the cover driver, independently of the catalog representation. -/
theorem oracleLightPhysicalRegionalFlatRequests_meets
    {d entry pRecords dst blocks M contexts stride : ℕ} {lim : Limits}
    {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogRequestsBody pRecords))
    (hRecords : P[pRecords]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDepth : d < lim.depth)
    (hRoom : dst+2*(blocks*2^M) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hContext : contexts+stride*blocks ≤ lim.space)
    (hTwo : 2 ≤ lim.word) (hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),blocks,contexts,stride] μ
      (blocks*(65*2^M+90)+25)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin (blocks*2^M),
          let req := (oracleLightPhysicalRegionalRequestIndex blocks M).symm i
          Seg out (dst+2*i.val) [(walshWordIndex M req.2).val,contexts+stride*req.1.val]) ∧
        SameOutside μ out dst (2*(blocks*2^M))) := by
  have hSize : 2*2^M*blocks = 2*(blocks*2^M) := by ring
  refine (oracleLightPhysicalRegionalCatalogRequests_meets he hRecords hDepth
    (by rwa [hSize]) hSpace hContext hTwo hStep hBlocks hStride).mono le_rfl ?_
  intro ret out h
  refine ⟨h.1, ?_, hSize ▸ h.2.2⟩
  intro i req
  have hi : i.val = 2^M*req.1.val+(walshWordIndex M req.2).val :=
    (congrArg Fin.val ((oracleLightPhysicalRegionalRequestIndex blocks M).apply_symm_apply i)).symm.trans
      (oracleLightPhysicalRegionalRequestIndex_val req.1 req.2)
  rw [hi]
  exact h.2.1 req.1.val req.1.isLt req.2

open Light in
/-- ABI: [records, alphabet, blocks, contexts, stride, score, active, output, rounds]. -/
def oracleLightPhysicalRegionalWriteAndCoverBody (pWrite pCover : ℕ) : Stmt :=
  .call pWrite [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pCover [v 5,v 1,v 6,v 2 *' v 1,v 0,v 7,v 8] 0

open Light in
theorem oracleLightPhysicalRegionalWriteAndCover_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pWrite pCover pRecords records blocks M contexts stride score active output rounds fuel : ℕ}
    {result : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightPhysicalRegionalWriteAndCoverBody pWrite pCover))
    (hw : P[pWrite]? = some (oracleLightPhysicalRegionalCatalogRequestsBody pRecords))
    (hr : P[pRecords]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDepth : d+1 < lim.depth)
    (hRoom : records+2*(blocks*2^M) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hContext : contexts+stride*blocks ≤ lim.space)
    (hTwo : 2 ≤ lim.word) (hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word)
    (hScore : score ≤ lim.space) (hActive : active ≤ lim.space)
    (hOutput : output ≤ lim.space) (hRounds : (rounds : ℤ) ≤ lim.word)
    (hCover : ∀ mem,
      (∀ i : Fin (blocks*2^M),
        let req := (oracleLightPhysicalRegionalRequestIndex blocks M).symm i
        Seg mem (records+2*i.val) [(walshWordIndex M req.2).val,contexts+stride*req.1.val]) →
      SameOutside μ mem records (2*(blocks*2^M)) →
      Meets lim P pCover (d+1)
        [score,((2^M : ℕ) : ℤ),active,((blocks*2^M : ℕ) : ℤ),records,output,rounds]
        mem fuel result) :
    Meets lim P entry d
      [records,((2^M : ℕ) : ℤ),blocks,contexts,stride,score,active,output,rounds] μ
      (blocks*(65*2^M+90)+fuel+105) result := by
  have hWrite := oracleLightPhysicalRegionalFlatRequests_meets (d := d+1)
    (μ := μ) hw hr hDepth hRoom hSpace hContext hTwo hStep hBlocks hStride
  have hCount : ((blocks*2^M : ℕ) : ℤ) ≤ lim.word := by omega
  have hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalWriteAndCoverBody
  light_call hWrite with ret mem hPost
  have hCountZ : 0 ≤ (blocks : ℤ)*(2 : ℤ)^M := by positivity
  have hCountFit : (blocks : ℤ)*(2 : ℤ)^M ≤ lim.word := by exact_mod_cast hCount
  light_call (hCover mem hPost.2.1 hPost.2.2) using Nat.cast_mul with ret out hPost
  exact hPost

open Light in
/-- Build the acceptance tables before writing records and running the cover.
The final two arguments are the table base and the table-builder contexts. -/
def oracleLightPhysicalRegionalTablesAndCoverBody (pTables pWriteCover : ℕ) : Stmt :=
  .call pTables [v 9,v 1,v 2,v 10] 11 ;;
  .call pWriteCover [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

open Light in
theorem oracleLightPhysicalRegionalTablesAndCover_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ} {I : Type*}
    {d entry pTables pWriteCover M k blocks records contexts stride score active output rounds
      tables tableContexts scratch tableFuel coverFuel : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (regions : Finset I) (sites : I → Finset (Fin (M+k))) (cap : I → ℕ)
    {result : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightPhysicalRegionalTablesAndCoverBody pTables pWriteCover))
    (hDepth : d < lim.depth)
    (hWords : ∀ z ∈ ([records,((2^M : ℕ) : ℤ),blocks,contexts,stride,score,active,output,
      rounds,tables,tableContexts] : List ℤ), |z| ≤ lim.word)
    (hTables : Meets lim P pTables (d+1) [tables,((2^M : ℕ) : ℤ),blocks,tableContexts] μ tableFuel
      (fun _ mem =>
        (∀ b < blocks, ∀ w : Fin M → Bool, mem (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap
            (walshVectorEquiv M w) 0)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x))
    (hCover : ∀ mem,
      (∀ b < blocks, ∀ w : Fin M → Bool, mem (tables+2^M*b+(walshWordIndex M w).val) =
        walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap
          (walshVectorEquiv M w) 0)) →
      (∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pWriteCover (d+1)
        [records,((2^M : ℕ) : ℤ),blocks,contexts,stride,score,active,output,rounds]
        mem coverFuel result) :
    Meets lim P entry d
      [records,((2^M : ℕ) : ℤ),blocks,contexts,stride,score,active,output,rounds,tables,tableContexts] μ
      (tableFuel+coverFuel+80) result := by
  have hb := hWords _ (by simp : (blocks : ℤ) ∈ _)
  have ha := hWords _ (by simp : ((2^M : ℕ) : ℤ) ∈ _)
  have hrec := hWords _ (by simp : (records : ℤ) ∈ _)
  have hc := hWords _ (by simp : (contexts : ℤ) ∈ _)
  have hs := hWords _ (by simp : (stride : ℤ) ∈ _)
  have hscore := hWords _ (by simp : (score : ℤ) ∈ _)
  have hact := hWords _ (by simp : (active : ℤ) ∈ _)
  have hout := hWords _ (by simp : (output : ℤ) ∈ _)
  have hround := hWords _ (by simp : (rounds : ℤ) ∈ _)
  have ht := hWords _ (by simp : (tables : ℤ) ∈ _)
  have htc := hWords _ (by simp : (tableContexts : ℤ) ∈ _)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalTablesAndCoverBody
  light_call hTables with ret mem hPost
  light_call (hCover mem hPost.1 hPost.2) with ret out hPost
  exact hPost

open Classical in
/-- Charge the table construction, flattened record write and cover scan
at the exact product volume under the half-weight cap. -/
theorem oracleLightPhysicalRegionalProductPlannerClock_le
    {I : Type*} [Fintype I] {m cap : I → ℕ} {n s p k blocks R : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin (Nat.clog 4 (s*p)))
    (hHalf : ∀ i, m i/2 ≤ cap i)
    (hPos : 0 < s*p) (hFast : (s*p)^4 ≤ n)
    (hDim : Nat.clog 4 (s*p)+k ≤ 11*Nat.clog 4 (s*p))
    (hBlocks : blocks ≤ 2^(Nat.clog 4 (s*p)+k)) (hRegions : Fintype.card I ≤ R) :
    let M := Nat.clog 4 (s*p)
    let A : ℕ := 2^M
    let count := blocks*A
    let rounds := translationCoverRounds A (∏ i, binaryBallVolume (m i) (cap i)) (2*M+k+1)
    let tableFuel := A*(walshInverseDecodeTime M+Fintype.card I*(walshRegionalCountTime M+110)+185)+25
    let roundTime := A*(count*(80*M+200)+105)+100+(count*(80*M+205)+25)+40
    (blocks*(tableFuel+60)+25) +
      (blocks*(65*A+90)+(rounds*(roundTime+40)+25)+105) + 80 ≤
      65536*(1240+185*R+1000*(13*(2^R+1)+1))*n^2*(Nat.log 2 n+1)^2 + 160 := by
  intro M A count rounds tableFuel roundTime
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hM : M ≤ L := by
    have hsp : s*p ≤ n := by
      have hPower : s*p ≤ (s*p)^4 := by
        simpa only [pow_one] using (Nat.pow_le_pow_right hPos (by decide : 1 ≤ 4))
      exact hPower.trans hFast
    change Nat.clog 4 (s*p) ≤ L
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    exact hsp.trans ((Nat.lt_pow_succ_log_self (by decide) n).le.trans
      (Nat.pow_le_pow_left (by decide) L))
  have hRounds : rounds ≤ (13*(2^R+1))*L :=
    oracleLightProductCoverRounds_half_clock em hHalf hL hM hDim hRegions
  have h := oracleLightPhysicalRegionalPlannerClock_le hPos hFast hDim hBlocks hRegions hRounds
  change blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) +
      (rounds*(roundTime+40)+25) ≤ _ at h
  have addOverhead (x y z b bound : ℕ)
      (hh : x + (y+25) + (95*b+20) + (z+25) ≤ bound) :
      x + (y+(z+25)+105) + 80 ≤ bound+160 := by omega
  exact addOverhead (blocks*(tableFuel+60)+25) (blocks*(65*A+90))
    (rounds*(roundTime+40)) blocks _ h

open Classical in
/-- Exact-volume inputs for the native cover driver in catalog-major order. -/
theorem oracleLightPhysicalRegionalProductRequests
    {I : Type*} [Fintype I] [DecidableEq I]
    {m k : I → ℕ} {M K blocks : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i)))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i))
    (hGood : ∀ i q, q ∈ localCatalog i → binaryLocatorGood (pair i) q = true)
    (catalog : Fin blocks ≃ ↥(oracleLightProductCatalog em ek ep localCatalog))
    (cap : I → ℕ) :
    let Γ := (oracleLightProductLocatorMatrices em ek ep pair).1
    let count := blocks*2^M
    let volume := ∏ i, binaryBallVolume (m i) (cap i)
    0 < volume ∧ volume ≤ 2^M ∧ count < 2^(2*M+K+1) ∧
      ∀ i : Fin count, let req := (oracleLightPhysicalRegionalRequestIndex blocks M).symm i
      (Finset.univ.filter fun rank : Fin (2^M) =>
        walshRegionalTranslationGood Γ (catalog req.1).val Finset.univ
          (oracleLightProductRegionSites ep) cap (walshVectorEquiv M req.2)
          (oracleLightPhysicalRegionalDecodeShift M rank.val) = true).card = volume := by
  intro Γ count volume
  have hM : M = ∑ i, m i := by
    simpa [Fintype.card_sigma] using (Fintype.card_congr em).symm
  have hVol : volume ≤ 2^M := by
    rw [hM, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => binaryBallVolume_le _ _)
  let good := oracleLightProductCatalog em ek ep localCatalog
  have hBlocks : blocks = good.card := by simpa using Fintype.card_congr catalog
  have hCard : good.card ≤ 2^(M+K) := by
    have h := Finset.card_le_card_of_injOn (fun Q : WalshBandBlock M K => Q.val)
      (s := good) (t := (Finset.univ : Finset (Finset (Fin (M+K)))))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
    simpa only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] using h
  refine ⟨Finset.prod_pos (fun _ _ => binaryBallVolume_pos _ _), hVol, ?_, ?_⟩
  · calc
      count ≤ 2^(M+K)*2^M := Nat.mul_le_mul_right _ (hBlocks.trans_le hCard)
      _ = 2^(2*M+K) := by rw [← pow_add]; congr 1; omega
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  · intro i req
    have h := (oracleLightProductCatalog_packedVolume em ek ep localCatalog pair hGood
      (catalog req.1).property cap (walshVectorEquiv M req.2)).2.2
    have hDecode (r : Fin (2^M)) :
        oracleLightPhysicalRegionalDecodeShift M r.val = walshVectorEquiv M ((walshWordIndex M).symm r) := by
      simp [oracleLightPhysicalRegionalDecodeShift, r.isLt]
    simpa only [hDecode] using h

/-- A cover of the flattened native request records covers each catalog
block and each packed address in that block. -/
theorem oracleLightPhysicalRegionalUnflattenCover
    {M k blocks : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : Fin blocks → WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (ranks : List ℕ)
    (hCover : ∀ i : Fin (blocks*2^M), ∃ rank ∈ ranks,
      let req := (oracleLightPhysicalRegionalRequestIndex blocks M).symm i
      walshRegionalTranslationGood Γ (block req.1) regions sites cap (walshVectorEquiv M req.2)
        (oracleLightPhysicalRegionalDecodeShift M rank) = true) :
    ∀ b : Fin blocks, ∀ word : Fin M → Bool, ∃ rank ∈ ranks,
      walshRegionalTranslationGood Γ (block b) regions sites cap (walshVectorEquiv M word)
        (oracleLightPhysicalRegionalDecodeShift M rank) = true := by
  intro b word
  obtain ⟨rank,hMem,hTest⟩ := hCover (oracleLightPhysicalRegionalRequestIndex blocks M (b,word))
  exact ⟨rank,hMem,by simpa only [Equiv.symm_apply_apply] using hTest⟩

open Light in
/-- Use the verified rank-ordered writer and shift scan to publish the
physical block's first-hit ordinal table. -/
theorem oracleLightPhysicalRegionalOrdinals_meets
    {lim : Limits} {P : Program} {d entry pFind pTest pXor M k dst shiftTable powers table ctx : ℕ}
    {μ : ℕ → ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (walshTranslationTableBody pFind))
    (hf : P[pFind]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+2 < lim.depth)
    (hDst : dst+2^M ≤ lim.space) (hShiftsRoom : shiftTable+shifts.length ≤ lim.space)
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space)
    (hDstShifts : Apart dst (2^M) shiftTable shifts.length)
    (hDstPowers : Apart dst (2^M) powers M)
    (hDstTable : Apart dst (2^M) table (2^M))
    (hDstCtx : Apart dst (2^M) ctx 3)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hContext : Seg μ ctx [M,powers,table])
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hShifts : ∀ i : Fin shifts.length, μ (shiftTable+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    let accept := fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),shifts.length,shiftTable,ctx] μ
      (2^M*(walshFindTranslationTime shifts.length (80*M+75)+35)+25)
      (fun _ out => WalshTranslationTableLoaded out dst shifts accept ∧ SameOutside μ out dst (2^M)) := by
  intro accept
  refine walshTranslationTable_load_meets shifts accept he (by omega) hDst hSpace (by omega)
    (by omega) (by omega) (by omega) ?_
  intro w mem hFrame
  have keep {base len : ℕ} (ha : Apart dst (2^M) base len) (j : ℕ) (hj : j < len) :
      mem (base+j) = μ (base+j) :=
    hFrame _ (by unfold Apart at ha; unfold Outside; omega)
  have h0 : mem ctx = (M : ℤ) := by
    simpa using (keep hDstCtx 0 (by decide)).trans (hContext 0 (by simp))
  have h1 : mem (ctx+1) = (powers : ℤ) :=
    (keep hDstCtx 1 (by decide)).trans (hContext 1 (by simp))
  have h2 : mem (ctx+2) = (table : ℤ) :=
    (keep hDstCtx 2 (by decide)).trans (hContext 2 (by simp))
  exact oracleLightPhysicalRegionalFind_meets (d := d+1) Γ Q regions sites cap w shifts hf ht hx
    (by omega) (fun i hi => (keep hDstPowers i hi).trans (hPowers i hi))
    hPowersRegion hTableRegion hCtx h0 h1 h2
    (fun q => (keep hDstTable _ (walshWordIndex M q).isLt).trans (hTable q))
    hShiftsRoom (fun i => (keep hDstShifts _ i.isLt).trans (hShifts i)) hSpace hThree hPow

/-- A stored ordinal in the shift-list range agrees with the optional
route entry used by the signed-run identities. -/
theorem oracleLightPhysicalRegionalOrdinal_route
    {M k base : ℕ} {Region : Type*} {mem : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) (q : Fin M → Bool) (i : Fin shifts.length)
    (hLoad : WalshTranslationTableLoaded mem base shifts
      (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift)) :
    mem (base+(walshWordIndex M q).val) = (i.val : ℤ) ↔
      (walshRegionalRouteTable Γ Q regions sites cap shifts).get (walshWordIndex M q) = some i.val := by
  rw [hLoad q,walshRegionalRouteTable_get]
  exact (Int.ofNat_inj).trans (walshTranslationOrdinal_eq_iff shifts _ q i)

open Light in
/-- Publish the first-hit routes for all catalog blocks on one axis. -/
def oracleLightPhysicalRegionalOrdinalCatalogBody (pOrdinal : ℕ) : Stmt :=
  .for 6 (v 2)
    (.call pOrdinal [v 0 +' v 1 *' v 6,v 1,v 3,v 4,v 5 +' k 3 *' v 6] 7) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalOrdinalCatalog_meets
    {lim : Limits} {P : Program}
    {d entry pOrdinal dst M blocks shift ranksCtx fuel : ℕ} {μ : ℕ → ℤ}
    (shifts : List (Fin M → ZMod 2))
    (accept : ℕ → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (hDepth : d < lim.depth) (hDst : dst+2^M*blocks ≤ lim.space)
    (hCtx : ranksCtx+3*blocks ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hCount : (blocks : ℤ) ≤ lim.word)
    (hShifts : (shifts.length : ℤ) ≤ lim.word) (hShift : (shift : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hRun : ∀ b < blocks, ∀ mem, SameOutside μ mem dst (2^M*blocks) →
      Meets lim P pOrdinal (d+1)
        [((dst+2^M*b : ℕ) : ℤ),((2^M : ℕ) : ℤ),shifts.length,shift,((ranksCtx+3*b : ℕ) : ℤ)] mem fuel
        (fun _ out => WalshTranslationTableLoaded out (dst+2^M*b) shifts (accept b) ∧
          SameOutside mem out (dst+2^M*b) (2^M))) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),blocks,shifts.length,shift,ranksCtx] μ
      (blocks*(fuel+65)+25) (fun ret out => ret = 0 ∧
        (∀ b < blocks, WalshTranslationTableLoaded out (dst+2^M*b) shifts (accept b)) ∧
        SameOutside μ out dst (2^M*blocks)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, WalshTranslationTableLoaded mem (dst+2^M*b) shifts (accept b)) ∧
    SameOutside μ mem dst (2^M*blocks)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalOrdinalCatalogBody
  refine Ends.next (blocks*(fuel+65)+15) (Ends.forScratch [7] inv blocks (fuel+55)
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro b loc mem hb hm
    have hBlock := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hCtxBlock := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hCtxBlock
    have hLe : (2^M : ℕ)*b ≤ 2^M*blocks := Nat.mul_le_mul_left _ hb.le
    have hDest : (dst : ℤ)+(2 : ℤ)^M*b ≤ lim.word := by
      have hh : ((dst+2^M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hOff : (2 : ℤ)^M*b ≤ lim.word := by
      have hh : ((2^M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hNonneg : 0 ≤ (2 : ℤ)^M*b := by positivity
    have hPow : (2 : ℤ)^M ≤ lim.word := by exact_mod_cast hWidth
    have hPowN : 0 ≤ (2 : ℤ)^M := by positivity
    light_call (hRun b hb mem hm.2) using Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨hNew,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro j hj
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · intro w
        have hi := (walshWordIndex M w).isLt
        have hBefore := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        change out (dst+2^M*j+(walshWordIndex M w).val) = _
        rw [hKeep _ (by unfold Outside; omega)]
        exact hm.1 j hlt w
      · exact hNew
    · intro x hx
      exact (hKeep x (by unfold Outside at hx ⊢; omega)).trans (hm.2 x hx)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build all routing tables from the concrete shift scan and loaded
acceptance tables. The canonical table and context strides agree with
the regional planner. -/
theorem oracleLightPhysicalRegionalOrdinalCatalogConcrete_meets
    {lim : Limits} {P : Program} {d entry pOrdinal pFind pTest pXor dst M k blocks
      shift powers tables contexts : ℕ} {μ : ℕ → ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (ho : P[pOrdinal]? = some (walshTranslationTableBody pFind))
    (hf : P[pFind]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+3 < lim.depth)
    (hDst : dst+2^M*blocks ≤ lim.space) (hTables : tables+2^M*blocks ≤ lim.space)
    (hCtx : contexts+3*blocks ≤ lim.space) (hShiftRoom : shift+shifts.length ≤ lim.space)
    (hPowRoom : powers+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hCount : (blocks : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hDstShifts : Apart dst (2^M*blocks) shift shifts.length)
    (hDstPowers : Apart dst (2^M*blocks) powers M)
    (hDstTables : Apart dst (2^M*blocks) tables (2^M*blocks))
    (hDstContexts : Apart dst (2^M*blocks) contexts (3*blocks))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hContext : ∀ b < blocks, Seg μ (contexts+3*b) [M,powers,tables+2^M*b])
    (hTable : ∀ b < blocks, ∀ w : Fin M → Bool, μ (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M w) 0))
    (hShifts : ∀ i : Fin shifts.length, μ (shift+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ)) :
    let accept := fun b q shift =>
      walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M q) shift
    let fuel := 2^M*(walshFindTranslationTime shifts.length (80*M+75)+35)+25
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),blocks,shifts.length,shift,contexts] μ
      (blocks*(fuel+65)+25) (fun ret out => ret = 0 ∧
        (∀ b < blocks, WalshTranslationTableLoaded out (dst+2^M*b) shifts (accept b)) ∧
        SameOutside μ out dst (2^M*blocks)) := by
  intro accept fuel
  refine oracleLightPhysicalRegionalOrdinalCatalog_meets (d := d) shifts accept he (by omega)
    hDst hCtx hSpace hWidth hCount (by omega) (by omega) hThree ?_
  intro b hb mem hFrame
  have hBlock := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hb)
  have hCtxBlock := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at hBlock hCtxBlock
  have hBlockD : dst+2^M*b+2^M ≤ dst+2^M*blocks := by omega
  have hBlockT : tables+2^M*b+2^M ≤ tables+2^M*blocks := by omega
  have hBlockC : contexts+3*b+3 ≤ contexts+3*blocks := by omega
  have sep {base len : ℕ} (h : Apart dst (2^M*blocks) base len) {ptr width : ℕ}
      (hl : base ≤ ptr) (hr : ptr+width ≤ base+len) :
      Apart (dst+2^M*b) (2^M) ptr width := by unfold Apart at h ⊢; omega
  have keep {base len : ℕ} (ha : Apart dst (2^M*blocks) base len) (i : ℕ) (hi : i < len) :
      mem (base+i) = μ (base+i) := hFrame _ (by unfold Apart at ha; unfold Outside; omega)
  have hc : Seg mem (contexts+3*b) [M,powers,tables+2^M*b] := by
    intro j hj
    have hj' : j < 3 := by simpa using hj
    rw [Nat.add_assoc,keep hDstContexts _ (by omega),← Nat.add_assoc]
    exact hContext b hb j hj
  have ht' (w : Fin M → Bool) : mem (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M w) 0) := by
    have hi := (walshWordIndex M w).isLt
    rw [Nat.add_assoc,keep hDstTables _ (by omega),← Nat.add_assoc]
    exact hTable b hb w
  exact oracleLightPhysicalRegionalOrdinals_meets (d := d+1) Γ (Q b) regions sites cap shifts
    ho hf ht hx (by omega) (hBlockD.trans hDst) hShiftRoom hPowRoom (hBlockT.trans hTables)
    (hBlockC.trans hCtx) (sep hDstShifts le_rfl le_rfl) (sep hDstPowers le_rfl le_rfl)
    (sep hDstTables (by omega) hBlockT) (sep hDstContexts (by omega) hBlockC)
    (fun i hi => (keep hDstPowers i hi).trans (hPowers i hi)) hc ht'
    (fun i => (keep hDstShifts i.val i.isLt).trans (hShifts i)) hSpace hThree hWidth

open Light in
/-- Generate the active axis catalog in the exact mask order used by the
source-gated reader, without constructing a separate table per query pair. -/
theorem oracleLightPhysicalRegionalSourceOrdinalCatalog_meets
    {lim : Limits} {P : Program} {d entry pOrdinal pFind pTest pXor dst M k
      shift powers tables contexts : ℕ} {μ : ℕ → ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (good : Finset (WalshBandBlock M k))
    (Q : ℕ → WalshBandBlock M k)
    (hOrder : ∀ b : Fin good.card, Q b.val = ((selectorPhysicalGoodRank good).symm b).val)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (ho : P[pOrdinal]? = some (walshTranslationTableBody pFind))
    (hf : P[pFind]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+3 < lim.depth)
    (hDst : dst+2^M*good.card ≤ lim.space) (hTables : tables+2^M*good.card ≤ lim.space)
    (hCtx : contexts+3*good.card ≤ lim.space) (hShiftRoom : shift+shifts.length ≤ lim.space)
    (hPowRoom : powers+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hCount : (good.card : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hDstShifts : Apart dst (2^M*good.card) shift shifts.length)
    (hDstPowers : Apart dst (2^M*good.card) powers M)
    (hDstTables : Apart dst (2^M*good.card) tables (2^M*good.card))
    (hDstContexts : Apart dst (2^M*good.card) contexts (3*good.card))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hContext : ∀ b < good.card, Seg μ (contexts+3*b) [M,powers,tables+2^M*b])
    (hTable : ∀ b < good.card, ∀ w : Fin M → Bool, μ (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M w) 0))
    (hShifts : ∀ i : Fin shifts.length, μ (shift+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ)) :
    let fuel := 2^M*(walshFindTranslationTime shifts.length (80*M+75)+35)+25
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),good.card,shifts.length,shift,contexts] μ
      (good.card*(fuel+65)+25) (fun ret out => ret = 0 ∧
        WalshPhysicalAxisOrdinalCatalogLoaded out dst good shifts
          (fun R q s => walshRegionalTranslationGood Γ R.val regions sites cap (walshVectorEquiv M q) s) ∧
        SameOutside μ out dst (2^M*good.card)) := by
  intro fuel
  refine (oracleLightPhysicalRegionalOrdinalCatalogConcrete_meets Γ Q regions sites cap shifts
    he ho hf ht hx hDepth hDst hTables hCtx hShiftRoom hPowRoom hSpace hWidth hCount hThree
    hDstShifts hDstPowers hDstTables hDstContexts hPowers hContext hTable hShifts).mono le_rfl ?_
  intro ret out h
  refine ⟨h.1,?_,h.2.2⟩
  intro R
  let b := selectorPhysicalGoodRank good R
  have hRow := h.2.1 b.val b.isLt
  dsimp only at hRow
  rw [hOrder b] at hRow
  simpa only [b,Equiv.symm_apply_apply,Nat.mul_comm] using hRow

open Light in
/-- Build the shared active ordinal catalog and the inactive axis's
constant rows once, using disjoint output regions. -/
def oracleLightPhysicalRegionalSourceRouteSetupBody (pCatalog pConstant : ℕ) : Stmt :=
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pConstant [v 6,v 1,v 7] 0

open Light in
theorem oracleLightPhysicalRegionalSourceRouteSetup_meets
    {lim : Limits} {P : Program} {d entry pCatalog pConstant pFill pOrdinal pFind pTest pXor dst constant count M k
      shift powers tables contexts : ℕ} {μ : ℕ → ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (good : Finset (WalshBandBlock M k))
    (Q : ℕ → WalshBandBlock M k)
    (hOrder : ∀ b : Fin good.card, Q b.val = ((selectorPhysicalGoodRank good).symm b).val)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant))
    (hCatalog : P[pCatalog]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (hConstant : P[pConstant]? = some (walshSourceGateConstantCatalogBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hConstantFit : constant+2^M*count ≤ lim.space)
    (hConstantCount : (count : ℤ) ≤ lim.word)
    (hDisjoint : Apart dst (2^M*good.card) constant (2^M*count))
    (ho : P[pOrdinal]? = some (walshTranslationTableBody pFind))
    (hf : P[pFind]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+4 < lim.depth)
    (hDst : dst+2^M*good.card ≤ lim.space) (hTables : tables+2^M*good.card ≤ lim.space)
    (hCtx : contexts+3*good.card ≤ lim.space) (hShiftRoom : shift+shifts.length ≤ lim.space)
    (hPowRoom : powers+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hCount : (good.card : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hDstShifts : Apart dst (2^M*good.card) shift shifts.length)
    (hDstPowers : Apart dst (2^M*good.card) powers M)
    (hDstTables : Apart dst (2^M*good.card) tables (2^M*good.card))
    (hDstContexts : Apart dst (2^M*good.card) contexts (3*good.card))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hContext : ∀ b < good.card, Seg μ (contexts+3*b) [M,powers,tables+2^M*b])
    (hTable : ∀ b < good.card, ∀ w : Fin M → Bool, μ (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M w) 0))
    (hShifts : ∀ i : Fin shifts.length, μ (shift+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ)) :
    let fuel := 2^M*(walshFindTranslationTime shifts.length (80*M+75)+35)+25
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),good.card,shifts.length,shift,contexts,constant,count] μ
      (good.card*(fuel+65)+25+walshSourceGateConstantCatalogTime M count+50) (fun ret out =>
        ret = 0 ∧ WalshPhysicalAxisOrdinalCatalogLoaded out dst good shifts
          (fun R q s => walshRegionalTranslationGood Γ R.val regions sites cap (walshVectorEquiv M q) s) ∧
        (∀ b < count, ∀ q : Fin M → Bool,
          out (constant+2^M*b+(walshWordIndex M q).val) = (b : ℤ)) ∧
        ∀ z, Outside dst (2^M*good.card) z → Outside constant (2^M*count) z → out z = μ z) := by
  intro fuel
  have hActive := oracleLightPhysicalRegionalSourceOrdinalCatalog_meets (d := d+1)
    Γ good Q hOrder regions sites cap shifts hCatalog ho hf ht hx (by omega)
    hDst hTables hCtx hShiftRoom hPowRoom hSpace hWidth hCount hThree hDstShifts hDstPowers
    hDstTables hDstContexts hPowers hContext hTable hShifts
  change Meets lim P pCatalog (d+1) _ μ (good.card*(fuel+65)+25) _ at hActive
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalSourceRouteSetupBody
  light_call hActive with ret mid hActivePost
  have hInactive := walshSourceGateConstantCatalog_meets (d := d+1) (μ := mid)
    hConstant hFill (by omega) hSpace hWidth hConstantCount hConstantFit
  light_call hInactive with ret out hInactivePost
  exact ⟨hInactivePost.1,hActivePost.2.1.frame hInactivePost.2.2 (by simpa only [Nat.mul_comm] using hDisjoint),
    hInactivePost.2.1,fun z hz hConstant => (hInactivePost.2.2 z hConstant).trans
      (hActivePost.2.2 z hz)⟩

open Light in
private theorem oracleLightOrdinalCatalogLive_of_rows {ready : Set ℤ} {base : ℤ}
    {width count : ℕ} (hWidth : 0 < width)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < count →
      OracleWalshInitializedRange ready (base+(width : ℤ)*i) width) :
    OracleWalshInitializedRange ready base ((width*count : ℕ) : ℤ) := by
  intro off hNonneg hBound
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hNonneg
  have hn : n < width*count := by exact_mod_cast hBound
  have hq : n/width < count := (Nat.div_lt_iff_lt_mul hWidth).2 (by simpa [Nat.mul_comm] using hn)
  have hr := Nat.mod_lt n hWidth
  have h := hRows (n/width : ℕ) (by positivity) (by exact_mod_cast hq)
    (n%width : ℕ) (by positivity) (by exact_mod_cast hr)
  have hEq : (width : ℤ)*(n/width : ℕ)+(n%width : ℕ) = n := by
    exact_mod_cast (show width*(n/width)+n%width = n by
      rw [Nat.add_comm]; exact Nat.mod_add_div n width)
  simpa only [add_assoc,hEq] using h

open Light in
/-- The inactive catalog fill initializes every row, including the
entire contiguous output span needed by the weighted reader. -/
theorem oracleLightSourceGateConstantCatalog_initialized
    {lim : Limits} {P : Program} {d t pFill width count : ℕ}
    {a b : State} {r : Set ℤ}
    (hFill : P[pFill]? = some fillBody) (hWidth : 0 < width)
    (hWidthArg : a.loc 1 = (width : ℤ)) (hCountArg : a.loc 2 = (count : ℤ))
    (h : Exec lim P d (walshSourceGateConstantCatalogBody pFill) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshSourceGateConstantCatalogBody pFill) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) ((width*count : ℕ) : ℤ) := by
  unfold walshSourceGateConstantCatalogBody at h ⊢
  cases h with
  | seq hLoop hRet =>
    let want (i : ℤ) := {z : ℤ | ∃ off : ℤ, 0 ≤ off ∧ off < width ∧ z = a.loc 0+(width : ℤ)*i+off}
    obtain ⟨final,hTrack,hRows⟩ :=
      oracleTrackedCallFor_initialized (by decide) (by decide) (by decide) want hFill hLoop (by
        intro τ after live work hLoc _ _ _ hRun
        refine ⟨by simp [OracleNativeExpressionReads],?_⟩
        obtain ⟨done,hInit,hWrite⟩ := oracleLightFill_initialized (r := live) hRun
        refine ⟨done,hInit,?_⟩
        rintro z ⟨off,hn,hb,rfl⟩
        have hCell := hWrite off hn (by simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide) (by decide),hWidthArg] using hb)
        simpa [frame,Expr.val,Op.eval,hLoc 0 (by decide) (by decide),hLoc 1 (by decide) (by decide),hWidthArg] using hCell)
    cases hRet with
    | set hSet =>
      refine ⟨final,.seq hTrack (.set hSet (by trivial)),oracleLightOrdinalCatalogLive_of_rows hWidth ?_⟩
      intro i hi hb off hn ho
      exact hRows i hi (by rwa [hCountArg]) ⟨off,hn,ho,rfl⟩

open Light in
/-- The regional acceptance probe reads the initialized context and
XOR powers, then reads the acceptance bit at the proved XOR address. -/
theorem oracleLightPhysicalRegionalTableTest_initialized
    {lim : Limits} {P : Program} {d t pXor M ctx powers table : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ)) (hT : μ (ctx+2) = (table : ℤ))
    (hCtxLive : OracleWalshInitializedRange r ctx 3)
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTableLive : OracleWalshInitializedRange r table ((2^M : ℕ) : ℤ))
    (h : Exec lim P d (oracleLightPhysicalRegionalTableTestBody pXor)
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ out t) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalTableTestBody pXor)
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ out t r r ∧
      out.mem = μ := by
  unfold oracleLightPhysicalRegionalTableTestBody at h ⊢
  cases h with | seq hCall hRead =>
  cases hCall with | call hSafe hCode hDepth hRun =>
  rw [hx,Option.some.injEq] at hCode
  cases hCode
  have hCtx1 : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by
    rwa [show ((ctx : ℤ)+1).toNat = ctx+1 by omega]
  have hCtx2 : μ ((ctx : ℤ)+2).toNat = (table : ℤ) := by
    rwa [show ((ctx : ℤ)+2).toNat = ctx+2 by omega]
  change Exec lim P (d+1) walshMiddleXorBody
    ⟨frame [(walshWordIndex M word).val,(walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,
      μ ((ctx : ℤ)+1).toNat,μ ctx],μ⟩ _ _ at hRun
  rw [hCtx1,hM] at hRun
  have hX := walshMiddleInverseShift_meets (d := d+1) word shift hx hPowers hPowersRegion hSpace hOne hPow
  obtain ⟨_,hXCode,hEnd⟩ := hX
  rw [hx,Option.some.injEq] at hXCode
  cases hXCode
  obtain ⟨reference,work,hReference,_,hVal⟩ := hEnd
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hReference hRun
  obtain ⟨hTrace,hMem⟩ := oracleLightWalshMiddleXor_initialized (r := r) hPowersLive hRun
  have hReads : ∀ e ∈ [v 0,v 1,.load (v 2 +' k 1),.load (v 2)], OracleNativeExpressionReads
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ r e := by
    have h0 : (ctx : ℤ) ∈ r := by simpa using hCtxLive 0 (by decide) (by decide)
    have h1 := hCtxLive 1 (by decide) (by decide)
    simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,h0,h1]
  cases hRead with | set hRead =>
  refine ⟨.seq (.call hSafe hReads hx hDepth (by
    simpa [Expr.val,Op.eval,frame,hCtx1,hP,hM] using hTrace)) (.set hRead ?_),hMem⟩
  have hOffset := (walshWordIndex M ((walshMiddleShift shift).symm word)).isLt
  have hCell := hTableLive ((walshWordIndex M ((walshMiddleShift shift).symm word)).val : ℤ) (by positivity) (by exact_mod_cast hOffset)
  have hCtxLive2 := hCtxLive 2 (by decide) (by decide)
  simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hMem,hCtx2,hVal.1,hCtxLive2] using hCell

open Light in
/-- Track the actual first-accept scan. The only read in the scan itself
is the shift-list word at the current, bounded loop index. -/
theorem oracleLightWalshFindTranslation_initialized
    {lim : Limits} {P : Program} {d t pTest : ℕ} {callee : Stmt}
    {a b : State} {r : Set ℤ}
    (hTest : P[pTest]? = some callee)
    (hShifts : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (h : Exec lim P d (walshFindTranslationBody pTest) a b t)
    (hQuery : ∀ i, 0 ≤ i → i < a.loc 0 → ∀ mem after work live, r ⊆ live → mem = a.mem →
      let args := [a.loc 2,mem (a.loc 1+i).toNat,a.loc 3]
      Exec lim P (d+1) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame args,mem⟩ after work live final ∧ after.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshFindTranslationBody pTest) a b t r final ∧ b.mem = a.mem := by
  let body : Stmt := .ite (v 4 =' v 0)
    (.call pTest [v 2,M (v 1 +' v 5),v 3] 6 ;;
      .ite (v 6 =' k 1) (.set 4 (v 5)) .skip) .skip
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 5 <' v 0) (body ;; .set 5 (v 5 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j < 4, before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 5) (hMem : before.mem = a.mem) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧ after.mem = a.mem := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by trivial),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 5 < a.loc 0 := by
        simpa only [Cond.Holds,Expr.val,hLoc 0 (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j < 4) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by
          have h4 : j ≠ 4 := by omega
          have h5 : j ≠ 5 := by omega
          have h6 : j ≠ 6 := by omega
          simp [body,h4,h5,h6])).trans (hLoc j hj)
      cases hStep with | seq hBody hInc =>
      have hIndexMid := hBody.loc_eq_of_notMem_assigns (y := 5) (by simp [body])
      have trace {out' : State} {fuel : ℕ} (run : Exec lim P dep body before out' fuel) :
          ∃ ready, OracleNativeInitializedExec lim P dep body before out' fuel live ready ∧ out'.mem = before.mem := by
        unfold body at run ⊢
        cases run with
        | iteFalse hs hf hSkip =>
          cases hSkip
          exact ⟨live,.iteFalse hs hf (by trivial) .skip,rfl⟩
        | iteTrue hs ht hBranch =>
          cases hBranch with | seq hCall hSet =>
          cases hCall with | call hArgs hLink hDepth hSub =>
          rw [hTest,Option.some.injEq] at hLink
          cases hLink
          subst dep
          have hArgsEq : [v 2,M (v 1 +' v 5),v 3].map (·.val before) =
              [a.loc 2,before.mem (a.loc 1+before.loc 5).toNat,a.loc 3] := by
            simp [Expr.val,Op.eval,hLoc 1 (by decide),hLoc 2 (by decide),hLoc 3 (by decide)]
          rw [hArgsEq] at hSub
          obtain ⟨ready,hQueryTrace,hSame⟩ := hQuery _ hIndex hLt _ _ _ live hLive hMem hSub
          have hReads : ∀ e ∈ [v 2,M (v 1 +' v 5),v 3], OracleNativeExpressionReads before live e := by
            have hWord := hLive (hShifts _ hIndex hLt)
            simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc 1 (by decide),hWord]
          rw [← hArgsEq] at hQueryTrace
          have hCallTrace := OracleNativeInitializedExec.call (x := 6) hArgs hReads hTest hDepth hQueryTrace
          cases hSet with
          | iteFalse hs' hf' hSkip =>
            cases hSkip
            exact ⟨ready,.iteTrue hs ht (by trivial) (.seq hCallTrace (.iteFalse hs' hf' (by trivial) .skip)),hSame⟩
          | iteTrue hs' ht' hWrite =>
            cases hWrite with | set hWrite =>
            exact ⟨ready,.iteTrue hs ht (by trivial)
              (.seq hCallTrace (.iteTrue hs' ht' (by trivial) (.set hWrite (by trivial)))),hSame⟩
      obtain ⟨ready,hTrace,hSame⟩ := trace hBody
      cases hInc with | set hInc =>
      obtain ⟨final,hTail,hFinal⟩ := ih hDep rfl ready (hLive.trans hTrace.keeps)
        hFixed (by simp [Expr.val,Op.eval,hIndexMid]; omega) (hSame.trans hMem)
      exact ⟨final,.whileTrue hSafe hCond (by trivial) (.seq hTrace (.set hInc (by trivial))) hTail,hFinal⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshFindTranslationBody Stmt.for at h ⊢
  cases h with | seq hStart hRest =>
  cases hStart with | set hStart =>
  cases hRest with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hFinal⟩ := loop hLoop rfl rfl r Set.Subset.rfl
    (fun j hj => by
      have h4 : j ≠ 4 := by omega
      have h5 : j ≠ 5 := by omega
      simp [Function.update_of_ne h4,Function.update_of_ne h5]) (by simp [Expr.val]) rfl
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.set hStart (by trivial))
    (.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial))),hFinal⟩

open Light in
/-- Run the actual regional acceptance test at each visited shift. The
scan reuses the same initialized context, power table and acceptance table. -/
theorem oracleLightPhysicalRegionalFindTranslation_initialized
    {lim : Limits} {P : Program} {d t pTest pXor M ctx powers table shiftBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (word : Fin M → Bool) (shifts : List (Fin M → ZMod 2))
    (he : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hShiftWords : ∀ i : Fin shifts.length, μ (shiftBase+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ)) (hT : μ (ctx+2) = (table : ℤ))
    (hCtxLive : OracleWalshInitializedRange r ctx 3)
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTableLive : OracleWalshInitializedRange r table ((2^M : ℕ) : ℤ))
    (hShiftLive : OracleWalshInitializedRange r shiftBase shifts.length)
    (h : Exec lim P d (walshFindTranslationBody pTest)
      ⟨frame [shifts.length,shiftBase,(walshWordIndex M word).val,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshFindTranslationBody pTest)
      ⟨frame [shifts.length,shiftBase,(walshWordIndex M word).val,ctx],μ⟩ out t r final ∧ out.mem = μ := by
  have hCore : ∀ (i : ℤ), 0 ≤ i → i < shifts.length → ∀ after work live, r ⊆ live →
      Exec lim P (d+1) (oracleLightPhysicalRegionalTableTestBody pXor)
        ⟨frame [(walshWordIndex M word).val,μ ((shiftBase : ℤ)+i).toNat,ctx],μ⟩ after work →
      OracleNativeInitializedExec lim P (d+1) (oracleLightPhysicalRegionalTableTestBody pXor)
        ⟨frame [(walshWordIndex M word).val,μ ((shiftBase : ℤ)+i).toNat,ctx],μ⟩ after work live live ∧
        after.mem = μ := by
    intro i hi hb after work live hLive run
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let j : Fin shifts.length := ⟨n,by exact_mod_cast hb⟩
    rw [← Nat.cast_add,Int.toNat_natCast,hShiftWords j] at run ⊢
    exact oracleLightPhysicalRegionalTableTest_initialized word (shifts.get j) hx hPowers
      hPowersRegion hSpace hOne hPow hM hP hT (hCtxLive.mono hLive) (hPowersLive.mono hLive)
      (hTableLive.mono hLive) run
  obtain ⟨final,hTrace,hMem⟩ := oracleLightWalshFindTranslation_initialized he hShiftLive h
    (by
      intro i hi hb mem after work live hLive hSame args run
      subst mem
      obtain ⟨hTrack,hEnd⟩ := hCore i hi hb after work live hLive run
      exact ⟨live,hTrack,hEnd⟩)
  exact ⟨final,hTrace,hMem⟩

open Light in
/-- Publish one initialized ordinal row by tracking each native search
call and the following store. -/
theorem oracleLightWalshTranslationTable_initialized
    {lim : Limits} {P : Program} {d t pRoute : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hRoute : P[pRoute]? = some callee)
    (h : Exec lim P d (walshTranslationTableBody pRoute) a b t)
    (hSearch : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ mem after work live, r ⊆ live →
      (∀ z, keep z → mem z = a.mem z) →
      let args := [a.loc 2,a.loc 3,i,a.loc 4]
      Exec lim P (d+1) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame args,mem⟩ after work live final ∧ after.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) (a.loc 1) ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  let body := .call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 5 <' v 1) (body ;; .set 5 (v 5 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j ≠ 5, j ≠ 6 → before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 5)
      (hStable : ∀ z, keep z → before.mem z = a.mem z)
      (hPrefix : OracleWalshInitializedRange live (a.loc 0) (before.loc 5)) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        OracleWalshInitializedRange final (a.loc 0) (a.loc 1) ∧
        (∀ z, keep z → after.mem z = a.mem z) := by
    induction hRun generalizing live with
    | @whileFalse dep before c step hSafe hStop =>
      cases hCode
      have hGe : ¬ before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hStop
      exact ⟨live,.whileFalse hSafe hStop (by trivial),fun i hi hb => hPrefix i hi (by omega),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j ≠ 5) (hk : j ≠ 6) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by simp [body,hj,hk])).trans (hLoc j hj hk)
      cases hStep with | seq hBody hInc =>
      change Exec lim P dep (.call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)) _ _ _ at hBody
      cases hBody with | seq hCall hStore =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hRoute,Option.some.injEq] at hLink
      cases hLink
      subst dep
      have hArgsEq : [v 2,v 3,v 5,v 4].map (·.val before) =
          [a.loc 2,a.loc 3,before.loc 5,a.loc 4] := by
        simp [Expr.val,hLoc 2 (by decide) (by decide),hLoc 3 (by decide) (by decide),
          hLoc 4 (by decide) (by decide)]
      rw [hArgsEq] at hSub
      obtain ⟨ready,hTrace,hReadOnly⟩ := hSearch _ hIndex hLt _ _ _ live hLive hStable hSub
      cases hStore with | store hs0 hs1 hs2 =>
      cases hInc with | set hSet =>
      have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := ready)
        hs0 hs1 hs2 (by trivial) (by trivial)
      have hNew : OracleWalshInitializedRange (insert (a.loc 0+before.loc 5) ready)
          (a.loc 0) (before.loc 5+1) := by
        intro i hi hb
        by_cases he : i = before.loc 5
        · exact Or.inl (by rw [he])
        · exact Or.inr (hTrace.keeps (hPrefix i hi (by omega)))
      obtain ⟨final,hTail,hResult,hPreserved⟩ := ih rfl rfl _ (hLive.trans (hTrace.keeps.trans hStored.keeps))
        hFixed (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz
          simp only [State.mem,Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 6),
            Function.update_of_ne (by decide : 5 ≠ 6),hLoc 0 (by decide) (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hReadOnly]
          exact hStable z hz)
        (by simpa [Expr.val,Op.eval,hLoc 0 (by decide) (by decide)] using hNew)
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRoute hDepth
          (by rwa [hArgsEq])) hStored) (.set hSet (by trivial))) hTail,hResult,hPreserved⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshTranslationTableBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hRange,hPreserved⟩ := loop hLoop rfl rfl r Set.Subset.rfl
    (fun j hj _ => by simp [Function.update_of_ne hj]) (by simp [Expr.val]) (fun _ _ => rfl)
    (by intro i hi hb; simp [Expr.val] at hb; omega)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial)),hRange,hPreserved⟩

open Light in
/-- Connect the row-writing loop to the native first-accept scan. -/
theorem oracleLightWalshTranslationTable_fromScan_initialized
    {lim : Limits} {P : Program} {d t pRoute pTest : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hRoute : P[pRoute]? = some (walshFindTranslationBody pTest))
    (hTest : P[pTest]? = some callee)
    (hShifts : OracleWalshInitializedRange r (a.loc 3) (a.loc 2))
    (h : Exec lim P d (walshTranslationTableBody pRoute) a b t)
    (hQuery : ∀ word, 0 ≤ word → word < a.loc 1 → ∀ i, 0 ≤ i → i < a.loc 2 →
      ∀ mem after work live, r ⊆ live → (∀ z, keep z → mem z = a.mem z) →
      let args := [word,mem (a.loc 3+i).toNat,a.loc 4]
      Exec lim P (d+2) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) callee
        ⟨frame args,mem⟩ after work live final ∧ after.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) (a.loc 1) ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  refine oracleLightWalshTranslationTable_initialized keep hDisjoint hRoute h ?_
  intro word hw hWord mem after work live hKeep hStable args hScan
  obtain ⟨final,hTrack,hSame⟩ := oracleLightWalshFindTranslation_initialized
    (a := ⟨frame args,mem⟩) hTest (hShifts.mono hKeep) hScan
    (fun i hi hb next target time ready hLive hNext =>
      hQuery word hw hWord i hi hb next target time ready (hKeep.trans hLive)
        (fun z hz => (congrFun hNext z).trans (hStable z hz)))
  exact ⟨final,hTrack,hSame⟩

open Light in
/-- Initialize a complete regional ordinal row with the concrete
scan and acceptance test, framing their shared input arrays. -/
theorem oracleLightPhysicalRegionalOrdinalRow_initialized
    {lim : Limits} {P : Program} {d t pRoute pTest pXor M dst ctx powers table shiftBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (shifts : List (Fin M → ZMod 2))
    (hRoute : P[pRoute]? = some (walshFindTranslationBody pTest))
    (hTest : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hShiftWords : ∀ i : Fin shifts.length, μ (shiftBase+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ)) (hT : μ (ctx+2) = (table : ℤ))
    (hCtxLive : OracleWalshInitializedRange r ctx 3)
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTableLive : OracleWalshInitializedRange r table ((2^M : ℕ) : ℤ))
    (hShiftLive : OracleWalshInitializedRange r shiftBase shifts.length)
    (hCtxSep : Apart dst (2^M) ctx 3) (hPowersSep : Apart dst (2^M) powers M)
    (hShiftSep : Apart dst (2^M) shiftBase shifts.length)
    (h : Exec lim P d (walshTranslationTableBody pRoute)
      ⟨frame [dst,((2^M : ℕ) : ℤ),shifts.length,shiftBase,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute)
      ⟨frame [dst,((2^M : ℕ) : ℤ),shifts.length,shiftBase,ctx],μ⟩ out t r final ∧
      OracleWalshInitializedRange final dst ((2^M : ℕ) : ℤ) ∧ SameOutside μ out.mem dst (2^M) := by
  let keep := Outside dst (2^M)
  have hDisjoint (i : ℤ) (hi : 0 ≤ i) (hb : i < ((2^M : ℕ) : ℤ)) (z : ℕ) (hz : keep z) :
      ((dst : ℤ)+i).toNat ≠ z := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [← Nat.cast_add,Int.toNat_natCast]
    have hn : n < 2^M := by exact_mod_cast hb
    unfold keep Outside at hz
    omega
  refine oracleLightWalshTranslationTable_initialized keep hDisjoint hRoute h ?_
  intro i hi hb mem after work live hLive hStable args hScan
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  change (n : ℤ) < ((2^M : ℕ) : ℤ) at hb
  let index : Fin (2^M) := ⟨n,by exact_mod_cast hb⟩
  let word := (walshWordIndex M).symm index
  have hRank : (walshWordIndex M word).val = n :=
    congrArg Fin.val ((walshWordIndex M).apply_symm_apply index)
  have hKeep {p len : ℕ} (hs : Apart dst (2^M) p len) {j : ℕ} (hj : j < len) :
      mem (p+j) = μ (p+j) := hStable _ (by unfold keep Outside; unfold Apart at hs; omega)
  have hM' : mem ctx = (M : ℤ) := by simpa using (hKeep hCtxSep (j := 0) (by decide)).trans (by simpa using hM)
  have hScan' : Exec lim P (d+1) (walshFindTranslationBody pTest)
      ⟨frame [shifts.length,shiftBase,(walshWordIndex M word).val,ctx],mem⟩ after work := by
    rw [hRank]
    exact hScan
  obtain ⟨final,hTrack,hMem⟩ := oracleLightPhysicalRegionalFindTranslation_initialized word shifts hTest hx
    (fun j => (hKeep hShiftSep j.isLt).trans (hShiftWords j))
    (fun j hj => (hKeep hPowersSep hj).trans (hPowers j hj)) hPowersRegion hSpace hOne hPow
    hM' ((hKeep hCtxSep (by decide)).trans hP) ((hKeep hCtxSep (by decide)).trans hT)
    (hCtxLive.mono hLive) (hPowersLive.mono hLive) (hTableLive.mono hLive) (hShiftLive.mono hLive) hScan'
  rw [hRank] at hTrack
  exact ⟨final,hTrack,hMem⟩

open Light in
/-- Assemble the full initialized active catalog from its actual native
ordinal-table calls, using the same row stride as the source selector. -/
theorem oracleLightPhysicalRegionalOrdinalCatalog_initialized
    {lim : Limits} {P : Program} {d t pOrdinal width blocks : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (inv : (ℕ → ℤ) → Prop) (hInv : inv a.mem)
    (hOrdinal : P[pOrdinal]? = some callee) (hWidth : 0 < width)
    (hWidthArg : a.loc 1 = (width : ℤ)) (hBlockArg : a.loc 2 = (blocks : ℤ))
    (h : Exec lim P d (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal) a b t)
    (hRow : ∀ (i : ℤ), 0 ≤ i → i < blocks → ∀ mem after work live, r ⊆ live → inv mem →
      let dst := a.loc 0+(width : ℤ)*i
      let args := [dst,width,a.loc 3,a.loc 4,a.loc 5+3*i]
      Exec lim P (d+1) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame args,mem⟩ after work live final ∧ OracleWalshInitializedRange final dst width ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) ((width*blocks : ℕ) : ℤ) ∧ inv b.mem := by
  unfold oracleLightPhysicalRegionalOrdinalCatalogBody at h ⊢
  cases h with
  | seq hLoop hRet =>
    let want (i : ℤ) := {z : ℤ | ∃ off : ℤ, 0 ≤ off ∧ off < width ∧ z = a.loc 0+(width : ℤ)*i+off}
    obtain ⟨final,hTrack,hRows,hPreserved⟩ :=
      oracleTrackedCallFor_withFrame_initialized (by decide) (by decide) (by decide) want inv hOrdinal hLoop hInv (by
        intro τ after live work hLoc hLive hNonneg hBlock hStable hRun
        refine ⟨by simp [OracleNativeExpressionReads],?_⟩
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc 0 (by decide) (by decide),
          hLoc 1 (by decide) (by decide),hLoc 3 (by decide) (by decide),hLoc 4 (by decide) (by decide),
          hLoc 5 (by decide) (by decide),hWidthArg] at hRun ⊢
        obtain ⟨done,hInit,hWrite,hStableNext⟩ :=
          hRow (τ.loc 6) hNonneg (by rwa [hBlockArg] at hBlock) τ.mem after work live hLive hStable hRun
        refine ⟨done,hInit,?_,hStableNext⟩
        rintro z ⟨off,hn,hb,rfl⟩
        exact hWrite off hn hb)
    cases hRet with
    | set hSet =>
      refine ⟨final,.seq hTrack (.set hSet (by trivial)),oracleLightOrdinalCatalogLive_of_rows hWidth ?_,hPreserved⟩
      intro i hi hb off hn ho
      exact hRows i hi (by rwa [hBlockArg]) ⟨off,hn,ho,rfl⟩

open Light in
/-- The setup's active and constant catalog calls leave both complete
output spans initialized for the following batch. -/
theorem oracleLightPhysicalRegionalSourceRouteSetup_initialized
    {lim : Limits} {P : Program} {d t pCatalog pConstant pOrdinal pFill width blocks count : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (inv : (ℕ → ℤ) → Prop) (hInv : inv a.mem)
    (hCatalog : P[pCatalog]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (hConstant : P[pConstant]? = some (walshSourceGateConstantCatalogBody pFill))
    (hOrdinal : P[pOrdinal]? = some callee)
    (hFill : P[pFill]? = some fillBody) (hWidth : 0 < width)
    (hWidthArg : a.loc 1 = (width : ℤ)) (hBlockArg : a.loc 2 = (blocks : ℤ))
    (hCountArg : a.loc 7 = (count : ℤ))
    (h : Exec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant) a b t)
    (hRow : ∀ (i : ℤ), 0 ≤ i → i < blocks → ∀ mem after work live, r ⊆ live → inv mem →
      let dst := a.loc 0+(width : ℤ)*i
      let args := [dst,width,a.loc 3,a.loc 4,a.loc 5+3*i]
      Exec lim P (d+2) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) callee
        ⟨frame args,mem⟩ after work live final ∧ OracleWalshInitializedRange final dst width ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant)
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 0) ((width*blocks : ℕ) : ℤ) ∧
      OracleWalshInitializedRange final (a.loc 6) ((width*count : ℕ) : ℤ) := by
  unfold oracleLightPhysicalRegionalSourceRouteSetupBody at h ⊢
  cases h with
  | seq hFirst hTail =>
    cases hFirst with
    | call hs hc hd hRun =>
      rw [hCatalog,Option.some.injEq] at hc
      cases hc
      obtain ⟨ready,hTrack,hActiveSpan,_⟩ :=
        oracleLightPhysicalRegionalOrdinalCatalog_initialized (r := r) (a := ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5],a.mem⟩)
          inv hInv hOrdinal hWidth hWidthArg hBlockArg hRun hRow
      cases hTail with
      | call hs' hc' hd' hRun' =>
        rw [hConstant,Option.some.injEq] at hc'
        cases hc'
        obtain ⟨final,hLast,hInactiveSpan⟩ := oracleLightSourceGateConstantCatalog_initialized
          (r := ready) hFill hWidth (by simpa [frame,Expr.val] using hWidthArg)
          (by simpa [frame,Expr.val] using hCountArg) hRun'
        exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hCatalog hd hTrack)
          (.call hs' (by simp [OracleNativeExpressionReads]) hConstant hd' hLast),
          hActiveSpan.mono hLast.keeps,by simpa [frame,Expr.val] using hInactiveSpan⟩

open Light in
/-- Initialize both source-route catalogs using the concrete regional
acceptance scan for each active mask row. -/
theorem oracleLightPhysicalRegionalSourceRouteSetup_concrete_initialized
    {lim : Limits} {P : Program}
    {d t pCatalog pConstant pOrdinal pRoute pTest pXor pFill M dst constant blocks count
      powers tables contexts shiftBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (shifts : List (Fin M → ZMod 2))
    (hCatalog : P[pCatalog]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (hConstant : P[pConstant]? = some (walshSourceGateConstantCatalogBody pFill))
    (hOrdinal : P[pOrdinal]? = some (walshTranslationTableBody pRoute))
    (hRoute : P[pRoute]? = some (walshFindTranslationBody pTest))
    (hTest : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hFill : P[pFill]? = some fillBody)
    (hShiftWords : ∀ i : Fin shifts.length, μ (shiftBase+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hContext : ∀ i < blocks, Seg μ (contexts+3*i) [M,powers,tables+2^M*i])
    (hCtxLive : OracleWalshInitializedRange r contexts ((3*blocks : ℕ) : ℤ))
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTablesLive : OracleWalshInitializedRange r tables ((2^M*blocks : ℕ) : ℤ))
    (hShiftLive : OracleWalshInitializedRange r shiftBase shifts.length)
    (hCtxSep : Apart dst (2^M*blocks) contexts (3*blocks))
    (hPowersSep : Apart dst (2^M*blocks) powers M)
    (hShiftSep : Apart dst (2^M*blocks) shiftBase shifts.length)
    (h : Exec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant)
      ⟨frame [dst,((2^M : ℕ) : ℤ),blocks,shifts.length,shiftBase,contexts,constant,count],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant)
      ⟨frame [dst,((2^M : ℕ) : ℤ),blocks,shifts.length,shiftBase,contexts,constant,count],μ⟩ out t r final ∧
      OracleWalshInitializedRange final dst ((2^M*blocks : ℕ) : ℤ) ∧
      OracleWalshInitializedRange final constant ((2^M*count : ℕ) : ℤ) := by
  let inv (mem : ℕ → ℤ) := SameOutside μ mem dst (2^M*blocks)
  refine oracleLightPhysicalRegionalSourceRouteSetup_initialized inv (fun _ _ => rfl)
    hCatalog hConstant hOrdinal hFill (by positivity) rfl rfl rfl h ?_
  intro i hi hb mem after work live hLive hStable row args hExec
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hn : n < blocks := by exact_mod_cast hb
  let rowBase := dst+2^M*n
  let ctx := contexts+3*n
  let table := tables+2^M*n
  have hRowEnd : rowBase+2^M ≤ dst+2^M*blocks := by
    have hMul := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hn)
    rw [Nat.mul_succ] at hMul
    dsimp [rowBase]
    omega
  have hCtxEnd : ctx+3 ≤ contexts+3*blocks := by dsimp [ctx]; omega
  have hTableEnd : table+2^M ≤ tables+2^M*blocks := by
    have hMul := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hn)
    rw [Nat.mul_succ] at hMul
    dsimp [table]
    omega
  have hKeep {p len off : ℕ} (hs : Apart dst (2^M*blocks) p len) (hoff : off < len) :
      mem (p+off) = μ (p+off) := hStable _ (by unfold Apart at hs; unfold Outside; omega)
  have hField (w : ℕ) (hw : w < 3) : mem (ctx+w) = μ (ctx+w) := by
    have hOffset : 3*n+w < 3*blocks := by dsimp [ctx] at hCtxEnd; omega
    simpa [ctx,Nat.add_assoc] using hKeep hCtxSep hOffset
  have hCtxData := hContext n hn
  have hM : mem ctx = (M : ℤ) := by
    simpa using (hField 0 (by decide)).trans (hCtxData.get (i := 0) (by change 0 < 3; decide))
  have hP : mem (ctx+1) = (powers : ℤ) :=
    (hField 1 (by decide)).trans (hCtxData.get (i := 1) (by change 1 < 3; decide))
  have hT : mem (ctx+2) = (table : ℤ) :=
    (hField 2 (by decide)).trans (hCtxData.get (i := 2) (by change 2 < 3; decide))
  have narrow {p len offset size : ℕ} (hSpan : OracleWalshInitializedRange r p (len : ℤ))
      (hSub : offset+size ≤ len) :
      OracleWalshInitializedRange live ((p+offset : ℕ) : ℤ) (size : ℤ) := by
    intro off hNonneg hBound
    have hz : ((offset : ℤ)+size) ≤ len := by exact_mod_cast hSub
    have hCell := hLive (hSpan ((offset : ℤ)+off) (by positivity) (by omega))
    simpa only [Nat.cast_add,add_assoc] using hCell
  have hExec' : Exec lim P (d+2) (walshTranslationTableBody pRoute)
      ⟨frame [rowBase,((2^M : ℕ) : ℤ),shifts.length,shiftBase,ctx],mem⟩ after work := by
    simpa [args,row,rowBase,ctx,frame,Nat.cast_add,Nat.cast_mul] using hExec
  obtain ⟨final,hTrack,hRowLive,hFrame⟩ := oracleLightPhysicalRegionalOrdinalRow_initialized shifts
    hRoute hTest hx (fun j => (hKeep hShiftSep j.isLt).trans (hShiftWords j))
    (fun j hj => (hKeep hPowersSep hj).trans (hPowers j hj)) hPowersRegion hSpace hOne hPow
    hM hP hT (narrow (offset := 3*n) (size := 3) hCtxLive (by dsimp [ctx] at hCtxEnd; omega))
    (hPowersLive.mono hLive) (narrow (offset := 2^M*n) (size := 2^M) hTablesLive (by dsimp [table] at hTableEnd; omega))
    (hShiftLive.mono hLive)
    (by unfold Apart at hCtxSep ⊢; dsimp [rowBase,ctx] at *; omega)
    (by unfold Apart at hPowersSep ⊢; dsimp [rowBase] at *; omega)
    (by unfold Apart at hShiftSep ⊢; dsimp [rowBase] at *; omega) hExec'
  refine ⟨final,?_,?_,?_⟩
  · simpa [args,row,rowBase,ctx,frame,Nat.cast_add,Nat.cast_mul] using hTrack
  · simpa [row,rowBase,frame,Nat.cast_add,Nat.cast_mul] using hRowLive
  · intro z hz
    exact (hFrame z (by unfold Outside at hz ⊢; dsimp [rowBase] at *; omega)).trans (hStable z hz)

open Light in
/-- Return initialized, authenticated route catalogs and their exact
setup charge from a single native execution. -/
theorem oracleLightPhysicalRegionalSourceRouteSetup_exact_initialized
    {lim : Limits} {P : Program} {d t entry pCatalog pConstant pFill pOrdinal pFind pTest pXor dst constant count M k
      shift powers tables contexts : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (good : Finset (WalshBandBlock M k))
    (Q : ℕ → WalshBandBlock M k)
    (hOrder : ∀ b : Fin good.card, Q b.val = ((selectorPhysicalGoodRank good).symm b).val)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant))
    (hCatalog : P[pCatalog]? = some (oracleLightPhysicalRegionalOrdinalCatalogBody pOrdinal))
    (hConstant : P[pConstant]? = some (walshSourceGateConstantCatalogBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hConstantFit : constant+2^M*count ≤ lim.space)
    (hConstantCount : (count : ℤ) ≤ lim.word)
    (hDisjoint : Apart dst (2^M*good.card) constant (2^M*count))
    (ho : P[pOrdinal]? = some (walshTranslationTableBody pFind))
    (hf : P[pFind]? = some (walshFindTranslationBody pTest))
    (ht : P[pTest]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+4 < lim.depth)
    (hDst : dst+2^M*good.card ≤ lim.space) (hTables : tables+2^M*good.card ≤ lim.space)
    (hCtx : contexts+3*good.card ≤ lim.space) (hShiftRoom : shift+shifts.length ≤ lim.space)
    (hPowRoom : powers+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hCount : (good.card : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hDstShifts : Apart dst (2^M*good.card) shift shifts.length)
    (hDstPowers : Apart dst (2^M*good.card) powers M)
    (hDstTables : Apart dst (2^M*good.card) tables (2^M*good.card))
    (hDstContexts : Apart dst (2^M*good.card) contexts (3*good.card))
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hContext : ∀ b < good.card, Seg μ (contexts+3*b) [M,powers,tables+2^M*b])
    (hTable : ∀ b < good.card, ∀ w : Fin M → Bool, μ (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) regions sites cap (walshVectorEquiv M w) 0))
    (hShifts : ∀ i : Fin shifts.length, μ (shift+i.val) =
      ((walshWordIndex M (fun j => walshBitEquiv.symm (shifts.get i j))).val : ℤ))
    (hCtxLive : OracleWalshInitializedRange r contexts ((3*good.card : ℕ) : ℤ))
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTablesLive : OracleWalshInitializedRange r tables ((2^M*good.card : ℕ) : ℤ))
    (hShiftLive : OracleWalshInitializedRange r shift shifts.length)
    (hRun : Exec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant)
      ⟨frame [dst,((2^M : ℕ) : ℤ),good.card,shifts.length,shift,contexts,constant,count],μ⟩ out t) :
    let fuel := 2^M*(walshFindTranslationTime shifts.length (80*M+75)+35)+25
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalSourceRouteSetupBody pCatalog pConstant)
      ⟨frame [dst,((2^M : ℕ) : ℤ),good.card,shifts.length,shift,contexts,constant,count],μ⟩ out t r final ∧
      t ≤ good.card*(fuel+65)+25+walshSourceGateConstantCatalogTime M count+50 ∧
      OracleWalshInitializedRange final dst ((2^M*good.card : ℕ) : ℤ) ∧
      OracleWalshInitializedRange final constant ((2^M*count : ℕ) : ℤ) ∧
      WalshPhysicalAxisOrdinalCatalogLoaded out.mem dst good shifts
        (fun R q s => walshRegionalTranslationGood Γ R.val regions sites cap (walshVectorEquiv M q) s) ∧
      (∀ b < count, ∀ q : Fin M → Bool,
        out.mem (constant+2^M*b+(walshWordIndex M q).val) = (b : ℤ)) ∧
      ∀ z, Outside dst (2^M*good.card) z → Outside constant (2^M*count) z → out.mem z = μ z := by
  intro fuel
  obtain ⟨final,hTrace,hActive,hInactive⟩ :=
    oracleLightPhysicalRegionalSourceRouteSetup_concrete_initialized shifts
      hCatalog hConstant ho hf ht hx hFill hShifts hPowers hPowRoom hSpace (by omega) hWidth hContext
      hCtxLive hPowersLive hTablesLive hShiftLive hDstContexts hDstPowers hDstShifts hRun
  have hSpec := oracleLightPhysicalRegionalSourceRouteSetup_meets Γ good Q hOrder regions sites cap shifts
    he hCatalog hConstant hFill hConstantFit hConstantCount hDisjoint ho hf ht hx hDepth hDst
    hTables hCtx hShiftRoom hPowRoom hSpace hWidth hCount hThree hDstShifts hDstPowers hDstTables
    hDstContexts hPowers hContext hTable hShifts
  obtain ⟨_,hCode,hEnds⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ref,work,hRef,hFuel,hPost⟩ := hEnds
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef hRun
  exact ⟨final,hTrace,hFuel,hActive,hInactive,hPost.2⟩

/-- Charge catalog setup by the number of active rows times the shift
scan length, plus one fill for each inactive shift. -/
theorem oracleLightPhysicalRegionalSourceRouteSetup_time_le (M blocks shifts count : ℕ) :
    blocks*(2^M*(walshFindTranslationTime shifts (80*M+75)+35)+25+65)+25+
      walshSourceGateConstantCatalogTime M count+50 ≤
      2^M*((blocks*(shifts+1)+count+1)*(80*M+220))+100 := by
  let width := (2 : ℕ)^M
  have hWidth : 1 ≤ width := Nat.one_le_pow _ _ (by decide)
  have h90 : 90 ≤ width*90 := by simpa using Nat.mul_le_mul_right 90 hWidth
  have hActive : width*(walshFindTranslationTime shifts (80*M+75)+35)+25+65 ≤
      width*((shifts+1)*(80*M+220)) := calc
    _ ≤ width*(shifts*(80*M+130)+65)+width*90 := by
      unfold walshFindTranslationTime
      have hEq : 80*M+75+55 = 80*M+130 := by omega
      rw [hEq, show shifts*(80*M+130)+30+35 = shifts*(80*M+130)+65 by omega]
      omega
    _ = width*(shifts*(80*M+130)+155) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ shifts*(80*M+220)+(80*M+220) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        _ = _ := by ring
  have hInactive : walshSourceGateConstantCatalogTime M count ≤
      width*((count+1)*(80*M+220))+25 := by
    refine (walshSourceGateConstantCatalogTime_le M count).trans (Nat.add_le_add_right ?_ 25)
    apply Nat.mul_le_mul_left
    unfold walshFindTranslationTime
    rw [show 80*M+75+55 = 80*M+130 by omega]
    calc
      _ ≤ count*(80*M+220)+(80*M+220) := by
        have hh := Nat.mul_le_mul_left count (show 80*M+130 ≤ 80*M+220 by omega)
        omega
      _ = _ := by ring
  calc
    _ ≤ blocks*(width*((shifts+1)*(80*M+220)))+25+(width*((count+1)*(80*M+220))+25)+50 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left blocks hActive) 25)
        hInactive) 50
    _ = _ := by dsimp [width]; ring

/-- Supply one inactive-axis row to the cell reader from the shared
catalog's initialized span and loaded ordinals. -/
theorem oracleLightSourceGateConstantCatalog_row {M base count : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ} (i : Fin count)
    (hLive : OracleWalshInitializedRange ready base ((2^M*count : ℕ) : ℤ))
    (hLoaded : ∀ b < count, ∀ q : Fin M → Bool,
      mem (base+2^M*b+(walshWordIndex M q).val) = (b : ℤ)) :
    OracleWalshInitializedRange ready ((base+2^M*i.val : ℕ) : ℤ) ((2^M : ℕ) : ℤ) ∧
      ∀ q : Fin M → Bool, mem (base+2^M*i.val+(walshWordIndex M q).val) = (i.val : ℤ) := by
  refine ⟨?_,hLoaded i.val i.isLt⟩
  intro off hNonneg hBound
  have hEnd := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at hEnd
  have hEndZ : ((2^M*i.val+2^M : ℕ) : ℤ) ≤ ((2^M*count : ℕ) : ℤ) := by exact_mod_cast hEnd
  have hCell := hLive (((2^M*i.val : ℕ) : ℤ)+off) (by positivity)
    (by push_cast at hEndZ hBound ⊢; omega)
  simpa only [Nat.cast_add,add_assoc] using hCell

/-- Select the two initialized route spans for the source-gated cell
reader from the shared active and constant catalogs for both axes. -/
theorem oracleLightSourceGatedCatalogs_forCell
    {M k activeL activeR constantL constantR bound : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (right : Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (shiftL : Fin shiftsL.length) (shiftR : Fin shiftsR.length)
    (gateL gateR : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (hActiveL : WalshPhysicalAxisOrdinalCatalogLoaded μ activeL good shiftsL gateL)
    (hActiveR : WalshPhysicalAxisOrdinalCatalogLoaded μ activeR good shiftsR gateR)
    (hLiveAL : OracleWalshInitializedRange live activeL ((max 1 good.card*2^M : ℕ) : ℤ))
    (hLiveAR : OracleWalshInitializedRange live activeR ((max 1 good.card*2^M : ℕ) : ℤ))
    (hLiveCL : OracleWalshInitializedRange live constantL ((2^M*shiftsL.length : ℕ) : ℤ))
    (hLiveCR : OracleWalshInitializedRange live constantR ((2^M*shiftsR.length : ℕ) : ℤ))
    (hConstantL : ∀ b < shiftsL.length, ∀ q : Fin M → Bool,
      μ (constantL+2^M*b+(walshWordIndex M q).val) = (b : ℤ))
    (hConstantR : ∀ b < shiftsR.length, ∀ q : Fin M → Bool,
      μ (constantR+2^M*b+(walshWordIndex M q).val) = (b : ℤ))
    (hFitAL : activeL+max 1 good.card*2^M ≤ bound)
    (hFitAR : activeR+max 1 good.card*2^M ≤ bound)
    (hFitCL : constantL+2^M*shiftsL.length ≤ bound)
    (hFitCR : constantR+2^M*shiftsR.length ≤ bound) :
    let leftBase := if right then constantL+shiftL.val*2^M else activeL
    let rightBase := if right then activeR else constantR+shiftR.val*2^M
    let rowsL := if right then 1 else max 1 good.card
    let rowsR := if right then max 1 good.card else 1
    (if right then WalshPhysicalAxisOrdinalCatalogLoaded μ rightBase good shiftsR gateR
      else WalshPhysicalAxisOrdinalCatalogLoaded μ leftBase good shiftsL gateL) ∧
    (∀ q : Fin M → Bool, μ ((if right then leftBase else rightBase)+(walshWordIndex M q).val) =
      if right then (shiftL.val : ℤ) else (shiftR.val : ℤ)) ∧
    OracleWalshInitializedRange live leftBase ((rowsL*2^M : ℕ) : ℤ) ∧
    OracleWalshInitializedRange live rightBase ((rowsR*2^M : ℕ) : ℤ) ∧
    leftBase+rowsL*2^M ≤ bound ∧ rightBase+rowsR*2^M ≤ bound := by
  obtain ⟨hRowL,hWordL⟩ := oracleLightSourceGateConstantCatalog_row shiftL hLiveCL hConstantL
  obtain ⟨hRowR,hWordR⟩ := oracleLightSourceGateConstantCatalog_row shiftR hLiveCR hConstantR
  have hFitRow {base count : ℕ} (i : Fin count) (h : base+2^M*count ≤ bound) :
      base+i.val*2^M+2^M ≤ bound := by
    have hi := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm (2^M) i.val] at hi
    omega
  cases right
  · simp only [Bool.false_eq_true,ite_false,Nat.one_mul]
    exact ⟨hActiveL,by simpa only [Nat.mul_comm shiftR.val (2^M)] using hWordR,
      hLiveAL,by simpa only [Nat.mul_comm shiftR.val (2^M)] using hRowR,hFitAL,hFitRow shiftR hFitCR⟩
  · simp only [ite_true,Nat.one_mul]
    exact ⟨hActiveR,by simpa only [Nat.mul_comm shiftL.val (2^M)] using hWordL,
      by simpa only [Nat.mul_comm shiftL.val (2^M)] using hRowL,hLiveAR,hFitRow shiftL hFitCL,hFitAR⟩

open Light in
/-- A physical lookup through the generated ordinal catalogs implements
the regional pair mask. The sink receives the original middle address. -/
theorem oracleLightPhysicalRegionalCatalogPair_meets
    {lim : Limits} {P : Program}
    {d entry pXor pGate pSink M k blocks powers leftBase rightBase freq ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (block : Fin blocks → WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (bL bR : Fin blocks) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRoom : powers+M ≤ lim.space)
    (hLeftRoom : leftBase+2^M*blocks ≤ lim.space)
    (hRightRoom : rightBase+2^M*blocks ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSquare : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hFreq : (freq : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLeft : ∀ b : Fin blocks, WalshTranslationTableLoaded μ (leftBase+2^M*b.val) shiftsL
      (fun q s => walshRegionalTranslationGood Γ (block b) regions sites capL (walshVectorEquiv M q) s))
    (hRight : ∀ b : Fin blocks, WalshTranslationTableLoaded μ (rightBase+2^M*b.val) shiftsR
      (fun q s => walshRegionalTranslationGood Γ (block b) regions sites capR (walshVectorEquiv M q) s))
    (hMiss : walshKeepRegionalTranslation Γ (block bL) (block bR) shiftsL shiftsR i j
      regions sites capL capR shifted = false → Post 0 μ)
    (hSink : walshKeepRegionalTranslation Γ (block bL) (block bR) shiftsL shiftsR i j
      regions sites capL capR shifted = true →
      let orig := ((walshMiddleShift (shiftsL.get i)).symm shifted.1,
        (walshMiddleShift (shiftsR.get j)).symm shifted.2)
      Meets lim P pSink (d+2) [ctx,(walshMiddleLayout M orig).val,freq] μ fuel Post) :
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
      M,((2^M : ℕ) : ℤ),(walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val,powers,
      ((leftBase+2^M*bL.val : ℕ) : ℤ),((rightBase+2^M*bR.val : ℕ) : ℤ),i.val,j.val,freq,ctx]
      μ (2*(80*M+20)+(fuel+55)+45) Post := by
  have hRoom (base : ℕ) (b : Fin blocks) (h : base+2^M*blocks ≤ lim.space) :
      base+2^M*b.val+2^M ≤ lim.space := by
    have hEnd := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt b.isLt)
    rw [Nat.mul_succ] at hEnd
    omega
  refine walshRoutedShiftedLookup_loadedRoute_meets shiftsL shiftsR i j _ _ shifted he hx hg hDepth
    hPowers hPowersRoom (hRoom leftBase bL hLeftRoom) (hRoom rightBase bR hRightRoom)
    hSpace hOne hSquare hLenL hLenR hFreq hCtx (hLeft bL) (hRight bR) ?_ ?_
  · simpa only [walshKeepLoadedTranslation_regional] using hMiss
  · simpa only [walshKeepLoadedTranslation_regional] using hSink

open Light in
/-- Run the same routing writer for both axes. -/
def oracleLightPhysicalRegionalTwoOrdinalsBody (pCatalog : ℕ) : Stmt :=
  .call pCatalog [v 0,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pCatalog [v 1,v 2,v 3,v 7,v 8,v 9] 0

open Light in
theorem oracleLightPhysicalRegionalTwoOrdinals_meets
    {lim : Limits} {P : Program} {d entry pCatalog left right M blocks
      lShifts lCtx rShifts rCtx lTime rTime : ℕ} {μ : ℕ → ℤ}
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (acceptL acceptR : ℕ → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalTwoOrdinalsBody pCatalog))
    (hDepth : d < lim.depth)
    (hDisjoint : Apart left (2^M*blocks) right (2^M*blocks))
    (hArgs : ∀ x ∈ [left,right,2^M,blocks,shiftsL.length,lShifts,lCtx,shiftsR.length,rShifts,rCtx],
      (x : ℤ) ≤ lim.word)
    (hL : Meets lim P pCatalog (d+1) [left,((2^M : ℕ) : ℤ),blocks,shiftsL.length,lShifts,lCtx]
      μ lTime (fun ret out => ret = 0 ∧
        (∀ b < blocks, WalshTranslationTableLoaded out (left+2^M*b) shiftsL (acceptL b)) ∧
        SameOutside μ out left (2^M*blocks)))
    (hR : ∀ mem, SameOutside μ mem left (2^M*blocks) →
      Meets lim P pCatalog (d+1) [right,((2^M : ℕ) : ℤ),blocks,shiftsR.length,rShifts,rCtx]
        mem rTime (fun ret out => ret = 0 ∧
          (∀ b < blocks, WalshTranslationTableLoaded out (right+2^M*b) shiftsR (acceptR b)) ∧
          SameOutside mem out right (2^M*blocks))) :
    Meets lim P entry d [left,right,((2^M : ℕ) : ℤ),blocks,shiftsL.length,lShifts,lCtx,
      shiftsR.length,rShifts,rCtx] μ (lTime+rTime+55)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, WalshTranslationTableLoaded out (left+2^M*b) shiftsL (acceptL b)) ∧
        (∀ b < blocks, WalshTranslationTableLoaded out (right+2^M*b) shiftsR (acceptR b)) ∧
        ∀ x, Outside left (2^M*blocks) x → Outside right (2^M*blocks) x → out x = μ x) := by
  have hLeft := hArgs left (by simp)
  have hRight := hArgs right (by simp)
  have hWidth := hArgs (2^M) (by simp)
  have hCount := hArgs blocks (by simp)
  have hLenL := hArgs shiftsL.length (by simp)
  have hShiftL := hArgs lShifts (by simp)
  have hCtxL := hArgs lCtx (by simp)
  have hLenR := hArgs shiftsR.length (by simp)
  have hShiftR := hArgs rShifts (by simp)
  have hCtxR := hArgs rCtx (by simp)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalTwoOrdinalsBody
  light_call hL with ret mid hPost
  obtain ⟨_,hLoaded,hFrame⟩ := hPost
  refine Ends.callTo (hR mid hFrame) ?_ (by light_side) hDepth (by light_time)
  intro res out ⟨hr,hRightLoaded,hKeep⟩
  refine ⟨hr,?_,hRightLoaded,fun x hl hr => (hKeep x hr).trans (hFrame x hl)⟩
  intro b hb word
  have hBound := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at hBound
  have hRank := (walshWordIndex M word).isLt
  change out (left+2^M*b+(walshWordIndex M word).val) = _
  rw [hKeep _ (by unfold Apart at hDisjoint; unfold Outside; omega)]
  exact hLoaded b hb word

/-- A physical suffix selects a routing slab by its packed good-mask
quotient. This is the same block numbering used by the sorted catalog. -/
theorem oracleLightPhysicalRegionalOrdinal_atSuffix
    {M k base : ℕ} {Region : Type*} {mem : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (good : Finset (WalshBandBlock M k))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (hLoaded : ∀ b : Fin good.card, WalshTranslationTableLoaded mem (base+2^M*b.val) shifts
      (fun q shift => walshRegionalTranslationGood Γ
        ((selectorPhysicalGoodRank good).symm b).val regions sites cap (walshVectorEquiv M q) shift))
    (suffix : Fin (selectorPhysicalBandWidth good)) :
    let address := (selectorPhysicalSortedSuffixRank good).symm suffix
    suffix.val/4^k < good.card ∧
      WalshTranslationTableLoaded mem (base+2^M*(suffix.val/4^k)) shifts
        (fun q shift => walshRegionalTranslationGood Γ address.1.val regions sites cap
          (walshVectorEquiv M q) shift) := by
  intro address
  let b := selectorPhysicalGoodRank good address.1
  have hRank : b.val = suffix.val/4^k := (selectorPhysicalSortedSuffixRank_decode good suffix).1
  have hMask : ((selectorPhysicalGoodRank good).symm b).val = address.1.val :=
    congrArg Subtype.val ((selectorPhysicalGoodRank good).symm_apply_apply address.1)
  refine ⟨hRank ▸ b.isLt,?_⟩
  have hAt := hLoaded b
  rw [hRank,hMask] at hAt
  exact hAt

/-- The regional reader and routing slabs share the catalog's product order. -/
theorem oracleLightPhysicalRegionalOrdinal_atProductRank
    {M k blocks base rank : ℕ} {Region : Type*} {mem : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    {good : Finset (WalshBandBlock M k)} (catalog : Fin blocks ≃ ↥good)
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (hLoaded : ∀ b : Fin blocks, WalshTranslationTableLoaded mem (base+2^M*b.val) shifts
      (fun q shift => walshRegionalTranslationGood Γ (catalog b).val regions sites cap
        (walshVectorEquiv M q) shift)) :
    let suffix : Fin (selectorPhysicalBandWidth good) :=
      ⟨rank % selectorPhysicalBandWidth good, Nat.mod_lt _ hWidth⟩
    let address := (oracleLightProductSuffixRank catalog).symm suffix
    let block := (rank % selectorPhysicalBandWidth good)/4^k
    block < blocks ∧ WalshTranslationTableLoaded mem (base+2^M*block) shifts
      (fun q shift => walshRegionalTranslationGood Γ address.1.val regions sites cap
        (walshVectorEquiv M q) shift) := by
  intro suffix address block
  obtain ⟨hb, he⟩ := oracleLightProductSuffixRank_locator catalog suffix
  change block < blocks at hb
  change address.1 = catalog ⟨block,hb⟩ at he
  refine ⟨hb, ?_⟩
  rw [he]
  exact hLoaded ⟨block,hb⟩

/-- Translate the global rank used by the physical run evaluator to its
native routing-table pointer. The ordinary-label plane and physical
band index can vary independently of this routing lookup. -/
theorem oracleLightPhysicalRegionalOrdinal_atPhysicalRank
    {M k base rank : ℕ} {Region : Type*} {mem : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (good : Finset (WalshBandBlock M k)) (hWidth : 0 < selectorPhysicalBandWidth good)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2))
    (hLoaded : ∀ b : Fin good.card, WalshTranslationTableLoaded mem (base+2^M*b.val) shifts
      (fun q shift => walshRegionalTranslationGood Γ
        ((selectorPhysicalGoodRank good).symm b).val regions sites cap (walshVectorEquiv M q) shift)) :
    let suffix : Fin (selectorPhysicalBandWidth good) := ⟨rank % selectorPhysicalBandWidth good,
      Nat.mod_lt _ hWidth⟩
    let address := (selectorPhysicalSortedSuffixRank good).symm suffix
    let block := (rank % selectorPhysicalBandWidth good)/4^k
    block < good.card ∧ WalshTranslationTableLoaded mem (base+2^M*block) shifts
      (fun q shift => walshRegionalTranslationGood Γ address.1.val regions sites cap
        (walshVectorEquiv M q) shift) :=
  oracleLightPhysicalRegionalOrdinal_atSuffix Γ good regions sites cap shifts hLoaded
    ⟨rank % selectorPhysicalBandWidth good,Nat.mod_lt _ hWidth⟩

open Classical in
/-- Candidate locators with prescribed private-site counts in the
physical regions. These quotas are imposed before choosing the maps. -/
noncomputable def oracleLightPhysicalQuotaFamily {Region : Type*} (M k : ℕ)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (quota : Region → ℕ) :
    Finset (WalshBandBlock M k) :=
  Finset.univ.filter fun Q => ∀ r ∈ regions, (Q.val ∩ sites r).card = quota r

open Classical in
/-- Select good locators inside the quota-constrained family. -/
noncomputable def oracleLightPhysicalQuotaCatalog {M k : ℕ}
    (family : Finset (WalshBandBlock M k)) : Finset (WalshBandBlock M k) :=
  family.filter fun Q => binaryLocatorGood (deterministicBinaryLocatorMatrices M k family) Q = true

theorem oracleLightPhysicalQuotaCatalog_density {M k : ℕ}
    (family : Finset (WalshBandBlock M k)) :
    (81/1024 : ℚ)*family.card ≤ (oracleLightPhysicalQuotaCatalog family).card := by
  simpa only [oracleLightPhysicalQuotaCatalog,binaryLocatorGood_iff] using
    deterministicBinaryLocatorMatrices_goodCount M k family

/-- Half caps apply uniformly on the filtered catalog, with both
restrictions good for the maps selected on the constrained family. -/
theorem oracleLightPhysicalQuotaCatalog_half {M k : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (quota : Region → ℕ)
    (Q : WalshBandBlock M k)
    (hQ : Q ∈ oracleLightPhysicalQuotaCatalog (oracleLightPhysicalQuotaFamily M k regions sites quota)) :
    let Γ := deterministicBinaryLocatorMatrices M k (oracleLightPhysicalQuotaFamily M k regions sites quota)
    (∀ r ∈ regions, (Q.val ∩ sites r).card/2 = quota r/2) ∧
      goodRestriction (binaryLocatorIndex M k Q) Γ.1 = true ∧
      goodRestriction ((Equiv.sumComm _ _).trans (binaryLocatorIndex M k Q)) Γ.2 = true := by
  intro Γ
  have hm := Finset.mem_filter.mp hQ
  have hCount := (Finset.mem_filter.mp hm.1).2
  have hGood := (binaryLocatorGood_iff_index Γ Q _ (binaryLocatorIndex_left M k Q)
    (binaryLocatorIndex_right M k Q)).mp hm.2
  exact ⟨fun r hr => congrArg (fun n : ℕ => n/2) (hCount r hr), Bool.and_eq_true_iff.mp hGood⟩

open Classical in
/-- Independent complementation in the tracked regions sends every
retained vector to one meeting all half caps. Record the flipped regions
to keep the map injective. -/
theorem oracleLightPhysicalRegionalVolume_half_lower {M k : ℕ} {Region : Type*}
    (Q : WalshBandBlock M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalf : ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ cap r) :
    2^M ≤ walshRegionalVolume Q regions sites cap * 2^regions.card := by
  let e := binaryLocatorIndex M k Q
  let value (x : Fin M → ZMod 2) (i : Fin (M+k)) :=
    Sum.elim x (0 : Fin k → ZMod 2) (e.symm i)
  let weight (x : Fin M → ZMod 2) (r : Region) :=
    ((sites r).filter (fun i => value x i ≠ 0)).card
  let bad (x : Fin M → ZMod 2) := regions.filter (fun r => cap r < weight x r)
  let flip (b : Finset Region) (x : Fin M → ZMod 2) (j : Fin M) :=
    x j + if ∃ r ∈ b, e (.inl j) ∈ sites r then 1 else 0
  have hRestrict (x : Fin M → ZMod 2) (r : Region) :
      weight x r = ((Q.val ∩ sites r).filter (fun i => value x i ≠ 0)).card := by
    change ((sites r).filter (fun i => value x i ≠ 0)).card = _
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨hi,hv⟩
      refine ⟨⟨?_,hi⟩,hv⟩
      rcases h : e.symm i with j | j
      · have he := e.apply_symm_apply i
        rw [h] at he
        rw [← he]
        exact binaryLocatorIndex_left M k Q j
      · have hz : value x i = 0 := by simp [value,h]
        exact (hv hz).elim
    · exact fun ⟨⟨_,hi⟩,hv⟩ => ⟨hi,hv⟩
  have hFlip (x : Fin M → ZMod 2) (r : Region) (hr : r ∈ regions)
      (i : Fin (M+k)) (hi : i ∈ Q.val ∩ sites r) :
      value (flip (bad x) x) i = value x i + if r ∈ bad x then 1 else 0 := by
    obtain ⟨hq,hs⟩ := Finset.mem_inter.mp hi
    rcases h : e.symm i with j | j
    · have he := e.apply_symm_apply i
      rw [h] at he
      have hh : (∃ s ∈ bad x, e (.inl j) ∈ sites s) ↔ r ∈ bad x := by
        constructor
        · rintro ⟨s,hb,hsite⟩
          have hs' := (Finset.mem_filter.mp hb).1
          have eq : s = r := by
            by_contra hne
            exact (Finset.disjoint_left.mp (hDisjoint s hs' r hr hne)) (he ▸ hsite) hs
          simpa [eq] using hb
        · intro hb
          exact ⟨r,hb,he ▸ hs⟩
      simp [value,h,flip,hh]
    · have he := e.apply_symm_apply i
      rw [h] at he
      exact (binaryLocatorIndex_right M k Q j (he ▸ hq)).elim
  let accepted : Finset (Fin M → ZMod 2) := Finset.univ.filter (fun x =>
    ∀ r ∈ regions, weight x r ≤ cap r)
  have hAccept (x : Fin M → ZMod 2) : flip (bad x) x ∈ accepted := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro r hr
    by_cases hb : r ∈ bad x
    · have hComp :
          ((Q.val ∩ sites r).filter (fun i => value (flip (bad x) x) i ≠ 0)) =
            ((Q.val ∩ sites r).filter (fun i => ¬(value x i ≠ 0))) := by
        ext i
        simp only [Finset.mem_filter]
        by_cases hi : i ∈ Q.val ∩ sites r
        · simp only [hi,true_and,hFlip x r hr i hi,if_pos hb]
          generalize value x i = z
          fin_cases z
          · change (0 : ZMod 2)+1 ≠ 0 ↔ ¬((0 : ZMod 2) ≠ 0)
            simp
          · change (1 : ZMod 2)+1 ≠ 0 ↔ ¬((1 : ZMod 2) ≠ 0)
            simp [show (1 : ZMod 2)+1 = 0 by decide]
        · simp [hi]
      rw [hRestrict,hComp]
      have hCount := Finset.card_filter_add_card_filter_not
        (s := Q.val ∩ sites r) (fun i => value x i ≠ 0)
      have hBad := (Finset.mem_filter.mp hb).2
      rw [hRestrict x r] at hBad
      have hCap := hHalf r hr
      omega
    · have hEq :
          ((Q.val ∩ sites r).filter (fun i => value (flip (bad x) x) i ≠ 0)) =
            ((Q.val ∩ sites r).filter (fun i => value x i ≠ 0)) := by
        ext i
        simp only [Finset.mem_filter]
        by_cases hi : i ∈ Q.val ∩ sites r
        · simp [hi,hFlip x r hr i hi,hb]
        · simp [hi]
      rw [hRestrict,hEq,← hRestrict]
      exact Nat.le_of_not_gt (fun h => hb (Finset.mem_filter.mpr ⟨hr,h⟩))
  let encode (x : Fin M → ZMod 2) := (flip (bad x) x,bad x)
  have hCard := Finset.card_le_card_of_injOn encode
    (s := (Finset.univ : Finset (Fin M → ZMod 2))) (t := accepted ×ˢ regions.powerset)
    (fun x _ => Finset.mem_product.mpr ⟨hAccept x,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩)
    (by
      intro x _ y _ h
      have hBad : bad x = bad y := congrArg Prod.snd h
      have hFlipEq : flip (bad x) x = flip (bad y) y := congrArg Prod.fst h
      rw [← hBad] at hFlipEq
      funext j
      exact add_right_cancel (congrFun hFlipEq j))
  simpa [accepted,weight,value,e,walshRegionalVolume,Finset.card_product,Finset.card_powerset,
    Fintype.card_fun,Fintype.card_fin,ZMod.card] using hCard

/-- Convert the half-cap volume guarantee to the packed shift ranks
actually enumerated by the loaded cover driver. -/
theorem oracleLightPhysicalRegionalPacked_half {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalf : ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ cap r) :
    let alphabet := 2^M
    let loss := (2 : ℕ)^regions.card
    let volume := alphabet ⌈/⌉ loss
    0 < volume ∧ volume ≤ alphabet ∧
      volume ≤ (Finset.univ.filter fun rank : Fin alphabet =>
        walshRegionalTranslationGood Γ Q regions sites cap address
          (walshVectorEquiv M ((walshWordIndex M).symm rank)) = true).card ∧
      ∀ bits, translationCoverRounds alphabet volume bits ≤ (loss+1)*bits := by
  intro alphabet loss volume
  have hLoss : 0 < loss := by dsimp [loss]; positivity
  have ha : 0 < alphabet := by dsimp [alphabet]; positivity
  have hc : alphabet ≤ loss*volume := le_smul_ceilDiv hLoss
  have hv : 0 < volume := by
    by_contra h
    have hz : volume = 0 := by omega
    rw [hz,Nat.mul_zero] at hc
    omega
  have hva : volume ≤ alphabet :=
    (ceilDiv_le_iff_le_mul hLoss).mpr (Nat.le_mul_of_pos_left _ hLoss)
  refine ⟨hv,hva,?_,?_⟩
  · let convert := (walshWordIndex M).symm.trans (walshVectorEquiv M)
    let accept := walshRegionalTranslationGood Γ Q regions sites cap address
    have hCounts :
        (Finset.univ.filter fun rank : Fin alphabet => accept (convert rank) = true).card =
          (Finset.univ.filter fun shift => accept shift = true).card := by
      apply Finset.card_equiv convert
      intro rank
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change volume ≤ (Finset.univ.filter fun rank : Fin alphabet => accept (convert rank) = true).card
    rw [hCounts,walshRegionalTranslationGood_card Γ Q hGood]
    apply (ceilDiv_le_iff_le_mul hLoss).mpr
    rw [Nat.mul_comm]
    exact oracleLightPhysicalRegionalVolume_half_lower Q regions sites cap hDisjoint hHalf
  · intro bits
    have hDiv : alphabet/volume ≤ loss := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hv).mpr
      rw [Nat.succ_mul]
      omega
    exact Nat.mul_le_mul_right _ (by omega : alphabet/volume+1 ≤ loss+1)

open Classical in
/-- A shared cover from a uniform lower bound on the accepted shift volume. -/
theorem oracleLightPhysicalRegionalAxisCover_of_volume {M k : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (matrices : BinaryLocatorMatrixPair M k) (good : Finset (WalshBandBlock M k))
    (loss : ℕ) (hLoss : 0 < loss)
    (hCatalog : ∀ Q ∈ good, binaryLocatorGood matrices Q = true)
    (hVolume : ∀ Q ∈ good, 2^M ≤ loss * walshRegionalVolume Q regions sites cap) :
    let requests := walshTranslationRequests good
    let accept := fun q : WalshBandBlock M k × (Fin M → Bool) =>
      walshRegionalTranslationGood matrices.1 q.1 regions sites cap (walshVectorEquiv M q.2)
    let cost := fun (q : WalshBandBlock M k × (Fin M → Bool)) t =>
      (walshRegionalTranslationGoodWithWork matrices.1 q.1 regions sites cap
        (walshVectorEquiv M q.2) t).2
    let volume := (2^M) ⌈/⌉ loss
    let rounds := translationCoverRounds (2^M) volume (2*M+k+1)
    let shifts := translationCover (binaryColumnCandidates M) 0 accept rounds requests
    shifts.length ≤ 2^M ∧ shifts.length ≤ (loss+1)*(2*M+k+1) ∧
      (∀ Q ∈ good, ∀ q, ∃ t ∈ shifts,
        walshRegionalTranslationGood matrices.1 Q regions sites cap (walshVectorEquiv M q) t = true) ∧
      translationCoverWork (binaryColumnCandidates M) 0 accept cost rounds requests ≤
        (2^M+1)*requests.card*((loss+1)*(2*M+k+1)) *
          (M+(M+1)^3+regions.card*(M+k+1)) := by
  intro requests accept cost volume rounds shifts
  let requestBits := 2*M+k+1
  have hCeil : 2^M ≤ loss*volume := le_smul_ceilDiv hLoss
  have hVol : 0 < volume := by
    have hPos : (0 : ℕ) < 2^M := by positivity
    by_contra h
    have hz : volume = 0 := by omega
    rw [hz,Nat.mul_zero] at hCeil
    omega
  have hVolAlg : volume ≤ 2^M := by
    apply (ceilDiv_le_iff_le_mul hLoss).mpr
    exact Nat.le_mul_of_pos_left _ hLoss
  have hGood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex M k q.1) matrices.1 = true := by
    intro q hq
    have hm : q.1 ∈ good := (Finset.mem_product.mp hq).1
    have hBoth : binaryLocatorGood matrices q.1 = true := hCatalog _ hm
    exact (Bool.and_eq_true_iff.mp
      ((binaryLocatorGood_iff_index matrices q.1 _ (binaryLocatorIndex_left M k q.1)
        (binaryLocatorIndex_right M k q.1)).mp hBoth)).1
  have hLower : ∀ q ∈ requests, volume ≤ walshRegionalVolume q.1 regions sites cap := by
    intro q hq
    apply (ceilDiv_le_iff_le_mul hLoss).mpr
    exact hVolume _ (Finset.mem_product.mp hq).1
  have hGoodCard : good.card ≤ 2^(M+k) := by
    have h := Finset.card_le_card_of_injOn (fun Q : WalshBandBlock M k => Q.val)
      (s := good) (t := (Finset.univ : Finset (Finset (Fin (M+k)))))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
    simpa only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] using h
  have hSize : requests.card < 2^requestBits := by
    rw [show requests.card = good.card*2^M from walshTranslationRequests_card good]
    calc
      _ ≤ 2^(M+k)*2^M := Nat.mul_le_mul_right _ hGoodCard
      _ = 2^(2*M+k) := by rw [← pow_add]; congr 1; omega
      _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [requestBits]; omega)
  have hCover := walshRegionalTranslationCover matrices.1 Prod.fst
    (fun q : WalshBandBlock M k × (Fin M → Bool) => walshVectorEquiv M q.2)
    regions sites cap requests volume requestBits hGood hVol hVolAlg hLower hSize
  have hRound : rounds ≤ (loss+1)*requestBits := by
    have hDiv : 2^M / volume ≤ loss := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hVol).mpr
      rw [Nat.succ_mul]
      omega
    unfold rounds translationCoverRounds
    exact Nat.mul_le_mul_right _ (by omega)
  have hAlphabet : shifts.length ≤ 2^M := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      translationCover_length_le_alphabet (binaryColumnCandidates M) 0
        (mem_binaryColumnCandidates M) accept volume rounds requests hVol (fun q hq => by
          rw [walshRegionalTranslationGood_card matrices.1 q.1 (hGood q hq)]
          exact hLower q hq)
  have hLength := hCover.1.trans hRound
  refine ⟨hAlphabet,hLength,?_,?_⟩
  · intro Q hQ q
    have hReq : (Q,q) ∈ requests := Finset.mem_product.mpr ⟨hQ,Finset.mem_univ _⟩
    exact hCover.2 (Q,q) hReq
  · refine (translationCoverWork_le _ _ _ _ (M+(M+1)^3+regions.card*(M+k+1)) _ _ ?_).trans ?_
    · intro q _ t
      exact (walshRegionalTranslationGoodWithWork_spec matrices.1 q.1 regions sites cap
        (walshVectorEquiv M q.2) t).2
    · apply Nat.mul_le_mul_right
      refine (translationCoverTests_le _ _ _ _ _).trans ?_
      rw [binaryColumnCandidates_length]
      exact Nat.mul_le_mul_left _ hLength

open Classical in
/-- A shared regional cover for the complete physical catalog and all
binary half-addresses. Both axes can use this same construction. -/
theorem oracleLightPhysicalRegionalAxisCover {M k : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalf : ∀ Q ∈ selectorPhysicalGoodCatalog M k,
      ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ cap r) :
    let matrices := deterministicBinaryLocatorMatrices M k Finset.univ
    let requests := walshTranslationRequests (selectorPhysicalGoodCatalog M k)
    let accept := fun q : WalshBandBlock M k × (Fin M → Bool) =>
      walshRegionalTranslationGood matrices.1 q.1 regions sites cap (walshVectorEquiv M q.2)
    let cost := fun (q : WalshBandBlock M k × (Fin M → Bool)) t =>
      (walshRegionalTranslationGoodWithWork matrices.1 q.1 regions sites cap
        (walshVectorEquiv M q.2) t).2
    let volume := (2^M) ⌈/⌉ (2:ℕ)^regions.card
    let rounds := translationCoverRounds (2^M) volume (2*M+k+1)
    let shifts := translationCover (binaryColumnCandidates M) 0 accept rounds requests
    shifts.length ≤ 2^M ∧ shifts.length ≤ (2^regions.card+1)*(2*M+k+1) ∧
      (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ shifts,
        walshRegionalTranslationGood matrices.1 Q regions sites cap (walshVectorEquiv M q) t = true) ∧
      translationCoverWork (binaryColumnCandidates M) 0 accept cost rounds requests ≤
        (2^M+1)*requests.card*((2^regions.card+1)*(2*M+k+1)) *
          (M+(M+1)^3+regions.card*(M+k+1)) := by
  exact oracleLightPhysicalRegionalAxisCover_of_volume regions sites cap
    (deterministicBinaryLocatorMatrices M k Finset.univ) (selectorPhysicalGoodCatalog M k)
    (2^regions.card) (by positivity) (fun Q hQ => (Finset.mem_filter.mp hQ).2)
    (fun Q hQ => by
      rw [Nat.mul_comm]
      exact oracleLightPhysicalRegionalVolume_half_lower Q regions sites cap hDisjoint (hHalf Q hQ))

open Classical in
/-- Combine the two axis covers into the plan used by the collapsed
count evaluator, with a translation-pair budget for the low readout. -/
theorem oracleLightPhysicalRegionalRunPlan {M k L : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ) (aspect : ℕ)
    (hAspect : 2*M+k+1 ≤ aspect*L)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalfL : ∀ Q ∈ selectorPhysicalGoodCatalog M k,
      ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ capL r)
    (hHalfR : ∀ Q ∈ selectorPhysicalGoodCatalog M k,
      ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ capR r) :
    ∃ plan : PhysicalFullFoldRunPlan M k Region,
      plan.regions = regions ∧ plan.sites = sites ∧ plan.capL = capL ∧ plan.capR = capR ∧
      plan.shiftsL.length ≤ 2^M ∧ plan.shiftsR.length ≤ 2^M ∧
      plan.shiftsL.length * plan.shiftsR.length ≤ ((2^regions.card+1)*aspect)^2 * L^2 ∧
      (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ plan.shiftsL,
        walshRegionalTranslationGood (deterministicBinaryLocatorMatrices M k Finset.univ).1
          Q plan.regions plan.sites plan.capL (walshVectorEquiv M q) t = true) ∧
      (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ plan.shiftsR,
        walshRegionalTranslationGood (deterministicBinaryLocatorMatrices M k Finset.univ).1
          Q plan.regions plan.sites plan.capR (walshVectorEquiv M q) t = true) := by
  obtain ⟨hLeftSize,hLeftLength,hLeft,_⟩ :=
    oracleLightPhysicalRegionalAxisCover regions sites capL hDisjoint hHalfL
  obtain ⟨hRightSize,hRightLength,hRight,_⟩ :=
    oracleLightPhysicalRegionalAxisCover regions sites capR hDisjoint hHalfR
  refine ⟨⟨_,_,regions,sites,capL,capR⟩,rfl,rfl,rfl,rfl,
    hLeftSize,hRightSize,?_,hLeft,hRight⟩
  let C : ℕ := (2^regions.card+1)*aspect
  have hAxis : (2^regions.card+1)*(2*M+k+1) ≤ C*L := by
    rw [show C*L = (2^regions.card+1)*(aspect*L) by simp [C,Nat.mul_assoc]]
    exact Nat.mul_le_mul_left _ hAspect
  change _ ≤ C^2 * L^2
  rw [← mul_pow,pow_two]
  exact Nat.mul_le_mul (hLeftLength.trans hAxis) (hRightLength.trans hAxis)

open Light.Filter2 in
/-- The physical middle-width condition and rounded witness aspect give
the logarithmic translation budget at the actual packed trial dimensions. -/
theorem oracleLightPhysicalRegionalWitnessPlan
    {x : OracleInst} {index : ℕ} {Region : Type*} (hp : 0 < x.p)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (regions : Finset Region)
    (sites : Region → Finset (Fin ((oracleUnitPackedLayout x index hp).middleBits +
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x index hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x index hp).middleBits))))
    (capL capR : Region → ℕ) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    (∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s)) →
    (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ capL r) →
    (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ capR r) →
    ∃ plan : PhysicalFullFoldRunPlan M k Region,
      plan.regions = regions ∧ plan.sites = sites ∧ plan.capL = capL ∧ plan.capR = capR ∧
      plan.shiftsL.length ≤ 2^M ∧ plan.shiftsR.length ≤ 2^M ∧
      plan.shiftsL.length * plan.shiftsR.length ≤ ((2^regions.card+1)*6)^2 * (Nat.log 2 x.n+1)^2 ∧
      (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ plan.shiftsL,
        walshRegionalTranslationGood (deterministicBinaryLocatorMatrices M k Finset.univ).1
          Q plan.regions plan.sites plan.capL (walshVectorEquiv M q) t = true) ∧
      (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ plan.shiftsR,
        walshRegionalTranslationGood (deterministicBinaryLocatorMatrices M k Finset.univ).1
          Q plan.regions plan.sites plan.capR (walshVectorEquiv M q) t = true) := by
  intro M k hDisjoint hHalfL hHalfR
  change 3*M ≤ Nat.log 2 x.n+1 at hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 11*M := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith [show (0 : ℝ) ≤ M by positivity]
  have hk : k ≤ 10*M := by
    dsimp only [k]
    omega
  have hAspect : 2*M+k+1 ≤ 6*(Nat.log 2 x.n+1) := by omega
  exact oracleLightPhysicalRegionalRunPlan regions sites capL capR 6 hAspect
    hDisjoint hHalfL hHalfR

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalRegionalCoverInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Lift callee initialization certificates through the concrete
tables-and-cover driver. This isolates the remaining work in this stage to
initializing the two callees; the driver's call chaining preserves the live
heap set. -/
theorem oracleLightPhysicalRegionalTablesAndCover_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r r₂ : Set ℤ}
    {pTables pWriteCover : ℕ}
    (_hDepth : d < lim.depth)
    (hExec : Exec lim P d
      (oracleLightPhysicalRegionalTablesAndCoverBody pTables pWriteCover) a b t)
    (hTables : ∀ body mid work, P[pTables]? = some body →
      Exec lim P (d+1) body
        ⟨frame [a.loc 9,a.loc 1,a.loc 2,a.loc 10],a.mem⟩ mid work →
      ∃ r₁, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [a.loc 9,a.loc 1,a.loc 2,a.loc 10],a.mem⟩ mid work r r₁)
    (hCover : ∀ (src : State) body fin work, P[pWriteCover]? = some body →
      Exec lim P (d+1) body
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,
          a.loc 5,a.loc 6,a.loc 7,a.loc 8],src.mem⟩ fin work →
      ∀ r₁, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,
          a.loc 5,a.loc 6,a.loc 7,a.loc 8],src.mem⟩ fin work r₁ r₂) :
    OracleNativeInitializedExec lim P d
      (oracleLightPhysicalRegionalTablesAndCoverBody pTables pWriteCover) a b t r r₂ := by
  unfold oracleLightPhysicalRegionalTablesAndCoverBody at hExec ⊢
  cases hExec with
  | seq hFirst hSecond =>
    cases hFirst with
    | @call _ _ caller₁ _ _ _ body₁ work₁ hArgs₁ hCode₁ hDepth₁ hRun₁ =>
      obtain ⟨r₁,hTrack₁⟩ := hTables body₁ caller₁ work₁ hCode₁ hRun₁
      cases hSecond with
      | @call _ src₂ fin₂ _ _ _ body₂ work₂ hArgs₂ hCode₂ hDepth₂ hRun₂ =>
        have hRun₂' : Exec lim P (d+1) body₂
            ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,
              a.loc 5,a.loc 6,a.loc 7,a.loc 8],caller₁.mem⟩ fin₂ work₂ := by
          simpa [frame, Function.update_of_ne] using hRun₂
        have hTrack₂ := hCover caller₁ body₂ fin₂ work₂ hCode₂ hRun₂' r₁
        have hTrackCall₁ := OracleNativeInitializedExec.call (x := 11)
          (σ' := caller₁) hArgs₁ (by simp [OracleNativeExpressionReads]) hCode₁ hDepth₁ hTrack₁
        have hTrackCall₂ := OracleNativeInitializedExec.call (x := 0)
          (σ' := fin₂) hArgs₂ (by simp [OracleNativeExpressionReads]) hCode₂ hDepth₂ hTrack₂
        exact .seq hTrackCall₁ hTrackCall₂

end APSPResearch

end

/-! ### merged from `FrontierH2_C1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C1: the raw-word interpreter loop as an initialized native execution

`oracleLightWordTrackedUntil_meets` gives an ordinary `Exec`. Here every Light heap read made by
the interpreter (operand cells, pointer cells, and the remainder routine's own table) is shown to
hit a live cell, provided the initialized raw cells map into the live set.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch

open Light ThreeSumApsp.WordRam

/-! ## Procedure bodies -/

theorem h2c1_one {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordOneBody ⟨frame vals,μ⟩ out t) :
    OracleNativeInitializedExec lim P d oracleLightWordOneBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial trivial

theorem h2c1_zero {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordZeroBody ⟨frame vals,μ⟩ out t) :
    OracleNativeInitializedExec lim P d oracleLightWordZeroBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial trivial

theorem h2c1_load {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordLoadBody ⟨frame vals,μ⟩ out t)
    (h1 : frame vals 1 ∈ r) (h2 : frame vals 2+μ (frame vals 1).toNat ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordLoadBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial ⟨⟨trivial,trivial,h1⟩,h2⟩

theorem h2c1_store {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordStoreBody ⟨frame vals,μ⟩ out t)
    (h0 : frame vals 0 ∈ r) (h1 : frame vals 1 ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordStoreBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 2+μ (frame vals 0).toNat) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr ⟨trivial,trivial,h0⟩ ⟨trivial,h1⟩

theorem h2c1_branch {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordBranchBody ⟨frame vals,μ⟩ out t)
    (h0 : frame vals 0 ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordBranchBody ⟨frame vals,μ⟩ out t r r := by
  cases h with
  | iteTrue hs hc hb =>
    cases hb with
    | set he => exact .iteTrue hs hc ⟨⟨trivial,h0⟩,trivial⟩ (.set he trivial)
  | iteFalse hs hc hb =>
    cases hb with
    | set he => exact .iteFalse hs hc ⟨⟨trivial,h0⟩,trivial⟩ (.set he trivial)

theorem h2c1_wrap {lim : Limits} {P : Program} {d t pMod : ℕ} {σ out : State} {r : Set ℤ}
    (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleLightWordWrapBody pMod) σ out t) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleLightWordWrapBody pMod) σ out t r r' := by
  cases h with
  | seq hCall hTail =>
    cases hCall with
    | call hs hp hd hBody =>
      rw [hm,Option.some.injEq] at hp
      subst hp
      obtain ⟨r₁,hBody'⟩ := oracleLightEmod_initialized (r := r) hBody
      obtain ⟨r₂,hTail'⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) hTail
        (fun _ _ h _ => Bool.noConfusion h) (by decide) r₁
      exact ⟨r₂,.seq (.call hs (fun e he => by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial) hm hd hBody') hTail'⟩

theorem h2c1_arith {lim : Limits} {P : Program} {d t pWrap pMod : ℕ} {op : Op} {vals : List ℤ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod)) (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleLightWordArithmeticBody pWrap op) ⟨frame vals,μ⟩ out t)
    (h1 : frame vals 1 ∈ r) (h2 : frame vals 2 ∈ r) :
    ∃ r', r ⊆ r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordArithmeticBody pWrap op)
      ⟨frame vals,μ⟩ out t r (insert (frame vals 0) r') := by
  cases h with
  | seq hCall hStore =>
    cases hCall with
    | call hs hp hd hBody =>
      rw [hWrap,Option.some.injEq] at hp
      subst hp
      obtain ⟨r₁,hBody'⟩ := h2c1_wrap (r := r) hm hBody
      cases hStore with
      | store ha he haddr =>
        refine ⟨r₁,hBody'.keeps,.seq (.call hs ?_ hWrap hd hBody') (.store ha he haddr trivial trivial)⟩
        intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,h1⟩,⟨trivial,h2⟩⟩
        all_goals trivial

/-! ## One handler -/

/-- Raw cells already initialized are mirrored by live Light cells. -/
def H2C1Live (bias lower bound : ℕ) (I r : Set ℤ) : Prop :=
  ∀ z ∈ I, OracleWordAddressValid bias lower bound z → ((oracleWordAddress bias z : ℕ) : ℤ) ∈ r

theorem H2C1Live.mono {bias lower bound : ℕ} {I r r' : Set ℤ} (h : H2C1Live bias lower bound I r)
    (hr : r ⊆ r') : H2C1Live bias lower bound I r' :=
  fun z hz hv => hr (h z hz hv)

theorem H2C1Live.insert {bias lower bound : ℕ} {I r r' : Set ℤ} {z : ℤ}
    (h : H2C1Live bias lower bound I r) (hr : r ⊆ r')
    (hz : OracleWordAddressValid bias lower bound z → ((oracleWordAddress bias z : ℕ) : ℤ) ∈ r') :
    H2C1Live bias lower bound (Insert.insert z I) r' := by
  intro y hy hv
  rcases hy with rfl|hy
  · exact hz hv
  · exact hr (h y hy hv)

theorem h2c1_addressExpr_reg (z : ℤ) : oracleNativeRegisterExpr (oracleLightWordAddressExpr z) = true := by
  unfold oracleLightWordAddressExpr
  split <;> rfl

theorem h2c1_handlerCall {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {r : Set ℤ}
    {p : OracleWordProcedures} {instr : EndStatement.Instr} {entry : ℕ} {args : List Expr} {flag : Bool}
    (hExpr : oracleLightWordInstructionExprs p instr = some (entry,args,flag))
    (hArgs : ∀ e ∈ args, oracleNativeRegisterExpr e = true)
    (h : Exec lim P d (oracleLightWordHandler p instr) σ out t) (Good : Set ℤ → Prop)
    (hBody : ∀ body σ' t', P[entry]? = some body →
      Exec lim P (d+1) body ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t' →
      ∃ r', Good r' ∧ OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t' r r') :
    ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordHandler p instr) σ out t r r' := by
  rw [oracleLightWordHandler,hExpr] at h ⊢
  cases h with
  | seq hCall hSet =>
    cases hCall with
    | call hs hp hd hB =>
      obtain ⟨r',hGood,hB'⟩ := hBody _ _ _ hp hB
      cases hSet with
      | set he =>
        refine ⟨r',hGood,.seq (.call hs (fun e he => oracleNativeRegisterExpr_reads (hArgs e he) _ _) hp hd hB')
          (.set he ?_)⟩
        cases flag <;> trivial

theorem h2c1_handler {lim : Limits} {P : Program} {d t w V bias lower bound pc : ℕ} {μ : ℕ → ℤ}
    {m : ℤ → BitVec w} {out : State} {I r : Set ℤ} {instr : EndStatement.Instr}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hPC : ((pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, instr = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound I μ m)
    (hRead : OracleWordReadsInitialized m I instr)
    (hSafe : OracleWordInstructionSafe bias lower bound V m instr)
    (hLive : H2C1Live bias lower bound I r)
    (h : Exec lim P d (oracleLightWordHandler p instr)
      ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩ out t) :
    ∃ r', H2C1Live bias lower bound (oracleWordInitializedAfter m I instr) r' ∧
      OracleNativeInitializedExec lim P d (oracleLightWordHandler p instr)
        ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩ out t r r' := by
  obtain ⟨hOne,hArith,hLoad,hStore,hBranch,hWrap,hMod,hZero⟩ := hLink
  have hAddr (z : ℤ) (hz : -(bias : ℤ) ≤ z) : ((oracleWordAddress bias z : ℕ) : ℤ) = bias+z :=
    oracleWordAddress_cast hz
  have hCell (z : ℤ) (hz : z ∈ I) (hv : OracleWordAddressValid bias lower bound z) :
      μ (oracleWordAddress bias z) = (m z).toInt := hHeap z hv.1 hv.2.1 hv.2.2 hz
  -- generic arithmetic case
  have arith (op : Op) (i j k : ℤ) (hj : j ∈ I) (hk : k ∈ I)
      (hi : OracleWordAddressValid bias lower bound i) (hjv : OracleWordAddressValid bias lower bound j)
      (hkv : OracleWordAddressValid bias lower bound k) (body : Stmt) (σ' : State) (t' : ℕ)
      (hp : P[p.arithmetic op]? = some body)
      (hB : Exec lim P (d+1) body ⟨frame (oracleWordArithmeticArgs bias bound w i j k),μ⟩ σ' t') :
      ∃ r', H2C1Live bias lower bound (insert i I) r' ∧ OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (oracleWordArithmeticArgs bias bound w i j k),μ⟩ σ' t' r r' := by
    rw [hArith op,Option.some.injEq] at hp
    subst hp
    obtain ⟨r',hr',hE⟩ := h2c1_arith (r := r) hWrap hMod hB (hLive j hj hjv) (hLive k hk hkv)
    exact ⟨_,hLive.insert (hr'.trans (Set.subset_insert _ _)) (fun _ => Set.mem_insert _ _),hE⟩
  cases instr with
  | accept | reject => exact hSafe.elim
  | one i =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hOne,Option.some.injEq] at hp
      subst hp
      exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),h2c1_one hB⟩
  | add i j k | mul i j k =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      exact arith _ i j k hRead.1 hRead.2 hSafe.1 hSafe.2.1 hSafe.2.2.1 body σ' t' hp hB
  | sub i j k =>
    by_cases hjk : j = k
    · have hCall : oracleWordInstructionCall p bias bound w pc (.sub i j k) =
          some (p.zero,[(oracleWordAddress bias i : ℤ)],false) := by
        simp [oracleWordInstructionCall,hjk]
      obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
        (lower := lower) (w := w) p hBias hBound hPC hJump hSafe hCall
      refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
      · simp [oracleLightWordInstructionExprs,hjk] at hExpr
        obtain ⟨-,rfl⟩ := hExpr
        simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
      · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
        rw [hVals] at hB ⊢
        rw [hZero,Option.some.injEq] at hp
        subst hp
        exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),h2c1_zero hB⟩
    · have hCall : oracleWordInstructionCall p bias bound w pc (.sub i j k) =
          some (p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false) := by
        simp [oracleWordInstructionCall,hjk]
      obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
        (lower := lower) (w := w) p hBias hBound hPC hJump hSafe hCall
      have hRead' : j ∈ I ∧ k ∈ I := hRead.resolve_left hjk
      refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
      · simp [oracleLightWordInstructionExprs,hjk] at hExpr
        obtain ⟨-,rfl⟩ := hExpr
        simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
      · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
        rw [hVals] at hB ⊢
        exact arith _ i j k hRead'.1 hRead'.2 hSafe.1 hSafe.2.1 hSafe.2.2.1 body σ' t' hp hB
  | load i j =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hLoad,Option.some.injEq] at hp
      subst hp
      obtain ⟨hi,hj,hp⟩ := hSafe
      have h1 := hLive j hRead.1 hj
      have h2 : (bias : ℤ)+μ (oracleWordAddress bias j) ∈ r := by
        rw [hCell j hRead.1 hj,← hAddr _ hp.1]
        exact hLive _ hRead.2 hp
      exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),
        h2c1_load hB h1 (by simpa [frame] using h2)⟩
  | store i j =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hStore,Option.some.injEq] at hp
      subst hp
      obtain ⟨hi,hj,hp⟩ := hSafe
      have hE := h2c1_store (r := r) hB (hLive i hRead.1 hi) (hLive j hRead.2 hj)
      have hDest : (bias : ℤ)+μ (oracleWordAddress bias i) =
          ((oracleWordAddress bias (m i).toInt : ℕ) : ℤ) := by
        rw [hCell i hRead.1 hi,hAddr _ hp.1]
      refine ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => ?_),hE⟩
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast]
      rw [hDest]
      exact Set.mem_insert _ _
  | bltz i jump =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hBranch,Option.some.injEq] at hp
      subst hp
      exact ⟨r,hLive,h2c1_branch hB (hLive i hRead hSafe)⟩

/-! ## Dispatch table and loop -/

theorem h2c1_dispatchChain {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {r : Set ℤ}
    (Good : Set ℤ → Prop) (handlers : List Stmt) {base pc : ℕ}
    (hpc : σ.loc 0 = (pc : ℤ)) (hbase : base ≤ pc)
    (h : Exec lim P d (oracleLightWordDispatch base handlers) σ out t)
    (hH : ∀ out t, Exec lim P d (handlers.getD (pc-base) .skip) σ out t →
      ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (handlers.getD (pc-base) .skip) σ out t r r') :
    ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordDispatch base handlers) σ out t r r' := by
  induction handlers generalizing base t with
  | nil =>
    rw [oracleLightWordDispatch] at h ⊢
    simpa using hH out t (by simpa using h)
  | cons handler rest ih =>
    rw [oracleLightWordDispatch] at h ⊢
    cases h with
    | iteTrue hs hc hb =>
      change σ.loc 0 = (base : ℤ) at hc
      rw [hpc] at hc
      have hp : pc = base := by exact_mod_cast hc
      subst pc
      obtain ⟨r',hg,he⟩ := hH out _ (by simpa using hb)
      exact ⟨r',hg,.iteTrue hs (by change σ.loc 0 = (base : ℤ); exact hpc) ⟨trivial,trivial⟩ (by simpa using he)⟩
    | iteFalse hs hc hb =>
      have hne : pc ≠ base := fun e => hc (by change σ.loc 0 = (base : ℤ); rw [hpc,e])
      have hOffset : pc-base = (pc-(base+1))+1 := by omega
      obtain ⟨r',hg,he⟩ := ih (base := base+1) (by omega) hb (fun out t hx => by
        have := hH out t (by rw [hOffset]; simpa using hx)
        rw [hOffset] at this
        simpa using this)
      exact ⟨r',hg,.iteFalse hs hc ⟨trivial,trivial⟩ he⟩

theorem h2c1_dispatchBody {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d t w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : Cfg w} {out : State} {I r : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hIdx : c.pc < raw.length)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound I μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem I (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject))
    (hLive : H2C1Live bias lower bound I r)
    (h : Exec lim P d (oracleLightWordDispatchBody p raw)
      ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ out t) :
    ∃ r', H2C1Live bias lower bound (oracleWordInitializedAfter c.mem I (raw.getD c.pc .reject)) r' ∧
      OracleNativeInitializedExec lim P d (oracleLightWordDispatchBody p raw)
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ out t r r' := by
  have hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.succ_le_of_lt hIdx)).trans hCode
  have hMap : (raw.map (oracleLightWordHandler p)).getD (c.pc-0) .skip =
      oracleLightWordHandler p (raw.getD c.pc .reject) := by
    simp only [Nat.sub_zero,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hIdx,
      Option.map_some,Option.getD_some]
  unfold oracleLightWordDispatchBody at h ⊢
  refine h2c1_dispatchChain _ _ (pc := c.pc) rfl (Nat.zero_le _) h (fun out t hx => ?_)
  rw [hMap] at hx ⊢
  exact h2c1_handler p hLink hBias hBound hPC hJump hHeap hRead hSafe hLive hx

theorem h2c1_frame_step (pc pc' bias bound w : ℕ) (rest : List ℤ) :
    Function.update (frame (oracleLightWordHandlerLocals pc bias bound w ++ rest)) 0 (pc' : ℤ) =
      frame (oracleLightWordHandlerLocals pc' bias bound w ++ rest) := by
  funext i
  rcases i with _|i
  · simp [frame,oracleLightWordHandlerLocals]
  · simp [frame,oracleLightWordHandlerLocals,Function.update]

theorem h2c1_until {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w}
    {initialized final : Set ℤ} {live : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ first.mem)
    (hInit : OracleWordInitializationTrace raw n first initialized final)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last)
    (hBefore : OracleWordBeforeExit raw last.pc n first)
    (hLive : H2C1Live bias lower bound initialized live) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ oracleLightWordUntilTime w raw.length n ∧
      OracleNativeInitializedExec lim P d (oracleLightWordUntilBody pDispatch)
        ⟨frame (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]),μ⟩
        out t live live' ∧
      OracleWordTrackedHeap bias lower bound final out.mem last.mem ∧ Kept μ out.mem lower ∧
      H2C1Live bias lower bound final live' := by
  have hBound : (bound : ℤ) ≤ lim.word := by
    have h := hpre.free
    exact (Int.ofNat_le.mpr (by omega)).trans hpre.space
  induction n generalizing μ first initialized live with
  | zero =>
    obtain rfl : first = last := hTrace
    obtain rfl : initialized = final := hInit
    refine ⟨_,_,live,?_,.whileFalse (by simp [Cond.Safe,Expr.Safe])
      (by simp [Cond.Holds,oracleLightWordHandlerLocals,frame,Expr.val]) ⟨trivial,trivial⟩,hHeap,
      fun _ _ => rfl,hLive⟩
    simp [Cond.cost,Expr.cost,oracleLightWordUntilTime]
  | succ n ih =>
    obtain ⟨hPC,hSafe,next,hStep,hRest⟩ := hTrace
    obtain ⟨hBefore,hLater⟩ := hBefore
    obtain ⟨hRead,hInitRest⟩ := hInit
    have hJump' i target (hh : raw.getD first.pc .reject = .bltz i target) : (target : ℤ) ≤ lim.word := by
      apply hJump i target
      rw [← hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨result,hRaw,σ₁,t₁,hE₁,ht₁,hHeap₁,hKeep₁,tmp,hLoc₁⟩ :=
      oracleLightWordTrackedDispatchBody_ends (d := d+1) p hLink (by omega) hw hpre hBias hCode hPC hJump'
        hHeap hRead hSafe
    have heq : result = next := Sum.inl.inj (hRaw.symm.trans hStep)
    subst result
    obtain ⟨r₁,hLive₁,hI₁⟩ := h2c1_dispatchBody p hLink hBias hBound hCode hPC hJump' hHeap hRead hSafe hLive hE₁
    obtain ⟨out,t,live',ht,hI,hHeapF,hKeepF,hLiveF⟩ :=
      ih (μ := σ₁.mem) (first := next) (live := r₁) hHeap₁ (hInitRest next hStep) hRest (hLater next hStep) hLive₁
    let σ : State := ⟨frame (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]),μ⟩
    have hArgs : ([v 0,v 1,v 2,v 3,v 4] : List Expr).map (·.val σ) =
        oracleLightWordHandlerLocals first.pc bias bound w := by
      simp [σ,Expr.val,frame,oracleLightWordHandlerLocals]
    have hCall : OracleNativeInitializedExec lim P d (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0) σ
        ⟨frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [(last.pc : ℤ)]),σ₁.mem⟩
        (5+2+t₁) live r₁ := by
      have hc := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := σ) (p := pDispatch)
        (args := [v 0,v 1,v 2,v 3,v 4]) (x := 0) (r := live) (r' := r₁) (t := t₁)
        (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hDispatch (by omega)
        (by rw [hArgs]; exact hI₁)
      have hRet : σ₁.loc 0 = (next.pc : ℤ) := by
        rw [hLoc₁]; simp [frame,oracleLightWordHandlerLocals]
      have hLocEq : Function.update σ.loc 0 (σ₁.loc 0) =
          frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [(last.pc : ℤ)]) := by
        rw [hRet]; exact h2c1_frame_step _ _ _ _ _ _
      simpa [hLocEq] using hc
    refine ⟨out,_,live',?_,.whileTrue (by simp [Cond.Safe,Expr.Safe])
      (by
        change (first.pc : ℤ) < (last.pc : ℤ)
        exact_mod_cast hBefore) ⟨trivial,trivial⟩ hCall hI,hHeapF,hKeep₁.trans hKeepF,hLiveF⟩
    dsimp [Cond.cost,Expr.cost,oracleLightWordUntilTime] at ht ⊢
    rw [show (n+1)*(43*(w+1)+143+4*raw.length) =
      n*(43*(w+1)+143+4*raw.length)+(43*(w+1)+143+4*raw.length) from Nat.succ_mul ..]
    omega

end APSPResearch

end

/-! ### merged from `SelectorGoodComplementRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Emit the omitted indices in increasing order, and compute the
positive binary key of the selected set. ABI [flags,sites,dst,powers]. -/
def selectorGoodComplementBody : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.set 6 (v 6 +' M (v 3 +' v 4)))
      (.store (v 2 +' v 5) (v 4) ;; .set 5 (v 5 +' k 1))) ;;
  .set 0 (v 6 +' k 1)

def selectorGoodComplementTime (n : ℕ) : ℕ := 65*n+30

def selectorGoodOmittedPrefix (selected : ℕ → Bool) (j : ℕ) : List ℕ :=
  (List.range j).filter (fun i => !(selected i))

def selectorGoodMaskPrefix (selected : ℕ → Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if selected i then 2^i else 0

private theorem goodOmitted_succ (selected : ℕ → Bool) (j : ℕ) :
    selectorGoodOmittedPrefix selected (j+1) =
      selectorGoodOmittedPrefix selected j ++ if selected j then [] else [j] := by
  unfold selectorGoodOmittedPrefix
  rw [List.range_succ,List.filter_append]
  cases h : selected j <;> simp [h]

private theorem goodOmitted_le (selected : ℕ → Bool) (j : ℕ) :
    (selectorGoodOmittedPrefix selected j).length ≤ j := by
  simpa [selectorGoodOmittedPrefix] using List.length_filter_le (fun i => !(selected i)) (List.range j)

private theorem goodMask_lt (selected : ℕ → Bool) (j : ℕ) : selectorGoodMaskPrefix selected j < 2^j := by
  induction j with
  | zero => simp [selectorGoodMaskPrefix]
  | succ j ih =>
    unfold selectorGoodMaskPrefix at *
    rw [Finset.sum_range_succ,pow_succ]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem selectorGoodComplement_meets
    {lim : Limits} {P : Program} {d entry flags n dst powers : ℕ} {μ : ℕ → ℤ}
    (selected : ℕ → Bool)
    (he : P[entry]? = some selectorGoodComplementBody)
    (hFlags : flags+n ≤ lim.space) (hDst : dst+n ≤ lim.space) (hPowers : powers+n ≤ lim.space)
    (hFlagSep : Apart dst n flags n) (hPowSep : Apart dst n powers n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hFlag : ∀ i < n, μ (flags+i) = selectorGoodBinaryWord (selected i))
    (hPow : ∀ i < n, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [flags,n,dst,powers] μ (selectorGoodComplementTime n)
      (fun ret out => ret = ((selectorGoodMaskPrefix selected n+1 : ℕ) : ℤ) ∧
        (∀ i (hi : i < (selectorGoodOmittedPrefix selected n).length),
          out (dst+i) = ((selectorGoodOmittedPrefix selected n)[i] : ℤ)) ∧ SameOutside μ out dst n) := by
  let omitted := selectorGoodOmittedPrefix selected
  let key := selectorGoodMaskPrefix selected
  let state (j : ℕ) (mem : ℕ → ℤ) :=
    State.mk (frame [flags,n,dst,powers,j,(omitted j).length,key j]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i (hi : i < (omitted j).length), mem (dst+i) = ((omitted j)[i] : ℤ)) ∧ SameOutside μ mem dst n
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hF : (flags : ℤ) ≤ lim.word := by omega
  have hD : (dst : ℤ) ≤ lim.word := by omega
  have hP : (powers : ℤ) ≤ lim.word := by omega
  have hw (j : ℕ) (hj : j ≤ n) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hWord
  apply Meets.of_body he
  unfold selectorGoodComplementBody selectorGoodComplementTime
  refine Ends.next (65*n+18) (Ends.for inv n 55 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨μ,?_,by simp [omitted,selectorGoodOmittedPrefix],fun _ _ => rfl⟩
    rw [update_frame_setLocal]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 2).symm
  · rintro j _ hj _ ⟨mem,rfl,hPrefix,hFrame⟩
    have hAddr (x : ℕ) : ((x : ℤ)+j).toNat = x+j := by omega
    have hFlagRead : mem (flags+j) = selectorGoodBinaryWord (selected j) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hFlag j hj)
    have hPowRead : mem (powers+j) = ((2^j : ℕ) : ℤ) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hPow j hj)
    have hFlagW : |selectorGoodBinaryWord (selected j)| ≤ lim.word := by
      cases selected j <;> simp [selectorGoodBinaryWord] <;> omega
    have hFW := abs_le.mp hFlagW
    have hPowW := hw j hj.le
    have hKeyW : (key j : ℤ) ≤ lim.word := (Nat.cast_le.mpr (goodMask_lt selected j).le).trans hPowW
    have hLen : (omitted j).length ≤ j := goodOmitted_le selected j
    have hLenW : ((omitted j).length : ℤ) ≤ lim.word := (Nat.cast_le.mpr hLen).trans (by omega)
    have hKeyStep : key (j+1) = key j + if selected j then 2^j else 0 :=
      Finset.sum_range_succ _ _
    have hOmit := goodOmitted_succ selected j
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hFlagRead]) (by light_time)
    · intro hHit
      have hSel : selected j = true := by
        cases h : selected j <;> simp [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hFlagRead,selectorGoodBinaryWord,h] at hHit ⊢
      have hSame : omitted (j+1) = omitted j := by simpa [hSel] using hOmit
      have hNew : key (j+1) = key j+2^j := by simpa [hSel] using hKeyStep
      have hW := hw (j+1) (by omega)
      have hK : key (j+1) < 2^(j+1) := goodMask_lt selected (j+1)
      have hNewW : (key j : ℤ)+((2^j : ℕ) : ℤ) ≤ lim.word := by
        rw [← Nat.cast_add,← hNew]
        exact (Nat.cast_le.mpr hK.le).trans hW
      have hNewWZ : (key j : ℤ)+(2 : ℤ)^j ≤ lim.word := by exact_mod_cast hNewW
      have hNonneg : 0 ≤ (key j : ℤ)+(2 : ℤ)^j := by positivity
      have hKeyValue : (key (j+1) : ℤ) = (key j : ℤ)+(2 : ℤ)^j := by exact_mod_cast hNew
      refine Ends.setTo ((key (j+1) : ℕ) : ℤ) ⟨by rfl,mem,?_,?_,hFrame⟩
        (by light_side [state,hAddr,hPowRead,hKeyValue,hSel]) (by light_time)
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hSame]
      · simpa [hSame] using hPrefix
    · intro hMiss
      have hSel : selected j = false := by
        cases h : selected j <;> simp [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hFlagRead,selectorGoodBinaryWord,h] at hMiss ⊢
      have hNew : key (j+1) = key j := by simpa [hSel] using hKeyStep
      have hAppend : omitted (j+1) = omitted j++[j] := by simpa [hSel] using hOmit
      have hStore : dst+(omitted j).length < lim.space := by omega
      light_store (dst+(omitted j).length) (j : ℤ) using state
      refine Ends.setTo (((omitted j).length+1 : ℕ) : ℤ) ⟨by rfl,Function.update mem (dst+(omitted j).length) (j : ℤ),?_,?_,?_⟩
        (by light_side [state,Nat.cast_add]) (by light_time)
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hAppend,hNew]
      · intro i hi
        revert hi
        rw [hAppend]
        intro hi
        by_cases hAt : i < (omitted j).length
        · rw [List.getElem_append_left hAt,Function.update_of_ne (by omega)]
          exact hPrefix i hAt
        · have hi' : i = (omitted j).length := by simp at hi; omega
          subst i
          simp
      · intro z hz
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hFrame z hz
  · rintro _ _ ⟨mem,rfl,hPrefix,hFrame⟩
    have hKey : key n < 2^n := goodMask_lt selected n
    exact Ends.setTo (((key n+1 : ℕ) : ℤ)) ⟨rfl,hPrefix,hFrame⟩
      (by light_side [state,Nat.cast_add]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


noncomputable def selectorGoodSelected {m k : ℕ} (s : WalshBandBlock m k) (j : ℕ) : Bool :=
  if hj : j < m+k then decide ((⟨j,hj⟩ : Fin (m+k)) ∈ s.val) else false

theorem selectorGoodMaskPrefix_eq_physical {m k : ℕ} (s : WalshBandBlock m k) :
    selectorGoodMaskPrefix (selectorGoodSelected s) (m+k) = selectorPhysicalGoodMask s := by
  change (∑ i ∈ Finset.range (m+k), if selectorGoodSelected s i then 2^i else 0) =
    (finFunctionFinEquiv (fun i : Fin (m+k) => finTwoEquiv.symm (decide (i ∈ s.val)))).val
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [selectorGoodSelected,dif_pos i.isLt,Fin.eta]
  by_cases hs : i ∈ s.val <;> simp [hs,finTwoEquiv]

theorem selectorGoodOmittedPrefix_mem {m k : ℕ} (s : WalshBandBlock m k) (i : Fin (m+k)) :
    i.val ∈ selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k) ↔ i ∉ s.val := by
  simp [selectorGoodOmittedPrefix,selectorGoodSelected,i.isLt]

theorem selectorGoodOmittedPrefix_length {m k : ℕ} (s : WalshBandBlock m k) :
    (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length = k := by
  let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
  have hNodup : l.Nodup := (List.nodup_range).filter _
  have hCard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hNodup
  have hEq : l.toFinset = (s.valᶜ).map Fin.valEmbedding := by
    ext i
    constructor
    · intro hi
      have hm : i ∈ l := List.mem_toFinset.mp hi
      have hb : i < m+k := List.mem_range.mp (List.mem_filter.mp hm).1
      let j : Fin (m+k) := ⟨i,hb⟩
      apply Finset.mem_map.mpr
      exact ⟨j,Finset.mem_compl.mpr ((selectorGoodOmittedPrefix_mem s j).mp hm),rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact List.mem_toFinset.mpr ((selectorGoodOmittedPrefix_mem s j).mpr (Finset.mem_compl.mp hj))
  change l.length = k
  rw [← hCard,hEq,Finset.card_map,Finset.card_compl,Fintype.card_fin,s.property]
  omega


/-- Build the selected-site indicator from the current sparse subset and
emit the ordered complement and positive mask tag. -/
def selectorGoodPrepareCandidateBody (pFill pScatter pComplement : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 6 ;;
  .call pScatter [v 0,v 1,v 2] 6 ;;
  .call pComplement [v 2,v 3,v 4,v 5] 0

def selectorGoodPrepareCandidateTime (m n : ℕ) :=
  fillTime n+walshSupportScatterTime m+selectorGoodComplementTime n+65

set_option maxHeartbeats 1000000 in
theorem selectorGoodPrepareCandidate_meets
    {lim : Limits} {P : Program} {d entry pFill pScatter pComplement m k sites flags dst powers : ℕ}
    {μ : ℕ → ℤ} (s : WalshBandBlock m k) (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorGoodPrepareCandidateBody pFill pScatter pComplement))
    (hf : P[pFill]? = some fillBody) (hsc : P[pScatter]? = some walshSupportScatterBody)
    (hc : P[pComplement]? = some selectorGoodComplementBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSites : sites+m ≤ lim.space)
    (hFlags : flags+(m+k) ≤ lim.space) (hDst : dst+(m+k) ≤ lim.space)
    (hPowers : powers+(m+k) ≤ lim.space)
    (hSitesSep : Apart flags (m+k) sites m)
    (hPowerSep : Apart flags (m+k) powers (m+k))
    (hFlagDst : Apart flags (m+k) dst (m+k))
    (hPowerDst : Apart powers (m+k) dst (m+k))
    (hRead : ∀ i < m, rank i < m+k ∧ μ (sites+i) = (rank i : ℤ))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i < m, rank i = j.val)
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [sites,m,flags,((m+k : ℕ) : ℤ),dst,powers] μ
      (selectorGoodPrepareCandidateTime m (m+k)) (fun ret out =>
        ret = ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ∧
        (∀ i (hi : i < (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length),
          out (dst+i) = ((selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k))[i] : ℤ)) ∧
        SameOutside2 μ out flags (m+k) dst (m+k)) := by
  have hSiteW : (sites : ℤ) ≤ lim.word := by omega
  have hM : (m : ℤ) ≤ lim.word := by omega
  have hFlagW : (flags : ℤ) ≤ lim.word := by omega
  have hN : ((m+k : ℕ) : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hPowW : (powers : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodPrepareCandidateBody selectorGoodPrepareCandidateTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hf hSpace hFlags) ?_
    (by light_side) hDepth (by light_time)
  rintro _ filled ⟨hZero,hFillFrame⟩
  have hSparse := walshSupportScatter_meets (d := d+1) (μ := filled) rank hsc hSpace hOne
    hSites hFlags hSitesSep.symm (by
      intro i hi
      exact ⟨(hRead i hi).1,(hFillFrame _ (by unfold Apart Outside at *; omega)).trans (hRead i hi).2⟩)
    (by
      intro i hi
      have h := hZero i (by simpa using hi)
      simpa using h)
  refine Ends.callToThen hSparse ?_ (by light_side) hDepth (by light_time)
  rintro _ scattered ⟨hMask,hScatterFrame⟩
  have hFlag (i : ℕ) (hi : i < m+k) :
      scattered (flags+i) = selectorGoodBinaryWord (selectorGoodSelected s i) := by
    rw [hMask i hi]
    simp only [selectorGoodSelected,dif_pos hi,selectorGoodBinaryWord,decide_eq_true_eq]
    simp [hSelected ⟨i,hi⟩]
  have hPRead (i : ℕ) (hi : i < m+k) : scattered (powers+i) = ((2^i : ℕ) : ℤ) := by
    have hout : Outside flags (m+k) (powers+i) := by unfold Outside Apart at *; omega
    exact (hScatterFrame _ hout).trans ((hFillFrame _ hout).trans (hPow i hi))
  refine Ends.callTo (selectorGoodComplement_meets (d := d+1) (selectorGoodSelected s) hc
    hFlags hDst hPowers hFlagDst.symm hPowerDst.symm hSpace hWord hOne hFlag hPRead)
    ?_ (by light_side) hDepth (by light_time)
  intro ret out hPost
  refine ⟨by rw [← selectorGoodMaskPrefix_eq_physical]; exact hPost.1,hPost.2.1,?_⟩
  intro z h
  exact (hPost.2.2 z h.2).trans ((hScatterFrame z h.1).trans (hFillFrame z h.1))


/-- The exact native order of the omitted site buffer. -/
noncomputable def selectorGoodOmittedSite {m k : ℕ} (s : WalshBandBlock m k)
    (j : Fin k) : Fin (m+k) :=
  let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
  have hj : j.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact j.isLt
  ⟨l[j.val],List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj)).1⟩

theorem selectorGoodOmittedSite_omitted {m k : ℕ} (s : WalshBandBlock m k) (j : Fin k) :
    selectorGoodOmittedSite s j ∉ s.val := by
  apply (selectorGoodOmittedPrefix_mem s _).mp
  exact List.getElem_mem _

/-- The visiter's selected addresses and the scan's omitted addresses
form an exact enumeration of the full coordinate range. -/
noncomputable def selectorGoodCandidateOrder {m k : ℕ} (s : WalshBandBlock m k)
    (selected : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, selected i = j) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  apply Equiv.ofBijective (Sum.elim selected (selectorGoodOmittedSite s))
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (selected.injective h)
      | inr b =>
        exact (selectorGoodOmittedSite_omitted s b ((hSelected _).mpr ⟨a,h⟩)).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (selectorGoodOmittedSite_omitted s a ((hSelected _).mpr ⟨b,h.symm⟩)).elim
      | inr b =>
        let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
        have hNodup : l.Nodup := List.nodup_range.filter _
        have ha : a.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact a.isLt
        have hb : b.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact b.isLt
        have hv : l[a.val] = l[b.val] := congrArg Fin.val h
        exact congrArg Sum.inr (Fin.ext (hNodup.getElem_inj_iff.mp hv))
  · intro j
    by_cases hIn : j ∈ s.val
    · obtain ⟨i,hi⟩ := (hSelected j).mp hIn
      exact ⟨.inl i,hi⟩
    · have hMem := (selectorGoodOmittedPrefix_mem s j).mpr hIn
      obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hMem
      have hFit : i < k := by rwa [selectorGoodOmittedPrefix_length] at hi
      exact ⟨.inr ⟨i,hFit⟩,Fin.ext hEq⟩

end APSPResearch

end

/-! ### merged from `SelectorGoodCandidateTestRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Build the complement and tag once. Both square restrictions are
tested in sequence in the same reusable matrix and row workspace.
ABI [left matrix,right matrix,m,k,sites,flags,omitted,powers,matrix work,row work]. -/
def selectorGoodCandidateTestBody (pPrepare pTest : ℕ) : Stmt :=
  .call pPrepare [v 4,v 2,v 5,v 2 +' v 3,v 6,v 7] 10 ;;
  .call pTest [v 0,v 2 +' v 3,v 2,v 4,v 8,v 9] 11 ;;
  .ite (v 11 =' k 1)
    (.call pTest [v 1,v 2 +' v 3,v 3,v 6,v 8,v 9] 11 ;;
      .ite (v 11 =' k 1) (.set 0 (v 10)) (.set 0 (k 0)))
    (.set 0 (k 0))

def selectorGoodCandidateTestTime (m k : ℕ) :=
  selectorGoodPrepareCandidateTime m (m+k)+selectorGoodRestrictionTestTime m+
    selectorGoodRestrictionTestTime k+125

set_option maxHeartbeats 1300000 in
theorem selectorGoodCandidateTest_meets
    {lim : Limits} {P : Program} {d entry pPrepare pTest m k srcLeft srcRight sites flags omitted powers
      work scratch : ℕ}
    {μ : ℕ → ℤ} {R : (ℕ → ℤ) → Prop}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val)
    (he : P[entry]? = some (selectorGoodCandidateTestBody pPrepare pTest))
    (hDepth : d < lim.depth) (hOne : 1 ≤ lim.word)
    (hSum : ((m+k : ℕ) : ℤ) ≤ lim.word)
    (hTag : ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ≤ lim.word)
    (hArgs : ∀ v ∈ ([srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] : List ℤ),
      |v| ≤ lim.word)
    (hPrepare : Meets lim P pPrepare (d+1) [sites,m,flags,((m+k : ℕ) : ℤ),omitted,powers] μ
      (selectorGoodPrepareCandidateTime m (m+k)) (fun ret out =>
        ret = ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ∧ R out))
    (hLeft : ∀ mem, R mem →
      Meets lim P pTest (d+1) [srcLeft,((m+k : ℕ) : ℤ),m,sites,work,scratch] mem
        (selectorGoodRestrictionTestTime m) (fun ret out =>
          ret = (if (M.1.submatrix id (fun j => e (.inl j))).det = 0 then 0 else 1) ∧ R out))
    (hRight : ∀ mem, R mem →
      Meets lim P pTest (d+1) [srcRight,((m+k : ℕ) : ℤ),k,omitted,work,scratch] mem
        (selectorGoodRestrictionTestTime k) (fun ret out =>
          ret = (if (M.2.submatrix id (fun j => e (.inr j))).det = 0 then 0 else 1) ∧ R out)) :
    Meets lim P entry d [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k)
      (fun ret out => ret = (if binaryLocatorGood M s then ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) else 0)
        ∧ R out) := by
  let L := (M.1.submatrix id (fun j => e (.inl j))).det
  let Rdet := (M.2.submatrix id (fun j => e (.inr j))).det
  let tag := ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ)
  classical
  have hAccept := selectorGoodLocator_determinants_iff M s e hl hr
  change binaryLocatorGood M s = true ↔ L ≠ 0 ∧ Rdet ≠ 0 at hAccept
  have hTagVal : (if binaryLocatorGood M s then tag else 0) =
      if L = 0 then 0 else if Rdet = 0 then 0 else tag := by
    by_cases hL : L = 0 <;> by_cases hR : Rdet = 0 <;> simp_all
  have hSum' : (m : ℤ)+k ≤ lim.word := by exact_mod_cast hSum
  have hWord (z : ℕ) (hz : (z : ℤ) ∈ ([srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] : List ℤ)) :
      (z : ℤ) ≤ lim.word := (abs_le.mp (hArgs _ hz)).2
  have hSL := hWord srcLeft (by simp)
  have hSR := hWord srcRight (by simp)
  have hm := hWord m (by simp)
  have hk := hWord k (by simp)
  have hS := hWord sites (by simp)
  have hf := hWord flags (by simp)
  have ho := hWord omitted (by simp)
  have hp := hWord powers (by simp)
  have hw := hWord work (by simp)
  have hs := hWord scratch (by simp)
  apply Meets.of_body he
  unfold selectorGoodCandidateTestBody selectorGoodCandidateTestTime
  change Ends _ _ _ _ _ _ (fun out => out.loc 0 =
    (if binaryLocatorGood M s then tag else 0) ∧ R out.mem)
  simp only [hTagVal]
  refine Ends.callToThen hPrepare ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro _ prepared ⟨rfl,hPrepared⟩
  have hL := hLeft prepared hPrepared
  change Meets _ _ _ _ _ _ _ (fun ret out => ret = (if L = 0 then 0 else 1) ∧ R out) at hL
  refine Ends.callToThen hL ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro _ afterL ⟨rfl,hAfterL⟩
  by_cases hFailL : L = 0
  · simp only [hFailL,ite_true]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hFalse
      simp [Cond.Holds,Expr.val,frame] at hFalse
    · intro _
      exact Ends.setTo 0 ⟨rfl,hAfterL⟩ (by light_side) (by light_time)
  · simp only [hFailL,ite_false]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    swap
    · intro hFalse
      simp [Cond.Holds,Expr.val,frame] at hFalse
    intro _
    have hR := hRight afterL hAfterL
    change Meets _ _ _ _ _ _ _ (fun ret out => ret = (if Rdet = 0 then 0 else 1) ∧ R out) at hR
    refine Ends.callToThen hR ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
    rintro _ afterR ⟨rfl,hAfterR⟩
    by_cases hFailR : Rdet = 0
    · simp only [hFailR,ite_true]
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hFalse
        simp [Cond.Holds,Expr.val,frame] at hFalse
      · intro _
        exact Ends.setTo 0 ⟨rfl,hAfterR⟩ (by light_side) (by light_time)
    · simp only [hFailR,ite_false]
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro _
        exact Ends.setTo tag ⟨rfl,hAfterR⟩ (by light_side [tag]) (by light_time)
      · intro hFalse
        simp [Cond.Holds,Expr.val,frame] at hFalse

end APSPResearch

end

/-! ### merged from `SelectorGoodCandidateConcreteRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

def selectorGoodCandidateScratch (n : ℕ) := n*n+4*n

set_option maxHeartbeats 2000000 in
/-- Use one contiguous candidate workspace following the loaded
matrices, selected sites and powers. Every linked subcall is verified
and the only memory writes are within this workspace. -/
theorem selectorGoodCandidateConcrete_meets
    {lim : Limits} {P : Program} {d entry pPrepare pTest pFill pScatter pComplement pRestrict pRow
      pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd m k srcLeft srcRight sites powers fr : ℕ}
    {μ : ℕ → ℤ}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k)
    (pick : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, pick i = j)
    (he : P[entry]? = some (selectorGoodCandidateTestBody pPrepare pTest))
    (hPrepare : P[pPrepare]? = some (selectorGoodPrepareCandidateBody pFill pScatter pComplement))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hTest : P[pTest]? = some (selectorGoodRestrictionTestBody pRestrict pDet))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ fr) (hRight : srcRight+k*(m+k) ≤ fr)
    (hSites : sites+m ≤ fr) (hPowers : powers+(m+k) ≤ fr)
    (hRoom : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hA : ∀ i j, μ (srcLeft+i.val*(m+k)+j.val) = ((M.1 i j).val : ℤ))
    (hB : ∀ i j, μ (srcRight+i.val*(m+k)+j.val) = ((M.2 i j).val : ℤ))
    (hPick : ∀ i : Fin m, μ (sites+i.val) = ((pick i).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Meets lim P entry d [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k)
      (fun ret out => ret = (if binaryLocatorGood M s then ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) else 0)
        ∧ SameOutside μ out fr (selectorGoodCandidateScratch n)) := by
  intro n omitted work scratch
  let e := selectorGoodCandidateOrder s pick hSelected
  let R (mem : ℕ → ℤ) :=
    (∀ i : Fin k, mem (omitted+i.val) = ((selectorGoodOmittedSite s i).val : ℤ)) ∧
    SameOutside μ mem fr (selectorGoodCandidateScratch n)
  have hScratchEnd : scratch+n = fr+selectorGoodCandidateScratch n := by
    dsimp [scratch,work,omitted,selectorGoodCandidateScratch]
    omega
  have hScratchSpace : scratch+n ≤ lim.space := hScratchEnd.trans_le hRoom
  have hM : m ≤ n := by dsimp [n]; omega
  have hK : k ≤ n := by dsimp [n]; omega
  have hM2 : m*m ≤ n*n := Nat.mul_le_mul hM hM
  have hK2 : k*k ≤ n*n := Nat.mul_le_mul hK hK
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hTag : ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (show selectorPhysicalGoodMask s+1 ≤ 2^(m+k) from
      (walshWordIndex (m+k) (fun i => decide (i ∈ s.val))).isLt)).trans hWord
  have hLeftIndex (i : Fin m) (j : Fin n) : srcLeft+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcLeft+m*n ≤ fr at hLeft
    omega
  have hRightIndex (i : Fin k) (j : Fin n) : srcRight+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcRight+k*n ≤ fr at hRight
    omega
  have hOutPrefix {mem : ℕ → ℤ} (h : R mem) (z : ℕ) (hz : z < fr) :
      mem z = μ z := h.2 z (Or.inl hz)
  have hl (j : Fin m) : e (.inl j) ∈ s.val := (hSelected _).mpr ⟨j,rfl⟩
  have hr (j : Fin k) : e (.inr j) ∉ s.val := selectorGoodOmittedSite_omitted s j
  refine (selectorGoodCandidateTest_meets (R := R) M s e hl hr he (by omega) hOne
    hN hTag ?_ ?_ ?_ ?_).mono le_rfl (fun _ _ h => ⟨h.1,h.2.2⟩)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals simp only [work,omitted,scratch] at hScratchSpace ⊢
    all_goals omega
  · let rank (i : ℕ) := if hi : i < m then (pick ⟨i,hi⟩).val else 0
    have hRank (i : ℕ) (hi : i < m) : rank i < n ∧ μ (sites+i) = (rank i : ℤ) := by
      simp only [rank,dif_pos hi]
      exact ⟨(pick ⟨i,hi⟩).isLt,hPick ⟨i,hi⟩⟩
    have hMem (j : Fin n) : j ∈ s.val ↔ ∃ i < m, rank i = j.val := by
      rw [hSelected]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.isLt,by simp [rank,i.isLt]⟩
      · rintro ⟨i,hi,heq⟩
        exact ⟨⟨i,hi⟩,Fin.ext (by simpa [rank,hi] using heq)⟩
    refine (selectorGoodPrepareCandidate_meets (d := d+1) (dst := omitted) (flags := fr) s rank hPrepare hFill hScatter hComplement
      (by omega) hSpace hWord hOne (hSites.trans (by omega)) (by omega) (by
        simp only [omitted,work,scratch] at hScratchSpace ⊢; omega) (hPowers.trans (by omega))
      (Or.inr hSites) (Or.inr hPowers) (Or.inl le_rfl) (Or.inl (by simp only [omitted]; omega))
      hRank hMem hPow).mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi : i.val < (selectorGoodOmittedPrefix (selectorGoodSelected s) n).length := by
        rw [selectorGoodOmittedPrefix_length]
        exact i.isLt
      exact hResult.2.1 i.val hi
    · intro z hz
      apply hResult.2.2 z
      dsimp [omitted,selectorGoodCandidateScratch] at *
      unfold Outside at *
      constructor <;> omega
  · intro mem hm
    have hLoaded (i : Fin m) (j : Fin n) : mem (srcLeft+i.val*n+j.val) = ((M.1 i j).val : ℤ) :=
      (hOutPrefix hm _ (hLeftIndex i j)).trans (hA i j)
    have hRead (i : Fin m) : mem (sites+i.val) = ((pick i).val : ℤ) :=
      (hOutPrefix hm _ (by have := i.isLt; omega)).trans (hPick i)
    have hTestRun := selectorGoodRestrictionTest_meets (d := d+1) M.1 pick hTest hRestrict hRow hDet hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hOne hN
      (hLeft.trans (by omega)) (dst := work) (scratch := scratch) (by dsimp [scratch] at hScratchSpace; omega)
      (hSites.trans (by omega)) (by omega) (Or.inr (by dsimp [work,omitted]; omega))
      (Or.inr (by dsimp [work,omitted]; omega)) (Or.inl (by dsimp [scratch]; omega)) hLoaded hRead
    refine hTestRun.mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi := i.isLt
      exact (hResult.2 _ (by dsimp [omitted,work,scratch]; unfold Outside; constructor <;> omega)).trans (hm.1 i)
    · intro z hz
      exact (hResult.2 z (by
        simp only [omitted,work,scratch,selectorGoodCandidateScratch] at *
        unfold Outside at *
        constructor <;> omega)).trans (hm.2 z hz)
  · intro mem hm
    have hLoaded (i : Fin k) (j : Fin n) : mem (srcRight+i.val*n+j.val) = ((M.2 i j).val : ℤ) :=
      (hOutPrefix hm _ (hRightIndex i j)).trans (hB i j)
    have hTestRun := selectorGoodRestrictionTest_meets (d := d+1) M.2 (selectorGoodOmittedSite s)
      hTest hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega)
      hSpace hOne hN (hRight.trans (by omega)) (dst := work) (scratch := scratch)
      (by dsimp [scratch] at hScratchSpace; omega) (by dsimp [omitted,work,scratch] at hScratchSpace ⊢; omega)
      (by omega) (Or.inr (by dsimp [work,omitted]; omega)) (Or.inr (by dsimp [work]; omega))
      (Or.inl (by dsimp [scratch]; omega)) hLoaded hm.1
    refine hTestRun.mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi := i.isLt
      exact (hResult.2 _ (by dsimp [omitted,work,scratch]; unfold Outside; constructor <;> omega)).trans (hm.1 i)
    · intro z hz
      exact (hResult.2 z (by
        simp only [omitted,work,scratch,selectorGoodCandidateScratch] at *
        unfold Outside at *
        constructor <;> omega)).trans (hm.2 z hz)

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogVisitorRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Adapt the subset visitor's [selected count, subset pointer, context]
ABI to the concrete restriction tester. Context fields 0–7 load the
matrix addresses, omitted count, and the workspace addresses. -/
def selectorGoodCatalogVisitorBody (pTest : ℕ) : Stmt :=
  let field (i : ℕ) := M (v 2 +' k i)
  .call pTest [field 0,field 1,v 0,field 2,v 1,field 3,field 4,field 5,field 6,field 7] 0

def selectorGoodCatalogVisitorTime (m k : ℕ) := selectorGoodCandidateTestTime m k+100

set_option maxHeartbeats 1200000 in
theorem selectorGoodCatalogVisitor_meets
    {lim : Limits} {P : Program} {d entry pTest m k srcLeft srcRight sites flags omitted powers work scratch ctx : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorGoodCatalogVisitorBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : ctx+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSmall : 7 ≤ lim.word)
    (_hM : (m : ℤ) ≤ lim.word) (_hSites : (sites : ℤ) ≤ lim.word)
    (hFit : ∀ z ∈ ([srcLeft,srcRight,k,flags,omitted,powers,work,scratch] : List ℤ), |z| ≤ lim.word)
    (hContext : Seg μ ctx [srcLeft,srcRight,k,flags,omitted,powers,work,scratch])
    (hTest : Meets lim P pTest (d+1) [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k) Q) :
    Meets lim P entry d [m,sites,ctx] μ (selectorGoodCatalogVisitorTime m k) Q := by
  have hWord (z : ℕ) (hz : (z : ℤ) ∈ ([srcLeft,srcRight,k,flags,omitted,powers,work,scratch] : List ℤ)) :
      (z : ℤ) ≤ lim.word := (abs_le.mp (hFit _ hz)).2
  have hL := hWord srcLeft (by simp)
  have hR := hWord srcRight (by simp)
  have hk := hWord k (by simp)
  have hf := hWord flags (by simp)
  have ho := hWord omitted (by simp)
  have hp := hWord powers (by simp)
  have hw := hWord work (by simp)
  have hs := hWord scratch (by simp)
  have hA (i : ℕ) : ((ctx : ℤ)+i).toNat = ctx+i := by omega
  have hA1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hA2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hA3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have hA4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have hA5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  have hA6 : ((ctx : ℤ)+6).toNat = ctx+6 := by omega
  have hA7 : ((ctx : ℤ)+7).toNat = ctx+7 := by omega
  have h0 : μ ctx = (srcLeft : ℤ) := by simpa using hContext 0 (by change 0 < 8; decide)
  have h1 : μ (ctx+1) = (srcRight : ℤ) := hContext 1 (by change 1 < 8; decide)
  have h2 : μ (ctx+2) = (k : ℤ) := hContext 2 (by change 2 < 8; decide)
  have h3 : μ (ctx+3) = (flags : ℤ) := hContext 3 (by change 3 < 8; decide)
  have h4 : μ (ctx+4) = (omitted : ℤ) := hContext 4 (by change 4 < 8; decide)
  have h5 : μ (ctx+5) = (powers : ℤ) := hContext 5 (by change 5 < 8; decide)
  have h6 : μ (ctx+6) = (work : ℤ) := hContext 6 (by change 6 < 8; decide)
  have h7 : μ (ctx+7) = (scratch : ℤ) := hContext 7 (by change 7 < 8; decide)
  apply Meets.of_body he
  unfold selectorGoodCatalogVisitorBody selectorGoodCatalogVisitorTime
  exact Ends.callTo hTest (fun _ _ hp => hp)
    (by light_side [hA,hA1,hA2,hA3,hA4,hA5,hA6,hA7,h0,h1,h2,h3,h4,h5,h6,h7]) hDepth (by light_time)

private noncomputable def selectorGoodVisitorPick (m k j : ℕ) : Fin m ↪ Fin (m+k) :=
  (SelectorSubset.embeddingEquiv (m+k) m (selectorSubsetSequence (Nat.le_add_right _ _) j)).toEmbedding

private theorem selectorGoodVisitorPick_val {m k j : ℕ} (i : Fin m) :
    (selectorGoodVisitorPick m k j i).val =
      (selectorSubsetSequence (Nat.le_add_right m k) j).coords i.val := by
  rw [SelectorSubset.coords,dif_pos i.isLt]
  rfl

private theorem selectorGoodVisitorPick_mem {m k j : ℕ} (hj : j < (m+k).choose m)
    (i : Fin (m+k)) :
    i ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔ ∃ r : Fin m, selectorGoodVisitorPick m k j r = i := by
  rw [selectorGoodLocatorRank_mem (Nat.le_add_right m k) hj]
  constructor
  · rintro ⟨r,hr,heq⟩
    exact ⟨⟨r,hr⟩,Fin.ext ((selectorGoodVisitorPick_val ⟨r,hr⟩).trans heq)⟩
  · rintro ⟨r,hr⟩
    exact ⟨r.val,r.isLt,(selectorGoodVisitorPick_val r).symm.trans (congrArg Fin.val hr)⟩

/-- Links for the concrete good-locator tester. The visitor uses these
same procedures at every subset rank. -/
structure SelectorGoodCatalogTestLinks (P : Program) (entry : ℕ) where
  (tester prepare test fill scatter complement restrict row determinant stage find chooseSwap swap copy eliminate addRow : ℕ)
  visitor : P[entry]? = some (selectorGoodCatalogVisitorBody tester)
  testerCode : P[tester]? = some (selectorGoodCandidateTestBody prepare test)
  prepareCode : P[prepare]? = some (selectorGoodPrepareCandidateBody fill scatter complement)
  fillCode : P[fill]? = some fillBody
  scatterCode : P[scatter]? = some walshSupportScatterBody
  complementCode : P[complement]? = some selectorGoodComplementBody
  testCode : P[test]? = some (selectorGoodRestrictionTestBody restrict determinant)
  restrictCode : P[restrict]? = some (selectorGoodRestrictionBody row)
  rowCode : P[row]? = some selectorGoodRestrictionRowBody
  determinantCode : P[determinant]? = some (selectorGoodBinaryDeterminantBody stage)
  stageCode : P[stage]? = some (selectorGoodBinaryStageBody find chooseSwap eliminate)
  findCode : P[find]? = some selectorGoodBinaryPivotBody
  chooseSwapCode : P[chooseSwap]? = some (selectorGoodBinaryMaybeSwapBody swap)
  swapCode : P[swap]? = some (selectorGoodBinarySwapBody copy)
  copyCode : P[copy]? = some copyBody
  eliminateCode : P[eliminate]? = some (selectorGoodBinaryEliminateBody addRow)
  addRowCode : P[addRow]? = some selectorGoodBinaryRowAddBody

/-- The concrete tester consumes the exact subset emitted by the
enumerator and returns that rank's authenticated output tag. -/
theorem selectorGoodCatalogVisitor_rank_meets
    {lim : Limits} {P : Program} {d entry m k j srcLeft srcRight sites powers fr ctx : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k) (L : SelectorGoodCatalogTestLinks P entry)
    (hj : j < (m+k).choose m)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ fr) (hRight : srcRight+k*(m+k) ≤ fr)
    (hSites : sites+m ≤ fr) (hPowers : powers+(m+k) ≤ fr)
    (hRoom : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hCtx : ctx+8 ≤ lim.space)
    (hA : ∀ i q, μ (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ))
    (hB : ∀ i q, μ (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ))
    (hPick : ∀ i < m, μ (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Seg μ ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] →
    Meets lim P entry d [m,sites,ctx] μ (selectorGoodCatalogVisitorTime m k)
      (fun ret out => ret = selectorGoodLocatorTag M j ∧ SameOutside μ out fr (selectorGoodCandidateScratch n)) := by
  intro n omitted work scratch hContext
  let s := selectorGoodLocatorRank m k ⟨j,hj⟩
  let pick := selectorGoodVisitorPick m k j
  have hPick' (i : Fin m) : μ (sites+i.val) = ((pick i).val : ℤ) := by
    rw [selectorGoodVisitorPick_val]
    exact hPick i.val i.isLt
  have hNative := selectorGoodCandidateConcrete_meets (d := d+1) M s pick
    (selectorGoodVisitorPick_mem hj) L.testerCode L.prepareCode L.fillCode L.scatterCode L.complementCode
    L.testCode L.restrictCode L.rowCode L.determinantCode L.stageCode L.findCode L.chooseSwapCode
    L.swapCode L.copyCode L.eliminateCode L.addRowCode (by omega) hSpace (by omega) hWord
    hLeft hRight hSites hPowers hRoom hA hB hPick' hPow
  have hArgs : ∀ z ∈ ([srcLeft,srcRight,k,fr,omitted,powers,work,scratch] : List ℤ), |z| ≤ lim.word := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals simp only [omitted,work,scratch,n,selectorGoodCandidateScratch] at hRoom ⊢
    all_goals omega
  refine (selectorGoodCatalogVisitor_meets L.visitor (by omega) hCtx hSpace hSmall (by omega)
    (by omega) hArgs hContext hNative).mono le_rfl ?_
  intro ret out hPost
  refine ⟨?_,hPost.2⟩
  rw [hPost.1,selectorGoodLocatorTag,dif_pos hj]
  simp [s,Nat.cast_add]

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogConcreteRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

structure SelectorGoodCatalogScanLinks (P : Program) (entry : ℕ) where
  (visit init loop emit step pivot suffix sink test : ℕ)
  collectCode : P[entry]? = some (selectorBuildGoodCatalogBody visit)
  visitCode : P[visit]? = some (selectorInitVisitSubsetsBody init loop)
  initCode : P[init]? = some selectorSubsetSuffixBody
  loopCode : P[loop]? = some (selectorVisitSubsetsBody emit step)
  emitCode : P[emit]? = some (selectorEmitMaskVisitBody test sink)
  stepCode : P[step]? = some (selectorSubsetStepBody pivot suffix)
  pivotCode : P[pivot]? = some selectorSubsetPivotBody
  suffixCode : P[suffix]? = some selectorSubsetSuffixBody
  sinkCode : P[sink]? = some selectorAppendMaskTagBody
  tester : SelectorGoodCatalogTestLinks P test

def selectorGoodCatalogConcreteTime (m k : ℕ) :=
  16*m+(m+k).choose m*(selectorGoodCatalogVisitorTime m k+60*m+215)+100

set_option maxHeartbeats 1700000 in
/-- Starting from the loaded locator matrices, this native controller
enumerates each candidate, tests both restrictions, emits the positive
physical tags in visitor order, and returns the exact number of good sets.
The coordinate buffer, catalog, cursor, and test scratch are consecutive. -/
theorem selectorGoodCatalogConcrete_meets
    {lim : Limits} {P : Program} {d entry m k srcLeft srcRight sites powers ctx : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k) (L : SelectorGoodCatalogScanLinks P entry)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ sites) (hRight : srcRight+k*(m+k) ≤ sites)
    (hPowers : powers+(m+k) ≤ sites) (hCtx : ctx+18 ≤ sites)
    (hRoom : sites+m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hA : ∀ i q, μ (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ))
    (hB : ∀ i q, μ (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let capacity := n.choose m
    let dst := sites+m
    let cursor := dst+capacity
    let fr := cursor+1
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Seg μ ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] →
    μ (ctx+16) = (cursor : ℤ) → μ (ctx+17) = (dst : ℤ) →
    Meets lim P entry d [m,n,sites,ctx,cursor] μ (selectorGoodCatalogConcreteTime m k)
      (fun ret out =>
        ret = (((Finset.univ.filter (fun s : WalshBandBlock m k => binaryLocatorGood M s)).card : ℕ) : ℤ) ∧
        SelectorTagStream cursor dst (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) capacity) out ∧
        ∀ z < sites, out z = μ z) := by
  intro n capacity dst cursor fr omitted work scratch hCtxSeg hCurField hDstField
  let tag := selectorGoodLocatorTag M
  let tags := selectorGoodCatalogPrefix tag capacity
  let seed := Function.update μ cursor 0
  let span := selectorGoodCandidateScratch n
  have hRoom' : fr+span ≤ lim.space := hRoom
  have hSpan : n ≤ span := by unfold span selectorGoodCandidateScratch; omega
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hCur : cursor < lim.space := by dsimp [fr] at hRoom'; omega
  have hDst : dst+capacity ≤ lim.space := hCur.le
  have hCtxRoom : ctx+18 ≤ lim.space := by dsimp [dst,cursor,fr] at hRoom'; omega
  have hSeedKeep (z : ℕ) (hz : z < sites) : seed z = μ z :=
    Function.update_of_ne (by dsimp [cursor,dst]; omega) ..
  have hTagsLen : tags.length ≤ capacity := by
    rw [selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range capacity)
  have hScan := selectorVisitGoodCatalog_meets (d := d+1) (μ := seed) (n := n) (k := m)
    (pTest := L.test) (ptr := sites) (ctx := ctx) (cursor := cursor) (dst := dst)
    (scratch := fr) (span := span) (T := selectorGoodCatalogVisitorTime m k) tag
    (Nat.le_add_right m k)
    L.visitCode L.initCode L.loopCode L.stepCode L.pivotCode L.suffixCode L.emitCode L.sinkCode
    (by dsimp [dst,cursor,fr] at hRoom'; omega) hN hCtxRoom hCur hDst hSpace hSmall (by omega)
    (Or.inr le_rfl) (Or.inr (by dsimp [cursor,dst]; omega)) (Or.inr le_rfl)
    (Or.inl le_rfl) (Or.inl (by dsimp [fr,cursor]; omega))
    (Or.inl (by dsimp [fr,cursor,dst]; omega)) (Or.inl hCtx)
    (Or.inl (by dsimp [fr,cursor,dst]; omega)) (Or.inl (by dsimp [cursor,dst]; omega))
    (Or.inl (by dsimp [dst]; omega))
    (Function.update_self ..) ((hSeedKeep _ (by omega)).trans hCurField)
    ((hSeedKeep _ (by omega)).trans hDstField) ?_ ?_
  · have hArgs v (hv : v ∈ ([m,n,sites,ctx] : List ℤ)) : |v| ≤ lim.word := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      all_goals rw [abs_of_nonneg (by positivity)]
      all_goals dsimp [dst,cursor,fr] at hRoom'
      all_goals omega
    refine (selectorBuildGoodCatalog_meets (tags := tags) L.collectCode (by omega)
      hCur hSpace hArgs (by omega) hScan).mono ?_ ?_
    · unfold selectorGoodCatalogConcreteTime
      rfl
    · intro _ out hPost
      refine ⟨?_,hPost.2.1,?_⟩
      · rw [hPost.1]
        exact congrArg (fun a : ℕ => (a : ℤ)) (selectorGoodLocatorCatalog_card M)
      · intro z hz
        exact (hPost.2.2 z (Or.inl hz) (Or.inl (by dsimp [fr,cursor,dst]; omega))
          (by dsimp [cursor,dst]; omega) (Or.inl (by dsimp [dst]; omega))).trans (hSeedKeep z hz)
  · intro j hj
    let s := selectorGoodLocatorRank m k ⟨j,hj⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^n :=
      (walshWordIndex n (fun i => decide (i ∈ s.val))).isLt
    have hTag := (Nat.cast_le.mpr hBound).trans hWord
    unfold tag selectorGoodLocatorTag
    rw [dif_pos hj]
    change |if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0| ≤ lim.word
    cases hGood : binaryLocatorGood M s
    · simp [hGood]
      omega
    · simp only [hGood,ite_true]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hTag
  · intro j hj mem hKeep hCoordinates
    have hPrefix (z : ℕ) (hz : z < sites) : mem z = μ z :=
      (hKeep z (Or.inl hz) (Or.inl (by dsimp [fr,cursor,dst]; omega))
        (by dsimp [cursor,dst]; omega) (Or.inl (by dsimp [dst]; omega))).trans (hSeedKeep z hz)
    have hContext : Seg mem ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] := by
      apply hCtxSeg.congr
      intro i hi
      exact hPrefix _ (by change i < 8 at hi; omega)
    have hSrcIndex (rows src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ sites) :
        src+i.val*n+q.val < sites := by
      have hI := Nat.mul_le_mul_right n i.isLt
      rw [Nat.succ_mul] at hI
      have hQ := q.isLt
      omega
    have hA' (i : Fin m) (q : Fin n) : mem (srcLeft+i.val*n+q.val) = ((M.1 i q).val : ℤ) :=
      (hPrefix _ (hSrcIndex _ _ i q hLeft)).trans (hA i q)
    have hB' (i : Fin k) (q : Fin n) : mem (srcRight+i.val*n+q.val) = ((M.2 i q).val : ℤ) :=
      (hPrefix _ (hSrcIndex _ _ i q hRight)).trans (hB i q)
    have hPow' (i : ℕ) (hi : i < n) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
      (hPrefix _ (by omega)).trans (hPow i hi)
    exact selectorGoodCatalogVisitor_rank_meets M L.tester hj (by omega) hSpace (by omega) hWord
      (hLeft.trans (by dsimp [fr,cursor,dst]; omega)) (hRight.trans (by dsimp [fr,cursor,dst]; omega))
      (by dsimp [fr,cursor,dst]; omega) (hPowers.trans (by dsimp [fr,cursor,dst]; omega))
      hRoom' (by omega) hA' hB' hCoordinates hPow' hContext

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogOrdering` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open APSP.PriceCertificate

noncomputable def selectorGoodLocatorFamily {m k : ℕ} (M : BinaryLocatorMatrixPair m k) :
    Finset (WalshBandBlock m k) :=
  Finset.univ.filter (fun s => binaryLocatorGood M s)

private def selectorGoodPositiveKey (m k : ℕ) : WalshBandBlock m k ↪ ℤ :=
  ⟨fun s => (selectorPhysicalGoodMask s : ℤ)+1,
    fun a b h => selectorPhysicalGoodMask.injective (by exact_mod_cast add_right_cancel h)⟩

theorem selectorGoodCatalog_mem {m k : ℕ} (M : BinaryLocatorMatrixPair m k) (tag : ℤ) :
    tag ∈ selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m) ↔
      ∃ s ∈ selectorGoodLocatorFamily M, tag = (selectorPhysicalGoodMask s : ℤ)+1 := by
  rw [selectorGoodCatalogPrefix,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hPositive⟩
    have hLt := List.mem_range.mp hj
    let s := selectorGoodLocatorRank m k ⟨j,hLt⟩
    have hGood := (selectorGoodLocatorTag_positive M hLt).mp (of_decide_eq_true hPositive)
    refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hGood⟩,?_⟩
    unfold selectorGoodLocatorTag
    rw [dif_pos hLt]
    change (if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0) = _
    rw [show binaryLocatorGood M s = true from hGood]
    rfl
  · rintro ⟨s,hs,rfl⟩
    let i := (selectorGoodLocatorRank m k).symm s
    have hEq := (selectorGoodLocatorRank m k).apply_symm_apply s
    have hGood := (Finset.mem_filter.mp hs).2
    have hTag : selectorGoodLocatorTag M i.val = (selectorPhysicalGoodMask s : ℤ)+1 := by
      unfold selectorGoodLocatorTag
      rw [dif_pos i.isLt]
      change (if binaryLocatorGood M ((selectorGoodLocatorRank m k) i) then
        (selectorPhysicalGoodMask ((selectorGoodLocatorRank m k) i) : ℤ)+1 else 0) = _
      change selectorGoodLocatorRank m k i = s at hEq
      rw [hEq,hGood]
      rfl
    exact ⟨⟨i.val,List.mem_range.mpr i.isLt,hTag⟩,by exact decide_eq_true (by positivity)⟩

theorem selectorGoodCatalog_toFinset {m k : ℕ} (M : BinaryLocatorMatrixPair m k) :
    (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)).toFinset =
      (selectorGoodLocatorFamily M).map (selectorGoodPositiveKey m k) := by
  ext tag
  rw [List.mem_toFinset,selectorGoodCatalog_mem,Finset.mem_map]
  exact ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,h.symm⟩,fun ⟨s,hs,h⟩ => ⟨s,hs,h.symm⟩⟩

theorem selectorGoodCatalog_nodup {m k : ℕ} (M : BinaryLocatorMatrixPair m k) :
    (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)).Nodup := by
  change ((↑(selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m))) : Multiset ℤ).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)).toFinset.card =
    (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)).length
  rw [selectorGoodCatalog_toFinset,Finset.card_map,selectorGoodLocatorCatalog_card]
  rfl

/-- A checked stable or unstable sort of the emitted tags authenticates
the physical good-mask order. The positive tag convention is decoded
by subtracting one after the sort. -/
theorem selectorGoodCatalog_sortedMasks {m k : ℕ} (M : BinaryLocatorMatrixPair m k)
    {tags : List ℤ}
    (hPerm : tags.Perm (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)))
    (hSorted : tags.Pairwise (· ≤ ·)) :
    tags.map (fun z => z.toNat-1) = ((selectorGoodLocatorFamily M).map selectorPhysicalGoodMask).sort := by
  let masks := (selectorGoodLocatorFamily M).map selectorPhysicalGoodMask
  let decode (z : ℤ) := z.toNat-1
  have hDecode (z : ℤ) (hz : z ∈ tags) :
      ∃ s ∈ selectorGoodLocatorFamily M, z = (selectorPhysicalGoodMask s : ℤ)+1 :=
    (selectorGoodCatalog_mem M z).mp (hPerm.mem_iff.mp hz)
  have hValue (s : WalshBandBlock m k) : decode ((selectorPhysicalGoodMask s : ℤ)+1) = selectorPhysicalGoodMask s := by
    simp [decode]
  have hNodup : (tags.map decode).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · intro a ha b hb hab
      obtain ⟨s,hs,rfl⟩ := hDecode a ha
      obtain ⟨t,ht,rfl⟩ := hDecode b hb
      simpa only [hValue] using congrArg (fun x : ℕ => (x : ℤ)+1)
        (show selectorPhysicalGoodMask s = selectorPhysicalGoodMask t by simpa only [hValue] using hab)
    · rw [hPerm.nodup_iff]
      exact selectorGoodCatalog_nodup M
  have hListPerm : (tags.map decode).Perm masks.sort := by
    apply (List.perm_ext_iff_of_nodup hNodup (Finset.sort_nodup _ (· ≤ ·))).mpr
    intro a
    rw [List.mem_map,Finset.mem_sort,Finset.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨s,hs,rfl⟩ := hDecode z hz
      exact ⟨s,hs,(hValue s).symm⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨_,hPerm.mem_iff.mpr ((selectorGoodCatalog_mem M _).mpr ⟨s,hs,rfl⟩),hValue s⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (hSorted.map decode (fun a b h => by dsimp [decode]; omega))
    (Finset.pairwise_sort masks (· ≤ ·)) hListPerm

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogRadixRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Initialize the identity permutation, then use one stable binary pass
per digit. Each pass has just three counter cells. -/
def selectorGoodCatalogRadixBody (pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (v 2) (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) ;;
  .set 0 (k 0)

def selectorGoodCatalogRadixTime (count bits : ℕ) : ℕ :=
  24*count+bits*(84*count+220)+60

set_option maxHeartbeats 2400000 in
theorem selectorGoodCatalogRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy count digits bits cnt perm : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → Fin bits → Bool)
    (he : P[entry]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : digits+count*bits ≤ perm) (hCnt : perm+2*count ≤ cnt)
    (hRoom : cnt+3 ≤ lim.space)
    (hData : ∀ i < count, ∀ j : Fin bits,
      μ (digits+i*bits+j.val) = if word i j then 1 else 0) :
    Meets lim P entry d [count,digits,bits,cnt,0,perm] μ (selectorGoodCatalogRadixTime count bits)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range count) ∧ SegN out perm π ∧
        (π.map (fun i => (walshWordIndex bits (word i)).val)).Pairwise (· ≤ ·) ∧
        ∀ z < perm, out z = μ z) := by
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range count) ∧ SegN mem perm π ∧
    (π.map (fun i => walshFrequencyPrefix (word i) j)).Pairwise (· ≤ ·) ∧
    ∀ z < perm, mem z = μ z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hDigitsW : (digits : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodCatalogRadixBody selectorGoodCatalogRadixTime
  let input : List ℤ := [count,digits,bits,cnt,0,perm,count]
  refine Ends.pieceThen (T₁ := 24*count+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f count)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) count 16 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_ (by light_time)
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm) (f := f) (j := j))
      (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time
  · rintro ⟨_,initMem⟩ ⟨rfl,hInit⟩
    change initMem = wrote μ perm f count at hInit
    refine Ends.pieceThen (T₁ := bits*(84*count+220)+25)
      (Ends.forScratch (Q := fun σ => inv bits σ.mem) [7] inv bits (84*count+205) ?_ ?_ ?_ ?_ ?_ ?_ hBits ?_) ?_ (by light_time)
    · refine ⟨List.range count,List.Perm.refl _,?_,?_,?_⟩
      · intro j hj
        have hj' : j < count := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · simp [walshFrequencyPrefix]
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep⟩ := hInv
      let kd (i : ℕ) : ℕ := if word i ⟨j,hj⟩ then 1 else 0
      let args : RadixPass.Args := ⟨count,perm,digits,bits,j,2,cnt,cnt+3-perm⟩
      have hLen : π.length = count := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < count := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < count) : digits+i*bits+j < perm := by
        have hs := Nat.mul_le_mul_right bits hi
        rw [Nat.succ_mul] at hs
        omega
      have hKey (i : ℕ) (hi : i < count) : mem (digits+i*bits+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi ⟨j,hj⟩]
        cases h : word i ⟨j,hj⟩ <;> simp [kd,h]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKey,fun i _ => by cases h : word i ⟨j,hj⟩ <;> simp [args,kd,h],
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := k 2) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz)⟩
      have hPair := hStable.sorted (fun i _ => walshFrequencyPrefix_lt (word i) j) hSorted
      have hNext (i : ℕ) : walshFrequencyPrefix (word i) (j+1) =
          kd i * 2^j + walshFrequencyPrefix (word i) j := by
        rw [walshFrequencyPrefix,Finset.sum_range_succ,← walshFrequencyPrefix,dif_pos hj]
        cases h : word i ⟨j,hj⟩ <;> simp [kd,h,Nat.add_comm]
      simpa only [hNext] using hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,by simpa only [walshFrequencyPrefix_full] using hSorted,hKeep⟩
        (by light_side [input]) (by light_time)


/-- Decode every positive tag, after removing its one-word bias, into
the physical low-digit-first binary keys for the radix passes. -/
def selectorGoodCatalogDigitsBody (pBits : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pBits [M (v 1 +' v 5) -' k 1,v 4,v 2 +' v 5 *' v 3,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodCatalogDigitsTime (count bits : ℕ) :=
  count*(walshPackedSelectorBitsTime bits+50)+25

set_option maxHeartbeats 1700000 in
theorem selectorGoodCatalogDigits_meets
    {lim : Limits} {P : Program} {d entry pBits count tags digits bits powers : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → Fin bits → Bool)
    (he : P[entry]? = some (selectorGoodCatalogDigitsBody pBits))
    (hb : P[pBits]? = some walshPackedSelectorBitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hTags : tags+count ≤ lim.space) (hDigits : digits+count*bits ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space)
    (hTagSep : Apart digits (count*bits) tags count)
    (hPowerSep : Apart digits (count*bits) powers bits)
    (hRead : ∀ i < count, μ (tags+i) = ((walshWordIndex bits (word i)).val : ℤ)+1)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [count,tags,digits,bits,powers] μ (selectorGoodCatalogDigitsTime count bits)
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
  unfold selectorGoodCatalogDigitsBody selectorGoodCatalogDigitsTime
  refine Ends.next (count*(walshPackedSelectorBitsTime bits+50)+15)
    (Ends.forScratch [6] inv count (walshPackedSelectorBitsTime bits+40)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hInv
    have hOff : i*bits+bits ≤ count*bits := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hProd : ((i*bits : ℕ) : ℤ) ≤ lim.word := by omega
    have hAddress : ((tags : ℤ)+i).toNat = tags+i := by omega
    have hValue : mem (tags+i) = ((walshWordIndex bits (word i)).val : ℤ)+1 :=
      (hInv.2 _ (by unfold Apart Outside at *; omega)).trans (hRead i hi)
    have hValueW : ((walshWordIndex bits (word i)).val : ℤ)+1 ≤ lim.word := by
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

end APSPResearch

end

/-! ### merged from `SelectorGoodCatalogSortedRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Decode the compact positive tags, sort their ranks, and gather the
unbiased physical mask keys. ABI [count,tags,bits,powers,workspace]. -/
def selectorGoodCatalogSortedBody (pDigits pRadix pGather : ℕ) : Stmt :=
  .set 5 (v 4 +' v 0 *' v 2) ;;
  .set 6 (v 5 +' k 2 *' v 0) ;;
  .set 7 (v 6 +' k 3) ;;
  .call pDigits [v 0,v 1,v 4,v 2,v 3] 8 ;;
  .call pRadix [v 0,v 4,v 2,v 6,k 0,v 5] 8 ;;
  .call pGather [v 0,v 5,v 1,v 7] 8 ;;
  .set 0 (v 0)

def selectorGoodCatalogSortedTime (count bits : ℕ) : ℕ :=
  selectorGoodCatalogDigitsTime count bits+selectorGoodCatalogRadixTime count bits+
    selectorSparseTagGatherTime count+155

def selectorGoodCatalogSortSpace (count bits : ℕ) := count*bits+3*count+3

set_option maxHeartbeats 3000000 in
theorem selectorGoodCatalogSorted_meets
    {lim : Limits} {P : Program} {d entry pDigits pBits pRadix pCount pCopy pGather m k tags powers start : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k)
    (he : P[entry]? = some (selectorGoodCatalogSortedBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCountCode : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorSparseTagGatherBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word) :
    let bits := m+k
    let emitted := selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (bits.choose m)
    let count := emitted.length
    let sorted := ((selectorGoodLocatorFamily M).map selectorPhysicalGoodMask).sort
    let dst := start+count*bits+2*count+3
    (∀ i (hi : i < count), μ (tags+i) = emitted[i]) →
    (∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ)) →
    tags+count ≤ start → powers+bits ≤ start →
    start+selectorGoodCatalogSortSpace count bits ≤ lim.space →
    Meets lim P entry d [count,tags,bits,powers,start] μ (selectorGoodCatalogSortedTime count bits)
      (fun ret out => ret = (count : ℤ) ∧ (∀ i (hi : i < sorted.length), out (dst+i) = (sorted[i] : ℤ)) ∧
        ∀ z < start, out z = μ z) := by
  intro bits emitted count sorted dst hTags hPow hTagsEnd hPowEnd hRoom
  let perm := start+count*bits
  let cnt := perm+2*count
  let tag (i : ℕ) : ℤ := emitted.getD i 0
  have hDomain (i : ℕ) (hi : i < count) :
      ∃ s ∈ selectorGoodLocatorFamily M, tag i = (selectorPhysicalGoodMask s : ℤ)+1 := by
    apply (selectorGoodCatalog_mem M _).mp
    change tag i ∈ emitted
    simp only [tag,List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hPositive (i : ℕ) (hi : i < count) : 0 < tag i := by
    obtain ⟨s,_,hs⟩ := hDomain i hi
    rw [hs]
    positivity
  have hBound (i : ℕ) (hi : i < count) : (tag i).toNat-1 < 2^bits := by
    obtain ⟨s,_,hs⟩ := hDomain i hi
    have hMask : selectorPhysicalGoodMask s < 2^bits :=
      (walshWordIndex bits (fun i => decide (i ∈ s.val))).isLt
    simpa [hs] using hMask
  let word (i : ℕ) : Fin bits → Bool :=
    if hi : i < count then (walshWordIndex bits).symm ⟨(tag i).toNat-1,hBound i hi⟩ else fun _ => false
  have hKey (i : ℕ) (hi : i < count) : (walshWordIndex bits (word i)).val = (tag i).toNat-1 := by
    simp [word,hi]
  have hValue (i : ℕ) (hi : i < count) : ((walshWordIndex bits (word i)).val : ℤ)+1 = tag i := by
    rw [hKey i hi]
    have hPos := hPositive i hi
    rw [Nat.cast_sub (by omega : 1 ≤ (tag i).toNat),Int.toNat_of_nonneg hPos.le]
    omega
  have hEnd : dst+count ≤ lim.space := by
    dsimp [dst,selectorGoodCatalogSortSpace] at *
    omega
  have hD (i : ℕ) (hi : i < count) : μ (tags+i) = ((walshWordIndex bits (word i)).val : ℤ)+1 := by
    simp only [hValue i hi,tag,List.getD_eq_getElem _ _ hi]
    exact hTags i hi
  have hw (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := by omega
  have hCountW := hw count (by omega)
  have hTagsW := hw tags (by omega)
  have hBitsW := hw bits (by omega)
  have hPowW := hw powers (by omega)
  have hStartW := hw start (by dsimp [dst] at hEnd; omega)
  have hPermW := hw perm (by dsimp [perm,dst] at *; omega)
  have hCntW := hw cnt (by dsimp [cnt,perm,dst] at *; omega)
  have hDstW := hw dst (by omega)
  have hProd := hw (count*bits) (by dsimp [dst] at hEnd; omega)
  have hTwice := hw (2*count) (by dsimp [dst] at hEnd; omega)
  have hTwiceZ : (2 : ℤ)*count ≤ lim.word := by exact_mod_cast hTwice
  have hDigits := selectorGoodCatalogDigits_meets (d := d+1) (digits := start) word
    hDigitsCode hBitsCode (by omega) hSpace (by omega) hWord (hTagsEnd.trans (by dsimp [dst] at hEnd; omega))
    (by dsimp [dst] at hEnd; omega) (hPowEnd.trans (by dsimp [dst] at hEnd; omega))
    (Or.inr hTagsEnd) (Or.inr hPowEnd) hD hPow
  apply Meets.of_body he
  unfold selectorGoodCatalogSortedBody selectorGoodCatalogSortedTime
  light_set (perm : ℤ) using perm,Nat.cast_add,Nat.cast_mul
  light_set (cnt : ℤ) using cnt,Nat.cast_add,Nat.cast_mul
  light_set (dst : ℤ) using dst,cnt,perm,Nat.cast_add,Nat.cast_mul
  refine Ends.callToThen hDigits ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨_,hBitsReady,hBitsFrame⟩
  have hSort := selectorGoodCatalogRadix_meets (d := d+1) (μ := mid) (perm := perm) (cnt := cnt)
    word hRadixCode hCountCode hCopy (by omega) hSpace (by omega) hBitsW le_rfl le_rfl (by
      dsimp [cnt,perm,dst] at *; omega) hBitsReady
  refine Ends.callToThen hSort ?_ (by light_side) (by omega) (by light_time)
  rintro _ after ⟨_,π,hPerm,hSeg,hSorted,hFrame⟩
  let item (i : ℕ) := π.getD i 0
  let value (i : ℕ) := (tag i).toNat
  have hLen := hPerm.length_eq.trans (List.length_range (n := count))
  have hIdx (i : ℕ) (hi : i ∈ π) : i < count := List.mem_range.mp (hPerm.mem_iff.mp hi)
  have hPerm' : (π.map tag).Perm emitted := by
    have hIdentity : (List.range count).map tag = emitted := by
      apply List.ext_getElem (by simp [count])
      intro i h1 h2
      simp only [List.getElem_map,List.getElem_range,tag,List.getD_eq_getElem _ _ h2]
    exact hIdentity ▸ hPerm.map tag
  have hOrder : (π.map tag).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map] at hSorted ⊢
    apply hSorted.imp_of_mem
    intro i j hi hj h
    have hi' := hIdx i hi
    have hj' := hIdx j hj
    rw [hKey i hi',hKey j hj'] at h
    have hP1 := Int.toNat_of_nonneg (hPositive i hi').le
    have hP2 := Int.toNat_of_nonneg (hPositive j hj').le
    have hP3 := hPositive i hi'
    have hP4 := hPositive j hj'
    omega
  have hEq : (π.map tag).map (fun z => z.toNat-1) = sorted :=
    selectorGoodCatalog_sortedMasks M hPerm' hOrder
  have hAfter (z : ℕ) (hz : z < start) : after z = μ z :=
    (hFrame z (by dsimp [perm]; omega)).trans (hBitsFrame z (Or.inl hz))
  have hOrderRead (i : ℕ) (hi : i < count) :
      after (perm+i) = (item i : ℤ) ∧ item i < count := by
    have hi' : i < π.length := by omega
    exact ⟨hSeg.read hi',
      by simp only [item,List.getD_eq_getElem _ _ hi']; exact hIdx _ (List.getElem_mem hi')⟩
  have hTagsRead (i : ℕ) (hi : i < count) :
      after (tags+i) = (value i : ℤ) ∧ 0 < value i ∧ value i ≤ 2^bits := by
    have hp' := hPositive i hi
    have hb' := hBound i hi
    have hTag := hTags i hi
    rw [← List.getD_eq_getElem _ 0 hi] at hTag
    refine ⟨(hAfter _ (by omega)).trans (hTag.trans (Int.toNat_of_nonneg hp'.le).symm),?_,?_⟩
    · change 0 < (tag i).toNat
      omega
    · dsimp [value]
      omega
  have hGatherRun := selectorSparseTagGather_meets (d := d+1) (dst := dst) (groups := 2^bits)
    item value hGather hOrderRead hTagsRead (by dsimp [perm,dst] at *; omega)
    (hTagsEnd.trans (by dsimp [dst] at hEnd; omega)) hEnd hWord
    (Or.inr (by dsimp [perm,dst]; omega)) (Or.inr (by dsimp [dst]; omega)) hSpace (by omega)
  refine Ends.callToThen hGatherRun ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hOut,hOutFrame⟩
  refine Ends.setTo (count : ℤ) ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    have hSortedLen : sorted.length = count := by
      rw [← hEq,List.length_map,List.length_map,hLen]
    have hii : i < count := by omega
    have hiπ : i < π.length := by omega
    have hVal := hOut i hii
    simp only [item,List.getD_eq_getElem _ _ hiπ] at hVal
    have hCell := congrArg (fun l : List ℕ => l.getD i 0) hEq
    rw [List.getD_eq_getElem _ _ (by simpa using hiπ),List.getD_eq_getElem _ _ hi] at hCell
    rw [List.getElem_map,List.getElem_map] at hCell
    exact hVal.trans (congrArg (fun u : ℕ => (u : ℤ)) hCell)
  · intro z hz
    exact (hOutFrame z (Or.inl (by dsimp [dst]; omega))).trans (hAfter z hz)


/-- The bit sort and gather are linear in the number of tags per bit
pass, with a constant bucket alphabet. -/
theorem selectorGoodCatalogSortedTime_le (count bits : ℕ) :
    selectorGoodCatalogSortedTime count bits ≤ 450*(count+1)*(bits+1) := by
  unfold selectorGoodCatalogSortedTime selectorGoodCatalogDigitsTime selectorGoodCatalogRadixTime
    selectorSparseTagGatherTime walshPackedSelectorBitsTime
  nlinarith [Nat.zero_le (count*bits)]

/-- The final emitted count is passed directly to the sorter. -/
def selectorGoodCatalogCollectSortedBody (pCollect pSort : ℕ) : Stmt :=
  .call pCollect [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pSort [v 8,v 5,v 1,v 6,v 7] 0

set_option maxHeartbeats 1600000 in
theorem selectorGoodCatalogCollectSorted_meets
    {lim : Limits} {P : Program} {d entry pCollect pSort pDigits pBits pRadix pCount pCopy pGather
      m k sites ctx cursor tags powers start : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k)
    (he : P[entry]? = some (selectorGoodCatalogCollectSortedBody pCollect pSort))
    (hs : P[pSort]? = some (selectorGoodCatalogSortedBody pDigits pRadix pGather))
    (hDigitsCode : P[pDigits]? = some (selectorGoodCatalogDigitsBody pBits))
    (hBitsCode : P[pBits]? = some walshPackedSelectorBitsBody)
    (hRadixCode : P[pRadix]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hCountCode : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hGather : P[pGather]? = some selectorSparseTagGatherBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hArgs : ∀ z ∈ ([m,((m+k : ℕ) : ℤ),sites,ctx,cursor,tags,powers,start] : List ℤ),
      |z| ≤ lim.word) :
    let bits := m+k
    let emitted := selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (bits.choose m)
    let count := emitted.length
    let sorted := ((selectorGoodLocatorFamily M).map selectorPhysicalGoodMask).sort
    let dst := start+count*bits+2*count+3
    (∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ)) →
    tags+count ≤ start → powers+bits ≤ sites → powers+bits ≤ start →
    start+selectorGoodCatalogSortSpace count bits ≤ lim.space →
    Meets lim P pCollect (d+1) [m,bits,sites,ctx,cursor] μ (selectorGoodCatalogConcreteTime m k)
      (fun ret out => ret = (count : ℤ) ∧ SelectorTagStream cursor tags emitted out ∧
        ∀ z < sites, out z = μ z) →
    Meets lim P entry d [m,bits,sites,ctx,cursor,tags,powers,start] μ
      (selectorGoodCatalogConcreteTime m k+selectorGoodCatalogSortedTime count bits+65)
      (fun ret out => ret = (count : ℤ) ∧ (∀ i (hi : i < sorted.length), out (dst+i) = (sorted[i] : ℤ))) := by
  intro bits emitted count sorted dst hPow hTags hBeforeSites hBeforeStart hRoom hCollect
  have fit (z : ℕ) (hz : (z : ℤ) ∈ ([m,((m+k : ℕ) : ℤ),sites,ctx,cursor,tags,powers,start] : List ℤ)) :
      (z : ℤ) ≤ lim.word := (abs_le.mp (hArgs _ hz)).2
  have hm := fit m (by simp)
  have hN := fit bits (by simp [bits])
  have hSite := fit sites (by simp)
  have hCtx := fit ctx (by simp)
  have hCur := fit cursor (by simp)
  have hTag := fit tags (by simp)
  have hPowW := fit powers (by simp)
  have hStart := fit start (by simp)
  have hLen : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodCatalogCollectSortedBody
  refine Ends.callToThen hCollect ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨rfl,hStream,hFrame⟩
  have hP (i : ℕ) (hi : i < bits) : mid (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hFrame _ (by omega)).trans (hPow i hi)
  have hRun := selectorGoodCatalogSorted_meets (d := d+1) M hs hDigitsCode hBitsCode hRadixCode
    hCountCode hCopy hGather (by omega) hSpace hSmall hWord hStream.2 hP hTags hBeforeStart hRoom
  change Meets lim P pSort (d+1) [count,tags,bits,powers,start] mid
    (selectorGoodCatalogSortedTime count bits)
    (fun ret out => ret = (count : ℤ) ∧ (∀ i (hi : i < sorted.length), out (dst+i) = (sorted[i] : ℤ)) ∧
      ∀ z < start, out z = mid z) at hRun
  exact Ends.callTo hRun (fun _ _ h => ⟨h.1,h.2.1⟩) (by light_side) (by omega) (by light_time)

end APSPResearch

end

-- ported by pkg/scripts/port.py

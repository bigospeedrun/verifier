import Submission.M32
import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M45
import Submission.M64
import Submission.M66
import Submission.M67
import Submission.M73
import Submission.M74

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorHighCappedZetaLinkSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem linkRegionSubApart {base width offset width' anchor len : ℕ}
    (h : Apart base width anchor len) (hWidth : offset+width' ≤ width) :
    Apart (base+offset) width' anchor len := by
  unfold Apart at *
  omega

private theorem linkRegionSubOutside {base width offset width' x : ℕ}
    (h : Outside base width x) (hWidth : offset+width' ≤ width) :
    Outside (base+offset) width' x := by
  unfold Outside at *
  omega

private theorem linkRegionOffsetOutside {base width anchor len i : ℕ}
    (h : Apart base width anchor len) (hi : i < len) :
    Outside base width (anchor+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- Build one contiguous native link region for the full capped zeta
schedule. There is no supplied per-coordinate runner or link data. -/
theorem selectorHighCappedZetaLinkSchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    ((5*count : ℕ) : ℤ) ≤ lim.word →
    (∀ x, scratch x → Outside links (5*count*n) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
       key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links) μ
      (selectorHighZetaLinkScheduleTime n count levels V bits) (fun ret out =>
        ret = 0 ∧
        (∀ k : Fin schedule.length, ∀ i : Fin count, ∀ j : Fin 5,
          out (links+5*count*k.val+(5*i.val+j.val)) =
            (highZetaRankAddress bases lookup schedule[k.val] (arena+count*k.val) zeroCell i j : ℤ)) ∧
        ∀ x, Outside links (5*count*n) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking bases fallback lookup schedule scratch hCountSmall hScratch hScratchOff
    hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hLength : schedule.length = n := by simp [schedule,Fin.sort_univ]
  change offsets+(blocks+1) ≤ fr at hOff
  change links+5*count*n ≤ fr at hRegionLinks
  change arena+count*n ≤ lim.space at hArena
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let addr (k : ℕ) (i : ℕ) (j : Fin 5) :=
    if hk : k < schedule.length then if hi : i < count then
      highZetaRankAddress bases lookup schedule[k] (arena+count*k) zeroCell ⟨i,hi⟩ j
    else zeroCell else zeroCell
  refine (selectorHighZetaLinkSchedule_meets addr scratch he (by omega)
    (hRegionLinks.trans hFrSpace) hArena hSpace hCountSmall (by omega) ?_ hScratch ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighZetaLinkScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
  · intro k hk mem hKeep
    have hK : k < schedule.length := by omega
    let coord := schedule[k]
    have hCoord : coord.val = n-1-k := selectorHighZetaLinkSchedule_coord hk
    have hMul := Nat.mul_le_mul_left (5*count) (show k+1 ≤ n by omega)
    rw [Nat.mul_succ] at hMul
    have hMulA := Nat.mul_le_mul_left count (show k+1 ≤ n by omega)
    rw [Nat.mul_succ] at hMulA
    have hAt (x) (h : Outside links (5*count*n) x) : Outside (links+5*count*k) (5*count) x :=
      linkRegionSubOutside h hMul
    have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkSearch hi) (hScratchSearch _ (by omega)
        (by unfold Outside; omega))).trans (hPowSearch i hi)
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      exact hKeep _ (linkRegionOffsetOutside hLinkPow hi)
        (hScratchPow _ (by omega) (Or.inl (by unfold Outside; omega))))
    have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkP2 hi)
        (hScratchPow _ (by omega) (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkP4 hi)
        (hScratchPow _ (by omega) (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
    have hOff' (i : Fin (blocks+1)) :
        mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
      have hi := i.isLt
      have hClean : ¬ scratch (offsets+i.val) := by
        intro hs'
        rcases hScratchOff _ hs' with hOut | hOver
        · unfold Outside at hOut
          omega
        · omega
      exact (hKeep _ (linkRegionOffsetOutside hLinkOffsets hi) hClean).trans (hOffsets i)
    have hRun := selectorHighCappedRankedLinkSweep_meets (src := arena+count*k) (dst := links+5*count*k) sites cap coord hSweep hRow hl hLookup hs
      hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
      hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits
      hKeys (by omega) hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits (linkRegionSubApart hDstKeys hMul) (linkRegionSubApart hDstRaw hMul) hOff
      (linkRegionSubApart hDstOff hMul) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff (by omega) hOff'
      (fun x h => hAt _ (hScratch _ h)) hScratchOff (hAt _ (hScratch _ (Or.inr (Or.inl rfl))))
      (linkRegionSubApart hLinkPow hMul) (linkRegionSubApart hLinkP2 hMul) (linkRegionSubApart hLinkP4 hMul)
      (linkRegionSubApart hLinkOffsets hMul) hScratchPow hScratchSearch hSearchFit
      (linkRegionSubApart hLinkSearch hMul) hKeyFit
    rw [← hCoord]
    refine hRun.mono le_rfl ?_
    rintro ret out ⟨hr,hLinksMem,hFrame⟩
    refine ⟨fun i hi j => ?_,hFrame⟩
    simpa only [addr,dif_pos hK,dif_pos hi] using hLinksMem ⟨i,hi⟩ j
  · rintro ret out ⟨hRet,hLinks',hKeep⟩
    refine ⟨hRet,fun k i j => ?_,hKeep⟩
    have hk : k.val < n := by have := k.isLt; omega
    simpa only [addr,dif_pos k.isLt,dif_pos i.isLt,Nat.add_assoc] using
      hLinks' k.val hk i.val i.isLt j

/-- Address coverage for the link region, including the empty-count
and empty-schedule cases. -/
theorem selectorHighZetaLinkCells_cover {count passes off : ℕ}
    (h : off < 5*count*passes) :
    ∃ (k : Fin passes) (i : Fin count) (j : Fin 5),
      off = 5*count*k.val+(5*i.val+j.val) := by
  have hCount : 0 < 5*count := by
    by_contra hz
    have h0 : 5*count = 0 := by omega
    simp [h0] at h
  let k : Fin passes := ⟨off/(5*count), (Nat.div_lt_iff_lt_mul hCount).2 (by
    simpa only [Nat.mul_comm passes (5*count)] using h)⟩
  have hWithin : off%(5*count) < 5*count := Nat.mod_lt _ hCount
  let i : Fin count := ⟨(off%(5*count))/5,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (5 : ℕ))).2 (by simpa [Nat.mul_comm] using hWithin)⟩
  let j : Fin 5 := ⟨(off%(5*count))%5,Nat.mod_lt _ (by decide)⟩
  refine ⟨k,i,j,?_⟩
  have h1 := Nat.mod_add_div off (5*count)
  have h2 := Nat.mod_add_div (off%(5*count)) 5
  dsimp only [k,i,j]
  omega

theorem selectorHighZetaLinkCells_initializedSpan {count passes base : ℕ} {ready : Set ℤ}
    (h : ∀ (k : Fin passes) (i : Fin count) (j : Fin 5),
      ((base+5*count*k.val+(5*i.val+j.val) : ℕ) : ℤ) ∈ ready) :
    oracleLightDenseSpan ready (base : ℤ) ((5*count*passes : ℕ) : ℤ) := by
  intro off hLo hHi
  have hoff : off.toNat < 5*count*passes := by omega
  obtain ⟨k,i,j,hEq⟩ := selectorHighZetaLinkCells_cover hoff
  have hCell : (base : ℤ)+off = ((base+5*count*k.val+(5*i.val+j.val) : ℕ) : ℤ) := by
    rw [Nat.add_assoc base,← hEq,Nat.cast_add,Int.toNat_of_nonneg hLo]
  rw [hCell]
  exact h k i j

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaLocateInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighZetaLookupStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorMaskLookupStepBody a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 3) (a.loc 2))
    (hLo : 0 ≤ a.loc 0) (hStride : 0 < a.loc 1) :
    OracleNativeInitializedExec lim P d selectorMaskLookupStepBody a b t ready ready ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 0 := by
  unfold selectorMaskLookupStepBody at h ⊢
  cases h with
  | iteTrue hs hc h2 =>
    have hc' : a.loc 0+a.loc 1 ≤ a.loc 2 := by simpa [Cond.Holds,Expr.val,Op.eval] using hc
    have hRead := hTable (a.loc 0+a.loc 1-1) (by omega) (by omega)
    have hTest : OracleNativeConditionReads a ready
        (M (v 3 +' (v 0 +' v 1 -' k 1)) <' v 4) := by
      simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    cases h2 with
    | iteTrue hx hy hSet =>
      cases hSet with | set hSafe =>
      exact ⟨.iteTrue hs hc (by trivial) (.iteTrue hx hy hTest (.set hSafe (by trivial))),
        rfl,by simp [Expr.val,Op.eval]; omega⟩
    | iteFalse hx hy hSkip =>
      cases hSkip
      exact ⟨.iteTrue hs hc (by trivial) (.iteFalse hx hy hTest .skip),rfl,hLo⟩
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc (by trivial) .skip,rfl,hLo⟩

private def highZetaLookupReadyStep (pStep : ℕ) : Stmt :=
  .call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5

private theorem oracleLightHighZetaLookupCall_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (highZetaLookupReadyStep pStep) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 2) (a.loc 1))
    (hPlace : a.loc 4+(a.loc 0-a.loc 6-1) ∈ ready)
    (hPositive : 0 < a.mem (a.loc 4+(a.loc 0-a.loc 6-1)).toNat)
    (hLo : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d (highZetaLookupReadyStep pStep) a b t ready ready ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 5 := by
  unfold highZetaLookupReadyStep at h ⊢
  cases h with | call hSafe he hDepth hRun =>
  rw [hs,Option.some.injEq] at he
  cases he
  obtain ⟨hTracked,hMem,hPos⟩ := oracleLightHighZetaLookupStep_initialized hRun
    (by simpa [frame,Expr.val] using hTable)
    (by simpa [frame,Expr.val] using hLo)
    (by simpa [frame,Expr.val,Op.eval] using hPositive)
  exact ⟨.call hSafe (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,hPlace]) hs hDepth hTracked,
    hMem,by simpa using hPos⟩

private def highZetaLookupReadyLoop (pStep : ℕ) : Stmt :=
  .while (v 6 <' v 0) (highZetaLookupReadyStep pStep ;; .set 6 (v 6 +' k 1))

private theorem oracleLightHighZetaLookupLoop_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {s : Stmt} {origin a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaLookupReadyLoop pStep)
    (hTable : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 1))
    (hPlaces : oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < origin.loc 0 → 0 < origin.mem (origin.loc 4+i).toNat)
    (hLoc : ∀ i ≠ 5, i ≠ 6 → a.loc i = origin.loc i)
    (hMem : a.mem = origin.mem)
    (hLo : 0 ≤ a.loc 5) (hStart : 0 ≤ a.loc 6) :
    OracleNativeInitializedExec lim P d s a b t ready ready ∧ b.mem = a.mem := by
  unfold highZetaLookupReadyLoop at hCode
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs' hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 6 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    have hI0 : 0 ≤ origin.loc 0-before.loc 6-1 := by omega
    have hI1 : origin.loc 0-before.loc 6-1 < origin.loc 0 := by omega
    obtain ⟨hStepTrack,hStepMem,hStepLo⟩ := oracleLightHighZetaLookupCall_initialized hs hStep
      (by simpa only [hLoc 2 (by decide) (by decide),hLoc 1 (by decide) (by decide)] using hTable)
      (by
        rw [hLoc 4 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact hPlaces _ hI0 hI1)
      (by
        rw [hMem,hLoc 4 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact hValues _ hI0 hI1) hLo
    have hStepLoc (i : ℕ) (hi : i ≠ 5) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaLookupReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 6 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨hTail,hTailMem⟩ := ih rfl
      (fun i h5 h6 => by simpa only [Function.update_of_ne h6,hStepLoc i h5] using hLoc i h5 h6)
      (hStepMem.trans hMem) (by simpa using hStepLo)
      (by simp [Expr.val,Op.eval,hI]; omega)
    exact ⟨.whileTrue hs' hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hTailMem.trans hStepMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Binary lifting uses the initialized offset and power spans, with
strictly positive loaded strides. It does not write to heap memory. -/
theorem oracleLightHighZetaLookup_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (selectorMaskLookupBody pStep) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 2) (a.loc 1))
    (hPlaces : oracleLightDenseSpan ready (a.loc 4) (a.loc 0))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < a.mem (a.loc 4+i).toNat)
    (hLo : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d (selectorMaskLookupBody pStep) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorMaskLookupBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨hLoopTrack,hLoopMem⟩ := oracleLightHighZetaLookupLoop_initialized hs hLoop rfl
    (origin := a) hTable hPlaces hValues
    (by intro i _ h6; simp only [Function.update_of_ne h6])
    rfl (by simpa using hLo) (by simp [Expr.val])
  exact ⟨.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hLoopMem⟩

/-- Exact search semantics supplies the cut bound for the final offset
read. The structural proof consumes no uninitialized lookup workspace. -/
theorem oracleLightHighZetaBlockLocate_initialized {lim : Limits} {P : Program}
    {d t pLookup pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (selectorHighZetaBlockLocateBody pLookup) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 3) (a.loc 2+1))
    (hPlaces : oracleLightDenseSpan ready (a.loc 4) (a.loc 1))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 1 → 0 < a.mem (a.loc 4+i).toNat)
    (hCut : ∀ state cost, Exec lim P (d+1) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 1,a.loc 2+1,a.loc 3,a.loc 0+1,a.loc 4],a.mem⟩ state cost →
      1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 2+1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaBlockLocateBody pLookup)
      a b t ready final ∧ a.loc 5 ∈ final := by
  unfold selectorHighZetaBlockLocateBody at h ⊢
  cases h with | seq hCall hTail =>
  cases hCall with | call hSafe hEntry hDepth hRun =>
  rw [hl,Option.some.injEq] at hEntry
  cases hEntry
  have ⟨hTrack,_⟩ := oracleLightHighZetaLookup_initialized (ready := ready) hs hRun
    (by simpa [frame,Expr.val,Op.eval] using hTable)
    (by simpa [frame,Expr.val] using hPlaces)
    (by simpa [frame,Expr.val] using hValues) (by simp [frame])
  have hBound := hCut _ _ (by simpa [Expr.val,Op.eval] using hRun)
  cases hTail with | seq hCode hTail =>
  cases hCode with | set hCodeSafe =>
  cases hTail with | seq hOffset hTail =>
  cases hOffset with | set hOffsetSafe =>
  cases hTail with | seq hStore hRet =>
  cases hStore with | store ha hv hAddr =>
  cases hRet with | set hRetSafe =>
  refine ⟨_,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hl hDepth hTrack)
    (.seq (.set hCodeSafe (by trivial)) (.seq (.set hOffsetSafe ?_)
      (.seq (.store ha hv hAddr (by trivial) (by trivial)) (.set hRetSafe (by trivial))))),?_⟩
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_self,
      Function.update_of_ne (by decide : 3 ≠ 6),true_and, and_true]
    apply hTable
    · omega
    · omega
  · simp [Expr.val,Function.update_of_ne]

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaDecodeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighOwnerCatalogDigit_initialized {lim : Limits} {P : Program}
    {d t pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighOwnerCatalogDigitBody pDiv) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 4) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighOwnerCatalogDigitBody pDiv)
      a b t ready final ∧ a.loc 6 ∈ final := by
  unfold selectorHighOwnerCatalogDigitBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | call hs he hDepth hRun =>
  rw [hd,Option.some.injEq] at he
  cases he
  obtain ⟨r₁,hTrack,_⟩ := selectorNatDivmod_initialized hm hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  cases hTail with | seq hSecond hRet =>
  cases hSecond with | call hs' he' hDepth' hRun' =>
  rw [hd,Option.some.injEq] at he'
  cases he'
  have hPow' : oracleLightDenseSpan r₁ (a.loc 4) (a.loc 5) :=
    fun i hi hj => hTrack.keeps (hPowers i hi hj)
  obtain ⟨final,hTrack',hOut⟩ := selectorNatDivmod_initialized hm hq hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPow')
  cases hRet with | set hSafe =>
  have hOut' : a.loc 6 ∈ final := by simpa [frame,Expr.val,Function.update_of_ne] using hOut
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hd hDepth hTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hd hDepth' hTrack')
      (.set hSafe ?_)),hOut'⟩
  simpa [OracleNativeExpressionReads,Expr.val,Function.update_of_ne] using hOut'

private def highOwnerCatalogReadyStep (pDigit : ℕ) : Stmt :=
  .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7 +' v 8] 9

private theorem oracleLightHighOwnerCatalogStep_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (highOwnerCatalogReadyStep pDigit) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 6))
    (hPlace : a.loc 2+a.loc 8 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d (highOwnerCatalogReadyStep pDigit)
      a b t ready final ∧ a.loc 7+a.loc 8 ∈ final := by
  unfold highOwnerCatalogReadyStep at h ⊢
  cases h with | call hs he hDepth hRun =>
  rw [hDigit,Option.some.injEq] at he
  cases he
  obtain ⟨final,hTrack,hOut⟩ := oracleLightHighOwnerCatalogDigit_initialized hd hm hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  refine ⟨final,.call hs ?_ hDigit hDepth hTrack,by simpa [frame,Expr.val,Op.eval] using hOut⟩
  simp [OracleNativeExpressionReads,Expr.val,Op.eval,hPlace]

private def highOwnerCatalogReadyLoop (pDigit : ℕ) : Stmt :=
  .while (v 8 <' v 0) (highOwnerCatalogReadyStep pDigit ;; .set 8 (v 8 +' k 1))

private theorem oracleLightHighOwnerCatalogLoop_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t) (hCode : s = highOwnerCatalogReadyLoop pDigit)
    (hPowers : oracleLightDenseSpan known (origin.loc 5) (origin.loc 6))
    (hPlaces : oracleLightDenseSpan known (origin.loc 2) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 8, i ≠ 9 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 8) (hPrefix : oracleLightDenseSpan ready (origin.loc 7) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 7) (origin.loc 0) := by
  unfold highOwnerCatalogReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 8 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    obtain ⟨live,hStepTrack,hWritten⟩ := oracleLightHighOwnerCatalogStep_initialized
      hDigit hd hm hq hStep
      (by
        rw [hLoc 5 (by decide) (by decide),hLoc 6 (by decide) (by decide)]
        exact fun i hi hEnd => hSubset (hPowers i hi hEnd))
      (by rw [hLoc 2 (by decide) (by decide)]; exact hSubset (hPlaces _ hStart hBound))
    have hWritten' : origin.loc 7+before.loc 8 ∈ live := by
      simpa only [hLoc 7 (by decide) (by decide)] using hWritten
    have hStepLoc (i : ℕ) (hi : i ≠ 9) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highOwnerCatalogReadyStep,Stmt.assigns] using hi)
    cases hInc with | set hIncSafe =>
    have hI := hStepLoc 8 (by decide)
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h8 h9 => by simpa only [Function.update_of_ne h8,hStepLoc i h9] using hLoc i h8 h9)
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 8
        · simpa only [heq] using hWritten'
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The catalog decoder initializes its complete digit tape from the
initialized place and binary power tables. -/
theorem oracleLightHighOwnerCatalogDecode_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighOwnerCatalogDecodeBody pDigit) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 6))
    (hPlaces : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighOwnerCatalogDecodeBody pDigit)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 7) (a.loc 0) := by
  unfold selectorHighOwnerCatalogDecodeBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighOwnerCatalogLoop_initialized hDigit hd hm hq hLoop rfl
    (origin := a) (known := ready) (ready := ready) hPowers hPlaces Set.Subset.rfl
    (by intro i h8 _; simp only [Function.update_of_ne h8])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaParentInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaParentReadyStep : Stmt :=
  .ite (M (v 1 +' v 5) =' k 1)
    (.store (v 3 +' v 5) (k 0))
    (.store (v 3 +' v 5) (M (v 2 +' v 4) +' k 1) ;;
     .set 4 (v 4 +' k 1))

private theorem oracleLightHighZetaParentStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaParentReadyStep a b t)
    (hMask : a.loc 1+a.loc 5 ∈ ready) (hLabel : a.loc 2+a.loc 4 ∈ ready) :
    OracleNativeInitializedExec lim P d highZetaParentReadyStep a b t ready
      (insert (a.loc 3+a.loc 5) ready) ∧
    a.loc 4 ≤ b.loc 4 ∧ b.loc 4 ≤ a.loc 4+1 := by
  unfold highZetaParentReadyStep at h ⊢
  cases h with
  | iteTrue hs hc hStore =>
    cases hStore with | store ha he hAddr =>
    exact ⟨.iteTrue hs hc (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
      Expr.val,Op.eval] using hMask) (.store ha he hAddr (by trivial) (by trivial)),le_rfl,by dsimp; omega⟩
  | iteFalse hs hc hNext =>
    cases hNext with | seq hStore hAdd =>
    cases hStore with | store ha he hAddr =>
    cases hAdd with | set hAddSafe =>
    refine ⟨.iteFalse hs hc (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
      Expr.val,Op.eval] using hMask)
      (.seq (.store ha he hAddr (by trivial) ?_) (.set hAddSafe (by trivial))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hLabel
    · simp [Expr.val,Op.eval]

private def highZetaParentReadyLoop : Stmt :=
  .while (v 5 <' v 0) (highZetaParentReadyStep ;; .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaParentLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaParentReadyLoop)
    (hMask : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hLabels : oracleLightDenseSpan known (origin.loc 2) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 4, i ≠ 5 → a.loc i = origin.loc i)
    (hCursor : 0 ≤ a.loc 4 ∧ a.loc 4 ≤ a.loc 5)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 3) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 3) (origin.loc 0) := by
  unfold highZetaParentReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hStep hInc =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    obtain ⟨hStepTrack,hCursor'⟩ := oracleLightHighZetaParentStep_initialized hStep
      (by rw [hLoc 1 (by decide) (by decide)]; exact hSubset (hMask _ (by omega) hBound))
      (by rw [hLoc 2 (by decide) (by decide)]; exact hSubset (hLabels _ (by omega) (by omega)))
    have hStepLoc (i : ℕ) (hi : i ≠ 4) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaParentReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 5 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h4 h5 => by simpa only [Function.update_of_ne h5,hStepLoc i h4] using hLoc i h4 h5)
      (by simp only [Function.update_of_ne (by decide : 4 ≠ 5),Function.update_self,Expr.val,Op.eval,hI]
          omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 5
        · rw [heq,← hLoc 3 (by decide) (by decide)]
          exact Set.mem_insert _ _
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The merge reads only initialized mask and label tapes. A label
cursor cannot advance past the ambient site cursor. -/
theorem oracleLightHighZetaParentDigits_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaParentDigitsBody a b t)
    (hMask : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hLabels : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaParentDigitsBody
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 3) (a.loc 0) := by
  unfold selectorHighZetaParentDigitsBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighZetaParentLoop_initialized hLoop rfl
    (origin := a) (known := ready) (ready := ready) hMask hLabels Set.Subset.rfl
    (by intro i h4 h5; simp only [Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.set hZero (by trivial)) (.seq (.seq (.set hIdx (by trivial)) hLoopTrack)
    (.set hRet (by trivial))),hSpan⟩

/-- Both positional decodes initialize the tapes needed by the merge.
The merged parent buffer is ready for the child and link readers. -/
theorem oracleLightHighZetaDecodeKey_initialized {lim : Limits} {P : Program}
    {d t pDecode pMerge pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (h : Exec lim P d (selectorHighZetaDecodeKeyBody pDecode pMerge) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 6) (a.loc 7))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaDecodeKeyBody pDecode pMerge)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) (a.loc 0) := by
  unfold selectorHighZetaDecodeKeyBody at h ⊢
  cases h with | seq hMask hTail =>
  cases hMask with | call hs hm' hDepth hRun =>
  rw [hDecode,Option.some.injEq] at hm'
  cases hm'
  obtain ⟨r₁,hMaskTrack,hMaskOut⟩ := oracleLightHighOwnerCatalogDecode_initialized
    hDigit hDiv hm hq hRun (by simpa [frame,Expr.val] using hPowers) (by simpa [frame,Expr.val] using hPlaces2)
  cases hTail with | seq hLabel hMergeRun =>
  cases hLabel with | call hs' he' hDepth' hRun' =>
  rw [hDecode,Option.some.injEq] at he'
  cases he'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 6) (a.loc 7) :=
    fun i hi hj => hMaskTrack.keeps (hPowers i hi hj)
  have hPlaces4' : oracleLightDenseSpan r₁ (a.loc 4) (a.loc 0) :=
    fun i hi hj => hMaskTrack.keeps (hPlaces4 i hi hj)
  obtain ⟨r₂,hLabelTrack,hLabelOut⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hm hq hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces4')
  cases hMergeRun with | call hSafe hEntry hMergeDepth hMergeExec =>
  rw [hMerge,Option.some.injEq] at hEntry
  cases hEntry
  have hMaskSpan : oracleLightDenseSpan r₂ (a.loc 8) (a.loc 0) := by
    intro i hi hj
    apply hLabelTrack.keeps
    exact hMaskOut i hi (by simpa [frame,Expr.val] using hj)
  have hLabelSpan : oracleLightDenseSpan r₂ (a.loc 9) (a.loc 0) := by
    simpa [frame,Expr.val,Function.update_of_ne] using hLabelOut
  obtain ⟨final,hMergeTrack,hOut⟩ := oracleLightHighZetaParentDigits_initialized hMergeExec
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMaskSpan)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabelSpan)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hDecode hDepth hMaskTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hDecode hDepth' hLabelTrack)
      (.call hSafe (by simp [OracleNativeExpressionReads]) hMerge hMergeDepth hMergeTrack)),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaLinksInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightZetaRankLookup_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaRankLookupBody a b t)
    (hOffset : a.loc 1+a.loc 2 ∈ ready) :
    OracleNativeInitializedExec lim P d selectorHighZetaRankLookupBody a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorHighZetaRankLookupBody at h ⊢
  cases h with | set hs =>
  exact ⟨.set hs (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hOffset),rfl⟩

private def highZetaLinkReadyBranch (pRank : ℕ) : Stmt :=
  .ite (v 4 =' k 1)
    (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),M (v 3 +' (k 2 *' v 7 +' k 1))] 8)
    (.set 8 (v 5))

private def highZetaLinkReadyStep (pRank : ℕ) : Stmt :=
  highZetaLinkReadyBranch pRank ;;
  .store (v 6 +' (v 7 +' k 1)) (v 8)

private theorem oracleLightZetaLinkStep_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (highZetaLinkReadyStep pRank) a b t)
    (hKey : a.loc 4 = 1 →
      a.loc 3+2*a.loc 7 ∈ ready ∧ a.loc 3+(2*a.loc 7+1) ∈ ready ∧
      a.loc 2+a.mem (a.loc 3+2*a.loc 7).toNat ∈ ready) :
    OracleNativeInitializedExec lim P d (highZetaLinkReadyStep pRank) a b t ready
      (insert (a.loc 6+(a.loc 7+1)) ready) ∧
    ∀ x ≠ (a.loc 6+(a.loc 7+1)).toNat, b.mem x = a.mem x := by
  unfold highZetaLinkReadyStep at h ⊢
  cases h with | @seq _ _ c _ _ _ tBranch _ hBranch hStore =>
  have hLoc (i : ℕ) (hi : i ≠ 8) : c.loc i = a.loc i :=
    hBranch.loc_eq_of_notMem_assigns (y := i) (by simpa [highZetaLinkReadyBranch,Stmt.assigns] using hi)
  have hBranch' : OracleNativeInitializedExec lim P d (highZetaLinkReadyBranch pRank) a c tBranch ready ready ∧ c.mem = a.mem := by
    unfold highZetaLinkReadyBranch at hBranch ⊢
    cases hBranch with
    | iteTrue hs hc hCall =>
      have hActive : a.loc 4 = 1 := hc
      obtain ⟨hMask,hLabel,hOffset⟩ := hKey hActive
      cases hCall with | call hSafe hEntry hDepth hRun =>
      rw [hr,Option.some.injEq] at hEntry
      cases hEntry
      have hColumn := oracleLightZetaRankLookup_initialized hRun
        (by simpa [frame,Expr.val,Op.eval] using hOffset)
      exact ⟨.iteTrue hs hc (by trivial) (.call hSafe (by
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hMask,hLabel]) hr hDepth hColumn.1),hColumn.2⟩
    | iteFalse hs hc hSet =>
      cases hSet with | set hSafe =>
      exact ⟨.iteFalse hs hc (by trivial) (.set hSafe (by trivial)),rfl⟩
  cases hStore with | store hAddr hValue hDest =>
  have hDst : (v 6 +' (v 7 +' k 1)).val c = a.loc 6+(a.loc 7+1) := by
    simp [Expr.val,Op.eval,hLoc 6 (by decide),hLoc 7 (by decide)]
  refine ⟨?_,?_⟩
  · rw [← hDst]
    exact .seq hBranch'.1 (.store hAddr hValue hDest (by trivial) (by trivial))
  · intro x hx
    dsimp only
    rw [hDst,Function.update_of_ne hx,hBranch'.2]

private def highZetaLinkReadyLoop (pRank : ℕ) : Stmt :=
  .while (v 7 <' k 4) (highZetaLinkReadyStep pRank ;; .set 7 (v 7 +' k 1))

private theorem oracleLightZetaLinkLoop_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaLinkReadyLoop pRank)
    (hKey : origin.loc 4 = 1 → ∀ i : ℤ, 0 ≤ i → i < 4 →
      origin.loc 3+2*i ∈ known ∧ origin.loc 3+(2*i+1) ∈ known ∧
        origin.loc 2+origin.mem (origin.loc 3+2*i).toNat ∈ known)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (origin.loc 3+2*i).toNat ≠ (origin.loc 6+j).toNat)
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 7, i ≠ 8 → a.loc i = origin.loc i)
    (hMaskMem : ∀ i : ℤ, 0 ≤ i → i < 4 →
      a.mem (origin.loc 3+2*i).toNat = origin.mem (origin.loc 3+2*i).toNat)
    (hStart : 0 ≤ a.loc 7)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 6) (a.loc 7+1)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 6) 5 := by
  unfold highZetaLinkReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    change ¬ before.loc 7 < 4 at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 7 < 4 := hc
    have hKey' : before.loc 4 = 1 →
        before.loc 3+2*before.loc 7 ∈ ready ∧ before.loc 3+(2*before.loc 7+1) ∈ ready ∧
          before.loc 2+before.mem (before.loc 3+2*before.loc 7).toNat ∈ ready := by
      rw [hLoc 4 (by decide) (by decide),hLoc 3 (by decide) (by decide),
        hLoc 2 (by decide) (by decide),hMaskMem _ hStart hBound]
      intro ha
      obtain ⟨h0,h1,h2⟩ := hKey ha _ hStart hBound
      exact ⟨hSubset h0,hSubset h1,hSubset h2⟩
    obtain ⟨hStepTrack,hStepMem⟩ := oracleLightZetaLinkStep_initialized hr hStep hKey'
    have hStepLoc (i : ℕ) (hi : i ≠ 8) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaLinkReadyStep,highZetaLinkReadyBranch,Stmt.assigns] using hi)
    have hI := hStepLoc 7 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h7 h8 => by simpa only [Function.update_of_ne h7,hStepLoc i h8] using hLoc i h7 h8)
      (by
        intro i hi hEnd
        refine (hStepMem _ ?_).trans (hMaskMem i hi hEnd)
        rw [hLoc 6 (by decide) (by decide)]
        exact hApart i (before.loc 7+1) hi hEnd (by omega) (by omega))
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 7+1
        · rw [heq,← hLoc 6 (by decide) (by decide)]
          exact Set.mem_insert _ _
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every five-word output cell is written. On the private branch the
rank lookup reads only initialized key pairs and their selected mask offsets. -/
theorem oracleLightZetaLinks_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaLinksBody pRank) a b t)
    (hKey : a.loc 4 = 1 → ∀ i : ℤ, 0 ≤ i → i < 4 →
      a.loc 3+2*i ∈ ready ∧ a.loc 3+(2*i+1) ∈ ready ∧
        a.loc 2+a.mem (a.loc 3+2*i).toNat ∈ ready)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 3+2*i).toNat ≠ (a.loc 6+j).toNat) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinksBody pRank)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 6) 5 := by
  unfold selectorHighZetaLinksBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | store ha hv hAddr =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightZetaLinkLoop_initialized hr hLoop rfl
    (origin := a) (known := ready) (ready := insert (a.loc 6) ready) hKey hApart
    (Set.subset_insert ..)
    (by intro i h7 _; simp only [Function.update_of_ne h7])
    (by
      intro i hi hEnd
      have hNe := hApart i 0 hi hEnd (by decide) (by decide)
      simpa [Expr.val] using
        (Function.update_of_ne (by simpa using hNe) ((v 0 +' v 1).val a) a.mem))
    (by simp [Expr.val]) (by
      intro i hi hEnd
      have he : i = 0 := by simp [Expr.val] at hEnd; omega
      subst i
      simp)
  exact ⟨live,.seq (.store ha hv hAddr (by trivial) (by trivial))
    (.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial))),hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaCompactInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaCompactReadyStep : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)) ;;
  .store (v 2 +' v 5) (v 7) ;;
  .store (v 3 +' v 4) (v 6 -' k 1) ;;
  .set 4 (v 4 +' (k 1 -' v 7))

private theorem oracleLightHighZetaCompactStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaCompactReadyStep a b t)
    (hRead : a.loc 1+a.loc 5 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d highZetaCompactReadyStep a b t ready final ∧
      a.loc 2+a.loc 5 ∈ final ∧ a.loc 3+a.loc 4 ∈ final ∧
      a.loc 4 ≤ b.loc 4 ∧ b.loc 4 ≤ a.loc 4+1 := by
  unfold highZetaCompactReadyStep at h ⊢
  cases h with | seq hLoad hTail =>
  cases hLoad with | set hLoadSafe =>
  cases hTail with | seq hFlag hTail =>
  cases hFlag with
  | iteTrue hs hc hSet =>
    cases hSet with | set hSafe =>
    cases hTail with | seq hMask hTail =>
    cases hMask with | store ha he hAddr =>
    cases hTail with | seq hLabel hEnd =>
    cases hLabel with | store hla hle hlAddr =>
    cases hEnd with | set hInc =>
    refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.iteTrue hs hc (by trivial) (.set hSafe (by trivial)))
      (.seq (.store ha he hAddr (by trivial) (by trivial))
        (.seq (.store hla hle hlAddr (by trivial) (by trivial)) (.set hInc (by trivial))))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    · simp [Expr.val,Op.eval,Function.update_of_ne]
  | iteFalse hs hc hSet =>
    cases hSet with | set hSafe =>
    cases hTail with | seq hMask hTail =>
    cases hMask with | store ha he hAddr =>
    cases hTail with | seq hLabel hEnd =>
    cases hLabel with | store hla hle hlAddr =>
    cases hEnd with | set hInc =>
    refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.iteFalse hs hc (by trivial) (.set hSafe (by trivial)))
      (.seq (.store ha he hAddr (by trivial) (by trivial))
        (.seq (.store hla hle hlAddr (by trivial) (by trivial)) (.set hInc (by trivial))))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    · simp [Expr.val,Op.eval,Function.update_of_ne]

private def highZetaCompactReadyLoop : Stmt :=
  .while (v 5 <' v 0) (highZetaCompactReadyStep ;; .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaCompactLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaCompactReadyLoop)
    (hRaw : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 4, i ≠ 5 → i ≠ 6 → i ≠ 7 → a.loc i = origin.loc i)
    (hCursor : 0 ≤ a.loc 4 ∧ 0 ≤ a.loc 5)
    (hMask : oracleLightDenseSpan ready (origin.loc 2) (a.loc 5))
    (hLabels : oracleLightDenseSpan ready (origin.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 2) (origin.loc 0) ∧
      oracleLightDenseSpan final (origin.loc 3) (b.loc 4) := by
  unfold highZetaCompactReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_,hLabels⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide) (by decide)] at hf
    exact hMask i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hStep hInc =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide) (by decide)] using hc
    obtain ⟨live,hStepTrack,hWrittenMask,hWrittenLabel,hLo,hHi⟩ :=
      oracleLightHighZetaCompactStep_initialized hStep (by
        rw [hLoc 1 (by decide) (by decide) (by decide) (by decide)]
        exact hSubset (hRaw _ hCursor.2 hBound))
    have hWrittenMask' : origin.loc 2+before.loc 5 ∈ live := by
      simpa only [hLoc 2 (by decide) (by decide) (by decide) (by decide)] using hWrittenMask
    have hWrittenLabel' : origin.loc 3+before.loc 4 ∈ live := by
      simpa only [hLoc 3 (by decide) (by decide) (by decide) (by decide)] using hWrittenLabel
    have hStepLoc (i : ℕ) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaCompactReadyStep,Stmt.assigns] using ⟨h6,h7,h4⟩)
    have hI := hStepLoc 5 (by decide) (by decide) (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hMaskOut,hLabelsOut⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h4 h5 h6 h7 => by simpa only [Function.update_of_ne h5,hStepLoc i h4 h6 h7] using hLoc i h4 h5 h6 h7)
      (by simp only [Function.update_of_ne (by decide : 4 ≠ 5),Function.update_self,Expr.val,Op.eval,hI]
          omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 5
        · simpa only [heq] using hWrittenMask'
        · exact hStepTrack.keeps (hMask i hi (by omega)))
      (by
        intro i hi hEnd
        simp only [Function.update_of_ne (by decide : 4 ≠ 5)] at hEnd
        by_cases heq : i = before.loc 4
        · simpa only [heq] using hWrittenLabel'
        · exact hStepTrack.keeps (hLabels i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hMaskOut,hLabelsOut⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaDigitCompact_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaDigitCompactBody a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaDigitCompactBody
      a b t ready final ∧
      oracleLightDenseSpan final (a.loc 2) (a.loc 0) ∧ oracleLightDenseSpan final (a.loc 3) (b.loc 0) := by
  unfold selectorHighZetaDigitCompactBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hMask,hLabels⟩ := oracleLightHighZetaCompactLoop_initialized hLoop rfl
    (origin := a) (known := ready) (ready := ready) hRaw Set.Subset.rfl
    (by intro i h4 h5 _ _; simp only [Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.set hZero (by trivial)) (.seq (.seq (.set hIdx (by trivial)) hLoopTrack)
    (.set hRet (by trivial))),hMask,by simpa [Expr.val] using hLabels⟩

private def highZetaPackReadyLoop : Stmt :=
  .while (v 5 <' v 0)
    ((.set 3 (v 3 +' v 4 *' M (v 2 +' v 5)) ;; .set 4 (v 4 *' v 1)) ;;
      .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaPackLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaPackReadyLoop)
    (hDigits : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 0))
    (hLoc : ∀ i ≠ 3, i ≠ 4 → i ≠ 5 → a.loc i = origin.loc i)
    (hIdx : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d s a b t ready ready := by
  unfold highZetaPackReadyLoop at hCode
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact .whileFalse hs hf (by trivial)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hPair hInc =>
    cases hPair with | seq hFirst hSecond =>
    cases hFirst with | set hFirstSafe =>
    cases hSecond with | set hSecondSafe =>
    cases hInc with | set hIncSafe =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide)] using hc
    have hRead : before.loc 2+before.loc 5 ∈ ready := by
      rw [hLoc 2 (by decide) (by decide) (by decide)]
      exact hDigits _ hIdx hBound
    have hTail := ih rfl
      (fun i h3 h4 h5 => by simpa only [Function.update_of_ne h3,Function.update_of_ne h4,
        Function.update_of_ne h5] using hLoc i h3 h4 h5)
      (by simp [Expr.val,Op.eval]; omega)
    exact .whileTrue hs hc (by trivial)
      (.seq (.seq (.set hFirstSafe (by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead))
        (.set hSecondSafe (by trivial))) (.set hIncSafe (by trivial))) hTail
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaPackDigits_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaPackDigitsBody a b t)
    (hDigits : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    OracleNativeInitializedExec lim P d selectorHighZetaPackDigitsBody a b t ready ready := by
  unfold selectorHighZetaPackDigitsBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hOne hTail =>
  cases hOne with | set hOne =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  have hLoopTrack := oracleLightHighZetaPackLoop_initialized hLoop rfl (origin := a) hDigits
    (by intro i h3 h4 h5; simp only [Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
  exact .seq (.set hZero (by trivial)) (.seq (.set hOne (by trivial))
    (.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial))))

theorem oracleLightHighZetaPackKey_initialized {lim : Limits} {P : Program}
    {d t pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaPackKeyBody pPack) a b t)
    (hMask : oracleLightDenseSpan ready (a.loc 2) (a.loc 0))
    (hLabels : oracleLightDenseSpan ready (a.loc 3) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaPackKeyBody pPack)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaPackKeyBody at h ⊢
  cases h with | seq hMaskCall hTail =>
  cases hMaskCall with | call hs hmf hDepth hRun =>
  rw [hp,Option.some.injEq] at hmf
  cases hmf
  have hMaskTrack := oracleLightHighZetaPackDigits_initialized hRun
    (by simpa [frame,Expr.val] using hMask)
  cases hTail with | seq hLabelCall hTail =>
  cases hLabelCall with | call hs' he' hDepth' hRun' =>
  rw [hp,Option.some.injEq] at he'
  cases he'
  have hLabelTrack := oracleLightHighZetaPackDigits_initialized hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabels)
  cases hTail with | seq hFirst hTail =>
  cases hFirst with | store hfa hfv hfDst =>
  cases hTail with | seq hSecond hRet =>
  cases hSecond with | store hsa hsv hsDst =>
  cases hRet with | set hRet =>
  refine ⟨_,.seq (.call hs (by simp [OracleNativeExpressionReads]) hp hDepth hMaskTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hp hDepth' hLabelTrack)
      (.seq (.store hfa hfv hfDst (by trivial) (by trivial))
        (.seq (.store hsa hsv hsDst (by trivial) (by trivial)) (.set hRet (by trivial))))),?_⟩
  simp [Expr.val,Op.eval,Function.update_of_ne]

/-- The first call's returned ordinary count governs the second call's
ready span. No initialization is needed for trailing ordinary scratch. -/
theorem oracleLightHighZetaCompactKey_initialized {lim : Limits} {P : Program}
    {d t pCompact pKey pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hk : P[pKey]? = some (selectorHighZetaPackKeyBody pPack))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaCompactKeyBody pCompact pKey) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaCompactKeyBody pCompact pKey)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaCompactKeyBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hs he hDepth hRun =>
  rw [hc,Option.some.injEq] at he
  cases he
  obtain ⟨live,hCompact,hMask,hLabels⟩ := oracleLightHighZetaDigitCompact_initialized hRun
    (by simpa [frame,Expr.val] using hRaw)
  cases hSecond with | call hs' he' hDepth' hRun' =>
  rw [hk,Option.some.injEq] at he'
  cases he'
  obtain ⟨final,hPack,h0,h1⟩ := oracleLightHighZetaPackKey_initialized hp hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMask)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabels)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hc hDepth hCompact)
    (.call hs' (by simp [OracleNativeExpressionReads]) hk hDepth' hPack),
    by simpa [frame,Expr.val,Function.update_of_ne] using h0,
    by simpa [frame,Expr.val,Function.update_of_ne] using h1⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaChildrenInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighZetaChildKey_initialized {lim : Limits} {P : Program}
    {d t pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaChildKeyBody pKey) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaChildKeyBody pKey)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaChildKeyBody at h ⊢
  cases h with | seq hLoad hTail =>
  cases hLoad with | set hLoadSafe =>
  cases hTail with | seq hStore hTail =>
  cases hStore with | store hAddr hValue hDst =>
  cases hTail with | seq hCall hRestore =>
  cases hCall with | call hs he hDepth hRun =>
  rw [hKey,Option.some.injEq] at he
  cases he
  have hRaw' : oracleLightDenseSpan (insert (a.loc 1+a.loc 5) ready) (a.loc 1) (a.loc 0) :=
    fun i hi hj => Set.mem_insert_of_mem _ (hRaw i hi hj)
  obtain ⟨final,hTrack,h0,h1⟩ := oracleLightHighZetaCompactKey_initialized hc hPair hp hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRaw')
  cases hRestore with | store hra hrv hrDst =>
  refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.store hAddr hValue hDst (by trivial) (by trivial))
    (.seq (.call hs (by simp [OracleNativeExpressionReads]) hKey hDepth hTrack)
      (.store hra hrv hrDst (by trivial) (by trivial)))),?_⟩
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRaw _ hCoord.1 hCoord.2
  · exact ⟨Set.mem_insert_of_mem _ (by simpa [frame,Expr.val,Function.update_of_ne] using h0),
      Set.mem_insert_of_mem _ (by simpa [frame,Expr.val,Function.update_of_ne] using h1)⟩

private def highZetaChildrenReadyStep (pChild : ℕ) : Stmt :=
  .call pChild [v 0,v 1,v 2,v 3,v 4 +' k 2 *' v 6,v 5,v 6] 7

private theorem oracleLightHighZetaChildrenStep_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (highZetaChildrenReadyStep pChild) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (highZetaChildrenReadyStep pChild)
      a b t ready final ∧ a.loc 4+2*a.loc 6 ∈ final ∧ a.loc 4+2*a.loc 6+1 ∈ final := by
  unfold highZetaChildrenReadyStep at h ⊢
  cases h with | call hs he hDepth hRun =>
  rw [hChild,Option.some.injEq] at he
  cases he
  obtain ⟨final,hTrack,h0,h1⟩ := oracleLightHighZetaChildKey_initialized hc hPair hKey hp hRun
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
  exact ⟨final,.call hs (by simp [OracleNativeExpressionReads]) hChild hDepth hTrack,
    by simpa [frame,Expr.val,Op.eval] using h0,by simpa [frame,Expr.val,Op.eval] using h1⟩

private def highZetaChildrenReadyLoop (pChild : ℕ) : Stmt :=
  .while (v 6 <' k 4) (highZetaChildrenReadyStep pChild ;; .set 6 (v 6 +' k 1))

private theorem oracleLightHighZetaChildrenLoop_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {s : Stmt}
    {origin a b : State} {known ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaChildrenReadyLoop pChild)
    (hRaw : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hCoord : 0 ≤ origin.loc 5 ∧ origin.loc 5 < origin.loc 0)
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 6, i ≠ 7 → a.loc i = origin.loc i)
    (hIdx : 0 ≤ a.loc 6) (hPrefix : oracleLightDenseSpan ready (origin.loc 4) (2*a.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 4) 8 := by
  unfold highZetaChildrenReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    change ¬ before.loc 6 < 4 at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc' hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    obtain ⟨live,hStepTrack,hFirst,hSecond⟩ := oracleLightHighZetaChildrenStep_initialized
      hChild hc hPair hKey hp hStep
      (by
        rw [hLoc 1 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact fun i hi hEnd => hSubset (hRaw i hi hEnd))
      (by simpa only [hLoc 5 (by decide) (by decide),hLoc 0 (by decide) (by decide)] using hCoord)
    have hFirst' : origin.loc 4+2*before.loc 6 ∈ live := by
      simpa only [hLoc 4 (by decide) (by decide)] using hFirst
    have hSecond' : origin.loc 4+2*before.loc 6+1 ∈ live := by
      simpa only [hLoc 4 (by decide) (by decide)] using hSecond
    have hStepLoc (i : ℕ) (hi : i ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaChildrenReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 6 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h6 h7 => by simpa only [Function.update_of_ne h6,hStepLoc i h7] using hLoc i h6 h7)
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = 2*before.loc 6
        · simpa only [heq] using hFirst'
        · by_cases heq' : i = 2*before.loc 6+1
          · simpa only [heq',add_assoc] using hSecond'
          · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc' (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaChildKeys_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaChildKeysBody pChild)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 4) 8 := by
  unfold selectorHighZetaChildKeysBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighZetaChildrenLoop_initialized
    hChild hc hPair hKey hp hLoop rfl (origin := a) (known := ready) (ready := ready) hRaw hCoord
    Set.Subset.rfl (by intro i h6 _; simp only [Function.update_of_ne h6])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaFromDigitsInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaPrivateTest : Stmt :=
  .ite (M (v 1 +' v 5) =' k 0) (.set 11 (k 1)) (.set 11 (k 0))

private theorem oracleLightHighZetaPrivateTest_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaPrivateTest a b t) (hRaw : a.loc 1+a.loc 5 ∈ ready) :
    OracleNativeInitializedExec lim P d highZetaPrivateTest a b t ready ready ∧ b.mem = a.mem := by
  unfold highZetaPrivateTest at h ⊢
  have hTest : OracleNativeConditionReads a ready (M (v 1 +' v 5) =' k 0) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hRaw
  cases h with
  | iteTrue hs hc hSet =>
    cases hSet with | set hSafe =>
    exact ⟨.iteTrue hs hc hTest (.set hSafe (by trivial)),rfl⟩
  | iteFalse hs hc hSet =>
    cases hSet with | set hSafe =>
    exact ⟨.iteFalse hs hc hTest (.set hSafe (by trivial)),rfl⟩

/-- The child writer authenticates initialized key records. Numeric
range of the emitted mask keys is the semantic input to the bounded
offset read in the linked row. -/
theorem oracleLightHighZetaLinksFromDigits_initialized {lim : Limits} {P : Program}
    {d t pChildren pChild pKey pCompact pPair pPack pLinks pRank : ℕ}
    {a b : State} {ready : Set ℤ} {blocks : ℤ}
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaLinksFromDigitsBody pChildren pLinks) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0)
    (hOffsets : oracleLightDenseSpan ready (a.loc 8) blocks)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 4+2*i).toNat ≠ (a.loc 10+j).toNat)
    (hCodeFits : ∀ b cost, Exec lim P (d+1) (selectorHighZetaChildKeysBody pChild)
      ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5],a.mem⟩ b cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ b.mem (a.loc 4+2*i).toNat ∧ b.mem (a.loc 4+2*i).toNat < blocks) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinksFromDigitsBody pChildren pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) 5 := by
  unfold selectorHighZetaLinksFromDigitsBody at h ⊢
  cases h with | seq hChildCall hTail =>
  cases hChildCall with | call hs he hDepth hRun =>
  rw [hChildren,Option.some.injEq] at he
  cases he
  have hCode := hCodeFits _ _ (by simpa [Expr.val] using hRun)
  obtain ⟨live,hChildTrack,hKeySpan⟩ := oracleLightHighZetaChildKeys_initialized
    hChild hc hPair hKey hp hRun
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
  cases hTail with | @seq _ pre after _ _ _ _ _ hTest hLinkCall =>
  have hRawHere : a.loc 1+a.loc 5 ∈ live := hChildTrack.keeps (hRaw _ hCoord.1 hCoord.2)
  obtain ⟨hTestTrack,hMem⟩ := oracleLightHighZetaPrivateTest_initialized hTest
    (by simpa only [Function.update_of_ne (by decide : 1 ≠ 0),Function.update_of_ne (by decide : 5 ≠ 0)] using hRawHere)
  have hReg' (i : ℕ) (hi : i ≠ 11) (hi' : i ≠ 0) : after.loc i = a.loc i := by
    have hReg := hTest.loc_eq_of_notMem_assigns (y := i) (by simpa [Stmt.assigns] using hi)
    simpa only [Function.update_of_ne hi'] using hReg
  cases hLinkCall with | call hs' he' hDepth' hRun' =>
  rw [hLinks,Option.some.injEq] at he'
  cases he'
  have hKeySpan' : oracleLightDenseSpan live (a.loc 4) 8 := by
    simpa [frame,Expr.val] using hKeySpan
  obtain ⟨final,hLinksTrack,hSpan⟩ := oracleLightZetaLinks_initialized hRank hRun'
    (by
      intro _ i hi hEnd
      change after.loc 4+2*i ∈ live ∧ after.loc 4+(2*i+1) ∈ live ∧
        after.loc 8+after.mem (after.loc 4+2*i).toNat ∈ live
      rw [hReg' 4 (by decide) (by decide),hReg' 8 (by decide) (by decide),hMem]
      obtain ⟨hm0,hm1⟩ := hCode i hi hEnd
      exact ⟨hKeySpan' _ (by omega) (by omega),hKeySpan' _ (by omega) (by omega),
        hChildTrack.keeps (hOffsets _ hm0 hm1)⟩)
    (by simpa [frame,Expr.val,hReg' 4 (by decide) (by decide),hReg' 10 (by decide) (by decide)] using hApart)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hChildren hDepth hChildTrack)
    (.seq hTestTrack (.call hs' (by simp [OracleNativeExpressionReads]) hLinks hDepth' hLinksTrack)),
    by simpa [frame,Expr.val,hReg' 10 (by decide) (by decide)] using hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaRankedLinksInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Shared dense-rank locate and decode, followed by a linked row writer. -/
theorem oracleLightHighRankedRow_initialized {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecodeKey pDecode pDigit pDiv pMod pQuot pMerge pLinks : ℕ} {rowBody : Stmt}
    {a b : State} {ready : Set ℤ}
    (hLocate : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDecodeKey : P[pDecodeKey]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinks : P[pLinks]? = some rowBody)
    (h : Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks) a b t)
    (hOffset : oracleLightDenseSpan ready (a.loc 4) (a.loc 3+1))
    (hSearchPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 2))
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → 0 < a.mem (a.loc 5+i).toNat)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 10))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 7) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 8) (a.loc 0))
    (hCut : ∀ state cost, Exec lim P (d+2) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 2,a.loc 3+1,a.loc 4,a.loc 1+1,a.loc 5],a.mem⟩ state cost →
        1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 3+1)
    (hRow : ∀ located locateTime,
      Exec lim P (d+1) (selectorHighZetaBlockLocateBody pLookup)
        ⟨frame [a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ located locateTime →
      ∀ decoded decodeTime, Exec lim P (d+1) (selectorHighZetaDecodeKeyBody pDecode pMerge)
        ⟨frame [a.loc 0,located.mem (a.loc 6).toNat,located.loc 0,a.loc 7,a.loc 8,a.loc 9,
          a.loc 5,a.loc 10,a.loc 11,a.loc 12,a.loc 13],located.mem⟩ decoded decodeTime →
      ∀ {state : State} {cost : ℕ} {live : Set ℤ},
      oracleLightDenseSpan live (a.loc 13) (a.loc 0) →
      oracleLightDenseSpan live (a.loc 4) (a.loc 3) →
      Exec lim P (d+1) rowBody ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,
        a.loc 17,a.loc 18,a.loc 1,a.loc 4,a.loc 19,a.loc 20],decoded.mem⟩ state cost →
      ∃ final, OracleNativeInitializedExec lim P (d+1) rowBody
        ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17,a.loc 18,a.loc 1,
          a.loc 4,a.loc 19,a.loc 20],decoded.mem⟩ state cost live final ∧
        oracleLightDenseSpan final (a.loc 20) 5) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) 5 ∧
        oracleLightDenseSpan final (a.loc 13) (a.loc 0) := by
  unfold selectorHighZetaRankedLinksBody at h ⊢
  cases h with | seq hLocateCall hTail =>
  cases hLocateCall with | call hs hCode hDepth hRun =>
  rw [hLocate,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r₁,hLocateTrack,hSlot⟩ := oracleLightHighZetaBlockLocate_initialized hLookup hStep hRun
    (by simpa [frame,Expr.val,Op.eval] using hOffset)
    (by simpa [frame,Expr.val] using hSearchPowers)
    (by simpa [frame,Expr.val] using hPowerValues)
    (by simpa [frame,Expr.val,Op.eval,Nat.add_assoc] using hCut)
  cases hTail with | seq hDecodeCall hLinkCall =>
  cases hDecodeCall with | call hs' he' hDepth' hRun' =>
  rw [hDecodeKey,Option.some.injEq] at he'
  cases he'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 5) (a.loc 10) :=
    fun i hi hj => hLocateTrack.keeps (hPowers i hi hj)
  have hPlaces2' : oracleLightDenseSpan r₁ (a.loc 7) (a.loc 0) :=
    fun i hi hj => hLocateTrack.keeps (hPlaces2 i hi hj)
  have hPlaces4' : oracleLightDenseSpan r₁ (a.loc 8) (a.loc 0) :=
    fun i hi hj => hLocateTrack.keeps (hPlaces4 i hi hj)
  obtain ⟨r₂,hDecodeTrack,hRaw⟩ := oracleLightHighZetaDecodeKey_initialized hDecode hDigit hDiv hm hq hMerge hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces2')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces4')
  cases hLinkCall with | call hSafe hEntry hFinalDepth hRunFinal =>
  rw [hLinks,Option.some.injEq] at hEntry
  cases hEntry
  have hOffsets' : oracleLightDenseSpan r₂ (a.loc 4) (a.loc 3) :=
    fun i hi hj => hDecodeTrack.keeps (hLocateTrack.keeps (hOffset i hi (by omega)))
  obtain ⟨final,hLinksTrack,hSpan⟩ := hRow _ _ (by simpa [Expr.val] using hRun) _ _
    (by simpa [Expr.val,Function.update_of_ne] using hRun')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRaw) hOffsets'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRunFinal)
  have hLinksFinal := hLinksTrack
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hLocate hDepth hLocateTrack)
    (.seq (.call hs' ?_ hDecodeKey hDepth' hDecodeTrack)
      (.call hSafe (by simp [OracleNativeExpressionReads]) hLinks hFinalDepth
        (by simpa [Expr.val,Function.update_of_ne] using hLinksTrack))),hSpan,?_⟩
  · have hReady : a.loc 6 ∈ r₁ := by simpa [frame,Expr.val] using hSlot
    simp [OracleNativeExpressionReads,Expr.val,Function.update_of_ne,hReady]
  · intro i hi hI
    apply hLinksFinal.keeps
    exact (show oracleLightDenseSpan r₂ (a.loc 13) (a.loc 0) by
      simpa [frame,Expr.val,Function.update_of_ne] using hRaw) i hi hI

/-- Actual dense rank decode followed by native link generation.
The two numeric premises are exactly the semantic range properties
of the offset search and the four child codes. -/
theorem oracleLightHighZetaRankedLinks_initialized {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecodeKey pDecode pDigit pDiv pMod pQuot pMerge pLinks
      pChildren pChild pCompactKey pCompact pPair pPack pWrite pRank : ℕ}
    {a b : State} {ready : Set ℤ}
    (hLocate : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDecodeKey : P[pDecodeKey]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksFromDigitsBody pChildren pWrite))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pCompactKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pCompactKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hWrite : P[pWrite]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks) a b t)
    (hOffset : oracleLightDenseSpan ready (a.loc 4) (a.loc 3+1))
    (hSearchPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 2))
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → 0 < a.mem (a.loc 5+i).toNat)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 10))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 7) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 8) (a.loc 0))
    (hCoord : 0 ≤ a.loc 17 ∧ a.loc 17 < a.loc 0)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 16+2*i).toNat ≠ (a.loc 20+j).toNat)
    (hCut : ∀ state cost, Exec lim P (d+2) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 2,a.loc 3+1,a.loc 4,a.loc 1+1,a.loc 5],a.mem⟩ state cost →
        1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 3+1)
    (hChildCodes : ∀ located locateTime,
      Exec lim P (d+1) (selectorHighZetaBlockLocateBody pLookup)
        ⟨frame [a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ located locateTime →
      ∀ decoded decodeTime, Exec lim P (d+1) (selectorHighZetaDecodeKeyBody pDecode pMerge)
        ⟨frame [a.loc 0,located.mem (a.loc 6).toNat,located.loc 0,a.loc 7,a.loc 8,a.loc 9,
          a.loc 5,a.loc 10,a.loc 11,a.loc 12,a.loc 13],located.mem⟩ decoded decodeTime →
      ∀ state cost, Exec lim P (d+2) (selectorHighZetaChildKeysBody pChild)
        ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17],decoded.mem⟩ state cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ state.mem (a.loc 16+2*i).toNat ∧ state.mem (a.loc 16+2*i).toNat < a.loc 3) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) 5 := by
  obtain ⟨final,hTrack,hSpan,_⟩ := oracleLightHighRankedRow_initialized hLocate hLookup hStep
    hDecodeKey hDecode hDigit hDiv hm hq hMerge hLinks h hOffset hSearchPowers hPowerValues
    hPowers hPlaces2 hPlaces4 hCut (by
      intro located locateTime hLocated decoded decodeTime hDecoded state work live hRaw hOffsets hRun
      have hCodes := hChildCodes _ _ hLocated _ _ hDecoded
      exact oracleLightHighZetaLinksFromDigits_initialized
        hChildren hChild hc hPair hKey hp hWrite hRank hRun
        (by simpa [frame] using hRaw) (by simpa [frame] using hCoord)
        (by simpa [frame] using hOffsets) (by simpa [frame] using hApart)
        (by simpa [frame,Nat.add_assoc] using hCodes))
  exact ⟨final,hTrack,hSpan⟩

theorem oracleLightHighZetaCut_of_meets {lim : Limits} {P : Program}
    {d t entry pStep fuel : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {b : State}
    {cut blocks : ℤ}
    (he : P[entry]? = some (selectorMaskLookupBody pStep))
    (hBound : 1 ≤ cut ∧ cut ≤ blocks+1)
    (hSpec : Meets lim P entry d args μ fuel (fun result _ => result = cut))
    (h : Exec lim P d (selectorMaskLookupBody pStep) ⟨frame args,μ⟩ b t) :
    1 ≤ b.loc 0 ∧ b.loc 0 ≤ blocks+1 := by
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  simpa only [hPost] using hBound

/-- Transfer canonical child-code bounds to the keys actually written
by the native child-key calls. -/
theorem oracleLightHighZetaChildCodes_of_meets {lim : Limits} {P : Program}
    {d t entry pChild fuel keys blocks : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {b : State}
    (code : Fin 4 → Fin blocks)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hSpec : Meets lim P entry d args μ fuel
      (fun _ mem => ∀ i : Fin 4, mem (keys+2*i.val) = ((code i).val : ℤ)))
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild) ⟨frame args,μ⟩ b t) :
    ∀ i : ℤ, 0 ≤ i → i < 4 → 0 ≤ b.mem ((keys : ℤ)+2*i).toNat ∧
      b.mem ((keys : ℤ)+2*i).toNat < blocks := by
  obtain ⟨body,hCode,reference,spent,hRef,hTime,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst body
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  intro i hi hEnd
  let j : Fin 4 := ⟨i.toNat,by omega⟩
  have hAddr : ((keys : ℤ)+2*i).toNat = keys+2*j.val := by dsimp [j]; omega
  rw [hAddr,hPost]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast (code j).isLt⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighZetaScheduleInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

def oracleLightDenseCountedLoop (idx limit : ℕ) (work : Stmt) : Stmt :=
  .while (v idx <' v limit) (work ;; .set idx (v idx +' k 1))

theorem oracleLightDenseCountedLoop_initialized {lim : Limits} {P : Program}
    {d t idx limit : ℕ} {work s : Stmt} {a b : State} {known ready : Set ℤ} {base width count : ℤ}
    (inv : State → Prop)
    (h : Exec lim P d s a b t) (hCode : s = oracleLightDenseCountedLoop idx limit work)
    (hWidth : 0 ≤ width) (hInv : inv a) (hSubset : known ⊆ ready)
    (hIdx : 0 ≤ a.loc idx) (hLimit : a.loc limit = count)
    (hPrefix : oracleLightDenseSpan ready base (width*a.loc idx))
    (hJob : ∀ {a b t ready}, inv a → known ⊆ ready → 0 ≤ a.loc idx → a.loc idx < count → a.loc limit = count →
      oracleLightDenseSpan ready base (width*a.loc idx) → Exec lim P d work a b t →
      ∃ final, OracleNativeInitializedExec lim P d work a b t ready final ∧
        oracleLightDenseSpan final (base+width*a.loc idx) width ∧
        b.loc idx = a.loc idx ∧ (Function.update b.loc idx (a.loc idx+1)) limit = count ∧
        inv {b with loc := Function.update b.loc idx (a.loc idx+1)}) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final base (width*count) ∧ inv b := by
  unfold oracleLightDenseCountedLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_,hInv⟩
    intro i hi hEnd
    have hStop : count ≤ before.loc idx := by
      simpa [Cond.Holds,Expr.val,hLimit] using hf
    exact hPrefix i hi (hEnd.trans_le (mul_le_mul_of_nonneg_left hStop hWidth))
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hRun hInc =>
    have hBound : before.loc idx < count := by simpa [Cond.Holds,Expr.val,hLimit] using hc
    obtain ⟨live,hTrack,hSpan,hSame,hLimit',hInv'⟩ := hJob hInv hSubset hIdx hBound hLimit hPrefix hRun
    cases hInc with | set hIncSafe =>
    have hAfterIdx : (v idx +' k 1).val next = before.loc idx+1 := by
      simp [Expr.val,Op.eval,hSame]
    obtain ⟨final,hTail,hAll,hEnd⟩ := ih rfl (by simpa only [hAfterIdx] using hInv')
      (hSubset.trans hTrack.keeps) (by simp only [Function.update_self,hAfterIdx]; omega)
      (by simpa only [hAfterIdx] using hLimit') (by
        intro i hi hend
        simp only [Function.update_self,hAfterIdx,mul_add,mul_one] at hend
        by_cases hPast : i < width*before.loc idx
        · exact hTrack.keeps (hPrefix i hi hPast)
        · convert hSpan (i-width*before.loc idx) (by omega) (by omega) using 1
          ring) hJob
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hTrack (.set hIncSafe (by trivial))) hTail,
      hAll,hEnd⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private def highZetaRankedSweepCall (pRow : ℕ) : Stmt :=
  .call pRow [v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20 +' k 5 *' v 21] 22

/-- Lift a structurally initialized row worker to the contiguous whole
coordinate. The invariant can carry the semantic input tables. -/
theorem oracleLightHighZetaRankedSweep_initialized {lim : Limits} {P : Program}
    {d t pRow : ℕ} {rowBody : Stmt} {a b : State} {ready : Set ℤ}
    (inv : (ℕ → ℤ) → Prop)
    (he : P[pRow]? = some rowBody)
    (h : Exec lim P d (selectorHighZetaRankedSweepBody pRow) a b t)
    (hInv : inv a.mem)
    (hRow : ∀ {before after t live}, inv before.mem → ready ⊆ live →
      0 ≤ before.loc 21 → before.loc 21 < a.loc 1 →
      (∀ i ≠ 21, i ≠ 22 → before.loc i = a.loc i) →
      Exec lim P (d+1) rowBody
        ⟨frame ([v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
          v 17,v 18,v 19,v 20 +' k 5 *' v 21].map (·.val before)),before.mem⟩ after t →
      ∃ final, OracleNativeInitializedExec lim P (d+1) rowBody
        ⟨frame ([v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
          v 17,v 18,v 19,v 20 +' k 5 *' v 21].map (·.val before)),before.mem⟩ after t live final ∧
        oracleLightDenseSpan final (a.loc 20+5*before.loc 21) 5 ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedSweepBody pRow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) (5*a.loc 1) ∧ inv b.mem := by
  unfold selectorHighZetaRankedSweepBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let stable (s : State) := inv s.mem ∧
    ∀ i ≠ 21, i ≠ 22 → s.loc i = a.loc i
  -- Keep the set supplied to every call as part of the loop contract.
  have hWorker : ∀ {u v fuel live}, stable u → ready ⊆ live → 0 ≤ u.loc 21 → u.loc 21 < a.loc 1 →
      u.loc 1 = a.loc 1 → Exec lim P d (highZetaRankedSweepCall pRow) u v fuel →
      ∃ final, OracleNativeInitializedExec lim P d (highZetaRankedSweepCall pRow) u v fuel live final ∧
        oracleLightDenseSpan final (a.loc 20+5*u.loc 21) 5 ∧
        v.loc 21 = u.loc 21 ∧ (Function.update v.loc 21 (u.loc 21+1)) 1 = a.loc 1 ∧
        stable {v with loc := Function.update v.loc 21 (u.loc 21+1)} := by
    intro u v fuel live hU hIncl hLo hHi hLim hJob
    unfold highZetaRankedSweepCall at hJob ⊢
    cases hJob with | call hs hCode hDepth hRun =>
    rw [he,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack,hSpan,hInv'⟩ := hRow hU.1 hIncl hLo hHi hU.2 hRun
    refine ⟨final,.call hs (by simp [OracleNativeExpressionReads]) he hDepth hTrack,hSpan,?_,?_,?_⟩
    · simp
    · simpa using hLim
    · refine ⟨hInv',?_⟩
      intro i h21 h22
      simp only [Function.update_of_ne h21,Function.update_of_ne h22,hU.2 i h21 h22]
  obtain ⟨final,hLoopTrack,hSpan,hAfter⟩ := oracleLightDenseCountedLoop_initialized
    stable hLoop rfl (base := a.loc 20) (width := 5) (count := a.loc 1)
    (by decide) ⟨hInv,fun i h21 _ => by simp only [Function.update_of_ne h21]⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (fun hs hr hi hl hlim _ hrun => hWorker hs hr hi hl hlim hrun)
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan,hAfter.1⟩

private def highZetaLinkScheduleCall (pSweep : ℕ) : Stmt :=
  .call pSweep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)] 21

/-- Lift a structurally initialized coordinate worker to the entire
contiguous link region. The invariant can carry the semantic input tables. -/
theorem oracleLightHighZetaLinkSchedule_initialized {lim : Limits} {P : Program}
    {d t pSweep : ℕ} {sweepBody : Stmt} {a b : State} {ready : Set ℤ}
    (inv : (ℕ → ℤ) → Prop)
    (he : P[pSweep]? = some sweepBody)
    (h : Exec lim P d (selectorHighZetaLinkScheduleBody pSweep) a b t)
    (hInv : inv a.mem) (hRows : 0 ≤ a.loc 1)
    (hSweep : ∀ {before after t live}, inv before.mem → ready ⊆ live →
      0 ≤ before.loc 20 → before.loc 20 < a.loc 0 →
      (∀ i ≠ 20, i ≠ 21 → before.loc i = a.loc i) →
      Exec lim P (d+1) sweepBody
        ⟨frame ([v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)].map (·.val before)),before.mem⟩ after t →
      ∃ final, OracleNativeInitializedExec lim P (d+1) sweepBody
        ⟨frame ([v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)].map (·.val before)),before.mem⟩ after t live final ∧
        oracleLightDenseSpan final (a.loc 19+(5*a.loc 1)*before.loc 20) (5*a.loc 1) ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 19) ((5*a.loc 1)*a.loc 0) ∧ inv b.mem := by
  unfold selectorHighZetaLinkScheduleBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let stable (s : State) := inv s.mem ∧
    ∀ i ≠ 20, i ≠ 21 → s.loc i = a.loc i
  -- Keep the set supplied to every call as part of the loop contract.
  have hWorker : ∀ {u v fuel live}, stable u → ready ⊆ live → 0 ≤ u.loc 20 → u.loc 20 < a.loc 0 →
      u.loc 0 = a.loc 0 → Exec lim P d (highZetaLinkScheduleCall pSweep) u v fuel →
      ∃ final, OracleNativeInitializedExec lim P d (highZetaLinkScheduleCall pSweep) u v fuel live final ∧
        oracleLightDenseSpan final (a.loc 19+(5*a.loc 1)*u.loc 20) (5*a.loc 1) ∧
        v.loc 20 = u.loc 20 ∧ (Function.update v.loc 20 (u.loc 20+1)) 0 = a.loc 0 ∧
        stable {v with loc := Function.update v.loc 20 (u.loc 20+1)} := by
    intro u v fuel live hU hIncl hLo hHi hLim hJob
    unfold highZetaLinkScheduleCall at hJob ⊢
    cases hJob with | call hs hCode hDepth hRun =>
    rw [he,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack,hSpan,hInv'⟩ := hSweep hU.1 hIncl hLo hHi hU.2 hRun
    refine ⟨final,.call hs (by simp [OracleNativeExpressionReads]) he hDepth hTrack,hSpan,?_,?_,?_⟩
    · simp
    · simpa using hLim
    · refine ⟨hInv',?_⟩
      intro i h20 h21
      simp only [Function.update_of_ne h20,Function.update_of_ne h21,hU.2 i h20 h21]
  obtain ⟨final,hLoopTrack,hSpan,hAfter⟩ := oracleLightDenseCountedLoop_initialized
    stable hLoop rfl (base := a.loc 19) (width := 5*a.loc 1) (count := a.loc 0)
    (by omega) ⟨hInv,fun i h20 _ => by simp only [Function.update_of_ne h20]⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (fun hs hr hi hl hlim _ hrun => hWorker hs hr hi hl hlim hrun)
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan,hAfter.1⟩

end APSPResearch

end

/-! ### merged from `OracleLightPackedDenseRequestNeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Relative machine resources for the full initialized packed setup.
The word bound covers both dense arithmetic and signed input reduction. -/
def oracleLightPackedDenseRequestNeed (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let p := pars[3]?.getD 0
  ⟨n^28+4*U+4*p+16,
    4*(n*n)+n^13+walshDenseUnitDivBits n+(Nat.log 2 (max U p+1)+2),15⟩

theorem oracleLightPackedDenseRequestNeed_poly :
    PolyNeedN oracleLightPackedDenseRequestNeed := by
  refine ⟨5,28,fun pars => ?_⟩
  let q := (pars.map (·+1)).prod
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let p := pars[3]?.getD 0
  have hn : n+1 ≤ q := oracleParam_le_prod pars 0
  have hU : U+1 ≤ q := oracleParam_le_prod pars 1
  have hp : p+1 ≤ q := oracleParam_le_prod pars 3
  have hq : 0 < q := by omega
  have hQ : q ≤ q^28 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq (by decide : 1 ≤ 28)
  have hN28 : n^28 ≤ q^28 := Nat.pow_le_pow_left (by omega) 28
  have hN13 : n^13 ≤ q^28 := (Nat.pow_le_pow_left (by omega) 13).trans
    (Nat.pow_le_pow_right hq (by decide))
  have hN2 : n*n ≤ q^28 := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hq (by decide))
  have hBits : walshDenseUnitDivBits n ≤ q := by
    exact (Nat.succ_le_succ (Nat.log_le_self 2 n)).trans hn
  have hLog : Nat.log 2 (max U p+1) ≤ q :=
    (Nat.log_le_self 2 (max U p+1)).trans (by omega)
  change n^28+4*U+4*p+16 ≤ 32*q^28 ∧
    4*(n*n)+n^13+walshDenseUnitDivBits n+(Nat.log 2 (max U p+1)+2) ≤ 32*q^28 ∧
    15 ≤ 32*q^28
  have hOne : 1 ≤ q^28 := by omega
  omega

/-- Discharge the packed setup limits from its caller-side Need. -/
theorem oracleLightPackedDenseRequestSetup_of_need
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hNeed : (oracleLightPackedDenseRequestNeed (oracleTask.pars x)).Ok lim cacheStart d)
    (hSourceAB : oracleLightDenseSpan ready x.ab ((x.n*x.n : ℕ) : ℤ))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let requestBase := cacheStart+2*(x.n*x.n)+x.n^13
    let bits := walshDenseUnitDivBits x.n
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    let right := requestBase+x.n*x.n
    let powers := right+x.n*x.n
    ∃ out t final, t ≤ oracleLightPackedDenseRequestSetupTime x hp good bits ∧
      OracleNativeInitializedExec lim (oracleLightPackedDenseRequestSetupProcedures ++ suffix) d
        oracleLightPackedDenseRequestSetupBody
        ⟨frame (oracleLightPackedDenseRequestSetupInputs x hp good cacheStart requestBase bits),μ⟩
        out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ (out.loc 0) out.mem ∧
      oracleLightDenseSpan final requestBase ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final right ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final powers bits ∧ Seg out.mem powers (powList 2 bits) ∧
      OracleRequestTablePrefix μ out.mem x.ab requestBase right x.p (oracleUnitSide x.p)
        x.n cacheStart (x.n*x.n) := by
  intro requestBase bits g right powers
  have hCells := hNeed.cells
  have hWord := hNeed.word
  have hDepth := hNeed.depth
  change cacheStart+(4*(x.n*x.n)+x.n^13+walshDenseUnitDivBits x.n+
    (Nat.log 2 (max x.U x.p+1)+2)) ≤ lim.space at hCells
  change ((x.n^28+4*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word at hWord
  change d+15 ≤ lim.depth at hDepth
  have hCacheRoom : cacheStart+2*(x.n*x.n)+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by
    have hLog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (le_max_left x.U x.p) 1)
    omega
  have hCacheWord : (4*x.U+4*x.p+16 : ℤ) ≤ lim.word := by
    have hLe : 4*x.U+4*x.p+16 ≤ x.n^28+4*x.U+4*x.p+16 := by omega
    exact (by exact_mod_cast hLe : (4*x.U+4*x.p+16 : ℤ) ≤
      ((x.n^28+4*x.U+4*x.p+16 : ℕ) : ℤ)).trans hWord
  have hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)) :=
    ⟨hp,hNeed.space,hCacheWord,hCacheRoom⟩
  have hRoom : powers+bits+(Nat.log 2 (max x.U x.p+1)+2) ≤ lim.space := by
    dsimp [powers,right,requestBase,bits]
    omega
  exact oracleLightPackedDenseRequestSetup_of_limits (suffix := suffix) μ hn hs hsn hp hpN
    good hGood hFit (by omega) hNeed.space (by omega) (by omega) hPre hCachePre
    hSourceAB hSourceBC hSourceAC hRoom

end APSPResearch

end

/-! ### merged from `OracleLightPackedDenseRequestNativeEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- Supply the linked setup with its canonical request offset, side and
bit limit. Only the compact catalog cardinality is an extra input. -/
def oracleLightPackedDenseRequestNativeEntryBody : Stmt :=
  .call 0 [v 6,k 4,k 2,v 7] 9 ;;
  .call 39 [v 0] 10 ;;
  .call 38 [v 0,k 13] 11 ;;
  .call 46 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    (v 7 +' k 2 *' (v 0 *' v 0)) +' v 11,v 9,v 10] 0

def oracleLightPackedDenseRequestNativeEntryProcedures : Program :=
  oracleLightPackedDenseRequestSetupProcedures ++ [oracleLightPackedDenseRequestNativeEntryBody]

def oracleLightPackedDenseRequestNativeEntryTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  walshPackingLogTime (Nat.clog 4 x.p)+blockBitsTime x.n+(20*13+15)+
    oracleLightPackedDenseRequestSetupTime x hp good (walshDenseUnitDivBits x.n)+35

private theorem denseRequestLocal_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {body : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hCode : oracleNativeNoHeapReads (fun _ => false) body = true)
    (hExec : Exec lim P d body σ σ' t) :
    ∃ live, OracleNativeInitializedExec lim P d body σ σ' t ready live :=
  oracleNativeInitializedExec_of_noHeapReads hExec (by simp) hCode ready

set_option maxHeartbeats 2100000 in
/-- Construct the complete setup ABI at run time and discharge its
word, cell and depth limits from the same relative resource bound. -/
theorem oracleLightPackedDenseRequestNativeEntry_initialized
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hNeed : (oracleLightPackedDenseRequestNeed (oracleTask.pars x)).Ok lim cacheStart (d+1))
    (hSourceAB : oracleLightDenseSpan ready x.ab ((x.n*x.n : ℕ) : ℤ))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let requestBase := cacheStart+2*(x.n*x.n)+x.n^13
    let bits := walshDenseUnitDivBits x.n
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    let right := requestBase+x.n*x.n
    let powers := right+x.n*x.n
    ∃ out t final, t ≤ oracleLightPackedDenseRequestNativeEntryTime x hp good ∧
      OracleNativeInitializedExec lim (oracleLightPackedDenseRequestNativeEntryProcedures ++ suffix) d
        oracleLightPackedDenseRequestNativeEntryBody
        ⟨frame (foldedScratchOracleTask.args x ++ [(cacheStart : ℤ),good.card]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ (out.loc 0) out.mem ∧
      oracleLightDenseSpan final requestBase ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final right ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final powers bits ∧ Seg out.mem powers (powList 2 bits) ∧
      OracleRequestTablePrefix μ out.mem x.ab requestBase right x.p (oracleUnitSide x.p)
        x.n cacheStart (x.n*x.n) := by
  intro requestBase bits g right powers
  let P := oracleLightPackedDenseRequestNativeEntryProcedures ++ suffix
  let input : State := ⟨frame (foldedScratchOracleTask.args x ++ [(cacheStart : ℤ),good.card]),μ⟩
  have hCodeLog : P[0]? = some walshPackingLogBody := rfl
  have hCodeBits : P[39]? = some blockBitsBody := rfl
  have hCodePow : P[38]? = some fullFoldPowerBody := rfl
  have hCodeSetup : P[46]? = some oracleLightPackedDenseRequestSetupBody := rfl
  have hCells := hNeed.cells
  change cacheStart+(4*(x.n*x.n)+x.n^13+walshDenseUnitDivBits x.n+
    (Nat.log 2 (max x.U x.p+1)+2)) ≤ lim.space at hCells
  have hW : ((x.n^28 : ℕ) : ℤ) ≤ lim.word := by
    have h := hNeed.word
    change ((x.n^28+4*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word at h
    exact (Int.ofNat_le.mpr (by omega)).trans h
  have hDepth := hNeed.depth
  change (d+1)+15 ≤ lim.depth at hDepth
  have hN : 0 < x.n := by omega
  have hWof {z : ℕ} (hz : z ≤ x.n^28) : (z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hW
  have hConstants : (13 : ℤ) ≤ lim.word := hWof ((by decide : 13 ≤ 2^28).trans (Nat.pow_le_pow_left hn 28))
  have hSideSquare : 4^Nat.clog 4 x.p ≤ x.n^28 := by
    have h := (oracleUnitSide_bounds hp).2.2.2
    change (2^Nat.clog 4 x.p)*(2^Nat.clog 4 x.p) < 4*x.p at h
    rw [← mul_pow] at h
    have hN2 : 4 ≤ x.n^2 := Nat.pow_le_pow_left hn 2
    calc
      _ ≤ 4*x.p := h.le
      _ ≤ x.n^2*x.n^2 := Nat.mul_le_mul hN2 hpN
      _ = x.n^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hN (by decide)
  have hBig : 2^13 ≤ x.n^13 := Nat.pow_le_pow_left hn 13
  have hLogSpec := walshPackingLog_meets (d := d+1) (μ := μ) (dst := cacheStart) (secondary := 2)
    hCodeLog (by decide : 1 < (4 : ℕ)) (by decide) (by decide)
    (hWof (hpN.trans (Nat.pow_le_pow_right hN (by decide)))) (by omega) (hWof hSideSquare)
    (by omega) hNeed.space
  obtain ⟨_,hLogLink,logOut,tl,hLog,hTl,hSide,_,_,_,hFrame⟩ := hLogSpec
  rw [hCodeLog,Option.some.injEq] at hLogLink
  cases hLogLink
  have hKeep : Kept μ logOut.mem cacheStart := fun i hi => hFrame i (Or.inl hi)
  obtain ⟨r1,hLogTrack⟩ := denseRequestLocal_initialized (ready := ready) (by decide) hLog
  have hSize := oracleLightDenseSweepDivBits_size hN
  have hBitsPower : (2 : ℤ)^x.n.size ≤ lim.word := by
    rw [← hSize]
    have hh := (walshDenseUnitDivBits_pow hN).2
    have h2n : 2*x.n ≤ x.n^28 := calc
      _ ≤ x.n*x.n := Nat.mul_le_mul_right _ hn
      _ = x.n^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hN (by decide)
    exact_mod_cast hWof (hh.trans h2n)
  have hBitsWord : (x.n.size : ℤ) ≤ lim.word := by
    have h : (x.n.size : ℤ) ≤ (2 : ℤ)^x.n.size := by
      exact_mod_cast (Nat.lt_pow_self (n := x.n.size) (by decide : 1 < 2)).le
    exact h.trans hBitsPower
  obtain ⟨_,hBitsLink,bitsOut,tb,hBitsExec,hTb,hBitsRet,hBitsFrame⟩ :=
    blockBits_meets (d := d+1) (μ := logOut.mem) hCodeBits hBitsPower hBitsWord
  rw [hCodeBits,Option.some.injEq] at hBitsLink
  cases hBitsLink
  obtain ⟨r2,hBitsTrack⟩ := denseRequestLocal_initialized (ready := r1) (by decide) hBitsExec
  obtain ⟨_,hPowLink,powOut,tp,hPowExec,hTp,hPowRet,hPowFrame⟩ :=
    fullFoldPower_meets (d := d+1) (μ := bitsOut.mem) hCodePow hN
      (hWof (Nat.pow_le_pow_right hN (by decide : 13 ≤ 28))) hConstants
  rw [hCodePow,Option.some.injEq] at hPowLink
  cases hPowLink
  obtain ⟨r3,hPowTrack⟩ := denseRequestLocal_initialized (ready := r2) (by decide) hPowExec
  have hKeep' : Kept μ powOut.mem cacheStart := by rw [hPowFrame,hBitsFrame]; exact hKeep
  have hSetupProgram : oracleLightPackedDenseRequestSetupProcedures ++
      ([oracleLightPackedDenseRequestNativeEntryBody] ++ suffix) = P := by
    simp only [P,oracleLightPackedDenseRequestNativeEntryProcedures,List.append_assoc]
  obtain ⟨out,ts,final,hTs,hSetup,hDense,hDensePost,hLeft,hRight,hPowers,hSeg,hRequest⟩ :=
    oracleLightPackedDenseRequestSetup_of_need (suffix := [oracleLightPackedDenseRequestNativeEntryBody] ++ suffix)
      (ready := r3) powOut.mem hn hs hsn hp hpN good hGood hFit (hPre.keep hKeep') hNeed
      (fun i hi hj => hPowTrack.keeps (hBitsTrack.keeps (hLogTrack.keeps (hSourceAB i hi hj))))
      (fun i hi hj => hPowTrack.keeps (hBitsTrack.keeps (hLogTrack.keeps (hSourceBC i hi hj))))
      (fun i hi hj => hPowTrack.keeps (hBitsTrack.keeps (hLogTrack.keeps (hSourceAC i hi hj))))
  have hLogCall := OracleNativeInitializedExec.call (P := P) (x := 9) (σ := input)
    (args := [v 6,k 4,k 2,v 7])
    (by simp [Expr.Safe]; omega)
    (by simp [OracleNativeExpressionReads]) hCodeLog (by omega : d < lim.depth) hLogTrack
  let mid1 : State := ⟨Function.update input.loc 9 (logOut.loc 0),logOut.mem⟩
  have hBitsCall := OracleNativeInitializedExec.call (P := P) (x := 10) (σ := mid1)
    (args := [v 0]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hCodeBits (by omega : d < lim.depth) hBitsTrack
  let mid2 : State := ⟨Function.update mid1.loc 10 (bitsOut.loc 0),bitsOut.mem⟩
  have hPowerCall := OracleNativeInitializedExec.call (P := P) (x := 11) (σ := mid2)
    (args := [v 0,k 13]) (by simpa [Expr.Safe] using hConstants) (by simp [OracleNativeExpressionReads])
    hCodePow (by omega : d < lim.depth) hPowTrack
  let mid3 : State := ⟨Function.update mid2.loc 11 (powOut.loc 0),powOut.mem⟩
  let args : List Expr := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    (v 7 +' k 2 *' (v 0 *' v 0)) +' v 11,v 9,v 10]
  have hArgs : args.map (·.val mid3) =
      oracleLightPackedDenseRequestSetupInputs x hp good cacheStart requestBase bits := by
    simp [args,mid3,mid2,mid1,input,Expr.val,Op.eval,frame,foldedScratchOracleTask,
      oracleLightPackedDenseRequestSetupInputs,requestBase,bits,hSide,hPowRet,hBitsRet,
      hSize,oracleUnitSide,Nat.cast_add,Nat.cast_mul]
  have hBound : (requestBase : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [requestBase]; omega)).trans hNeed.space
  have hSafe : ∀ e ∈ args, e.Safe lim mid3 := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try trivial
    simp (disch := positivity) [Expr.Safe,Expr.val,Op.eval,frame,mid3,mid2,mid1,input,foldedScratchOracleTask,
      hPowRet,abs_le,List.getElem?_cons_zero,Option.getD_some,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 9)]
    push_cast [requestBase] at hBound
    have hArea : (0 : ℤ) ≤ (x.n : ℤ)*x.n := by positivity
    have hBlockPower : (0 : ℤ) ≤ (x.n : ℤ)^13 := by positivity
    omega
  have hSetupCall := OracleNativeInitializedExec.call (P := P) (x := 0) (σ := mid3)
    hSafe (oracleLightDenseTrialRegisterArgs (by decide) mid3 r3) hCodeSetup (by omega : d < lim.depth)
    (by rwa [hArgs,← hSetupProgram])
  refine ⟨_,_,final,?_,.seq hLogCall (.seq hBitsCall (.seq hPowerCall hSetupCall)),
    hDense,?_,hLeft,hRight,hPowers,hSeg,?_⟩
  · change 6+tl+(3+tb+(4+tp+(22+ts))) ≤ oracleLightPackedDenseRequestNativeEntryTime x hp good
    unfold oracleLightPackedDenseRequestNativeEntryTime
    change ts ≤ oracleLightPackedDenseRequestSetupTime x hp good (walshDenseUnitDivBits x.n) at hTs
    omega
  · simpa only [Function.update_self] using hDensePost.of_kept hPre hKeep'
  · refine ⟨?_,?_,fun i hi hL hR => (hRequest.2.2 i hi hL hR).trans (hKeep' i hi)⟩
    · intro i hi
      rw [hRequest.1 i hi,hKeep' _ (by have := hPre.belowAB; omega)]
    · intro i hi
      rw [hRequest.2.1 i hi,hKeep' _ (by have := hPre.belowAB; omega)]

/-- The fixed ABI constructor uses the same compiler frame as the
dense and request routines. -/
theorem oracleLightPackedDenseRequestNativeEntry_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightPackedDenseRequestNativeEntryProcedures ++ suffix)
    (hWidth : 29 ≤ S.F) {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightPackedDenseRequestNativeEntryProcedures ++ suffix) d
      oracleLightPackedDenseRequestNativeEntryBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightPackedDenseRequestNativeEntryBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightPackedDenseRequestNativeEntryProcedures.length)
  have hBodies : oracleLightPackedDenseRequestNativeEntryProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightPackedDenseRequestNativeEntryProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

theorem oracleLightPackedDenseRequestNativeEntryTime_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ),
      x.n = n → 0 < x.s → x.s ≤ x.n → x.p ≤ x.n^2 → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p →
      x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightPackedDenseRequestNativeEntryTime x hp good : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hSetup⟩ := oracleLightPackedDenseRequestSetupTime_saved cutoff gapBits hcut hgap C A hC hA
  refine ⟨K+500,by positivity,?_⟩
  filter_upwards [hSetup,eventually_ge_atTop (1 : ℕ)] with n hSetup hn
  intro x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool M k good hFit phase rate
  have ht := hSetup x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool hFit
  subst n
  have hClog : Nat.clog 4 x.p ≤ x.p :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_self (by decide)).le
  have hBits : x.n.size ≤ x.n := Nat.size_le.mpr (Nat.lt_pow_self (by decide))
  have hN2 : x.n ≤ x.n^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x.n) (by decide : 1 ≤ 2)
  have hOneN : 1 ≤ x.n^2 := by omega
  have hCalls : walshPackingLogTime (Nat.clog 4 x.p)+blockBitsTime x.n+(20*13+15)+35 ≤ 500*x.n^2 := by
    unfold walshPackingLogTime blockBitsTime
    omega
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hRateLe : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hOne : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hPow : (x.n : ℝ)^2 ≤ (x.n : ℝ)^rate := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hOne hRateLe
  have hCallsZ : ((walshPackingLogTime (Nat.clog 4 x.p)+blockBitsTime x.n+(20*13+15)+35 : ℕ) : ℝ)
      ≤ 500*(x.n : ℝ)^2 := by exact_mod_cast hCalls
  unfold oracleLightPackedDenseRequestNativeEntryTime
  push_cast at hCallsZ ⊢
  nlinarith only [ht,hCallsZ,mul_le_mul_of_nonneg_left hPow (by norm_num : (0 : ℝ) ≤ 500)]

end APSPResearch

end

/-! ### merged from `OracleLightLCMNormalizeCompiled` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- Native packed entry, followed by the LCM normalizer and its helpers. -/
def oracleLightLCMNormalizeProcedures : Program :=
  oracleLightPackedDenseRequestNativeEntryProcedures ++
    [walshGcdBody 4,walshLCMBody 48 32,walshScaleLowBody,walshNormalizeLCMBody 49 50 34]

theorem oracleLightLCMNormalize_entry (suffix : Program) :
    (oracleLightLCMNormalizeProcedures ++ suffix)[51]? = some (walshNormalizeLCMBody 49 50 34) := rfl

theorem oracleLightLCMNormalizeLinked_ends
    {lim : Limits} {suffix : Program} {d fr lo hi powers H scale scratch lcmPowers bits V : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (hLCMWord : (8*V+16 : ℤ) ≤ lim.word)
    (hLCMProd : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLCMFree : scratch+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hLCMPow : Seg μ lcmPowers (powList 2 bits)) (hLCMPowers : lcmPowers+bits ≤ scratch)
    (hHV : H ≤ V) (hVal : Nat.lcmUpto H ≤ V) (hBits : Nat.lcmUpto H < 2^bits)
    (hScratch : max (lo+x.len) (hi+x.len) ≤ scratch)
    (hdepth : d+2 < lim.depth)
    (hscale : 0 < scale)
    (hscaled : ∀ i < x.len, ((Nat.lcmUpto H) : ℤ)*μ (lo+i) + μ (hi+i) =
      ((scale : ℤ)*(Nat.lcmUpto H)) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hprod : ∀ i < x.len, |((Nat.lcmUpto H) : ℤ)*μ (lo+i)| ≤ lim.word)
    (hLowHigh : Apart lo x.len hi x.len) (hLowFr : fr ≤ lo)
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : ((scale : ℤ)*(Nat.lcmUpto H))*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr)
    (hLiveLCMPowers : oracleLightDenseSpan ready lcmPowers bits)
    (hLiveLo : oracleLightDenseSpan ready lo x.len)
    (hLiveHi : oracleLightDenseSpan ready hi x.len) :
    let args : List ℤ := [fr,lo,hi,x.len,scale,powers,x.s,H,scratch,lcmPowers,bits]
    ∃ out t final, t ≤ walshNormalizeLCMTime x.len x.s H V bits ∧
      OracleNativeInitializedExec lim (oracleLightLCMNormalizeProcedures ++ suffix) d
        (walshNormalizeLCMBody 49 50 34)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  let P := oracleLightLCMNormalizeProcedures ++ suffix
  have hEntry : P[51]? = some (walshNormalizeLCMBody 49 50 34) :=
    oracleLightLCMNormalize_entry suffix
  have hLCM : P[49]? = some (walshLCMBody 48 32) := rfl
  have hGcd : P[48]? = some (walshGcdBody 4) := rfl
  have hMod : P[4]? = some emodBody := rfl
  have hLow : P[50]? = some walshScaleLowBody := rfl
  have hPrepare : P[34]? = some (prepareFoldedNormalizeBody 30 31 33) := rfl
  have hBitsEntry : P[30]? = some blockBitsBody := rfl
  have hPows : P[31]? = some powTableBody := rfl
  have hNorm : P[33]? = some (normalizePairedCountsBody 32) := rfl
  have hQuot : P[32]? = some exactQuotientBody := rfl
  exact oracleLightWalshNormalizeLCM_ends hEntry hLCM hGcd hMod
    hLCMWord hLCMProd hLCMFree hLCMPow hLCMPowers hHV hVal hBits hScratch
    hLow hPrepare hBitsEntry hPows hNorm hQuot hdepth hscale hscaled hprod hLowHigh hLowFr
    hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept
    hLiveLCMPowers hLiveLo hLiveHi

theorem oracleLightLCMNormalize_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightLCMNormalizeProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightLCMNormalizeProcedures ++ suffix) d
      (walshNormalizeLCMBody 49 50 34) σ out t ready final) :
    OracleCompilerTrackedSimulates S d (walshNormalizeLCMBody 49 50 34)
      σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightLCMNormalizeProcedures.length)
  have hBodies : oracleLightLCMNormalizeProcedures.all
      (oracleCompilerCallsFit 29 allowed) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightLCMNormalizeProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

/-- The protected high schedule leaves a caller segment available to
the compiled normalizer when no scatter request targets it. -/
theorem walshScheduleBoundedHeap_preserves_segment
    {w : ℕ} {sizes : Sizes w} {state : State} {q start total : ℕ}
    {tracked : Set ℤ} {before next : ℤ → BitVec w}
    (jobs : ℕ → SelectorTileScheduledJob w) (values : List ℤ)
    (hFrame : Framed sizes state q before)
    (hRestore : ∀ i : ℕ, i < 81 → next i = before i)
    (hEffect : WalshScheduleEffect jobs total tracked before next)
    (hSeg : Seg state.mem start values) (hSpace : start+values.length ≤ sizes.lim.space)
    (hWord : ∀ i < values.length, |state.mem (start+i)| ≤ sizes.lim.word)
    (hTrack : ∀ i < values.length, 81 ≤ start+i → ((start+i : ℕ) : ℤ) ∈ tracked)
    (hTarget : ∀ i < values.length, 81 ≤ start+i → ∀ j < total, ∀ a < (jobs j).b.count,
      ((start+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a) :
    Seg (oracleBoundedRawHeap sizes.lim next) start values := by
  refine hSeg.congr ?_
  intro i hi
  have hAddr : start+i < sizes.lim.space := by omega
  rw [oracleBoundedRawHeap_read hAddr]
  have hEq : next ((start+i : ℕ) : ℤ) = before ((start+i : ℕ) : ℤ) := by
    by_cases hLow : start+i < 81
    · exact hRestore _ hLow
    · have hHigh : 81 ≤ start+i := by omega
      rw [hEffect _ (hTrack i hi hHigh), Finset.sum_eq_zero (fun j hj =>
        (jobs j).contribution_eq_zero _ (hTarget i hi hHigh j (Finset.mem_range.mp hj)))]
      simp
  rw [hEq]
  exact oracleBoundedRawHeap_initial hFrame hAddr (hWord i hi)

end APSPResearch

end

/-! ### merged from `OracleLightLCMPowerSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- The weight tables and normalization share the binary powers. The
extra two entries cover the largest possible weight-table width. -/
def oracleLightLCMPowerCount (n : ℕ) : ℕ := 60*Nat.size n+3

def oracleLightLCMPowerSetupBody : Stmt :=
  .call 30 [v 0] 2 ;;
  .set 2 (k 60 *' v 2 +' k 3) ;;
  .call 31 [v 1,v 2,k 2] 3 ;;
  .set 0 (v 2)

def oracleLightLCMPowerSetupProcedures : Program :=
  oracleLightLCMNormalizeProcedures ++ [oracleLightLCMPowerSetupBody]

theorem oracleLightLCMPowerCount_eq {n : ℕ} (hn : 0 < n) :
    oracleLightLCMPowerCount n = 60*(Nat.log 2 n+1)+3 := by
  have hsize : Nat.size n = Nat.log 2 n+1 := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    · by_contra h
      have he : Nat.size n ≤ Nat.log 2 n := by omega
      have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) he
      exact (not_lt_of_ge (hPow.trans (Nat.pow_log_le_self 2 (by omega)))) (Nat.lt_size_self n)
  simp only [oracleLightLCMPowerCount,hsize]

theorem oracleLightLCMPowerCount_word {n : ℕ} (hn : 0 < n) :
    (2 : ℤ)^oracleLightLCMPowerCount n ≤ (2*n : ℤ)^132 := by
  rw [oracleLightLCMPowerCount_eq hn]
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hBase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h : 2^(60*L+3) ≤ (2*n)^132 := calc
    _ ≤ 2^(L*132) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^L)^132 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  exact_mod_cast h

def oracleLightLCMPowerSetupTime (n : ℕ) : ℕ :=
  blockBitsTime n+powTableTime (oracleLightLCMPowerCount n)+55

theorem oracleLightLCMPowerSetup_meets
    {lim : Limits} {suffix : Program} {d n dst : ℕ} {μ : ℕ → ℤ}
    (hn : 0 < n) (hDepth : d < lim.depth)
    (hRegion : dst+oracleLightLCMPowerCount n ≤ lim.space)
    (hWords : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    Meets lim (oracleLightLCMPowerSetupProcedures ++ suffix) 52 d [n,dst] μ
      (oracleLightLCMPowerSetupTime n) (fun ret out =>
        ret = (oracleLightLCMPowerCount n : ℤ) ∧
        Seg out dst (powList 2 (oracleLightLCMPowerCount n)) ∧
        SameOutside μ out dst (oracleLightLCMPowerCount n)) := by
  let P := oracleLightLCMPowerSetupProcedures ++ suffix
  have he : P[52]? = some oracleLightLCMPowerSetupBody := rfl
  have hb : P[30]? = some blockBitsBody := rfl
  have hp : P[31]? = some powTableBody := rfl
  have hPow := (oracleLightLCMPowerCount_word hn).trans hWord
  have hSize : Nat.size n ≤ oracleLightLCMPowerCount n := by unfold oracleLightLCMPowerCount; omega
  have hSmall : (2 : ℤ)^Nat.size n ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hSize).trans hPow
  have hBits : (Nat.size n : ℤ) ≤ lim.word := by have := Nat.lt_size_self n; omega
  have hCountWord : (oracleLightLCMPowerCount n : ℤ) ≤ lim.word := by omega
  have h60 : (60 : ℤ) ≤ lim.word := by
    have hb : (2 : ℤ)^6 ≤ (2*n : ℤ)^132 := by
      exact (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by decide : 6 ≤ 132)).trans
        (pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by omega) _)
    norm_num at hb
    omega
  have hMul : (60 : ℤ)*Nat.size n ≤ lim.word := by
    unfold oracleLightLCMPowerCount at hCountWord
    push_cast at hCountWord
    omega
  have hB := blockBits_meets (d := d+1) (μ := μ) hb hSmall hBits
  apply Meets.of_body he
  unfold oracleLightLCMPowerSetupBody oracleLightLCMPowerSetupTime
  light_call hB with ret mem hPost
  obtain ⟨rfl,hMem⟩ := hPost
  subst mem
  have hCountEq : (60 : ℤ)*Nat.size n+3 = (oracleLightLCMPowerCount n : ℤ) := by
    simp [oracleLightLCMPowerCount]
  light_set (oracleLightLCMPowerCount n : ℤ) using hCountEq,hMul,hCountWord
  have hP := powTable_meets (d := d+1) (b := 2) (μ := μ) hp hWords hRegion
    (fun j hj => by push_cast; exact (pow_le_pow_right₀ (by decide) hj).trans hPow)
  light_call hP with ret out hPost
  light_set (oracleLightLCMPowerCount n : ℤ)
  exact ⟨rfl,hPost⟩

/-- Track the executed table producer and authenticate the whole table
for later exact quotient calls. -/
theorem oracleLightLCMPowerSetup_initialized
    {lim : Limits} {suffix : Program} {d t n dst : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim (oracleLightLCMPowerSetupProcedures ++ suffix) d oracleLightLCMPowerSetupBody
      ⟨frame [n,dst],μ⟩ out t)
    (hMax : (2 : ℤ)^Nat.size n ≤ lim.word) (hSize : (Nat.size n : ℤ) ≤ lim.word) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightLCMPowerSetupProcedures ++ suffix)
      d oracleLightLCMPowerSetupBody ⟨frame [n,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (oracleLightLCMPowerCount n) := by
  let P := oracleLightLCMPowerSetupProcedures ++ suffix
  have hb : P[30]? = some blockBitsBody := rfl
  have hp : P[31]? = some powTableBody := rfl
  unfold oracleLightLCMPowerSetupBody at h ⊢
  cases h with | seq hBits hTail =>
  have hBitsSpec := oracleLightNativeCall_post
    (by simpa [frame,Expr.val] using blockBits_meets (d := d+1) (μ := μ) hb hMax hSize)
    hBits
  cases hBits with | @call _ _ counted _ _ _ _ _ hs hCode hd hRun =>
  rw [hb,Option.some.injEq] at hCode
  cases hCode
  have hBit : counted.loc 0 = (Nat.size n : ℤ) := hBitsSpec.1
  obtain ⟨mid,hTrackBits⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hRun (by simp) (by decide) ready
  cases hTail with | seq hSet hTail =>
  cases hSet with | set hSet =>
  cases hTail with | seq hPow hRet =>
  cases hPow with | call hSafePow hCode hd' hRunPow =>
  rw [hp,Option.some.injEq] at hCode
  cases hCode
  cases hRet with | set hRet =>
  have hLen : (0 : ℤ) ≤ oracleLightLCMPowerCount n := by positivity
  obtain ⟨final,hTrackPow,hTable,_⟩ := oracleNativePowerTable_initialized (r := mid) hRunPow
    (by simp [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne])
    (by simpa [Light.PowTable.Len,frame,Expr.val,Op.eval,Function.update_of_ne,
      hBit,oracleLightLCMPowerCount] using hLen)
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hb hd hTrackBits)
    (.seq (.set hSet ⟨⟨trivial,trivial⟩,trivial⟩)
      (.seq (.call hSafePow (by simp [OracleNativeExpressionReads]) hp hd' hTrackPow)
        (.set hRet trivial))),?_⟩
  intro j hj hEnd
  have hjCast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hp := (hTable j.toNat (by simpa [Light.PowTable.Len,frame,Expr.val,Op.eval,
    Function.update_of_ne,hBit,oracleLightLCMPowerCount,hjCast] using hEnd)).1
  simpa [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne,hjCast] using hp

theorem oracleLightLCMPowerSetup_ends
    {lim : Limits} {suffix : Program} {d n dst : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hDepth : d < lim.depth)
    (hRegion : dst+oracleLightLCMPowerCount n ≤ lim.space)
    (hWords : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightLCMPowerSetupTime n ∧
      OracleNativeInitializedExec lim (oracleLightLCMPowerSetupProcedures ++ suffix)
        d oracleLightLCMPowerSetupBody ⟨frame [n,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (oracleLightLCMPowerCount n) ∧
      out.loc 0 = (oracleLightLCMPowerCount n : ℤ) ∧
      Seg out.mem dst (powList 2 (oracleLightLCMPowerCount n)) ∧
      SameOutside μ out.mem dst (oracleLightLCMPowerCount n) := by
  obtain ⟨body,hCode,out,t,hRun,hTime,hPost⟩ :=
    oracleLightLCMPowerSetup_meets (suffix := suffix) (μ := μ) hn hDepth hRegion hWords hWord
  change some oracleLightLCMPowerSetupBody = some body at hCode
  cases hCode
  have hSize : Nat.size n ≤ oracleLightLCMPowerCount n := by unfold oracleLightLCMPowerCount; omega
  have hMax : (2 : ℤ)^Nat.size n ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hSize).trans ((oracleLightLCMPowerCount_word hn).trans hWord)
  have hSizeWord : (Nat.size n : ℤ) ≤ lim.word := by have := Nat.lt_size_self n; omega
  obtain ⟨final,hTrack,hTable⟩ := oracleLightLCMPowerSetup_initialized hRun hMax hSizeWord
  exact ⟨out,t,final,hTime,hTrack,hTable,hPost⟩

/-- All legal weight-table queries and the normalizer use prefixes of
the same initialized table. -/
theorem oracleLightLCMPowers_restrict {n H dst : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hSeg : Seg μ dst (powList 2 (oracleLightLCMPowerCount n)))
    (hLive : oracleLightDenseSpan ready dst (oracleLightLCMPowerCount n)) :
    let bits := 60*(Nat.log 2 n+1)+1
    Seg μ dst (powList 2 bits) ∧ oracleLightDenseSpan ready dst bits ∧
    Seg μ dst (powList 2 (walshRedistributionWeightBits H)) ∧
    oracleLightDenseSpan ready dst (walshRedistributionWeightBits H) := by
  intro bits
  have hPrefix (k : ℕ) (hk : k ≤ oracleLightLCMPowerCount n) :
      Seg μ dst (powList 2 k) ∧ oracleLightDenseSpan ready dst k := by
    constructor
    · intro i hi
      have hi' : i < (powList 2 (oracleLightLCMPowerCount n)).length := by
        rw [length_powList] at hi ⊢
        exact hi.trans_le hk
      simpa [powList] using hSeg.get hi'
    · intro i hi hEnd
      exact hLive i hi (hEnd.trans_le (by exact_mod_cast hk))
  have hA : bits ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    dsimp [bits]
    omega
  have hB : walshRedistributionWeightBits H ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    unfold walshRedistributionWeightBits
    omega
  exact ⟨(hPrefix _ hA).1,(hPrefix _ hA).2,(hPrefix _ hB).1,(hPrefix _ hB).2⟩

theorem oracleLightLCMPowerSetupTime_eq {n : ℕ} (hn : 0 < n) :
    oracleLightLCMPowerSetupTime n = 1040*(Nat.log 2 n+1)+128 := by
  have hsize : Nat.size n = Nat.log 2 n+1 := by
    have h := oracleLightLCMPowerCount_eq hn
    unfold oracleLightLCMPowerCount at h
    omega
  unfold oracleLightLCMPowerSetupTime blockBitsTime powTableTime
  rw [oracleLightLCMPowerCount_eq hn,hsize]
  omega

end APSPResearch

end

/-! ### merged from `OracleLightLCMWeightEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- A native entry for creating one weight table and retaining the
shared powers for later weight tables and exact normalization. -/
def oracleLightLCMWeightEntryBody : Stmt :=
  .call 52 [v 0,v 1] 6 ;;
  .call 54 [v 2,v 3,v 4,v 1,k 10 *' v 3 +' k 3,v 5] 0

def oracleLightLCMWeightEntryProcedures : Program :=
  oracleLightLCMPowerSetupProcedures ++
    [walshRedistributionWeightsBody 32,walshRedistributionWeightSetupBody 49 53,
      oracleLightLCMWeightEntryBody]

def oracleLightLCMWeightEntryTime (n a H : ℕ) : ℕ :=
  oracleLightLCMPowerSetupTime n+
    walshRedistributionWeightSetupTime a H (2^(10*H)) (walshRedistributionWeightBits H)+40

theorem oracleLightLCMWeightEntry_meets
    {lim : Limits} {suffix : Program} {d n powers a H scratch dst : ℕ} {μ : ℕ → ℤ}
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+3 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hDst : dst+H+1 ≤ scratch)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    Meets lim (oracleLightLCMWeightEntryProcedures ++ suffix) 55 d [n,powers,a,H,scratch,dst] μ
      (oracleLightLCMWeightEntryTime n a H) (fun ret out =>
        ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (oracleLightLCMPowerCount n)) ∧
        ∀ z < scratch, Outside powers (oracleLightLCMPowerCount n) z →
          Outside (dst+a) (H-a+1) z → out z = μ z) := by
  let P := oracleLightLCMWeightEntryProcedures ++ suffix
  let rest : Program := [walshRedistributionWeightsBody 32,walshRedistributionWeightSetupBody 49 53,
    oracleLightLCMWeightEntryBody] ++ suffix
  have he : P[55]? = some oracleLightLCMWeightEntryBody := rfl
  have hl : P[49]? = some (walshLCMBody 48 32) := rfl
  have hg : P[48]? = some (walshGcdBody 4) := rfl
  have hm : P[4]? = some emodBody := rfl
  have hq : P[32]? = some exactQuotientBody := rfl
  have hw : P[53]? = some (walshRedistributionWeightsBody 32) := rfl
  have hs : P[54]? = some (walshRedistributionWeightSetupBody 49 53) := rfl
  have hP : P = oracleLightLCMPowerSetupProcedures ++ rest := List.append_assoc _ _ _
  have hInit := oracleLightLCMPowerSetup_meets (suffix := rest) (d := d+1) (μ := μ)
    hn (by omega) (hPowers.trans (by omega : scratch ≤ lim.space)) hSpace hWord
  rw [← hP] at hInit
  have hBits : walshRedistributionWeightBits H ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    unfold walshRedistributionWeightBits
    omega
  have hSmallWord : (2 : ℤ)^(2*walshRedistributionWeightBits H) ≤ lim.word := by
    have h := walshRedistributionWeightSetup_word_le hn hH
    have h' : (2 : ℤ)^(2*walshRedistributionWeightBits H) ≤ (2*n : ℤ)^126 := by exact_mod_cast h
    exact h'.trans ((pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 2*n) (by decide : 126 ≤ 132)).trans hWord)
  have h10 : (10 : ℤ) ≤ lim.word := by
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) (by omega : (2 : ℤ) ≤ 2*n) 132).trans hWord
    norm_num at h
    omega
  have hBitsWord : (walshRedistributionWeightBits H : ℤ) ≤ lim.word := by omega
  have hMulWord : (10 : ℤ)*H ≤ lim.word := by
    unfold walshRedistributionWeightBits at hBitsWord
    push_cast at hBitsWord
    omega
  have hApartBits : Apart (dst+a) (H-a+1) powers (walshRedistributionWeightBits H) := by
    rcases hApart with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  apply Meets.of_body he
  unfold oracleLightLCMWeightEntryBody oracleLightLCMWeightEntryTime
  light_call hInit with ret mem hPost
  obtain ⟨rfl,hTable,hOutside⟩ := hPost
  have hPart : Seg mem powers (powList 2 (walshRedistributionWeightBits H)) := by
    intro i hi
    have hi' : i < (powList 2 (oracleLightLCMPowerCount n)).length := by
      rw [length_powList] at hi ⊢
      exact hi.trans_le hBits
    simpa [powList] using hTable.get hi'
  have hWeight := walshRedistributionWeightSetup_canonical_exact_meets (μ := mem) (d := d+1)
    hs hl hg hm hq hw ha (by omega) hSpace hFree hPart (by omega) hDst hApartBits hSmallWord
  have hBitsEq : (10 : ℤ)*H+3 = (walshRedistributionWeightBits H : ℤ) := by
    simp [walshRedistributionWeightBits]
  refine Ends.callTo hWeight ?_ (by light_side [hBitsEq,h10,hMulWord,hBitsWord]) (by omega) (by light_time)
  rintro r out ⟨hRet,hWeights,hKeep⟩
  refine ⟨hRet,hWeights,hTable.congr ?_,?_⟩
  · intro i hi
    rw [length_powList] at hi
    exact hKeep _ ⟨by omega,by rcases hApart with h | h <;> unfold Outside <;> omega⟩
  · intro z hz hPower hWeight
    exact (hKeep z ⟨hz,hWeight⟩).trans (hOutside z hPower)

theorem oracleLightLCMWeightEntry_initialized
    {lim : Limits} {suffix : Program} {d t n powers a H scratch dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1))
    (h : Exec lim (oracleLightLCMWeightEntryProcedures ++ suffix) d oracleLightLCMWeightEntryBody
      ⟨frame [n,powers,a,H,scratch,dst],μ⟩ out t)
    (hMax : (2 : ℤ)^Nat.size n ≤ lim.word) (hSize : (Nat.size n : ℤ) ≤ lim.word) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightLCMWeightEntryProcedures ++ suffix)
      d oracleLightLCMWeightEntryBody ⟨frame [n,powers,a,H,scratch,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) := by
  let P := oracleLightLCMWeightEntryProcedures ++ suffix
  let rest : Program := [walshRedistributionWeightsBody 32,walshRedistributionWeightSetupBody 49 53,
    oracleLightLCMWeightEntryBody] ++ suffix
  have hP : P = oracleLightLCMPowerSetupProcedures ++ rest := List.append_assoc _ _ _
  have hp : P[52]? = some oracleLightLCMPowerSetupBody := rfl
  have hl : P[49]? = some (walshLCMBody 48 32) := rfl
  have hg : P[48]? = some (walshGcdBody 4) := rfl
  have hm : P[4]? = some emodBody := rfl
  have hq : P[32]? = some exactQuotientBody := rfl
  have hw : P[53]? = some (walshRedistributionWeightsBody 32) := rfl
  have hs : P[54]? = some (walshRedistributionWeightSetupBody 49 53) := rfl
  unfold oracleLightLCMWeightEntryBody at h ⊢
  cases h with | seq hInit hWeights =>
  cases hInit with | call hSafeP hCode hd hRun =>
  rw [hp,Option.some.injEq] at hCode
  cases hCode
  change Exec lim P _ _ _ _ _ at hRun
  rw [hP] at hRun
  obtain ⟨mid,hInitTrack,hLive⟩ := oracleLightLCMPowerSetup_initialized (ready := ready) hRun hMax hSize
  rw [← hP] at hInitTrack
  cases hWeights with | call hSafeW hCode hd' hRun =>
  rw [hs,Option.some.injEq] at hCode
  cases hCode
  have hBits : walshRedistributionWeightBits H ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    unfold walshRedistributionWeightBits
    omega
  have hLiveBits : oracleLightDenseSpan mid powers (walshRedistributionWeightBits H) := by
    intro j hj hEnd
    exact hLive j hj (hEnd.trans_le (by exact_mod_cast hBits))
  obtain ⟨final,hWeightTrack,hWeightSpan⟩ := oracleLightWalshRedistributionWeightSetup_initialized
    hl hg hm hq hw hRun (by
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne,walshRedistributionWeightBits] using hLiveBits)
  refine ⟨final,.seq (.call hSafeP (by simp [OracleNativeExpressionReads]) hp hd hInitTrack)
    (.call hSafeW (by simp [OracleNativeExpressionReads]) hs hd' hWeightTrack),
    fun j hj hEnd => hWeightTrack.keeps (hLive j hj hEnd),?_⟩
  simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_sub ha] using hWeightSpan

/-- The actual guarded weight setup leaves live exact weights and
live exact quotient powers for the rest of the oracle. -/
theorem oracleLightLCMWeightEntry_ends
    {lim : Limits} {suffix : Program} {d n powers a H scratch dst : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (ha : a ≤ H) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+3 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hDst : dst+H+1 ≤ scratch)
    (hApart : Apart (dst+a) (H-a+1) powers (oracleLightLCMPowerCount n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightLCMWeightEntryTime n a H ∧
      OracleNativeInitializedExec lim (oracleLightLCMWeightEntryProcedures ++ suffix)
        d oracleLightLCMWeightEntryBody ⟨frame [n,powers,a,H,scratch,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final (dst+a : ℕ) (H-a+1 : ℕ) ∧
      (∀ j < H-a+1, out.mem (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      Seg out.mem powers (powList 2 (60*(Nat.log 2 n+1)+1)) ∧
      oracleLightDenseSpan final powers (60*(Nat.log 2 n+1)+1 : ℕ) ∧
      (∀ z < scratch, Outside powers (oracleLightLCMPowerCount n) z →
        Outside (dst+a) (H-a+1) z → out.mem z = μ z) := by
  obtain ⟨body,hCode,out,t,hExec,hTime,hRet,hWeights,hTable,hKeep⟩ :=
    oracleLightLCMWeightEntry_meets (suffix := suffix) (μ := μ) hn ha hH hDepth hFree hPowers
      hDst hApart hSpace hWord
  change some oracleLightLCMWeightEntryBody = some body at hCode
  cases hCode
  have hSize : Nat.size n ≤ oracleLightLCMPowerCount n := by unfold oracleLightLCMPowerCount; omega
  have hMax : (2 : ℤ)^Nat.size n ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hSize).trans ((oracleLightLCMPowerCount_word hn).trans hWord)
  have hSizeWord : (Nat.size n : ℤ) ≤ lim.word := by have := Nat.lt_size_self n; omega
  obtain ⟨final,hTrack,hLivePow,hLiveWeight⟩ :=
    oracleLightLCMWeightEntry_initialized hn ha hH hExec hMax hSizeWord
  obtain ⟨hNormPow,hNormLive,_,_⟩ := oracleLightLCMPowers_restrict hn hH hTable hLivePow
  exact ⟨out,t,final,hTime,hTrack,hLiveWeight,hWeights,hNormPow,
    by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hNormLive,hKeep⟩

end APSPResearch

end

/-! ### merged from `OracleLightLCMWeightSweep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- For a fixed private-site count, store all order-specific tables in
a square array. The unused lower part of each row is left alone. -/
def oracleLightLCMWeightSweepBody : Stmt :=
  .set 7 (v 0 +' k 1) ;;
  .for 5 (v 7)
    (.call 54 [v 5,v 0,v 3,v 1,v 2,v 4 +' v 5 *' (v 0 +' k 1)] 6) ;;
  .set 0 (k 0)

def oracleLightLCMWeightSweepProcedures : Program :=
  oracleLightLCMWeightEntryProcedures ++ [oracleLightLCMWeightSweepBody]

def oracleLightLCMWeightSweepTime (H : ℕ) : ℕ :=
  (H+1)*(2000*(H+1)^3+60)+20

set_option maxRecDepth 2048 in
theorem oracleLightLCMWeightSweep_meets
    {lim : Limits} {suffix : Program} {d n H powers scratch dst : ℕ}
    {μ : ℕ → ℤ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+3 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowers : powers+walshRedistributionWeightBits H ≤ scratch)
    (hDst : dst+(H+1)^2 ≤ scratch)
    (hApart : Apart dst ((H+1)^2) powers (walshRedistributionWeightBits H))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (walshRedistributionWeightBits H))) :
    Meets lim (oracleLightLCMWeightSweepProcedures ++ suffix) 56 d
      [H,powers,walshRedistributionWeightBits H,scratch,dst] μ
      (oracleLightLCMWeightSweepTime H) (fun ret out =>
        ret = 0 ∧
        (∀ a ≤ H, ∀ j < H-a+1,
          out (dst+a*(H+1)+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        KeptBut μ out scratch dst ((H+1)^2)) := by
  let P := oracleLightLCMWeightSweepProcedures ++ suffix
  have he : P[56]? = some oracleLightLCMWeightSweepBody := rfl
  have hl : P[49]? = some (walshLCMBody 48 32) := rfl
  have hg : P[48]? = some (walshGcdBody 4) := rfl
  have hm : P[4]? = some emodBody := rfl
  have hq : P[32]? = some exactQuotientBody := rfl
  have hw : P[53]? = some (walshRedistributionWeightsBody 32) := rfl
  have hs : P[54]? = some (walshRedistributionWeightSetupBody 49 53) := rfl
  let width := H+1
  let bits := walshRedistributionWeightBits H
  change dst+width^2 ≤ scratch at hDst
  change Apart dst (width^2) powers bits at hApart
  let step := 2000*width^3+50
  have hScratch : scratch ≤ lim.space := by omega
  have hWidthWord : (width : ℤ) ≤ lim.word := by
    have h : width ≤ width^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hDst0 : width^2 ≤ scratch := by omega
    exact (by exact_mod_cast h.trans (hDst0.trans hScratch) : (width : ℤ) ≤ lim.space).trans hSpace
  have hWidthZ : (H : ℤ)+1 ≤ lim.word := by simpa [width] using hWidthWord
  have hOne : (1 : ℤ) ≤ lim.word := by dsimp [width] at hWidthWord; omega
  have hSmallWord : (2 : ℤ)^(2*bits) ≤ lim.word := by
    have h := walshRedistributionWeightSetup_word_le hn hH
    have h' : (2 : ℤ)^(2*bits) ≤ (2*n : ℤ)^126 := by exact_mod_cast h
    exact h'.trans ((pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 2*n) (by decide : 126 ≤ 132)).trans hWord)
  let Inv (i : ℕ) (mem : ℕ → ℤ) : Prop :=
    (∀ a < i, ∀ j < H-a+1, mem (dst+a*width+a+j) =
      ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
    Seg mem powers (powList 2 bits) ∧ KeptBut μ mem scratch dst (width^2)
  apply Meets.of_body he
  unfold oracleLightLCMWeightSweepBody oracleLightLCMWeightSweepTime
  light_set (width : ℤ) using width,hWidthZ,hWidthWord
  have hStepEq : step+10 = 2000*width^3+60 := rfl
  refine Ends.seq (width*(step+10)+8) 2
    (Ends.forScratch [6] Inv width step ?_ ?_ ?_ ?_ ?_ (by simp) hWidthWord ?_) ?_
  · exact ⟨by simp,hTable,fun _ _ => rfl⟩
  · intro a loc mem hA hInv
    have ha : a ≤ H := by dsimp [width] at hA; omega
    let row := dst+a*width
    have hRow : row+width ≤ dst+width^2 := by
      have h := Nat.mul_le_mul_right width (show a+1 ≤ width by omega)
      rw [Nat.add_mul,one_mul,← pow_two] at h
      dsimp [row]
      omega
    have hRowScratch : row+H+1 ≤ scratch := by rw [Nat.add_assoc]; exact hRow.trans hDst
    have hWeightEnd : row+a+(H-a+1) = row+width := by dsimp [width]; omega
    have hRowApart : Apart (row+a) (H-a+1) powers bits := by
      rcases hApart with h | h
      · exact Or.inl (by rw [hWeightEnd]; omega)
      · exact Or.inr (by dsimp [row]; omega)
    have hWeight := walshRedistributionWeightSetup_canonical_meets (μ := mem) (d := d+1)
      hs hl hg hm hq hw ha (by omega) hSpace hFree hInv.2.1 hPowers hRowScratch hRowApart hSmallWord
    have hMulW : (a : ℤ)*(H+1) ≤ lim.word := by
      have hh : a*width ≤ lim.space := by dsimp [row] at hRow; omega
      exact (by exact_mod_cast hh : (a : ℤ)*(H+1) ≤ lim.space).trans hSpace
    have hRowW : (row : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show row ≤ lim.space by omega) : (row : ℤ) ≤ lim.space).trans hSpace
    have hRowEq : (dst : ℤ)+(a : ℤ)*(H+1) = (row : ℤ) := by
      simp [row,width]
    refine Ends.callTo hWeight ?_ (by light_side [hWidthZ,hMulW,hRowW,hRowEq])
      (by omega) (by dsimp [step,width]; light_time)
    rintro ret out ⟨_,hWeightData,hKeep⟩
    refine ⟨?_,hInv.2.1.congr ?_,?_⟩
    · intro b hb j hj
      by_cases heq : b = a
      · subst b
        exact hWeightData j hj
      · have hba : b < a := by omega
        have hEnd : dst+b*width+b+j < row := by
          have hh := Nat.mul_le_mul_right width (show b+1 ≤ a by omega)
          rw [Nat.add_mul,one_mul] at hh
          dsimp [row,width] at *
          omega
        change out (dst+b*width+b+j) = _
        rw [hKeep _ ⟨by omega,Or.inl (by omega)⟩]
        exact hInv.1 b hba j hj
    · intro i hi
      rw [length_powList] at hi
      exact hKeep _ ⟨by omega,by rcases hRowApart with h | h <;> unfold Outside <;> omega⟩
    · intro z hz
      refine (hKeep z ⟨hz.1,?_⟩).trans (hInv.2.2 z hz)
      obtain h | h := hz.2
      · exact Or.inl (by dsimp [row]; omega)
      · exact Or.inr (by rw [hWeightEnd]; omega)
  · intro loc mem hInv
    refine Ends.setTo 0 ⟨rfl,?_,hInv.2⟩ (by light_side) (by light_time)
    exact fun a ha j hj => hInv.1 a (by change a < H+1; omega) j hj
  · intros
    light_side [width,hWidthWord]
  · decide
  · change width*(1+step+7)+6 ≤ width*(step+10)+8
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by decide)
  · simp only [Expr.cost]
    change width*(step+10)+8+2 ≤ width*(2000*width^3+60)+20-(3+1)
    rw [hStepEq]
    omega

theorem oracleLightLCMWeightSweepTime_le (H : ℕ) :
    oracleLightLCMWeightSweepTime H ≤ 2080*(H+1)^4 := by
  let width := H+1
  have hPos : 0 < width := by simp [width]
  have hPower : width ≤ width^4 := by
    simpa using Nat.pow_le_pow_right hPos (show 1 ≤ 4 by decide)
  have hOne : 1 ≤ width^4 := Nat.succ_le_of_lt (by positivity)
  change width*(2000*width^3+60)+20 ≤ _
  rw [show width*(2000*width^3+60)+20 = 2000*width^4+60*width+20 by ring]
  change _ ≤ 2080*width^4
  omega

theorem oracleLightLCMWeightSweep_initialized
    {lim : Limits} {suffix : Program} {d t H powers scratch dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim (oracleLightLCMWeightSweepProcedures ++ suffix) d oracleLightLCMWeightSweepBody
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,dst],μ⟩ out t)
    (hPowers : oracleLightDenseSpan ready powers (walshRedistributionWeightBits H)) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightLCMWeightSweepProcedures ++ suffix)
      d oracleLightLCMWeightSweepBody
        ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,dst],μ⟩ out t ready final ∧
      (∀ a ≤ H, oracleLightDenseSpan final (dst+a*(H+1)+a : ℕ) (H-a+1 : ℕ)) ∧
      oracleLightDenseSpan final powers (walshRedistributionWeightBits H) := by
  let P := oracleLightLCMWeightSweepProcedures ++ suffix
  have hl : P[49]? = some (walshLCMBody 48 32) := rfl
  have hg : P[48]? = some (walshGcdBody 4) := rfl
  have hm : P[4]? = some emodBody := rfl
  have hq : P[32]? = some exactQuotientBody := rfl
  have hw : P[53]? = some (walshRedistributionWeightsBody 32) := rfl
  have hs : P[54]? = some (walshRedistributionWeightSetupBody 49 53) := rfl
  let want (a : ℤ) : Set ℤ :=
    {z | ∃ j : ℤ, 0 ≤ j ∧ j < (H : ℤ)-a+1 ∧ z = (dst : ℤ)+a*(H+1)+a+j}
  unfold oracleLightLCMWeightSweepBody at h ⊢
  cases h with | seq hInit hTail =>
  cases hInit with | set hInit =>
  cases hTail with | seq hLoop hRet =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrack,hRows⟩ := oracleTrackedCallFor_initialized
    (ready := ready) (by decide : 5 ≠ 7) (by decide : 6 ≠ 7) (by decide : 5 ≠ 6)
    want hs hLoop (by
      intro τ out live work hLoc hKeep _ _ hRun
      have hH : τ.loc 0 = (H : ℤ) := hLoc 0 (by decide) (by decide)
      have hBase : τ.loc 1 = (powers : ℤ) := hLoc 1 (by decide) (by decide)
      have hBits : τ.loc 2 = (walshRedistributionWeightBits H : ℤ) := hLoc 2 (by decide) (by decide)
      have hDst : τ.loc 4 = (dst : ℤ) := hLoc 4 (by decide) (by decide)
      have hLive : oracleLightDenseSpan live powers (walshRedistributionWeightBits H) :=
        fun j hj hEnd => hKeep (hPowers j hj hEnd)
      obtain ⟨next,hInit,hSpan⟩ :=
        oracleLightWalshRedistributionWeightSetup_initialized hl hg hm hq hw hRun
          (by simpa [frame,Expr.val,hBase,hBits] using hLive)
      refine ⟨?_,next,hInit,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · rintro _ ⟨j,hj,hEnd,rfl⟩
        simpa [frame,Expr.val,Op.eval,hH,hDst] using
          hSpan j hj (by simpa [frame,Expr.val,hH] using hEnd))
  refine ⟨final,.seq (.set hInit ⟨trivial,trivial⟩) (.seq hTrack (.set hRet trivial)),?_,?_⟩
  · intro a ha j hj hEnd
    have hLimit : (a : ℤ) < (H : ℤ)+1 := by omega
    apply hRows (a : ℤ) (by positivity) (by simpa [frame,Expr.val,Op.eval] using hLimit)
    refine ⟨j,hj,?_,?_⟩
    · simpa [Nat.cast_add,Nat.cast_sub ha] using hEnd
    · simp [Nat.cast_add,Nat.cast_mul]
  · intro j hj hEnd
    exact hTrack.keeps (hPowers j hj hEnd)

/-- The full sweep materializes a readable triangular array of exact
weights and retains the shared power table. -/
theorem oracleLightLCMWeightSweep_ends
    {lim : Limits} {suffix : Program} {d n H powers scratch dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+3 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowers : powers+walshRedistributionWeightBits H ≤ scratch)
    (hDst : dst+(H+1)^2 ≤ scratch)
    (hApart : Apart dst ((H+1)^2) powers (walshRedistributionWeightBits H))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (walshRedistributionWeightBits H)))
    (hLive : oracleLightDenseSpan ready powers (walshRedistributionWeightBits H)) :
    ∃ out t final, t ≤ oracleLightLCMWeightSweepTime H ∧
      OracleNativeInitializedExec lim (oracleLightLCMWeightSweepProcedures ++ suffix)
        d oracleLightLCMWeightSweepBody
          ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,dst],μ⟩ out t ready final ∧
      (∀ a ≤ H, oracleLightDenseSpan final (dst+a*(H+1)+a : ℕ) (H-a+1 : ℕ)) ∧
      (∀ a ≤ H, ∀ j < H-a+1,
          out.mem (dst+a*(H+1)+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
      oracleLightDenseSpan final powers (walshRedistributionWeightBits H) ∧
      Seg out.mem powers (powList 2 (walshRedistributionWeightBits H)) ∧
      KeptBut μ out.mem scratch dst ((H+1)^2) := by
  obtain ⟨body,hCode,out,t,hExec,hTime,_,hWeights,hPowerTable,hKeep⟩ :=
    oracleLightLCMWeightSweep_meets (suffix := suffix) hn hH hDepth hFree hPowers hDst hApart hSpace hWord hTable
  change some oracleLightLCMWeightSweepBody = some body at hCode
  cases hCode
  obtain ⟨final,hTrack,hWeightSpan,hPowerSpan⟩ :=
    oracleLightLCMWeightSweep_initialized hExec hLive
  exact ⟨out,t,final,hTime,hTrack,hWeightSpan,hWeights,hPowerSpan,hPowerTable,hKeep⟩

end APSPResearch

end

/-! ### merged from `OracleLightLCMSeedEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Run the all-order weight sweep and seed one ranked table from its
selected order row. Both helpers share the existing binary powers. -/
def oracleLightLCMSeedEntryBody : Stmt :=
  .call 56 [v 0,v 1,v 2,v 3,v 4] 11 ;;
  .call 58 [v 5,v 6,v 7,v 8,v 4 +' v 9 *' (v 0 +' k 1),v 10] 0

def oracleLightLCMSeedEntryProcedures : Program :=
  oracleLightLCMWeightSweepProcedures ++
    [selectorHighRedistributionWeightReadBody,selectorHighRedistributionSeedSweepBody 57,
      oracleLightLCMSeedEntryBody]

def oracleLightLCMSeedEntryTime (H count : ℕ) : ℕ :=
  oracleLightLCMWeightSweepTime H+selectorHighRedistributionSeedSweepTime count+55

theorem oracleLightLCMSeedEntry_meets
    {lim : Limits} {suffix : Program} {d n H powers scratch weightBase count orders values t a dst : ℕ}
    {μ : ℕ → ℤ} (order : ℕ → ℕ) (observe : ℕ → ℤ)
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+4 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowers : powers+walshRedistributionWeightBits H ≤ scratch)
    (hWeightBase : weightBase+(H+1)^2 ≤ scratch)
    (hWeightPow : Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (walshRedistributionWeightBits H)))
    (hat : a ≤ t) (haH : a ≤ H) (hT : (t : ℤ) ≤ lim.word)
    (hOrders : orders+count ≤ scratch) (hValues : values+count ≤ scratch)
    (hDst : dst+count ≤ lim.space)
    (hOrdersWeights : Apart orders count weightBase ((H+1)^2))
    (hValuesWeights : Apart values count weightBase ((H+1)^2))
    (hDstOrders : Apart dst count orders count)
    (hDstValues : Apart dst count values count)
    (hDstWeights : Apart dst count weightBase ((H+1)^2))
    (hDstPowers : Apart dst count powers (walshRedistributionWeightBits H))
    (hInputs : ∀ i < count, order i ≤ H ∧ μ (orders+i) = (order i : ℤ) ∧
      μ (values+i) = observe i ∧ |observe i| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe i| ≤ lim.word) :
    Meets lim (oracleLightLCMSeedEntryProcedures ++ suffix) 59 d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst] μ
      (oracleLightLCMSeedEntryTime H count) (fun ret out =>
        ret = 0 ∧
        (∀ i < count, out (dst+i) = (if t ≤ order i then
          ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*observe i else 0)) ∧
        (∀ b ≤ H, ∀ j < H-b+1,
          out (weightBase+b*(H+1)+b+j) = ((Nat.lcmUpto H / (b+j).choose b : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        ∀ i < scratch, Outside dst count i → Outside weightBase ((H+1)^2) i → out i = μ i) := by
  let P := oracleLightLCMSeedEntryProcedures ++ suffix
  let rest : Program := [selectorHighRedistributionWeightReadBody,selectorHighRedistributionSeedSweepBody 57,
    oracleLightLCMSeedEntryBody] ++ suffix
  have hP : P = oracleLightLCMWeightSweepProcedures ++ rest := List.append_assoc _ _ _
  have he : P[59]? = some oracleLightLCMSeedEntryBody := rfl
  have hs : P[58]? = some (selectorHighRedistributionSeedSweepBody 57) := rfl
  have hr : P[57]? = some selectorHighRedistributionWeightReadBody := rfl
  have hSetup := oracleLightLCMWeightSweep_meets (suffix := rest) (d := d+1) (μ := μ)
    hn hH (by omega) hFree hPowers hWeightBase hWeightPow hSpace hWord hTable
  rw [← hP] at hSetup
  have hScratch : scratch ≤ lim.space := by omega
  have hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word := by
    have h := walshRedistribution_lcm_poly_le hn hH
    have h' : (Nat.lcmUpto H : ℤ) ≤ (2*n : ℤ)^60 := by exact_mod_cast h
    exact h'.trans ((pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 2*n) (by decide : 60 ≤ 132)).trans hWord)
  have hWidth : H+1 ≤ (H+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hWidthWord : (H : ℤ)+1 ≤ lim.word := by
    have h : H+1 ≤ lim.space := hWidth.trans (by omega)
    exact (by exact_mod_cast h : (H : ℤ)+1 ≤ lim.space).trans hSpace
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hRowBound (b : ℕ) (hb : b ≤ H) : weightBase+b*(H+1)+(H+1) ≤ weightBase+(H+1)^2 := by
    have h := Nat.mul_le_mul_right (H+1) (show b+1 ≤ H+1 by omega)
    rw [Nat.add_mul,one_mul,← pow_two] at h
    omega
  let row := weightBase+a*(H+1)
  have hRowEnd : row+H+1 ≤ weightBase+(H+1)^2 := by
    simpa only [row,Nat.add_assoc] using hRowBound a haH
  have hRowSpace : row+H+1 ≤ lim.space := by omega
  have hDstRow : Apart dst count row (H+1) := by
    rcases hDstWeights with h | h
    · exact Or.inl (by dsimp [row]; omega)
    · exact Or.inr (by omega)
  have hMulWord : (a : ℤ)*(H+1) ≤ lim.word := by
    have h : a*(H+1) ≤ lim.space := by dsimp [row] at hRowSpace; omega
    exact (by exact_mod_cast h : (a : ℤ)*(H+1) ≤ lim.space).trans hSpace
  have hRowWord : (row : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show row ≤ lim.space by omega) : (row : ℤ) ≤ lim.space).trans hSpace
  have hRowEq : (weightBase : ℤ)+(a : ℤ)*(H+1) = (row : ℤ) := by simp [row]
  apply Meets.of_body he
  unfold oracleLightLCMSeedEntryBody oracleLightLCMSeedEntryTime
  light_call hSetup with ret mem hPost
  obtain ⟨rfl,hWeights,hPow,hKeep⟩ := hPost
  have hInputs' : ∀ i < count, order i ≤ H ∧ mem (orders+i) = (order i : ℤ) ∧
      mem (values+i) = observe i ∧ |observe i| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe i| ≤ lim.word := by
    intro i hi
    have hO : Outside weightBase ((H+1)^2) (orders+i) := by
      unfold Apart Outside at *; omega
    have hV : Outside weightBase ((H+1)^2) (values+i) := by
      unfold Apart Outside at *; omega
    rw [hKeep _ ⟨by omega,hO⟩,hKeep _ ⟨by omega,hV⟩]
    exact hInputs i hi
  have hSeed := selectorHighRedistributionSeedSweep_meets (μ := mem) (d := d+1)
    order observe hs hr (by omega) hat haH (hOrders.trans hScratch) (hValues.trans hScratch)
    hDst hRowSpace hDstOrders hDstValues hDstRow hSpace hT hScale hInputs' (hWeights a haH)
  refine Ends.callTo hSeed ?_ (by light_side [hWidthWord,hMulWord,hRowWord,hRowEq]) (by omega) (by light_time)
  rintro ret out ⟨hRet,hData,hOutside⟩
  refine ⟨hRet,hData,?_,hPow.congr ?_,?_⟩
  · intro b hb j hj
    change out (weightBase+b*(H+1)+b+j) = _
    have hOff : Outside dst count (weightBase+b*(H+1)+b+j) := by
      have hB := hRowBound b hb
      rcases hDstWeights with h | h <;> unfold Outside <;> omega
    rw [hOutside _ hOff]
    exact hWeights b hb j hj
  · intro i hi
    rw [length_powList] at hi
    exact hOutside _ (by rcases hDstPowers with h | h <;> unfold Outside <;> omega)
  · intro i hi hO hW
    exact (hOutside i hO).trans (hKeep i ⟨hi,hW⟩)

open Classical in
/-- The linked seed entry initializes the actual capped ranked table. -/
theorem oracleLightLCMCappedSeedEntry_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ)
    (hn : 0 < n) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    H ≤ 6*(Nat.log 2 n+1) →
    d+4 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst count weightBase ((H+1)^2) →
    Apart dst count powers (walshRedistributionWeightBits H) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    Meets lim (oracleLightLCMSeedEntryProcedures ++ suffix) 59 d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst] μ
      (oracleLightLCMSeedEntryTime H count) (fun ret out =>
        ret = 0 ∧ (∀ j : Fin count, out (dst+j.val) = seed (leaf j)) ∧
        (∀ b ≤ H, ∀ j < H-b+1,
          out (weightBase+b*(H+1)+b+j) = ((Nat.lcmUpto H / (b+j).choose b : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        ∀ i < scratch, Outside dst count i → Outside weightBase ((H+1)^2) i → out i = μ i) := by
  intro count H baseline ranking leaf seed hH hDepth hFree hPowers hWeightBase hWeightPow hSpace hWord
    hTable hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights hDstOrders hDstValues
    hDstWeights hDstPowers hInputs
  let order (i : ℕ) := if hi : i < count then (ordinaryLeafSites (leaf ⟨i,hi⟩)).card-baseline else 0
  let value (i : ℕ) := if hi : i < count then observe (leaf ⟨i,hi⟩) else 0
  have hCard : H+baseline = Fintype.card I := by
    simpa only [H,baseline,Fintype.card_coe] using alignedPrivateOrdinary_card_add query
  refine (oracleLightLCMSeedEntry_meets order value hn hH hDepth hFree hPowers hWeightBase hWeightPow
    hSpace hWord hTable hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights
    hDstOrders hDstValues hDstWeights hDstPowers ?_).mono le_rfl ?_
  · intro i hi
    have hLeaf := Finset.card_le_univ (ordinaryLeafSites (leaf ⟨i,hi⟩))
    have hOrder : (ordinaryLeafSites (leaf ⟨i,hi⟩)).card-baseline ≤ H := by omega
    simpa only [order,value,dif_pos hi] using And.intro hOrder (hInputs ⟨i,hi⟩)
  · rintro ret out ⟨hRet,hOut,hWeights,hPow,hKeep⟩
    refine ⟨hRet,fun j => ?_,hWeights,hPow,hKeep⟩
    simpa only [order,value,dif_pos j.isLt,seed,alignedSharedScaledRedistributionSeed] using
      hOut j.val j.isLt

end APSPResearch

end

/-! ### merged from `OracleLightLCMSeedZeta` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The actual high table entry runs the native seed writer, then
applies all prescribed capped zeta passes. -/
def oracleLightLCMSeedZetaBody : Stmt :=
  .call 59 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 13 ;;
  .call 61 [v 5,v 11,v 12,v 10] 0

def oracleLightLCMSeedZetaProcedures : Program :=
  oracleLightLCMSeedEntryProcedures ++
    [selectorHighZetaPassBody,selectorHighZetaScheduleBody 60,oracleLightLCMSeedZetaBody]

open Classical in
theorem oracleLightLCMCappedSeedZeta_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst links zeroCell : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (hn : 0 < n) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    H ≤ 6*(Nat.log 2 n+1) →
    d+5 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    Meets lim (oracleLightLCMSeedZetaProcedures ++ suffix) 62 d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst,passes,links] μ
      (oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin count, out (dst+count*passes+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
        (∀ b ≤ H, ∀ j < H-b+1,
          out (weightBase+b*(H+1)+b+j) = ((Nat.lcmUpto H / (b+j).choose b : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        ∀ z < scratch, Outside dst (count*(passes+1)) z →
          Outside weightBase ((H+1)^2) z → out z = μ z) := by
  intro count H baseline ranking leaf seed fallback lookup schedule passes hH hDepth hFree hPowers
    hWeightBase hWeightPow hSpace hWord hTable hat haH hT hOrders hValues hDst hOrdersWeights
    hValuesWeights hDstOrders hDstValues hDstWeights hDstPowers hInputs hLinkEnd hArena
    hArenaLink hWeightLink hSmall hFive hPassWord hB hBudget hZero hSeedBound hLinks
  let P := oracleLightLCMSeedZetaProcedures ++ suffix
  let rest : Program := [selectorHighZetaPassBody,selectorHighZetaScheduleBody 60,
    oracleLightLCMSeedZetaBody] ++ suffix
  have he : P[62]? = some oracleLightLCMSeedZetaBody := rfl
  have hz : P[61]? = some (selectorHighZetaScheduleBody 60) := rfl
  have hp : P[60]? = some selectorHighZetaPassBody := rfl
  have hP : P = oracleLightLCMSeedEntryProcedures ++ rest := List.append_assoc _ _ _
  have hRange : count ≤ count*(passes+1) := Nat.le_mul_of_pos_right _ (by positivity)
  have hShort (start len : ℕ) (h : Apart dst (count*(passes+1)) start len) :
      Apart dst count start len := by
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hFirst := oracleLightLCMCappedSeedEntry_meets (suffix := rest) (μ := μ) (d := d+1)
    sites cap query observe hn hH (by omega) hFree hPowers hWeightBase hWeightPow hSpace hWord hTable
    hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights hDstOrders hDstValues
    (hShort _ _ hDstWeights) (hShort _ _ hDstPowers) hInputs
  rw [← hP] at hFirst
  change Meets lim P 59 (d+1)
    [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst] μ
    (oracleLightLCMSeedEntryTime H count) _ at hFirst
  apply Meets.of_body he
  unfold oracleLightLCMSeedZetaBody
  light_call hFirst with ret mem hPost
  obtain ⟨rfl,hSeeds,hWeights,hPow,hKeep⟩ := hPost
  change ∀ i < scratch, Outside dst count i → Outside weightBase ((H+1)^2) i → mem i = μ i at hKeep
  have hZero' : zeroCell < lim.space ∧ Outside dst (count*(passes+1)) zeroCell ∧ mem zeroCell = 0 := by
    obtain ⟨hZ,hOff,hW,hVal⟩ := hZero
    refine ⟨by omega,hOff,?_⟩
    exact (hKeep zeroCell hZ (by rcases hOff with h | h <;> unfold Outside <;> omega) hW).trans hVal
  have hLinks' (k : ℕ) (hk : k < passes) (i : Fin count) (j : Fin 5) :
      mem (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ) := by
    have hrow : 5*i.val+j.val < 5*count := by have := i.isLt; have := j.isLt; omega
    have hLayer := Nat.mul_le_mul_left (5*count) (show k+1 ≤ passes by omega)
    rw [Nat.mul_add,Nat.mul_one] at hLayer
    have hEnd : links+5*count*k+(5*i.val+j.val) < links+5*count*passes := by omega
    rw [hKeep _ (by omega) (by rcases hArenaLink with h | h <;> unfold Outside <;> omega)
      (by rcases hWeightLink with h | h <;> unfold Outside <;> omega)]
    exact hLinks k hk i j
  have hZeta := selectorHighCappedZetaSchedule_meets (μ := mem) (d := d+1) sites cap seed B hz hp
    (by omega) (hLinkEnd.trans (by omega : scratch ≤ lim.space)) hArena hArenaLink
    hSpace hSmall hFive hPassWord hB hBudget hZero' (fun i => ⟨hSeeds i,hSeedBound i⟩) hLinks'
  change Meets lim P 61 (d+1) [count,passes,links,dst] mem
    (selectorHighZetaScheduleTime count passes) _ at hZeta
  refine Ends.callTo hZeta ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hZetaOut,hOutside⟩
  change SameOutside mem out dst (count*(passes+1)) at hOutside
  refine ⟨hRet,hZetaOut,?_,hPow.congr ?_,?_⟩
  · intro b hb j hj
    change out (weightBase+b*(H+1)+b+j) = _
    have hOff : Outside dst (count*(passes+1)) (weightBase+b*(H+1)+b+j) := by
      have hRow := Nat.mul_le_mul_right (H+1) (show b+1 ≤ H+1 by omega)
      rw [Nat.add_mul,one_mul,← pow_two] at hRow
      rcases hDstWeights with h | h <;> unfold Outside <;> omega
    rw [hOutside _ hOff]
    exact hWeights b hb j hj
  · intro i hi
    rw [length_powList] at hi
    change i < walshRedistributionWeightBits H at hi
    change Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) at hDstPowers
    have hOff : Outside dst (count*(passes+1)) (powers+i) := by
      rcases hDstPowers with h | h <;> unfold Outside <;> omega
    exact hOutside _ hOff

  · intro z hz hArenaOff hWeightOff
    have hSeedOff : Outside dst count z := by
      rcases hArenaOff with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact (hOutside z hArenaOff).trans (hKeep z hz hSeedOff hWeightOff)

end APSPResearch

end

/-! ### merged from `OracleLightZetaPassInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaRead (j : ℕ) : Expr := M (M (v 1 +' (k 5 *' v 3 +' k j)))

private def zetaValue : Expr :=
  zetaRead 0 +' zetaRead 1 +' zetaRead 2 +' zetaRead 3 +' zetaRead 4

private def zetaStep : Stmt := .store (v 2 +' v 3) zetaValue ;; .set 3 (v 3 +' k 1)

private def zetaLoop : Stmt := .while (v 3 <' v 0) zetaStep

private theorem zetaRead_initialized {σ : State} {ready : Set ℤ}
    {j count links : ℕ} {ptr : ℕ → ℕ → ℕ}
    (hLinks : σ.loc 1 = links) (hIdx : 0 ≤ σ.loc 3) (hEnd : σ.loc 3 < count)
    (hJ : j < 5)
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, σ.mem (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    OracleNativeExpressionReads σ ready (zetaRead j) := by
  let i := σ.loc 3 |>.toNat
  have hi : (i : ℤ) = σ.loc 3 := Int.toNat_of_nonneg hIdx
  have hiLt : i < count := by omega
  have hOff : 5*i+j < 5*count := by omega
  have hCell := hL ((5*i+j : ℕ) : ℤ) (by positivity) (by exact_mod_cast hOff)
  have hAddr : ((links : ℤ)+(5*(i : ℤ)+(j : ℤ))).toNat = links+5*i+j := by
    omega
  have hCell' : (links : ℤ)+(5*(i : ℤ)+(j : ℤ)) ∈ ready := by
    push_cast at hCell
    simpa [add_assoc] using hCell
  simp only [zetaRead,OracleNativeExpressionReads,Expr.val,Op.eval,hLinks,← hi,hAddr]
  simp only [Nat.cast_ofNat]
  rw [hAddr,hMem i hiLt j hJ]
  exact ⟨⟨⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,hCell'⟩,hP i hiLt j hJ⟩

private theorem oracleLightZetaLoop_initialized
    {lim : Limits} {P : Program} {d time count links dst : ℕ}
    {a b : State} {ready : Set ℤ} {prog : Stmt}
    (ptr : ℕ → ℕ → ℕ)
    (h : Exec lim P d prog a b time) (he : prog = zetaLoop)
    (hLoc : a.loc 0 = count ∧ a.loc 1 = links ∧ a.loc 2 = dst)
    (hStart : 0 ≤ a.loc 3)
    (hSep : Apart dst count links (5*count))
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, a.mem (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d prog a b time ready final ∧
      SameOutside a.mem b.mem dst count ∧
      ∀ i : ℤ, a.loc 3 ≤ i → i < count → (dst : ℤ)+i ∈ final := by
  unfold zetaLoop at he
  induction h generalizing ready with
  | whileFalse hs hc =>
    cases he
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,SameOutside.refl,?_⟩
    intro i hi hEnd
    exact False.elim (hc (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hEnd))
  | @whileTrue depth a mid _ _ _ _ _ hs hc hStep hTail _ ih =>
    cases he
    have hEnd : a.loc 3 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hc
    let r := insert ((dst : ℤ)+a.loc 3) ready
    have hRead (j : ℕ) (hj : j < 5) := zetaRead_initialized hLoc.2.1 hStart hEnd hj hL hMem hP
    unfold zetaStep at hStep
    cases hStep with | seq hStore hInc =>
    cases hStore with | store hAddr hVal hSafe =>
    cases hInc with | set hInc =>
    have hAddrEq : (v 2 +' v 3).val a = (dst : ℤ)+a.loc 3 := by simp [Expr.val,Op.eval,hLoc.2.2]
    let next : State := ⟨Function.update a.loc 3 (a.loc 3+1),
      Function.update a.mem ((dst : ℤ)+a.loc 3).toNat (zetaValue.val a)⟩
    have hNext : next.loc 3 = a.loc 3+1 := by simp [next]
    have hLoc' : next.loc 0 = count ∧ next.loc 1 = links ∧ next.loc 2 = dst := by
      simpa [next,Function.update_of_ne] using hLoc
    have hMem' (i : ℕ) (hi : i < count) (k : ℕ) (hk : k < 5) :
        next.mem (links+5*i+k) = (ptr i k : ℤ) := by
      have hNe : links+5*i+k ≠ ((dst : ℤ)+a.loc 3).toNat := by
        rcases hSep with h | h <;> omega
      simp [next,Function.update_of_ne hNe,hMem i hi k hk]
    -- The output of the store extends the ready set by exactly one cell.
    have hL' : oracleLightDenseSpan r links (5*count : ℕ) :=
      fun i hi hj => Set.mem_insert_of_mem _ (hL i hi hj)
    have hP' : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ r :=
      fun i hi k hk => Set.mem_insert_of_mem _ (hP i hi k hk)
    have hLocTail : _ := hLoc'
    obtain ⟨final,hTailTrack,hOutside,hCells⟩ := ih (ready := r) rfl
      (by simpa [next,hAddrEq,Function.update_of_ne] using hLocTail)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      hL' (by simpa [next,hAddrEq,hLoc.2.2,Function.update_of_ne] using hMem') hP'
    have hTrack := OracleNativeInitializedExec.store (P := P) (d := depth) (r := ready)
      hAddr hVal hSafe ⟨trivial,trivial⟩
      (show OracleNativeExpressionReads a ready zetaValue from
        ⟨⟨⟨⟨hRead 0 (by decide),hRead 1 (by decide)⟩,hRead 2 (by decide)⟩,hRead 3 (by decide)⟩,
          hRead 4 (by decide)⟩)
    have hTrack' := hTrack
    rw [show insert ((v 2 +' v 3).val a) ready = r by rw [hAddrEq]] at hTrack'
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq hTrack' (.set hInc ⟨trivial,trivial⟩)) hTailTrack,?_,?_⟩
    · intro z hz
      refine (hOutside z hz).trans ?_
      have hNe : z ≠ ((dst : ℤ)+a.loc 3).toNat := by
        rcases hz with hz | hz <;> omega
      simp [Expr.val,Op.eval,hLoc.2.2,Function.update_of_ne hNe]
    · intro i hi hLt
      by_cases heq : i = a.loc 3
      · subst i
        exact hTailTrack.keeps (Set.mem_insert ..)
      · exact hCells i (by simp [Expr.val,Op.eval]; omega) hLt
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightZetaPass_initialized
    {lim : Limits} {P : Program} {d time count links dst : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ} (ptr : ℕ → ℕ → ℕ)
    (h : Exec lim P d selectorHighZetaPassBody ⟨frame [count,links,dst],μ⟩ out time)
    (hSep : Apart dst count links (5*count))
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, μ (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaPassBody
      ⟨frame [count,links,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count ∧ SameOutside μ out.mem dst count := by
  change Exec lim P d ((.set 3 (k 0) ;; zetaLoop) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d ((.set 3 (k 0) ;; zetaLoop) ;; .set 0 (k 0))
    ⟨frame [count,links,dst],μ⟩ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrack,hOutside,hSpan⟩ := oracleLightZetaLoop_initialized ptr hLoop rfl
    (by simp [frame,Expr.val,Function.update_of_ne]) (by simp [Expr.val]) hSep hL hMem hP
  refine ⟨final,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),?_,hOutside⟩
  intro i hi hEnd
  exact hSpan i (by simpa [Expr.val] using hi) hEnd

/-- The ranked links select either the previous layer or the shared
zero cell, so the earlier layer's initialized span suffices for all
five reads at each row. -/
theorem oracleLightZetaRankPass_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d time rows links src dst zeroCell : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (coord : I)
    (h : Exec lim P d selectorHighZetaPassBody ⟨frame [rows,links,dst],μ⟩ out time)
    (hSep : Apart dst rows links (5*rows))
    (hL : oracleLightDenseSpan ready links (5*rows : ℕ))
    (hMem : ∀ i : Fin rows, ∀ j : Fin 5,
      μ (links+5*i.val+j.val) = (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready src rows) (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaPassBody
      ⟨frame [rows,links,dst],μ⟩ out time ready final ∧ oracleLightDenseSpan final dst rows ∧
      SameOutside μ out.mem dst rows := by
  let ptr (i j : ℕ) := if hi : i < rows then
    if hj : j < 5 then highZetaRankAddress bases lookup coord src zeroCell ⟨i,hi⟩ ⟨j,hj⟩
    else zeroCell else zeroCell
  refine oracleLightZetaPass_initialized ptr h hSep hL ?_ ?_
  · intro i hi j hj
    simpa only [ptr,dif_pos hi,dif_pos hj] using hMem ⟨i,hi⟩ ⟨j,hj⟩
  · intro i hi j hj
    simp only [ptr,dif_pos hi,dif_pos hj]
    refine Fin.cases ?_ (fun child => ?_) (⟨j,hj⟩ : Fin 5)
    · simpa [highZetaRankAddress,Nat.cast_add] using
        hSrc (i : ℤ) (by positivity) (by exact_mod_cast hi)
    · simp only [highZetaRankAddress,Fin.cases_succ]
      split
      · rename_i hPrivate
        have := (lookup (Function.update (bases ⟨i,hi⟩) coord (some (highZetaLabel child)))).isLt
        push_cast
        exact hSrc _ (by positivity) (by exact_mod_cast this)
      · exact hZero

end APSPResearch

end

/-! ### merged from `OracleLightZetaScheduleInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaScheduleArgs : List Expr :=
  [v 0,v 2 +' (k 5 *' v 0 *' v 4),v 3 +' (v 0 *' (v 4 +' k 1))]

private def zetaScheduleLoop (pPass : ℕ) : Stmt :=
  .while (v 4 <' v 1) (.call pPass zetaScheduleArgs 5 ;; .set 4 (v 4 +' k 1))

private theorem oracleLightZetaScheduleLoop_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d pPass time rows links arena zeroCell : ℕ}
    {a b : State} {ready : Set ℤ} {prog : Stmt}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (schedule : List I)
    (hp : P[pPass]? = some selectorHighZetaPassBody)
    (h : Exec lim P d prog a b time) (hProg : prog = zetaScheduleLoop pPass)
    (hLoc : a.loc 0 = rows ∧ a.loc 1 = schedule.length ∧ a.loc 2 = links ∧ a.loc 3 = arena)
    (hStart : 0 ≤ a.loc 4) (hUpper : a.loc 4 ≤ schedule.length)
    (hApart : Apart arena (rows*(schedule.length+1)) links (5*rows*schedule.length))
    (hL : oracleLightDenseSpan ready links (5*rows*schedule.length : ℕ))
    (hMem : ∀ k (hk : k < schedule.length) (i : Fin rows) (j : Fin 5),
      a.mem (links+5*rows*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+rows*k) zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready (arena+rows*(a.loc 4).toNat : ℕ) rows)
    (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d prog a b time ready final ∧
      oracleLightDenseSpan final (arena+rows*schedule.length : ℕ) rows ∧
      SameOutside a.mem b.mem arena (rows*(schedule.length+1)) := by
  unfold zetaScheduleLoop at hProg
  induction h generalizing ready with
  | @whileFalse _ state _ _ hs hc =>
    cases hProg
    have hEnd : state.loc 4 = schedule.length := by
      change ¬ state.loc 4 < state.loc 1 at hc
      rw [hLoc.2.1] at hc
      omega
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,?_,SameOutside.refl⟩
    simpa only [hEnd,Int.toNat_natCast] using hSrc
  | @whileTrue depth a mid out _ _ _ _ hs hc hStep hTail _ ih =>
    cases hProg
    have hEnd : a.loc 4 < schedule.length := by
      change a.loc 4 < a.loc 1 at hc
      rwa [hLoc.2.1] at hc
    let k := (a.loc 4).toNat
    have hkCast : (k : ℤ) = a.loc 4 := Int.toNat_of_nonneg hStart
    have hk : k < schedule.length := by omega
    let layer := arena+rows*(k+1)
    let records := links+5*rows*k
    have hLayerEnd : layer+rows ≤ arena+rows*(schedule.length+1) := by
      have hh := Nat.mul_le_mul_left rows (show k+1+1 ≤ schedule.length+1 by omega)
      rw [Nat.mul_succ] at hh
      dsimp [layer]
      omega
    have hRecordsEnd : records+5*rows ≤ links+5*rows*schedule.length := by
      have hh := Nat.mul_le_mul_left (5*rows) (show k+1 ≤ schedule.length by omega)
      rw [Nat.mul_succ] at hh
      dsimp [records]
      omega
    have hApartRow : Apart layer rows records (5*rows) := by
      have hLoA : arena ≤ layer := Nat.le_add_right ..
      have hLoL : links ≤ records := Nat.le_add_right ..
      unfold Apart at *
      omega
    have hReadRecords : oracleLightDenseSpan ready records (5*rows : ℕ) := by
      intro i hi hEnd
      have hb : ((5*rows*k : ℕ) : ℤ)+i < ((5*rows*schedule.length : ℕ) : ℤ) := by
        have hh : 5*rows*k+5*rows ≤ 5*rows*schedule.length := by dsimp [records] at hRecordsEnd; omega
        have hCast : ((5*rows*k : ℕ) : ℤ)+((5*rows : ℕ) : ℤ) ≤ ((5*rows*schedule.length : ℕ) : ℤ) := by
          exact_mod_cast hh
        omega
      simpa only [records,Nat.cast_add,add_assoc] using
        hL (((5*rows*k : ℕ) : ℤ)+i) (by positivity) hb
    cases hStep with | seq hCall hInc =>
    cases hCall with | @call _ _ called _ _ _ _ passTime hSafe hCode hDepth hRun =>
    rw [hp,Option.some.injEq] at hCode
    cases hCode
    have hArgs : zetaScheduleArgs.map (·.val a) = [rows,records,layer] := by
      simp [zetaScheduleArgs,Expr.val,Op.eval,hLoc.1,hLoc.2.2.1,hLoc.2.2.2,
        records,layer,← hkCast,Nat.cast_add,Nat.cast_mul]
    rw [hArgs] at hRun
    obtain ⟨after,hPass,hNext,hFrame⟩ := oracleLightZetaRankPass_initialized
      bases lookup schedule[k] hRun hApartRow hReadRecords
      (by simpa only [records,Nat.add_assoc] using hMem k hk) hSrc hZero
    have hPass' : OracleNativeInitializedExec lim P (depth+1) selectorHighZetaPassBody
        ⟨frame (zetaScheduleArgs.map (·.val a)),a.mem⟩ called passTime ready after := by
      rw [hArgs]
      exact hPass
    have hCall' := OracleNativeInitializedExec.call (r := ready) (x := 5) hSafe
      (by simp [zetaScheduleArgs,OracleNativeExpressionReads]) hp hDepth hPass'
    cases hInc with | set hInc =>
    let next : State := ⟨Function.update (Function.update a.loc 5 (called.loc 0)) 4 (a.loc 4+1),called.mem⟩
    have hNewIdx : next.loc 4 = (k+1 : ℕ) := by simp [next,← hkCast,Nat.cast_add]
    have hNextLoc : next.loc 0 = rows ∧ next.loc 1 = schedule.length ∧
        next.loc 2 = links ∧ next.loc 3 = arena := by
      simpa [next,Function.update_of_ne] using hLoc
    have hOut (z : ℕ) (hz : Outside arena (rows*(schedule.length+1)) z) : Outside layer rows z := by
      have hLo : arena ≤ layer := Nat.le_add_right ..
      unfold Outside at *
      omega
    have hMem' (s : ℕ) (hs : s < schedule.length) (i : Fin rows) (j : Fin 5) :
        next.mem (links+5*rows*s+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[s] (arena+rows*s) zeroCell i j : ℤ) := by
      have hJ := j.isLt
      have hRow := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt i.isLt)
      rw [Nat.mul_succ] at hRow
      have hMul := Nat.mul_le_mul_left (5*rows) (show s+1 ≤ schedule.length by omega)
      rw [Nat.mul_succ] at hMul
      have hOff : Outside arena (rows*(schedule.length+1)) (links+5*rows*s+(5*i.val+j.val)) := by
        unfold Outside Apart at *
        omega
      exact (hFrame _ (hOut _ hOff)).trans (hMem s hs i j)
    have hLive := hPass.keeps
    obtain ⟨final,hTailTrack,hLast,hTailFrame⟩ := ih (ready := after) rfl
      (by simpa [next,Function.update_of_ne] using hNextLoc)
      (by simp [Expr.val,Op.eval]; omega)
      (by change next.loc 4 ≤ _; rw [hNewIdx]; omega)
      (fun i hi hj => hLive (hL i hi hj)) hMem'
      (by change oracleLightDenseSpan after (arena+rows*(next.loc 4).toNat : ℕ) rows
          rw [hNewIdx,Int.toNat_natCast]; exact hNext)
      (hLive hZero)
    exact ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩ (.seq hCall' (.set hInc ⟨trivial,trivial⟩)) hTailTrack,
      hLast,fun z hz => (hTailFrame z hz).trans (hFrame z (hOut z hz))⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hProg

theorem oracleLightZetaSchedule_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d pPass time rows links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (schedule : List I)
    (hp : P[pPass]? = some selectorHighZetaPassBody)
    (h : Exec lim P d (selectorHighZetaScheduleBody pPass) ⟨frame [rows,schedule.length,links,arena],μ⟩ out time)
    (hApart : Apart arena (rows*(schedule.length+1)) links (5*rows*schedule.length))
    (hL : oracleLightDenseSpan ready links (5*rows*schedule.length : ℕ))
    (hMem : ∀ k (hk : k < schedule.length) (i : Fin rows) (j : Fin 5),
      μ (links+5*rows*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+rows*k) zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready arena rows)
    (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaScheduleBody pPass)
      ⟨frame [rows,schedule.length,links,arena],μ⟩ out time ready final ∧
      oracleLightDenseSpan final (arena+rows*schedule.length : ℕ) rows ∧
      SameOutside μ out.mem arena (rows*(schedule.length+1)) := by
  change Exec lim P d ((.set 4 (k 0) ;; zetaScheduleLoop pPass) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d ((.set 4 (k 0) ;; zetaScheduleLoop pPass) ;; .set 0 (k 0))
    _ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrack,hLast,hFrame⟩ :=
    oracleLightZetaScheduleLoop_initialized bases lookup schedule hp hLoop rfl
      (by simp [frame,Expr.val,Function.update_of_ne]) (by simp [Expr.val])
      (by simp [Expr.val]) hApart hL hMem (by simpa [Expr.val] using hSrc) hZero
  exact ⟨final,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hLast,hFrame⟩

open Classical in
/-- The executed canonical zeta schedule produces both the exact
mathematical table and an initialized final layer. -/
theorem oracleLightCappedZetaSchedule_ends {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pPass links arena zeroCell : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (seed : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorHighZetaScheduleBody pPass))
    (hp : P[pPass]? = some selectorHighZetaPassBody) (hDepth : d < lim.depth) :
    let S := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin S => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let n := schedule.length
    links+5*S*n ≤ lim.space → arena+S*(n+1) ≤ lim.space →
    Apart arena (S*(n+1)) links (5*S*n) →
    (lim.space : ℤ) ≤ lim.word → (5*S : ℕ) ≤ lim.word →
    (5 : ℤ) ≤ lim.word → (n : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^n*B ≤ lim.word →
    (zeroCell < lim.space ∧ Outside arena (S*(n+1)) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin S, μ (arena+i.val) = seed (bases i) ∧ |seed (bases i)| ≤ B) →
    (∀ k (hk : k < n) (i : Fin S) (j : Fin 5),
      μ (links+5*S*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+S*k) zeroCell i j : ℤ)) →
    oracleLightDenseSpan ready links (5*S*n : ℕ) →
    oracleLightDenseSpan ready arena S → (zeroCell : ℤ) ∈ ready →
    ∃ out t final, t ≤ selectorHighZetaScheduleTime S n ∧
      OracleNativeInitializedExec lim P d (selectorHighZetaScheduleBody pPass)
        ⟨frame [S,n,links,arena],μ⟩ out t ready final ∧
      oracleLightDenseSpan final (arena+S*n : ℕ) S ∧
      (∀ i : Fin S, out.mem (arena+S*n+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
      SameOutside μ out.mem arena (S*(n+1)) := by
  intro S ranking bases fallback lookup schedule n hL hA hSep hSpace hSmall hConst hCount
    hB hBudget hZero hSeeds hLinks hLiveLinks hLiveSeed hLiveZero
  obtain ⟨body,hCode,out,t,hExec,hTime,hRet,hTable,hOutside⟩ :=
    selectorHighCappedZetaSchedule_meets sites cap seed B he hp hDepth hL hA hSep hSpace
      hSmall hConst hCount hB hBudget hZero hSeeds hLinks
  rw [he,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack,hLayer,_⟩ :=
    oracleLightZetaSchedule_initialized bases lookup schedule hp hExec hSep hLiveLinks
      hLinks hLiveSeed hLiveZero
  exact ⟨out,t,final,hTime,hTrack,hLayer,hTable,hOutside⟩

end APSPResearch

end

/-! ### merged from `OracleLightZetaSeedInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaSeedArgs : List Expr := [M (v 1 +' v 6),v 3,v 4,M (v 2 +' v 6)]

private def zetaSeedLoop (pRead : ℕ) : Stmt :=
  .while (v 6 <' v 0)
    ((.call pRead zetaSeedArgs 7 ;; .store (v 5 +' v 6) (v 7)) ;; .set 6 (v 6 +' k 1))

private theorem oracleLightZetaSeedLoop_initialized
    {lim : Limits} {P : Program} {d time pRead count orders values cutoff weight dst a H : ℕ}
    {start out : State} {ready : Set ℤ} {prog : Stmt}
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (h : Exec lim P d prog start out time) (he : prog = zetaSeedLoop pRead)
    (hLoc : start.loc 0 = count ∧ start.loc 1 = orders ∧ start.loc 2 = values ∧
      start.loc 3 = cutoff ∧ start.loc 4 = weight ∧ start.loc 5 = dst)
    (hIndex : 0 ≤ start.loc 6) (hat : a ≤ cutoff)
    (hSep : Apart dst count orders count)
    (hO : oracleLightDenseSpan ready orders count) (hV : oracleLightDenseSpan ready values count)
    (hW : oracleLightDenseSpan ready ((weight : ℤ)+a) ((H : ℤ)-a+1))
    (hOrd : ∀ i < count, start.mem (orders+i) ≤ H) :
    ∃ final, OracleNativeInitializedExec lim P d prog start out time ready final ∧
      SameOutside start.mem out.mem dst count ∧
      ∀ i : ℤ, start.loc 6 ≤ i → i < count → (dst : ℤ)+i ∈ final := by
  unfold zetaSeedLoop at he
  induction h generalizing ready with
  | @whileFalse _ σ _ _ hs hc =>
    cases he
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,SameOutside.refl,?_⟩
    intro i hi hEnd
    exact False.elim (hc (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hEnd))
  | @whileTrue depth σ mid _ _ _ _ _ hs hc hStep hTail _ ih =>
    cases he
    have hEnd : σ.loc 6 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hc
    let i := (σ.loc 6).toNat
    have hIC : (i : ℤ) = σ.loc 6 := Int.toNat_of_nonneg hIndex
    have hi : i < count := by omega
    have hO' := hO (σ.loc 6) hIndex hEnd
    have hV' := hV (σ.loc 6) hIndex hEnd
    have hAddr : ((orders : ℤ)+σ.loc 6).toNat = orders+i := by omega
    cases hStep with | seq hJob hTick =>
    cases hJob with | seq hCall hStore =>
    cases hCall with | @call _ _ called _ _ _ _ work hSafe hCode hDepth hRun =>
    rw [hr,Option.some.injEq] at hCode
    cases hCode
    have hKeepRead : OracleNativeInitializedExec lim P (depth+1) selectorHighRedistributionWeightReadBody
        ⟨frame (zetaSeedArgs.map (·.val σ)),σ.mem⟩ called work ready ready := by
      apply selectorHighRedistributionWeightRead_initialized hRun
      simp only [zetaSeedArgs,List.map_cons,List.map_nil,frame,List.getD_cons_succ,List.getD_cons_zero,
        Expr.val,Op.eval,hLoc.2.1,hLoc.2.2.2.1,hLoc.2.2.2.2.1,hAddr]
      intro hCut
      have hLo : (0 : ℤ) ≤ σ.mem (orders+i)-a := by omega
      have hHi : σ.mem (orders+i)-(a : ℤ) < (H : ℤ)-a+1 := by have := hOrd i hi; omega
      convert hW _ hLo hHi using 1
      omega
    have hCall' := OracleNativeInitializedExec.call (x := 7) (r := ready) hSafe
      (by
        intro e he
        simp only [zetaSeedArgs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,hLoc.2.1] using hO'⟩
        · trivial
        · trivial
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,hLoc.2.2.1] using hV'⟩)
      hr hDepth hKeepRead
    have hMemEq : called.mem = σ.mem := by
      unfold selectorHighRedistributionWeightReadBody at hRun
      cases hRun with
      | iteTrue _ _ h => cases h; rfl
      | iteFalse _ _ h => cases h; rfl
    cases hStore with | store hsAddr hsVal hsBound =>
    cases hTick with | set hTick =>
    let nextReady := insert ((dst : ℤ)+σ.loc 6) ready
    have hDstAddr : (v 5 +' v 6).val ⟨Function.update σ.loc 7 (called.loc 0),called.mem⟩ =
        (dst : ℤ)+σ.loc 6 := by simp [Expr.val,Op.eval,hLoc.2.2.2.2.2,Function.update_of_ne]
    have hStore' := OracleNativeInitializedExec.store (P := P) (d := depth) (r := ready)
      hsAddr hsVal hsBound ⟨trivial,trivial⟩ trivial
    rw [show insert _ ready = nextReady by rw [hDstAddr]] at hStore'
    have hO'' : oracleLightDenseSpan nextReady orders count :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hO j hj hJ)
    have hV'' : oracleLightDenseSpan nextReady values count :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hV j hj hJ)
    have hW' : oracleLightDenseSpan nextReady ((weight : ℤ)+a) ((H : ℤ)-a+1) :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hW j hj hJ)
    have hStable (z : ℕ) (hz : Outside dst count z) :
        Function.update called.mem ((dst : ℤ)+σ.loc 6).toNat (called.loc 0) z = σ.mem z := by
      have hNe : z ≠ ((dst : ℤ)+σ.loc 6).toNat := by
        rcases hz with hz | hz <;> omega
      rw [Function.update_of_ne hNe,hMemEq]
    obtain ⟨final,hTail,hKeep,hSpan⟩ := ih (ready := nextReady) rfl
      (by simpa [Function.update_of_ne,Expr.val,Op.eval] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      hO'' hV'' hW' (by
        intro j hj
        have hz : Outside dst count (orders+j) := by unfold Outside Apart at *; omega
        simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc.2.2.2.2.2,hMemEq]
          using (hStable _ hz).trans_le (hOrd j hj))
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.seq hCall' hStore') (.set hTick ⟨trivial,trivial⟩)) hTail,?_,?_⟩
    · intro z hz
      exact (hKeep z hz).trans (by simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc.2.2.2.2.2] using hStable z hz)
    · intro j hj hJ
      by_cases heq : j = σ.loc 6
      · subst j
        exact hTail.keeps (Set.mem_insert ..)
      · exact hSpan j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hJ
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightZetaSeedSweep_initialized
    {lim : Limits} {P : Program} {d time pRead count orders values cutoff weight dst a H : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (h : Exec lim P d (selectorHighRedistributionSeedSweepBody pRead)
      ⟨frame [count,orders,values,cutoff,weight,dst],μ⟩ out time)
    (hat : a ≤ cutoff) (hSep : Apart dst count orders count)
    (hO : oracleLightDenseSpan ready orders count) (hV : oracleLightDenseSpan ready values count)
    (hW : oracleLightDenseSpan ready ((weight : ℤ)+a) ((H : ℤ)-a+1))
    (hOrd : ∀ i < count, μ (orders+i) ≤ H) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighRedistributionSeedSweepBody pRead)
      ⟨frame [count,orders,values,cutoff,weight,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count ∧ SameOutside μ out.mem dst count := by
  change Exec lim P d ((.set 6 (k 0) ;; zetaSeedLoop pRead) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d
    ((.set 6 (k 0) ;; zetaSeedLoop pRead) ;; .set 0 (k 0)) _ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrace,hKeep,hSpan⟩ := oracleLightZetaSeedLoop_initialized hr hLoop rfl
    (by simp [frame,Function.update_of_ne]) (by simp [Expr.val]) hat hSep hO hV hW hOrd
  refine ⟨final,.seq (.seq (.set hInit trivial) hTrace) (.set hRet trivial),?_,hKeep⟩
  intro j hj hEnd
  exact hSpan j (by simpa [Expr.val] using hj) hEnd

/-- Track both native calls of the seed entry through the actual call frames. -/
theorem oracleLightLCMSeedEntry_initialized
    {lim : Limits} {suffix : Program}
    {d time n H powers scratch weightBase count orders values cutoff a dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim (oracleLightLCMSeedEntryProcedures ++ suffix) d oracleLightLCMSeedEntryBody
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
        cutoff,a,dst],μ⟩ out time)
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepthBound : d+4 < lim.depth)
    (hFree : scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space)
    (hPowersFits : powers+walshRedistributionWeightBits H ≤ scratch)
    (hWeightsFit : weightBase+(H+1)^2 ≤ scratch)
    (hWeightPow : Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hTable : Seg μ powers (powList 2 (walshRedistributionWeightBits H)))
    (hat : a ≤ cutoff) (haH : a ≤ H)
    (hOrders : orders+count ≤ scratch)
    (hOrdersWeights : Apart orders count weightBase ((H+1)^2))
    (hDstOrders : Apart dst count orders count)
    (hPowers : oracleLightDenseSpan ready powers (walshRedistributionWeightBits H))
    (hO : oracleLightDenseSpan ready orders count)
    (hV : oracleLightDenseSpan ready values count)
    (hOrd : ∀ i < count, μ (orders+i) ≤ H) :
    ∃ final, OracleNativeInitializedExec lim (oracleLightLCMSeedEntryProcedures ++ suffix)
      d oracleLightLCMSeedEntryBody
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
        cutoff,a,dst],μ⟩ out time ready final ∧ oracleLightDenseSpan final dst count := by
  let P := oracleLightLCMSeedEntryProcedures ++ suffix
  let rest : Program := [selectorHighRedistributionWeightReadBody,
    selectorHighRedistributionSeedSweepBody 57,oracleLightLCMSeedEntryBody] ++ suffix
  have hP : P = oracleLightLCMWeightSweepProcedures ++ rest := List.append_assoc _ _ _
  have hr : P[57]? = some selectorHighRedistributionWeightReadBody := rfl
  unfold oracleLightLCMSeedEntryBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hSetup := oracleLightLCMWeightSweep_meets (suffix := rest) (d := d+1)
    hn hH (by omega) hFree hPowersFits hWeightsFit hWeightPow hSpace hWord hTable
  rw [← hP] at hSetup
  have hSetupPost := oracleLightNativeCall_post
    (by simpa [Expr.val,frame] using hSetup) hFirst
  have hKeep := hSetupPost.2.2.2
  cases hFirst with | call hSafe hProc hDepth hBody =>
  have hCode : P[56]? = some oracleLightLCMWeightSweepBody := rfl
  rw [hCode,Option.some.injEq] at hProc
  subst hProc
  rw [show oracleLightLCMSeedEntryProcedures ++ suffix = _ from hP] at hBody
  simp only [List.map_cons,List.map_nil,Expr.val,frame] at hBody
  have hWeightRun := hBody
  obtain ⟨middle,hWeight,hRows,_⟩ := oracleLightLCMWeightSweep_initialized hWeightRun hPowers
  rw [← hP] at hWeight
  have hRow : oracleLightDenseSpan middle
      (((weightBase+a*(H+1) : ℕ) : ℤ)+a) ((H : ℤ)-a+1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub haH] using hRows a haH
  cases hSecond with | call hSafe' hProc' hDepth' hBody' =>
  have hSeedCode : P[58]? = some (selectorHighRedistributionSeedSweepBody 57) := rfl
  rw [hSeedCode,Option.some.injEq] at hProc'
  subst hProc'
  simp [Expr.val,Op.eval,frame,Function.update_of_ne] at hBody'
  have hSeedRun := hBody'
  have hOrd' : ∀ i < count, _ := fun i hi =>
    (hKeep (orders+i) ⟨by omega, by unfold Apart Outside at *; omega⟩).trans_le (hOrd i hi)
  obtain ⟨final,hSeed,hDst,_⟩ := oracleLightZetaSeedSweep_initialized hr hSeedRun hat hDstOrders
    (fun _ hj hk => hWeight.keeps (hO _ hj hk)) (fun _ hj hk => hWeight.keeps (hV _ hj hk))
    hRow hOrd'
  refine ⟨final,.seq (.call (r' := middle) hSafe ?_ hCode hDepth ?_) (.call (r := middle) (r' := final) hSafe' ?_ hSeedCode hDepth' ?_),hDst⟩
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame] using hWeight
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,Op.eval,frame,Function.update_of_ne] using hSeed

open Classical in
theorem oracleLightLCMCappedSeedZeta_initialized {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst links zeroCell : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (hn : 0 < n) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    H ≤ 6*(Nat.log 2 n+1) →
    d+5 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready values count →
    oracleLightDenseSpan ready links (5*count*passes : ℕ) → (zeroCell : ℤ) ∈ ready →
    ∃ out time final,
      time ≤ oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40 ∧
      OracleNativeInitializedExec lim (oracleLightLCMSeedZetaProcedures ++ suffix) d
        oracleLightLCMSeedZetaBody
        ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
          t,a,dst,passes,links],μ⟩ out time ready final ∧
      oracleLightDenseSpan final (dst+count*passes : ℕ) count ∧
      (∀ i : Fin count, out.mem (dst+count*passes+i.val) =
        (alignedCappedZetaTable sites cap seed).get i) ∧
      (∀ z < scratch, Outside dst (count*(passes+1)) z →
        Outside weightBase ((H+1)^2) z → out.mem z = μ z) := by
  intro count H baseline ranking leaf seed fallback lookup schedule passes hH hDepth hFree hPowers
    hWeightBase hWeightPow hSpace hWord hTable hat haH hT hOrders hValues hDst hOrdersWeights
    hValuesWeights hDstOrders hDstValues hDstWeights hDstPowers hInputs hLinkEnd hArena
    hArenaLink hWeightLink hSmall hFive hPassWord hB hBudget hZero hSeedBound hLinks
    hLivePowers hLiveOrders hLiveValues hLiveLinks hLiveZero
  let P := oracleLightLCMSeedZetaProcedures ++ suffix
  let rest : Program := [selectorHighZetaPassBody,selectorHighZetaScheduleBody 60,
    oracleLightLCMSeedZetaBody] ++ suffix
  have he : P[62]? = some oracleLightLCMSeedZetaBody := rfl
  have hs : P[59]? = some oracleLightLCMSeedEntryBody := rfl
  have hz : P[61]? = some (selectorHighZetaScheduleBody 60) := rfl
  have hp : P[60]? = some selectorHighZetaPassBody := rfl
  have hP : oracleLightLCMSeedZetaProcedures ++ suffix = oracleLightLCMSeedEntryProcedures ++ rest :=
    List.append_assoc _ _ _
  have hFull := oracleLightLCMCappedSeedZeta_meets (suffix := suffix) (μ := μ) (d := d)
    sites cap query observe B hn hH hDepth hFree hPowers hWeightBase hWeightPow hSpace hWord
    hTable hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights hDstOrders hDstValues
    hDstWeights hDstPowers hInputs hLinkEnd hArena hArenaLink hWeightLink hSmall hFive hPassWord
    hB hBudget hZero hSeedBound hLinks
  obtain ⟨body,hCode,out,time,hRun,hTime,_,hResult,_,_,hFrame⟩ := hFull
  rw [he,Option.some.injEq] at hCode
  subst hCode
  have hRange : count ≤ count*(passes+1) := Nat.le_mul_of_pos_right _ (by positivity)
  have hShort (start len : ℕ) (h : Apart dst (count*(passes+1)) start len) :
      Apart dst count start len := by
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hFirst := oracleLightLCMCappedSeedEntry_meets (suffix := rest) (μ := μ) (d := d+1)
    sites cap query observe hn hH (by omega) hFree hPowers hWeightBase hWeightPow hSpace hWord hTable
    hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights hDstOrders hDstValues
    (hShort _ _ hDstWeights) (hShort _ _ hDstPowers) hInputs
  rw [← hP] at hFirst
  unfold oracleLightLCMSeedZetaBody at hRun ⊢
  cases hRun with | seq hFirstRun hSecondRun =>
  have hSeedPost := oracleLightNativeCall_post (by simpa [Expr.val,frame] using hFirst) hFirstRun
  have hKeep := hSeedPost.2.2.2.2
  cases hFirstRun with | call hSafe hProc hD hBody =>
  rw [hs,Option.some.injEq] at hProc
  subst hProc
  rw [hP] at hBody
  simp only [List.map_cons,List.map_nil,Expr.val,frame] at hBody
  have hOrd (i : ℕ) (hi : i < count) : μ (orders+i) ≤ (H : ℤ) := by
    rw [(hInputs ⟨i,hi⟩).1]
    have hCard : H+baseline = Fintype.card I := by
      simpa only [H,baseline,Fintype.card_coe] using alignedPrivateOrdinary_card_add query
    have hLeaf := Finset.card_le_univ (ordinaryLeafSites (leaf ⟨i,hi⟩))
    exact_mod_cast (show (ordinaryLeafSites (leaf ⟨i,hi⟩)).card-baseline ≤ H by omega)
  obtain ⟨middle,hSeed,hReadySeed⟩ := oracleLightLCMSeedEntry_initialized hBody hn hH
    (by omega) hFree hPowers hWeightBase hWeightPow hSpace hWord hTable hat haH hOrders
    hOrdersWeights hDstOrders hLivePowers hLiveOrders hLiveValues hOrd
  rw [← hP] at hSeed
  cases hSecondRun with | call hSafe' hProc' hD' hBody' =>
  rw [hz,Option.some.injEq] at hProc'
  subst hProc'
  simp [-Nat.cast_sum, -List.length_reverse, Expr.val,frame,Function.update_of_ne] at hBody'
  have hLinks' := fun (k : ℕ) (hk : k < passes) (i : Fin count) (j : Fin 5) =>
    have hrow : 5*i.val+j.val < 5*count := by have := i.isLt; have := j.isLt; omega
    have hLayer := Nat.mul_le_mul_left (5*count) (show k+1 ≤ passes by omega)
    have hLayer' : 5*count*k+5*count ≤ 5*count*passes := by
      simpa only [Nat.mul_add,Nat.mul_one] using hLayer
    have hEnd : links+5*count*k+(5*i.val+j.val) < links+5*count*passes := by omega
    have hOff : Outside weightBase ((H+1)^2) (links+5*count*k+(5*i.val+j.val)) := by
      rcases hWeightLink with h | h <;> unfold Outside <;> omega
    (hKeep (links+5*count*k+(5*i.val+j.val)) (by omega)
      (by rcases hArenaLink with h | h <;> unfold Outside <;> omega)
      (by simpa only [H,Fintype.card_coe] using hOff)).trans (hLinks k hk i j)
  obtain ⟨final,hZeta,hLayer,_⟩ := oracleLightZetaSchedule_initialized leaf lookup schedule
    hp hBody' hArenaLink (fun _ hj hk => hSeed.keeps (hLiveLinks _ hj hk)) hLinks'
    hReadySeed (hSeed.keeps hLiveZero)
  refine ⟨_,_,final,hTime,.seq
    (.call (r' := middle) hSafe ?_ hs hD ?_)
    (.call (r := middle) (r' := final) hSafe' ?_ hz hD' ?_),hLayer,hResult,hFrame⟩
  · simp [OracleNativeExpressionReads]
  · exact hSeed
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame,Function.update_of_ne] using hZeta

end APSPResearch

end

/-! ### merged from `OracleLightHighDictionaryObservation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read the two dictionary entries at the same capped rank. The context
contains the bases of the left and right dictionaries. -/
def oracleLightHighObservationBody : Stmt :=
  .store (v 2) (M (M (v 0) +' v 1) *' M (M (v 0 +' k 1) +' v 1)) ;;
  .set 0 (k 0)

theorem oracleLightHighObservation_meets
    {lim : Limits} {P : Program} {d entry ctx left right i dst : ℕ} {μ : ℕ → ℤ}
    {u v : ℤ}
    (he : P[entry]? = some oracleLightHighObservationBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : ctx+2 ≤ lim.space) (hLeft : left+i < lim.space)
    (hRight : right+i < lim.space) (hDst : dst < lim.space)
    (hl : μ ctx = left) (hr : μ (ctx+1) = right)
    (hu : μ (left+i) = u) (hv : μ (right+i) = v)
    (huW : |u| ≤ lim.word) (hvW : |v| ≤ lim.word) (hProd : |u*v| ≤ lim.word) :
    Meets lim P entry d [ctx,i,dst] μ 45
      (fun ret out => ret = 0 ∧ out dst = u*v ∧ SameOutside μ out dst 1) := by
  have hc : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hx : ((left : ℤ)+i).toNat = left+i := by omega
  have hy : ((right : ℤ)+i).toNat = right+i := by omega
  have huLim := abs_le.mp huW
  have hvLim := abs_le.mp hvW
  have hpLim := abs_le.mp hProd
  apply Meets.of_body he
  unfold oracleLightHighObservationBody
  light_store dst (u*v) using hc,hx,hy,hl,hr,hu,hv
  refine Ends.setTo 0 ⟨rfl,by simp,?_⟩ (by light_side) (by light_time)
  intro j hj
  exact Function.update_of_ne (by unfold Outside at hj; omega) _ _

open Classical in
/-- Assemble the scalar observations in the exact capped order consumed by
the seed writer. Both dictionary arrays and the context are preserved. -/
theorem oracleLightHighDictionaryObservation_meets
    {I G : Type} [Fintype I] [LinearOrder I] {L : ℕ}
    {lim : Limits} {P : Program} {d entry pJob ctx left right dst fr : ℕ} {μ : ℕ → ℤ}
    (position : (Fin L ⊕ Fin L) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (A B : WalshOperandWords L → ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hj : P[pJob]? = some oracleLightHighObservationBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hl : μ ctx = left) (hr : μ (ctx+1) = right) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let u := fun j : Fin count => highWalshLeftDictionary A ((rank.symm j).val ∘ position)
    let v := fun j : Fin count => highWalshRightDictionary B ((rank.symm j).val ∘ position)
    left+count ≤ fr → right+count ≤ fr → dst+count ≤ fr →
    Apart dst count ctx 2 → Apart dst count left count → Apart dst count right count →
    (∀ j : Fin count, μ (left+j.val) = u j ∧ μ (right+j.val) = v j ∧
      |u j| ≤ lim.word ∧ |v j| ≤ lim.word ∧ |u j*v j| ≤ lim.word) →
    Meets lim P entry d [count,dst,1,ctx] μ (walshDenseSweepTime count 45)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ j : Fin count, out (dst+j.val) = u j*v j) ∧
        ∀ i < fr, Outside dst count i → out i = μ i) := by
  intro count rank u v hLeft hRight hDst hDC hDL hDR hInput
  let value (j : ℕ) := if h : j < count then u ⟨j,h⟩ * v ⟨j,h⟩ else 0
  refine (walshDenseSweep_meets (fun j _ => value j) (fun _ => True) he hDepth hSpace hFr
    (by simpa only [Nat.mul_one] using hDst) (by decide) (by omega)
    (fun _ _ _ => trivial) (tick := 45) ?_).mono le_rfl ?_
  · intro i hi mem hKeep
    have hMem (z : ℕ) (hz : z < fr) (hoff : Outside dst count z) : mem z = μ z :=
      hKeep z hz (by simpa only [Nat.mul_one]) trivial
    obtain ⟨hu,hv,huW,hvW,hProd⟩ := hInput ⟨i,hi⟩
    have hc : mem ctx = (left : ℤ) :=
      (hMem _ (by omega) (by unfold Apart Outside at *; omega)).trans hl
    have hc' : mem (ctx+1) = (right : ℤ) :=
      (hMem _ (by omega) (by unfold Apart Outside at *; omega)).trans hr
    have hU : mem (left+i) = u ⟨i,hi⟩ :=
      (hMem _ (by omega) (by unfold Apart Outside at *; omega)).trans hu
    have hV : mem (right+i) = v ⟨i,hi⟩ :=
      (hMem _ (by omega) (by unfold Apart Outside at *; omega)).trans hv
    have hJob := oracleLightHighObservation_meets (d := d+1) (dst := dst+i) hj
      hSpace hOne (by omega) (by omega) (by omega) (by omega) hc hc' hU hV huW hvW hProd
    simp only [Nat.mul_one] at *
    refine hJob.mono le_rfl ?_
    rintro ret out ⟨_,hValue,hFrame⟩
    constructor
    · intro f hf
      have : f = 0 := by omega
      subst f
      simpa only [value,dif_pos hi,Nat.add_zero] using hValue
    · exact fun z _ hz _ => hFrame z hz
  · rintro ret out ⟨hRet,hValue,hKeep⟩
    refine ⟨hRet,fun j => ?_,fun i hi ho => hKeep i hi (by simpa only [Nat.mul_one]) trivial⟩
    simpa only [value,dif_pos j.isLt,Nat.mul_one,Nat.add_zero] using hValue j.val j.isLt 0 (by decide)

theorem oracleLightHighObservationSweep_initialized
    {lim : Limits} {P : Program} {d time pJob ctx left right dst count : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hj : P[pJob]? = some oracleLightHighObservationBody)
    (h : Exec lim P d (walshDenseSweepBody pJob) ⟨frame [count,dst,1,ctx],μ⟩ out time)
    (hl : μ ctx = left) (hr : μ (ctx+1) = right)
    (hCtx : oracleLightDenseSpan ready ctx 2)
    (hLeft : oracleLightDenseSpan ready left count)
    (hRight : oracleLightDenseSpan ready right count)
    (hApart : Apart dst count ctx 2) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepBody pJob)
      ⟨frame [count,dst,1,ctx],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count ∧ out.mem ctx = left ∧ out.mem (ctx+1) = right := by
  let Inv (mem : ℕ → ℤ) := mem ctx = (left : ℤ) ∧ mem (ctx+1) = (right : ℤ)
  obtain ⟨final,hTrace,hInv,hRows⟩ := walshDenseSweep_initialized Inv hj h (by
    intro i mem next work live hi hi' hLive hMem hRun
    have hCount : i < (count : ℤ) := by simpa [frame] using hi'
    have hFrame : (frame [↑count,↑dst,1,↑ctx] : ℕ → ℤ) 1 +
        i * (frame [↑count,↑dst,1,↑ctx] : ℕ → ℤ) 2 = (dst : ℤ)+i := by simp [frame]
    have hRun' : Exec lim P (d+1) oracleLightHighObservationBody
      ⟨frame [ctx,i,(dst : ℤ)+i],mem⟩ next work := by simpa [frame] using hRun
    clear hRun
    unfold oracleLightHighObservationBody at hRun'
    cases hRun' with | seq hStore hRet =>
    cases hStore with | store hs hv ha =>
    cases hRet with | set he =>
    have hLoad : OracleNativeExpressionReads ⟨frame [ctx,i,(dst : ℤ)+i],mem⟩ live
        (M (M (v 0) +' v 1) *' M (M (v 0 +' k 1) +' v 1)) := by
      have h0 : (ctx : ℤ) ∈ live := hLive (by simpa using hCtx 0 (by decide) (by decide))
      have h1 : (ctx : ℤ)+1 ∈ live := hLive (hCtx 1 (by decide) (by decide))
      have h2 := hLive (hLeft i hi hCount)
      have h3 := hLive (hRight i hi hCount)
      simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,
        show ((ctx : ℤ)+1).toNat = ctx+1 by omega,hMem.1,hMem.2,h0,h1,h2,h3]
    let after := insert ((dst : ℤ)+i) live
    have hC0 : ctx ≠ ((dst : ℤ)+i).toNat := by unfold Apart at hApart; omega
    have hC1 : ctx+1 ≠ ((dst : ℤ)+i).toNat := by unfold Apart at hApart; omega
    refine ⟨after,?_,?_,?_⟩
    · simpa [frame,oracleLightHighObservationBody] using (OracleNativeInitializedExec.seq (.store hs hv ha trivial hLoad) (.set he trivial) :
        OracleNativeInitializedExec lim P (d+1) oracleLightHighObservationBody
        ⟨frame [ctx,i,(dst : ℤ)+i],mem⟩ _ _ live after)
    · intro j hj hJ
      change j < (1 : ℤ) at hJ
      have : j = 0 := by omega
      subst j
      rw [hFrame,add_zero]
      exact Set.mem_insert _ _
    · change Inv (Function.update mem ((dst : ℤ)+i).toNat _)
      exact ⟨(Function.update_of_ne hC0 _ _).trans hMem.1,
        (Function.update_of_ne hC1 _ _).trans hMem.2⟩) ⟨hl,hr⟩
  refine ⟨final,hTrace,?_,hInv⟩
  intro i hi hI
  have hRow := hRows i hi (by simpa [frame] using hI) 0 (by decide) (by simp [frame])
  simpa [frame] using hRow

/-- Materialize observations into the seed writer's value span before
running the existing seed and zeta calls. -/
def oracleLightHighObservedZetaBody : Stmt :=
  .call 64 [v 5,v 7,k 1,v 13] 14 ;;
  .call 62 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 0

def oracleLightHighObservedZetaProcedures : Program :=
  oracleLightLCMSeedZetaProcedures ++
    [oracleLightHighObservationBody, walshDenseSweepBody 63, oracleLightHighObservedZetaBody]

open Classical in
theorem oracleLightHighObservedZeta_initialized {I G : Type} [Fintype I] [LinearOrder I] {L : ℕ}
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst links zeroCell ctx left right : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (position : (Fin L ⊕ Fin L) ≃ I) (A D : WalshOperandWords L → ℤ)
    (query : I → Option (Bool × Bool)) (B : ℤ)
    (hn : 0 < n) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let u := fun word : I → Option (Bool × Bool) => highWalshLeftDictionary A (word ∘ position)
    let v := fun word : I → Option (Bool × Bool) => highWalshRightDictionary D (word ∘ position)
    let observe := fun word => u word * v word
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    H ≤ 6*(Nat.log 2 n+1) →
    d+6 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) →
    ctx+2 ≤ scratch → left+count ≤ scratch → right+count ≤ scratch →
    Apart values count ctx 2 → Apart values count left count → Apart values count right count →
    Apart values count powers (walshRedistributionWeightBits H) →
    Apart values count orders count → Apart values count links (5*count*passes) →
    Outside values count zeroCell → μ ctx = (left : ℤ) → μ (ctx+1) = (right : ℤ) →
    (∀ j : Fin count, μ (left+j.val) = u (leaf j) ∧ μ (right+j.val) = v (leaf j) ∧
      |u (leaf j)| ≤ lim.word ∧ |v (leaf j)| ≤ lim.word ∧ |observe (leaf j)| ≤ lim.word) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready ctx 2 → oracleLightDenseSpan ready left count →
    oracleLightDenseSpan ready right count →
    oracleLightDenseSpan ready links (5*count*passes : ℕ) → (zeroCell : ℤ) ∈ ready →
    ∃ out time final,
      time ≤ walshDenseSweepTime count 45 +
        (oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40) + 50 ∧
      OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures ++ suffix) d
        oracleLightHighObservedZetaBody
        ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
          t,a,dst,passes,links,ctx],μ⟩ out time ready final ∧
      oracleLightDenseSpan final (dst+count*passes : ℕ) count ∧
      (∀ i : Fin count, out.mem (dst+count*passes+i.val) =
        (alignedCappedZetaTable sites cap seed).get i) := by
  intro count H baseline ranking leaf u v observe seed fallback lookup schedule passes hH hDepth hFree
    hPowers hWeightBase hWeightPow hSpace hWord hTable hat haH hT hOrders hValues hDst
    hOrdersWeights hValuesWeights hDstOrders hDstValues hDstWeights hDstPowers
    hCtx hLeft hRight hVC hVL hVR hVP hVO hVLinks hVZero hl hr hDict hOrdersRead
    hLinkEnd hArena hArenaLink hWeightLink hSmall hFive hPassWord hB hBudget hZero hSeedBound
    hLinks hLivePowers hLiveOrders hLiveCtx hLiveLeft hLiveRight hLiveLinks hLiveZero
  let P := oracleLightHighObservedZetaProcedures ++ suffix
  let rest := [oracleLightHighObservationBody, walshDenseSweepBody 63,
    oracleLightHighObservedZetaBody] ++ suffix
  have hP : oracleLightHighObservedZetaProcedures ++ suffix =
      oracleLightLCMSeedZetaProcedures ++ rest := List.append_assoc _ _ _
  have he : P[64]? = some (walshDenseSweepBody 63) := rfl
  have hj : P[63]? = some oracleLightHighObservationBody := rfl
  have hz : P[62]? = some oracleLightLCMSeedZetaBody := rfl
  have hScratch : scratch ≤ lim.space := by omega
  have hObs := oracleLightHighDictionaryObservation_meets (d := d+1) position sites cap A D
    he hj (by omega) hSpace (by omega) hScratch hCtx hl hr hLeft hRight hValues hVC hVL hVR hDict
  obtain ⟨body,hCode,mid,work,hRun,hWork,_,hObserved,hKeep⟩ := hObs
  rw [he,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨next,hObsTrace,hReady,_,_⟩ := oracleLightHighObservationSweep_initialized hj hRun hl hr
    hLiveCtx hLiveLeft hLiveRight hVC
  have hOutside (base len j : ℕ) (hA : Apart values count base len) (hi : j < len) :
      Outside values count (base+j) := by unfold Apart Outside at *; omega
  have hTable' : Seg mid.mem powers (powList 2 (walshRedistributionWeightBits H)) := by
    apply hTable.congr
    intro i hi
    rw [length_powList] at hi
    exact hKeep _ (by omega) (hOutside _ _ _ hVP hi)
  have hInputs' (j : Fin count) :
      mid.mem (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      mid.mem (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word :=
    ⟨(hKeep _ (by have := j.isLt; omega) (hOutside _ _ _ hVO j.isLt)).trans (hOrdersRead j).1,
      hObserved j,(hDict j).2.2.2.2,(hOrdersRead j).2⟩
  have hZero' : zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ mid.mem zeroCell = 0 :=
    ⟨hZero.1,hZero.2.1,hZero.2.2.1,(hKeep zeroCell hZero.1 hVZero).trans hZero.2.2.2⟩
  have hLinks' (k : ℕ) (hk : k < passes) (i : Fin count) (j : Fin 5) :
      mid.mem (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ) := by
    have hrow : 5*i.val+j.val < 5*count := by have := i.isLt; have := j.isLt; omega
    have hLayer := Nat.mul_le_mul_left (5*count) (show k+1 ≤ passes by omega)
    rw [Nat.mul_add,Nat.mul_one] at hLayer
    have hOff : 5*count*k+(5*i.val+j.val) < 5*count*passes := by omega
    exact (hKeep _ (by omega) (by rw [Nat.add_assoc]; exact hOutside _ _ _ hVLinks hOff)).trans
      (hLinks k hk i j)
  obtain ⟨out,time,final,hTime,hZetaTrace,hFinal,hValue,_⟩ :=
    oracleLightLCMCappedSeedZeta_initialized (suffix := rest) (d := d+1)
      sites cap query observe B hn hH (by omega) hFree hPowers hWeightBase hWeightPow
      hSpace hWord hTable' hat haH hT hOrders hValues hDst hOrdersWeights hValuesWeights
      hDstOrders hDstValues hDstWeights hDstPowers hInputs' hLinkEnd hArena hArenaLink hWeightLink
      hSmall hFive hPassWord hB hBudget hZero' hSeedBound hLinks'
      (fun _ hj hk => hObsTrace.keeps (hLivePowers _ hj hk))
      (fun _ hj hk => hObsTrace.keeps (hLiveOrders _ hj hk)) hReady
      (fun _ hj hk => hObsTrace.keeps (hLiveLinks _ hj hk)) (hObsTrace.keeps hLiveZero)
  rw [← hP] at hZetaTrace
  have hPasses : (passes : ℤ) ≤ lim.word := by omega
  have hPowSize : walshRedistributionWeightBits H ≤ scratch := by omega
  have hCountSize : count ≤ lim.space := by omega
  change OracleNativeInitializedExec lim P (d+1) (walshDenseSweepBody 63)
    ⟨frame [count,values,1,ctx],μ⟩ mid work ready next at hObsTrace
  change work ≤ walshDenseSweepTime count 45 at hWork
  change time ≤ oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40 at hTime
  change OracleNativeInitializedExec lim P (d+1) oracleLightLCMSeedZetaBody
    ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
      t,a,dst,passes,links],mid.mem⟩ out time next final at hZetaTrace
  unfold oracleLightHighObservedZetaBody
  refine ⟨_,_,final,?_,.seq
    (.call (σ' := mid) (t := work) (r' := next) ?_ ?_ he (by omega) ?_)
    (.call (σ' := out) (t := time) (r := next) (r' := final) ?_ ?_ hz (by omega) ?_),hFinal,hValue⟩
  · simp [Expr.cost]
    omega
  · light_side [hCountSize,hScratch]
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame] using hObsTrace
  · light_side [hCountSize,hScratch,hPowSize,hPasses]
  · simp [OracleNativeExpressionReads]
  · simpa [-Nat.cast_sum, -List.length_reverse, Expr.val,frame,Function.update_of_ne] using hZetaTrace

end APSPResearch

end

/-! ### merged from `OracleLightHighDictionaryPairInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Generate the two dictionaries before the sweep that reads matching ranks. -/
def oracleLightHighDictionaryPairBody (pLeft pRight pObserve : ℕ)
    (leftArgs rightArgs : List Expr) : Stmt :=
  .call pLeft leftArgs 4 ;;
  .call pRight rightArgs 5 ;;
  .call pObserve [v 0,v 1,k 1,v 2] 0

/-- Charge the two actual dictionary calls and the matching-rank observation
sweep. The intermediate postconditions pass the two ranked tables forward. -/
theorem oracleLightHighDictionaryPair_meets
    {lim : Limits} {P : Program} {d entry pLeft pRight pObserve tLeft tRight tObserve : ℕ}
    {a : List ℤ} {μ : ℕ → ℤ} {leftArgs rightArgs : List Expr}
    {L R Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightHighDictionaryPairBody pLeft pRight pObserve leftArgs rightArgs))
    (hDepth : d < lim.depth) (hOne : 1 ≤ lim.word)
    (hLeftSafe : ∀ e ∈ leftArgs, Expr.Safe lim ⟨frame a,μ⟩ e)
    (hLeft : Meets lim P pLeft (d+1) (leftArgs.map (·.val ⟨frame a,μ⟩)) μ tLeft L)
    (hRight : ∀ ret mem, L ret mem →
      let stage : State := ⟨frame (setLocal a 4 ret),mem⟩
      (∀ e ∈ rightArgs, Expr.Safe lim stage e) ∧
      Meets lim P pRight (d+1) (rightArgs.map (·.val stage)) mem tRight R)
    (hObserve : ∀ ret mem, R ret mem →
      Meets lim P pObserve (d+1) [frame a 0,frame a 1,1,frame a 2] mem tObserve Q) :
    Meets lim P entry d a μ
      (((leftArgs.map Expr.cost).sum+2+tLeft)+((rightArgs.map Expr.cost).sum+2+tRight)+(6+tObserve))
      Q := by
  apply Meets.of_body he
  unfold oracleLightHighDictionaryPairBody
  refine Ends.seq ((leftArgs.map Expr.cost).sum+2+tLeft)
    (((rightArgs.map Expr.cost).sum+2+tRight)+(6+tObserve)) ?_ (by omega)
  refine Ends.callTo hLeft ?_ ⟨hLeftSafe,rfl⟩ hDepth le_rfl
  intro ret mem hL
  obtain ⟨hSafe,hR⟩ := hRight ret mem hL
  refine Ends.seq ((rightArgs.map Expr.cost).sum+2+tRight) (6+tObserve) ?_ le_rfl
  refine Ends.callTo hR ?_ ⟨hSafe,rfl⟩ hDepth le_rfl
  intro ret' mem' hR'
  refine Ends.callTo (hObserve ret' mem' hR') ?_ ?_ hDepth (by simp [Expr.cost])
  · intro ret'' mem'' hQ
    change Q (frame (setLocal (setLocal (setLocal a 4 ret) 5 ret') 0 ret'') 0) mem''
    simpa only [← update_frame_setLocal,Function.update_self] using hQ
  · refine ⟨?_,?_⟩
    · intro e hE
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
      rcases hE with rfl|rfl|rfl|rfl <;> trivial
    · simp only [List.map_cons,List.map_nil,Expr.val,← update_frame_setLocal]
      rfl

/-- Join both initialized traces to the actual observation call. The two
dictionary contracts keep the observation context intact. -/
theorem oracleLightHighDictionaryPair_initialized
    {lim : Limits} {P : Program} {d t pLeft pRight pObserve pJob ctx left right dst count : ℕ}
    {a b : State} {ready : Set ℤ} {leftCode rightCode : Stmt} {leftArgs rightArgs : List Expr}
    (hLeft : P[pLeft]? = some leftCode) (hRight : P[pRight]? = some rightCode)
    (hObserve : P[pObserve]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some oracleLightHighObservationBody)
    (hCount : a.loc 0 = (count : ℤ)) (hDst : a.loc 1 = (dst : ℤ))
    (hCtx : a.loc 2 = (ctx : ℤ))
    (hCtxReady : oracleLightDenseSpan ready ctx 2)
    (hApart : Apart dst count ctx 2)
    (h : Exec lim P d (oracleLightHighDictionaryPairBody pLeft pRight pObserve leftArgs rightArgs)
      a b t)
    (hLeftArgs : ∀ e ∈ leftArgs, OracleNativeExpressionReads a ready e)
    (hInitLeft : ∀ {out fuel},
      Exec lim P (d+1) leftCode ⟨frame (leftArgs.map (·.val a)),a.mem⟩ out fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) leftCode
        ⟨frame (leftArgs.map (·.val a)),a.mem⟩ out fuel ready live ∧
        oracleLightDenseSpan live left count)
    (hInitRight : ∀ {before out fuel live},
      ready ⊆ live → oracleLightDenseSpan live left count →
      (∀ i ≠ 4, before.loc i = a.loc i) →
      Exec lim P (d+1) rightCode ⟨frame (rightArgs.map (·.val before)),before.mem⟩ out fuel →
      (∀ e ∈ rightArgs, OracleNativeExpressionReads before live e) ∧
      ∃ next, OracleNativeInitializedExec lim P (d+1) rightCode
        ⟨frame (rightArgs.map (·.val before)),before.mem⟩ out fuel live next ∧
        oracleLightDenseSpan next right count ∧ out.mem ctx = (left : ℤ) ∧
        out.mem (ctx+1) = (right : ℤ)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightHighDictionaryPairBody pLeft pRight pObserve leftArgs rightArgs)
        a b t ready final ∧ oracleLightDenseSpan final dst count := by
  unfold oracleLightHighDictionaryPairBody at h ⊢
  cases h with | seq hL hThen =>
  cases hThen with | seq hR hO =>
  cases hL with | call hLSafe hLCode hLDepth hLRun =>
  rw [hLeft,Option.some.injEq] at hLCode
  subst hLCode
  obtain ⟨live,hLTrace,hLSpan⟩ := hInitLeft hLRun
  cases hR with | call hRSafe hRCode hRDepth hRRun =>
  rw [hRight,Option.some.injEq] at hRCode
  subst hRCode
  obtain ⟨hRightArgs,next,hRTrace,hRSpan,hl,hr⟩ := hInitRight hLTrace.keeps hLSpan
    (fun i hi => Function.update_of_ne hi _ _) hRRun
  cases hO with | call hOSafe hOCode hODepth hORun =>
  rw [hObserve,Option.some.injEq] at hOCode
  subst hOCode
  have hRun := hORun
  simp only [List.map_cons,List.map_nil,Expr.val,Function.update_of_ne (show 0 ≠ 5 by decide),
    Function.update_of_ne (show 0 ≠ 4 by decide),Function.update_of_ne (show 1 ≠ 5 by decide),
    Function.update_of_ne (show 1 ≠ 4 by decide),Function.update_of_ne (show 2 ≠ 5 by decide),
    Function.update_of_ne (show 2 ≠ 4 by decide),hCount,hDst,hCtx] at hRun
  obtain ⟨final,hOTrace,hSpan,_,_⟩ := oracleLightHighObservationSweep_initialized
    hJob hRun hl hr (fun i hi hi' => hRTrace.keeps (hLTrace.keeps (hCtxReady i hi hi')))
    (fun i hi hi' => hRTrace.keeps (hLSpan i hi hi')) hRSpan hApart
  refine ⟨final,.seq (.call hLSafe hLeftArgs hLeft hLDepth hLTrace)
    (.seq (.call hRSafe hRightArgs hRight hRDepth hRTrace)
      (.call hOSafe ?_ hObserve hODepth ?_)),hSpan⟩
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,hCount,hDst,hCtx] using hOTrace

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryCoordinate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Labels are private, then the four ordinary pairs in lexicographic order. -/
def selectorHighDictionaryLabels : Fin 5 → Option (Bool × Bool) :=
  ![none, some (false,false), some (false,true), some (true,false), some (true,true)]

/-- Evaluate the five normal rows from four already loaded scalars. -/
def selectorHighNormalCoordinateExprs : List Expr :=
  [k 0 -' v 1 -' v 2 +' v 3, v 1 +' v 4, v 1, v 2 -' v 4, v 2]

/-- Evaluate the five opposite rows from three already loaded scalars. -/
def selectorHighOppositeCoordinateExprs : List Expr :=
  [v 1 +' v 1, v 1 +' v 2, v 1 -' v 2, v 1 +' v 2 -' v 3, v 1 -' v 2 +' v 3]

def selectorHighNormalCoordinateBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighNormalCoordinateExprs

def selectorHighOppositeCoordinateBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOppositeCoordinateExprs

theorem selectorHighNormalCoordinate_meets
    {lim : Limits} {P : Program} {d entry dst : ℕ} {μ : ℕ → ℤ}
    (x : Fin 4 → ℤ) (B : ℤ) (hX : ∀ i, |x i| ≤ B)
    (he : P[entry]? = some selectorHighNormalCoordinateBody)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,x 0,x 1,x 2,x 3] μ 110
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l) x) ∧
        SameOutside μ out dst 5) := by
  let ws := List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l) x
  have h0 := abs_le.mp (hX 0)
  have h1 := abs_le.mp (hX 1)
  have h2 := abs_le.mp (hX 2)
  have h3 := abs_le.mp (hX 3)
  have hTime : selectorArenaEmitTime (v 0) selectorHighNormalCoordinateExprs ≤ 110 := by decide
  apply Meets.of_body he
  unfold selectorHighNormalCoordinateBody
  refine (selectorArenaEmit_ends [dst,x 0,x 1,x 2,x 3] (v 0) dst 0
    selectorHighNormalCoordinateExprs ws μ (by simp [selectorHighNormalCoordinateExprs,ws])
    (by simpa [selectorHighNormalCoordinateExprs]) hSpace
    (by intro; light_side) ?_).mono hTime ?_
  · intro i hi mem
    have hI : i < 5 := by simpa [selectorHighNormalCoordinateExprs] using hi
    interval_cases i <;>
      norm_num [ws,selectorHighNormalCoordinateExprs,selectorHighDictionaryLabels,alignedNormalForm,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,frame,List.get_eq_getElem,abs_le] <;> omega
  · intro s h
    simpa [ws,selectorHighNormalCoordinateExprs] using h

theorem selectorHighOppositeCoordinate_meets
    {lim : Limits} {P : Program} {d entry dst : ℕ} {μ : ℕ → ℤ}
    (y : Fin 3 → ℤ) (B : ℤ) (hY : ∀ i, |y i| ≤ B)
    (he : P[entry]? = some selectorHighOppositeCoordinateBody)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,y 0,y 1,y 2] μ 110
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l) y) ∧
        SameOutside μ out dst 5) := by
  let ws := List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l) y
  have h0 := abs_le.mp (hY 0)
  have h1 := abs_le.mp (hY 1)
  have h2 := abs_le.mp (hY 2)
  have hTime : selectorArenaEmitTime (v 0) selectorHighOppositeCoordinateExprs ≤ 110 := by decide
  apply Meets.of_body he
  unfold selectorHighOppositeCoordinateBody
  refine (selectorArenaEmit_ends [dst,y 0,y 1,y 2] (v 0) dst 0
    selectorHighOppositeCoordinateExprs ws μ (by simp [selectorHighOppositeCoordinateExprs,ws])
    (by simpa [selectorHighOppositeCoordinateExprs]) hSpace
    (by intro; light_side) ?_).mono hTime ?_
  · intro i hi mem
    have hI : i < 5 := by simpa [selectorHighOppositeCoordinateExprs] using hi
    interval_cases i <;>
      norm_num [ws,selectorHighOppositeCoordinateExprs,selectorHighDictionaryLabels,alignedOppositeForm,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,frame,List.get_eq_getElem,abs_le] <;> omega
  · intro s h
    simpa [ws,selectorHighOppositeCoordinateExprs] using h

theorem alignedNormalForm_eq_weighted_sum (label : Option (Bool × Bool)) (x : Fin 4 → ℤ) :
    alignedNormalForm label x = ∑ i, (highNormalWeight label i : ℤ) * x i := by
  cases label with
  | none =>
    simp [Fin.sum_univ_four,alignedNormalForm,highNormalWeight] <;> ring
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [Fin.sum_univ_four,alignedNormalForm,highNormalWeight] <;> ring

theorem alignedOppositeForm_eq_weighted_sum (label : Option (Bool × Bool)) (y : Fin 3 → ℤ) :
    alignedOppositeForm label y = ∑ i, (highOppositeWeight label i : ℤ) * y i := by
  cases label with
  | none =>
    simp [Fin.sum_univ_three,alignedOppositeForm,highOppositeWeight]
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [Fin.sum_univ_three,alignedOppositeForm,highOppositeWeight] <;> ring

/-- Remove a single coordinate from a tensor contraction. This applies to
either type of local row and can use the same fibers for all five labels. -/
theorem selectorHighDictionary_split {X Y : Type*} [Fintype X] [Fintype Y]
    (input : X × Y → ℤ) (head : X → ℤ) (tail : Y → ℤ) :
    (∑ r, input r * (head r.1 * tail r.2)) =
      ∑ q : Y, (∑ a : X, head a * input (a,q)) * tail q := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

@[simp] theorem selectorHighDictionaryLabels_code (i : Fin 5) :
    selectorHighAnchorLetterCode (selectorHighDictionaryLabels i) = (i.val : ℤ) := by
  fin_cases i <;> decide

/-- Remove the first raw letter, with all the other axes collected in the
unchanged fiber. Moving the weights of the other axes outside the local
sum lets a single pass produce both private and ordinary rows. -/
theorem selectorHighDictionary_peel {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (input : (Fin (n+1) → X) × Y → ℤ)
    (weight : Fin (n+1) → X → ℤ) (other : Y → ℤ) :
    (∑ r, input r * ((∏ i, weight i (r.1 i)) * other r.2)) =
      ∑ q : (Fin n → X) × Y,
        (∑ a : X, weight 0 a * input (Fin.cons a q.1,q.2)) *
          ((∏ i, weight i.succ (q.1 i)) * other q.2) := by
  let e : X × ((Fin n → X) × Y) ≃ (Fin (n+1) → X) × Y :=
    (Equiv.prodAssoc X (Fin n → X) Y).symm.trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => X)) (Equiv.refl Y))
  calc
    _ = ∑ r : X × ((Fin n → X) × Y),
        input (Fin.cons r.1 r.2.1,r.2.2) *
          (weight 0 r.1 * ((∏ i, weight i.succ (r.2.1 i)) * other r.2.2)) := by
      apply Fintype.sum_equiv e.symm
      intro r
      rw [Fin.prod_univ_succ]
      simp [e,mul_assoc,Fin.tail]
    _ = _ := selectorHighDictionary_split (fun r : X × ((Fin n → X) × Y) =>
      input (Fin.cons r.1 r.2.1,r.2.2)) (weight 0)
      (fun q => (∏ i, weight i.succ (q.1 i)) * other q.2)

theorem highWalshLeftDictionary_normalPeel {L : ℕ}
    (input : WalshOperandWords (L+1) → ℤ) (leaf : WalshSuffixLeaf (L+1)) :
    highWalshLeftDictionary input leaf =
      ∑ q : (Fin L → Fin 4) × (Fin (L+1) → Fin 3),
        alignedNormalForm (leaf (.inl 0)) (fun a => input (Fin.cons a q.1,q.2)) *
          ((∏ i, highNormalWeight (leaf (.inl i.succ)) (q.1 i)) *
            ∏ i, highOppositeWeight (leaf (.inr i)) (q.2 i)) := by
  unfold highWalshLeftDictionary
  rw [selectorHighDictionary_peel input
    (fun i a => highNormalWeight (leaf (.inl i)) a)
    (fun q => ∏ i, highOppositeWeight (leaf (.inr i)) (q i))]
  simp only [alignedNormalForm_eq_weighted_sum]

theorem highWalshLeftDictionary_oppositePeel {L : ℕ}
    (input : WalshOperandWords (L+1) → ℤ) (leaf : WalshSuffixLeaf (L+1)) :
    highWalshLeftDictionary input leaf =
      ∑ q : (Fin L → Fin 3) × (Fin (L+1) → Fin 4),
        alignedOppositeForm (leaf (.inr 0)) (fun a => input (q.2,Fin.cons a q.1)) *
          ((∏ i, highOppositeWeight (leaf (.inr i.succ)) (q.1 i)) *
            ∏ i, highNormalWeight (leaf (.inl i)) (q.2 i)) := by
  let raw : ((Fin (L+1) → Fin 3) × (Fin (L+1) → Fin 4)) → ℤ := fun r => input (r.2,r.1)
  unfold highWalshLeftDictionary
  calc
    _ = ∑ r, raw r * ((∏ i, highOppositeWeight (leaf (.inr i)) (r.1 i)) *
          ∏ i, highNormalWeight (leaf (.inl i)) (r.2 i)) := by
      apply Fintype.sum_equiv (Equiv.prodComm _ _)
      intro r
      rcases r with ⟨a,b⟩
      simp only [Equiv.prodComm_apply, Prod.swap, raw]
      ring
    _ = _ := by
      rw [selectorHighDictionary_peel raw
        (fun i a => highOppositeWeight (leaf (.inr i)) a)
        (fun q => ∏ i, highNormalWeight (leaf (.inl i)) (q i))]
      simp only [alignedOppositeForm_eq_weighted_sum,raw]

theorem highWalshRightDictionary_swap {L : ℕ}
    (input : WalshOperandWords L → ℤ) (leaf : WalshSuffixLeaf L) :
    highWalshRightDictionary input leaf = highWalshLeftDictionary input (leaf ∘ Sum.swap) := by
  unfold highWalshRightDictionary highWalshLeftDictionary
  apply Finset.sum_congr rfl
  intro raw _
  simp only [Function.comp_apply,Sum.swap_inl,Sum.swap_inr]
  ring

/-- The fiber entries can be at arbitrary addresses. Intermediate levels
use this ABI when their capped blocks have unequal strides. -/
def selectorHighNormalFiberBody (p : ℕ) : Stmt :=
  .call p [v 0,M (v 1),M (v 2),M (v 3),M (v 4)] 0

def selectorHighOppositeFiberBody (p : ℕ) : Stmt :=
  .call p [v 0,M (v 1),M (v 2),M (v 3)] 0

theorem selectorHighNormalFiber_meets
    {lim : Limits} {P : Program} {d entry p dst : ℕ} {μ : ℕ → ℤ}
    (address : Fin 4 → ℕ) (B : ℤ)
    (hRead : ∀ i, address i < lim.space ∧ |μ (address i)| ≤ B)
    (he : P[entry]? = some (selectorHighNormalFiberBody p))
    (hp : P[p]? = some selectorHighNormalCoordinateBody) (hDepth : d < lim.depth)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,address 0,address 1,address 2,address 3] μ 145
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l)
          (fun i => μ (address i))) ∧ SameOutside μ out dst 5) := by
  have hA := (hRead 0).1
  have hB := (hRead 1).1
  have hC := (hRead 2).1
  have hD := (hRead 3).1
  have hx := abs_le.mp ((hRead 0).2)
  have hy := abs_le.mp ((hRead 1).2)
  have hz := abs_le.mp ((hRead 2).2)
  have hw := abs_le.mp ((hRead 3).2)
  have hm := selectorHighNormalCoordinate_meets (d := d+1) (μ := μ)
    (fun i => μ (address i)) B (fun i => (hRead i).2) hp hDst hSpace hWord
  apply Meets.of_body he
  unfold selectorHighNormalFiberBody
  exact Ends.callTo hm (fun _ _ h => h) (by light_side) hDepth (by light_time)

theorem selectorHighOppositeFiber_meets
    {lim : Limits} {P : Program} {d entry p dst : ℕ} {μ : ℕ → ℤ}
    (address : Fin 3 → ℕ) (B : ℤ)
    (hRead : ∀ i, address i < lim.space ∧ |μ (address i)| ≤ B)
    (he : P[entry]? = some (selectorHighOppositeFiberBody p))
    (hp : P[p]? = some selectorHighOppositeCoordinateBody) (hDepth : d < lim.depth)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,address 0,address 1,address 2] μ 145
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l)
          (fun i => μ (address i))) ∧ SameOutside μ out dst 5) := by
  have hA := (hRead 0).1
  have hB := (hRead 1).1
  have hC := (hRead 2).1
  have hx := abs_le.mp ((hRead 0).2)
  have hy := abs_le.mp ((hRead 1).2)
  have hz := abs_le.mp ((hRead 2).2)
  have hm := selectorHighOppositeCoordinate_meets (d := d+1) (μ := μ)
    (fun i => μ (address i)) B (fun i => (hRead i).2) hp hDst hSpace hWord
  apply Meets.of_body he
  unfold selectorHighOppositeFiberBody
  exact Ends.callTo hm (fun _ _ h => h) (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryMixedStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- A mixed tensor stage sums over raw coordinates at processed sites,
and fixes every still-raw coordinate to the requested word. -/
def selectorHighDictionaryMixed {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ)
    (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i)) : ℤ :=
  ∑ w, raw w * (∏ i ∈ processed, weight i (w i)) *
    if ∀ i ∉ processed, w i = query i then 1 else 0

private theorem selectorHighDictionaryMixed_agree {n : ℕ} {radix : Fin n → ℕ}
    (w query : ∀ i, Fin (radix i))
    (processed : Finset (Fin n)) (site : Fin n) (hSite : site ∉ processed)
    (letter : Fin (radix site)) :
    (∀ i ∉ processed, w i = Function.update query site letter i) ↔
      w site = letter ∧ (∀ i ∉ insert site processed, w i = query i) := by
  constructor
  · intro h
    refine ⟨by simpa using h site hSite,?_⟩
    intro i hi
    have hNe : i ≠ site := by
      intro he
      subst i
      simp at hi
    have hOut : i ∉ processed := fun hp => hi (Finset.mem_insert_of_mem hp)
    simpa [Function.update_of_ne hNe] using h i hOut
  · rintro ⟨hLetter,hRest⟩ i hi
    by_cases he : i = site
    · subst i
      simpa using hLetter
    · rw [Function.update_of_ne he]
      exact hRest i (by simp [he,hi])

/-- A local weighted sum on one still-raw coordinate computes the next
mixed tensor stage. The output label is encoded by the chosen local
weight row, so the statement works with different output alphabets at
different sites. -/
theorem selectorHighDictionaryMixed_insert {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (site : Fin n) (hSite : site ∉ processed)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight (insert site processed) query =
      ∑ a : Fin (radix site), weight site a *
        selectorHighDictionaryMixed radix raw weight processed (Function.update query site a) := by
  classical
  unfold selectorHighDictionaryMixed
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_insert hSite]
  simp only [selectorHighDictionaryMixed_agree w query processed site hSite]
  by_cases hRest : ∀ i ∉ insert site processed, w i = query i
  · rw [if_pos hRest,mul_one,Finset.sum_eq_single (w site)]
    · rw [if_pos (show w site = w site ∧ _ from ⟨rfl,hRest⟩),mul_one]
      ring
    · intro a _ ha
      rw [if_neg (show ¬ (w site = a ∧ _) from fun h => ha h.1.symm)]
      ring
    · simp
  · rw [if_neg hRest,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg (show ¬ (w site = a ∧ _) from fun h => hRest h.2)]
    ring

@[simp] theorem selectorHighDictionaryMixed_empty {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight ∅ query = raw query := by
  classical
  unfold selectorHighDictionaryMixed
  rw [Finset.sum_eq_single query]
  · simp
  · intro w _ hw
    have hn : ¬ ∀ i, w i = query i := fun he => hw (funext he)
    simp [hn]
  · simp

@[simp] theorem selectorHighDictionaryMixed_univ {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight Finset.univ query =
      ∑ w, raw w * (∏ i, weight i (w i)) := by
  classical
  simp [selectorHighDictionaryMixed]

/-- Only processed labels can affect a mixed-stage value. This lets the
native driver carry arbitrary placeholder labels for the still-raw coordinates. -/
theorem selectorHighDictionaryMixed_weight_congr {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (wa wb : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i))
    (h : ∀ i ∈ processed, ∀ a, wa i a = wb i a) :
    selectorHighDictionaryMixed radix raw wa processed query =
      selectorHighDictionaryMixed radix raw wb processed query := by
  unfold selectorHighDictionaryMixed
  apply Finset.sum_congr rfl
  intro w _
  congr 2
  exact Finset.prod_congr rfl (fun i hi => h i hi (w i))

/-- The query word is only read on unprocessed sites. -/
theorem selectorHighDictionaryMixed_query_congr {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (qa qb : ∀ i, Fin (radix i))
    (h : ∀ i ∉ processed, qa i = qb i) :
    selectorHighDictionaryMixed radix raw weight processed qa =
      selectorHighDictionaryMixed radix raw weight processed qb := by
  classical
  unfold selectorHighDictionaryMixed
  apply Finset.sum_congr rfl
  intro w _
  have he : (∀ i ∉ processed, w i = qa i) ↔ (∀ i ∉ processed, w i = qb i) :=
    ⟨fun hw i hi => (hw i hi).trans (h i hi),fun hw i hi => (hw i hi).trans (h i hi).symm⟩
  by_cases hAgree : ∀ i ∉ processed, w i = qa i
  · rw [if_pos hAgree,if_pos (he.mp hAgree)]
  · rw [if_neg hAgree,if_neg (fun hb => hAgree (he.mpr hb))]

/-- Assign the new output label at the site being contracted. The old
label at this site can be arbitrary because it was still a raw axis. -/
theorem selectorHighDictionaryMixed_insert_label {n : ℕ} (radix : Fin n → ℕ)
    {Label : Fin n → Type*}
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Label i → Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (site : Fin n) (hSite : site ∉ processed)
    (labels : ∀ i, Label i) (label : Label site) (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw (fun i => weight i (Function.update labels site label i))
        (insert site processed) query =
      ∑ a : Fin (radix site), weight site label a *
        selectorHighDictionaryMixed radix raw (fun i => weight i (labels i)) processed
          (Function.update query site a) := by
  rw [selectorHighDictionaryMixed_insert radix raw _ processed site hSite]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_self]
  congr 1
  apply selectorHighDictionaryMixed_weight_congr
  intro i hi b
  have hNe : i ≠ site := by
    intro he
    exact hSite (he ▸ hi)
  rw [Function.update_of_ne hNe]

/-- A mixed stage grows by at most the largest local absolute row sum
per processed axis. This bound holds uniformly in all raw addresses. -/
theorem selectorHighDictionaryMixed_abs_le {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hRaw : ∀ w, |raw w| ≤ B)
    (hWeight : ∀ i, (∑ a : Fin (radix i), |weight i a|) ≤ C)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i)) :
    |selectorHighDictionaryMixed radix raw weight processed query| ≤ B*C^processed.card := by
  classical
  induction processed using Finset.induction_on generalizing query with
  | empty => simpa using hRaw query
  | @insert site prior hSite ih =>
    rw [selectorHighDictionaryMixed_insert radix raw weight prior site hSite, Finset.card_insert_of_notMem hSite]
    calc
      _ ≤ ∑ a : Fin (radix site), |weight site a *
          selectorHighDictionaryMixed radix raw weight prior (Function.update query site a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (radix site), |weight site a| * (B*C^prior.card) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
      _ = (∑ a : Fin (radix site), |weight site a|) * (B*C^prior.card) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ C*(B*C^prior.card) := mul_le_mul_of_nonneg_right (hWeight site) (by positivity)
      _ = B*C^(prior.card+1) := by rw [pow_succ]; ring

theorem selectorHighNormalWeight_abs_sum (label : Option (Bool × Bool)) :
    (∑ a : Fin 4, |(highNormalWeight label a : ℤ)|) ≤ 3 := by
  rcases label with _ | ⟨a,b⟩
  · decide
  · cases a <;> cases b <;> decide

theorem selectorHighOppositeWeight_abs_sum (label : Option (Bool × Bool)) :
    (∑ a : Fin 3, |(highOppositeWeight label a : ℤ)|) ≤ 3 := by
  rcases label with _ | ⟨a,b⟩
  · decide
  · cases a <;> cases b <;> decide

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryLayer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def selectorHighDictionaryLocal (normal : Bool) (label : Option (Bool × Bool))
    (x : Fin 4 → ℤ) : ℤ :=
  if normal then alignedNormalForm label x else alignedOppositeForm label (fun i => x i.castSucc)

private def dictionaryFiberPointer (j : ℕ) : Expr := M (v 0 +' k 5 *' v 1 +' k (j+1 : ℕ))

/-- The record starts with its parent address, then the four ordinary
source addresses. Normal
layers use all four pointers; opposite layers use the first three. -/
def selectorHighDictionaryLayerJobBody (normal : Bool) (p : ℕ) : Stmt :=
  .call p ([v 2,dictionaryFiberPointer 0,dictionaryFiberPointer 1,dictionaryFiberPointer 2] ++
    if normal then [dictionaryFiberPointer 3] else []) 0

theorem selectorHighDictionaryLayerJob_meets
    {lim : Limits} {P : Program} {d entry p coord records i dst : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (address : Fin 4 → ℕ) (B : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryLayerJobBody normal p))
    (hp : P[p]? = some (if normal then selectorHighNormalFiberBody coord else
      selectorHighOppositeFiberBody coord))
    (hc : P[coord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+1 < lim.depth)
    (hRec : records+5*i+5 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hPtr : ∀ j : Fin 4, μ (records+5*i+(j.val+1)) = (address j : ℤ))
    (hRead : ∀ j : Fin 4, normal = true ∨ j.val < 3 →
      address j < lim.space ∧ |μ (address j)| ≤ B) :
    Meets lim P entry d [records,i,dst] μ 200 (fun _ out =>
      Seg out dst (List.ofFn fun l => selectorHighDictionaryLocal normal
        (selectorHighDictionaryLabels l) (fun j => μ (address j))) ∧
      SameOutside μ out dst 5) := by
  have hP0 : μ (records+5*i+1) = (address 0 : ℤ) := hPtr 0
  have hP1 : μ (records+5*i+2) = (address 1 : ℤ) := hPtr 1
  have hP2 : μ (records+5*i+3) = (address 2 : ℤ) := hPtr 2
  have hP3 : μ (records+5*i+4) = (address 3 : ℤ) := hPtr 3
  have hR0 := (hRead 0 (Or.inr (by decide))).1
  have hR1 := (hRead 1 (Or.inr (by decide))).1
  have hR2 := (hRead 2 (Or.inr (by decide))).1
  have ha0 : ((records : ℤ)+5*i+1).toNat = records+5*i+1 := by omega
  have ha1 : ((records : ℤ)+5*i+2).toNat = records+5*i+2 := by omega
  have ha2 : ((records : ℤ)+5*i+3).toNat = records+5*i+3 := by omega
  have ha3 : ((records : ℤ)+5*i+4).toNat = records+5*i+4 := by omega
  apply Meets.of_body he
  cases normal
  · simp only [Bool.false_eq_true,ite_false] at hp hc
    have hChild := selectorHighOppositeFiber_meets (d := d+1) (μ := μ)
      (address ∘ Fin.castSucc) B (fun j => hRead j.castSucc (Or.inr j.isLt)) hp hc (by omega) hDst hSpace hWord
    unfold selectorHighDictionaryLayerJobBody
    simp only [Bool.false_eq_true,ite_false,List.append_nil]
    refine Ends.callTo hChild (fun _ _ h => ?_)
      (by light_side [dictionaryFiberPointer,ha0,ha1,ha2,hP0,hP1,hP2,Function.comp_def])
      (by omega) (by light_time [dictionaryFiberPointer])
    simpa only [selectorHighDictionaryLocal,Bool.false_eq_true,ite_false,Function.comp_apply] using h
  · simp only [ite_true] at hp hc
    have hR3 := (hRead 3 (Or.inl rfl)).1
    have hChild := selectorHighNormalFiber_meets (d := d+1) (μ := μ) address B (fun j => hRead j (Or.inl rfl)) hp hc
      (by omega) hDst hSpace hWord
    unfold selectorHighDictionaryLayerJobBody
    simp only [ite_true,List.cons_append,List.nil_append]
    refine Ends.callTo hChild (fun _ _ h => ?_)
      (by light_side [dictionaryFiberPointer,ha0,ha1,ha2,ha3,hP0,hP1,hP2,hP3])
      (by omega) (by light_time [dictionaryFiberPointer])
    simpa only [selectorHighDictionaryLocal,ite_true] using h

/-- Execute a complete coordinate layer in time linear in its fiber
count. Each row occupies five adjacent destination cells. -/
theorem selectorHighDictionaryLayer_meets
    {lim : Limits} {P : Program} {d entry pJob pFiber pCoord records dst count fr : ℕ}
    {μ : ℕ → ℤ}
    (normal : Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hRec : records+5*count ≤ fr) (hDst : dst+count*5 ≤ fr)
    (hApart : Apart dst (count*5) records (5*count))
    (hRead : ∀ i < count, ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside dst (count*5) (address i j) ∧ |μ (address i j)| ≤ B)) :
    Meets lim P entry d [count,dst,5,records] μ (walshDenseSweepTime count 200)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ i < count, ∀ l : Fin 5, out (dst+i*5+l.val) =
          selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
            (fun j => μ (address i j))) ∧
        ∀ z < fr, Outside dst (count*5) z → out z = μ z) := by
  let value (i j : ℕ) := if h : j < 5 then selectorHighDictionaryLocal normal
    (selectorHighDictionaryLabels ⟨j,h⟩) (fun k => μ (address i k)) else 0
  refine (walshDenseSweep_meets value (fun _ => True) he (by omega) hSpace hFr hDst
    (by decide) (by omega) (fun _ _ _ => trivial) (tick := 200) ?_).mono le_rfl ?_
  · intro i hi mem hKeep
    have hPtr (j : Fin 4) : mem (records+5*i+(j.val+1)) = (address i j : ℤ) := by
      have hj := j.isLt
      have hOut : Outside dst (count*5) (records+5*i+(j.val+1)) := by
        unfold Apart Outside at *
        omega
      exact (hKeep _ (by omega) hOut trivial).trans (hRead i hi j).1
    have hMem (j : Fin 4) (hj : normal = true ∨ j.val < 3) :
        mem (address i j) = μ (address i j) := by
      obtain ⟨hFit,hSep,_⟩ := (hRead i hi j).2 hj
      exact hKeep _ hFit hSep trivial
    have hChild := selectorHighDictionaryLayerJob_meets (d := d+1) (μ := mem) (dst := dst+i*5)
      normal (address i) B hj hf hc (by omega) (by omega) (by omega) hSpace hFive hWord hPtr
      (fun j hu => ⟨by have := ((hRead i hi j).2 hu).1; omega,
        by rw [hMem j hu]; exact ((hRead i hi j).2 hu).2.2⟩)
    refine hChild.mono le_rfl ?_
    rintro ret out ⟨hData,hOut⟩
    refine ⟨?_,fun z _ hz _ => hOut z hz⟩
    intro f hf
    have hGet := hData.get (i := f) (by simpa using hf)
    have hEq : selectorHighDictionaryLocal normal (selectorHighDictionaryLabels ⟨f,hf⟩)
        (fun j => mem (address i j)) =
        selectorHighDictionaryLocal normal (selectorHighDictionaryLabels ⟨f,hf⟩)
          (fun j => μ (address i j)) := by
      cases normal
      · have hh : (fun j : Fin 3 => mem (address i j.castSucc)) =
            fun j : Fin 3 => μ (address i j.castSucc) :=
          funext fun j => hMem j.castSucc (Or.inr j.isLt)
        simp only [selectorHighDictionaryLocal,Bool.false_eq_true,ite_false,hh]
      · have hh : (fun j : Fin 4 => mem (address i j)) = fun j => μ (address i j) :=
          funext fun j => hMem j (Or.inl rfl)
        simp only [selectorHighDictionaryLocal,ite_true,hh]
    simpa only [value,dif_pos hf,List.getElem_ofFn,hEq] using hGet
  · rintro ret out ⟨hRet,hData,hFrame⟩
    refine ⟨hRet,?_,fun z hz ho => hFrame z hz ho trivial⟩
    intro i hi l
    simpa only [value,dif_pos l.isLt,Fin.eta] using hData i hi l.val l.isLt

/-- Apply a layer and gather exactly the retained outputs into the next
rank order. The gather reuses the tile operand packer. -/
def selectorHighDictionaryPackedLayerBody (pLayer pPack : ℕ) : Stmt :=
  .call pLayer [v 0,v 1,k 5,v 2] 6 ;;
  .call pPack [v 3,v 4,v 5] 0

theorem selectorHighDictionaryPackedLayer_meets
    {lim : Limits} {P : Program} {d entry pLayer pPack fibers expanded records count map dst fr : ℕ}
    {μ : ℕ → ℤ} (row : ℕ → ℕ) (letter : ℕ → Fin 5) (value : ℕ → Fin 5 → ℤ)
    (he : P[entry]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hExpanded : expanded+fibers*5 ≤ fr) (hRecords : records ≤ fr)
    (hMap : map+count ≤ fr) (hDst : dst+count ≤ fr)
    (hMapExpanded : Apart expanded (fibers*5) map count)
    (hDstExpanded : Apart dst count expanded (fibers*5)) (hDstMap : Apart dst count map count)
    (hRows : ∀ j < count, row j < fibers)
    (hValue : ∀ j < count, |value (row j) (letter j)| ≤ lim.word)
    (hPacked : ∀ j < count,
      μ (map+j) = ((expanded+row j*5+(letter j).val+1 : ℕ) : ℤ))
    (hLayer : Meets lim P pLayer (d+1) [fibers,expanded,5,records] μ
      (walshDenseSweepTime fibers 200) (fun _ out =>
        (∀ i < fibers, ∀ l : Fin 5, out (expanded+i*5+l.val) = value i l) ∧
        ∀ z < fr, Outside expanded (fibers*5) z → out z = μ z)) :
    Meets lim P entry d [fibers,expanded,records,count,map,dst] μ
      (walshDenseSweepTime fibers 200+45*count+60)
      (fun _ out =>
        (∀ j < count, out (dst+j) = value (row j) (letter j)) ∧
        ∀ z < fr, Outside expanded (fibers*5) z → Outside dst count z → out z = μ z) := by
  let source (j : ℕ) := expanded+row j*5+(letter j).val+1
  have hSrc (j : ℕ) (hj : j < count) : source j ≤ expanded+fibers*5 := by
    have hh := hRows j hj
    have hl := (letter j).isLt
    dsimp [source]
    omega
  have hFibers : fibers ≤ lim.space := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryPackedLayerBody
  light_call hLayer with ret mem hPost
  obtain ⟨hLayerOut,hKeep⟩ := hPost
  have hMapRead (j : ℕ) (hj : j < count) : mem (map+j) = (source j : ℤ) :=
    (hKeep _ (by omega) (by unfold Apart Outside at *; omega)).trans (hPacked j hj)
  have hRead (j : ℕ) (hj : j < count) :
      mem (source j-1) = value (row j) (letter j) := by
    simpa only [source,Nat.add_sub_cancel] using hLayerOut (row j) (hRows j hj) (letter j)
  have hPack := selectorPackTileOperand_meets (d := d+1) (μ := mem) source hp hMapRead
    (fun j hj => (hSrc j hj).trans (hExpanded.trans hFr))
    (fun j hj _ => by rw [hRead j hj]; exact hValue j hj)
    (hMap.trans hFr) (hDst.trans hFr) hDstMap
    (fun j hj _ => by
      have hS := hSrc j hj
      have hStart : expanded ≤ source j-1 := by dsimp [source]; omega
      rcases hDstExpanded with h | h <;> omega)
    hSpace (by omega)
  refine Ends.callTo hPack ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨?_,fun z hz hE hD => (hFrame z hD).trans (hKeep z hz hE)⟩
  intro j hj
  have hPos : 0 < source j := by dsimp [source]; omega
  simpa only [if_neg hPos.ne',hRead j hj] using hOut j hj

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryLayerBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Unprocessed sites are provisionally ordinary. A prefix is retained
exactly when this completion meets all private-site caps. -/
def selectorHighDictionaryPrefixWord {I : Type*} [DecidableEq I]
    (processed : Finset I) (part : (i : ↥processed) → Option (Bool × Bool)) :
    I → Option (Bool × Bool) :=
  fun i => if h : i ∈ processed then part ⟨i,h⟩ else some (false,false)

abbrev SelectorHighDictionaryPrefix {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) :=
  {part : (i : ↥processed) → Option (Bool × Bool) //
    AlignedBaseWithinCaps sites cap (selectorHighDictionaryPrefixWord processed part)}

abbrev SelectorHighDictionaryLayerIndex {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ) :=
  SelectorHighDictionaryPrefix sites cap processed ×
    ((i : {i : I // i ∉ processed}) → Fin (radix i.val))

/-- Replacing any set of letters by ordinary letters can only decrease
private-site counts. -/
theorem alignedBaseWithinCaps_of_private_subset {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    {base changed : I → Option (Bool × Bool)} (hBase : AlignedBaseWithinCaps sites cap base)
    (hPrivate : ∀ i, changed i = none → base i = none) :
    AlignedBaseWithinCaps sites cap changed := by
  classical
  intro group
  exact (Finset.card_le_card (by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,hPrivate i hi.2⟩)).trans (hBase group)

theorem selectorHighDictionaryPrefix_restrict {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (processed : Finset I) (word : {base // AlignedBaseWithinCaps sites cap base}) :
    AlignedBaseWithinCaps sites cap
      (selectorHighDictionaryPrefixWord processed (fun i => word.val i.val)) := by
  apply alignedBaseWithinCaps_of_private_subset word.property
  intro i hi
  by_cases h : i ∈ processed
  · simpa only [selectorHighDictionaryPrefixWord,dif_pos h] using hi
  · simp [selectorHighDictionaryPrefixWord,h] at hi

/-- Charge every intermediate scalar to a distinct retained full leaf.
The processed prefix supplies the existing labels. Each raw alphabet
has at most four letters and therefore fits in the ordinary labels. A
fiber index is covered by setting its active raw radix to one. -/
def selectorHighDictionaryLayerEmbedding {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) :
    SelectorHighDictionaryLayerIndex sites cap processed radix ↪
      {word // AlignedBaseWithinCaps sites cap word} := by
  let complete (x : SelectorHighDictionaryLayerIndex sites cap processed radix) :
      I → Option (Bool × Bool) := fun i =>
    if h : i ∈ processed then x.1.val ⟨i,h⟩
    else some (highZetaLabel ((x.2 ⟨i,h⟩).castLE (hRadix i)))
  refine ⟨fun x => ⟨complete x,?_⟩,?_⟩
  · apply alignedBaseWithinCaps_of_private_subset x.1.property
    intro i hi
    by_cases h : i ∈ processed
    · simpa only [complete,selectorHighDictionaryPrefixWord,dif_pos h] using hi
    · simp [complete,h] at hi
  · intro a b he
    have eqAt (i : I) : complete a i = complete b i := congrFun (congrArg Subtype.val he) i
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa only [complete,dif_pos i.property] using eqAt i.val
    · funext i
      apply Fin.ext
      have h := eqAt i.val
      rw [show complete a i.val = some (highZetaLabel
          ((a.2 i).castLE (hRadix i.val))) by simp only [complete,dif_neg i.property],
        show complete b i.val = some (highZetaLabel
          ((b.2 i).castLE (hRadix i.val))) by simp only [complete,dif_neg i.property],
        Option.some.injEq] at h
      exact congrArg (fun q : Fin 4 => q.val) (highZetaLabel.injective h)

/-- A canonical capped rank represents an intermediate index exactly when
all unprocessed digits are ordinary and lie in their raw alphabets.
This gives a direct rank-space traversal with no deduplication. -/
theorem selectorHighDictionaryLayerEmbedding_mem_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) ↔
      ∀ i : {i : I // i ∉ processed}, ∃ a : Fin (radix i.val),
        word.val i.val = some (highZetaLabel (a.castLE (hRadix i.val))) := by
  classical
  constructor
  · rintro ⟨idx,rfl⟩ i
    use idx.2 i
    change (if h : i.val ∈ processed then idx.1.val ⟨i.val,h⟩
      else some (highZetaLabel ((idx.2 ⟨i.val,h⟩).castLE (hRadix i.val)))) = _
    rw [dif_neg i.property]
  · intro hWord
    let part : SelectorHighDictionaryPrefix sites cap processed :=
      ⟨fun i => word.val i.val,selectorHighDictionaryPrefix_restrict processed word⟩
    let raw := fun i : {i : I // i ∉ processed} => Classical.choose (hWord i)
    refine ⟨(part,raw),Subtype.ext ?_⟩
    funext i
    change (if h : i ∈ processed then part.val ⟨i,h⟩
      else some (highZetaLabel ((raw ⟨i,h⟩).castLE (hRadix i)))) = word.val i
    by_cases h : i ∈ processed
    · rw [dif_pos h]
    · rw [dif_neg h]
      exact (Classical.choose_spec (hWord ⟨i,h⟩)).symm

def selectorHighDictionaryOrdinaryKey {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (active : I) (digit : Fin 4) :
    {word // AlignedBaseWithinCaps sites cap word} :=
  ⟨Function.update word.val active (some (highZetaLabel digit)), by
    apply alignedBaseWithinCaps_of_private_subset word.property
    intro i hi
    by_cases h : i = active
    · subst i
      simp at hi
    · simpa only [Function.update_of_ne h] using hi⟩

/-- Resetting the active digit to its first ordinary letter yields the
unique fiber key from which a retained output is packed. -/
abbrev selectorHighDictionaryFiberKey {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (active : I) :=
  selectorHighDictionaryOrdinaryKey word active 0

theorem selectorHighDictionaryFiberKey_recover {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (active : I) :
    Function.update (selectorHighDictionaryFiberKey word active).val active (word.val active) =
      word.val := by
  funext i
  by_cases h : i = active
  · subst i
    simp
  · simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne h]

theorem selectorHighDictionaryFiberKey_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) (active : I)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap (insert active processed) radix hRadix)) :
    let fiberRadix := Function.update radix active 1
    let hFiber : ∀ i, fiberRadix i ≤ 4 := fun i => by
      by_cases h : i = active
      · subst i
        simp [fiberRadix]
      · simpa only [fiberRadix,Function.update_of_ne h] using hRadix i
    selectorHighDictionaryFiberKey word active ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed fiberRadix hFiber) := by
  intro fiberRadix hFiber
  rw [selectorHighDictionaryLayerEmbedding_mem_range] at hWord ⊢
  rintro ⟨i,hi⟩
  by_cases h : i = active
  · subst i
    have hOne : fiberRadix active = 1 := by simp [fiberRadix]
    let digit : Fin (fiberRadix active) := ⟨0,by rw [hOne]; decide⟩
    refine ⟨digit,?_⟩
    simp [selectorHighDictionaryOrdinaryKey,digit]
  · have hNot : i ∉ insert active processed := by simp [h,hi]
    obtain ⟨digit,hDigit⟩ := hWord ⟨i,hNot⟩
    have hEq : fiberRadix i = radix i := Function.update_of_ne h _ _
    refine ⟨digit.cast hEq.symm,?_⟩
    change Function.update word.val active _ i = _
    rw [Function.update_of_ne h]
    exact hDigit

/-- The four ordinary variants of a fiber key supply its source pointers.
In a three-letter raw alphabet the fourth variant is omitted. -/
theorem selectorHighDictionaryLayer_source_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) (active : I)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap (insert active processed) radix hRadix))
    (digit : Fin (radix active)) :
    selectorHighDictionaryOrdinaryKey word active (digit.castLE (hRadix active)) ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) := by
  rw [selectorHighDictionaryLayerEmbedding_mem_range] at hWord ⊢
  rintro ⟨i,hi⟩
  by_cases h : i = active
  · subst i
    exact ⟨digit,by simp [selectorHighDictionaryOrdinaryKey]⟩
  · have hNot : i ∉ insert active processed := by simp [h,hi]
    obtain ⟨a,ha⟩ := hWord ⟨i,hNot⟩
    exact ⟨a,by simpa only [selectorHighDictionaryOrdinaryKey,Function.update_of_ne h] using ha⟩

theorem selectorHighDictionaryLayer_card_le {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (hRadix : ∀ i, radix i ≤ 4) :
    Nat.card (SelectorHighDictionaryLayerIndex sites cap processed radix) ≤
      ∑ code, alignedMaskBlockSize sites cap code := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let e := selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (rank ∘ e)
    (rank.injective.comp e.injective)

/-- Each intermediate or output cell is charged at most once per
coordinate. This is the sum of the actual packed-layer step bounds. -/
theorem selectorHighDictionaryPackedLayers_time_le {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ) (layers : ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (processed retained : Fin layers → Finset I) (radix outRadix : Fin layers → I → ℕ)
    (hRadix : ∀ k i, radix k i ≤ 4) (hOut : ∀ k i, outRadix k i ≤ 4) :
    let fibers := fun k => Nat.card (SelectorHighDictionaryLayerIndex sites cap (processed k) (radix k))
    let outputs := fun k => Nat.card (SelectorHighDictionaryLayerIndex sites cap (retained k) (outRadix k))
    let capped := ∑ code, alignedMaskBlockSize sites cap code
    (∑ k, (walshDenseSweepTime (fibers k) 200+45*outputs k+60)) ≤
      layers*(285*capped+85) := by
  intro fibers outputs capped
  calc
    _ ≤ ∑ _ : Fin layers, (285*capped+85) := by
      apply Finset.sum_le_sum
      intro k _
      have hF : fibers k ≤ capped :=
        selectorHighDictionaryLayer_card_le sites cap (processed k) (radix k) (hRadix k)
      have hR : outputs k ≤ capped :=
        selectorHighDictionaryLayer_card_le sites cap (retained k) (outRadix k) (hOut k)
      simp only [walshDenseSweepTime]
      omega
    _ = _ := by simp

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryCanonicalStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

def selectorHighDictionaryRawRadix (normal : Bool) : ℕ :=
  if normal then 4 else 3

theorem selectorHighDictionaryRawRadix_pos (normal : Bool) :
    0 < selectorHighDictionaryRawRadix normal := by cases normal <;> decide

theorem selectorHighDictionaryRawRadix_le (normal : Bool) :
    selectorHighDictionaryRawRadix normal ≤ 4 := by cases normal <;> decide

/-- Decode an ordinary raw digit. Values at processed sites are ignored. -/
def selectorHighDictionaryDecodeRaw (normal : Bool) (label : Option (Bool × Bool)) :
    Fin (selectorHighDictionaryRawRadix normal) :=
  ⟨(highZetaLabel.symm (label.getD (false,false))).val % selectorHighDictionaryRawRadix normal,
    Nat.mod_lt _ (selectorHighDictionaryRawRadix_pos normal)⟩

@[simp] theorem selectorHighDictionaryDecodeRaw_encode (normal : Bool)
    (a : Fin (selectorHighDictionaryRawRadix normal)) :
    selectorHighDictionaryDecodeRaw normal
      (some (highZetaLabel (a.castLE (selectorHighDictionaryRawRadix_le normal)))) = a := by
  apply Fin.ext
  simp [selectorHighDictionaryDecodeRaw,Nat.mod_eq_of_lt a.isLt]

def selectorHighDictionaryRawWeight (normal : Bool) (label : Option (Bool × Bool))
    (a : Fin (selectorHighDictionaryRawRadix normal)) : ℤ :=
  if h : normal then highNormalWeight label (a.cast (by simp [selectorHighDictionaryRawRadix,h]))
  else highOppositeWeight label (a.cast (by simp [selectorHighDictionaryRawRadix,h]))

/-- The native normal and opposite formulas are precisely their
radix-dependent weighted sums. The fourth pointer is irrelevant for an
opposite site. -/
theorem selectorHighDictionaryLocal_eq_raw_sum
    (normal : Bool) (label : Option (Bool × Bool)) (x : Fin 4 → ℤ) :
    selectorHighDictionaryLocal normal label x =
      ∑ a : Fin (selectorHighDictionaryRawRadix normal),
        selectorHighDictionaryRawWeight normal label a *
          x (a.castLE (selectorHighDictionaryRawRadix_le normal)) := by
  cases normal
  · rw [show selectorHighDictionaryLocal false label x =
      alignedOppositeForm label (fun i => x i.castSucc) from rfl,
      alignedOppositeForm_eq_weighted_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  · rw [show selectorHighDictionaryLocal true label x = alignedNormalForm label x from rfl,
      alignedNormalForm_eq_weighted_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl

/-- Mixed contraction read at a canonical capped word. Its processed
letters select weight rows and every still-raw ordinary letter selects
one raw digit. -/
def selectorHighDictionaryCanonicalValue {n : ℕ} (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (word : Fin n → Option (Bool × Bool)) : ℤ :=
  selectorHighDictionaryMixed (fun i => selectorHighDictionaryRawRadix (normal i)) raw
    (fun i => selectorHighDictionaryRawWeight (normal i) (word i)) processed
    (fun i => selectorHighDictionaryDecodeRaw (normal i) (word i))

/-- Decoding the ordinary part of the canonical layer embedding recovers
exactly the raw source digit, including the radix-three case. -/
theorem selectorHighDictionaryLayerEmbedding_decode {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (processed : Finset (Fin n))
    (idx : SelectorHighDictionaryLayerIndex sites cap processed
      (fun i => selectorHighDictionaryRawRadix (normal i)))
    (i : {i : Fin n // i ∉ processed}) :
    selectorHighDictionaryDecodeRaw (normal i.val)
      ((selectorHighDictionaryLayerEmbedding sites cap processed
        (fun i => selectorHighDictionaryRawRadix (normal i))
        (fun i => selectorHighDictionaryRawRadix_le (normal i)) idx).val i.val) = idx.2 i := by
  change selectorHighDictionaryDecodeRaw (normal i.val)
      (if h : i.val ∈ processed then idx.1.val ⟨i.val,h⟩ else
        some (highZetaLabel ((idx.2 ⟨i.val,h⟩).castLE (selectorHighDictionaryRawRadix_le _)))) = _
  rw [dif_neg i.property,selectorHighDictionaryDecodeRaw_encode]

private theorem selectorHighDictionaryCanonical_ordinary_value {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (a : Fin (selectorHighDictionaryRawRadix (normal active))) :
    selectorHighDictionaryCanonicalValue normal raw processed
        (selectorHighDictionaryOrdinaryKey word active (a.castLE (selectorHighDictionaryRawRadix_le _))).val =
      selectorHighDictionaryMixed (fun i => selectorHighDictionaryRawRadix (normal i)) raw
        (fun i => selectorHighDictionaryRawWeight (normal i) (word.val i)) processed
        (Function.update (fun i => selectorHighDictionaryDecodeRaw (normal i) (word.val i)) active a) := by
  unfold selectorHighDictionaryCanonicalValue
  rw [selectorHighDictionaryMixed_weight_congr _ _ _ (fun i =>
    selectorHighDictionaryRawWeight (normal i) (word.val i)) processed _ (by
      intro i hi b
      have hNe : i ≠ active := fun he => hActive (he ▸ hi)
      simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne hNe])]
  apply selectorHighDictionaryMixed_query_congr
  intro i _
  by_cases he : i = active
  · subst i
    simp [selectorHighDictionaryOrdinaryKey]
  · simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne he]

/-- The ordinary source variants of a canonical output word give the
native local formula for the next mixed contraction. This identifies
both normal and opposite packed-layer semantics. -/
theorem selectorHighDictionaryCanonicalValue_insert {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryCanonicalValue normal raw (insert active processed) word.val =
      selectorHighDictionaryLocal (normal active) (word.val active)
        (fun a => selectorHighDictionaryCanonicalValue normal raw processed
          (selectorHighDictionaryOrdinaryKey word active a).val) := by
  rw [selectorHighDictionaryLocal_eq_raw_sum,selectorHighDictionaryCanonicalValue,
    selectorHighDictionaryMixed_insert _ _ _ _ _ hActive]
  apply Finset.sum_congr rfl
  intro a _
  rw [selectorHighDictionaryCanonical_ordinary_value normal raw processed active hActive word a]

/-- Packed source reads indexed by retained canonical word suffice for
the local call. An opposite layer imposes no read condition on digit 3. -/
theorem selectorHighDictionaryCanonicalValue_of_reads {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert active processed) (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))))
    (read : {word // AlignedBaseWithinCaps sites cap word} → ℤ)
    (hRead : ∀ w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))),
      read w = selectorHighDictionaryCanonicalValue normal raw processed w.val) :
    selectorHighDictionaryLocal (normal active) (word.val active)
        (fun a => read (selectorHighDictionaryOrdinaryKey word active a)) =
      selectorHighDictionaryCanonicalValue normal raw (insert active processed) word.val := by
  rw [selectorHighDictionaryCanonicalValue_insert normal raw processed active hActive word]
  simp only [selectorHighDictionaryLocal_eq_raw_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hRead _ (selectorHighDictionaryLayer_source_range sites cap processed
    (fun i => selectorHighDictionaryRawRadix (normal i))
    (fun i => selectorHighDictionaryRawRadix_le (normal i)) active word hWord a)]

theorem selectorHighDictionaryCanonicalValue_abs_le {n : ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ w, |raw w| ≤ B)
    (processed : Finset (Fin n)) (word : Fin n → Option (Bool × Bool)) :
    |selectorHighDictionaryCanonicalValue normal raw processed word| ≤ B*(3 : ℤ)^processed.card := by
  apply selectorHighDictionaryMixed_abs_le _ _ _ _ _ hB (by decide) hRaw
  intro i
  generalize h : normal i = b
  cases b
  · exact selectorHighOppositeWeight_abs_sum (word i)
  · exact selectorHighNormalWeight_abs_sum (word i)

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryRecord` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The dictionary always reads the ordinary variants, including for an
ordinary parent. It uses the same five-word layout as the zeta links. -/
def selectorHighDictionaryRecordBody (pChildren pLinks : ℕ) : Stmt :=
  .call pChildren [v 0,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .call pLinks [v 6,v 7,v 8,v 4,k 1,k 0,v 9] 0

open Classical in
theorem selectorHighDictionaryRecord_meets {G : Type} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChildren pChild pKey pCompact pPair pPack pLinks pRank decoded mask digits keys
      src offsets dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+4 < lim.depth) (hDecoded : decoded+n ≤ lim.space)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+2^Fintype.card (Fin n) ≤ lim.space)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let parent := ranking.symm row
    (∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) →
    Meets lim P entry d [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,dst] μ
      (660*n+1500)
      (fun ret out => ret = 0 ∧ out dst = ((src+row.val : ℕ) : ℤ) ∧
        (∀ j : Fin 4, out (dst+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = μ (decoded+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro ranking parent hRaw
  let child := fun j : Fin 4 => alignedCappedBaseOffsetKey sites cap
    (selectorHighDictionaryOrdinaryKey parent coord j)
  let off (code : Fin (2^Fintype.card (Fin n))) :=
    (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc
  let code (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).1.val else 0
  let pos (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).2.val else 0
  let offset (i : ℕ) := if hi : i < 4 then off (child ⟨i,hi⟩).1 else 0
  have hEq (j : Fin 4) : (ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val =
      off (child j).1+(child j).2.val := rfl
  have hCoord := coord.isLt
  have hRow := row.isLt
  have hRun := selectorHighZetaChildKeys_meets (d := d+1) sites cap parent coord
    hChildren hChild hKey hCompact hPair hPack hDepth hDecoded hMask hKeys hSpace hSmall
    hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hRaw
  apply Meets.of_body he
  unfold selectorHighDictionaryRecordBody
  light_call hRun with ret mem hPost
  obtain ⟨rfl,hPairs,hKeepRaw,hKeep⟩ := hPost
  have hOffsetsFit : offsets ≤ lim.space := (Nat.le_add_right ..).trans hOff
  have hResolve := selectorHighZetaLinks_meets (μ := mem) (d := d+1) (row := row.val)
    (src := src) (offsets := offsets) (keys := keys) (dst := dst) (zeroCell := 0)
    true code pos offset hLinks hRank (by omega) hDst (by omega) (by omega) hSpace hSmall
    hOffsetsFit hKeys hDstKeys (by
      intro _ i hi
      let j : Fin 4 := ⟨i,hi⟩
      have hC := (child j).1.isLt
      have hR := (ranking (selectorHighDictionaryOrdinaryKey parent coord j)).isLt
      rw [hEq j] at hR
      change off (child j).1+(child j).2.val < (∑ c, alignedMaskBlockSize sites cap c) at hR
      have hOff₀ : Outside dst 5 (offsets+(child j).1.val) := by unfold Apart Outside at *; omega
      have hOff₁ : mem (offsets+(child j).1.val) = (off (child j).1 : ℤ) := by
        rw [hKeep _ (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)
          (by unfold Apart Outside at *; omega)]
        exact hOffsets (child j).1
      simp only [code,pos,offset,dif_pos hi]
      change offsets+(child j).1.val < lim.space ∧ Outside dst 5 (offsets+(child j).1.val) ∧
        mem (keys+2*j.val) = ((child j).1.val : ℤ) ∧
        mem (keys+(2*j.val+1)) = ((child j).2.val : ℤ) ∧
        mem (offsets+(child j).1.val) = (off (child j).1 : ℤ) ∧
        src+off (child j).1+(child j).2.val < lim.space
      refine ⟨?_,hOff₀,(hPairs j).1,?_,hOff₁,?_⟩
      · exact (Nat.add_lt_add_left hC _).trans_le hOff
      · rw [← Nat.add_assoc keys (2*j.val) 1]
        exact (hPairs j).2
      · rw [Nat.add_assoc]
        exact (Nat.add_lt_add_left hR _).trans_le hSrc)
  refine Ends.callTo hResolve ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hParent,hVariants,hPres⟩
  refine ⟨hRet,hParent,?_,?_,fun x hm hd hk ho => (hPres x ho).trans (hKeep x hm hd hk)⟩
  · intro j
    simpa only [↓reduceIte,code,pos,offset,dif_pos j.isLt,Fin.eta,hEq,Nat.add_assoc]
      using hVariants j.val j.isLt
  · intro i
    exact (hPres _ (by have := i.isLt; unfold Apart Outside at *; omega)).trans (hKeepRaw i)

/-- The first ordinary variant points to the expanded fiber row. The
original decoded letter selects which of its five values to pack. -/
def selectorHighDictionaryPackPointerBody : Stmt :=
  .store (v 5) (v 4 +' k 5 *' (M (v 0 +' k 1) -' v 3) +' M (v 1 +' v 2) +' k 1) ;;
  .set 0 (k 0)

theorem selectorHighDictionaryPackPointer_meets
    {lim : Limits} {P : Program} {d entry row decoded coord src expanded dst fibers fiber : ℕ}
    {μ : ℕ → ℤ} (letter : Fin 5)
    (he : P[entry]? = some selectorHighDictionaryPackPointerBody)
    (hRow : row+2 ≤ lim.space) (hDecoded : decoded+coord < lim.space)
    (hDst : dst < lim.space) (hExpanded : expanded+5*fibers ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hFiber : fiber < fibers) (hSource : src+fibers ≤ lim.space)
    (hRank : μ (row+1) = ((src+fiber : ℕ) : ℤ))
    (hLetter : μ (decoded+coord) = (letter.val : ℤ)) :
    let pointer := expanded+5*fiber+letter.val+1
    Meets lim P entry d [row,decoded,coord,src,expanded,dst] μ 60
      (fun ret out => ret = 0 ∧ out dst = (pointer : ℤ) ∧ SameOutside μ out dst 1) := by
  intro pointer
  have hCol := letter.isLt
  have h₁ : ((row : ℤ)+1).toNat = row+1 := by omega
  have h₂ : ((decoded : ℤ)+coord).toNat = decoded+coord := by omega
  have hPtr : (pointer : ℤ) ≤ lim.word := by dsimp [pointer]; omega
  apply Meets.of_body he
  unfold selectorHighDictionaryPackPointerBody
  light_store dst (pointer : ℤ) using h₁,h₂,hRank,hLetter,pointer,Nat.cast_add,Nat.cast_mul
  refine Ends.setTo 0 ⟨rfl,by simp,?_⟩ (by light_side) (by light_time)
  intro i hi
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

/-- Run the ordinary-variant resolver with source base zero, then use
its first rank and the retained letter to emit a packed source pointer. -/
def selectorHighDictionaryMappedRowBody (pRecord pPointer : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,k 0,v 6,v 7,v 8] 11 ;;
  .call pPointer [v 8,v 1,v 5,k 0,v 9,v 10] 0

theorem selectorHighDictionaryMappedRow_meets
    {lim : Limits} {P : Program} {d entry pRecord pPointer n decoded mask digits keys coord
      rank offsets row expanded dst fibers fiber : ℕ} {μ : ℕ → ℤ}
    (letter : Fin 5)
    (he : P[entry]? = some (selectorHighDictionaryMappedRowBody pRecord pPointer))
    (hp : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRow : row+2 ≤ lim.space) (hDecoded : decoded+coord < lim.space)
    (hDst : dst < lim.space) (hExpanded : expanded+5*fibers ≤ lim.space)
    (hFiber : fiber < fibers)
    (hArg : ∀ z ∈ ([n,decoded,mask,digits,keys,coord,rank,offsets,row] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hRec : Meets lim P pRecord (d+1) [n,decoded,mask,digits,keys,coord,0,rank,offsets,row]
      μ (660*n+1500) (fun _ out => out (row+1) = (fiber : ℤ) ∧
        out (decoded+coord) = (letter.val : ℤ) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x →
          Outside keys 8 x → Outside row 5 x → out x = μ x)) :
    Meets lim P entry d [n,decoded,mask,digits,keys,coord,rank,offsets,row,expanded,dst]
      μ (660*n+1620)
      (fun ret out => ret = 0 ∧ out dst = ((expanded+5*fiber+letter.val+1 : ℕ) : ℤ) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x →
          Outside row 5 x → Outside dst 1 x → out x = μ x) := by
  have hn := hArg n (by simp)
  have hx := hArg decoded (by simp)
  have hm := hArg mask (by simp)
  have hd := hArg digits (by simp)
  have hk := hArg keys (by simp)
  have hc := hArg coord (by simp)
  have hr := hArg rank (by simp)
  have ho := hArg offsets (by simp)
  have hrow := hArg row (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryMappedRowBody
  light_call hRec with ret mem hPost
  obtain ⟨hRank,hLetter,hKeep⟩ := hPost
  have hPtr := selectorHighDictionaryPackPointer_meets (d := d+1) letter hp hRow hDecoded hDst
    hExpanded hSpace hFive hFiber (by omega : 0+fibers ≤ lim.space)
    (by simpa only [Nat.zero_add] using hRank) hLetter
  refine Ends.callTo hPtr ?_ (by light_side) hDepth (by light_time)
  rintro _ out ⟨hRet,hOut,hFrame⟩
  exact ⟨hRet,hOut,fun x hm hd hk hr hs => (hFrame x hs).trans (hKeep x hm hd hk hr)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighRankedDictionary` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Drop the zeta zero-sentinel argument when dispatching a dictionary
row through the common dense-rank adapter. -/
def selectorHighDictionaryRecordAdapterBody (pRecord : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 10] 0

theorem selectorHighDictionaryRecordAdapter_meets {lim : Limits} {P : Program}
    {d entry pRecord n decoded mask digits keys coord src rank offsets zeroCell dst : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hDepth : d < lim.depth)
    (hRecord : Meets lim P pRecord (d+1) [n,decoded,mask,digits,keys,coord,src,rank,offsets,dst]
      μ (660*n+1500) post)
    (hWords : ∀ x ∈ ([n,decoded,mask,digits,keys,coord,src,rank,offsets,dst] : List ℕ), (x : ℤ) ≤ lim.word) :
    Meets lim P entry d [n,decoded,mask,digits,keys,coord,src,rank,offsets,zeroCell,dst]
      μ (660*n+1520) post := by
  have := hWords n (by simp)
  have := hWords decoded (by simp)
  have := hWords mask (by simp)
  have := hWords digits (by simp)
  have := hWords keys (by simp)
  have := hWords coord (by simp)
  have := hWords src (by simp)
  have := hWords rank (by simp)
  have := hWords offsets (by simp)
  have := hWords dst (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryRecordAdapterBody
  exact Ends.callTo hRecord (by simp) (by light_side) hDepth (by light_time)

private theorem dictionaryBoundedAdd_ne_of_outside {base count offset x : ℕ}
    (hx : Outside base count x) (hi : offset < count) : base+offset ≠ x := by
  unfold Outside at hx
  omega

set_option maxHeartbeats 450000 in
open Classical in
/-- Native dense capped rank through parent decoding and dictionary
record production, using the same resolver as the zeta link path. -/
theorem selectorHighCappedRankedDictionary_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRecord pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let S : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let parent := ranking.symm row
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,row.val,levels,S,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits)
      (fun ret out => ret = 0 ∧ out dst = ((src+row.val : ℕ) : ℤ) ∧
        (∀ j : Fin 4, out (dst+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) ∧
        ∀ x < fr, x ≠ slot → Outside maskTape n x → Outside labelTape n x → Outside decoded n x →
          Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro S ranking parent key hC hL hCB hLB
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  change offsets+(S+1) ≤ fr at hOff
  have hOffBase : offsets+S ≤ fr := by omega
  have hRank := row.isLt
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let updated := Function.update μ slot (key.1.val : ℤ)
  let ready (mem : ℕ → ℤ) : Prop :=
    (∀ i : Fin n, mem (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) ∧
    ∀ x < fr, Outside maskTape n x → Outside labelTape n x → Outside decoded n x → mem x = updated x
  refine selectorHighZetaRankedLinks_meets (alignedMaskBlockSize sites cap) row ready _ he hl hLookup hs
    (by omega) (by omega) hPowers hSlot hSpace (by omega) hBinary hFit hLevels (by omega)
    hPowSearch hOffsets ?_ ?_ ?_
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · dsimp only
    rw [← hKeyEq]
    have hPow' : Seg updated powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      have hNe : powers+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotPow hi
      exact Function.update_of_ne hNe (key.1.val : ℤ) μ)
    have hData2' (i : ℕ) (hi : i < n) : updated (p2+i) = ((2^i : ℕ) : ℤ) := by
      have hNe : p2+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotP2 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : updated (p4+i) = ((4^i : ℕ) : ℤ) := by
      have hNe : p4+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotP4 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData4 i hi)
    exact (selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd hDecode hDigit
      hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
      hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded
      hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask
      hDecodedLabels hData2' hData4' hC hL hCB hLB).mono le_rfl (fun _ _ h => h.2)
  · rintro mem ⟨hRaw,hKeep⟩
    have hOff' (code : Fin S) : mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      have hj := code.isLt
      rw [hKeep _ (by omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)]
      have hNe : offsets+code.val ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotOff hj
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hOffsets code.castSucc)
    have hRunRow := selectorHighDictionaryRecord_meets (d := d+2) sites cap coord row hRecord
      hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup hDepth (by omega)
      hMask hDigits hKeys hDst hSpace hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw
      hKeysMask hKeysDigits hDstKeys hDstRaw (by omega) hDstOff hMaskOff hDigitsOff hKeysOff
      hSrc hOff' hRaw
    have hSrcWord : (src : ℤ) ≤ lim.word := by omega
    have hRowWord : (row.val : ℤ) ≤ lim.word := by omega
    refine (selectorHighDictionaryRecordAdapter_meets hLinkRow (by omega) hRunRow ?_).mono le_rfl ?_
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rintro ret out ⟨hRet,hBase,hLinks',hRestore,hFrame⟩
    refine ⟨hRet,hBase,hLinks',fun i => (hRestore i).trans (hRaw i),fun x hx hs' hMT hLT hDec hM hL hK hDst' => ?_⟩
    rw [hFrame x hM hL hK hDst',hKeep x hx hMT hLT hDec]
    exact Function.update_of_ne hs' (key.1.val : ℤ) μ

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryClassify` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Limits 0 through 4 admit just ordinary digits up to that limit.
Limit 5 denotes a site that was already transformed. -/
def selectorHighDictionaryDigitAcceptBody : Stmt :=
  .set 4 (M (v 1 +' v 3)) ;;
  .set 5 (M (v 0 +' v 3)) ;;
  .ite (v 4 =' k 5) (.set 0 (k 1))
    (.ite (v 5 =' k 0) (.set 0 (k 0))
      (.ite (v 4 <' v 5) (.set 0 (k 0)) (.set 0 (k 1))))

theorem selectorHighDictionaryDigitAccept_meets
    {lim : Limits} {P : Program} {d entry decoded limits i bound : ℕ} {μ : ℕ → ℤ}
    {a : ℤ} (he : P[entry]? = some selectorHighDictionaryDigitAcceptBody)
    (hSrc : decoded+i < lim.space) (hLimit : limits+i < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hA : 0 ≤ a ∧ a ≤ 4) (hBound : bound ≤ 5)
    (hRaw : μ (decoded+i) = a) (hRead : μ (limits+i) = (bound : ℤ)) :
    Meets lim P entry d [decoded,limits,0,i] μ 50 (fun ret out =>
      ret = (if bound = 5 ∨ (0 < a ∧ a ≤ (bound : ℤ)) then 1 else 0) ∧ out = μ) := by
  have hD : ((decoded : ℤ)+i).toNat = decoded+i := by omega
  have hL : ((limits : ℤ)+i).toNat = limits+i := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryDigitAcceptBody
  light_set (bound : ℤ) using hL,hRead
  light_set a using hD,hRaw
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hh : bound = 5 := by
      have h' : (bound : ℤ) = 5 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
      exact_mod_cast h'
    exact Ends.setTo 1 ⟨by simp [hh],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hh : bound ≠ 5 := by
      intro e
      subst bound
      exact h (by simp [Cond.Holds,Expr.val,frame,setLocal])
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro z
      have hz : a = 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using z
      exact Ends.setTo 0 ⟨by simp [hh,hz],rfl⟩ (by light_side) (by light_time)
    · intro z
      have hz : a ≠ 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using z
      have ha : 0 < a := by omega
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro j
        have hj : (bound : ℤ) < a := by simpa [Cond.Holds,Expr.val,frame,setLocal] using j
        exact Ends.setTo 0 ⟨by simp [hh,not_le.mpr hj],rfl⟩ (by light_side) (by light_time)
      · intro j
        have hj : a ≤ (bound : ℤ) := by simpa [Cond.Holds,Expr.val,frame,setLocal] using j
        exact Ends.setTo 1 ⟨by simp [ha,hj],rfl⟩ (by light_side) (by light_time)

private theorem highZetaLabel_code (j : Fin 4) :
    selectorHighAnchorLetterCode (some (highZetaLabel j)) = (j.val : ℤ)+1 := by
  fin_cases j <;> decide

theorem selectorHighDictionaryLetter_code_bounds (x : Option (Bool × Bool)) :
    0 ≤ selectorHighAnchorLetterCode x ∧ selectorHighAnchorLetterCode x ≤ 4 := by
  cases x with
  | none => decide
  | some a =>
    obtain ⟨j,rfl⟩ := highZetaLabel.surjective a
    rw [highZetaLabel_code]
    have := j.isLt
    omega

theorem selectorHighDictionaryDigit_iff (a : Option (Bool × Bool)) {radix : ℕ}
    (hr : radix ≤ 4) :
    (0 < selectorHighAnchorLetterCode a ∧ selectorHighAnchorLetterCode a ≤ (radix : ℤ)) ↔
      ∃ j : Fin radix, a = some (highZetaLabel (j.castLE hr)) := by
  constructor
  · intro h
    cases a with
    | none => simp [selectorHighAnchorLetterCode] at h
    | some b =>
      obtain ⟨j,rfl⟩ := highZetaLabel.surjective b
      rw [highZetaLabel_code] at h
      refine ⟨⟨j.val,by omega⟩,?_⟩
      rfl
  · rintro ⟨j,rfl⟩
    rw [highZetaLabel_code]
    have := j.isLt
    change 0 < (j.val : ℤ)+1 ∧ (j.val : ℤ)+1 ≤ (radix : ℤ)
    omega

open Classical in
/-- Check decoded capped-row membership by a read-only scan. The existing
minimum loop computes the conjunction of its one-word checks. -/
theorem selectorHighDictionaryClassify_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pTest decoded limits : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (he : P[entry]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    Meets lim P entry d [n,1,decoded,limits,0] μ (selectorHighOwnerScanTime n 50)
      (fun ret out => out = μ ∧ ret =
        if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
        then 1 else 0) := by
  let valid (i : Fin n) := i ∈ processed ∨
    (0 < selectorHighAnchorLetterCode (word.val i) ∧
      selectorHighAnchorLetterCode (word.val i) ≤ (radix i : ℤ))
  let value (i : ℕ) : ℕ := if h : i < n then if valid ⟨i,h⟩ then 1 else 0 else 1
  have hValue (i : ℕ) : value i ≤ 1 := by
    dsimp [value]
    split
    · split <;> omega
    · omega
  have hMin (k : ℕ) :
      selectorHighOwnerPrefixMin value 1 k = (if ∀ j < k, value j = 1 then 1 else 0) := by
    induction k with
    | zero => simp [selectorHighOwnerPrefixMin]
    | succ k ih =>
      rw [selectorHighOwnerPrefixMin,ih]
      have hEq : (∀ j < k+1, value j = 1) ↔ value k = 1 ∧ ∀ j < k, value j = 1 := by
        constructor
        · intro h
          exact ⟨h k (by omega),fun j hj => h j (by omega)⟩
        · rintro ⟨h₁,h₂⟩ j hj
          rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|hj'
          · exact h₁
          · exact h₂ _ hj'
      by_cases hPrev : ∀ j < k, value j = 1
      · by_cases hCurrent : value k = 1
        · have hNext := hEq.mpr ⟨hCurrent,hPrev⟩
          simp only [if_pos hPrev,if_pos hNext,hCurrent,min_self]
        · have hNext : ¬ ∀ j < k+1, value j = 1 := fun h => hCurrent (hEq.mp h).1
          have hZero : value k = 0 := by have := hValue k; omega
          simp only [if_pos hPrev,if_neg hNext,hZero,Nat.zero_min]
      · have hNext : ¬ ∀ j < k+1, value j = 1 := fun h => hPrev (hEq.mp h).2
        simp only [if_neg hPrev,if_neg hNext,Nat.min_zero]
  have hMem :
      (∀ j < n, value j = 1) ↔ word ∈ Set.range
        (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) := by
    rw [selectorHighDictionaryLayerEmbedding_mem_range]
    constructor
    · intro h i
      have hi := (h i.val i.val.isLt)
      have hv : valid ⟨i.val,i.val.isLt⟩ := by
        by_contra hn
        simp [value,i.val.isLt,hn] at hi
      exact (selectorHighDictionaryDigit_iff _ (hRadix i.val)).mp (hv.resolve_left i.property)
    · intro h j hj
      let i : Fin n := ⟨j,hj⟩
      have hv : valid i := by
        by_cases hi : i ∈ processed
        · exact Or.inl hi
        · exact Or.inr ((selectorHighDictionaryDigit_iff _ (hRadix i)).mpr (h ⟨i,hi⟩))
      simpa only [value,dif_pos hj] using (if_pos hv : (if valid i then 1 else 0 : ℕ) = 1)
  refine (selectorHighOwnerScan_meets value he hDepth (by omega) (by omega)
    (fun i _ => hValue i) ?_).mono le_rfl ?_
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    let limDigit := if j ∈ processed then 5 else radix j
    have hL : limDigit ≤ 5 := by dsimp [limDigit]; split; omega; have := hRadix j; omega
    have hStep := selectorHighDictionaryDigitAccept_meets (d := d+1) ht (by omega) (by omega)
      hSpace hFive (selectorHighDictionaryLetter_code_bounds (word.val j)) hL (hRaw j) (hLimits j)
    refine hStep.mono le_rfl ?_
    intro ret out ⟨hr,ho⟩
    refine ⟨?_,ho⟩
    rw [hr]
    simp only [value,dif_pos hi]
    change _ = ((if valid j then 1 else 0 : ℕ) : ℤ)
    by_cases hj : j ∈ processed
    · simp [valid,limDigit,hj]
    · have hNe : radix j ≠ 5 := by have := hRadix j; omega
      simp [valid,limDigit,hj,hNe]
  · rintro ret out ⟨hr,ho⟩
    refine ⟨ho,?_⟩
    rw [hr,hMin]
    by_cases h : ∀ j < n, value j = 1
    · rw [if_pos h,if_pos (hMem.mp h)]
      rfl
    · rw [if_neg h,if_neg (fun hm => h (hMem.mpr hm))]
      rfl

/-- Invalid capped ranks have zero pack pointers. The valid branch alone
reads the rank record and the original letter. -/
def selectorHighDictionaryGuardedPackBody (pClass pPointer : ℕ) : Stmt :=
  .call pClass [v 0,k 1,v 1,v 2,k 0] 8 ;;
  .ite (v 8 =' k 1) (.call pPointer [v 3,v 1,v 4,v 5,v 6,v 7] 0)
    (.store (v 7) (k 0) ;; .set 0 (k 0))

theorem selectorHighDictionaryGuardedPack_meets
    {lim : Limits} {P : Program} {d entry pClass pPointer n decoded limits row coord src expanded dst : ℕ}
    {μ : ℕ → ℤ} (valid : Prop) [Decidable valid] (pointer : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDst : dst < lim.space) (hN : (n : ℤ) ≤ lim.word) (hDecoded : (decoded : ℤ) ≤ lim.word)
    (hLimits : (limits : ℤ) ≤ lim.word)
    (hArgs : valid → (row : ℤ) ≤ lim.word ∧ (coord : ℤ) ≤ lim.word ∧ (src : ℤ) ≤ lim.word ∧ (expanded : ℤ) ≤ lim.word)
    (hClass : Meets lim P pClass (d+1) [n,1,decoded,limits,0] μ (selectorHighOwnerScanTime n 50)
      (fun ret out => out = μ ∧ ret = (if valid then 1 else 0)))
    (hPointer : valid → Meets lim P pPointer (d+1) [row,decoded,coord,src,expanded,dst] μ 60
      (fun ret out => ret = 0 ∧ out dst = pointer ∧ SameOutside μ out dst 1)) :
    Meets lim P entry d [n,decoded,limits,row,coord,src,expanded,dst] μ
      (selectorHighOwnerScanTime n 50+100)
      (fun ret out => ret = 0 ∧ out dst = (if valid then pointer else 0) ∧ SameOutside μ out dst 1) := by
  apply Meets.of_body he
  unfold selectorHighDictionaryGuardedPackBody
  light_call hClass with ret mem hPost
  obtain ⟨rfl,hRet⟩ := hPost
  have hBit : 0 ≤ ret ∧ ret ≤ 1 := by rw [hRet]; split <;> omega
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hIsOne : ret = 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
    have hV : valid := by by_contra hn; simp [hn,hIsOne] at hRet
    obtain ⟨hRow,hCoord,hSrc,hExpanded⟩ := hArgs hV
    exact Ends.callTo (hPointer hV) (fun _ _ p => by simpa [if_pos hV,frame,setLocal] using p)
      (by light_side) hDepth (by light_time)
  · intro h
    have hNotOne : ret ≠ 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
    have hNV : ¬valid := fun hv => hNotOne (by simpa only [if_pos hv] using hRet)
    light_store dst (0 : ℤ)
    refine Ends.setTo 0 ⟨rfl,by simp [hNV],?_⟩ (by light_side) (by light_time)
    intro i hi
    exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

open Classical in
/-- A guarded pack row has precisely the pointer for its retained digit
and canonical fiber key, or zero for an index outside the active layer. -/
theorem selectorHighDictionaryCappedPack_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pClass pTest pPointer decoded limits row src expanded dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hp : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space)
    (hRow : row+2 ≤ lim.space) (hDst : dst < lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    let capped := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let fiber := (ranking (selectorHighDictionaryFiberKey word coord)).val
    let valid := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
    expanded+5*capped ≤ lim.space → src+capped ≤ lim.space →
    (valid → μ (row+1) = ((src+fiber : ℕ) : ℤ)) →
    Meets lim P entry d [n,decoded,limits,row,coord.val,src,expanded,dst] μ
      (selectorHighOwnerScanTime n 50+100)
      (fun ret out => ret = 0 ∧ out dst =
        (if valid then (expanded : ℤ)+5*fiber+selectorHighAnchorLetterCode (word.val coord)+1
          else 0) ∧ SameOutside μ out dst 1) := by
  intro capped ranking fiber valid hExpanded hSource hRank
  let code := selectorHighAnchorLetterCode (word.val coord)
  have hCode : 0 ≤ code ∧ code ≤ 4 := selectorHighDictionaryLetter_code_bounds _
  let letter : Fin 5 := ⟨code.toNat,by omega⟩
  have hDigit : (letter.val : ℤ) = code := Int.toNat_of_nonneg hCode.1
  let pointer : ℤ := (expanded : ℤ)+5*fiber+code+1
  have hClass := selectorHighDictionaryClassify_meets (d := d+1) sites cap processed radix hRadix
    word hc ht (by omega) hSpace hFive hRawFit hLimitsFit hRaw hLimits
  have hCoord := coord.isLt
  have hV := (ranking (selectorHighDictionaryFiberKey word coord)).isLt
  refine selectorHighDictionaryGuardedPack_meets (coord := coord.val) (expanded := expanded) (src := src)
    (row := row) (n := n) (decoded := decoded) (limits := limits) valid pointer he (by omega)
    hSpace (by omega) hDst (by omega) (by omega) (by omega) (fun _ => by omega) ?_ ?_
  · exact hClass
  · intro hv
    have hLetter : μ (decoded+coord.val) = (letter.val : ℤ) := (hRaw coord).trans hDigit.symm
    refine (selectorHighDictionaryPackPointer_meets letter hp hRow (by omega) hDst hExpanded
      hSpace hFive hV hSource (hRank hv) hLetter).mono le_rfl ?_
    rintro ret out ⟨hr,ho,hf⟩
    exact ⟨hr,by simpa only [pointer,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,hDigit] using ho,hf⟩

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryGuardedLayer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Context stores the record and guard table bases. An inactive rank
gets five zeros without reading its record or any source cells. -/
def selectorHighDictionaryGuardedJobBody (pJob pFill : ℕ) : Stmt :=
  .ite (M (M (v 0 +' k 1) +' v 1) =' k 1)
    (.call pJob [M (v 0),v 1,v 2] 0)
    (.call pFill [k 5,v 2,k 0] 0)

theorem selectorHighDictionaryGuardedJob_meets
    {lim : Limits} {P : Program} {d entry pJob pFill ctx records marks i dst : ℕ} {μ : ℕ → ℤ}
    (active : Bool) (value : Fin 5 → ℤ)
    (he : P[entry]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hf : P[pFill]? = some oracleOneFillBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hCtx : ctx+2 ≤ lim.space) (hMark : marks+i < lim.space) (hDst : dst+5 ≤ lim.space)
    (hMarks : μ (ctx+1) = (marks : ℤ)) (hRecords : μ ctx = (records : ℤ))
    (hRecordsFit : records ≤ lim.space)
    (hActive : μ (marks+i) = (if active then 1 else 0))
    (hJob : active = true → Meets lim P pJob (d+1) [records,i,dst] μ 200 (fun _ out =>
      Seg out dst (List.ofFn value) ∧ SameOutside μ out dst 5)) :
    Meets lim P entry d [ctx,i,dst] μ 240 (fun _ out =>
      (∀ l : Fin 5, out (dst+l.val) = if active then value l else 0) ∧
      SameOutside μ out dst 5) := by
  have hc : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hm : ((marks : ℤ)+i).toNat = marks+i := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryGuardedJobBody
  refine Ends.iteLast ?_ ?_ (by cases active <;> light_side [hc,hm,hMarks,hActive]) (by light_time)
  · intro h
    have hA : active = true := by
      have h' : (if active then (1 : ℤ) else 0) = 1 := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hc,hm,hMarks,hActive] using h
      cases active <;> simp_all
    refine Ends.callTo (hJob hA) ?_ (by light_side [hRecords]) hDepth (by light_time)
    rintro ret out ⟨hOut,hKeep⟩
    refine ⟨fun l => ?_,hKeep⟩
    have hGet := hOut.get (i := l.val) (by simpa only [List.length_ofFn] using l.isLt)
    simpa only [hA,ite_true,List.getElem_ofFn,Fin.eta] using hGet
  · intro h
    have hA : active = false := by
      have h' : ¬ (if active then (1 : ℤ) else 0) = 1 := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hc,hm,hMarks,hActive] using h
      cases active <;> simp_all
    have hFill := oracleOneFill_meets (d := d+1) (μ := μ) (value := 0) hf hSpace hDst (by omega)
    refine Ends.callTo hFill ?_ (by light_side) hDepth (by light_time [oracleOneFillTime])
    rintro ret out ⟨_,hOut,hKeep⟩
    exact ⟨fun l => by simpa [hA] using hOut l.val l.isLt,hKeep⟩

/-- Execute a coordinate layer in canonical rank order and zero inactive
rows. Source reads are required only for active rows and used columns. -/
theorem selectorHighDictionaryGuardedLayer_meets
    {lim : Limits} {P : Program} {d entry pGuard pJob pFill pFiber pCoord
      ctx records marks dst count fr : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hDst : dst+count*5 ≤ fr)
    (hCtxSep : Apart dst (count*5) ctx 2)
    (hMarksSep : Apart dst (count*5) marks count)
    (hRecSep : Apart dst (count*5) records (5*count))
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hActive : ∀ i < count, μ (marks+i) = (if active i then 1 else 0))
    (hRead : ∀ i < count, active i = true → ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside dst (count*5) (address i j) ∧ |μ (address i j)| ≤ B)) :
    Meets lim P entry d [count,dst,5,ctx] μ (walshDenseSweepTime count 240)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ i < count, ∀ l : Fin 5, out (dst+i*5+l.val) = if active i then
          selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
            (fun j => μ (address i j)) else 0) ∧
        ∀ z < fr, Outside dst (count*5) z → out z = μ z) := by
  let value (i : ℕ) (l : Fin 5) := selectorHighDictionaryLocal normal
    (selectorHighDictionaryLabels l) (fun j => μ (address i j))
  let output (i j : ℕ) := if h : j < 5 then if active i then value i ⟨j,h⟩ else 0 else 0
  refine (walshDenseSweep_meets output (fun _ => True) he (by omega) hSpace hFr hDst
    (by decide) (by omega) (fun _ _ _ => trivial) (tick := 240) ?_).mono le_rfl ?_
  · intro i hi mem hKeep
    have hKeep' (z : ℕ) (hZ : z < fr) (hO : Outside dst (count*5) z) : mem z = μ z :=
      hKeep z hZ hO trivial
    have hm : mem (ctx+1) = (marks : ℤ) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans hContext.2
    have hr : mem ctx = (records : ℤ) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans hContext.1
    have ha : mem (marks+i) = (if active i then 1 else 0) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans (hActive i hi)
    have hRun := selectorHighDictionaryGuardedJob_meets (d := d+1) (μ := mem)
      (dst := dst+i*5) (active i) (value i) hg hz (by omega) hSpace hFive
      (by omega) (by omega) (by omega) hm hr (by omega) ha
    refine (hRun ?_).mono le_rfl ?_
    · intro hA
      have hPtr (j : Fin 4) : mem (records+5*i+(j.val+1)) = (address i j : ℤ) := by
        have := j.isLt
        exact (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans (hRead i hi hA j).1
      have hMem (j : Fin 4) (hu : normal = true ∨ j.val < 3) :
          mem (address i j) = μ (address i j) := by
        obtain ⟨hFit,hSep,_⟩ := (hRead i hi hA j).2 hu
        exact hKeep' _ hFit hSep
      refine (selectorHighDictionaryLayerJob_meets (d := d+2) (μ := mem) (dst := dst+i*5)
        normal (address i) B hj hf hc (by omega) (by omega) (by omega) hSpace hFive hWord hPtr
        (fun j hu => ⟨by have := ((hRead i hi hA j).2 hu).1; omega,
          by rw [hMem j hu]; exact ((hRead i hi hA j).2 hu).2.2⟩)).mono le_rfl ?_
      rintro ret out ⟨hData,hFrame⟩
      refine ⟨?_,hFrame⟩
      have hEq (l : Fin 5) : selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
          (fun j => mem (address i j)) = value i l := by
        cases normal
        · have hh : (fun j : Fin 3 => mem (address i j.castSucc)) =
              fun j : Fin 3 => μ (address i j.castSucc) :=
            funext fun j => hMem j.castSucc (Or.inr j.isLt)
          simp only [value,selectorHighDictionaryLocal,Bool.false_eq_true,ite_false,hh]
        · have hh : (fun j : Fin 4 => mem (address i j)) = fun j => μ (address i j) :=
            funext fun j => hMem j (Or.inl rfl)
          simp only [value,selectorHighDictionaryLocal,ite_true,hh]
      simpa only [hEq] using hData
    · rintro ret out ⟨hData,hFrame⟩
      refine ⟨?_,fun z _ hz _ => hFrame z hz⟩
      intro f hf
      simpa only [output,dif_pos hf] using hData ⟨f,hf⟩
  · rintro ret out ⟨hRet,hData,hFrame⟩
    refine ⟨hRet,?_,fun z hz ho => hFrame z hz ho trivial⟩
    intro i hi l
    simpa only [output,value,dif_pos l.isLt,Fin.eta] using hData i hi l.val l.isLt

/-- A canonical-rank layer and its pack share the same rank capacity.
The pack map is zero at rejected ranks, and only retained outputs may
point into active fibers. -/
theorem selectorHighDictionaryGuardedPackedLayer_meets
    {lim : Limits} {P : Program} {d entry pLayer pPack capped expanded ctx map dst fr : ℕ}
    {μ : ℕ → ℤ} (active retained : ℕ → Bool)
    (row : ℕ → ℕ) (letter : ℕ → Fin 5) (value : ℕ → Fin 5 → ℤ)
    (he : P[entry]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hExpanded : expanded+capped*5 ≤ fr) (hCtx : ctx ≤ fr)
    (hMap : map+capped ≤ fr) (hDst : dst+capped ≤ fr)
    (hMapExpanded : Apart expanded (capped*5) map capped)
    (hDstExpanded : Apart dst capped expanded (capped*5)) (hDstMap : Apart dst capped map capped)
    (hRows : ∀ j < capped, retained j = true → row j < capped ∧ active (row j) = true)
    (hValue : ∀ j < capped, retained j = true → |value (row j) (letter j)| ≤ lim.word)
    (hPacked : ∀ j < capped, μ (map+j) =
      (if retained j then ((expanded+row j*5+(letter j).val+1 : ℕ) : ℤ) else 0))
    (hLayer : Meets lim P pLayer (d+1) [capped,expanded,5,ctx] μ
      (walshDenseSweepTime capped 240) (fun _ out =>
        (∀ i < capped, ∀ l : Fin 5, out (expanded+i*5+l.val) = if active i then value i l else 0) ∧
        ∀ z < fr, Outside expanded (capped*5) z → out z = μ z)) :
    Meets lim P entry d [capped,expanded,ctx,capped,map,dst] μ
      (325*capped+85) (fun _ out =>
        (∀ j < capped, out (dst+j) = if retained j then value (row j) (letter j) else 0) ∧
        ∀ z < fr, Outside expanded (capped*5) z → Outside dst capped z → out z = μ z) := by
  let source (j : ℕ) := if retained j then expanded+row j*5+(letter j).val+1 else 0
  have hSrc (j : ℕ) (hj : j < capped) : source j ≤ expanded+capped*5 := by
    dsimp [source]
    split
    · rename_i hR
      have := (hRows j hj hR).1
      have := (letter j).isLt
      omega
    · omega
  have hPositive (j : ℕ) (hj : 0 < source j) : retained j = true := by
    by_contra hn
    simp [source,hn] at hj
  have hCapped : capped ≤ lim.space := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryPackedLayerBody
  light_call hLayer using walshDenseSweepTime with ret mem hPost
  obtain ⟨hLayerOut,hKeep⟩ := hPost
  have hMapRead (j : ℕ) (hj : j < capped) : mem (map+j) = (source j : ℤ) := by
    rw [hKeep _ (by omega) (by unfold Apart Outside at *; omega),hPacked j hj]
    unfold source
    split <;> rfl
  have hRead (j : ℕ) (hj : j < capped) (hR : retained j = true) :
      mem (source j-1) = value (row j) (letter j) := by
    obtain ⟨hRank,hActive⟩ := hRows j hj hR
    simpa only [source,hR,ite_true,Nat.add_sub_cancel,hActive] using hLayerOut (row j) hRank (letter j)
  have hPack := selectorPackTileOperand_meets (d := d+1) (μ := mem) source hp hMapRead
    (fun j hj => (hSrc j hj).trans (hExpanded.trans hFr))
    (fun j hj hP => by have := hPositive j hP; rw [hRead j hj this]; exact hValue j hj this)
    (hMap.trans hFr) (hDst.trans hFr) hDstMap
    (fun j hj hp => by
      have hS := hSrc j hj
      have hStart : expanded ≤ source j-1 := by
        have hR := hPositive j hp
        simp only [source,hR,ite_true,Nat.add_sub_cancel]
        omega
      rcases hDstExpanded with h | h <;> omega)
    hSpace (by omega)
  refine Ends.callTo hPack ?_ (by light_side) hDepth (by light_time [walshDenseSweepTime])
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨?_,fun z hz hE hD => (hFrame z hD).trans (hKeep z hz hE)⟩
  intro j hj
  by_cases hR : retained j = true
  · have hNZ : source j ≠ 0 := by simp [source,hR]
    simpa only [hR,ite_true,if_neg hNZ,hRead j hj hR] using hOut j hj
  · have hZero : source j = 0 := by simp [source,hR]
    simpa [hR,hZero] using hOut j hj

/-- Persist one active-fiber flag in the mark table consumed by the
guarded layer. The decoded parent and limit table are left alone. -/
def selectorHighDictionaryMarkBody (pClass : ℕ) : Stmt :=
  .call pClass [v 0,k 1,v 1,v 2,k 0] 4 ;;
  .store (v 3) (v 4) ;;
  .set 0 (k 0)

open Classical in
theorem selectorHighDictionaryMark_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pClass pTest decoded limits dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (he : P[entry]? = some (selectorHighDictionaryMarkBody pClass))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space) (hDst : dst < lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    let valid := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
    Meets lim P entry d [n,decoded,limits,dst] μ (selectorHighOwnerScanTime n 50+40)
      (fun ret out => ret = 0 ∧ out dst = (if valid then 1 else 0) ∧ SameOutside μ out dst 1) := by
  intro valid
  have hClass := selectorHighDictionaryClassify_meets (d := d+1) sites cap processed radix hRadix
    word hc ht (by omega) hSpace hFive hRawFit hLimitsFit hRaw hLimits
  apply Meets.of_body he
  unfold selectorHighDictionaryMarkBody
  light_call hClass with ret mem hPost
  obtain ⟨rfl,hRet⟩ := hPost
  have hBit : 0 ≤ ret ∧ ret ≤ 1 := by rw [hRet]; split <;> omega
  light_store dst ret
  refine Ends.setTo 0 ⟨rfl,(Function.update_self ..).trans hRet,?_⟩ (by light_side) (by light_time)
  intro i hi
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryPlanRow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one canonical rank once. Its four source addresses, active
fiber flag and retained-output pointer go directly to the layer tables. -/
def selectorHighDictionaryPlanRowBody (pRecord pMark pMap : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,k 0,v 20] 25 ;;
  .call pMark [v 0,v 13,v 19,v 22] 25 ;;
  .call pMap [v 0,v 13,v 21,v 20,v 17,v 18,v 24,v 23] 0

def selectorHighDictionaryPlanRowArgs
    (n rank levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src fiberLimits row outputLimits mark map expanded : ℕ) : List ℤ :=
  [n,rank,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
    mask,digits,keys,coord,src,fiberLimits,row,outputLimits,mark,map,expanded]

def selectorHighDictionaryPlanRowTime (n levels V bits : ℕ) : ℕ :=
  selectorHighZetaRankedLinksTime n levels V bits + 2*selectorHighOwnerScanTime n 50+240

theorem selectorHighDictionaryPlanRowTime_eq (n levels V bits : ℕ) :
    selectorHighDictionaryPlanRowTime n levels V bits =
      n*(172*Nat.log 2 (V+1)+116*bits+1510)+70*levels+2065 := by
  unfold selectorHighDictionaryPlanRowTime selectorHighZetaRankedLinksTime
    selectorHighZetaDecodeKeyTime selectorHighOwnerCatalogDecodeTime selectorHighOwnerCatalogDigitBudget
    exactQuotientTime selectorHighOwnerScanTime
  ring

set_option maxHeartbeats 750000 in
open Classical in
theorem selectorHighDictionaryPlanRow_meets {G : Type*} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRecord pMark pMap pClass pTest pPointer levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits row outputLimits mark map expanded V : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (rank : Fin (∑ c, alignedMaskBlockSize sites cap c))
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlanRowBody pRecord pMark pMap))
    (hm : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hp : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ lim.space) (hOLFit : outputLimits+n ≤ lim.space)
    (hMarkFit : mark < lim.space) (hMapFit : map < lim.space) (hRowFit : row+5 ≤ lim.space)
    (hMarkRow : Outside row 5 mark) (hMapRow : Outside row 5 map)
    (hMarkDecoded : Outside decoded n mark) (hMarkOutputLimits : Outside outputLimits n mark)
    (hMarkMap : mark ≠ map)
    (hKeepFL : ∀ i < n, keep (fiberLimits+i)) (hKeepOL : ∀ i < n, keep (outputLimits+i))
    (hFiberLimits : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOutputLimits : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ)) :
    let capped := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let word := ranking.symm rank
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    let fiber := (ranking (selectorHighDictionaryFiberKey word coord)).val
    let link := fun j : Fin 4 => (src+(ranking (selectorHighDictionaryOrdinaryKey word coord j)).val : ℕ)
    src+capped ≤ lim.space → expanded+5*capped ≤ lim.space →
    (∀ z ∈ selectorHighZetaRankedSweepArgs n rank.val levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src 0 row, z ≤ lim.word) →
    Meets lim P pRecord (d+1)
      (selectorHighZetaRankedSweepArgs n rank.val levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src 0 row)
      μ (selectorHighZetaRankedLinksTime n levels V bits) (fun _ out =>
        (∀ j : Fin 4, out (row+(j.val+1)) = (link j : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = selectorHighAnchorLetterCode (word.val i)) ∧
        ∀ x, keep x → out x = μ x) →
    Meets lim P entry d (selectorHighDictionaryPlanRowArgs n rank.val levels blocks offsets powers slot
      p2 p4 fr bits maskTape labelTape decoded mask digits keys coord.val src fiberLimits row
      outputLimits mark map expanded) μ (selectorHighDictionaryPlanRowTime n levels V bits)
      (fun _ out =>
        (∀ j : Fin 4, out (row+(j.val+1)) = (link j : ℤ)) ∧
        out mark = (if active then 1 else 0) ∧
        out map = (if retained then
          (expanded : ℤ)+5*fiber+selectorHighAnchorLetterCode (word.val coord)+1 else 0) ∧
        ∀ x, keep x → Outside mark 1 x → Outside map 1 x → out x = μ x) := by
  intro capped blocks ranking word hFiberRadix active retained fiber link hSrc hExpanded hArg hRec
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hRank := rank.isLt
  have hCoord := coord.isLt
  simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlanRowBody selectorHighDictionaryPlanRowArgs selectorHighDictionaryPlanRowTime
  light_call hRec using selectorHighZetaRankedSweepArgs with ret mem hPost
  obtain ⟨hLinks,hDecoded,hKeep⟩ := hPost
  have hFL (i : Fin n) : mem (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ) :=
    (hKeep _ (hKeepFL i.val i.isLt)).trans (hFiberLimits i)
  have hMk := selectorHighDictionaryMark_meets (d := d+1) sites cap processed
    (Function.update radix coord 1) hFiberRadix word hm hc ht (by omega) hSpace hFive
    hRawFit hFLFit hMarkFit hDecoded hFL
  light_call hMk with ret' marked hPost'
  obtain ⟨_,hMark,hKeepMark⟩ := hPost'
  have hOL (i : Fin n) : marked (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ) := by
    have hi := i.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans
      ((hKeep _ (hKeepOL i.val hi)).trans (hOutputLimits i))
  have hRaw (i : Fin n) : marked (decoded+i.val) = selectorHighAnchorLetterCode (word.val i) := by
    have hi := i.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans (hDecoded i)
  have hRecLinks (j : Fin 4) : marked (row+(j.val+1)) = (link j : ℤ) := by
    have hj := j.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans (hLinks j)
  have hMap := selectorHighDictionaryCappedPack_meets (d := d+1) sites cap
    (insert coord processed) radix hRadix word coord hp hc ht hPointer (by omega) hSpace hFive
    hRawFit hOLFit (by omega) hMapFit hRaw hOL hExpanded hSrc (fun _ => hRecLinks 0)
  refine Ends.callTo hMap ?_ (by light_side) (by omega) (by light_time)
  rintro ret'' out ⟨_,hOutput,hKeepMap⟩
  refine ⟨?_,(hKeepMap _ (by unfold Outside; omega)).trans hMark,hOutput,?_⟩
  · intro j
    have hj := j.isLt
    exact (hKeepMap _ (by unfold Outside at *; omega)).trans (hRecLinks j)
  · intro x hx hm ho
    exact (hKeepMap x ho).trans ((hKeepMark x hm).trans (hKeep x hx))

/-- Traverse all dense ranks into disjoint row, mark and pack tables. -/
def selectorHighDictionaryPlanSweepBody (pRow : ℕ) : Stmt :=
  .for 25 (v 1) (.call pRow
    [v 0,v 25,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20 +' k 5 *' v 25,v 21,
      v 22 +' v 25,v 23 +' v 25,v 24] 26) ;;
  .set 0 (k 0)

def selectorHighDictionaryPlanFrame (scratch : ℕ → Prop)
    (rows marks maps count : ℕ) (x : ℕ) : Prop :=
  Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x ∧ ¬ scratch x

set_option maxHeartbeats 800000 in
theorem selectorHighDictionaryPlanSweep_meets
    {lim : Limits} {P : Program} {d entry pRow n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits
      marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (source : ℕ → Fin 4 → ℤ) (flag pointer : ℕ → ℤ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRows : rows+5*count ≤ lim.space) (hMarks : marks+count ≤ lim.space)
    (hMaps : maps+count ≤ lim.space)
    (hRM : Apart rows (5*count) marks count) (hRP : Apart rows (5*count) maps count)
    (hMP : Apart marks count maps count)
    (hScratch : ∀ x, scratch x → Outside rows (5*count) x ∧
      Outside marks count x ∧ Outside maps count x)
    (hArgs : ∀ z ∈ selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr
        bits maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits marks maps expanded,
      z ≤ lim.word)
    (hRun : ∀ i < count, ∀ mem,
      (∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighDictionaryPlanRowArgs n i levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord src fiberLimits (rows+5*i)
          outputLimits (marks+i) (maps+i) expanded)
        mem (selectorHighDictionaryPlanRowTime n levels V bits) (fun _ out =>
          (∀ j : Fin 4, out (rows+5*i+(j.val+1)) = source i j) ∧
          out (marks+i) = flag i ∧ out (maps+i) = pointer i ∧
          ∀ x, selectorHighDictionaryPlanFrame scratch (rows+5*i) (marks+i) (maps+i) 1 x →
            out x = mem x)) :
    Meets lim P entry d
      (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits marks maps expanded)
      μ (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20) (fun _ out =>
        (∀ i < count, ∀ j : Fin 4, out (rows+5*i+(j.val+1)) = source i j) ∧
        (∀ i < count, out (marks+i) = flag i ∧ out (maps+i) = pointer i) ∧
        ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → out x = μ x) := by
  let tick := selectorHighDictionaryPlanRowTime n levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < k, ∀ j : Fin 4, mem (rows+5*i+(j.val+1)) = source i j) ∧
    (∀ i < k, mem (marks+i) = flag i ∧ mem (maps+i) = pointer i) ∧
    ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hStable (i : ℕ) (hi : i < count) (x : ℕ)
      (h : selectorHighDictionaryPlanFrame scratch rows marks maps count x) :
      selectorHighDictionaryPlanFrame scratch (rows+5*i) (marks+i) (maps+i) 1 x := by
    obtain ⟨hR,hM,hP,hS⟩ := h
    exact ⟨by unfold Outside at *; omega,by unfold Outside at *; omega,
      by unfold Outside at *; omega,hS⟩
  have hOld (i k : ℕ) (hi : i < k) (hk : k < count) (j : Fin 4) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1
        (rows+5*i+(j.val+1)) := by
    have hj := j.isLt
    have hN : ¬ scratch (rows+5*i+(j.val+1)) := by
      intro hs
      have hx := (hScratch _ hs).1
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside; omega,by unfold Outside Apart at *; omega,
      by unfold Outside Apart at *; omega,hN⟩
  have hOldMark (i k : ℕ) (hi : i < k) (hk : k < count) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 (marks+i) := by
    have hN : ¬ scratch (marks+i) := by
      intro hs
      have hx := (hScratch _ hs).2.1
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside Apart at *; omega,by unfold Outside; omega,
      by unfold Outside Apart at *; omega,hN⟩
  have hOldMap (i k : ℕ) (hi : i < k) (hk : k < count) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 (maps+i) := by
    have hN : ¬ scratch (maps+i) := by
      intro hs
      have hx := (hScratch _ hs).2.2
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside Apart at *; omega,by unfold Outside Apart at *; omega,
      by unfold Outside; omega,hN⟩
  simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hArgs
  have := hArgs n (by simp)
  have := hArgs levels (by simp)
  have := hArgs blocks (by simp)
  have := hArgs offsets (by simp)
  have := hArgs powers (by simp)
  have := hArgs slot (by simp)
  have := hArgs p2 (by simp)
  have := hArgs p4 (by simp)
  have := hArgs fr (by simp)
  have := hArgs bits (by simp)
  have := hArgs maskTape (by simp)
  have := hArgs labelTape (by simp)
  have := hArgs decoded (by simp)
  have := hArgs mask (by simp)
  have := hArgs digits (by simp)
  have := hArgs keys (by simp)
  have := hArgs coord (by simp)
  have := hArgs src (by simp)
  have := hArgs fiberLimits (by simp)
  have := hArgs outputLimits (by simp)
  have := hArgs expanded (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlanSweepBody selectorHighDictionaryPlanRowArgs
  refine Ends.next (count*(tick+65)+10)
    (Ends.forScratch [26] Inv count (tick+55)
      ⟨by intro i hi; omega,by intro i hi; omega,fun _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro k loc mem hk hInv
    have hStep := hRun k hk mem hInv.2.2
    refine Ends.callTo hStep ?_
      (by light_side [selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro _ out ⟨hSource,hMark,hMap,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,?_,fun x hx => (hKeep x (hStable k hk x hx)).trans (hInv.2.2 x hx)⟩
    · intro i hi j
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|hi'
      · exact hSource j
      · exact (hKeep _ (hOld i k hi' hk j)).trans (hInv.1 i hi' j)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|hi'
      · exact ⟨hMark,hMap⟩
      · exact ⟨(hKeep _ (hOldMark i k hi' hk)).trans (hInv.2.1 i hi').1,
          (hKeep _ (hOldMap i k hi' hk)).trans (hInv.2.1 i hi').2⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left count (show 1+(tick+55)+7 ≤ tick+65 by omega)
    omega
  · light_time [tick]

end APSPResearch

end

/-! ### merged from `SelectorHighCappedDictionaryPlan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private theorem dictionarySubApart {a width offset width' b w : ℕ}
    (h : Apart a width b w) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b w := by
  rcases h with h|h <;> unfold Apart <;> omega (config := { splitDisjunctions := false })

private theorem dictionaryInside_not_outside {base len off : ℕ} (h : off < len) :
    ¬ Outside base len (base+off) := by
  rintro (h'|h') <;> omega

set_option maxHeartbeats 3000000 in
open Classical in
theorem selectorHighCappedDictionaryPlanRows_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+8 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    ∀ k (hk : k < count) mem,
      (∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighDictionaryPlanRowArgs n k levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord.val src fiberLimits (rows+5*k)
          outputLimits (marks+k) (maps+k) expanded)
        mem (selectorHighDictionaryPlanRowTime n levels V bits) (fun _ out =>
          (∀ j : Fin 4, out (rows+5*k+(j.val+1)) =
            ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨k,hk⟩) coord j)).val : ℕ) : ℤ)) ∧
          out (marks+k) = (if active (ranking.symm ⟨k,hk⟩) then 1 else 0) ∧
          out (maps+k) = (if retained (ranking.symm ⟨k,hk⟩) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨k,hk⟩) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)+1 else 0) ∧
          ∀ x, selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 x →
            out x = mem x) := by
  intro count blocks ranking scratch hFiberRadix active retained hMarks hMaps hExpanded
    hRM hRP hMP hScratch hProtect hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change rows+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  intro k hk mem hKeep
  let rank : Fin count := ⟨k,hk⟩
  let row := rows+5*k
  let mark := marks+k
  let map := maps+k
  let keep (x : ℕ) := Outside row 5 x ∧ ¬ scratch x
  have hFitRow : row+5 ≤ lim.space := by dsimp [row]; omega (config := { splitDisjunctions := false })
  have hLocal (x : ℕ) (hx : selectorHighDictionaryPlanFrame scratch rows marks maps count x) :
      keep x := by
    refine ⟨?_,hx.2.2.2⟩
    have h := hx.1
    unfold Outside at h ⊢
    dsimp [row]
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hMarkNoRaw : Outside decoded n mark := by
    by_contra hn
    have h := (hScratch mark (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))).2.1
    unfold Outside mark at h
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hMarkNoOutput : Outside outputLimits n mark := by
    by_contra hn
    have h := (hProtect mark (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn))))))).2.1
    unfold Outside mark at h
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inl (dictionaryInside_not_outside hi))))).trans (hPowSearch i hi)
  have hCurrentOff (i : Fin (blocks+1)) :
      mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) :=
    (hKeep _ (hProtect _ (by
      have hi := i.isLt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))))).trans (hOffsets i)
  have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    apply hKeep
    apply hProtect
    left
    exact dictionaryInside_not_outside hi)
  have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))).trans (hData2 i hi)
  have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi))))))).trans (hData4 i hi)
  have hKF (i : ℕ) (hi : i < n) : selectorHighDictionaryPlanFrame scratch rows marks maps count
      (fiberLimits+i) := hProtect _ (by
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))))
  have hKO (i : ℕ) (hi : i < n) : selectorHighDictionaryPlanFrame scratch rows marks maps count
      (outputLimits+i) := hProtect _ (by
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dictionaryInside_not_outside hi)))))))
  obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit rank
  have hWidth : 5*k+5 ≤ 5*count := by omega (config := { splitDisjunctions := false })
  have hRun := selectorHighCappedRankedDictionary_meets (d := d+2) (μ := mem)
    (zeroCell := 0) (dst := row)
    sites cap coord rank hRanked hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hRecord
    hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega (config := { splitDisjunctions := false })) hSlot hPowers hLevels hBinary
    hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
    hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
    hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
    hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hFitRow (by omega (config := { splitDisjunctions := false })) hSmall hMaskCap hLabelCap hSep
    hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    (dictionarySubApart hDstKeys hWidth) (dictionarySubApart hDstRaw hWidth) hOff
    (dictionarySubApart hDstOff hWidth) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
    hSlotOff hSrc hCurrentOff hC hL hCB hLB
  refine (selectorHighDictionaryPlanRow_meets (d := d+1) (μ := mem) (V := V)
    (row := row) (mark := mark) (map := map) sites cap coord rank processed radix hRadix keep hRow
    hMark hMap hClass hTest hPointer (by omega (config := { splitDisjunctions := false })) hSpace (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false }))
    (by omega (config := { splitDisjunctions := false })) (by dsimp [mark]; omega (config := { splitDisjunctions := false })) (by dsimp [map]; omega (config := { splitDisjunctions := false })) hFitRow
    (by rcases hRM with h|h <;> unfold Outside row mark <;> omega (config := { splitDisjunctions := false }))
    (by rcases hRP with h|h <;> unfold Outside row map <;> omega (config := { splitDisjunctions := false }))
    hMarkNoRaw hMarkNoOutput (by rcases hMP with h|h <;> dsimp [mark,map] <;> omega (config := { splitDisjunctions := false }))
    (fun i hi => hLocal _ (hKF i hi)) (fun i hi => hLocal _ (hKO i hi))
    (fun i => (hKeep _ (hKF i.val i.isLt)).trans (hFL i))
    (fun i => (hKeep _ (hKO i.val i.isLt)).trans (hOL i)) hSrc hExpanded ?_ ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega (config := { splitDisjunctions := false })
  · refine hRun.mono le_rfl ?_
    rintro ret out ⟨_,_,hLinks',hRaw,hFrame⟩
    refine ⟨hLinks',hRaw,?_⟩
    intro x hx
    obtain ⟨hOut,hS⟩ := hx
    have hx' : x < fr := not_le.mp (fun h => hS (Or.inl h))
    have hSlot' : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
    have hMaskTape' : Outside maskTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inl h))))
    have hLabelTape' : Outside labelTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hDecoded' : Outside decoded n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hMask' : Outside mask n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hDigits' : Outside digits (n+1) x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    have hKeys' : Outside keys 8 x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    exact hFrame x hx' hSlot' hMaskTape' hLabelTape' hDecoded' hMask' hDigits' hKeys' hOut
  · rintro ret out ⟨hL,hM,hP,hF⟩
    refine ⟨hL,?_,?_,fun x hx => hF x ⟨hx.1,hx.2.2.2⟩ hx.2.1 hx.2.2.1⟩
    · split
      · rename_i h
        exact hM.trans (if_pos h)
      · rename_i h
        exact hM.trans (if_neg h)
    · split
      · rename_i h
        exact hP.trans (if_pos h)
      · rename_i h
        exact hP.trans (if_neg h)

set_option maxHeartbeats 3000000 in
open Classical in
theorem selectorHighCappedDictionaryPlanSweep_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (he : P[entry]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+8 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits
        marks maps expanded) μ
      (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20)
      (fun _ out =>
        (∀ i : Fin count, ∀ j : Fin 4, out (rows+5*i.val+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm i) coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin count, out (marks+i.val) = (if active (ranking.symm i) then 1 else 0) ∧
          out (maps+i.val) = (if retained (ranking.symm i) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm i) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm i).val coord)+1 else 0)) ∧
        ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → out x = μ x) := by
  intro count blocks ranking scratch hFiberRadix active retained hMarks hMaps hExpanded
    hRM hRP hMP hScratch hProtect hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change rows+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let link (k : ℕ) (j : Fin 4) : ℤ :=
    if hk : k < count then ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨k,hk⟩)
      coord j)).val : ℕ) : ℤ) else 0
  let flag (k : ℕ) : ℤ := if hk : k < count then
    if active (ranking.symm ⟨k,hk⟩) then 1 else 0 else 0
  let ptr (k : ℕ) : ℤ := if hk : k < count then
    if retained (ranking.symm ⟨k,hk⟩) then
      (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨k,hk⟩) coord)).val : ℤ)
        +selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)+1 else 0 else 0
  refine (selectorHighDictionaryPlanSweep_meets link flag ptr scratch he (by omega (config := { splitDisjunctions := false }))
    hSpace (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) hRM hRP hMP hScratch ?_ ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega (config := { splitDisjunctions := false })
  · intro k hk mem hKeep
    refine (selectorHighCappedDictionaryPlanRows_meets sites cap coord processed radix hRadix
      hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq
      hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
      hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
      hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys
      hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
      hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff hSrc hFLFit hOLFit hFL hOL hOffsets hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect
      hKeyFit k hk mem hKeep).mono le_rfl ?_
    rintro ret out ⟨hL,hM,hP,hF⟩
    refine ⟨by simpa only [link,dif_pos hk] using hL,?_,?_,hF⟩
    · simp only [flag,dif_pos hk]
      split
      · rename_i h
        exact hM.trans (if_pos h)
      · rename_i h
        exact hM.trans (if_neg h)
    · simp only [ptr,dif_pos hk]
      split
      · rename_i h
        exact hP.trans (if_pos h)
      · rename_i h
        exact hP.trans (if_neg h)
  · rintro ret out ⟨hSource,hMarkMap,hFrame⟩
    refine ⟨?_,?_,hFrame⟩
    · intro i j
      simpa only [link,dif_pos i.isLt,Fin.eta] using hSource i.val i.isLt j
    · intro i
      simpa only [flag,ptr,dif_pos i.isLt,Fin.eta] using hMarkMap i.val i.isLt

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryPlannedLayer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Run the rank planner once and pass its records, marks and map to the
packed evaluator without re-decoding the input rows. -/
def selectorHighDictionaryPlannedLayerBody (pPlan pPacked : ℕ) : Stmt :=
  .call pPlan [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 27 ;;
  .call pPacked [v 1,v 24,v 25,v 1,v 23,v 26] 0

theorem selectorHighDictionaryLocal_abs_le (normal : Bool) (label : Option (Bool × Bool))
    (x : Fin 4 → ℤ) {B : ℤ} (hB : ∀ i, |x i| ≤ B) :
    |selectorHighDictionaryLocal normal label x| ≤ 3*B := by
  have h0 := abs_le.mp (hB 0)
  have h1 := abs_le.mp (hB 1)
  have h2 := abs_le.mp (hB 2)
  have h3 := abs_le.mp (hB 3)
  have h0' := abs_le.mp (hB ((0 : Fin 3).castAdd 1))
  have h1' := abs_le.mp (hB ((1 : Fin 3).castAdd 1))
  have h2' := abs_le.mp (hB ((2 : Fin 3).castAdd 1))
  cases normal <;> cases label with
  | none =>
    rw [abs_le]
    norm_num [selectorHighDictionaryLocal,alignedNormalForm,alignedOppositeForm,Fin.castSucc]
    omega
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> rw [abs_le] <;>
      norm_num [selectorHighDictionaryLocal,alignedNormalForm,alignedOppositeForm,Fin.castSucc] <;> omega

private def dictionaryCodeIndex (label : Option (Bool × Bool)) : Fin 5 :=
  ⟨(selectorHighAnchorLetterCode label).toNat,by
    have := selectorHighDictionaryLetter_code_bounds label
    omega⟩

private theorem dictionaryCodeIndex_value (label : Option (Bool × Bool)) :
    ((dictionaryCodeIndex label).val : ℤ) = selectorHighAnchorLetterCode label :=
  Int.toNat_of_nonneg (selectorHighDictionaryLetter_code_bounds label).1

private theorem dictionaryCodeIndex_label (label : Option (Bool × Bool)) :
    selectorHighDictionaryLabels (dictionaryCodeIndex label) = label := by
  cases label with
  | none => decide
  | some p => rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

set_option maxHeartbeats 2000000 in
open Classical in
theorem selectorHighDictionaryPlannedLayer_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pPlan pPacked pLayer pPack pGuard pJob pFill pFiber pCoord
      levels offsets powers slot p2 p4 fr bits maskTape labelTape decoded mask digits keys
      src fiberLimits rows outputLimits marks maps expanded ctx dst V : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (B : ℤ) (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlannedLayerBody pPlan pPacked))
    (hp : P[pPacked]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hl : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+5 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hKeepCtx : keep ctx ∧ keep (ctx+1))
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    let source := fun word j => src+(ranking (selectorHighDictionaryOrdinaryKey word coord j)).val
    let planArgs := selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits marks maps
      expanded
    let planTime := count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20
    rows+5*count ≤ fr → marks+count ≤ fr → maps+count ≤ fr →
    expanded+5*count ≤ fr → src+count ≤ fr → dst+count ≤ fr →
    Apart expanded (count*5) ctx 2 → Apart expanded (count*5) marks count →
    Apart expanded (count*5) rows (5*count) → Apart expanded (count*5) src count →
    Apart expanded (count*5) maps count → Apart dst count expanded (count*5) → Apart dst count maps count →
    (∀ i < count, keep (src+i) ∧ |μ (src+i)| ≤ B) →
    (∀ x ∈ planArgs, x ≤ lim.word) →
    Meets lim P pPlan (d+1) planArgs μ planTime (fun _ out =>
        (∀ i : Fin count, ∀ j : Fin 4, out (rows+5*i.val+(j.val+1)) = (source (ranking.symm i) j : ℤ)) ∧
        (∀ i : Fin count, out (marks+i.val) = (if active (ranking.symm i) then 1 else 0) ∧
          out (maps+i.val) = (if retained (ranking.symm i) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm i) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm i).val coord)+1 else 0)) ∧
        ∀ x, keep x → out x = μ x) →
    Meets lim P entry d (planArgs ++ [(ctx : ℤ),dst]) μ (planTime+325*count+130)
      (fun _ out =>
        (∀ i : Fin count,
          let word := ranking.symm i
          out (dst+i.val) = if retained word then
            selectorHighDictionaryLocal normal (word.val coord)
              (fun j => μ (source (selectorHighDictionaryFiberKey word coord) j))
            else 0) ∧
        ∀ x < fr, keep x → Outside expanded (count*5) x → Outside dst count x → out x = μ x) := by
  intro count blocks ranking hFiberRadix active retained source planArgs planTime hRows hMarks hMaps
    hExpanded hSrc hDst hExpCtx hExpMarks hExpRows hExpSrc hExpMaps hDstExpanded hDstMaps hInput hArgs hPlan
  let row (i : ℕ) : ℕ := if h : i < count then
    (ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨i,h⟩) coord)).val else 0
  let letter (i : ℕ) : Fin 5 := if h : i < count then
    dictionaryCodeIndex ((ranking.symm ⟨i,h⟩).val coord) else 0
  let on (i : ℕ) : Bool := if h : i < count then decide (active (ranking.symm ⟨i,h⟩)) else false
  let want (i : ℕ) : Bool := if h : i < count then decide (retained (ranking.symm ⟨i,h⟩)) else false
  let address (i : ℕ) (j : Fin 4) : ℕ := if h : i < count then source (ranking.symm ⟨i,h⟩) j else 0
  let value (i : ℕ) (l : Fin 5) :=
    selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l) (fun j => μ (address i j))
  have hRowFits (i : ℕ) (hi : i < count) : row i < count := by
    simp only [row,dif_pos hi]
    exact (ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨i,hi⟩) coord)).isLt
  have hAddr (i : ℕ) (hi : i < count) (j : Fin 4) :
      ∃ k < count, address i j = src+k := by
    let k := ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨i,hi⟩) coord j)
    exact ⟨k.val,k.isLt,by simp only [address,dif_pos hi,source,k]⟩
  have hWords (i : ℕ) (hi : i < count) (l : Fin 5) : |value i l| ≤ lim.word := by
    apply (selectorHighDictionaryLocal_abs_le normal _ _ (B := B) ?_).trans hWord
    intro j
    obtain ⟨k,hk,hEq⟩ := hAddr i hi j
    rw [hEq]
    exact (hInput k hk).2
  have hActiveRow (i : ℕ) (hi : i < count) (hR : want i = true) : on (row i) = true := by
    have ht : retained (ranking.symm ⟨i,hi⟩) := by simpa [want,hi] using hR
    have hA := selectorHighDictionaryFiberKey_range sites cap processed radix hRadix coord
      (ranking.symm ⟨i,hi⟩) ht
    unfold on
    rw [dif_pos (hRowFits i hi)]
    simp only [row,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
    exact decide_eq_true hA
  have hSpaceCount : (count : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCoord := coord.isLt
  simp only [planArgs,selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hArgs
  have := hArgs n (by simp)
  have := hArgs levels (by simp)
  have := hArgs blocks (by simp)
  have := hArgs offsets (by simp)
  have := hArgs powers (by simp)
  have := hArgs slot (by simp)
  have := hArgs p2 (by simp)
  have := hArgs p4 (by simp)
  have := hArgs fr (by simp)
  have := hArgs bits (by simp)
  have := hArgs maskTape (by simp)
  have := hArgs labelTape (by simp)
  have := hArgs decoded (by simp)
  have := hArgs mask (by simp)
  have := hArgs digits (by simp)
  have := hArgs keys (by simp)
  have := hArgs (coord.val : ℤ) (by simp)
  have := hArgs src (by simp)
  have := hArgs fiberLimits (by simp)
  have := hArgs outputLimits (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlannedLayerBody
  light_call hPlan using planArgs,selectorHighDictionaryPlanRowArgs with ret mem hPost
  obtain ⟨hRecords,hMarksMaps,hKeep⟩ := hPost
  have hContext' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
    ⟨(hKeep _ hKeepCtx.1).trans hContext.1,(hKeep _ hKeepCtx.2).trans hContext.2⟩
  have hMark (i : ℕ) (hi : i < count) : mem (marks+i) = (if on i then 1 else 0) := by
    simpa only [on,dif_pos hi,decide_eq_true_eq] using (hMarksMaps ⟨i,hi⟩).1
  have hLayer := selectorHighDictionaryGuardedLayer_meets (d := d+2) (μ := mem)
    normal on address B hl hg hj hz hf hc (by omega (config := { splitDisjunctions := false })) hSpace hFive hWord hFr hCtx hRows hMarks
    (by omega (config := { splitDisjunctions := false })) hExpCtx hExpMarks hExpRows hContext' hMark (by
      intro i hi _ j
      refine ⟨by simpa only [address,dif_pos hi] using hRecords ⟨i,hi⟩ j,?_⟩
      intro _
      obtain ⟨k,hk,hEq⟩ := hAddr i hi j
      rw [hEq,hKeep _ (hInput k hk).1]
      refine ⟨by omega (config := { splitDisjunctions := false }),?_,(hInput k hk).2⟩
      rcases hExpSrc with h|h <;> unfold Outside <;> omega (config := { splitDisjunctions := false }))
  have hValueEq (i : ℕ) (hi : i < count) (l : Fin 5) :
      selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l) (fun j => mem (address i j)) =
        value i l := by
    have hMem (j : Fin 4) : mem (address i j) = μ (address i j) := by
      obtain ⟨k,hk,hEq⟩ := hAddr i hi j
      rw [hEq,hKeep _ (hInput k hk).1]
    exact congrArg (selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)) (funext hMem)
  have hMap (i : ℕ) (hi : i < count) : mem (maps+i) =
      (if want i then ((expanded+row i*5+(letter i).val+1 : ℕ) : ℤ) else 0) := by
    have h := (hMarksMaps ⟨i,hi⟩).2
    simp only [want,row,letter,dif_pos hi,decide_eq_true_eq,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,dictionaryCodeIndex_value] at h ⊢
    simpa only [mul_comm (5 : ℤ)] using h
  have hEval := selectorHighDictionaryGuardedPackedLayer_meets (d := d+1) (μ := mem)
    on want row letter value hp hPack (by omega (config := { splitDisjunctions := false })) hSpace hFive hFr (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) hMaps hDst
    hExpMaps hDstExpanded hDstMaps (fun i hi hv => ⟨hRowFits i hi,hActiveRow i hi hv⟩)
    (fun i hi _ => hWords _ (hRowFits i hi) _) hMap (hLayer.mono le_rfl (by
      rintro _ _ ⟨_,hVal,hFrame⟩
      exact ⟨fun i hi l => by simpa only [hValueEq i hi l] using hVal i hi l,hFrame⟩))
  refine Ends.callTo hEval ?_
    (by light_side [planArgs,selectorHighDictionaryPlanRowArgs]) (by omega (config := { splitDisjunctions := false })) (by light_time)
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨?_,fun x hx hk hE hD => (hFrame x hx hE hD).trans (hKeep x hk)⟩
  intro i
  have hi := i.isLt
  have hAddress (j : Fin 4) : address (row i.val) j =
      source (selectorHighDictionaryFiberKey (ranking.symm i) coord) j := by
    unfold address
    rw [dif_pos (hRowFits i.val hi)]
    simp only [row,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
  have hLabel : selectorHighDictionaryLabels (letter i.val) = (ranking.symm i).val coord := by
    simp only [letter,dif_pos hi,Fin.eta,dictionaryCodeIndex_label]
  have hValue : value (row i.val) (letter i.val) =
      selectorHighDictionaryLocal normal ((ranking.symm i).val coord)
        (fun j => μ (source (selectorHighDictionaryFiberKey (ranking.symm i) coord) j)) := by
    unfold value
    rw [hLabel]
    apply congrArg _
    funext j
    rw [hAddress]
  simpa only [want,dif_pos hi,Fin.eta,decide_eq_true_eq,hValue] using hOut i.val hi

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Stage `k` transforms coordinate `k` and reads the preceding
contiguous layer. The first and second coordinate intervals can use
different fixed local kernels. -/
def selectorHighDictionaryScheduleStageArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 26,v 17 +' v 1 *' v 26,v 18 +' v 0 *' v 26,v 19,v 20 +' v 0 *' v 26,
    v 21,v 22,v 23,v 24,v 17 +' v 1 *' (v 26 +' k 1)]

def selectorHighDictionaryScheduleBody (pFirst pSecond : ℕ) : Stmt :=
  .for 26 (v 0) (.ite (v 26 <' v 25)
    (.call pFirst selectorHighDictionaryScheduleStageArgs 27)
    (.call pSecond selectorHighDictionaryScheduleStageArgs 27)) ;;
  .set 0 (k 0)

def selectorHighDictionaryScheduleArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
    mask,digits,keys,arena,fiberLimits,rows,outputLimits,marks,maps,expanded,ctx,cut]

def selectorHighDictionaryPlannedLayerTime (n count levels V bits : ℕ) : ℕ :=
  count*(selectorHighDictionaryPlanRowTime n levels V bits+390)+150

theorem selectorHighDictionaryPlannedLayerTime_eq (n count levels V bits : ℕ) :
    selectorHighDictionaryPlannedLayerTime n count levels V bits =
      (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20)+325*count+130 := by
  unfold selectorHighDictionaryPlannedLayerTime
  ring

def selectorHighDictionaryScheduleTime (n count levels V bits : ℕ) : ℕ :=
  n*(selectorHighDictionaryPlannedLayerTime n count levels V bits+125)+20

theorem selectorHighDictionaryScheduleTime_eq (n count levels V bits : ℕ) :
    selectorHighDictionaryScheduleTime n count levels V bits =
      n*(count*(n*(172*Nat.log 2 (V+1)+116*bits+1510)+70*levels+2455)+275)+20 := by
  unfold selectorHighDictionaryScheduleTime selectorHighDictionaryPlannedLayerTime
  rw [selectorHighDictionaryPlanRowTime_eq]

/-- A capped row key always fits a search range of `4^n` and
a digit table of `2*n+1` bits. -/
theorem selectorHighDictionarySchedule_keyBounds {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    let key := alignedCappedBaseOffsetKey sites cap word
    key.1.val ≤ 4^n ∧ key.2.val ≤ 4^n ∧
      key.1.val < 2^(2*n+1) ∧ key.2.val < 2^(2*n+1) := by
  intro key
  have hMask : key.1.val < 2^n := by simpa only [Fintype.card_fin] using key.1.isLt
  have hBlock : alignedMaskBlockSize sites cap key.1 ≤ 4^n := by
    simp only [alignedMaskBlockSize]
    split
    · exact Nat.pow_le_pow_right (by decide) (by simp)
    · exact Nat.zero_le _
  have hLabel := key.2.isLt.trans_le hBlock
  have hMask' : key.1.val ≤ 4^n := hMask.le.trans (Nat.pow_le_pow_left (by decide) _)
  have hBits : 4^n < 2^(2*n+1) := by
    have hPow : 2^(2*n) = 4^n := by rw [pow_mul]; rfl
    rw [pow_succ,hPow]
    have : 0 < (4 : ℕ)^n := by positivity
    omega
  exact ⟨hMask',hLabel.le,hMask'.trans_lt hBits,hLabel.trans hBits⟩

set_option maxHeartbeats 1200000 in
/-- Execute all planned dictionary layers at their actual arena
addresses. The proof maintains the preceding layer and any protected
tables required by the next planned call. -/
theorem selectorHighDictionarySchedule_meets
    {lim : Limits} {P : Program}
    {d entry pFirst pSecond n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
      marks maps expanded ctx cut V : ℕ}
    {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryScheduleBody pFirst pSecond))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hArena : arena+count*(n+1) ≤ lim.space)
    (hFiberLimits : fiberLimits+n*n ≤ lim.space) (hOutputLimits : outputLimits+n*n ≤ lim.space)
    (hArg : ∀ x ∈ selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
      marks maps expanded ctx cut, x ≤ lim.word)
    (hScratch : ∀ x, scratch x → Outside arena (count*(n+1)) x)
    (hInitial : ∀ i < count, μ (arena+i) = value 0 i)
    (hStage : ∀ k < n, ∀ mem,
      (∀ i < count, mem (arena+count*k+i) = value k i) →
      (∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → mem x = μ x) →
      Meets lim P (if k < cut then pFirst else pSecond) (d+1)
        (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys k (arena+count*k)
          (fiberLimits+n*k) rows (outputLimits+n*k) marks maps expanded ++
          [(ctx : ℤ),(arena+count*(k+1) : ℕ)])
        mem (selectorHighDictionaryPlannedLayerTime n count levels V bits)
        (fun _ out =>
          (∀ i < count, out (arena+count*(k+1)+i) = value (k+1) i) ∧
          ∀ x, Outside (arena+count*(k+1)) count x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut) μ
      (selectorHighDictionaryScheduleTime n count levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ k ≤ n, ∀ i < count, out (arena+count*k+i) = value k i) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighDictionaryPlannedLayerTime n count levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j ≤ k, ∀ i < count, mem (arena+count*j+i) = value j i) ∧
    ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → mem x = μ x
  have hInit : Inv 0 μ := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro j hj i hi
    have : j = 0 := by omega
    subst j
    simpa only [Nat.mul_zero,Nat.add_zero] using hInitial i hi
  simp only [selectorHighDictionaryScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have hn := hArg n (by simp)
  have := hArg count (by simp)
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg decoded (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  have := hArg rows (by simp)
  have := hArg marks (by simp)
  have := hArg maps (by simp)
  have := hArg expanded (by simp)
  have := hArg ctx (by simp)
  have := hArg cut (by simp)
  have finishSpan (k : ℕ) (hk : k < n) :
      arena+count*(k+1)+count ≤ arena+count*(n+1) := by
    have h := Nat.mul_le_mul_left count (show k+2 ≤ n+1 by omega)
    rw [show k+2 = k+1+1 by rfl,Nat.mul_add,Nat.mul_one] at h
    omega
  have finishBounds (k : ℕ) (hk : k < n) :
      arena+count*(k+1) ≤ lim.space ∧ arena+count*k ≤ lim.space ∧
      fiberLimits+n*k ≤ lim.space ∧ outputLimits+n*k ≤ lim.space := by
    have h₀ := finishSpan k hk
    have h₁ := Nat.mul_le_mul_left n hk.le
    have h₂ := Nat.mul_le_mul_left count (show k ≤ k+1 by omega)
    exact ⟨by omega,by omega,by omega,by omega⟩
  have step (k : ℕ) (hk : k < n) (mem out : ℕ → ℤ) (hInv : Inv k mem)
      (hData : ∀ i < count, out (arena+count*(k+1)+i) = value (k+1) i)
      (hKeep : ∀ x, Outside (arena+count*(k+1)) count x → ¬ scratch x → out x = mem x) :
      Inv (k+1) out := by
    refine ⟨?_,?_⟩
    · intro j hj i hi
      rcases Nat.eq_or_lt_of_le hj with rfl|hj'
      · exact hData i hi
      · have hMul := Nat.mul_le_mul_left count (show j ≤ k by omega)
        have hStart : arena+count*j+i < arena+count*(k+1) := by
          rw [Nat.mul_add,Nat.mul_one]
          omega
        have hS : ¬ scratch (arena+count*j+i) := by
          intro hS
          have h := hScratch _ hS
          have hBound := finishSpan k hk
          unfold Outside at h
          omega
        exact (hKeep _ (Or.inl hStart) hS).trans (hInv.1 j (by omega) i hi)
    · intro x hOutside hS
      have hBound := finishSpan k hk
      have h' : Outside (arena+count*(k+1)) count x := by
        rcases hOutside with h|h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      exact (hKeep _ h' hS).trans (hInv.2 x hOutside hS)
  apply Meets.of_body he
  unfold selectorHighDictionaryScheduleBody selectorHighDictionaryScheduleArgs
    selectorHighDictionaryScheduleTime
  refine Ends.next (n*(tick+125)+10)
    (Ends.forScratch [27] Inv n (tick+115) hInit ?_ ?_ ?_ (by simp) (by simp) hn ?_) ?_
  · intro k loc mem hk hInv
    obtain ⟨hA,hS,hF,hO⟩ := finishBounds k hk
    have hM : n*k ≤ n*n := Nat.mul_le_mul_left n hk.le
    have hPrev := Nat.mul_le_mul_left count (show k ≤ k+1 by omega)
    have hAInt : (arena : ℤ)+count*((k : ℤ)+1) ≤ lim.word := by
      have hh : ((arena+count*(k+1) : ℕ) : ℤ) ≤ lim.word := (Nat.cast_le.mpr hA).trans hSpace
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hh
    have hProduct : 0 ≤ (count : ℤ)*((k : ℤ)+1) := by positivity
    have hRun := hStage k hk mem (hInv.1 k le_rfl) hInv.2
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time [tick])
    · intro h
      have hlt : k < cut := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using h
      rw [if_pos hlt] at hRun
      refine Ends.callTo hRun ?_ (by light_side [selectorHighDictionaryScheduleStageArgs,
        selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul,Nat.cast_one])
        hDepth (by light_time [tick,selectorHighDictionaryScheduleStageArgs])
      rintro _ out ⟨hData,hKeep⟩
      exact step k hk mem out hInv hData hKeep
    · intro h
      have hge : ¬ k < cut := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using h
      rw [if_neg hge] at hRun
      refine Ends.callTo hRun ?_ (by light_side [selectorHighDictionaryScheduleStageArgs,
        selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul,Nat.cast_one])
        hDepth (by light_time [tick,selectorHighDictionaryScheduleStageArgs])
      rintro _ out ⟨hData,hKeep⟩
      exact step k hk mem out hInv hData hKeep
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left n (show 1+(tick+115)+7 ≤ tick+125 by omega)
    omega
  · light_time [tick]

/-- Precisely the coordinates visited before pass `k`. -/
def selectorHighDictionaryProcessed (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

theorem selectorHighDictionaryProcessed_succ {n : ℕ} (k : Fin n) :
    selectorHighDictionaryProcessed n (k.val+1) =
      insert k (selectorHighDictionaryProcessed n k.val) := by
  ext i
  simp only [selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (show i.val ≤ k.val by omega) with hEq | hLt
    · exact Or.inl (Fin.ext hEq)
    · exact Or.inr hLt
  · rintro (rfl | h) <;> omega

open Classical in
/-- In the common canonical rank arena inactive mixed indices are zero. -/
noncomputable def selectorHighDictionaryStageValue {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : ℕ) (word : {word // AlignedBaseWithinCaps sites cap word}) : ℤ :=
  if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (selectorHighDictionaryProcessed n k)
      (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))) then
    selectorHighDictionaryCanonicalValue normal raw (selectorHighDictionaryProcessed n k) word.val
  else 0

private theorem dictionaryOrdinaryKey_fiberKey {G : Type*} {n : ℕ}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (coord : Fin n) (j : Fin 4) :
    selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word coord) coord j =
      selectorHighDictionaryOrdinaryKey word coord j := by
  apply Subtype.ext
  funext i
  by_cases h : i = coord
  · subst i
    simp [selectorHighDictionaryOrdinaryKey]
  · simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne h]

open Classical in
/-- The single-layer runtime postcondition is exactly the next mixed
tensor value, with the same canonical fiber address and padding rules. -/
theorem selectorHighDictionaryStageValue_succ {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : Fin n) (word : {word // AlignedBaseWithinCaps sites cap word}) :
    let processed := selectorHighDictionaryProcessed n k.val
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let hr := fun i => selectorHighDictionaryRawRadix_le (normal i)
    selectorHighDictionaryStageValue sites cap normal raw (k.val+1) word =
      if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
      then selectorHighDictionaryLocal (normal k) (word.val k)
        (fun j => selectorHighDictionaryStageValue sites cap normal raw k.val
          (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k j))
      else 0 := by
  intro processed radix hr
  unfold selectorHighDictionaryStageValue at ⊢
  rw [selectorHighDictionaryProcessed_succ k]
  by_cases hWord : word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert k processed) radix hr)
  · rw [if_pos hWord,if_pos hWord]
    have hNot : k ∉ processed := by simp [processed,selectorHighDictionaryProcessed]
    rw [← selectorHighDictionaryCanonicalValue_of_reads normal raw processed k hNot word hWord
      (fun w => if w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hr)
        then selectorHighDictionaryCanonicalValue normal raw processed w.val else 0)
      (fun _ hw => if_pos hw)]
    simp only [dictionaryOrdinaryKey_fiberKey]
    apply congrArg (selectorHighDictionaryLocal (normal k) (word.val k))
    funext j
    by_cases hv : selectorHighDictionaryOrdinaryKey word k j ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed radix hr)
    · rw [if_pos hv]
    · rw [if_neg hv]
  · rw [if_neg hWord,if_neg hWord]

open Classical in
/-- After all coordinates have been visited every capped row carries
the full dictionary contraction. -/
theorem selectorHighDictionaryStageValue_final {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryStageValue sites cap normal raw n word =
      selectorHighDictionaryCanonicalValue normal raw Finset.univ word.val := by
  have hFull : selectorHighDictionaryProcessed n n = Finset.univ := by
    ext i
    simp [selectorHighDictionaryProcessed,i.isLt]
  unfold selectorHighDictionaryStageValue
  rw [hFull]
  refine if_pos ?_
  rw [selectorHighDictionaryLayerEmbedding_mem_range]
  intro i
  exact False.elim (i.property (Finset.mem_univ _))

open Classical in
/-- With canonical packed input at the start of a coordinate pass, the
planned layer's exact local readout supplies the canonical next stage. -/
theorem selectorHighDictionaryStageValue_from_ranked_reads {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : Fin n) (src : ℕ) (mem : ℕ → ℤ) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let processed := selectorHighDictionaryProcessed n k.val
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let hr := fun i => selectorHighDictionaryRawRadix_le (normal i)
    (∀ j : Fin count, mem (src+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw k.val (ranking.symm j)) →
    ∀ j : Fin count, let word := ranking.symm j
      (if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
        then selectorHighDictionaryLocal (normal k) (word.val k)
          (fun a => mem (src+
            (ranking (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a)).val))
        else 0) =
      selectorHighDictionaryStageValue sites cap normal raw (k.val+1) word := by
  intro count ranking processed radix hr hInput j word
  rw [selectorHighDictionaryStageValue_succ sites cap normal raw k word]
  have hRead (a : Fin 4) : mem (src+
      (ranking (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a)).val) =
      selectorHighDictionaryStageValue sites cap normal raw k.val
        (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a) := by
    rw [hInput,Equiv.symm_apply_apply]
  simp only [hRead]
  by_cases h : word ∈ Set.range
    (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
  · rw [if_pos h]
  · rw [if_neg h]

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedMapBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Materialize each raw word's capped destination by packing its
ambient digit row. ABI [digit rows, rank map, digits per row, row count]. -/
def selectorHighDictionarySeedMapBody (pPack : ℕ) : Stmt :=
  .for 4 (v 3)
    (.call pPack [v 2,k 4,v 0 +' v 2 *' v 4] 5 ;;
      .store (v 1 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def selectorHighDictionarySeedMapTime (n count : ℕ) := count*(50*n+90)+25

set_option maxHeartbeats 1500000 in
theorem selectorHighDictionarySeedMap_baseFour_meets
    {lim : Limits} {P : Program} {d entry pPack digits map n count : ℕ} {μ : ℕ → ℤ}
    (word : Fin count → Fin n → Fin 4)
    (he : P[entry]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n*count ≤ lim.space) (hMap : map+count ≤ lim.space)
    (hSeparate : Apart map count digits (n*count))
    (hRead : ∀ j i, μ (digits+n*j.val+i.val) = (((word j i).val : ℕ) : ℤ)) :
    Meets lim P entry d [digits,map,n,count] μ (selectorHighDictionarySeedMapTime n count)
      (fun ret out => ret = 0 ∧
        (∀ j, out (map+j.val) = ((finFunctionFinEquiv (word j)).val : ℤ)) ∧
        SameOutside μ out map count) := by
  let addr (j : Fin count) := (finFunctionFinEquiv (word j)).val
  let value (i : ℕ) : ℤ := if hi : i < count then (addr ⟨i,hi⟩ : ℤ) else 0
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionarySeedMapBody selectorHighDictionarySeedMapTime
  refine Ends.next (count*(50*n+90)+12)
    (Ends.forScratch [5] (fun i mem => mem = wrote μ map value i) count (50*n+80)
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    subst mem
    let i : Fin count := ⟨j,hj⟩
    have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    have hDigit (k : Fin n) : wrote μ map value j (digits+n*j+k.val) = ((word i k).val : ℤ) := by
      have hk := k.isLt
      exact (wrote_rest (by unfold Apart Outside at *; omega)).trans (hRead i k)
    have hPackRun := selectorHighZetaPackDigits_meets (d := d+1)
      (word i) hPack (by omega) hSpace (by decide) hFour (by omega) hCap hDigit
    refine Ends.callToThen hPackRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨hRet,hOut⟩
    subst out
    subst ret
    have hVal : value j = (addr i : ℤ) := dif_pos hj
    have hWord : (addr i : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (finFunctionFinEquiv (word i)).isLt.le).trans hCap
    refine Ends.storeTo (map+j) (value j) (wrote_succ (μ := μ) (dst := map) (f := value) (j := j))
      (by light_side [hVal,addr]) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,?_,sameOutside_wrote (μ := μ) (dst := map) (f := value) le_rfl⟩
      (by light_side) (by light_time)
    intro j
    exact (wrote_done (μ := μ) (dst := map) (f := value) j.isLt).trans (dif_pos j.isLt)
  · intros
    light_side
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A group owns a contiguous range of dense tile keys. Within that
range, the tile coordinates are packed row-major. -/
def selectorLowGroupedTileKey (first colTiles height width row col : ℕ) : ℕ :=
  first+(row/height)*colTiles+col/width

theorem selectorLowGroupedTileKey_lt {first colTiles height width row col rowTiles : ℕ}
    (hr : row/height < rowTiles) (hc : col/width < colTiles) :
    selectorLowGroupedTileKey first colTiles height width row col < first+rowTiles*colTiles := by
  have h := Nat.mul_le_mul_right colTiles (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  unfold selectorLowGroupedTileKey
  omega

theorem selectorLowGroupedTileKey_same_iff {first colTiles height width r s c d : ℕ}
    (hTiles : 0 < colTiles) (hc : c/width < colTiles) (hd : d/width < colTiles) :
    selectorLowGroupedTileKey first colTiles height width r c =
      selectorLowGroupedTileKey first colTiles height width s d ↔
    r/height = s/height ∧ c/width = d/width := by
  unfold selectorLowGroupedTileKey
  constructor
  · intro he
    have h : (r/height)*colTiles+c/width = (s/height)*colTiles+d/width := by omega
    have heq := congrArg (fun x : ℕ => x/colTiles) h
    have hrem := congrArg (fun x : ℕ => x%colTiles) h
    simp only [Nat.mul_comm _ colTiles, Nat.mul_add_div hTiles,
      Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hd,Nat.add_zero] at heq
    simp only [Nat.mul_comm _ colTiles, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd] at hrem
    exact ⟨heq,hrem⟩
  · rintro ⟨hr,hc'⟩
    rw [hr,hc']

/-- Find the two tile coordinates and form the dense key. Both div/mod
calls reuse the same remainder scratch word. -/
def selectorLowGroupedTileKeyBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 2,v 6,v 7,v 8,v 9] 10 ;;
  .call pDiv [v 1,v 3,v 6,v 7,v 8,v 9] 11 ;;
  .set 0 (v 4 +' v 10 *' v 5 +' v 11)

def selectorLowGroupedTileKeyTime (row col height width bits : ℕ) : ℕ :=
  selectorNatDivmodTime row height bits+selectorNatDivmodTime col width bits+90

theorem selectorLowGroupedTileKey_meets {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot first colTiles height width row col fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedTileKeyBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : row ≤ V) (hc : col ≤ V)
    (hrBits : row/height < 2^bits) (hcBits : col/width < 2^bits)
    (hhWord : (height : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp)
    (_hTiles : (colTiles : ℤ) ≤ lim.word)
    (hKey : (selectorLowGroupedTileKey first colTiles height width row col : ℤ) ≤ lim.word) :
    Meets lim P entry d [row,col,height,width,first,colTiles,fr,powers,bits,tmp] μ
      (selectorLowGroupedTileKeyTime row col height width bits)
      (fun ret out => ret = (selectorLowGroupedTileKey first colTiles height width row col : ℤ) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  have hWord := hHeight.word
  have hSpace := hHeight.space
  have hFree := hHeight.free
  have hRow := Nat.div_le_self row height
  have hCol := Nat.div_le_self col width
  have hFit : (first : ℤ) + (((row/height : ℕ) : ℤ) * colTiles) + ((col/width : ℕ) : ℤ) ≤ lim.word := by
    simpa [selectorLowGroupedTileKey,Nat.cast_add,Nat.cast_mul] using hKey
  have hProd : 0 ≤ (((row/height : ℕ) : ℤ) * colTiles) := by positivity
  have hKeyZ : (selectorLowGroupedTileKey first colTiles height width row col : ℤ) =
      (first : ℤ)+(((row/height : ℕ) : ℤ)*colTiles)+((col/width : ℕ) : ℤ) := by
    simp [selectorLowGroupedTileKey,Nat.cast_add,Nat.cast_mul]
  have hCQ : 0 ≤ ((col/width : ℕ) : ℤ) := by positivity
  simp only [Int.natCast_ediv] at hFit hProd hKeyZ hCQ
  have hR := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hHeight hr hrBits hhWord hPowers hPowerEnd hTmp
  apply Meets.of_body he
  unfold selectorLowGroupedTileKeyBody selectorLowGroupedTileKeyTime
  light_call hR with rq mid hRPost
  obtain ⟨rfl,_,hKeep⟩ := hRPost
  have hPowM : Seg mid powers (powList 2 bits) := by
    apply hPowers.congr
    intro j hj
    rw [length_powList] at hj
    exact hKeep _ (by omega) (by unfold Outside at hSep; omega)
  have hC := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hWidth hc hcBits hwWord hPowM hPowerEnd hTmp
  light_call hC with cq out hCPost
  obtain ⟨rfl,_,hKeep'⟩ := hCPost
  refine Ends.setTo _ ⟨rfl,fun i hi hn => (hKeep' i hi hn).trans (hKeep i hi hn)⟩
    (by light_side [hKeyZ]) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCatalogDecodeSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the two distinct power tables and invoke the fixed decoder. -/
def selectorHighOwnerCatalogDecodeSetupBody (pPow pDecode : ℕ) : Stmt :=
  .call pPow [v 6,v 7,k 2] 9 ;;
  .call pPow [v 3,v 1,v 4] 9 ;;
  .call pDecode [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

def selectorHighOwnerCatalogDecodeSetupTime (count size V bits : ℕ) : ℕ :=
  powTableTime bits+powTableTime size+selectorHighOwnerCatalogDecodeBatchTime count size V bits+45

theorem selectorHighOwnerCatalogDecodeSetup_meets {lim : Limits} {P : Program}
    {d entry pPow pDecode pRow pDigit pDiv pMod pQuot count size src places radix fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerCatalogDecodeSetupBody pPow pDecode))
    (hPower : P[pPow]? = some powTableBody)
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBatchBody pRow))
    (hRow : P[pRow]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+4 < lim.depth)
    (hPlaces : ∀ i < size, Emod.Pre lim (radix^i) V fr)
    (hRadix : Emod.Pre lim radix V fr)
    (hRank : ∀ i < count, rank i ≤ V ∧ rank i < 2^bits)
    (hPlaceWord : ∀ i < size, ((radix^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowWord : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hPlaceMax : ((radix^size : ℕ) : ℤ) ≤ lim.word)
    (hRegion : powers+bits ≤ fr) (hPlacesFit : places+size ≤ fr)
    (hSrc : src+count ≤ fr) (hDst : dst+count*size ≤ fr)
    (hSepPowers : Apart dst (count*size) powers bits)
    (hSepPlaces : Apart dst (count*size) places size)
    (hSepRanks : Apart dst (count*size) src count)
    (hSepTables : Apart powers bits places size)
    (hPowRanks : Apart powers bits src count) (hPlaceRanks : Apart places size src count)
    (hCodes : ∀ i < count, μ (src+i) = (rank i : ℤ)) :
    Meets lim P entry d [count,size,src,places,radix,fr,powers,bits,dst] μ
      (selectorHighOwnerCatalogDecodeSetupTime count size V bits) (fun _ out =>
        (∀ j < count, ∀ i < size, out (dst+j*size+i) = ((rank j/radix^i%radix : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 bits) ∧ Seg out places (powList radix size) ∧
        ∀ i < fr, Outside dst (count*size) i → Outside powers bits i →
          Outside places size i → out i = μ i) := by
  have hSpace := hRadix.space
  have hScratch := hRadix.free
  have hWord := hRadix.word
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDecodeSetupBody selectorHighOwnerCatalogDecodeSetupTime
  have hBinary := powTable_meets (d := d+1) (μ := μ) (b := 2) hPower hSpace
    (show powers+bits ≤ lim.space by omega)
    (fun j hj => (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hPowWord)
  light_call hBinary with ret mid hPost
  obtain ⟨hPow,hBinFrame⟩ := hPost
  have hRadixRun := powTable_meets (d := d+1) (μ := mid) (b := radix) hPower hSpace
    (show places+size ≤ lim.space by omega)
    (fun j hj => (Nat.cast_le.mpr (Nat.pow_le_pow_right hRadix.mod_pos hj)).trans hPlaceMax)
  light_call hRadixRun with ret now hPost
  obtain ⟨hRadixPow,hRadixFrame⟩ := hPost
  have hPow' : Seg now powers (powList 2 bits) := by
    apply hPow.congr
    intro i hi
    rw [length_powList] at hi
    exact hRadixFrame _ (by unfold Apart Outside at *; omega)
  have hPlaces' (i : ℕ) (hi : i < size) : now (places+i) = ((radix^i : ℕ) : ℤ) := by
    have h := hRadixPow i (by simpa [length_powList] using hi)
    simpa only [getElem_powList] using h
  have hCodes' (i : ℕ) (hi : i < count) : now (src+i) = (rank i : ℤ) :=
    (hRadixFrame _ (by unfold Apart Outside at *; omega)).trans
      ((hBinFrame _ (by unfold Apart Outside at *; omega)).trans (hCodes i hi))
  have hRun := selectorHighOwnerCatalogDecodeBatch_meets (d := d+1) rank hDecode hRow hDigit
    hDiv hm hq (by omega) hPlaces hRadix hRank hPlaceWord hRadixWord hPow' hRegion
    hPlacesFit hSrc hDst hSepPowers hSepPlaces hSepRanks hPlaces' hCodes'
  light_call hRun with ret out hPost
  obtain ⟨hOut,hFrame⟩ := hPost
  refine ⟨hOut,?_,?_,fun i hi hd hp hl =>
    (hFrame i hi hd).trans ((hRadixFrame i hl).trans (hBinFrame i hp))⟩
  · apply hPow'.congr
    intro i hi
    rw [length_powList] at hi
    exact hFrame _ (by omega) (by unfold Apart Outside at *; omega)
  · apply hRadixPow.congr
    intro i hi
    rw [length_powList] at hi
    exact hFrame _ (by omega) (by unfold Apart Outside at *; omega)

end APSPResearch

end

-- ported by pkg/scripts/port.py

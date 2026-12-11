import Mathlib.Tactic.ClearExcept
import Submission.M32
import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M62

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorHighSparseTagRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Sort actual sparse tags into canonical CSR, then invoke the verified tensor router. -/
def selectorHighSparseTagRouteBody (pTagSort pCSRRoute : ℕ) : Stmt :=
  .call pTagSort [v 0,v 31,v 35,v 36,v 37,v 38,v 39,v 40,v 41,v 32,v 33] 42 ;;
  .call pCSRRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,
    v 31,v 32,v 33,v 34] 0

set_option maxHeartbeats 4800000 in
theorem selectorHighSparseTagRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth ptr ids ctx src protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute pPrepared pPack pOccupied requestCount groups incidence payload pEmit pBucket pEmitRow pIncRoute csrPtr csrIds csrCtx pCSRRoute pTagSort pTagFirst pTagGather tagRows tagInput tagSrc tagMid tagCounts tagOrder csrKeep : ℕ} {μ : ℕ → ℤ}
    (route : Fin requestCount → Finset (Fin groups))
    (C L R : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length, C.group i = tag (ownerRouteIncidenceVector route |>.get i).2)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorHighSparseTagRouteBody pTagSort pCSRRoute))
    (hCSRRoute : P[pCSRRoute]? = some (selectorHighCSRRouteBody pEmit pIncRoute))
    (hTagSort : P[pTagSort]? = some (selectorSparseTagSortBody pTagFirst pSort pTagGather))
    (hTagFirst : P[pTagFirst]? = some (selectorRequestBucketsBody pSort))
    (hTagGather : P[pTagGather]? = some selectorSparseTagGatherBody)
    (hIncRoute : P[pIncRoute]? = some (selectorHighIncidenceRouteBody pPack pOccupied))
    (hEmit : P[pEmit]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pEmitRow))
    (hEmitRow : P[pEmitRow]? = some selectorEmitIncidenceRowBody)
    (hPack : P[pPack]? = some selectorHighIncidencePackBody)
    (hEntryOccupied : P[pOccupied]? = some (selectorOccupiedGroupRouteBody pRank pPrepared))
    (hPrepared : P[pPrepared]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hLRCatalog : Apart L.output (ownerRouteIncidences route).length R.catalog R.count)
    (hRLCatalog : Apart R.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets (ownerRouteIncidences route).length L.catalog L.count)
    (hOffRCatalog : Apart offsets (ownerRouteIncidences route).length R.catalog R.count)
    (hLRInput : Apart L.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hLRPowers : Apart L.output (ownerRouteIncidences route).length R.powers R.levels)
    (hOccupiedFit : C.Fits lim)
    (sparseRow sparseTag : ℕ → ℕ)
    (hExact : ((List.range (ownerRouteIncidences route).length).map
      (fun i => sparseRow i*(groups+1)+sparseTag i)).Perm
      ((ownerRouteIncidences route).map selectorOwnerRouteKey))
    (hSparseRow : ∀ i < (ownerRouteIncidences route).length,
      μ (tagRows+i) = (sparseRow i : ℤ) ∧ sparseRow i < requestCount)
    (hSparseTag : ∀ i < (ownerRouteIncidences route).length,
      μ (tagInput+i) = (sparseTag i : ℤ) ∧ 0 < sparseTag i ∧ sparseTag i ≤ groups)
    (hTagFits : let n := (ownerRouteIncidences route).length
      tagSrc+n ≤ lim.space ∧ tagMid+n ≤ lim.space ∧ tagInput+n ≤ lim.space ∧
        tagCounts+(groups+2) ≤ lim.space ∧ tagRows+n ≤ csrKeep ∧ tagOrder+n ≤ lim.space)
    (hTagFirstApart : let n := (ownerRouteIncidences route).length
      Apart tagSrc n tagMid n ∧ Apart tagSrc n tagInput n ∧ Apart tagSrc n tagCounts (groups+2) ∧
      Apart tagMid n tagInput n ∧ Apart tagMid n tagCounts (groups+2) ∧
      Apart tagInput n tagCounts (groups+2))
    (hTagLastApart : let n := (ownerRouteIncidences route).length
      Apart tagMid n tagOrder n ∧ Apart tagMid n csrPtr (requestCount+1) ∧
      Apart tagOrder n csrPtr (requestCount+1) ∧ Apart tagInput n tagOrder n ∧
      Apart tagInput n csrPtr (requestCount+1) ∧ Apart csrIds n tagOrder n ∧
      Apart csrIds n tagInput n ∧ Apart csrIds n csrPtr (requestCount+1))
    (hTagKeep : csrKeep ≤ tagSrc ∧ csrKeep ≤ tagMid ∧ csrKeep ≤ tagCounts ∧
      csrKeep ≤ tagOrder ∧ csrKeep ≤ csrPtr ∧ csrKeep ≤ csrIds)
    (hKeepFinal : min protect prepareKeep ≤ csrKeep) (hKeepCtx : csrCtx+2 ≤ csrKeep)
    (hKeepOwner : let n := (ownerRouteIncidences route).length
      payload+2*groups ≤ csrKeep ∧ C.catalog+C.count ≤ csrKeep ∧ C.powers+C.levels ≤ csrKeep ∧
      L.catalog+L.count ≤ csrKeep ∧ L.input+2*n ≤ csrKeep ∧ L.powers+L.levels ≤ csrKeep ∧
      R.catalog+R.count ≤ csrKeep ∧ R.input+2*n ≤ csrKeep ∧ R.powers+R.levels ≤ csrKeep)
    (hCSRContextDst : μ csrCtx = (incidence : ℤ)) (hCSRContextIds : μ (csrCtx+1) = (csrIds : ℤ))
    (hCSRPtrFit : csrPtr+requestCount+1 ≤ lim.space)
    (hCSRIdsFit : csrIds+(ownerRouteIncidences route).length ≤ lim.space)
    (hCSRCtxFit : csrCtx+2 ≤ lim.space)
    (hIncCSRPtr : Apart incidence (2*(ownerRouteIncidences route).length) csrPtr (requestCount+1))
    (hIncCSRIds : Apart incidence (2*(ownerRouteIncidences route).length) csrIds (ownerRouteIncidences route).length)
    (hIncCSRCtx : Apart incidence (2*(ownerRouteIncidences route).length) csrCtx 2)
    (hCSRPreserve : let n := (ownerRouteIncidences route).length
      payload+2*groups ≤ incidence ∧ C.catalog+C.count ≤ incidence ∧ C.powers+C.levels ≤ incidence ∧
      L.catalog+L.count ≤ incidence ∧ L.input+2*n ≤ incidence ∧ L.powers+L.levels ≤ incidence ∧
      R.catalog+R.count ≤ incidence ∧ R.input+2*n ≤ incidence ∧ R.powers+R.levels ≤ incidence)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hCatalog : ∀ i, μ (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ i < C.levels, μ (C.powers+i) = ((2^i : ℕ) : ℤ))
    (hPayloadFit : payload+2*groups ≤ lim.space)
    (hPackTwo : (2 : ℤ) ≤ lim.word)
    (hIncKeep : incidence+2*(ownerRouteIncidences route).length ≤ min protect prepareKeep)
    (hPackInc : Apart C.input (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hPackPayload : Apart C.input (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hPackCatalog : Apart C.input (2*(ownerRouteIncidences route).length) C.catalog C.count)
    (hPackPowers : Apart C.input (2*(ownerRouteIncidences route).length) C.powers C.levels)
    (hPackL : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) L.catalog L.count ∧ Apart C.input (2*n) L.input (2*n) ∧
        Apart C.input (2*n) L.powers L.levels)
    (hPackR : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) R.catalog R.count ∧ Apart C.input (2*n) R.input (2*n) ∧
        Apart C.input (2*n) R.powers R.levels)
    (hIncOut : let n := (ownerRouteIncidences route).length
      Apart offsets n incidence (2*n) ∧ Apart L.output n incidence (2*n) ∧
        Apart R.output n incidence (2*n) ∧ Apart C.output n incidence (2*n))
    (hKeyLCat : Apart C.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeyLInput : Apart C.output (ownerRouteIncidences route).length L.input (2*(ownerRouteIncidences route).length))
    (hKeyLPowers : Apart C.output (ownerRouteIncidences route).length L.powers L.levels)
    (hKeyRCat : Apart C.output (ownerRouteIncidences route).length R.catalog R.count)
    (hKeyRInput : Apart C.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hKeyRPowers : Apart C.output (ownerRouteIncidences route).length R.powers R.levels)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : C.output+(ownerRouteIncidences route).length ≤ prepareKeep)
    (hLKeys : Apart L.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hRKeys : Apart R.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hLCtx : Apart L.output (ownerRouteIncidences route).length ctx 5) (hRCtx : Apart R.output (ownerRouteIncidences route).length ctx 5)
    (hLInv : Apart L.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hRInv : Apart R.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hSrcFit : src+(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrFit : ptr+C.count+1 ≤ lim.space) (hIdsFit : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+(ownerRouteIncidences route).length ≤ protect)
    (hColsKeep : R.output+(ownerRouteIncidences route).length ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hSrcIds : Apart src (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length) (hSrcKeys : Apart src (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hSrcPtr : Apart src (ownerRouteIncidences route).length ptr (C.count+1))
    (hIdsKeys : Apart ids (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hIdsPtr : Apart ids (ownerRouteIncidences route).length ptr (C.count+1))
    (hKeysPtr : Apart C.output (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffPtr : Apart offsets (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffCtx : Apart offsets (ownerRouteIncidences route).length ctx 5)
    (hOffIds : Apart offsets (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length)
    (hOffRows : Apart offsets (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hOffCols : Apart offsets (ownerRouteIncidences route).length R.output (ownerRouteIncidences route).length)
    (hOffInv : Apart offsets (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+8 < lim.depth) :
    let requests := (ownerRouteIncidences route).length
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets,C.levels,C.catalog,C.input,C.powers,incidence,payload,requestCount,csrPtr,csrIds,csrCtx,groups,tagSrc,tagMid,tagInput,tagCounts,tagOrder,tagRows] μ
      (selectorSparseTagSortTime requests requestCount groups+((60*requests+150*requestCount+10)+(selectorHighIncidencePackTime requests + (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60)+80)+90)+100)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → Outside C.output requests i → Outside C.input (2*requests) i →
          Outside incidence (2*requests) i → Outside csrPtr (requestCount+1) i →
          Outside csrIds requests i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i : Fin requests, out (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val)) := by
  dsimp only
  let count := (ownerRouteIncidences route).length
  have hCCnt : (C.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right C.count (2^C.levels))).trans hOccupiedFit.word
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hCLevels := hOccupiedFit.powers
  have hCCatalog := hOccupiedFit.catalog
  have hCInput := hOccupiedFit.input
  have hCOutput := hOccupiedFit.output
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hIncFit : incidence+2*count ≤ lim.space :=
    hIncKeep.trans ((min_le_left _ _).trans (hProtectSrc.trans
      ((Nat.le_add_right src count).trans hSrcFit)))
  obtain ⟨hTS,hTM,hTI,hTC,hTR,hTO⟩ := hTagFits
  obtain ⟨hSM,hSI,hSC,hMI,hMC,hIC⟩ := hTagFirstApart
  obtain ⟨hMO,hMP,hOP,hIO,hIP,hDO,hDI,hDP⟩ := hTagLastApart
  obtain ⟨hKS,hKM,hKC,hKO,hKP,hKD⟩ := hTagKeep
  have hExec := selectorSparseTagSort_meets (d := d+1) sparseRow sparseTag
    hTagSort hTagFirst hSort hTagGather hSparseRow hSparseTag hTS hTM hTI hTC hTR hTO
    (by omega : csrPtr+(requestCount+1) ≤ lim.space) hCSRIdsFit hSM hSI hSC hMI hMC hIC
    hMO hMP hOP hIO hIP hDO hDI hDP hKS hKM hKC hKO hKP hSpace hOne (by omega)
  apply Meets.of_body hEntry
  unfold selectorHighSparseTagRouteBody
  refine Ends.callToThen hExec ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨π,hPerm,hLex,hStarts,hIDs,hSortFrame⟩
  obtain ⟨hCSRPtr,hCSRInput⟩ := selectorSparseTag_authenticate_CSR route sparseRow sparseTag mem
    hExact (fun i hi => Nat.lt_succ_of_le (hSparseTag i hi).2.2)
    ⟨π,hPerm,hLex,hStarts,hIDs⟩
  have hKeep (i : ℕ) (hi : i < csrKeep) : mem i = μ i :=
    hSortFrame i hi (Or.inl (hi.trans_le hKD))
  obtain ⟨hPayKeep,hCCatKeep,hCPowKeep,hLCatKeep,hLInputKeep,hLPowKeep,
    hRCatKeep,hRInputKeep,hRPowKeep⟩ := hKeepOwner
  have hLoaded (column : SelectorPackedRankRouteColumn count) (hLoad : column.Loaded lim μ)
      (hCat : column.catalog+column.count ≤ csrKeep) (hInput : column.input+2*count ≤ csrKeep)
      (hPow : column.powers+column.levels ≤ csrKeep) : column.Loaded lim mem := by
    apply hLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCat)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hInput)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hPow)
  have hPayload' (g : Fin groups) :
      mem (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      mem (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word := by
    have h := g.isLt
    rw [hKeep _ (by omega),hKeep _ (by omega)]
    exact hPayload g
  have hCat' (i : Fin C.count) :
      mem (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word := by
    rw [hKeep _ ((Nat.add_lt_add_left i.isLt _).trans_le hCCatKeep)]
    exact hCatalog i
  have hPow' (i : ℕ) (hi : i < C.levels) :
      mem (C.powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCPowKeep)]
    exact hPow i hi
  have hCSRInput' (r : Fin requestCount) (j : Fin (route r).card) :
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      mem (csrIds+selectorIncidenceCSRStart route r.val+j.val) = (g.val : ℤ) ∧
        (g.val : ℤ) ≤ lim.word := by
    dsimp only
    refine ⟨by simpa only [Nat.add_assoc] using hCSRInput r j,?_⟩
    have hg := ((route r).sort[j.val]'(by simp [j.isLt])).isLt
    omega
  have he := selectorHighCSRRoute_meets (d := d+1) route C L R tag hGroup ha hb hRowCap hColCap
    hCSRRoute hIncRoute hEmit hBucket hEmitRow hPack hEntryOccupied hPrepared hRoute hPrepare hPower
    hMapCode hStage hRow hCopy hInverseCode hRank hPair hLookup hStep hSortRoute hBuckets hSort hVisit
    hTile hOffsets (hLoaded L hLLoad hLCatKeep hLInputKeep hLPowKeep)
    (hLoaded R hRLoad hRCatKeep hRInputKeep hRPowKeep) hLFit hRFit hRL hLRCatalog hRLCatalog
    hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog hLRInput hLRPowers hOccupiedFit
    hCSRPtr hCSRInput' ((hKeep _ (by omega)).trans hCSRContextDst) ((hKeep _ (by omega)).trans hCSRContextIds)
    hCSRPtrFit hCSRIdsFit hCSRCtxFit hIncCSRPtr hIncCSRIds hIncCSRCtx hCSRPreserve
    hPayload' hCat' hPow' hPayloadFit hPackTwo hIncKeep hPackInc hPackPayload hPackCatalog hPackPowers
    hPackL hPackR hIncOut hKeyLCat hKeyLInput hKeyLPowers hKeyRCat hKeyRInput hKeyRPowers
    hA hB hD hAB hMapFit hInvMap hInvCtx hKeepMap hKeepInv hKeepCtx hKeepLData hKeepRData hKeepKeys
    hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hPtrFit hIdsFit hCtxKeep hRowsKeep hColsKeep hInvKeep
    hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr hOffPtr hOffCtx hOffIds hOffRows
    hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr hSpace hOne hDepth
  refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hVal,hFrame,hLeft,hRight,hOriginal,_,_,_,_⟩
  exact ⟨hVal,fun i hi ho hl hr hk hp hc _ hIds =>
      (hFrame i hi ho hl hr hk hp hc).trans (hSortFrame i (hi.trans_le hKeepFinal) hIds),
    fun i hi => (hLeft i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hLCatKeep)),
    fun i hi => (hRight i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hRCatKeep)),hOriginal⟩

end APSPResearch

end

/-! ### merged from `SelectorHighRoutingBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter

open Classical in
/-- The actual compact incidence vector carries the certified Cartesian
route rate. Coefficients are included in the route predicate itself. -/
theorem selectorHighCoefficientIncidences_rate_le
    {J Q : Type*} [Fintype J] [DecidableEq J] {G : J → Type*} [∀ j, DecidableEq (G j)]
    {q requests groups : ℕ} {reqs : Finset Q} {active : Finset ((∀ j, G j) × Fin q)}
    (req : Fin requests ≃ reqs) (group : Fin groups ≃ active)
    (localGroups : ∀ j, Finset (G j)) (coeff : Q → Fin q)
    (routes : Q → (∀ j, G j) → Prop) (localRoutes : Q → ∀ j, G j → Prop) (routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hroute : ∀ r ∈ reqs, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ reqs, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j)
    (D requestRate : ℝ) (R : J → ℝ) (hD : 0 < D)
    (hrequests : (reqs.card : ℝ) ≤ D^requestRate) (hrates : ∀ j, (routeCap j : ℝ) ≤ D^(R j)) :
    ((ownerRouteIncidences (selectorHighCoefficientRoutes req group coeff routes)).length : ℝ) ≤
      D^(requestRate+∑ j, R j) := by
  have hrate := selectorCartesianLookupRecords_rate_le localGroups reqs q 1 active coeff routes
    localRoutes routeCap hactive hroute hcap D requestRate R hD hrequests hrates
  rw [selectorRoutedLookupRecords_card, Nat.mul_one, Nat.cast_one, one_mul] at hrate
  rw [selectorHighCoefficientIncidences_length]
  exact hrate

/-- An occupied catalog with a routed witness for each group has at most
one group per incidence. This is the bucket-count charge, independent of
the size of the Cartesian catalog universe. -/
theorem selectorRoutedGroups_le_occurrences {requests groups : ℕ}
    (route : Fin requests → Finset (Fin groups)) (hlive : ∀ g, ∃ r, g ∈ route r) :
    groups ≤ (ownerRouteIncidences route).length := by
  classical
  let witness (g : Fin groups) := Classical.choose (hlive g)
  let f (g : Fin groups) := (witness g,g)
  have hsub : ∀ g ∈ (Finset.univ : Finset (Fin groups)), f g ∈ (ownerRouteIncidences route).toFinset := by
    intro g _
    rw [List.mem_toFinset]
    exact (ownerRouteIncidences_mem route _ _).mpr (Classical.choose_spec (hlive g))
  have hinj : Set.InjOn f (↑(Finset.univ : Finset (Fin groups)) : Set (Fin groups)) :=
    fun _ _ _ _ he => congrArg Prod.snd he
  have hcard := Finset.card_le_card_of_injOn f hsub hinj
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans (List.toFinset_card_le _)

/-- Fuel to materialize compact incidence descriptors and route them,
including the one shared inverse preparation. -/
def selectorHighIncidenceRoutingFuel (a b depth occurrences groups levelsC levelsL levelsR : ℕ) : ℕ :=
  selectorHighIncidencePackTime occurrences+(selectorPackedGroupRanksTime occurrences levelsC+
    selectorPreparedPackedRankRouteTime a b depth occurrences groups levelsL levelsR+60)+80

theorem selectorHighIncidenceRoutingFuel_eq (a b depth occurrences groups levelsC levelsL levelsR : ℕ) :
    selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR =
      selectorSharedTensorInverseTime a b depth +
        (70*(levelsC+levelsL+levelsR)+661)*occurrences+208*groups+492 := by
  unfold selectorHighIncidenceRoutingFuel selectorHighIncidencePackTime
    selectorPreparedPackedRankRouteTime selectorPackedRankRouteTime selectorPackedGroupRanksTime countSortTime
  ring

/-- Only the shared inverse depends on the padded tensor shape. The
remaining cost is linear in live incidences times the rank-search levels. -/
theorem selectorHighIncidenceRoutingFuel_le {n a b depth occurrences groups levelsC levelsL levelsR degree : ℕ}
    (hgroups : groups ≤ occurrences)
    (hlevels : levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1)) :
    selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR ≤
      selectorSharedTensorInverseTime a b depth +
        (70*degree+869)*occurrences*(Nat.log 2 n+1)+492 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hbase : 869 ≤ 869*L := by simpa using Nat.mul_le_mul_left 869 hL
  have hfactor : 70*(levelsC+levelsL+levelsR)+869 ≤ (70*degree+869)*L := by
    rw [Nat.add_mul, Nat.mul_assoc]
    change levelsC+levelsL+levelsR ≤ degree*L at hlevels
    omega
  rw [selectorHighIncidenceRoutingFuel_eq]
  calc
    _ ≤ selectorSharedTensorInverseTime a b depth+
        ((70*(levelsC+levelsL+levelsR)+661)*occurrences+208*occurrences)+492 := by omega
    _ = selectorSharedTensorInverseTime a b depth+
        (70*(levelsC+levelsL+levelsR)+869)*occurrences+492 := by ring
    _ ≤ _ := by
      rw [show (70*degree+869)*occurrences*L = ((70*degree+869)*L)*occurrences by ac_rfl]
      gcongr

/-- Transfer the compact incidence count bound to the runtime routing work.
The shared shape setup is exposed once so it can be paid by startup. -/
theorem selectorHighIncidenceRoutingFuel_rate_le (degree : ℕ) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b depth occurrences groups levelsC levelsL levelsR : ℕ) (rate : ℝ),
      groups ≤ occurrences → levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1) →
      (occurrences : ℝ) ≤ C*(n : ℝ)^rate →
      (selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR : ℝ) ≤
        (selectorSharedTensorInverseTime a b depth : ℝ)+492 +
          ((70*(degree : ℝ)+869)*C*(2/Real.log 2))*(n : ℝ)^(rate+δ) := by
  let D := (70*(degree : ℝ)+869)*C*(2/Real.log 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnlog hn
  intro a b depth occurrences groups levelsC levelsL levelsR rate hgroups hlevels hcount
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnlog)
  have hlogLevel := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num at hlogLevel ⊢; exact hlogLevel
  have hl : (Nat.log 2 n+1 : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^δ :=
    hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hb := selectorHighIncidenceRoutingFuel_le hgroups hlevels
    (a := a) (b := b) (depth := depth)
  have hbR : (selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR : ℝ) ≤
      (selectorSharedTensorInverseTime a b depth : ℝ) +
        (70*(degree : ℝ)+869)*occurrences*(Nat.log 2 n+1)+492 := by exact_mod_cast hb
  calc
    _ ≤ _ := hbR
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+
        (70*(degree : ℝ)+869)*(C*(n : ℝ)^rate)*((2/Real.log 2)*(n : ℝ)^δ)+492 := by
      gcongr
    _ = _ := by rw [Real.rpow_add hpos]; ring

/-- The compact route-table expansion adds a linear scan over request rows
and incidences. It introduces no product with the owner universe. -/
theorem selectorHighCompactRoutingFuel_le {n a b depth rows occurrences groups levelsC levelsL levelsR degree : ℕ}
    (start : ℕ → ℕ) (hStart : start 0 = 0) (hEnd : start rows = occurrences) (hMono : Monotone start)
    (hgroups : groups ≤ occurrences)
    (hlevels : levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1)) :
    selectorVisitBucketsTime rows start (fun j => selectorEmitIncidenceRowTime (start (j+1)-start j)+50) +
      selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR ≤
      selectorSharedTensorInverseTime a b depth +
        (70*degree+929)*occurrences*(Nat.log 2 n+1)+150*rows+502 := by
  have hEmit := selectorEmitCompactIncidencesTime_le start hStart hEnd hMono
  have hRoute := selectorHighIncidenceRoutingFuel_le hgroups hlevels (a := a) (b := b) (depth := depth)
  refine (Nat.add_le_add hEmit hRoute).trans ?_
  have hlog : 60*occurrences ≤ (60*occurrences)*(Nat.log 2 n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (60*occurrences) (Nat.succ_le_succ (Nat.zero_le _))
  nlinarith only [hlog]

end APSPResearch

end

/-! ### merged from `SelectorHighSparseTagBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- The exact fuel in the sparse-tag router specification, including
stable sorting, CSR expansion and occupied tensor ranks. -/
def selectorHighSparseTagRoutingFuel
    (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) : ℕ :=
  selectorSparseTagSortTime occurrences rows tags+
    ((60*occurrences+150*rows+10)+selectorHighIncidenceRoutingFuel
      a b depth occurrences groups levelsC levelsL levelsR+90)+100

theorem selectorHighSparseTagRoutingFuel_eq
    (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) :
    selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR =
      selectorSharedTensorInverseTime a b depth +
      (70*(levelsC+levelsL+levelsR)+915)*occurrences+
      208*rows+58*tags+208*groups+1009 := by
  unfold selectorHighSparseTagRoutingFuel selectorSparseTagSortTime selectorSparseTagGatherTime countSortTime
  rw [selectorHighIncidenceRoutingFuel_eq]
  ring

/-- Empty rows and catalog keys have their own linear charges. The
coefficient multiplying incidences is only logarithmic in the radix width. -/
theorem selectorHighSparseTagRoutingFuel_le
    {n a b depth occurrences rows tags groups levelsC levelsL levelsR degree : ℕ}
    (hlevels : levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1)) :
    selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR ≤
      selectorSharedTensorInverseTime a b depth +
      (70*degree+915)*occurrences*(Nat.log 2 n+1)+208*rows+58*tags+208*groups+1009 := by
  let L := Nat.log 2 n+1
  have hOne : 1 ≤ L := by unfold L; omega
  have hb : 915 ≤ 915*L := by simpa using Nat.mul_le_mul_left 915 hOne
  have hc : 70*(levelsC+levelsL+levelsR)+915 ≤ (70*degree+915)*L := by
    rw [Nat.add_mul, Nat.mul_assoc]
    change levelsC+levelsL+levelsR ≤ degree*L at hlevels
    omega
  rw [selectorHighSparseTagRoutingFuel_eq]
  have heq : (70*degree+915)*occurrences*L = (70*degree+915)*L*occurrences := by ac_rfl
  change _ ≤ selectorSharedTensorInverseTime a b depth +
    (70*degree+915)*occurrences*L+208*rows+58*tags+208*groups+1009
  rw [heq]
  gcongr

/-- The sorter's input domain can include empty rows. This bound absorbs
the radix-search logarithm only on the incidence term and exposes separately
the three charged domain lengths and the shared inverse setup. -/
theorem selectorHighSparseTagRoutingFuel_rate_le (degree : ℕ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) (rate : ℝ),
      levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1) →
      (occurrences : ℝ) ≤ C*(n : ℝ)^rate →
      (selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR : ℝ) ≤
        (selectorSharedTensorInverseTime a b depth : ℝ)+208*rows+58*tags+208*groups+1009+
          ((70*(degree : ℝ)+915)*C*(2/Real.log 2))*(n : ℝ)^(rate+δ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnlog hn
  intro a b depth occurrences rows tags groups levelsC levelsL levelsR rate hlevels hcount
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnlog)
  have hlogLevel := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num at hlogLevel ⊢; exact hlogLevel
  have hl : (Nat.log 2 n+1 : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^δ :=
    hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hb := selectorHighSparseTagRoutingFuel_le hlevels
    (a := a) (b := b) (depth := depth) (occurrences := occurrences)
    (rows := rows) (tags := tags) (groups := groups)
  calc
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+
        (70*(degree : ℝ)+915)*occurrences*(Nat.log 2 n+1)+208*rows+58*tags+208*groups+1009 := by
      exact_mod_cast hb
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+
        (70*(degree : ℝ)+915)*(C*(n : ℝ)^rate)*((2/Real.log 2)*(n : ℝ)^δ)+208*rows+58*tags+208*groups+1009 := by
      gcongr
    _ = _ := by rw [Real.rpow_add hpos]; ring

noncomputable def savedHighSparseIncidenceExponent (phase localRate : ℝ) : ℝ :=
  3-fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+phase)*localRate

noncomputable def savedHighSparseReadBudget : ℝ :=
  ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ)

noncomputable def savedHighSparsePerTrialReadExponent (phase : ℝ) : ℝ :=
  3-(savedFullFoldPhaseSavings phase).get ⟨5, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds

/-- Spend the saved read phase's numerical allowances on the sparse routing
logarithm. The incidence exponent is the uncharged reads budget. -/
theorem savedHighSparseIncidenceExponent_le_read (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighSparseReadBudget)
    (hδ : δ ≤ 1/10^13) :
    savedHighSparseIncidenceExponent phase rate+δ ≤ savedHighSparsePerTrialReadExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left hRate (add_nonneg hb hphase)
  have hdelay : 0 ≤ (fullFoldWitnessBlockExponent+phase)*(1/10^10 : ℝ) := by positivity
  simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
    savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul hdelay ⊢
  nlinarith only [hmul, hdelay, hδ]

theorem savedHighSparseReadBudget_nonneg : 0 ≤ savedHighSparseReadBudget := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]

theorem savedHighSparseRowsExponent_le_read (phase : ℝ) (hphase : 0 ≤ phase) :
    3-fullFoldWitnessBlockExponent ≤ savedHighSparsePerTrialReadExponent phase := by
  have h := savedHighSparseIncidenceExponent_le_read phase 0 0 hphase
    savedHighSparseReadBudget_nonneg (by norm_num)
  simpa [savedHighSparseIncidenceExponent] using h

/-- The tag alphabet has exactly the size of the catalog that the tensor
router uses. Each bound therefore follows from one witness per live tag. -/
theorem selectorHighSparseLiveGroups_le {rows tags : ℕ}
    (route : Fin rows → Finset (Fin tags))
    (C : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin tags ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hlive : ∀ g, ∃ r, g ∈ route r) :
    tags ≤ (ownerRouteIncidences route).length ∧ C.count ≤ (ownerRouteIncidences route).length := by
  have ht := selectorRoutedGroups_le_occurrences route hlive
  have heq : tags = C.count := by
    have hc := Fintype.card_congr tag
    simpa [SelectorPackedRankRouteColumn.count] using hc
  exact ⟨ht,heq ▸ ht⟩

/-- The exact sparse router fits the saved per-trial read charge when its
certified incidence cap is available at the uncharged replay budget. Rows
are charged against the complete block-major inventory, even if they are
empty in the compact incidence schedule. The inverse remains shared setup. -/
theorem selectorHighSparseTagRoutingFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ)
      (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      rows ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
      tags ≤ occurrences → groups ≤ occurrences →
      levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1) →
      (occurrences : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR : ℝ) ≤
        (selectorSharedTensorInverseTime a b depth : ℝ)+
          (1425+266*C+(70*(degree : ℝ)+915)*C*(2/Real.log 2))*
            (n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let δ : ℝ := 1/10^13
  let D : ℝ := (70*(degree : ℝ)+915)*C*(2/Real.log 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [selectorHighSparseTagRoutingFuel_rate_le degree C δ hC hδ,
    eventually_ge_atTop (2 : ℕ)] with n hroute hn
  intro a b depth occurrences rows tags groups levelsC levelsL levelsR phase localRate
    hphase hRate hrows htags hgroups hlevels hcount
  let exponent := savedHighSparsePerTrialReadExponent phase
  let incidenceExponent := savedHighSparseIncidenceExponent phase localRate
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hread : incidenceExponent+δ ≤ exponent :=
    savedHighSparseIncidenceExponent_le_read phase localRate δ hphase hRate (by unfold δ; rfl)
  have hbase : 3-fullFoldWitnessBlockExponent ≤ exponent :=
    savedHighSparseRowsExponent_le_read phase hphase
  have hconstant : (1 : ℝ) ≤ (n : ℝ)^exponent := by
    apply Real.one_le_rpow hnR
    refine le_trans ?_ hbase
    norm_num [fullFoldWitnessBlockExponent]
  have hrowsR : (rows : ℝ) ≤ 2*(n : ℝ)^exponent := calc
    _ ≤ ((walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n : ℕ) : ℝ) := by exact_mod_cast hrows
    _ ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := selectorWitnessBlockMajorRequests_le hn1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hbase) (by norm_num)
  have ho : (occurrences : ℝ) ≤ C*(n : ℝ)^exponent :=
    hcount.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hread,hδ])) hC)
  have htR : (tags : ℝ) ≤ C*(n : ℝ)^exponent := (by exact_mod_cast htags : (tags : ℝ) ≤ occurrences).trans ho
  have hgR : (groups : ℝ) ≤ C*(n : ℝ)^exponent := (by exact_mod_cast hgroups : (groups : ℝ) ≤ occurrences).trans ho
  have hiR : D*(n : ℝ)^(incidenceExponent+δ) ≤ D*(n : ℝ)^exponent :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hread) hD
  calc
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+208*rows+58*tags+208*groups+1009+
        D*(n : ℝ)^(incidenceExponent+δ) :=
      hroute a b depth occurrences rows tags groups levelsC levelsL levelsR _ hlevels hcount
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+208*(2*(n : ℝ)^exponent)+
        58*(C*(n : ℝ)^exponent)+208*(C*(n : ℝ)^exponent)+1009*(n : ℝ)^exponent+
        D*(n : ℝ)^exponent := by
      have hK := mul_le_mul_of_nonneg_left hconstant (by norm_num : (0 : ℝ) ≤ 1009)
      linarith only [mul_le_mul_of_nonneg_left hrowsR (by norm_num : (0 : ℝ) ≤ 208),
        mul_le_mul_of_nonneg_left htR (by norm_num : (0 : ℝ) ≤ 58),
        mul_le_mul_of_nonneg_left hgR (by norm_num : (0 : ℝ) ≤ 208),hK,hiR]
    _ = _ := by unfold D; ring

theorem savedHighSparseReadBudget_le_one : savedHighSparseReadBudget ≤ 1 := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]

/-- Convert a count priced in the local padded volume into the incidence
premise used by the saved router. The block-major factor is charged once. -/
theorem selectorHighSparseIncidenceBound_of_local {n occurrences : ℕ}
    (hn : 1 ≤ n) (phase localRate volume A C : ℝ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hvolume0 : 0 ≤ volume)
    (hvolume : volume ≤ A*(n : ℝ)^(fullFoldWitnessBlockExponent+phase))
    (hRate0 : 0 ≤ localRate) (hRate : localRate ≤ savedHighSparseReadBudget)
    (hcount : (occurrences : ℝ) ≤ C*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*volume^localRate) :
    (occurrences : ℝ) ≤ (C*A)*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpower := Real.rpow_le_rpow hvolume0 hvolume hRate0
  have hlocal := Real.rpow_le_rpow_of_exponent_le hA (hRate.trans savedHighSparseReadBudget_le_one)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  unfold savedHighSparseIncidenceExponent
  calc
    _ ≤ _ := hcount
    _ ≤ C*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*
        (A*(n : ℝ)^(fullFoldWitnessBlockExponent+phase))^localRate :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = C*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*
        (A^localRate*(n : ℝ)^((fullFoldWitnessBlockExponent+phase)*localRate)) := by
      rw [Real.mul_rpow hA0 (by positivity), Real.rpow_mul hnR.le]
    _ ≤ C*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*
        (A*(n : ℝ)^((fullFoldWitnessBlockExponent+phase)*localRate)) := by
      rw [Real.rpow_one] at hlocal
      gcongr
    _ = _ := by
      rw [Real.rpow_add hnR]
      ring

end APSPResearch

end

/-! ### merged from `SelectorHighProductLedger` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Runtime charge of the complete Light preparation pipeline followed by
the raw scheduled tile. The batch's single seven-step prologue is separate. -/
def SelectorTileScheduledJob.pipelineProductFuel {w : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : ℕ :=
  selectorLightJobPipelineTime J.descriptorFuel leftFuel rightFuel metaArgs leftArgs rightArgs+
    selectorBatchDispatchCharge J.b.count J.fuel

theorem SelectorTileScheduledJob.pipelineProductFuel_eq {w : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) :
    J.pipelineProductFuel leftFuel rightFuel metaArgs leftArgs rightArgs =
      J.productFuel leftFuel rightFuel+metaArgs.length+leftArgs.length+rightArgs.length+6 := by
  unfold SelectorTileScheduledJob.pipelineProductFuel SelectorTileScheduledJob.productFuel
    selectorLightJobPipelineTime
  ring

theorem SelectorTileScheduledJob.pipelineProductFuel_le {w : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel cap : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ)
    (hcap : metaArgs.length+leftArgs.length+rightArgs.length+6 ≤ cap) :
    J.pipelineProductFuel leftFuel rightFuel metaArgs leftArgs rightArgs ≤
      (cap+1)*J.productFuel leftFuel rightFuel := by
  have hpos : 1 ≤ J.productFuel leftFuel rightFuel := by
    unfold SelectorTileScheduledJob.productFuel SelectorTileScheduledJob.descriptorFuel
    omega
  have hmul := Nat.mul_le_mul_left cap hpos
  rw [Nat.mul_one] at hmul
  rw [J.pipelineProductFuel_eq, Nat.add_mul, Nat.one_mul]
  omega

/-- The fixed-ABI cost is absorbed by the same two grouped exponents. -/
theorem selectorHighProductPipelineFuel_le {w : ℕ} {G T : Type*}
    (groups : Finset G) (tiles : G → Finset T) (job : G → T → SelectorTileScheduledJob w)
    (leftFuel rightFuel : G → T → ℕ) (metaArgs leftArgs rightArgs : G → T → List ℕ)
    (cap : ℕ) (upper : ℝ)
    (hcap : ∀ g ∈ groups, ∀ t ∈ tiles g,
      (metaArgs g t).length+(leftArgs g t).length+(rightArgs g t).length+6 ≤ cap)
    (hwork : (∑ g ∈ groups, ∑ t ∈ tiles g, ((job g t).productFuel (leftFuel g t) (rightFuel g t) : ℝ)) ≤ upper) :
    (∑ g ∈ groups, ∑ t ∈ tiles g, ((job g t).pipelineProductFuel (leftFuel g t) (rightFuel g t)
      (metaArgs g t) (leftArgs g t) (rightArgs g t) : ℝ)) ≤ ((cap : ℝ)+1)*upper := by
  calc
    _ ≤ ∑ g ∈ groups, ∑ t ∈ tiles g,
        ((cap : ℝ)+1)*((job g t).productFuel (leftFuel g t) (rightFuel g t) : ℝ) := by
      exact Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun t ht => by
        exact_mod_cast (job g t).pipelineProductFuel_le (leftFuel g t) (rightFuel g t) cap
          (metaArgs g t) (leftArgs g t) (rightArgs g t) (hcap g hg t ht)
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hwork (by positivity)

noncomputable def savedHighProductStartupBudget : ℝ :=
  ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ)

noncomputable def savedHighProductStartupExponent (phase localRate : ℝ) : ℝ :=
  let b := fullFoldWitnessBlockExponent
  let gain := PriceTreeReplay.realPrimeGain (10107/1000) (8024864471460624/10^17)
  3-b+phase-(b+phase)*gain+(b+phase)*localRate

noncomputable def savedHighProductPerTrialStartupExponent (phase : ℝ) : ℝ :=
  3-(savedFullFoldPhaseSavings phase).get ⟨4, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds

/-- The scaled startup rate spends the local tensor loss allowance before
comparison to the saved startup phase. The prime-pool exponent is reserved. -/
theorem savedHighProductStartupExponent_le (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighProductStartupBudget)
    (hδ : δ ≤ 1/10^10) :
    savedHighProductStartupExponent phase (rate+δ) ≤ savedHighProductPerTrialStartupExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hRate hδ) (add_nonneg hb hphase)
  simp only [savedHighProductStartupExponent, savedHighProductPerTrialStartupExponent,
    savedHighProductStartupBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul ⊢
  nlinarith only [hmul]

/-- The same local overhead allowance is available for reads. -/
theorem savedHighProductReadExponent_le (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighSparseReadBudget)
    (hδ : δ ≤ 1/10^10) :
    savedHighSparseIncidenceExponent phase (rate+δ) ≤ savedHighSparsePerTrialReadExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hRate hδ) (add_nonneg hb hphase)
  simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
    savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul ⊢
  nlinarith only [hmul]

end APSPResearch

end

/-! ### merged from `SelectorHighProductTrialShape` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate

noncomputable def savedHighProductPrimeGain : ℝ :=
  PriceTreeReplay.realPrimeGain (10107/1000) (8024864471460624/10^17)

theorem savedHighProductPrimeGain_le_one : savedHighProductPrimeGain ≤ 1 := by
  have hg := PriceTreeReplay.primeGain_sound (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ)
    (by norm_num) (by norm_num) (by norm_num)
  have ht : PriceTreeReplay.realPrimeGain ((10107/1000 : ℚ) : ℝ)
      ((8024864471460624/10^17 : ℚ) : ℝ) ≤ 1 := by
    apply hg.2.trans
    norm_cast
    decide +kernel
  simpa [savedHighProductPrimeGain] using ht

/-- The tensor overhead limit is smaller than the reserve between the
startup price and the descendant gain. -/
theorem savedHighProductStartupBudget_add_le_gain
    (startup δ : ℝ) (hstartup : startup ≤ savedHighProductStartupBudget)
    (hδ : δ ≤ 1/10^10) : startup+δ ≤ savedHighProductPrimeGain := by
  have h := (PriceTreeReplay.replayBudgets_spec (4460277595135337/10^17)
    (10107/1000) (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease
    (by norm_num) (by norm_num) (by norm_num)).1
  change savedHighProductStartupBudget ≤ _ at h
  norm_num [savedBudgetDecrease, savedHighProductPrimeGain] at h ⊢
  linarith

/-- Use the full padded middle vector of the actual unit-packed trial
as the local rectangular scale. Both sides of the bound matter when
the descendant saving leaves a negative net exponent. -/
theorem selectorHighProductPackedScale_bounds {x : OracleInst} {index : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let D := (2 : ℝ)^(2*M : ℕ)
    (x.s : ℝ)*x.p ≤ D ∧ D ≤ 4*(x.s : ℝ)*x.p := by
  intro M D
  have hLower := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (x.s*x.p)
  have heq : 4^Nat.clog 4 (x.s*x.p) = 2^M*2^M := by
    change 4^M = 2^M*2^M
    exact mul_pow (2 : ℕ) 2 _
  rw [heq] at hLower
  have hUpper := (oracleUnitPackedLayout_volume (index := index) hn hs hp).2.le
  change 2^M*2^M ≤ 4*x.s*x.p at hUpper
  dsimp only [D]
  rw [two_mul,pow_add]
  exact ⟨by exact_mod_cast hLower, by exact_mod_cast hUpper⟩

/-- Transfer the two normalized rank-core exponents to the actual prime
trial. The two outer inventory bounds are independent: read work is charged
to block-major rows, while startup requires the descendant gain in its
weighted inventory. -/
theorem selectorHighProductTrialShape_le {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (phase startup read δ D A Cs Cr Us Ur : ℝ)
    (hpRate : (p : ℝ) ≤ A*(n : ℝ)^phase) (hA : 1 ≤ A)
    (hphase : 0 ≤ phase) (hstartup0 : 0 ≤ startup+δ) (hread0 : 0 ≤ read+δ)
    (hstartup : startup ≤ savedHighProductStartupBudget)
    (hread : read ≤ savedHighSparseReadBudget) (hδ : δ ≤ 1/10^10)
    (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hDlow : (fullFoldWitnessBlock n : ℝ)*p ≤ D)
    (hDhigh : D ≤ 4*(fullFoldWitnessBlock n : ℝ)*p)
    (hUs : Us ≤ Cs*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*p*
      D^(-savedHighProductPrimeGain))
    (hUr : Ur ≤ Cr*(n : ℝ)^(3-fullFoldWitnessBlockExponent)) :
    Us*D^(startup+δ)+Ur*D^(read+δ) ≤
      Cs*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      Cr*(8*A)^2*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let b := fullFoldWitnessBlockExponent
  let s := fullFoldWitnessBlock n
  let g := savedHighProductPrimeGain
  let u := startup+δ-g
  let v := read+δ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨hsLow,hsHigh,hsNat,_⟩ := fullFoldWitnessBlock_bounds hn
  have hsPos : 0 < (s : ℝ) := by exact_mod_cast hsNat
  have hDPos : 0 < D := (mul_pos hsPos hpPos).trans_le hDlow
  have huNeg : u ≤ 0 := by
    unfold u g
    linarith only [savedHighProductStartupBudget_add_le_gain startup δ hstartup hδ]
  have huP : 0 ≤ 1+u := by
    unfold u g
    linarith only [hstartup0,savedHighProductPrimeGain_le_one]
  have hv2 : v ≤ 2 := by
    unfold v
    linarith only [hread.trans savedHighSparseReadBudget_le_one,hδ]
  have hUp : (p : ℝ)*D^u ≤ A*(n : ℝ)^(phase+(b+phase)*u) := by
    have hD' : D^u ≤ ((s : ℝ)*p)^u :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hsPos hpPos) hDlow huNeg
    have hs' : (s : ℝ)^u ≤ (n : ℝ)^(b*u) := by
      rw [Real.rpow_mul hnPos.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnPos _) hsLow huNeg
    have hp' : (p : ℝ)^(1+u) ≤ A*(n : ℝ)^(phase*(1+u)) := by
      calc
        _ ≤ (A*(n : ℝ)^phase)^(1+u) := Real.rpow_le_rpow hpPos.le hpRate huP
        _ = A^(1+u)*(n : ℝ)^(phase*(1+u)) := by
          rw [Real.mul_rpow hA0 (by positivity), Real.rpow_mul hnPos.le]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le hA (by linarith only [huNeg])).trans_eq (Real.rpow_one A)
    calc
      _ ≤ (p : ℝ)*((s : ℝ)*p)^u := mul_le_mul_of_nonneg_left hD' hpPos.le
      _ = (s : ℝ)^u*(p : ℝ)^(1+u) := by
        rw [Real.mul_rpow hsPos.le hpPos.le, Real.rpow_add hpPos, Real.rpow_one]; ring
      _ ≤ (n : ℝ)^(b*u)*(A*(n : ℝ)^(phase*(1+u))) := by gcongr
      _ = _ := by
        rw [show phase+(b+phase)*u = b*u+phase*(1+u) by ring, Real.rpow_add hnPos]
        ring
  have hStart := savedHighProductStartupExponent_le phase startup δ hphase hstartup hδ
  have hRead := savedHighProductReadExponent_le phase read δ hphase hread hδ
  have hU : Us*D^(startup+δ) ≤ Cs*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase) := by
    calc
      _ ≤ (Cs*(n : ℝ)^(3-b)*p*D^(-g))*D^(startup+δ) :=
        mul_le_mul_of_nonneg_right hUs (by positivity)
      _ = Cs*(n : ℝ)^(3-b)*(p*D^u) := by
        rw [show u = (-g)+(startup+δ) by unfold u; ring, Real.rpow_add hDPos (-g) (startup+δ)]; ring
      _ ≤ Cs*(n : ℝ)^(3-b)*(A*(n : ℝ)^(phase+(b+phase)*u)) := by gcongr
      _ = Cs*A*(n : ℝ)^(savedHighProductStartupExponent phase (startup+δ)) := by
        change _ = Cs*A*(n : ℝ)^(3-b+phase-(b+phase)*g+(b+phase)*(startup+δ))
        rw [show 3-b+phase-(b+phase)*g+(b+phase)*(startup+δ) =
          (3-b)+(phase+(b+phase)*u) by unfold u; ring,
          Real.rpow_add hnPos (3-b) (phase+(b+phase)*u)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hStart) (by positivity)
  have hD' : D ≤ (8*A)*(n : ℝ)^(b+phase) := calc
    _ ≤ 4*(s : ℝ)*p := hDhigh
    _ ≤ 4*(2*(n : ℝ)^b)*(A*(n : ℝ)^phase) := by
      have hsB : (s : ℝ) ≤ 2*(n : ℝ)^b := hsHigh
      gcongr
    _ = _ := by rw [Real.rpow_add hnPos]; ring
  have hV : Ur*D^(read+δ) ≤ Cr*(8*A)^2*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
    calc
      _ ≤ Cr*(n : ℝ)^(3-b)*D^v := mul_le_mul_of_nonneg_right hUr (by positivity)
      _ ≤ Cr*(n : ℝ)^(3-b)*((8*A)*(n : ℝ)^(b+phase))^v :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDPos.le hD' hread0) (by positivity)
      _ = Cr*(n : ℝ)^(3-b)*((8*A)^v*(n : ℝ)^((b+phase)*v)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hnPos.le]
      _ ≤ Cr*(n : ℝ)^(3-b)*((8*A)^2*(n : ℝ)^((b+phase)*v)) := by
        have hbase : (1 : ℝ) ≤ 8*A := by linarith
        have hvPow := Real.rpow_le_rpow_of_exponent_le hbase hv2
        rw [Real.rpow_two] at hvPow
        gcongr
      _ = Cr*(8*A)^2*(n : ℝ)^(savedHighSparseIncidenceExponent phase (read+δ)) := by
        unfold savedHighSparseIncidenceExponent
        change _ = Cr*(8*A)^2*(n : ℝ)^((3-b)+(b+phase)*v)
        rw [Real.rpow_add hnPos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRead) (by positivity)
  exact add_le_add hU hV

/-- Scale the product work with any certified modulus prefactor. -/
theorem selectorHighProductTrialShape_of_modulusBound_le {x : OracleInst} {index : ℕ}
    (hn : 1 ≤ x.n) (hp : 0 < x.p) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hPhase : 0 ≤ phase) (hA : 1 ≤ A)
    (hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (startup read δ Cs Us Ur : ℝ) (hCs : 0 ≤ Cs)
    (hstartup0 : 0 ≤ startup+δ) (hread0 : 0 ≤ read+δ)
    (hstartup : startup ≤ savedHighProductStartupBudget)
    (hread : read ≤ savedHighSparseReadBudget) (hδ : δ ≤ 1/10^10) :
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
    Us*D^(startup+δ)+Ur*D^(read+δ) ≤
      (2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  intro D hUs hUr
  have hS : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  obtain ⟨hDlo,hDhi⟩ := selectorHighProductPackedScale_bounds (index := index) (by omega) hS hp
  change (x.s : ℝ)*x.p ≤ D at hDlo
  change D ≤ 4*(x.s : ℝ)*x.p at hDhi
  rw [hs] at hDlo hDhi
  have hRows : ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) ≤
      2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    rw [hs]
    exact selectorWitnessBlockMajorRequests_le hn
  refine selectorHighProductTrialShape_le hn hp phase startup read δ D A (2*Cs) 2 Us Ur hP hA
    hPhase
    hstartup0 hread0 hstartup hread hδ (by positivity) (by norm_num)
    hDlo hDhi (hUs.trans ?_) (hUr.trans hRows)
  calc
    _ ≤ Cs*(2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent))*x.p*D^(-savedHighProductPrimeGain) := by
      gcongr
    _ = _ := by ring
/-- Specialize to the certified block, actual padded middle width and
witness prime-phase upper bound. The startup inventory counts certified
descendants (with any fixed multiplicity absorbed into `Cs`). The read
inventory may be the entire block-major request table. -/
theorem selectorHighProductWitnessTrialShape_le {x : OracleInst} {index cutoff gapBits : ℕ}
    (hn : 1 ≤ x.n) (hp : 0 < x.p) (hs : x.s = fullFoldWitnessBlock x.n)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hpProd : x.p ≤ factors.prod)
    (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ q ∈ factors, q ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds))
    (startup read δ Cs Us Ur : ℝ) (hCs : 0 ≤ Cs)
    (hstartup0 : 0 ≤ startup+δ) (hread0 : 0 ≤ read+δ)
    (hstartup : startup ≤ savedHighProductStartupBudget)
    (hread : read ≤ savedHighSparseReadBudget) (hδ : δ ≤ 1/10^10) :
    let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
    Us*D^(startup+δ)+Ur*D^(read+δ) ≤
      (2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  intro phase D A hUs hUr
  obtain ⟨_,hpR⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcut hgap factors hlen hpool
  have hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase :=
    (by exact_mod_cast hpProd : (x.p : ℝ) ≤ factors.prod).trans hpR
  have hA : 1 ≤ A := by
    unfold A
    have hb : (1 : ℝ) ≤ 4*cutoff+144*gapBits := by
      have h := (show (2 : ℝ) ≤ cutoff by exact_mod_cast hcut)
      linarith only [h, Nat.cast_nonneg (α := ℝ) gapBits]
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb fullFoldWitnessPrimeRounds
  exact selectorHighProductTrialShape_of_modulusBound_le (index := index) hn hp hs phase A
    (by unfold phase fullFoldWitnessBlockExponent; positivity) hA hP
    startup read δ Cs Us Ur hCs hstartup0 hread0 hstartup hread hδ hUs hUr


end APSPResearch

end

/-! ### merged from `SelectorWitnessDescendantVolume` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- The real middle width eventually passes any fixed threshold
uniformly over all positive trial moduli. The modulus itself need not
grow from below with the certified phase. -/
theorem selectorWitnessMiddleBits_eventually_ge (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → K ≤ (oracleUnitPackedLayout x index hp).middleBits := by
  have hb : 0 < fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hGrow := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hK := hGrow.eventually (eventually_ge_atTop ((4 : ℝ)^K))
  filter_upwards [hK,eventually_ge_atTop (1 : ℕ)] with n hK hn
  intro x hp index _ hs
  have hS : 4^K ≤ x.s := by
    have hReal : ((4^K : ℕ) : ℝ) ≤ x.s := by
      rw [hs]
      exact (by exact_mod_cast hK : ((4^K : ℕ) : ℝ) ≤ (n : ℝ)^fullFoldWitnessBlockExponent).trans
        (fullFoldWitnessBlock_bounds hn).1
    exact_mod_cast hReal
  have hx : 4^K ≤ x.s*x.p := hS.trans (Nat.le_mul_of_pos_right _ hp)
  change K ≤ Nat.clog 4 (x.s*x.p)
  exact (Nat.clog_pow 4 K (by decide)) ▸ Nat.clog_mono_right 4 hx

/-- Apply the rounded high-base bound at the native middle dimension,
uniformly over all prime trials. The statement uses the local band
width rather than the global outer address width. -/
theorem selectorWitnessTrialDescendants_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-savedHighProductPrimeGain) := by
  obtain ⟨C,hC,hCount⟩ := selectorWitnessRoundedDescendants_le δ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.1 hCount
  refine ⟨C,hC,?_⟩
  filter_upwards [selectorWitnessMiddleBits_eventually_ge K] with n hNative
  intro x hp index hx hs
  exact hK _ (hNative x hp index hx hs)

end APSPResearch

end

/-! ### merged from `SelectorWitnessPhysicalInventory` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- Charge the whole family of ordered physical band pairs, including
the partially filled final bands and the exact density of good masks.
The remaining band-fit guard concerns the local band width. -/
theorem selectorWitnessPhysicalInventory_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let good := selectorPhysicalGoodCatalog M (L-M)
      let W := selectorPhysicalBandWidth good
      let N := x.n*oracleUnitSide x.p
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let bands := selectorPhysicalBandCount N W
      W ≤ N →
      (walshNativeBlockCount x.n x.s : ℝ)*(bands : ℝ)^2*(S : ℝ) ≤
        C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
          ((2 : ℝ)^(2*M))^(δ-savedHighProductPrimeGain) := by
  obtain ⟨D,hD,hGain⟩ := selectorWitnessTrialDescendants_le δ hδ
  refine ⟨4*(2048/81 : ℝ)^2*D,by positivity,?_⟩
  filter_upwards [hGain,selectorWitnessMiddleBits_eventually_ge 1] with n hGain hM
  intro x hp index hx hs M c v L p good W N S bands hFit
  have hm : 1 ≤ M := hM x hp index hx hs
  have hML : M ≤ L := (selectorDescendantRoundedBand_bounds hm (c := c) (v := v)
    (by norm_num [c]) (by norm_num [v]) (by norm_num [v])).1
  have hL : M+(L-M) = L := Nat.add_sub_of_le hML
  have hGood := selectorPhysicalGoodCatalog_density M (L-M)
  have hDensity := selectorPhysicalBandWidth_density good hGood
  rw [hL] at hDensity
  have hWidth : 0 < W := selectorPhysicalBandWidth_pos good hGood
  have hBCount : (bands : ℝ)*(W : ℝ) ≤ 2*N :=
    (le_div_iff₀ (by exact_mod_cast hWidth : (0 : ℝ) < W)).mp (selectorPhysicalBandCount_le hWidth hFit)
  let B := (selectorPrivateBandWidth L M : ℝ)
  have hProduct : (bands : ℝ)*B ≤ (2048/81 : ℝ)*N := by
    have h := mul_le_mul_of_nonneg_left hDensity (show (0 : ℝ) ≤ bands by positivity)
    change (bands : ℝ)*((81/1024 : ℝ)*B) ≤ (bands : ℝ)*W at h
    linarith only [h,hBCount]
  let P := ((4 : ℝ)^M)^(δ-savedHighProductPrimeGain)
  have hCount : (S : ℝ) ≤ D*B^2*P := hGain x hp index hx hs
  have hSide : ((oracleUnitSide x.p : ℕ) : ℝ)^2 ≤ 4*x.p := by
    simpa only [pow_two,Nat.cast_mul,Nat.cast_ofNat] using
      (show (((oracleUnitSide x.p*oracleUnitSide x.p : ℕ)) : ℝ) ≤ ((4*x.p : ℕ) : ℝ) by
        exact_mod_cast (oracleUnitSide_bounds hp).2.2.2.le)
  let J := (walshNativeBlockCount x.n x.s : ℝ)
  change J*(bands : ℝ)^2*(S : ℝ) ≤ _
  calc
    _ ≤ J*(bands : ℝ)^2*(D*B^2*P) := by gcongr
    _ = J*D*((bands : ℝ)*B)^2*P := by ring
    _ ≤ J*D*((2048/81 : ℝ)*N)^2*P := by gcongr
    _ = J*D*(2048/81 : ℝ)^2*(x.n : ℝ)^2*(oracleUnitSide x.p : ℝ)^2*P := by
      unfold N
      push_cast
      ring
    _ ≤ J*D*(2048/81 : ℝ)^2*(x.n : ℝ)^2*(4*x.p)*P := by gcongr
    _ = _ := by
      unfold P J
      rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
      push_cast
      ring

/-- The physical-band inventory with its own width certificate. The
eventual witness assumptions include the actual prime factors and the
logarithmic gap-bit bound, which are enough to derive band fit. -/
theorem selectorWitnessPhysicalInventory_fits_le (cutoff : ℕ) (hcut : 2 ≤ cutoff)
    (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index gapBits : ℕ) (factors : List ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n →
      1 ≤ gapBits → (gapBits : ℝ) ≤ K*Real.log n →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let good := selectorPhysicalGoodCatalog M (L-M)
      let W := selectorPhysicalBandWidth good
      let N := x.n*oracleUnitSide x.p
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let bands := selectorPhysicalBandCount N W
      0 < W ∧ W ≤ N ∧ (walshNativeBlockCount x.n x.s : ℝ)*(bands : ℝ)^2*(S : ℝ) ≤
        C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
          ((2 : ℝ)^(2*M))^(δ-savedHighProductPrimeGain) := by
  obtain ⟨C,hC,hInv⟩ := selectorWitnessPhysicalInventory_le δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hInv, selectorPhysicalBands_witnessFit_eventually cutoff hcut K hK] with n hInv hFit
  intro x hp index gapBits factors hn hp' hs hGap hGapLog hProd hLen hPool M c v L p good W N S bands
  have hWidth : 0 < W :=
    selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M (L-M))
  have hWidthFit : W ≤ N := hFit x hp index gapBits factors hn hp' hs hGap hGapLog hProd hLen hPool good
  exact ⟨hWidth,hWidthFit,hInv x hp index hn hs hWidthFit⟩

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Charge the concrete dense transform, with logarithmic descriptor overhead,
as one test per padded slot in the physical sweep. -/
theorem walshDenseBand_sweepCharge_le {n k divBits V overhead a b c e slot : ℕ}
    (hV : Nat.log 2 (V+1) ≤ a*(Nat.log 2 n+1))
    (hBits : divBits ≤ b*(Nat.log 2 n+1))
    (hK : k ≤ c*(Nat.log 2 n+1))
    (hOverhead : overhead ≤ e*(Nat.log 2 n+1)) :
    walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V)+slot*2^k+overhead ≤
      (86*a+29*b+191*c+500+slot+e)*(Nat.log 2 n+1)*(2^k+1) := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hConstant : 500 ≤ 500*L := by omega
  have hCoeff : 86*Nat.log 2 (V+1)+29*divBits+191*k+500+slot ≤
      (86*a+29*b+191*c+500+slot)*L := by
    calc
      _ ≤ 86*(a*L)+29*(b*L)+191*(c*L)+500*L+slot*L :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hBits))
          (Nat.mul_le_mul_left _ hK)) hConstant) (by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left slot hL)
      _ = _ := by ring
  calc
    _ ≤ 2^k*(86*Nat.log 2 (V+1)+29*divBits+191*k+500+slot)+overhead :=
      by
        rw [Nat.mul_add, Nat.mul_comm (2^k) slot]
        exact Nat.add_le_add_right (Nat.add_le_add_right
          (walshDenseBandCachedTime_le k divBits V) _) _
    _ ≤ 2^k*((86*a+29*b+191*c+500+slot)*L)+e*L :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hCoeff) hOverhead
    _ ≤ _ := by
      let A := (86*a+29*b+191*c+500+slot)*L
      let E := e*L
      change 2^k*A+E ≤ (86*a+29*b+191*c+500+slot+e)*L*(2^k+1)
      calc
        _ ≤ 2^k*A+E+(2^k*E+A) := Nat.le_add_right ..
        _ = _ := by dsimp [A,E]; ring

/-- Sum the dense transform charge over both operands and all padded vectors
of one prime trial. Descriptor preparation is allowed to vary by vector. -/
theorem walshUnitDenseSweepFuel_le {x : OracleInst} {index k divBits V a b c e slot : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hV : Nat.log 2 (V+1) ≤ a*(Nat.log 2 x.n+1))
    (hBits : divBits ≤ b*(Nat.log 2 x.n+1))
    (hK : k ≤ c*(Nat.log 2 x.n+1)) :
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
    ∀ overhead : I → ℕ, (∀ i, overhead i ≤ e*(Nat.log 2 x.n+1)) →
    (∑ i, (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V)+slot*2^k+overhead i)) ≤
      (86*a+29*b+191*c+500+slot+e)*(Nat.log 2 x.n+1)*(64*x.n^2*x.p^2) := by
  intro bands I overhead hOverhead
  let D := (86*a+29*b+191*c+500+slot+e)*(Nat.log 2 x.n+1)
  have hVol : Fintype.card I*2^k ≤ 32*x.n^2*x.p^2 :=
    walshUnitPhysicalSweepVolume_le hn hs hsn hp good hWidth hFit
  have hSlots : 2^k+1 ≤ 2*2^k := by
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  calc
    _ ≤ ∑ _i : I, D*(2^k+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact walshDenseBand_sweepCharge_le hV hBits hK (hOverhead i)
    _ = D*(Fintype.card I*(2^k+1)) := by simp; ring
    _ ≤ D*(2*(32*x.n^2*x.p^2)) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ Fintype.card I*(2*2^k) := Nat.mul_le_mul_left _ hSlots
        _ = 2*(Fintype.card I*2^k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hVol
    _ = _ := by dsimp [D]; ring

/-- For the witness's rounded local width, the whole dense sweep fits
the high encoder exponent, with band fit derived from the prime schedule. -/
theorem walshWitnessDenseSweepFuel_saved (cutoff gapBits a b e slot : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index divBits V : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      Nat.log 2 (V+1) ≤ a*(Nat.log 2 n+1) →
      divBits ≤ b*(Nat.log 2 n+1) →
      ∀ overhead : I → ℕ, (∀ i, overhead i ≤ e*(Nat.log 2 n+1)) →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (∑ i, ((walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V)+slot*2^k+overhead i : ℕ) : ℝ)) ≤
        C*(n : ℝ)^rate := by
  let D := 2*(86*a+29*b+191*4+500+slot+e)
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  obtain ⟨C,hC,hVolume⟩ := walshWitnessPhysicalVolume_saved cutoff gapBits D hcut hgap
  obtain ⟨_,_,hFit⟩ := selectorWitnessPhysicalInventory_fits_le cutoff hcut
    (gapBits : ℝ) 1 (by positivity) (by norm_num)
  have hLog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  refine ⟨C,hC,?_⟩
  filter_upwards [hVolume,hFit,hLog,hLarge,eventually_ge_atTop (1 : ℕ)]
    with n hVolume hFit hLog hLarge hn
  intro x hp factors index divBits V hx hp' hs hProd hLen hPool M k good bands I hV hBits
    overhead hOverhead phase rate
  have hGapLog : (gapBits : ℝ) ≤ (gapBits : ℝ)*Real.log n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (by positivity : (0 : ℝ) ≤ gapBits)
  obtain ⟨hWidth,hWidthFit,_⟩ := hFit x hp index gapBits factors hx hp' hs hgap hGapLog hProd hLen hPool
  have hBlock := fullFoldWitnessBlock_bounds hn
  have hs' : 0 < x.s := hs.symm ▸ hBlock.2.2.1
  have hsn : x.s ≤ x.n := by rw [hx,hs]; exact hBlock.2.2.2
  have hpN : x.p ≤ x.n^2 := by
    rw [hx]
    exact walshWitnessTrialModulus_le_sq hn hcut hgap hLarge factors hProd hLen hPool
  have hK : k ≤ 4*(Nat.log 2 x.n+1) := by
    have hOuter := (walshUnitLocatorDim_le (index := index) hp (by omega) hsn hpN).2
    have hGood : 0 < good.card := by
      by_contra hg
      have hz : good.card = 0 := by omega
      change 0 < selectorPhysicalBandWidth good at hWidth
      simp only [selectorPhysicalBandWidth,hz,zero_mul,Nat.lt_irrefl] at hWidth
    by_cases hk : 0 < k
    · have hLt := (oracleUnitPackedLayout x index hp).physicalBand_outerBits_lt good hk hGood hWidthFit
      omega
    · omega
  have hSum := walshUnitDenseSweepFuel_le (index := index) (divBits := divBits)
    (V := V) (a := a) (b := b) (c := 4) (e := e) (slot := slot) (by omega) hs' hsn hp good
    hWidth hWidthFit (by simpa only [hx]) (by simpa only [hx]) hK
    overhead (by simpa only [hx])
  refine le_trans ?_ (hVolume x.p factors hProd hLen hPool)
  exact_mod_cast (show (∑ i, (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V)+slot*2^k+overhead i)) ≤
    D*(Nat.log 2 n+1)*(32*n^2*x.p^2) from hSum.trans_eq (by rw [hx]; dsimp [D]; ring))

/-- For the witness's rounded local width, the whole ranked dense sweep fits
the high encoder exponent, with band fit derived from the prime schedule. -/
theorem walshWitnessRankedDenseSweepFuel_saved (cutoff gapBits a b e : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index divBits V : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      Nat.log 2 (V+1) ≤ a*(Nat.log 2 n+1) →
      divBits ≤ b*(Nat.log 2 n+1) →
      ∀ rank overhead : I → ℕ, (∀ i, rank i ≤ V) →
      (∀ i, overhead i ≤ e*(Nat.log 2 n+1)) →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (∑ i, ((walshDenseBandRankedTime (rank i) x.p divBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+overhead i : ℕ) : ℝ)) ≤
        C*(n : ℝ)^rate := by
  obtain ⟨C,hC,hSweep⟩ := walshWitnessDenseSweepFuel_saved cutoff gapBits a b
    (43*a+29*b+310+e) 25 hcut hgap
  refine ⟨C,hC,?_⟩
  filter_upwards [hSweep] with n hSweep
  intro x hp factors index divBits V hx hp' hs hProd hLen hPool M k good bands I hV hBits
    rank overhead hRank hOverhead phase rate
  let extra : I → ℕ := fun i => walshBandMiddlePrepareTime (rank i) x.p divBits+120+overhead i
  have hExtra (i : I) : extra i ≤ (43*a+29*b+310+e)*(Nat.log 2 n+1) := by
    have hRounds := emodRounds_le (M := x.p) (hRank i)
    have hCost : extra i ≤ 43*Nat.log 2 (V+1)+29*divBits+310+overhead i := by
      dsimp [extra]
      unfold walshBandMiddlePrepareTime selectorNatDivmodTime emodTime exactQuotientTime
      omega
    let L := Nat.log 2 n+1
    have hL : 310 ≤ 310*L := by unfold L; omega
    calc
      _ ≤ 43*(a*L)+29*(b*L)+310*L+e*L :=
        hCost.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hBits)) hL) (hOverhead i))
      _ = _ := by ring
  have h := hSweep x hp factors index divBits V hx hp' hs hProd hLen hPool hV hBits extra hExtra
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold walshDenseBandRankedTime extra k M
  omega

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepDecode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private theorem walshSweepDigit_divmod {x r radix : ℕ} (hr : r < radix) :
    (x*radix+r)/radix = x ∧ (x*radix+r)%radix = r := by
  have h : 0 < radix := hr.pos
  constructor
  · rw [Nat.mul_comm x radix, Nat.add_comm, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hr, Nat.zero_add]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

/-- The decoder recovers the scheduling coordinates in the same order as
the flat table. The last component is the mask/normal slice number. -/
theorem walshDenseSweepRank_divmod {blocks bands middleCap slices : ℕ}
    (side : Fin 2) (block : Fin blocks) (band : Fin bands)
    (middle : Fin middleCap) (slice : Fin slices) :
    let j := walshDenseSweepRank blocks bands middleCap slices side.val block.val band.val middle.val slice.val
    j/slices/middleCap/bands/blocks = side.val ∧
    j/slices/middleCap/bands%blocks = block.val ∧
    j/slices/middleCap%bands = band.val ∧
    j/slices%middleCap = middle.val ∧ j%slices = slice.val := by
  dsimp only [walshDenseSweepRank]
  obtain ⟨ha,hb⟩ := walshSweepDigit_divmod (x := ((side.val*blocks+block.val)*bands+band.val)*middleCap+middle.val)
    slice.isLt
  obtain ⟨hc,hd⟩ := walshSweepDigit_divmod (x := (side.val*blocks+block.val)*bands+band.val) middle.isLt
  obtain ⟨he,hf⟩ := walshSweepDigit_divmod (x := side.val*blocks+block.val) band.isLt
  obtain ⟨hg,hh⟩ := walshSweepDigit_divmod (x := side.val) block.isLt
  simp only [ha,hb,hc,hd,he,hf,hg,hh,and_self]

/-- Four shared Euclidean divisions write [side, block, band, middle,
slice] from a flat vector number. Runtime radices come from the caller. -/
def walshDenseSweepDecodeBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 5,v 6,v 7,v 8 +' k 4] 9 ;;
  .call pDiv [v 9,v 2,v 5,v 6,v 7,v 8 +' k 3] 10 ;;
  .call pDiv [v 10,v 3,v 5,v 6,v 7,v 8 +' k 2] 11 ;;
  .call pDiv [v 11,v 4,v 5,v 6,v 7,v 8 +' k 1] 12 ;;
  .store (v 8) (v 12) ;;
  .set 0 (k 0)

def walshDenseSweepDecodeTime (j slices middleCap bands blocks bits : ℕ) : ℕ :=
  selectorNatDivmodTime j slices bits+
  selectorNatDivmodTime (j/slices) middleCap bits+
  selectorNatDivmodTime (j/slices/middleCap) bands bits+
  selectorNatDivmodTime (j/slices/middleCap/bands) blocks bits+130

theorem walshDenseSweepDecode_meets {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot j slices middleCap bands blocks fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshDenseSweepDecodeBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPre : ∀ r ∈ [slices,middleCap,bands,blocks], Emod.Pre lim r V fr)
    (hMax : ∀ r ∈ [slices,middleCap,bands,blocks], (r : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRank : j ≤ V) (hBits : j < 2^bits)
    (hPow : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ fr)
    (hDst : dst+5 ≤ fr) (hSep : Apart powers bits dst 5) :
    Meets lim P entry d [j,slices,middleCap,bands,blocks,fr,powers,bits,dst] μ
      (walshDenseSweepDecodeTime j slices middleCap bands blocks bits) (fun _ out =>
        out dst = ((j/slices/middleCap/bands/blocks : ℕ) : ℤ) ∧
        out (dst+1) = ((j/slices/middleCap/bands%blocks : ℕ) : ℤ) ∧
        out (dst+2) = ((j/slices/middleCap%bands : ℕ) : ℤ) ∧
        out (dst+3) = ((j/slices%middleCap : ℕ) : ℤ) ∧
        out (dst+4) = ((j%slices : ℕ) : ℤ) ∧
        ∀ z < fr, Outside dst 5 z → out z = μ z) := by
  have hS := hPre slices (by simp)
  have hM := hPre middleCap (by simp)
  have hB := hPre bands (by simp)
  have hT := hPre blocks (by simp)
  have hwS := hS.word
  have hwM := hM.word
  have hwB := hB.word
  have hwT := hT.word
  have hspace := hS.space
  have hfree := hS.free
  have hl1 : j/slices ≤ j := Nat.div_le_self ..
  have hl2 : j/slices/middleCap ≤ j := (Nat.div_le_self ..).trans hl1
  have hl3 : j/slices/middleCap/bands ≤ j := (Nat.div_le_self ..).trans hl2
  have hl4 : j/slices/middleCap/bands/blocks ≤ j := (Nat.div_le_self ..).trans hl3
  have hj1 : ((j/slices : ℕ) : ℤ) ≤ lim.word := by exact (by exact_mod_cast hl1 : _ ≤ (j : ℤ)).trans (by omega)
  have hj2 : ((j/slices/middleCap : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hl2 : _ ≤ (j : ℤ)).trans (by omega)
  have hj3 : ((j/slices/middleCap/bands : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hl3 : _ ≤ (j : ℤ)).trans (by omega)
  have hj4 : ((j/slices/middleCap/bands/blocks : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hl4 : _ ≤ (j : ℤ)).trans (by omega)
  have transport (before out : ℕ → ℤ) (a : ℕ) (ha : a < 5)
      (hTable : Seg before powers (powList 2 bits))
      (hKeep : ∀ z < fr, z ≠ dst+a → out z = before z) : Seg out powers (powList 2 bits) := by
    refine hTable.congr ?_
    intro z hz
    rw [length_powList] at hz
    apply hKeep _ (by omega)
    unfold Apart at hSep
    omega
  apply Meets.of_body he
  unfold walshDenseSweepDecodeBody walshDenseSweepDecodeTime
  have hCallS := selectorNatDivmod_meets (d := d+1) (μ := μ) hDiv hm hq (by omega) hS hRank
    (hl1.trans_lt hBits) (hMax slices (by simp)) hPow hPowEnd (by omega : dst+4 < fr)
  light_call hCallS with qS memS hPost
  obtain ⟨rfl,hSlice,hKeepS⟩ := hPost
  have hCallM := selectorNatDivmod_meets (d := d+1) (μ := memS) hDiv hm hq (by omega) hM
    (hl1.trans hRank) (hl2.trans_lt hBits) (hMax middleCap (by simp))
    (transport μ memS 4 (by decide) hPow hKeepS) hPowEnd (by omega : dst+3 < fr)
  light_call hCallM with qM memM hPost
  obtain ⟨rfl,hMiddle,hKeepM⟩ := hPost
  have hCallB := selectorNatDivmod_meets (d := d+1) (μ := memM) hDiv hm hq (by omega) hB
    (hl2.trans hRank) (hl3.trans_lt hBits) (hMax bands (by simp))
    (transport memS memM 3 (by decide) (transport μ memS 4 (by decide) hPow hKeepS) hKeepM)
    hPowEnd (by omega : dst+2 < fr)
  light_call hCallB with qB memB hPost
  obtain ⟨rfl,hBand,hKeepB⟩ := hPost
  have hCallT := selectorNatDivmod_meets (d := d+1) (μ := memB) hDiv hm hq (by omega) hT
    (hl3.trans hRank) (hl4.trans_lt hBits) (hMax blocks (by simp))
    (transport memM memB 2 (by decide)
      (transport memS memM 3 (by decide) (transport μ memS 4 (by decide) hPow hKeepS) hKeepM) hKeepB)
    hPowEnd (by omega : dst+1 < fr)
  light_call hCallT with qT out hPost
  obtain ⟨rfl,hBlock,hKeepT⟩ := hPost
  light_store dst ((j/slices/middleCap/bands/blocks : ℕ) : ℤ)
  light_set (0 : ℤ)
  let result := Function.update out dst ((j/slices/middleCap/bands/blocks : ℕ) : ℤ)
  change result dst = _ ∧ result (dst+1) = _ ∧ result (dst+2) = _ ∧ result (dst+3) = _ ∧
    result (dst+4) = _ ∧ _
  have hResult (a : ℕ) (ha : 0 < a) : result (dst+a) = out (dst+a) :=
    Function.update_of_ne (by omega) ..
  refine ⟨Function.update_self ..,?_,?_,?_,?_,?_⟩
  · rw [hResult _ (by decide),hBlock]
  · rw [hResult _ (by decide),hKeepT _ (by omega) (by omega),hBand]
  · rw [hResult _ (by decide),hKeepT _ (by omega) (by omega),
      hKeepB _ (by omega) (by omega),hMiddle]
  · rw [hResult _ (by decide),hKeepT _ (by omega) (by omega),
      hKeepB _ (by omega) (by omega),hKeepM _ (by omega) (by omega),hSlice]
  · intro z hz hout
    change result z = μ z
    unfold Outside at hout
    rw [show result z = out z from Function.update_of_ne (by omega) ..,
      hKeepT _ hz (by omega),hKeepB _ hz (by omega),hKeepM _ hz (by omega),hKeepS _ hz (by omega)]

end APSPResearch

end

/-! ### merged from `OracleWalshNativeDenseSweepBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- The driver can use the same ranked encoder fuel for every middle rank. -/
theorem walshDenseBandRankedTime_mono_rank {rank bound p bits count denseTime : ℕ}
    (h : rank ≤ bound) :
    walshDenseBandRankedTime rank p bits count denseTime ≤
      walshDenseBandRankedTime bound p bits count denseTime := by
  have hRound : emodRounds rank p ≤ emodRounds bound p := by
    unfold emodRounds
    rw [Nat.size_le]
    exact (Nat.div_le_div_right h).trans_lt (Nat.lt_size_self _)
  unfold walshDenseBandRankedTime walshBandMiddlePrepareTime selectorNatDivmodTime emodTime
  omega

/-- All four mixed-radix quotients are bounded by the input rank. -/
theorem walshDenseSweepDecodeTime_le {j slices middleCap bands blocks bits V : ℕ}
    (hRank : j ≤ V) :
    walshDenseSweepDecodeTime j slices middleCap bands blocks bits ≤
      172*Nat.log 2 (V+1)+116*bits+610 := by
  have h1 := emodRounds_le (M := slices) hRank
  have hj2 := (Nat.div_le_self j slices).trans hRank
  have h2 := emodRounds_le (M := middleCap) hj2
  have hj3 := (Nat.div_le_self (j/slices) middleCap).trans hj2
  have h3 := emodRounds_le (M := bands) hj3
  have hj4 := (Nat.div_le_self (j/slices/middleCap) bands).trans hj3
  have h4 := emodRounds_le (M := blocks) hj4
  unfold walshDenseSweepDecodeTime selectorNatDivmodTime emodTime exactQuotientTime
  omega

/-- A constant-budget native launch after decoding costs logarithmic fuel. -/
theorem walshDenseSweepAdapterFuel_le {n j slices middleCap bands blocks bits V a b launch : ℕ}
    (hRank : j ≤ V)
    (hV : Nat.log 2 (V+1) ≤ a*(Nat.log 2 n+1))
    (hBits : bits ≤ b*(Nat.log 2 n+1)) :
    walshDenseSweepDecodeTime j slices middleCap bands blocks bits+launch ≤
      (172*a+116*b+610+launch)*(Nat.log 2 n+1) := by
  let L := Nat.log 2 n+1
  calc
    _ ≤ 172*Nat.log 2 (V+1)+116*bits+610+launch :=
      Nat.add_le_add_right (walshDenseSweepDecodeTime_le hRank) _
    _ ≤ 172*(a*L)+116*(b*L)+(610+launch)*L := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hBits))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (610+launch) (show 1 ≤ L by dsimp [L]; omega))
    _ = _ := by change _ = _*L; ring

theorem walshPhysicalSweepVector_card_pos {M k n s N : ℕ}
    (good : Finset (WalshBandBlock M k)) (hn : 0 < n) (hs : 0 < s) (hN : 0 < N)
    (hWidth : 0 < selectorPhysicalBandWidth good) :
    0 < Fintype.card (WalshPhysicalSweepVector good (walshNativeBlockCount n s)
      (selectorPhysicalBandCount N (selectorPhysicalBandWidth good))) := by
  have hBlocks := (walshNativeBlockCount_live (n := n) hs).2
  have hBlock : 0 < walshNativeBlockCount n s := by
    by_contra h
    have hz : walshNativeBlockCount n s = 0 := by omega
    simp only [hz,zero_mul] at hBlocks
    omega
  have hBands := (selectorPhysicalBandCount_pad (N := N) hWidth).1
  have hBand : 0 < selectorPhysicalBandCount N (selectorPhysicalBandWidth good) := by
    by_contra h
    have hz : selectorPhysicalBandCount N (selectorPhysicalBandWidth good) = 0 := by omega
    simp only [hz,zero_mul] at hBands
    omega
  rw [← Nat.mul_pos_iff_of_pos_right (show 0 < (2 : ℕ)^k by positivity)]
  rw [walshPhysicalSweepVolume_eq]
  positivity

/-- The whole coefficient table fits a fixed polynomial number of words
across the prime schedule. -/
theorem walshUnitDenseSweepTableSlots_le {x : OracleInst} {index k : ℕ}
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p) :
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    Fintype.card (WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands)*2^k ≤ x.n^11 := by
  intro bands
  let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
  have hVolume : Fintype.card I*2^k ≤ 32*x.n^2*x.p^2 :=
    walshUnitPhysicalSweepVolume_le (by omega) hs hsn hp good hWidth hFit
  have h32 : 32 ≤ x.n^5 := Nat.pow_le_pow_left hn 5
  calc
    Fintype.card I*2^k ≤ 32*x.n^2*x.p^2 := hVolume
    _ ≤ x.n^5*x.n^2*(x.n^2)^2 := by gcongr
    _ = _ := by ring

/-- The flat vector ranks fit a fixed polynomial word bound across the whole
prime schedule once the modulus is at most n squared. -/
theorem walshUnitDenseSweepVectorCount_le {x : OracleInst} {index k : ℕ}
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hWidth : 0 < selectorPhysicalBandWidth good)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p) :
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    Fintype.card (WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands) ≤ x.n^11 := by
  intro bands
  exact (Nat.le_mul_of_pos_right _ (show 0 < (2 : ℕ)^k by positivity)).trans
    (walshUnitDenseSweepTableSlots_le hn hs hsn hp hpN good hWidth hFit)

/-- The flat decoder can use a separate quotient table with eleven times
the input-size bit length. -/
theorem walshDenseSweepFlatBits {n j : ℕ} (hj : j ≤ n^11) :
    j < 2^(11*(Nat.log 2 n+1)) ∧
      Nat.log 2 (j+1) ≤ 11*(Nat.log 2 n+1) := by
  let L := Nat.log 2 n+1
  have hN : n < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have hUpper : n^11 < 2^(11*L) := by
    rw [Nat.mul_comm 11 L, pow_mul]
    exact Nat.pow_lt_pow_left hN (by decide)
  refine ⟨hj.trans_lt hUpper,?_⟩
  have hj' : j+1 < 2^(11*L+1) := by
    rw [pow_succ]
    omega
  have hLog := Nat.log_lt_of_lt_pow (show j+1 ≠ 0 by omega) hj'
  omega

theorem walshDenseSweepAdapterFuel_flat_le {n j slices middleCap bands blocks bits launch : ℕ}
    (hj : j ≤ n^11) (hBits : bits ≤ 11*(Nat.log 2 n+1)) :
    walshDenseSweepDecodeTime j slices middleCap bands blocks bits+launch ≤
      (3778+launch)*(Nat.log 2 n+1) :=
  walshDenseSweepAdapterFuel_le (V := j) (a := 11) (b := 11) le_rfl
    (walshDenseSweepFlatBits hj).2 hBits

/-- For the witness's rounded local width, the fixed-count native sweep fits
the high encoder exponent, with band fit derived from the prime schedule. -/
theorem walshWitnessNativeDenseSweepFuel_saved (cutoff gapBits a b e : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index divBits V adapterTime : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      Nat.log 2 (V+1) ≤ a*(Nat.log 2 n+1) →
      divBits ≤ b*(Nat.log 2 n+1) →
      adapterTime ≤ e*(Nat.log 2 n+1) →
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime) : ℝ) ≤
        C*(n : ℝ)^rate := by
  obtain ⟨C,hC,hBound⟩ := walshWitnessRankedDenseSweepFuel_saved cutoff gapBits a b (e+65) hcut hgap
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro x hp factors index divBits V adapterTime hx hp' hs hProd hLen hPool M k good bands I hV hBits
    hAdapter phase rate
  have hBlock := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hCount : 0 < Fintype.card I :=
    walshPhysicalSweepVector_card_pos good (by omega) (by rw [hs]; omega)
      (Nat.mul_pos (by omega) (oracleUnitSide_bounds hp).1)
      (selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k))
  let extra := adapterTime+65
  have hExtra : extra ≤ (e+65)*(Nat.log 2 n+1) := by
    dsimp [extra]
    rw [Nat.add_mul]
    omega
  have h := hBound x hp factors index divBits V hx hp' hs hProd hLen hPool hV hBits
    (fun _ : I => V) (fun _ => extra) (fun _ => le_rfl) (fun _ => hExtra)
  let tick := walshDenseBandRankedTime V x.p divBits (2^k)
    (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))
  change (∑ _i : I, ((tick+extra : ℕ) : ℝ)) ≤ C*(n : ℝ)^rate at h
  refine le_trans ?_ h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
  exact_mod_cast (show walshDenseSweepTime (Fintype.card I) (tick+adapterTime) ≤
      Fintype.card I*(tick+extra) by
    have hEnd : 25 ≤ Fintype.card I*25 := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right 25 (Nat.succ_le_of_lt hCount)
    unfold walshDenseSweepTime extra
    calc
      _ ≤ Fintype.card I*(tick+adapterTime+40)+Fintype.card I*25 :=
        Nat.add_le_add_left hEnd _
      _ = _ := by ring)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseMagnitude` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Uniform bound for every rank and signed indicator argument in one trial.
It is intentionally independent of the selected band, slice and middle. -/
def walshDenseUnitMagnitude (n p : ℕ) : ℕ := 16*(n+1)*p

def walshDenseUnitDivBits (n : ℕ) : ℕ := Nat.log 2 n+1

theorem walshDenseUnitDivBits_pow {n : ℕ} (hn : 0 < n) :
    n < 2^walshDenseUnitDivBits n ∧ 2^walshDenseUnitDivBits n ≤ 2*n := by
  unfold walshDenseUnitDivBits
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- Across every actual band and normal slice, the whole local vector ends
by the padded axis endpoint. -/
theorem walshDenseBandFirst_end {M k N : ℕ} (good : Finset (WalshBandBlock M k))
    (band : Fin (selectorPhysicalBandCount N (selectorPhysicalBandWidth good)))
    (Q : ↥good) (normal : Fin k → Bool) :
    let first := band.val*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    first+2^k ≤ selectorPhysicalBandCount N (selectorPhysicalBandWidth good) *
      selectorPhysicalBandWidth good := by
  intro first
  let width := selectorPhysicalBandWidth good
  let g := selectorPhysicalGoodRank good Q
  let a := walshWordIndex k normal
  have ha : (a.val+1)*2^k ≤ 4^k := by
    rw [show (4 : ℕ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
    exact Nat.mul_le_mul_right _ a.isLt
  have hg : (g.val+1)*4^k ≤ width := Nat.mul_le_mul_right _ g.isLt
  have hb : (band.val+1)*width ≤ selectorPhysicalBandCount N width*width :=
    Nat.mul_le_mul_right _ band.isLt
  rw [Nat.add_mul,Nat.one_mul] at ha hg hb
  change band.val*width+g.val*4^k+a.val*2^k+2^k ≤ selectorPhysicalBandCount N width*width
  omega

/-- Cache entries are nonnegative residues. The left shift has magnitude
at most the side and the right shift at most its square, below 4p. -/
theorem walshDenseUnit_signedArgument {p : ℕ} (hp : 0 < p)
    (right : Bool) (r : ℤ) (digit : ℕ)
    (hr : 0 ≤ r) (hrp : r < p) (hd : digit < oracleUnitSide p) :
    let shift : ℤ := if right then -(oracleUnitSide p : ℤ) else 1
    |r+shift*(digit : ℤ)| ≤ 5*(p : ℤ) := by
  intro shift
  obtain ⟨hs,hsp,_,hsq⟩ := oracleUnitSide_bounds hp
  have hSide : (oracleUnitSide p : ℤ) ≤ p := by exact_mod_cast hsp
  have hD : (digit : ℤ) ≤ oracleUnitSide p := by exact_mod_cast hd.le
  have hSq : (oracleUnitSide p : ℤ)*(oracleUnitSide p : ℤ) < 4*(p : ℤ) := by exact_mod_cast hsq
  have hProd := mul_le_mul_of_nonneg_left hD (show 0 ≤ (oracleUnitSide p : ℤ) by positivity)
  have hProd0 : 0 ≤ (oracleUnitSide p : ℤ)*(digit : ℤ) := by positivity
  rw [abs_le]
  cases right <;> simp [shift,neg_mul] <;> omega

/-- One headroom bound is enough for both remainder routines, both scaled
quotients, and the maximal signed indicator shift. -/
theorem walshDenseUnit_wordGuards {lim : Limits} {n p fr : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (walshDenseUnitMagnitude n p+1)+2) ≤ lim.space)
    (hWord : (8*(walshDenseUnitMagnitude n p : ℕ) : ℤ) ≤ lim.word) :
    let V := walshDenseUnitMagnitude n p
    let bits := walshDenseUnitDivBits n
    let side := oracleUnitSide p
    Emod.Pre lim side V fr ∧ Emod.Pre lim p V fr ∧
      n ≤ 2^bits ∧ (side : ℤ)*(2 : ℤ)^bits ≤ lim.word ∧
      (p : ℤ)*(2 : ℤ)^bits ≤ lim.word ∧
      (∀ right : Bool, |(if right then -(side : ℤ) else 1)| *(side : ℤ) ≤ lim.word) := by
  intro V bits side
  obtain ⟨hs,hsp,_,hsq⟩ := oracleUnitSide_bounds hp
  change 0 < side at hs
  change side ≤ p at hsp
  change side*side < 4*p at hsq
  have hV : 16*p ≤ V := by
    dsimp [V,walshDenseUnitMagnitude]
    nlinarith
  have hP : (4*(V : ℤ)+4*(p : ℤ)+16) ≤ lim.word := by
    have hb : (16 : ℤ)*(p : ℤ) ≤ V := by exact_mod_cast hV
    have hw : (8 : ℤ)*(V : ℤ) ≤ lim.word := by exact_mod_cast hWord
    omega
  have hS : (4*(V : ℤ)+4*(side : ℤ)+16) ≤ lim.word := by omega
  obtain ⟨hBits,hBitsUpper⟩ := walshDenseUnitDivBits_pow hn
  have hScale : p*2^bits ≤ V := by
    have hh : p*2^bits ≤ p*(2*n) := Nat.mul_le_mul_left _ hBitsUpper
    unfold V walshDenseUnitMagnitude at *
    nlinarith
  have hWordV : (V : ℤ) ≤ lim.word := by
    have hW : ((8*V : ℕ) : ℤ) ≤ lim.word := hWord
    exact (Nat.cast_le.mpr (show V ≤ 8*V by omega)).trans hW
  have hScaleP : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    exact (by exact_mod_cast hScale : (p : ℤ)*(2 : ℤ)^bits ≤ (V : ℤ)).trans hWordV
  have hScaleS : (side : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hsp) (by positivity)).trans hScaleP
  refine ⟨⟨hs,hSpace,hS,hFree⟩,⟨hp,hSpace,hP,hFree⟩,hBits.le,hScaleS,hScaleP,?_⟩
  intro right
  have hsZ : (side : ℤ) ≤ p := by exact_mod_cast hsp
  have hsqZ : (side : ℤ)*(side : ℤ) < 4*(p : ℤ) := by exact_mod_cast hsq
  cases right <;> simp <;> omega

/-- The actual packed layout supplies the middle and outer rank ranges,
including truncated final blocks and final-band padding. -/
theorem walshDenseUnit_rankBounds {x : OracleInst} {index k : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (band : Fin (selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)))
    (Q : ↥good) (normal : Fin k → Bool)
    (middle : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits) :
    let V := walshDenseUnitMagnitude x.n x.p
    let bits := walshDenseUnitDivBits x.n
    let first := band.val*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    (walshMiddleLayout _ middle).val ≤ V ∧ first+2^k ≤ V ∧
      walshMiddleBlockVertices x index ≤ 2^bits := by
  intro V bits first
  let layout := oracleUnitPackedLayout x index hp
  let side := oracleUnitSide x.p
  have hVol := (oracleUnitPackedLayout_volume (index := index) hn hs hp).2
  have hRank := (walshMiddleLayout layout.middleBits middle).isLt
  have hsP := Nat.mul_le_mul_right x.p (Nat.mul_le_mul_left 4 hsn)
  have hWidth : 0 < selectorPhysicalBandWidth good := by
    have hQ := Q.property
    have hCard : 0 < good.card := Finset.card_pos.mpr ⟨_,hQ⟩
    unfold selectorPhysicalBandWidth
    positivity
  have hEnd := walshDenseBandFirst_end good band Q normal
  have hPad := (selectorPhysicalBandCount_pad (N := x.n*side) hWidth).2
  have hS := (oracleUnitSide_bounds hp).2.1
  have hSu := Nat.mul_le_mul_left (2*x.n) hS
  have hb : walshMiddleBlockVertices x index ≤ x.n := (min_le_left _ _).trans hsn
  refine ⟨?_,?_,hb.trans (walshDenseUnitDivBits_pow hn).1.le⟩
  · change 2^layout.middleBits*2^layout.middleBits < 4*x.s*x.p at hVol
    unfold V walshDenseUnitMagnitude
    nlinarith
  · change first+2^k ≤ _ at hEnd
    change selectorPhysicalBandCount _ _ * selectorPhysicalBandWidth good <
      x.n*side+selectorPhysicalBandWidth good at hPad
    change selectorPhysicalBandWidth good ≤ x.n*side at hFit
    change side ≤ x.p at hS
    unfold V walshDenseUnitMagnitude
    nlinarith

/-- The cached BC and negated AC values satisfy the concrete indicator
bound uniformly in the original integer entries. -/
theorem walshDenseUnit_cachedValue {x : OracleInst} {index cache : ℕ} (hp : 0 < x.p)
    (original μ : ℕ → ℤ) (right : Bool) (vertex row rank : ℕ)
    (hVertex : vertex < x.n) (hRow : row < x.n)
    (hCache : ∀ j < x.n*x.n, μ (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let side := (oracleUnitPackedLayout x index hp).side
    let shift : ℤ := if right then -(side : ℤ) else 1
    |μ (cache+x.n*row+vertex)+shift*((rank%side : ℕ) : ℤ)| ≤
      (walshDenseUnitMagnitude x.n x.p : ℤ) := by
  intro side shift
  have hCell : x.n*row+vertex < x.n*x.n := calc
    _ < x.n*row+x.n := Nat.add_lt_add_left hVertex _
    _ = x.n*(row+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hRow
  let r := μ (cache+(x.n*row+vertex))
  have hR : 0 ≤ r := by
    unfold r
    rw [hCache _ hCell]
    exact Int.emod_nonneg _ (by exact_mod_cast (show x.p ≠ 0 by omega))
  have hRp : r < x.p := by
    unfold r
    rw [hCache _ hCell]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hDigit : rank%side < oracleUnitSide x.p := Nat.mod_lt _ (oracleUnitSide_bounds hp).1
  have h := walshDenseUnit_signedArgument hp right r (rank%side) hR hRp hDigit
  have hV : (5 : ℤ)*(x.p : ℤ) ≤ walshDenseUnitMagnitude x.n x.p := by
    unfold walshDenseUnitMagnitude
    push_cast
    nlinarith [show (0 : ℤ) ≤ (x.n : ℤ)*(x.p : ℤ) by positivity]
  simpa only [r,← Nat.add_assoc,shift,side,oracleUnitPackedLayout] using h.trans hV

/-- With trial moduli bounded by n squared, both explicit parameters fit
the logarithmic charges in the dense sweep theorem. -/
theorem walshDenseUnitMagnitude_log {n p : ℕ} (hn : 0 < n) (hpn : p ≤ n^2) :
    Nat.log 2 (walshDenseUnitMagnitude n p+1) ≤ 9*(Nat.log 2 n+1) ∧
      walshDenseUnitDivBits n = Nat.log 2 n+1 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hPow : n^3 < 2^(3*L) := by
    rw [Nat.mul_comm 3 L,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide)
  have hV : walshDenseUnitMagnitude n p+1 ≤ 33*n^3 := by
    unfold walshDenseUnitMagnitude
    have hh : 16*(n+1)*p ≤ 16*(n+1)*n^2 := Nat.mul_le_mul_left _ hpn
    nlinarith [show n^2 ≤ n^3 by rw [show n^3 = n^2*n from pow_succ n 2]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^2) hn,
      show 1 ≤ n^3 from Nat.succ_le_of_lt (by positivity)]
  have hUpper : walshDenseUnitMagnitude n p+1 < 2^(9*L) := calc
    _ ≤ 33*n^3 := hV
    _ < 64*2^(3*L) := by omega
    _ = 2^(6+3*L) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,rfl⟩
  have hLower := Nat.pow_log_le_self 2 (show walshDenseUnitMagnitude n p+1 ≠ 0 by omega)
  by_contra hh
  have hCompare := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide)
    (show 9*L ≤ Nat.log 2 (walshDenseUnitMagnitude n p+1) by omega)
  omega

/-- The flat schedule decoder uses a separate polynomial value bound.
Any radix bounded by V has all its binary quotient probes in a word of
magnitude at least 16(V+1)^2. This also supplies the remainder scratch guard. -/
theorem walshDenseFlatDecoder_wordGuards {lim : Limits} {V divisor fr : ℕ}
    (hDivisor : 0 < divisor) (hRadix : divisor ≤ V)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hWord : ((16*(V+1)^2 : ℕ) : ℤ) ≤ lim.word) :
    let bits := walshDenseUnitDivBits V
    V < 2^bits ∧ Emod.Pre lim divisor V fr ∧
      (divisor : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
  intro bits
  have hV : 0 < V := hDivisor.trans_le hRadix
  obtain ⟨hLo,hHi⟩ := walshDenseUnitDivBits_pow hV
  have hPreN : 4*V+4*divisor+16 ≤ 16*(V+1)^2 := by nlinarith
  have hScaledN : divisor*2^bits ≤ 16*(V+1)^2 := by
    have hMul := Nat.mul_le_mul hRadix hHi
    nlinarith
  have hPre : (4*(V : ℤ)+4*(divisor : ℤ)+16) ≤ lim.word :=
    (by exact_mod_cast hPreN : _ ≤ ((16*(V+1)^2 : ℕ) : ℤ)).trans hWord
  have hScaled : (divisor : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
    (by exact_mod_cast hScaledN : _ ≤ ((16*(V+1)^2 : ℕ) : ℤ)).trans hWord
  exact ⟨hLo,⟨hDivisor,hSpace,hPre,hFree⟩,hScaled⟩

theorem walshDenseFlatDecoder_log {n : ℕ} (hn : 0 < n) :
    let V := n^11
    walshDenseUnitDivBits V ≤ 11*(Nat.log 2 n+1) ∧
      Nat.log 2 (V+1)+2 ≤ 14*(Nat.log 2 n+1) := by
  intro V
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hV : V < 2^(11*L) := by
    dsimp [V]
    rw [Nat.mul_comm 11 L,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide)
  have hLog (z b : ℕ) (hz : z ≠ 0) (hb : z < 2^b) : Nat.log 2 z < b := by
    by_contra h
    have he := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide)
      (show b ≤ Nat.log 2 z by omega)
    have hx := Nat.pow_log_le_self 2 hz
    omega
  have hA := hLog V _ (Nat.ne_of_gt (by dsimp [V]; positivity)) hV
  have hV' : V+1 < 2^(11*L+1) := by
    rw [pow_succ]
    have hPos : 0 < (2 : ℕ)^(11*L) := by positivity
    omega
  have hB := hLog (V+1) _ (by omega) hV'
  unfold walshDenseUnitDivBits
  omega

end APSPResearch

end

/-! ### merged from `OracleWalshConcreteDenseSweepBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter APSP.PriceCertificate

/-- The concrete word bounds and quotient tables satisfy the native sweep
fuel calculation for every witness prime phase above modulus one. -/
theorem walshWitnessConcreteDenseSweepFuel_saved (cutoff gapBits launch : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ) (index : ℕ),
      x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let I := WalshPhysicalSweepVector good (walshNativeBlockCount x.n x.s) bands
      let V := walshDenseUnitMagnitude n x.p
      let divBits := walshDenseUnitDivBits n
      let adapterTime := (3778+launch)*(Nat.log 2 n+1)
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshDenseSweepTime (Fintype.card I)
        (walshDenseBandRankedTime V x.p divBits (2^k)
          (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+adapterTime) : ℝ) ≤
        C*(n : ℝ)^rate := by
  obtain ⟨C,hC,hBound⟩ := walshWitnessNativeDenseSweepFuel_saved cutoff gapBits 9 1
    (3778+launch) hcut hgap
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,hLarge,eventually_ge_atTop (1 : ℕ)] with n hBound hLarge hn
  intro x hp factors index hx hp' hs hProd hLen hPool M k good bands I V divBits adapterTime
  have hpN : x.p ≤ n^2 :=
    walshWitnessTrialModulus_le_sq hn hcut hgap hLarge factors hProd hLen hPool
  obtain ⟨hV,hBits⟩ := walshDenseUnitMagnitude_log (by omega : 0 < n) hpN
  exact hBound x hp factors index divBits V adapterTime hx hp' hs hProd hLen hPool hV
    (by simpa only [divBits,hBits,one_mul,le_refl]) le_rfl

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the band and combined mask/normal ranks to the native first
coefficient rank and forward all other arguments to the ranked encoder. -/
def walshDenseSweepLaunchBody (pRanked : ℕ) : Stmt :=
  .set 19 (v 0 *' v 18 +' v 17 *' v 11) ;;
  .call pRanked ([19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20].map v) 0

theorem walshDenseSweepLaunch_meets {lim : Limits} {P : Program}
    {entry pRanked d band side n cache p fr powers bits tmp arena width k walshPowers
      middle start vertices slice bandWidth dst : ℕ}
    {shift : ℤ} {μ : ℕ → ℤ} {budget : ℕ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshDenseSweepLaunchBody pRanked))
    (hDepth : d+1 < lim.depth)
    (hFirst : ((band*bandWidth+slice*width : ℕ) : ℤ) ≤ lim.word)
    (_hArgs : ∀ a ∈ ([band,side,n,cache,p,shift,fr,powers,bits,tmp,arena,width,k,
      walshPowers,middle,start,vertices,slice,bandWidth,0,dst] : List ℤ), |a| ≤ lim.word)
    (hRanked : Meets lim P pRanked (d+1)
      [((band*bandWidth+slice*width : ℕ) : ℤ),side,n,cache,p,shift,fr,powers,bits,tmp,
        arena,width,k,walshPowers,middle,start,vertices,dst] μ budget post) :
    Meets lim P entry d
      [band,side,n,cache,p,shift,fr,powers,bits,tmp,arena,width,k,walshPowers,middle,
        start,vertices,slice,bandWidth,0,dst] μ (budget+45) post := by
  have hBandNonneg : 0 ≤ (band : ℤ)*bandWidth := by positivity
  have hSliceNonneg : 0 ≤ (slice : ℤ)*width := by positivity
  have hTotal : (band : ℤ)*bandWidth+(slice : ℤ)*width ≤ lim.word := by
    exact_mod_cast hFirst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at _hArgs
  apply Meets.of_body he
  unfold walshDenseSweepLaunchBody
  light_set ((band*bandWidth+slice*width : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  exact Ends.callTo hRanked (fun _ _ hp => hp)
    (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)

theorem walshDenseSweepLaunch_first {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Q : ↥good)
    (band : ℕ) (normal : Fin k → Bool) :
    band*selectorPhysicalBandWidth good +
        ((selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val)*2^k =
      band*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
        (walshWordIndex k normal).val*2^k := by
  have hp : (2 : ℕ)^k * 2^k = 4^k := by rw [← mul_pow]; rfl
  rw [Nat.add_mul, Nat.mul_assoc, hp, Nat.add_assoc, ← Nat.add_assoc]

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Context words are the fixed rank geometry, scratch locations and encoder
geometry, followed by pointers to side pairs (cache,shift) and block pairs
(start,vertices). The decoder and encoder descriptor regions are separate. -/
def walshDenseSweepJobBody (pDecode pLaunch : ℕ) : Stmt :=
  let ctx (i : ℕ) := M (v 0 +' k i)
  .call pDecode [v 1,ctx 0,ctx 1,ctx 2,ctx 3,ctx 4,ctx 5,ctx 6,ctx 7] 3 ;;
  .set 4 (ctx 7) ;;
  .set 5 (ctx 16 +' k 2 *' M (v 4)) ;;
  .set 6 (ctx 17 +' k 2 *' M (v 4 +' k 1)) ;;
  .call pLaunch [M (v 4 +' k 2),ctx 8,ctx 9,M (v 5),ctx 10,M (v 5 +' k 1),
    ctx 4,ctx 11,ctx 12,ctx 13,v 2,ctx 14,ctx 15,ctx 18,M (v 4 +' k 3),
    M (v 6),M (v 6 +' k 1),M (v 4 +' k 4),ctx 19,k 0,ctx 20] 0

private theorem walshSweepContextRead_safe {lim : Limits} {context i : ℕ}
    {loc mem : ℕ → ℤ} (hLoc : loc 0 = context)
    (hi : context+i < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    (M (v 0 +' Light.k i)).Safe lim ⟨loc,mem⟩ := by
  simp [hLoc,Limits.Addr,abs_le]
  omega

private theorem walshSweepContextFrame {μ mid : ℕ → ℤ} {fr dst ptr len i : ℕ}
    (hKeep : ∀ z < fr, Outside dst 5 z → mid z = μ z)
    (hEnd : ptr+len ≤ fr) (hSep : Apart ptr len dst 5) (hi : i < len) :
    mid (ptr+i) = μ (ptr+i) := by
  apply hKeep _ (by omega)
  unfold Outside Apart at *
  omega

set_option maxHeartbeats 2500000 in
theorem walshDenseSweepJob_meets {lim : Limits} {P : Program}
    {d entry pDecode pLaunch pDiv pMod pQuot context j arena slices middleCap bands blocks
      fr powers bits decodeDst digitSide n p encPowers encBits tmp width k walshPowers
      bandWidth encDst sideTable blockTable V budget : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hPre : ∀ r ∈ [slices,middleCap,bands,blocks], Emod.Pre lim r V fr)
    (hMax : ∀ r ∈ [slices,middleCap,bands,blocks], (r : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRank : j ≤ V) (hBits : j < 2^bits)
    (hPow : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ fr)
    (hDst : decodeDst+5 ≤ fr) (hSep : Apart powers bits decodeDst 5)
    (hContext : ∀ i < 21, μ (context+i) = ([slices,middleCap,bands,blocks,fr,powers,bits,decodeDst,
      digitSide,n,p,encPowers,encBits,tmp,width,k,sideTable,blockTable,walshPowers,bandWidth,encDst] : List ℤ)[i]!)
    (hContextEnd : context+21 ≤ fr) (hContextSep : Apart context 21 decodeDst 5)
    (hSideEnd : sideTable+2*(j/slices/middleCap/bands/blocks)+2 ≤ fr)
    (hBlockEnd : blockTable+2*(j/slices/middleCap/bands%blocks)+2 ≤ fr)
    (hSideSep : Apart (sideTable+2*(j/slices/middleCap/bands/blocks)) 2 decodeDst 5)
    (hBlockSep : Apart (blockTable+2*(j/slices/middleCap/bands%blocks)) 2 decodeDst 5)
    
    (hLaunch : ∀ mid : ℕ → ℤ, (∀ z < fr, Outside decodeDst 5 z → mid z = μ z) →
      Meets lim P pLaunch (d+1)
        [(j/slices/middleCap%bands : ℕ),digitSide,n,
          μ (sideTable+2*(j/slices/middleCap/bands/blocks)),p,
          μ (sideTable+2*(j/slices/middleCap/bands/blocks)+1),fr,encPowers,encBits,tmp,
          arena,width,k,walshPowers,(j/slices%middleCap : ℕ),
          μ (blockTable+2*(j/slices/middleCap/bands%blocks)),
          μ (blockTable+2*(j/slices/middleCap/bands%blocks)+1),(j%slices : ℕ),bandWidth,0,encDst]
        mid budget post) :
    Meets lim P entry d [context,j,arena] μ
      (walshDenseSweepDecodeTime j slices middleCap bands blocks bits+budget+350) post := by
  let sideAt := sideTable+2*(j/slices/middleCap/bands/blocks)
  let blockAt := blockTable+2*(j/slices/middleCap/bands%blocks)
  have hP := hPre slices (by simp)
  have hSpace := hP.space
  have hFree := hP.free
  have hWordLimit := hP.word
  have hFrSpace : fr ≤ lim.space := by omega
  have hCtxFits (i : ℕ) (hi : i < 21) : context+i < lim.space :=
    (Nat.add_lt_add_left hi context).trans_le (hContextEnd.trans hFrSpace)
  have hDecodeRun := walshDenseSweepDecode_meets (j := j) (d := d+1) hDecode hDiv hm hq
    (by omega) hPre hMax hRank hBits hPow hPowEnd hDst hSep
  have hRead (i : ℕ) (hi : i < 21) : ((context : ℤ)+i).toNat = context+i := by omega
  have c0 : μ (context+0) = (slices : ℤ) := hContext 0 (by decide)
  have ca0 : ((context : ℤ)+0).toNat = context+0 := hRead 0 (by decide)
  have c1 : μ (context+1) = (middleCap : ℤ) := hContext 1 (by decide)
  have ca1 : ((context : ℤ)+1).toNat = context+1 := hRead 1 (by decide)
  have c2 : μ (context+2) = (bands : ℤ) := hContext 2 (by decide)
  have ca2 : ((context : ℤ)+2).toNat = context+2 := hRead 2 (by decide)
  have c3 : μ (context+3) = (blocks : ℤ) := hContext 3 (by decide)
  have ca3 : ((context : ℤ)+3).toNat = context+3 := hRead 3 (by decide)
  have c4 : μ (context+4) = (fr : ℤ) := hContext 4 (by decide)
  have ca4 : ((context : ℤ)+4).toNat = context+4 := hRead 4 (by decide)
  have c5 : μ (context+5) = (powers : ℤ) := hContext 5 (by decide)
  have ca5 : ((context : ℤ)+5).toNat = context+5 := hRead 5 (by decide)
  have c6 : μ (context+6) = (bits : ℤ) := hContext 6 (by decide)
  have ca6 : ((context : ℤ)+6).toNat = context+6 := hRead 6 (by decide)
  have c7 : μ (context+7) = (decodeDst : ℤ) := hContext 7 (by decide)
  have ca7 : ((context : ℤ)+7).toNat = context+7 := hRead 7 (by decide)
  have c8 : μ (context+8) = (digitSide : ℤ) := hContext 8 (by decide)
  have ca8 : ((context : ℤ)+8).toNat = context+8 := hRead 8 (by decide)
  have c9 : μ (context+9) = (n : ℤ) := hContext 9 (by decide)
  have ca9 : ((context : ℤ)+9).toNat = context+9 := hRead 9 (by decide)
  have c10 : μ (context+10) = (p : ℤ) := hContext 10 (by decide)
  have ca10 : ((context : ℤ)+10).toNat = context+10 := hRead 10 (by decide)
  have c11 : μ (context+11) = (encPowers : ℤ) := hContext 11 (by decide)
  have ca11 : ((context : ℤ)+11).toNat = context+11 := hRead 11 (by decide)
  have c12 : μ (context+12) = (encBits : ℤ) := hContext 12 (by decide)
  have ca12 : ((context : ℤ)+12).toNat = context+12 := hRead 12 (by decide)
  have c13 : μ (context+13) = (tmp : ℤ) := hContext 13 (by decide)
  have ca13 : ((context : ℤ)+13).toNat = context+13 := hRead 13 (by decide)
  have c14 : μ (context+14) = (width : ℤ) := hContext 14 (by decide)
  have ca14 : ((context : ℤ)+14).toNat = context+14 := hRead 14 (by decide)
  have c15 : μ (context+15) = (k : ℤ) := hContext 15 (by decide)
  have ca15 : ((context : ℤ)+15).toNat = context+15 := hRead 15 (by decide)
  have c16 : μ (context+16) = (sideTable : ℤ) := hContext 16 (by decide)
  have ca16 : ((context : ℤ)+16).toNat = context+16 := hRead 16 (by decide)
  have c17 : μ (context+17) = (blockTable : ℤ) := hContext 17 (by decide)
  have ca17 : ((context : ℤ)+17).toNat = context+17 := hRead 17 (by decide)
  have c18 : μ (context+18) = (walshPowers : ℤ) := hContext 18 (by decide)
  have ca18 : ((context : ℤ)+18).toNat = context+18 := hRead 18 (by decide)
  have c19 : μ (context+19) = (bandWidth : ℤ) := hContext 19 (by decide)
  have ca19 : ((context : ℤ)+19).toNat = context+19 := hRead 19 (by decide)
  have c20 : μ (context+20) = (encDst : ℤ) := hContext 20 (by decide)
  have ca20 : ((context : ℤ)+20).toNat = context+20 := hRead 20 (by decide)
  simp only [Nat.add_zero] at c0
  apply Meets.of_body he
  unfold walshDenseSweepJobBody
  refine Ends.callToThen hDecodeRun ?_ ?_ (by omega) ?_
  swap
  · constructor
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      all_goals refine walshSweepContextRead_safe (context := context) ?_ ?_ hSpace
      all_goals first | rfl | exact hCtxFits _ (by decide)
    · simp [c0,c1,ca1,c2,ca2,c3,ca3,c4,ca4,c5,ca5,c6,ca6,c7,ca7]
  swap
  · change 35 + _ ≤ _
    omega
  intro ret mid hp
  obtain ⟨hSide,hBlock,hBand,hMiddle,hSlice,hKeep⟩ := hp
  have hCtx (i : ℕ) (hi : i < 21) : mid (context+i) = μ (context+i) :=
    walshSweepContextFrame hKeep hContextEnd hContextSep hi
  have hS0 : mid sideAt = μ sideAt := by
    simpa using walshSweepContextFrame hKeep hSideEnd hSideSep (i := 0) (by decide)
  have hS1 : mid (sideAt+1) = μ (sideAt+1) :=
    walshSweepContextFrame hKeep hSideEnd hSideSep (i := 1) (by decide)
  have hB0 : mid blockAt = μ blockAt := by
    simpa using walshSweepContextFrame hKeep hBlockEnd hBlockSep (i := 0) (by decide)
  have hB1 : mid (blockAt+1) = μ (blockAt+1) :=
    walshSweepContextFrame hKeep hBlockEnd hBlockSep (i := 1) (by decide)
  have cm4 := (hCtx 4 (by decide)).trans c4
  have cm7 := (hCtx 7 (by decide)).trans c7
  have cm8 := (hCtx 8 (by decide)).trans c8
  have cm9 := (hCtx 9 (by decide)).trans c9
  have cm10 := (hCtx 10 (by decide)).trans c10
  have cm11 := (hCtx 11 (by decide)).trans c11
  have cm12 := (hCtx 12 (by decide)).trans c12
  have cm13 := (hCtx 13 (by decide)).trans c13
  have cm14 := (hCtx 14 (by decide)).trans c14
  have cm15 := (hCtx 15 (by decide)).trans c15
  have cm16 := (hCtx 16 (by decide)).trans c16
  have cm17 := (hCtx 17 (by decide)).trans c17
  have cm18 := (hCtx 18 (by decide)).trans c18
  have cm19 := (hCtx 19 (by decide)).trans c19
  have cm20 := (hCtx 20 (by decide)).trans c20
  have ds1 : ((decodeDst : ℤ)+1).toNat = decodeDst+1 := by omega
  have ds2 : ((decodeDst : ℤ)+2).toNat = decodeDst+2 := by omega
  have ds3 : ((decodeDst : ℤ)+3).toNat = decodeDst+3 := by omega
  have ds4 : ((decodeDst : ℤ)+4).toNat = decodeDst+4 := by omega
  have haS : ((sideAt : ℤ)+1).toNat = sideAt+1 := by omega
  have haB : ((blockAt : ℤ)+1).toNat = blockAt+1 := by omega
  have hSideAddr : sideAt+2 ≤ fr := hSideEnd
  have hBlockAddr : blockAt+2 ≤ fr := hBlockEnd
  have hToSide : ((sideAt : ℤ) : ℤ) = (sideTable : ℤ)+2*(j/slices/middleCap/bands/blocks : ℕ) := by
    simp [sideAt]
  have hToBlock : ((blockAt : ℤ) : ℤ) = (blockTable : ℤ)+2*(j/slices/middleCap/bands%blocks : ℕ) := by
    simp [blockAt]
  have ho1 : j/slices ≤ j := Nat.div_le_self ..
  have ho2 : j/slices/middleCap ≤ j := (Nat.div_le_self ..).trans ho1
  have ho3 : j/slices/middleCap/bands ≤ j := (Nat.div_le_self ..).trans ho2
  have ho4 : j/slices/middleCap/bands/blocks ≤ j := (Nat.div_le_self ..).trans ho3
  have hb4 : j/slices/middleCap/bands%blocks ≤ j := (Nat.mod_le ..).trans ho3
  have hLast := hLaunch mid hKeep
  clear hLaunch hContext hDecodeRun hPow hPre hMax hKeep hCtx
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20
  refine Ends.setToThen (decodeDst : ℤ) ?_ ?_ ?_
  rotate_left
  · constructor
    · refine walshSweepContextRead_safe (context := context) ?_ ?_ hSpace
      · rfl
      · exact hCtxFits _ (by decide)
    · simp [ca7,cm7]
  · change 5 ≤ _ - (35 + _)
    omega
  refine Ends.setToThen (sideAt : ℤ) ?_ ?_ ?_
  rotate_left
  · constructor
    · simp [ca16,cm16,hSide,Limits.Addr,abs_le,-Int.natCast_ediv,← hToSide]
      clear * - hContextEnd hFrSpace hSpace hDst hSideEnd hSideAddr
      repeat' apply And.intro
      all_goals omega
    · simp [ca16,cm16,hSide,hToSide]
  · change 10 ≤ (_ - (35 + _)) - 5
    omega
  refine Ends.setToThen (blockAt : ℤ) ?_ ?_ ?_
  rotate_left
  · constructor
    · simp [ca17,cm17,ds1,hBlock,Limits.Addr,abs_le,-Int.natCast_ediv,-Int.natCast_emod]
      clear * - hContextEnd hFrSpace hSpace hDst hBlockEnd hBlockAddr
      repeat' apply And.intro
      all_goals first
        | (rw [← Int.natCast_emod, abs_of_nonneg (Int.natCast_nonneg _)]; omega)
        | omega
    · simp [ca17,cm17,ds1,hBlock,hToBlock]
  · change 12 ≤ ((_ - (35 + _)) - 5) - 10
    omega
  refine Ends.callTo hLast (fun _ _ h => h) ?_ (by omega) ?_
  · constructor
    · intro e heLaunch
      simp only [List.mem_cons,List.not_mem_nil,or_false] at heLaunch
      rcases heLaunch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | trivial
        | (refine walshSweepContextRead_safe (context := context) ?_ ?_ hSpace <;>
            first | rfl | exact hCtxFits _ (by decide))
        | (simp [Limits.Addr,abs_le]; omega)
    · simp [ca4,ca8,ca9,ca10,ca11,ca12,ca13,ca14,ca15,ca18,ca19,ca20,
        cm4,cm8,cm9,cm10,cm11,cm12,cm13,cm14,cm15,cm18,cm19,cm20,ds2,ds3,ds4,
        hBand,hMiddle,hSlice,haS,haB,hS0,hS1,hB0,hB1]
      exact ⟨rfl,rfl,rfl,rfl⟩
  · norm_num [Expr.cost, walshDenseSweepJobBody] <;> omega

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepCachedLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 1800000 in
theorem walshDenseSweepCachedLaunch_meets
    {lim : Limits} {P : Program}
    {d entry pRanked pPrepare pDense pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock
      cache fr divPowers divBits tmp arena k walshPowers descriptor V : ℕ}
    {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k)) (Q : ↥good)
    (band : ℕ) (normal : Fin k → Bool)
    (middle : FoldMiddle layout.middleBits)
    (hLaunch : P[entry]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+5 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim layout.side V fr) (hMod : Emod.Pre lim x.p V fr)
    (hN : x.n ≤ 2^divBits) (hMax : (layout.side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hTemp : tmp < fr) (hCache : cache+x.n*x.n ≤ fr)
    (hTmpCache : Outside cache (x.n*x.n) tmp)
    (hTmpPowers : Outside divPowers divBits tmp)
    (hArena : arena+2^k ≤ fr) (hWalshPowers : walshPowers+k ≤ fr)
    (hSep : Apart arena (2^k) walshPowers k) (hTmpSep : Outside arena (2^k) tmp)
    (hArenaCache : Apart arena (2^k) cache (x.n*x.n))
    (hArenaPowers : Apart arena (2^k) divPowers divBits)
    (hCacheData : ∀ j < x.n*x.n, μ (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let first := band*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    let shift : ℤ := if right then -(layout.side : ℤ) else 1
    let rank := (walshMiddleLayout _ middle).val
    let start := walshMiddleBlockStart x index
    let vertices := walshMiddleBlockVertices x index
    rank ≤ V → start+vertices ≤ x.n → vertices ≤ 2^divBits →
    (x.p : ℤ)*(2 : ℤ)^divBits ≤ lim.word →
    (x.n : ℤ) ≤ lim.word →
    descriptor+3 ≤ fr →
    Apart descriptor 3 cache (x.n*x.n) →
    Apart descriptor 3 divPowers divBits →
    first+2^k ≤ V →
    |shift| *(layout.side : ℤ) ≤ lim.word →
    (∀ t, layout.middleDecode middle = some t → ∀ i < 2^k, ∀ row < x.n,
      |μ (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V) →
    (∀ a ∈ ([first,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,descriptor] : List ℤ), |a| ≤ lim.word) →
    let slice := (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
    let launch : List ℤ := [band,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,slice,selectorPhysicalBandWidth good,0,descriptor]
    (∀ a ∈ launch, |a| ≤ lim.word) →
    Meets lim P entry d launch μ
      (walshDenseBandRankedTime rank x.p divBits (2^k)
        (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+45) (fun ret out =>
      ret = ((2^k : ℕ) : ℤ) ∧
      (∀ f : Fin k → Bool, out (arena+(walshWordIndex k f).val) =
        ∑ a, binaryWalsh a f * layout.physicalWalshBand right original good
          (selectorPhysicalSortedSuffixRank good) band Q.val normal a middle) ∧
      (∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → Outside descriptor 3 z →
        z ≠ tmp → out z = μ z)) := by
  intro first shift rank start vertices hRank hSpan hVertices hMaxMiddle hNWord hDst
    hDstCache hDstPowers hFirst hShift hValue hArgs slice launch hLaunchArgs
  have hFirstEq : band*selectorPhysicalBandWidth good+slice*2^k = first :=
    walshDenseSweepLaunch_first good Q band normal
  have hFirstWord : (first : ℤ) ≤ lim.word := by
    have hw := hSide.word
    have hf : (first : ℤ) ≤ (V : ℤ) := by exact_mod_cast ((Nat.le_add_right first (2^k)).trans hFirst)
    omega
  have hRanked :=
    walshDenseBandRankedCached_meets (d := d+1) layout right original μ good Q band normal middle
      he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPow hLoop hStage hBlock (by omega)
      hTwo hSide hMod hN hMax hTable hTableEnd hTemp hCache hTmpCache hTmpPowers hArena hWalshPowers
      hSep hTmpSep hArenaCache hArenaPowers hCacheData hRank hSpan hVertices hMaxMiddle hNWord
      hDst hDstCache hDstPowers hFirst hShift hValue hArgs
  exact walshDenseSweepLaunch_meets hLaunch (by omega) (by simpa only [hFirstEq] using hFirstWord) hLaunchArgs
    (by simpa only [hFirstEq] using hRanked)

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepCoordinateJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem walshDenseSweepCoordinateJob_meets {lim : Limits} {P : Program}
    {d entry pDecode pLaunch pDiv pMod pQuot context arena bands blocks
      fr powers bits decodeDst digitSide n p encPowers encBits tmp k walshPowers
      encDst sideTable blockTable V budget : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    {M : ℕ} (good : Finset (WalshBandBlock M k))
    (side : Fin 2) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal : Fin k → Bool) (middle : FoldMiddle M)
    (cache start vertices : ℕ) (shift : ℤ)
    (he : P[entry]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    : let slices := good.card*2^k
      let middleCap := 2^M*2^M
      let mr := walshMiddleLayout M middle
      let slice : Fin slices := finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)
      let j := walshDenseSweepRank blocks bands middleCap slices side.val block.val band.val mr.val slice.val
      let bandWidth := selectorPhysicalBandWidth good
      let width : ℕ := 2^k
    (∀ r ∈ [slices,middleCap,bands,blocks], Emod.Pre lim r V fr) →
    (∀ r ∈ [slices,middleCap,bands,blocks], (r : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (j ≤ V) → (j < 2^bits) →
    (Seg μ powers (powList 2 bits)) → (powers+bits ≤ fr) →
    (decodeDst+5 ≤ fr) → (Apart powers bits decodeDst 5) →
    (∀ i < 21, μ (context+i) = ([slices,middleCap,bands,blocks,fr,powers,bits,decodeDst,
      digitSide,n,p,encPowers,encBits,tmp,width,k,sideTable,blockTable,walshPowers,bandWidth,encDst] : List ℤ)[i]!) →
    (context+21 ≤ fr) → (Apart context 21 decodeDst 5) →
    (sideTable+2*side.val+2 ≤ fr) →
    (blockTable+2*block.val+2 ≤ fr) →
    (Apart (sideTable+2*side.val) 2 decodeDst 5) →
    (Apart (blockTable+2*block.val) 2 decodeDst 5) →

    μ (sideTable+2*side.val) = (cache : ℤ) →
    μ (sideTable+2*side.val+1) = shift →
    μ (blockTable+2*block.val) = (start : ℤ) →
    μ (blockTable+2*block.val+1) = (vertices : ℤ) →
    (∀ mid : ℕ → ℤ, (∀ z < fr, Outside decodeDst 5 z → mid z = μ z) →
      Meets lim P pLaunch (d+1)
        [band.val,digitSide,n,cache,p,shift,fr,encPowers,encBits,tmp,arena,width,k,
          walshPowers,mr.val,start,vertices,slice.val,bandWidth,0,encDst]
        mid budget post) →
    Meets lim P entry d [context,j,arena] μ
      (walshDenseSweepDecodeTime j slices middleCap bands blocks bits+budget+350) post := by
  intro slices middleCap mr slice j bandWidth width
    hPre hMax hRank hBits hPow hPowEnd hDst hSep hContext hContextEnd hContextSep
    hSideEnd hBlockEnd hSideSep hBlockSep hCache hShift hStart hVertices hLaunch
  obtain ⟨hs,hb,hf,hmiddle,hSlice⟩ := walshDenseSweepRank_divmod side block band mr slice
  change j/slices/middleCap/bands/blocks = _ at hs
  change j/slices/middleCap/bands%blocks = _ at hb
  change j/slices/middleCap%bands = _ at hf
  change j/slices%middleCap = _ at hmiddle
  change j%slices = _ at hSlice
  refine walshDenseSweepJob_meets he hDecode hDiv hm hq hDepth hPre hMax hRank hBits
    hPow hPowEnd hDst hSep hContext hContextEnd hContextSep ?_ ?_ ?_ ?_ ?_
  · simpa only [hs] using hSideEnd
  · simpa only [hb] using hBlockEnd
  · simpa only [hs] using hSideSep
  · simpa only [hb] using hBlockSep
  · intro mid hFrame
    simpa only [hs,hb,hf,hmiddle,hSlice,hCache,hShift,hStart,hVertices] using hLaunch mid hFrame

end APSPResearch

end

/-! ### merged from `OracleWalshDenseSweepPhysicalJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

set_option maxHeartbeats 2000000 in
theorem walshDenseSweepPhysicalJob_meets
    {lim : Limits} {P : Program}
    {d entry pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock
      cache fr divPowers divBits tmp arena k walshPowers descriptor V context decodeDst decodePowers decodeBits decodeV sideTable blockTable blocks bands : ℕ}
    {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (original μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k)) (Q : ↥good)
    (block : Fin blocks) (band : Fin bands) (normal : Fin k → Bool)
    (middle : FoldMiddle layout.middleBits)
    (hJob : P[entry]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (he : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hModCode : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim layout.side V fr) (hMod : Emod.Pre lim x.p V fr)
    (hN : x.n ≤ 2^divBits) (hMax : (layout.side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hTemp : tmp < fr) (hCache : cache+x.n*x.n ≤ fr)
    (hTmpCache : Outside cache (x.n*x.n) tmp)
    (hTmpPowers : Outside divPowers divBits tmp)
    (hArena : arena+2^k ≤ fr) (hWalshPowers : walshPowers+k ≤ fr)
    (hSep : Apart arena (2^k) walshPowers k) (hTmpSep : Outside arena (2^k) tmp)
    (hArenaCache : Apart arena (2^k) cache (x.n*x.n))
    (hArenaPowers : Apart arena (2^k) divPowers divBits)
    (hCacheData : ∀ j < x.n*x.n, μ (cache+j) =
      (if right then -original (x.ac+j) else original (x.bc+j)) % (x.p : ℤ)) :
    let first := band.val*selectorPhysicalBandWidth good+(selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k
    let shift : ℤ := if right then -(layout.side : ℤ) else 1
    let rank := (walshMiddleLayout _ middle).val
    let start := walshMiddleBlockStart x index
    let vertices := walshMiddleBlockVertices x index
    rank ≤ V → start+vertices ≤ x.n → vertices ≤ 2^divBits →
    (x.p : ℤ)*(2 : ℤ)^divBits ≤ lim.word →
    (x.n : ℤ) ≤ lim.word →
    descriptor+3 ≤ fr →
    Apart descriptor 3 cache (x.n*x.n) →
    Apart descriptor 3 divPowers divBits →
    first+2^k ≤ V →
    |shift| *(layout.side : ℤ) ≤ lim.word →
    (∀ t, layout.middleDecode middle = some t → ∀ i < 2^k, ∀ row < x.n,
      |μ (cache+x.n*row+t.1.val)+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V) →
    (∀ a ∈ ([first,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,descriptor] : List ℤ), |a| ≤ lim.word) →
    let slice := (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
    let launch : List ℤ := [band.val,layout.side,x.n,cache,x.p,shift,fr,divPowers,divBits,tmp,arena,
      ((2^k : ℕ) : ℤ),k,walshPowers,rank,start,vertices,slice,selectorPhysicalBandWidth good,0,descriptor]
    let slices := good.card*2^k
    let midCap := 2^layout.middleBits*2^layout.middleBits
    let side := finTwoEquiv.symm right
    let sliceRank : Fin slices := finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)
    let flat := walshDenseSweepRank blocks bands midCap slices side.val block.val band.val rank sliceRank.val
    let budget := walshDenseBandRankedTime rank x.p divBits (2^k)
      (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+45
    (∀ a ∈ launch, |a| ≤ lim.word) →
    (∀ r ∈ [slices,midCap,bands,blocks], Emod.Pre lim r decodeV fr) →
    (∀ r ∈ [slices,midCap,bands,blocks], (r : ℤ)*(2 : ℤ)^decodeBits ≤ lim.word) →
    flat ≤ decodeV → flat < 2^decodeBits →
    Seg μ decodePowers (powList 2 decodeBits) → decodePowers+decodeBits ≤ fr →
    decodeDst+5 ≤ fr → Apart decodePowers decodeBits decodeDst 5 →
    (∀ i < 21, μ (context+i) = ([slices,midCap,bands,blocks,fr,decodePowers,decodeBits,
      decodeDst,layout.side,x.n,x.p,divPowers,divBits,tmp,((2^k : ℕ) : ℤ),k,sideTable,
      blockTable,walshPowers,selectorPhysicalBandWidth good,descriptor] : List ℤ)[i]!) →
    context+21 ≤ fr → Apart context 21 decodeDst 5 →
    sideTable+2*side.val+2 ≤ fr → blockTable+2*block.val+2 ≤ fr →
    Apart (sideTable+2*side.val) 2 decodeDst 5 → Apart (blockTable+2*block.val) 2 decodeDst 5 →
    μ (sideTable+2*side.val) = (cache : ℤ) → μ (sideTable+2*side.val+1) = shift →
    μ (blockTable+2*block.val) = (start : ℤ) → μ (blockTable+2*block.val+1) = (vertices : ℤ) →
    Apart cache (x.n*x.n) decodeDst 5 → Apart divPowers divBits decodeDst 5 →
    Meets lim P entry d [context,flat,arena] μ
      (walshDenseSweepDecodeTime flat slices midCap bands blocks decodeBits+budget+350)
      (fun ret out =>
      ret = ((2^k : ℕ) : ℤ) ∧
      (∀ f : Fin k → Bool, out (arena+(walshWordIndex k f).val) =
        ∑ a, binaryWalsh a f * layout.physicalWalshBand right original good
          (selectorPhysicalSortedSuffixRank good) band.val Q.val normal a middle) ∧
      (∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → Outside descriptor 3 z →
        z ≠ tmp → Outside decodeDst 5 z → out z = μ z)) := by
  intro first shift rank start vertices hRank hSpan hVertices hMaxMiddle hNWord hDst
    hDstCache hDstPowers hFirst hShift hValue hArgs slice launch slices midCap side sliceRank flat
    budget hLaunchArgs hDecPre hDecMax hFlat hFlatBits hDecPow hDecPowEnd hDecDst hDecSep
    hContext hContextEnd hContextSep hSideEnd hBlockEnd hSideSep hBlockSep
    hSideCache hSideShift hBlockStart hBlockSize hCacheDec hPowersDec
  refine walshDenseSweepCoordinateJob_meets good side block band Q normal middle cache start vertices shift
    hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot (by omega)
    hDecPre hDecMax hFlat hFlatBits hDecPow hDecPowEnd hDecDst hDecSep hContext hContextEnd
    hContextSep hSideEnd hBlockEnd hSideSep hBlockSep hSideCache hSideShift hBlockStart hBlockSize ?_
  intro mid hFrame
  have hReadCache (i : ℕ) (hi : i < x.n*x.n) : mid (cache+i) = μ (cache+i) := by
    apply hFrame _ (by omega)
    unfold Apart Outside at *
    omega
  have hReadPowers : Seg mid divPowers (powList 2 divBits) := by
    refine hTable.congr ?_
    intro z hz
    rw [length_powList] at hz
    apply hFrame _ (by omega)
    unfold Apart Outside at *
    omega
  have hRun :=
    walshDenseSweepCachedLaunch_meets (d := d+1) layout right original mid good Q band.val normal middle
      hLaunch he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPow hLoop hStage hBlock
      (by omega) hTwo hSide hMod hN hMax hReadPowers hTableEnd hTemp hCache hTmpCache hTmpPowers
      hArena hWalshPowers hSep hTmpSep hArenaCache hArenaPowers
      (fun i hi => (hReadCache i hi).trans (hCacheData i hi))
      hRank hSpan hVertices hMaxMiddle hNWord hDst hDstCache hDstPowers hFirst hShift
      ?_ hArgs hLaunchArgs
  · have hSliceRank :
        (finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)).val = slice := by
      change (walshWordIndex k normal).val+2^k*(selectorPhysicalGoodRank good Q).val =
        (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
      ring
    rw [hSliceRank]
    refine hRun.mono le_rfl ?_
    intro ret out h
    refine ⟨h.1,h.2.1,?_⟩
    intro z hz ha hp hd ht hdec
    exact (h.2.2 z hz ha hp hd ht).trans (hFrame z hz hdec)
  · intro t ht i hi row hr
    rw [show cache+x.n*row+t.1.val = cache+(x.n*row+t.1.val) by omega]
    rw [hReadCache _ ?_]
    · change |μ (cache+(x.n*row+t.1.val))+shift*(((first+i)%layout.side : ℕ) : ℤ)| ≤ V
      simpa only [Nat.add_assoc] using hValue t ht i hi row hr
    · calc
        x.n*row+t.1.val < x.n*row+x.n := Nat.add_lt_add_left (Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1) _
        _ = x.n*(row+1) := by rw [Nat.mul_succ]
        _ ≤ x.n*x.n := Nat.mul_le_mul_left _ hr
end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalLookupPrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build the three lookup words after the native router has emitted the
band, sorted mask and normal rank. The three source words are read before
the destination is written. -/
def walshPhysicalLookupPrepareBody : Stmt :=
  .set 9 (v 1 +' ((v 2 *' v 3 +' v 4) *' v 5 +' M (v 0)) *' v 6) ;;
  .set 10 (M (v 0 +' k 1) *' v 7 +' M (v 0 +' k 2) *' v 8) ;;
  .store (v 11) (v 9) ;;
  .store (v 11 +' k 1) (v 12) ;;
  .store (v 11 +' k 2) (v 10) ;;
  .set 0 (k 0)

theorem walshPhysicalLookupPrepare_meets {lim : Limits} {P : Program}
    {d entry route base side blocks block bands band stride mask normal plane width dst bandWidth : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some walshPhysicalLookupPrepareBody)
    (hRoute : route+3 ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBand : μ route = (band : ℤ)) (hMask : μ (route+1) = (mask : ℤ))
    (hNormal : μ (route+2) = (normal : ℤ))
    (hArgs : ∀ a ∈ ([base,side,blocks,block,bands,band,stride,mask,normal,plane,width,bandWidth] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : (((side*blocks+block : ℕ)) : ℤ) ≤ lim.word)
    (hBase : ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) ≤ lim.word)
    (hSlice : ((mask*plane+normal*width : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [route,base,side,blocks,block,bands,stride,plane,width,0,0,dst,bandWidth] μ 84
      (fun ret out =>
        ret = 0 ∧
        out dst = ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) ∧
        out (dst+1) = (bandWidth : ℤ) ∧
        out (dst+2) = ((mask*plane+normal*width : ℕ) : ℤ) ∧
        ∀ z, Outside dst 3 z → out z = μ z) := by
  have hA (a : ℕ) (ha : a ∈
      [base,side,blocks,block,bands,band,stride,mask,normal,plane,width,bandWidth]) :
      0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ lim.word :=
    ⟨by positivity, hArgs a ha⟩
  have h0 := hA base (by simp)
  have h1 := hA side (by simp)
  have h2 := hA blocks (by simp)
  have h3 := hA block (by simp)
  have h4 := hA bands (by simp)
  have h5 := hA band (by simp)
  have h6 := hA stride (by simp)
  have h7 := hA mask (by simp)
  have h8 := hA normal (by simp)
  have h9 := hA plane (by simp)
  have h10 := hA width (by simp)
  have h11 := hA bandWidth (by simp)
  push_cast at hGroup hBlocks hBase hSlice
  have hB0 : 0 ≤ (side : ℤ)*blocks := by positivity
  have hB1 : 0 ≤ ((side : ℤ)*blocks+block)*bands := by positivity
  have hB2 : 0 ≤ (((side : ℤ)*blocks+block)*bands+band)*stride := by positivity
  have hS0 : 0 ≤ (mask : ℤ)*plane := by positivity
  have hS1 : 0 ≤ (normal : ℤ)*width := by positivity
  have hAddr1 : ((route : ℤ)+1).toNat = route+1 := by omega
  have hAddr2 : ((route : ℤ)+2).toNat = route+2 := by omega
  apply Meets.of_body he
  unfold walshPhysicalLookupPrepareBody
  light_set ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) using
    hBand,Nat.cast_add,Nat.cast_mul
  light_set ((mask*plane+normal*width : ℕ) : ℤ) using hMask,hNormal,hAddr1,hAddr2,
    Nat.cast_add,Nat.cast_mul
  light_store dst ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) using
    Nat.cast_add,Nat.cast_mul
  light_store (dst+1) (bandWidth : ℤ) using Nat.cast_add
  light_store (dst+2) ((mask*plane+normal*width : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · intro z hz
    unfold Outside at hz
    dsimp only
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- The lookup preparation reads the same table base that the sweep
authenticates for this side, block and band. -/
theorem walshPhysicalLookupPrepare_bandBase {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (base blocks bands side block band : ℕ) :
    base+((side*blocks+block)*bands+band)*((2^M*2^M)*selectorPhysicalBandWidth good) =
      walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k) (2^k)
        side block band := by
  unfold walshDenseSweepBandBase selectorPhysicalBandWidth
  rw [show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
  ring

/-- The lookup descriptor can sit in scratch outside the selected band
without invalidating the table invariant. -/
theorem walshPhysicalLookupPrepare_preserves_loadedOf {M k base dst : ℕ}
    {good : Finset (WalshBandBlock M k)} {order : ↥good ≃ Fin good.card} {table : WalshBandTransform ℤ M k}
    {μ out : ℕ → ℤ}
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hKeep : ∀ z, Outside dst 3 z → out z = μ z)
    (hSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) dst 3) :
    WalshPhysicalBandTableLoadedOf out base order table := by
  intro Q normal freq middle
  rw [← hLoaded Q normal freq middle]
  apply hKeep
  let W := selectorPhysicalBandWidth good
  have hm := (walshMiddleLayout M middle).isLt
  have hs := (selectorPhysicalSuffixRankOf order (Q,normal,freq)).isLt
  change _ < W at hs
  have hCell : walshPhysicalBandCellOf base order Q normal freq middle <
      base+(2^M*2^M)*W := by
    unfold walshPhysicalBandCellOf
    change base+(walshMiddleLayout M middle).val*W+
      (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val < _
    have hUpper := Nat.mul_le_mul_right W hm
    rw [Nat.succ_mul] at hUpper
    omega
  have hBase : base ≤ walshPhysicalBandCellOf base order Q normal freq middle := by
    unfold walshPhysicalBandCellOf
    omega
  unfold Apart at hSep
  dsimp [W] at hCell
  unfold Outside
  omega

theorem walshPhysicalLookupPrepare_preserves_loaded {M k base dst : ℕ}
    {good : Finset (WalshBandBlock M k)} {table : WalshBandTransform ℤ M k}
    {μ out : ℕ → ℤ}
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hKeep : ∀ z, Outside dst 3 z → out z = μ z)
    (hSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) dst 3) :
    WalshPhysicalBandTableLoaded out base good table :=
  walshPhysicalLookupPrepare_preserves_loadedOf
    (order := selectorPhysicalGoodRank good) hLoaded hKeep hSep

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalRouteLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Keep both middle ranks after the side-dependent swap so the local
route can invert its translations independently. -/
def walshBandLocatorPairRanksBody (pRank pSink : ℕ) : Stmt :=
  .call pRank [v 0,v 2,v 6,k 3,v 4] 10 ;;
  .call pRank [v 0,v 3,v 6,k 2,v 4] 11 ;;
  .call pRank [v 1,v 3,v 6,k 1,v 5] 12 ;;
  .ite (v 8 =' k 1)
    (.call pSink [v 9,v 11,v 10,v 12] 0)
    (.call pSink [v 9,v 10,v 11,v 12] 0)

theorem walshBandLocatorPairRanks_meets
    {lim : Limits} {P : Program} {depth entry pRank pRow pSink gamma xi normalPtr oppositePtr M k ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (right : Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshBandLocatorPairRanksBody pRank pSink))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : depth+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hSink :
      let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
      let h' := if right then h.swap else h
      let f := walshRawAddress Ξ opposite 1
      Meets lim P pSink (depth+1) [ctx,(walshWordIndex M h'.1).val,(walshWordIndex M h'.2).val,
        (walshWordIndex k f).val] μ fuel Q) :
    Meets lim P entry depth [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,ctx] μ
      (2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+fuel+115) Q := by
  apply Meets.of_body he
  have hM : (M : ℤ) ≤ lim.word := by omega
  have hK : (k : ℤ) ≤ lim.word := by omega
  have hMPow : ((2^M : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^M ≤ (2 : ℕ)^M*2^M := Nat.le_mul_of_pos_right _ (by positivity)
    exact (by exact_mod_cast hh : ((2^M : ℕ) : ℤ) ≤ ((2^M*2^M : ℕ) : ℤ)).trans hInnerPow
  let a := (walshWordIndex M (walshRawAddress Γ normal 3)).val
  let b := (walshWordIndex M (walshRawAddress Γ opposite 2)).val
  let f := (walshWordIndex k (walshRawAddress Ξ opposite 1)).val
  have hA : a < 2^M := (walshWordIndex M _).isLt
  have hB : b < 2^M := (walshWordIndex M _).isLt
  have hF : f < 2^k := (walshWordIndex k _).isLt
  have ha := walshLocatorRank_matvec_meets (d := depth+1) normal Γ 3 hRank hRow (by omega)
    hN hΓ hFour hNormal hGamma hSpace hM hMPow
  have hb := walshLocatorRank_matvec_meets (d := depth+1) opposite Γ 2 hRank hRow (by omega)
    hO hΓ (by omega) hOpp hGamma hSpace hM hMPow
  have hf := walshLocatorRank_matvec_meets (d := depth+1) opposite Ξ 1 hRank hRow (by omega)
    hO hΞ (by omega) hOpp hXi hSpace hK hOuterPow
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (a : ℤ) ∧ mem = μ) at ha
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (b : ℤ) ∧ mem = μ) at hb
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (f : ℤ) ∧ mem = μ) at hf
  have hAfit : (a : ℤ) ≤ lim.word := by omega
  have hBfit : (b : ℤ) ≤ lim.word := by omega
  have hFfit : (f : ℤ) ≤ lim.word := by omega
  unfold walshBandLocatorPairRanksBody
  light_call ha using walshLocatorBitWord with rA mem hpa
  obtain ⟨hra,hma⟩ := hpa
  subst mem
  subst rA
  light_call hb using walshLocatorBitWord with rB mem hpb
  obtain ⟨hrb,hmb⟩ := hpb
  subst mem
  subst rB
  light_call hf using walshLocatorBitWord with rF mem hpf
  obtain ⟨hrf,hmf⟩ := hpf
  subst mem
  subst rF
  refine Ends.iteLast ?_ ?_ (by cases right <;> light_side [walshLocatorBitWord]) (by light_time)
  · intro hh
    have hr : right = true := by
      cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at hh ⊢
    have hSink' : Meets lim P pSink (depth+1)
        [ctx,b,a,f] μ fuel Q := by
      simp only [hr, ite_true] at hSink
      exact hSink
    exact Ends.callTo hSink' (fun _ _ h => h) (by light_side)
      (by omega) (by light_time)
  · intro hh
    have hr : right = false := by
      cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at hh ⊢
    have hSink' : Meets lim P pSink (depth+1)
        [ctx,a,b,f] μ fuel Q := by
      simp only [hr, Bool.false_eq_true, ite_false] at hSink
      exact hSink
    exact Ends.callTo hSink' (fun _ _ h => h) (by light_side)
      (by omega) (by light_time)

/-- Static per-route fields in order: M, half width, two shifts, powers,
two ordinal tables, two desired ordinals, and the local lookup context. -/
def walshPhysicalRouteContextBody (pRoute : ℕ) : Stmt :=
  .call pRoute [v 1,v 2,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),M (v 0 +' k 6),M (v 0 +' k 7),M (v 0 +' k 8),
    v 3,M (v 0 +' k 9)] 0

theorem walshPhysicalRouteContext_meets {lim : Limits} {P : Program}
    {d entry pRoute ctx first second freq fuel : ℕ} {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshPhysicalRouteContextBody pRoute)) (hDepth : d < lim.depth)
    (hCtx : ctx+10 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : ∀ offset < 10, |μ (ctx+offset)| ≤ lim.word)
    (hRoute : Meets lim P pRoute (d+1)
      [first,second,μ ctx,μ (ctx+1),μ (ctx+2),μ (ctx+3),μ (ctx+4),μ (ctx+5),
        μ (ctx+6),μ (ctx+7),μ (ctx+8),freq,μ (ctx+9)] μ fuel Q) :
    Meets lim P entry d [ctx,first,second,freq] μ (fuel+70) Q := by
  apply Meets.of_body he
  have h0 := hFit 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := hFit 1 (by decide)
  have h2 := hFit 2 (by decide)
  have h3 := hFit 3 (by decide)
  have h4 := hFit 4 (by decide)
  have h5 := hFit 5 (by decide)
  have h6 := hFit 6 (by decide)
  have h7 := hFit 7 (by decide)
  have h8 := hFit 8 (by decide)
  have h9 := hFit 9 (by decide)
  have hAddr (j : ℤ) (hj : 0 ≤ j) : ((ctx : ℤ)+j).toNat = ctx+j.toNat := by omega
  have hAddr1 : μ ((ctx : ℤ)+1).toNat = μ (ctx+1) := by rw [hAddr 1 (by decide)]; rfl
  have hAddr2 : μ ((ctx : ℤ)+2).toNat = μ (ctx+2) := by rw [hAddr 2 (by decide)]; rfl
  have hAddr3 : μ ((ctx : ℤ)+3).toNat = μ (ctx+3) := by rw [hAddr 3 (by decide)]; rfl
  have hAddr4 : μ ((ctx : ℤ)+4).toNat = μ (ctx+4) := by rw [hAddr 4 (by decide)]; rfl
  have hAddr5 : μ ((ctx : ℤ)+5).toNat = μ (ctx+5) := by rw [hAddr 5 (by decide)]; rfl
  have hAddr6 : μ ((ctx : ℤ)+6).toNat = μ (ctx+6) := by rw [hAddr 6 (by decide)]; rfl
  have hAddr7 : μ ((ctx : ℤ)+7).toNat = μ (ctx+7) := by rw [hAddr 7 (by decide)]; rfl
  have hAddr8 : μ ((ctx : ℤ)+8).toNat = μ (ctx+8) := by rw [hAddr 8 (by decide)]; rfl
  have hAddr9 : μ ((ctx : ℤ)+9).toNat = μ (ctx+9) := by rw [hAddr 9 (by decide)]; rfl
  unfold walshPhysicalRouteContextBody
  refine Ends.callTo hRoute (fun _ _ h => h) ?_ hDepth (by light_time)
  light_side [hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,hAddr8,hAddr9]

def walshRawPhysicalRouteFuel (M k : ℕ) : ℕ :=
  2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+
    (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)+70+115

theorem walshRawPhysicalRouteFuel_logSq_le {n M k : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1)) :
    walshRawPhysicalRouteFuel M k ≤ 4840*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hcol : M+k ≤ 6*L := by omega
  have hrow : 2*M+k ≤ 9*L := by omega
  have hmul : (2*M+k)*(60*(M+k)+75) ≤ (9*L)*(360*L+75) :=
    Nat.mul_le_mul hrow (by omega)
  have hLsq : L ≤ L^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hLsq1 := hL.trans hLsq
  change walshRawPhysicalRouteFuel M k ≤ 4840*L^2
  calc
    _ = (2*M+k)*(60*(M+k)+75)+160*M+445 := by
      unfold walshRawPhysicalRouteFuel walshLocatorRankTime walshLocatorParityRowTime
        walshPhysicalBandLookupTime
      ring
    _ ≤ (9*L)*(360*L+75)+480*L+445 := by omega
    _ ≤ _ := by nlinarith only [hLsq,hLsq1]

end APSPResearch

end

/-! ### merged from `OracleWalshRawPhysicalLookup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

set_option maxHeartbeats 700000 in
/-- Read a physical coefficient from the two raw selector words. The
selected normal slice, shift ordinals, and band are authenticated through
the supplied route and lookup contexts. -/
theorem walshRawPhysicalBandLookupOf_meets
    {lim : Limits} {P : Program}
    {d entry pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) 
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+3 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ lookupCtx = (base : ℤ))
    (hWidth : μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val
    let fields := ([M,((2^M : ℕ) : ℤ),sr,tr,powers,leftTable,rightTable,i.val,j.val,lookupCtx] : List ℤ)
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    (∀ offset : Fin 10, μ (routeCtx+offset.val) = fields.get offset) →
    μ (lookupCtx+2) = ((order Q).val*4^k+
      (walshWordIndex k bit).val*2^k : ℕ) →
    Meets lim P entry d [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] μ
      (walshRawPhysicalRouteFuel M k)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧ out = μ) := by
  intro s t sr tr fields Q bit hFields hSlice
  let h := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
  let shifted := if right then h.swap else h
  let f := walshRawAddress Ξ opposite 1
  have hLocal := walshRoutedPhysicalBandLookupOf_meets (d := d+2) good order table Q bit f Γ QL QR
    shiftsL shiftsR i j capL capR shifted hRoute hx hg hSink (by omega) hPowers hPowersRegion
    hLeftRegion hRightRegion hSpace (by omega) hLenL hLenR hLeft hRight hLookup hRegion
    hBase hWidth hSlice hLoaded (hValue Q bit f)
  dsimp only at hLocal
  have a0 := hFields ⟨0,by decide⟩
  change μ (routeCtx+0) = (M : ℤ) at a0
  have a1 := hFields ⟨1,by decide⟩
  change μ (routeCtx+1) = ((2^M : ℕ) : ℤ) at a1
  have a2 := hFields ⟨2,by decide⟩
  change μ (routeCtx+2) = (sr : ℤ) at a2
  have a3 := hFields ⟨3,by decide⟩
  change μ (routeCtx+3) = (tr : ℤ) at a3
  have a4 := hFields ⟨4,by decide⟩
  change μ (routeCtx+4) = (powers : ℤ) at a4
  have a5 := hFields ⟨5,by decide⟩
  change μ (routeCtx+5) = (leftTable : ℤ) at a5
  have a6 := hFields ⟨6,by decide⟩
  change μ (routeCtx+6) = (rightTable : ℤ) at a6
  have a7 := hFields ⟨7,by decide⟩
  change μ (routeCtx+7) = (i.val : ℤ) at a7
  have a8 := hFields ⟨8,by decide⟩
  change μ (routeCtx+8) = (j.val : ℤ) at a8
  have a9 := hFields ⟨9,by decide⟩
  change μ (routeCtx+9) = (lookupCtx : ℤ) at a9
  rw [Nat.add_zero] at a0
  have hCtxFit : (routeCtx : ℤ) ≤ lim.word := by omega
  let post : ℤ → (ℕ → ℤ) → Prop := fun ret out => ret = walshGlobalRead right good Γ Ξ
    (walshMaskBand (walshTranslatedBand table s t)
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧ out = μ
  let routeCost := 2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45
  have hNext : Meets lim P pContext (d+1)
      [routeCtx,(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
        (walshWordIndex k f).val] μ (routeCost+70) post := by
    refine walshPhysicalRouteContext_meets hContext (by omega) hRouteRegion hSpace hRouteFit ?_
    simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9]
    refine hLocal.mono le_rfl ?_
    intro ret out hout
    change ret = walshGlobalRead right good Γ Ξ
      (walshMaskBand (walshTranslatedBand table s t)
        (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧ out = μ
    let band := walshMaskBand (walshTranslatedBand table s t)
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
    have hExact := walshGlobalRead_of_good right good Γ Ξ band normal opposite hc hgood
    change walshGlobalRead right good Γ Ξ band normal opposite = band Q.val bit f shifted at hExact
    exact ⟨hout.1.trans hExact.symm,hout.2⟩
  have hFinal := walshBandLocatorPairRanks_meets (fuel := routeCost+70) (Q := post)
    right Γ Ξ normal opposite he hRank hRow (by omega)
    hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hCtxFit hInnerPow hOuterPow hNext
  refine hFinal.mono_time ?_
  unfold walshRawPhysicalRouteFuel routeCost
  omega

theorem walshRawPhysicalBandLookup_meets
    {lim : Limits} {P : Program}
    {d entry pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+3 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ lookupCtx = (base : ℤ))
    (hWidth : μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val
    let fields := ([M,((2^M : ℕ) : ℤ),sr,tr,powers,leftTable,rightTable,i.val,j.val,lookupCtx] : List ℤ)
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    (∀ offset : Fin 10, μ (routeCtx+offset.val) = fields.get offset) →
    μ (lookupCtx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k bit).val*2^k : ℕ) →
    Meets lim P entry d [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] μ
      (walshRawPhysicalRouteFuel M k)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧ out = μ) :=
  walshRawPhysicalBandLookupOf_meets right good (selectorPhysicalGoodRank good) table
    Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood he hRank hRow
    hContext hRoute hx hg hSink hDepth hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour
    hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR
    hLeft hRight hLookup hRouteRegion hRouteFit hRegion hBase hWidth hLoaded hValue

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalRouteBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- Any positive exponent allowance absorbs a uniform squared-log fuel
charge per incidence. The incidence type includes any multiplicities. -/
theorem walshPhysicalReadScheduleFuel_logSq_le {J : Type*} (C δ : ℝ) (scale : ℕ)
    (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (fuel : J → ℕ) (rate : ℝ),
      (∀ call ∈ calls, fuel call ≤ scale*(Nat.log 2 n+1)^2) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^rate →
      (∑ call ∈ calls, (fuel call : ℝ)) ≤
        (C*((scale : ℝ)*(2/Real.log 2)^2))*(n : ℝ)^(rate+δ) := by
  let D : ℝ := (scale : ℝ)*(2/Real.log 2)^2
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro calls fuel rate hFuel hRows
  let L := Nat.log 2 n+1
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnlog : Real.log n ^ 2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hsmall
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hLsq : (L : ℝ)^2 ≤ (2/Real.log 2*Real.log n)^2 :=
    pow_le_pow_left₀ (by positivity) hLlog 2
  calc
    _ ≤ ∑ _call ∈ calls, (scale : ℝ)*(L : ℝ)^2 := Finset.sum_le_sum fun call hin => by
      exact_mod_cast hFuel call hin
    _ = (calls.card : ℝ)*((scale : ℝ)*(L : ℝ)^2) := by simp
    _ ≤ (calls.card : ℝ)*(D*Real.log n^2) := by
      rw [show D*Real.log n^2 = (scale : ℝ)*(2/Real.log 2*Real.log n)^2 by unfold D; ring]
      gcongr
    _ ≤ (C*(n : ℝ)^rate)*(D*(n : ℝ)^δ) := by gcongr
    _ = _ := by rw [Real.rpow_add hpos]; ring

/-- Any positive rate allowance absorbs the squared logarithm of the
actual band-local shifted/cropped coefficient read. -/
theorem walshRawPhysicalRouteScheduleFuel_le {J : Type*} (C δ : ℝ)
    (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (M k : J → ℕ) (rate : ℝ),
      (∀ call ∈ calls, M call ≤ 3*(Nat.log 2 n+1) ∧ k call ≤ 3*(Nat.log 2 n+1)) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^rate →
      (∑ call ∈ calls, (walshRawPhysicalRouteFuel (M call) (k call) : ℝ)) ≤
        (C*(4840*(2/Real.log 2)^2))*(n : ℝ)^(rate+δ) := by
  filter_upwards [walshPhysicalReadScheduleFuel_logSq_le (J := J) C δ 4840 _hC hδ] with n hBound
  intro calls M k rate hBits hRows
  exact hBound calls (fun i => walshRawPhysicalRouteFuel (M i) (k i)) rate
    (fun i hi => walshRawPhysicalRouteFuel_logSq_le (hBits i hi).1 (hBits i hi).2) hRows

/-- Charge the physical reads against the saved high-read budget, once the
certified request incidence count includes any slot or column multiplicity. -/
theorem walshRawPhysicalRouteScheduleFuel_saved {J : Type*} (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (M k : J → ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ call ∈ calls, M call ≤ 3*(Nat.log 2 n+1) ∧ k call ≤ 3*(Nat.log 2 n+1)) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ call ∈ calls, (walshRawPhysicalRouteFuel (M call) (k call) : ℝ)) ≤
        (C*(4840*(2/Real.log 2)^2))*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [walshRawPhysicalRouteScheduleFuel_le (J := J) C (1/10^13) hC (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hfuel hn
  intro calls M k phase localRate hphase hR hBits hRows
  have hRate := savedHighSparseIncidenceExponent_le_read phase localRate (1/10^13) hphase hR le_rfl
  exact (hfuel calls M k _ hBits hRows).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hRate) (by positivity))

/-- The fitting local band geometry supplies the width premises in the
per-read fuel bound. The word need only encode local ordinary sites. -/
theorem walshUnitRawPhysicalRouteFuel_logSq_le {x : OracleInst} {index k : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits k))
    (hGood : 0 < good.card) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p) :
    walshRawPhysicalRouteFuel (oracleUnitPackedLayout x index hp).middleBits k ≤
      4840*(Nat.log 2 x.n+1)^2 := by
  obtain ⟨hM,hOuter⟩ := walshUnitLocatorDim_le (index := index) hp hn hs hpn
  apply walshRawPhysicalRouteFuel_logSq_le hM
  by_cases hk : 0 < k
  · exact ((oracleUnitPackedLayout x index hp).physicalBand_outerBits_lt good hk hGood hFit).le.trans hOuter
  · omega

end APSPResearch

end

/-! ### merged from `OracleWalshPreparedPhysicalLookup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- Build the slice descriptor in scratch before entering the existing raw
lookup. The raw lookup uses the route record's pointer to this descriptor. -/
def walshPreparedPhysicalLookupBody (pPrepare pLookup : ℕ) : Stmt :=
   .call pPrepare ([0,1,2,3,4,5,6,7,8,9,10,11,12].map v) 23 ;;
  .call pLookup ([13,14,15,16,17,18,19,20,21,22].map v) 0

def walshPreparedPhysicalLookupTime (rawTime : ℕ) : ℕ := rawTime+158

theorem walshPreparedPhysicalLookup_meets {lim : Limits} {P : Program}
    {d entry pPrepare pLookup rawTime route base side blocks block bands band stride
      mask normal plane width dst bandWidth gamma xi normalPtr oppositePtr M k midCap routeCtx : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool)
    (he : P[entry]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hp : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hDepth : d < lim.depth)
    (hRoute : route+3 ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBand : μ route = (band : ℤ)) (hMask : μ (route+1) = (mask : ℤ))
    (hNormal : μ (route+2) = (normal : ℤ))
    (hArgs : ∀ a ∈ ([base,side,blocks,block,bands,band,stride,mask,normal,plane,width,bandWidth] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,midCap,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBase : ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) ≤ lim.word)
    (hSlice : ((mask*plane+normal*width : ℕ) : ℤ) ≤ lim.word)
    (hLookup : ∀ out : ℕ → ℤ,
      out dst = ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) →
      out (dst+1) = (bandWidth : ℤ) →
      out (dst+2) = ((mask*plane+normal*width : ℕ) : ℤ) →
      (∀ z, Outside dst 3 z → out z = μ z) →
      Meets lim P pLookup (d+1)
        [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),midCap,
          walshLocatorBitWord right,routeCtx] out rawTime post) :
    Meets lim P entry d
      [route,base,side,blocks,block,bands,stride,plane,width,0,0,dst,bandWidth,
        gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),midCap,
        walshLocatorBitWord right,routeCtx] μ (walshPreparedPhysicalLookupTime rawTime) post := by
  have hPrep := walshPhysicalLookupPrepare_meets (d := d+1) hp hRoute hDst hSpace hBand
    hMask hNormal hArgs hGroup hBlocks hBase hSlice
  have hNat (a : ℕ) (ha : a ∈
      [base,side,blocks,block,bands,band,stride,mask,normal,plane,width,bandWidth]) :
      -lim.word ≤ (a : ℤ) ∧ (a : ℤ) ≤ lim.word := by
    have := hArgs a ha
    omega
  have h1 := hNat base (by simp)
  have h2 := hNat side (by simp)
  have h3 := hNat blocks (by simp)
  have h4 := hNat block (by simp)
  have h5 := hNat bands (by simp)
  have h6 := hNat stride (by simp)
  have h7 := hNat plane (by simp)
  have h8 := hNat width (by simp)
  have h12 := hNat bandWidth (by simp)
  have hBounds (a : ℕ) (ha : a ∈
      [gamma,xi,normalPtr,oppositePtr,M,k,M+k,midCap,routeCtx]) :
      -lim.word ≤ (a : ℤ) ∧ (a : ℤ) ≤ lim.word := by
    have := hLookupArgs a ha
    omega
  have h13 := hBounds gamma (by simp)
  have h14 := hBounds xi (by simp)
  have h15 := hBounds normalPtr (by simp)
  have h16 := hBounds oppositePtr (by simp)
  have h17 := hBounds M (by simp)
  have h18 := hBounds k (by simp)
  have h19 := hBounds (M+k) (by simp)
  have h20 := hBounds midCap (by simp)
  have h22 := hBounds routeCtx (by simp)
  have hRight : -lim.word ≤ walshLocatorBitWord right ∧ walshLocatorBitWord right ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  apply Meets.of_body he
  unfold walshPreparedPhysicalLookupBody walshPreparedPhysicalLookupTime
  light_call hPrep using Nat.cast_add with ret out hFields
  obtain ⟨_,h0,h1,h2,hKeep⟩ := hFields
  exact Ends.callTo (hLookup out h0 h1 h2 hKeep) (fun _ _ h => h)
    (by light_side [Nat.cast_add]) hDepth (by light_time)

/-- The prepared descriptor certifies precisely the base and normal slice
expected by the raw lookup, and its writes preserve the sweep invariant. -/
theorem walshPreparedPhysicalLookup_fields {M k base blocks bands dst : ℕ}
    {good : Finset (WalshBandBlock M k)}
    {μ out : ℕ → ℤ} (right : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal : Fin k → Bool)
    (table : WalshBandTransform ℤ M k)
    (hSweep : WalshPhysicalBandTableLoaded μ
        (walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k) (2^k)
          (finTwoEquiv.symm right).val block.val band.val) good table)
    (hBase : out dst =
      ((base+(((finTwoEquiv.symm right).val*blocks+block.val)*bands+band.val)*
        ((2^M*2^M)*selectorPhysicalBandWidth good) : ℕ) : ℤ))
    (hWidth : out (dst+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : out (dst+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hKeep : ∀ z, Outside dst 3 z → out z = μ z)
    (hSep : Apart
      (walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k) (2^k)
        (finTwoEquiv.symm right).val block.val band.val)
      ((2^M*2^M)*selectorPhysicalBandWidth good) dst 3) :
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M)
      (good.card*2^k) (2^k) (finTwoEquiv.symm right).val block.val band.val
    out dst = (bandBase : ℤ) ∧
    out (dst+1) = (selectorPhysicalBandWidth good : ℤ) ∧
    out (dst+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ) ∧
    WalshPhysicalBandTableLoaded out bandBase good table := by
  intro bandBase
  refine ⟨?_,hWidth,hSlice,walshPhysicalLookupPrepare_preserves_loaded
    hSweep hKeep hSep⟩
  rw [hBase,walshPhysicalLookupPrepare_bandBase]

theorem walshPreparedPhysicalLookupTime_logSq_le {n M k : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1)) :
    walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k) ≤
      4998*(Nat.log 2 n+1)^2 := by
  have hRaw := walshRawPhysicalRouteFuel_logSq_le hM hk
  have hLog : 1 ≤ (Nat.log 2 n+1)^2 := Nat.succ_le_of_lt (by positivity)
  unfold walshPreparedPhysicalLookupTime
  omega

/-- Descriptor preparation is charged to the same certified high-read
incidences as the raw lookup. -/
theorem walshPreparedPhysicalLookupScheduleFuel_saved {J : Type*} (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (M k : J → ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ call ∈ calls, M call ≤ 3*(Nat.log 2 n+1) ∧ k call ≤ 3*(Nat.log 2 n+1)) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ call ∈ calls, (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel
        (M call) (k call)) : ℝ)) ≤
        (159*(C*(4840*(2/Real.log 2)^2)))*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [walshRawPhysicalRouteScheduleFuel_saved (J := J) C hC] with n hBound
  intro calls M k phase localRate hPhase hRate hBits hCount
  calc
    _ ≤ ∑ call ∈ calls, (159 : ℝ)*walshRawPhysicalRouteFuel (M call) (k call) := by
      apply Finset.sum_le_sum
      intro i _
      have hPositive : 1 ≤ walshRawPhysicalRouteFuel (M i) (k i) := by
        unfold walshRawPhysicalRouteFuel
        omega
      exact_mod_cast (show walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel (M i) (k i)) ≤
        159*walshRawPhysicalRouteFuel (M i) (k i) from by
          unfold walshPreparedPhysicalLookupTime
          omega)
    _ = (159 : ℝ)*∑ call ∈ calls, (walshRawPhysicalRouteFuel (M call) (k call) : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBound calls M k phase localRate hPhase hRate hBits hCount)
        (by positivity)

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalRouteDescriptor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Exact ten-word ABI of the routed physical lookup. -/
def walshPhysicalRouteDescriptorWords (M width shiftL shiftR powers leftTable rightTable
    i j lookupCtx : ℕ) : List ℤ :=
  [M,width,shiftL,shiftR,powers,leftTable,rightTable,i,j,lookupCtx]

private def walshPhysicalRouteDescriptorExprs : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10]

def walshPhysicalRouteDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 walshPhysicalRouteDescriptorExprs

def walshPhysicalRouteDescriptorTime : ℕ :=
  selectorArenaEmitTime (v 0) walshPhysicalRouteDescriptorExprs

theorem walshPhysicalRouteDescriptor_meets {lim : Limits} {P : Program}
    {d entry dst M width shiftL shiftR powers leftTable rightTable i j lookupCtx : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some walshPhysicalRouteDescriptorBody)
    (hDst : dst+10 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : ∀ z ∈ walshPhysicalRouteDescriptorWords M width shiftL shiftR powers
      leftTable rightTable i j lookupCtx, |z| ≤ lim.word) :
    Meets lim P entry d [dst,M,width,shiftL,shiftR,powers,leftTable,rightTable,i,j,lookupCtx] μ
      walshPhysicalRouteDescriptorTime (fun _ out =>
        Seg out dst (walshPhysicalRouteDescriptorWords M width shiftL shiftR powers leftTable rightTable
          i j lookupCtx) ∧ SameOutside μ out dst 10) := by
  apply Meets.of_body he
  let words := walshPhysicalRouteDescriptorWords M width shiftL shiftR powers leftTable rightTable
    i j lookupCtx
  let loc := ((dst : ℤ)::words)
  have hBase (mem : ℕ → ℤ) : (v 0).Gives lim ⟨frame loc,mem⟩ (dst : ℤ) := by
    light_side [loc]
  have hLen : walshPhysicalRouteDescriptorExprs.length = words.length := rfl
  have hRoom : dst+0+walshPhysicalRouteDescriptorExprs.length ≤ lim.space := by
    simpa [walshPhysicalRouteDescriptorExprs] using hDst
  unfold walshPhysicalRouteDescriptorBody walshPhysicalRouteDescriptorTime
  refine (selectorArenaEmit_ends loc (v 0) dst 0 walshPhysicalRouteDescriptorExprs words μ
    hLen hRoom hSpace hBase ?_).mono le_rfl ?_
  · intro a ha mem
    have hi : a < 10 := ha
    have hM := hFit M (by simp [walshPhysicalRouteDescriptorWords])
    have hW := hFit width (by simp [walshPhysicalRouteDescriptorWords])
    have hSL := hFit shiftL (by simp [walshPhysicalRouteDescriptorWords])
    have hSR := hFit shiftR (by simp [walshPhysicalRouteDescriptorWords])
    have hP := hFit powers (by simp [walshPhysicalRouteDescriptorWords])
    have hL := hFit leftTable (by simp [walshPhysicalRouteDescriptorWords])
    have hR := hFit rightTable (by simp [walshPhysicalRouteDescriptorWords])
    have hI := hFit i (by simp [walshPhysicalRouteDescriptorWords])
    have hJ := hFit j (by simp [walshPhysicalRouteDescriptorWords])
    have hC := hFit lookupCtx (by simp [walshPhysicalRouteDescriptorWords])
    interval_cases a <;>
      light_side [walshPhysicalRouteDescriptorExprs,walshPhysicalRouteDescriptorWords,loc,words]
  · intro out hout
    simpa [words,walshPhysicalRouteDescriptorExprs] using hout

/-- Read the authenticated packed shifts at the chosen ordinals before
writing any destination words. -/
def walshPhysicalRouteDescriptorFromShiftsBody (pWrite : ℕ) : Stmt :=
  .call pWrite [v 0,v 1,v 2,M (v 3 +' v 8),M (v 4 +' v 9),v 5,v 6,v 7,v 8,v 9,v 10] 0

def walshPhysicalRouteDescriptorFromShiftsTime : ℕ := walshPhysicalRouteDescriptorTime+40

theorem walshPhysicalRouteDescriptorFromShifts_meets {lim : Limits} {P : Program}
    {d entry pWrite dst M shiftTableL shiftTableR powers leftTable rightTable lookupCtx : ℕ}
    {μ : ℕ → ℤ}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (he : P[entry]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hw : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hDepth : d < lim.depth)
    (hDst : dst+10 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ)) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Meets lim P entry d [dst,M,((2^M : ℕ) : ℤ),shiftTableL,shiftTableR,powers,leftTable,rightTable,
      i.val,j.val,lookupCtx] μ walshPhysicalRouteDescriptorFromShiftsTime
      (fun _ out => (∀ a : Fin 10, out (dst+a.val) = fields.get a) ∧
        (∀ a < 10, |out (dst+a)| ≤ lim.word) ∧ SameOutside μ out dst 10) := by
  intro sr tr fields hFit
  have hrL : μ (shiftTableL+i.val) = (sr : ℤ) := hShiftL i
  have hrR : μ (shiftTableR+j.val) = (tr : ℤ) := hShiftR j
  have hLZ : μ ((shiftTableL : ℤ)+(i.val : ℤ)).toNat = (sr : ℤ) := by
    change μ ((shiftTableL+i.val : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hrL
  have hRZ : μ ((shiftTableR : ℤ)+(j.val : ℤ)).toNat = (tr : ℤ) := by
    change μ ((shiftTableR+j.val : ℕ) : ℤ).toNat = _
    simpa only [Int.toNat_natCast] using hrR
  have hSr := hFit sr (by simp [fields,walshPhysicalRouteDescriptorWords])
  have hTr := hFit tr (by simp [fields,walshPhysicalRouteDescriptorWords])
  have hi := i.isLt
  have hj := j.isLt
  have hWrite := walshPhysicalRouteDescriptor_meets (d := d+1) (μ := μ) hw hDst hSpace hFit
  apply Meets.of_body he
  unfold walshPhysicalRouteDescriptorFromShiftsBody walshPhysicalRouteDescriptorFromShiftsTime
  refine Ends.callTo hWrite ?_ ?_ hDepth (by light_time)
  · intro ret out h
    obtain ⟨hSeg,hKeep⟩ := h
    have hFields (a : Fin 10) : out (dst+a.val) = fields.get a :=
      hSeg a.val a.isLt
    refine ⟨hFields,?_,hKeep⟩
    intro a ha
    change |out (dst+a)| ≤ lim.word
    rw [hFields ⟨a,ha⟩]
    exact hFit _ (List.get_mem _ _)
  · light_side [hLZ,hRZ,hrL,hrR]

@[simp] theorem walshPhysicalRouteDescriptorTime_eq : walshPhysicalRouteDescriptorTime = 52 := rfl

@[simp] theorem walshPhysicalRouteDescriptorFromShiftsTime_eq :
    walshPhysicalRouteDescriptorFromShiftsTime = 92 := rfl

/-- Derive fit for every serialized field from the two axis widths,
the shift-list lengths and the address-space bounds of the four pointers. -/
theorem walshPhysicalRouteDescriptorWords_fit
    {lim : Limits} {M powers leftTable rightTable lookupCtx : ℕ}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPowers : powers+M ≤ lim.space)
    (hLeft : leftTable+2^M ≤ lim.space) (hRight : rightTable+2^M ≤ lim.space)
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hL : (shiftsL.length : ℤ) ≤ lim.word) (hR : (shiftsR.length : ℤ) ≤ lim.word) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    ∀ z ∈ walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx,
      |z| ≤ lim.word := by
  intro sr tr z hz
  have hsl : sr < 2^M := (walshWordIndex M _).isLt
  have htl : tr < 2^M := (walshWordIndex M _).isLt
  have hi := i.isLt
  have hj := j.isLt
  simp only [walshPhysicalRouteDescriptorWords,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [abs_of_nonneg (by positivity)] <;> omega

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalLookupRelay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

private def walshPhysicalLookupRelayDescriptorSlots : List ℕ :=
  [22,17,20,23,24,25,26,27,28,29,11]

private def walshPhysicalLookupRelayPreparedSlots : List ℕ := List.range 23

/-- The prepared lookup's existing 23-word ABI is followed by the two
shift-list bases, XOR powers, two ordinal-table bases and two ordinals. -/
def walshPhysicalLookupRelayBody (pDescriptor pPrepared : ℕ) : Stmt :=
  .call pDescriptor (walshPhysicalLookupRelayDescriptorSlots.map v) 30 ;;
  .call pPrepared (walshPhysicalLookupRelayPreparedSlots.map v) 0

def walshPhysicalLookupRelayTime (preparedTime : ℕ) : ℕ :=
  walshPhysicalRouteDescriptorFromShiftsTime+preparedTime+38

def walshSourceRouteRead : Expr :=
  M (v 0 +' k 1) *' v 20

def walshSourceRouteLeft : Expr :=
  v 26 +' ((k 1 -' v 21) *' walshSourceRouteRead)

def walshSourceRouteRight : Expr :=
  v 27 +' (v 21 *' walshSourceRouteRead)

def walshSourceRouteArg (i : ℕ) : Expr :=
  if i = 26 then walshSourceRouteLeft else if i = 27 then walshSourceRouteRight else v i

/-- The decoder has already written the source mask rank at route+1.
Use it to select the active axis's route table before calling the relay. -/
def walshSourceRouteRelayBody (pRelay : ℕ) : Stmt :=
  .call pRelay ((List.range 30).map walshSourceRouteArg) 0

def walshSourceRouteRelayTime (fuel : ℕ) : ℕ := fuel+80

/-- Evaluate the relay argument list at its actual state. Only the two
route-table pointers depend on the decoded mask rank. -/
theorem walshSourceRouteRelayArgs_eval (a : State) :
    ((List.range 30).map walshSourceRouteArg).map (·.val a) =
      (List.range 30).map (fun i =>
        if i = 26 then a.loc 26+(1-a.loc 21)*(a.mem (a.loc 0+1).toNat*a.loc 20)
        else if i = 27 then a.loc 27+a.loc 21*(a.mem (a.loc 0+1).toNat*a.loc 20)
        else a.loc i) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,walshSourceRouteArg]
  split_ifs <;> rfl

theorem walshSourceRouteRelay_meets
    {lim : Limits} {P : Program} {entry pRelay d route width rank leftBase rightBase fuel : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (args : List ℤ) (right : Bool)
    (he : P[entry]? = some (walshSourceRouteRelayBody pRelay))
    (hDepth : d < lim.depth) (hRoute : route+2 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (h0 : frame args 0 = (route : ℤ)) (h20 : frame args 20 = (width : ℤ))
    (h21 : frame args 21 = walshLocatorBitWord right)
    (h26 : frame args 26 = (leftBase : ℤ)) (h27 : frame args 27 = (rightBase : ℤ))
    (hRank : μ (route+1) = (rank : ℤ)) (hRankWord : (rank : ℤ) ≤ lim.word)
    (hWidthWord : (width : ℤ) ≤ lim.word) (hOffset : ((rank*width : ℕ) : ℤ) ≤ lim.word)
    (hLeft : ((leftBase+rank*width : ℕ) : ℤ) ≤ lim.word)
    (hRight : ((rightBase+rank*width : ℕ) : ℤ) ≤ lim.word) :
    let selectedL := if right then leftBase else leftBase+rank*width
    let selectedR := if right then rightBase+rank*width else rightBase
    let forwarded := (List.range 30).map (fun i =>
      if i = 26 then (selectedL : ℤ) else if i = 27 then (selectedR : ℤ) else frame args i)
    Meets lim P pRelay (d+1) forwarded μ fuel post →
    Meets lim P entry d args μ (walshSourceRouteRelayTime fuel) post := by
  intro selectedL selectedR forwarded hRun
  let before : State := ⟨frame args,μ⟩
  have h0' : args[0]?.getD 0 = (route : ℤ) := h0
  have h20' : args[20]?.getD 0 = (width : ℤ) := h20
  have h26' : args[26]?.getD 0 = (leftBase : ℤ) := h26
  have h27' : args[27]?.getD 0 = (rightBase : ℤ) := h27
  have h21' : args[21]?.getD 0 = walshLocatorBitWord right := h21
  have hReadAddr : ((route : ℤ)+1).toNat = route+1 := by omega
  have hReadNonneg : (0 : ℤ) ≤ (route : ℤ)+1 := by omega
  have hSafeL : walshSourceRouteLeft.Gives lim before (selectedL : ℤ) := by
    cases right <;>
      simp [walshSourceRouteLeft,walshSourceRouteRead,before,selectedL,walshLocatorBitWord,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,h0',h20',h21',h26',hReadAddr,hRank,abs_of_nonneg hReadNonneg, abs_le, Limits.Addr,Nat.cast_add,Nat.cast_mul]
      <;> omega
  have hSafeR : walshSourceRouteRight.Gives lim before (selectedR : ℤ) := by
    cases right <;>
      simp [walshSourceRouteRight,walshSourceRouteRead,before,selectedR,walshLocatorBitWord,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,h0',h20',h21',h27',hReadAddr,hRank,abs_of_nonneg hReadNonneg, abs_le, Limits.Addr,Nat.cast_add,Nat.cast_mul]
      <;> omega
  have hSafe : ∀ e ∈ (List.range 30).map walshSourceRouteArg, e.Safe lim before := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    unfold walshSourceRouteArg
    split_ifs <;> first | exact hSafeL.1 | exact hSafeR.1 | trivial
  have hArgs : ((List.range 30).map walshSourceRouteArg).map (·.val before) = forwarded := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, walshSourceRouteArg]
    split_ifs <;> first | exact hSafeL.2 | exact hSafeR.2 | rfl
  have hCost : (((List.range 30).map walshSourceRouteArg).map Expr.cost).sum ≤ 72 := by decide +kernel
  apply Meets.of_body he
  unfold walshSourceRouteRelayBody walshSourceRouteRelayTime
  refine Ends.callTo hRun ?_ ⟨hSafe,hArgs⟩ hDepth (by omega)
  intro ret out h
  change post (frame (setLocal args 0 ret) 0) out
  rw [frame_setLocal, if_pos rfl]
  exact h

private theorem walshPhysicalLookupRelayCallArgs {lim : Limits}
    (loc : ℕ → ℤ) (mem : ℕ → ℤ) (slots : List ℕ) :
    (∀ e ∈ slots.map v, e.Safe lim ⟨loc,mem⟩) ∧
      (slots.map v).map (·.val ⟨loc,mem⟩) = slots.map loc := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    trivial
  · simp [List.map_map,Function.comp_def,Expr.val]

/-- Build the actual route descriptor and execute the prepared lookup.
It is enough for the prepared callback to preserve memory outside its
own three-word lookup descriptor. In particular it preserves the new
route context, the source shift lists, and any disjoint coefficient table. -/
theorem walshPhysicalLookupRelay_meets {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared preparedTime M routeCtx lookupCtx shiftTableL shiftTableR
      powers leftTable rightTable : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (args : List ℤ) (hArgs : args.length = 23)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hDepth : d+1 < lim.depth)
    (hRouteRoom : routeCtx+10 ≤ lim.space) (hLookupRoom : lookupCtx+3 ≤ lim.space)
    (hSep : Apart routeCtx 10 lookupCtx 3)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPowers : powers+M ≤ lim.space)
    (hOrdinalL : leftTable+2^M ≤ lim.space) (hOrdinalR : rightTable+2^M ≤ lim.space)
    (hL : (shiftsL.length : ℤ) ≤ lim.word) (hR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hArgLookup : frame args 11 = (lookupCtx : ℤ))
    (hArgM : frame args 17 = (M : ℤ))
    (hArgWidth : frame args 20 = ((2^M : ℕ) : ℤ))
    (hArgRoute : frame args 22 = (routeCtx : ℤ)) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers
      leftTable rightTable i.val j.val lookupCtx
    (∀ mid : ℕ → ℤ, (∀ a : Fin 10, mid (routeCtx+a.val) = fields.get a) →
      (∀ a < 10, |mid (routeCtx+a)| ≤ lim.word) → SameOutside μ mid routeCtx 10 →
      Meets lim P pPrepared (d+1) args mid preparedTime
        (fun ret out => post ret out ∧ SameOutside mid out lookupCtx 3)) →
    Meets lim P entry d
      (args ++ ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ))
      μ (walshPhysicalLookupRelayTime preparedTime) (fun ret out =>
        post ret out ∧ (∀ a : Fin 10, out (routeCtx+a.val) = fields.get a) ∧
        (∀ a < 10, |out (routeCtx+a)| ≤ lim.word) ∧
        ∀ z, Outside routeCtx 10 z → Outside lookupCtx 3 z → out z = μ z) := by
  intro sr tr fields hPrepared
  let extra : List ℤ := [shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val]
  let loc := args++extra
  have hFit := walshPhysicalRouteDescriptorWords_fit shiftsL shiftsR i j
    hSpace hPowers hOrdinalL hOrdinalR hLookupRoom hL hR
  have hFirst := walshPhysicalRouteDescriptorFromShifts_meets (d := d+1) shiftsL shiftsR i j
    hDescriptor hWrite (by omega) hRouteRoom hSpace hLRegion hRRegion hShiftL hShiftR hFit
  have ha (k : ℕ) (hk : k < 23) : frame loc k = frame args k := by
    have hi : k < args.length := hArgs ▸ hk
    simp only [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hi,ite_true]
  have hx (k : ℕ) : frame loc (23+k) = frame extra k := by
    have h23 : 23 ≤ 23+k := by omega
    simp [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hArgs,show ¬ 23+k < 23 by omega]
  have hDescriptorArgs : walshPhysicalLookupRelayDescriptorSlots.map (frame loc) =
      ([routeCtx,M,((2^M : ℕ) : ℤ),shiftTableL,shiftTableR,powers,leftTable,rightTable,
        i.val,j.val,lookupCtx] : List ℤ) := by
    simp only [walshPhysicalLookupRelayDescriptorSlots,List.map_cons,List.map_nil]
    rw [ha 22 (by decide),ha 17 (by decide),ha 20 (by decide),ha 11 (by decide),
      hArgRoute,hArgM,hArgWidth,hArgLookup]
    change ([routeCtx,M,((2^M : ℕ) : ℤ),frame loc (23+0),frame loc (23+1),frame loc (23+2),
      frame loc (23+3),frame loc (23+4),frame loc (23+5),frame loc (23+6),lookupCtx] : List ℤ) = _
    rw [hx,hx,hx,hx,hx,hx,hx]
    rfl
  have hPreparedArgs (r : ℤ) :
      walshPhysicalLookupRelayPreparedSlots.map (frame (setLocal loc 30 r)) = args := by
    have hMap : walshPhysicalLookupRelayPreparedSlots.map (frame (setLocal loc 30 r)) =
        walshPhysicalLookupRelayPreparedSlots.map (frame args) := by
      apply List.map_congr_left
      intro k hk
      have hk' : k < 23 := List.mem_range.mp hk
      rw [frame_setLocal,if_neg (by omega),ha k hk']
    rw [hMap]
    apply List.ext_getElem
    · simp [walshPhysicalLookupRelayPreparedSlots,hArgs]
    · intro a h1 h2
      simp [walshPhysicalLookupRelayPreparedSlots,frame,List.getD_eq_getElem?_getD,h2]
  have hCost (slots : List ℕ) : ((slots.map v).map Expr.cost).sum = slots.length := by
    induction slots with
    | nil => rfl
    | cons a slots ih =>
      change 1+((slots.map v).map Expr.cost).sum = slots.length+1
      rw [ih,Nat.add_comm]
  apply Meets.of_body he
  unfold walshPhysicalLookupRelayBody walshPhysicalLookupRelayTime
  refine Ends.callToThen hFirst ?_ ?_ (by omega) ?_
  · intro ret mid hPost
    obtain ⟨hFields,hWords,hKeep⟩ := hPost
    refine Ends.callTo (hPrepared mid hFields hWords hKeep) ?_ ?_ (by omega) ?_
    · intro r out hOut
      obtain ⟨hPost,hFinish⟩ := hOut
      have hSaved (a : ℕ) (ha : a < 10) : out (routeCtx+a) = mid (routeCtx+a) := by
        apply hFinish
        unfold Apart at hSep
        unfold Outside
        omega
      refine ⟨?_,fun a => (hSaved _ a.isLt).trans (hFields a),
        fun a ha => by simpa only [hSaved a ha] using hWords a ha,
        fun z hr hl => (hFinish z hl).trans (hKeep z hr)⟩
      change post (frame (setLocal (setLocal loc 30 ret) 0 r) 0) out
      rw [frame_setLocal,if_pos (rfl : (0 : ℕ) = 0)]
      exact hPost
    · simpa only [hPreparedArgs] using walshPhysicalLookupRelayCallArgs
        (lim := lim) (frame (setLocal loc 30 ret)) mid walshPhysicalLookupRelayPreparedSlots
    · simp only [hCost,walshPhysicalLookupRelayPreparedSlots,List.length_range,
        walshPhysicalLookupRelayDescriptorSlots,List.length_cons,List.length_nil]
      omega
  · simpa only [hDescriptorArgs] using walshPhysicalLookupRelayCallArgs
      (lim := lim) (frame loc) μ walshPhysicalLookupRelayDescriptorSlots
  · simp only [hCost,walshPhysicalLookupRelayDescriptorSlots,List.length_cons,List.length_nil]
    omega

/-- The checked prepared lookup satisfies the relay callback's memory
frame whenever the raw lookup is read-only. -/
theorem walshPreparedPhysicalLookup_readOnly_meets {lim : Limits} {P : Program}
    {d entry pPrepare pLookup rawTime route base side blocks block bands band stride
      mask normal plane width dst bandWidth gamma xi normalPtr oppositePtr M k midCap routeCtx : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool)
    (he : P[entry]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hp : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hDepth : d < lim.depth)
    (hRoute : route+3 ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBand : μ route = (band : ℤ)) (hMask : μ (route+1) = (mask : ℤ))
    (hNormal : μ (route+2) = (normal : ℤ))
    (hArgs : ∀ a ∈ ([base,side,blocks,block,bands,band,stride,mask,normal,plane,width,bandWidth] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,midCap,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBase : ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) ≤ lim.word)
    (hSlice : ((mask*plane+normal*width : ℕ) : ℤ) ≤ lim.word)
    (hLookup : ∀ out : ℕ → ℤ,
      out dst = ((base+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) →
      out (dst+1) = (bandWidth : ℤ) →
      out (dst+2) = ((mask*plane+normal*width : ℕ) : ℤ) →
      (∀ z, Outside dst 3 z → out z = μ z) →
      Meets lim P pLookup (d+1)
        [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),midCap,
          walshLocatorBitWord right,routeCtx] out rawTime (fun ret final => post ret final ∧ final = out)) :
    Meets lim P entry d
      [route,base,side,blocks,block,bands,stride,plane,width,0,0,dst,bandWidth,
        gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),midCap,
        walshLocatorBitWord right,routeCtx] μ (walshPreparedPhysicalLookupTime rawTime) (fun ret out =>
        post ret out ∧ SameOutside μ out dst 3) := by
  apply walshPreparedPhysicalLookup_meets right he hp hDepth hRoute hDst hSpace hOne
    hBand hMask hNormal hArgs hLookupArgs hGroup hBlocks hBase hSlice
  intro mid h0 h1 h2 hKeep
  refine (hLookup mid h0 h1 h2 hKeep).mono le_rfl ?_
  intro ret out ⟨hRet,rfl⟩
  exact ⟨hRet,hKeep⟩

/-- Fixed relay overhead is paid once per physical coefficient lookup. -/
theorem walshPhysicalLookupRelayTime_logSq_le {n M k : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1)) :
    walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)) ≤
      5128*(Nat.log 2 n+1)^2 := by
  have hPrepared := walshPreparedPhysicalLookupTime_logSq_le hM hk
  have hLog : 1 ≤ (Nat.log 2 n+1)^2 := Nat.succ_le_of_lt (by positivity)
  unfold walshPhysicalLookupRelayTime
  simp only [walshPhysicalRouteDescriptorFromShiftsTime_eq]
  omega

/-- A shared table or caller context survives the relay when its full
region is disjoint from both descriptor destinations. -/
theorem walshPhysicalLookupRelay_regionFrame
    {μ out : ℕ → ℤ} {routeCtx lookupCtx base len : ℕ}
    (hFrame : ∀ z, Outside routeCtx 10 z → Outside lookupCtx 3 z → out z = μ z)
    (hRouteSep : Apart base len routeCtx 10) (hLookupSep : Apart base len lookupCtx 3) :
    ∀ a < len, out (base+a) = μ (base+a) := by
  intro a ha
  apply hFrame <;> unfold Outside
  · unfold Apart at hRouteSep; omega
  · unfold Apart at hLookupSep; omega

/-- In particular the authenticated physical coefficient table survives
both descriptor writers unchanged. -/
theorem walshPhysicalLookupRelay_preservesTableOf
    {M k routeCtx lookupCtx base : ℕ} {μ out : ℕ → ℤ}
    {good : Finset (WalshBandBlock M k)} {order : ↥good ≃ Fin good.card} {table : WalshBandTransform ℤ M k}
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hFrame : ∀ z, Outside routeCtx 10 z → Outside lookupCtx 3 z → out z = μ z)
    (hRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hLookupSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    WalshPhysicalBandTableLoadedOf out base order table := by
  intro Q normal freq middle
  let W := selectorPhysicalBandWidth good
  let r := (walshMiddleLayout M middle).val
  let u := (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val
  have hr : r < 2^M*2^M := (walshMiddleLayout M middle).isLt
  have hu : u < W := (selectorPhysicalSuffixRankOf order (Q,normal,freq)).isLt
  have hAddr : r*W+u < (2^M*2^M)*W := calc
    _ < r*W+W := Nat.add_lt_add_left hu _
    _ = (r+1)*W := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  have hh := walshPhysicalLookupRelay_regionFrame hFrame hRouteSep hLookupSep (r*W+u) hAddr
  exact (by simpa only [walshPhysicalBandCellOf,Nat.add_assoc] using hh :
    out (walshPhysicalBandCellOf base order Q normal freq middle) =
      μ (walshPhysicalBandCellOf base order Q normal freq middle)).trans
    (hLoaded Q normal freq middle)

theorem walshPhysicalLookupRelay_preservesTable
    {M k routeCtx lookupCtx base : ℕ} {μ out : ℕ → ℤ}
    {good : Finset (WalshBandBlock M k)} {table : WalshBandTransform ℤ M k}
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hFrame : ∀ z, Outside routeCtx 10 z → Outside lookupCtx 3 z → out z = μ z)
    (hRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hLookupSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    WalshPhysicalBandTableLoaded out base good table :=
  walshPhysicalLookupRelay_preservesTableOf
    (order := selectorPhysicalGoodRank good) hLoaded hFrame hRouteSep hLookupSep

/-- The exact sum of full relay charges fits the saved high-read phase.
The additional 130 steps are paid once per authenticated incidence. -/
theorem walshPhysicalLookupRelayScheduleFuel_saved {J : Type*} (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (M k : J → ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ call ∈ calls, M call ≤ 3*(Nat.log 2 n+1) ∧ k call ≤ 3*(Nat.log 2 n+1)) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ call ∈ calls, (walshPhysicalLookupRelayTime
        (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel
          (M call) (k call))) : ℝ)) ≤
        (159*(C*(4840*(2/Real.log 2)^2))+130*C)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let F : ℝ := 159*(C*(4840*(2/Real.log 2)^2))
  filter_upwards [walshPreparedPhysicalLookupScheduleFuel_saved (J := J) C hC,
    eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro calls M k phase localRate hPhase hRate hBits hCount
  let rate := savedHighSparsePerTrialReadExponent phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : savedHighSparseIncidenceExponent phase localRate ≤ rate := by
    simpa using savedHighSparseIncidenceExponent_le_read phase localRate 0 hPhase hRate (by norm_num)
  have hCard : (calls.card : ℝ) ≤ C*(n : ℝ)^rate :=
    hCount.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hExp) hC)
  have hexact (t : ℕ) : (walshPhysicalLookupRelayTime t : ℝ) = t+130 := by
    unfold walshPhysicalLookupRelayTime
    rw [walshPhysicalRouteDescriptorFromShiftsTime_eq]
    push_cast
    ring
  calc
    _ = (∑ call ∈ calls, (walshPreparedPhysicalLookupTime
        (walshRawPhysicalRouteFuel (M call) (k call)) : ℝ)) + (calls.card : ℝ)*130 := by
      simp only [hexact,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ F*(n : ℝ)^rate+(C*(n : ℝ)^rate)*130 :=
      add_le_add (hBound calls M k phase localRate hPhase hRate hBits hCount)
        (mul_le_mul_of_nonneg_right hCard (by norm_num))
    _ = _ := by unfold F rate; ring

/-- The mask and normal fields already emitted by the sorted native band
router are also the fields selected by a supported raw normal word. -/
theorem walshPhysicalLookupRelay_nativeSlice {M k route : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (suffix : SelectorPhysicalSuffix good)
    (bits : (Fin M → Bool) × (Fin k → Bool))
    (hMask : μ (route+1) = ((selectorPhysicalGoodRank good suffix.1).val : ℤ))
    (hNormal : μ (route+2) = ((walshWordIndex k suffix.2.1).val : ℤ)) :
    let normal := (alignedHalfWords suffix.2.1 bits).1 ∘
      (binaryLocatorIndex M k suffix.1.val).symm
    ∃ hc : (alignedNormalPrivate normal).card = M,
      ∃ hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good,
        let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
        let bit := fun a : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr a)) = 1)
        Q = suffix.1 ∧ bit = suffix.2.1 ∧
        μ (route+1) = ((selectorPhysicalGoodRank good Q).val : ℤ) ∧
        μ (route+2) = ((walshWordIndex k bit).val : ℤ) := by
  intro normal
  have hset : alignedNormalPrivate normal = suffix.1.val.val := by
    let e := binaryLocatorIndex M k suffix.1.val
    ext z
    obtain ⟨a,rfl⟩ := e.surjective z
    have heq : e.symm (e a) = a := e.symm_apply_apply a
    change e a ∈ alignedNormalPrivate normal ↔ e a ∈ suffix.1.val.val
    simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((alignedHalfWords suffix.2.1 bits).1 (e.symm (e a)) = 2 ∨
      (alignedHalfWords suffix.2.1 bits).1 (e.symm (e a)) = 3) ↔ _
    rw [heq]
    cases a with
    | inl t =>
      have ht : e (.inl t) ∈ suffix.1.val.val := binaryLocatorIndex_left M k suffix.1.val t
      cases ht' : bits.1 t <;> simp [alignedHalfWords,ht',ht]
    | inr t =>
      have ht : e (.inr t) ∉ suffix.1.val.val := binaryLocatorIndex_right M k suffix.1.val t
      cases ht' : suffix.2.1 t <;> simp [alignedHalfWords,ht',ht]
  have hc : (alignedNormalPrivate normal).card = M := hset ▸ suffix.1.val.property
  have hQ : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = suffix.1.val :=
    Subtype.ext hset
  have hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good := hQ ▸ suffix.1.property
  let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
  have hq : Q = suffix.1 := Subtype.ext hQ
  let bit := fun a : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr a)) = 1)
  have hbit : bit = suffix.2.1 := by
    funext a
    change decide (normal (binaryLocatorIndex M k Q.val (.inr a)) = 1) = _
    rw [hq]
    unfold normal
    simp only [Function.comp_apply,Equiv.symm_apply_apply,alignedHalfWords,Sum.elim_inr]
    cases suffix.2.1 a <;> decide
  refine ⟨hc,hgood,hq,hbit,?_,?_⟩
  · change μ (route+1) = ((selectorPhysicalGoodRank good Q).val : ℤ)
    simpa only [hq] using hMask
  · change μ (route+2) = ((walshWordIndex k bit).val : ℤ)
    simpa only [hbit] using hNormal

/-- The sorted normal slice fits within a physical band, and its two
decoded ranks fit whenever the complete band width does. -/
theorem walshPhysicalNativeSliceOf_lt {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (Q : ↥good) (normal : Fin k → Bool) :
    (order Q).val*4^k+(walshWordIndex k normal).val*2^k <
      selectorPhysicalBandWidth good := by
  have hMask := (order Q).isLt
  have hNormal := (walshWordIndex k normal).isLt
  have hNext := Nat.mul_le_mul_right (4^k) (Nat.succ_le_of_lt hMask)
  rw [Nat.succ_mul] at hNext
  have hSlice := Nat.mul_lt_mul_of_pos_right hNormal (by positivity : 0 < 2^k)
  rw [← show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k] at hSlice
  unfold selectorPhysicalBandWidth
  omega

theorem walshPhysicalNativeSlice_lt {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (normal : Fin k → Bool) :
    (selectorPhysicalGoodRank good Q).val*4^k+(walshWordIndex k normal).val*2^k <
      selectorPhysicalBandWidth good :=
  walshPhysicalNativeSliceOf_lt good (selectorPhysicalGoodRank good) Q normal

/-- Every accepted normal word determines its own sorted suffix. The
frequency does not affect the normal slice. -/
def walshAcceptedNormalSuffix {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) : SelectorPhysicalSuffix good :=
  let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩
  (Q,(fun j => decide (normal (binaryLocatorIndex M k Q.val (.inr j)) = 1)),frequency)

theorem walshAcceptedNormalSuffix_word {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let e := binaryLocatorIndex M k suffix.1.val
    let bits := (fun j : Fin M => decide (normal (e (.inl j)) = 3),frequency)
    normal = (alignedHalfWords suffix.2.1 bits).1 ∘ e.symm := by
  intro suffix e bits
  funext z
  obtain ⟨i,rfl⟩ := e.surjective z
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases i with
  | inl j =>
    have hm := binaryLocatorIndex_left M k suffix.1.val j
    change e (.inl j) ∈ alignedNormalPrivate normal at hm
    have h := (Finset.mem_filter.mp hm).2
    change normal (e (.inl j)) = 2 ∨ normal (e (.inl j)) = 3 at h
    change normal (e (.inl j)) = (if decide (normal (e (.inl j)) = 3) then 3 else 2)
    rcases h with h | h <;> simp [h]
  | inr j =>
    have hm := binaryLocatorIndex_right M k suffix.1.val j
    change e (.inr j) ∉ alignedNormalPrivate normal at hm
    have h : ¬(normal (e (.inr j)) = 2 ∨ normal (e (.inr j)) = 3) :=
      fun hh => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change normal (e (.inr j)) = (if decide (normal (e (.inr j)) = 1) then 1 else 0)
    revert h
    generalize normal (e (.inr j)) = a
    fin_cases a <;> decide

/-- A route rank formed from the accepted suffix decodes to that same
suffix, independently of the physical band ordinal. -/
theorem walshAcceptedNormalSuffix_rankOf {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card)
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (band : ℕ) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let width := selectorPhysicalBandWidth good
    let index := selectorPhysicalSuffixRankOf order suffix
    let rank := band*width+index.val
    rank/width = band ∧
      (selectorPhysicalSuffixRankOf order).symm
        ⟨rank%width,Nat.mod_lt _ (Nat.zero_lt_of_lt index.isLt)⟩ = suffix := by
  intro suffix width index rank
  have hi : index.val < width := index.isLt
  have hw := Nat.zero_lt_of_lt hi
  have hm : rank%width = index.val := by
    simp [rank,Nat.add_mod,Nat.mod_eq_of_lt hi]
  have hd : rank/width = band := by
    have h := Nat.mod_add_div rank width
    rw [hm] at h
    have hProduct : width*(rank/width) = width*band := Nat.add_left_cancel
      (show index.val+width*(rank/width) = index.val+width*band by
        simpa only [rank,Nat.mul_comm band width,Nat.add_comm (width*band)] using h)
    exact Nat.eq_of_mul_eq_mul_left hw hProduct
  refine ⟨hd,?_⟩
  rw [show (⟨rank%width,Nat.mod_lt _ hw⟩ : Fin width) = index by exact Fin.ext hm]
  exact (selectorPhysicalSuffixRankOf order).symm_apply_apply suffix

theorem walshAcceptedNormalSuffix_rank {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (band : ℕ) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let width := selectorPhysicalBandWidth good
    let index := selectorPhysicalSortedSuffixRank good suffix
    let rank := band*width+index.val
    rank/width = band ∧
      (selectorPhysicalSortedSuffixRank good).symm
        ⟨rank%width,Nat.mod_lt _ (Nat.zero_lt_of_lt index.isLt)⟩ = suffix :=
  walshAcceptedNormalSuffix_rankOf good (selectorPhysicalGoodRank good) normal hc hg frequency band

theorem walshAcceptedNormalSuffix_rank_val {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    (selectorPhysicalSortedSuffixRank good suffix).val =
      (selectorPhysicalGoodRank good suffix.1).val*4^k+
        (walshWordIndex k suffix.2.1).val*2^k+(walshWordIndex k frequency).val := by
  intro suffix
  rw [selectorPhysicalSortedSuffixRank_val,← selectorPhysicalGoodRank_val]
  rfl

/-- The physical relay preserves the weighted reader’s protected prefix
when both descriptor writes lie beyond it. -/
theorem walshPhysicalLookupRelay_kept_meets {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared preparedTime M routeCtx lookupCtx shiftTableL shiftTableR
      powers leftTable rightTable fr : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (args : List ℤ) (hArgs : args.length = 23)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hDepth : d+1 < lim.depth)
    (hRouteRoom : routeCtx+10 ≤ lim.space) (hLookupRoom : lookupCtx+3 ≤ lim.space)
    (hSep : Apart routeCtx 10 lookupCtx 3) (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPowers : powers+M ≤ lim.space)
    (hOrdinalL : leftTable+2^M ≤ lim.space) (hOrdinalR : rightTable+2^M ≤ lim.space)
    (hL : (shiftsL.length : ℤ) ≤ lim.word) (hR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hArgLookup : frame args 11 = (lookupCtx : ℤ))
    (hArgM : frame args 17 = (M : ℤ))
    (hArgWidth : frame args 20 = ((2^M : ℕ) : ℤ))
    (hArgRoute : frame args 22 = (routeCtx : ℤ)) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers
      leftTable rightTable i.val j.val lookupCtx
    (∀ mid : ℕ → ℤ, (∀ a : Fin 10, mid (routeCtx+a.val) = fields.get a) →
      (∀ a < 10, |mid (routeCtx+a)| ≤ lim.word) → SameOutside μ mid routeCtx 10 →
      Meets lim P pPrepared (d+1) args mid preparedTime
        (fun ret out => post ret out ∧ SameOutside mid out lookupCtx 3)) →
    Meets lim P entry d
      (args ++ ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ))
      μ (walshPhysicalLookupRelayTime preparedTime) (fun ret out =>
        post ret out ∧ Kept μ out fr) := by
  intro sr tr fields hPrepared
  refine (walshPhysicalLookupRelay_meets args hArgs shiftsL shiftsR i j
    he hDescriptor hWrite hDepth hRouteRoom hLookupRoom hSep hSpace hPowers hOrdinalL hOrdinalR
    hL hR hLRegion hRRegion hShiftL hShiftR hArgLookup hArgM hArgWidth hArgRoute
    hPrepared).mono le_rfl ?_
  intro ret out ⟨hRet,_,_,hFrame⟩
  exact ⟨hRet,fun z hz => hFrame z (Or.inl (hz.trans_le hRouteFr))
    (Or.inl (hz.trans_le hLookupFr))⟩

/-- The prepared stage constructs the physical slice and reads it with
the fixed raw locator program. -/
theorem walshPreparedPhysicalLookup_bandOf_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) 
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+4 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,plane,width,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ lookupCtx ∧ oppositePtr+(M+k) ≤ lookupCtx ∧
      gamma+M*(M+k) ≤ lookupCtx ∧ xi+k*(M+k) ≤ lookupCtx ∧ powers+M ≤ lookupCtx ∧
      leftTable+2^M ≤ lookupCtx ∧ rightTable+2^M ≤ lookupCtx)
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val
    let fields := ([M,((2^M : ℕ) : ℤ),sr,tr,powers,leftTable,rightTable,i.val,j.val,lookupCtx] : List ℤ)
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    (∀ offset : Fin 10, μ (routeCtx+offset.val) = fields.get offset) →
    ∀ (mask normalRank : ℕ),
    μ (route+1) = (mask : ℤ) → μ (route+2) = (normalRank : ℤ) →
    mask*plane+normalRank*width =
      (order Q).val*4^k+(walshWordIndex k bit).val*2^k →
    (∀ a ∈ ([mask,normalRank] : List ℕ), (a : ℤ) ≤ lim.word) →
    ((mask*plane+normalRank*width : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d [route,arena,side,blocks,block,bands,stride,plane,width,0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] μ
      (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        SameOutside μ out lookupCtx 3) := by
  intro s t sr tr fields Q bit hFields mask normalRank hMask hNormalRank hSlice hRanks hSliceFit
  have hBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,mask,normalRank,plane,width,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a
    all_goals first | (apply hArgBounds; solve | simp) | (apply hRanks; solve | simp)
  have hBaseFit : ((arena+((side*blocks+block)*bands+band)*stride : ℕ) : ℤ) ≤ lim.word := by
    rw [← hBandBase]
    exact (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hRegion)).trans hSpace
  refine walshPreparedPhysicalLookup_readOnly_meets right he hPrepare (by omega) hRoute hLookup
    hSpace (by omega) hBand hMask hNormalRank hBounds hLookupArgs hGroup hBlocks hBaseFit hSliceFit ?_
  intro mid hBase hWidth hSlice' hKeep
  have pref (a : ℕ) (ha : a < lookupCtx) : mid a = μ a := hKeep _ (Or.inl ha)
  obtain ⟨hn,ho,hg',hx',hp,hl,hr⟩ := hReadPrefix
  have hN' (a : Fin (M+k)) : mid (normalPtr+a.val) = ((normal a).val : ℤ) :=
    (pref _ (by have := a.isLt; omega)).trans (hN a)
  have hO' (a : Fin (M+k)) : mid (oppositePtr+a.val) = ((opposite a).val : ℤ) :=
    (pref _ (by have := a.isLt; omega)).trans (hO a)
  have hΓ' (a : Fin M) (b : Fin (M+k)) :
      mid (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΓ a b)
  have hΞ' (a : Fin k) (b : Fin (M+k)) :
      mid (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΞ a b)
  have hLeft' : WalshTranslationTableLoaded mid leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift) := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift) := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hRouteEq (i : ℕ) (hi : i < 10) : mid (routeCtx+i) = μ (routeCtx+i) :=
    hKeep _ (by unfold Apart at hRouteSep; unfold Outside; omega)
  have hLoaded' := walshPhysicalLookupPrepare_preserves_loadedOf hLoaded hKeep hTableSep
  have hRun := walshRawPhysicalBandLookupOf_meets right good order table Γ Ξ normal opposite QL QR
    shiftsL shiftsR i j capL capR hc hgood hLookupCode hRank hRow hContext hRouteCode hx hg hSink
    (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    (fun r hr => (pref _ (by omega)).trans (hPowers r hr)) hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    (fun r hr => by rw [hRouteEq r hr]; exact hRouteFit r hr) hRegion
    (by rwa [← hBandBase] at hBase) hWidth hLoaded' hValue
    (fun r => (hRouteEq r.val r.isLt).trans (hFields r))
    (by rwa [hSlice] at hSlice')
  exact hRun.mono le_rfl (fun _ _ hh => ⟨hh.1,hh.2⟩)

theorem walshPreparedPhysicalLookup_band_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+4 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,plane,width,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ lookupCtx ∧ oppositePtr+(M+k) ≤ lookupCtx ∧
      gamma+M*(M+k) ≤ lookupCtx ∧ xi+k*(M+k) ≤ lookupCtx ∧ powers+M ≤ lookupCtx ∧
      leftTable+2^M ≤ lookupCtx ∧ rightTable+2^M ≤ lookupCtx)
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val
    let fields := ([M,((2^M : ℕ) : ℤ),sr,tr,powers,leftTable,rightTable,i.val,j.val,lookupCtx] : List ℤ)
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    (∀ offset : Fin 10, μ (routeCtx+offset.val) = fields.get offset) →
    ∀ (mask normalRank : ℕ),
    μ (route+1) = (mask : ℤ) → μ (route+2) = (normalRank : ℤ) →
    mask*plane+normalRank*width =
      (selectorPhysicalGoodRank good Q).val*4^k+(walshWordIndex k bit).val*2^k →
    (∀ a ∈ ([mask,normalRank] : List ℕ), (a : ℤ) ≤ lim.word) →
    ((mask*plane+normalRank*width : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d [route,arena,side,blocks,block,bands,stride,plane,width,0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] μ
      (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        SameOutside μ out lookupCtx 3) :=
  walshPreparedPhysicalLookup_bandOf_meets right good (selectorPhysicalGoodRank good)
    table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood he hPrepare
    hLookupCode hRank hRow hContext hRouteCode hx hg hSink hDepth hN hO hΓ hΞ hNormal hOpp
    hGamma hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft hRight hLookup hRouteRegion hRouteFit hRegion hLoaded hValue hRoute hBand
    hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix hRouteSep hTableSep

/-- Construct both physical descriptors and read the masked coefficient
using the original locator arguments. -/
theorem walshPhysicalLookupRelay_bandOf_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) 
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+5 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,plane,width,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    ∀ (mask normalRank : ℕ),
    μ (route+1) = (mask : ℤ) → μ (route+2) = (normalRank : ℤ) →
    mask*plane+normalRank*width =
      (order Q).val*4^k+(walshWordIndex k bit).val*2^k →
    (∀ a ∈ ([mask,normalRank] : List ℕ), (a : ℤ) ≤ lim.word) →
    ((mask*plane+normalRank*width : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,plane,width,0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ)) μ
      (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) := by
  intro s t Q bit mask normalRank hMask hNormalRank hSlice hRanks hSliceFit
  let args : List ℤ := [route,arena,side,blocks,block,bands,stride,plane,width,0,0,lookupCtx,
    selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
    ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx]
  refine walshPhysicalLookupRelay_kept_meets args rfl shiftsL shiftsR i j he hDescriptor hWrite
    (by omega) hRouteRegion hLookup hRouteSep hRouteFr hLookupFr hSpace hPowersRegion
    hLeftRegion hRightRegion hLenL hLenR hShiftLRegion hShiftRRegion hShiftL hShiftR
    rfl rfl rfl rfl ?_
  intro mid hFields hFits hKeep
  have pref (a : ℕ) (ha : a < routeCtx) : mid a = μ a := hKeep _ (Or.inl ha)
  have hRouteData (a : ℕ) (ha : a < 3) : mid (route+a) = μ (route+a) :=
    hKeep _ (by unfold Apart at hRouteDataSep; unfold Outside; omega)
  have hpref (a : ℕ) (ha : a ≤ min lookupCtx routeCtx) : a ≤ lookupCtx ∧ a ≤ routeCtx :=
    Nat.le_min.mp ha
  obtain ⟨hn,ho,hg',hx',hp,hl,hr⟩ := hReadPrefix
  have hN' (a : Fin (M+k)) : mid (normalPtr+a.val) = ((normal a).val : ℤ) := by
    have h := (hpref _ hn).2
    exact (pref _ (by have := a.isLt; omega)).trans (hN a)
  have hO' (a : Fin (M+k)) : mid (oppositePtr+a.val) = ((opposite a).val : ℤ) := by
    have h := (hpref _ ho).2
    exact (pref _ (by have := a.isLt; omega)).trans (hO a)
  have hΓ' (a : Fin M) (b : Fin (M+k)) :
      mid (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have h := (hpref _ hg').2
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΓ a b)
  have hΞ' (a : Fin k) (b : Fin (M+k)) :
      mid (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have h := (hpref _ hx').2
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΞ a b)
  have hLeft' : WalshTranslationTableLoaded mid leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift) := by
    intro word
    have h := (hpref _ hl).2
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift) := by
    intro word
    have h := (hpref _ hr).2
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hLoaded' : WalshPhysicalBandTableLoadedOf mid base order table :=
    walshPhysicalLookupRelay_preservesTableOf hLoaded (fun z h _ => hKeep z h) hTableRouteSep hTableSep
  have hBand' : mid route = (band : ℤ) :=
    (by simpa using hRouteData 0 (by decide) : mid route = μ route).trans hBand
  exact walshPreparedPhysicalLookup_bandOf_meets right good order table Γ Ξ normal opposite QL QR
    shiftsL shiftsR i j capL capR hc hgood hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour
    hInnerPow hOuterPow (fun r h => (pref _ (by have := (hpref _ hp).2; omega)).trans (hPowers r h))
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    hFits hRegion hLoaded' hValue hRoute hBand' hBandBase hArgBounds hLookupArgs hGroup hBlocks
    ⟨(hpref _ hn).1,(hpref _ ho).1,(hpref _ hg').1,(hpref _ hx').1,
      (hpref _ hp).1,(hpref _ hl).1,(hpref _ hr).1⟩
    hRouteSep hTableSep hFields mask normalRank ((hRouteData 1 (by decide)).trans hMask)
    ((hRouteData 2 (by decide)).trans hNormalRank) hSlice hRanks hSliceFit

theorem walshPhysicalLookupRelay_band_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+5 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,plane,width,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩
    let bit := fun r : Fin k => decide (normal (binaryLocatorIndex M k Q.val (.inr r)) = 1)
    ∀ (mask normalRank : ℕ),
    μ (route+1) = (mask : ℤ) → μ (route+2) = (normalRank : ℤ) →
    mask*plane+normalRank*width =
      (selectorPhysicalGoodRank good Q).val*4^k+(walshWordIndex k bit).val*2^k →
    (∀ a ∈ ([mask,normalRank] : List ℕ), (a : ℤ) ≤ lim.word) →
    ((mask*plane+normalRank*width : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,plane,width,0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ)) μ
      (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) :=
  walshPhysicalLookupRelay_bandOf_meets right good (selectorPhysicalGoodRank good)
    table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood he hDescriptor
    hWrite hPrepared hPrepare hLookupCode hRank hRow hContext hRouteCode hx hg hSink hDepth hN
    hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion
    hLeftRegion hRightRegion hLenL hLenR hLeft hRight hLookup hRouteRegion hRegion hLoaded
    hValue hRoute hBand hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL
    hShiftR hRouteSep hTableSep

/-- Read a band using the routed native slice. The router’s two rank
fields determine the exact affine slice and its word bounds. -/
theorem walshPhysicalLookupRelay_acceptedBandOf_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+5 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    μ (route+1) = ((order suffix.1).val : ℤ) →
    μ (route+2) = ((walshWordIndex k suffix.2.1).val : ℤ) →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ)) μ
      (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) := by
  intro suffix hMask hNormalRank s t
  have hWidth := hArgBounds (selectorPhysicalBandWidth good) (by simp)
  have hSlice := walshPhysicalNativeSliceOf_lt good order suffix.1 suffix.2.1
  have hMaskBound : (order suffix.1).val ≤
      (order suffix.1).val*4^k := Nat.le_mul_of_pos_right _ (by positivity)
  have hRankBound : (walshWordIndex k suffix.2.1).val ≤
      (walshWordIndex k suffix.2.1).val*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  have hRanks : ∀ a ∈ ([(order suffix.1).val,
      (walshWordIndex k suffix.2.1).val] : List ℕ), (a : ℤ) ≤ lim.word := by
    intro a ha
    have ha' : a ≤ selectorPhysicalBandWidth good := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> omega
    exact (Nat.cast_le.mpr ha').trans hWidth
  refine walshPhysicalLookupRelay_bandOf_meets right good order table Γ Ξ normal opposite QL QR
    shiftsL shiftsR i j capL capR hc hgood he hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink hDepth hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace
    hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft
    hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute hBand hBandBase hArgBounds
    hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr
    hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    (order suffix.1).val (walshWordIndex k suffix.2.1).val
    hMask hNormalRank rfl hRanks ((Nat.cast_le.mpr hSlice.le).trans hWidth)

theorem walshPhysicalLookupRelay_acceptedBand_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+5 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBand : μ route = (band : ℤ))
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3) :
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    μ (route+1) = ((selectorPhysicalGoodRank good suffix.1).val : ℤ) →
    μ (route+2) = ((walshWordIndex k suffix.2.1).val : ℤ) →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ)) μ
      (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) :=
  walshPhysicalLookupRelay_acceptedBandOf_meets right good (selectorPhysicalGoodRank good)
    table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood frequency
    he hDescriptor hWrite hPrepared hPrepare hLookupCode hRank hRow hContext hRouteCode hx hg
    hSink hDepth hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow hPowers
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft hRight hLookup hRouteRegion
    hRegion hLoaded hValue hRoute hBand hBandBase hArgBounds hLookupArgs hGroup hBlocks
    hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    hShiftL hShiftR hRouteSep hTableSep

/-- Decode the physical route at runtime, then call the relay with the
original 30 arguments. Six appended words configure the route decoder. -/
def walshRankedPhysicalLookupBody (pRoute pRelay : ℕ) : Stmt :=
  .call pRoute ([30,31,32,33,34,35,0].map v) 36 ;;
  .call pRelay ((List.range 30).map v) 0

/-- Decode the packed route using the same order as its producer, then
pass the exact local coordinates to the relay. -/
theorem walshRankedPhysicalLookupOf_meets {lim : Limits} {P : Program}
    {d entry pRoute pRelay pDivmod pMod pQuot fr powers bits dst V M k band time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (args : List ℤ) (hLen : args.length = 30)
    (hDstArg : frame args 0 = (dst : ℤ))
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pRoute pRelay))
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let width := selectorPhysicalBandWidth good
    let rank := band*width+(selectorPhysicalSuffixRankOf order suffix).val
    rank ≤ V → rank < 2^bits →
    (∀ mid, mid dst = (band : ℤ) →
      mid (dst+1) = ((order suffix.1).val : ℤ) →
      mid (dst+2) = ((walshWordIndex k suffix.2.1).val : ℤ) →
      mid (dst+3) = ((walshWordIndex k frequency).val : ℤ) →
      (∀ z < fr, Outside dst 4 z → mid z = μ z) →
      Meets lim P pRelay (d+1) args mid time post) →
    Meets lim P entry d (args ++ ([rank,width,((2^k : ℕ) : ℤ),fr,powers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank width (2^k) bits+time+45) post := by
  intro suffix width rank hRank hBits hRelay
  let extra : List ℤ := [rank,width,((2^k : ℕ) : ℤ),fr,powers,bits]
  let loc := args++extra
  have hw : 0 < width := Nat.zero_lt_of_lt (selectorPhysicalSuffixRankOf order suffix).isLt
  have hDecode := walshAcceptedNormalSuffix_rankOf good order normal hc hg frequency band
  change rank/width = band ∧
    (selectorPhysicalSuffixRankOf order).symm ⟨rank%width,Nat.mod_lt _ hw⟩ = suffix at hDecode
  have hFirst := selectorBandRouteOf_meets (d := d+1) good order hw hRoute hDiv hMod hQuot
    (by omega) hWidth hLabels hRank hBits hMaxW hMaxL hPow hRegion hDst hSep
  have ha (k : ℕ) (hk : k < 30) : frame loc k = frame args k := by
    have hi : k < args.length := hLen ▸ hk
    simp only [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hi,ite_true]
  have hx (k : ℕ) : frame loc (30+k) = frame extra k := by
    simp [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,
      show ¬ 30+k < 30 by omega]
  have hRouteArgs : [30,31,32,33,34,35,0].map (frame loc) =
      ([rank,width,((2^k : ℕ) : ℤ),fr,powers,bits,dst] : List ℤ) := by
    simp only [List.map_cons,List.map_nil]
    change [frame loc (30+0),frame loc (30+1),frame loc (30+2),frame loc (30+3),
      frame loc (30+4),frame loc (30+5),frame loc 0] = _
    rw [hx,hx,hx,hx,hx,hx,ha 0 (by decide),hDstArg]
    rfl
  have hRelayArgs (r : ℤ) : (List.range 30).map (frame (setLocal loc 36 r)) = args := by
    have hMap : (List.range 30).map (frame (setLocal loc 36 r)) =
        (List.range 30).map (frame args) := by
      apply List.map_congr_left
      intro a ha'
      have h := List.mem_range.mp ha'
      rw [frame_setLocal,if_neg (by omega),ha a h]
    rw [hMap]
    apply List.ext_getElem
    · simp [hLen]
    · intro a h1 h2
      simp [frame,List.getD_eq_getElem?_getD,h2]
  have hCost (slots : List ℕ) : ((slots.map v).map Expr.cost).sum = slots.length := by
    induction slots with
    | nil => rfl
    | cons a slots ih =>
      change 1+((slots.map v).map Expr.cost).sum = slots.length+1
      rw [ih,Nat.add_comm]
  apply Meets.of_body he
  unfold walshRankedPhysicalLookupBody
  refine Ends.callToThen hFirst ?_ ?_ (by omega) ?_
  · intro ret mid hMid
    rw [hDecode.1,hDecode.2] at hMid
    obtain ⟨hBand,hMask,hNormal,hFreq,hFrame⟩ := hMid
    refine Ends.callTo (hRelay mid hBand hMask hNormal hFreq hFrame)
      ?_ ?_ (by omega) ?_
    · intro r out h
      change post (frame (setLocal (setLocal loc 36 ret) 0 r) 0) out
      rw [frame_setLocal,if_pos (rfl : (0 : ℕ) = 0)]
      exact h
    · simpa only [hRelayArgs] using walshPhysicalLookupRelayCallArgs
        (lim := lim) (frame (setLocal loc 36 ret)) mid (List.range 30)
    · simp only [hCost,List.length_range,List.length_cons,List.length_nil]
      dsimp only [width]
      omega
  · simpa only [hRouteArgs] using walshPhysicalLookupRelayCallArgs
      (lim := lim) (frame loc) μ [30,31,32,33,34,35,0]
  · simp only [hCost,List.length_cons,List.length_nil]
    dsimp only [width]
    omega

/-- The packed route decoder supplies the ordinal used by the source
table relay, with the existing decoder ABI and fuel. -/
theorem walshRankedPhysicalLookup_sourceRoute_meets {lim : Limits} {P : Program}
    {d entry pRoute pSource pRelay pDivmod pMod pQuot fr powers bits dst V M k band time routeWidth leftBase rightBase : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (args : List ℤ) (hLen : args.length = 30)
    (hDstArg : frame args 0 = (dst : ℤ))
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pRoute pSource))
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRoom : dst+2 ≤ lim.space) (hRouteWidth : (routeWidth : ℤ) ≤ lim.word)
    (h20 : frame args 20 = (routeWidth : ℤ))
    (h21 : frame args 21 = walshLocatorBitWord right)
    (h26 : frame args 26 = (leftBase : ℤ)) (h27 : frame args 27 = (rightBase : ℤ))
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let width := selectorPhysicalBandWidth good
    let rank := band*width+(selectorPhysicalSuffixRankOf order suffix).val
    let mask := (order suffix.1).val
    let left := if right then leftBase else leftBase+mask*routeWidth
    let rightTable := if right then rightBase+mask*routeWidth else rightBase
    let forwarded := (List.range 30).map (fun i =>
      if i = 26 then (left : ℤ) else if i = 27 then (rightTable : ℤ) else frame args i)
    (mask : ℤ) ≤ lim.word →
    ((mask*routeWidth : ℕ) : ℤ) ≤ lim.word →
    ((leftBase+mask*routeWidth : ℕ) : ℤ) ≤ lim.word →
    ((rightBase+mask*routeWidth : ℕ) : ℤ) ≤ lim.word →
    rank ≤ V → rank < 2^bits →
    (∀ mid, mid dst = (band : ℤ) →
      mid (dst+1) = ((order suffix.1).val : ℤ) →
      mid (dst+2) = ((walshWordIndex k suffix.2.1).val : ℤ) →
      mid (dst+3) = ((walshWordIndex k frequency).val : ℤ) →
      (∀ z < fr, Outside dst 4 z → mid z = μ z) →
      Meets lim P pRelay (d+2) forwarded mid time post) →
    Meets lim P entry d (args ++ ([rank,width,((2^k : ℕ) : ℤ),fr,powers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank width (2^k) bits+walshSourceRouteRelayTime time+45) post := by
  intro suffix width rank mask left rightTable forwarded hMaskWord hOffset hLeft hRight hRank hBits hRelay
  refine walshRankedPhysicalLookupOf_meets (time := walshSourceRouteRelayTime time)
    good order normal hc hg frequency args hLen hDstArg he hRoute hDiv hMod hQuot hDepth
    hWidth hLabels hMaxW hMaxL hPow hRegion hDst hSep hRank hBits ?_
  intro mid hBand hMask hNormal hFreq hFrame
  exact walshSourceRouteRelay_meets args right hSource (by omega) hRoom hSpace hOne
    hDstArg h20 h21 h26 h27 hMask hMaskWord hRouteWidth hOffset hLeft hRight
    (hRelay mid hBand hMask hNormal hFreq hFrame)

theorem walshRankedPhysicalLookup_meets {lim : Limits} {P : Program}
    {d entry pRoute pRelay pDivmod pMod pQuot fr powers bits dst V M k band time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (args : List ℤ) (hLen : args.length = 30)
    (hDstArg : frame args 0 = (dst : ℤ))
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pRoute pRelay))
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let width := selectorPhysicalBandWidth good
    let rank := band*width+(selectorPhysicalSortedSuffixRank good suffix).val
    rank ≤ V → rank < 2^bits →
    (∀ mid, mid dst = (band : ℤ) →
      mid (dst+1) = ((selectorPhysicalGoodRank good suffix.1).val : ℤ) →
      mid (dst+2) = ((walshWordIndex k suffix.2.1).val : ℤ) →
      mid (dst+3) = ((walshWordIndex k frequency).val : ℤ) →
      (∀ z < fr, Outside dst 4 z → mid z = μ z) →
      Meets lim P pRelay (d+1) args mid time post) →
    Meets lim P entry d (args ++ ([rank,width,((2^k : ℕ) : ℤ),fr,powers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank width (2^k) bits+time+45) post := by
  exact walshRankedPhysicalLookupOf_meets good (selectorPhysicalGoodRank good) normal hc hg
    frequency args hLen hDstArg he hRoute hDiv hMod hQuot hDepth hWidth hLabels hMaxW hMaxL
    hPow hRegion hDst hSep

/-- Routing adds a linear number of RAM steps in the packed-rank and
quotient-table bit lengths. -/
theorem walshRankedPhysicalLookupTime_le {rank width labels bits rankBits time : ℕ}
    (hrank : rank < 2^rankBits) :
    selectorBandRouteTime rank width labels bits+time+45 ≤
      time+129*rankBits+87*bits+371 := by
  have hRoute := selectorBandRouteTime_le (width := width) (labels := labels) (bits := bits) hrank
  omega

/-- Decode a packed rank and execute the concrete masked band read. -/
theorem walshRankedPhysicalLookup_bandOf_meets
    {lim : Limits} {P : Program}
    {d entry pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+6 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route) :
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val
    rank ≤ V → rank < 2^bits →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ) ++
      ([rank,selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),routeFr,decodePowers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) := by
  intro suffix rank hRankBound hRankBits s t
  refine walshRankedPhysicalLookupOf_meets good order normal hc hgood frequency _ rfl rfl he
    hDecode hDiv hMod hQuot (by omega) hDecodeWidth hDecodeLabels hMaxW hMaxL
    hDecodePow hDecodeRegion hDecodeFr hDecodeSep hRankBound hRankBits ?_
  intro mid hBand hMask hNormalRank _ hKeep
  have pref (a : ℕ) (ha : a < route) : mid a = μ a :=
    hKeep a (ha.trans_le (by omega)) (Or.inl ha)
  obtain ⟨hn,ho,hg',hx',hp,hl,hr,hs,ht,hTable⟩ := hBeforeRoute
  have hN' (a : Fin (M+k)) : mid (normalPtr+a.val) = ((normal a).val : ℤ) :=
    (pref _ (by have := a.isLt; omega)).trans (hN a)
  have hO' (a : Fin (M+k)) : mid (oppositePtr+a.val) = ((opposite a).val : ℤ) :=
    (pref _ (by have := a.isLt; omega)).trans (hO a)
  have hΓ' (a : Fin M) (b : Fin (M+k)) :
      mid (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΓ a b)
  have hΞ' (a : Fin k) (b : Fin (M+k)) :
      mid (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have hh := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    exact (pref _ (by have := b.isLt; omega)).trans (hΞ a b)
  have hLeft' : WalshTranslationTableLoaded mid leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift) := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift) := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hTable' : WalshPhysicalBandTableLoadedOf mid base order table := by
    intro Q n f middle
    have hM := (walshMiddleLayout M middle).isLt
    have hS := (selectorPhysicalSuffixRankOf order (Q,n,f)).isLt
    have hMul := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hM)
    rw [Nat.succ_mul] at hMul
    have hCell : walshPhysicalBandCellOf base order Q n f middle < route := by
      unfold walshPhysicalBandCellOf
      omega
    exact (pref _ hCell).trans (hLoaded Q n f middle)
  refine (walshPhysicalLookupRelay_acceptedBandOf_meets right good order table Γ Ξ normal opposite QL QR
    shiftsL shiftsR i j capL capR hc hgood frequency hRelay hDescriptor hWrite hPrepared hPrepare
    hLookupCode hRank hRow hContext hRouteCode hx hg hSink (by omega) hN' hO' hΓ' hΞ' hNormal hOpp
    hGamma hXi hSpace hFour hInnerPow hOuterPow (fun r h => (pref _ (by omega)).trans (hPowers r h))
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion hRegion
    hTable' hValue hRoute hBand hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    (fun a => (pref _ (by have := a.isLt; omega)).trans (hShiftL a))
    (fun b => (pref _ (by have := b.isLt; omega)).trans (hShiftR b))
    hRouteSep hTableSep hMask hNormalRank).mono le_rfl ?_
  intro ret out h
  exact ⟨h.1,fun z hz => (h.2 z hz).trans (pref z (hz.trans_le hSavedFr))⟩

theorem walshRankedPhysicalLookup_band_meets
    {lim : Limits} {P : Program}
    {d entry pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+6 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route) :
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
    rank ≤ V → rank < 2^bits →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftTable,rightTable,i.val,j.val] : List ℤ) ++
      ([rank,selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),routeFr,decodePowers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) :=
  walshRankedPhysicalLookup_bandOf_meets right good (selectorPhysicalGoodRank good)
    table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood frequency
    he hRelay hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode hRank
    hRow hContext hRouteCode hx hg hSink hDepth hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace
    hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft
    hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute hBandBase hArgBounds hLookupArgs
    hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion
    hShiftRRegion hShiftL hShiftR hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth
    hDecodeLabels hMaxW hMaxL hDecodePow hDecodeRegion hDecodeSep hBeforeRoute

open Classical in
/-- Reuse mask search to return the one-based physical good-mask rank.
The payload permits the key order to differ from the physical band order. -/
theorem walshPhysicalMaskCatalog_meets
    {lim : Limits} {P : Program} {d entry pKey pFind pSearch pStep ptr ctx M k
      levels count keys powers payload : ℕ} {μ : ℕ → ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hSearch : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+2 < lim.depth)
    (hRead : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hCtx : ctx+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hC0 : μ ctx = (levels : ℤ))
    (hC1 : μ (ctx+1) = (count : ℤ))
    (hC2 : μ (ctx+2) = (keys : ℤ))
    (hC3 : μ (ctx+3) = (powers : ℤ))
    (hC4 : μ (ctx+4) = (payload : ℤ))
    (hMono : ∀ i j, i ≤ j → j < count → μ (keys+i) ≤ μ (keys+j))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hKeysFit : ∀ i < count, |μ (keys+i)| ≤ lim.word)
    (hPayload : ∀ i < count, |μ (payload+i)| ≤ lim.word)
    (hSound : ∀ i < count, ∃ Q : ↥good,
      μ (keys+i) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+i) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ i < count, μ (keys+i) = selectorFiniteMaskKey Q.val.val) :
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ),ctx] μ (45*(M+k)+70*levels+130)
      (fun ret out =>
        out = μ ∧
        (∀ (hc : (alignedNormalPrivate normal).card = M)
          (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
          ret = ((selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normal → ret = 0)) := by
  apply Meets.of_body he
  let target := selectorFiniteMaskKey (alignedNormalPrivate normal)
  have hTarget : |target| ≤ lim.word := by
    have hh := selectorKeyRank_lt (fun _ => 2)
      (fun i => if h : i < M+k then if (⟨i,h⟩ : Fin (M+k)) ∈ alignedNormalPrivate normal then 1 else 0 else 0)
      (M+k) (fun i hi => by simp only [dif_pos hi]; split <;> decide)
    rw [selectorBinaryKeySpace] at hh
    unfold target selectorFiniteMaskKey
    rw [abs_of_nonneg (by positivity)]
    exact (by exact_mod_cast hh.le : _ ≤ ((2^(M+k) : ℕ) : ℤ)).trans hCap
  have hFindCall := selectorMaskCatalogFind_meets (d := d+1) hFind hSearch hStep
    hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow hKeysFit hPayload hTarget hSpace
    (by omega) (by omega)
  have hKeyCall := walshPrivateMaskKey_meets (d := d+1) normal hKey hRead hPtr hSpace hFour hCap
  unfold walshGlobalGoodCatalogBody
  light_call hKeyCall using target with key mem hp
  obtain ⟨hkey,hmem⟩ := hp
  subst mem key
  have hIndex (z : ℤ) (hz : 0 ≤ z) : ((ctx : ℤ)+z).toNat = ctx+z.toNat := by omega
  refine Ends.callTo hFindCall ?_ ?_ (by omega) (by light_time)
  · rintro ret out ⟨heq,cut,hcut,hbelow,hval⟩
    subst out
    dsimp only [State.loc,State.mem]
    rw [frame_setLocal,if_pos (rfl : (0 : ℕ) = 0)]
    refine ⟨rfl,?_,?_⟩
    · intro hc hg
      let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩
      obtain ⟨i,hi,hvi⟩ := hComplete Q
      change μ (keys+i) = target at hvi
      have hn : cut ≤ i := by
        by_contra! hlt
        have := (hbelow i hi).2 hlt
        omega
      have hc' : cut < count := hn.trans_lt hi
      have hm := hMono cut i hn hi
      have hnot : ¬ μ (keys+cut) < target := fun h => (Nat.lt_irrefl cut) ((hbelow cut hc').1 h)
      have hMatch : μ (keys+cut) = target := by omega
      obtain ⟨R,hKeyR,hPayR⟩ := hSound cut hc'
      have hQR : Q = R := Subtype.ext (Subtype.ext
        (selectorFiniteMaskKey_injective (hMatch.symm.trans hKeyR)))
      rw [hval,if_pos ⟨hc',hMatch⟩,hPayR,← hQR]
    · intro hBad
      rw [hval,if_neg]
      intro hMatch
      obtain ⟨Q,hKeyQ,_⟩ := hSound cut hMatch.1
      have heq : alignedNormalPrivate normal = Q.val.val :=
        selectorFiniteMaskKey_injective (hMatch.2.symm.trans hKeyQ)
      have hc := (congrArg Finset.card heq).trans Q.val.prop
      exact hBad ⟨hc,(Subtype.ext heq : (⟨alignedNormalPrivate normal,hc⟩ :
        WalshBandBlock M k) = Q.val) ▸ Q.prop⟩
  · light_side [hIndex _ (by decide : (0 : ℤ) ≤ 1),hIndex _ (by decide : (0 : ℤ) ≤ 2),
      hIndex _ (by decide : (0 : ℤ) ≤ 3),hIndex _ (by decide : (0 : ℤ) ≤ 4),hC0,hC1,hC2,hC3,hC4]

end APSPResearch

end

/-! ### merged from `OracleWalshNormalRankRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- The ordinary digits contribute in the supplied scan order.
The second coordinate is the next binary place value. -/
def walshCompactNormalPrefix (word : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
    let (rank,place) := walshCompactNormalPrefix word j
    if word j < 2 then (rank+place*word j,2*place) else (rank,place)

theorem walshCompactNormalPrefix_bounds (word : ℕ → ℕ) (n : ℕ) :
    (walshCompactNormalPrefix word n).1 < (walshCompactNormalPrefix word n).2 ∧
      (walshCompactNormalPrefix word n).2 ≤ 2^n := by
  induction n with
  | zero => simp [walshCompactNormalPrefix]
  | succ n ih =>
    rw [walshCompactNormalPrefix,pow_succ']
    rcases e : walshCompactNormalPrefix word n with ⟨rank,place⟩
    rw [e] at ih
    dsimp only at ih ⊢
    split
    · rename_i h
      have hmul := Nat.mul_le_mul_left place (show word n ≤ 1 by omega)
      rw [Nat.mul_one] at hmul
      omega
    · omega

/-- The ordinary digit stream in scan order. -/
def walshCompactNormalBits (word : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | j+1 => if word j < 2 then walshCompactNormalBits word j ++ [word j == 1]
    else walshCompactNormalBits word j

theorem walshCompactNormalBits_eq_filter (word : ℕ → ℕ) (n : ℕ) :
    walshCompactNormalBits word n =
      ((List.ofFn fun j : Fin n => word j.val).filter (fun a => decide (a < 2))).map
        (fun a => a == 1) := by
  induction n with
  | zero => simp [walshCompactNormalBits]
  | succ n ih =>
    rw [List.ofFn_succ_last]
    by_cases h : word n < 2
    · have h' : word n ≤ 1 := by omega
      simp [walshCompactNormalBits,ih,h,h',List.filter_append]
    · have h' : ¬ word n ≤ 1 := by omega
      simp [walshCompactNormalBits,ih,h,h',List.filter_append]

/-- The raw word as seen by the descending RAM scan. -/
def walshDescendingNormal {n : ℕ} (normal : Fin n → Fin 4) (j : ℕ) : ℕ :=
  if h : j < n then (normal (Fin.rev ⟨j,h⟩)).val else 0

theorem walshCompactNormalBits_retained {n : ℕ} (normal : Fin n → Fin 4) :
    walshCompactNormalBits (walshDescendingNormal normal) n =
      (retainedIndices (alignedNormalPrivate normal)ᶜ).map
        (fun j => decide (normal j = 1)) := by
  rw [walshCompactNormalBits_eq_filter]
  have hWord : (List.ofFn fun j : Fin n => walshDescendingNormal normal j.val) =
      ((List.finRange n).reverse.map fun j => (normal j).val) := by
    rw [List.finRange_reverse,List.map_map]
    simp [List.finRange,walshDescendingNormal,Function.comp_def]
  rw [hWord]
  unfold retainedIndices
  rw [← List.filter_reverse,List.filter_map,List.map_map]
  congr 1
  · funext i
    exact (by decide : ∀ a : Fin 4, (a.val == 1) = decide (a = 1)) (normal i)
  · apply List.filter_congr
    intro i _
    simp only [Function.comp_apply,Finset.mem_compl,alignedNormalPrivate,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact (by decide : ∀ a : Fin 4,
      decide (a.val < 2) = decide (¬ (a = 2 ∨ a = 3))) (normal i)

private theorem walshWordIndex_cast_val {a b : ℕ} (h : a = b) (word : Fin a → Bool) :
    (walshWordIndex a word).val = (walshWordIndex b (word ∘ Fin.cast h.symm)).val := by
  subst b
  rfl

theorem walshCompactNormalPrefix_eq_rank (word : ℕ → ℕ) (n : ℕ) :
    let bits := walshCompactNormalBits word n
    walshCompactNormalPrefix word n =
      ((walshWordIndex bits.length bits.get).val,2^bits.length) := by
  induction n with
  | zero =>
    change (0,1) = ((walshWordIndex 0 ([] : List Bool).get).val,1)
    exact Prod.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp
      (walshWordIndex 0 ([] : List Bool).get).isLt)).symm rfl
  | succ n ih =>
    change walshCompactNormalPrefix word (n+1) =
      ((walshWordIndex (walshCompactNormalBits word (n+1)).length
        (walshCompactNormalBits word (n+1)).get).val,2^(walshCompactNormalBits word (n+1)).length)
    by_cases h : word n < 2
    · have hd : word n = 0 ∨ word n = 1 := by omega
      rw [show walshCompactNormalBits word (n+1) =
        walshCompactNormalBits word n ++ [word n == 1] by simp [walshCompactNormalBits,h]]
      simp only [walshCompactNormalPrefix,if_pos h]
      rw [ih]
      let bits := walshCompactNormalBits word n
      have hLen : (bits ++ [word n == 1]).length = bits.length+1 := by simp
      have hBits : (bits ++ [word n == 1]).get ∘ (Fin.cast hLen.symm) =
          Fin.snoc bits.get (word n == 1) := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [List.get_eq_getElem,List.getElem_append_right]
        · simp [List.get_eq_getElem,List.getElem_append_left,j.isLt]
      have hRank : (walshWordIndex (bits ++ [word n == 1]).length
          (bits ++ [word n == 1]).get).val =
          (walshWordIndex (bits.length+1) (Fin.snoc bits.get (word n == 1))).val := by
        rw [walshWordIndex_cast_val hLen,hBits]
      change ((walshWordIndex bits.length bits.get).val+2^bits.length*word n, 2*2^bits.length) =
        ((walshWordIndex (bits ++ [word n == 1]).length (bits ++ [word n == 1]).get).val,
          2^(bits ++ [word n == 1]).length)
      rw [hRank,walshWordIndex_snoc,hLen,pow_succ']
      rcases hd with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [show walshCompactNormalBits word (n+1) = walshCompactNormalBits word n by
        simp [walshCompactNormalBits,h]]
      simpa only [walshCompactNormalPrefix,if_neg h,Prod.eta] using ih

/-- Read the raw normal word in the descending index order of the
locator equivalence. Only digits 0 and 1 consume a binary place. -/
def walshCompactNormalRankBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.ite (M (v 0 +' (v 1 -' k 1 -' v 4)) <' k 2)
      (.set 2 (v 2 +' v 3 *' M (v 0 +' (v 1 -' k 1 -' v 4))) ;;
       .set 3 (k 2 *' v 3))
      .skip) ;;
  .set 0 (v 2)

theorem walshCompactNormalRank_meets
    {lim : Limits} {P : Program} {d entry ptr len : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ)
    (he : P[entry]? = some walshCompactNormalRankBody)
    (hRead : ∀ j < len, μ (ptr+(len-1-j)) = (word j : ℤ))
    (hDigits : ∀ j < len, word j < 4)
    (hPtr : ptr+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^len : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [ptr,len] μ (90*len+25) (fun ret out =>
      ret = ((walshCompactNormalPrefix word len).1 : ℤ) ∧ out = μ) := by
  let rank (j : ℕ) := (walshCompactNormalPrefix word j).1
  let place (j : ℕ) := (walshCompactNormalPrefix word j).2
  let args (j : ℕ) : List ℤ := [ptr,len,rank j,place j,j]
  let state (j : ℕ) : State := ⟨frame (args j),μ⟩
  have hBound (j : ℕ) (hj : j ≤ len) : (place j : ℤ) ≤ lim.word := by
    have hp := (walshCompactNormalPrefix_bounds word j).2.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj)
    exact (Nat.cast_le.mpr hp).trans hCap
  have hLt (j : ℕ) : (rank j : ℤ) < place j :=
    Nat.cast_lt.mpr (walshCompactNormalPrefix_bounds word j).1
  apply Meets.of_body he
  unfold walshCompactNormalRankBody
  light_set (1 : ℤ)
  refine Ends.next (90*len+15)
    (Ends.for (fun j σ => σ = state j) len 75 ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame (setLocal [↑ptr,↑len] 3 1)) 4 0, μ⟩ : State) = state 0
    rw [update_frame_setLocal]
    rfl
  · rintro j σ hj _ rfl
    have hval : μ ((ptr : ℤ)+((len : ℤ)-1-(j : ℤ))).toNat = (word j : ℤ) := by
      rw [show ((ptr : ℤ)+((len : ℤ)-1-(j : ℤ))).toNat = ptr+(len-1-j) by omega]
      exact hRead j hj
    have hDigit := hDigits j hj
    have hp := hBound j (by omega)
    have hp' := hBound (j+1) (by omega)
    have hlt := hLt j
    have hlt' := hLt (j+1)
    refine Ends.iteLast ?_ ?_ (by light_side [state,args,hval]) (by light_time)
    · intro hs
      have hOrd : word j < 2 := by simpa [state,args,Cond.Holds,Expr.val,hval] using hs
      have hRank : rank (j+1) = rank j+place j*word j := by
        simp [rank,place,walshCompactNormalPrefix,hOrd]
      have hPlace : place (j+1) = 2*place j := by
        simp [place,walshCompactNormalPrefix,hOrd]
      have hRankZ : (rank (j+1) : ℤ) = rank j+place j*(word j : ℤ) := by exact_mod_cast hRank
      have hPlaceZ : (place (j+1) : ℤ) = 2*place j := by exact_mod_cast hPlace
      have hMulZero : 0 ≤ (place j : ℤ)*(word j : ℤ) := by positivity
      have hMulWord : (place j : ℤ)*(word j : ℤ) ≤ lim.word := by omega
      refine Ends.setToThen (rank (j+1) : ℤ) ?_ (by light_side [state,args,hval,hRankZ]) (by light_time)
      refine Ends.setTo (place (j+1) : ℤ) ?_ (by light_side [state,args,hPlaceZ]) (by light_time)
      simp [state,args,setLocal,update_frame_setLocal,Nat.cast_add]
    · intro hs
      have hOrd : ¬ word j < 2 := by simpa [state,args,Cond.Holds,Expr.val,hval] using hs
      have hRank : rank (j+1) = rank j := by simp [rank,walshCompactNormalPrefix,hOrd]
      have hPlace : place (j+1) = place j := by simp [place,walshCompactNormalPrefix,hOrd]
      exact Ends.skip (by simp [state,args,hRank,hPlace,update_frame_setLocal,setLocal])
  · rintro _ _ rfl
    have hp := hBound len le_rfl
    have hlt := hLt len
    exact Ends.setTo (rank len : ℤ) ⟨rfl,rfl⟩ (by light_side [state,args]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state,args]
  · light_time
  · light_time

/-- The physical suffix uses the same descending ordinary-site order as
the compact RAM scan, so the scan supplies its exact normal rank. -/
theorem walshCompactNormalPrefix_accepted {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) :
    (walshCompactNormalPrefix (walshDescendingNormal normal) (M+k)).1 =
      (walshWordIndex k (walshAcceptedNormalSuffix good normal hc hg frequency).2.1).val := by
  let sites := retainedIndices (alignedNormalPrivate normal)ᶜ
  let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
  have hLen : sites.length = k := by
    simp [sites,retainedIndices_length,Finset.card_compl,hc]
  have hGet (a : Fin k) :
      sites.get (Fin.cast hLen.symm a) = binaryLocatorIndex M k suffix.1.val (.inr a) := by
    rfl
  have hLenBits : (sites.map (fun j => decide (normal j = 1))).length = k := by
    simpa only [List.length_map] using hLen
  have hBits : (sites.map (fun j => decide (normal j = 1))).get ∘ Fin.cast hLenBits.symm =
      suffix.2.1 := by
    funext a
    change (sites.map (fun j => decide (normal j = 1))).get (Fin.cast hLenBits.symm a) = _
    simp only [List.get_eq_getElem,List.getElem_map]
    change decide (normal (sites.get (Fin.cast hLen.symm a)) = 1) = _
    rw [hGet]
    rfl
  have hPrefix := walshCompactNormalPrefix_eq_rank (walshDescendingNormal normal) (M+k)
  change walshCompactNormalPrefix (walshDescendingNormal normal) (M+k) =
    ((walshWordIndex _ (walshCompactNormalBits (walshDescendingNormal normal) (M+k)).get).val,
      2^(walshCompactNormalBits (walshDescendingNormal normal) (M+k)).length) at hPrefix
  rw [walshCompactNormalBits_retained] at hPrefix
  change _ = (walshWordIndex k suffix.2.1).val
  rw [hPrefix]
  change (walshWordIndex _ (sites.map (fun j => decide (normal j = 1))).get).val = _
  rw [walshWordIndex_cast_val hLenBits,hBits]

/-- Executable normal-coordinate computation for an accepted raw locator. -/
theorem walshCompactNormalRank_accepted_meets
    {lim : Limits} {P : Program} {d entry ptr M k : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some walshCompactNormalRankBody)
    (hRead : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ)] μ (90*(M+k)+25) (fun ret out =>
      ret = ((walshWordIndex k (walshAcceptedNormalSuffix good normal hc hg frequency).2.1).val : ℤ) ∧
        out = μ) := by
  refine (walshCompactNormalRank_meets (walshDescendingNormal normal) he ?_ ?_
    hPtr hSpace hFour hCap).mono le_rfl ?_
  · intro j hj
    simpa [walshDescendingNormal,Fin.val_rev,dif_pos hj,Nat.sub_sub,Nat.add_comm 1 j] using
      hRead (Fin.rev ⟨j,hj⟩)
  · intro j hj
    simp [walshDescendingNormal,hj]
  · intro ret out h
    simpa only [walshCompactNormalPrefix_accepted good normal hc hg frequency] using h

/-- Compute the mask, normal, and frequency ranks from locator RAM, then
pack the physical band and suffix into the rank consumed by the router. -/
def walshAcceptedPackedRankBody (pMask pNormal pFrequency : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2] 10 ;;
  .call pNormal [v 0,v 1] 11 ;;
  .call pFrequency [v 3,v 4,v 1,k 1,v 5] 12 ;;
  .set 0 (v 6 *' v 7 +' (v 10 -' k 1) *' v 8 +' v 11 *' v 9 +' v 12)

/-- Pack the locator suffix using the supplied catalog order. The rank
lookup returns the selected mask's one-based position in that same order. -/
theorem walshAcceptedPackedRankOf_meets
    {lim : Limits} {P : Program}
    {d entry pMask pNormal pFrequency pRow ptr ctx xi oppositePtr M k band maskFuel : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hMatrix : xi+k*(M+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word) (hK : (k : ℤ) ≤ lim.word)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMask : Meets lim P pMask (d+1) [ptr,((M+k : ℕ) : ℤ),ctx] μ maskFuel
      (fun ret out =>
        ret = ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1 ∧ out = μ)) :
    let frequency := walshRawAddress Ξ opposite 1
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val
    (rank : ℤ) ≤ lim.word →
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ),ctx,xi,oppositePtr,k,band,
        selectorPhysicalBandWidth good,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)] μ
      (maskFuel+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)
      (fun ret out => ret = (rank : ℤ) ∧ out = μ) := by
  intro frequency suffix rank hFit
  let mask := (order suffix.1).val
  let nRank := (walshWordIndex k suffix.2.1).val
  let fRank := (walshWordIndex k frequency).val
  have hGeometry : (rank : ℤ) =
      (band : ℤ)*selectorPhysicalBandWidth good+(mask : ℤ)*((4^k : ℕ) : ℤ)+
      (nRank : ℤ)*((2^k : ℕ) : ℤ)+(fRank : ℤ) := by
    change ((band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val : ℕ) : ℤ) = _
    have hSuffixFreq : suffix.2.2 = frequency := rfl
    rw [selectorPhysicalSuffixRankOf_val,hSuffixFreq]
    push_cast
    dsimp only [mask,nRank,fRank]
    ring
  have hB : 0 ≤ (band : ℤ)*selectorPhysicalBandWidth good := by positivity
  have hM : 0 ≤ (mask : ℤ)*((4^k : ℕ) : ℤ) := by positivity
  have hN' : 0 ≤ (nRank : ℤ)*((2^k : ℕ) : ℤ) := by positivity
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hGeometry hM hN'
  have hCard : good.card ≤ selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMaskFit : (mask : ℤ)+1 ≤ lim.word := by
    exact (by exact_mod_cast (Nat.succ_le_of_lt
      (order suffix.1).isLt).trans hCard :
        (mask : ℤ)+1 ≤ (selectorPhysicalBandWidth good : ℤ)).trans hWidthFit
  have hNormalCall := walshCompactNormalRank_accepted_meets (d := d+1) good normal hc hg frequency
    hNormal hN hPtr hSpace hFour hCap
  have hFreqCall := walshLocatorRank_matvec_meets (d := d+1) opposite Ξ 1 hFrequency hRow
    (by omega) hO hΞ (by omega) hOpp hMatrix hSpace hK hOuter
  change Meets lim P pMask (d+1) _ μ _ (fun ret out => ret = (mask : ℤ)+1 ∧ out = μ) at hMask
  change Meets lim P pNormal (d+1) _ μ _ (fun ret out => ret = (nRank : ℤ) ∧ out = μ) at hNormalCall
  change Meets lim P pFrequency (d+1) _ μ _ (fun ret out => ret = (fRank : ℤ) ∧ out = μ) at hFreqCall
  apply Meets.of_body he
  unfold walshAcceptedPackedRankBody
  light_call hMask with rMask mem hMaskPost
  obtain ⟨hMaskResult,rfl⟩ := hMaskPost
  subst rMask
  light_call hNormalCall with rNormal mem hNormalPost
  obtain ⟨hNormalResult,rfl⟩ := hNormalPost
  subst rNormal
  light_call hFreqCall with rFreq mem hFreqPost
  obtain ⟨hFreqResult,rfl⟩ := hFreqPost
  subst rFreq
  exact Ends.setTo (rank : ℤ) ⟨rfl,rfl⟩ (by light_side [hGeometry,Nat.cast_pow]) (by light_time)

theorem walshAcceptedPackedRank_meets
    {lim : Limits} {P : Program}
    {d entry pMask pNormal pFrequency pRow ptr ctx xi oppositePtr M k band maskFuel : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hMatrix : xi+k*(M+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word) (hK : (k : ℤ) ≤ lim.word)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMask : Meets lim P pMask (d+1) [ptr,((M+k : ℕ) : ℤ),ctx] μ maskFuel
      (fun ret out =>
        ret = ((selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1 ∧ out = μ)) :
    let frequency := walshRawAddress Ξ opposite 1
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
    (rank : ℤ) ≤ lim.word →
    Meets lim P entry d [ptr,((M+k : ℕ) : ℤ),ctx,xi,oppositePtr,k,band,
        selectorPhysicalBandWidth good,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)] μ
      (maskFuel+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)
      (fun ret out => ret = (rank : ℤ) ∧ out = μ) := by
  exact walshAcceptedPackedRankOf_meets good (selectorPhysicalGoodRank good) normal hc hg Ξ
    opposite he hNormal hFrequency hRow hDepth hN hO hΞ hPtr hOpp hMatrix hSpace
    hFour hCap hOuter hK hWidthFit hMask

/-- Test the mask against the phase's selected key, then return its
one-based rank in the phase catalog. Zero is the failure sentinel. -/
def walshFixedPhaseMaskRankBody (pKey : ℕ) : Stmt :=
  .call pKey [v 0,v 1] 3 ;;
  .ite (v 3 =' M (v 2))
    (.set 0 (M (v 2 +' k 1)))
    (.set 0 (k 0))

theorem walshFixedPhaseMaskRank_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pKey ptr len ctx rank : ℕ}
    (normal : Fin len → Fin 4) (expected : ℤ)
    (he : P[entry]? = some (walshFixedPhaseMaskRankBody pKey))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hDepth : d < lim.depth)
    (hRead : ∀ j : Fin len, μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+len ≤ lim.space) (hCtx : ctx+2 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((2^len : ℕ) : ℤ) ≤ lim.word)
    (hExpected : μ ctx = expected) (hRank : μ (ctx+1) = (rank : ℤ)+1)
    (hExpectedWord : |expected| ≤ lim.word)
    (hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hRankWord : (rank : ℤ)+1 ≤ lim.word) :
    Meets lim P entry d [ptr,len,ctx] μ (45*len+85) (fun ret out =>
      ret = (if selectorFiniteMaskKey (alignedNormalPrivate normal) = expected
        then (rank : ℤ)+1 else 0) ∧ out = μ) := by
  have hRun := walshPrivateMaskKey_meets (d := d+1) normal hKey hRead hPtr hSpace hFour hCap
  have hRankAt : μ ((ctx : ℤ)+1).toNat = (rank : ℤ)+1 := by
    rwa [show ((ctx : ℤ)+1).toNat = ctx+1 by omega]
  apply Meets.of_body he
  unfold walshFixedPhaseMaskRankBody
  light_call hRun with ret mem hPost
  obtain ⟨hRet,rfl⟩ := hPost
  subst ret
  refine Ends.iteLast ?_ ?_ (by light_side [hExpected]) (by light_time)
  · intro hEq
    have hEq' : selectorFiniteMaskKey (alignedNormalPrivate normal) = expected := by
      simpa [Cond.Holds,Expr.val,frame,frame_setLocal,hExpected] using hEq
    refine Ends.setTo ((rank : ℤ)+1) ⟨?_,rfl⟩ (by light_side [hRankAt]) (by light_time)
    simp [frame_setLocal,hEq']
  · intro hNe
    have hNe' : selectorFiniteMaskKey (alignedNormalPrivate normal) ≠ expected := by
      simpa [Cond.Holds,Expr.val,frame,frame_setLocal,hExpected] using hNe
    refine Ends.setTo 0 ⟨?_,rfl⟩ (by light_side) (by light_time)
    simp [frame_setLocal,hNe']

private def packedRankSlots : List ℕ := List.range 10

private def packedRankedLookupSlots : List ℕ :=
  ((List.range 30).map (10+·)) ++ [43,7,9,40,41,42]

/-- The first ten arguments compute the packed rank. The next thirty
configure the relay, followed by the decoder frame, powers and bit count. -/
def walshLocatorPhysicalLookupBody (pRank pLookup : ℕ) : Stmt :=
  .call pRank (packedRankSlots.map v) 43 ;;
  .call pLookup (packedRankedLookupSlots.map v) 0

private theorem packedRankCallArgs {lim : Limits} (loc : ℕ → ℤ)
    (mem : ℕ → ℤ) (slots : List ℕ) :
    (∀ e ∈ slots.map v, e.Safe lim ⟨loc,mem⟩) ∧
      (slots.map v).map (·.val ⟨loc,mem⟩) = slots.map loc := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    trivial
  · simp [List.map_map,Function.comp_def,Expr.val]

theorem walshLocatorPhysicalLookup_meets {lim : Limits} {P : Program}
    {d entry pRank pLookup rank width labels routeFr powers bits rankTime readTime : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (rankArgs lookupArgs : List ℤ) (hRankLen : rankArgs.length = 10)
    (hLookupLen : lookupArgs.length = 30)
    (hWidth : frame rankArgs 7 = (width : ℤ)) (hLabels : frame rankArgs 9 = (labels : ℤ))
    (he : P[entry]? = some (walshLocatorPhysicalLookupBody pRank pLookup))
    (hDepth : d < lim.depth)
    (hRank : Meets lim P pRank (d+1) rankArgs μ rankTime
      (fun ret out => ret = (rank : ℤ) ∧ out = μ))
    (hLookup : Meets lim P pLookup (d+1)
      (lookupArgs ++ ([rank,width,labels,routeFr,powers,bits] : List ℤ)) μ readTime post) :
    Meets lim P entry d (rankArgs ++ lookupArgs ++ ([routeFr,powers,bits] : List ℤ)) μ
      (rankTime+readTime+55) post := by
  let extra : List ℤ := [routeFr,powers,bits]
  let loc := rankArgs ++ lookupArgs ++ extra
  have ha (i : ℕ) (hi : i < 10) : frame loc i = frame rankArgs i := by
    simp [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hRankLen,hi]
  have hb (i : ℕ) (hi : i < 30) : frame loc (10+i) = frame lookupArgs i := by
    simp [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hRankLen,hLookupLen,hi,
      show ¬ 10+i < 10 by omega]
  have hc (i : ℕ) : frame loc (40+i) = frame extra i := by
    simp [frame,loc,List.getD_eq_getElem?_getD,List.getElem?_append,hRankLen,hLookupLen,
      show ¬ 40+i < 10 by omega,show ¬ 40+i-10 < 30 by omega,
      show 40+i-10-30 = i by omega]
  have hRankArgs : packedRankSlots.map (frame loc) = rankArgs := by
    have hMap : packedRankSlots.map (frame loc) = (List.range 10).map (frame rankArgs) := by
      apply List.map_congr_left
      intro i hi
      exact ha i (List.mem_range.mp hi)
    rw [hMap]
    apply List.ext_getElem
    · simp [hRankLen]
    · intro i h1 h2
      simp [frame,List.getD_eq_getElem?_getD,h2]
  have hLookupArgs : packedRankedLookupSlots.map (frame (setLocal loc 43 rank)) =
      lookupArgs ++ ([rank,width,labels,routeFr,powers,bits] : List ℤ) := by
    unfold packedRankedLookupSlots
    rw [List.map_append,List.map_map]
    congr 1
    · have hMap : (List.range 30).map (frame (setLocal loc 43 rank) ∘ (10+·)) =
          (List.range 30).map (frame lookupArgs) := by
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        change frame (setLocal loc 43 rank) (10+i) = _
        rw [frame_setLocal,if_neg (by omega),hb i hi']
      rw [hMap]
      apply List.ext_getElem
      · simp [hLookupLen]
      · intro i h1 h2
        simp [frame,List.getD_eq_getElem?_getD,h2]
    · simp only [List.map_cons,List.map_nil,frame_setLocal]
      simp only [show (7 : ℕ) ≠ 43 by decide,show (9 : ℕ) ≠ 43 by decide,
        show (40 : ℕ) ≠ 43 by decide,show (41 : ℕ) ≠ 43 by decide,show (42 : ℕ) ≠ 43 by decide,
        ite_true,ite_false]
      rw [ha 7 (by decide),ha 9 (by decide),hWidth,hLabels]
      change [_,_,_,frame loc (40+0),frame loc (40+1),frame loc (40+2)] = _
      rw [hc,hc,hc]
      rfl
  have hCost (slots : List ℕ) : ((slots.map v).map Expr.cost).sum = slots.length := by
    induction slots with
    | nil => rfl
    | cons a slots ih =>
      change 1+((slots.map v).map Expr.cost).sum = slots.length+1
      rw [ih,Nat.add_comm]
  apply Meets.of_body he
  unfold walshLocatorPhysicalLookupBody
  refine Ends.callToThen hRank ?_ ?_ hDepth ?_
  · rintro ret out ⟨hRet,hMem⟩
    subst ret out
    refine Ends.callTo hLookup ?_ ?_ hDepth ?_
    · intro r mem h
      change post (frame (setLocal (setLocal loc 43 rank) 0 r) 0) mem
      rw [frame_setLocal,if_pos (rfl : (0 : ℕ) = 0)]
      exact h
    · simpa only [hLookupArgs] using packedRankCallArgs
        (lim := lim) (frame (setLocal loc 43 rank)) μ packedRankedLookupSlots
    · simp only [hCost,packedRankSlots,packedRankedLookupSlots,List.length_range,
        List.length_append,List.length_map,List.length_cons,List.length_nil]
      omega
  · simpa only [hRankArgs] using packedRankCallArgs (lim := lim) (frame loc) μ packedRankSlots
  · simp only [hCost,packedRankSlots,List.length_range]
    omega

/-- Canonical argument layout shared by the concrete reader and the
weighted operand's context table. -/
def walshLocatorPhysicalArgs
    (normalPtr oppositePtr M k maskCtx gamma xi band bandWidth route arena side blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers leftTable rightTable
      shiftL shiftR routeFr decodePowers bits : ℕ) (right : Bool) : List ℤ :=
  [↑normalPtr,(((M+k) : ℕ) : ℤ),↑maskCtx,↑xi,↑oppositePtr,↑k,↑band,↑bandWidth,
    ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),↑route,↑arena,↑side,↑blocks,↑block,↑bands,
    ↑stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,↑lookupCtx,↑bandWidth,↑gamma,
    ↑xi,↑normalPtr,↑oppositePtr,↑M,↑k,(((M+k) : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,
    ↑routeCtx,↑shiftTableL,↑shiftTableR,↑powers,↑leftTable,↑rightTable,↑shiftL,↑shiftR,
    ↑routeFr,↑decodePowers,↑bits]

/-- Compute the packed rank from the raw locators and catalog, then
return the concrete masked physical coefficient. -/
theorem walshLocatorPhysicalLookup_band_meets
    {lim : Limits} {P : Program}
    {d entry pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hMaskCode : P[pMask]? = some (walshGlobalGoodCatalogBody pMaskKey pMaskFind))
    (hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody)
    (hMaskFind : P[pMaskFind]? = some (selectorMaskCatalogFindBody pMaskSearch))
    (hMaskSearch : P[pMaskSearch]? = some (selectorMaskLookupBody pMaskStep))
    (hMaskStep : P[pMaskStep]? = some selectorMaskLookupStepBody)
    (hNormalCode : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow))
    (hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+7 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+5 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMask0 : μ maskCtx = (maskLevels : ℤ))
    (hMask1 : μ (maskCtx+1) = (maskCount : ℤ))
    (hMask2 : μ (maskCtx+2) = (maskKeys : ℤ))
    (hMask3 : μ (maskCtx+3) = (maskPowers : ℤ))
    (hMask4 : μ (maskCtx+4) = (maskPayload : ℤ))
    (hMaskMono : ∀ a b, a ≤ b → b < maskCount → μ (maskKeys+a) ≤ μ (maskKeys+b))
    (hMaskLevels : maskCount < 2^maskLevels)
    (hMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (hMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (hMaskKeys : maskKeys+maskCount ≤ lim.space)
    (hMaskPay : maskPayload+maskCount ≤ lim.space)
    (hMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (hMaskPow : ∀ a < maskLevels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hMaskKeysFit : ∀ a < maskCount, |μ (maskKeys+a)| ≤ lim.word)
    (hMaskPayFit : ∀ a < maskCount, |μ (maskPayload+a)| ≤ lim.word)
    (hMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val) :
    let frequency := walshRawAddress Ξ opposite 1
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
    rank ≤ V → rank < 2^bits → (rank : ℤ) ≤ lim.word →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right) μ
      ((45*(M+k)+70*maskLevels+130+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
        (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)+55)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) := by
  intro frequency suffix rank hRankBound hRankBits hRankFit s t
  have hMaskRun := walshPhysicalMaskCatalog_meets (d := d+2) normal good
    hMaskCode hMaskKey hMaskFind hMaskSearch hMaskStep (by omega) hN hNormal hMaskCtx hSpace
    hFour hMaskCap hMask0 hMask1 hMask2 hMask3 hMask4 hMaskMono hMaskLevels hMaskLevelFit
    hMaskFit hMaskKeys hMaskPay hMaskPowers hMaskPow hMaskKeysFit hMaskPayFit
    hMaskSound hMaskComplete
  have hMaskCall := hMaskRun.mono le_rfl (fun _ _ h => And.intro (h.2.1 hc hgood) h.1)
  have hPackCall := walshAcceptedPackedRank_meets (d := d+1) good normal hc hgood Ξ opposite
    hPack hNormalCode hFrequencyCode hFrequencyRow (by omega) hN hO hΞ hNormal hOpp hXi hSpace
    hFour hMaskCap hOuterPow (hLookupArgs k (by simp))
    (hArgBounds (selectorPhysicalBandWidth good) (by simp)) hMaskCall hRankFit
  have hReadCall := walshRankedPhysicalLookup_band_meets (d := d+1)
    right good table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood frequency
    hRead hRelay hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma
    hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute
    hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep
    hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow hDecodeRegion
    hDecodeSep hBeforeRoute hRankBound hRankBits
  exact walshLocatorPhysicalLookup_meets _ _ rfl rfl rfl rfl he (by omega) hPackCall hReadCall

/-- Read a native-order band after authenticating the phase-local mask and rank. -/
theorem walshLocatorPhysicalLookup_nativeBand_meets
    {lim : Limits} {P : Program}
    {d entry pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hMaskCode : P[pMask]? = some (walshFixedPhaseMaskRankBody pMaskKey))
    (hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody)
    (hNormalCode : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow))
    (hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+7 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+2 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskExpected : μ maskCtx = selectorFiniteMaskKey (alignedNormalPrivate normal))
    (hMaskRank : μ (maskCtx+1) =
      ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val : ℤ)+1)
    (hMaskKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hMaskRankWord : ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val : ℤ)+1 ≤ lim.word) :
    let frequency := walshRawAddress Ξ opposite 1
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val
    rank ≤ V → rank < 2^bits → (rank : ℤ) ≤ lim.word →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right) μ
      ((45*(M+k)+85+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
        (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)+55)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshMaskBand (walshTranslatedBand table s t)
          (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)) normal opposite ∧
        Kept μ out fr) := by
  intro frequency suffix rank hRankBound hRankBits hRankFit s t
  have hMaskRun := walshFixedPhaseMaskRank_meets (d := d+2) normal
    (selectorFiniteMaskKey (alignedNormalPrivate normal)) hMaskCode hMaskKey
    (by omega) hN hNormal hMaskCtx hSpace hFour hMaskCap hMaskExpected hMaskRank
    hMaskKeyWord hMaskKeyWord hMaskRankWord
  have hMaskCall := hMaskRun.mono le_rfl (fun _ _ h => by simpa only [if_pos rfl] using h)
  have hPackCall := walshAcceptedPackedRankOf_meets (d := d+1) good order normal hc hgood Ξ opposite
    hPack hNormalCode hFrequencyCode hFrequencyRow (by omega) hN hO hΞ hNormal hOpp hXi hSpace
    hFour hMaskCap hOuterPow (hLookupArgs k (by simp))
    (hArgBounds (selectorPhysicalBandWidth good) (by simp)) hMaskCall hRankFit
  have hReadCall := walshRankedPhysicalLookup_bandOf_meets (d := d+1)
    right good order table Γ Ξ normal opposite QL QR shiftsL shiftsR i j capL capR hc hgood frequency
    hRead hRelay hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma
    hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute
    hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep
    hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow hDecodeRegion
    hDecodeSep hBeforeRoute hRankBound hRankBits
  exact walshLocatorPhysicalLookup_meets _ _ rfl rfl rfl rfl he (by omega) hPackCall hReadCall

/-- Load the fixed catalog, geometry, and scratch addresses from the
context; the two locator pointers are injected at their use sites. -/
private def locatorPhysicalContextExpr (i : ℕ) : Expr :=
  if i = 0 ∨ i = 25 then v 0
  else if i = 4 ∨ i = 26 then v 1
  else if i = 31 then v 2
  else M (v 3 +' k i)

def walshLocatorPhysicalContextArgs (normal opposite : ℕ) (right : Bool)
    (fields : ℕ → ℤ) : List ℤ :=
  (List.range 43).map fun i =>
    if i = 0 ∨ i = 25 then (normal : ℤ)
    else if i = 4 ∨ i = 26 then opposite
    else if i = 31 then walshLocatorBitWord right
    else fields i

def walshLocatorPhysicalContextBody (pLookup : ℕ) : Stmt :=
  .call pLookup ((List.range 43).map locatorPhysicalContextExpr) 0

theorem walshLocatorPhysicalContextArgs_eq (normal opposite : ℕ) (right : Bool)
    (fields : ℕ → ℤ) (args : List ℤ) (hLen : args.length = 43)
    (hNormal0 : frame args 0 = (normal : ℤ)) (hNormal25 : frame args 25 = (normal : ℤ))
    (hOpp4 : frame args 4 = (opposite : ℤ)) (hOpp26 : frame args 26 = (opposite : ℤ))
    (hSide : frame args 31 = walshLocatorBitWord right)
    (hFields : ∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      fields i = frame args i) :
    walshLocatorPhysicalContextArgs normal opposite right fields = args := by
  apply List.ext_getElem
  · simp [walshLocatorPhysicalContextArgs,hLen]
  · intro i hi hArgs
    simp only [walshLocatorPhysicalContextArgs,List.length_map,List.length_range] at hi
    simp only [walshLocatorPhysicalContextArgs,List.getElem_map,List.getElem_range]
    have hFrame : frame args i = args[i] := by
      simp [frame,List.getD_eq_getElem?_getD,hArgs]
    rw [← hFrame]
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact hNormal0.symm
      · exact hNormal25.symm
    · rename_i hn
      split
      · rename_i h
        rcases h with rfl | rfl
        · exact hOpp4.symm
        · exact hOpp26.symm
      · rename_i ho
        split
        · rename_i h
          subst i
          exact hSide.symm
        · exact hFields i hi (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
            (fun h => ho (Or.inl h)) (fun h => ho (Or.inr h)) (by assumption)

theorem walshLocatorPhysicalContext_meets {lim : Limits} {P : Program}
    {d entry pLookup normal opposite ctx time : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool)
    (he : P[entry]? = some (walshLocatorPhysicalContextBody pLookup))
    (hDepth : d < lim.depth) (hCtx : ctx+43 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (43 : ℤ) ≤ lim.word)
    (hLookup : Meets lim P pLookup (d+1)
      (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))) μ time post) :
    Meets lim P entry d [normal,opposite,walshLocatorBitWord right,ctx] μ (time+225) post := by
  let state : State := ⟨frame [normal,opposite,walshLocatorBitWord right,ctx],μ⟩
  have hSafe (i : ℕ) (hi : i < 43) : (locatorPhysicalContextExpr i).Safe lim state := by
    unfold locatorPhysicalContextExpr
    split <;> try trivial
    split <;> try trivial
    split <;> try trivial
    simp [state,Limits.Addr,abs_le]
    omega
  have hValue (i : ℕ) :
      (locatorPhysicalContextExpr i).val state =
        (if i = 0 ∨ i = 25 then (normal : ℤ)
         else if i = 4 ∨ i = 26 then opposite
         else if i = 31 then walshLocatorBitWord right else μ (ctx+i)) := by
    unfold locatorPhysicalContextExpr
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
  apply Meets.of_body he
  unfold walshLocatorPhysicalContextBody
  refine Ends.callTo hLookup (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · dsimp only [walshLocatorPhysicalContextArgs]
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hValue i)
  · have hCost : (((List.range 43).map locatorPhysicalContextExpr).map Expr.cost).sum ≤ 223 := by
      decide +kernel
    omega

open Classical in
/-- The signed-run operand calls the locator-computing relay only for an
accepted normal word and a matching run. -/
theorem walshLocatorWeightedOperand_meets {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pLookup normalPtr oppositePtr powers ctx fr M k goodFuel time : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hNRegion : normalPtr+(M+k) ≤ lim.space) (hORegion : oppositePtr+(M+k) ≤ lim.space)
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hPowRegion : powers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 43 ≤ lim.word)
    (hCtx : ctx+43 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hGood : Meets lim P pGood (d+1) [normalPtr,((M+k : ℕ) : ℤ),ctx] μ goodFuel
      (fun ret out => ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ))
    (hLookup : walshGlobalGood good normal → Meets lim P pLookup (d+2)
      (walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ time (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧
        Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx] μ
      (2*walshRawCountTime (M+k)+goodFuel+(time+225)+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
        Kept μ out fr) := by
  refine walshGlobalOperand_meets right run good Γ Ξ band normal opposite he hCount
    (by omega) hN hO hNRegion hORegion hPow hPowRegion hFr hSpace (by omega)
    (by omega) hRun hWeight hOutput hGood ?_
  intro hg
  exact walshLocatorPhysicalContext_meets right hReadCode (by omega) hCtx hSpace hSmall (hLookup hg)

/-- The good-word guard shares the rank catalog at context slot 2.
A positive (one-based) physical rank is converted to the boolean result
required by the signed-run operand. -/
def walshLocatorGoodGuardBody (pMask : ℕ) : Stmt :=
  .call pMask [v 0,v 1,M (v 2 +' k 2)] 3 ;;
  .ite (v 3 =' k 0) (.set 0 (k 0)) (.set 0 (k 1))

open Classical in
theorem walshLocatorGoodGuard_of_zero_iff_meets
    {lim : Limits} {P : Program} {d entry pMask normalPtr ctx maskCtx M k maskTime : ℕ}
    {μ : ℕ → ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (walshLocatorGoodGuardBody pMask))
    (hDepth : d < lim.depth)
    (hContext : ctx+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ))
    (hMask : Meets lim P pMask (d+1) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧ (ret = 0 ↔ ¬ walshGlobalGood good normal))) :
    Meets lim P entry d [normalPtr,((M+k : ℕ) : ℤ),ctx] μ (maskTime+25)
      (fun ret out => ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ) := by
  have hAddr : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  apply Meets.of_body he
  unfold walshLocatorGoodGuardBody
  refine Ends.callToThen hMask ?_ (by light_side [hMaskCtx,hAddr]) hDepth (by light_time)
  rintro ret out ⟨rfl,hIff⟩
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hz
    have h : ret = 0 := by simpa [Cond.Holds,Expr.val,Op.eval] using hz
    exact Ends.setTo 0 (by simp [if_neg (hIff.mp h)]) (by light_side) (by light_time)
  · intro hn
    have h : ret ≠ 0 := by simpa [Cond.Holds,Expr.val,Op.eval] using hn
    have hg : walshGlobalGood good normal := by
      by_contra hBad'
      exact h (hIff.mpr hBad')
    exact Ends.setTo 1 (by simp [if_pos hg]) (by light_side) (by light_time)

open Classical in
theorem walshLocatorGoodGuardOf_meets
    {lim : Limits} {P : Program} {d entry pMask normalPtr ctx maskCtx M k maskTime : ℕ}
    {μ : ℕ → ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (he : P[entry]? = some (walshLocatorGoodGuardBody pMask))
    (hDepth : d < lim.depth)
    (hContext : ctx+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ))
    (hMask : Meets lim P pMask (d+1) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧
        (∀ (hc : (alignedNormalPrivate normal).card = M)
          (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
          ret = ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normal → ret = 0))) :
    Meets lim P entry d [normalPtr,((M+k : ℕ) : ℤ),ctx] μ (maskTime+25)
      (fun ret out => ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ) := by
  refine walshLocatorGoodGuard_of_zero_iff_meets normal good he hDepth hContext hSpace
    hTwo hMaskCtx (hMask.mono le_rfl ?_)
  rintro ret out ⟨hOut,hGood,hBad⟩
  refine ⟨hOut,⟨?_,hBad⟩⟩
  rintro hzero ⟨hc,hg⟩
  have hpos := hGood hc hg
  omega

open Classical in
theorem walshLocatorGoodGuard_meets
    {lim : Limits} {P : Program} {d entry pMask normalPtr ctx maskCtx M k maskTime : ℕ}
    {μ : ℕ → ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k))
    (he : P[entry]? = some (walshLocatorGoodGuardBody pMask))
    (hDepth : d < lim.depth)
    (hContext : ctx+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ))
    (hMask : Meets lim P pMask (d+1) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧
        (∀ (hc : (alignedNormalPrivate normal).card = M)
          (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
          ret = ((selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normal → ret = 0))) :
    Meets lim P entry d [normalPtr,((M+k : ℕ) : ℤ),ctx] μ (maskTime+25)
      (fun ret out => ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ) :=
  walshLocatorGoodGuardOf_meets normal good (selectorPhysicalGoodRank good) he hDepth hContext hSpace hTwo hMaskCtx hMask

open Classical in
/-- The signed-run wrapper and accepted lookup share the same catalog context. -/
theorem walshLocatorGuardedWeightedOperandOf_meets {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pLookup pMask normalPtr oppositePtr powers ctx fr M k maskCtx maskTime time : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hDepth : d+1 < lim.depth)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hNRegion : normalPtr+(M+k) ≤ lim.space) (hORegion : oppositePtr+(M+k) ≤ lim.space)
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hPowRegion : powers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 43 ≤ lim.word)
    (hCtx : ctx+43 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hMask : Meets lim P pMask (d+2) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧
        (∀ (hc : (alignedNormalPrivate normal).card = M)
          (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
          ret = ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normal → ret = 0)))
    (hLookup : walshGlobalGood good normal → Meets lim P pLookup (d+2)
      (walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ time (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧
        Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx] μ
      (2*walshRawCountTime (M+k)+(maskTime+25)+(time+225)+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
        Kept μ out fr) := by
  exact walshLocatorWeightedOperand_meets right run good Γ Ξ band normal opposite
    he hCount hReadCode hDepth hN hO hNRegion hORegion hPow hPowRegion hFr hSpace
    hSmall hCtx hRun hWeight hOutput
    (walshLocatorGoodGuardOf_meets normal good order hGuard hDepth (by omega)
      hSpace (by omega) hMaskCtx hMask) hLookup

open Classical in
theorem walshLocatorGuardedWeightedOperand_meets {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pLookup pMask normalPtr oppositePtr powers ctx fr M k maskCtx maskTime time : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hDepth : d+1 < lim.depth)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hNRegion : normalPtr+(M+k) ≤ lim.space) (hORegion : oppositePtr+(M+k) ≤ lim.space)
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hPowRegion : powers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 43 ≤ lim.word)
    (hCtx : ctx+43 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hMask : Meets lim P pMask (d+2) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧
        (∀ (hc : (alignedNormalPrivate normal).card = M)
          (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
          ret = ((selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normal → ret = 0)))
    (hLookup : walshGlobalGood good normal → Meets lim P pLookup (d+2)
      (walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ time (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧
        Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx] μ
      (2*walshRawCountTime (M+k)+(maskTime+25)+(time+225)+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
        Kept μ out fr) :=
  walshLocatorGuardedWeightedOperandOf_meets right run good (selectorPhysicalGoodRank good) Γ Ξ band normal opposite
    he hCount hReadCode hGuard hDepth hMaskCtx hN hO hNRegion hORegion hPow hPowRegion hFr
    hSpace hSmall hCtx hRun hWeight hOutput hMask hLookup

/-- Exact argument recovery from the canonical RAM context. -/
theorem walshLocatorPhysicalContextArgs_of_seg
    {μ : ℕ → ℤ} {ctx normalPtr oppositePtr M k maskCtx gamma xi band bandWidth route arena side
      blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR powers leftTable
      rightTable shiftL shiftR routeFr decodePowers bits : ℕ} {right : Bool}
    (hLoad : Seg μ ctx (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      bandWidth route arena side blocks block bands stride lookupCtx routeCtx shiftTableL
      shiftTableR powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right)) :
    walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)) =
      walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
        bandWidth route arena side blocks block bands stride lookupCtx routeCtx shiftTableL
        shiftTableR powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right := by
  apply walshLocatorPhysicalContextArgs_eq normalPtr oppositePtr right _ _
    rfl rfl rfl rfl rfl rfl
  intro i hi _ _ _ _ _
  have hi' : i < (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      bandWidth route arena side blocks block bands stride lookupCtx routeCtx shiftTableL
      shiftTableR powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right).length := hi
  rw [hLoad.get hi']
  simp [frame,List.getD_eq_getElem?_getD,hi']

private def locatorContextWriteExprs : List Expr := (List.range 43).map (fun i => v (i+1))

/-- Emit the geometry and scratch context in the reader's own layout. -/
def walshLocatorPhysicalContextWriteBody : Stmt := selectorArenaEmit (v 0) 0 locatorContextWriteExprs

theorem walshLocatorPhysicalContextWrite_meets {lim : Limits} {P : Program}
    {d entry ctx : ℕ} {μ : ℕ → ℤ} (args : List ℤ) (hLen : args.length = 43)
    (he : P[entry]? = some walshLocatorPhysicalContextWriteBody)
    (hRoom : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValues : ∀ w ∈ args, |w| ≤ lim.word) :
    Meets lim P entry d ((ctx : ℤ)::args) μ 217 (fun _ out =>
      Seg out ctx args ∧ SameOutside μ out ctx 43) := by
  have hLength : locatorContextWriteExprs.length = args.length := by
    simp [locatorContextWriteExprs,hLen]
  have hTime : selectorArenaEmitTime (v 0) locatorContextWriteExprs = 217 := rfl
  apply Meets.of_body he
  unfold walshLocatorPhysicalContextWriteBody
  refine (selectorArenaEmit_ends ((ctx : ℤ)::args) (v 0) ctx 0 locatorContextWriteExprs args μ
    hLength (by simpa [locatorContextWriteExprs] using hRoom)
    hSpace (by intro; light_side) ?_).mono hTime.le ?_
  · intro i hi mem
    have hIndex : i < args.length := hLength ▸ hi
    have hVal := hValues args[i] (List.getElem_mem hIndex)
    simp [locatorContextWriteExprs,Expr.Gives,frame,List.getD_eq_getElem?_getD,hIndex,abs_le] at *
  · intro out h
    simpa [locatorContextWriteExprs] using h

/-- The context stores the comparison key and the one-based native rank. -/
def walshFixedPhaseMaskFields {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (phase : ↥good) : List ℤ :=
  [selectorFiniteMaskKey phase.val.val, ((order phase).val : ℤ)+1]

theorem walshFixedPhaseMaskFields_get {M k ctx : ℕ} {μ : ℕ → ℤ}
    {good : Finset (WalshBandBlock M k)} (order : ↥good ≃ Fin good.card) (phase : ↥good)
    (hLoad : Seg μ ctx (walshFixedPhaseMaskFields order phase)) :
    μ ctx = selectorFiniteMaskKey phase.val.val ∧
      μ (ctx+1) = ((order phase).val : ℤ)+1 := by
  exact ⟨by simpa [walshFixedPhaseMaskFields] using hLoad.get (i := 0) (by simp [walshFixedPhaseMaskFields]), hLoad.get (i := 1) (by simp [walshFixedPhaseMaskFields])⟩

theorem walshFixedPhaseMask_mem_iff {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (phase : ↥good) (normal : Fin (M+k) → Fin 4)
    (hPhase : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      (⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ : ↥good) = phase) :
    selectorFiniteMaskKey (alignedNormalPrivate normal) = selectorFiniteMaskKey phase.val.val ↔
      walshGlobalGood good normal := by
  constructor
  · intro hKey
    have hMask := selectorFiniteMaskKey_injective hKey
    have hc : (alignedNormalPrivate normal).card = M := hMask ▸ phase.val.property
    refine ⟨hc, ?_⟩
    have hBlock : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = phase.val :=
      Subtype.ext hMask
    rw [hBlock]
    exact phase.property
  · rintro ⟨hc,hg⟩
    exact congrArg (fun q : ↥good => selectorFiniteMaskKey q.val.val) (hPhase hc hg)

def walshFixedPhaseMaskWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2]

theorem walshFixedPhaseMaskWrite_meets {lim : Limits} {P : Program}
    {d entry ctx M k : ℕ} {μ : ℕ → ℤ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (phase : ↥good)
    (he : P[entry]? = some walshFixedPhaseMaskWriteBody)
    (hRoom : ctx+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hKeyFit : |selectorFiniteMaskKey phase.val.val| ≤ lim.word)
    (hRankFit : ((order phase).val : ℤ)+1 ≤ lim.word) :
    Meets lim P entry d ((ctx : ℤ)::walshFixedPhaseMaskFields order phase) μ 12
      (fun _ out => Seg out ctx (walshFixedPhaseMaskFields order phase) ∧ SameOutside μ out ctx 2) := by
  apply Meets.of_body he
  unfold walshFixedPhaseMaskWriteBody
  refine (selectorArenaEmit_ends _ (v 0) ctx 0 [v 1,v 2]
    (walshFixedPhaseMaskFields order phase) μ rfl
    (by simpa using hRoom) hSpace (by intro; light_side) ?_).mono (by decide) ?_
  · intro i hi mem
    have h : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases h with rfl | rfl
    · simp [walshFixedPhaseMaskFields,Expr.Gives,frame,abs_le] at *
    · simp [walshFixedPhaseMaskFields,Expr.Gives,frame,abs_le] at *
  · intro out h
    simpa using h

/-- Compute the comparison key from the global mask's dense bits and publish
it with the phase index supplied by the native catalog traversal. -/
def walshFixedPhaseMaskFromBitsBody (pKey pWrite : ℕ) : Stmt :=
  .call pKey [v 0,v 1,v 2] 5 ;;
  .call pWrite [v 3,v 5,v 4 +' k 1] 0

theorem walshFixedPhaseMaskFromBits_meets {lim : Limits} {P : Program}
    {d entry pKey pWrite ctx radices digits M k : ℕ} {μ : ℕ → ℤ}
    {good : Finset (WalshBandBlock M k)} (order : ↥good ≃ Fin good.card) (phase : ↥good)
    (he : P[entry]? = some (walshFixedPhaseMaskFromBitsBody pKey pWrite))
    (hKey : P[pKey]? = some selectorKeyRankBody)
    (hWrite : P[pWrite]? = some walshFixedPhaseMaskWriteBody)
    (hDepth : d < lim.depth)
    (hRadix : ∀ i < M+k, μ (radices+i) = 2)
    (hDigit : ∀ i : Fin (M+k), μ (digits+i.val) = if i ∈ phase.val.val then 1 else 0)
    (hRadices : radices+(M+k) ≤ lim.space) (hDigits : digits+(M+k) ≤ lim.space)
    (hRoom : ctx+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hRankFit : ((order phase).val : ℤ)+1 ≤ lim.word) :
    Meets lim P entry d [((M+k : ℕ) : ℤ),radices,digits,ctx,(order phase).val]
      μ (40*(M+k)+60) (fun _ out =>
        Seg out ctx (walshFixedPhaseMaskFields order phase) ∧ SameOutside μ out ctx 2) := by
  let digit (i : ℕ) : ℕ := if h : i < M+k then if ⟨i,h⟩ ∈ phase.val.val then 1 else 0 else 0
  have hCap' : ∀ i ≤ M+k, (selectorKeySpace (fun _ => 2) i : ℤ) ≤ lim.word := by
    intro i hi
    rw [selectorBinaryKeySpace]
    exact (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hi)).trans hCap
  have hKeyFit : |selectorFiniteMaskKey phase.val.val| ≤ lim.word := by
    have hLt := selectorKeyRank_lt (fun _ => 2) digit (M+k)
      (fun i hi => by dsimp [digit]; rw [dif_pos hi]; split <;> decide)
    rw [selectorBinaryKeySpace] at hLt
    change |(selectorKeyRank (fun _ => 2) digit (M+k) : ℤ)| ≤ lim.word
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr hLt.le).trans hCap
  have hKeyRun := selectorKeyRank_meets (d := d+1) (digit := digit) hKey hRadix
    (fun i hi => by simpa [digit,hi] using hDigit ⟨i,hi⟩)
    (fun i hi => by dsimp [digit]; rw [dif_pos hi]; split <;> decide)
    hCap' (fun i hi => by simpa [selectorBinaryKeySpace] using hCap' 1 (by omega))
    hRadices hDigits hSpace
  have hWriter := walshFixedPhaseMaskWrite_meets (d := d+1) (μ := μ) order phase
    hWrite hRoom hSpace hKeyFit hRankFit
  apply Meets.of_body he
  unfold walshFixedPhaseMaskFromBitsBody
  light_call hKeyRun with ret mem hPost
  obtain ⟨hRet,rfl⟩ := hPost
  change ret = selectorFiniteMaskKey phase.val.val at hRet
  subst ret
  refine Ends.callLast hWriter ?_ (by light_side [walshFixedPhaseMaskFields]) hDepth (by light_time)
  intro ret out h
  exact h

/-- Generate mask bits once and use the result to initialize the weighted reader. -/
def walshFixedPhaseMaskSetupBody (pBits pContext : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pContext [v 6,v 7,v 5,v 8,v 9] 0

theorem walshFixedPhaseMaskSetup_meets {lim : Limits} {P : Program}
    {d entry pBits pContext pKey pWrite M k masks places fr powers bits dst radices ctx fuel : ℕ}
    {μ : ℕ → ℤ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (phase : ↥good)
    (he : P[entry]? = some (walshFixedPhaseMaskSetupBody pBits pContext))
    (hContext : P[pContext]? = some (walshFixedPhaseMaskFromBitsBody pKey pWrite))
    (hKey : P[pKey]? = some selectorKeyRankBody)
    (hWrite : P[pWrite]? = some walshFixedPhaseMaskWriteBody)
    (hDepth : d+1 < lim.depth)
    (hGenerate : Meets lim P pBits (d+1) [masks,places,fr,powers,bits,dst,((M+k : ℕ) : ℤ)] μ fuel
      (fun _ out => (∀ j : Fin (M+k), out (dst+j.val) =
        walshLocatorBitWord ((selectorPhysicalGoodMask phase.val).testBit j.val)) ∧
        ∀ x < fr, Outside dst (M+k) x → out x = μ x))
    (hRadix : ∀ i < M+k, μ (radices+i) = 2)
    (hRadices : radices+(M+k) ≤ fr) (hDigits : dst+(M+k) ≤ fr)
    (hRoom : ctx+2 ≤ fr) (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSep : Apart radices (M+k) dst (M+k))
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hRankFit : ((order phase).val : ℤ)+1 ≤ lim.word) :
    Meets lim P entry d [masks,places,fr,powers,bits,dst,((M+k : ℕ) : ℤ),radices,ctx,
      (order phase).val] μ (fuel+40*(M+k)+95) (fun _ out =>
        Seg out ctx (walshFixedPhaseMaskFields order phase) ∧
        ∀ x < fr, Outside dst (M+k) x → Outside ctx 2 x → out x = μ x) := by
  apply Meets.of_body he
  unfold walshFixedPhaseMaskSetupBody
  light_call hGenerate with ret mem hPost
  have hDigits' (j : Fin (M+k)) : mem (dst+j.val) = if j ∈ phase.val.val then 1 else 0 := by
    rw [hPost.1 j]
    change walshLocatorBitWord ((walshWordIndex _ (fun t => decide (t ∈ phase.val.val))).val.testBit j.val) = _
    rw [walshWordIndex_testBit]
    by_cases hj : j ∈ phase.val.val <;> simp [hj,walshLocatorBitWord]
  have hRun := walshFixedPhaseMaskFromBits_meets (d := d+1) order phase hContext hKey hWrite
    (by omega) (fun i hi => (hPost.2 _ (by omega)
      (by unfold Apart at hSep; unfold Outside; omega)).trans (hRadix i hi))
    hDigits' (hRadices.trans hFr) (hDigits.trans hFr) (hRoom.trans hFr) hSpace hCap hRankFit
  refine Ends.callLast hRun ?_ (by light_side) (by omega) (by light_time)
  intro result out h
  exact ⟨h.1,fun x hx hd hc => (h.2 x hc).trans (hPost.2 x hx hd)⟩

def walshConcreteLocatorWeightedTime (M k maskLevels bits : ℕ) : ℕ :=
  let maskTime := 45*(M+k)+70*maskLevels+130
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  2*walshRawCountTime (M+k)+(maskTime+25)+
    (rankTime+(216*bits+326+baseReadTime)+55+225)+150

open Classical in
/-- Signed weighted reads use the concrete locator-to-band program and
its shared catalog through the canonical context. -/
theorem walshConcreteLocatorWeightedOperand_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pContextRead pOperandLookup pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup))
    (hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hMaskCode : P[pMask]? = some (walshGlobalGoodCatalogBody pMaskKey pMaskFind))
    (hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody)
    (hMaskFind : P[pMaskFind]? = some (selectorMaskCatalogFindBody pMaskSearch))
    (hMaskSearch : P[pMaskSearch]? = some (selectorMaskLookupBody pMaskStep))
    (hMaskStep : P[pMaskStep]? = some selectorMaskLookupStepBody)
    (hNormalCode : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow))
    (hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+5 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMask0 : μ maskCtx = (maskLevels : ℤ))
    (hMask1 : μ (maskCtx+1) = (maskCount : ℤ))
    (hMask2 : μ (maskCtx+2) = (maskKeys : ℤ))
    (hMask3 : μ (maskCtx+3) = (maskPowers : ℤ))
    (hMask4 : μ (maskCtx+4) = (maskPayload : ℤ))
    (hMaskMono : ∀ a b, a ≤ b → b < maskCount → μ (maskKeys+a) ≤ μ (maskKeys+b))
    (hMaskLevels : maskCount < 2^maskLevels)
    (hMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (hMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (hMaskKeys : maskKeys+maskCount ≤ lim.space)
    (hMaskPay : maskPayload+maskCount ≤ lim.space)
    (hMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (hMaskPow : ∀ a < maskLevels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hMaskKeysFit : ∀ a < maskCount, |μ (maskKeys+a)| ≤ lim.word)
    (hMaskPayFit : ∀ a < maskCount, |μ (maskPayload+a)| ≤ lim.word)
    (hMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      μ (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (hContextFit : ctx+43 ≤ lim.space) (hLarge : (43 : ℤ) ≤ lim.word)
    (hWeightPow : ∀ a ≤ M+k, μ (weightPowers+a) = (2 : ℤ)^a)
    (hWeightRegion : weightPowers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hRun : |run| ≤ lim.word) (hWeight : (2 : ℤ)^(M+k) ≤ lim.word) :
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get i) (shiftsR.get j))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ a < 43, a ≠ 0 → a ≠ 25 → a ≠ 4 → a ≠ 26 → a ≠ 31 →
      μ (ctx+a) = frame args a) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] μ
      (walshConcreteLocatorWeightedTime M k maskLevels bits)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ masked run normal opposite ∧
        Kept μ out fr) := by
  intro frequency masked args hLoad hRanks hOutput
  let maskTime := 45*(M+k)+70*maskLevels+130
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  change Meets lim P entry d _ μ
    (2*walshRawCountTime (M+k)+(maskTime+25)+
      (rankTime+(216*bits+326+baseReadTime)+55+225)+150) _
  have hMaskCtxWord : μ (ctx+2) = (maskCtx : ℤ) := by
    simpa only [show frame args 2 = (maskCtx : ℤ) by rfl] using
      hLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMaskRun := walshPhysicalMaskCatalog_meets (d := d+2) normal good
    hMaskCode hMaskKey hMaskFind hMaskSearch hMaskStep (by omega) hN hNormal hMaskCtx hSpace
    hFour hMaskCap hMask0 hMask1 hMask2 hMask3 hMask4 hMaskMono hMaskLevels hMaskLevelFit
    hMaskFit hMaskKeys hMaskPay hMaskPowers hMaskPow hMaskKeysFit hMaskPayFit
    hMaskSound hMaskComplete
  refine walshLocatorGuardedWeightedOperand_meets right run good Γ Ξ masked normal opposite
    he hCount hContextRead hGuard (by omega) hMaskCtxWord hN hO hNormal hOpp hWeightPow
    hWeightRegion hFr hSpace hLarge hContextFit hRun hWeight hOutput hMaskRun ?_
  rintro ⟨hc,hgood⟩
  have ⟨hrV,hrBits,hrFit⟩ := hRanks hc hgood
  have hReadRun := walshLocatorPhysicalLookup_band_meets (d := d+2) right good table Γ Ξ normal
    opposite QL QR shiftsL shiftsR i j capL capR hc hgood hLookupEntry hPack hRead hMaskCode
    hMaskKey hMaskFind hMaskSearch hMaskStep hNormalCode hFrequencyCode hFrequencyRow hRelay
    hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hInnerPow
    hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft hRight hLookup
    hRouteRegion hRegion hLoaded hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks
    hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    hShiftL hShiftR hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW
    hMaxL hDecodePow hDecodeRegion hDecodeSep hBeforeRoute hMaskCtx hMaskCap hMask0 hMask1
    hMask2 hMask3 hMask4 hMaskMono hMaskLevels hMaskLevelFit hMaskFit hMaskKeys hMaskPay
    hMaskPowers hMaskPow hMaskKeysFit hMaskPayFit hMaskSound hMaskComplete hrV hrBits hrFit
  rw [walshLocatorPhysicalContextArgs_eq normalPtr oppositePtr right _ args
    rfl rfl rfl rfl rfl rfl hLoad]
  refine hReadRun.mono ?_ (fun _ _ h => h)
  have hRouteCost := selectorBandRouteTime_le (width := selectorPhysicalBandWidth good)
    (labels := 2^k) (bits := bits) hrBits
  dsimp only [frequency] at hRouteCost
  dsimp only [rankTime,maskTime,baseReadTime]
  omega

def walshNativeLocatorWeightedTime (M k bits : ℕ) : ℕ :=
  let maskTime := 45*(M+k)+85
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  2*walshRawCountTime (M+k)+(maskTime+25)+
    (rankTime+(216*bits+326+baseReadTime)+55+225)+150

open Classical in
/-- Evaluate a weighted operand using the native order and its phase-local mask. -/
theorem walshNativeLocatorWeightedOperand_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pContextRead pOperandLookup pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx ctx weightPowers : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (table : WalshBandTransform ℤ M k) (phase : ↥good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup))
    (hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay))
    (hMaskCode : P[pMask]? = some (walshFixedPhaseMaskRankBody pMaskKey))
    (hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody)
    (hNormalCode : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow))
    (hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute))
    (hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ a : Fin (M+k), μ (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), μ (oppositePtr+a.val) = ((opposite a).val : ℤ))
    (hΓ : ∀ (a : Fin M) (b : Fin (M+k)), μ (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (hΞ : ∀ (a : Fin k) (b : Fin (M+k)), μ (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoadedOf μ base order table)
    (hValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (hRoute : route+3 ≤ lim.space)
    (hBandBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (hLookupArgs : ∀ a ∈ ([gamma,xi,normalPtr,oppositePtr,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (hGroup : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hReadPrefix : normalPtr+(M+k) ≤ min lookupCtx routeCtx ∧ oppositePtr+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ powers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (hRouteDataSep : Apart route 3 routeCtx 10)
    (hTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (hRouteFr : fr ≤ routeCtx) (hLookupFr : fr ≤ lookupCtx)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hRouteSep : Apart routeCtx 10 lookupCtx 3)
    (hTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (hDecodeFr : route+4 ≤ routeFr) (hSavedFr : fr ≤ route)
    (hDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hDecodeLabels : Emod.Pre lim (2^k) V routeFr)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBeforeRoute :
      normalPtr+(M+k) ≤ route ∧ oppositePtr+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ powers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (hMaskCtx : maskCtx+2 ≤ lim.space)
    (hMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPhaseKey : μ maskCtx = selectorFiniteMaskKey phase.val.val)
    (hPhaseRank : μ (maskCtx+1) = ((order phase).val : ℤ)+1)
    (hPhaseKeyWord : |selectorFiniteMaskKey phase.val.val| ≤ lim.word)
    (hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hPhaseRankWord : ((order phase).val : ℤ)+1 ≤ lim.word)
    (hContextFit : ctx+43 ≤ lim.space) (hLarge : (43 : ℤ) ≤ lim.word)
    (hWeightPow : ∀ a ≤ M+k, μ (weightPowers+a) = (2 : ℤ)^a)
    (hWeightRegion : weightPowers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hRun : |run| ≤ lim.word) (hWeight : (2 : ℤ)^(M+k) ≤ lim.word) :
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get i) (shiftsR.get j))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ a < 43, a ≠ 0 → a ≠ 25 → a ≠ 4 → a ≠ 26 → a ≠ 31 →
      μ (ctx+a) = frame args a) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = phase.val),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSuffixRankOf order
          (walshAcceptedNormalSuffix good normal hc (hg.symm ▸ phase.property) frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood {phase.val} normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right {phase.val} Γ Ξ masked normal opposite)| ≤ lim.word) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] μ
      (walshNativeLocatorWeightedTime M k bits)
      (fun ret out => ret = walshGlobalOperand right {phase.val} Γ Ξ masked run normal opposite ∧
        Kept μ out fr) := by
  intro frequency masked args hLoad hRanks hOutput
  let maskTime := 45*(M+k)+85
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  change Meets lim P entry d _ μ
    (2*walshRawCountTime (M+k)+(maskTime+25)+
      (rankTime+(216*bits+326+baseReadTime)+55+225)+150) _
  have hMaskCtxWord : μ (ctx+2) = (maskCtx : ℤ) := by
    simpa only [show frame args 2 = (maskCtx : ℤ) by rfl] using
      hLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMatch : selectorFiniteMaskKey (alignedNormalPrivate normal) =
      selectorFiniteMaskKey phase.val.val ↔ walshGlobalGood {phase.val} normal :=
    walshFixedPhaseMask_mem_iff (good := {phase.val})
      ⟨phase.val,Finset.mem_singleton_self _⟩ normal (fun hc hg =>
        Subtype.ext (Finset.mem_singleton.mp hg))
  have hMask := walshFixedPhaseMaskRank_meets (d := d+2) normal
    (selectorFiniteMaskKey phase.val.val) hMaskCode hMaskKey
    (by omega) hN hNormal hMaskCtx hSpace hFour hMaskCap hPhaseKey hPhaseRank
    hPhaseKeyWord hKeyWord hPhaseRankWord
  have hMaskRun : Meets lim P pMask (d+2) [normalPtr,((M+k : ℕ) : ℤ),maskCtx] μ maskTime
      (fun ret out => out = μ ∧ (ret = 0 ↔ ¬ walshGlobalGood {phase.val} normal)) :=
    hMask.mono le_rfl (fun ret out h => by
      refine ⟨h.2, ?_⟩
      rw [h.1, ← hMatch]
      split <;> simp_all <;> omega)
  have hGuardRun := walshLocatorGoodGuard_of_zero_iff_meets normal {phase.val} hGuard
    (by omega) (by omega) hSpace (by omega) hMaskCtxWord hMaskRun
  refine walshLocatorWeightedOperand_meets right run {phase.val} Γ Ξ masked normal opposite
    he hCount hContextRead (by omega) hN hO hNormal hOpp hWeightPow hWeightRegion hFr
    hSpace hLarge hContextFit hRun hWeight hOutput hGuardRun ?_
  rintro ⟨hc,hgood⟩
  have hBlock := Finset.mem_singleton.mp hgood
  have hCatalog : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good :=
    hBlock.symm ▸ phase.property
  have hPrivate : alignedNormalPrivate normal = phase.val.val := congrArg Subtype.val hBlock
  have hOrder : (order ⟨⟨alignedNormalPrivate normal,hc⟩,hCatalog⟩).val = (order phase).val :=
    congrArg (fun q : ↥good => (order q).val) (Subtype.ext hBlock)
  have ⟨hrV,hrBits,hrFit⟩ := hRanks hc hBlock
  have hReadRun := walshLocatorPhysicalLookup_nativeBand_meets (d := d+2) right good order table Γ Ξ normal
    opposite QL QR shiftsL shiftsR i j capL capR hc hCatalog hLookupEntry hPack hRead hMaskCode
    hMaskKey hNormalCode hFrequencyCode hFrequencyRow hRelay
    hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hInnerPow
    hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft hRight hLookup
    hRouteRegion hRegion hLoaded hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks
    hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    hShiftL hShiftR hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW
    hMaxL hDecodePow hDecodeRegion hDecodeSep hBeforeRoute hMaskCtx hMaskCap
    (by rwa [hPrivate]) (by rwa [hOrder]) hKeyWord (by rwa [hOrder])
    hrV hrBits hrFit
  rw [walshLocatorPhysicalContextArgs_eq normalPtr oppositePtr right _ args
    rfl rfl rfl rfl rfl rfl hLoad]
  refine hReadRun.mono ?_ (fun _ _ h => ⟨h.1.trans ?_,h.2⟩)
  swap
  · exact walshGlobalRead_eq_singleton_of_private right good phase.val phase.property Γ Ξ
      masked normal opposite hPrivate
  have hRouteCost := selectorBandRouteTime_le (width := selectorPhysicalBandWidth good)
    (labels := 2^k) (bits := bits) hrBits
  dsimp only [frequency] at hRouteCost
  dsimp only [rankTime,maskTime,baseReadTime]
  omega

/-- The concrete weighted reader, including both catalog searches and
rank decoding, adds at most a squared-logarithmic cost per raw cell. -/
theorem walshConcreteLocatorWeightedTime_logSq_le {n M k maskLevels bits maskScale bitScale : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1)) :
    walshConcreteLocatorWeightedTime M k maskLevels bits ≤
      (9500+140*maskScale+216*bitScale)*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hSq : L ≤ L^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hOne := hL.trans hSq
  have hRelay := walshPhysicalLookupRelayTime_logSq_le hM hk
  change M ≤ 3*L at hM
  change k ≤ 3*L at hk
  change maskLevels ≤ maskScale*L at hMask
  change bits ≤ bitScale*L at hBits
  change _ ≤ 5128*L^2 at hRelay
  have hRank : k*(60*(M+k)+75) ≤ 1080*L^2+225*L := by
    calc
      _ ≤ (3*L)*(360*L+75) := Nat.mul_le_mul hk (by omega)
      _ = _ := by ring
  have hMasks := Nat.mul_le_mul_left maskScale hSq
  have hBitLen := Nat.mul_le_mul_left bitScale hSq
  change _ ≤ (9500+140*maskScale+216*bitScale)*L^2
  unfold walshConcreteLocatorWeightedTime walshRawCountTime walshLocatorRankTime walshLocatorParityRowTime
  dsimp only
  rw [show 60*(M+k)+20+55 = 60*(M+k)+75 by omega]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem walshNativeLocatorWeightedTime_le (M k bits : ℕ) :
    walshNativeLocatorWeightedTime M k bits ≤ walshConcreteLocatorWeightedTime M k 0 bits := by
  unfold walshNativeLocatorWeightedTime walshConcreteLocatorWeightedTime
  dsimp only
  omega

theorem walshNativeLocatorWeightedTime_logSq_le {n M k bits bitScale : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1)) :
    walshNativeLocatorWeightedTime M k bits ≤
      (9500+216*bitScale)*(Nat.log 2 n+1)^2 := by
  have h := walshConcreteLocatorWeightedTime_logSq_le (maskLevels := 0) (maskScale := 0)
    hM hk (by simp) hBits
  exact (walshNativeLocatorWeightedTime_le M k bits).trans (by simpa using h)

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalWeightedOperand` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Classical Filter APSP.PriceCertificate

/-- Per-incidence geometry and scratch addresses come from a fixed record.
The caller supplies both raw words and the orientation. -/
private def walshPhysicalOperandRelayExpr (i : ℕ) : Expr :=
  if i = 13 then v 0 else if i = 14 then v 1 else if i = 21 then v 2
  else M (v 3 +' k i)

def walshPhysicalOperandRelayArgs (normal opposite : ℕ) (right : Bool)
    (fields : ℕ → ℤ) : List ℤ :=
  (List.range 30).map fun i =>
    if i = 13 then (normal : ℤ) else if i = 14 then (opposite : ℤ) else if i = 21 then walshLocatorBitWord right
    else fields i

def walshPhysicalOperandRelayBody (pRelay : ℕ) : Stmt :=
  .call pRelay ((List.range 30).map walshPhysicalOperandRelayExpr) 0

def walshPhysicalOperandRelayTime (fuel : ℕ) : ℕ := fuel+160

theorem walshPhysicalOperandRelay_meets {lim : Limits} {P : Program}
    {d entry pRelay normal opposite ctx fuel : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshPhysicalOperandRelayBody pRelay))
    (hDepth : d < lim.depth) (hCtx : ctx+30 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 30 ≤ lim.word)
    (hRelay : Meets lim P pRelay (d+1)
      (walshPhysicalOperandRelayArgs normal opposite right (fun i => μ (ctx+i))) μ fuel post) :
    Meets lim P entry d [normal,opposite,walshLocatorBitWord right,ctx] μ
      (walshPhysicalOperandRelayTime fuel) post := by
  let state : State := ⟨frame [normal,opposite,walshLocatorBitWord right,ctx],μ⟩
  have hSafe (i : ℕ) (hi : i < 30) : (walshPhysicalOperandRelayExpr i).Safe lim state := by
    unfold walshPhysicalOperandRelayExpr
    split <;> try trivial
    split <;> try trivial
    split <;> try trivial
    simp [state,Limits.Addr,abs_le]
    omega
  have hValue (i : ℕ) :
      (walshPhysicalOperandRelayExpr i).val state =
        (if i = 13 then (normal : ℤ) else if i = 14 then (opposite : ℤ) else
          if i = 21 then walshLocatorBitWord right else μ (ctx+i)) := by
    unfold walshPhysicalOperandRelayExpr
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
  apply Meets.of_body he
  unfold walshPhysicalOperandRelayBody walshPhysicalOperandRelayTime
  refine Ends.callTo hRelay (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · dsimp [walshPhysicalOperandRelayArgs]
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hValue i)
  · have hCost : (((List.range 30).map walshPhysicalOperandRelayExpr).map Expr.cost).sum ≤ 158 := by
      decide +kernel
    omega

/-- Reuse the existing signed-run operand routine with the physical-band
read as its coefficient callback. Descriptor writes are outside the
protected memory of the caller. -/
theorem walshPhysicalWeightedOperand_meets {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pRelay normalPtr oppositePtr powers ctx fr M k goodFuel relayFuel : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshPhysicalOperandRelayBody pRelay))
    (hDepth : d+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hNRegion : normalPtr+(M+k) ≤ lim.space) (hORegion : oppositePtr+(M+k) ≤ lim.space)
    (hPow : ∀ j ≤ M+k, μ (powers+j) = (2 : ℤ)^j)
    (hPowRegion : powers+(M+k)+1 ≤ fr) (hFr : fr ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 30 ≤ lim.word)
    (hCtx : ctx+30 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hOutput : walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ band normal opposite)| ≤ lim.word)
    (hGood : Meets lim P pGood (d+1) [normalPtr,((M+k : ℕ) : ℤ),ctx] μ goodFuel (fun ret out =>
      ret = (if walshGlobalGood good normal then 1 else 0) ∧ out = μ))
    (hRelay : walshGlobalGood good normal → Meets lim P pRelay (d+2)
      (walshPhysicalOperandRelayArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ relayFuel (fun ret out => ret = walshGlobalRead right good Γ Ξ band normal opposite ∧ Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx] μ
      (2*walshRawCountTime (M+k)+goodFuel+walshPhysicalOperandRelayTime relayFuel+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧ Kept μ out fr) := by
  refine walshGlobalOperand_meets right run good Γ Ξ band normal opposite he hCount
    (by omega) hN hO hNRegion hORegion hPow hPowRegion hFr hSpace (by omega)
    (by omega) hRun hWeight hOutput hGood ?_
  intro hg
  exact walshPhysicalOperandRelay_meets right _ hReadCode (by omega) hCtx hSpace hSmall
    (hRelay hg)

theorem walshPhysicalWeightedOperandTime_logSq_le {n M k goodFuel goodScale : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hGood : goodFuel ≤ goodScale*(Nat.log 2 n+1)^2) :
    2*walshRawCountTime (M+k)+goodFuel+
      walshPhysicalOperandRelayTime (walshPhysicalLookupRelayTime
        (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))+150 ≤
      (5958+goodScale)*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hSq : L ≤ L^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hSq1 := hL.trans hSq
  have hRelay := walshPhysicalLookupRelayTime_logSq_le hM hk
  change walshPhysicalLookupRelayTime _ ≤ 5128*L^2 at hRelay
  change M ≤ 3*L at hM
  change k ≤ 3*L at hk
  change goodFuel ≤ goodScale*L^2 at hGood
  change _ ≤ (5958+goodScale)*L^2
  unfold walshRawCountTime walshPhysicalOperandRelayTime
  rw [Nat.add_mul]
  omega

/-- The weighted reads and run guards fit the high-read exponent when
charged to the certified high incidence count. -/
theorem walshPhysicalWeightedOperandScheduleFuel_saved {J : Type*}
    (C : ℝ) (hC : 0 ≤ C) (goodScale : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset J) (M k goodFuel : J → ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ i ∈ calls, M i ≤ 3*(Nat.log 2 n+1) ∧ k i ≤ 3*(Nat.log 2 n+1) ∧
        goodFuel i ≤ goodScale*(Nat.log 2 n+1)^2) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ i ∈ calls, ((2*walshRawCountTime (M i+k i)+goodFuel i+
        walshPhysicalOperandRelayTime (walshPhysicalLookupRelayTime
          (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel (M i) (k i))))+150 : ℕ) : ℝ)) ≤
        (C*((((5958+goodScale : ℕ) : ℝ))*(2/Real.log 2)^2))*
          (n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [walshPhysicalReadScheduleFuel_logSq_le (J := J) C (1/10^13)
    (5958+goodScale) hC (by norm_num), eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro calls M k goodFuel phase localRate hPhase hRate hFields hCount
  have hReads := hBound calls
    (fun i => 2*walshRawCountTime (M i+k i)+goodFuel i+
      walshPhysicalOperandRelayTime (walshPhysicalLookupRelayTime
        (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel (M i) (k i))))+150)
    (savedHighSparseIncidenceExponent phase localRate) (fun i hi =>
      walshPhysicalWeightedOperandTime_logSq_le (hFields i hi).1 (hFields i hi).2.1 (hFields i hi).2.2) hCount
  have hRate' := savedHighSparseIncidenceExponent_le_read phase localRate (1/10^13) hPhase hRate le_rfl
  exact hReads.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hRate') (by positivity))

end APSPResearch

end

/-! ### merged from `OracleWalshWeightedReadBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- One operand descriptor contains the two word pointers, their length,
orientation, signed run, power table and physical relay context. -/
def walshWeightedReadWords (normal opposite len : ℕ) (right : Bool) (run : ℤ)
    (powers ctx : ℕ) : List ℤ :=
  [normal,opposite,len,walshLocatorBitWord right,run,powers,ctx]

private def walshWeightedReadExprs : List Expr :=
  (List.range 7).map (fun i => M (v 3 +' k i))

/-- Feed a packed operand to the existing signed-run reader and save its
value directly into the contiguous matrix-input array. -/
def walshWeightedReadJobBody (pOperand : ℕ) : Stmt :=
  .set 3 (v 0 +' k 7 *' v 1) ;;
  .call pOperand walshWeightedReadExprs 4 ;;
  .store (v 2) (v 4) ;;
  .set 0 (k 0)

def walshWeightedReadJobTime (fuel : ℕ) : ℕ := fuel+65

theorem walshWeightedReadJob_meets {lim : Limits} {P : Program}
    {d entry pOperand base i dst fr fuel : ℕ} {μ : ℕ → ℤ} {value : ℤ}
    (he : P[entry]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hRow : base+7*i+7 ≤ lim.space) (hDst : dst < fr)
    (hSmall : 7 ≤ lim.word) (hValue : |value| ≤ lim.word)
    (hOperand : Meets lim P pOperand (d+1)
      ((List.range 7).map fun j => μ (base+7*i+j)) μ fuel (fun ret out =>
        ret = value ∧ Kept μ out fr)) :
    Meets lim P entry d [base,i,dst] μ (walshWeightedReadJobTime fuel)
      (fun ret out => ret = 0 ∧ out dst = value ∧
        ∀ z < fr, z ≠ dst → out z = μ z) := by
  let row := base+7*i
  have hIndex : 0 ≤ (7 : ℤ)*i := by positivity
  have hRowWord : ((row : ℕ) : ℤ) ≤ lim.word := by dsimp [row]; omega
  have hOffsetWord : (7 : ℤ)*i ≤ lim.word := by
    have h := hRowWord
    simp only [row,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    omega
  have hWord := abs_le.mp hValue
  have hc : (walshWeightedReadExprs.map Expr.cost).sum = 28 := rfl
  have hs : (v 0 +' k 7 *' v 1).cost = 5 := rfl
  apply Meets.of_body he
  unfold walshWeightedReadJobBody walshWeightedReadJobTime
  light_set (row : ℤ) using row,Nat.cast_add,Nat.cast_mul
  refine Ends.callToThen hOperand ?_ ?_ hDepth ?_
  swap
  · constructor
    · intro expr hExpr
      unfold walshWeightedReadExprs at hExpr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hExpr
      have hJ := List.mem_range.mp hj
      simp [row,Limits.Addr,abs_le]
      omega
    · unfold walshWeightedReadExprs
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      have hAddr : ((row : ℤ)+(j : ℤ)).toNat = row+j := by omega
      change μ ((row : ℤ)+(j : ℤ)).toNat = μ (base+7*i+j)
      rw [hAddr]
  swap
  · omega
  rintro ret mem ⟨hRet,hMem⟩
  subst ret
  light_store dst value
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨rfl,Function.update_self ..,?_⟩
  intro z hz hne
  exact (Function.update_of_ne hne value mem).trans (hMem z hz)

/-- Run the same verified sweep driver at width one to materialize the
weighted operand entries in the order prescribed by the batch. -/
theorem walshWeightedReadBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pOperand base count dst fr fuel : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hBase : base ≤ fr) (hRows : base+7*count ≤ fr) (hDst : dst+count ≤ fr)
    (hApart : Apart base (7*count) dst count) (hSmall : 7 ≤ lim.word)
    (hValue : ∀ i < count, |value i| ≤ lim.word)
    (hOperand : ∀ i < count, ∀ mem,
      (∀ z < fr, Outside dst count z → mem z = μ z) →
      Meets lim P pOperand (d+2) ((List.range 7).map fun j => μ (base+7*i+j))
        mem fuel (fun ret out => ret = value i ∧ Kept mem out fr)) :
    Meets lim P entry d [count,dst,1,base] μ
      (walshDenseSweepTime count (walshWeightedReadJobTime fuel))
      (fun ret out => ret = (count : ℤ) ∧
        (∀ i < count, out (dst+i) = value i) ∧
        ∀ z < fr, Outside dst count z → out z = μ z) := by
  have hKeep := walshDenseSweep_meets (fun i _ => value i) (fun _ => True)
    he (by omega : d < lim.depth) hSpace hFr (by simpa only [Nat.mul_one] using hDst)
    (by decide : 0 < 1) hBase (fun _ _ _ => trivial) (tick := walshWeightedReadJobTime fuel)
    (μ := μ)
  refine (hKeep ?_).mono le_rfl ?_
  · intro i hi mem hFrame
    have hPres : ∀ z < fr, Outside dst count z → mem z = μ z := by
      intro z hz ho
      exact hFrame z hz (by simpa only [Nat.mul_one]) trivial
    have hTable : (List.range 7).map (fun j => mem (base+7*i+j)) =
        (List.range 7).map (fun j => μ (base+7*i+j)) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      apply hPres _ (by omega)
      unfold Outside
      unfold Apart at hApart
      omega
    have hOp := hOperand i hi mem hPres
    rw [← hTable] at hOp
    refine (walshWeightedReadJob_meets hJob (by omega) hSpace hFr (by omega)
      (by omega) hSmall (hValue i hi) hOp).mono le_rfl ?_
    intro ret out ⟨_,hV,hFrame'⟩
    refine ⟨?_,?_⟩
    · intro f hf
      have : f = 0 := by omega
      simpa [this] using hV
    · intro z hz ho _
      apply hFrame' z hz
      unfold Outside at ho
      omega
  · intro ret out hOut
    refine ⟨hOut.1,?_,?_⟩
    · intro i hi
      simpa using hOut.2.1 i hi 0 (by decide)
    · intro z hz ho
      exact hOut.2.2 z hz (by simpa only [Nat.mul_one]) trivial

/-- Empty batches can be skipped by the controller. For a nonempty
batch its launch overhead can be paid once per scheduled operand. -/
theorem walshWeightedReadBatchTime_le {count fuel : ℕ} (hCount : 0 < count) :
    walshDenseSweepTime count (walshWeightedReadJobTime fuel) ≤ count*(fuel+130) := by
  unfold walshDenseSweepTime walshWeightedReadJobTime
  have hEnd : 25 ≤ count*25 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right 25 (Nat.succ_le_of_lt hCount)
  calc
    _ ≤ count*(fuel+65+40)+count*25 := Nat.add_le_add_left hEnd _
    _ = _ := by ring

/-- The full batch materialization cost is charged to the number of occupied
operand entries, counting repeated entries of different batches separately. -/
theorem walshWeightedReadBatchesFuel_saved {J : Type*}
    (C : ℝ) (hC : 0 ≤ C) (scale : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (batches : Finset J) (entries fuel : J → ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ i ∈ batches, 0 < entries i ∧ fuel i ≤ scale*(Nat.log 2 n+1)^2) →
      (∑ i ∈ batches, (entries i : ℝ)) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ i ∈ batches, (walshDenseSweepTime (entries i) (walshWeightedReadJobTime (fuel i)) : ℝ)) ≤
        (C*(((scale+130 : ℕ) : ℝ)*(2/Real.log 2)^2))*
          (n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let δ : ℝ := 1/10^13
  filter_upwards [walshPhysicalReadScheduleFuel_logSq_le (J := Unit) 1 δ 1
    (by norm_num) (by norm_num [δ]), eventually_ge_atTop (1 : ℕ)] with n hLog hn
  intro batches entries fuel phase localRate hPhase hRate hFields hCount
  let L := Nat.log 2 n+1
  have hLog' : ((L^2 : ℕ) : ℝ) ≤ (2/Real.log 2)^2*(n : ℝ)^δ := by
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,
      Real.rpow_zero,zero_add] using
      hLog {()} (fun _ => L^2) 0 (fun _ _ => by dsimp [L]; simp) (by simp)
  have hOne : 1 ≤ L^2 := Nat.succ_le_of_lt (by dsimp [L]; positivity)
  have hSum : ∑ i ∈ batches, (walshDenseSweepTime (entries i) (walshWeightedReadJobTime (fuel i)) : ℝ)
      ≤ (∑ i ∈ batches, (entries i : ℝ))*((scale+130 : ℝ)*(L^2 : ℕ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hEntries,hFuel⟩ := hFields i hi
    have hf : fuel i+130 ≤ (scale+130)*L^2 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hFuel
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 130 hOne)
    exact_mod_cast (walshWeightedReadBatchTime_le hEntries).trans (Nat.mul_le_mul_left _ hf)
  have hRate' := savedHighSparseIncidenceExponent_le_read phase localRate δ hPhase hRate le_rfl
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let rate := savedHighSparseIncidenceExponent phase localRate
  calc
    _ ≤ _ := hSum
    _ ≤ (C*(n : ℝ)^rate)*((scale+130 : ℝ)*((2/Real.log 2)^2*(n : ℝ)^δ)) := by
      gcongr
    _ = (C*(((scale+130 : ℕ) : ℝ)*(2/Real.log 2)^2))*(n : ℝ)^(rate+δ) := by
      push_cast
      rw [Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate') (by positivity)

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateTransform` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial

/-- The three rows of the normal private transform are rare, common
constant, and common linear. The same transformed array serves all normal
channels for a fixed opposite word and outer word. -/
def selectorLowPrivateBasis (label : Option Bool) (a : Fin 4) : ℤ :=
  match label with
  | none => if a = 3 then 1 else 0
  | some false => if a = 2 then 1 else if a = 0 ∨ a = 1 then -1 else 0
  | some true => if a = 2 then 1 else 0

noncomputable def selectorLowPrivateMarker (rare : Bool) (label : Option Bool) : ℤ[X] :=
  match label with
  | none => if rare then 1 else 0
  | some false => if rare then 0 else 1
  | some true => if rare then 0 else X

theorem selectorLowPrivateNormalWeight_eq (rare : Bool) (a : Fin 4) :
    lowRunPrivateNormalWeight rare a =
      ∑ l, selectorLowPrivateMarker rare l * C (selectorLowPrivateBasis l a) := by
  cases rare <;> fin_cases a <;>
    simp [lowRunPrivateNormalWeight,alignedChannelNormal,alignedChannelForms,alignedNormalForm,
      selectorLowPrivateMarker,selectorLowPrivateBasis,Fintype.sum_option,add_comm]

/-- Applying the private row transform once separates the raw table reads
from the normal channel and degree selection. -/
theorem selectorLowPrivateTransform_recombine {M : ℕ} (rare : Fin M → Bool)
    (raw : (Fin M → Fin 4) → ℤ) :
    (∑ normal : Fin M → Fin 4, C (raw normal) *
      ∏ i, lowRunPrivateNormalWeight (rare i) (normal i)) =
      ∑ labels : Fin M → Option Bool,
        (∏ i, selectorLowPrivateMarker (rare i) (labels i)) *
          C (lowWindowForward (fun _ => selectorLowPrivateBasis) raw labels) := by
  classical
  simp_rw [selectorLowPrivateNormalWeight_eq,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro labels _
  rw [lowWindowForward,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro normal _
  rw [Finset.prod_mul_distrib,map_mul,map_prod]
  ring

/-- A transformed cell belongs to one normal channel and one degree.
A scatter can therefore visit each cell once when filling every channel. -/
theorem selectorLowPrivateMarker_prod {M : ℕ}
    (rare : Fin M → Bool) (labels : Fin M → Option Bool) :
    (∏ i, selectorLowPrivateMarker (rare i) (labels i)) =
      if (∀ i, rare i = (labels i).isNone) then
        X^((Finset.univ : Finset (Fin M)).filter (fun i => labels i = some true)).card else 0 := by
  classical
  by_cases h : ∀ i, rare i = (labels i).isNone
  · rw [if_pos h]
    have hw (i : Fin M) : selectorLowPrivateMarker (rare i) (labels i) =
        if labels i = some true then (X : ℤ[X]) else 1 := by
      have hi := h i
      cases hl : labels i with
      | none => simp [selectorLowPrivateMarker,show rare i = true by simpa [hl] using hi]
      | some b =>
        have hr : rare i = false := by simpa [hl] using hi
        cases b <;> simp [hr,selectorLowPrivateMarker]
    simp_rw [hw]
    rw [Finset.prod_ite]
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hr : rare i <;> cases hl : labels i
    · simp [selectorLowPrivateMarker]
    · simp [hr,hl] at hi
    · simp [hr,hl] at hi
    · rename_i b
      cases b <;> simp [selectorLowPrivateMarker]

/-- One shared normal transform per fixed opposite private word and outer
word suffices to reconstruct every polynomial for that opposite channel. -/
theorem selectorLowChannelRoot_pretransformed {M k : ℕ} (right : Bool)
    (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) :
    let opposite := lowRunPrivateOpposite right channel
    let normalRare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let transform := lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun normal => raw (lowRunJoinOuter (normal,opposite) outer))
    lowRunChannelRoot right raw channel outer =
      C ((2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
        (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card) *
      ∑ labels : Fin M → Option Bool,
        (∏ i, selectorLowPrivateMarker (normalRare i) (labels i)) * C (transform labels) := by
  intro opposite normalRare transform
  rw [lowRunChannelRoot_privateFactored]
  congr 1
  exact selectorLowPrivateTransform_recombine normalRare
    (fun normal => raw (lowRunJoinOuter (normal,opposite) outer))

/-- One normal transform stage can reuse the four suffix transforms for
all three leading output letters. -/
theorem selectorLowPrivateTransform_cons {M : ℕ}
    (raw : (Fin (M+1) → Fin 4) → ℤ) (labels : Fin (M+1) → Option Bool) :
    lowWindowForward (fun _ => selectorLowPrivateBasis) raw labels =
      ∑ a : Fin 4, selectorLowPrivateBasis (labels 0) a *
        lowWindowForward (fun _ => selectorLowPrivateBasis)
          (fun tail : Fin M → Fin 4 => raw (Fin.cons a tail)) (fun i => labels i.succ) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (M+1) => Fin 4)
  unfold lowWindowForward
  calc
    _ = ∑ p : Fin 4 × (Fin M → Fin 4),
        (∏ i, selectorLowPrivateBasis (labels i) (e p i)) * raw (e p) := by
      exact Fintype.sum_equiv e.symm _ _ (fun x => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tail _
      rw [Fin.prod_univ_succ]
      change (selectorLowPrivateBasis (labels 0) a *
        ∏ i : Fin M, selectorLowPrivateBasis (labels i.succ) (tail i)) *
          raw (Fin.cons a tail) = _
      ring

/-- Scalar operations and output writes for the dense normal transform.
Each suffix supplies three output cells, using at most two arithmetic
operations and three writes. Source reads can be charged in the same
constant allowance. -/
def selectorLowPrivateTransformWork : ℕ → ℕ
  | 0 => 1
  | M+1 => 4*selectorLowPrivateTransformWork M+8*3^M

theorem selectorLowPrivateTransformWork_le (M : ℕ) :
    selectorLowPrivateTransformWork M ≤ 9*4^M := by
  have h : selectorLowPrivateTransformWork M+8*3^M = 9*4^M := by
    induction M with
    | zero => decide
    | succ M ih =>
        simp only [selectorLowPrivateTransformWork,pow_succ]
        omega
  omega

/-- The shared private arithmetic over all opposite and outer words is
bounded by the full dense word allowance, without a channel multiplier. -/
theorem selectorLowPrivateTransformWork_all_le (M k : ℕ) :
    2^M*12^k*selectorLowPrivateTransformWork M ≤ 9*16^(M+k) := by
  calc
    _ ≤ 2^M*12^k*(9*4^M) := Nat.mul_le_mul_left _ (selectorLowPrivateTransformWork_le M)
    _ = 9*(8^M*12^k) := by rw [show (8 : ℕ)^M = 2^M*4^M from mul_pow 2 4 M]; ring
    _ ≤ 9*(16^M*16^k) := by gcongr <;> decide
    _ = _ := by rw [pow_add]

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateTransformRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run one radix-four to radix-three stage on equal-length streams.
The output streams are rare, constant, and linear in that order. -/
def selectorLowPrivateStageBody : Stmt :=
  .for 3 (v 2) (
    .set 4 (M (v 0 +' v 3)) ;;
    .set 5 (M (v 0 +' v 2 +' v 3)) ;;
    .set 6 (M (v 0 +' k 2 *' v 2 +' v 3)) ;;
    .set 7 (M (v 0 +' k 3 *' v 2 +' v 3)) ;;
    .store (v 1 +' v 3) (v 7) ;;
    .store (v 1 +' v 2 +' v 3) (v 6 -' v 4 -' v 5) ;;
    .store (v 1 +' k 2 *' v 2 +' v 3) (v 6)) ;;
  .set 0 (k 0)

def selectorLowPrivateStageTime (width : ℕ) : ℕ := 110*width+25

theorem selectorLowPrivateStage_meets {lim : Limits} {P : Program}
    {d entry src dst width B : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowPrivateStageBody)
    (hSrc : src+4*width ≤ lim.space) (hDst : dst+3*width ≤ lim.space)
    (hSep : Apart src (4*width) dst (3*width))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hWord : ((3*B : ℕ) : ℤ) ≤ lim.word)
    (hValue : ∀ a < 4, ∀ j < width, |μ (src+a*width+j)| ≤ (B : ℤ)) :
    Meets lim P entry d [src,dst,width] μ (selectorLowPrivateStageTime width)
      (fun ret out => ret = 0 ∧ (∀ j < width,
        out (dst+j) = μ (src+3*width+j) ∧
        out (dst+width+j) = μ (src+2*width+j)-μ (src+j)-μ (src+width+j) ∧
        out (dst+2*width+j) = μ (src+2*width+j)) ∧
        SameOutside μ out dst (3*width)) := by
  let inv (n : ℕ) (mem : ℕ → ℤ) := (∀ j < n,
    mem (dst+j) = μ (src+3*width+j) ∧
    mem (dst+width+j) = μ (src+2*width+j)-μ (src+j)-μ (src+width+j) ∧
    mem (dst+2*width+j) = μ (src+2*width+j)) ∧ SameOutside μ mem dst (3*width)
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPrivateStageBody selectorLowPrivateStageTime
  refine Ends.next (110*width+10)
    (Ends.forScratch [4,5,6,7] inv width 100 ?_ ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩
  · intro i loc mem hi hInv
    let a := μ (src+i)
    let b := μ (src+width+i)
    let c := μ (src+2*width+i)
    let e := μ (src+3*width+i)
    have hRead (j : ℕ) (hj : j < 4) : mem (src+j*width+i) = μ (src+j*width+i) := by
      apply hInv.2
      unfold Apart at hSep
      unfold Outside
      have hh := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hh
      omega
    have ha : mem (src+i) = a := by simpa [a] using hRead 0 (by decide)
    have hb : mem (src+width+i) = b := by simpa [b] using hRead 1 (by decide)
    have hc : mem (src+2*width+i) = c := hRead 2 (by decide)
    have he : mem (src+3*width+i) = e := hRead 3 (by decide)
    have ha' : |a| ≤ (B : ℤ) := by simpa [a] using hValue 0 (by decide) i hi
    have hb' : |b| ≤ (B : ℤ) := by simpa [b] using hValue 1 (by decide) i hi
    have hc' : |c| ≤ (B : ℤ) := hValue 2 (by decide) i hi
    have he' : |e| ≤ (B : ℤ) := hValue 3 (by decide) i hi
    have haB := abs_le.mp ha'
    have hbB := abs_le.mp hb'
    have hcB := abs_le.mp hc'
    have heB := abs_le.mp he'
    have hA0 : ((src : ℤ)+i).toNat = src+i := by omega
    have hA1 : ((src : ℤ)+width+i).toNat = src+width+i := by omega
    have hA2 : ((src : ℤ)+2*(width : ℤ)+i).toNat = src+2*width+i := by omega
    have hA3 : ((src : ℤ)+3*(width : ℤ)+i).toNat = src+3*width+i := by omega
    light_set a using hA0,ha
    light_set b using hA1,hb
    light_set c using hA2,hc
    light_set e using hA3,he
    light_store (dst+i) e using Nat.cast_add
    light_store (dst+width+i) (c-a-b) using Nat.cast_add
    refine Ends.storeTo (dst+2*width+i) c ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) (by light_time)
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [a,b,c,e,Function.update_of_ne (show dst+i ≠ dst+2*width+i by omega),
          Function.update_of_ne (show dst+i ≠ dst+width+i by omega),
          Function.update_of_ne (show dst+width+i ≠ dst+2*width+i by omega)]
      · have hOld := hInv.1 j (by omega)
        simp only [Function.update_of_ne (show dst+j ≠ dst+2*width+i by omega),
          Function.update_of_ne (show dst+j ≠ dst+width+i by omega),
          Function.update_of_ne (show dst+j ≠ dst+i by omega),
          Function.update_of_ne (show dst+width+j ≠ dst+2*width+i by omega),
          Function.update_of_ne (show dst+width+j ≠ dst+width+i by omega),
          Function.update_of_ne (show dst+width+j ≠ dst+i by omega),
          Function.update_of_ne (show dst+2*width+j ≠ dst+2*width+i by omega),
          Function.update_of_ne (show dst+2*width+j ≠ dst+width+i by omega),
          Function.update_of_ne (show dst+2*width+j ≠ dst+i by omega)]
        exact hOld
    · intro z hz
      have hz' := hz
      unfold Outside at hz'
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hInv.2 z hz
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

/-- The stage's physical stream order is the order of the three
private transform basis rows. -/
def selectorLowPrivateRow : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem selectorLowPrivateStage_basis_meets {lim : Limits} {P : Program}
    {d entry src dst width B : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowPrivateStageBody)
    (hSrc : src+4*width ≤ lim.space) (hDst : dst+3*width ≤ lim.space)
    (hSep : Apart src (4*width) dst (3*width))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hWord : ((3*B : ℕ) : ℤ) ≤ lim.word)
    (hValue : ∀ a < 4, ∀ j < width, |μ (src+a*width+j)| ≤ (B : ℤ)) :
    Meets lim P entry d [src,dst,width] μ (selectorLowPrivateStageTime width)
      (fun ret out => ret = 0 ∧
        (∀ label : Option Bool, ∀ j < width, out (dst+selectorLowPrivateRow label*width+j) =
          ∑ a : Fin 4, selectorLowPrivateBasis label a * μ (src+a.val*width+j)) ∧
        SameOutside μ out dst (3*width)) := by
  refine (selectorLowPrivateStage_meets he hSrc hDst hSep hSpace hSmall hWord hValue).mono le_rfl ?_
  intro ret out ⟨hRet,hValues,hFrame⟩
  refine ⟨hRet,?_,hFrame⟩
  intro label j hj
  obtain ⟨hRare,hConst,hLinear⟩ := hValues j hj
  cases label with
  | none => simpa [selectorLowPrivateRow,selectorLowPrivateBasis,Fin.sum_univ_succ] using hRare
  | some b =>
    cases b
    · simp [selectorLowPrivateRow,selectorLowPrivateBasis,Fin.sum_univ_succ,hConst]
      ring
    · simpa [selectorLowPrivateRow,selectorLowPrivateBasis,Fin.sum_univ_succ] using hLinear

end APSPResearch

end

-- ported by pkg/scripts/port.py

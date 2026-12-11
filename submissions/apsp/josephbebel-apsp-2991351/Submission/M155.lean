import Submission.M129
import Submission.M133
import Submission.M136
import Submission.M138
import Submission.M140
import Submission.M145
import Submission.M146
import Submission.M147
import Submission.M148
import Submission.M153
import Submission.M154
import Submission.M156
import Submission.M158
import Submission.M160
import Submission.M4
import Submission.M76
import Submission.M86
import Submission.M88
import Submission.M90
import Submission.M94
import Submission.M96
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightHighDictionarySeedScatterInvariant` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def seedScatterArgs : List Expr := [v 3,v 5,v 0 +' M (v 4 +' v 5)]

private theorem seedScatterInvariantLoop_initialized
    {lim : Limits} {P : Program} {d t pRead pOperand : ℕ} {s operand : Stmt}
    {a b origin : State} {known ready : Set ℤ}
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.seq (.call pRead seedScatterArgs 6) (.set 5 (v 5 +' k 1))))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 5) (hKnown : known ⊆ ready)
    (hMap : oracleLightDenseSpan known (origin.loc 4) (origin.loc 2))
    (hWords : ∀ j : ℤ, 0 ≤ j → j < origin.loc 2 →
      oracleLightDenseSpan known (origin.loc 3+7*j) 7)
    (inv : (ℕ → ℤ) → Prop)
    (hInv : inv a.mem)
    (hStepMem : ∀ j : ℤ, 0 ≤ j → j < origin.loc 2 →
      ∀ start result work, Exec lim P (d+1) (walshWeightedReadJobBody pOperand) start result work →
      start.loc = frame [origin.loc 3,j,origin.loc 0+start.mem (origin.loc 4+j).toNat] →
      inv start.mem → inv result.mem)
    (hPhysical : ∀ j : ℤ, 0 ≤ j → j < origin.loc 2 →
      ∀ mem out work live, known ⊆ live →
      let start := oracleLightSeedDescriptorState mem (origin.loc 3) j
      inv mem → Exec lim P (d+2) operand start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) operand start out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧ inv b.mem := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,hInv⟩
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 5 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs he hDepth hRun =>
    rw [hRead,Option.some.injEq] at he
    cases he
    obtain ⟨live,hTrack,_⟩ := oracleLightHighDictionaryReadJob_initialized hOperand hRun
      (by
        have hW : oracleLightDenseSpan ready (origin.loc 3+7*a.loc 5) 7 :=
          fun i hi hj' => hKnown (hWords _ hStart hj i hi hj')
        simpa [seedScatterArgs,frame,Expr.val,hLoc] using hW)
      (fun start out work ht hReadWords => by
        have hEq : start = oracleLightSeedDescriptorState a.mem (origin.loc 3) (a.loc 5) := by
          simpa [seedScatterArgs,frame,Expr.val,hLoc] using hReadWords
        rw [hEq] at ht ⊢
        exact hPhysical _ hStart hj _ _ _ _ hKnown hInv ht)
    cases hInc with | set hSafe =>
    have hAfter := hStepMem (a.loc 5) hStart hj _ _ _ hRun
      (by simp [seedScatterArgs,Expr.val,Op.eval,hLoc]) hInv
    obtain ⟨final,hRest,hFinal⟩ := ihTail (ready := live) rfl
      (by intro i hi h6; simp [Function.update_of_ne,hi,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKnown.trans hTrack.keeps) hAfter hStepMem hPhysical
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs ?_ hRead hDepth hTrack) (.set hSafe ⟨trivial,trivial⟩)) hRest,hFinal⟩
    have hCell : a.loc 4+a.loc 5 ∈ ready := by
      rw [hLoc 4 (by decide) (by decide)]
      exact hKnown (hMap _ hStart hj)
    simp [seedScatterArgs,OracleNativeExpressionReads,Expr.val,Op.eval,hCell]
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionarySeedScatter_invariant_initialized
    {lim : Limits} {P : Program} {d t pFill pRead pOperand : ℕ} {a b : State}
    {ready : Set ℤ} {operand : Stmt}
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d (selectorHighDictionarySeedScatterBody pFill pRead) a b t)
    (hMap : oracleLightDenseSpan ready (a.loc 4) (a.loc 2))
    (hWords : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 3+7*j) 7)
    (inv : (ℕ → ℤ) → Prop)
    (hInv : inv a.mem)
    (hFillMem : ∀ start result work,
      Exec lim P (d+1) fillBody start result work →
      start.loc = frame [a.loc 0,a.loc 1,0] → inv start.mem → inv result.mem)
    (hStepMem : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      ∀ start result work, Exec lim P (d+1) (walshWeightedReadJobBody pOperand) start result work →
      start.loc = frame [a.loc 3,j,a.loc 0+start.mem (a.loc 4+j).toNat] →
      inv start.mem → inv result.mem)
    (hPhysical : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      ∀ mem out work live, ready ⊆ live →
      let start := oracleLightSeedDescriptorState mem (a.loc 3) j
      inv mem → Exec lim P (d+2) operand start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) operand start out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedScatterBody pFill pRead)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 1) ∧ inv b.mem := by
  unfold selectorHighDictionarySeedScatterBody Stmt.for at h ⊢
  cases h with | seq hFillCall hRest =>
  obtain ⟨live,hFillTrack,hOutput⟩ := oracleLightFillCall_initialized (r := ready) hFill hFillCall (by
    simp [OracleNativeExpressionReads])
  cases hFillCall with | call hFArgs hFCode hFDepth hFRun =>
  rw [hFill,Option.some.injEq] at hFCode
  cases hFCode
  have hFillInv := hFillMem _ _ _ hFRun
    (by simp [Expr.val]) hInv
  cases hRest with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hFinal⟩ := seedScatterInvariantLoop_initialized hRead hOperand hLoop rfl
    (origin := a) (known := ready) (ready := live)
    (by intro i hi h6; simp [Function.update_of_ne,hi,h6]) (by simp [Expr.val])
    hFillTrack.keeps hMap hWords inv hFillInv hStepMem hPhysical
  have hSpan : oracleLightDenseSpan live (a.loc 0) (a.loc 1) := by
    simpa [oracleLightDenseSpan,frame,Expr.val] using hOutput
  exact ⟨final,.seq hFillTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),
    fun i hi hj => hTrack.keeps (hSpan i hi hj),hFinal⟩




private theorem seedExec_post
    {lim : Limits} {P : Program} {d t entry fuel : ℕ} {args : List ℤ}
    {a b : State} {body : Stmt} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some body) (hArgs : a.loc = frame args)
    (hSpec : Meets lim P entry d args a.mem fuel post)
    (h : Exec lim P d body a b t) : post (b.loc 0) b.mem := by
  obtain ⟨_,hBody,ref,_,hRef,_,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hBody
  cases hBody
  have ha : a = ⟨frame args,a.mem⟩ := by cases a; simp_all
  rw [← ha] at hRef
  rw [(oracleNativeExec_unique h hRef).1]
  exact hPost

/-- Carry all immutable backing cells through actual seed stores. The
reader must return with the protected prefix preserved, which is the
postcondition of the concrete weighted reader. -/
theorem oracleLightHighDictionarySeedScatter_framed_initialized
    {lim : Limits} {P : Program} {d t pFill pRead pOperand dst capLen count rows map fr fuel : ℕ}
    {a b : State} {ready : Set ℤ} {operand : Stmt}
    (address : Fin count → Fin capLen) (value : Fin count → ℤ)
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d (selectorHighDictionarySeedScatterBody pFill pRead) a b t)
    (hABI : a.loc 0 = dst ∧ a.loc 1 = capLen ∧ a.loc 2 = count ∧
      a.loc 3 = rows ∧ a.loc 4 = map)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hFr : fr ≤ lim.space)
    (hDst : dst+capLen ≤ fr) (hRows : rows+7*count ≤ fr) (hMapEnd : map+count ≤ fr)
    (hMapSep : Apart dst capLen map count)
    (hMapVals : ∀ i : Fin count, a.mem (map+i.val) = ((address i).val : ℤ))
    (hValue : ∀ i, |value i| ≤ lim.word)
    (hMap : oracleLightDenseSpan ready (a.loc 4) (a.loc 2))
    (hWords : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 3+7*j) 7)
    (hSpec : ∀ (i : Fin count) mem,
      (∀ z < fr, Outside dst capLen z → mem z = a.mem z) →
      Meets lim P pOperand (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j))
        mem fuel (fun ret out => ret = value i ∧ Kept mem out fr))
    (hPhysical : ∀ (i : Fin count) mem out work live, ready ⊆ live →
      (∀ z < fr, Outside dst capLen z → mem z = a.mem z) →
      Exec lim P (d+2) operand (oracleLightSeedDescriptorState mem rows i.val) out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) operand
        (oracleLightSeedDescriptorState mem rows i.val) out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedScatterBody pFill pRead)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 1) ∧
      ∀ z < fr, Outside dst capLen z → b.mem z = a.mem z := by
  obtain ⟨hdst,hlen,hcount,hrows,hmap⟩ := hABI
  let inv (mem : ℕ → ℤ) := ∀ z < fr, Outside dst capLen z → mem z = a.mem z
  refine oracleLightHighDictionarySeedScatter_invariant_initialized hFill hRead hOperand h hMap hWords
    inv (by intro z _ _; rfl) ?_ ?_ ?_
  · intro start result work hRun hLoc hi
    have hSpecFill := fill_meets (d := d+1) (μ := start.mem) (x := 0) hFill hSpace (hDst.trans hFr)
    rw [hdst,hlen] at hLoc
    have hp := seedExec_post hFill hLoc hSpecFill hRun
    exact fun z hz ho => (hp.2 z ho).trans (hi z hz ho)
  · intro j hj hEnd start result work hRun hLoc hi
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hn : n < count := by exact_mod_cast (show (n : ℤ) < count by rwa [← hcount])
    let i : Fin count := ⟨n,hn⟩
    have ha := (address i).isLt
    have hEx : Outside dst capLen (map+n) := by
      rcases hMapSep with hl | hr
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hMapEq := (hi (map+n) (by omega) hEx).trans (hMapVals i)
    rw [hrows,hmap,hdst,← Nat.cast_add,Int.toNat_natCast,hMapEq,← Nat.cast_add] at hLoc
    have hJob := walshWeightedReadJob_meets (fr := fr) (d := d+1)
      hRead hDepth hSpace hFr (show rows+7*n+7 ≤ lim.space by omega)
      (show dst+(address i).val < fr by omega) hSmall (hValue i) (hSpec i start.mem hi)
    have hp := seedExec_post hRead hLoc hJob hRun
    intro z hz ho
    exact (hp.2.2 z hz (by rcases ho with hlt | hge <;> omega)).trans (hi z hz ho)
  · intro j hj he mem out work live hSub start hi hRun
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hn : n < count := by exact_mod_cast (show (n : ℤ) < count by rwa [← hcount])
    change Exec lim P (d+2) operand (oracleLightSeedDescriptorState mem (a.loc 3) n) out work at hRun
    change ∃ final, OracleNativeInitializedExec lim P (d+2) operand
      (oracleLightSeedDescriptorState mem (a.loc 3) n) out work live final
    rw [hrows] at hRun ⊢
    exact hPhysical ⟨n,hn⟩ mem out work live hSub hi hRun


/-- The exact rank-map specification transports the pre-map backing frame
to the actual scatter invocation. -/
theorem oracleLightHighDictionarySeedMapped_framed_initialized
    {lim : Limits} {P : Program} {d t pMap pPack pScatter mapFuel : ℕ}
    {a b : State} {ready : Set ℤ} {scatter : Stmt}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some scatter)
    (h : Exec lim P d (selectorHighDictionarySeedMappedBody pMap pScatter) a b t)
    (hMapSpec : Meets lim P pMap (d+1) [a.loc 5,a.loc 4,a.loc 6,a.loc 2] a.mem mapFuel post)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 5+a.loc 6*i) (a.loc 6))
    (hRunScatter : ∀ start out work live ret, ready ⊆ live →
      start.loc = frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4] →
      post ret start.mem →
      oracleLightDenseSpan live (start.loc 4) (start.loc 2) →
      Exec lim P (d+1) scatter start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) scatter start out work live final ∧
        oracleLightDenseSpan final (start.loc 0) (start.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedMappedBody pMap pScatter)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 1) := by
  unfold selectorHighDictionarySeedMappedBody at h ⊢
  cases h with | seq hCallMap hCallScatter =>
  have hMapPost := oracleLightNativeCall_post (by simpa [Expr.val] using hMapSpec) hCallMap
  cases hCallMap with | call hArgs hCode hDepth hRun =>
  rw [hMap,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hMapReady⟩ := selectorHighDictionarySeedMap_initialized hPack hRun
    (by simpa [frame,Expr.val] using hRows)
  cases hCallScatter with | call hArgs' hCode' hDepth' hRun' =>
  rw [hScatter,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hRunScatter _ _ _ live _ hTrack.keeps
    (by simp [Expr.val,Function.update_of_ne]) (by simpa using hMapPost)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMapReady) hRun'
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hMap hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hScatter hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩

theorem oracleLightHighDictionarySeedRaw_framed_initialized
    {lim : Limits} {P : Program}
    {d t pRows pSeed pInner pRow pDecode pDigit pDiv pMod pQuot pMap pPack pScatter rowsFuel mapFuel : ℕ}
    {a b : State} {ready : Set ℤ} {scatter : Stmt}
    {rowsPost mapPost : ℤ → (ℕ → ℤ) → Prop}
    (hRows : P[pRows]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some scatter)
    (h : Exec lim P d (selectorHighDictionarySeedRawBody pRows pSeed) a b t)
    (hRowsSpec : Meets lim P pRows (d+1)
      [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10]
      a.mem rowsFuel rowsPost)
    (hMapSpec : ∀ ret mem, rowsPost ret mem →
      Meets lim P pMap (d+2) [a.loc 10,a.loc 15,a.loc 16,a.loc 13] mem mapFuel mapPost)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0))
    (hRight : 0 < a.loc 2) (hCount : a.loc 13 = a.loc 1*a.loc 2)
    (hStride : a.loc 16 = a.loc 0+a.loc 0)
    (hRunScatter : ∀ start out work live retRows memRows retMap, ready ⊆ live →
      start.loc = frame [a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15] →
      rowsPost retRows memRows → mapPost retMap start.mem →
      (∀ j : ℤ, 0 ≤ j → j < a.loc 13 → oracleLightDenseSpan live (a.loc 10+a.loc 16*j) (a.loc 16)) →
      oracleLightDenseSpan live (start.loc 4) (start.loc 2) →
      Exec lim P (d+2) scatter start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) scatter start out work live final ∧
        oracleLightDenseSpan final (start.loc 0) (start.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedRawBody pRows pSeed)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  unfold selectorHighDictionarySeedRawBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hRawPost := oracleLightNativeCall_post (by simpa [Expr.val] using hRowsSpec) hFirst
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hRows,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hRowsReady⟩ := oracleLightHighDictionaryRawRows_initialized
    hn hr hc hg hd hm hq hRun (by simpa [frame,Expr.val] using hP)
    (by simpa [frame,Expr.val] using hA) (by simpa [frame,Expr.val] using hB)
  have hFlat := oracleLightHighDictionaryRows_flatten hRight
    (by simpa [frame,Expr.val] using hRowsReady)
  have hMapSpec' := hMapSpec _ _ hRawPost
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hSeed,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := oracleLightHighDictionarySeedMapped_framed_initialized
    hMap hPack hScatter hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMapSpec')
    (by simpa [frame,Expr.val,Function.update_of_ne,hCount,hStride] using hFlat)
    (fun start out work r ret hLive hLoc hPost =>
      hRunScatter start out work r _ _ ret (hTrack.keeps.trans hLive)
        (by simpa [frame,Expr.val,Function.update_of_ne] using hLoc) hRawPost hPost
        (by
          intro j hj hj'
          rw [hStride]
          exact fun i hi hi' => hLive (hFlat j hj (by rwa [← hCount]) i hi hi')))
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRows hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hSeed hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩


theorem oracleLightHighDictionarySeedPrepared_framed_initialized
    {lim : Limits} {P : Program} {d t pDesc pRecord pSeedRaw descFuel : ℕ}
    {a b : State} {ready : Set ℤ} {raw : Stmt}
    {descPost : ℤ → (ℕ → ℤ) → Prop}
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pSeedRaw]? = some raw)
    (h : Exec lim P d (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw) a b t)
    (hDescSpec : Meets lim P pDesc (d+1)
      [a.loc 14,a.loc 10,a.loc 0,a.loc 13,a.loc 17,a.loc 18,a.loc 8,a.loc 19] a.mem descFuel descPost)
    (hRunRaw : ∀ start out work live ret, ready ⊆ live → descPost ret start.mem →
      (∀ i, i < 17 → start.loc i = a.loc i) →
      (∀ j : ℤ, 0 ≤ j → j < start.loc 13 →
        oracleLightDenseSpan live (start.loc 14+7*j) 7) →
      Exec lim P (d+1) raw start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) raw start out work live final ∧
        oracleLightDenseSpan final (start.loc 11) (start.loc 12)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  unfold selectorHighDictionarySeedPreparedRecordsBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hDescPost := oracleLightNativeCall_post (by simpa [Expr.val] using hDescSpec) hFirst
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hDesc,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hReady⟩ := oracleLightHighDictionaryRawDescriptors_initialized
    (ready := ready) hRecord hRun
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hRaw,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hRunRaw _ _ _ live _ hTrack.keeps (by simpa using hDescPost)
    (by intro i hi; interval_cases i <;> simp [frame,Expr.val,Function.update_of_ne])
    (by simpa [frame,Expr.val,Function.update_of_ne] using hReady) hRun'
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hDesc hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hRaw hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩


theorem oracleLightHighDictionarySeedPowered_framed_initialized
    {lim : Limits} {P : Program} {d t pPowers pPrepared pPow powersFuel : ℕ}
    {a b : State} {ready : Set ℤ} {prepared : Stmt}
    {powersPost : ℤ → (ℕ → ℤ) → Prop}
    (hPowers : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some prepared)
    (h : Exec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared) a b t)
    (hPowSpec : Meets lim P pPowers (d+1)
      [a.loc 3,a.loc 4,a.loc 8,a.loc 0,a.loc 20,a.loc 5,a.loc 6] a.mem powersFuel powersPost)
    (hCore : ∀ start out work live ret, ready ⊆ live → powersPost ret start.mem →
      (∀ i, i < 20 → start.loc i = a.loc i) →
      Exec lim P (d+1) prepared start out work →
      oracleLightDenseSpan live (start.loc 3) (start.loc 0) →
      oracleLightDenseSpan live (start.loc 4) (start.loc 0) →
      oracleLightDenseSpan live (start.loc 8) (a.loc 20) →
      ∃ final, OracleNativeInitializedExec lim P (d+1) prepared start out work live final ∧
        oracleLightDenseSpan final (start.loc 11) (start.loc 12)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) ∧
      oracleLightDenseSpan final (a.loc 8) (a.loc 20) := by
  unfold selectorHighDictionarySeedPoweredBody at h ⊢
  cases h with | seq hSetup hCoreCall =>
  have hPowPost := oracleLightNativeCall_post (by simpa [Expr.val] using hPowSpec) hSetup
  cases hSetup with | call hArgs hCode hDepth hRun =>
  rw [hPowers,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hA,hB,hC⟩ :=
    oracleLightHighDictionaryRawPowers_initialized (ready := ready) hPow hRun
  cases hCoreCall with | call hArgs' hCode' hDepth' hRun' =>
  rw [hPrepared,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hCore _ _ _ live _ hTrack.keeps (by simpa using hPowPost) (by
      intro i hi
      interval_cases i <;> simp [frame,Expr.val,Function.update_of_ne]) hRun' 
    (by simpa [frame,Expr.val,Function.update_of_ne] using hA)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hB)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hC)
  refine ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hPowers hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hPrepared hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut,?_⟩
  have hLive : oracleLightDenseSpan live (a.loc 8) (a.loc 20) := by simpa [frame,Expr.val] using hC
  exact fun i hi he => hTrack'.keeps (hLive i hi he)



theorem oracleLightHighDictionaryPoweredSeedPipeline_framed_initialized
    {lim : Limits} {P : Program}
    {d t pPowers pPrepared pPow pDesc pRecord pRaw pRows pSeed pInner pRow pDecode
      pDigit pDiv pMod pQuot pMap pPack pScatter powFuel descFuel rowsFuel mapFuel : ℕ}
    {a b : State} {ready : Set ℤ} {scatter : Stmt}
    {powPost descPost rowsPost mapPost : ℤ → (ℕ → ℤ) → Prop}
    (hPowers : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pRaw]? = some (selectorHighDictionarySeedRawBody pRows pSeed))
    (hRows : P[pRows]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some scatter)
    (h : Exec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared) a b t)
    (hLimits : a.loc 9 ≤ a.loc 20 ∧ 0 < a.loc 2 ∧ a.loc 13 = a.loc 1*a.loc 2 ∧
      a.loc 16 = a.loc 0+a.loc 0)
    (hPowSpec : Meets lim P pPowers (d+1)
      [a.loc 3,a.loc 4,a.loc 8,a.loc 0,a.loc 20,a.loc 5,a.loc 6] a.mem powFuel powPost)
    (hDescSpec : ∀ ret mem, powPost ret mem →
      Meets lim P pDesc (d+2)
        [a.loc 14,a.loc 10,a.loc 0,a.loc 13,a.loc 17,a.loc 18,a.loc 8,a.loc 19] mem descFuel descPost)
    (hRowsSpec : ∀ pRet pMem dRet dMem, powPost pRet pMem → descPost dRet dMem →
      Meets lim P pRows (d+3)
        [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10]
        dMem rowsFuel rowsPost)
    (hMapSpec : ∀ ret mem, rowsPost ret mem →
      Meets lim P pMap (d+4) [a.loc 10,a.loc 15,a.loc 16,a.loc 13] mem mapFuel mapPost)
    (hRunScatter : ∀ start out work live pRet pMem dRet dMem rRet rMem mRet,
      ready ⊆ live → start.loc = frame [a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15] →
      powPost pRet pMem → descPost dRet dMem → rowsPost rRet rMem → mapPost mRet start.mem →
      oracleLightDenseSpan live (a.loc 8) (a.loc 20) →
      (∀ j : ℤ, 0 ≤ j → j < a.loc 13 →
        oracleLightDenseSpan live (a.loc 10+a.loc 16*j) (a.loc 16)) →
      (∀ j : ℤ, 0 ≤ j → j < a.loc 13 → oracleLightDenseSpan live (a.loc 14+7*j) 7) →
      oracleLightDenseSpan live (start.loc 4) (start.loc 2) →
      Exec lim P (d+4) scatter start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+4) scatter start out work live final ∧
        oracleLightDenseSpan final (start.loc 0) (start.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) ∧
      oracleLightDenseSpan final (a.loc 8) (a.loc 20) := by
  refine oracleLightHighDictionarySeedPowered_framed_initialized hPowers hPow hPrepared h hPowSpec ?_
  intro stage out work live pRet hReady hPowPost hStage hRun hA hB hBin
  refine oracleLightHighDictionarySeedPrepared_framed_initialized
    (descFuel := descFuel) (descPost := descPost) hDesc hRecord hRaw hRun ?_ ?_
  · simpa [hStage 14 (by decide),hStage 10 (by decide),hStage 0 (by decide),
      hStage 13 (by decide),hStage 17 (by decide),hStage 18 (by decide),hStage 8 (by decide),
      hStage 19 (by decide)] using hDescSpec pRet stage.mem hPowPost
  · intro rawStart rawOut rawWork rawLive dRet hKeep hDescPost hRawLoc hRecords hRawRun
    have hlo (i : ℕ) (hi : i < 17) : rawStart.loc i = a.loc i :=
      (hRawLoc i hi).trans (hStage i (by omega))
    have hPRaw : oracleLightDenseSpan rawLive (rawStart.loc 8) (rawStart.loc 9) := by
      intro i hi he
      rw [hRawLoc 8 (by decide)]
      exact hKeep (hBin i hi (he.trans_le (by
        rw [hlo 9 (by decide)]
        exact hLimits.1)))
    have hARaw : oracleLightDenseSpan rawLive (rawStart.loc 3) (rawStart.loc 0) := by
      rw [hRawLoc 3 (by decide),hRawLoc 0 (by decide)]
      exact fun i hi he => hKeep (hA i hi he)
    have hBRaw : oracleLightDenseSpan rawLive (rawStart.loc 4) (rawStart.loc 0) := by
      rw [hRawLoc 4 (by decide),hRawLoc 0 (by decide)]
      exact fun i hi he => hKeep (hB i hi he)
    have hRight : 0 < rawStart.loc 2 := by simpa [hlo 2 (by decide)] using hLimits.2.1
    have hCountEq : rawStart.loc 13 = rawStart.loc 1*rawStart.loc 2 := by
      simpa [hlo 13 (by decide),hlo 1 (by decide),hlo 2 (by decide)] using hLimits.2.2.1
    have hStride : rawStart.loc 16 = rawStart.loc 0+rawStart.loc 0 := by
      simpa [hlo 16 (by decide),hlo 0 (by decide)] using hLimits.2.2.2
    suffices hTracked : ∃ final, OracleNativeInitializedExec lim P (d+2)
        (selectorHighDictionarySeedRawBody pRows pSeed) rawStart rawOut rawWork rawLive final ∧
        oracleLightDenseSpan final (rawStart.loc 11) (rawStart.loc 12) by
      obtain ⟨final,hTrack,hSpan⟩ := hTracked
      exact ⟨final,hTrack,by simpa [hRawLoc 11 (by decide),hRawLoc 12 (by decide)] using hSpan⟩
    refine oracleLightHighDictionarySeedRaw_framed_initialized
      (rowsFuel := rowsFuel) (mapFuel := mapFuel) (rowsPost := rowsPost) (mapPost := mapPost)
      hRows hn hr hc hg hd hm hq
      hSeed hMap hPack hScatter hRawRun ?_ ?_ hPRaw hARaw hBRaw hRight hCountEq hStride ?_
    · simpa [hlo 0 (by decide),hlo 1 (by decide),hlo 2 (by decide),hlo 3 (by decide),
        hlo 4 (by decide),hlo 5 (by decide),hlo 6 (by decide),hlo 7 (by decide),
        hlo 8 (by decide),hlo 9 (by decide),hlo 10 (by decide)] using
        hRowsSpec pRet stage.mem dRet rawStart.mem hPowPost hDescPost
    · intro ret mem hPost
      simpa [hlo 10 (by decide),hlo 15 (by decide),hlo 16 (by decide),hlo 13 (by decide)] using
        hMapSpec ret mem hPost
    · intro start result spent r rRet rMem mRet hWithin hLoc hRowsPost hMapPost hDigitRows hRanks hGo
      refine hRunScatter start result spent r pRet stage.mem dRet rawStart.mem rRet rMem mRet
        (hReady.trans (hKeep.trans hWithin)) ?_ hPowPost hDescPost hRowsPost hMapPost ?_ ?_ ?_ hRanks hGo
      · simpa [hlo 11 (by decide),hlo 12 (by decide),hlo 13 (by decide),hlo 14 (by decide),
          hlo 15 (by decide)] using hLoc
      · rw [← hStage 8 (by decide)]
        exact fun i hi hi' => hWithin (hKeep (hBin i hi hi'))
      · simpa [hlo 10 (by decide),hlo 16 (by decide),hlo 13 (by decide)] using hDigitRows
      · intro j hj hEnd i hi hi'
        rw [← hlo 14 (by decide)]
        exact hWithin (hRecords j hj (by simpa [hlo 13 (by decide)] using hEnd) i hi hi')


/-- The raw-row and descriptor postconditions become the precise physical
reader inputs after the map pass and any prior scatter writes. -/
theorem oracleLightHighDictionarySeedReader_semantics
    {s : SelectorHighDictionarySeedWrites}
    {initial powered described rows mapped current : ℕ → ℤ}
    (right : Bool) (run : ℤ) (ctx : ℕ)
    (hCount : s.count = 12^s.L)
    (hRowsFit : s.digits+(s.L+s.L)*s.count ≤ s.fr)
    (hRecordsFit : s.records+7*s.count ≤ s.fr)
    (hPower : ∀ z, Outside s.placesA s.L z → Outside s.placesB s.L z →
      Outside s.powers s.binLen z → powered z = initial z)
    (hDesc : SameOutside powered described s.records (7*s.count))
    (hRaw : ∀ z < s.fr, Outside s.digits ((s.L+s.L)*s.count) z → rows z = described z)
    (hMap : SameOutside rows mapped s.map s.count)
    (hScatter : ∀ z < s.fr, Outside s.dst s.capLen z → current z = mapped z)
    (hDigitSep : Apart s.dst s.capLen s.digits ((s.L+s.L)*s.count))
    (hMapSep : Apart s.map s.count s.digits ((s.L+s.L)*s.count))
    (hDescSep : Apart s.dst s.capLen s.records (7*s.count))
    (hMapDescSep : Apart s.map s.count s.records (7*s.count))
    (hDigitDescSep : Apart s.digits ((s.L+s.L)*s.count) s.records (7*s.count))
    (hDigit : ∀ j : Fin (12^s.L), ∀ i : Fin (s.L+s.L),
      rows (s.digits+(s.L+s.L)*j.val+i.val) =
        ((selectorHighDictionaryRawOrder s.L (!right) j i).val : ℤ))
    (hDescriptors : ∀ j < s.count, Seg described (s.records+7*j)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right s.digits s.L j)
        (selectorHighDictionaryRawOppositePtr right s.digits s.L j) s.L right run s.powers ctx))
    (backing : List (ℕ × ℕ))
    (hBacking : ∀ p n, (p,n) ∈ backing → p+n ≤ s.fr ∧
      ∀ q k, (q,k) ∈ s.spans → Apart q k p n) :
    (∀ j : Fin (12^s.L), ∀ i : Fin (s.L+s.L),
      current (s.digits+(s.L+s.L)*j.val+i.val) =
        ((selectorHighDictionaryRawOrder s.L (!right) j i).val : ℤ)) ∧
    (∀ j < s.count, Seg current (s.records+7*j)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right s.digits s.L j)
        (selectorHighDictionaryRawOppositePtr right s.digits s.L j) s.L right run s.powers ctx)) ∧
    (∀ p n, (p,n) ∈ backing → ∀ off < n, current (p+off) = initial (p+off)) := by
  have hApart {x w y v z : ℕ} (h : Apart x w y v) (hlo : y ≤ z) (hhi : z < y+v) :
      Outside x w z := by
    rcases h with hl | hr
    · exact Or.inr (hl.trans hlo)
    · exact Or.inl (hhi.trans_le hr)
  have hFrame : SelectorHighDictionarySeedFrame s initial powered described current :=
    ⟨hPower,hDesc,fun z hz ho hm hd =>
      (hScatter z hz ho).trans ((hMap z hm).trans (hRaw z hz hd))⟩
  refine ⟨?_,?_,hFrame.preserveRegions backing hBacking⟩
  · intro j i
    let z := s.digits+(s.L+s.L)*j.val+i.val
    have hJ : j.val < s.count := by rw [hCount]; exact j.isLt
    have hNext := Nat.mul_le_mul_left (s.L+s.L) (Nat.succ_le_of_lt hJ)
    rw [Nat.mul_succ] at hNext
    have hlo : s.digits ≤ z := by dsimp [z]; omega
    have hhi : z < s.digits+(s.L+s.L)*s.count := by
      have := i.isLt
      dsimp [z]
      omega
    exact (hScatter z (hhi.trans_le hRowsFit) (hApart hDigitSep hlo hhi)).trans
      ((hMap z (hApart hMapSep hlo hhi)).trans (hDigit j i))
  · intro j hj
    refine (hDescriptors j hj).congr ?_
    intro i hi
    change i < 7 at hi
    let z := s.records+7*j+i
    have hlo : s.records ≤ z := by dsimp [z]; omega
    have hhi : z < s.records+7*s.count := by dsimp [z]; omega
    exact (hScatter z (hhi.trans_le hRecordsFit) (hApart hDescSep hlo hhi)).trans
      ((hMap z (hApart hMapDescSep hlo hhi)).trans
        (hRaw z (hhi.trans_le hRecordsFit) (hApart hDigitDescSep hlo hhi)))

end APSPResearch

end

/-! ### merged from `OracleLightHighDictionarySeedSpecialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Exact prepared-seed ABI, including the packed support sizes and the
generated power length. -/
def selectorHighDictionarySeedFrameArgs (s : SelectorHighDictionarySeedWrites)
    (right : Bool) (run : ℤ) (ctx bits : ℕ) : List ℤ :=
  let ra := selectorHighDictionaryRawRadix (!right)
  let rb := selectorHighDictionaryRawRadix (!(!right))
  [s.L,((ra^s.L : ℕ) : ℤ),((rb^s.L : ℕ) : ℤ),s.placesA,s.placesB,ra,rb,s.fr,s.powers,
    bits,s.digits,s.dst,s.capLen,s.count,s.records,s.map,((s.L+s.L : ℕ) : ℤ),
    walshLocatorBitWord right,run,ctx,s.binLen]

/-- The semantic and initialized contracts for the same loaded band and
weighted reader. Both see the same generated row and unchanged backing. -/
def OracleLightHighDictionaryBandReaderContract
    (lim : Limits) (P : Program) (d entry fuel : ℕ) (operand : Stmt)
    (L digits records powers binLen ctx fr : ℕ) (right : Bool) (run : ℤ)
    (reference : ℕ → ℤ) (ready : Set ℤ) (backing : List (ℕ × ℕ))
    (value : Fin (12^L) → ℤ) : Prop :=
  let word := selectorHighDictionaryRawOrder L (!right)
  let desc := fun j => walshWeightedReadWords
    (selectorHighDictionaryRawNormalPtr right digits L j)
    (selectorHighDictionaryRawOppositePtr right digits L j) L right run powers ctx
  ∀ (j : Fin (12^L)) mem,
    (∀ u i, mem (digits+(L+L)*u.val+i.val) = ((word u i).val : ℤ)) →
    (∀ p w, (p,w) ∈ backing → ∀ off < w, mem (p+off) = reference (p+off)) →
    Seg mem powers (powList 2 binLen) →
    Meets lim P entry d (desc j.val) mem fuel
      (fun ret out => ret = value j ∧ Kept mem out fr) ∧
    (∀ out work live, ready ⊆ live →
      Seg mem (records+7*j.val) (desc j.val) →
      oracleLightDenseSpan live powers binLen →
      oracleLightDenseSpan live (digits+((L+L : ℕ) : ℤ)*j.val) ((L+L : ℕ) : ℤ) →
      Exec lim P d operand (oracleLightSeedDescriptorState mem records j.val) out work →
      ∃ final, OracleNativeInitializedExec lim P d operand
        (oracleLightSeedDescriptorState mem records j.val) out work live final)

set_option maxHeartbeats 4000000 in
/-- Run all initialized seed stages. The reader contract sees exact
current descriptors, digits and preserved backing, rather than an arbitrary
heap with the right live addresses. -/
theorem oracleLightHighDictionaryPoweredSeed_specialized_initialized
    {lim : Limits} {P : Program}
    {d t pPowers pPrepared pPow pDesc pRecord pRaw pRows pSeed pInner pRow pDecode
      pDigit pDiv pMod pQuot pMap pPack pScatter pFill pRead pOperand V M k maskLevels readBits
      ctx bits : ℕ}
    {a b : State} {ready : Set ℤ} {operand : Stmt}
    (s : SelectorHighDictionarySeedWrites) (right : Bool) (run : ℤ)
    {G : Type*} (sites : G → Finset (Fin (s.L+s.L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (s.L+s.L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (backing : List (ℕ × ℕ)) (value : Fin (12^s.L) → ℤ)
    (hPowers : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pRaw]? = some (selectorHighDictionarySeedRawBody pRows pSeed))
    (hRows : P[pRows]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared) a b t)
    (hABI : a.loc = frame (selectorHighDictionarySeedFrameArgs s right run ctx bits))
    (hCount : s.count = 12^s.L)
    (hCapLen : s.capLen = ∑ code, alignedMaskBlockSize sites cap code)
    (hDepth : d+8 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRun : |run| ≤ lim.word) (hCtx : ctx ≤ lim.space)
    (hA : s.placesA+s.L ≤ s.placesB) (hB : s.placesB+s.L ≤ s.powers)
    (hP : s.powers+s.binLen ≤ s.fr) (hBit : bits ≤ s.binLen)
    (hFr : s.fr ≤ lim.space)
    (hRowsFit : s.digits+(s.L+s.L)*s.count ≤ s.fr)
    (hRecordsFit : s.records+7*s.count ≤ s.fr)
    (hMapFit : s.map+s.count ≤ s.fr) (hDst : s.dst+s.capLen ≤ s.fr)
    (hDigitSep : Apart s.dst s.capLen s.digits ((s.L+s.L)*s.count))
    (hMapSep : Apart s.map s.count s.digits ((s.L+s.L)*s.count))
    (hDescSep : Apart s.dst s.capLen s.records (7*s.count))
    (hMapDescSep : Apart s.map s.count s.records (7*s.count))
    (hDigitDescSep : Apart s.digits ((s.L+s.L)*s.count) s.records (7*s.count))
    (hMapOutSep : Apart s.dst s.capLen s.map s.count)
    (hBinarySep : ∀ p n, (p,n) ∈ [(s.records,7*s.count),(s.digits,(s.L+s.L)*s.count),
      (s.map,s.count),(s.dst,s.capLen)] → Apart p n s.powers s.binLen)
    (hBacking : ∀ p n, (p,n) ∈ backing → p+n ≤ s.fr ∧
      ∀ q k, (q,k) ∈ s.spans → Apart q k p n)
    (hWidth : (((s.L+s.L : ℕ) : ℤ)) ≤ lim.word)
    (hCap : ((4^(s.L+s.L) : ℕ) : ℤ) ≤ lim.word)
    (hPowA : ((selectorHighDictionaryRawRadix (!right)^s.L : ℕ) : ℤ) ≤ lim.word)
    (hPowB : ((selectorHighDictionaryRawRadix (!(!right))^s.L : ℕ) : ℤ) ≤ lim.word)
    (hBinary : ((2^s.binLen : ℕ) : ℤ) ≤ lim.word)
    (hDecoderEnd : s.powers+s.binLen ≤ s.records)
    (hDecoderA : ∀ i < s.L, Emod.Pre lim (selectorHighDictionaryRawRadix (!right)^i) V s.fr)
    (hDecoderB : ∀ i < s.L, Emod.Pre lim (selectorHighDictionaryRawRadix (!(!right))^i) V s.fr)
    (hDecoderRadixA : Emod.Pre lim (selectorHighDictionaryRawRadix (!right)) V s.fr)
    (hDecoderRadixB : Emod.Pre lim (selectorHighDictionaryRawRadix (!(!right))) V s.fr)
    (hDecoderRange : s.count ≤ V+1) (hDecoderBits : s.count ≤ 2^bits)
    (hDecoderWordA : ((selectorHighDictionaryRawRadix (!right)^s.L : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDecoderWordB : ((selectorHighDictionaryRawRadix (!(!right))^s.L : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDecoderRadixWordA : (selectorHighDictionaryRawRadix (!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDecoderRadixWordB : (selectorHighDictionaryRawRadix (!(!right)) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDecoderSep : ∀ p n, (p,n) ∈ [(s.placesA,s.L),(s.placesB,s.L),(s.powers,s.binLen)] →
      Apart s.digits ((s.L+s.L)*s.count) p n)
    (hValue : ∀ i, |value i| ≤ lim.word) :
    let ra := selectorHighDictionaryRawRadix (!right)
    let rb := selectorHighDictionaryRawRadix (!(!right))
    let word := selectorHighDictionaryRawOrder s.L (!right)
    let n := s.L+s.L
    let cnt := 12^s.L
    let desc := fun j => walshWeightedReadWords
      (selectorHighDictionaryRawNormalPtr right s.digits s.L j)
      (selectorHighDictionaryRawOppositePtr right s.digits s.L j) s.L right run s.powers ctx
    let readFuel := walshConcreteLocatorWeightedTime M k maskLevels readBits
    let address : Fin cnt → Fin s.capLen := fun j =>
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        (selectorHighDictionaryRawEncoding sites cap (selectorHighDictionaryHalfNormal s.L (!right))
          (word j))).cast hCapLen.symm
    OracleLightHighDictionaryBandReaderContract lim P (d+6) pOperand readFuel operand
      s.L s.digits s.records s.powers s.binLen ctx s.fr right run a.mem ready backing value →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared)
      a b t ready final ∧ oracleLightDenseSpan final s.dst s.capLen ∧
      oracleLightDenseSpan final s.powers s.binLen := by
  intro ra rb word n cnt desc readFuel address hReader
  let powPost (_ : ℤ) (out : ℕ → ℤ) :=
    Seg out s.placesA (powList ra s.L) ∧ Seg out s.placesB (powList rb s.L) ∧
    Seg out s.powers (powList 2 s.binLen) ∧
    ∀ z, Outside s.placesA s.L z → Outside s.placesB s.L z →
      Outside s.powers s.binLen z → out z = a.mem z
  let descPost (_ : ℤ) (out : ℕ → ℤ) :=
    ∃ powered, powPost 0 powered ∧
      (∀ j < s.count, Seg out (s.records+7*j) (desc j)) ∧
      SameOutside powered out s.records (7*s.count)
  let rowsPost (_ : ℤ) (out : ℕ → ℤ) :=
    ∃ described, descPost 0 described ∧
      (∀ j i, out (s.digits+n*j.val+i.val) = ((word j i).val : ℤ)) ∧
      ∀ z < s.fr, Outside s.digits (n*s.count) z → out z = described z
  let mapPost (_ : ℤ) (out : ℕ → ℤ) :=
    ∃ rows, rowsPost 0 rows ∧
      (∀ j : Fin cnt, out (s.map+j.val) = ((address j).val : ℤ)) ∧
      SameOutside rows out s.map s.count
  have hArg : ∀ i, a.loc i = frame (selectorHighDictionarySeedFrameArgs s right run ctx bits) i :=
    congrFun hABI
  have hL0 : a.loc 0 = s.L := by rw [hArg]; rfl
  have hL1 : a.loc 1 = ((ra^s.L : ℕ) : ℤ) := by rw [hArg]; rfl
  have hL2 : a.loc 2 = ((rb^s.L : ℕ) : ℤ) := by rw [hArg]; rfl
  have hL3 : a.loc 3 = s.placesA := by rw [hArg]; rfl
  have hL4 : a.loc 4 = s.placesB := by rw [hArg]; rfl
  have hL5 : a.loc 5 = ra := by rw [hArg]; rfl
  have hL6 : a.loc 6 = rb := by rw [hArg]; rfl
  have hL7 : a.loc 7 = s.fr := by rw [hArg]; rfl
  have hL8 : a.loc 8 = s.powers := by rw [hArg]; rfl
  have hL9 : a.loc 9 = bits := by rw [hArg]; rfl
  have hL10 : a.loc 10 = s.digits := by rw [hArg]; rfl
  have hL11 : a.loc 11 = s.dst := by rw [hArg]; rfl
  have hL12 : a.loc 12 = s.capLen := by rw [hArg]; rfl
  have hL13 : a.loc 13 = s.count := by rw [hArg]; rfl
  have hL14 : a.loc 14 = s.records := by rw [hArg]; rfl
  have hL15 : a.loc 15 = s.map := by rw [hArg]; rfl
  have hL16 : a.loc 16 = n := by rw [hArg]; rfl
  have hL17 : a.loc 17 = walshLocatorBitWord right := by rw [hArg]; rfl
  have hL18 : a.loc 18 = run := by rw [hArg]; rfl
  have hL19 : a.loc 19 = ctx := by rw [hArg]; rfl
  have hL20 : a.loc 20 = s.binLen := by rw [hArg]; rfl
  rw [← hL11,← hL12,← hL8,← hL20]
  refine oracleLightHighDictionaryPoweredSeedPipeline_framed_initialized
    (powFuel := selectorHighDictionaryRawPowersTime s.L s.binLen)
    (descFuel := selectorHighDictionaryRawDescriptorsTime s.count)
    (rowsFuel := selectorHighDictionaryRawRowsTime (ra^s.L) (rb^s.L)
      (selectorHighDictionaryRawRowTime s.L V bits))
    (mapFuel := selectorHighDictionarySeedMapTime n cnt)
    (powPost := powPost) (descPost := descPost) (rowsPost := rowsPost) (mapPost := mapPost)
    hPowers hPow hPrepared hDesc hRecord hRaw hRows hn hr hc hg hd hm hq hSeed hMap hPack hScatter h
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hL9,hL20,hL2,hL13,hL1,hL16,hL0]
    refine ⟨by exact_mod_cast hBit,?_,?_,by simp [n]⟩
    · exact_mod_cast pow_pos (selectorHighDictionaryRawRadix_pos (!(!right))) s.L
    · rw [← Nat.cast_mul,hCount]
      exact_mod_cast (selectorHighDictionaryRawCount_eq s.L (!right)).symm
  · rw [hL3,hL4,hL8,hL0,hL20,hL5,hL6]
    exact selectorHighDictionaryRawPowers_meets hPowers hPow (by omega) hSpace (by omega)
      (selectorHighDictionaryRawRadix_pos _) (selectorHighDictionaryRawRadix_pos _)
      (selectorHighDictionaryRawRadix_le _) (selectorHighDictionaryRawRadix_le _)
      hA hB (hP.trans hFr) hPowA hPowB hBinary
  · intro ret mem hPower
    rw [hL14,hL10,hL0,hL13,hL17,hL18,hL8,hL19]
    exact (selectorHighDictionaryRawDescriptors_meets right run hDesc hRecord (by omega)
      hSpace hSmall (hRecordsFit.trans hFr) (hRowsFit.trans hFr) hWidth hRun
      (by omega) hCtx).mono le_rfl (fun _ out hpost => ⟨mem,hPower,hpost.2⟩)
  · intro pRet powered dRet described hPower hDescriptor
    obtain ⟨p,hp,hdes,hframe⟩ := hDescriptor
    rw [hL0,hL1,hL2,hL3,hL4,hL5,hL6,hL7,hL8,hL9,hL10]
    refine (selectorHighDictionarySeedDecoder_meets s right hRows hn hr hc hg hd hm hq
      (by omega) hCount hA hB (le_min hDecoderEnd hP) hBit hRowsFit hDecoderSep
      hDecoderA hDecoderB hDecoderRadixA hDecoderRadixB hDecoderRange hDecoderBits
      hDecoderWordA hDecoderWordB hDecoderRadixWordA hDecoderRadixWordB
      hp.1 hp.2.1 hp.2.2.1 hframe).mono le_rfl
      (fun _ out hp' => ⟨described,⟨p,hp,hdes,hframe⟩,hp'⟩)
  · intro ret rows hPost
    obtain ⟨described,hDescribed,hRowsLoaded,hRowsFrame⟩ := hPost
    rw [hL10,hL15,hL16,hL13,hCount]
    refine (selectorHighDictionarySeedMap_meets sites cap
      (selectorHighDictionaryHalfNormal s.L (!right)) word hMap hPack (by omega)
      hSpace (by omega) hWidth hCap ?_ ?_ ?_ hRowsLoaded).mono le_rfl ?_
    · simpa only [n,cnt,← hCount] using hRowsFit.trans hFr
    · simpa only [cnt,← hCount] using hMapFit.trans hFr
    · simpa only [n,cnt,← hCount] using hMapSep
    · intro mret mem hm
      exact ⟨rows,⟨described,hDescribed,hRowsLoaded,hRowsFrame⟩,hm.2.1,by simpa only [cnt,← hCount] using hm.2.2⟩
  · intro start out work live _ _ _ _ _ _ mret hLive hLoc _ _ _ hMapped hBin hDigits hDescs hRanks hGo
    obtain ⟨rows,⟨described,⟨powered,hPowMem,hDescMem,hDescFrame⟩,hDigitMem,hRowFrame⟩,
      hMapVals,hMapFrame⟩ := hMapped
    have hStart : start.loc 0 = s.dst ∧ start.loc 1 = s.capLen ∧ start.loc 2 = cnt ∧
        start.loc 3 = s.records ∧ start.loc 4 = s.map := by
      rw [hLoc,hL11,hL12,hL13,hL14,hL15,hCount]
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    have transfer (mem : ℕ → ℤ) (hFrame : ∀ z < s.fr, Outside s.dst s.capLen z → mem z = start.mem z) :=
      oracleLightHighDictionarySeedReader_semantics right run ctx hCount hRowsFit hRecordsFit
        hPowMem.2.2.2 hDescFrame hRowFrame hMapFrame hFrame hDigitSep hMapSep hDescSep hMapDescSep
        hDigitDescSep hDigitMem hDescMem backing hBacking
    have powersCurrent (mem : ℕ → ℤ)
        (hm : ∀ z < s.fr, Outside s.dst s.capLen z → mem z = start.mem z) :
        Seg mem s.powers (powList 2 s.binLen) := by
      have hFrame : SelectorHighDictionarySeedFrame s a.mem powered described mem :=
        ⟨hPowMem.2.2.2,hDescFrame,fun z hz hd hmap hdigit =>
          (hm z hz hd).trans ((hMapFrame z hmap).trans (hRowFrame z hz hdigit))⟩
      exact hFrame.binary hPowMem.2.2.1 hP hBinarySep
    refine (oracleLightHighDictionarySeedScatter_framed_initialized (fuel := readFuel) address value hFill hRead hOperand
      hGo hStart (by omega) hSpace hSmall hFr hDst ?_ ?_ ?_ hMapVals hValue hRanks
      (by simpa only [hL13,hL14,hStart.2.2.1,hStart.2.2.2.1,hCount,cnt] using hDescs) ?_ ?_).imp ?_
    · simpa only [cnt,← hCount] using hRecordsFit
    · simpa only [cnt,← hCount] using hMapFit
    · simpa only [cnt,← hCount] using hMapOutSep
    · intro j mem hFrame
      obtain ⟨hD,hR,hB⟩ := transfer mem hFrame
      have hJ : j.val < s.count := by rw [hCount]; exact j.isLt
      have hArgs : ((List.range 7).map fun i => mem (s.records+7*j.val+i)) = desc j.val := by
        exact selectorHighDictionarySeedReaderArgs_eq right run (count := cnt)
          (fr := s.fr) (dst := s.dst) (len := s.capLen) (map := s.map) j
          (by simpa only [cnt,← hCount] using hRecordsFit)
          (by simpa only [cnt,← hCount] using hDescSep)
          (by simpa only [cnt,← hCount] using hMapDescSep)
          (fun _ _ _ _ _ _ => rfl) (hR j.val hJ)
      rw [hArgs]
      exact (hReader j mem hD hB (powersCurrent mem hFrame)).1
    · intro j mem after spent r hAdvance hFrame hReaderRun
      obtain ⟨hD,hR,hB⟩ := transfer mem hFrame
      have hJ : j.val < s.count := by rw [hCount]; exact j.isLt
      have hr : (j.val : ℤ) < a.loc 13 := by
        rw [hL13]
        exact_mod_cast hJ
      have hLiveDigits := hDigits j.val (by positivity) hr
      have hDigits' : oracleLightDenseSpan live (s.digits+(n : ℤ)*j.val) n := by
        simpa only [hL10,hL16] using hLiveDigits
      exact (hReader j mem hD hB (powersCurrent mem hFrame)).2 after spent r
        (hLive.trans hAdvance) (hR j.val hJ)
        (fun i hi he => hAdvance ((hL8 ▸ hL20 ▸ hBin) i hi he))
        (fun i hi he => hAdvance (hDigits' i hi he)) hReaderRun
    · intro final hFinal
      exact ⟨hFinal.1,hFinal.2.1⟩

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdLeaf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the reader-free procedures as `IMeets`

Each legacy procedure runs under the restricted limits `h2Q3KLim lim top` (`Meets` plus the legacy
`_initialized` lemma) and is lifted to `lim` with the upper frame (`h2Q3K_imeets_restrict`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

/-- The three power tables (radix tables of `ra`, `rb` and the binary table). -/
theorem h2q3k1bs_powers {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    (hStd : Std (h2Q3KLim lim top)) {P : Program} {d p pPow pa pb pw L bl ra rb : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (he : P[p]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody) (hd : d < lim.depth)
    (hra : 0 < ra) (hrb : 0 < rb) (hra' : ra ≤ 4) (hrb' : rb ≤ 4)
    (hA : pa+L ≤ pb) (hB : pb+L ≤ pw) (hP : pw+bl ≤ top)
    (hBA : ((ra^L : ℕ) : ℤ) ≤ lim.word) (hBB : ((rb^L : ℕ) : ℤ) ≤ lim.word)
    (hBP : ((2^bl : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pa : ℤ), pb, pw, L, bl, ra, rb] μ r (selectorHighDictionaryRawPowersTime L bl)
      (fun _ μ' r' =>
        (Seg μ' pa (powList ra L) ∧ Seg μ' pb (powList rb L) ∧ Seg μ' pw (powList 2 bl) ∧
          ∀ z, Outside pa L z → Outside pb L z → Outside pw bl z → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' pa L ∧ oracleLightDenseSpan r' pb L ∧
        oracleLightDenseSpan r' pw bl ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  have h := IMeets.of_meets (lim := h2Q3KLim lim top) (r := r)
    (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' pa L ∧ oracleLightDenseSpan r' pb L ∧
      oracleLightDenseSpan r' pw bl)
    (selectorHighDictionaryRawPowers_meets (d := d) (μ := μ) he hPow hd hStd.space_le
      (by have := hStd.const_le; exact le_trans (by norm_num) this)
      hra hrb hra' hrb' hA hB hP hBA hBB hBP) (by
      intro body out t hb hx
      rw [he, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, s1, s2, s3⟩ := oracleLightHighDictionaryRawPowers_initialized (ready := r) hPow hx
      exact ⟨r', hI, hI.keeps, by simpa [frame] using s1, by simpa [frame] using s2,
        by simpa [frame] using s3⟩)
  refine (h2Q3K_imeets_restrict htop h).mono le_rfl ?_
  rintro _ μ' r' ⟨⟨h1, h3, h4, h5, h6⟩, hup⟩
  exact ⟨h1, h3, h4, h5, h6, hup⟩

/-- The operand descriptors (seven words per raw row). -/
theorem h2q3k1bs_desc {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    (hStd : Std (h2Q3KLim lim top)) {P : Program} {d p pRec rows digits L cnt powers ctx : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (right : Bool) (run : ℤ)
    (he : P[p]? = some (selectorHighDictionaryRawDescriptorsBody pRec))
    (hRec : P[pRec]? = some selectorHighOperandRecordBody) (hd : d < lim.depth)
    (hRows : rows+7*cnt ≤ top) (hDigits : digits+(L+L)*cnt ≤ top)
    (hL : ((L+L : ℕ) : ℤ) ≤ lim.word) (hRun : |run| ≤ lim.word) (hPw : powers ≤ top)
    (hCtx : (ctx : ℤ) ≤ lim.word) :
    IMeets lim P p d [(rows : ℤ), digits, L, cnt, walshLocatorBitWord right, run, powers, ctx] μ r
      (selectorHighDictionaryRawDescriptorsTime cnt)
      (fun _ μ' r' =>
        ((∀ i < cnt, Seg μ' (rows+7*i)
          (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
            (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) ∧
          SameOutside μ μ' rows (7*cnt)) ∧
        r ⊆ r' ∧ (∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r' (rows+7*j) 7) ∧
        ∀ z, top ≤ z → μ' z = μ z) := by
  have h := IMeets.of_meets (lim := h2Q3KLim lim top) (r := r)
    (Rl := fun _ r' => r ⊆ r' ∧ ∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r' (rows+7*j) 7)
    (selectorHighDictionaryRawDescriptors_meets_w (d := d) (μ := μ) right run he hRec hd
      hStd.space_le (by have := hStd.const_le; omega) hRows hDigits hL hRun hPw hCtx) (by
      intro body out t hb hx
      rw [he, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, s1⟩ := oracleLightHighDictionaryRawDescriptors_initialized (ready := r) hRec hx
      exact ⟨r', hI, hI.keeps, by simpa [frame] using s1⟩)
  refine (h2Q3K_imeets_restrict htop h).mono le_rfl ?_
  rintro _ μ' r' ⟨⟨⟨-, h1, h2⟩, h3, h4⟩, hup⟩
  exact ⟨⟨h1, h2⟩, h3, h4, hup⟩

/-- The raw digit rows (mixed-radix decoder). -/
theorem h2q3k1bs_rows {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    (hStd : Std (h2Q3KLim lim top)) {P : Program}
    {d p pInner pRow pDecode pDigit pDiv pMod pQuot L pa pb fr pw bits dig V binLen : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (fn : Bool)
    (he : P[p]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hd : d+5 < lim.depth)
    (hPA : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix fn^i) V fr)
    (hPB : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!fn)^i) V fr)
    (hRA : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix fn) V fr)
    (hRB : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!fn)) V fr)
    (hV : 12^L ≤ V+1) (hBits : 12^L ≤ 2^bits)
    (hWA : ∀ i < L, ((selectorHighDictionaryRawRadix fn^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hWB : ∀ i < L, ((selectorHighDictionaryRawRadix (!fn)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFA : (selectorHighDictionaryRawRadix fn : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFB : (selectorHighDictionaryRawRadix (!fn) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPw : Seg μ pw (powList 2 binLen)) (hbl : bits ≤ binLen) (hpf : pw+bits ≤ fr)
    (hpaf : pa+L ≤ fr) (hpbf : pb+L ≤ fr) (hdf : dig+(L+L)*12^L ≤ fr)
    (s1 : Apart dig ((L+L)*12^L) pw bits) (s2 : Apart dig ((L+L)*12^L) pa L)
    (s3 : Apart dig ((L+L)*12^L) pb L)
    (hSA : Seg μ pa (powList (selectorHighDictionaryRawRadix fn) L))
    (hSB : Seg μ pb (powList (selectorHighDictionaryRawRadix (!fn)) L))
    (rP : oracleLightDenseSpan r pw bits) (rA : oracleLightDenseSpan r pa L)
    (rB : oracleLightDenseSpan r pb L) :
    IMeets lim P p d [(L : ℤ), ((selectorHighDictionaryRawRadix fn^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!fn)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix fn : ℤ), (selectorHighDictionaryRawRadix (!fn) : ℤ), fr, pw,
        bits, dig] μ r
      (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix fn^L)
        (selectorHighDictionaryRawRadix (!fn)^L) (selectorHighDictionaryRawRowTime L V bits))
      (fun _ μ' r' =>
        ((∀ (j : Fin (12^L)) (i : Fin (L+L)), μ' (dig+(L+L)*j.val+i.val) =
            ((selectorHighDictionaryRawOrder L fn j i).val : ℤ)) ∧
          ∀ z < fr, Outside dig ((L+L)*12^L) z → μ' z = μ z) ∧
        r ⊆ r' ∧ (∀ i : ℤ, 0 ≤ i → i < ((12^L : ℕ) : ℤ) →
          oracleLightDenseSpan r' (dig+((L+L : ℕ) : ℤ)*i) ((L+L : ℕ) : ℤ)) ∧
        ∀ z, top ≤ z → μ' z = μ z) := by
  have hcnt := selectorHighDictionaryRawCount_eq L fn
  have hRBpos := selectorHighDictionaryRawRadix_pos (!fn)
  have h := IMeets.of_meets (lim := h2Q3KLim lim top) (r := r)
    (Rl := fun _ r' => r ⊆ r' ∧ ∀ i : ℤ, 0 ≤ i → i < ((12^L : ℕ) : ℤ) →
      oracleLightDenseSpan r' (dig+((L+L : ℕ) : ℤ)*i) ((L+L : ℕ) : ℤ))
    (selectorHighDictionaryRawRows_fromPowered_meets (d := d) (μ := μ) fn he hInner hRow hDecode
      hDigit hDiv hMod hQuot hd hPA hPB hRA hRB hV hBits hWA hWB hFA hFB hPw hbl hpf
      hpaf hpbf hdf s1 s2 s3 hSA hSB) (by
      intro body out t hb hx
      rw [he, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, s⟩ := oracleLightHighDictionaryRawRows_initialized (ready := r) hInner hRow
        hDecode hDigit hDiv hMod hQuot hx (by simpa [frame] using rP) (by simpa [frame] using rA)
        (by simpa [frame] using rB)
      refine ⟨r', hI, hI.keeps, ?_⟩
      have hfl := oracleLightHighDictionaryRows_flatten (ready := r') (base := dig)
        (stride := ((L+L : ℕ) : ℤ)) (first := (((selectorHighDictionaryRawRadix fn^L : ℕ)) : ℤ))
        (second := (((selectorHighDictionaryRawRadix (!fn)^L : ℕ)) : ℤ))
        (by exact_mod_cast pow_pos hRBpos L)
        (by simpa [frame, Nat.cast_add] using s)
      rw [← Nat.cast_mul, hcnt] at hfl
      exact hfl)
  refine (h2Q3K_imeets_restrict htop h).mono le_rfl ?_
  rintro _ μ' r' ⟨⟨⟨-, h1, h2⟩, h3, h4⟩, hup⟩
  exact ⟨⟨h1, h2⟩, h3, h4, hup⟩

/-- The rank map of the raw rows (packed digits). -/
theorem h2q3k1bs_map {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    (hStd : Std (h2Q3KLim lim top)) {P : Program} {d p pPack L dig mp : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {G : Type*} (sites : G → Finset (Fin (L+L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] (fn : Bool)
    (he : P[p]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody) (hd : d < lim.depth)
    (hN : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hDig : dig+(L+L)*12^L ≤ top) (hMp : mp+12^L ≤ top)
    (hSep : Apart mp (12^L) dig ((L+L)*12^L))
    (hRead : ∀ (j : Fin (12^L)) (i : Fin (L+L)), μ (dig+(L+L)*j.val+i.val) =
      (((selectorHighDictionaryRawOrder L fn j i).val : ℕ) : ℤ))
    (rD : ∀ i : ℤ, 0 ≤ i → i < ((12^L : ℕ) : ℤ) →
      oracleLightDenseSpan r (dig+((L+L : ℕ) : ℤ)*i) ((L+L : ℕ) : ℤ)) :
    IMeets lim P p d [(dig : ℤ), mp, ((L+L : ℕ) : ℤ), ((12^L : ℕ) : ℤ)] μ r
      (selectorHighDictionarySeedMapTime (L+L) (12^L))
      (fun _ μ' r' =>
        ((∀ j : Fin (12^L), μ' (mp+j.val) =
          ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
            (selectorHighDictionaryRawEncoding sites cap (selectorHighDictionaryHalfNormal L fn)
              (selectorHighDictionaryRawOrder L fn j))).val : ℤ)) ∧
          SameOutside μ μ' mp (12^L)) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' mp ((12^L : ℕ) : ℤ) ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  have h := IMeets.of_meets (lim := h2Q3KLim lim top) (r := r)
    (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' mp ((12^L : ℕ) : ℤ))
    (selectorHighDictionarySeedMap_meets (d := d) (μ := μ) sites cap
      (selectorHighDictionaryHalfNormal L fn) (selectorHighDictionaryRawOrder L fn) he hPack hd
      hStd.space_le (by have := hStd.const_le; omega) hN hCap hDig hMp hSep hRead) (by
      intro body out t hb hx
      rw [he, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, s⟩ := selectorHighDictionarySeedMap_initialized (ready := r) hPack hx
        (by simpa [frame] using rD)
      exact ⟨r', hI, hI.keeps, by simpa [frame] using s⟩)
  refine (h2Q3K_imeets_restrict htop h).mono le_rfl ?_
  rintro _ μ' r' ⟨⟨⟨-, h1, h2⟩, h3, h4⟩, hup⟩
  exact ⟨⟨h1, h2⟩, h3, h4, hup⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdChain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the layout and the stage relations

`SdLay` is the layout of one seed run. Each stage relation `SdPow`, `SdDesc`, `SdRows`, `SdMap`,
`SdScat` is the postcondition of the stage (memory and live set before and after).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

/-- The layout of one seed run (`top` is the end of the workspace, `RW` the reader scratch). -/
structure SdLay where
  L : ℕ
  pa : ℕ
  pb : ℕ
  pw : ℕ
  bl : ℕ
  bits : ℕ
  rc : ℕ
  dig : ℕ
  mp : ℕ
  dst : ℕ
  cap : ℕ
  fr : ℕ
  top : ℕ
  RW : ℕ
  right : Bool
  run : ℤ
  ctx : ℕ

abbrev SdLay.ra (y : SdLay) : ℕ := selectorHighDictionaryRawRadix (!y.right)
abbrev SdLay.rb (y : SdLay) : ℕ := selectorHighDictionaryRawRadix (!(!y.right))
abbrev SdLay.cnt (y : SdLay) : ℕ := 12^y.L

/-- The 21 arguments of the legacy entry. -/
def SdLay.full (y : SdLay) : List ℤ :=
  [(y.L : ℤ), ((y.ra^y.L : ℕ) : ℤ), ((y.rb^y.L : ℕ) : ℤ), y.pa, y.pb, y.ra, y.rb, y.fr, y.pw,
    y.bits, y.dig, y.dst, y.cap, ((y.cnt : ℕ) : ℤ), y.rc, y.mp, ((y.L+y.L : ℕ) : ℤ),
    walshLocatorBitWord y.right, y.run, y.ctx, y.bl]

/-- The power tables. -/
def SdPow (y : SdLay) (μ : ℕ → ℤ) (r : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  (Seg μ' y.pa (powList y.ra y.L) ∧ Seg μ' y.pb (powList y.rb y.L) ∧
    Seg μ' y.pw (powList 2 y.bl) ∧
    ∀ z, Outside y.pa y.L z → Outside y.pb y.L z → Outside y.pw y.bl z → μ' z = μ z) ∧
  r ⊆ r' ∧ oracleLightDenseSpan r' y.pa y.L ∧ oracleLightDenseSpan r' y.pb y.L ∧
  oracleLightDenseSpan r' y.pw y.bl ∧ ∀ z, y.top ≤ z → μ' z = μ z

/-- The operand descriptors. -/
def SdDesc (y : SdLay) (μ : ℕ → ℤ) (r : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ((∀ i < y.cnt, Seg μ' (y.rc+7*i)
    (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr y.right y.dig y.L i)
      (selectorHighDictionaryRawOppositePtr y.right y.dig y.L i) y.L y.right y.run y.pw y.ctx)) ∧
    SameOutside μ μ' y.rc (7*y.cnt)) ∧
  r ⊆ r' ∧ (∀ j : ℤ, 0 ≤ j → j < y.cnt → oracleLightDenseSpan r' (y.rc+7*j) 7) ∧
  ∀ z, y.top ≤ z → μ' z = μ z

/-- The raw digit rows. -/
def SdRows (y : SdLay) (μ : ℕ → ℤ) (r : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ((∀ (j : Fin (12^y.L)) (i : Fin (y.L+y.L)), μ' (y.dig+(y.L+y.L)*j.val+i.val) =
      ((selectorHighDictionaryRawOrder y.L (!y.right) j i).val : ℤ)) ∧
    ∀ z < y.fr, Outside y.dig ((y.L+y.L)*12^y.L) z → μ' z = μ z) ∧
  r ⊆ r' ∧ (∀ i : ℤ, 0 ≤ i → i < ((12^y.L : ℕ) : ℤ) →
    oracleLightDenseSpan r' (y.dig+((y.L+y.L : ℕ) : ℤ)*i) ((y.L+y.L : ℕ) : ℤ)) ∧
  ∀ z, y.top ≤ z → μ' z = μ z

/-- The rank map. -/
def SdMap (y : SdLay) {G : Type*} (sites : G → Finset (Fin (y.L+y.L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (y.L+y.L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (μ : ℕ → ℤ) (r : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ((∀ j : Fin (12^y.L), μ' (y.mp+j.val) =
    ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
      (selectorHighDictionaryRawEncoding sites cap
        (selectorHighDictionaryHalfNormal y.L (!y.right))
        (selectorHighDictionaryRawOrder y.L (!y.right) j))).val : ℤ)) ∧
    SameOutside μ μ' y.mp (12^y.L)) ∧
  r ⊆ r' ∧ oracleLightDenseSpan r' y.mp ((12^y.L : ℕ) : ℤ) ∧ ∀ z, y.top ≤ z → μ' z = μ z

/-- The stage-zero arena. -/
def SdScat (y : SdLay) {G : Type*} (sites : G → Finset (Fin (y.L+y.L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (y.L+y.L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal y.L (!y.right) i))) → ℤ)
    (μ : ℕ → ℤ) (r : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), μ' (y.dst+j.val) =
    selectorHighDictionaryStageValue sites cap (selectorHighDictionaryHalfNormal y.L (!y.right))
      raw 0 ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j)) ∧
  (∀ z, Outside y.dst (∑ code, alignedMaskBlockSize sites cap code) z →
    (z < y.fr ∨ y.fr+y.RW ≤ z) → μ' z = μ z) ∧
  r ⊆ r' ∧ oracleLightDenseSpan r' y.dst ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the procedure indices of the legacy entry

`SdProg` collects the 21 procedure indices of the legacy seed pipeline (entry, powers, `powTable`,
prepared, descriptors, operand record, raw, rows, inner, row, decode, digit, divmod, mod, quot,
mapped, map, pack, scatter, fill, reader job) and `SdInst P s` says the program holds the bodies.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

structure SdProg where
  ent : ℕ
  pPowers : ℕ
  pPow : ℕ
  pPrep : ℕ
  pDesc : ℕ
  pRec : ℕ
  pRaw : ℕ
  pRows : ℕ
  pInner : ℕ
  pRow : ℕ
  pDecode : ℕ
  pDigit : ℕ
  pDiv : ℕ
  pMod : ℕ
  pQuot : ℕ
  pSeed : ℕ
  pMap : ℕ
  pPack : ℕ
  pScat : ℕ
  pFill : ℕ
  pRead : ℕ
  pOper : ℕ

structure SdInst (P : Program) (s : SdProg) : Prop where
  ent : P[s.ent]? = some (selectorHighDictionarySeedPoweredBody s.pPowers s.pPrep)
  pPowers : P[s.pPowers]? = some (selectorHighDictionaryRawPowersBody s.pPow)
  pPow : P[s.pPow]? = some powTableBody
  pPrep : P[s.pPrep]? = some (selectorHighDictionarySeedPreparedRecordsBody s.pDesc s.pRaw)
  pDesc : P[s.pDesc]? = some (selectorHighDictionaryRawDescriptorsBody s.pRec)
  pRec : P[s.pRec]? = some selectorHighOperandRecordBody
  pRaw : P[s.pRaw]? = some (selectorHighDictionarySeedRawBody s.pRows s.pSeed)
  pRows : P[s.pRows]? = some (selectorHighDictionaryRawRowsBody s.pInner)
  pInner : P[s.pInner]? = some (selectorHighDictionaryRawRowsInnerBody s.pRow)
  pRow : P[s.pRow]? = some (selectorHighDictionaryRawRowBody s.pDecode)
  pDecode : P[s.pDecode]? = some (selectorHighOwnerCatalogDecodeBody s.pDigit)
  pDigit : P[s.pDigit]? = some (selectorHighOwnerCatalogDigitBody s.pDiv)
  pDiv : P[s.pDiv]? = some (selectorNatDivmodBody s.pMod s.pQuot)
  pMod : P[s.pMod]? = some emodBody
  pQuot : P[s.pQuot]? = some exactQuotientBody
  pSeed : P[s.pSeed]? = some (selectorHighDictionarySeedMappedBody s.pMap s.pScat)
  pMap : P[s.pMap]? = some (selectorHighDictionarySeedMapBody s.pPack)
  pPack : P[s.pPack]? = some selectorHighZetaPackDigitsBody
  pScat : P[s.pScat]? = some (selectorHighDictionarySeedScatterBody s.pFill s.pRead)
  pFill : P[s.pFill]? = some fillBody
  pRead : P[s.pRead]? = some (walshWeightedReadJobBody s.pOper)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdMapped` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the composition lemmas of the spine

`h2q3k1bs_mapped`, `h2q3k1bs_raw`, `h2q3k1bs_prep`, `h2q3k1bs_powered`: each legacy stage body is
two calls (`h2q3k1bs_two`); the second callee is given as a function of the first one's output.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

/-- Arguments that are locals of the frame are safe, read nothing, and have the frame values. -/
theorem h2q3k1bs_vargs (lim : Limits) (l : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) (is : List ℕ)
    (h : ∀ i ∈ is, i < l.length) :
    (∀ e ∈ is.map v, e.Safe lim ⟨frame l, μ⟩) ∧
    (is.map v).map (·.val ⟨frame l, μ⟩) = is.map (fun i => l.getD i 0) ∧
    (∀ e ∈ is.map v, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp [Expr.Safe]
  · simp [Expr.val, List.map_map, Function.comp_def, frame]
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp [OracleNativeExpressionReads]

/-- Two calls whose arguments are locals; the second does not read the first's target. -/
theorem h2q3k1bs_call2 {lim : Limits} {P : Program} {d p p₁ p₂ x₁ : ℕ} {l : List ℤ}
    {μ : ℕ → ℤ} {r : Set ℤ} {T₁ T₂ : ℕ} (is₁ is₂ : List ℕ)
    {R₁ : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {R₂ : (ℕ → ℤ) → Set ℤ → ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : P[p]? = some (.call p₁ (is₁.map v) x₁ ;; .call p₂ (is₂.map v) 0))
    (hd : d < lim.depth) (hl : ∀ i ∈ is₁ ++ is₂, i < l.length) (hx : ∀ i ∈ is₂, i ≠ x₁)
    (h₁ : IMeets lim P p₁ (d+1) (is₁.map fun i => l.getD i 0) μ r T₁ R₁)
    (h₂ : ∀ ret m (r' : Set ℤ), R₁ ret m r' →
      IMeets lim P p₂ (d+1) (is₂.map fun i => l.getD i 0) m r' T₂ (R₂ m r')) :
    IMeets lim P p d l μ r (T₁+T₂+(is₁.length+is₂.length+4))
      (fun ret out r'' => ∃ ret₁ m r', R₁ ret₁ m r' ∧ R₂ m r' ret out r'') := by
  obtain ⟨s1, s2, s3⟩ := h2q3k1bs_vargs lim l μ r is₁ (fun i hi => hl i (by simp [hi]))
  have hv : ∀ ret (m : ℕ → ℤ), (is₂.map v).map (·.val ⟨frame (setLocal l x₁ ret), m⟩) =
      is₂.map fun i => l.getD i 0 := by
    intro ret m
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := congrFun (update_frame_setLocal l x₁ ret) i
    simp only [Function.comp, Expr.val]
    rw [← this, Function.update_of_ne (hx i hi)]
    rfl
  have hc : ∀ is : List ℕ, ((is.map v).map Expr.cost).sum = is.length := by
    intro is
    induction is with
    | nil => simp
    | cons a t ih => simp [Expr.cost] at ih ⊢; omega
  refine (h2q3k1bs_two (x₁ := x₁) (a₂ := is₂.map v) (T₂ := T₂) (x₂ := 0)
    (vals₂ := is₂.map fun i => l.getD i 0) (R₂ := R₂) hp hd h₁ ⟨s1, s2⟩ s3 ?_ ?_ ?_).mono ?_
    (fun _ _ _ h => h)
  · intro ret m r'
    refine ⟨?_, hv ret m⟩
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp [Expr.Safe]
  · intro ret m r' e he
    simp only [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp [OracleNativeExpressionReads]
  · intro ret m r' hR
    exact h₂ ret m r' hR
  · rw [hc, hc]
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: postconditions of the spine stages

`SdPostM`: after the mapped body (rank map and scatter). `SdPostF`: the final form (frame below
the layout and above the workspace).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

/-- After the mapped body. -/
def SdPostM {L : ℕ} {G : Type*} (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    (right : Bool) (operand : WalshOperandWords L → ℤ) (dst fr RW mp top : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (ret : ℤ) (out : ℕ → ℤ) (r'' : Set ℤ) : Prop :=
  ret = 0 ∧
    (∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), out (dst+j.val) =
      selectorHighDictionaryStageValue sites cp
        (selectorHighDictionaryHalfNormal L (!right)) (h2q3k1bRaw right operand) 0
        ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j)) ∧
    (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cp code) z → Outside mp (12^L) z →
      (z < fr ∨ fr+RW ≤ z) → out z = μ z) ∧
    r ⊆ r'' ∧ oracleLightDenseSpan r'' dst ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ) ∧
    ∀ z, top ≤ z → out z = μ z

/-- The final form: values at `dst`, frame below `lo` and above `top`. -/
def SdPostF {L : ℕ} {G : Type*} (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    (right : Bool) (operand : WalshOperandWords L → ℤ) (dst lo top : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (ret : ℤ) (out : ℕ → ℤ) (r'' : Set ℤ) : Prop :=
  ret = 0 ∧
    (∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), out (dst+j.val) =
      selectorHighDictionaryStageValue sites cp
        (selectorHighDictionaryHalfNormal L (!right)) (h2q3k1bRaw right operand) 0
        ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j)) ∧
    (∀ z, (z < lo ∨ top ≤ z) → out z = μ z) ∧
    r ⊆ r'' ∧ oracleLightDenseSpan r'' dst ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the operand reader contract at one raw row

`h2q3k1bs_reader`: for the memory of the scatter loop (digit rows, descriptors, powers and the
cells below the workspace as at the start), the reader contract `H2Q3KOperOK` gives the reader job
its operand: an `IMeets` of the reader at the descriptor words of row `i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_reader {lim : Limits} {P : Program} {pOper L : ℕ} {right : Bool} {run : ℤ}
    {ctx top fuel : ℕ} {operand : WalshOperandWords L → ℤ} {μ₀ : ℕ → ℤ} {live₀ : Set ℤ}
    (hOK : H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₀ live₀)
    {d : ℕ} {mem : ℕ → ℤ} {r : Set ℤ} {dig fr pw bl rec : ℕ} (i : Fin (12^L))
    (hd : d+12 ≤ lim.depth) (htop : top ≤ fr) (hfr : fr+h2Q3KReadWs L ≤ lim.space)
    (hmem : ∀ z < top, mem z = μ₀ z) (hlive : live₀ ⊆ r)
    (hrows : ∀ (j : Fin (12^L)) (a : Fin (L+L)), mem (dig+(L+L)*j.val+a.val) =
      ((selectorHighDictionaryRawOrder L (!right) j a).val : ℤ))
    (hDig : dig+(L+L)*12^L ≤ fr) (hLb : L < bl) (hpw : pw+bl ≤ fr)
    (hSeg : Seg mem pw (powList 2 bl))
    (rD : oracleLightDenseSpan r (dig+((L+L : ℕ) : ℤ)*i.val) ((L+L : ℕ) : ℤ))
    (rP : oracleLightDenseSpan r pw bl)
    (hrec : Seg mem (rec+7*i.val)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right dig L i.val)
        (selectorHighDictionaryRawOppositePtr right dig L i.val) L right run pw ctx)) :
    IMeets lim P pOper d ((List.range 7).map fun j => mem (rec+7*i.val+j)) mem r fuel
      (fun ret out r'' => ret =
        operand (selectorHighDictionaryPhysicalRawWord right
          (selectorHighDictionaryRawOrder L (!right) i)) ∧
        (∀ z, (z < fr ∨ fr+h2Q3KReadWs L ≤ z) → out z = mem z) ∧ r ⊆ r'') := by
  have hcell := selectorHighDictionaryRawDescriptor_digits (L := L) right mem dig hrows i
  have hptr := selectorHighDictionarySeedPointers_le (L := L) (digits := dig) (count := 12^L)
    (endAddr := fr) right i hDig
  have hargs : ((List.range 7).map fun j => mem (rec+7*i.val+j)) =
      walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right dig L i.val)
        (selectorHighDictionaryRawOppositePtr right dig L i.val) L right run pw ctx := by
    refine (List.ext_getElem (by simp [walshWeightedReadWords]) fun k h1 h2 => ?_)
    have hk : k < 7 := by simpa using h1
    have := hrec k (by simpa [walshWeightedReadWords] using h2)
    simp [this]
  rw [hargs]
  have sp : ∀ off, off + L ≤ L+L → oracleLightDenseSpan r ((dig+(L+L)*i.val+off : ℕ) : ℤ) L := by
    intro off hoff k hk1 hk2
    have := rD (off+k) (by omega) (by push_cast; omega)
    push_cast at this ⊢
    convert this using 1
    ring
  refine hOK d _ _ pw bl fr (selectorHighDictionaryPhysicalRawWord right
    (selectorHighDictionaryRawOrder L (!right) i)) mem r hd htop hfr hmem hlive hptr.1 hptr.2
    (fun a => ⟨(hcell a).1, (hcell a).2⟩) ?_ ?_ hLb hpw hSeg rP
  · cases right
    · simpa [selectorHighDictionaryRawNormalPtr] using sp 0 (by omega)
    · simpa [selectorHighDictionaryRawNormalPtr] using sp L (by omega)
  · cases right
    · simpa [selectorHighDictionaryRawOppositePtr] using sp L (by omega)
    · simpa [selectorHighDictionaryRawOppositePtr] using sp 0 (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdStM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the mapped stage (rank map, then the scatter)

Layout (chain): `tb ≤ pa`, `pa+L ≤ pb`, `pb+L ≤ pw`, `pw+bl ≤ dst`, `dst+cap ≤ rc`,
`rc+7·12^L ≤ mp`, `mp+12^L ≤ dig`, `dig+(L+L)·12^L ≤ fr`, `fr+RW ≤ top ≤ lim.space`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_stM {lim : Limits} {P : Program} {s : SdProg} (hI : SdInst P s) {d : ℕ}
    {μ μ₀ : ℕ → ℤ} {r live₀ : Set ℤ} {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    {pa pb pw bl rc mp dig dst fr top RW tb fuel ctx : ℕ} {right : Bool} {run : ℤ}
    {operand : WalshOperandWords L → ℤ}
    (hStdF : Std lim) (htop : top ≤ lim.space)
    (hd : d+15 ≤ lim.depth)
    (hOK : H2Q3KOperOK lim P s.pOper L right run ctx tb fuel operand μ₀ live₀)
    (hRW : RW = h2Q3KReadWs L)
    (g0 : tb ≤ pa) (g1 : pa+L ≤ pb) (g2 : pb+L ≤ pw) (g3 : pw+bl ≤ dst)
    (g4 : dst+(∑ code, alignedMaskBlockSize sites cp code) ≤ rc)
    (g5 : rc+7*12^L ≤ mp) (g6 : mp+12^L ≤ dig) (g7 : dig+(L+L)*12^L ≤ fr) (g8 : fr+RW ≤ top)
    (hctx : (ctx : ℤ) ≤ lim.word) (hLb : L < bl)
    (hN : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ i : Fin (12^L), |h2q3k1bRaw right operand (selectorHighDictionaryRawOrder L (!right) i)|
      ≤ lim.word) (hSmall : 7 ≤ lim.word)
    -- the facts of the memory after the rows and descriptors
    (f0 : ∀ z < tb, μ z = μ₀ z) (hl : live₀ ⊆ r)
    (f1 : ∀ (j : Fin (12^L)) (i : Fin (L+L)), μ (dig+(L+L)*j.val+i.val) =
      ((selectorHighDictionaryRawOrder L (!right) j i).val : ℤ))
    (f2 : Seg μ pw (powList 2 bl))
    (f3 : ∀ i < 12^L, Seg μ (rc+7*i)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right dig L i)
        (selectorHighDictionaryRawOppositePtr right dig L i) L right run pw ctx))
    (e1 : ∀ i : ℤ, 0 ≤ i → i < ((12^L : ℕ) : ℤ) →
      oracleLightDenseSpan r (dig+((L+L : ℕ) : ℤ)*i) ((L+L : ℕ) : ℤ))
    (e2 : oracleLightDenseSpan r pw bl)
    (e3 : ∀ j : ℤ, 0 ≤ j → j < ((12^L : ℕ) : ℤ) → oracleLightDenseSpan r (rc+7*j) 7) :
    IMeets lim P s.pSeed d [(dst : ℤ), ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, dig, ((L+L : ℕ) : ℤ)] μ r
      (selectorHighDictionarySeedMapTime (L+L) (12^L) +
        (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20)
      (SdPostM sites cp right operand dst fr (h2Q3KReadWs L) mp top μ r) := by
  subst hRW
  have hp := hI.pSeed
  obtain ⟨K, hK⟩ : ∃ K, K = (L+L)*12^L := ⟨_, rfl⟩
  have g7' : dig+K ≤ fr := hK ▸ g7
  have hrow : ∀ (j : Fin (12^L)) (a : Fin (L+L)), dig+(L+L)*j.val+a.val < dig+K := by
    intro j a
    have h1 := j.2
    have h2 := a.2
    rw [hK]
    nlinarith
  have hdf : dig ≤ fr := le_trans (Nat.le_add_right _ _) g7
  have hdt : dig+(L+L)*12^L ≤ top := by linarith
  have hword : (lim.space : ℤ) ≤ lim.word := hStdF.space_le
  have hStd : Std (h2Q3KLim lim top) :=
    ⟨by show ((top : ℕ) : ℤ) ≤ lim.word; exact (by exact_mod_cast htop : (top : ℤ) ≤ lim.space).trans hword,
     hStdF.const_le⟩
  have hmapI := h2q3k1bs_map (d := d+1) (mp := mp) (dig := dig) (htop := htop) hStd sites cp (!right) hI.pMap hI.pPack
    (by omega) hN hCap hdt (by omega) (Or.inl (by omega)) f1 e1
  refine (h2q3k1bs_call2 (l := [(dst : ℤ), ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
      ((12^L : ℕ) : ℤ), rc, mp, dig, ((L+L : ℕ) : ℤ)]) [5,4,6,2] [0,1,2,3,4] (x₁ := 7) (R₂ := fun m r' ret out r'' => ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), out (dst+j.val) =
          selectorHighDictionaryStageValue sites cp
            (selectorHighDictionaryHalfNormal L (!right)) (h2q3k1bRaw right operand) 0
            ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j)) ∧
        (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cp code) z →
          (z < fr ∨ fr+h2Q3KReadWs L ≤ z) → out z = m z) ∧
        r' ⊆ r'' ∧ oracleLightDenseSpan r'' dst ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ))
      (T₂ := fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) hp
    (by omega) (by simp) (by simp) hmapI ?_).mono (by simp) ?_
  · rintro ret m r' ⟨⟨hv, hsame⟩, hr, hmsp, hup⟩
    have hout : ∀ z, Outside mp (12^L) z → m z = μ z := fun z hz => hsame z hz
    refine h2q3k1bs_canon (d := d+1) (p := s.pScat) (pRead := s.pRead) (pOp := s.pOper)
      (pFill := s.pFill) (fr := fr) (RW := h2Q3KReadWs L) (fuel := fuel) (rows := rc) (mp := mp)
      (dst := dst) (cnt := 12^L) sites cp (selectorHighDictionaryHalfNormal L (!right))
      (h2q3k1bRaw right operand) (selectorHighDictionaryRawOrder L (!right)) hI.pScat hI.pFill
      hI.pRead (by omega) hword hSmall (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (fun i => hv i) hFit hmsp
      (fun j h0 h1 k hk0 hk1 => hr (e3 j h0 h1 k hk0 hk1)) ?_
    intro i mem r1 hMem hr1
    have hag : ∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cp code) z →
        Outside mp (12^L) z → z < fr → mem z = μ z :=
      fun z h1 h2 h3 => (hMem z h1 (Or.inl h3)).trans (hout z h2)
    have hr2 : r ⊆ r1 := hr.trans hr1
    refine (h2q3k1bs_reader hOK i (d := d+1+2) (mem := mem) (r := r1) (dig := dig) (fr := fr)
      (pw := pw) (bl := bl) (rec := rc) (by omega) (by omega) (by omega)
      (fun z hz => by rw [hag z (Or.inl (by omega)) (Or.inl (by omega)) (by omega)]; exact f0 z hz)
      (hl.trans hr2) (fun j a => by
        have := hrow j a
        rw [hag _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega)]; exact f1 j a)
      (by omega) hLb (by omega) ?_ ?_ ?_ ?_).mono le_rfl (fun _ _ _ h => h)
    · exact f2.congr (fun k hk => by
        rw [length_powList] at hk
        exact hag _ (Or.inl (by omega)) (Or.inl (by omega)) (by omega))
    · exact fun k hk0 hk1 => hr2 (e1 i.val (by positivity) (by exact_mod_cast i.2) k hk0 hk1)
    · exact fun k hk0 hk1 => hr2 (e2 k hk0 hk1)
    · exact (f3 i.val i.2).congr (fun k hk => by
        simp [walshWeightedReadWords] at hk
        have := i.2
        exact hag _ (Or.inr (by omega)) (Or.inl (by omega)) (by omega))
  · unfold SdPostM
    rintro ret out r'' ⟨ret₁, m, r', ⟨⟨hv, hsame⟩, hr, hmsp, hup⟩, h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, fun z hz1 hz2 hz3 => (h2 z hz1 hz3).trans (hsame z hz2), hr.trans h3, h4,
      fun z hz => ?_⟩
    have hz1 : Outside dst (∑ code, alignedMaskBlockSize sites cp code) z := Or.inr (by omega)
    exact (h2 z hz1 (Or.inr (by omega))).trans (hup z hz)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdStR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the raw stage (digit rows, then the mapped body)

The memory is that after the power tables and the descriptors (`pa`, `pb`, `pw` hold the powers;
the descriptor words are at `rc`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_stR {lim : Limits} {P : Program} {s : SdProg} (hI : SdInst P s) {d : ℕ}
    {μ μ₀ : ℕ → ℤ} {r live₀ : Set ℤ} {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    {pa pb pw bl bits rc mp dig dst fr top tb fuel ctx : ℕ} {right : Bool} {run : ℤ}
    {operand : WalshOperandWords L → ℤ}
    (hStdF : Std lim) (htop : top ≤ lim.space)
    (hd : d+16 ≤ lim.depth)
    (hOK : H2Q3KOperOK lim P s.pOper L right run ctx tb fuel operand μ₀ live₀)
    (g0 : tb ≤ pa) (g1 : pa+L ≤ pb) (g2 : pb+L ≤ pw) (g3 : pw+bl ≤ dst)
    (g4 : dst+(∑ code, alignedMaskBlockSize sites cp code) ≤ rc)
    (g5 : rc+7*12^L ≤ mp) (g6 : mp+12^L ≤ dig) (g7 : dig+(L+L)*12^L ≤ fr)
    (g8 : fr+h2Q3KReadWs L ≤ top)
    (hctx : (ctx : ℤ) ≤ lim.word) (hLb : L < bl) (hbits : bits ≤ bl)
    (hN : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ i : Fin (12^L), |h2q3k1bRaw right operand (selectorHighDictionaryRawOrder L (!right) i)|
      ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hPA : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)^i) (12^L) fr)
    (hPB : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)^i) (12^L) fr)
    (hRA : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)) (12^L) fr)
    (hRB : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)) (12^L) fr)
    (hBits : 12^L ≤ 2^bits)
    (hWA : ∀ i < L, ((selectorHighDictionaryRawRadix (!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hWB : ∀ i < L, ((selectorHighDictionaryRawRadix (!!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFA : (selectorHighDictionaryRawRadix (!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFB : (selectorHighDictionaryRawRadix (!!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (f0 : ∀ z < tb, μ z = μ₀ z) (hl : live₀ ⊆ r)
    (f2 : Seg μ pw (powList 2 bl))
    (sA : Seg μ pa (powList (selectorHighDictionaryRawRadix (!right)) L))
    (sB : Seg μ pb (powList (selectorHighDictionaryRawRadix (!!right)) L))
    (f3 : ∀ i < 12^L, Seg μ (rc+7*i)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right dig L i)
        (selectorHighDictionaryRawOppositePtr right dig L i) L right run pw ctx))
    (e2 : oracleLightDenseSpan r pw bl) (eA : oracleLightDenseSpan r pa L)
    (eB : oracleLightDenseSpan r pb L)
    (e3 : ∀ j : ℤ, 0 ≤ j → j < ((12^L : ℕ) : ℤ) → oracleLightDenseSpan r (rc+7*j) 7) :
    IMeets lim P s.pRaw d
      [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ)] μ r
      (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) bits) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20) + 40)
      (SdPostF sites cp right operand dst pa top μ r) := by
  have hp := hI.pRaw
  have hword : (lim.space : ℤ) ≤ lim.word := hStdF.space_le
  have hStd : Std (h2Q3KLim lim top) :=
    ⟨by show ((top : ℕ) : ℤ) ≤ lim.word; exact (by exact_mod_cast htop : (top : ℤ) ≤ lim.space).trans hword,
     hStdF.const_le⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (L+L)*12^L := ⟨_, rfl⟩
  have g7' : dig+K ≤ fr := hK ▸ g7
  have hrowsI := h2q3k1bs_rows (d := d+1) (htop := htop) hStd (fn := !right) (L := L) (pa := pa) (pb := pb) (fr := fr) (pw := pw)
    (bits := bits) (dig := dig) (V := 12^L) (binLen := bl) hI.pRows hI.pInner
    hI.pRow hI.pDecode hI.pDigit hI.pDiv hI.pMod hI.pQuot (by omega) hPA hPB hRA hRB
    (Nat.le_succ _) hBits hWA hWB hFA hFB f2 hbits (by omega) (by omega) (by omega) g7
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) sA sB (fun k hk0 hk1 => e2 k hk0 (lt_of_lt_of_le hk1 (by exact_mod_cast hbits))) eA eB
  refine (h2q3k1bs_call2 (l := [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ)])
    [0,1,2,3,4,5,6,7,8,9,10] [11,12,13,14,15,10,16] (x₁ := 17)
    (R₂ := fun m r' => SdPostM sites cp right operand dst fr (h2Q3KReadWs L) mp top m r')
    (T₂ := selectorHighDictionarySeedMapTime (L+L) (12^L) +
        (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20)
    hp (by omega) (by simp) (by simp) hrowsI ?_).mono (by simp only [List.length_cons, List.length_nil]; linarith) ?_
  · rintro ret m r' ⟨⟨hrows, hsame⟩, hr, hsp, hup⟩
    refine h2q3k1bs_stM hI (d := d+1) (μ := m) (μ₀ := μ₀) (r := r') (live₀ := live₀) sites cp
      (pa := pa) (pb := pb) (pw := pw) (bl := bl) (rc := rc) (mp := mp) (dig := dig) (dst := dst)
      (fr := fr) (top := top) (tb := tb) (fuel := fuel) (ctx := ctx) hStdF htop (by omega) hOK
      rfl g0 g1 g2 g3 g4 g5 g6 g7 g8 hctx hLb hN hCap hFit hSmall ?_ (hl.trans hr) hrows ?_ ?_
      hsp (fun k hk0 hk1 => hr (e2 k hk0 hk1)) (fun j h0 h1 k hk0 hk1 => hr (e3 j h0 h1 k hk0 hk1))
    · intro z hz
      rw [hsame z (by omega) (Or.inl (by omega))]
      exact f0 z hz
    · exact f2.congr (fun k hk => by
        rw [length_powList] at hk
        exact hsame _ (by omega) (Or.inl (by omega)))
    · intro i hi
      exact (f3 i hi).congr (fun k hk => by
        simp [walshWeightedReadWords] at hk
        exact hsame _ (by omega) (Or.inl (by omega)))
  · unfold SdPostM SdPostF
    rintro ret out r'' ⟨ret₁, m, r', ⟨⟨hrows, hsame⟩, hr, hsp, hup⟩, h0, h1, h2, h3, h4, h5⟩
    refine ⟨h0, h1, fun z hz => ?_, hr.trans h3, h4⟩
    rcases hz with hz | hz
    · rw [h2 z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hsame z (by omega) (Or.inl (by omega))
    · rw [h5 z hz]
      exact hup z hz

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdStP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the prepared stage (descriptors, then the raw stage)

The memory is that after the power tables (`pa`, `pb`, `pw` hold the powers).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_stP {lim : Limits} {P : Program} {s : SdProg} (hI : SdInst P s) {d : ℕ}
    {μ μ₀ : ℕ → ℤ} {r live₀ : Set ℤ} {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    {pa pb pw bl bits rc mp dig dst fr top tb fuel ctx : ℕ} {right : Bool} {run : ℤ}
    {operand : WalshOperandWords L → ℤ}
    (hStdF : Std lim) (htop : top ≤ lim.space)
    (hd : d+17 ≤ lim.depth)
    (hOK : H2Q3KOperOK lim P s.pOper L right run ctx tb fuel operand μ₀ live₀)
    (g0 : tb ≤ pa) (g1 : pa+L ≤ pb) (g2 : pb+L ≤ pw) (g3 : pw+bl ≤ dst)
    (g4 : dst+(∑ code, alignedMaskBlockSize sites cp code) ≤ rc)
    (g5 : rc+7*12^L ≤ mp) (g6 : mp+12^L ≤ dig) (g7 : dig+(L+L)*12^L ≤ fr)
    (g8 : fr+h2Q3KReadWs L ≤ top)
    (hctx : (ctx : ℤ) ≤ lim.word) (hLb : L < bl) (hbits : bits ≤ bl)
    (hN : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ i : Fin (12^L), |h2q3k1bRaw right operand (selectorHighDictionaryRawOrder L (!right) i)|
      ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hPA : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)^i) (12^L) fr)
    (hPB : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)^i) (12^L) fr)
    (hRA : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)) (12^L) fr)
    (hRB : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)) (12^L) fr)
    (hBits : 12^L ≤ 2^bits)
    (hWA : ∀ i < L, ((selectorHighDictionaryRawRadix (!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hWB : ∀ i < L, ((selectorHighDictionaryRawRadix (!!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFA : (selectorHighDictionaryRawRadix (!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFB : (selectorHighDictionaryRawRadix (!!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (f0 : ∀ z < tb, μ z = μ₀ z) (hl : live₀ ⊆ r)
    (f2 : Seg μ pw (powList 2 bl))
    (sA : Seg μ pa (powList (selectorHighDictionaryRawRadix (!right)) L))
    (sB : Seg μ pb (powList (selectorHighDictionaryRawRadix (!!right)) L))
    (e2 : oracleLightDenseSpan r pw bl) (eA : oracleLightDenseSpan r pa L)
    (eB : oracleLightDenseSpan r pb L) (hRun : |run| ≤ lim.word) :
    IMeets lim P s.pPrep d
      [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, ctx] μ r
      (selectorHighDictionaryRawDescriptorsTime (12^L) +
        (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) bits) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20) + 40) + 40)
      (SdPostF sites cp right operand dst pa top μ r) := by
  have hp := hI.pPrep
  have hword : (lim.space : ℤ) ≤ lim.word := hStdF.space_le
  have hStd : Std (h2Q3KLim lim top) :=
    ⟨by show ((top : ℕ) : ℤ) ≤ lim.word; exact (by exact_mod_cast htop : (top : ℤ) ≤ lim.space).trans hword,
     hStdF.const_le⟩
  have hdf : dig ≤ fr := le_trans (Nat.le_add_right _ _) g7
  have hdescI := h2q3k1bs_desc (d := d+1) (htop := htop) hStd (rows := rc) (digits := dig) (L := L)
    (cnt := 12^L) (powers := pw) (ctx := ctx) (μ := μ) (r := r) right run hI.pDesc hI.pRec (by omega)
    (by omega) (by linarith) (by omega) hRun (by omega) hctx
  refine (h2q3k1bs_call2 (l := [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, ctx])
    [14,10,0,13,17,18,8,19] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] (x₁ := 20)
    (R₂ := fun m r' => SdPostF sites cp right operand dst pa top m r')
    (T₂ := selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) bits) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20) + 40)
    hp (by omega) (by simp) (by simp) hdescI ?_).mono (by simp only [List.length_cons, List.length_nil]; linarith) ?_
  · rintro ret m r' ⟨⟨hdesc, hsame⟩, hr, hsp, hup⟩
    have hout : ∀ z, z < rc → m z = μ z := fun z hz => hsame z (Or.inl hz)
    refine h2q3k1bs_stR hI (d := d+1) (μ := m) (μ₀ := μ₀) (r := r') (live₀ := live₀) sites cp
      (pa := pa) (pb := pb) (pw := pw) (bl := bl) (bits := bits) (rc := rc) (mp := mp) (dig := dig)
      (dst := dst) (fr := fr) (top := top) (tb := tb) (fuel := fuel) (ctx := ctx) hStdF htop
      (by omega) hOK g0 g1 g2 g3 g4 g5 g6 g7 g8 hctx hLb hbits hN hCap hFit hSmall hPA hPB hRA hRB
      hBits hWA hWB hFA hFB ?_ (hl.trans hr) ?_ ?_ ?_ hdesc ?_ ?_ ?_ hsp
    · intro z hz
      rw [hout z (by omega)]
      exact f0 z hz
    · exact f2.congr (fun k hk => by
        rw [length_powList] at hk
        exact hout _ (by omega))
    · exact sA.congr (fun k hk => by
        rw [length_powList] at hk
        exact hout _ (by omega))
    · exact sB.congr (fun k hk => by
        rw [length_powList] at hk
        exact hout _ (by omega))
    · exact fun k hk0 hk1 => hr (e2 k hk0 hk1)
    · exact fun k hk0 hk1 => hr (eA k hk0 hk1)
    · exact fun k hk0 hk1 => hr (eB k hk0 hk1)
  · unfold SdPostF
    rintro ret out r'' ⟨ret₁, m, r', ⟨⟨hdesc, hsame⟩, hr, hsp, hup⟩, h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, fun z hz => ?_, hr.trans h3, h4⟩
    rcases hz with hz | hz
    · rw [h2 z (Or.inl hz)]
      exact hsame z (Or.inl (by omega))
    · rw [h2 z (Or.inr hz)]
      exact hup z hz

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdStW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the powered stage (power tables, then the prepared stage)

The memory is the entry memory (the three tables are not yet built).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_stW {lim : Limits} {P : Program} {s : SdProg} (hI : SdInst P s) {d : ℕ}
    {μ μ₀ : ℕ → ℤ} {r live₀ : Set ℤ} {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    {pa pb pw bl bits rc mp dig dst fr top tb fuel ctx : ℕ} {right : Bool} {run : ℤ}
    {operand : WalshOperandWords L → ℤ}
    (hStdF : Std lim) (htop : top ≤ lim.space)
    (hd : d+18 ≤ lim.depth)
    (hOK : H2Q3KOperOK lim P s.pOper L right run ctx tb fuel operand μ₀ live₀)
    (g0 : tb ≤ pa) (g1 : pa+L ≤ pb) (g2 : pb+L ≤ pw) (g3 : pw+bl ≤ dst)
    (g4 : dst+(∑ code, alignedMaskBlockSize sites cp code) ≤ rc)
    (g5 : rc+7*12^L ≤ mp) (g6 : mp+12^L ≤ dig) (g7 : dig+(L+L)*12^L ≤ fr)
    (g8 : fr+h2Q3KReadWs L ≤ top)
    (hctx : (ctx : ℤ) ≤ lim.word) (hLb : L < bl) (hbits : bits ≤ bl)
    (hN : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ i : Fin (12^L), |h2q3k1bRaw right operand (selectorHighDictionaryRawOrder L (!right) i)|
      ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hPA : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)^i) (12^L) fr)
    (hPB : ∀ i < L, Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)^i) (12^L) fr)
    (hRA : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!right)) (12^L) fr)
    (hRB : Emod.Pre (h2Q3KLim lim top) (selectorHighDictionaryRawRadix (!!right)) (12^L) fr)
    (hBits : 12^L ≤ 2^bits)
    (hWA : ∀ i < L, ((selectorHighDictionaryRawRadix (!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hWB : ∀ i < L, ((selectorHighDictionaryRawRadix (!!right)^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFA : (selectorHighDictionaryRawRadix (!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hFB : (selectorHighDictionaryRawRadix (!!right) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (f0 : ∀ z < tb, μ z = μ₀ z) (hl : live₀ ⊆ r)
    (hRun : |run| ≤ lim.word)
    (hBA : ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ) ≤ lim.word)
    (hBB : ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ) ≤ lim.word)
    (hBP : ((2^bl : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P s.ent d
      [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, ctx, bl] μ r
      (selectorHighDictionaryRawPowersTime L bl +
        (selectorHighDictionaryRawDescriptorsTime (12^L) +
        (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) bits) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20) + 40) + 40) + 40)
      (SdPostF sites cp right operand dst pa top μ r) := by
  have hp := hI.ent
  have hword : (lim.space : ℤ) ≤ lim.word := hStdF.space_le
  have hStd : Std (h2Q3KLim lim top) :=
    ⟨by show ((top : ℕ) : ℤ) ≤ lim.word; exact (by exact_mod_cast htop : (top : ℤ) ≤ lim.space).trans hword,
     hStdF.const_le⟩
  have hdf : dig ≤ fr := le_trans (Nat.le_add_right _ _) g7
  have hpowI := h2q3k1bs_powers (d := d+1) (htop := htop) hStd (L := L) (pa := pa) (pb := pb)
    (pw := pw) (bl := bl) (μ := μ) (r := r) hI.pPowers hI.pPow (by omega)
    (selectorHighDictionaryRawRadix_pos _) (selectorHighDictionaryRawRadix_pos _)
    (selectorHighDictionaryRawRadix_le _) (selectorHighDictionaryRawRadix_le _)
    (by omega) (by omega) (by omega) hBA hBB hBP
  refine (h2q3k1bs_call2 (l := [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), pa, pb,
        (selectorHighDictionaryRawRadix (!right) : ℤ), (selectorHighDictionaryRawRadix (!!right) : ℤ),
        fr, pw, bits, dig, dst, ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ),
        ((12^L : ℕ) : ℤ), rc, mp, ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, ctx, bl])
    [3,4,8,0,20,5,6] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (x₁ := 21)
    (R₂ := fun m r' => SdPostF sites cp right operand dst pa top m r')
    (T₂ := selectorHighDictionaryRawDescriptorsTime (12^L) +
        (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) bits) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime (∑ code, alignedMaskBlockSize sites cp code)+12^L*(fuel+100)+40) + 20) + 40) + 40)
    hp (by omega) (by simp) (by simp) hpowI ?_).mono (by simp only [List.length_cons, List.length_nil]; linarith) ?_
  · rintro ret m r' ⟨⟨sA, sB, f2, hsame⟩, hr, eA, eB, e2, hup⟩
    refine h2q3k1bs_stP hI (d := d+1) (μ := m) (μ₀ := μ₀) (r := r') (live₀ := live₀) sites cp
      (pa := pa) (pb := pb) (pw := pw) (bl := bl) (bits := bits) (rc := rc) (mp := mp) (dig := dig)
      (dst := dst) (fr := fr) (top := top) (tb := tb) (fuel := fuel) (ctx := ctx) hStdF htop
      (by omega) hOK g0 g1 g2 g3 g4 g5 g6 g7 g8 hctx hLb hbits hN hCap hFit hSmall hPA hPB hRA hRB
      hBits hWA hWB hFA hFB ?_ (hl.trans hr) f2 sA sB e2 eA eB hRun
    intro z hz
    rw [hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact f0 z hz
  · unfold SdPostF
    rintro ret out r'' ⟨ret₁, m, r', ⟨⟨sA, sB, f2, hsame⟩, hr, eA, eB, e2, hup⟩, h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, fun z hz => ?_, hr.trans h3, h4⟩
    rw [h2 z hz]
    rcases hz with hz | hz
    · exact hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · exact hup z hz

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: word-size facts of the layout

All from `2^(14L+5) ≤ lim.word` (`S = 2L`, `h2q3kw_pow_le_W`) and `Std`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_p2 {lim : Limits} {L : ℕ} (hW : (2 : ℤ)^(14*L+5) ≤ lim.word) {m : ℕ}
    (hm : m ≤ 14*L+5) : ((2^m : ℕ) : ℤ) ≤ lim.word := by
  push_cast
  exact (pow_le_pow_right₀ (by norm_num) hm).trans hW

/-- Facts about one radix `ρ ≤ 4`. -/
theorem h2q3k1bs_radix {lim : Limits} {L : ℕ} (hW : (2 : ℤ)^(14*L+5) ≤ lim.word) {ρ : ℕ}
    (h1 : 1 ≤ ρ) (h4 : ρ ≤ 4) :
    (((ρ^L : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ i < L, ((ρ^i : ℕ) : ℤ)*(2 : ℤ)^(4*L) ≤ lim.word) ∧
    ((ρ : ℤ)*(2 : ℤ)^(4*L) ≤ lim.word) ∧
    (∀ i < L, ρ^i ≤ 4^L+4) ∧ ρ ≤ 4^L+4 := by
  have hp : ∀ i ≤ L, ρ^i ≤ 4^L := fun i hi =>
    (Nat.pow_le_pow_left h4 i).trans (Nat.pow_le_pow_right (by norm_num) hi)
  have e4 : (4 : ℕ)^L = 2^(2*L) := by rw [pow_mul]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hp L le_rfl
    rw [e4] at this
    exact (by exact_mod_cast this : ((ρ^L : ℕ) : ℤ) ≤ ((2^(2*L) : ℕ) : ℤ)).trans
      (h2q3k1bs_p2 hW (by omega))
  · intro i hi
    have := hp i hi.le
    rw [e4] at this
    have h2 : ((ρ^i : ℕ) : ℤ) ≤ (2 : ℤ)^(2*L) := by exact_mod_cast this
    calc ((ρ^i : ℕ) : ℤ)*(2 : ℤ)^(4*L) ≤ (2 : ℤ)^(2*L)*(2 : ℤ)^(4*L) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℤ)^(2*L+4*L) := (pow_add _ _ _).symm
      _ ≤ lim.word := (pow_le_pow_right₀ (by norm_num) (by omega)).trans hW
  · have h : (ρ : ℤ) ≤ 4 := by exact_mod_cast h4
    calc (ρ : ℤ)*(2 : ℤ)^(4*L) ≤ 4*(2 : ℤ)^(4*L) := by nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) (4*L)]
      _ = (2 : ℤ)^(2+4*L) := by rw [pow_add]; norm_num
      _ ≤ lim.word := (pow_le_pow_right₀ (by norm_num) (by omega)).trans hW
  · intro i hi
    exact (hp i hi.le).trans (Nat.le_add_right _ _)
  · have := Nat.one_le_pow L 4 (by norm_num)
    omega

theorem h2q3k1bs_twelve (L : ℕ) : 12^L ≤ 2^(4*L) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) L

/-- `Emod.Pre` for the digit rows. -/
theorem h2q3k1bs_emod {lim : Limits} {top fr L Mo : ℕ} (hStdF : Std lim) (htop : top ≤ lim.space)
    (hW : (2 : ℤ)^(14*L+5) ≤ lim.word) (h1 : 1 ≤ Mo) (hMo : Mo ≤ 4^L+4)
    (hfr : fr+h2Q3KReadWs L ≤ top) :
    Emod.Pre (h2Q3KLim lim top) Mo (12^L) fr := by
  have hsp := hStdF.space_le
  have h100 := hStdF.const_le
  refine ⟨h1, ?_, ?_, ?_⟩
  · show ((top : ℕ) : ℤ) ≤ lim.word
    exact (by exact_mod_cast htop : (top : ℤ) ≤ lim.space).trans hsp
  · show 4*((12^L : ℕ) : ℤ)+4*(Mo : ℤ)+16 ≤ lim.word
    have e4 : (4 : ℕ)^L = 2^(2*L) := by rw [pow_mul]; norm_num
    have t12 := h2q3k1bs_twelve L
    rw [e4] at hMo
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have : Mo ≤ 5 := by simpa using hMo
      simp only [pow_zero, Nat.cast_one]
      have h6 : (Mo : ℤ) ≤ 5 := by exact_mod_cast this
      linarith
    · have hT : 2^(2*L) ≤ 2^(4*L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hT16 : 16 ≤ 2^(4*L) := by
        calc 16 = 2^4 := by norm_num
          _ ≤ 2^(4*L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h32 : 2^(4*L+5) ≤ 2^(14*L+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h32' : 2^(4*L+5) = 32*2^(4*L) := by rw [pow_add]; ring
      have : 4*12^L+4*Mo+16 ≤ 2^(14*L+5) := by
        generalize 2^(4*L) = T at *
        generalize 2^(2*L) = U at *
        generalize 2^(14*L+5) = V at *
        generalize 2^(4*L+5) = X at *
        omega
      have h5 : ((4*12^L+4*Mo+16 : ℕ) : ℤ) ≤ ((2^(14*L+5) : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h5
      exact h5.trans (by exact_mod_cast hW)
  · show fr+(Nat.log 2 (12^L+1)+2) ≤ top
    have hlt : Nat.log 2 (12^L+1) < 4*L+2 := by
      apply Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
      have := h2q3k1bs_twelve L
      have h2 : 2^(4*L+2) = 4*2^(4*L) := by rw [pow_add]; ring
      have h3 : 1 ≤ 2^(4*L) := Nat.one_le_two_pow
      omega
    have : 4*L+4 ≤ h2Q3KReadWs L := by
      unfold h2Q3KReadWs
      nlinarith
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdGeom` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the layout

Header `[w, dst)`: three scratch tables of length `L+1` (at `w`, `ta`, `tb`), then `pa`, `pb`, `pw`
(`bl = 4L+1`). The arena `dst = w+16(S+8)²` (`S = 2L`), then `rc`, `mp`, `dig`, `fr`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

def h2q3k1sTa (w L : ℕ) : ℕ := w+(L+1)
def h2q3k1sTb (w L : ℕ) : ℕ := h2q3k1sTa w L+(L+1)
def h2q3k1sPa (w L : ℕ) : ℕ := h2q3k1sTb w L+(L+1)
def h2q3k1sPb (w L : ℕ) : ℕ := h2q3k1sPa w L+L
def h2q3k1sPw (w L : ℕ) : ℕ := h2q3k1sPb w L+L
def h2q3k1sDst (w L : ℕ) : ℕ := h2q3k1bArena w (2*L)
def h2q3k1sRc (w L cap : ℕ) : ℕ := h2q3k1sDst w L+cap
def h2q3k1sMp (w L cap : ℕ) : ℕ := h2q3k1sRc w L cap+7*12^L
def h2q3k1sDig (w L cap : ℕ) : ℕ := h2q3k1sMp w L cap+12^L
def h2q3k1sFr (w L cap : ℕ) : ℕ := h2q3k1sDig w L cap+(L+L)*12^L

theorem h2q3k1sDst_eq (w L : ℕ) : h2q3k1sDst w L = w+16*((2*L+8)*(2*L+8)) := by
  simp only [h2q3k1sDst, h2q3k1bArena]; ring

theorem h2q3k1s_hdr (w L : ℕ) : h2q3k1sPw w L+(4*L+1) ≤ h2q3k1sDst w L := by
  simp only [h2q3k1sPw, h2q3k1sPb, h2q3k1sPa, h2q3k1sTb, h2q3k1sTa, h2q3k1sDst_eq]
  nlinarith

theorem h2q3k1s_fr (w L cap : ℕ) (hc : 12^L ≤ cap) :
    h2q3k1sFr w L cap+h2Q3KReadWs L ≤ w+(64*(cap+1)*(2*L+8)^2+4096*(2*L+8)^2) := by
  simp only [h2q3k1sFr, h2q3k1sDig, h2q3k1sMp, h2q3k1sRc, h2q3k1sDst_eq, h2Q3KReadWs]
  have hQ : 64 ≤ (2*L+8)*(2*L+8) := by nlinarith
  have hQ2 : (2*L+8)^2 = (2*L+8)*(2*L+8) := by ring
  rw [hQ2]
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (2*L+8)*(2*L+8) := ⟨_, rfl⟩
  rw [← hQd] at hQ ⊢
  have h2L : 2*L ≤ Q := by nlinarith
  have hLL : 1024*(L+1)^2+1024 ≤ 1024*Q := by nlinarith
  have h1 : (L+L)*12^L ≤ Q*cap := by nlinarith
  have h2 : 7*12^L+12^L ≤ 8*cap := by omega
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdAd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the adapter body

Locals `0 r₀, 1 oc, 2 side, 3 w`. Registers: `4 S`, `5 cap`, `6 L`, `7 ctx`, `9 ra`, `10 rb`,
`11 ta`, `12 tb`, `13 pa`, `14 pb`, `15 pw`, `16 bl`, `17 bits`, `18 dst`, `19 n`, `20 (call result)`,
`21 cnt = 12^L`, `22 ra^L`, `23 rb^L`, `24 rc`, `25 mp`, `26 dig`, `27 fr`. The library at `b`: entry
`b`, `powTable` at `b+2`, adapter `b+21`, halving procedure `b+22`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1sAdPre (b : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 1), .ld 4 (v 4 +' k 2), .ld 4 (v 4), .ld 5 (v 0 +' k 6),
   .call (b+22) [v 4] 6, .ld 7 (v 1),
   .set 9 (k 4 -' v 2), .set 10 (k 3 +' v 2),
   .set 11 (v 3 +' (v 6 +' k 1)), .set 12 (v 11 +' (v 6 +' k 1)), .set 13 (v 12 +' (v 6 +' k 1)),
   .set 14 (v 13 +' v 6), .set 15 (v 14 +' v 6),
   .set 16 ((k 4 *' v 6) +' k 1), .set 17 (k 4 *' v 6),
   .set 18 (v 3 +' (k 16 *' ((v 4 +' k 8) *' (v 4 +' k 8)))),
   .set 19 (v 6 +' v 6),
   .call (b+2) [v 3, v 6 +' k 1, k 12] 20,
   .call (b+2) [v 11, v 6 +' k 1, v 9] 20,
   .call (b+2) [v 12, v 6 +' k 1, v 10] 20]

def h2q3k1sAdTail : List Sm :=
  [.ld 21 (v 3 +' v 6), .ld 22 (v 11 +' v 6), .ld 23 (v 12 +' v 6),
   .set 24 (v 18 +' v 5), .set 25 (v 24 +' (k 7 *' v 21)), .set 26 (v 25 +' v 21),
   .set 27 (v 26 +' (v 19 *' v 21))]

def h2q3k1sAdSm (b : ℕ) : List Sm := h2q3k1sAdPre b ++ h2q3k1sAdTail

theorem smRun_append' (E : SmEnv) (l₁ l₂ : List Sm) (s : SlSt) :
    smRun E (l₁ ++ l₂) s = smRun E l₂ (smRun E l₁ s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

/-- The 21 arguments of the legacy entry (`run` is read from memory: it may be negative). -/
def h2q3k1sAdArgs : List Expr :=
  [v 6, v 22, v 23, v 13, v 14, v 9, v 10, v 27, v 15, v 17, v 26, v 18, v 5, v 21, v 24, v 25,
   v 19, v 2, M (v 1 +' k 1), v 7, v 16]

def h2q3k1sAd (b : ℕ) : Stmt := smStmt (h2q3k1sAdSm b) ;; .call b h2q3k1sAdArgs 0

def h2q3k1sE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+22 then vals.getD 0 0 / 2 else vals.getD 0 0
  Mf p vals μ := if p = b+22 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z
  Rf p vals r := if p = b+22 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0)
  Tc p vals := if p = b+22 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0)

theorem h2q3k1sE_O (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1sE b).O p vals μ = if p = b+22 then vals.getD 0 0 / 2 else vals.getD 0 0 := rfl

theorem h2q3k1sE_Mf (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1sE b).Mf p vals μ = if p = b+22 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z := rfl

theorem h2q3k1sE_Rf (b : ℕ) (p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1sE b).Rf p vals r = if p = b+22 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) :=
  rfl

/-- The registers after the prefix. -/
theorem h2q3k1sAd_regsP (b L cap w r0 rw dsc side ctx : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (oc : ℕ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) :
    let s := smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = oc ∧ s.ρ 2 = side ∧ s.ρ 3 = w ∧ s.ρ 4 = 2*L ∧ s.ρ 5 = cap ∧
    s.ρ 6 = L ∧ s.ρ 7 = ctx ∧ s.ρ 9 = 4-side ∧ s.ρ 10 = 3+side ∧
    s.ρ 11 = h2q3k1sTa w L ∧ s.ρ 12 = h2q3k1sTb w L ∧ s.ρ 13 = h2q3k1sPa w L ∧
    s.ρ 14 = h2q3k1sPb w L ∧ s.ρ 15 = h2q3k1sPw w L ∧ s.ρ 16 = 4*L+1 ∧
    s.ρ 17 = 4*L ∧ s.ρ 18 = h2q3k1sDst w L ∧ s.ρ 19 = L+L := by
  intro s
  have ht : (2*(L:ℤ)).toNat = 2*L := by omega
  simp [s, h2q3k1sAdPre, h2q3k1sAdPre, h2q3k1sAdTail, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1sE_O,
    h2q3k1sE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1sTa, h2q3k1sTb, h2q3k1sPa, h2q3k1sPb, h2q3k1sPw,
    h2q3k1sDst, h2q3k1bArena, ht]
  and_intros <;> first | omega | ring

theorem h2q3k1sAd_mem (b L cap w r0 rw dsc side ctx : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (oc : ℕ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) :
    (smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r)).μ = fun z =>
      if h2q3k1sTb w L ≤ z ∧ z < h2q3k1sTb w L+(L+1) then (((3+side)^(z-h2q3k1sTb w L) : ℕ) : ℤ)
      else if h2q3k1sTa w L ≤ z ∧ z < h2q3k1sTa w L+(L+1) then
        (((4-side)^(z-h2q3k1sTa w L) : ℕ) : ℤ)
      else if w ≤ z ∧ z < w+(L+1) then ((12^(z-w) : ℕ) : ℤ) else μ z := by
  have ht : (2*(L:ℤ)).toNat = 2*L := by omega
  funext z
  simp [h2q3k1sAdPre, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1sE_O,
    h2q3k1sE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1sTa, h2q3k1sTb, ht]

/-- The registers after the whole prefix. -/
theorem h2q3k1sAd_regs (b L cap w r0 rw dsc side ctx : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (oc : ℕ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) (hside : side ≤ 1) :
    let s := smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = oc ∧ s.ρ 2 = side ∧ s.ρ 3 = w ∧ s.ρ 4 = 2*L ∧ s.ρ 5 = cap ∧
    s.ρ 6 = L ∧ s.ρ 7 = ctx ∧ s.ρ 9 = 4-side ∧ s.ρ 10 = 3+side ∧
    s.ρ 11 = h2q3k1sTa w L ∧ s.ρ 12 = h2q3k1sTb w L ∧ s.ρ 13 = h2q3k1sPa w L ∧
    s.ρ 14 = h2q3k1sPb w L ∧ s.ρ 15 = h2q3k1sPw w L ∧ s.ρ 16 = 4*L+1 ∧
    s.ρ 17 = 4*L ∧ s.ρ 18 = h2q3k1sDst w L ∧ s.ρ 19 = L+L ∧
    s.ρ 21 = 12^L ∧ s.ρ 22 = (4-side)^L ∧ s.ρ 23 = (3+side)^L ∧
    s.ρ 24 = h2q3k1sRc w L cap ∧ s.ρ 25 = h2q3k1sMp w L cap ∧ s.ρ 26 = h2q3k1sDig w L cap ∧
    s.ρ 27 = h2q3k1sFr w L cap := by
  intro s
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
    h2q3k1sAd_regsP b L cap w r0 rw dsc side ctx μ r oc hm1 hm2 hm3 hm4 hm5
  have hμ := h2q3k1sAd_mem b L cap w r0 rw dsc side ctx μ r oc hm1 hm2 hm3 hm4 hm5
  have hs : s = smRun (h2q3k1sE b) h2q3k1sAdTail
      (smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r)) := by
    simp only [s, h2q3k1sAdSm, smRun_append']
  rw [hs]
  generalize smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r) = s0 at *
  simp (config := {maxSteps := 1000000}) [h2q3k1sAdTail, smRun, Sm.step, slEv, Function.update_apply, a0, a1, a2, a3, a4, a5, a6, a7, a9,
    a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, hμ, h2q3k1sTa, h2q3k1sTb, h2q3k1sRc,
    h2q3k1sMp, h2q3k1sDig, h2q3k1sFr]
  have n1 : ¬ (w + (L + 1) + (L + 1) ≤ w + L ∧ w + L < w + (L + 1) + (L + 1) + (L + 1)) := by omega
  have n2 : ¬ (w + (L + 1) + (L + 1) ≤ w + (L + 1) + L ∧ w + (L + 1) + L < w + (L + 1) + (L + 1) + (L + 1)) := by omega
  have y2 : (w + (L + 1) ≤ w + (L + 1) + L ∧ w + (L + 1) + L < w + (L + 1) + (L + 1)) := by omega
  simp only [n1, n2, y2, if_false, if_true, and_self, Nat.add_sub_cancel_left, ← Nat.cast_pow, Int.toNat_natCast]
  have h12 : ((12 : ℤ)^L).toNat = 12^L := by
    have : ((12 : ℤ)^L) = ((12^L : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  have h3 : (((3 : ℤ) + (side : ℤ))^L).toNat = (3+side)^L := by
    have : (((3 : ℤ) + (side : ℤ))^L) = (((3+side)^L : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  simp only [h12, h3, and_self, true_and]

/-- The live set after the prefix. -/
theorem h2q3k1sAd_live (b L cap w r0 rw dsc side ctx : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (oc : ℕ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) :
    (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).r =
      ((r ∪ m3cells w (L+1)) ∪ m3cells (h2q3k1sTa w L) (L+1)) ∪ m3cells (h2q3k1sTb w L) (L+1) := by
  have ht : (2*(L:ℤ)).toNat = 2*L := by omega
  simp [h2q3k1sAdSm, h2q3k1sAdPre, h2q3k1sAdTail, smRun, Sm.step, slEv, m3init,
    Function.update_apply, h2q3k1sE_O, h2q3k1sE_Rf, h2q3k1sE_Mf, hm1, hm2, hm3, hm4, hm5,
    h2q3k1sTa, h2q3k1sTb, ht]

/-- The memory after the whole prefix: only the three tables change. -/
theorem h2q3k1sAd_memAll (b L cap w r0 rw dsc side ctx : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (oc : ℕ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) :
    ∀ z, (z < w ∨ h2q3k1sPa w L ≤ z) →
      (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).μ z = μ z := by
  intro z hz
  have hμ := h2q3k1sAd_mem b L cap w r0 rw dsc side ctx μ r oc hm1 hm2 hm3 hm4 hm5
  have : (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).μ =
      (smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r)).μ := by
    simp only [h2q3k1sAdSm, smRun_append']
    generalize smRun (h2q3k1sE b) (h2q3k1sAdPre b) (m3init [r0, oc, side, w] μ r) = s0
    simp [h2q3k1sAdTail, smRun, Sm.step]
  rw [this, hμ]
  simp only [h2q3k1sTa, h2q3k1sTb, h2q3k1sPa] at hz ⊢
  split_ifs <;> first | rfl | omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdAdOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the adapter prefix is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1sAd_ok {lim : Limits} {P : Program} {d b B L cap w r0 rw dsc side ctx oc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) (hside : side ≤ 1) (hctx0 : 0 ≤ μ oc)
    (hB : (B : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (l5 : (oc : ℤ) ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : oc < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B)
    (hfr : h2q3k1sFr w L cap ≤ lim.space) (hsB : lim.space ≤ B) (hBL : 4*L+8 ≤ B)
    (hPm : P[b+2]? = some powTableBody) (hPh : P[b+22]? = some h2q3k1lHalf)
    (hp12 : ∀ j ≤ L+1, ((12 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hpA : ∀ j ≤ L+1, (((4-side) ^ j : ℕ) : ℤ) ≤ lim.word)
    (hpB : ∀ j ≤ L+1, (((3+side) ^ j : ℕ) : ℤ) ≤ lim.word)
    (hSw : ((2*L : ℕ) : ℤ) ≤ lim.word) (hcnt : cap ≤ lim.space)
    (hcn : 12^L ≤ cap) :
    smOk (h2q3k1sE b) lim P d B (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r) := by
  have ht : (2*(L:ℤ)).toNat = 2*L := by omega
  simp [h2q3k1sAdSm, h2q3k1sAdPre, h2q3k1sAdTail, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init,
    Function.update_apply, h2q3k1sE_O, h2q3k1sE_Mf, h2q3k1sE_Rf, hm1, hm2, hm3, hm4, hm5, ht,
    h2q3k1sTa, h2q3k1sTb]
  have n1 : ¬ (w + (L + 1) + (L + 1) ≤ w + L ∧ w + L < w + (L + 1) + (L + 1) + (L + 1)) := by omega
  have n2 : ¬ (w + (L + 1) + (L + 1) ≤ w + (L + 1) + L ∧
      w + (L + 1) + L < w + (L + 1) + (L + 1) + (L + 1)) := by omega
  have y2 : (w + (L + 1) ≤ w + (L + 1) + L ∧ w + (L + 1) + L < w + (L + 1) + (L + 1)) := by omega
  have hfr' : w + 16*((2*L+8)*(2*L+8)) + cap + 7*12^L + 12^L + (L+L)*12^L ≤ B := by
    have := hfr
    simp only [h2q3k1sFr, h2q3k1sDig, h2q3k1sMp, h2q3k1sRc, h2q3k1sDst_eq] at this
    omega
  have h12 : ((12 : ℤ)^L).toNat = 12^L := by
    have : ((12 : ℤ)^L) = ((12^L : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  simp only [n1, n2, y2, ite_false, ite_true, and_self, Nat.add_sub_cancel_left, ← Nat.cast_pow,
    Int.toNat_natCast, h12]
  have hQ : 9*L+16 ≤ (2*L+8)*(2*L+8) := by nlinarith
  have hfrS : w + 16*((2*L+8)*(2*L+8)) + cap + 7*12^L + 12^L + (L+L)*12^L ≤ lim.space := by
    have := hfr
    simp only [h2q3k1sFr, h2q3k1sDig, h2q3k1sMp, h2q3k1sRc, h2q3k1sDst_eq] at this
    omega
  generalize (2*L+8)*(2*L+8) = Q at *
  generalize (L+L)*12^L = K at *
  and_intros
  all_goals try omega
  all_goals try assumption
  all_goals try positivity
  all_goals try (simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega)
  all_goals try (right; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega)
  all_goals try (left; right; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega)
  all_goals try (left; left; right; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega)
  · intro r0' hr
    refine (h2q3k1l_half_imeets (E := h2q3k1sE b) (B := B) hB hPh L (by omega) μ r0' hSw).mono ?_ ?_
    · simp [h2q3k1sE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨h1, h2, hr.trans h3⟩
  · intro r0' hr
    refine (h2q3k1l_pow_call (s := r) hPm hw (by push_cast; omega) hp12 hr).mono ?_ ?_
    · simp [h2q3k1sE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc
    refine (h2q3k1l_pow_call (s := r ∪ m3cells w (L+1)) hPm hw (by push_cast; omega) hpA
      (Set.union_subset hr hc)).mono ?_ ?_
    · simp [h2q3k1sE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc hc2
    refine (h2q3k1l_pow_call (s := r ∪ m3cells w (L+1) ∪ m3cells (w+(L+1)) (L+1)) hPm hw
      (by push_cast; omega) hpB (Set.union_subset (Set.union_subset hr hc) hc2)).mono ?_ ?_
    · simp [h2q3k1sE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  all_goals first | skip

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdAdRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the adapter as an `IMeets`

The prefix is `smIEnds`, then the call of the legacy entry (the argument `run` is a load).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1sAd_args_cost : (h2q3k1sAdArgs.map Expr.cost).sum ≤ 400 := by
  simp [h2q3k1sAdArgs, Expr.cost]

theorem h2q3k1s_ad_imeets {lim : Limits} {P : Program} {d b B r0 oc side w : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {T1 : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {vals : List ℤ}
    (hP : P[b+21]? = some (h2q3k1sAd b))
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hpre : smOk (h2q3k1sE b) lim P d B (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r))
    (hargs : ∀ r', (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).r ⊆ r' →
      ∀ e ∈ h2q3k1sAdArgs, ESR lim (smRun (h2q3k1sE b) (h2q3k1sAdSm b)
        (m3init [r0, oc, side, w] μ r)).σ r' e
        (e.val (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).σ))
    (hvals : h2q3k1sAdArgs.map (·.val (smRun (h2q3k1sE b) (h2q3k1sAdSm b)
        (m3init [r0, oc, side, w] μ r)).σ) = vals)
    (hC : ∀ r', (smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)).r ⊆ r' →
      IMeets lim P b (d+1) vals (smRun (h2q3k1sE b) (h2q3k1sAdSm b)
        (m3init [r0, oc, side, w] μ r)).μ r' T1 R) :
    IMeets lim P (b+21) d [(r0 : ℤ), (oc : ℤ), (side : ℤ), (w : ℤ)] μ r
      (smCost (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r)+410+T1) R := by
  set s := smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r) with hs
  refine IMeets.of_body hP ?_
  unfold h2q3k1sAd
  have hpre' := smIEnds (h2q3k1sE b) (lim := lim) (P := P) (d := d) hB (h2q3k1sAdSm b)
    (m3init [r0, oc, side, w] μ r) r (Set.Subset.refl _) hpre
  have e0 : (m3init [r0, oc, side, w] μ r).σ =
      ⟨frame ([(r0 : ℤ), (oc : ℤ), (side : ℤ), (w : ℤ)]), μ⟩ := by
    rw [m3init_σ]; rfl
  rw [e0] at hpre'
  refine IEnds.seq _ hpre' ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  have h400 := h2q3k1sAd_args_cost
  refine IEnds.call (args := h2q3k1sAdArgs) (vals := vals) (T' := T1) (R := R)
    (hC r' hr') (fun e he => (hargs r' hr' e he).1) hvals
    (fun e he => (hargs r' hr' e he).2.2) hd ?_ ?_
  · omega
  · intro ret μ' r'' h
    simpa using h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the library

23 procedures at base `b`: `b` entry (powered), `b+1` powers, `b+2` `powTable`, `b+3` prepared,
`b+4` descriptors, `b+5` operand record, `b+6` raw, `b+7` rows, `b+8` inner, `b+9` row,
`b+10` decode, `b+11` digit, `b+12` divmod, `b+13` mod, `b+14` quot, `b+15` seed (mapped),
`b+16` map, `b+17` pack, `b+18` scatter, `b+19` fill, `b+20` reader job, `b+21` adapter,
`b+22` halving procedure.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1sProg (b pOper : ℕ) : SdProg :=
  ⟨b, b+1, b+2, b+3, b+4, b+5, b+6, b+7, b+8, b+9, b+10, b+11, b+12, b+13, b+14, b+15, b+16,
    b+17, b+18, b+19, b+20, pOper⟩

def h2q3k1sLib (b pOper : ℕ) : Program :=
  [selectorHighDictionarySeedPoweredBody (b+1) (b+3),
   selectorHighDictionaryRawPowersBody (b+2),
   powTableBody,
   selectorHighDictionarySeedPreparedRecordsBody (b+4) (b+6),
   selectorHighDictionaryRawDescriptorsBody (b+5),
   selectorHighOperandRecordBody,
   selectorHighDictionarySeedRawBody (b+7) (b+15),
   selectorHighDictionaryRawRowsBody (b+8),
   selectorHighDictionaryRawRowsInnerBody (b+9),
   selectorHighDictionaryRawRowBody (b+10),
   selectorHighOwnerCatalogDecodeBody (b+11),
   selectorHighOwnerCatalogDigitBody (b+12),
   selectorNatDivmodBody (b+13) (b+14),
   emodBody,
   exactQuotientBody,
   selectorHighDictionarySeedMappedBody (b+16) (b+18),
   selectorHighDictionarySeedMapBody (b+17),
   selectorHighZetaPackDigitsBody,
   selectorHighDictionarySeedScatterBody (b+19) (b+20),
   fillBody,
   walshWeightedReadJobBody pOper,
   h2q3k1sAd b,
   h2q3k1lHalf]

theorem h2q3k1sLib_length (b pOper : ℕ) : (h2q3k1sLib b pOper).length = 23 := rfl

theorem h2q3k1sLib_inst {P : Program} {b pOper : ℕ} (hI : Installed P b (h2q3k1sLib b pOper)) :
    SdInst P (h2q3k1sProg b pOper) ∧ P[b+21]? = some (h2q3k1sAd b) ∧
      P[b+22]? = some h2q3k1lHalf := by
  have h := fun i (hi : i < 23) => hI i (by rw [h2q3k1sLib_length]; exact hi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    h 21 (by norm_num), h 22 (by norm_num)⟩
  all_goals first
    | exact h 0 (by norm_num) | exact h 1 (by norm_num) | exact h 2 (by norm_num)
    | exact h 3 (by norm_num) | exact h 4 (by norm_num) | exact h 5 (by norm_num)
    | exact h 6 (by norm_num) | exact h 7 (by norm_num) | exact h 8 (by norm_num)
    | exact h 9 (by norm_num) | exact h 10 (by norm_num) | exact h 11 (by norm_num)
    | exact h 12 (by norm_num) | exact h 13 (by norm_num) | exact h 14 (by norm_num)
    | exact h 15 (by norm_num) | exact h 16 (by norm_num) | exact h 17 (by norm_num)
    | exact h 18 (by norm_num) | exact h 19 (by norm_num) | exact h 20 (by norm_num)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdAdSd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the adapter on a generic layout

`h2q3k1s_ad_seed`: the adapter at `b+21` from the spine `h2q3k1bs_stW`; everything is over an
abstract site family, the specialization is in `SdSpec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2QT

noncomputable section

/-- The time of the spine call. -/
def h2q3k1sSpineT (right : Bool) (L cap fuel : ℕ) : ℕ :=
  selectorHighDictionaryRawPowersTime L (4*L+1) +
    (selectorHighDictionaryRawDescriptorsTime (12^L) +
      (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix (!right)^L)
          (selectorHighDictionaryRawRadix (!!right)^L)
          (selectorHighDictionaryRawRowTime L (12^L) (4*L)) +
        (selectorHighDictionarySeedMapTime (L+L) (12^L) +
          (fillTime cap+12^L*(fuel+100)+40) + 20) + 40) + 40) + 40

theorem h2q3k1sAd_cost (b L cap w r0 rw dsc side ctx oc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*L) (hm4 : μ (r0+6) = cap)
    (hm5 : μ oc = ctx) :
    smCost (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ r) ≤
      3*powTableTime (L+1)+60*L+1000 := by
  have ht : (2*(L:ℤ)).toNat = 2*L := by omega
  have h12 : ((12 : ℤ)^L).toNat = 12^L := by
    have : ((12 : ℤ)^L) = ((12^L : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  simp [h2q3k1sAdSm, h2q3k1sAdPre, h2q3k1sAdTail, smCost, Sm.cost, smRun, Sm.step, slEv, m3init,
    Function.update_apply, h2q3k1sE_O, h2q3k1sE_Mf, hm1, hm2, hm3, hm4, hm5, ht, Expr.cost,
    h2q3k1sTa, h2q3k1sTb]
  simp only [h2q3k1sE]
  simp
  omega

open Classical in
theorem h2q3k1s_ad_seed {lim : Limits} {P : Program} {d b pOper L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cp : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cp group)]
    (right : Bool) (operand : WalshOperandWords L → ℤ)
    {μ μ₀ : ℕ → ℤ} {live live₀ : Set ℤ} {r0 rw dsc oc ctx w fuel tb top : ℕ} {run : ℤ}
    (hI : Installed P b (h2q3k1sLib b pOper)) (hStd : Std lim) (hd : d+19 ≤ lim.depth)
    (hW : (2 : ℤ)^(14*L+5) ≤ lim.word)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = 2*(L : ℤ))
    (hm4 : μ (r0+6) = ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ))
    (hm5 : μ oc = ctx) (hrun : μ (oc+1) = run) (hrunB : |run| ≤ lim.word)
    (l1 : (r0 : ℤ)+1 ∈ live) (l2 : (rw : ℤ)+2 ∈ live) (l3 : (dsc : ℤ) ∈ live)
    (l4 : (r0 : ℤ)+6 ∈ live) (l5 : (oc : ℤ) ∈ live) (l6 : (oc : ℤ)+1 ∈ live)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : oc+1 < lim.space)
    (hctxW : (ctx : ℤ) ≤ lim.word)
    (hOK : H2Q3KOperOK lim P pOper L right run ctx tb fuel operand μ₀ live₀)
    (hmem0 : ∀ z < tb, μ z = μ₀ z) (hlive : live₀ ⊆ live)
    (htb : tb ≤ w) (hocw : oc+1 < w)
    (hfr : h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code)+h2Q3KReadWs L ≤ top)
    (htop : top ≤ lim.space)
    (hcnt : 12^L ≤ ∑ code, alignedMaskBlockSize sites cp code)
    (hFit : ∀ i : Fin (12^L), |h2q3k1bRaw right operand (selectorHighDictionaryRawOrder L (!right) i)|
      ≤ lim.word) :
    IMeets lim P (b+21) d [(r0 : ℤ), (oc : ℤ), (((if right then 1 else 0 : ℕ)) : ℤ), (w : ℤ)] μ live
      (3*powTableTime (L+1)+60*L+1000+410+
        h2q3k1sSpineT right L (∑ code, alignedMaskBlockSize sites cp code) fuel)
      (fun _ μ' r' => (∀ y, (y < w ∨ top ≤ y) → μ' y = μ y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1sDst w L)
          ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ) ∧
        ∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), μ' (h2q3k1sDst w L+j.val) =
          selectorHighDictionaryStageValue sites cp (selectorHighDictionaryHalfNormal L (!right))
            (h2q3k1bRaw right operand) 0
            ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j)) := by
  obtain ⟨hSd, hP21, hPh⟩ := h2q3k1sLib_inst hI
  have hPm : P[b+2]? = some powTableBody := hSd.pPow
  have hword : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have h100 := hStd.const_le
  obtain ⟨side, hsd⟩ : ∃ side : ℕ, side = (if right then 1 else 0 : ℕ) := ⟨_, rfl⟩
  rw [← hsd]
  have hside1 : side ≤ 1 := by rw [hsd]; split_ifs <;> omega
  have hra : selectorHighDictionaryRawRadix (!right) = 4-side := by
    subst hsd; cases right <;> rfl
  have hrb : selectorHighDictionaryRawRadix (!!right) = 3+side := by
    subst hsd; cases right <;> rfl
  have hloc : walshLocatorBitWord right = (side : ℤ) := by
    subst hsd; cases right <;> rfl
  obtain ⟨cap, hcapd⟩ : ∃ cap, cap = ∑ code, alignedMaskBlockSize sites cp code := ⟨_, rfl⟩
  have hDstB : 16*((2*L+8)*(2*L+8)) ≤ h2q3k1sDst w L := by
    rw [h2q3k1sDst_eq]; omega
  have hQ : 9*L+16 ≤ (2*L+8)*(2*L+8) := by nlinarith
  have hFrS : h2q3k1sFr w L cap + h2Q3KReadWs L ≤ lim.space := by
    rw [hcapd]; omega
  have hFrDst : h2q3k1sDst w L + cap ≤ h2q3k1sFr w L cap := by
    simp only [h2q3k1sFr, h2q3k1sDig, h2q3k1sMp, h2q3k1sRc]; omega
  obtain ⟨B0, hB0def⟩ : ∃ B0 : ℕ, B0 = lim.word.toNat := ⟨_, rfl⟩
  have hB0 : (B0 : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ B0 := by omega
  have pw2 : ∀ j ≤ L+1, ∀ ρ : ℕ, ρ ≤ 12 → ((ρ ^ j : ℕ) : ℤ) ≤ lim.word := by
    intro j hj ρ hρ
    have h1 : ρ^j ≤ 2^(4*j) := by
      calc ρ^j ≤ 12^j := Nat.pow_le_pow_left hρ j
        _ ≤ 2^(4*j) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j
    exact (by exact_mod_cast h1 : ((ρ^j : ℕ) : ℤ) ≤ ((2^(4*j) : ℕ) : ℤ)).trans
      (h2q3k1bs_p2 hW (by omega))
  have hSw : ((2*L : ℕ) : ℤ) ≤ lim.word := by
    have h1 : 2*L ≤ 2^(14*L+5) := by
      have := Nat.lt_two_pow_self (n := 14*L+5)
      omega
    exact (by exact_mod_cast h1 : ((2*L : ℕ) : ℤ) ≤ ((2^(14*L+5) : ℕ) : ℤ)).trans
      (h2q3k1bs_p2 hW le_rfl)
  have hpre := h2q3k1sAd_ok (lim := lim) (P := P) (d := d) (b := b) (B := B0) (L := L) (cap := cap)
    (w := w) (r0 := r0) (rw := rw) (dsc := dsc) (side := side) (ctx := ctx) (oc := oc) (μ := μ)
    (r := live) hm1 hm2 (by simpa using hm3) (by rw [hcapd]; exact hm4) hm5 hside1
    (by rw [hm5]; positivity) hB0 hword (by omega) l1 l2 l3 l4 l5 s1 s2 s3 s4 (by omega)
    (by omega) (by omega) (by omega) hsB (by omega) hPm hPh
    (fun j hj => pw2 j hj 12 le_rfl) (fun j hj => pw2 j hj _ (by omega))
    (fun j hj => pw2 j hj _ (by omega)) hSw (by omega) (by rw [hcapd]; exact hcnt)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a21, a22, a23, a24, a25, a26, a27⟩ := h2q3k1sAd_regs b L cap w r0 rw dsc side ctx μ live oc hm1
    hm2 (by simpa using hm3) (by rw [hcapd]; exact hm4) hm5 hside1
  have hmemA := h2q3k1sAd_memAll b L cap w r0 rw dsc side ctx μ live oc hm1 hm2
    (by simpa using hm3) (by rw [hcapd]; exact hm4) hm5
  have hlv := h2q3k1sAd_live b L cap w r0 rw dsc side ctx μ live oc hm1 hm2
    (by simpa using hm3) (by rw [hcapd]; exact hm4) hm5
  set s := smRun (h2q3k1sE b) (h2q3k1sAdSm b) (m3init [r0, oc, side, w] μ live) with hs
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  have hsr : live ⊆ s.r := by
    rw [hlv]; intro z hz; exact Or.inl (Or.inl (Or.inl hz))
  have hμrun : s.μ (oc+1) = run := by rw [hmemA _ (Or.inl (by omega)), hrun]
  have hMv : (M (v 1 +' k 1)).val s.σ = run := by
    simp only [Expr.val, Op.eval, hσ, a1]
    have : ((oc : ℤ) + ((1 : ℕ) : ℤ)).toNat = oc + 1 := by omega
    rw [this]
    exact hμrun
  have hargs : ∀ r', s.r ⊆ r' → ∀ e ∈ h2q3k1sAdArgs, ESR lim s.σ r' e (e.val s.σ) := by
    intro r' hr' e he
    by_cases hM : e = M (v 1 +' k 1)
    · subst hM
      have hv1 : ESR lim s.σ r' (v 1 +' k 1) ((oc+1 : ℕ) : ℤ) := by
        have := slEsr (lim := lim) (σ := s.σ) (r := r') (ρ := s.ρ) (B := B0) hσ hB0
          (v 1 +' k 1) (by simp [slRok, slEv, a1]; omega)
        simpa [slEv, a1] using this
      obtain ⟨h1, h2, h3⟩ := ESR.load (w := run) hv1 (by omega) hμrun (hr' (hsr l6))
      exact ⟨h1, by rw [hMv], h3⟩
    · simp only [h2q3k1sAdArgs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl
      all_goals first | exact absurd rfl hM | exact ESR.var rfl
  have hvals : h2q3k1sAdArgs.map (·.val s.σ) =
      [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), (h2q3k1sPa w L : ℕ),
        (h2q3k1sPb w L : ℕ), (selectorHighDictionaryRawRadix (!right) : ℤ),
        (selectorHighDictionaryRawRadix (!!right) : ℤ), (h2q3k1sFr w L cap : ℕ),
        (h2q3k1sPw w L : ℕ), ((4*L : ℕ) : ℤ), (h2q3k1sDig w L cap : ℕ), (h2q3k1sDst w L : ℕ),
        (cap : ℤ), ((12^L : ℕ) : ℤ), (h2q3k1sRc w L cap : ℕ), (h2q3k1sMp w L cap : ℕ),
        ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, (ctx : ℤ), ((4*L+1 : ℕ) : ℤ)] := by
    rw [hra, hrb, hloc]
    simp only [h2q3k1sAdArgs, List.map_cons, List.map_nil, Expr.val, Op.eval, hσ, a0, a1, a2, a3, a4, a5,
      a6, a7, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a21, a22, a23, a24, a25, a26,
      a27, h2q3k1sTa, h2q3k1sTb]
    have hMv' := hMv
    simp only [Expr.val, Op.eval, hσ, a1] at hMv'
    rw [hMv']
  subst hcapd
  have hC : ∀ r', s.r ⊆ r' → IMeets lim P b (d+1)
      [(L : ℤ), ((selectorHighDictionaryRawRadix (!right)^L : ℕ) : ℤ),
        ((selectorHighDictionaryRawRadix (!!right)^L : ℕ) : ℤ), (h2q3k1sPa w L : ℕ),
        (h2q3k1sPb w L : ℕ), (selectorHighDictionaryRawRadix (!right) : ℤ),
        (selectorHighDictionaryRawRadix (!!right) : ℤ),
        (h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code) : ℕ),
        (h2q3k1sPw w L : ℕ), ((4*L : ℕ) : ℤ),
        (h2q3k1sDig w L (∑ code, alignedMaskBlockSize sites cp code) : ℕ), (h2q3k1sDst w L : ℕ),
        ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ), ((12^L : ℕ) : ℤ),
        (h2q3k1sRc w L (∑ code, alignedMaskBlockSize sites cp code) : ℕ),
        (h2q3k1sMp w L (∑ code, alignedMaskBlockSize sites cp code) : ℕ),
        ((L+L : ℕ) : ℤ), walshLocatorBitWord right, run, (ctx : ℤ), ((4*L+1 : ℕ) : ℤ)]
      s.μ r' (h2q3k1sSpineT right L (∑ code, alignedMaskBlockSize sites cp code) fuel)
      (fun _ μ' r'' => (∀ y, (y < w ∨ top ≤ y) → μ' y = μ y) ∧ live ⊆ r'' ∧
        oracleLightDenseSpan r'' (h2q3k1sDst w L)
          ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ) ∧
        ∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), μ' (h2q3k1sDst w L+j.val) =
          selectorHighDictionaryStageValue sites cp (selectorHighDictionaryHalfNormal L (!right))
            (h2q3k1bRaw right operand) 0
            ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j)) := by
    intro r' hr'
    have hcw := hStd.const_le
    have hwF : w ≤ h2q3k1sPa w L := by
      simp only [h2q3k1sPa, h2q3k1sTb, h2q3k1sTa]; omega
    have hFw : h2q3k1sPa w L ≤ h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code) := by
      simp only [h2q3k1sFr, h2q3k1sDig, h2q3k1sMp, h2q3k1sRc, h2q3k1sDst_eq, h2q3k1sPa,
        h2q3k1sTb, h2q3k1sTa]; omega
    have hRa := h2q3k1bs_radix (lim := lim) hW (selectorHighDictionaryRawRadix_pos (!right))
      (selectorHighDictionaryRawRadix_le (!right))
    have hRb := h2q3k1bs_radix (lim := lim) hW (selectorHighDictionaryRawRadix_pos (!!right))
      (selectorHighDictionaryRawRadix_le (!!right))
    have hfr' : h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code) +
        h2Q3KReadWs L ≤ top := hfr
    have hem : ∀ Mo, 1 ≤ Mo → Mo ≤ 4^L+4 → Emod.Pre (h2Q3KLim lim top) Mo (12^L)
        (h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code)) :=
      fun Mo h1 h2 => h2q3k1bs_emod hStd htop hW h1 h2 hfr'
    have hp1 : ∀ ρ i : ℕ, 1 ≤ ρ → 1 ≤ ρ^i := fun ρ i h => Nat.one_le_pow _ _ h
    have hbl : ((2^(4*L+1) : ℕ) : ℤ) ≤ lim.word := h2q3k1bs_p2 hW (by omega)
    have hcap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word := by
      have : (4:ℕ)^(L+L) = 2^(4*L) := by
        rw [show 4*L = 2*(L+L) by ring, pow_mul]; norm_num
      rw [this]; exact h2q3k1bs_p2 hW (by omega)
    refine (h2q3k1bs_stW (lim := lim) (P := P) (s := h2q3k1sProg b pOper) hSd (d := d+1)
      (μ := s.μ) (μ₀ := μ₀) (r := r') (live₀ := live₀) (L := L) sites cp
      (pa := h2q3k1sPa w L) (pb := h2q3k1sPb w L) (pw := h2q3k1sPw w L) (bl := 4*L+1)
      (bits := 4*L) (rc := h2q3k1sRc w L (∑ code, alignedMaskBlockSize sites cp code))
      (mp := h2q3k1sMp w L (∑ code, alignedMaskBlockSize sites cp code))
      (dig := h2q3k1sDig w L (∑ code, alignedMaskBlockSize sites cp code))
      (dst := h2q3k1sDst w L) (fr := h2q3k1sFr w L (∑ code, alignedMaskBlockSize sites cp code))
      (top := top) (tb := tb) (fuel := fuel) (ctx := ctx) (right := right) (run := run)
      (operand := operand) hStd htop (by omega) hOK (by omega) (by simp only [h2q3k1sPb]; omega)
      (by simp only [h2q3k1sPw]; omega) (h2q3k1s_hdr w L) (le_refl _)
      (by simp only [h2q3k1sMp]; omega) (by simp only [h2q3k1sDig]; omega)
      (le_refl _) hfr' hctxW (by omega) (by omega) (by have := hSw; push_cast at this ⊢; linarith) hcap hFit
      (by omega)
      (fun i _ => hem _ (hp1 _ _ (selectorHighDictionaryRawRadix_pos _)) (hRa.2.2.2.1 i ‹_›))
      (fun i _ => hem _ (hp1 _ _ (selectorHighDictionaryRawRadix_pos _)) (hRb.2.2.2.1 i ‹_›))
      (hem _ (selectorHighDictionaryRawRadix_pos _) hRa.2.2.2.2)
      (hem _ (selectorHighDictionaryRawRadix_pos _) hRb.2.2.2.2)
      (h2q3k1bs_twelve L) (fun i hi => hRa.2.1 i hi) (fun i hi => hRb.2.1 i hi)
      hRa.2.2.1 hRb.2.2.1
      (fun z hz => by rw [hmemA z (Or.inl (by omega)), hmem0 z hz]) (hlive.trans (hsr.trans hr'))
      hrunB hRa.1 hRb.1 hbl).mono (le_of_eq rfl) ?_
    rintro ret m r'' ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, fun z hz => hsr.trans (hr'.trans h3) hz, h4, h1⟩
    intro y hy
    rcases hy with hy | hy
    · rw [h2 y (Or.inl (by omega)), hmemA y (Or.inl hy)]
    · rw [h2 y (Or.inr hy), hmemA y (Or.inr (by omega))]

  refine (h2q3k1s_ad_imeets (vals := _) (R := fun _ μ' r'' => (∀ y, (y < w ∨ top ≤ y) → μ' y = μ y) ∧
      live ⊆ r'' ∧ oracleLightDenseSpan r'' (h2q3k1sDst w L)
          ((∑ code, alignedMaskBlockSize sites cp code : ℕ) : ℤ) ∧
        ∀ j : Fin (∑ code, alignedMaskBlockSize sites cp code), μ' (h2q3k1sDst w L+j.val) =
          selectorHighDictionaryStageValue sites cp (selectorHighDictionaryHalfNormal L (!right))
            (h2q3k1bRaw right operand) 0
            ((alignedCappedBaseOffsetRank sites cp (alignedBlockOffsets _) rfl).symm j))
    hP21 hB0 (by omega) hpre hargs hvals hC).mono ?_ (fun _ _ _ h => h)
  have := h2q3k1sAd_cost b L (∑ code, alignedMaskBlockSize sites cp code) w r0 rw dsc side ctx oc
    μ live hm1 hm2 (by simpa using hm3) hm4 hm5
  omega
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdClk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the clock

The adapter and the spine fit in `200000·((count+1)·((S+1)^4+fuel))`, using `12^L ≤ count`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2QT

noncomputable section

theorem h2q3k1s_radix_prod (right : Bool) (L : ℕ) :
    selectorHighDictionaryRawRadix (!right)^L * selectorHighDictionaryRawRadix (!!right)^L =
      12^L := by
  cases right <;> simp [selectorHighDictionaryRawRadix, ← mul_pow]

theorem h2q3k1s_log (L : ℕ) : Nat.log 2 (12^L+1) ≤ 4*L+1 := by
  have h : 12^L+1 < 2^(4*L+2) := by
    have h1 := h2q3k1bs_twelve L
    obtain ⟨t, ht⟩ : ∃ t, t = 2^(4*L) := ⟨_, rfl⟩
    have h2 : 2^(4*L+2) = 4*t := by rw [ht, pow_add]; ring
    have h3 : 1 ≤ t := by rw [ht]; exact Nat.one_le_two_pow
    rw [← ht] at h1
    rw [h2]
    omega
  have := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) h
  have e : (12^L).succ = 12^L+1 := rfl
  rw [e] at this
  omega

/-- The row time is quadratic in `L`. -/
theorem h2q3k1s_rowT (L : ℕ) :
    selectorHighDictionaryRawRowTime L (12^L) (4*L) ≤ 3000*(L+1)^2 := by
  unfold selectorHighDictionaryRawRowTime selectorHighOwnerCatalogDecodeTime
    selectorHighOwnerCatalogDigitBudget exactQuotientTime
  have hl := h2q3k1s_log L
  have h1 : 2*(43*(Nat.log 2 (12^L+1)+1)+34+(29*(4*L)+8)+35)+35 ≤ 600*(L+1) := by omega
  have h2 : L*(2*(43*(Nat.log 2 (12^L+1)+1)+34+(29*(4*L)+8)+35)+35+30) ≤ L*(600*(L+1)+30) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem h2q3k1s_clock (right : Bool) (L cap fuel : ℕ) (hV : 12^L ≤ cap) :
    3*powTableTime (L+1)+60*L+1000+410+h2q3k1sSpineT right L cap fuel ≤
      200000*((cap+1)*((L+L+1)^4+fuel)) := by
  have hp := h2q3k1s_radix_prod right L
  have hV1 : 1 ≤ 12^L := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨ra, hra⟩ : ∃ ra, ra = selectorHighDictionaryRawRadix (!right)^L := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ rb, rb = selectorHighDictionaryRawRadix (!!right)^L := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, V = 12^L := ⟨_, rfl⟩
  have hrow := h2q3k1s_rowT L
  obtain ⟨R, hR⟩ : ∃ R, R = selectorHighDictionaryRawRowTime L (12^L) (4*L) := ⟨_, rfl⟩
  have hra1 : 1 ≤ ra := by rw [hra]; cases right <;> simp [selectorHighDictionaryRawRadix] <;> exact Nat.one_le_pow _ _ (by norm_num)
  have hrb1 : 1 ≤ rb := by rw [hrb]; cases right <;> simp [selectorHighDictionaryRawRadix] <;> exact Nat.one_le_pow _ _ (by norm_num)
  have hprod : ra*rb = V := by rw [hra, hrb, hVd]; exact hp
  have hraV : ra ≤ V := by nlinarith
  have hQ : 3000*(L+1)^2 ≤ 3000*(L+L+1)^4 := by
    have : (L+1)^2 ≤ (L+L+1)^4 := by
      have h1 : (L+1)^2 ≤ (L+L+1)^2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (L+L+1)^2 ≤ (L+L+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact h1.trans h2
    omega
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (L+L+1)^4 := ⟨_, rfl⟩
  rw [← hQd] at hQ ⊢
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact Nat.one_le_pow _ _ (by omega)
  have hLQ : L ≤ Q := by
    rw [hQd]; have : L+L+1 ≤ (L+L+1)^4 := Nat.le_self_pow (by norm_num) _
    omega
  unfold h2q3k1sSpineT selectorHighDictionaryRawPowersTime selectorHighDictionaryRawDescriptorsTime
    selectorHighDictionaryRawRowsTime selectorHighDictionaryRawRowsInnerTime
    selectorHighDictionarySeedMapTime Light.fillTime Light.powTableTime
  rw [← hra, ← hrb, ← hR, ← hVd]
  rw [selectorHighOperandRecordTime_eq]
  have e1 : ra*(rb*(R+65)+25+65)+25 = V*(R+65)+90*ra+25 := by
    have : ra*(rb*(R+65)+25+65) = (ra*rb)*(R+65)+90*ra := by ring
    rw [this, hprod]
  rw [e1]
  have hVR : V*R ≤ cap*(3000*Q) := Nat.mul_le_mul (by omega) (by omega)
  have hVf : V*(fuel+100) ≤ cap*(fuel+100) := Nat.mul_le_mul_right _ (by omega)
  have hVL : V*(50*(L+L)+90) ≤ cap*(100*Q+90*Q) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hV3 : V*132 ≤ cap*132 := Nat.mul_le_mul_right _ (by omega)
  have hV4 : 90*ra ≤ 90*cap := by omega
  have hV5 : V*65 ≤ cap*65 := Nat.mul_le_mul_right _ (by omega)
  have hV6 : V*(37+95) ≤ cap*132 := by omega
  nlinarith
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the specification from the record

`h2q3k1bl_seed_spec`: the seed spec for the installed library, from the adapter on a generic
layout; `h2Q3K1b_seed_done` is the sub-part.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
theorem h2q3k1bl_seed_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1bAddr) (P : Program)
    (b : ℕ) (hA : A.seed = b+21) (pOper : ℕ) (hO : A.oper = pOper)
    (hI : Installed P b (h2q3k1sLib b pOper)) :
    H2Q3K1bSeedSpec Q ps 200000 A P := by
  intro lim d x _ hp hn source plan bb hbb mem live o right operand B oc ctx fuel w run hRec hStd hd
    hSegO hSpO hfr₀ hOK hrunB hctxW hOp hBW hocw hws hW
  obtain ⟨f1, f2, f3, f4, f5, g1, g2, g3, l1, l2, l3, l4, l5, hoffle, hoffsp, hoffval, hs1, hsp4,
    hcnt, hmono, hpos⟩ := h2q3k1bl_rec_facts hRec
  have h12 := h2Q3KT_twelve_le_done hRec
  have hWord : (2 : ℤ)^(14*(mid x hp+outer x hp)+5) ≤ lim.word := by
    have := h2q3kw_pow_le_W x hp hs1 hsp4
    have e : 7*h2QSites x hp+5 = 14*(mid x hp+outer x hp)+5 := by simp only [h2QSites]; omega
    rw [e] at this
    exact (by exact_mod_cast this : (2 : ℤ)^(14*(mid x hp+outer x hp)+5) ≤ (h2Q3KW x : ℤ)).trans hW
  have hcnt' : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hcnt
  have hSL : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hv : ∀ z < oc+h2Q3KColWs o.D, mem z = mem z := fun _ _ => rfl
  have hCW : 4096*(h2QSites x hp+8)^2 ≤ h2Q3KColWs o.D := by unfold h2Q3KColWs; omega
  have hCW8 : 2 ≤ h2Q3KColWs o.D := by
    have : 1 ≤ (h2QSites x hp+8)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hctx0 : mem oc = ctx := by simpa using hSegO 0 (by simp)
  have hrun0 : mem (oc+1) = run := by simpa using hSegO 1 (by simp)
  have lc0 : (oc : ℤ) ∈ live := by simpa using hSpO 0 (by norm_num) (by norm_num)
  have lc1 : (oc : ℤ)+1 ∈ live := by simpa using hSpO 1 (by norm_num) (by norm_num)
  have hfitB : ∀ u, |operand u| ≤ lim.word := fun u =>
    (hOp u).trans (by
      have h3 : B ≤ (B+1)*16^(h2QSites x hp+1) :=
        (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact (by exact_mod_cast h3 : (B : ℤ) ≤ (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ)).trans hBW)
  have hcap : 12^(mid x hp+outer x hp) ≤ ∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code := by
    rw [hcnt']; exact h12
  have hfrL := h2q3k1s_fr w (mid x hp+outer x hp) o.D.count h12
  have hh := h2q3k1s_ad_seed (lim := lim) (P := P) (d := d) (b := b) (pOper := pOper)
    (L := mid x hp+outer x hp) (h2Q3KTSites o.D o.e) o.D.cap right (operand) (μ := mem) (μ₀ := mem)
    (live := live) (live₀ := live) (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc) (oc := oc) (ctx := ctx)
    (w := w) (fuel := fuel) (tb := oc+h2Q3KColWs o.D) (top := w+h2Q3KColWs o.D) (run := run)
    (hI := by rw [hO] at *; exact hI) hStd (by omega) hWord f1 f2 (by rw [f3]; push_cast; ring)
    f4 hctx0 hrun0 hrunB (by simpa using l1) (by simpa using l2) l3 (by simpa using l4) lc0 lc1
    (by omega) (by omega) (by omega) (by omega) (by omega) hctxW (by rw [hO] at hOK; exact hOK)
    (fun _ _ => rfl) (Set.Subset.refl _) (by omega) (by omega)
    (by rw [hcnt']; exact hfrL.trans (le_of_eq (by unfold h2Q3KColWs; simp only [h2QSites]; ring))) hws hcap
    (fun i => hfitB _)
  have e : (((if right then 1 else 0 : ℕ)) : ℤ) = if right then 1 else 0 := by cases right <;> rfl
  rw [e, ← hA] at hh
  have hT := h2q3k1s_clock right (mid x hp+outer x hp) (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) fuel hcap
  refine hh.mono ?_ ?_
  · have : h2QSites x hp+1 = (mid x hp+outer x hp)+(mid x hp+outer x hp)+1 := rfl
    rw [this, ← hcnt']
    exact hT
  · rintro ret μ' r' ⟨hf, hl, hs, hv⟩
    have e2 : h2q3k1bArena w (h2QSites x hp) = h2q3k1sDst w (mid x hp+outer x hp) := by
      unfold h2q3k1sDst h2q3k1bArena; simp only [h2QSites]; ring_nf
    refine ⟨hf, hl, ?_, fun j => ?_⟩
    · rw [e2]; exact hs
    · rw [e2]; exact hv j

/-- (K1b-a) The seed sub-part. -/
theorem h2Q3K1b_seed_done : type_of% @h2Q3K1b_seed := by
  intro Q ps
  refine ⟨200000, ⟨{ lib := fun A => (h2q3k1sLib (A.seed-21) (A.oper))
                     len := 23
                     hlen := fun A => h2q3k1sLib_length _ _
                     ent := ![21]
                     spec := ?_ }⟩⟩
  intro A P base hown hI _
  have hb : A.seed = base + 21 := by simpa using hown 0
  have hb' : A.seed - 21 = base := by omega
  rw [hb'] at hI
  exact h2q3k1bl_seed_spec Q ps A P base hb A.oper rfl hI

#print axioms h2Q3K1b_seed_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): one whole unit step of `icode`

`nik_unit_step`: the body `nikUBody` (ctx call, loads, test, `iroute` call, table entry) takes the
invariant after `j` units to the invariant after `j+1` units.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}
  {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws}

theorem nik_unit_step {c7a c1 : ℕ} {Ai : H2Q3NIAddr} (hCls : H2Q3SClassSpec C c7a Ai.toS P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hBeq : (B : ℤ) = lim.word) (hS : Std lim)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (h25 : s.ρ 25 = j)
    (hsm : smpA = o.smpT) (hpre : preA = o.pre) (hd : d+5 ≤ lim.depth) :
    IEnds lim P d (nikUBody Ai.ctx Ai.iroute) s.σ s.r
      (c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
        ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2)^3) +
       c1*((h2Q3NLam o z code ⟨j, hj⟩+5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+300)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r ⊆ r' ∧ s'.ρ 25 = j ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11, hρ12, hρ13, hρ14, hρ15, hρ16, hρ17,
    hρ18, hρ19, hρ20, hρ21, hρ22⟩ := hs.1
  have hp := nik_u_ctx (P := P) hCls hBN hN hcode hv lay (d := d+1) (by omega) hj
    (r := s.r) subset_rfl hs
  have e7 : ([v 1, v 6, v 5, v 25, v 15, v 16, v 3] : List Expr).map (fun e => (slEv s.ρ e : ℤ)) =
      [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (j : ℤ), (lay.uA : ℤ), (lay.scA : ℤ), (ws : ℤ)] := by
    simp [slEv, hρ1, hρ6, hρ5, h25, hρ15, hρ16, hρ3]
  rw [← e7] at hp
  have hargs : ∀ e ∈ [v 1, v 6, v 5, v 25, v 15, v 16, v 3], slRok s.ρ B e := by
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  unfold nikUBody
  refine (nikCallZ hBw (s := s) subset_rfl hargs (by omega)
    (c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
        ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2)^3)+20)
    (60+(c1*((h2Q3NLam o z code ⟨j, hj⟩+5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+120)) hp
    (by simp [Expr.cost]; omega) hB1 ?_).mono (by omega) (fun _ _ h => h)
  rintro ret μ' r' ⟨hSO, hrr, hctx, hBnd'⟩
  have hs1 := nik_u_post hBN hN lay hj hs hSO subset_rfl hrr
  have hctx2 := hctx
  obtain ⟨catJ, catL, hseg, hin, -⟩ := hctx
  have hM3 : (nikAfter s 26 0 μ' r').μ (lay.uA+3) = ((nikAct o z code ⟨j, hj⟩).j : ℤ) := by
    have := hseg 3 (by simp [h2Q3SCtxWords])
    show μ' (lay.uA+3) = ((nikAct o z code ⟨j, hj⟩).j : ℤ)
    simpa [h2Q3SCtxWords] using this
  have hl3 : ((lay.uA+3 : ℕ) : ℤ) ∈ (nikAfter s 26 0 μ' r').r := by
    have := hin.2.2 3 (by norm_num) (by simp [h2Q3SCtxW]; omega)
    show ((lay.uA+3 : ℕ) : ℤ) ∈ r'
    simpa using this
  have h25' : (nikAfter s 26 0 μ' r').ρ 25 = j := by
    simp [nikAfter, Function.update_apply, h25]
  refine nik_u_front hBeq hS hBN hN hcode hv hj hs1 h25' hpre hM3 hl3 _ _ _ ?_
  intro s3 r'' hr hμ hr' hregs h29 h27 h28
  have hs3 : NikUI o z mem0 live0 g ws out code smpA preA lay j (⟨s3.ρ, s3.μ, r''⟩ : SlSt) :=
    NikUI.regs o z mem0 live0 g ws out code smpA preA lay hN hs1 (by simpa using hμ)
      (by simpa [← hr'] using hr) (fun x h1 h2 => hregs x (by omega))
  have h25s : (⟨s3.ρ, s3.μ, r''⟩ : SlSt).ρ 25 = j := by
    show s3.ρ 25 = j; rw [hregs 25 (by omega)]; exact h25'
  have hsub : r' ⊆ r'' := by
    have : (nikAfter s 26 0 μ' r').r ⊆ r'' := hr' ▸ hr
    exact this
  exact nik_u_ite hIr hBeq hS hBN hN hcode hv hj hs3 hsm (by omega)
    (by simpa [hμ, nikAfter] using nik_ctx_mono hctx2 hsub) hBnd' h25s h28 h29

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the reads of the globals and the prelude of `icode`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}

/-- The cells of the globals read by the prelude. -/
theorem NikB.reads (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o) :
    (mem0 (g+1) = (o.F : ℤ) ∧ ((g+1 : ℕ) : ℤ) ∈ live0) ∧
    (mem0 (g+2) = (o.L : ℤ) ∧ ((g+2 : ℕ) : ℤ) ∈ live0) ∧
    (mem0 (g+4) = (o.NC : ℤ) ∧ ((g+4 : ℕ) : ℤ) ∈ live0) := by
  obtain ⟨L', nmax', unitTab, nTab, cat, polTab, hseg, hin, hLn, hNC, -⟩ := hB.glob
  have hL : L' = o.L := by
    have h1 := (hLn (o.tau z)).1
    have h2 := (hN.hLn (o.tau z)).1
    omega
  subst hL
  have hmem : ∀ i, i < 10 → ((g+i : ℕ) : ℤ) ∈ live0 := fun i hi => by
    have := hin.2.2 i (by omega) (by omega)
    simpa using this
  refine ⟨⟨?_, hmem 1 (by norm_num)⟩, ⟨?_, hmem 2 (by norm_num)⟩, ⟨?_, hmem 4 (by norm_num)⟩⟩
  · simpa using hseg 1 (by simp)
  · simpa using hseg 2 (by simp)
  · simpa using hseg 4 (by simp)


theorem nik_p25 (hBeq : (B : ℤ) = lim.word)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) :
    (5^(h2QSites x hp)+5^(h2QSites x hp)*5^(h2QSites x hp))*2 ≤ B := by
  have hw : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)) hBN.hw1
  have h2 : h2Q3SUnitWord (h2QSites x hp) o.L ≤ B := by
    have : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ (B : ℤ) := by omega
    exact_mod_cast this
  refine le_trans ?_ h2
  unfold h2Q3SUnitWord
  have hA0 : 1 ≤ (h2QSites x hp+2)^(o.L+8) := Nat.one_le_pow _ _ (by omega)
  have e : 5^(h2QSites x hp)*5^(h2QSites x hp) = 25^(h2QSites x hp) := by rw [← mul_pow]; norm_num
  have h5 : 5^(h2QSites x hp) ≤ 25^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
  have h14 : 25^(h2QSites x hp)*4 ≤ 2^(14*h2QSites x hp+10) := by
    calc 25^(h2QSites x hp)*4 ≤ 2^(14*h2QSites x hp)*4 := by
          refine Nat.mul_le_mul_right _ ?_
          calc 25^(h2QSites x hp) ≤ (2^14)^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
            _ = 2^(14*h2QSites x hp) := by rw [← pow_mul]
      _ ≤ 2^(14*h2QSites x hp+10) := by
          rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := 14*h2QSites x hp)]
  rw [e]
  calc (5^(h2QSites x hp)+25^(h2QSites x hp))*2 ≤ 25^(h2QSites x hp)*4 := by omega
    _ ≤ _ := h14
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- The registers of `icode` at entry. -/
def NikEntry (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (g ws out code : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = o.r₀ ∧ s.ρ 1 = g ∧ s.ρ 2 = z.val ∧ s.ρ 3 = ws ∧ s.ρ 4 = out ∧ s.ρ 5 = code ∧
  s.ρ 6 = (o.tau z).val ∧ s.ρ 7 = o.D.request z ∧ s.ρ 8 = h2QSites x hp ∧
  s.ρ 9 = 5^(h2QSites x hp) ∧ s.μ = mem0 ∧ s.r = live0

theorem nik_ipre (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {s0 : SlSt}
    (hs0 : NikEntry o z mem0 live0 g ws out code s0) :
    smOk nikE0 lim P d B nikIPre s0 ∧ smCost nikE0 nikIPre s0 ≤ 300 ∧
    NikIReg o z g ws out code o.smpT o.pre lay (smRun nikE0 nikIPre s0) ∧
    (∀ y, y ≠ lay.hdrA → y ≠ lay.hdrA+1 → y ≠ lay.hdrA+2 → (smRun nikE0 nikIPre s0).μ y = mem0 y) ∧
    Seg (smRun nikE0 nikIPre s0).μ lay.hdrA
      [((o.tau z).val : ℤ), (code : ℤ), ((o.D.request z : ℕ) : ℤ)] ∧
    oracleLightDenseSpan (smRun nikE0 nikIPre s0).r (lay.hdrA : ℤ) 3 ∧
    live0 ⊆ (smRun nikE0 nikIPre s0).r := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hμ, hr⟩ := hs0
  obtain ⟨⟨rF, lF⟩, ⟨rL, lL⟩, ⟨rN, lN⟩⟩ := hBN.reads hN
  obtain ⟨⟨rP, lP⟩, ⟨rS, lS⟩, -, -, hr7⟩ := hBN.rec_parts
  have hr07 := hr7
  have hfit := nik_hdr_fits o ws lay
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
  have hib := lay.hib; have hcap := lay.hcap; have htab := lay.htab; have hhdr := lay.hhdr
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have hfr := hBN.hfr
  subst hμ hr
  have h25 : (5^(h2QSites x hp)+5^(h2QSites x hp)*5^(h2QSites x hp))*2 ≤ B := nik_p25 hBeq hBN
  have hb1 : lay.hdrA+3 ≤ B := by omega
  have lF' : (g:ℤ)+1 ∈ s0.r := by simpa using lF
  have lL' : (g:ℤ)+2 ∈ s0.r := by simpa using lL
  have lN' : (g:ℤ)+4 ∈ s0.r := by simpa using lN
  have lP' : (o.r₀:ℤ)+4 ∈ s0.r := by simpa using lP
  have lS' : (o.r₀:ℤ)+6 ∈ s0.r := by simpa using lS
  have hu' : ws + o.F*(o.L+1) = lay.uA := hu.symm
  have hsc' : lay.uA + o.L*3 + 14 = lay.scA := hsc.symm
  have hqb' : lay.scA + h2QSites x hp + o.L + 8 = lay.qbA := hqb.symm
  have hmk' : lay.qbA + h2QSites x hp * o.F * 2 = lay.mkA := hmk.symm
  have hib' : lay.mkA + 5^h2QSites x hp = lay.ibA := hib.symm
  have hcap' : (5^h2QSites x hp + 5^h2QSites x hp * 5^h2QSites x hp) * 2 = lay.capA := hcap.symm
  have htab' : lay.ibA + o.F * lay.capA = lay.tabA := htab.symm
  have hhdr' : lay.tabA + o.F * 2 = lay.hdrA := hhdr.symm
  have h100 : 100 ≤ B := by have := hBN.hstd.const_le; omega
  have hok : smOk nikE0 lim P d B nikIPre s0 := by
    simp [smOk, nikIPre, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, rF, rL, rN, rP, rS, lF', lL', lN', lP', lS', hu', hsc', hqb', hmk', hib', hcap', htab', hhdr']
    and_intros <;> omega
  have hSμ : (smRun nikE0 nikIPre s0).μ =
      Function.update (Function.update (Function.update s0.μ lay.hdrA ((o.tau z).val : ℤ)) (lay.hdrA+1)
        (code : ℤ)) (lay.hdrA+2) ((o.D.request z : ℕ) : ℤ) := by
    simp [smRun, Sm.step, nikIPre, slEv, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, rF, rL, rN, rP, rS, hu', hsc', hqb', hmk', hib', hcap', htab', hhdr']
  have hSr : (smRun nikE0 nikIPre s0).r =
      insert (((lay.hdrA+2 : ℕ)) : ℤ) (insert (((lay.hdrA+1 : ℕ)) : ℤ) (insert ((lay.hdrA : ℕ) : ℤ) s0.r)) := by
    simp [smRun, Sm.step, nikIPre, slEv, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, rF, rL, rN, rP, rS, hu', hsc', hqb', hmk', hib', hcap', htab', hhdr']
  refine ⟨hok, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [smCost, nikIPre, Sm.cost, Expr.cost]
  · simp [NikIReg, smRun, Sm.step, nikIPre, slEv, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, rF, rL, rN, rP, rS, hu', hsc', hqb', hmk', hib', hcap', htab', hhdr']
  · intro y h1 h2 h3
    rw [hSμ]
    simp [Function.update_apply, h1, h2, h3]
  · rw [hSμ]
    intro i hi
    simp at hi
    interval_cases i <;> simp [Function.update_apply]
  · rw [hSr]
    intro i h0 h1
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · rw [hSr]
    intro a ha
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the front of `icode` (prelude, `cdig`, `valid`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}

/-- A call with a continuation (the result is kept in register `x`). -/
theorem nikCallK (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s₂ : Stmt} {Tr : ℕ}
    {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) (Tc : ℕ)
    (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc)
    (h : ∀ ret μ' r', R ret μ' r' → 0 ≤ ret ∧
      IEnds lim P d s₂ (nikAfter s x ret μ' r').σ r' Tr Q) :
    IEnds lim P d (.call p args x ;; s₂) s.σ r (Tc+Tr) Q := by
  refine IEnds.seq Tc (nikCallS hB hr hargs hd Tc hp hT
    (Q := fun σ' r' => ∃ ret μ'', R ret μ'' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ''⟩)
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ (by omega)
  rintro σ' r' ⟨ret, μ', hR, rfl⟩
  obtain ⟨h0, h1⟩ := h ret μ' r' hR
  rw [← nikAfter_σ s x ret μ' r' h0] at h1
  exact h1.mono (by omega) (fun _ _ h => h)

/-- The unit query data of all units lie at the fixed addresses of the layout. -/
def NikQA (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) {ws : ℕ} (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) (mem : ℕ → ℤ) (live : Set ℤ) :
    Prop :=
  ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) mem live
    (lay.qbA+f.val*(h2QSites x hp*2)) (lay.qbA+f.val*(h2QSites x hp*2)+2*h2QSites x hp)


/-- The word facts the class procedures `cdig`, `valid`, `ctx` ask for. -/
theorem nik_cls_words (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o) :
    ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word ∧
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word ∧
    ((∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]
    refine le_trans ?_ hBN.hw1
    exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)
  · rw [hL]; exact hBN.hw1
  · refine le_trans ?_ hBN.hw2
    have h1 : ∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) = h2QSites x hp+o.F := by
      rw [Finset.sum_add_distrib, hN.hsum]; simp
    rw [h1]
    have := hN.hFS
    exact_mod_cast nik_sumW_arith _ _ _ this

theorem nik_valid_meets {c7a : ℕ} {A : H2Q3SAddr} (hCls : H2Q3SClassSpec C c7a A P)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hd : d+4 ≤ lim.depth) {j : ℕ} {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r)
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) :
    IMeets lim P A.valid d [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (ws : ℤ)] s.μ r
      (c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)))
      (fun ret μ' r' => (ret = 1 ↔ (o.G.fam (o.tau z)).ValidCls o.D.anchor
          (h2Q3ClsOf (o.G.fam (o.tau z)) code)) ∧ (ret = 0 ∨ ret = 1) ∧ μ' = s.μ ∧ r ⊆ r') := by
  obtain ⟨hreg, hout0, hlive, hhdr, hhsp, ⟨hdig, hdigIn⟩, hqa, htab⟩ := hs
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hge := nik_iws_ge o
  have hglob : H2Q3SGlobAt C o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1)) := by
    refine h2q3s7c_globAt_frame C hBN.glob (fun y hy => hout0 y (Or.inl (by omega)))
      (hlive.trans hr) ?_
    rw [hL]; omega
  obtain ⟨hwU, hwO, hsumW⟩ := nik_cls_words hBN hN
  exact (hCls lim d o.D o.hc o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1))
    (o.tau z) code ws hglob (by rw [hL]; omega) hcode hdig (h2q3s7c_in_mono hdigIn hr le_rfl)
    hBN.hstd hd hwU hwO (hN.hnS (o.tau z)) hsumW).1


set_option maxHeartbeats 1600000 in
theorem nik_icode_front {c7a cd : ℕ} {Ai : H2Q3NIAddr} (hCls : H2Q3SClassSpec C c7a Ai.toS P)
    (hCd : H2Q3NCdigL C cd Ai.cdig P) (hBeq : (B : ℤ) = lim.word)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hqa : NikQA o z lay mem0 live0) (hd : d+5 ≤ lim.depth) {s0 : SlSt}
    (hs0 : NikEntry o z mem0 live0 g ws out code s0)
    (rest : Stmt) (T2 : ℕ) (Qr : State → Set ℤ → Prop)
    (hrest : ∀ s3 : SlSt, NikUI o z mem0 live0 g ws out code o.smpT o.pre lay 0 s3 →
      s3.ρ 23 = 0 → (s3.ρ 24 = 1 ↔ (o.G.fam (o.tau z)).ValidCls o.D.anchor
          (h2Q3ClsOf (o.G.fam (o.tau z)) code)) → (s3.ρ 24 = 0 ∨ s3.ρ 24 = 1) →
      IEnds lim P d rest s3.σ s3.r T2 Qr) :
    IEnds lim P d (smStmt nikIPre ;; (.call Ai.cdig [v 1, v 6, v 5, v 3] 23 ;;
      (.set 23 (k 0) ;; (.call Ai.valid [v 1, v 6, v 5, v 3] 24 ;; rest)))) s0.σ s0.r
      (300 + ((cd*((o.F*(o.L+1)+1)*(o.nmax+2))+20) + (2 + ((c7a*((o.F+1)*(o.L+2))+20) + T2)))) Qr := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨-, -, hB1⟩ := nik_wfacts hBeq hBN
  obtain ⟨hok, hcost, hreg, hmemS, hsegH, hdnH, hliveS⟩ := nik_ipre (d := d) hBeq hBN hN lay hs0
  have hLn := hN.hLn (o.tau z)
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hfit := nik_hdr_fits o ws lay
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
  have hib := lay.hib; have htab := lay.htab; have hhdr := lay.hhdr
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have h5S : 0 < 5^(h2QSites x hp) := by positivity
  refine IEnds.seq (smCost nikE0 nikIPre s0) (nikSeg hBw nikIPre s0 s0.r subset_rfl hok) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  generalize smCost nikE0 nikIPre s0 = Tp at hcost ⊢
  generalize smRun nikE0 nikIPre s0 = s1 at hreg hmemS hsegH hdnH hliveS hr' ⊢
  have hreg' := hreg
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11, hρ12, hρ13, hρ14, hρ15, hρ16, hρ17,
    hρ18, hρ19, hρ20, hρ21, hρ22⟩ := hreg
  have e4 : ([v 1, v 6, v 5, v 3] : List Expr).map (fun e => (slEv s1.ρ e : ℤ)) =
      [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (ws : ℤ)] := by
    simp [slEv, hρ1, hρ6, hρ5, hρ3]
  have hargs : ∀ e ∈ [v 1, v 6, v 5, v 3], slRok s1.ρ B e := by
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
  have hL : (o.G.fam (o.tau z)).L = o.L := hLn.1
  have hnm : (o.G.fam (o.tau z)).nmax = o.nmax := hLn.2
  have hμ1 : ∀ y, y < ws → s1.μ y = mem0 y := fun y hy => hmemS y (by omega) (by omega) (by omega)
  have hlr : live0 ⊆ r' := hliveS.trans hr'
  have hglob : H2Q3SGlobAt C o.G o.sel o.NC s1.μ r' g (g+(10+o.T*o.F)) :=
    h2q3s7c_globAt_frame C hBN.glob (fun y hy => hμ1 y (by omega)) hlr le_rfl
  have hNCw : ((o.NC*((o.G.fam (o.tau z)).nmax+1) : ℕ) : ℤ) ≤ lim.word := by
    rw [hnm]
    have hF0 := hN.hF0
    have hpow : o.nmax+1 ≤ o.NC := by
      rw [hN.hNCe]
      calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_pos hF0 (Nat.succ_pos _))
    have h1 := hN.hNC1
    refine le_trans ?_ hBN.hw2
    have : o.NC*(o.nmax+1) ≤ (x.n+h2QSites x hp+2)^2 := by
      calc o.NC*(o.nmax+1) ≤ o.NC*o.NC := Nat.mul_le_mul_left _ hpow
        _ ≤ (x.n+h2QSites x hp+2)*(x.n+h2QSites x hp+2) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := (sq _).symm
    exact_mod_cast this
  have hsp1 : ws+o.F*(o.L+1) ≤ lim.space := by
    clear * - hfit hout hsp hu hsc hqb hmk hib htab hhdr h5S; omega
  have hsp2 : ws+o.F*((o.G.fam (o.tau z)).L+1) ≤ lim.space := by rw [hL]; exact hsp1
  have hdep : d+1+2 ≤ lim.depth := by omega
  have hcd := hCd lim (d+1) o.D o.hc o.G o.sel o.NC s1.μ r' g (g+(10+o.T*o.F)) (o.tau z) code ws
    hglob hcode hws hsp2 hBN.hstd hdep hNCw
  rw [← e4] at hcd
  clear hNCw hglob
  have hT1 : cd*((o.F*((o.G.fam (o.tau z)).L+1)+1)*((o.G.fam (o.tau z)).nmax+2)) =
      cd*((o.F*(o.L+1)+1)*(o.nmax+2)) := by rw [hL, hnm]
  refine (nikCallZ hBw (s := s1) hr' hargs (by omega) (cd*((o.F*(o.L+1)+1)*(o.nmax+2))+20)
    ((c7a*((o.F+1)*(o.L+2))+20)+T2) hcd (by rw [hT1]; simp [Expr.cost]; omega) hB1 ?_).mono
    (by clear * - hcost; omega) (fun _ _ h => h)
  intro ret μ' r'' hR
  obtain ⟨hSO, hrr, hdgIn, hdg⟩ := hR
  have hr1 : s1.r ⊆ r'' := hr'.trans hrr
  have hdig_lt : ∀ y, ws+o.F*(o.L+1) ≤ y → ws ≤ y ∧ (y < ws ∨ ws+o.F*((o.G.fam (o.tau z)).L+1) ≤ y) := by
    intro y hy; rw [hL]; omega
  have hs2 : NikUI o z mem0 live0 g ws out code o.smpT o.pre lay 0 (nikAfter s1 23 0 μ' r'') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact NikIReg.of_eq o z g ws out code o.smpT o.pre lay hreg'
        (fun x h1 h2 => by simp [nikAfter, Function.update_apply, show x ≠ 23 by omega])
    · intro y hy
      show μ' y = mem0 y
      rw [hSO y (by rcases hy with h | h <;> [exact Or.inl h; exact Or.inr (by rw [hL]; have := nik_iws_ge o; omega)])]
      exact hmemS y (by omega) (by omega) (by omega)
    · exact hlr.trans hrr
    · refine hsegH.congr fun i hi => ?_
      simp at hi
      exact hSO _ (by right; rw [hL]; omega)
    · exact h2q3_dense_mono hr1 hdnH
    · intro f e
      exact hdg f e
    · exact hdgIn
    · intro f
      refine nik_qa_frame (hqa f) (fun y hy1 hy2 => ?_) (hlr.trans hrr)
      have hnf := hN.hnS (o.tau z) f
      have hq := lay.qa_le f.isLt
      have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
      have hib := lay.hib; have htab := lay.htab; have hhdr := lay.hhdr
      show μ' y = mem0 y
      rw [hSO y (by right; rw [hL]; omega)]
      exact hmemS y (by omega) (by omega) (by omega)
    · intro f hf; simp at hf
  have e4' : ([v 1, v 6, v 5, v 3] : List Expr).map (fun e => (slEv (nikAfter s1 23 0 μ' r'').ρ e : ℤ)) =
      [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (ws : ℤ)] := by
    simp [slEv, nikAfter, Function.update_apply, hρ1, hρ6, hρ5, hρ3]
  have hv := nik_valid_meets (d := d+1) hCls hBN hN hcode lay (by omega)
    (s := nikAfter s1 23 0 μ' r'') (r := r'') subset_rfl hs2
  rw [← e4'] at hv
  have hT2 : c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)) = c7a*((o.F+1)*(o.L+2)) := by rw [hL]
  refine nikCallK hBw (s := nikAfter s1 23 0 μ' r'') subset_rfl
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial) (by omega)
    (c7a*((o.F+1)*(o.L+2))+20) hv (by rw [hT2]; simp [Expr.cost]; omega) ?_
  rintro ret μ'' r3 ⟨hret, hr01, hμeq, hrr3⟩
  refine ⟨by rcases hr01 with h | h <;> omega, ?_⟩
  have hNik := NikUI.regs o z mem0 live0 g ws out code o.smpT o.pre lay hN hs2
    (s' := nikAfter (nikAfter s1 23 0 μ' r'') 24 ret μ'' r3) hμeq hrr3
    (fun x h1 h2 => by simp [nikAfter, Function.update_apply, show x ≠ 24 by omega])
  refine hrest (nikAfter (nikAfter s1 23 0 μ' r'') 24 ret μ'' r3) hNik
    (by simp [nikAfter, Function.update_apply]) ?_ ?_
  · have : ret.toNat = 1 ↔ ret = 1 := by omega
    simpa [nikAfter, Function.update_apply, this] using hret
  · rcases hr01 with h | h <;> simp [nikAfter, Function.update_apply, h]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the row count of a code, the product facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp))

/-- The number of descriptors of request `z` with class code `code`. -/
def nikCnt (code : ℕ) : ℕ := {e | nikRteC o z code e}.ncard

theorem nik_len_cnt {code : ℕ} (l : List (List ℤ)) (hnd : l.Nodup)
    (hm : ∀ e, e ∈ l ↔ nikRteC o z code e) : l.length = nikCnt o z code := by
  classical
  have hset : {e | nikRteC o z code e} = ↑l.toFinset := by ext e; simp [hm]
  unfold nikCnt
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

theorem nik_cnt_zero {code : ℕ}
    (hinv : ¬ (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code)) :
    nikCnt o z code = 0 := by
  have : {e | nikRteC o z code e} = ∅ := by
    ext e; simp [nik_rtec_invalid o z code hinv e]
  unfold nikCnt; rw [this]; simp

theorem nik_prod_len : ∀ ls : List (List (List ℤ)),
    (h2Q3NProd [] ls).length = (ls.map List.length).prod
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
    rw [nikp_prod_cons, List.length_flatMap]
    simp [nik_prod_len ls]

theorem nik_prod_hdr (hw : List ℤ) : ∀ ls : List (List (List ℤ)),
    h2Q3NProd hw ls = (h2Q3NProd [] ls).map (hw ++ ·)
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
    rw [nikp_prod_cons]
    simp only [h2Q3NProd, List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc]

theorem nik_prod_len_fin {F : ℕ} (items : Fin F → List (List ℤ)) :
    (h2Q3NProd [] (List.ofFn items)).length = ∏ f, (items f).length := by
  rw [nik_prod_len, List.map_ofFn, List.prod_ofFn]
  rfl

theorem nik_prodw_arith (S F : ℕ) (hF : F ≤ S) : 2^F*25^S*(4+2*F)+F ≤ 2^(14*S+10) := by
  have h25 : 25^S ≤ 2^(5*S) := by
    calc 25^S ≤ 32^S := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(5*S) := by rw [show (32:ℕ) = 2^5 by norm_num, ← pow_mul]
  have h2F : 2^F ≤ 2^S := Nat.pow_le_pow_right (by norm_num) hF
  have hF1 : F+1 ≤ 2^F := Nat.lt_two_pow_self
  have h4 : 4+2*F ≤ 2^(S+2) := by
    have : 2^(S+2) = 2^S*4 := by rw [pow_add]; norm_num
    have h2 : 2^F ≤ 2^S := h2F
    omega
  have hm : 2^F*25^S*(4+2*F) ≤ 2^S*2^(5*S)*2^(S+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul h2F h25) h4
  have e : 2^S*2^(5*S)*2^(S+2) = 2^(7*S+2) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hS : S ≤ 2^S := (Nat.lt_two_pow_self).le
  have h7 : 2^(7*S+2) ≤ 2^(14*S+9) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h10 : 2^(14*S+10) = 2*2^(14*S+9) := by rw [pow_succ]; ring
  have hS9 : 2^S ≤ 2^(14*S+9) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUJ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the unit loop of `icode`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}
  {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws}

/-- The cost bound of unit `j` of a code. -/
def nikUCost (c7a c1 : ℕ) (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code j : ℕ) : ℕ :=
  if hj : j < o.F then
    c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
        ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2)^3) +
      c1*((h2Q3NLam o z code ⟨j, hj⟩+5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+300
  else 0

theorem nik_unit_loop {c7a c1 : ℕ} {Ai : H2Q3NIAddr} (hCls : H2Q3SClassSpec C c7a Ai.toS P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hBeq : (B : ℤ) = lim.word) (hS : Std lim)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    {s0 : SlSt} (hs0 : NikUI o z mem0 live0 g ws out code smpA preA lay 0 s0)
    (hsm : smpA = o.smpT) (hpre : preA = o.pre) (hd : d+5 ≤ lim.depth) :
    IEnds lim P d (Stmt.for 25 (v 10) (nikUBody Ai.ctx Ai.iroute)) s0.σ s0.r
      ((∑ j ∈ Finset.range o.F, (Expr.cost (v 10)+nikUCost c7a c1 o z code j+7))+Expr.cost (v 10)+5)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ s.r ⊆ r' ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay o.F s := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  have hFB : o.F ≤ B := by
    have h1 := hN.hFS
    have h2 : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
    have h3 : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
    omega
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 25) (hi := v 10)
    (fun j σ r => ∃ s : SlSt, σ = s.σ ∧ r = s.r ∧
      NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    o.F (fun j => nikUCost c7a c1 o z code j) ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast hFB) hBeq.le) le_rfl
  · refine ⟨⟨Function.update s0.ρ 25 0, s0.μ, s0.r⟩, ?_, rfl, ?_⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 25 <;> simp [Function.update_apply, hy]
    · exact NikUI.regs o z mem0 live0 g ws out code smpA preA lay hN hs0 rfl subset_rfl
        (fun x h1 h2 => by simp [Function.update_apply, show x ≠ 25 by omega])
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have h25 : s.ρ 25 = j := by
      have : (s.ρ 25 : ℤ) = j := hc
      exact_mod_cast this
    have := nik_unit_step hCls hIr hBeq hS hBN hN hcode hv hj hs h25 hsm hpre hd
    refine this.mono (by simp [nikUCost, hj]) ?_
    rintro σ' r' ⟨s', rfl, hr', h25', hs'⟩
    refine ⟨by simp [SlSt.σ, h25'], ⟨⟨Function.update s'.ρ 25 (j+1), s'.μ, r'⟩, ?_, rfl, ?_⟩⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 25 <;> simp [Function.update_apply, hy]
    · exact NikUI.regs o z mem0 live0 g ws out code smpA preA lay hN hs' rfl hr'
        (fun x h1 h2 => by simp [Function.update_apply, show x ≠ 25 by omega])
  · rintro σ r hc ⟨s, rfl, rfl, hs⟩
    exact ⟨s, rfl, subset_rfl, hs⟩
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have := slEsr (r := s.r) (lim := lim) (σ := s.σ) (ρ := s.ρ) (B := B) (fun x => rfl) hBw (v 10) trivial
    obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, -⟩ := hs.1
    simp only [slEv, hρ10] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the output of `icode` and its `prod` step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code : ℕ}

/-- The postcondition of `icode`: the rows of the class code. -/
def NikCodeOut (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (ws out code : ℕ) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length = nikCnt o z code ∧ l.Nodup ∧
    (∀ e ∈ l, e.length = 3+2*o.F) ∧ (∀ e, e ∈ l ↔ nikRteC o z code e) ∧
    SameOn (fun y => (y < ws ∨ ws+h2Q3NIWs o ≤ y) ∧ (y < out ∨ out+l.length*(3+2*o.F) ≤ y)) mem0 μ' ∧
    live0 ⊆ r' ∧ oracleLightDenseSpan r' (out : ℤ) ((l.length*(3+2*o.F) : ℕ) : ℤ) ∧
    Seg μ' out l.flatten ∧ NikQA o z lay μ' r'

/-- The invalid branch: no rows. -/
theorem nik_icode_inv (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    {s : SlSt} (hs : NikUI o z mem0 live0 g ws out code o.smpT o.pre lay 0 s)
    (hinv : ¬ (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (hB1 : 1 ≤ B) (hBw : (B : ℤ) ≤ lim.word) :
    IEnds lim P d (.set 0 (k 0)) s.σ s.r 3 fun σ' r' => NikCodeOut o z mem0 live0 ws out code lay (σ'.loc 0) σ'.mem r' := by
  have hB1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB1) hBw
  refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
  refine ⟨[], by simp [Expr.val], by simp [nik_cnt_zero o z hinv], List.nodup_nil, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; simp [nik_rtec_invalid o z code hinv e]
  · intro y hy
    exact hs.2.1 y hy.1
  · exact hs.2.2.1
  · intro i h0 h1; simp at h1; omega
  · simp
  · exact hs.2.2.2.2.2.2.1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the `prod` step of `icode`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code : ℕ}

theorem nik_items_len_le (hN : NikNum o) (f : Fin o.F)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) (hls : NikLsOk o z code f ls) :
    (nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length ≤
      5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n := by
  unfold nikItemsOf
  split
  · simp
  · rename_i p hpf
    obtain ⟨hnd, hm⟩ := hls p hpf
    rw [List.length_map]
    exact le_trans (nik_len_le ls _ hnd (fun ω h => ((hm ω).1 h).1)) (hN.hSG _ _ _ _)

theorem nik_dense_tab {F : ℕ} {r : Set ℤ} {tab : ℕ}
    (h : ∀ f : Fin F, oracleLightDenseSpan r ((tab+2*f.val : ℕ) : ℤ) 2) :
    oracleLightDenseSpan r (tab : ℤ) ((2*F : ℕ) : ℤ) := by
  intro i h0 h1
  have hi : i.toNat < 2*F := by omega
  have := h ⟨i.toNat/2, by omega⟩ (i.toNat % 2 : ℕ) (by positivity) (by have : i.toNat % 2 < 2 := Nat.mod_lt _ (by norm_num); omega)
  have e : (tab : ℤ) + i = (((tab+2*(i.toNat/2) : ℕ) : ℤ) + ((i.toNat % 2 : ℕ) : ℤ)) := by
    push_cast; omega
  rw [e]; exact this


theorem nik_icode_prod {cp : ℕ} {Ai : H2Q3NIAddr} (hPr : H2Q3NProdL cp Ai.prod P)
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (hcode : code < o.NC)
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) (hd : d+3 ≤ lim.depth)
    (hspR : out + nikCnt o z code*(3+2*o.F) ≤ lim.space)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r)
    (hs : NikUI o z mem0 live0 g ws out code o.smpT o.pre lay o.F s) :
    IEnds lim P d (.call Ai.prod [v 10, v 21, v 22, k 3, k 2, v 4] 0) s.σ r
      (cp*(nikCnt o z code*(4+2*o.F)+o.F+1)+30)
      fun σ' r' => NikCodeOut o z mem0 live0 ws out code lay (σ'.loc 0) σ'.mem r' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  have h100 : 100 ≤ B := by have := hBN.hstd.const_le; omega
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have hs' := hs
  obtain ⟨hreg, hout0, hlive, hhdr, hhsp, hdigs, hqa, htab⟩ := hs
  have hreg' := hreg
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11, hρ12, hρ13, hρ14, hρ15, hρ16, hρ17,
    hρ18, hρ19, hρ20, hρ21, hρ22⟩ := hreg
  have hout := hBN.hout
  have hfit := nik_hdr_fits o ws lay
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
  have hib := lay.hib; have htb := lay.htab; have hhd := lay.hhdr
  unfold NikTabF at htab
  choose ls hls hnt using fun f : Fin o.F => htab f f.isLt
  choose ptr t1 t2 t3 t4 t5 using hnt
  set items : Fin o.F → List (List ℤ) :=
    fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f) with hitems
  have hlen2 : ∀ f, ∀ it ∈ items f, it.length = 2 := fun f it h => nik_items_len2 o z f _ (ls f) it h
  have hNC' : ∀ τ, (o.G.fam τ).nmax = o.nmax ∧ (o.G.fam τ).L = o.L :=
    fun τ => ⟨(hN.hLn τ).2, (hN.hLn τ).1⟩
  have h5S' : 0 < 5^(h2QSites x hp) := by positivity
  obtain ⟨hnd, hlenr, hmem⟩ := nik_rows_valid o hNC' hN.hNCe z code hcode hv ls (fun f p hp => hls f p hp)
  have hlenP : (nikRows o z code items).length = ∏ f, (items f).length := by
    unfold nikRows; rw [List.length_map, nik_prod_len_fin]
  have hlenC := nik_len_cnt o z _ hnd hmem
  have hcnt : ∏ f, (items f).length = nikCnt o z code := hlenP.symm.trans hlenC
  have hprodle : ∏ f, (items f).length ≤ 2^o.F*25^(h2QSites x hp) := by
    calc ∏ f, (items f).length ≤ ∏ f : Fin o.F, (2*25^((o.G.fam (o.tau z)).U f).n) :=
          Finset.prod_le_prod' (fun f _ => by
            have h1 := nik_items_len_le hN f (ls f) (hls f)
            have e : 5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n =
              25^((o.G.fam (o.tau z)).U f).n := by rw [← mul_pow]; norm_num
            have h2 : 5^((o.G.fam (o.tau z)).U f).n ≤ 25^((o.G.fam (o.tau z)).U f).n :=
              Nat.pow_le_pow_left (by norm_num) _
            show (items f).length ≤ 2*25^((o.G.fam (o.tau z)).U f).n
            rw [e] at h1
            linarith)
      _ = 2^o.F * 25^(h2QSites x hp) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
          simp [hN.hsum]
  have hwd : ((((∏ f, (items f).length)*(3+o.F*2+1)+o.F : ℕ)) : ℤ) ≤ lim.word := by
    have h1 := nik_prodw_arith (h2QSites x hp) o.F hN.hFS
    have h2 : (∏ f, (items f).length)*(3+o.F*2+1) ≤ 2^o.F*25^(h2QSites x hp)*(4+2*o.F) := by
      have : 3+o.F*2+1 = 4+2*o.F := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hprodle
    refine le_trans ?_ hBN.hw1
    have h3 : 2^(14*h2QSites x hp+10) ≤ h2Q3SUnitWord (h2QSites x hp) o.L := by
      unfold h2Q3SUnitWord
      exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    have h4 : h2Q3SUnitWord (h2QSites x hp) o.L ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L :=
      Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)
    have h5 : (∏ f, (items f).length)*(3+o.F*2+1)+o.F ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L := by
      clear * - h1 h2 h3 h4; omega
    exact_mod_cast h5
  have hdt := nik_dense_tab (r := r) (tab := lay.tabA) (fun f => h2q3_dense_mono hr (t3 f))
  have hibf : ∀ f : Fin o.F, ptr f+(items f).length*2 ≤ out := fun f => by
    have h1 : ptr f + (items f).length*2 ≤ lay.ibA + f.val*lay.capA + lay.capA := (t5 f).1
    have h2 := lay.ib_le (f := f.val) f.isLt
    clear * - h1 h2 hfit hout hu hsc hqb hmk hib htb hhd h5S'
    omega
  have e6 : ([v 10, v 21, v 22, k 3, k 2, v 4] : List Expr).map (fun e => (slEv s.ρ e : ℤ)) =
      [(o.F : ℤ), (lay.tabA : ℤ), (lay.hdrA : ℤ), ((3 : ℕ) : ℤ), ((2 : ℕ) : ℤ), (out : ℤ)] := by
    simp [slEv, hρ10, hρ21, hρ22, hρ4]
  have hd2 : d+1+2 ≤ lim.depth := by clear * - hd; omega
  have hp1 : lay.tabA + 2*o.F ≤ out := by
    clear * - hfit hout hu hsc hqb hmk hib htb hhd h5S'; omega
  have hp2 : lay.hdrA + 3 ≤ out := by
    clear * - hfit hout hu hsc hqb hmk hib htb hhd h5S'; omega
  have hp3 : out + (∏ f, (items f).length)*(3+o.F*2) ≤ lim.space := by
    rw [hcnt]
    have e : 3+o.F*2 = 3+2*o.F := by ring
    rw [e]; exact hspR
  have hp := hPr lim (d+1) o.F lay.tabA lay.hdrA 3 2 out (nikHdr o z code) items ptr s.μ r
    hBN.hstd hd2 rfl hlen2
    (fun f => ⟨t1 f, t2 f, by simpa using h2q3_dense_mono hr (t4 f), hibf f⟩) hdt hp1 hhdr
    (by simpa using h2q3_dense_mono hr hhsp) hp2 hp3 hwd
  rw [← e6] at hp
  have hTe : cp*((∏ f, (items f).length)*(3+o.F*2+1)+o.F+1) = cp*(nikCnt o z code*(4+2*o.F)+o.F+1) := by
    rw [hcnt]; congr 1; ring
  refine nikCallS hBw (r := r) hr
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;>
      (clear * - h100; omega))
    (by clear * - hd; omega) (cp*(nikCnt o z code*(4+2*o.F)+o.F+1)+30) hp
    (by rw [hTe]; simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        clear * -; omega) ?_
  rintro ret μ' r' ⟨hret, hSO, hrr, hdn, hseg⟩
  have hl0 : (⟨Function.update s.σ.loc 0 ret, μ'⟩ : State).loc 0 = ret := by simp
  show NikCodeOut o z mem0 live0 ws out code lay ((⟨Function.update s.σ.loc 0 ret, μ'⟩ : State).loc 0) μ' r'
  rw [hl0]
  have hμs : ∀ y, (y < out ∨ out+(nikRows o z code items).length*(3+2*o.F) ≤ y) → μ' y = s.μ y := by
    intro y hy
    refine hSO y ?_
    rw [hlenP] at hy
    rcases hy with h | h
    · exact Or.inl h
    · right; have : (3+o.F*2) = 3+2*o.F := by ring
      rw [this]; exact h
  refine ⟨nikRows o z code items, by rw [hret, hlenP], hlenC, hnd, hlenr, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hμs y hy.2]; exact hout0 y hy.1
  · exact hlive.trans (hr.trans hrr)
  · have := hdn
    rw [hlenP]
    convert this using 2
    push_cast; ring
  · rw [nik_prod_hdr] at hseg; exact hseg
  · intro f
    refine nik_qa_frame (hqa f) (fun y hy1 hy2 => ?_) (hr.trans hrr)
    have hnf := hN.hnS (o.tau z) f
    have hq := lay.qa_le f.isLt
    rw [hμs y (Or.inl (by omega))]

end

end

end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_OwnersIncKV6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): `icode` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code : ℕ}

/-- The time of the unit loop. -/
def nikLoopT (c7a c1 : ℕ) (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) : ℕ :=
  (∑ j ∈ Finset.range o.F, (Expr.cost (v 10)+nikUCost c7a c1 o z code j+7))+Expr.cost (v 10)+5

/-- The time of `icode`. -/
def nikICost (c7a c1 cd cp : ℕ) (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) : ℕ :=
  300 + ((cd*((o.F*(o.L+1)+1)*(o.nmax+2))+20) + (2 + ((c7a*((o.F+1)*(o.L+2))+20) +
    (20 + nikLoopT c7a c1 o z code + (cp*(nikCnt o z code*(4+2*o.F)+o.F+1)+30)))))

set_option maxHeartbeats 1600000 in
theorem nik_icode_imeets {c7a cd c1 cp : ℕ} {Ai : H2Q3NIAddr} {pI : ℕ}
    (hCls : H2Q3SClassSpec C c7a Ai.toS P) (hCd : H2Q3NCdigL C cd Ai.cdig P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hPr : H2Q3NProdL cp Ai.prod P)
    (hpI : P[pI]? = some (nikIcode Ai.cdig Ai.valid Ai.ctx Ai.iroute Ai.prod))
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (hcode : code < o.NC)
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hqa : NikQA o z lay mem0 live0) (hd : d+5 ≤ lim.depth)
    (hspR : out + nikCnt o z code*(3+2*o.F) ≤ lim.space) :
    IMeets lim P pI d [(o.r₀ : ℤ), (g : ℤ), (z.val : ℤ), (ws : ℤ), (out : ℤ), (code : ℤ),
      (((o.tau z).val : ℕ) : ℤ), ((o.D.request z : ℕ) : ℤ), ((h2QSites x hp : ℕ) : ℤ),
      ((5^(h2QSites x hp) : ℕ) : ℤ)] mem0 live0 (nikICost c7a c1 cd cp o z code)
      (fun ret μ' r' => NikCodeOut o z mem0 live0 ws out code lay ret μ' r') := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨-, -, hB1⟩ := nik_wfacts hBeq hBN
  refine IMeets.of_body hpI ?_
  have e0 : (⟨frame [(o.r₀ : ℤ), (g : ℤ), (z.val : ℤ), (ws : ℤ), (out : ℤ), (code : ℤ),
      (((o.tau z).val : ℕ) : ℤ), ((o.D.request z : ℕ) : ℤ), ((h2QSites x hp : ℕ) : ℤ),
      ((5^(h2QSites x hp) : ℕ) : ℤ)], mem0⟩ : State) =
      (m3init [o.r₀, g, z.val, ws, out, code, (o.tau z).val, o.D.request z, h2QSites x hp,
        5^(h2QSites x hp)] mem0 live0).σ := by
    rw [m3init_σ]; simp
  rw [e0]
  have hs0 : NikEntry o z mem0 live0 g ws out code (m3init [o.r₀, g, z.val, ws, out, code,
      (o.tau z).val, o.D.request z, h2QSites x hp, 5^(h2QSites x hp)] mem0 live0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> rfl
  unfold nikIcode
  refine (nik_icode_front hCls hCd hBeq hBN hN hcode lay hqa hd hs0 _ _ _ ?_).mono le_rfl
    (fun _ _ h => h)
  intro s3 hUI h23 hiff h01
  refine nikIteS hBw (r := s3.r) (Cn.eq (v 24) (k 1)) ⟨trivial, hB1⟩
    (T₁ := nikLoopT c7a c1 o z code + (cp*(nikCnt o z code*(4+2*o.F)+o.F+1)+30)) (T₂ := 3) ?_ ?_
    (by simp only [Cn.cost, Expr.cost]; clear * -; omega)
  · intro hb
    have h1 : s3.ρ 24 = 1 := by
      have := hb; simp [Cn.b, slEv] at this; exact of_decide_eq_true this
    have hv := hiff.mp h1
    refine IEnds.seq (nikLoopT c7a c1 o z code) (nik_unit_loop hCls hIr hBeq hBN.hstd hBN hN hcode hv
      hUI rfl rfl (by clear * - hd; omega)) ?_ le_self_add
    rintro σ' r' ⟨s, rfl, hr, hUIs⟩
    exact (nik_icode_prod hPr hBeq hBN hN hcode lay (by clear * - hd; omega) hspR hv hr hUIs).mono
      (by clear * -; omega) (fun _ _ h => h)
  · intro hb
    have h1 : s3.ρ 24 ≠ 1 := by
      intro h; simp [Cn.b, slEv, h] at hb
    have hinv : ¬ (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code) :=
      fun hv => h1 (hiff.mpr hv)
    exact nik_icode_inv hN lay hUI hinv hB1 hBw

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW0` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: helpers of the code loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- Moving the output cursor. -/
theorem NikB.withOut (h : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) {out' : ℕ}
    (h1 : ws+h2Q3NIWs o ≤ out') (h2 : out' ≤ lim.space) :
    NikB C Q Nb M ε ps lim o z mem0 live0 g ws out' :=
  { h with hout := h1, hsp := h2 }

/-- The rows of the earlier codes and the count of the next code fit the route count. -/
theorem nik_cnt_le (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) (L : List (List ℤ))
    (hnd : L.Nodup) (hL : ∀ e ∈ L, h2Q3NRte o z e ∧ e.getD 1 0 ≠ (code : ℤ)) :
    L.length + nikCnt o z code ≤ h2Q3NRCnt o z := by
  classical
  have hfin := h2q3nik_rte_finite o z
  have hA : ((↑L.toFinset : Set (List ℤ))).Finite := Finset.finite_toSet _
  have hB : {e | nikRteC o z code e}.Finite := hfin.subset (fun e he => he.1)
  have hdis : Disjoint (↑L.toFinset : Set (List ℤ)) {e | nikRteC o z code e} := by
    rw [Set.disjoint_left]
    intro e he hb
    exact (hL e (by simpa using he)).2 hb.2
  have hsub : (↑L.toFinset : Set (List ℤ)) ∪ {e | nikRteC o z code e} ⊆ {e | h2Q3NRte o z e} := by
    rintro e (he | he)
    · exact (hL e (by simpa using he)).1
    · exact he.1
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq hdis hA hB, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at this
  exact this

/-- The rows of the first `j` codes are duplicate free. -/
theorem nik_flat_nodup (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (j : ℕ)
    (rows : ℕ → List (List ℤ))
    (hrows : ∀ c < j, (rows c).Nodup ∧ (∀ e, e ∈ rows c ↔ nikRteC o z c e)) :
    ((List.range j).flatMap rows).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun c hc => (hrows c (List.mem_range.1 hc)).1, ?_⟩
  refine (List.nodup_range).imp_of_mem (fun {a b} ha hb hab => ?_)
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro e h1 h2
  have h1' := ((hrows a (List.mem_range.1 ha)).2 e).1 h1
  have h2' := ((hrows b (List.mem_range.1 hb)).2 e).1 h2
  exact hab (by have := h1'.2.symm.trans h2'.2; exact_mod_cast this)

theorem nik_flatw_len (w : ℕ) : ∀ L : List (List ℤ), (∀ e ∈ L, e.length = w) →
    L.flatten.length = L.length*w
  | [], _ => by simp
  | e :: L, h => by
    have h1 := nik_flatw_len w L (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [List.flatten_cons, List.length_append, List.length_cons, h e (List.mem_cons_self ..), h1]
    ring

theorem nik_range_succ_flat (rows : ℕ → List (List ℤ)) (j : ℕ) (l : List (List ℤ)) :
    (List.range (j+1)).flatMap (Function.update rows j l) = (List.range j).flatMap rows ++ l := by
  rw [List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr (fun c hc => ?_)
    simp [Function.update_apply, show c ≠ j by have := List.mem_range.1 hc; omega]
  · simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: one round of the code loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The loop invariant of the code loop, after `j` codes. -/
def NikLI (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (g ws out : ℕ) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) (j : ℕ)
    (s : SlSt) : Prop :=
  ∃ rows : ℕ → List (List ℤ),
    (∀ c < j, (rows c).Nodup ∧ (∀ e, e ∈ rows c ↔ nikRteC o z c e) ∧
      (∀ e ∈ rows c, e.length = 3+2*o.F)) ∧
    s.ρ 0 = o.r₀ ∧ s.ρ 1 = g ∧ s.ρ 2 = z.val ∧ s.ρ 3 = ws ∧ s.ρ 9 = (o.tau z).val ∧
    s.ρ 11 = o.D.request z ∧ s.ρ 12 = h2QSites x hp ∧ s.ρ 13 = o.F ∧ s.ρ 15 = o.NC ∧
    s.ρ 16 = 5^(h2QSites x hp) ∧
    s.ρ 20 = ((List.range j).flatMap rows).length ∧
    s.ρ 21 = out+((List.range j).flatMap rows).length*(3+2*o.F) ∧
    SameOn (fun y => (y < ws ∨ ws+h2Q3NIWs o ≤ y) ∧
      (y < out ∨ out+((List.range j).flatMap rows).length*(3+2*o.F) ≤ y)) mem0 s.μ ∧
    live0 ⊆ s.r ∧
    oracleLightDenseSpan s.r (out : ℤ) ((((List.range j).flatMap rows).length*(3+2*o.F) : ℕ) : ℤ) ∧
    Seg s.μ out ((List.range j).flatMap rows).flatten ∧ NikQA o z lay s.μ s.r

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: one round of the code loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

set_option maxHeartbeats 1600000 in
theorem nik_code_round {c7a cd c1 cp : ℕ} {Ai : H2Q3NIAddr} {pI : ℕ}
    (hCls : H2Q3SClassSpec C c7a Ai.toS P) (hCd : H2Q3NCdigL C cd Ai.cdig P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hPr : H2Q3NProdL cp Ai.prod P)
    (hpI : P[pI]? = some (nikIcode Ai.cdig Ai.valid Ai.ctx Ai.iroute Ai.prod))
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hd : d+6 ≤ lim.depth) (hspR : out+h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space)
    {j : ℕ} (hj : j < o.NC) {s : SlSt} (hs : NikLI o z mem0 live0 g ws out lay j s)
    (h22 : s.ρ 22 = j) :
    IEnds lim P d (.call pI [v 0, v 1, v 2, v 3, v 21, v 22, v 9, v 11, v 12, v 16] 19 ;;
      smStmt nikIreqStep) s.σ s.r (60+nikICost c7a c1 cd cp o z j)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r = r' ∧ s'.ρ 22 = j ∧
        NikLI o z mem0 live0 g ws out lay (j+1) s' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  obtain ⟨rows, hrows, e0, e1, e2, e3, e9, e11, e12, e13, e15, e16, e20, e21, hSO, hlive, hdn,
    hseg, hqa⟩ := hs
  set L := (List.range j).flatMap rows with hLdef
  have hLnd : L.Nodup := nik_flat_nodup o z j rows (fun c hc => ⟨(hrows c hc).1, (hrows c hc).2.1⟩)
  have hLm : ∀ e ∈ L, h2Q3NRte o z e ∧ e.getD 1 0 ≠ (j : ℤ) := by
    intro e he
    obtain ⟨c, hc, hec⟩ := List.mem_flatMap.1 he
    have hc' := List.mem_range.1 hc
    have := ((hrows c hc').2.1 e).1 hec
    refine ⟨this.1, ?_⟩
    rw [this.2]; intro h; have : c = j := by exact_mod_cast h
    omega
  have hLen : ∀ e ∈ L, e.length = 3+2*o.F := by
    intro e he
    obtain ⟨c, hc, hec⟩ := List.mem_flatMap.1 he
    exact (hrows c (List.mem_range.1 hc)).2.2 e hec
  have hcnt := nik_cnt_le o z j L hLnd hLm
  have hwOut : ws+h2Q3NIWs o ≤ out := hBN.hout
  have hSame : ∀ y < ws, s.μ y = mem0 y := fun y hy =>
    hSO y ⟨Or.inl hy, Or.inl (by omega)⟩
  have hspj : out+(L.length+nikCnt o z j)*(3+2*o.F) ≤ lim.space := by
    have := Nat.mul_le_mul_right (3+2*o.F) hcnt
    exact le_trans (Nat.add_le_add_left this out) hspR
  have hBN' : NikB C Q Nb M ε ps lim o z s.μ s.r g ws (out+L.length*(3+2*o.F)) :=
    (hBN.frame hSame hlive).withOut (by omega) (by have := hspj; rw [Nat.add_mul] at this; clear * - this; omega)
  have hspc : out+L.length*(3+2*o.F)+nikCnt o z j*(3+2*o.F) ≤ lim.space := by
    have := hspj; rw [Nat.add_mul] at this; clear * - this; omega
  have hic := nik_icode_imeets (d := d+1) (pI := pI) hCls hCd hIr hPr hpI hBeq hBN' hN hj lay hqa
    (by omega) hspc
  have e10 : ([v 0, v 1, v 2, v 3, v 21, v 22, v 9, v 11, v 12, v 16] : List Expr).map
      (fun e => (slEv s.ρ e : ℤ)) = [(o.r₀ : ℤ), (g : ℤ), (z.val : ℤ), (ws : ℤ),
      ((out+L.length*(3+2*o.F) : ℕ) : ℤ), (j : ℤ), (((o.tau z).val : ℕ) : ℤ),
      ((o.D.request z : ℕ) : ℤ), ((h2QSites x hp : ℕ) : ℤ), ((5^(h2QSites x hp) : ℕ) : ℤ)] := by
    simp [slEv, e0, e1, e2, e3, e9, e11, e12, e16, e21, h22]
  rw [← e10] at hic
  refine IEnds.mono (nikCallK hBw (r := s.r) subset_rfl (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (by omega) (20+nikICost c7a c1 cd cp o z j) hic (by simp [Expr.cost]) (Tr := 40) ?_) (by omega) (fun _ _ h => h)
  rintro ret μ' r' ⟨l, hret, hlcnt, hlnd, hllen, hlmem, hlsame, hlr, hldn, hlseg, hlqa⟩
  have hret0 : 0 ≤ ret := by rw [hret]; exact Int.natCast_nonneg _
  refine ⟨hret0, ?_⟩
  have hretn : ret.toNat = l.length := by rw [hret]; simp
  set w := 3+2*o.F with hw
  have hlsp : out+L.length*w+l.length*w ≤ lim.space := by
    rw [hlcnt]; exact hspc
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have hLB : L.length ≤ B := by
    have h1 : L.length ≤ L.length*w := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : L.length*w ≤ lim.space := by clear * - hlsp; omega
    clear * - h1 h2 hsB; omega
  have hlB : l.length ≤ B := by
    have h1 : l.length ≤ l.length*w := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : l.length*w ≤ lim.space := by clear * - hlsp; omega
    clear * - h1 h2 hsB; omega
  have hcB : out+L.length*w+l.length*w ≤ B := le_trans hlsp hsB
  have hok : smOk nikE0 lim P d B nikIreqStep (nikAfter s 19 ret μ' r') := by
    simp [smOk, nikIreqStep, Sm.ok, Sm.step, slRok, slEv, nikAfter, Function.update_apply, e13, e20, e21, hretn]
    have h100 : 100 ≤ B := by have := hBN.hstd.const_le; clear * - this hBeq; omega
    have hFB : o.F*2+3 ≤ B := by
      have h1 := hN.hFS
      have h2 : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
      have h3 : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
      clear * - h1 h2 h3 h5B; omega
    have ew : l.length*(o.F*2+3) = l.length*w := by rw [hw]; ring
    have ha : l.length*(o.F*2+3) ≤ B := by rw [ew]; clear * - hlsp hsB; omega
    have hb : out+L.length*w+l.length*(o.F*2+3) ≤ B := by rw [ew]; exact hcB
    refine ⟨⟨⟨⟨⟨by clear * - h100; omega, by clear * - hFB h100; omega⟩, by clear * - h100; omega, hFB⟩, ha⟩, hb⟩, by
      have h1 : L.length ≤ L.length*w := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : l.length ≤ l.length*w := Nat.le_mul_of_pos_right _ (by omega)
      clear * - h1 h2 hcB; omega⟩
  have hrun : smRun nikE0 nikIreqStep (nikAfter s 19 ret μ' r') =
      ⟨Function.update (Function.update (Function.update s.ρ 19 l.length) 21
        (out+L.length*w+l.length*(o.F*2+3))) 20 (L.length+l.length), μ', r'⟩ := by
    simp [smRun, Sm.step, nikIreqStep, slEv, nikAfter, Function.update_apply, e13, e20, e21, hretn]
  refine IEnds.mono (nikSeg hBw nikIreqStep (nikAfter s 19 ret μ' r') r' subset_rfl hok)
    (by simp [smCost, nikIreqStep, Sm.cost, Expr.cost]) ?_
  rintro σ' r'' ⟨rfl, hr''⟩
  rw [hrun] at hr'' ⊢
  refine ⟨⟨Function.update (Function.update (Function.update s.ρ 19 l.length) 21
        (out+L.length*w+l.length*(o.F*2+3))) 20 (L.length+l.length), μ', r''⟩, rfl, rfl, ?_, ?_⟩
  · simp [Function.update_apply, h22]
  · have hL' : (List.range (j+1)).flatMap (Function.update rows j l) = L ++ l := by
      rw [hLdef]; exact nik_range_succ_flat rows j l
    clear_value L
    have hlr'' : s.r ⊆ r'' := hlr.trans hr''
    have hfl : L.flatten.length = L.length*w := nik_flatw_len w L hLen
    have hfl2 : l.flatten.length = l.length*w := nik_flatw_len w l hllen
    refine ⟨Function.update rows j l, ?_, ?_⟩
    · intro c hc
      by_cases hcj : c = j
      · subst hcj; simp only [Function.update_self]
        exact ⟨hlnd, hlmem, hllen⟩
      · rw [Function.update_of_ne hcj]; exact hrows c (by omega)
    · rw [hL']
      have hlen : (L ++ l).length*w = L.length*w+l.length*w := by rw [List.length_append]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, e0]
      · simp [Function.update_apply, e1]
      · simp [Function.update_apply, e2]
      · simp [Function.update_apply, e3]
      · simp [Function.update_apply, e9]
      · simp [Function.update_apply, e11]
      · simp [Function.update_apply, e12]
      · simp [Function.update_apply, e13]
      · simp [Function.update_apply, e15]
      · simp [Function.update_apply, e16]
      · simp [Function.update_apply, List.length_append]
      · simp [Function.update_apply, List.length_append, hw]; ring
      · intro y hy
        obtain ⟨hy1, hy2⟩ := hy
        have hy2' : y < out ∨ out+L.length*w+l.length*w ≤ y := by
          rw [hlen] at hy2
          rcases hy2 with h | h
          · exact Or.inl h
          · exact Or.inr (by linarith)
        have h1 := hSO y ⟨hy1, by omega⟩
        have h2 := hlsame y ⟨hy1, by omega⟩
        exact h2.trans h1
      · exact hlive.trans hlr''
      · rw [hlen]
        refine h2q3m6_span_of (fun i hi => ?_)
        by_cases hi1 : i < L.length*w
        · exact hlr'' (h2q3m6_span_mem hdn i hi1)
        · have := h2q3m6_span_mem hldn (i-L.length*w) (by omega)
          have e : out+i = out+L.length*w+(i-L.length*w) := by omega
          rw [e]; exact hr'' this
      · rw [List.flatten_append]
        refine h2q3cr_seg_append hseg (fun i hi => ?_) (fun i hi => ?_)
        · rw [hfl] at hi
          exact hlsame (out+i) ⟨Or.inr (by omega), Or.inl (by omega)⟩
        · rw [hfl]
          have := hlseg i hi
          rw [show out+L.length*w+i = out+L.length*w+i from rfl]
          exact this
      · intro f
        exact nik_qa_frame (hlqa f) (fun y _ _ => rfl) hr''

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the code loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

theorem NikLI.congr {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws} {j : ℕ}
    {s s' : SlSt} (h : NikLI o z mem0 live0 g ws out lay j s)
    (hρ : ∀ y, y ≠ 22 → s'.ρ y = s.ρ y) (hμ : s'.μ = s.μ) (hr : s'.r = s.r) :
    NikLI o z mem0 live0 g ws out lay j s' := by
  obtain ⟨rows, h1, e0, e1, e2, e3, e9, e11, e12, e13, e15, e16, e20, e21, rest⟩ := h
  refine ⟨rows, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ _ (by norm_num)]; exact e0
  · rw [hρ _ (by norm_num)]; exact e1
  · rw [hρ _ (by norm_num)]; exact e2
  · rw [hρ _ (by norm_num)]; exact e3
  · rw [hρ _ (by norm_num)]; exact e9
  · rw [hρ _ (by norm_num)]; exact e11
  · rw [hρ _ (by norm_num)]; exact e12
  · rw [hρ _ (by norm_num)]; exact e13
  · rw [hρ _ (by norm_num)]; exact e15
  · rw [hρ _ (by norm_num)]; exact e16
  · rw [hρ _ (by norm_num)]; exact e20
  · rw [hρ _ (by norm_num)]; exact e21
  · rw [hμ, hr]; exact rest

/-- The time of the code loop. -/
def nikCodeT (c7a cd c1 cp : ℕ) (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) : ℕ :=
  (∑ j ∈ Finset.range o.NC, (Expr.cost (v 15)+(60+nikICost c7a c1 cd cp o z j)+7))+Expr.cost (v 15)+5

set_option maxHeartbeats 1600000 in
theorem nik_code_loop {c7a cd c1 cp : ℕ} {Ai : H2Q3NIAddr} {pI : ℕ}
    (hCls : H2Q3SClassSpec C c7a Ai.toS P) (hCd : H2Q3NCdigL C cd Ai.cdig P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hPr : H2Q3NProdL cp Ai.prod P)
    (hpI : P[pI]? = some (nikIcode Ai.cdig Ai.valid Ai.ctx Ai.iroute Ai.prod))
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hd : d+6 ≤ lim.depth) (hspR : out+h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space)
    {s0 : SlSt} (hs0 : NikLI o z mem0 live0 g ws out lay 0 s0) :
    IEnds lim P d (.for 22 (v 15) (.call pI [v 0, v 1, v 2, v 3, v 21, v 22, v 9, v 11, v 12, v 16] 19 ;;
      smStmt nikIreqStep)) s0.σ s0.r (nikCodeT c7a cd c1 cp o z)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ s.r ⊆ r' ∧
        NikLI o z mem0 live0 g ws out lay o.NC s := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hNCB : (o.NC : ℤ) ≤ lim.word := by
    refine le_trans ?_ hBN.hw2
    have h1 := hN.hNC1
    have : o.NC ≤ (x.n+h2QSites x hp+2)^2 := by
      calc o.NC ≤ x.n+h2QSites x hp+2 := by omega
        _ ≤ (x.n+h2QSites x hp+2)^2 := Nat.le_self_pow (by norm_num) _
    exact_mod_cast this
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 22) (hi := v 15)
    (fun j σ r => ∃ s : SlSt, σ = s.σ ∧ r = s.r ∧ NikLI o z mem0 live0 g ws out lay j s)
    o.NC (fun j => 60+nikICost c7a c1 cd cp o z j) ?_ ?_ ?_ ?_ hNCB le_rfl
  · refine ⟨⟨Function.update s0.ρ 22 0, s0.μ, s0.r⟩, ?_, rfl, ?_⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 22 <;> simp [Function.update_apply, hy]
    · exact NikLI.congr hs0 (fun y hy => by simp [Function.update_apply, hy]) rfl rfl
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have h22 : s.ρ 22 = j := by
      have : (s.ρ 22 : ℤ) = j := hc
      exact_mod_cast this
    have := nik_code_round hCls hCd hIr hPr hpI hBeq hBN hN lay hd hspR hj hs h22
    refine this.mono le_rfl ?_
    rintro σ' r' ⟨s', rfl, rfl, h22', hs'⟩
    refine ⟨by simp [SlSt.σ, h22'], ⟨⟨Function.update s'.ρ 22 (j+1), s'.μ, s'.r⟩, ?_, rfl, ?_⟩⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 22 <;> simp [Function.update_apply, hy]
    · exact NikLI.congr hs' (fun y hy => by simp [Function.update_apply, hy]) rfl rfl
  · rintro σ r hc ⟨s, rfl, rfl, hs⟩
    exact ⟨s, rfl, subset_rfl, hs⟩
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have := slEsr (r := s.r) (lim := lim) (σ := s.σ) (ρ := s.ρ) (B := B) (fun x => rfl) hBw (v 15) trivial
    obtain ⟨rows, -, -, -, -, -, -, -, -, -, e15, -⟩ := hs
    simp only [slEv, e15] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the cells read by the prelude
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The record cells read by the prelude of `ireq`. -/
theorem NikB.ireq_reads (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) :
    ∃ dsc geo pickTab reqTab : ℕ,
      (mem0 (o.r₀+1) = o.rd ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (o.rd+2) = dsc ∧ ((o.rd+2 : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (o.rd+3) = geo ∧ ((o.rd+3 : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (geo+5) = pickTab ∧ ((geo+5 : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (pickTab+z.val) = ((o.tau z).val : ℤ) ∧ ((pickTab+z.val : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (dsc+5) = reqTab ∧ ((dsc+5 : ℕ) : ℤ) ∈ live0) ∧
      (mem0 (reqTab+z.val) = ((o.D.request z : ℕ) : ℤ) ∧ ((reqTab+z.val : ℕ) : ℤ) ∈ live0) ∧
      (mem0 dsc = (h2QSites x hp : ℤ) ∧ ((dsc : ℕ) : ℤ) ∈ live0) ∧
      (o.r₀+1 < o.fr₀ ∧ o.rd+3 < o.fr₀ ∧ dsc+5 < o.fr₀ ∧ geo+5 < o.fr₀ ∧ pickTab+z.val < o.fr₀ ∧
        reqTab+z.val < o.fr₀ ∧ dsc < o.fr₀) := by
  obtain ⟨hn, source, plan, b, hb, hRo⟩ := hB.env
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, hSh⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -, -, -, -,
    hReq, hqwMem, -, -, -, -, -, hReqle, hReqD, -, -, -, -, -, -, -, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, hGpick, hGp1, hGp2, hGk1, hGk2, hGu1, hGu2⟩ := hGeo
  have hreq : z.val < h2QReqs x hp := z.isLt
  have hz1 := hreq
  refine ⟨dsc, geo, pickTab, reqTab, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa using h2q3ns3_seg_get hSeg0 1 (by simp)
  · exact h2q3m6_span_mem hDense0 1 (by norm_num)
  · simpa using h2q3ns3_seg_get hSegR 2 (by simp)
  · exact h2q3m6_span_mem hDenseR 2 (by norm_num)
  · simpa using h2q3ns3_seg_get hSegR 3 (by simp)
  · exact h2q3m6_span_mem hDenseR 3 (by norm_num)
  · simpa using h2q3ns3_seg_get hGSeg 5 (by simp)
  · exact h2q3m6_span_mem hGDense 5 (by norm_num)
  · exact_mod_cast hGpick z
  · exact h2q3m6_span_mem hGk2 z.val hreq
  · simpa using h2q3ns3_seg_get hDSeg 5 (by simp)
  · exact h2q3m6_span_mem hDDense 5 (by norm_num)
  · exact_mod_cast (hReq z).1
  · exact h2q3m6_span_mem hReqD z.val hreq
  · simpa using h2q3ns3_seg_get hDSeg 0 (by simp)
  · simpa using h2q3m6_span_mem hDDense 0 (by norm_num)
  · have h1 := hz1; have h2 := hr0fr; have h3 := hfrd; have h4 := hrdfr; have h5 := hDle
    have h6 := hReqle; have h7 := hGle; have h8 := hGk1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end

end

end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the prelude
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- A straight-line segment followed by the rest. -/
theorem nikSegK (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) {r0 : Set ℤ} (hr : s.r ⊆ r0)
    (h : smOk nikE0 lim P d B l s) {s₂ : Stmt} {Tr : ℕ} {Q : State → Set ℤ → Prop}
    (hrest : ∀ r', (smRun nikE0 l s).r ⊆ r' →
      IEnds lim P d s₂ (smRun nikE0 l s).σ r' Tr Q) :
    IEnds lim P d (smStmt l ;; s₂) s.σ r0 (smCost nikE0 l s+Tr) Q := by
  refine IEnds.seq (smCost nikE0 l s) (nikSeg hB l s r0 hr h) ?_ (Nat.le_add_right _ _)
  rintro σ' r' ⟨rfl, hr'⟩
  simpa using hrest r' hr'

/-- The registers after the prelude. -/
def NikIqReg (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (g ws out : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = o.r₀ ∧ s.ρ 1 = g ∧ s.ρ 2 = z.val ∧ s.ρ 3 = ws ∧ s.ρ 4 = out ∧
  s.ρ 9 = (o.tau z).val ∧ s.ρ 11 = o.D.request z ∧ s.ρ 12 = h2QSites x hp ∧ s.ρ 13 = o.F ∧
  s.ρ 14 = o.L ∧ s.ρ 15 = o.NC

theorem nik_ireq_pre (hBeq : (B : ℤ) = lim.word)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {s0 : SlSt} (h0 : s0.ρ 0 = o.r₀) (h1 : s0.ρ 1 = g) (h2 : s0.ρ 2 = z.val) (h3 : s0.ρ 3 = ws)
    (h4 : s0.ρ 4 = out) (hμ : s0.μ = mem0) (hr : s0.r = live0) :
    smOk nikE0 lim P d B nikIreqPre s0 ∧ smCost nikE0 nikIreqPre s0 ≤ 100 ∧
    NikIqReg o z g ws out (smRun nikE0 nikIreqPre s0) ∧
    (smRun nikE0 nikIreqPre s0).μ = mem0 ∧ (smRun nikE0 nikIreqPre s0).r = live0 := by
  obtain ⟨dsc, geo, pickTab, reqTab, ⟨a1, l1⟩, ⟨a2, l2⟩, ⟨a3, l3⟩, ⟨a4, l4⟩, ⟨a5, l5⟩,
    ⟨a6, l6⟩, ⟨a7, l7⟩, ⟨a8, l8⟩, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hBN.ireq_reads
  obtain ⟨⟨rF, lF⟩, ⟨rL, lL⟩, ⟨rN, lN⟩⟩ := hBN.reads hN
  subst hμ hr
  have hfr := hBN.hfr
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have h100 : 100 ≤ B := by have := hBN.hstd.const_le; omega
  have l1' : (o.r₀:ℤ)+1 ∈ s0.r := by simpa using l1
  have l2' : (o.rd:ℤ)+2 ∈ s0.r := by simpa using l2
  have l3' : (o.rd:ℤ)+3 ∈ s0.r := by simpa using l3
  have l4' : (geo:ℤ)+5 ∈ s0.r := by simpa using l4
  have l5' : (pickTab:ℤ)+(z.val:ℤ) ∈ s0.r := by simpa using l5
  have l6' : (dsc:ℤ)+5 ∈ s0.r := by simpa using l6
  have l7' : (reqTab:ℤ)+(z.val:ℤ) ∈ s0.r := by simpa using l7
  have lF' : (g:ℤ)+1 ∈ s0.r := by simpa using lF
  have lL' : (g:ℤ)+2 ∈ s0.r := by simpa using lL
  have lN' : (g:ℤ)+4 ∈ s0.r := by simpa using lN
  have hrun : ∀ (f : SlSt → ℕ → ℤ) (n : ℕ), True := fun _ _ => trivial
  have hok : smOk nikE0 lim P d B nikIreqPre s0 := by
    simp [smOk, nikIreqPre, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3, h4, a1, a2, a3, a4, a5, a6, a7, a8, rF, rL, rN, l1', l2', l3', l4', l5', l6', l7', lF', lL', lN', l8]
    and_intros <;> first | omega | skip
  refine ⟨hok, ?_, ?_, ?_, ?_⟩
  · simp [smCost, nikIreqPre, Sm.cost, Expr.cost]
  · have hS8 := a8
    unfold NikIqReg
    generalize h2QSites x hp = S at hS8 ⊢
    simp [smRun, Sm.step, nikIreqPre, slEv, Function.update_apply, h0, h1, h2, h3, h4, a1, a2, a3, a4, a5, a6, a7, hS8, rF, rL, rN]
  · simp [smRun, Sm.step, nikIreqPre, slEv, Function.update_apply]
  · simp [smRun, Sm.step, nikIreqPre, slEv, Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the hoisted query-data loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The registers the query-data loop reads. -/
def NikQReg (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp))
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) (ρ0 : ℕ → ℕ) : Prop :=
  ρ0 0 = o.r₀ ∧ ρ0 2 = z.val ∧ ρ0 12 = h2QSites x hp ∧ ρ0 13 = o.F ∧ ρ0 17 = lay.qbA

/-- The invariant of the query-data loop, after `f` units. -/
def NikQI (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) (ρ0 : ℕ → ℕ) (f : ℕ)
    (s : SlSt) : Prop :=
  (∀ y, y ≠ 18 → y ≠ 19 → s.ρ y = ρ0 y) ∧
  (∀ y, (y < lay.qbA ∨ lay.qbA+f*(h2QSites x hp*2) ≤ y) → s.μ y = mem0 y) ∧ live0 ⊆ s.r ∧
  ∀ (f' : ℕ) (h : f' < o.F), f' < f →
    H2Q3NQAt ((o.G.fam (o.tau z)).U ⟨f', h⟩) (o.G.qword (o.tau z) (o.D.query z) ⟨f', h⟩) s.μ s.r
      (lay.qbA+f'*(h2QSites x hp*2)) (lay.qbA+f'*(h2QSites x hp*2)+2*h2QSites x hp)

theorem nik_qi_zero (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {s : SlSt}
    {ρ0 : ℕ → ℕ} (hρ : ∀ y, y ≠ 18 → y ≠ 19 → s.ρ y = ρ0 y) (hμ : s.μ = mem0) (hr : live0 ⊆ s.r) :
    NikQI o z mem0 live0 lay ρ0 0 s := by
  refine ⟨hρ, fun y _ => by rw [hμ], hr, fun f' h h0 => by omega⟩

theorem nik_qb_arith (a S f y : ℕ) (hy : y < a ∨ a+(f+1)*(S*2) ≤ y) :
    (y < a+f*(S*2) ∨ a+f*(S*2)+2*S ≤ y) ∧ (y < a ∨ a+f*(S*2) ≤ y) := by
  have e : (f+1)*(S*2) = f*(S*2)+2*S := by ring
  rw [e] at hy
  generalize f*(S*2) = t at *
  omega

theorem nik_qb_arith2 (a S f f' n y : ℕ) (hlt : f' < f) (hn : n ≤ S)
    (hy : y < a+f'*(S*2)+2*n) : y < a+f*(S*2) := by
  have : (f'+1)*(S*2) ≤ f*(S*2) := Nat.mul_le_mul_right _ hlt
  have e : (f'+1)*(S*2) = f'*(S*2)+2*S := by ring
  rw [e] at this
  generalize f'*(S*2) = t at *
  generalize f*(S*2) = u at *
  omega

set_option maxHeartbeats 1600000 in
theorem nik_qunit_round {cq : ℕ} {pq : ℕ} (hqu : H2Q3NQunitL C Q Nb M ε ps cq pq P)
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hd : d+6 ≤ lim.depth) {ρ0 : ℕ → ℕ} {f : ℕ} (hf : f < o.F) {s : SlSt} (hρ0 : NikQReg o z lay ρ0) (hs : NikQI o z mem0 live0 lay ρ0 f s)
    (h18 : s.ρ 18 = f) :
    IEnds lim P d (.call pq [v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2] 19 ;; .set 19 (k 0))
      s.σ s.r (20+cq*((h2QSites x hp+1)*(o.nmax+2)))
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r = r' ∧ s'.ρ 18 = f ∧ NikQI o z mem0 live0 lay ρ0 (f+1) s' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  obtain ⟨hfr, hSO, hlive, hprev⟩ := hs
  obtain ⟨g0, g2, g12, g13, g17⟩ := hρ0
  have e0 : s.ρ 0 = o.r₀ := (hfr 0 (by norm_num) (by norm_num)).trans g0
  have e2 : s.ρ 2 = z.val := (hfr 2 (by norm_num) (by norm_num)).trans g2
  have e12 : s.ρ 12 = h2QSites x hp := (hfr 12 (by norm_num) (by norm_num)).trans g12
  have e13 : s.ρ 13 = o.F := (hfr 13 (by norm_num) (by norm_num)).trans g13
  have e17 : s.ρ 17 = lay.qbA := (hfr 17 (by norm_num) (by norm_num)).trans g17
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hfit := nik_hdr_fits (o := o) (ws := ws) lay
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
  have hib := lay.hib; have hcap := lay.hcap; have htab := lay.htab; have hhdr := lay.hhdr
  have hqa_le := lay.qa_le hf
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have hSame : ∀ y < ws, s.μ y = mem0 y := fun y hy => hSO y (Or.inl (by omega))
  have hBN' := hBN.frame hSame hlive
  have hS2 : h2QSites x hp*2 ≤ B := by
    have : 5^(h2QSites x hp) > h2QSites x hp := Nat.lt_pow_self (by norm_num)
    have h3 : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
    clear * - this h3 h5B; omega
  have hqaB : lay.qbA+f*(h2QSites x hp*2) ≤ B := by
    have := Nat.zero_le (5^(h2QSites x hp)); have := Nat.zero_le (o.F*lay.capA)
    linarith
  have hspq : lay.qbA+f*(h2QSites x hp*2)+2*h2QSites x hp ≤ lim.space := by
    have := Nat.zero_le (5^(h2QSites x hp)); have := Nat.zero_le (o.F*lay.capA)
    linarith
  have hfrq : o.fr₀ ≤ lay.qbA+f*(h2QSites x hp*2) := by
    have := hBN.hfr
    clear * - this hws hu hsc hqb; omega
  have e10 : ([v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2] : List Expr).map
      (fun e => (slEv s.ρ e : ℤ)) = [(o.r₀ : ℤ), (z.val : ℤ), (f : ℤ),
      ((lay.qbA+f*(h2QSites x hp*2) : ℕ) : ℤ)] := by
    simp [slEv, e0, e2, e12, e17, h18]; ring
  have hq := hqu lim (d+1) o s.μ s.r z ⟨f, hf⟩ (lay.qbA+f*(h2QSites x hp*2)) hBN'.env hBN.hstd
    (by clear * - hd; omega) hfrq hspq
  rw [← e10] at hq
  have hargs : ∀ e ∈ [v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2], slRok s.ρ B e := by
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · have h2B : 2 ≤ B := by have := hBN.hstd.const_le; omega
      have eM : f*(h2QSites x hp*2) = f*h2QSites x hp*2 := by ring
      have h1 : f*h2QSites x hp*2 ≤ B := by clear * - hqaB eM; omega
      have h2 : f*h2QSites x hp ≤ B := by clear * - hqaB eM; omega
      simp [slRok, slEv, e17, e12, h18]
      exact ⟨⟨h2, h2B, h1⟩, by first | (clear * - hqaB eM; omega) | nlinarith [hqaB]⟩
  have hB0 : (0 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.zero_le B) hBw
  refine IEnds.mono (IEnds.seq (T := 20+cq*((h2QSites x hp+1)*(o.nmax+2))) (18+cq*((h2QSites x hp+1)*(o.nmax+2)))
    (nikCallS hBw (r := s.r) subset_rfl hargs (by clear * - hd; omega)
      (18+cq*((h2QSites x hp+1)*(o.nmax+2))) hq (by simp [Expr.cost])
      (Q := fun σ' r' => ∃ (ret : ℤ) (μ' : ℕ → ℤ), σ' = ⟨Function.update s.σ.loc 19 ret, μ'⟩ ∧
        (∀ y, (y < lay.qbA+f*(h2QSites x hp*2) ∨
          lay.qbA+f*(h2QSites x hp*2)+2*h2QSites x hp ≤ y) → μ' y = s.μ y) ∧ s.r ⊆ r' ∧
        H2Q3NQAt ((o.G.fam (o.tau z)).U ⟨f, hf⟩) (o.G.qword (o.tau z) (o.D.query z) ⟨f, hf⟩) μ' r'
          (lay.qbA+f*(h2QSites x hp*2)) (lay.qbA+f*(h2QSites x hp*2)+2*h2QSites x hp)) ?_) ?_
    (by clear * -; omega)) (by clear * -; omega) (fun _ _ h => h)
  · rintro ret μ' r' ⟨hso, hlr, hqa⟩
    exact ⟨ret, μ', rfl, hso, hlr, hqa⟩
  · rintro σ' r' ⟨ret, μ', rfl, hso, hlr, hqa⟩
    refine IEnds.mono (IEnds.set (σ := ⟨Function.update s.σ.loc 19 ret, μ'⟩) (r := r') (x := 19)
      (e := k 0) (T := 2) (by simpa [Expr.Safe] using hB0) trivial (by simp [Expr.cost]) ?_)
      (by clear * -; omega) (fun _ _ h => h)
    refine ⟨⟨Function.update s.ρ 19 0, μ', r'⟩, ?_, rfl, ?_, ?_⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
      funext y; by_cases hy : y = 19 <;> simp [Function.update_apply, hy]
    · simp [Function.update_apply, h18]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro y h1 h2
        simp [Function.update_apply, h2]
        exact hfr y h1 h2
      · intro y hy
        obtain ⟨hy', hy2⟩ := nik_qb_arith lay.qbA (h2QSites x hp) f y hy
        exact (hso y hy').trans (hSO y hy2)
      · exact hlive.trans hlr
      · intro f' h hlt
        by_cases hff : f' = f
        · subst hff; exact hqa
        · have hlt' : f' < f := by omega
          refine nik_qa_frame (hprev f' h hlt') (fun y hy1 hy2 => ?_) hlr
          apply hso
          left
          exact nik_qb_arith2 lay.qbA (h2QSites x hp) f f' _ y hlt' (hN.hnS (o.tau z) ⟨f', h⟩) hy2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the query-data loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

theorem NikQI.congr {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws} {ρ0 : ℕ → ℕ}
    {f : ℕ} {s s' : SlSt} (h : NikQI o z mem0 live0 lay ρ0 f s)
    (hρ : ∀ y, y ≠ 18 → s'.ρ y = s.ρ y) (hμ : s'.μ = s.μ) (hr : s'.r = s.r) :
    NikQI o z mem0 live0 lay ρ0 f s' := by
  obtain ⟨hf, rest⟩ := h
  refine ⟨fun y h1 h2 => ?_, ?_⟩
  · rw [hρ _ h1]; exact hf y h1 h2
  · rw [hμ, hr]; exact rest

/-- The time of the query-data loop. -/
def nikQT (cq : ℕ) (o : H2Q3NObj C x hp) : ℕ :=
  (∑ j ∈ Finset.range o.F, (Expr.cost (v 13)+(20+cq*((h2QSites x hp+1)*(o.nmax+2)))+7))+
    Expr.cost (v 13)+5

theorem nik_qunit_loop {cq pq : ℕ} (hqu : H2Q3NQunitL C Q Nb M ε ps cq pq P)
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
    (hd : d+6 ≤ lim.depth) {ρ0 : ℕ → ℕ} (hρ0 : NikQReg o z lay ρ0) {s0 : SlSt}
    (hs0 : NikQI o z mem0 live0 lay ρ0 0 s0) :
    IEnds lim P d (.for 18 (v 13) (.call pq [v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2] 19 ;;
      .set 19 (k 0))) s0.σ s0.r (nikQT cq o)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ s.r ⊆ r' ∧ NikQI o z mem0 live0 lay ρ0 o.F s := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hFB : (o.F : ℤ) ≤ lim.word := by
    refine le_trans ?_ hBw
    obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
    have h1 := hN.hFS
    have h2 : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
    have h3 : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
    have : o.F ≤ B := by clear * - h1 h2 h3 h5B; omega
    exact_mod_cast this
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 18) (hi := v 13)
    (fun j σ r => ∃ s : SlSt, σ = s.σ ∧ r = s.r ∧ NikQI o z mem0 live0 lay ρ0 j s)
    o.F (fun j => 20+cq*((h2QSites x hp+1)*(o.nmax+2))) ?_ ?_ ?_ ?_ hFB le_rfl
  · refine ⟨⟨Function.update s0.ρ 18 0, s0.μ, s0.r⟩, ?_, rfl, ?_⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 18 <;> simp [Function.update_apply, hy]
    · exact NikQI.congr hs0 (fun y hy => by simp [Function.update_apply, hy]) rfl rfl
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have h18 : s.ρ 18 = j := by
      have : (s.ρ 18 : ℤ) = j := hc
      exact_mod_cast this
    have := nik_qunit_round hqu hBeq hBN hN lay hd hj hρ0 hs h18
    refine this.mono le_rfl ?_
    rintro σ' r' ⟨s', rfl, rfl, h18', hs'⟩
    refine ⟨by simp [SlSt.σ, h18'], ⟨⟨Function.update s'.ρ 18 (j+1), s'.μ, s'.r⟩, ?_, rfl, ?_⟩⟩
    · simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y; by_cases hy : y = 18 <;> simp [Function.update_apply, hy]
    · exact NikQI.congr hs' (fun y hy => by simp [Function.update_apply, hy]) rfl rfl
  · rintro σ r hc ⟨s, rfl, rfl, hs⟩
    exact ⟨s, rfl, subset_rfl, hs⟩
  · rintro j σ r hj hc ⟨s, rfl, rfl, hs⟩
    have := slEsr (r := s.r) (lim := lim) (σ := s.σ) (ρ := s.ρ) (B := B) (fun x => rfl) hBw (v 13) trivial
    obtain ⟨hfr, -⟩ := hs
    have e13 : s.ρ 13 = o.F := (hfr 13 (by norm_num) (by norm_num)).trans hρ0.2.2.2.1
    simp only [slEv, e13] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the layout registers
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

theorem nik_ireq_lay (hBeq : (B : ℤ) = lim.word)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    {s : SlSt} (h3 : s.ρ 3 = ws) (h4 : s.ρ 4 = out) (h12 : s.ρ 12 = h2QSites x hp)
    (h13 : s.ρ 13 = o.F) (h14 : s.ρ 14 = o.L) :
    smOk nikE0 lim P d B nikIreqLay s ∧ smCost nikE0 nikIreqLay s ≤ 60 ∧
    (smRun nikE0 nikIreqLay s).ρ 17 = (nikLayOf o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws).qbA ∧
    (smRun nikE0 nikIreqLay s).ρ 20 = 0 ∧ (smRun nikE0 nikIreqLay s).ρ 21 = out ∧
    (∀ y, y ≠ 17 → y ≠ 20 → y ≠ 21 → (smRun nikE0 nikIreqLay s).ρ y = s.ρ y) ∧
    (smRun nikE0 nikIreqLay s).μ = s.μ ∧ (smRun nikE0 nikIreqLay s).r = s.r := by
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hfit := nik_hdr_fits (o := o) (ws := ws) (nikLayOf o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have h100 : 100 ≤ B := by have := hBN.hstd.const_le; omega
  simp only [nikLayOf] at hfit
  have hok : smOk nikE0 lim P d B nikIreqLay s := by
    simp [smOk, nikIreqLay, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h3, h4, h12, h13, h14]
    have key : ws + o.F*(o.L+1) + o.L*3 + 14 + h2QSites x hp + o.L + 8 ≤ B := by
      have a1 := Nat.zero_le (h2QSites x hp*o.F*2)
      have a2 := Nat.zero_le (5^h2QSites x hp)
      have a3 := Nat.zero_le (o.F*((5^h2QSites x hp+5^h2QSites x hp*5^h2QSites x hp)*2))
      have a4 := Nat.zero_le (o.F*2)
      linarith
    have a5 := Nat.zero_le (o.F*(o.L+1))
    and_intros <;> first | linarith | omega
  refine ⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [smCost, nikIreqLay, Sm.cost, Expr.cost]
  · simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply, nikLayOf, h3, h4, h12, h13, h14]
  · simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply]
  · simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply, h4]
  · intro y h1 h2 h3'
    simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply, h1, h2, h3']
  · simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply]
  · simp [smRun, Sm.step, nikIreqLay, slEv, Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: `ireq` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The time of `ireq`. -/
def nikReqCost (c7a cd cq c1 cp : ℕ) (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) : ℕ :=
  300+30*h2QSites x hp+nikQT cq o+nikCodeT c7a cd c1 cp o z

theorem nik_qb_region (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) :
    ws ≤ lay.qbA ∧ lay.qbA+o.F*(h2QSites x hp*2) ≤ ws+h2Q3NIWs o := by
  have hfit := nik_hdr_fits (o := o) (ws := ws) lay
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk
  have hib := lay.hib; have htab := lay.htab; have hhdr := lay.hhdr
  have e : h2QSites x hp*o.F*2 = o.F*(h2QSites x hp*2) := by ring
  have a2 := Nat.zero_le (5^h2QSites x hp)
  have a3 := Nat.zero_le (o.F*lay.capA)
  have a4 := Nat.zero_le (o.F*(o.L+1))
  constructor
  · linarith
  · linarith

set_option maxHeartbeats 3200000 in
theorem nik_ireq_imeets {c7a cd cq c1 cp : ℕ} {Ai : H2Q3NIAddr} {pR pI pW : ℕ}
    (hCls : H2Q3SClassSpec C c7a Ai.toS P) (hCd : H2Q3NCdigL C cd Ai.cdig P)
    (hqu : H2Q3NQunitL C Q Nb M ε ps cq Ai.qunit P)
    (hIr : H2Q3NIrouteSpec c1 Ai P) (hPr : H2Q3NProdL cp Ai.prod P)
    (hpR : P[pR]? = some (nikIreq Ai.qunit pI pW))
    (hpI : P[pI]? = some (nikIcode Ai.cdig Ai.valid Ai.ctx Ai.iroute Ai.prod))
    (hpW : P[pW]? = some h2q3nikPow5)
    (hBeq : (B : ℤ) = lim.word) (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hN : NikNum o) (hd : d+6 ≤ lim.depth)
    (hspR : out+h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space) :
    IMeets lim P pR d [(o.r₀ : ℤ), (g : ℤ), (z.val : ℤ), (ws : ℤ), (out : ℤ)] mem0 live0
      (nikReqCost c7a cd cq c1 cp o z)
      (fun ret μ' r' => ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length = h2Q3NRCnt o z ∧
        l.Nodup ∧ (∀ e, e ∈ l ↔ h2Q3NRte o z e) ∧ (∀ e ∈ l, e.length = 3+2*o.F) ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3NIWs o ≤ y) ∧
          (y < out ∨ out+h2Q3NRCnt o z*(3+2*o.F) ≤ y)) mem0 μ' ∧ live0 ⊆ r' ∧
        oracleLightDenseSpan r' out (l.length*(3+2*o.F)) ∧ Seg μ' out l.flatten) := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  refine IMeets.of_body hpR ?_
  have e0 : (⟨frame [(o.r₀ : ℤ), (g : ℤ), (z.val : ℤ), (ws : ℤ), (out : ℤ)], mem0⟩ : State) =
      (m3init [o.r₀, g, z.val, ws, out] mem0 live0).σ := by
    rw [m3init_σ]; simp
  rw [e0]
  unfold nikIreq
  obtain ⟨hok, hc, hreg, hμ, hr⟩ := nik_ireq_pre (P := P) (d := d) hBeq hBN hN
    (s0 := m3init [o.r₀, g, z.val, ws, out] mem0 live0) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨q0, q1, q2, q3, q4, q9, q11, q12, q13, q14, q15⟩ := hreg
  set se := m3init [o.r₀, g, z.val, ws, out] mem0 live0 with hse
  set T3 := 100+(40+30*h2QSites x hp)+(60+(nikQT cq o+(nikCodeT c7a cd c1 cp o z+5))) with hT3
  refine IEnds.mono (nikSegK hBw nikIreqPre se subset_rfl hok
    (Tr := (40+30*h2QSites x hp)+(60+(nikQT cq o+(nikCodeT c7a cd c1 cp o z+5)))) ?_)
    (by unfold nikReqCost; omega) (fun _ _ h => h)
  intro r1 hr1
  set s1 : SlSt := ⟨(smRun nikE0 nikIreqPre se).ρ, (smRun nikE0 nikIreqPre se).μ, r1⟩ with hs1
  have hs1μ : s1.μ = mem0 := hμ
  have hs1r : live0 ⊆ s1.r := by rw [hs1]; show live0 ⊆ r1; rw [hr] at hr1; exact hr1
  have hρ1 : ∀ y, s1.ρ y = (smRun nikE0 nikIreqPre se).ρ y := fun y => rfl
  have hSw : ((h2QSites x hp : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hBw
    have : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
    have h3 : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
    have : h2QSites x hp ≤ B := by clear * - this h3 h5B; omega
    exact_mod_cast this
  have hp5 := nikPow5_imeets nikE0 (d := d+1) hBw hpW (h2QSites x hp) s1.μ s1.r h5B hSw
  have e1 : ([v 12] : List Expr).map (fun e => (slEv s1.ρ e : ℤ)) = [((h2QSites x hp : ℕ) : ℤ)] := by
    simp [slEv, hρ1, q12]
  rw [← e1] at hp5
  refine IEnds.mono (nikCallK hBw (s := s1) (r := r1) subset_rfl
    (by intro e he; simp at he; subst he; trivial) (by clear * - hd; omega)
    (40+30*h2QSites x hp) hp5 (by simp [Expr.cost]; omega)
    (Tr := 60+(nikQT cq o+(nikCodeT c7a cd c1 cp o z+5))) ?_) (by omega) (fun _ _ h => h)
  rintro ret μ' r' ⟨hret, hμ', hr'⟩
  have hret0 : 0 ≤ ret := by rw [hret]; exact Int.natCast_nonneg _
  refine ⟨hret0, ?_⟩
  set s2 := nikAfter s1 16 ret μ' r' with hs2
  have hs2ρ : ∀ y, y ≠ 16 → s2.ρ y = s1.ρ y := fun y hy => by
    simp [hs2, nikAfter, Function.update_apply, hy]
  have hs2μ : s2.μ = mem0 := by rw [hs2]; show μ' = _; rw [hμ', hs1μ]
  have hs2r : live0 ⊆ s2.r := hs1r.trans hr'
  obtain ⟨hlok, hlc, hl17, hl20, hl21, hlfr, hlμ, hlr⟩ := nik_ireq_lay (P := P) (d := d) hBeq hBN
    (s := s2) (by rw [hs2ρ _ (by norm_num), hρ1]; exact q3) (by rw [hs2ρ _ (by norm_num), hρ1]; exact q4)
    (by rw [hs2ρ _ (by norm_num), hρ1]; exact q12) (by rw [hs2ρ _ (by norm_num), hρ1]; exact q13)
    (by rw [hs2ρ _ (by norm_num), hρ1]; exact q14)
  refine IEnds.mono (nikSegK hBw nikIreqLay s2 (r0 := r') subset_rfl hlok
    (Tr := nikQT cq o+(nikCodeT c7a cd c1 cp o z+5)) ?_) (by omega) (fun _ _ h => h)
  intro r3 hr3
  set lay := nikLayOf o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws with hlay
  set s3 : SlSt := ⟨(smRun nikE0 nikIreqLay s2).ρ, (smRun nikE0 nikIreqLay s2).μ, r3⟩ with hs3
  have hs3μ : s3.μ = mem0 := by rw [hs3]; show (smRun nikE0 nikIreqLay s2).μ = _; rw [hlμ, hs2μ]
  have hs3r : live0 ⊆ s3.r := by
    rw [hs3]; show live0 ⊆ r3; rw [hlr] at hr3; exact hs2r.trans hr3
  have hs3ρ : ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 20 → y ≠ 21 → s3.ρ y = s1.ρ y := fun y h1 h2 h3 h4 => by
    show (smRun nikE0 nikIreqLay s2).ρ y = _
    rw [hlfr y h2 h3 h4, hs2ρ y h1]
  have hρ0 : NikQReg o z lay s3.ρ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3ρ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hρ1]; exact q0
    · rw [hs3ρ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hρ1]; exact q2
    · rw [hs3ρ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hρ1]; exact q12
    · rw [hs3ρ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hρ1]; exact q13
    · exact hl17
  have hqi0 : NikQI o z mem0 live0 lay s3.ρ 0 s3 := nik_qi_zero lay (fun y _ _ => rfl) hs3μ hs3r
  refine IEnds.mono (IEnds.seq (T := nikQT cq o+(nikCodeT c7a cd c1 cp o z+5)) (nikQT cq o)
    (nik_qunit_loop hqu hBeq hBN hN lay hd hρ0 hqi0) ?_ (Nat.le_add_right _ _)) le_rfl (fun _ _ h => h)
  rintro σ4 r4 ⟨s4, rfl, hr4, hs4⟩
  obtain ⟨hf4, hSO4, hlive4, hprev4⟩ := hs4
  have R : ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → s4.ρ y = s1.ρ y :=
    fun y h16 h17 h18 h19 h20 h21 => by rw [hf4 y h18 h19]; exact hs3ρ y h16 h17 h20 h21
  have hret5 : s4.ρ 16 = 5^(h2QSites x hp) := by
    rw [hf4 16 (by norm_num) (by norm_num)]
    show (smRun nikE0 nikIreqLay s2).ρ 16 = _
    rw [hlfr 16 (by norm_num) (by norm_num) (by norm_num)]
    have : ret.toNat = 5^(h2QSites x hp) := by rw [hret]; exact Int.toNat_natCast _
    simp [hs2, nikAfter, this]
  have hreg0 : ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → s4.ρ y = (smRun nikE0 nikIreqPre se).ρ y :=
    R
  have hlev : s4.ρ 20 = 0 ∧ s4.ρ 21 = out := by
    rw [hf4 20 (by norm_num) (by norm_num), hf4 21 (by norm_num) (by norm_num)]
    exact ⟨hl20, hl21⟩
  obtain ⟨hq1, hq2⟩ := nik_qb_region (o := o) (x := x) (hp := hp) lay
  set s5 : SlSt := ⟨s4.ρ, s4.μ, r4⟩ with hs5
  have hLI0 : NikLI o z mem0 live0 g ws out lay 0 s5 := by
    refine ⟨fun _ => [], fun c hc => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s4.ρ 0 = _; rw [R 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q0
    · show s4.ρ 1 = _; rw [R 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q1
    · show s4.ρ 2 = _; rw [R 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q2
    · show s4.ρ 3 = _; rw [R 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q3
    · show s4.ρ 9 = _; rw [R 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q9
    · show s4.ρ 11 = _; rw [R 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q11
    · show s4.ρ 12 = _; rw [R 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q12
    · show s4.ρ 13 = _; rw [R 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q13
    · show s4.ρ 15 = _; rw [R 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact q15
    · exact hret5
    · simpa using hlev.1
    · simpa using hlev.2
    · intro y hy
      refine hSO4 y ?_
      rcases hy.1 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · exact hlive4.trans hr4
    · intro i h0 h1; simp at h1; omega
    · exact ⟨fun i hi => by simp at hi, fun f =>
        nik_qa_frame (hprev4 f.val f.isLt f.isLt) (fun y _ _ => rfl) hr4⟩
  refine IEnds.mono (IEnds.seq (T := nikCodeT c7a cd c1 cp o z+5) (nikCodeT c7a cd c1 cp o z)
    (nik_code_loop hCls hCd hIr hPr hpI hBeq hBN hN lay hd hspR hLI0) ?_ (Nat.le_add_right _ _))
    (by clear * -; omega) (fun _ _ h => h)
  rintro σ6 r6 ⟨s6, rfl, hr6, hs6⟩
  obtain ⟨rows, hrows, -, -, -, -, -, -, -, -, -, -, e20, e21, hSO, hlive, hdn, hseg, hqa⟩ := hs6
  obtain ⟨hnd, hmem, hlenR⟩ := nik_acc o hN.hNCd z rows (fun c hc => (hrows c hc).1)
    (fun c hc => (hrows c hc).2.1)
  have hLen : ∀ e ∈ (List.range o.NC).flatMap rows, e.length = 3+2*o.F := by
    intro e he
    obtain ⟨c, hc, hec⟩ := List.mem_flatMap.1 he
    exact (hrows c (List.mem_range.1 hc)).2.2 e hec
  generalize hLd : (List.range o.NC).flatMap rows = L at *
  have hsB : lim.space ≤ B := by have := hBN.hstd.space_le; omega
  have hLB : L.length ≤ B := by
    have h1 : L.length ≤ L.length*(3+2*o.F) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hlenR] at h1 ⊢
    have h2 : h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space := by omega
    clear * - h1 h2 hsB; omega
  have hok : smOk nikE0 lim P d B [.set 0 (v 20)] s6 := by
    simp [smOk, Sm.ok, slRok, slEv, e20, hlenR]
  refine IEnds.mono (nikSeg hBw [.set 0 (v 20)] s6 r6 hr6 hok) (by simp [smCost, Sm.cost, Expr.cost]) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  have hmemE : (smRun nikE0 [Sm.set 0 (v 20)] s6).σ.mem = s6.μ := by
    simp [smRun, Sm.step, SlSt.σ]
  have hrE : (smRun nikE0 [Sm.set 0 (v 20)] s6).r = s6.r := by simp [smRun, Sm.step]
  rw [hrE] at hr'
  refine ⟨L, ?_, hlenR, hnd, hmem, hLen, ?_, ?_, ?_, ?_⟩
  · simp [smRun, Sm.step, SlSt.σ, slEv, e20]
  · rw [hmemE]; rw [hlenR] at hSO; exact hSO
  · exact hlive.trans hr'
  · have : s6.r ⊆ r' := hr'
    intro i h0 h1
    have h2 : (((L.length*(3+2*o.F) : ℕ) : ℤ)) = ↑L.length * (3 + 2 * ↑o.F) := by push_cast; ring
    rw [← h2] at h1
    exact this (hdn i h0 h1)
  · rw [hmemE]; exact hseg

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the clock of one code against the spec's work
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)}

/-- The spec's work of one code, split off. -/
def nikW1 (o : H2Q3NObj C x hp) : ℕ :=
  (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3)

def nikW2 (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) : ℕ :=
  ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)

theorem nik_w1_aux (F L nm Y : ℕ) (hY : 1 ≤ Y) :
    (F+1)*(L+2)*(nm+2) ≤ (F+1)*((F+1)*(L+2)*(nm+2)+Y) ∧
    F*(F+1)*(L+2) ≤ (F+1)*((F+1)*(L+2)*(nm+2)+Y) ∧
    F*Y ≤ (F+1)*((F+1)*(L+2)*(nm+2)+Y) ∧ F+1 ≤ (F+1)*((F+1)*(L+2)*(nm+2)+Y) ∧
    1 ≤ (F+1)*((F+1)*(L+2)*(nm+2)+Y) := by
  have e : (F+1)*((F+1)*(L+2)*(nm+2)+Y) = (F+1)*(F+1)*(L+2)*(nm+2)+(F+1)*Y := by ring
  have h1 : F*(F+1)*(L+2) ≤ (F+1)*(F+1)*(L+2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ F))
  have h2 : (F+1)*(F+1)*(L+2) ≤ (F+1)*(F+1)*(L+2)*(nm+2) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : F*Y ≤ (F+1)*Y := Nat.mul_le_mul_right _ (Nat.le_succ F)
  have h4 : F+1 ≤ (F+1)*Y := Nat.le_mul_of_pos_right _ hY
  have h5 : (F+1)*(L+2)*(nm+2) ≤ (F+1)*(F+1)*(L+2)*(nm+2) := by
    have : (F+1)*(L+2) ≤ (F+1)*(F+1)*(L+2) := by
      rw [mul_assoc (F+1) (F+1)]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.mul_le_mul_right _ this
  rw [e]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem nik_w1_facts (o : H2Q3NObj C x hp) :
    (o.F+1)*(o.L+2)*(o.nmax+2) ≤ nikW1 o ∧ o.F*(o.F+1)*(o.L+2) ≤ nikW1 o ∧
    o.F*(h2QSites x hp+o.L+2)^3 ≤ nikW1 o ∧ o.F+1 ≤ nikW1 o ∧ 1 ≤ nikW1 o :=
  nik_w1_aux o.F o.L o.nmax _ (Nat.one_le_pow _ _ (by omega))

theorem nik_unit_cost_le (c7a c1 : ℕ) (hN : NikNum o) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (f : Fin o.F) :
    1+nikUCost c7a c1 o z code f.val+7 ≤ 308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3+
      c1*((h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)) := by
  have hUL : ((o.G.fam (o.tau z)).U f).L = o.L := by
    rw [(o.G.fam (o.tau z)).hL, (hN.hLn _).1]
  have hn := hN.hnS (o.tau z) f
  have hL' : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  unfold nikUCost
  rw [dif_pos f.isLt]
  simp only [Fin.eta, hUL, hL']
  have h1 : (((o.G.fam (o.tau z)).U f).n+o.L+2)^3 ≤ (h2QSites x hp+o.L+2)^3 :=
    Nat.pow_le_pow_left (by omega) _
  have h2 : (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).n+1)*(o.L+2) ≤
      (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h3 := Nat.mul_le_mul_left c7a h1
  have h4 := Nat.mul_le_mul_left c1 h2
  rw [mul_add] 
  omega

theorem nik_loop_cost_le (c7a c1 : ℕ) (hN : NikNum o) (z : Fin (h2QReqs x hp)) (code : ℕ) :
    nikLoopT c7a c1 o z code ≤ 6+o.F*(308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3)+
      c1*nikW2 o z code := by
  unfold nikLoopT
  have hv : Expr.cost (v 10) = 1 := by simp [Expr.cost]
  rw [hv, Finset.sum_range (fun j => 1+nikUCost c7a c1 o z code j+7)]
  have hsum : ∑ f : Fin o.F, (1+nikUCost c7a c1 o z code f.val+7) ≤
      ∑ f : Fin o.F, (308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3+
        c1*((h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) :=
    Finset.sum_le_sum fun f _ => nik_unit_cost_le c7a c1 hN z code f
  have hR : ∑ f : Fin o.F, (308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3+
        c1*((h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) =
      o.F*(308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3)+c1*nikW2 o z code := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    rfl
  have := hsum.trans hR.le
  omega

theorem nik_icost_le (c7a c1 cd cp : ℕ) (hN : NikNum o) (z : Fin (h2QReqs x hp)) (code : ℕ) :
    nikICost c7a c1 cd cp o z code ≤ (700+cd+3*c7a+c1+cp)*(nikW1 o+nikW2 o z code)+
      cp*(nikCnt o z code*(4+2*o.F)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := nik_w1_facts o
  have hloop := nik_loop_cost_le c7a c1 hN z code
  have hA : (o.F*(o.L+1)+1)*(o.nmax+2) ≤ nikW1 o :=
    le_trans (Nat.mul_le_mul_right _ (by nlinarith)) f1
  have hB : (o.F+1)*(o.L+2) ≤ nikW1 o :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) f1
  have hcd := Nat.mul_le_mul_left cd hA
  have hc7 := Nat.mul_le_mul_left c7a hB
  have hc7' : c7a*(o.F*((o.F+1)*(o.L+2))) ≤ c7a*nikW1 o :=
    Nat.mul_le_mul_left c7a (by rw [← mul_assoc]; exact f2)
  have hc7'' : c7a*(o.F*(h2QSites x hp+o.L+2)^3) ≤ c7a*nikW1 o := Nat.mul_le_mul_left c7a f3
  have hcp : cp*(o.F+1) ≤ cp*nikW1 o := Nat.mul_le_mul_left cp f4
  have hF : o.F ≤ nikW1 o := by omega
  have hF308 : 308*o.F ≤ 308*nikW1 o := Nat.mul_le_mul_left 308 hF
  have e1 : o.F*(308+c7a*((o.F+1)*(o.L+2))+c7a*(h2QSites x hp+o.L+2)^3) =
      308*o.F+c7a*(o.F*((o.F+1)*(o.L+2)))+c7a*(o.F*(h2QSites x hp+o.L+2)^3) := by ring
  have e2 : cp*(nikCnt o z code*(4+2*o.F)+o.F+1) = cp*(nikCnt o z code*(4+2*o.F))+cp*(o.F+1) := by ring
  unfold nikICost
  rw [e2]
  rw [e1] at hloop
  have e3 : (700+cd+3*c7a+c1+cp)*(nikW1 o+nikW2 o z code) =
      700*nikW1 o+cd*nikW1 o+3*(c7a*nikW1 o)+c1*nikW1 o+cp*nikW1 o+
      (700+cd+3*c7a+c1+cp)*nikW2 o z code := by ring
  have h1 : c1*nikW2 o z code ≤ (700+cd+3*c7a+c1+cp)*nikW2 o z code :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 0 ≤ cd*nikW1 o := Nat.zero_le _
  have h3 : 0 ≤ c1*nikW1 o := Nat.zero_le _
  rw [e3]
  nlinarith [hcd, hc7, hc7', hc7'', hcp, hF308, hloop, h1, f5]

theorem nik_cnt_sum (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (j : ℕ) :
    ∑ c ∈ Finset.range j, nikCnt o z c =
      {e | h2Q3NRte o z e ∧ ∃ c : ℕ, c < j ∧ e.getD 1 0 = (c : ℤ)}.ncard := by
  have hfin := h2q3nik_rte_finite o z
  induction j with
  | zero =>
    have : {e | h2Q3NRte o z e ∧ ∃ c : ℕ, c < 0 ∧ e.getD 1 0 = (c : ℤ)} = ∅ := by
      ext e; simp
    rw [this]; simp
  | succ j ih =>
    have hset : {e | h2Q3NRte o z e ∧ ∃ c : ℕ, c < j+1 ∧ e.getD 1 0 = (c : ℤ)} =
        {e | h2Q3NRte o z e ∧ ∃ c : ℕ, c < j ∧ e.getD 1 0 = (c : ℤ)} ∪ {e | nikRteC o z j e} := by
      ext e
      simp only [Set.mem_setOf_eq, Set.mem_union, nikRteC]
      constructor
      · rintro ⟨h, c, hc, he⟩
        by_cases hcj : c = j
        · subst hcj; exact Or.inr ⟨h, he⟩
        · exact Or.inl ⟨h, c, by omega, he⟩
      · rintro (⟨h, c, hc, he⟩ | ⟨h, he⟩)
        · exact ⟨h, c, by omega, he⟩
        · exact ⟨h, j, by omega, he⟩
    have hdis : Disjoint {e | h2Q3NRte o z e ∧ ∃ c : ℕ, c < j ∧ e.getD 1 0 = (c : ℤ)}
        {e | nikRteC o z j e} := by
      rw [Set.disjoint_left]
      rintro e ⟨-, c, hc, he⟩ ⟨-, he'⟩
      have : (c : ℤ) = j := he.symm.trans he'
      omega
    rw [Finset.sum_range_succ, ih, hset, Set.ncard_union_eq hdis
      (hfin.subset fun e he => he.1) (hfin.subset fun e he => he.1)]
    rfl

theorem nik_cnt_sum_le (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) :
    ∑ c ∈ Finset.range o.NC, nikCnt o z c ≤ h2Q3NRCnt o z := by
  rw [nik_cnt_sum]
  exact Set.ncard_le_ncard (fun e he => he.1) (h2q3nik_rte_finite o z)

set_option maxHeartbeats 3200000 in
theorem nik_reqcost_le (c7a cd cq c1 cp : ℕ) (hN : NikNum o) (z : Fin (h2QReqs x hp)) :
    nikReqCost c7a cd cq c1 cp o z ≤ (1000+(700+cd+3*c7a+c1+cp)+2*cp+cq)*h2Q3NIReqW o z := by
  obtain ⟨K, hK⟩ : ∃ K, K = 700+cd+3*c7a+c1+cp := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨f1, f2, f3, f4, f5⟩ := nik_w1_facts o
  have hReq : h2Q3NIReqW o z = (∑ code ∈ Finset.range o.NC, (nikW1 o+nikW2 o z code)) +
      h2Q3NRCnt o z*(3+2*o.F)+(o.F+1)*(h2QSites x hp+1)*(o.nmax+2)+1 := rfl
  set Wsum := ∑ code ∈ Finset.range o.NC, (nikW1 o+nikW2 o z code) with hW
  set Q0 := (o.F+1)*(h2QSites x hp+1)*(o.nmax+2) with hQ0
  set Rw := h2Q3NRCnt o z*(3+2*o.F) with hRw
  -- the code loop
  have hcode : nikCodeT c7a cd c1 cp o z ≤ 6+(68+K)*Wsum+cp*(4+2*o.F)*h2Q3NRCnt o z := by
    unfold nikCodeT
    have hv : Expr.cost (v 15) = 1 := by simp [Expr.cost]
    rw [hv]
    have hs : ∑ code ∈ Finset.range o.NC, (1+(60+nikICost c7a c1 cd cp o z code)+7) ≤
        ∑ code ∈ Finset.range o.NC, ((68+K)*(nikW1 o+nikW2 o z code)+
          cp*(4+2*o.F)*nikCnt o z code) := by
      refine Finset.sum_le_sum fun code _ => ?_
      have := nik_icost_le c7a c1 cd cp hN z code
      rw [← hK] at this
      have e : (68+K)*(nikW1 o+nikW2 o z code) = 68*(nikW1 o+nikW2 o z code)+K*(nikW1 o+nikW2 o z code) := by ring
      have e2 : cp*(4+2*o.F)*nikCnt o z code = cp*(nikCnt o z code*(4+2*o.F)) := by ring
      rw [e, e2]
      have : 68 ≤ 68*(nikW1 o+nikW2 o z code) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hR : ∑ code ∈ Finset.range o.NC, ((68+K)*(nikW1 o+nikW2 o z code)+
          cp*(4+2*o.F)*nikCnt o z code) = (68+K)*Wsum+
          cp*(4+2*o.F)*∑ code ∈ Finset.range o.NC, nikCnt o z code := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hc := nik_cnt_sum_le o z
    have : cp*(4+2*o.F)*∑ code ∈ Finset.range o.NC, nikCnt o z code ≤ cp*(4+2*o.F)*h2Q3NRCnt o z :=
      Nat.mul_le_mul_left _ hc
    omega
  -- the query loop
  have hq : nikQT cq o ≤ 6+(28+cq)*Q0 := by
    unfold nikQT
    have hv : Expr.cost (v 13) = 1 := by simp [Expr.cost]
    rw [hv, Finset.sum_const, Finset.card_range]
    simp only [smul_eq_mul]
    have hT : o.F*((h2QSites x hp+1)*(o.nmax+2)) ≤ Q0 := by
      rw [hQ0, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hF : o.F ≤ Q0 := by
      rw [hQ0]
      calc o.F ≤ o.F+1 := Nat.le_succ _
        _ = (o.F+1)*1*1 := by ring
        _ ≤ (o.F+1)*(h2QSites x hp+1)*(o.nmax+2) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    have e : o.F*(1+(20+cq*((h2QSites x hp+1)*(o.nmax+2)))+7) =
        28*o.F+cq*(o.F*((h2QSites x hp+1)*(o.nmax+2))) := by ring
    have := Nat.mul_le_mul_left cq hT
    have e2 : (28+cq)*Q0 = 28*Q0+cq*Q0 := by ring
    omega
  have hS : h2QSites x hp ≤ Q0 := by
    rw [hQ0]
    calc h2QSites x hp ≤ (o.F+1)*(h2QSites x hp+1)*1 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul le_rfl (by omega)
  unfold nikReqCost
  rw [hReq]
  have hRw2 : cp*(4+2*o.F)*h2Q3NRCnt o z ≤ 2*cp*Rw := by
    rw [hRw]
    have : 4+2*o.F ≤ 2*(3+2*o.F) := by omega
    calc cp*(4+2*o.F)*h2Q3NRCnt o z ≤ cp*(2*(3+2*o.F))*h2Q3NRCnt o z :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 2*cp*(h2Q3NRCnt o z*(3+2*o.F)) := by ring
  have e3 : (1000+K+2*cp+cq)*(Wsum+Rw+Q0+1) =
      1000*(Wsum+Rw+Q0+1)+K*Wsum+K*(Rw+Q0+1)+2*cp*Rw+2*cp*(Wsum+Q0+1)+cq*(Wsum+Rw+Q0+1) := by ring
  rw [e3]
  have e4 : (68+K)*Wsum = 68*Wsum+K*Wsum := by ring
  have e5 : (28+cq)*Q0 = 28*Q0+cq*Q0 := by ring
  have : cq*Q0 ≤ cq*(Wsum+Rw+Q0+1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith [hcode, hq, hRw2, hS, e4, e5]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKW11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq`: the library and its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The library: `ireq`, `icode`, `pow5` at offsets `0..2`. -/
def nikIreqLib (A : H2Q3NIAddr) : Program :=
  [nikIreq A.qunit (A.ireq+1) (A.ireq+2),
   nikIcode A.cdig A.valid A.ctx A.iroute A.prod, h2q3nikPow5]

/-- (I2) assembled. -/
def nikIreqPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c7a cd cq cp c1 : ℕ) :
    H2Q3NIPart 1 (fun A _ => A.ireq)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
        H2Q3NQunitL C Q Nb M ε ps cq A.qunit P ∧ H2Q3NProdL cp A.prod P ∧ H2Q3NIrouteSpec c1 A P)
      (H2Q3NIreqSpec C Q Nb M ε ps (1000+(700+cd+3*c7a+c1+cp)+2*cp+cq)) where
  lib A := nikIreqLib A
  len := 3
  hlen A := rfl
  ent _ := 0
  spec A P base h hI hN := by
    obtain ⟨hCls, hCd, hqu, hPr, hIr⟩ := hN
    have hb : A.ireq = base := by simpa using h 0
    have g : ∀ i (hi : i < 3), P[base+i]? = (nikIreqLib A)[i]? :=
      fun i hi => hI i (by simpa [nikIreqLib] using hi)
    have g0 : P[A.ireq]? = some (nikIreq A.qunit (A.ireq+1) (A.ireq+2)) := by
      have := g 0 (by norm_num)
      rw [← hb] at this
      simpa [nikIreqLib] using this
    have g1 : P[A.ireq+1]? = some (nikIcode A.cdig A.valid A.ctx A.iroute A.prod) := by
      have := g 1 (by norm_num)
      rw [← hb] at this
      simpa [nikIreqLib] using this
    have g2 : P[A.ireq+2]? = some h2q3nikPow5 := by
      have := g 2 (by norm_num)
      rw [← hb] at this
      simpa [nikIreqLib] using this
    intro lim d x _ hp o mem live g ws out z hEnv hGlob hfr hws hout hspR hStd hd hw1 hw2
    obtain ⟨hn, source, plan, b, hb', hRec⟩ := hEnv
    have hN := nik_num o hRec
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = lim.word :=
      ⟨lim.word.toNat, Int.toNat_of_nonneg (by have := hStd.const_le; omega)⟩
    have hBN : NikB C Q Nb M ε ps lim o z mem live g ws out :=
      ⟨⟨hn, source, plan, b, hb', hRec⟩, hGlob, hfr, hws, hout,
        le_trans (Nat.le_add_right _ _) hspR, hStd, hw1, hw2⟩
    have := nik_ireq_imeets (c7a := c7a) (cd := cd) (cq := cq) (c1 := c1) (cp := cp) (Ai := A)
      (pR := A.ireq) (pI := A.ireq+1) (pW := A.ireq+2) hCls hCd hqu hIr hPr g0 g1 g2 hB hBN hN hd hspR
    refine this.mono ?_ (fun _ _ _ h => h)
    exact nik_reqcost_le c7a cd cq c1 cp hN z

theorem h2q3ninc_i2_ireq_done : type_of% @h2q3ninc_i2_ireq :=
  fun C Q Nb M ε ps c7a cd cq cp c1 => ⟨_, ⟨nikIreqPart C Q Nb M ε ps c7a cd cq cp c1⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ninc_i2_ireq_done

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the procedure, the layout and the reads

Registers: `1 r₀`, `2 g=fr₀`, `3 rd`, `4 ra`, `5 ctx`, `6 lo`, `7 hi`, `8 reqs`, `9 sites`, `11 dsc`,
`15 5^j`, `16` pow counter; after `oglob`: `12 T`, `13 F`, `14 L`, `17 T·F`, `18 incOff`, `19 ws`,
`20..27` the workspace width, `28 out`, `32 w=3+2F`; loop: `30 z`, `31` count.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def nikdPA : List Sm :=
  [.ld 3 (v 1 +' Light.k 1), .ld 4 (v 3 +' Light.k 1), .ld 5 (v 4 +' Light.k 1),
   .ld 6 (v 5 +' Light.k 9), .ld 7 (v 5 +' Light.k 10), .set 8 (v 7 -' v 6),
   .ld 11 (v 3 +' Light.k 2), .ld 9 (v 11), .set 15 (Light.k 1)]

def nikdPow : List Sm := [.set 15 (v 15 *' Light.k 5)]

def nikdPB : List Sm :=
  [.ld 12 (v 2), .ld 13 (v 2 +' Light.k 1), .ld 14 (v 2 +' Light.k 2), .set 17 (v 12 *' v 13),
   .set 18 ((v 2 +' v 17) +' Light.k 10), .set 19 (v 18 +' (v 8 +' v 8)),
   .set 20 (v 13 *' (v 14 +' Light.k 1)),
   .set 21 (v 20 +' ((Light.k 3 *' (v 14 +' Light.k 1)) +' Light.k 11)),
   .set 22 (v 21 +' ((v 9 +' v 14) +' Light.k 8)),
   .set 23 (v 22 +' (v 13 *' (Light.k 2 *' v 9))), .set 24 (v 15 *' v 15),
   .set 25 (v 23 +' (v 13 *' (Light.k 2 *' (v 15 +' v 24)))), .set 26 (v 25 +' v 15),
   .set 27 (v 26 +' ((Light.k 2 *' v 13) +' Light.k 16)), .set 28 (v 19 +' v 27),
   .set 32 ((Light.k 2 *' v 13) +' Light.k 3)]

def nikdPR : List Sm :=
  [.st (v 18 +' (v 30 +' v 30)) (v 28), .st (v 18 +' ((v 30 +' v 30) +' Light.k 1)) (v 31),
   .set 28 (v 28 +' (v 31 *' v 32))]

def nikdPZ : List Sm :=
  [.st (v 28) (v 28 +' Light.k 3), .st (v 28 +' Light.k 1) (v 1), .st (v 28 +' Light.k 2) (v 18),
   .set 0 (v 28)]

def nikdRound (A : H2Q3NIAddr) : Stmt :=
  .call A.ireq [v 1, v 2, v 30, v 19, v 28] 31 ;; smStmt nikdPR

def nikdBody (A : H2Q3NIAddr) : Stmt :=
  (smStmt nikdPA ;; (Stmt.for 16 (v 9) (smStmt nikdPow) ;; smStmt [])) ;;
    (((.call A.oglob [v 1, v 2] 10 ;; .set 10 (Light.k 0)) ;; smStmt nikdPB) ;;
      (Stmt.for 30 (v 8) (nikdRound A) ;; smStmt nikdPZ))

def nikdLib (A : H2Q3NIAddr) : Program := [nikdBody A]

/-! ## The layout -/

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

def nikdInc : ℕ := o.fr₀+(10+o.T*o.F)
def nikdWs : ℕ := nikdInc o+2*h2QReqs x hp
def nikdOut0 : ℕ := nikdWs o+h2Q3NIWs o

def nikdCnt (i : ℕ) : ℕ :=
  if h : i < h2QReqs x hp then h2Q3NRCnt o ⟨i, h⟩*(3+2*o.F) else 0

/-- The output address of request `j`. -/
def nikdOut (j : ℕ) : ℕ := nikdOut0 o+∑ i ∈ Finset.range j, nikdCnt o i

theorem nikdOut_succ (j : ℕ) (h : j < h2QReqs x hp) :
    nikdOut o (j+1) = nikdOut o j+h2Q3NRCnt o ⟨j, h⟩*(3+2*o.F) := by
  simp [nikdOut, Finset.sum_range_succ, nikdCnt, h]
  omega

theorem nikdOut_mono {i j : ℕ} (h : i ≤ j) : nikdOut o i ≤ nikdOut o j := by
  unfold nikdOut
  have := Finset.sum_le_sum_of_subset (f := nikdCnt o) (Finset.range_mono h)
  omega

theorem nikdOut_end : nikdOut o (h2QReqs x hp) =
    nikdOut0 o+∑ z : Fin (h2QReqs x hp), h2Q3NRCnt o z*(3+2*o.F) := by
  unfold nikdOut
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (nikdCnt o) (h2QReqs x hp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [nikdCnt, s.isLt]

theorem nikdOut_le (z : Fin (h2QReqs x hp)) :
    nikdOut o z.val+h2Q3NRCnt o z*(3+2*o.F) ≤ nikdOut o (h2QReqs x hp) := by
  rw [← nikdOut_succ o z.val z.isLt]
  exact nikdOut_mono o z.isLt

/-- The cells budget in the layout. -/
theorem nikdOut_cells :
    nikdOut o (h2QReqs x hp)+3 ≤ o.fr₀+h2Q3NIncCells o := by
  rw [nikdOut_end]
  unfold nikdOut0 nikdWs nikdInc h2Q3NIncCells
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the environment and the reads of the prelude
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NIDriverSpec` (with `0 < T` discharged). -/
structure NkdEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  hrec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live
  std : Std lim
  dep : d+8 ≤ lim.depth
  sp : o.fr₀+h2Q3NIncCells o ≤ lim.space
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3NObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 4000000 in
/-- The chain `r₀ → rd → ra → ctx`, `rd → dsc → sites`. -/
theorem nikd_facts (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ rd ra ctx lo hi dsc : ℕ,
      mem (o.r₀+1) = rd ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      mem (rd+1) = ra ∧ ((rd+1 : ℕ) : ℤ) ∈ live ∧
      mem (ra+1) = ctx ∧ ((ra+1 : ℕ) : ℤ) ∈ live ∧
      mem (ctx+9) = lo ∧ ((ctx+9 : ℕ) : ℤ) ∈ live ∧
      mem (ctx+10) = hi ∧ ((ctx+10 : ℕ) : ℤ) ∈ live ∧ hi = lo+h2QReqs x hp ∧
      mem (rd+2) = dsc ∧ ((rd+2 : ℕ) : ℤ) ∈ live ∧
      mem dsc = (h2QSites x hp : ℤ) ∧ (dsc : ℤ) ∈ live ∧
      o.r₀+7 ≤ o.fr₀ ∧ rd+4 ≤ o.r₀ ∧ ra+6 ≤ rd ∧ ctx+14 ≤ ra ∧ dsc+9 ≤ o.fr₀ := by
  obtain ⟨dsc, f1, l1, f2, l2, f3, l3, b1, b2, b3⟩ := h2q3nkd_ofacts o hRec
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, -⟩ := hRec
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc', geo, e, hSegR, hDenseR, hfra, hrdfr, hDictAt, hDNat, hGeo⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hbk, hbf, -⟩ := hDictAt
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have cx : ∀ i (hi : i < 14), mem (ctx+i) = (passContext x hp F0 stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCSeg i _
  have cl : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have c9 : mem (ctx+9) = (loBase x F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 9 (by norm_num)
  have c10 : mem (ctx+10) = (hiBase x hp F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 10 (by norm_num)
  have hw : (hiBase x hp F0 : ℤ)-(loBase x F0 : ℤ) = (h2QReqs x hp : ℤ) := by
    simp only [hiBase, slabWidth, h2QReqs]; push_cast; ring
  have g1 : mem (o.rd+1) = ra := by simpa using hSegR 1 (by simp)
  have a1 : mem (ra+1) = ctx := by simpa using cSeg 1 (by simp)
  refine ⟨o.rd, ra, ctx, loBase x F0, hiBase x hp F0, dsc, f1, l1, g1, sl _ 4 hDenseR 1 (by norm_num), a1, sl _ 6 cSpan 1 (by norm_num),
    c9, cl 9 (by norm_num), c10, cl 10 (by norm_num), by omega, f2, l2, f3, l3, b1, b2, ?_, ?_,
    b3⟩
  all_goals omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the first segment (reads and the power loop)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikd_pa_ok (s : SlSt) (r0 rd ra ctx lo hi dsc sites : ℕ)
    (h1 : s.ρ 1 = r0)
    (m1 : KRLd s.μ s.r lim.space (r0+1) rd) (m2 : KRLd s.μ s.r lim.space (rd+1) ra)
    (m3 : KRLd s.μ s.r lim.space (ra+1) ctx) (m4 : KRLd s.μ s.r lim.space (ctx+9) lo)
    (m5 : KRLd s.μ s.r lim.space (ctx+10) hi) (m6 : KRLd s.μ s.r lim.space (rd+2) dsc)
    (m7 : KRLd s.μ s.r lim.space dsc sites) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hlh : lo ≤ hi) (hrq : hi-lo ≤ B) :
    smOk h2q3nkuE0 lim P d B nikdPA s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  obtain ⟨a4, l4, p4⟩ := m4
  obtain ⟨a5, l5, p5⟩ := m5
  obtain ⟨a6, l6, p6⟩ := m6
  obtain ⟨a7, l7, p7⟩ := m7
  simp only [nikdPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h1,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3, a4, a5,
    a6, a7, Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem nikd_pa_run (s : SlSt) (r0 rd ra ctx lo hi dsc sites : ℕ)
    (h1 : s.ρ 1 = r0)
    (a1 : s.μ (r0+1) = rd) (a2 : s.μ (rd+1) = ra) (a3 : s.μ (ra+1) = ctx)
    (a4 : s.μ (ctx+9) = lo) (a5 : s.μ (ctx+10) = hi) (a6 : s.μ (rd+2) = dsc)
    (a7 : s.μ dsc = sites) :
    let t := smRun h2q3nkuE0 nikdPA s
    t.ρ 3 = rd ∧ t.ρ 4 = ra ∧ t.ρ 5 = ctx ∧ t.ρ 6 = lo ∧ t.ρ 7 = hi ∧ t.ρ 8 = hi-lo ∧
      t.ρ 9 = sites ∧ t.ρ 11 = dsc ∧ t.ρ 15 = 1 ∧
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 11 → x ≠ 15 →
        t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [nikdPA, smRun, Sm.step_ld', Sm.step_set', slEv, h1, a1, a2, a3, a4, a5, a6,
    a7, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h3 h4 h5 h6 h7 h8 h9 h11 h15
  simp [h3, h4, h5, h6, h7, h8, h9, h11, h15]

/-- The power loop. -/
theorem nikd_pow_iter (s : SlSt) :
    ∀ j, (smIter h2q3nkuE0 nikdPow 16 s j).ρ 15 = (s.ρ 15)*5^j ∧
      (smIter h2q3nkuE0 nikdPow 16 s j).ρ 16 = j ∧
      (∀ x, x ≠ 15 → x ≠ 16 → (smIter h2q3nkuE0 nikdPow 16 s j).ρ x = s.ρ x) ∧
      (smIter h2q3nkuE0 nikdPow 16 s j).μ = s.μ ∧ (smIter h2q3nkuE0 nikdPow 16 s j).r = s.r
  | 0 => by
    simp [smIter, Function.update_apply]
    intro x h15 h16; simp [h15, h16]
  | j+1 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := nikd_pow_iter s j
    simp only [smIter]
    generalize smIter h2q3nkuE0 nikdPow 16 s j = t at *
    simp only [smRun, nikdPow, Sm.step_set', slEv, Function.update_apply]
    refine ⟨by simp [i1]; ring, by simp, fun x h15 h16 => ?_, i4, i5⟩
    simp [h15, h16, i3 x h15 h16]

theorem nikd_s1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (b r0 g rd ra ctx lo reqs dsc sites : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (hpow : 5^sites ≤ B) (hsB : sites ≤ B) (hreq : reqs ≤ B)
    (m1 : KRLd mem live lim.space (r0+1) rd) (m2 : KRLd mem live lim.space (rd+1) ra)
    (m3 : KRLd mem live lim.space (ra+1) ctx) (m4 : KRLd mem live lim.space (ctx+9) lo)
    (m5 : KRLd mem live lim.space (ctx+10) (lo+reqs)) (m6 : KRLd mem live lim.space (rd+2) dsc)
    (m7 : KRLd mem live lim.space dsc sites) :
    IEnds lim P d (smStmt nikdPA ;; (Stmt.for 16 (v 9) (smStmt nikdPow) ;; smStmt []))
      (m3init [b, r0, g] mem live).σ live (150+30*sites)
      fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ t.μ = mem ∧ t.r = live ∧ t.ρ 0 = b ∧
        t.ρ 1 = r0 ∧ t.ρ 2 = g ∧ t.ρ 8 = reqs ∧ t.ρ 9 = sites ∧ t.ρ 15 = 5^sites ∧
        t.ρ 16 = sites := by
  have hsw : (sites : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsB) hB
  set s0 := m3init [b, r0, g] mem live with hs0
  have hs0ρ : ∀ x, s0.ρ x = [b, r0, g].getD x 0 := fun x => rfl
  have hpa := nikd_pa_ok (lim := lim) (P := P) (d := d) (B := B) s0 r0 rd ra ctx lo (lo+reqs) dsc
    sites (hs0ρ 1) m1 m2 m3 m4 m5 m6 m7 hBsp hB5 (by omega) (by omega)
  have hpr := nikd_pa_run s0 r0 rd ra ctx lo (lo+reqs) dsc sites (hs0ρ 1) m1.1 m2.1 m3.1
    m4.1 m5.1 m6.1 m7.1
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q11, q15, qo, qm, qr⟩ := hpr
  have hit := nikd_pow_iter (smRun h2q3nkuE0 nikdPA s0)
  have hbody : ∀ a ∈ nikdPow, a.dest ≠ some 16 := by simp [nikdPow, Sm.dest]
  have hq : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 11 → x ≠ 15 →
      (smRun h2q3nkuE0 nikdPA s0).ρ x = [b, r0, g].getD x 0 :=
    fun x a3 a4 a5 a6 a7 a8 a9 a11 a15 => by
    rw [qo x a3 a4 a5 a6 a7 a8 a9 a11 a15]; rfl
  refine (smProc3_iends h2q3nkuE0 hB nikdPA [] nikdPow 16 (v 9) sites s0 live le_rfl hpa hbody
    ?_ ?_ ?_ hsw).mono ?_ ?_
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    simp [slRok, slEv, i3 9 (by omega) (by omega), q9]
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    have hj3 : 5^(j+1) ≤ 5^sites := Nat.pow_le_pow_right (by omega) hj
    generalize smIter h2q3nkuE0 nikdPow 16 (smRun h2q3nkuE0 nikdPA s0) j = u at i1 ⊢
    simp only [smOk, nikdPow, Sm.ok, slRok, slEv, i1, q15, and_true, one_mul]
    refine ⟨trivial, by omega, ?_⟩
    rw [← pow_succ]; omega
  · trivial
  · simp [smCost, Sm.cost, nikdPA, nikdPow, Expr.cost, Finset.sum_const]
    omega
  · intro σ' r' ⟨h1, h2⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit sites
    refine ⟨_, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (smIter h2q3nkuE0 nikdPow 16 (smRun h2q3nkuE0 nikdPA s0) sites).μ = mem
      rw [i4, qm]; rfl
    · show (smIter h2q3nkuE0 nikdPow 16 (smRun h2q3nkuE0 nikdPA s0) sites).r = live
      rw [i5, qr]; rfl
    · exact (i3 0 (by omega) (by omega)).trans (hq 0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact (i3 1 (by omega) (by omega)).trans (hq 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact (i3 2 (by omega) (by omega)).trans (hq 2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact (i3 8 (by omega) (by omega)).trans (q8.trans (by omega))
    · exact (i3 9 (by omega) (by omega)).trans q9
    · exact i1.trans (by rw [q15, one_mul])
    · exact i2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the layout block `PB` and the `oglob` step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikd_pb_ok (s : SlSt) (g T F L S reqs P5 : ℕ)
    (h2 : s.ρ 2 = g) (h8 : s.ρ 8 = reqs) (h9 : s.ρ 9 = S) (h15 : s.ρ 15 = P5)
    (m1 : KRLd s.μ s.r lim.space g T) (m2 : KRLd s.μ s.r lim.space (g+1) F)
    (m3 : KRLd s.μ s.r lim.space (g+2) L) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hF0 : 0 < F)
    (hend : g+T*F+10+(reqs+reqs)+(F*(L+1)+(3*(L+1)+11)+(S+L+8)+F*(2*S)+
      F*(2*(P5+P5*P5))+P5+(2*F+16)) ≤ B) :
    smOk h2q3nkuE0 lim P d B nikdPB s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  have hTF : T*F ≤ B := by omega
  have hF1 : F*(L+1) ≤ B := by omega
  have hF2 : F*(2*S) ≤ B := by omega
  have hS0 : 2*S ≤ F*(2*S) := Nat.le_mul_of_pos_left _ hF0
  have hF3 : F*(2*(P5+P5*P5)) ≤ B := by omega
  have hP0 : 2*(P5+P5*P5) ≤ F*(2*(P5+P5*P5)) := Nat.le_mul_of_pos_left _ hF0
  have hP2 : P5*P5 ≤ B := by omega
  have hP3 : 2*(P5+P5*P5) ≤ B := by omega
  have hP4 : P5+P5*P5 ≤ B := by omega
  have hL1 : 3*(L+1) ≤ B := by omega
  have hF4 : 2*F ≤ B := by omega
  simp only [nikdPB, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h2, h8, h9, h15,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem nikd_pb_run (s : SlSt) (g T F L S reqs P5 : ℕ)
    (h2 : s.ρ 2 = g) (h8 : s.ρ 8 = reqs) (h9 : s.ρ 9 = S) (h15 : s.ρ 15 = P5)
    (a1 : s.μ g = T) (a2 : s.μ (g+1) = F) (a3 : s.μ (g+2) = L) :
    let t := smRun h2q3nkuE0 nikdPB s
    t.ρ 13 = F ∧ t.ρ 18 = g+T*F+10 ∧ t.ρ 19 = g+T*F+10+(reqs+reqs) ∧
      t.ρ 28 = g+T*F+10+(reqs+reqs)+(F*(L+1)+(3*(L+1)+11)+(S+L+8)+F*(2*S)+
        F*(2*(P5+P5*P5))+P5+(2*F+16)) ∧ t.ρ 32 = 2*F+3 ∧
      t.ρ 1 = s.ρ 1 ∧ t.ρ 2 = s.ρ 2 ∧ t.ρ 8 = s.ρ 8 ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [nikdPB, smRun, Sm.step_ld', Sm.step_set', slEv, h2, h8, h9, h15, a1, a2, a3,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  all_goals first | rfl | skip
  all_goals sorry

end

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3NObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The state entering the request loop. -/
structure NkdPre (o : H2Q3NObj C x hp) (t0 : SlSt) (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  r1 : t0.ρ 1 = o.r₀
  r2 : t0.ρ 2 = o.fr₀
  r8 : t0.ρ 8 = h2QReqs x hp
  r13 : t0.ρ 13 = o.F
  r18 : t0.ρ 18 = nikdInc o
  r19 : t0.ρ 19 = nikdWs o
  r28 : t0.ρ 28 = nikdOut0 o
  r32 : t0.ρ 32 = 3+2*o.F
  below : ∀ z < o.fr₀, t0.μ z = mem z
  sub : live ⊆ t0.r
  glob : H2Q3SGlobAt C o.G o.sel o.NC t0.μ t0.r o.fr₀ (o.fr₀+(10+o.T*o.F))

/-- The cost of the `oglob` call. -/
def nikdOgW (o : H2Q3NObj C x hp) : ℕ := o.T*(h2QSites x hp+o.F+1)+1

theorem nikd_iws (o : H2Q3NObj C x hp) : h2Q3NIWs o = o.F*(o.L+1)+(3*(o.L+1)+11)+
    (h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
    o.F*(2*(5^h2QSites x hp+5^h2QSites x hp*5^h2QSites x hp))+5^h2QSites x hp+(2*o.F+16) := by
  have : (25:ℕ)^h2QSites x hp = 5^h2QSites x hp*5^h2QSites x hp := by
    rw [← mul_pow]; norm_num
  unfold h2Q3NIWs h2Q3SCtxW
  rw [this]
  omega

theorem nikd_sa (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cg : ℕ}
    {A : H2Q3NIAddr} (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
    (E : NkdEnv C Q Nb M ε ps lim d hn source plan b hb o mem live)
    (t : SlSt) (r' : Set ℤ) (hr : t.r ⊆ r') (tμ : t.μ = mem) (tr : t.r = live)
    (i1 : t.ρ 1 = o.r₀) (i2 : t.ρ 2 = o.fr₀) (i8 : t.ρ 8 = h2QReqs x hp)
    (i9 : t.ρ 9 = h2QSites x hp) (i15 : t.ρ 15 = 5^(h2QSites x hp))
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t3 : SlSt) (r3 : Set ℤ), NkdPre o t3 mem live → t3.r ⊆ r3 →
      IEnds lim P d REST t3.σ r3 T5 Qf) :
    IEnds lim P d (((.call A.oglob [v 1, v 2] 10 ;; .set 10 (Light.k 0)) ;; smStmt nikdPB) ;; REST)
      t.σ r' (cg*nikdOgW o+408+T5) Qf := by
  have hspc := E.sp
  have hRo := E.hrec
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts o hRo
  have hfr : o.fr₀ ≤ o.fr₀ := le_rfl
  have hEnv : H2Q3NEnv C Q Nb M ε ps lim o mem r' :=
    ⟨hn, source, plan, b, hb, h2q3ngk_rec_frame o hRo (fun _ _ => rfl) (tr ▸ hr)⟩
  have hv : (([v 1, v 2].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(o.r₀ : ℤ),(o.fr₀ : ℤ)] := by simp [slEv, i1, i2]
  have hcells : o.fr₀+(10+o.T*o.F) ≤ lim.space := by unfold h2Q3NIncCells at hspc; omega
  have hog := Hog lim (d+1) o mem r' o.fr₀ hEnv E.std (by have := E.dep; omega) hfr hcells
  have hcall := h2q3nkr_call_zero (d := d) hB A.oglob [v 1, v 2] 10 t r' (by simp [slRok])
    (by have := E.dep; omega) (T' := cg*nikdOgW o) (R := _) (by rw [hv, tμ]; exact hog)
  refine h2q3nku_seq (T1 := (cg*nikdOgW o+8)+400) (T2 := T5)
    (Q1 := fun σ' r3 => ∃ t3 : SlSt, NkdPre o t3 mem live ∧ σ' = t3.σ ∧ t3.r ⊆ r3) ?_
    (fun σ' r3 ⟨t3, h, hσ, hr3⟩ => hσ ▸ hrest t3 r3 h hr3)
  refine h2q3nku_seq (T1 := cg*nikdOgW o+8) (T2 := 400) (hcall.mono (by simp [Expr.cost]; omega)
    (fun _ _ h => h)) ?_
  rintro σ' r2 ⟨ret, μ', ⟨hso, hsub, hglob⟩, rfl⟩
  set t2 : SlSt := ⟨Function.update t.ρ 10 0, μ', r2⟩ with ht2
  have hg := hglob
  obtain ⟨L', nmax', unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, -⟩ := hg
  have hLL : L' = o.L := ((hfam ⟨0, hT0⟩).1).symm.trans (hLn ⟨0, hT0⟩).1
  have sl : ∀ i < 10, ((o.fr₀+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    have := hgIn.2.2 i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have e2 : t2.ρ 2 = o.fr₀ := by simp [ht2, Function.update_apply, i2]
  have e8 : t2.ρ 8 = h2QReqs x hp := by simp [ht2, Function.update_apply, i8]
  have e9 : t2.ρ 9 = h2QSites x hp := by simp [ht2, Function.update_apply, i9]
  have e15 : t2.ρ 15 = 5^(h2QSites x hp) := by simp [ht2, Function.update_apply, i15]
  have a1 : μ' o.fr₀ = o.T := by simpa using h2q3m1_seg_get hSeg 0 (by simp)
  have a2 : μ' (o.fr₀+1) = o.F := by simpa using h2q3m1_seg_get hSeg 1 (by simp)
  have a3 : μ' (o.fr₀+2) = o.L := by rw [← hLL]; simpa using h2q3m1_seg_get hSeg 2 (by simp)
  have hIW := nikd_iws o
  have hend : o.fr₀+o.T*o.F+10+(h2QReqs x hp+h2QReqs x hp)+(o.F*(o.L+1)+(3*(o.L+1)+11)+
      (h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
      o.F*(2*(5^h2QSites x hp+5^h2QSites x hp*5^h2QSites x hp))+5^h2QSites x hp+(2*o.F+16)) ≤ B := by
    unfold h2Q3NIncCells at hspc
    omega
  have hok := nikd_pb_ok (lim := lim) (P := P) (d := d) (B := B) t2 o.fr₀ o.T o.F o.L
    (h2QSites x hp) (h2QReqs x hp) (5^(h2QSites x hp)) e2 e8 e9 e15 ⟨a1, sl 0 (by norm_num), by omega⟩
    ⟨a2, sl 1 (by norm_num), by omega⟩ ⟨a3, sl 2 (by norm_num), by omega⟩ hBsp hB5 hF0 hend
  obtain ⟨q13, q18, q19, q28, q32, q1, q2, q8, qm, qr⟩ := nikd_pb_run t2 o.fr₀ o.T
    o.F o.L (h2QSites x hp) (h2QReqs x hp) (5^(h2QSites x hp)) e2 e8 e9 e15 a1 a2 a3
  refine (smIEnds h2q3nkuE0 hB nikdPB t2 r2 le_rfl hok).mono ?_ ?_
  · simp [smCost, Sm.cost, nikdPB, Expr.cost]
  · rintro σ3 r3 ⟨rfl, hr3⟩
    refine ⟨_, ⟨?_, ?_, ?_, q13, ?_, ?_, ?_, by rw [q32]; ring, fun z hz => ?_, ?_, ?_⟩, rfl, hr3⟩
    · rw [q1]; simp [ht2, Function.update_apply, i1]
    · rw [q2]; exact e2
    · rw [q8]; exact e8
    · rw [q18]; unfold nikdInc; omega
    · rw [q19]; unfold nikdWs nikdInc; omega
    · rw [q28]; unfold nikdOut0 nikdWs nikdInc; omega
    · rw [qm]
      exact hso z (Or.inl hz)
    · rw [qr]
      exact (tr ▸ hr).trans hsub
    · rw [qm, qr]
      exact hglob

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the request rows, their frames and the store block `PR`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

/-- What the loop leaves for request `z`: its `incOff` pair and its descriptors. -/
def NkdRow (μ : ℕ → ℤ) (r : Set ℤ) (z : Fin (h2QReqs x hp)) : Prop :=
  ∃ l : List (List ℤ), l.length = h2Q3NRCnt o z ∧ l.Nodup ∧ (∀ e, e ∈ l ↔ h2Q3NRte o z e) ∧
    (∀ e ∈ l, e.length = 3+2*o.F) ∧
    Seg μ (nikdInc o+2*z.val) [(nikdOut o z.val : ℤ),(l.length : ℤ)] ∧
    oracleLightDenseSpan r ((nikdInc o+2*z.val : ℕ) : ℤ) 2 ∧
    Seg μ (nikdOut o z.val) l.flatten ∧
    oracleLightDenseSpan r ((nikdOut o z.val : ℕ) : ℤ) ((l.length*(3+2*o.F) : ℕ) : ℤ)

theorem h2q3nkd_flat_len' (kl : List (List ℤ)) (w : ℕ) (h : ∀ kw ∈ kl, kw.length = w) :
    kl.flatten.length = kl.length*w := by
  induction kl with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [ih (fun kw hk => h kw (by simp [hk])), h a (by simp)]
    ring

theorem NkdRow.frame {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {z : Fin (h2QReqs x hp)}
    (h : NkdRow o μ r z) (hr : r ⊆ r')
    (hμ : ∀ y, ((nikdInc o+2*z.val ≤ y ∧ y < nikdInc o+2*z.val+2) ∨
      (nikdOut o z.val ≤ y ∧ y < nikdOut o z.val+h2Q3NRCnt o z*(3+2*o.F))) → μ' y = μ y) :
    NkdRow o μ' r' z := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl : l.flatten.length = l.length*(3+2*o.F) := h2q3nkd_flat_len' l _ h4
  refine ⟨l, h1, h2, h3, h4, h5.congr fun i hi => hμ _ (Or.inl (by simp at hi; omega)),
    fun i hi0 hi => hr (h6 i hi0 hi), h7.congr fun i hi => hμ _ (Or.inr ?_),
    fun i hi0 hi => hr (h8 i hi0 hi)⟩
  rw [hl, h1] at hi
  omega

end

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikd_pr_ok (s : SlSt) (inc j out ln w : ℕ)
    (h18 : s.ρ 18 = inc) (h30 : s.ρ 30 = j) (h28 : s.ρ 28 = out) (h31 : s.ρ 31 = ln)
    (h32 : s.ρ 32 = w) (hsp : inc+(j+j)+1 < lim.space) (hB : lim.space ≤ B)
    (hout : out ≤ B) (hln : ln ≤ B) (hmul : ln*w ≤ B) (hnew : out+ln*w ≤ B) :
    smOk h2q3nkuE0 lim P d B nikdPR s := by
  simp only [nikdPR, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h18, h30, h28, h31,
    h32, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, true_and]
  and_intros <;> first | trivial | omega

theorem nikd_pr_run (s : SlSt) (inc j out ln w : ℕ)
    (h18 : s.ρ 18 = inc) (h30 : s.ρ 30 = j) (h28 : s.ρ 28 = out) (h31 : s.ρ 31 = ln)
    (h32 : s.ρ 32 = w) :
    let t := smRun h2q3nkuE0 nikdPR s
    t.ρ 28 = out+ln*w ∧ (∀ x, x ≠ 28 → t.ρ x = s.ρ x) ∧
      t.μ = Function.update (Function.update s.μ (inc+(j+j)) out) (inc+(j+j)+1) ln ∧
      t.r = insert ((inc+(j+j)+1 : ℕ) : ℤ) (insert ((inc+(j+j) : ℕ) : ℤ) s.r) := by
  simp only [nikdPR, smRun, Sm.step_st_nku, Sm.step_set', slEv, h18, h30, h28, h31, h32,
    Function.update_apply, Nat.reduceEqDiff, reduceIte]
  and_intros
  · simp
  · intro x hx; simp [hx]
  · rfl
  · rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the loop invariant and one round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3NObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The invariant of the request loop after `j` requests. -/
def NkdInv (o : H2Q3NObj C x hp) (mem : ℕ → ℤ) (t0 : SlSt) (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 1 = o.r₀ ∧ t.ρ 2 = o.fr₀ ∧ t.ρ 8 = h2QReqs x hp ∧ t.ρ 18 = nikdInc o ∧
  t.ρ 19 = nikdWs o ∧ t.ρ 32 = 3+2*o.F ∧ t.ρ 28 = nikdOut o j ∧ t.ρ 30 = j ∧
  (∀ y < o.fr₀, t.μ y = mem y) ∧ t0.r ⊆ t.r ∧
  H2Q3SGlobAt C o.G o.sel o.NC t.μ t.r o.fr₀ (o.fr₀+(10+o.T*o.F)) ∧
  ∀ z : Fin (h2QReqs x hp), z.val < j → NkdRow o t.μ t.r z

/-- The clock of the round of request `j`. -/
def nikdRB (o : H2Q3NObj C x hp) (c2 j : ℕ) : ℕ :=
  if h : j < h2QReqs x hp then c2*h2Q3NIReqW o ⟨j, h⟩+80 else 0

theorem nikd_round (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c2 : ℕ} {A : H2Q3NIAddr}
    (Hq : H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
    (E : NkdEnv C Q Nb M ε ps lim d hn source plan b hb o mem live)
    (t0 : SlSt) (hS : NkdPre o t0 mem live) (j : ℕ) (hj : j < h2QReqs x hp) (t : SlSt)
    (hI : NkdInv o mem t0 j t) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (nikdRound A) t.σ r1 (nikdRB o c2 j)
      fun σ' r' => ∃ t' : SlSt,
        NkdInv o mem t0 (j+1) { t' with ρ := Function.update t'.ρ 30 (j+1) } ∧ t'.ρ 30 = j ∧
        σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨i1, i2, i8, i18, i19, i32, i28, i30, hlow, hsub, hglob, hrows⟩ := hI
  obtain ⟨z, hz⟩ : ∃ z : Fin (h2QReqs x hp), z = ⟨j, hj⟩ := ⟨_, rfl⟩
  have hzv : z.val = j := by rw [hz]
  have hspc := E.sp
  have hcl := nikdOut_cells o
  have hle := nikdOut_le o z
  rw [hzv] at hle
  have hsucc : nikdOut o (j+1) = nikdOut o j+h2Q3NRCnt o z*(3+2*o.F) := by
    rw [hz]; exact nikdOut_succ o j hj
  have hmono0 : nikdOut o 0 ≤ nikdOut o j := nikdOut_mono o (Nat.zero_le _)
  have h00 : nikdOut o 0 = nikdOut0 o := by simp [nikdOut]
  have hO0 : nikdOut0 o = nikdWs o+h2Q3NIWs o := rfl
  have hW0 : nikdWs o = nikdInc o+2*h2QReqs x hp := rfl
  have hI0 : nikdInc o = o.fr₀+(10+o.T*o.F) := rfl
  have hSame : ∀ y < o.fr₀, t.μ y = mem y := hlow
  have hlive : live ⊆ r1 := hS.sub.trans (hsub.trans hr1)
  have henv : H2Q3NEnv C Q Nb M ε ps lim o t.μ r1 :=
    ⟨hn, source, plan, b, hb, h2q3ngk_rec_frame o E.hrec hSame hlive⟩
  have hglob' : H2Q3SGlobAt C o.G o.sel o.NC t.μ r1 o.fr₀ (o.fr₀+(10+o.T*o.F)) :=
    h2q3s7c_globAt_frame C hglob (fun _ _ => rfl) hr1 le_rfl
  have hq := Hq lim (d+1) o t.μ r1 o.fr₀ (nikdWs o) (nikdOut o j) z henv hglob' le_rfl
    (by omega) (by omega) (by omega) E.std
    (by have := E.dep; omega) E.w2 E.w4
  have hv : (([v 1, v 2, v 30, v 19, v 28].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(o.r₀ : ℤ),(o.fr₀ : ℤ),(z.val : ℤ),(nikdWs o : ℤ),(nikdOut o j : ℤ)] := by
    simp [slEv, i1, i2, i30, i19, i28, hzv]
  have hcall := h2q3nkr_call_nat (d := d) hB A.ireq [v 1, v 2, v 30, v 19, v 28] 31 t r1
    (by simp [slRok]) (by have := E.dep; omega) (T' := c2*h2Q3NIReqW o z) (R := _)
    (by rw [hv]; exact hq) (by
      rintro ret μ' r' ⟨l, rfl, -⟩; positivity)
  refine (h2q3nku_seq (T1 := (([v 1, v 2, v 30, v 19, v 28].map Expr.cost).sum+2+c2*h2Q3NIReqW o z))
    (T2 := 70) hcall ?_).mono ?_ (fun _ _ h => h)
  rotate_left
  · unfold nikdRB
    rw [dif_pos hj, ← hz]
    simp [Expr.cost]
    omega
  rintro σ' r' ⟨ret, μ', ⟨l, hret, hl1, hl2, hl3, hl4, hsame, hsub', hdense, hseg⟩, rfl⟩
  have hret' : ret.toNat = l.length := by rw [hret]; simp
  set t1 : SlSt := ⟨Function.update t.ρ 31 ret.toNat, μ', r'⟩ with ht1
  have hρ31 : t1.ρ 31 = l.length := by simp [ht1, hret']
  have hρ18 : t1.ρ 18 = nikdInc o := by simp [ht1, Function.update_apply, i18]
  have hρ30 : t1.ρ 30 = j := by simp [ht1, Function.update_apply, i30]
  have hρ28 : t1.ρ 28 = nikdOut o j := by simp [ht1, Function.update_apply, i28]
  have hρ32 : t1.ρ 32 = 3+2*o.F := by simp [ht1, Function.update_apply, i32]
  have hw : nikdWs o+h2Q3NIWs o ≤ nikdOut o j := by omega
  have hcnt : l.length ≤ l.length*(3+2*o.F) := Nat.le_mul_of_pos_right _ (by omega)
  have hl1' : l.length*(3+2*o.F) = h2Q3NRCnt o z*(3+2*o.F) := by rw [hl1]
  have hspB := E.std.space_le
  have hok := nikd_pr_ok (lim := lim) (P := P) (d := d) (B := B) t1 (nikdInc o) j (nikdOut o j)
    l.length (3+2*o.F) hρ18 hρ30 hρ28 hρ31 hρ32 (by omega) hBsp (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨u28, uρ, uμ, ur⟩ := nikd_pr_run t1 (nikdInc o) j (nikdOut o j) l.length (3+2*o.F)
    hρ18 hρ30 hρ28 hρ31 hρ32
  have e2 : nikdInc o+(j+j) = nikdInc o+2*j := by ring
  rw [e2] at uμ ur
  refine (smIEnds h2q3nkuE0 hB nikdPR t1 r' le_rfl hok).mono (by simp [smCost, Sm.cost, nikdPR, Expr.cost]) ?_
  rintro σ'' r'' ⟨rfl, hr''⟩
  refine ⟨smRun h2q3nkuE0 nikdPR t1, ?_, ?_, rfl, hr''⟩
  swap
  · rw [uρ 30 (by norm_num)]; exact hρ30
  have hμ2 : ∀ y, y ≠ nikdInc o+2*j → y ≠ nikdInc o+2*j+1 →
      (smRun h2q3nkuE0 nikdPR t1).μ y = μ' y := by
    intro y h1 h2; rw [uμ]; simp [Function.update_apply, h1, h2, ht1]
  have hrs : r' ⊆ (smRun h2q3nkuE0 nikdPR t1).r := fun e he => by
    rw [ur]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he)
  have hsame' : ∀ y, ((y < nikdWs o ∨ nikdWs o+h2Q3NIWs o ≤ y) ∧
      (y < nikdOut o j ∨ nikdOut o j+h2Q3NRCnt o z*(3+2*o.F) ≤ y)) → μ' y = t.μ y := hsame
  have hT2 : ∀ y, y < nikdWs o → y ≠ nikdInc o+2*j → y ≠ nikdInc o+2*j+1 →
      (smRun h2q3nkuE0 nikdPR t1).μ y = t.μ y := fun y h0 h1 h2 => by
    rw [hμ2 y h1 h2]; exact hsame' y ⟨Or.inl h0, Or.inl (by omega)⟩
  have s1 : (smRun h2q3nkuE0 nikdPR t1).ρ 1 = o.r₀ := by
    rw [uρ 1 (by norm_num)]; simp [ht1, Function.update_apply, i1]
  have s2 : (smRun h2q3nkuE0 nikdPR t1).ρ 2 = o.fr₀ := by
    rw [uρ 2 (by norm_num)]; simp [ht1, Function.update_apply, i2]
  have s8 : (smRun h2q3nkuE0 nikdPR t1).ρ 8 = h2QReqs x hp := by
    rw [uρ 8 (by norm_num)]; simp [ht1, Function.update_apply, i8]
  have s18 : (smRun h2q3nkuE0 nikdPR t1).ρ 18 = nikdInc o := by
    rw [uρ 18 (by norm_num)]; exact hρ18
  have s19 : (smRun h2q3nkuE0 nikdPR t1).ρ 19 = nikdWs o := by
    rw [uρ 19 (by norm_num)]; simp [ht1, Function.update_apply, i19]
  have s32 : (smRun h2q3nkuE0 nikdPR t1).ρ 32 = 3+2*o.F := by
    rw [uρ 32 (by norm_num)]; exact hρ32
  unfold NkdInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.update_apply] using s1
  · simpa [Function.update_apply] using s2
  · simpa [Function.update_apply] using s8
  · simpa [Function.update_apply] using s18
  · simpa [Function.update_apply] using s19
  · simpa [Function.update_apply] using s32
  · simp only [Function.update_apply]
    rw [if_neg (by norm_num), u28]
    omega
  · simp
  · intro y hy
    show (smRun h2q3nkuE0 nikdPR t1).μ y = mem y
    rw [hT2 y (by omega) (by omega) (by omega)]; exact hlow y hy
  · exact hsub.trans (hr1.trans (hsub'.trans hrs))
  · exact h2q3s7c_globAt_frame C hglob (fun y hy => hT2 y (by omega) (by omega) (by omega))
      (hr1.trans (hsub'.trans hrs)) le_rfl
  · intro z' hz'
    by_cases hlt : z'.val < j
    · have m1 : nikdOut o (z'.val+1) = nikdOut o z'.val+h2Q3NRCnt o z'*(3+2*o.F) :=
        nikdOut_succ o z'.val z'.isLt
      have m2 := nikdOut_mono o (show z'.val+1 ≤ j by omega)
      have m3 := nikdOut_mono o (Nat.zero_le z'.val)
      refine (hrows z' hlt).frame o (hr1.trans (hsub'.trans hrs)) fun y hy => ?_
      show (smRun h2q3nkuE0 nikdPR t1).μ y = t.μ y
      rcases hy with hy | hy
      · exact hT2 y (by omega) (by omega) (by omega)
      · rw [hμ2 y (by omega) (by omega)]
        exact hsame' y ⟨Or.inr (by omega), Or.inl (by omega)⟩
    · have hzz : z' = z := Fin.ext (by rw [hzv]; show z'.val = j; omega)
      subst hzz
      have hzj : z'.val = j := hzv
      have hdl : ((l.length*(3+2*o.F) : ℕ) : ℤ) = (l.length : ℤ)*(3+2*(o.F : ℤ)) := by
        push_cast; ring
      refine ⟨l, hl1, hl2, hl3, hl4, ?_, ?_, ?_, ?_⟩
      · rw [hzj]
        intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp [uμ, Function.update_apply]
      · rw [hzj]
        intro i hi0 hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [ur]
      · rw [hzj]
        refine hseg.congr fun i hi => ?_
        rw [hμ2 _ (by omega) (by omega)]
      · rw [hzj, hdl]
        intro i hi0 hi
        exact hrs (hdense i hi0 hi)
  
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the request loop and the record block `PZ`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikd_pz_ok (s : SlSt) (out r0 inc : ℕ)
    (h28 : s.ρ 28 = out) (h1 : s.ρ 1 = r0) (h18 : s.ρ 18 = inc) (hsp : out+3 ≤ lim.space)
    (hB : lim.space ≤ B) (hB5 : 6 ≤ B) (hr0 : r0 ≤ B) (hinc : inc ≤ B) :
    smOk h2q3nkuE0 lim P d B nikdPZ s := by
  simp only [nikdPZ, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h28, h1, h18,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  and_intros <;> first | trivial | omega

theorem nikd_pz_run (s : SlSt) (out r0 inc : ℕ)
    (h28 : s.ρ 28 = out) (h1 : s.ρ 1 = r0) (h18 : s.ρ 18 = inc) :
    let t := smRun h2q3nkuE0 nikdPZ s
    t.ρ 0 = out ∧
      t.μ = Function.update (Function.update (Function.update s.μ out ((out+3 : ℕ) : ℤ))
        (out+1) (r0 : ℤ)) (out+2) (inc : ℤ) ∧
      t.r = insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert (out : ℤ) s.r)) := by
  simp only [nikdPZ, smRun, Sm.step_st_nku, Sm.step_set', slEv, h28, h1, h18,
    Function.update_apply, Nat.reduceEqDiff, reduceIte]
  and_intros <;> first | trivial | simp

end

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3NObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem nikd_loop (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c2 : ℕ} {A : H2Q3NIAddr}
    (Hq : H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
    (E : NkdEnv C Q Nb M ε ps lim d hn source plan b hb o mem live)
    (t0 : SlSt) (hS : NkdPre o t0 mem live) (hreq : (h2QReqs x hp : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 30 (v 8) (nikdRound A)) t0.σ r0
      ((∑ j ∈ Finset.range (h2QReqs x hp), ((v 8).cost+nikdRB o c2 j+7))+(v 8).cost+5)
      fun σ' r' => ∃ t : SlSt, NkdInv o mem t0 (h2QReqs x hp) t ∧ σ' = t.σ ∧ t.r ⊆ r' := by
  have h00 : nikdOut o 0 = nikdOut0 o := by simp [nikdOut]
  refine h2q3nkr_for hB 30 (v 8) (h2QReqs x hp) (nikdRound A) t0 r0 hr0 (NkdInv o mem t0)
    (fun j t' => NkdInv o mem t0 (j+1) { t' with ρ := Function.update t'.ρ 30 (j+1) })
    (nikdRB o c2) ?_ ?_ ?_ ?_ ?_ hreq
  · refine ⟨by simpa using hS.r1, by simpa using hS.r2, by simpa using hS.r8,
      by simpa using hS.r18, by simpa using hS.r19, by simpa using hS.r32,
      by simpa [h00] using hS.r28, by simp, hS.below, Set.Subset.refl _, hS.glob, ?_⟩
    intro z hz; omega
  · rintro j t ⟨-, -, -, -, -, -, -, h30, -⟩; exact h30
  · rintro j hj t hI r1 hr1
    exact nikd_round hB hBsp Hq E t0 hS j hj t hI r1 hr1
  · rintro j t h _; exact h
  · rintro j hj t ⟨-, -, h8, -⟩
    exact ⟨by simp [slRok], by simp [slEv, h8]⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the final record and the postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

/-- The conclusion of `H2Q3NIDriverSpec`. -/
def NkdPost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ'.loc 0 = (rc : ℤ) ∧ o.fr₀ ≤ rc ∧ rc+3 ≤ o.fr₀+h2Q3NIncCells o ∧
    σ'.mem rc = ((rc+3 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = mem z) ∧
    H2Q3NInc C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+3)

theorem nikd_post {o : H2Q3NObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    (E : NkdEnv C Q Nb M ε ps lim d hn source plan b hb o mem live)
    (t0 : SlSt) (hS : NkdPre o t0 mem live) (t : SlSt)
    (hI : NkdInv o mem t0 (h2QReqs x hp) t) (r5 : Set ℤ)
    (hr5 : (smRun h2q3nkuE0 nikdPZ t).r ⊆ r5) :
    NkdPost C Q Nb M ε ps lim hn source plan b hb o mem (smRun h2q3nkuE0 nikdPZ t).σ r5 := by
  obtain ⟨i1, i2, i8, i18, i19, i32, i28, i30, hlow, hsub, hglob, hrows⟩ := hI
  obtain ⟨z0, uμ, ur⟩ := nikd_pz_run t (nikdOut o (h2QReqs x hp)) o.r₀ (nikdInc o) i28 i1 i18
  have hspc := E.sp
  have hcl := nikdOut_cells o
  have hmono0 := nikdOut_mono o (Nat.zero_le (h2QReqs x hp))
  have h00 : nikdOut o 0 = nikdOut0 o := by simp [nikdOut]
  have hO0 : nikdOut0 o = nikdWs o+h2Q3NIWs o := rfl
  have hW0 : nikdWs o = nikdInc o+2*h2QReqs x hp := rfl
  have hI0 : nikdInc o = o.fr₀+(10+o.T*o.F) := rfl
  have hle : ∀ z : Fin (h2QReqs x hp), nikdOut o z.val+h2Q3NRCnt o z*(3+2*o.F) ≤
      nikdOut o (h2QReqs x hp) := fun z => nikdOut_le o z
  have hge : ∀ z : Fin (h2QReqs x hp), nikdOut0 o ≤ nikdOut o z.val := fun z => by
    have := nikdOut_mono o (Nat.zero_le z.val)
    rwa [h00] at this
  generalize hrc : nikdOut o (h2QReqs x hp) = rc at *
  have hμ : ∀ y, y ≠ rc → y ≠ rc+1 → y ≠ rc+2 →
      (smRun h2q3nkuE0 nikdPZ t).μ y = t.μ y := by
    intro y h1 h2 h3; rw [uμ]; simp [Function.update_apply, h1, h2, h3]
  have hrs : t.r ⊆ r5 := fun e he => hr5 (by
    rw [ur]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he)))
  have hSame : ∀ y < o.fr₀, (smRun h2q3nkuE0 nikdPZ t).μ y = mem y := fun y hy => by
    rw [hμ y (by omega) (by omega) (by omega)]; exact hlow y hy
  have hlive : live ⊆ r5 := hS.sub.trans (hsub.trans hrs)
  choose ie h1 h2 h3 h4 h5 h6 h7 h8 using fun z : Fin (h2QReqs x hp) => hrows z z.isLt
  have hm0 : (smRun h2q3nkuE0 nikdPZ t).μ rc = ((rc+3 : ℕ) : ℤ) := by simp [uμ]
  have hm1 : (smRun h2q3nkuE0 nikdPZ t).μ (rc+1) = (o.r₀ : ℤ) := by simp [uμ]
  have hm2 : (smRun h2q3nkuE0 nikdPZ t).μ (rc+2) = (nikdInc o : ℤ) := by simp [uμ]
  have hr0 : ((rc : ℕ) : ℤ) ∈ r5 := hr5 (by simp [ur])
  have hr1 : ((rc+1 : ℕ) : ℤ) ∈ r5 := hr5 (by simp [ur])
  have hr2 : ((rc+2 : ℕ) : ℤ) ∈ r5 := hr5 (by simp [ur])
  refine ⟨rc, by show (((smRun h2q3nkuE0 nikdPZ t).ρ 0 : ℕ) : ℤ) = _; rw [z0], by omega, by omega, hm0, hr0, hSame,
    o, nikdInc o, fun z => nikdOut o z.val, ie,
    h2q3ngk_rec_frame o E.hrec hSame hlive, by omega, ?_, ?_, le_rfl, ?_, fun z => ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [SlSt.σ, hm0, hm1, hm2]
  · intro i hi0 hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa using hr0
    · simpa using hr1
    · simpa using hr2
  · refine ⟨Nat.zero_le _, by omega, ?_⟩
    intro i hi0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hi' : n < 2*h2QReqs x hp := by exact_mod_cast hi
    have hn2 : n/2 < h2QReqs x hp := by omega
    have hd := h6 ⟨n/2, hn2⟩ ((n%2 : ℕ) : ℤ) (by positivity) (by omega)
    have he : (((nikdInc o+2*(n/2) : ℕ) : ℤ)+((n%2 : ℕ) : ℤ)) = (nikdInc o : ℤ)+(n : ℤ) := by
      push_cast; omega
    simp only [he] at hd
    exact hrs hd
  · have hz := z.isLt
    have l1 := h1 z
    have l7 : (ie z).flatten.length = (ie z).length*(3+2*o.F) := h2q3nkd_flat_len' _ _ (h4 z)
    have l8 : (ie z).length*(3+2*o.F) = h2Q3NRCnt o z*(3+2*o.F) := by rw [l1]
    have a1 := hle z
    have a2 := hge z
    refine ⟨?_, ?_, ⟨Nat.zero_le _, by show nikdOut o z.val+(ie z).length*(3+2*o.F) ≤ rc; omega, ?_⟩, h4 z, h2 z, h3 z⟩
    · refine (h5 z).congr fun i hi => ?_
      simp only [List.length_cons, List.length_nil] at hi
      show (smRun h2q3nkuE0 nikdPZ t).μ (nikdInc o+2*z.val+i) = t.μ (nikdInc o+2*z.val+i)
      exact hμ _ (by omega) (by omega) (by omega)
    · refine (h7 z).congr fun i hi => ?_
      show (smRun h2q3nkuE0 nikdPZ t).μ (nikdOut o z.val+i) = t.μ (nikdOut o z.val+i)
      exact hμ _ (by omega) (by omega) (by omega)
    · intro i hi0 hi
      exact hrs (h8 z i hi0 hi)
  · simp only [h1]
    exact h2q3nik_rcnt_sum o E.hrec

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the clock arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

/-- The loop clock is `c2·Σ W + 90·reqs`. -/
theorem nikd_loop_cost (c2 : ℕ) :
    (∑ j ∈ Finset.range (h2QReqs x hp), ((v 8).cost+nikdRB o c2 j+7))+(v 8).cost+5 ≤
      c2*(∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+90*h2QReqs x hp+6 := by
  have h1 : ∀ j ∈ Finset.range (h2QReqs x hp), ((v 8).cost+nikdRB o c2 j+7) ≤
      c2*(if h : j < h2QReqs x hp then h2Q3NIReqW o ⟨j, h⟩ else 0)+88 := by
    intro j hj
    have hj' : j < h2QReqs x hp := Finset.mem_range.1 hj
    simp [nikdRB, hj', Expr.cost]
    omega
  have h2 := Finset.sum_le_sum h1
  have h3 : (∑ j ∈ Finset.range (h2QReqs x hp),
      (if h : j < h2QReqs x hp then h2Q3NIReqW o ⟨j, h⟩ else 0)) =
      ∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if h : j < h2QReqs x hp then h2Q3NIReqW o ⟨j, h⟩ else 0))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [s.isLt]
  have h4 : (∑ j ∈ Finset.range (h2QReqs x hp),
      (c2*(if h : j < h2QReqs x hp then h2Q3NIReqW o ⟨j, h⟩ else 0)+88)) =
      c2*(∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+88*h2QReqs x hp := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h3]
    simp [mul_comm]
  rw [h4] at h2
  simp only [Expr.cost] at h2 ⊢
  omega

theorem nikd_arith (cg c2 S Og X r T : ℕ) (hS : S ≤ Og) (hO : 1 ≤ Og) :
    (150+30*S) + (cg*Og+408+((c2*X+90*r+6)+70)) ≤ (cg+c2+600)*(X+Og+r+1) := by
  nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem nikd_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) (A : H2Q3NIAddr) (P : Program)
    (hP : P[A.driver]? = some (nikdBody A))
    (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P) (Hq : H2Q3NIreqSpec C Q Nb M ε ps c2 A P) :
    H2Q3NIDriverSpec C Q Nb M ε ps (cg+c2+600) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hroom hw2 hw4
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts o hRec
  have E : NkdEnv C Q Nb M ε ps lim d hn source plan b hb o mem live :=
    ⟨hRec, hS, hd, hroom, hw2 hT0, hw4⟩
  refine ⟨nikdBody A, hP, ?_⟩
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = lim.word :=
    ⟨lim.word.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hBsp : lim.space ≤ B := by omega
  have hB5 : 5 ≤ B := by omega
  have hB' : (B : ℤ) ≤ lim.word := hB.le
  obtain ⟨rd, ra, ctx, lo, hi, dsc, m1, l1, m2, l2, m3, l3, m4, l4, m5, l5, hhi, m6, l6, s0, ls,
    b1, b2, b3, b4, b5⟩ := nikd_facts hRec
  have hIW := nikd_iws o
  have hspc := hroom
  unfold h2Q3NIncCells at hspc
  have hRQ : (h2QReqs x hp : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show h2QReqs x hp ≤ B by omega)) hB'
  have hpow : 5^(h2QSites x hp) ≤ B := by
    have := hIW
    generalize 5^(h2QSites x hp) = P5 at this ⊢
    omega
  have hsB : h2QSites x hp ≤ B := by
    have := hIW
    generalize 5^(h2QSites x hp) = P5 at this
    omega
  have hrB : h2QReqs x hp ≤ B := by omega
  have hfr : o.fr₀ ≤ lim.space := by omega
  subst hhi
  have h1 := nikd_s1 (lim := lim) (P := P) (d := d) hB' hBsp hB5 b o.r₀ o.fr₀ rd ra ctx lo
    (h2QReqs x hp) dsc (h2QSites x hp) mem live hpow hsB hrB ⟨m1, l1, by omega⟩ ⟨m2, l2, by omega⟩
    ⟨m3, l3, by omega⟩ ⟨m4, l4, by omega⟩ ⟨m5, l5, by omega⟩ ⟨m6, l6, by omega⟩ ⟨s0, ls, by omega⟩
  have hI : IEnds lim P d (nikdBody A) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ live
      ((150+30*h2QSites x hp)+(cg*nikdOgW o+408+(((c2*(∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+
        90*h2QReqs x hp+6))+70)))
      (fun σ' r' => NkdPost C Q Nb M ε ps lim hn source plan b hb o mem σ' r') := by
    unfold nikdBody
    rw [m3init_σ] at h1
    refine (h2q3nku_seq h1 ?_).mono le_rfl (fun _ _ h => h)
    rintro σ' r' ⟨t, rfl, hr, tμ, tr, i0, i1, i2, i8, i9, i15, i16⟩
    refine (nikd_sa hB' hBsp hB5 Hog E t r' hr tμ tr i1 i2 i8 i9 i15
      (T5 := (c2*(∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+90*h2QReqs x hp+6)+70) ?_).mono
      le_rfl (fun _ _ h => h)
    intro t3 r3 hP3 hr3
    refine h2q3nku_seq (T1 := c2*(∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+90*h2QReqs x hp+6)
      (T2 := 70) ((nikd_loop hB' hBsp Hq E t3 hP3 hRQ r3 hr3).mono (nikd_loop_cost o c2)
        (fun _ _ h => h)) ?_
    rintro σ4 r4 ⟨t4, hI4, rfl, hr4⟩
    have hcl := nikdOut_cells o
    have hr7 : o.r₀+7 ≤ o.fr₀ := b1
    have hok := nikd_pz_ok (lim := lim) (P := P) (d := d) (B := B) t4 (nikdOut o (h2QReqs x hp))
      o.r₀ (nikdInc o) hI4.2.2.2.2.2.2.1 hI4.1 hI4.2.2.2.1 (by omega) hBsp (by omega) (by omega)
      (by unfold nikdInc; omega)
    refine (smIEnds h2q3nkuE0 hB' nikdPZ t4 r4 hr4 hok).mono
      (by simp [smCost, Sm.cost, nikdPZ, Expr.cost]) ?_
    rintro σ5 r5 ⟨rfl, hr5⟩
    exact nikd_post E t3 hP3 t4 hI4 r5 hr5
  obtain ⟨σ', c, r', hex, hc, hq⟩ := hI
  obtain ⟨rc, h0, hf, hs, hm, hr, hlow, hinc⟩ := hq
  refine ⟨σ', c, r', rc, ?_, hex, h0, hf, hs, hm, hr, hlow, hinc⟩
  refine hc.trans ?_
  have hX := nikd_arith cg c2 (h2QSites x hp) (nikdOgW o) (∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)
    (h2QReqs x hp) o.T (by unfold nikdOgW; nlinarith [Nat.mul_le_mul hT0 (show h2QSites x hp ≤ h2QSites x hp+o.F+1 by omega)]) (by unfold nikdOgW; omega)
  have hW : h2Q3NIncWork o+1 = (∑ z : Fin (h2QReqs x hp), h2Q3NIReqW o z)+nikdOgW o+h2QReqs x hp+1 := by
    unfold h2Q3NIncWork nikdOgW; omega
  rw [hW]
  exact hX

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKX11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 incid I3 `driver` (`nikd_`): the part and `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def nikdPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) : H2Q3NIPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
    (H2Q3NIDriverSpec C Q Nb M ε ps (cg+c2+600)) where
  lib A := nikdLib A
  len := 1
  hlen _ := rfl
  ent _ := 0
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (nikdBody A) := by
      rw [hA]; simpa [nikdLib] using hinst 0 (by simp [nikdLib])
    exact nikd_spec C Q Nb M ε ps cg c2 A P hP hneed.1 hneed.2

/-- (I3, M) -/
theorem h2q3ninc_i3_driver_done : type_of% @h2q3ninc_i3_driver :=
  fun C Q Nb M ε ps cg c2 => ⟨cg+c2+600, ⟨nikdPart C Q Nb M ε ps cg c2⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ninc_i3_driver_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the regular-set clock (`h2q3op_cost_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx_arith (T NC A F nm G Ln q ℓ S : ℕ) (hT : 1 ≤ T) (hTN : T*NC ≤ S)
    (hA : A ≤ q*ℓ) (hF : F ≤ q) (hnm : nm+2 ≤ NC+1) :
    T*NC*((A+1)*(nm+2)*(G+2)+2*F+2+1)+Ln+A+1 ≤
      ((q*ℓ+1)*(G+2)+2*q+3+Ln+q*ℓ+1)*(S+1)^2 := by
  have hNC : NC ≤ S := (Nat.le_mul_of_pos_left NC hT).trans hTN
  have h1 : (A+1)*(nm+2)*(G+2) ≤ (q*ℓ+1)*(S+1)*(G+2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have h2 : T*NC*((A+1)*(nm+2)*(G+2)+2*F+2+1) ≤ S*((q*ℓ+1)*(S+1)*(G+2)+(2*q+3)) :=
    Nat.mul_le_mul hTN (by omega)
  have h3 : S*((q*ℓ+1)*(S+1)*(G+2)+(2*q+3)) ≤
      (q*ℓ+1)*(G+2)*(S+1)^2+(2*q+3)*(S+1)^2 := by
    have : S ≤ S+1 := by omega
    have e : (q*ℓ+1)*(S+1)*(G+2) = (q*ℓ+1)*(G+2)*(S+1) := by ring
    rw [e]
    generalize (q*ℓ+1)*(G+2) = X
    generalize 2*q+3 = Y
    have a1 : S*(X*(S+1)) ≤ (S+1)*(X*(S+1)) := Nat.mul_le_mul_right _ this
    have a2 : S*Y ≤ (S+1)^2*Y := by
      have : S ≤ (S+1)^2 := by nlinarith
      exact Nat.mul_le_mul_right _ this
    calc S*(X*(S+1)+Y) = S*(X*(S+1))+S*Y := by ring
      _ ≤ (S+1)*(X*(S+1))+(S+1)^2*Y := Nat.add_le_add a1 a2
      _ = X*(S+1)^2+Y*(S+1)^2 := by ring
  have h4 : Ln+A+1 ≤ (Ln+q*ℓ+1)*(S+1)^2 := by
    have : 1 ≤ (S+1)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  nlinarith

theorem h2q3op_cost_done : type_of% @h2q3op_cost := by
  intro C Q ps F₀ L₀ R
  set q := Q.F
  set ℓ := C.g.sizes.length
  set Ln := (h2Q3OPLits R).length
  refine ⟨((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*795^2, Q.N, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hReg
  obtain ⟨hF0, hFS, hT0, hLℓ, hTN, hnm, hFq⟩ := h2q3opx_atoms o hRec
  have hF := hFq hReg
  have hA : o.F*(o.L+1) ≤ q*ℓ := by rw [hF]; exact Nat.mul_le_mul_left _ hLℓ
  have hw := h2q3opx_arith o.T o.NC (o.F*(o.L+1)) o.F o.nmax R.Gr Ln q ℓ _ hT0 hTN hA
    (le_of_eq hF) (by omega)
  have hw' : h2Q3OPWork R o ≤ ((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*(x.n+h2QSites x hp+1+1)^2 := by
    unfold h2Q3OPWork h2Q3OPClsW
    exact hw
  -- sites ≤ 768 n + 24 on the regular set
  obtain ⟨hNn, hSblk, hp2, hpn⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hn1 : 1 ≤ x.n := hn
  have h4 := h2Q3S_four_mid_le x hp hS hp2 hpn hn1
  have h4' : 4^(mid x hp) ≤ 32*x.n := by exact_mod_cast h4
  have hm : mid x hp < 4^(mid x hp) := Nat.lt_pow_self (by norm_num)
  have hsites : (h2QSites x hp : ℝ) ≤ 24*((mid x hp : ℝ)+1) := h2Q3_sites_le x hp
  have hsites' : h2QSites x hp ≤ 24*(mid x hp+1) := by exact_mod_cast hsites
  have hsn : x.n+h2QSites x hp+1+1 ≤ 795*x.n := by omega
  have hsq : (x.n+h2QSites x hp+1+1)^2 ≤ 795^2*(x.n^2) := by
    calc _ ≤ (795*x.n)^2 := Nat.pow_le_pow_left hsn 2
      _ = _ := by ring
  have henv : x.n^2 ≤ h2Env (foldedScratchOracleTask.pars x) := by
    refine le_trans ?_ (h2EnvU_le _)
    unfold h2EnvU
    exact Nat.le_mul_of_pos_right _ (by omega)
  calc h2Q3OPWork R o ≤ _ := hw'
    _ ≤ ((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*(795^2*(x.n^2)) := Nat.mul_le_mul_left _ hsq
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_cost_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the every-input caps (`h2q3op_caps_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The inner factor of the work, from `F, ℓ ≤ W`. -/
theorem h2q3opx_inner (F ℓ G Ln W : ℕ) (hW : 1 ≤ W) (hF : F ≤ W) (hl : ℓ ≤ W) :
    (F*ℓ+1)*(G+2)+2*F+3+Ln+F*ℓ+1 ≤ (2*(G+2)+5+Ln+2)*W^2 := by
  have a1 : F*ℓ ≤ W^2 := by nlinarith [Nat.mul_le_mul hF hl]
  have a2 : W ≤ W^2 := by nlinarith
  have a3 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have a4 : (F*ℓ+1)*(G+2) ≤ (2*W^2)*(G+2) := Nat.mul_le_mul_right _ (by omega)
  nlinarith [Nat.mul_le_mul_left Ln a3]

theorem h2q3op_caps_done : type_of% @h2q3op_caps := by
  intro C Q ps F₀ L₀ R
  set ℓ := C.g.sizes.length with hℓ
  set Ln := (h2Q3OPLits R).length
  set LS := ((h2Q3OPLits R).map Int.natAbs).sum
  set DS := R.dflt.1.val+R.dflt.2.val
  set G := R.Gr
  obtain ⟨Ktot, hK⟩ : ∃ K, K = (2*(G+2)+5+Ln+2)+(16+Ln+4)+(h2Q3OPS R+G+2+LS+DS) := ⟨_, rfl⟩
  refine ⟨Ktot+4*ℓ+226, 50, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨hF0, hFS, hT0, hLℓ, hTN, hnm, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = (x.n+2)*W := ⟨_, rfl⟩
  have hSZ : x.n+h2QSites x hp+2 ≤ Z := by
    rw [hZd]
    calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by
          nlinarith only [Nat.zero_le (x.n*h2QSites x hp)]
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hW1' : 1 ≤ W := by omega
  obtain ⟨X, hXd⟩ : ∃ X, X = Z^2*W^2 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hZX : Z ≤ X := by
    rw [hXd]
    calc Z ≤ Z^2 := Nat.le_self_pow (by norm_num) Z
      _ ≤ Z^2*W^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hZ2X : Z^2 ≤ X := by
    rw [hXd]; exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hW2X : W^2 ≤ X := by
    rw [hXd]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hX1 : 1 ≤ X := by omega
  have hFW : o.F ≤ W := by omega
  have hWork : h2Q3OPWork R o ≤ Ktot*X := by
    have hw := h2q3opx_arith o.T o.NC (o.F*(o.L+1)) o.F o.nmax G Ln o.F ℓ _ hT0 hTN
      (Nat.mul_le_mul_left _ (by omega)) le_rfl (by omega)
    have hin := h2q3opx_inner o.F ℓ G Ln W hW1' hFW (by omega)
    have h2 : (x.n+h2QSites x hp+1+1)^2 ≤ Z^2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : h2Q3OPWork R o ≤ ((2*(G+2)+5+Ln+2)*W^2)*Z^2 := by
      unfold h2Q3OPWork h2Q3OPClsW
      exact hw.trans (Nat.mul_le_mul hin h2)
    have e : ((2*(G+2)+5+Ln+2)*W^2)*Z^2 = (2*(G+2)+5+Ln+2)*X := by rw [hXd]; ring
    rw [e] at h3
    exact h3.trans (Nat.mul_le_mul_right _ (by omega))
  have hWW : W ≤ W^2 := Nat.le_self_pow (by norm_num) W
  have hCells : h2Q3OPCells R o ≤ Ktot*X := by
    unfold h2Q3OPCells
    have e1 : o.T*o.NC*(2*o.F+1) ≤ Z*(3*W^2) :=
      Nat.mul_le_mul (hTN.trans (by omega)) (by omega)
    have e2 : o.F*(o.L+1) ≤ W^2 := by
      have := Nat.mul_le_mul hFW (show o.L+1 ≤ W by omega)
      rw [sq]; exact this
    have e3 : Z*(3*W^2) ≤ 3*X := by
      have : Z*W^2 ≤ Z^2*W^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) Z)
      rw [hXd]; linarith
    have e4 : (16+Ln)*1 ≤ (16+Ln)*X := Nat.mul_le_mul_left _ hX1
    have e5 : (16+Ln+4)*X ≤ Ktot*X := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hWord : h2Q3OPWord R x hp ≤ Ktot*X := by
    show (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+G+2)+LS+DS ≤ _
    have h2 : (x.n+h2QSites x hp+2)^2 ≤ Z^2 := Nat.pow_le_pow_left hSZ 2
    have h3 := Nat.mul_le_mul h2 (le_refl (h2Q3OPS R+G+2))
    have h4 := Nat.mul_le_mul_left (h2Q3OPS R+G+2) hZ2X
    have e4 : LS*1 ≤ LS*X := Nat.mul_le_mul_left _ hX1
    have e4' : DS*1 ≤ DS*X := Nat.mul_le_mul_left _ hX1
    have e5 : (h2Q3OPS R+G+2+LS+DS)*X ≤ Ktot*X := Nat.mul_le_mul_right _ (by omega)
    linarith
  -- the polynomial atom
  have pbZ : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (1+(ℓ+56)) (1+12) Z := by
    rw [hZd]; exact h2q3nsmPB_mul pbn pbW
  have pbX : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
      ((1+(ℓ+56))*2+(ℓ+56)*2) ((1+12)*2+12*2) X := by
    rw [hXd]; exact h2q3nsmPB_mul (h2q3nsmPB_pow 2 pbZ) (h2q3nsmPB_pow 2 pbW)
  have pbK : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod Ktot 0 Ktot :=
    h2q3nsmPB_const (Nat.lt_two_pow_self).le hQ
  have pbA := h2q3nsmPB_mul pbK pbX
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ (by omega) (by omega) (h2q3nsmPB_le ?_ pbA))
    assumption

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_caps_done

end

/-! ### merged from `FrontierH2_Q3_MargRunPreL` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the unit tables as `MRQTabs` (`mrc_map_lt`, `mrc_cnt_le`, offsets)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

open Classical in
theorem mrc_map_lt {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p : A.Pre) : h2Q3MMap U A ρ S w p < (((h2Q3MSlots U A ρ S).length : ℕ) : ℤ) := by
  unfold h2Q3MMap
  split_ifs with h
  · obtain ⟨ω, hω, hk⟩ := h
    have := h2q3mm_slot_mem A ρ S p ω hω _ hk
    exact_mod_cast List.idxOf_lt_length_iff.2 this
  · have := Nat.zero_le (h2Q3MSlots U A ρ S).length
    omega

open Classical in
theorem mrc_map_inj {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p p' : A.Pre) (j : ℕ) (h : h2Q3MMap U A ρ S w p = (j : ℤ)) (h' : h2Q3MMap U A ρ S w p' = (j : ℤ)) :
    p = p' := by
  unfold h2Q3MMap at h h'
  by_cases hf : ∃ ω ∈ S p, A.KeyFits ρ p ω (A.rawKey p w)
  · by_cases hf' : ∃ ω ∈ S p', A.KeyFits ρ p' ω (A.rawKey p' w)
    · rw [if_pos hf] at h
      rw [if_pos hf'] at h'
      obtain ⟨ω, hω, hk⟩ := hf
      obtain ⟨ω', hω', hk'⟩ := hf'
      have hm := h2q3mm_slot_mem A ρ S p ω hω _ hk
      have hm' := h2q3mm_slot_mem A ρ S p' ω' hω' _ hk'
      have h1 : (h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode (A.rawKey p w).1) =
          (h2Q3MSlots U A ρ S).idxOf (p'.val, h2Q3WordCode (A.rawKey p' w).1) := by
        have := h.trans h'.symm
        exact_mod_cast this
      have h2 := (List.idxOf_inj hm).mp h1
      simp only [Prod.mk.injEq] at h2
      exact Fin.ext h2.1
    · rw [if_neg hf'] at h'
      omega
  · rw [if_neg hf] at h
    omega

theorem mrc_cnt_le {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) {μ : ℕ → ℤ}
    {um : ℕ} (htab : ∀ (i : Fin (h2Q3MProf U ρ).length) (p : A.Pre),
      μ (um+i.val*(U.catalog A.j).length+p.val) = h2Q3MMap U A ρ S ((h2Q3MProf U ρ).get i) p)
    (j i : ℕ) (hi : i < (h2Q3MProf U ρ).length) :
    h2Q3MCnt μ um (U.catalog A.j).length j i ≤ 1 := by
  classical
  unfold h2Q3MCnt
  set l := (List.range (U.catalog A.j).length).filter fun p => decide (μ (um+i*(U.catalog A.j).length+p) = (j : ℤ))
  have hnd : l.Nodup := (List.nodup_range).filter _
  by_cases he : l = []
  · simp [he]
  · obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil l he
    have hsub : l ⊆ [p0] := by
      intro q hq
      have key : ∀ q ∈ l, q < (U.catalog A.j).length ∧ μ (um+i*(U.catalog A.j).length+q) = (j : ℤ) := by
        intro q hq
        simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
        exact hq
      obtain ⟨hq1, hq2⟩ := key q hq
      obtain ⟨hp1, hp2⟩ := key p0 hp0
      rw [htab ⟨i, hi⟩ ⟨q, hq1⟩] at hq2
      rw [htab ⟨i, hi⟩ ⟨p0, hp1⟩] at hp2
      have := mrc_map_inj A ρ S _ ⟨q, hq1⟩ ⟨p0, hp1⟩ j hq2 hp2
      have e : q = p0 := congrArg Fin.val this
      simp [e]
    have := (hnd.subperm hsub).length_le
    simpa using this

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}

theorem mrc_kt_bnd (kt0 : ℕ) (f : Fin F) :
    kt0 ≤ mruKt fam pol cl kt0 f.val ∧
    mruKt fam pol cl kt0 f.val+mrpCat fam pol cl f*5^(fam.U f).n ≤
      kt0+∑ f' : Fin F, mrpCat fam pol cl f'*5^(fam.U f').n := by
  have hF := mrc_mruKt (fam := fam) (pol := pol) (cl := cl) (kt := kt0)
  have h1 := mruOff_mono (fun i => mruCat fam pol cl i*mruPw fam i) kt0 (show f.val+1 ≤ F from f.isLt)
  have h2 := mruOff_succ (fun i => mruCat fam pol cl i*mruPw fam i) kt0 f.val
  simp only [mruCat_fin, mruPw_fin] at h2
  unfold mruKt at hF ⊢
  have h3 : kt0 ≤ mruOff (fun i => mruCat fam pol cl i*mruPw fam i) kt0 f.val := by
    unfold mruOff; omega
  omega

theorem mrc_um_bnd (um0 : ℕ) (f : Fin F) :
    um0 ≤ mruUm fam pol cl um0 f.val ∧
    mruUm fam pol cl um0 f.val+h2Q3MDin fam cl f*mrpCat fam pol cl f ≤
      um0+∑ f' : Fin F, h2Q3MDin fam cl f'*mrpCat fam pol cl f' := by
  have hF := mrc_mruUm (fam := fam) (pol := pol) (cl := cl) (um := um0)
  have h1 := mruOff_mono (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 (show f.val+1 ≤ F from f.isLt)
  have h2 := mruOff_succ (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 f.val
  simp only [mruCat_fin, mruDin_fin] at h2
  unfold mruUm at hF ⊢
  have h3 : um0 ≤ mruOff (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 f.val := by
    unfold mruOff; omega
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the unit tables of SETUP as `MRQTabs` (`mrc_tabs`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_dense_of {r : Set ℤ} {a l : ℕ} (h : ∀ i < l, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a l := fun i hi0 hi => by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
  have := h n (by exact_mod_cast hi)
  simpa using this

/-- The per-unit quantities of the class run, as functions of `Fin F`. -/
def mrcDinF (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : Fin o.F → ℕ :=
  fun f => h2Q3MDin (o.G.fam τ) cl f
def mrcDoutF (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : Fin o.F → ℕ :=
  fun f => h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f
def mrcCatF (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : Fin o.F → ℕ :=
  fun f => mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f
def mrcPwF (o : H2Q3MObj C x hp) (τ : Fin o.T) : Fin o.F → ℕ := fun f => 5^((o.G.fam τ).U f).n
def mrcKtF (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (w : ℕ) : Fin o.F → ℕ :=
  fun f => mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w) f.val
def mrcUmF (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (w : ℕ) : Fin o.F → ℕ :=
  fun f => mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w+mrcK o τ cl) f.val

theorem mrcDoutF_eq (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (f : Fin o.F) :
    mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val = mrcDoutF o τ cl f :=
  mruDout_fin _ _ _ _ f

theorem mrc_dense3 {r : Set ℤ} {a F : ℕ} (k : ℕ) (hk : 0 < k)
    (h : ∀ f : Fin F, ∀ j < k, ((a+k*f.val+j : ℕ) : ℤ) ∈ r) : ∀ i < k*F, ((a+i : ℕ) : ℤ) ∈ r := by
  intro i hi
  have hf : i/k < F := by rw [Nat.div_lt_iff_lt_mul hk]; linarith [mul_comm k F]
  have := h ⟨i/k, hf⟩ (i%k) (Nat.mod_lt _ hk)
  have e : a+k*(i/k)+i%k = a+i := by have := Nat.div_add_mod i k; omega
  simpa [e] using this

set_option maxHeartbeats 4000000 in
theorem mrc_tabs {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (hIN : 0 < mrcIN o τ cl) :
    MRQTabs lim σ.mem r (mrcSm o w) (mrcA1 o τ cl w) (mrcA1 o τ cl w+mrcV o τ cl) (mrcV o τ cl)
      (mrcDinF o τ cl) (mrcDoutF o τ cl) (mrcUmF o τ cl w) (mrcCatF o τ cl) (mrcKtF o τ cl w)
      (mrcPwF o τ) := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have hwsI := I.hws
  have hmaxIO : 0 ≤ max (mrcIN o τ cl) (mrcOUT o τ cl) := Nat.zero_le _
  have hF := I.hF
  have hA1 : mrcKt o w+mrcK o τ cl+mrcMq o τ cl ≤ mrcA1 o τ cl w := by unfold mrcA1; omega
  have hA2 : mrcA1 o τ cl w+2*mrcV o τ cl ≤ lim.space := by
    unfold mrcA1 mrcV mrcIN mrcOUT mrcSC mrcK mrcMq mrcKt mrcSm mrcBi; omega
  have hV : mrcV o τ cl = max (∏ f, mrcDinF o τ cl f) (∏ f, mrcDoutF o τ cl f) := rfl
  refine ⟨?din_pos, ?dz_seg, ?dz_span, ?dq_seg, ?dq_span, ?tp_seg, ?tp_in, ?kt_seg, ?kt_span, ?um_in,
    ?um_lt, ?cnt_le, ?um_ge, ?V_ge, ?buf_in, ?sm_le, ?a_le, ?a2_le⟩
  case din_pos =>
    intro f
    by_contra h0
    have h0' : mrcDinF o τ cl f = 0 := by omega
    have : mrcIN o τ cl = 0 := Finset.prod_eq_zero (Finset.mem_univ f) h0'
    omega
  case dz_seg =>
    intro i hi
    have hi' : i < o.F := by simpa using hi
    simpa [mrcDinF] using (S.cells ⟨i, hi'⟩).2.2.1
  case dz_span =>
    have := mrc_dense_of (r := r) (a := mrcSm o w+2*o.F) (l := o.F) fun i hi => by
      have := (S.clive ⟨i, hi⟩).2.2.1
      simpa [add_assoc] using this
    simpa [Nat.cast_add, Nat.cast_mul] using this
  case dq_seg =>
    intro i hi
    have hi' : i < o.F := by simpa using hi
    have := (S.cells ⟨i, hi'⟩).2.1
    rw [mrcDoutF_eq] at this
    simpa using this
  case dq_span =>
    have := mrc_dense_of (r := r) (a := mrcSm o w+o.F) (l := o.F) fun i hi => by
      have := (S.clive ⟨i, hi⟩).2.1
      simpa [add_assoc] using this
    simpa [Nat.cast_add, Nat.cast_mul] using this
  case tp_seg =>
    intro f i hi
    have hi3 : i < 3 := by simpa using hi
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.cells f
    interval_cases i
    · simpa [mrcUmF] using c4
    · simpa [mrcCatF] using c5
    · rw [mrcDoutF_eq] at c6; simpa using c6
  case tp_in =>
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · have : mrcA1 o τ cl w ≥ mrcKt o w := by unfold mrcA1; omega
      unfold mrcKt mrcSm mrcBi at *; omega
    · have := mrc_dense_of (r := r) (a := mrcSm o w+3*o.F) (l := 3*o.F)
        (mrc_dense3 (r := r) (a := mrcSm o w+3*o.F) (F := o.F) 3 (by norm_num) fun f j hj => by
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.clive f
          interval_cases j
          · simpa [add_assoc, add_comm, add_left_comm] using c4
          · simpa [add_assoc, add_comm, add_left_comm] using c5
          · simpa [add_assoc, add_comm, add_left_comm] using c6)
      simpa [Nat.cast_add, Nat.cast_mul] using this
  case kt_seg =>
    intro f i hi
    have hi2 : i < 2 := by simpa using hi
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.cells f
    interval_cases i
    · simpa [mrcKtF] using c7
    · simpa [mrcPwF] using c8
  case kt_span =>
    have := mrc_dense_of (r := r) (a := mrcSm o w+6*o.F) (l := 2*o.F)
      (mrc_dense3 (r := r) (a := mrcSm o w+6*o.F) (F := o.F) 2 (by norm_num) fun f j hj => by
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.clive f
        interval_cases j
        · simpa [add_assoc, add_comm, add_left_comm] using c7
        · simpa [add_assoc, add_comm, add_left_comm] using c8)
    simpa [Nat.cast_add, Nat.cast_mul] using this
  case um_in =>
    intro f
    have hb := (mrc_um_bnd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl)
      (mrcKt o w+mrcK o τ cl) f).2
    refine ⟨Nat.zero_le _, ?_, (S.tabs f).2.2.2.2.2⟩
    show mrcUmF o τ cl w f+mrcDinF o τ cl f*mrcCatF o τ cl f ≤ mrcA1 o τ cl w
    unfold mrcUmF mrcDinF mrcCatF
    unfold mrcMq at hA1
    omega
  case um_lt =>
    intro f i hi p hp'
    have := (S.tabs f).2.2.1 ⟨i, hi⟩ ⟨p, hp'⟩
    have h2 := mrc_map_lt ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
      (o.smp τ cl f) ((h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).get ⟨i, hi⟩) ⟨p, hp'⟩
    show σ.mem (mrcUmF o τ cl w f+i*mrcCatF o τ cl f+p) < ((mrcDoutF o τ cl f : ℕ) : ℤ)
    unfold mrcUmF mrcCatF mrcDoutF
    rw [show mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f = (((o.G.fam τ).U f).catalog
      ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length from rfl, this]
    exact h2
  case cnt_le =>
    intro f j i hi
    exact mrc_cnt_le ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)
      (S.tabs f).2.2.1 j i hi
  case um_ge =>
    intro f
    have hb := (mrc_um_bnd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl)
      (mrcKt o w+mrcK o τ cl) f).1
    show mrcSm o w+8*o.F ≤ mrcUmF o τ cl w f
    unfold mrcUmF
    unfold mrcKt mrcSm mrcBi at *
    omega
  case V_ge => exact hV.ge
  case buf_in =>
    refine ⟨Nat.zero_le _, by omega, mrc_dense_of fun i hi => (S.buf _ (by omega) (by omega)).2⟩
  case sm_le =>
    show mrcSm o w+8*o.F ≤ mrcA1 o τ cl w
    unfold mrcKt mrcSm mrcBi at *
    omega
  case a_le => omega
  case a2_le => omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreN` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the record facts (`mrc_envR`, `mrc_slot`)

`mrc_slot`: a nonnegative key word of a record of the run addresses a cell of the slot table of its
unit: in range, live, and holding a slot index `< dout`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The records of the environment. -/
theorem mrc_envR (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) :
    o.grp+5*o.ng ≤ o.r₀ ∧ oracleLightDenseSpan live o.grp (5*o.ng) ∧
    ∀ s : Fin o.ng, Seg mem (o.grp+5*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
        (o.O.keys (o.gs s) : ℤ),(o.descPtr s : ℤ),(o.keyPtr s : ℤ)] ∧
      o.descPtr s+(2+2*o.F) ≤ o.r₀ ∧ oracleLightDenseSpan live (o.descPtr s) (2+2*o.F) ∧
      o.keyPtr s+o.O.keys (o.gs s)*(2*o.F) ≤ o.r₀ ∧
      oracleLightDenseSpan live (o.keyPtr s) (o.O.keys (o.gs s)*(2*o.F)) := by
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  obtain ⟨-, hgf, hgd, -, -, -, -, hrecs, -⟩ := r9
  exact ⟨hgf, hgd, fun s => ⟨(hrecs s).1, (hrecs s).2.1, (hrecs s).2.2.1, (hrecs s).2.2.2.1,
    (hrecs s).2.2.2.2.1⟩⟩

set_option maxHeartbeats 4000000 in
theorem mrc_slot {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (s : Fin o.ng) (hs : s₀ ≤ s.val)
    (hs' : s.val < s₁) (t : ℕ) (ht : t < o.O.keys (o.gs s)) (f : Fin o.F)
    (hnn : 0 ≤ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val)) :
    mrcKtF o τ cl w f ≤ mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f ∧
    mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f <
      mrcKtF o τ cl w f+mrcCatF o τ cl f*mrcPwF o τ f ∧
    ((mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f : ℕ) : ℤ) ∈ r ∧
    (0 ≤ σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f) →
      (σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f)).toNat <
        mrcDoutF o τ cl f) := by
  obtain ⟨p, ω, hseg, h1, -, -, -, -, h6⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC s hs hs'
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -, hkb, -⟩ := hrec s
  have hfa : o.r₀ ≤ w := by
    have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; have := mrc_r0_fr o mem live I.hE; omega
  have hkey : ∀ i, i < 2*o.F → o.keyPtr s+t*(2*o.F)+i < o.r₀ := fun i hi => by
    have : (t+1)*(2*o.F) ≤ o.O.keys (o.gs s)*(2*o.F) := Nat.mul_le_mul_right _ ht
    nlinarith
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by omega)
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  have hnn' : 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) := by
    rw [← hlow _ (hkey _ (by have := f.isLt; omega))]; exact hnn
  obtain ⟨κ, hκ, hκs⟩ := h6 t ht f hnn'
  have w0 : mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    have := hκs 0 (by simp [h2Q3RawKeyWords])
    simpa [h2Q3RawKeyWords] using this
  have hdl : σ.mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    rw [hlow _ (by have := f.isLt; omega)]; exact d0
  have hkl : σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    rw [hlow _ (hkey _ (by have := f.isLt; omega))]; exact w0
  have hsl : mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f =
      mrcKtF o τ cl w f+(p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1 := by
    unfold mrqSlot
    rw [hdl, hkl]
    simp [mrcPwF]
  rw [hsl]
  have hcode := h2q3m5_code_lt κ.1
  have hpl : (p f).val < mrcCatF o τ cl f := (p f).isLt
  have hlt : (p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1 < mrcCatF o τ cl f*5^((o.G.fam τ).U f).n := by
    have : ((p f).val+1)*5^((o.G.fam τ).U f).n ≤ mrcCatF o τ cl f*5^((o.G.fam τ).U f).n :=
      Nat.mul_le_mul_right _ hpl
    nlinarith
  have htab := S.tabs f
  refine ⟨by omega, by simp only [mrcPwF]; omega, ?_, fun _ => ?_⟩
  · have := m2_dense_mem (htab.2.1.2.2) (i := (p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1) hlt
    simpa [mrcKtF, add_assoc] using this
  · have hm := h2q3mm_slot_mem ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
      (o.smp τ cl f) (p f) (ω f) (h1 f) κ hκ
    have hk := htab.1 (p f) κ.1
    rw [if_pos hm] at hk
    have hk' : σ.mem (mrcKtF o τ cl w f+(p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1) =
        ((((h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf ((p f).val, h2Q3WordCode κ.1) : ℕ)) : ℤ) := hk
    rw [hk', Int.toNat_natCast]
    exact List.idxOf_lt_length_iff.2 hm

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreO` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: record data as `ℕ`-indexed functions, value pointers
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- Record data indexed by `ℕ` (`0` out of range). -/
def mrcKeys (o : H2Q3MObj C x hp) (s : ℕ) : ℕ := if h : s < o.ng then o.O.keys (o.gs ⟨s, h⟩) else 0
def mrcDesc (o : H2Q3MObj C x hp) (s : ℕ) : ℕ := if h : s < o.ng then o.descPtr ⟨s, h⟩ else 0
def mrcKp (o : H2Q3MObj C x hp) (s : ℕ) : ℕ := if h : s < o.ng then o.keyPtr ⟨s, h⟩ else 0
def mrcTag (o : H2Q3MObj C x hp) (s : ℕ) : ℕ := if h : s < o.ng then o.O.tag (o.gs ⟨s, h⟩) else 0
/-- The value pointer of record `s` (prefix sums of the run from `a`). -/
def mrcVp (o : H2Q3MObj C x hp) (s₀ a s : ℕ) : ℕ := a+h2q3mrTot o s₀ s

theorem mrcKeys_eq (o : H2Q3MObj C x hp) {s : ℕ} (h : s < o.ng) :
    mrcKeys o s = o.O.keys (o.gs ⟨s, h⟩) := by simp [mrcKeys, h]
theorem mrcDesc_eq (o : H2Q3MObj C x hp) {s : ℕ} (h : s < o.ng) :
    mrcDesc o s = o.descPtr ⟨s, h⟩ := by simp [mrcDesc, h]
theorem mrcKp_eq (o : H2Q3MObj C x hp) {s : ℕ} (h : s < o.ng) :
    mrcKp o s = o.keyPtr ⟨s, h⟩ := by simp [mrcKp, h]
theorem mrcTag_eq (o : H2Q3MObj C x hp) {s : ℕ} (h : s < o.ng) :
    mrcTag o s = o.O.tag (o.gs ⟨s, h⟩) := by simp [mrcTag, h]

theorem mrcVp_eq (o : H2Q3MObj C x hp) (s₀ a : ℕ) (s : Fin o.ng) :
    mrcVp o s₀ a s.val = h2q3mrVP o s₀ a s := rfl

/-- `tot` as a sum over the records with an indicator. -/
theorem mrc_tot_eq (o : H2Q3MObj C x hp) (s₀ s₁ : ℕ) :
    h2q3mrTot o s₀ s₁ = ∑ i : Fin o.ng, if s₀ ≤ i.val ∧ i.val < s₁ then o.O.keys (o.gs i)*o.D.cols else 0 := by
  unfold h2q3mrTot h2q3mrIn
  rw [Finset.sum_filter]

theorem mrc_tot_succ (o : H2Q3MObj C x hp) {s₀ s : ℕ} (h0 : s₀ ≤ s) (hs : s < o.ng) :
    h2q3mrTot o s₀ (s+1) = h2q3mrTot o s₀ s+o.O.keys (o.gs ⟨s, hs⟩)*o.D.cols := by
  rw [mrc_tot_eq, mrc_tot_eq]
  have : ∀ i : Fin o.ng, (if s₀ ≤ i.val ∧ i.val < s+1 then o.O.keys (o.gs i)*o.D.cols else 0) =
      (if s₀ ≤ i.val ∧ i.val < s then o.O.keys (o.gs i)*o.D.cols else 0) +
      (if i = ⟨s, hs⟩ then o.O.keys (o.gs i)*o.D.cols else 0) := by
    intro i
    by_cases h1 : i = ⟨s, hs⟩
    · subst h1; simp [h0]
    · have h2 : i.val ≠ s := fun h => h1 (Fin.ext h)
      simp only [h1, if_false, add_zero]
      by_cases h3 : s₀ ≤ i.val ∧ i.val < s
      · simp [h3, show i.val < s+1 by omega]
      · rw [if_neg h3, if_neg]; omega
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
  simp

theorem mrc_tot_mono (o : H2Q3MObj C x hp) {s₀ s s' : ℕ} (h : s ≤ s') :
    h2q3mrTot o s₀ s ≤ h2q3mrTot o s₀ s' := by
  rw [mrc_tot_eq, mrc_tot_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : s₀ ≤ i.val ∧ i.val < s
  · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
  · rw [if_neg h1]; exact Nat.zero_le _

/-- A single record's values are at most the run's values. -/
theorem mrc_tot_ge (o : H2Q3MObj C x hp) {s₀ s₁ : ℕ} (i : Fin o.ng) (h0 : s₀ ≤ i.val) (h1 : i.val < s₁) :
    o.O.keys (o.gs i)*o.D.cols ≤ h2q3mrTot o s₀ s₁ := by
  rw [mrc_tot_eq]
  have := Finset.single_le_sum (f := fun i : Fin o.ng => if s₀ ≤ i.val ∧ i.val < s₁ then
    o.O.keys (o.gs i)*o.D.cols else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [h0, h1] using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the bank facts of `MRQAll` (`mrc_bank_*`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_envBank (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) :
    o.D.bank+o.D.tags*(o.D.cols*o.D.count) ≤ o.r₀ ∧
    oracleLightDenseSpan live o.D.bank (o.D.tags*(o.D.cols*o.D.count)) := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨-, ⟨ra, fra, dsc, geo, e, -, -, hfra, hr4, hDA, -⟩, -, hcap, -⟩ := hDict
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, hbd, -⟩ := hDA
  exact ⟨by have := hcap.1; omega, hbd⟩

theorem mrc_cell_lt (o : H2Q3MObj C x hp) {t r cc : ℕ} (ht : t < o.D.tags) (hr : r < o.D.count)
    (hcc : cc < o.D.cols) (hb : o.D.bank+o.D.tags*(o.D.cols*o.D.count) ≤ o.r₀) :
    o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r < o.D.bank+o.D.tags*(o.D.cols*o.D.count) := by
  have e1 : (t+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) := Nat.mul_le_mul_right _ ht
  have e2 : o.D.cols*(r+1) ≤ o.D.cols*o.D.count := Nat.mul_le_mul_left _ hr
  nlinarith

theorem mrc_sum_abs (count : ℕ) (W : ℤ) (hW : 0 ≤ W) (c : ℕ → ℤ)
    (h : ∀ r < count, (((count+1)*((c r).natAbs+1) : ℕ) : ℤ) ≤ W) :
    ∑ r ∈ Finset.range count, |c r| ≤ W := by
  have h1 : ∀ r ∈ Finset.range count, ((count : ℤ)+1)*|c r| ≤ W := fun r hr => by
    have := h r (Finset.mem_range.1 hr)
    push_cast at this
    nlinarith [(Nat.cast_nonneg count : (0:ℤ) ≤ count)]
  have h2 : ((count : ℤ)+1)*∑ r ∈ Finset.range count, |c r| ≤ count*W := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ r ∈ Finset.range count, W := Finset.sum_le_sum h1
      _ = count*W := by simp
  have h3 : (count : ℤ)*W ≤ ((count : ℤ)+1)*W := by nlinarith
  have h4 : 0 < (count : ℤ)+1 := by positivity
  exact le_of_mul_le_mul_left (h2.trans h3) h4

/-- `|σ.mem|` of a bank column sums to at most `word`. -/
theorem mrc_bank_w {o : H2Q3MObj C x hp} {mem μ : ℕ → ℤ} (hS : Std lim)
    (hBW : H2Q3MBankWord o.D mem lim) (hμ : ∀ y < o.r₀, μ y = mem y)
    (hb : o.D.bank+o.D.tags*(o.D.cols*o.D.count) ≤ o.r₀) {t : ℕ} (ht : t < o.D.tags) {cc : ℕ}
    (hcc : cc < o.D.cols) :
    ∑ r ∈ Finset.range o.D.count, |μ (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r)| ≤ lim.word := by
  have hw : 0 ≤ lim.word := by have := hS.space_le; omega
  refine mrc_sum_abs o.D.count lim.word hw _ fun r hr => ?_
  have := hBW t ht r hr cc hcc
  rw [hμ _ (by have := mrc_cell_lt o ht hr hcc hb; omega)]
  have e : o.D.cell t r cc = o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r := by
    unfold H2ADict.cell; ring
  rw [e] at this
  exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreQ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: static facts of `MRQBlk` (`mrc_f_*`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_tot_self (o : H2Q3MObj C x hp) (s₀ : ℕ) : h2q3mrTot o s₀ s₀ = 0 := by
  rw [mrc_tot_eq]
  exact Finset.sum_eq_zero fun i _ => by rw [if_neg]; omega

theorem MrcIn.hr0 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    o.r₀+11 ≤ o.fr₀ ∧ o.fr₀ ≤ a ∧ a+h2q3mrTot o s₀ s₁ ≤ w ∧ w ≤ lim.space ∧ s₁ ≤ o.ng := by
  have := mrc_r0_fr o mem live I.hE
  have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; have := I.hws
  have := I.hC.2.2.1
  refine ⟨by omega, by omega, by omega, by omega, this⟩

theorem mrc_f_cols_tot (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) : o.D.cols ≤ h2q3mrTot o s₀ s₁ := by
  have hng := I.hr0.2.2.2.2
  have hs : s₀ < o.ng := by omega
  have hk := h2Q3Owner_keys_pos C o.G o.sel o.smp o.hreq o.entC (o.gs ⟨s₀, hs⟩)
  have := mrc_tot_ge o (s₀ := s₀) (s₁ := s₁) ⟨s₀, hs⟩ le_rfl h01
  have h2 : o.D.cols ≤ o.O.keys (o.gs ⟨s₀, hs⟩)*o.D.cols := Nat.le_mul_of_pos_left _ hk
  omega

theorem mrc_f_tags (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) : 0 < o.D.tags := by
  have hng := I.hr0.2.2.2.2
  have := h2q3mr_tag_lt o ⟨s₀, by omega⟩
  omega

theorem mrc_f_bi_val (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ r' < o.D.count, σ.mem (mrcBi o w+r') = -1 ∨
      (0 ≤ σ.mem (mrcBi o w+r') ∧ σ.mem (mrcBi o w+r') < ((mrcIN o τ cl : ℕ) : ℤ)) := by
  intro r' hr'
  have := S.bi_val ⟨r', hr'⟩
  simp only at this
  rw [this]
  unfold h2Q3MBIdx
  by_cases hall : ∀ f, (fun f => o.G.bw τ ((mrcRankE o.D).symm ⟨r', hr'⟩) f) f ∈
      h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)
  · right
    rw [if_pos hall]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hbox : (fun f => (h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).idxOf
        (o.G.bw τ ((mrcRankE o.D).symm ⟨r', hr'⟩) f)) ∈ h2Q3MBox (h2Q3MDin (o.G.fam τ) cl) := by
      simp only [Fintype.mem_piFinset, Finset.mem_range]
      intro f
      exact List.idxOf_lt_length_iff.2 (hall f)
    exact_mod_cast m7_rad_lt (h2Q3MDin (o.G.fam τ) cl) _ hbox
  · left
    rw [if_neg hall]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: static facts of `MRQBlk`, records and banks (`mrc_f_*`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_f_hrec (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → σ.mem (o.grp+5*s'+2) = ((mrcKeys o s' : ℕ) : ℤ) ∧
      σ.mem (o.grp+5*s'+3) = ((mrcDesc o s' : ℕ) : ℤ) ∧ σ.mem (o.grp+5*s'+4) = ((mrcKp o s' : ℕ) : ℤ) ∧
      ((o.grp+5*s'+2 : ℕ) : ℤ) ∈ r ∧ ((o.grp+5*s'+3 : ℕ) : ℤ) ∈ r ∧ ((o.grp+5*s'+4 : ℕ) : ℤ) ∈ r := by
  intro s' h0 h1
  have hr := I.hr0
  have hng := hr.2.2.2.2
  have hs : s' < o.ng := by omega
  obtain ⟨hgb, hgd, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨hseg, -⟩ := hrec ⟨s', hs⟩
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by have := mrc_r0_fr o mem live I.hE; omega)
  have hb : o.grp+5*s'+4 < o.r₀ := by omega
  have e2 := hseg 2 (by simp)
  have e3 := hseg 3 (by simp)
  have e4 := hseg 4 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow _ (by omega), e2, mrcKeys_eq o hs]
  · rw [hlow _ (by omega), e3, mrcDesc_eq o hs]
  · rw [hlow _ (by omega), e4, mrcKp_eq o hs]
  · have hh : 5*s'+2 < 5*o.ng := by omega
    have := m2_dense_mem hgd (i := 5*s'+2) hh
    exact S.live (by simpa [add_assoc] using this)
  · have hh : 5*s'+3 < 5*o.ng := by omega
    have := m2_dense_mem hgd (i := 5*s'+3) hh
    exact S.live (by simpa [add_assoc] using this)
  · have hh : 5*s'+4 < 5*o.ng := by omega
    have := m2_dense_mem hgd (i := 5*s'+4) hh
    exact S.live (by simpa [add_assoc] using this)

theorem mrc_f_hdk (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    ∀ s', s₀ ≤ s' → s' < s₁ → mrcDesc o s'+(2+2*o.F) ≤ a ∧ mrcKp o s'+mrcKeys o s'*(2*o.F) ≤ a := by
  intro s' h0 h1
  have hr := I.hr0
  have hs : s' < o.ng := by have := hr.2.2.2.2; omega
  obtain ⟨hgb, hgd, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hd, -, hk, -⟩ := hrec ⟨s', hs⟩
  rw [mrcDesc_eq o hs, mrcKp_eq o hs, mrcKeys_eq o hs]
  have := mrc_r0_fr o mem live I.hE
  omega

theorem mrc_f_hgrp (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    o.grp+5*s₁ ≤ a := by
  have hr := I.hr0
  obtain ⟨hgb, hgd, hrec⟩ := mrc_envR o mem live I.hE
  have := mrc_r0_fr o mem live I.hE
  have := hr.2.2.2.2
  omega

theorem mrc_f_hvp (o : H2Q3MObj C x hp) (s₀ a s₁ : ℕ) (hng : s₁ ≤ o.ng) :
    ∀ s', s₀ ≤ s' → s' < s₁ → mrcVp o s₀ a (s'+1) = mrcVp o s₀ a s'+mrcKeys o s'*o.D.cols := by
  intro s' h0 h1
  have hs : s' < o.ng := by omega
  unfold mrcVp
  rw [mrc_tot_succ o h0 hs, mrcKeys_eq o hs]
  ring

theorem mrc_f_tag (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → σ.mem (o.grp+5*s') = ((mrcTag o s' : ℕ) : ℤ) ∧
      ((o.grp+5*s' : ℕ) : ℤ) ∈ r ∧ mrcTag o s' < o.D.tags := by
  intro s' h0 h1
  have hr := I.hr0
  have hs : s' < o.ng := by omega
  obtain ⟨hgb, hgd, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨hseg, -⟩ := hrec ⟨s', hs⟩
  have e0 := hseg 0 (by simp)
  simp only [List.getElem_cons_zero] at e0
  have := mrc_r0_fr o mem live I.hE
  refine ⟨?_, ?_, ?_⟩
  · rw [S.low _ (by omega), add_zero] at *
    simpa [mrcTag_eq o hs] using e0
  · have hh : 5*s' < 5*o.ng := by omega
    have := m2_dense_mem hgd (i := 5*s') hh
    exact S.live this
  · rw [mrcTag_eq o hs]; exact h2q3mr_tag_lt o ⟨s', hs⟩

theorem mrc_f_hmono (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    ∀ i j, s₀ ≤ i → i ≤ j → j < s₁ → mrcTag o i ≤ mrcTag o j := by
  intro i j h0 h1 h2
  have hng := I.hr0.2.2.2.2
  have hi : i < o.ng := by omega
  have hj : j < o.ng := by omega
  rw [mrcTag_eq o hi, mrcTag_eq o hj]
  obtain ⟨-, hord⟩ := I.hfix
  have hci := I.hC.2.2.2 ⟨i, hi⟩ h0 (show i < s₁ by omega)
  have hcj := I.hC.2.2.2 ⟨j, hj⟩ (show s₀ ≤ j by omega) h2
  exact hord ⟨i, hi⟩ ⟨j, hj⟩ h1 (hci.1.trans hcj.1.symm) (hci.2.trans hcj.2.symm)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreS` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `HR`, `AR`, slot placement, bank facts of `MRQAll`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_f_ktK (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    mrcKt o w+mrcK o τ cl+mrcMq o τ cl+mrcSC o τ+2*mrcV o τ cl ≤ lim.space ∧ w ≤ mrcKt o w := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have := I.hws
  constructor
  · unfold mrcKt mrcSm mrcBi mrcK mrcMq mrcSC mrcV mrcIN mrcOUT; omega
  · unfold mrcKt mrcSm mrcBi; omega

theorem mrc_f_dword (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (s : Fin o.ng) (hs : s₀ ≤ s.val) (hs' : s.val < s₁)
    (f : Fin o.F) : ∃ n : ℕ, σ.mem (o.descPtr s+2+2*f.val) = (n : ℤ) := by
  obtain ⟨p, ω, hseg, -⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC s hs hs'
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -⟩ := hrec s
  have := mrc_r0_fr o mem live I.hE
  have hr := I.hr0
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  refine ⟨(p f).val, ?_⟩
  rw [S.low _ (by have := f.isLt; omega)]; exact d0

theorem mrc_f_HR (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → MRQCpR lim σ.mem r (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDoutF o τ cl)
      (mrcDesc o s') (mrcKp o s') (mrcKeys o s') := by
  intro s' h0 h1
  have hr := I.hr0
  have hs : s' < o.ng := by omega
  obtain ⟨hgb, hgd, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, hdd, hkb, hkd⟩ := hrec ⟨s', hs⟩
  have hr0 := mrc_r0_fr o mem live I.hE
  have hK := mrc_f_ktK I
  rw [mrcDesc_eq o hs, mrcKp_eq o hs, mrcKeys_eq o hs]
  refine ⟨fun i h0 h1 => S.live (hdd i h0 h1), by omega, fun f => ?_, fun i h0 h1 => S.live (hkd i h0 h1),
    by omega, fun t ht f hnn => ?_⟩
  · obtain ⟨n, hn⟩ := mrc_f_dword I S ⟨s', hs⟩ h0 h1 f
    rw [hn]; exact Int.natCast_nonneg _
  · obtain ⟨b1, b2, b3, b4⟩ := mrc_slot I S ⟨s', hs⟩ h0 h1 t ht f hnn
    have := (mrc_kt_bnd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl) (mrcKt o w) f).2
    refine ⟨b3, ?_, b4⟩
    have e : mrcKtF o τ cl w f+mrcCatF o τ cl f*mrcPwF o τ f ≤ mrcKt o w+mrcK o τ cl := this
    omega

theorem mrc_f_slotpos (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (s : Fin o.ng) (hs : s₀ ≤ s.val)
    (hs' : s.val < s₁) (t : ℕ) (ht : t < o.O.keys (o.gs s)) (f : Fin o.F)
    (hnn : 0 ≤ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val)) :
    mrcKt o w ≤ mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f ∧
    mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f <
      mrcKt o w+mrcK o τ cl := by
  obtain ⟨b1, b2, b3, b4⟩ := mrc_slot I S s hs hs' t ht f hnn
  have := mrc_kt_bnd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl) (mrcKt o w) f
  have e : mrcKtF o τ cl w f+mrcCatF o τ cl f*mrcPwF o τ f ≤ mrcKt o w+mrcK o τ cl := this.2
  have e2 : mrcKt o w ≤ mrcKtF o τ cl w f := this.1
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the total clock `mrcTotT` and its bound `c * h2q3mrBudget`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The clock of the blocks stage, in closed form (`MRQAll.T` of `mrcAll`). -/
def mrcBlkT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ c6 c8 : ℕ) : ℕ :=
  o.D.tags*((o.D.cols*((c6*(o.D.count+mrcIN o τ cl+1)+(40*o.F+20)+
    c8*((∑ f, mrcCatF o τ cl f+o.F+1)*mrcV o τ cl+(o.F+1)^2)+200)+20)+300)+10)+
  ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90)+60

/-- The whole clock of `pre` in the flag-`0` branch with records, columns and `IN > 0`. -/
def mrcTotT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ c2 c3 c4 c5 c6 c8 : ℕ) : ℕ :=
  200+400+100+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+
    mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

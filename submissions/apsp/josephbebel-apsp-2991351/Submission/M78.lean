import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Submission.M32
import Submission.M4
import Submission.M43
import Submission.M64
import Submission.M67
import Submission.M70
import Submission.M72
import Submission.M73
import Submission.M74
import Submission.M75
import Submission.M76
import Submission.M77

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightCanonicalGatherInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def weightRow : Expr := v 0 +' k 4 *' v 4
private def weightA : Expr := M (weightRow +' k 2)
private def weightB : Expr := M (weightRow +' k 3)
private def weightUpdate : Expr :=
  v 3 *' (k 1 -' k 2 *' M (weightRow +' k 1) *' (weightA +' weightB -' weightA *' weightB))

private theorem weightSeedLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 4 <' v 1) (.set 3 weightUpdate ;; .set 4 (v 4 +' k 1)))
    (hStart : 0 ≤ a.loc 4)
    (hData : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 1)) :
    OracleNativeInitializedExec lim P d code a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hUpdate hInc =>
    cases hUpdate with | set hUpdate =>
    cases hInc with | set hInc =>
    have hI : start.loc 4 < start.loc 1 := hc
    have hCell (j : ℤ) (hj : 0 ≤ j) (hj' : j < 4) :
        start.loc 0+4*start.loc 4+j ∈ r := by
      simpa only [add_assoc] using hData (4*start.loc 4+j) (by omega) (by omega)
    have h1 := hCell 1 (by decide) (by decide)
    have h2 := hCell 2 (by decide) (by decide)
    have h3 := hCell 3 (by decide) (by decide)
    have hRead : OracleNativeExpressionReads start r weightUpdate := by
      simp [weightUpdate,weightRow,weightA,weightB,OracleNativeExpressionReads,Expr.val,Op.eval,h1,h2,h3]
    obtain ⟨hTail,hStable⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hData)
    exact ⟨.whileTrue hs hc (by trivial) (.seq (.set hUpdate hRead) (.set hInc (by trivial))) hTail,hStable⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The weight seed reads initialized serialized coordinates and leaves memory unchanged. -/
theorem oracleLightSelectorLowWeightSeed_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowWeightSeedBody a b t)
    (hData : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 1)) :
    OracleNativeInitializedExec lim P d selectorLowWeightSeedBody a b t r r ∧ b.mem = a.mem := by
  unfold selectorLowWeightSeedBody Stmt.for at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | set hA =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨hTrack,hStable⟩ := weightSeedLoop_initialized hLoop rfl (by simp [Expr.val]) hData
  exact ⟨.seq (.set hA trivial) (.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial)),hStable⟩

/-- The canonical coefficient entry computes both seeds on the original memory. -/
theorem oracleLightSelectorLowDerivedSeedGather_initialized
    {lim : Limits} {P : Program} {d t pRank pWeight pGather : ℕ} {a b : State} {r : Set ℤ} {gather : Stmt}
    (hRank : P[pRank]? = some selectorLowRankSeedBody)
    (hWeight : P[pWeight]? = some selectorLowWeightSeedBody)
    (hGather : P[pGather]? = some gather)
    (hData : OracleWalshInitializedRange r (a.loc 0) (4*(2*a.loc 3)))
    (h : Exec lim P d (selectorLowDerivedSeedGatherBody pRank pWeight pGather) a b t)
    (hContinue : ∀ (seeded after : State) seedTime work,
      Exec lim P (d+1) selectorLowWeightSeedBody
        ⟨frame [a.loc 0,2*a.loc 3,a.loc 18],a.mem⟩ seeded seedTime →
      let rank := a.loc 15*a.loc 16+a.loc 17
      let weight := seeded.loc 0
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,
        a.loc 8,a.loc 9,a.loc 10,a.loc 11,rank,a.loc 12,a.loc 13,a.loc 14,weight]
      Exec lim P (d+1) gather ⟨frame args,a.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) gather ⟨frame args,a.mem⟩ after work r ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowDerivedSeedGatherBody pRank pWeight pGather)
      a b t r ready := by
  unfold selectorLowDerivedSeedGatherBody at h ⊢
  cases h with | seq hRankCall hTail =>
  cases hRankCall with | @call _ _ rank _ _ _ _ rankTime hRankArgs hRankCode hRankDepth hRankRun =>
  rw [hRank,Option.some.injEq] at hRankCode
  cases hRankCode
  cases hRankRun with | set hRankSet =>
  cases hTail with | seq hWeightCall hGatherCall =>
  cases hWeightCall with | @call _ _ weight _ _ _ _ weightTime hWeightArgs hWeightCode hWeightDepth hWeightRun =>
  rw [hWeight,Option.some.injEq] at hWeightCode
  cases hWeightCode
  obtain ⟨hWeightTrack,hStable⟩ := oracleLightSelectorLowWeightSeed_initialized hWeightRun
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hData)
  cases hGatherCall with | @call _ _ out _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hGather,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack⟩ := hContinue weight out weightTime work (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hWeightRun) (by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hStable] using hRun)
  refine ⟨ready,.seq (.call hRankArgs (by simp [OracleNativeExpressionReads]) hRank hRankDepth (.set hRankSet (by trivial)))
    (.seq (.call (σ' := weight) hWeightArgs (by simp [OracleNativeExpressionReads]) hWeight hWeightDepth hWeightTrack)
      (.call (σ' := out) hArgs (by simp [OracleNativeExpressionReads]) hGather hDepth ?_))⟩
  simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hStable] using hTrack

private def finalGatherExpr : Expr :=
  v 4 +' M (v 2 +' v 5) *' M (v 3 +' M (v 1 +' v 5))

private theorem weightedGatherLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 5 <' v 0) (.set 4 finalGatherExpr ;; .set 5 (v 5 +' k 1)))
    (hStart : 0 ≤ a.loc 5)
    (hRanks : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (hWeights : OracleWalshInitializedRange r (a.loc 2) (a.loc 0))
    (hCoefficients : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → a.loc 3+a.mem (a.loc 1+i).toNat ∈ r) :
    OracleNativeInitializedExec lim P d code a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hSum hInc =>
    cases hSum with | set hSum =>
    cases hInc with | set hInc =>
    have hi : start.loc 5 < start.loc 0 := hc
    have hRank := hRanks _ hStart hi
    have hWeight := hWeights _ hStart hi
    have hCoeff := hCoefficients _ hStart hi
    have hExpr : OracleNativeExpressionReads start r finalGatherExpr :=
      ⟨trivial,⟨⟨⟨trivial,trivial⟩,hWeight⟩,⟨⟨trivial,⟨⟨trivial,trivial⟩,hRank⟩⟩,hCoeff⟩⟩⟩
    obtain ⟨hRest,hStable⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hRanks)
      (by simpa [Function.update_of_ne] using hWeights)
      (by simpa [Function.update_of_ne] using hCoefficients)
    exact ⟨.whileTrue hs hc (by trivial) (.seq (.set hSum hExpr) (.set hInc (by trivial))) hRest,hStable⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Gather from the exact initialized rank, weight, and coefficient addresses. -/
theorem oracleLightSelectorLowWeightedGather_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowWeightedGatherBody a b t)
    (hRanks : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (hWeights : OracleWalshInitializedRange r (a.loc 2) (a.loc 0))
    (hCoefficients : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → a.loc 3+a.mem (a.loc 1+i).toNat ∈ r) :
    OracleNativeInitializedExec lim P d selectorLowWeightedGatherBody a b t r r ∧ b.mem = a.mem := by
  unfold selectorLowWeightedGatherBody Stmt.for at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | set hA =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨hTrack,hStable⟩ := weightedGatherLoop_initialized hLoop rfl (by simp [Expr.val])
    hRanks hWeights hCoefficients
  exact ⟨.seq (.set hA trivial) (.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial)),hStable⟩

/-- A completed sparse schedule supplies the actual weighted gather. -/
theorem oracleLightSelectorLowSparseGather_initialized
    {lim : Limits} {P : Program} {d t pSchedule pGather : ℕ} {a b : State} {r : Set ℤ} {schedule : Stmt}
    (hSchedule : P[pSchedule]? = some schedule) (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (h : Exec lim P d (selectorLowSparseGatherBody pSchedule pGather) a b t)
    (hProduce : ∀ mid work,
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6]
      Exec lim P (d+1) schedule ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) schedule ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (mid.loc 0) (a.loc 7) ∧
        OracleWalshInitializedRange ready (a.loc 8) (a.loc 7) ∧
        (∀ i : ℤ, 0 ≤ i → i < a.loc 7 → a.loc 9+mid.mem (mid.loc 0+i).toNat ∈ ready)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseGatherBody pSchedule pGather)
      a b t r ready := by
  unfold selectorLowSparseGatherBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hSchedule,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hRanks,hWeights,hCoeff⟩ := hProduce mid work (by simpa [Expr.val] using hRun)
  cases hSecond with | @call _ _ after _ _ _ _ _ hArgs' hCode' hDep' hRun' =>
  rw [hGather,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨hRead,_⟩ := oracleLightSelectorLowWeightedGather_initialized hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRanks)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hWeights)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hCoeff)
  exact ⟨ready,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hSchedule hDep
    (by simpa [Expr.val] using hTrack))
    (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hGather hDep' hRead)⟩

private def panelArgs (reg count : ℕ) : List Expr :=
  (List.range count).map fun i => M (v reg +' k i)

private theorem panelArgs_reads {a : State} {r : Set ℤ} {reg count : ℕ}
    (hLive : OracleWalshInitializedRange r (a.loc reg) count) :
    ∀ e ∈ panelArgs reg count, OracleNativeExpressionReads a r e := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hI := List.mem_range.mp hi
  exact ⟨⟨trivial,trivial⟩,hLive i (by positivity) (by exact_mod_cast hI)⟩

/-- The scheduled tile preparation loads the actual 18-word left and
29-word right records. Its postcondition retains both initialized operands. -/
theorem oracleLightSelectorLowCroppedTilePrepare_initialized
    {lim : Limits} {P : Program} {d t pLeft pRight : ℕ} {a b : State} {r : Set ℤ}
    {left right : Stmt} {leftBase leftLen rightBase rightLen : ℤ}
    (hLeft : P[pLeft]? = some left) (hRight : P[pRight]? = some right)
    (hLeftArgs : OracleWalshInitializedRange r (a.loc 0) 18)
    (hRightArgs : OracleWalshInitializedRange r (a.loc 1) 29)
    (h : Exec lim P d (selectorLowCroppedTilePrepareBody pLeft pRight) a b t)
    (hPrepareLeft : ∀ mid work,
      let args := (List.range 18).map fun i : ℕ => a.mem (a.loc 0+i).toNat
      Exec lim P (d+1) left ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) left ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready leftBase leftLen)
    (hPrepareRight : ∀ (mid after : State) work ready, r ⊆ ready →
      let args := (List.range 29).map fun i : ℕ => mid.mem (a.loc 1+i).toNat
      Exec lim P (d+1) right ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) right ⟨frame args,mid.mem⟩ after work ready final ∧
        OracleWalshInitializedRange final rightBase rightLen) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCroppedTilePrepareBody pLeft pRight) a b t r final ∧
      OracleWalshInitializedRange final leftBase leftLen ∧ OracleWalshInitializedRange final rightBase rightLen := by
  change Exec lim P d (.call pLeft (panelArgs 0 18) 2 ;; .call pRight (panelArgs 1 29) 0) a b t at h
  change ∃ final, OracleNativeInitializedExec lim P d (.call pLeft (panelArgs 0 18) 2 ;; .call pRight (panelArgs 1 29) 0) a b t r final ∧
    OracleWalshInitializedRange final leftBase leftLen ∧ OracleWalshInitializedRange final rightBase rightLen
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hLeft,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hLeftLive⟩ := hPrepareLeft mid work (by
    simpa only [panelArgs,List.map_map,Function.comp_def,Expr.val,Op.eval] using hRun)
  cases hSecond with | @call _ _ after _ _ _ _ work' hArgs' hCode' hDep' hRun' =>
  rw [hRight,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hRightLive⟩ := hPrepareRight mid after work' ready hTrack.keeps (by
    simpa only [panelArgs,List.map_map,Function.comp_def,Expr.val,Op.eval,
      Function.update_of_ne (by decide : 1 ≠ 2)] using hRun')
  refine ⟨final,.seq (r' := ready) (.call hArgs (panelArgs_reads hLeftArgs) hLeft hDep ?_)
    (.call (σ' := after) hArgs' (panelArgs_reads (reg := 1) (count := 29) (by
      simpa [Function.update_of_ne (by decide : 1 ≠ 2)] using hRightArgs.mono hTrack.keeps)) hRight hDep' ?_),
    hLeftLive.mono hTrack'.keeps,hRightLive⟩
  · simpa only [panelArgs,List.map_map,Function.comp_def,Expr.val,Op.eval] using hTrack
  · simpa only [panelArgs,List.map_map,Function.comp_def,Expr.val,Op.eval,
      Function.update_of_ne (by decide : 1 ≠ 2)] using hTrack'

private theorem supportCountLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 3 <' v 1) (.set 2 (v 2 *' M (v 0 +' k 3 *' v 3)) ;; .set 3 (v 3 +' k 1)))
    (hStart : 0 ≤ a.loc 3)
    (hData : OracleWalshInitializedRange r (a.loc 0) (3*a.loc 1)) :
    OracleNativeInitializedExec lim P d code a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hUpdate hInc =>
    cases hUpdate with | set hUpdate =>
    cases hInc with | set hInc =>
    have hI : start.loc 3 < start.loc 1 := hc
    have hCell := hData (3*start.loc 3) (by omega) (by omega)
    have hRead : OracleNativeExpressionReads start r (v 2 *' M (v 0 +' k 3 *' v 3)) :=
      ⟨trivial,⟨⟨trivial,⟨trivial,trivial⟩⟩,hCell⟩⟩
    obtain ⟨hTail,hStable⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hData)
    exact ⟨.whileTrue hs hc (by trivial) (.seq (.set hUpdate hRead) (.set hInc (by trivial))) hTail,hStable⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Count the support terms from the initialized descriptor records. -/
theorem oracleLightSelectorLowSupportCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowSupportCountBody a b t)
    (hData : OracleWalshInitializedRange r (a.loc 0) (3*a.loc 1)) :
    OracleNativeInitializedExec lim P d selectorLowSupportCountBody a b t r r ∧ b.mem = a.mem := by
  unfold selectorLowSupportCountBody Stmt.for at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | set hA =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨hTrack,hStable⟩ := supportCountLoop_initialized hLoop rfl (by simp [Expr.val]) hData
  exact ⟨.seq (.set hA trivial) (.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial)),hStable⟩


/-- Materialize the two scalar seeds before launching support expansion. -/
theorem oracleLightSelectorLowScheduleSeed_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowScheduleSeedBody a b t) :
    OracleNativeInitializedExec lim P d selectorLowScheduleSeedBody a b t r
      (insert (a.loc 1) (insert (a.loc 0) r)) := by
  unfold selectorLowScheduleSeedBody at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | store ha hv hf =>
  cases hTail with | seq hB hRet =>
  cases hB with | store hb hw hg =>
  cases hRet with | set hRet =>
  exact .seq (.store ha hv hf trivial trivial) (.seq (.store hb hw hg trivial trivial) (.set hRet trivial))

/-- Count support terms from the actual records and launch the evaluator
with the initial rank and weight cells already written. -/
theorem oracleLightSelectorLowCountedSupportGather_initialized
    {lim : Limits} {P : Program} {d t pRecords pCount pSeed pGather : ℕ}
    {a b : State} {r : Set ℤ} {records gather : Stmt}
    (details : State → Set ℤ → Prop) (terms : ℤ)
    (hRecords : P[pRecords]? = some records)
    (hCount : P[pCount]? = some selectorLowSupportCountBody)
    (hSeed : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hGather : P[pGather]? = some gather)
    (h : Exec lim P d (selectorLowCountedSupportGatherBody pRecords pCount pSeed pGather) a b t)
    (hProduce : ∀ mid work,
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5]
      Exec lim P (d+1) records ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) records ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (a.loc 5) (3*a.loc 0) ∧ details mid ready)
    (hCountSpec : ∀ mid ready, details mid ready →
      ∃ fuel, Meets lim P pCount (d+1) [a.loc 5,a.loc 0] mid.mem fuel (fun ret _ => ret = terms))
    (hContinue : ∀ (mid seeded after : State) work ready,
      details mid ready →
      seeded.mem = Function.update (Function.update mid.mem (a.loc 6).toNat (a.loc 10))
        (a.loc 7).toNat (a.loc 13) →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 5) (3*a.loc 0) →
      let seedReady := insert (a.loc 7) (insert (a.loc 6) ready)
      let args := [a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 0,a.loc 5,1,terms,a.loc 11,a.loc 12]
      Exec lim P (d+1) gather ⟨frame args,seeded.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) gather ⟨frame args,seeded.mem⟩ after work seedReady final) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCountedSupportGatherBody pRecords pCount pSeed pGather)
      a b t r ready := by
  unfold selectorLowCountedSupportGatherBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | @call _ _ mid _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hRecords,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hLive,hDetails⟩ := hProduce mid work (by simpa [Expr.val] using hRun)
  cases hTail with | seq hCountCall hTail =>
  cases hCountCall with | @call _ _ counted _ _ _ _ countTime hCountArgs hCountCode hCountDep hCountRun =>
  rw [hCount,Option.some.injEq] at hCountCode
  cases hCountCode
  obtain ⟨hCountTrack,hCountMem⟩ := oracleLightSelectorLowSupportCount_initialized hCountRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLive)
  obtain ⟨_,code,hCode,reference,_,hRef,_,hTerms⟩ := hCountSpec mid ready hDetails
  rw [hCount,Option.some.injEq] at hCode
  subst code
  have hCountRun' : Exec lim P (d+1) selectorLowSupportCountBody
      ⟨frame [a.loc 5,a.loc 0],mid.mem⟩ counted countTime := by
    simpa [Expr.val,Function.update_of_ne] using hCountRun
  have hEq := (oracleNativeExec_unique hCountRun' hRef).1
  subst reference
  cases hTail with | seq hSeedCall hGatherCall =>
  cases hSeedCall with | @call _ _ seeded _ _ _ _ _ hSeedArgs hSeedCode hSeedDep hSeedRun =>
  rw [hSeed,Option.some.injEq] at hSeedCode
  cases hSeedCode
  have hSeedTrack := oracleLightSelectorLowScheduleSeed_initialized (r := ready) hSeedRun
  have hSeedMem : seeded.mem = Function.update (Function.update mid.mem (a.loc 6).toNat (a.loc 10))
      (a.loc 7).toNat (a.loc 13) := by
    cases hSeedRun with | seq hA hTail =>
    cases hA with | store ha hv hf =>
    cases hTail with | seq hB hRet =>
    cases hB with | store hb hw hg =>
    cases hRet with | set hRet =>
    simp [frame,Expr.val,Function.update_of_ne,hCountMem]
  have hInitial : seeded.loc 0 = 1 := by
    cases hSeedRun with | seq hA hTail =>
    cases hTail with | seq hB hRet =>
    cases hRet with | set hRet => rfl
  cases hGatherCall with | @call _ _ after _ _ _ _ work' hArgs' hCode' hDep' hRun' =>
  rw [hGather,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack'⟩ := hContinue mid seeded after work' ready hDetails hSeedMem
    hTrack.keeps hLive (by simpa [Expr.val,Function.update_of_ne,hTerms,hInitial] using hRun')
  refine ⟨final,.seq (r' := ready) (.call hArgs (by simp [OracleNativeExpressionReads]) hRecords hDep
    (by simpa [Expr.val] using hTrack)) (.seq
      (.call (σ' := counted) hCountArgs (by simp [OracleNativeExpressionReads]) hCount hCountDep hCountTrack)
    (.seq (.call (σ' := seeded) hSeedArgs (by simp [OracleNativeExpressionReads]) hSeed hSeedDep hSeedTrack)
      (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hGather hDep' ?_)))⟩
  simpa [frame,Expr.val,Function.update_of_ne,hTerms,hInitial] using hTrack'

/-- The serialized entry supplies the actual coordinate fields to the
counted evaluator without any preinitialized scratch requirement. -/
theorem oracleLightSelectorLowSerializedCountedGather_initialized
    {lim : Limits} {P : Program} {d t pCoordinate pMain : ℕ} {a b : State} {r : Set ℤ}
    {coordinate main : Stmt}
    (hCoordinate : P[pCoordinate]? = some coordinate)
    (hMain : P[pMain]? = some main)
    (h : Exec lim P d (selectorLowSerializedCountedGatherBody pCoordinate pMain) a b t)
    (hProduce : ∀ mid work,
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 16]
      Exec lim P (d+1) coordinate ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) coordinate ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (a.loc 2) (5*(a.loc 3+a.loc 4)))
    (hContinue : ∀ (mid after : State) coordTime work ready, r ⊆ ready →
      Exec lim P (d+1) coordinate ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 16],a.mem⟩ mid coordTime →
      OracleWalshInitializedRange ready (a.loc 2) (5*(a.loc 3+a.loc 4)) →
      let args := [a.loc 3+a.loc 4,a.loc 2,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10,
        a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15,a.loc 17]
      Exec lim P (d+1) main ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) main ⟨frame args,mid.mem⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowSerializedCountedGatherBody pCoordinate pMain)
      a b t r final := by
  unfold selectorLowSerializedCountedGatherBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hCoordinate,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hLive⟩ := hProduce mid work (by simpa [Expr.val] using hRun)
  cases hSecond with | @call _ _ after _ _ _ _ work' hArgs' hCode' hDep' hRun' =>
  rw [hMain,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack'⟩ := hContinue mid after work work' ready hTrack.keeps (by simpa [Expr.val] using hRun) hLive (by
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hRun')
  refine ⟨final,.seq (r' := ready) (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads])
    hCoordinate hDep ?_) (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hMain hDep' ?_)⟩
  · simpa [Expr.val] using hTrack
  · simpa [Expr.val,Op.eval,Function.update_of_ne] using hTrack'

private def sparseExtendStep : Stmt :=
  .store (v 2 +' v 7) (M (v 0 +' v 7) +' v 5) ;;
  .store (v 3 +' v 7) (M (v 1 +' v 7) *' v 6)

private theorem sparseExtendLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 7 <' v 4) (sparseExtendStep ;; .set 7 (v 7 +' k 1)))
    (hStart : 0 ≤ a.loc 7)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 4))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 4))
    (hRankDone : OracleWalshInitializedRange r (a.loc 2) (a.loc 7))
    (hWeightDone : OracleWalshInitializedRange r (a.loc 3) (a.loc 7)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 4) ∧
      OracleWalshInitializedRange ready (a.loc 3) (a.loc 4) := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hEnd : start.loc 4 ≤ start.loc 7 := by simp only [Cond.Holds,Expr.val] at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),fun i hi hI => hRankDone i hi (by omega),
      fun i hi hI => hWeightDone i hi (by omega)⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 7 < start.loc 4 := hc
    cases hRound with | seq hWrite hInc =>
    unfold sparseExtendStep at hWrite
    cases hWrite with | seq hR hW =>
    cases hR with | store ha hv hf =>
    cases hW with | store hb hw hg =>
    cases hInc with | set hInc =>
    have hR := OracleNativeInitializedExec.store (P := P) (d := dep) (r := r) ha hv hf
      (by trivial) ⟨⟨⟨trivial,trivial⟩,hRank _ hStart hI⟩,trivial⟩
    have hW := OracleNativeInitializedExec.store (P := P) (d := dep)
      (r := insert (start.loc 2+start.loc 7) r) hb hw hg (by trivial)
      ⟨⟨⟨trivial,trivial⟩,hR.keeps (hWeight _ hStart hI)⟩,trivial⟩
    have hTrack := OracleNativeInitializedExec.seq hR hW
    obtain ⟨ready,hNext,hRout,hWout⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hRank.mono hTrack.keeps)
      (by simpa [Function.update_of_ne] using hWeight.mono hTrack.keeps) (by
        intro i hi hLt
        change i < start.loc 7+1 at hLt
        change start.loc 2+i ∈ insert (start.loc 3+start.loc 7) (insert (start.loc 2+start.loc 7) r)
        by_cases hNow : i = start.loc 7
        · rw [hNow]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact hTrack.keeps (hRankDone i hi (by omega))) (by
        intro i hi hLt
        change i < start.loc 7+1 at hLt
        change start.loc 3+i ∈ insert (start.loc 3+start.loc 7) (insert (start.loc 2+start.loc 7) r)
        by_cases hNow : i = start.loc 7
        · rw [hNow]; exact Set.mem_insert _ _
        · exact hTrack.keeps (hWeightDone i hi (by omega)))
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hNext,hRout,hWout⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The sparse extension writes both shifted columns from initialized source columns. -/
theorem oracleLightSelectorLowSparseExtend_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowSparseExtendBody a b t)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 4))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 4)) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowSparseExtendBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 4) ∧
      OracleWalshInitializedRange ready (a.loc 3) (a.loc 4) := by
  unfold selectorLowSparseExtendBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hR,hW⟩ := sparseExtendLoop_initialized hLoop rfl (by simp [Expr.val])
    hRank hWeight (by intro i hi hI; simp [Expr.val] at hI; omega)
    (by intro i hi hI; simp [Expr.val] at hI; omega)
  exact ⟨ready,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hR,hW⟩

private def sparseLayerArgs : List Expr :=
  [v 0,v 1,v 2 +' v 8 *' v 4,v 3 +' v 8 *' v 4,v 4,M (v 6 +' v 8),M (v 7 +' v 8)]

/-- Apply each support choice to the entire sparse prefix. -/
theorem oracleLightSelectorLowSparseLayer_initialized
    {lim : Limits} {P : Program} {d t pExtend : ℕ} {a b : State} {r : Set ℤ}
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d (selectorLowSparseLayerBody pExtend) a b t)
    (hCount : 0 ≤ a.loc 4)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 4))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 4))
    (hDelta : OracleWalshInitializedRange r (a.loc 6) (a.loc 5))
    (hFactor : OracleWalshInitializedRange r (a.loc 7) (a.loc 5)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseLayerBody pExtend) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 5*a.loc 4) ∧
      OracleWalshInitializedRange ready (a.loc 3) (a.loc 5*a.loc 4) := by
  unfold selectorLowSparseLayerBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  let want : ℤ → Set ℤ := fun i => {x | ∃ j : ℤ, 0 ≤ j ∧ j < a.loc 4 ∧
    (x = a.loc 2+i*a.loc 4+j ∨ x = a.loc 3+i*a.loc 4+j)}
  have hFor' : Exec lim P d (.for 8 (v 5) (.call pExtend sparseLayerArgs 9)) a _ _ := hFor
  obtain ⟨ready,hTrack,hOutput⟩ := oracleTrackedCallFor_initialized (by decide) (by decide) (by decide)
    want hExtend hFor' (ready := r) (by
      intro before after live work hLoc hKeep hLo hHi hRun
      have h0 := hLoc 0 (by decide) (by decide)
      have h1 := hLoc 1 (by decide) (by decide)
      have h2 := hLoc 2 (by decide) (by decide)
      have h3 := hLoc 3 (by decide) (by decide)
      have h4 := hLoc 4 (by decide) (by decide)
      have h6 := hLoc 6 (by decide) (by decide)
      have h7 := hLoc 7 (by decide) (by decide)
      obtain ⟨final,hTracked,hR,hW⟩ := oracleLightSelectorLowSparseExtend_initialized hRun
        (by simpa [sparseLayerArgs,frame,Expr.val,h0,h4] using hRank.mono hKeep)
        (by simpa [sparseLayerArgs,frame,Expr.val,h1,h4] using hWeight.mono hKeep)
      refine ⟨?_,final,hTracked,?_⟩
      · have hD := hKeep (hDelta (before.loc 8) hLo hHi)
        have hF := hKeep (hFactor (before.loc 8) hLo hHi)
        simp [sparseLayerArgs,OracleNativeExpressionReads,Expr.val,Op.eval,h6,h7,hD,hF]
      · rintro x ⟨j,hj,hJ,hr|hw⟩
        · rw [hr]
          simpa [sparseLayerArgs,frame,Expr.val,Op.eval,h2,h4] using
            hR j hj (by simpa [sparseLayerArgs,frame,Expr.val,h4] using hJ)
        · rw [hw]
          simpa [sparseLayerArgs,frame,Expr.val,Op.eval,h3,h4] using
            hW j hj (by simpa [sparseLayerArgs,frame,Expr.val,h4] using hJ))
  refine ⟨ready,.seq hTrack (.set hRet trivial),?_⟩
  by_cases hp : 0 < a.loc 4
  · exact ⟨oracleLightDenseSpan_of_rows hp (fun i hi hI j hj hJ => hOutput i hi hI ⟨j,hj,hJ,Or.inl rfl⟩),
      oracleLightDenseSpan_of_rows hp (fun i hi hI j hj hJ => hOutput i hi hI ⟨j,hj,hJ,Or.inr rfl⟩)⟩
  · have hZero : a.loc 4 = 0 := by omega
    constructor <;> intro i hi hI <;> simp only [hZero,mul_zero] at hI <;> omega

private def sparseDescriptor : Expr := v 5 +' k 3 *' v 9
private def sparseScheduleArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 6,v 10,M (sparseDescriptor +' k 1),M (sparseDescriptor +' k 2)]
def oracleLightSparseScheduleStep (pLayer : ℕ) : Stmt :=
  .set 10 (M sparseDescriptor) ;;
  .call pLayer sparseScheduleArgs 13 ;;
  .set 11 (v 0) ;; .set 12 (v 1) ;; .set 0 (v 2) ;; .set 1 (v 3) ;;
  .set 2 (v 11) ;; .set 3 (v 12) ;; .set 6 (v 6 *' v 10)

private theorem sparseScheduleLoop_initialized
    {lim : Limits} {P : Program} {d t pLayer pExtend : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (inv : State → Prop)
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d code a b t)
    (hCode : code = selectorLowSparseScheduleBody pLayer)
    (hStart : 0 ≤ a.loc 9) (hCount : 0 ≤ a.loc 6)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 6))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 6))
    (hDesc : OracleWalshInitializedRange r (a.loc 5) (3*a.loc 4))
    (hInv : inv a)
    (hRecord : ∀ s, inv s → ∀ i : ℤ, 0 ≤ i → i < s.loc 4 →
      let ptr := s.loc 5+3*i
      let choices := s.mem ptr.toNat
      0 ≤ choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+1).toNat) choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+2).toNat) choices)
    (hStep : ∀ start next work, inv start → start.loc 9 < start.loc 4 →
      Exec lim P d (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next work → inv next) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) (b.loc 6) ∧
      OracleWalshInitializedRange ready (b.loc 1) (b.loc 6) ∧ inv b ∧ b.loc 4 ≤ b.loc 9 := by
  suffices aux : ∀ t d code start finish known,
      (∀ start next work, inv start → start.loc 9 < start.loc 4 →
        Exec lim P d (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next work → inv next) →
      Exec lim P d code start finish t → code = selectorLowSparseScheduleBody pLayer →
      r ⊆ known → 0 ≤ start.loc 9 → 0 ≤ start.loc 6 →
      OracleWalshInitializedRange known (start.loc 0) (start.loc 6) →
      OracleWalshInitializedRange known (start.loc 1) (start.loc 6) →
      OracleWalshInitializedRange known (start.loc 5) (3*start.loc 4) → inv start →
      ∃ ready, OracleNativeInitializedExec lim P d code start finish t known ready ∧
        OracleWalshInitializedRange ready (finish.loc 0) (finish.loc 6) ∧
        OracleWalshInitializedRange ready (finish.loc 1) (finish.loc 6) ∧ inv finish ∧ finish.loc 4 ≤ finish.loc 9 by
    exact aux t d code a b r hStep h hCode Set.Subset.rfl hStart hCount hRank hWeight hDesc hInv
  clear h hCode hStart hCount hRank hWeight hDesc hInv hStep
  intro time depth body beginState endState known hMaintain hRun hCode hKeep hStart hCount hRank hWeight hDesc hInv
  unfold selectorLowSparseScheduleBody at hCode
  induction hRun generalizing known with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨known,.whileFalse hs hc (by trivial),hRank,hWeight,hInv,le_of_not_gt hc⟩
  | @whileTrue dep start next _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 9 < start.loc 4 := hc
    have hRound' : Exec lim P dep (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next _ := hRound
    have hNextInv := hMaintain _ _ _ hInv hI hRound'
    obtain ⟨hChoices,hDelta,hFactor⟩ := hRecord start hInv _ hStart hI
    have hD (j : ℤ) (hj : 0 ≤ j) (hJ : j < 3) : start.loc 5+3*start.loc 9+j ∈ known := by
      simpa only [add_assoc] using hDesc (3*start.loc 9+j) (by omega) (by omega)
    cases hRound' with | seq hWork hInc =>
    unfold oracleLightSparseScheduleStep at hWork
    cases hWork with | seq hLoad hTail =>
    cases hLoad with | set hLoad =>
    cases hTail with | seq hCall hTail =>
    cases hCall with | @call _ _ mid _ _ _ _ _ hArgs hBody hDep hLayerRun =>
    rw [hLayer,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨ready,hTrack,hR,hW⟩ := oracleLightSelectorLowSparseLayer_initialized hExtend hLayerRun
      (by simpa [sparseScheduleArgs,frame,Expr.val] using hCount)
      (by simpa [sparseScheduleArgs,frame,Expr.val] using hRank)
      (by simpa [sparseScheduleArgs,frame,Expr.val] using hWeight)
      (by simpa [sparseScheduleArgs,sparseDescriptor,frame,Expr.val,Op.eval] using hDelta.mono hKeep)
      (by simpa [sparseScheduleArgs,sparseDescriptor,frame,Expr.val,Op.eval] using hFactor.mono hKeep)
    have hCallTrack := OracleNativeInitializedExec.call (σ' := mid) (x := 13) hArgs (by
      have h1 := hD 1 (by decide) (by decide)
      have h2 := hD 2 (by decide) (by decide)
      simp [sparseScheduleArgs,sparseDescriptor,OracleNativeExpressionReads,Expr.val,Op.eval,h1,h2])
      hLayer hDep hTrack
    cases hTail with | seq hSaveR hTail =>
    cases hSaveR with | set hSaveR =>
    cases hTail with | seq hSaveW hTail =>
    cases hSaveW with | set hSaveW =>
    cases hTail with | seq hSwapR hTail =>
    cases hSwapR with | set hSwapR =>
    cases hTail with | seq hSwapW hTail =>
    cases hSwapW with | set hSwapW =>
    cases hTail with | seq hPutR hTail =>
    cases hPutR with | set hPutR =>
    cases hTail with | seq hPutW hUpdate =>
    cases hPutW with | set hPutW =>
    cases hUpdate with | set hUpdate =>
    cases hInc with | set hInc =>
    obtain ⟨final,hRest,hRout,hWout,hEndInv,hEnd⟩ := ih ready hMaintain rfl (hKeep.trans hTrack.keeps)
      (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Expr.val,Op.eval,sparseDescriptor] using mul_nonneg hCount hChoices)
      (by simpa [sparseScheduleArgs,sparseDescriptor,Expr.val,Op.eval,frame,mul_comm] using hR)
      (by simpa [sparseScheduleArgs,sparseDescriptor,Expr.val,Op.eval,frame,mul_comm] using hW)
      (by simpa [Function.update_of_ne] using hDesc.mono hTrack.keeps) hNextInv
    have hLoadRead : OracleNativeExpressionReads start known (M sparseDescriptor) :=
      ⟨by trivial,by simpa [sparseDescriptor,Expr.val,Op.eval] using hD 0 (by decide) (by decide)⟩
    refine ⟨final,.whileTrue hs hc (by trivial) ?_ hRest,hRout,hWout,hEndInv,hEnd⟩
    refine .seq ?_ (.set hInc (by trivial))
    refine .seq (.set hLoad hLoadRead) (.seq hCallTrack ?_)
    exact .seq (.set hSaveR trivial) (.seq (.set hSaveW trivial)
      (.seq (.set hSwapR trivial) (.seq (.set hSwapW trivial) (.seq (.set hPutR trivial)
        (.seq (.set hPutW trivial) (.set hUpdate (by trivial)))))))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track each executable ping-pong expansion layer. The caller can
carry the separate semantic invariant that fixes the returned column layout. -/
theorem oracleLightSelectorLowSparseSchedule_initialized
    {lim : Limits} {P : Program} {d t pLayer pExtend : ℕ} {a b : State} {r : Set ℤ}
    (inv : State → Prop)
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d (selectorLowSparseScheduleBody pLayer) a b t)
    (hStart : 0 ≤ a.loc 9) (hCount : 0 ≤ a.loc 6)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 6))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 6))
    (hDesc : OracleWalshInitializedRange r (a.loc 5) (3*a.loc 4))
    (hInv : inv a)
    (hRecord : ∀ s, inv s → ∀ i : ℤ, 0 ≤ i → i < s.loc 4 →
      let ptr := s.loc 5+3*i
      let choices := s.mem ptr.toNat
      0 ≤ choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+1).toNat) choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+2).toNat) choices)
    (hStep : ∀ start next work, inv start → start.loc 9 < start.loc 4 →
      Exec lim P d (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next work → inv next) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseScheduleBody pLayer) a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) (b.loc 6) ∧
      OracleWalshInitializedRange ready (b.loc 1) (b.loc 6) ∧ inv b ∧ b.loc 4 ≤ b.loc 9 :=
  sparseScheduleLoop_initialized inv hLayer hExtend h rfl hStart hCount hRank hWeight hDesc hInv hRecord hStep

/-- The actual compact-ready caller transfers the routed arena and both
initialized packed operands to the scheduled matrix evaluator. -/
theorem oracleLightSelectorLowGroupedTileCompactReady_initialized
    {lim : Limits} {P : Program} {d t pBucket pArena pOperands : ℕ} {a b : State} {r : Set ℤ}
    {bucket arena operands : Stmt} {leftBase leftLen rightBase rightLen : ℤ}
    (hBucket : P[pBucket]? = some bucket) (hArena : P[pArena]? = some arena)
    (hOperands : P[pOperands]? = some operands)
    (h : Exec lim P d (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands) a b t)
    (hRoute : ∀ mid work,
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3]
      Exec lim P (d+1) bucket ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) bucket ⟨frame args,a.mem⟩ mid work r ready)
    (hBuildArena : ∀ (mid after : State) work ready, r ⊆ ready →
      let args := [a.loc 4,a.loc 5,a.loc 6,a.loc 3]
      Exec lim P (d+1) arena ⟨frame args,mid.mem⟩ after work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) arena ⟨frame args,mid.mem⟩ after work ready live)
    (hPrepare : ∀ (mid after : State) work live, r ⊆ live →
      let args := [a.loc 7,a.loc 8]
      Exec lim P (d+1) operands ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) operands ⟨frame args,mid.mem⟩ after work live final ∧
        OracleWalshInitializedRange final leftBase leftLen ∧ OracleWalshInitializedRange final rightBase rightLen) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands)
      a b t r final ∧ OracleWalshInitializedRange final leftBase leftLen ∧
      OracleWalshInitializedRange final rightBase rightLen := by
  unfold selectorLowGroupedTileCompactReadyBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | @call _ _ routed _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hBucket,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack⟩ := hRoute routed work (by simpa [Expr.val] using hRun)
  cases hTail with | seq hSecond hThird =>
  cases hSecond with | @call _ _ built _ _ _ _ work' hArgs' hCode' hDep' hRun' =>
  rw [hArena,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨live,hArenaTrack⟩ := hBuildArena routed built work' ready hTrack.keeps (by
    simpa [Expr.val,Function.update_of_ne] using hRun')
  cases hThird with | @call _ _ after _ _ _ _ work'' hArgs'' hCode'' hDep'' hRun'' =>
  rw [hOperands,Option.some.injEq] at hCode''
  cases hCode''
  obtain ⟨final,hPrepareTrack,hLeft,hRight⟩ := hPrepare built after work'' live
    (hTrack.keeps.trans hArenaTrack.keeps) (by simpa [Expr.val,Function.update_of_ne] using hRun'')
  refine ⟨final,.seq (r' := ready) (.call (σ' := routed) hArgs (by simp [OracleNativeExpressionReads])
    hBucket hDep ?_) (.seq (r' := live) (.call (σ' := built) hArgs' (by simp [OracleNativeExpressionReads])
      hArena hDep' ?_) (.call (σ' := after) hArgs'' (by simp [OracleNativeExpressionReads])
        hOperands hDep'' ?_)),hLeft,hRight⟩
  · simpa [Expr.val] using hTrack
  · simpa [Expr.val,Function.update_of_ne] using hArenaTrack
  · simpa [Expr.val,Function.update_of_ne] using hPrepareTrack

/-- The existing arena writer emits all five fields of a coordinate row. -/
theorem oracleLightSelectorLowCoordinateFields_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowCoordinateFieldsBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowCoordinateFieldsBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) 5 := by
  obtain ⟨ready,hTrack,hLive⟩ := oracleLightArenaEmit_initialized (r := r) h (by decide)
  exact ⟨ready,hTrack,(by simpa only [oracleLightDenseSpan,OracleWalshInitializedRange,add_zero] using (show oracleLightDenseSpan ready (a.loc 0+0) 5 from hLive))⟩

private def coordinateAxisArgs (opposite : Bool) : List Expr :=
  [v 1 +' k 5 *' v 2,k (if opposite then 1 else 0),
    M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3),v 3]

private def coordinateAxisLoop (pRow : ℕ) (opposite : Bool) : Stmt :=
  .while (k 0 <' v 2)
    (.set 2 (v 2 -' k 1) ;;
     .set 4 (v 0 +' k 4 *' v 2) ;;
     .call pRow (coordinateAxisArgs opposite) 5 ;;
     .set 3 (k (selectorLowCoordinateRadix opposite) *' v 3))

private theorem coordinateAxisLoop_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (opposite : Bool) (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (h : Exec lim P d code a b t) (hCode : code = coordinateAxisLoop pRow opposite)
    (hCount : 0 ≤ a.loc 2)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (5*a.loc 2) := by
  unfold coordinateAxisLoop at hCode
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hZ : start.loc 2 = 0 := by change ¬ 0 < start.loc 2 at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),by intro i hi hI; rw [hZ,mul_zero] at hI; omega⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hPos : 0 < start.loc 2 := hc
    cases hRound with | seq hDec hTail =>
    cases hDec with | set hDec =>
    cases hTail with | seq hAddr hTail =>
    cases hAddr with | set hAddr =>
    cases hTail with | seq hCall hInc =>
    cases hCall with | @call _ _ next _ _ _ _ _ hArgs hCode hDepth hRun =>
    rw [hRow,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨live,hTrack,hFields⟩ := oracleLightSelectorLowCoordinateFields_initialized (r := r) hRun
    have hCallTrack := OracleNativeInitializedExec.call (σ' := next) (x := 5) hArgs (by
      have hf (q : ℤ) (hq : 0 ≤ q) (hQ : q < 4) :
          start.loc 0+4*(start.loc 2-1)+q ∈ r := by
        simpa only [add_assoc] using hSrc (4*(start.loc 2-1)+q) (by omega) (by omega)
      have hf0 := hf 0 (by decide) (by decide)
      simp only [add_zero] at hf0
      have hf1 := hf 1 (by decide) (by decide)
      have hf2 := hf 2 (by decide) (by decide)
      have hf3 := hf 3 (by decide) (by decide)
      simp [coordinateAxisArgs,OracleNativeExpressionReads,Expr.val,Op.eval,hf0,hf1,hf2,hf3])
      hRow hDepth hTrack
    cases hInc with | set hInc =>
    obtain ⟨ready,hTail,hSpan⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega) (by
      intro i hi hI
      change i < 4*(start.loc 2-1) at hI
      exact hTrack.keeps (hSrc i hi (by omega)))
    refine ⟨ready,.whileTrue hs hc (by trivial) (.seq (.set hDec (by trivial))
      (.seq (.set hAddr (by trivial)) (.seq hCallTrack (.set hInc (by trivial))))) hTail,?_⟩
    intro i hi hI
    by_cases hLow : i < 5*(start.loc 2-1)
    · exact hSpan i hi hLow
    · have hCell := hFields (i-5*(start.loc 2-1)) (by omega) (by omega)
      apply hTail.keeps
      simpa [coordinateAxisArgs,frame,Expr.val,Op.eval,
        show start.loc 1+5*(start.loc 2-1)+(i-5*(start.loc 2-1)) = start.loc 1+i by omega] using hCell
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The executable coordinate axis turns each initialized four-word
flag row into a contiguous initialized five-word support row. -/
theorem oracleLightSelectorLowCoordinateAxis_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ}
    (opposite : Bool) (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (h : Exec lim P d (selectorLowCoordinateAxisBody pRow opposite) a b t)
    (hCount : 0 ≤ a.loc 2)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCoordinateAxisBody pRow opposite) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (5*a.loc 2) := by
  unfold selectorLowCoordinateAxisBody at h ⊢
  cases h with | seq hLoop hRet =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hSpan⟩ := coordinateAxisLoop_initialized opposite hRow hLoop rfl hCount hSrc
  exact ⟨ready,.seq hTrack (.set hRet trivial),hSpan⟩

/-- A flags row is written without heap reads. -/
theorem oracleLightSelectorLowCoordinateFlagsLocal_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowCoordinateFlagsLocalBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowCoordinateFlagsLocalBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) 4 := by
  obtain ⟨ready,hTrack,hLive⟩ := oracleLightArenaEmit_initialized (r := r) h (by decide)
  exact ⟨ready,hTrack,(by simpa only [oracleLightDenseSpan,OracleWalshInitializedRange,add_zero] using (show oracleLightDenseSpan ready (a.loc 0+0) 4 from hLive))⟩

private def coordinateFlagsArgs : List Expr :=
  [v 1 +' k 4 *' v 3,M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3)]

private def coordinateFlagsStep (pLocal : ℕ) : Stmt :=
  .set 4 (v 0 +' k 4 *' v 3) ;; .call pLocal coordinateFlagsArgs 5

private theorem coordinateFlagsLoop_initialized
    {lim : Limits} {P : Program} {d t pLocal : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 3 <' v 2) (coordinateFlagsStep pLocal ;; .set 3 (v 3 +' k 1)))
    (hStart : 0 ≤ a.loc 3)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2))
    (hPrefix : OracleWalshInitializedRange r (a.loc 1) (4*a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (4*a.loc 2) := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hEnd : start.loc 2 ≤ start.loc 3 := by simp only [Cond.Holds,Expr.val] at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),fun i hi hI => hPrefix i hi (by omega)⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 3 < start.loc 2 := hc
    cases hRound with | seq hStep hInc =>
    unfold coordinateFlagsStep at hStep
    cases hStep with | seq hAddr hCall =>
    cases hAddr with | set hAddr =>
    cases hCall with | @call _ _ out _ _ _ _ _ hArgs hCode hDepth hRun =>
    rw [hLocal,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨live,hTrack,hFlags⟩ := oracleLightSelectorLowCoordinateFlagsLocal_initialized (r := r) hRun
    have hCallTrack := OracleNativeInitializedExec.call (σ' := out) (x := 5) hArgs (by
      have hf (q : ℤ) (hq : 0 ≤ q) (hQ : q < 4) : start.loc 0+4*start.loc 3+q ∈ r := by
        simpa only [add_assoc] using hSrc (4*start.loc 3+q) (by omega) (by omega)
      have h0 := hf 0 (by decide) (by decide)
      simp only [add_zero] at h0
      have h1 := hf 1 (by decide) (by decide)
      have h2 := hf 2 (by decide) (by decide)
      have h3 := hf 3 (by decide) (by decide)
      simp [coordinateFlagsArgs,OracleNativeExpressionReads,Expr.val,Op.eval,h0,h1,h2,h3]) hLocal hDepth hTrack
    cases hInc with | set hInc =>
    obtain ⟨ready,hTail,hSpan⟩ := ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hSrc.mono hTrack.keeps) (by
        intro i hi hJ
        change i < 4*(start.loc 3+1) at hJ
        change start.loc 1+i ∈ live
        by_cases hOld : i < 4*start.loc 3
        · exact hTrack.keeps (hPrefix i hi hOld)
        · have hCell := hFlags (i-4*start.loc 3) (by omega) (by omega)
          simpa [coordinateFlagsArgs,frame,Expr.val,Op.eval,
            show start.loc 1+4*start.loc 3+(i-4*start.loc 3) = start.loc 1+i by omega] using hCell)
    exact ⟨ready,.whileTrue hs hc (by trivial)
      (.seq (.seq (.set hAddr (by trivial)) hCallTrack) (.set hInc (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The native flags pass initializes the full serialized output. -/
theorem oracleLightSelectorLowCoordinateFlags_initialized
    {lim : Limits} {P : Program} {d t pLocal : ℕ} {a b : State} {r : Set ℤ}
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (h : Exec lim P d (selectorLowCoordinateFlagsBody pLocal) a b t)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCoordinateFlagsBody pLocal) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (4*a.loc 2) := by
  unfold selectorLowCoordinateFlagsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hSpan⟩ := coordinateFlagsLoop_initialized hLocal hLoop rfl (by simp [Expr.val])
    hSrc (by intro i hi hI; simp [Expr.val] at hI; omega)
  exact ⟨ready,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hSpan⟩

/-- The two coordinate axes produce the joint five-word field table. -/
theorem oracleLightSelectorLowCoordinateScaledSchedule_initialized
    {lim : Limits} {P : Program} {d t pOpposite pNormal pRow : ℕ} {a b : State} {r : Set ℤ}
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (h : Exec lim P d (selectorLowCoordinateScaledScheduleBody pOpposite pNormal) a b t)
    (hNorm : 0 ≤ a.loc 2) (hOpp : 0 ≤ a.loc 3)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*(a.loc 2+a.loc 3))) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCoordinateScaledScheduleBody pOpposite pNormal)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 1) (5*(a.loc 2+a.loc 3)) := by
  unfold selectorLowCoordinateScaledScheduleBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ _ hArgs hCode hDep hRun =>
  rw [hOpposite,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTracked,hOSpan⟩ := oracleLightSelectorLowCoordinateAxis_initialized true hRow hRun
    (by simpa [frame,Expr.val] using hOpp) (by
      intro j hj hJ
      have hh : j < 4*a.loc 3 := by simpa [frame,Expr.val] using hJ
      simpa [frame,Expr.val,Op.eval,add_assoc] using hSrc (4*a.loc 2+j) (by omega) (by omega))
  cases hSecond with | @call _ _ after _ _ _ _ _ hArgs' hCode' hDep' hRun' =>
  rw [hNormal,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨ready,hTrack',hNSpan⟩ := oracleLightSelectorLowCoordinateAxis_initialized false hRow hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hNorm) (by
      intro j hj hJ
      have hh : j < 4*a.loc 2 := by simpa [frame,Expr.val,Function.update_of_ne] using hJ
      simpa [frame,Expr.val,Function.update_of_ne] using hTracked.keeps (hSrc j hj (by omega)))
  refine ⟨ready,.seq (r' := live)
    (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hOpposite hDep hTracked)
    (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hNormal hDep' hTrack'),?_⟩
  intro i hi hI
  by_cases hLow : i < 5*a.loc 2
  · simpa [frame,Expr.val,Function.update_of_ne] using hNSpan i hi (by
      simpa [frame,Expr.val,Function.update_of_ne] using hLow)
  · have hh : i-5*a.loc 2 < 5*a.loc 3 := by omega
    have hCell := hOSpan (i-5*a.loc 2) (by omega) (by simpa [frame,Expr.val] using hh)
    simpa [frame,Expr.val,Op.eval,show a.loc 1+5*a.loc 2+(i-5*a.loc 2) = a.loc 1+i by omega]
      using hTrack'.keeps hCell

/-- Convert the actual serialized anchor words to initialized support fields. -/
theorem oracleLightSelectorLowCoordinateFlagsSchedule_initialized
    {lim : Limits} {P : Program}
    {d t pFlags pSchedule pLocal pOpposite pNormal pRow : ℕ} {a b : State} {r : Set ℤ}
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hSchedule : P[pSchedule]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (h : Exec lim P d (selectorLowCoordinateFlagsScheduleBody pFlags pSchedule) a b t)
    (hk : 0 ≤ a.loc 3)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (4*(2*a.loc 3))) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCoordinateFlagsScheduleBody pFlags pSchedule)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 2) (5*(a.loc 3+a.loc 3)) := by
  unfold selectorLowCoordinateFlagsScheduleBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ _ hArgs hCode hDep hRun =>
  rw [hFlags,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hFlagsLive⟩ := oracleLightSelectorLowCoordinateFlags_initialized hLocal hRun
    (by simpa [frame,Expr.val,Op.eval] using hSrc)
  cases hSecond with | @call _ _ after _ _ _ _ _ hArgs' hCode' hDep' hRun' =>
  rw [hSchedule,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨ready,hTrack',hFields⟩ := oracleLightSelectorLowCoordinateScaledSchedule_initialized
    hOpposite hNormal hRow hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hk)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hk)
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,two_mul] using hFlagsLive)
  exact ⟨ready,.seq (r' := live) (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads])
    hFlags hDep hTrack) (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads])
      hSchedule hDep' hTrack'),by simpa [frame,Expr.val,Function.update_of_ne] using hFields⟩

private def localSupportStep : Stmt :=
  .set 7 (M (v 0 +' v 5)) ;;
  .ite (v 7 =' k 0) .skip
    (.store (v 2 +' v 6) (v 5 *' v 4) ;;
     .store (v 3 +' v 6) (v 7) ;;
     .set 6 (v 6 +' k 1))

private theorem localSupportStep_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d localSupportStep a b t)
    (hRead : a.loc 0+a.loc 5 ∈ r)
    (hR : OracleWalshInitializedRange r (a.loc 2) (a.loc 6))
    (hW : OracleWalshInitializedRange r (a.loc 3) (a.loc 6)) :
    ∃ ready, OracleNativeInitializedExec lim P d localSupportStep a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (b.loc 6) ∧
      OracleWalshInitializedRange ready (a.loc 3) (b.loc 6) := by
  unfold localSupportStep at h ⊢
  cases h with | seq hLoad hTail =>
  cases hLoad with | set hLoad =>
  have hTrack := OracleNativeInitializedExec.set (P := P) (d := d) (x := 7) (r := r)
    hLoad ⟨⟨trivial,trivial⟩,hRead⟩
  cases hTail with
  | iteTrue hs hc hSkip =>
    cases hSkip
    exact ⟨r,.seq hTrack (.iteTrue hs hc (by trivial) .skip),hR,hW⟩
  | iteFalse hs hc hStore =>
    cases hStore with | seq hRank hTail =>
    cases hRank with | store ha hv hf =>
    cases hTail with | seq hWeight hInc =>
    cases hWeight with | store hb hw hg =>
    cases hInc with | set hInc =>
    refine ⟨insert (a.loc 3+a.loc 6) (insert (a.loc 2+a.loc 6) r),
      .seq hTrack (.iteFalse hs hc (by trivial)
        (.seq (.store ha hv hf (by trivial) (by trivial))
          (.seq (.store hb hw hg (by trivial) trivial) (.set hInc (by trivial))))),?_,?_⟩
    · intro i hi hI
      change i < a.loc 6+1 at hI
      by_cases hNow : i = a.loc 6
      · rw [hNow]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hR i hi (by omega)))
    · intro i hi hI
      change i < a.loc 6+1 at hI
      by_cases hNow : i = a.loc 6
      · rw [hNow]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hW i hi (by omega)))

private theorem localSupportLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 5 <' v 1) (localSupportStep ;; .set 5 (v 5 +' k 1)))
    (hStart : 0 ≤ a.loc 5)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hR : OracleWalshInitializedRange r (a.loc 2) (a.loc 6))
    (hW : OracleWalshInitializedRange r (a.loc 3) (a.loc 6)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (b.loc 6) ∧
      OracleWalshInitializedRange ready (a.loc 3) (b.loc 6) := by
  induction h generalizing r with
  | whileFalse hs hc =>
    cases hCode
    exact ⟨r,.whileFalse hs hc (by trivial),hR,hW⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 5 < start.loc 1 := hc
    cases hRound with | seq hStep hInc =>
    have hLoc (j : ℕ) (h6 : j ≠ 6) (h7 : j ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := j) (by simp [localSupportStep,Stmt.assigns,h6,h7])
    obtain ⟨live,hTrack,hRank,hWeight⟩ := localSupportStep_initialized hStep (hSrc _ hStart hI) hR hW
    cases hInc with | set hInc =>
    obtain ⟨ready,hTail,hRout,hWout⟩ := ih rfl
      (by simp [Expr.val,Op.eval,hLoc 5 (by decide) (by decide)]; omega)
      (by simpa [Function.update_of_ne,hLoc 0 (by decide) (by decide),hLoc 1 (by decide) (by decide)]
        using hSrc.mono hTrack.keeps)
      (by simpa [Function.update_of_ne,hLoc 2 (by decide) (by decide)] using hRank)
      (by simpa [Function.update_of_ne,hLoc 3 (by decide) (by decide)] using hWeight)
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hTail,
      by simpa [Function.update_of_ne,hLoc 2 (by decide) (by decide)] using hRout,
      by simpa [Function.update_of_ne,hLoc 3 (by decide) (by decide)] using hWout⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The hardware-independent compact pass initializes precisely the live
rank and weight prefixes described by its actual returned count. -/
theorem oracleLightSelectorLowLocalSupport_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowLocalSupportBody a b t)
    (hZero : a.loc 6 = 0)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (a.loc 1)) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowLocalSupportBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (b.loc 0) ∧
      OracleWalshInitializedRange ready (a.loc 3) (b.loc 0) := by
  unfold selectorLowLocalSupportBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hR,hW⟩ := localSupportLoop_initialized hLoop rfl (by simp [Expr.val])
    hSrc (by intro i hi hI; change i < a.loc 6 at hI; omega)
    (by intro i hi hI; change i < a.loc 6 at hI; omega)
  exact ⟨ready,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hR,hW⟩

/-- A local basis row uses arithmetic on the supplied words and writes
its complete dense row into scratch. -/
theorem oracleLightSelectorLowLocalRow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (kind : SelectorLowLocalRow) (h : Exec lim P d (selectorLowLocalRowBody kind) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowLocalRowBody kind) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) (selectorLowLocalRowWords kind false false).length := by
  cases kind <;>
    (obtain ⟨ready,hTrack,hLive⟩ := oracleLightArenaEmit_initialized (r := r) h (by decide)
     refine ⟨ready,hTrack,?_⟩
     intro i hi hI
     have hCell := hLive i hi (by exact hI)
     simpa only [Nat.cast_zero,add_zero] using hCell)

/-- Write the dense local basis, then compact the actual nonzero support. -/
theorem oracleLightSelectorLowLocalSupportBuild_initialized
    {lim : Limits} {P : Program} {d t pRow pCompact : ℕ} {a b : State} {r : Set ℤ}
    (kind : SelectorLowLocalRow)
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (h : Exec lim P d (selectorLowLocalSupportBuildBody pRow pCompact) a b t)
    (hLen : a.loc 6 = ((selectorLowLocalRowWords kind false false).length : ℤ)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowLocalSupportBuildBody pRow pCompact)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 3) (b.loc 0) ∧
      OracleWalshInitializedRange ready (a.loc 4) (b.loc 0) := by
  unfold selectorLowLocalSupportBuildBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ _ hArgs hCode hDepth hRun =>
  rw [hRow,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hRowLive⟩ := oracleLightSelectorLowLocalRow_initialized (r := r) kind hRun
  cases hSecond with | @call _ _ after _ _ _ _ _ hArgs' hCode' hDepth' hRun' =>
  rw [hCompact,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨ready,hTrack',hRanks,hWeights⟩ := oracleLightSelectorLowLocalSupport_initialized hRun'
    (by simp [frame]) (by simpa [frame,Expr.val,Function.update_of_ne,hLen] using hRowLive)
  exact ⟨ready,.seq (r' := live) (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hRow hDepth hTrack)
    (.call (σ' := after) hArgs' (by simp [OracleNativeExpressionReads]) hCompact hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hRanks,
    by simpa [frame,Expr.val,Function.update_of_ne] using hWeights⟩

/-- A local support record publishes the count and the pointers to both
initialized columns. -/
theorem oracleLightSelectorLowLocalSupportRecord_initialized
    {lim : Limits} {P : Program} {d t pBuild : ℕ} {a b : State} {r : Set ℤ} {build : Stmt}
    (hBuild : P[pBuild]? = some build)
    (h : Exec lim P d (selectorLowLocalSupportRecordBody pBuild) a b t)
    (hProduce : ∀ mid work,
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6]
      Exec lim P (d+1) build ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) build ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (a.loc 3) (mid.loc 0) ∧
        OracleWalshInitializedRange ready (a.loc 4) (mid.loc 0)) :
    ∃ ready count, OracleNativeInitializedExec lim P d (selectorLowLocalSupportRecordBody pBuild) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 7) 3 ∧
      OracleWalshInitializedRange ready (a.loc 3) count ∧
      OracleWalshInitializedRange ready (a.loc 4) count ∧ b.mem (a.loc 7).toNat = count := by
  unfold selectorLowLocalSupportRecordBody at h ⊢
  cases h with | seq hCall hTail =>
  cases hCall with | @call _ _ mid _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hBuild,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hRanks,hWeights⟩ := hProduce mid work (by simpa [Expr.val] using hRun)
  cases hTail with | seq hCount hTail =>
  cases hCount with | store ha hv hf =>
  cases hTail with | seq hRank hTail =>
  cases hRank with | store hb hw hg =>
  cases hTail with | seq hWeight hRet =>
  cases hWeight with | store hc hx hh =>
  cases hRet with | set hRet =>
  let ready := insert (a.loc 7+2) (insert (a.loc 7+1) (insert (a.loc 7) live))
  have hKeep : live ⊆ ready := fun _ h =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
  refine ⟨ready,mid.loc 0,.seq (r' := live) (.call (σ' := mid) hArgs
    (by simp [OracleNativeExpressionReads]) hBuild hDepth (by simpa [Expr.val] using hTrack))
    (.seq (.store ha hv hf trivial trivial) (.seq (.store hb hw hg (by trivial) trivial)
      (.seq (.store hc hx hh (by trivial) trivial) (.set hRet trivial)))),?_,
    hRanks.mono hKeep,hWeights.mono hKeep,?_⟩
  · intro i hi hI
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hCases with rfl|rfl|rfl
    · simpa only [add_zero] using Set.mem_insert_of_mem (a.loc 7+2) (Set.mem_insert_of_mem (a.loc 7+1)
        (Set.mem_insert (a.loc 7) live))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  · have hNonneg : 0 ≤ a.loc 7 := hf.1
    have hOne : (a.loc 7).toNat ≠ (a.loc 7+1).toNat := by omega
    have hTwo : (a.loc 7).toNat ≠ (a.loc 7+2).toNat := by omega
    simp [Expr.val,Op.eval,Function.update_of_ne hOne,Function.update_of_ne hTwo]

private def supportRecordArgs : List Expr := (List.range 8).map fun i => v (i+1)

private theorem supportRecordCall_initialized
    {lim : Limits} {P : Program} {d t procedure : ℕ} {a b : State} {r : Set ℤ}
    (post : Set ℤ → Prop)
    (h : Exec lim P d (.call procedure supportRecordArgs 0) a b t)
    (hRecord : ∀ callee after work, P[procedure]? = some callee →
      let args := (List.range 8).map fun i => a.loc (i+1)
      Exec lim P (d+1) callee ⟨frame args,a.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) callee ⟨frame args,a.mem⟩ after work r ready ∧ post ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (.call procedure supportRecordArgs 0) a b t r ready ∧ post ready := by
  cases h with | @call _ _ after _ _ _ callee work hArgs hCode hDepth hRun =>
  obtain ⟨ready,hTrack,hPost⟩ := hRecord callee after work hCode (by
    simpa only [supportRecordArgs,List.map_map,Function.comp_def,Expr.val] using hRun)
  refine ⟨ready,.call (σ' := after) hArgs ?_ hCode hDepth ?_,hPost⟩
  · intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    trivial
  · simpa only [supportRecordArgs,List.map_map,Function.comp_def,Expr.val] using hTrack

/-- Dispatch the actual row kind while retaining the selected producer's
initialized support and descriptor contract. -/
theorem oracleLightSelectorLowSupportDispatch_initialized
    {lim : Limits} {P : Program} {d t pIN pIO pON pOO : ℕ} {a b : State} {r : Set ℤ}
    (post : Set ℤ → Prop)
    (h : Exec lim P d (selectorLowSupportDispatchBody pIN pIO pON pOO) a b t)
    (hRecord : ∀ callee after work,
      P[if a.loc 0 = 0 then pIN else if a.loc 0 = 1 then pIO else if a.loc 0 = 2 then pON else pOO]? =
        some callee →
      let args := (List.range 8).map fun i => a.loc (i+1)
      Exec lim P (d+1) callee ⟨frame args,a.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) callee ⟨frame args,a.mem⟩ after work r ready ∧ post ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSupportDispatchBody pIN pIO pON pOO)
      a b t r ready ∧ post ready := by
  unfold selectorLowSupportDispatchBody at h ⊢
  cases h with
  | iteTrue hs hc hCall =>
    have hc' : a.loc 0 = 0 := hc
    obtain ⟨ready,hTrack,hPost⟩ := supportRecordCall_initialized post hCall (by simpa [hc'] using hRecord)
    exact ⟨ready,.iteTrue hs hc (by trivial) hTrack,hPost⟩
  | iteFalse hs hc hTail =>
    have hc' : a.loc 0 ≠ 0 := hc
    cases hTail with
    | iteTrue hs' hc1 hCall =>
      have hc1' : a.loc 0 = 1 := hc1
      obtain ⟨ready,hTrack,hPost⟩ := supportRecordCall_initialized post hCall (by simpa [hc',hc1'] using hRecord)
      exact ⟨ready,.iteFalse hs hc (by trivial) (.iteTrue hs' hc1 (by trivial) hTrack),hPost⟩
    | iteFalse hs' hc1 hTail =>
      have hc1' : a.loc 0 ≠ 1 := hc1
      cases hTail with
      | iteTrue hs'' hc2 hCall =>
        have hc2' : a.loc 0 = 2 := hc2
        obtain ⟨ready,hTrack,hPost⟩ :=
          supportRecordCall_initialized post hCall (by simpa [hc',hc1',hc2'] using hRecord)
        exact ⟨ready,.iteFalse hs hc (by trivial) (.iteFalse hs' hc1 (by trivial)
          (.iteTrue hs'' hc2 (by trivial) hTrack)),hPost⟩
      | iteFalse hs'' hc2 hCall =>
        have hc2' : a.loc 0 ≠ 2 := hc2
        obtain ⟨ready,hTrack,hPost⟩ :=
          supportRecordCall_initialized post hCall (by simpa [hc',hc1',hc2'] using hRecord)
        exact ⟨ready,.iteFalse hs hc (by trivial) (.iteFalse hs' hc1 (by trivial)
          (.iteFalse hs'' hc2 (by trivial) hTrack)),hPost⟩

private def supportWindowField (offset : ℕ) : Expr :=
  M (v 1 +' k 5 *' v 6 +' k offset)
def oracleLightSupportWindowArgs : List Expr :=
  [M (v 1 +' k 5 *' v 6),v 2,supportWindowField 1,supportWindowField 2,
    v 3 +' k 4 *' v 6,v 4 +' k 4 *' v 6,supportWindowField 3,supportWindowField 4,v 5 +' k 3 *' v 6]

/-- Materialize all sparse-coordinate descriptor rows and their actual
rank and weight prefixes. The caller supplies the row-specific support count. -/
theorem oracleLightSelectorLowSupportWindow_initialized
    {lim : Limits} {P : Program} {d t pDispatch : ℕ} {a b : State} {r : Set ℤ} {dispatch : Stmt}
    (rowCount : ℤ → ℤ) (inv : (ℕ → ℤ) → Prop)
    (hDispatch : P[pDispatch]? = some dispatch)
    (h : Exec lim P d (selectorLowSupportWindowBody pDispatch) a b t)
    (hInput : OracleWalshInitializedRange r (a.loc 1) (5*a.loc 0))
    (hInv : inv a.mem)
    (hRow : ∀ before after work live, (∀ j ≠ 6, j ≠ 7 → before.loc j = a.loc j) →
      r ⊆ live → 0 ≤ before.loc 6 → before.loc 6 < a.loc 0 → inv before.mem →
      Exec lim P (d+1) dispatch ⟨frame (oracleLightSupportWindowArgs.map (·.val before)),before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) dispatch
        ⟨frame (oracleLightSupportWindowArgs.map (·.val before)),before.mem⟩ after work live ready ∧
        OracleWalshInitializedRange ready (a.loc 5+3*before.loc 6) 3 ∧
        OracleWalshInitializedRange ready (a.loc 3+4*before.loc 6) (rowCount (before.loc 6)) ∧
        OracleWalshInitializedRange ready (a.loc 4+4*before.loc 6) (rowCount (before.loc 6)) ∧ inv after.mem) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSupportWindowBody pDispatch) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 5) (a.loc 0*3) ∧
      (∀ i : ℤ, 0 ≤ i → i < a.loc 0 →
        OracleWalshInitializedRange ready (a.loc 3+4*i) (rowCount i) ∧
        OracleWalshInitializedRange ready (a.loc 4+4*i) (rowCount i)) ∧ inv b.mem := by
  unfold selectorLowSupportWindowBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  let want : ℤ → Set ℤ := fun i =>
    {x | (∃ j : ℤ, 0 ≤ j ∧ j < 3 ∧ x = a.loc 5+3*i+j) ∨
      (∃ j : ℤ, 0 ≤ j ∧ j < rowCount i ∧ (x = a.loc 3+4*i+j ∨ x = a.loc 4+4*i+j))}
  have hFor' : Exec lim P d (.for 6 (v 0) (.call pDispatch oracleLightSupportWindowArgs 7)) a _ _ := hFor
  obtain ⟨ready,hTrack,hRows,hFrame⟩ := oracleTrackedCallFor_withFrame_initialized
    (by decide) (by decide) (by decide) want inv hDispatch hFor' hInv (ready := r) (by
      intro before next live work hLoc hKeep hLo hHi hStable hRun
      obtain ⟨final,hTracked,hDesc,hRanks,hWeights,hFrame⟩ :=
        hRow before next work live hLoc hKeep hLo hHi hStable hRun
      have h1 := hLoc 1 (by decide) (by decide)
      have hField (j : ℤ) (hj : 0 ≤ j) (hJ : j < 5) : a.loc 1+5*before.loc 6+j ∈ live := by
        apply hKeep
        simpa only [add_assoc] using hInput (5*before.loc 6+j) (by omega) (by omega)
      have h0 := hField 0 (by decide) (by decide)
      simp only [add_zero] at h0
      have hA := hField 1 (by decide) (by decide)
      have hB := hField 2 (by decide) (by decide)
      have hC := hField 3 (by decide) (by decide)
      have hD := hField 4 (by decide) (by decide)
      refine ⟨?_,final,hTracked,?_,hFrame⟩
      · simp [oracleLightSupportWindowArgs,supportWindowField,OracleNativeExpressionReads,Expr.val,Op.eval,
          h1,h0,hA,hB,hC,hD]
      · rintro x (⟨j,hj,hJ,rfl⟩|⟨j,hj,hJ,hr|hw⟩)
        · exact hDesc j hj hJ
        · rw [hr]; exact hRanks j hj hJ
        · rw [hw]; exact hWeights j hj hJ)
  refine ⟨ready,.seq hTrack (.set hRet trivial),oracleLightDenseSpan_of_rows (by decide : (0 : ℤ) < 3) ?_,?_,hFrame⟩
  · intro i hi hI j hj hJ
    apply hRows i hi hI
    exact Or.inl ⟨j,hj,hJ,by rw [mul_comm i]⟩
  · intro i hi hI
    exact ⟨fun j hj hJ => hRows i hi hI (Or.inr ⟨j,hj,hJ,Or.inl rfl⟩),
      fun j hj hJ => hRows i hi hI (Or.inr ⟨j,hj,hJ,Or.inr rfl⟩)⟩

/-- Tie initialized support prefixes to the mathematical count in the
existing semantic descriptor proof. -/
theorem oracleLightSelectorLowLocalSupportRecord_exact_initialized
    {lim : Limits} {P : Program} {d t entry pBuild pRow pCompact fuel : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {count : ℤ}
    (kind : SelectorLowLocalRow)
    (he : P[entry]? = some (selectorLowLocalSupportRecordBody pBuild))
    (hBuild : P[pBuild]? = some (selectorLowLocalSupportBuildBody pRow pCompact))
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hLen : frame args 6 = ((selectorLowLocalRowWords kind false false).length : ℤ))
    (hSpec : Meets lim P entry d args μ fuel (fun _ mem => mem (frame args 7).toNat = count))
    (h : Exec lim P d (selectorLowLocalSupportRecordBody pBuild) ⟨frame args,μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowLocalSupportRecordBody pBuild)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready (frame args 7) 3 ∧
      OracleWalshInitializedRange ready (frame args 3) count ∧
      OracleWalshInitializedRange ready (frame args 4) count := by
  obtain ⟨ready,actual,hTrack,hDesc,hRanks,hWeights,hCount⟩ :=
    oracleLightSelectorLowLocalSupportRecord_initialized (r := r) hBuild h (by
      intro mid work actualArgs hRun
      exact oracleLightSelectorLowLocalSupportBuild_initialized kind hRow hCompact hRun (by
        change frame [frame args 0,frame args 1,frame args 2,frame args 3,frame args 4,frame args 5,frame args 6] 6 = _
        exact hLen))
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique h hRef).1
  subst reference
  have hCountEq : actual = count := hCount.symm.trans hPost
  rw [hCountEq] at hRanks hWeights
  exact ⟨ready,hTrack,hDesc,hRanks,hWeights⟩

/-- Join the initialized compact-ready trace with the semantic heap
interface consumed by the scheduled raw matrix dispatcher. -/
theorem oracleLightSelectorLowGroupedTileCompactReady_matrixInput
    {lim : Limits} {P : Program} {d t entry pBucket pArena pOperands w row fuel : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (J : SelectorTileScheduledJob w)
    (he : P[entry]? = some (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands))
    (hSpec : Meets lim P entry d args μ fuel (fun _ mem => J.LightPrepared lim mem row))
    (h : Exec lim P d (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands) ⟨frame args,μ⟩ out t)
    (hInit : ∃ ready, OracleNativeInitializedExec lim P d
      (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands)
      ⟨frame args,μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready J.p.leftInput ((J.p.leftWidth^J.p.depth : ℕ) : ℤ) ∧
      OracleWalshInitializedRange ready J.p.rightInput ((J.p.rightWidth^J.p.depth : ℕ) : ℤ)) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands)
      ⟨frame args,μ⟩ out t r ready ∧ J.LightPrepared lim out.mem row ∧
      OracleWalshInitializedRange ready J.p.leftInput ((J.p.leftWidth^J.p.depth : ℕ) : ℤ) ∧
      OracleWalshInitializedRange ready J.p.rightInput ((J.p.rightWidth^J.p.depth : ℕ) : ℤ) := by
  obtain ⟨ready,hTrack,hLeft,hRight⟩ := hInit
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique h hRef).1
  subst reference
  exact ⟨ready,hTrack,hPost,hLeft,hRight⟩

/-- Authenticate the dispatched record using its concrete row builder
and the corresponding existing semantic count proof. -/
theorem oracleLightSelectorLowSupportDispatch_exact_initialized
    {lim : Limits} {P : Program} {d t fuel : ℕ} {a b : State} {r : Set ℤ} {count : ℤ}
    (C : SelectorLowCanonicalJobCode P)
    (h : Exec lim P d (selectorLowSupportDispatchBody C.inNormal C.inOpposite C.outNormal C.outOpposite) a b t) :
    let kind := if a.loc 0 = 0 then SelectorLowLocalRow.insideNormal
      else if a.loc 0 = 1 then .insideOpposite else if a.loc 0 = 2 then .outsideNormal else .outsideOpposite
    let procedure := if a.loc 0 = 0 then C.inNormal
      else if a.loc 0 = 1 then C.inOpposite else if a.loc 0 = 2 then C.outNormal else C.outOpposite
    let args := (List.range 8).map fun i => a.loc (i+1)
    a.loc 7 = ((selectorLowLocalRowWords kind false false).length : ℤ) →
    Meets lim P procedure (d+1) args a.mem fuel (fun _ mem => mem (a.loc 8).toNat = count) →
    ∃ ready, OracleNativeInitializedExec lim P d
      (selectorLowSupportDispatchBody C.inNormal C.inOpposite C.outNormal C.outOpposite) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 8) 3 ∧
      OracleWalshInitializedRange ready (a.loc 4) count ∧
      OracleWalshInitializedRange ready (a.loc 5) count := by
  intro kind procedure args hLen hSpec
  have hCode : P[procedure]? = some (selectorLowLocalSupportRecordBody (C.build kind)) := by
    by_cases h0 : a.loc 0 = 0
    · simpa [procedure,kind,h0] using C.hRecord .insideNormal
    by_cases h1 : a.loc 0 = 1
    · simpa [procedure,kind,h0,h1] using C.hRecord .insideOpposite
    by_cases h2 : a.loc 0 = 2
    · simpa [procedure,kind,h0,h1,h2] using C.hRecord .outsideNormal
    · simpa [procedure,kind,h0,h1,h2] using C.hRecord .outsideOpposite
  refine oracleLightSelectorLowSupportDispatch_initialized
    (fun ready => OracleWalshInitializedRange ready (a.loc 8) 3 ∧
      OracleWalshInitializedRange ready (a.loc 4) count ∧
      OracleWalshInitializedRange ready (a.loc 5) count) h ?_
  intro callee after work hLookup actualArgs hRun
  change P[procedure]? = some callee at hLookup
  rw [hCode,Option.some.injEq] at hLookup
  subst callee
  change Exec lim P (d+1) (selectorLowLocalSupportRecordBody (C.build kind)) ⟨frame args,a.mem⟩ after work at hRun
  exact oracleLightSelectorLowLocalSupportRecord_exact_initialized kind hCode (C.hBuild kind) (C.hRow kind)
    C.hCompact (by change a.loc 7 = _; exact hLen) (by exact hSpec) hRun

/-- Run the concrete canonical seed and coordinate producers, then
supply their initialized fields to the actual counted gather entry. -/
theorem oracleLightSelectorLowCanonicalGather_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (C : SelectorLowCanonicalJobCode P)
    (h : Exec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top) a b t)
    (hK : 0 ≤ a.loc 3)
    (hSource : OracleWalshInitializedRange r (a.loc 0) (4*(2*a.loc 3)))
    (hMainTrack : ∀ (seeded mid after : State) seedTime coordTime work ready, r ⊆ ready →
      Exec lim P (d+1) selectorLowWeightSeedBody
        ⟨frame [a.loc 0,2*a.loc 3,a.loc 18],a.mem⟩ seeded seedTime →
      Exec lim P (d+2) (selectorLowCoordinateFlagsScheduleBody C.flags C.fields)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 14],a.mem⟩ mid coordTime →
      OracleWalshInitializedRange ready (a.loc 2) (5*(a.loc 3+a.loc 3)) →
      let args := [a.loc 3+a.loc 3,a.loc 2,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,
        a.loc 10,a.loc 11,a.loc 15*a.loc 16+a.loc 17,a.loc 12,a.loc 13,seeded.loc 0]
      Exec lim P (d+2) (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse)
        ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2)
        (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse)
        ⟨frame args,mid.mem⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top)
      a b t r final := by
  refine oracleLightSelectorLowDerivedSeedGather_initialized C.hRankSeed C.hWeightSeed C.hTop hSource h ?_
  intro seeded after seedTime work hWeightRun rank weight args hRun
  refine oracleLightSelectorLowSerializedCountedGather_initialized C.hCoordinate C.hMain hRun ?_ ?_
  · intro mid time coordArgs hCoord
    exact oracleLightSelectorLowCoordinateFlagsSchedule_initialized C.hFlags C.hFields C.hFlagLocal
      C.hOpposite C.hNormal C.hCoordinateRow hCoord (by change 0 ≤ a.loc 3; exact hK)
      (by change OracleWalshInitializedRange r (a.loc 0) (4*(2*a.loc 3)); exact hSource)
  · intro mid out coordTime time live hKeep hCoord hFields mainArgs hExec
    exact hMainTrack seeded mid out seedTime coordTime time live hKeep hWeightRun hCoord
      hFields hExec

/-- In the concrete sparse evaluator the schedule is the real
ping-pong driver. Its final invariant identifies the initialized columns
and the coefficient cells selected by their rank words. -/
theorem oracleLightSelectorLowSparseGather_fromLayout_initialized
    {lim : Limits} {P : Program} {d t pSchedule pGather pLayer pExtend : ℕ} {a b : State} {r : Set ℤ}
    (inv : State → Prop)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d (selectorLowSparseGatherBody pSchedule pGather) a b t)
    (hCount : 0 ≤ a.loc 6)
    (hRank : OracleWalshInitializedRange r (a.loc 0) (a.loc 6))
    (hWeight : OracleWalshInitializedRange r (a.loc 1) (a.loc 6))
    (hDesc : OracleWalshInitializedRange r (a.loc 5) (3*a.loc 4))
    (hInv : inv ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩)
    (hRecord : ∀ s, inv s → ∀ i : ℤ, 0 ≤ i → i < s.loc 4 →
      let ptr := s.loc 5+3*i
      let choices := s.mem ptr.toNat
      0 ≤ choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+1).toNat) choices ∧
      OracleWalshInitializedRange r (s.mem (ptr+2).toNat) choices)
    (hStep : ∀ start next work, inv start → start.loc 9 < start.loc 4 →
      Exec lim P (d+1) (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next work → inv next)
    (hLayout : ∀ (mid : State) work,
      Exec lim P (d+1) (selectorLowSparseScheduleBody pLayer)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ mid work →
      inv mid → mid.loc 1 = a.loc 8 ∧ mid.loc 6 = a.loc 7 ∧
        (∀ i : ℤ, 0 ≤ i → i < a.loc 7 → a.loc 9+mid.mem (mid.loc 0+i).toNat ∈ r)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseGatherBody pSchedule pGather)
      a b t r ready := by
  refine oracleLightSelectorLowSparseGather_initialized hSchedule hGather h ?_
  intro mid work args hRun
  obtain ⟨ready,hTrack,hRankLive,hWeightLive,hFinal,hEnd⟩ :=
    oracleLightSelectorLowSparseSchedule_initialized inv hLayer hExtend hRun
      (by simp [args,frame]) (by simpa [args,frame] using hCount)
      (by simpa [args,frame] using hRank) (by simpa [args,frame] using hWeight)
      (by simpa [args,frame] using hDesc) hInv hRecord hStep
  obtain ⟨hWeightBase,hTerms,hCoeff⟩ := hLayout mid work hRun hFinal
  exact ⟨ready,hTrack,by simpa only [hTerms] using hRankLive,
    by simpa only [hWeightBase,hTerms] using hWeightLive,fun i hi hI => hTrack.keeps (hCoeff i hi hI)⟩

private def concreteSparseState
    (rankA weightA rankB weightB dim descriptors : ℕ)
    (count : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop) (state : State) : Prop :=
  ∃ i : ℕ, i ≤ dim ∧ state.loc 9 = (i : ℤ) ∧ state.loc 4 = (dim : ℤ) ∧
    state.loc 5 = (descriptors : ℤ) ∧ state.loc 6 = (count i : ℤ) ∧
    state.loc 0 = ((selectorLowPrivateBuffers rankA rankB i).1 : ℤ) ∧
    state.loc 1 = ((selectorLowPrivateBuffers weightA weightB i).1 : ℤ) ∧
    state.loc 2 = ((selectorLowPrivateBuffers rankA rankB i).2 : ℤ) ∧
    state.loc 3 = ((selectorLowPrivateBuffers weightA weightB i).2 : ℤ) ∧ stable state.mem

private theorem concreteSparseStep_preserves
    {lim : Limits} {P : Program} {d work pLayer rankA weightA rankB weightB dim descriptors : ℕ}
    {start next : State} {layer : Stmt}
    (count choices deltaPtr factorPtr : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop)
    (hLayer : P[pLayer]? = some layer)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hFields : ∀ mem, stable mem → ∀ i < dim,
      mem (descriptors+3*i) = (choices i : ℤ) ∧ mem (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
        mem (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hLayerFrame : ∀ i < dim, ∀ mem after work, stable mem →
      Exec lim P (d+1) layer
        ⟨frame [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
          (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
          count i,choices i,deltaPtr i,factorPtr i],mem⟩ after work → stable after.mem)
    (hInv : concreteSparseState rankA weightA rankB weightB dim descriptors count stable start)
    (hi : start.loc 9 < start.loc 4)
    (h : Exec lim P d (oracleLightSparseScheduleStep pLayer ;; .set 9 (v 9 +' k 1)) start next work) :
    concreteSparseState rankA weightA rankB weightB dim descriptors count stable next := by
  obtain ⟨i,hI,hIndex,hDim,hDesc,hCount,hR,hW,hR',hW',hStable⟩ := hInv
  have hLt : i < dim := by rw [hIndex,hDim] at hi; exact_mod_cast hi
  obtain ⟨hChoice,hDelta,hFactor⟩ := hFields _ hStable i hLt
  have hRec' : (count (i+1) : ℤ) = (count i : ℤ)*choices i := by rw [hRec i hLt,Nat.cast_mul,mul_comm]
  have hOffset (q : ℤ) (hq : 0 ≤ q) :
      ((descriptors : ℤ)+3*(i : ℤ)+q).toNat = descriptors+3*i+q.toNat := by omega
  have hOffset0 : ((descriptors : ℤ)+3*(i : ℤ)).toNat = descriptors+3*i := by omega
  cases h with | seq hStep hInc =>
  unfold oracleLightSparseScheduleStep at hStep
  cases hStep with | seq hLoad hTail =>
  cases hLoad with | set hLoad =>
  cases hTail with | seq hCall hTail =>
  cases hCall with | @call _ _ mid _ _ _ _ time hArgs hCode hDepth hRun =>
  rw [hLayer,Option.some.injEq] at hCode
  cases hCode
  have hRun' : Exec lim P (d+1) layer
      ⟨frame [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
        (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
        count i,choices i,deltaPtr i,factorPtr i],start.mem⟩ mid time := by
    simpa [sparseScheduleArgs,sparseDescriptor,Expr.val,Op.eval,hIndex,hDesc,hCount,hR,hW,hR',hW',
      hOffset0,hOffset 1 (by decide),hOffset 2 (by decide),hChoice,hDelta,hFactor] using hRun
  have hPost := hLayerFrame i hLt start.mem mid time hStable hRun'
  cases hTail with | seq hSaveR hTail =>
  cases hSaveR with | set hSaveR =>
  cases hTail with | seq hSaveW hTail =>
  cases hSaveW with | set hSaveW =>
  cases hTail with | seq hSwapR hTail =>
  cases hSwapR with | set hSwapR =>
  cases hTail with | seq hSwapW hTail =>
  cases hSwapW with | set hSwapW =>
  cases hTail with | seq hPutR hTail =>
  cases hPutR with | set hPutR =>
  cases hTail with | seq hPutW hUpdate =>
  cases hPutW with | set hPutW =>
  cases hUpdate with | set hUpdate =>
  cases hInc with | set hInc =>
  refine ⟨i+1,by omega,?_,?_,?_,?_,?_,?_,?_,?_,hPost⟩ <;>
    simp [Expr.val,Op.eval,sparseDescriptor,hIndex,hDim,hDesc,hCount,hR,hW,hR',hW',
      hOffset0,hChoice,hRec',selectorLowPrivateBuffers,Nat.cast_add]

/-- Instantiate sparse ping-pong initialization from the concrete
descriptor addresses, lengths, and buffer parity used by the endpoint. -/
theorem oracleLightSelectorLowSparseSchedule_fromRecords_initialized
    {lim : Limits} {P : Program} {d t pLayer pExtend rankA weightA rankB weightB dim descriptors : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop)
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hFields : ∀ mem, stable mem → ∀ i < dim,
      mem (descriptors+3*i) = (choices i : ℤ) ∧ mem (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
        mem (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hLayerFrame : ∀ i < dim, ∀ mem after work, stable mem →
      Exec lim P (d+1) (selectorLowSparseLayerBody pExtend)
        ⟨frame [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
          (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
          count i,choices i,deltaPtr i,factorPtr i],mem⟩ after work → stable after.mem)
    (hStable : stable μ)
    (hRank : OracleWalshInitializedRange r rankA (count 0))
    (hWeight : OracleWalshInitializedRange r weightA (count 0))
    (hDesc : OracleWalshInitializedRange r descriptors (((3*dim : ℕ) : ℤ)))
    (hColumns : ∀ i < dim, OracleWalshInitializedRange r (deltaPtr i) (choices i) ∧
      OracleWalshInitializedRange r (factorPtr i) (choices i))
    (h : Exec lim P d (selectorLowSparseScheduleBody pLayer)
      ⟨frame [rankA,weightA,rankB,weightB,dim,descriptors,count 0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseScheduleBody pLayer)
      ⟨frame [rankA,weightA,rankB,weightB,dim,descriptors,count 0],μ⟩ out t r ready ∧
      out.loc 0 = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
      out.loc 1 = ((selectorLowPrivateBuffers weightA weightB dim).1 : ℤ) ∧
      out.loc 6 = (count dim : ℤ) ∧
      OracleWalshInitializedRange ready (out.loc 0) (count dim) ∧
      OracleWalshInitializedRange ready (out.loc 1) (count dim) ∧ stable out.mem := by
  let inv := concreteSparseState rankA weightA rankB weightB dim descriptors count stable
  have hInv : inv ⟨frame [rankA,weightA,rankB,weightB,dim,descriptors,count 0],μ⟩ := by
    exact ⟨0,by omega,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hStable⟩
  have hRecord : ∀ s, inv s → ∀ i : ℤ, 0 ≤ i → i < s.loc 4 →
      let ptr := s.loc 5+3*i
      let localCount := s.mem ptr.toNat
      0 ≤ localCount ∧
      OracleWalshInitializedRange r (s.mem (ptr+1).toNat) localCount ∧
      OracleWalshInitializedRange r (s.mem (ptr+2).toNat) localCount := by
    intro s hInv i hi hI
    obtain ⟨j,hJ,hIndex,hDim,hBase,_,_,_,_,_,hFrame⟩ := hInv
    rw [hDim] at hI
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hk : k < dim := by exact_mod_cast hI
    obtain ⟨hChoice,hDelta,hFactor⟩ := hFields s.mem hFrame k hk
    have hAddr0 : ((descriptors : ℤ)+3*(k : ℤ)).toNat = descriptors+3*k := by omega
    have hAddr1 : ((descriptors : ℤ)+3*(k : ℤ)+1).toNat = descriptors+3*k+1 := by omega
    have hAddr2 : ((descriptors : ℤ)+3*(k : ℤ)+2).toNat = descriptors+3*k+2 := by omega
    dsimp only
    rw [hBase,hAddr0,hAddr1,hAddr2,hChoice,hDelta,hFactor]
    exact ⟨by positivity,(hColumns k hk).1,(hColumns k hk).2⟩
  obtain ⟨ready,hTrack,hRL,hWL,hFinal,hEnd⟩ := oracleLightSelectorLowSparseSchedule_initialized
    inv hLayer hExtend h (by change (0 : ℤ) ≤ 0; decide) (by change (0 : ℤ) ≤ count 0; positivity) hRank hWeight
    (by simpa [frame,Nat.cast_mul] using hDesc) hInv hRecord
    (fun start next work hS hi hRun =>
      concreteSparseStep_preserves count choices deltaPtr factorPtr stable hLayer hRec hFields hLayerFrame hS hi hRun)
  obtain ⟨i,hi,hI,hDim,_,hCount,hR,hW,_,_,hStable'⟩ := hFinal
  have hEq : i = dim := by rw [hI,hDim] at hEnd; omega
  subst i
  exact ⟨ready,hTrack,hR,hW,hCount,by simpa only [hCount] using hRL,
    by simpa only [hCount] using hWL,hStable'⟩

/-- Instantiate the support window with the canonical fixed local
record procedures and their semantic descriptor/count contracts. -/
theorem oracleLightSelectorLowCanonicalSupportWindow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (C : SelectorLowCanonicalJobCode P) (rowCount : ℤ → ℤ) (inv : (ℕ → ℤ) → Prop)
    (h : Exec lim P d (selectorLowSupportWindowBody C.dispatch) a b t)
    (hInput : OracleWalshInitializedRange r (a.loc 1) (5*a.loc 0))
    (hInv : inv a.mem)
    (hProof : ∀ before : State, (∀ j ≠ 6, j ≠ 7 → before.loc j = a.loc j) →
      0 ≤ before.loc 6 → before.loc 6 < a.loc 0 → inv before.mem →
      let args := oracleLightSupportWindowArgs.map (·.val before)
      let row := frame args
      let kind := if row 0 = 0 then SelectorLowLocalRow.insideNormal
        else if row 0 = 1 then .insideOpposite else if row 0 = 2 then .outsideNormal else .outsideOpposite
      let procedure := if row 0 = 0 then C.inNormal
        else if row 0 = 1 then C.inOpposite else if row 0 = 2 then C.outNormal else C.outOpposite
      row 7 = ((selectorLowLocalRowWords kind false false).length : ℤ) ∧
      (∃ fuel, Meets lim P procedure (d+2) ((List.range 8).map fun i => row (i+1))
        before.mem fuel (fun _ mem => mem (row 8).toNat = rowCount (before.loc 6))) ∧
      (∃ fuel, Meets lim P C.dispatch (d+1) args before.mem fuel (fun _ mem => inv mem))) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSupportWindowBody C.dispatch) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 5) (a.loc 0*3) ∧
      (∀ i : ℤ, 0 ≤ i → i < a.loc 0 →
        OracleWalshInitializedRange ready (a.loc 3+4*i) (rowCount i) ∧
        OracleWalshInitializedRange ready (a.loc 4+4*i) (rowCount i)) ∧ inv b.mem := by
  refine oracleLightSelectorLowSupportWindow_initialized rowCount inv C.hDispatch h hInput hInv ?_
  intro before after work live hLoc hKeep hLo hHi hStable hRun
  obtain ⟨hLen,⟨_,hLocal⟩,⟨_,hDispatch⟩⟩ := hProof before hLoc hLo hHi hStable
  obtain ⟨final,hTrack,hDesc,hRanks,hWeights⟩ :=
    oracleLightSelectorLowSupportDispatch_exact_initialized (r := live) C hRun hLen hLocal
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hDispatch
  rw [C.hDispatch,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique hRun hRef).1
  subst reference
  have h3 := hLoc 3 (by decide) (by decide)
  have h4 := hLoc 4 (by decide) (by decide)
  have h5 := hLoc 5 (by decide) (by decide)
  exact ⟨final,hTrack,by simpa [oracleLightSupportWindowArgs,frame,Expr.val,Op.eval,h5] using hDesc,
    by simpa [oracleLightSupportWindowArgs,frame,Expr.val,Op.eval,h3] using hRanks,
    by simpa [oracleLightSupportWindowArgs,frame,Expr.val,Op.eval,h4] using hWeights,hPost⟩

/-- Read the actual sparse coefficient using the concrete support-record
layout and the calculated final column parity. -/
theorem oracleLightSelectorLowSparseGather_fromRecords_initialized
    {lim : Limits} {P : Program}
    {d t pSchedule pGather pLayer pExtend rankA weightA rankB weightB dim descriptors base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hFields : ∀ mem, stable mem → ∀ i < dim,
      mem (descriptors+3*i) = (choices i : ℤ) ∧ mem (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
        mem (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hLayerFrame : ∀ i < dim, ∀ mem after work, stable mem →
      Exec lim P (d+2) (selectorLowSparseLayerBody pExtend)
        ⟨frame [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
          (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
          count i,choices i,deltaPtr i,factorPtr i],mem⟩ after work → stable after.mem)
    (hStable : stable μ)
    (hRank : OracleWalshInitializedRange r rankA (count 0))
    (hWeight : OracleWalshInitializedRange r weightA (count 0))
    (hDesc : OracleWalshInitializedRange r descriptors (((3*dim : ℕ) : ℤ)))
    (hColumns : ∀ i < dim, OracleWalshInitializedRange r (deltaPtr i) (choices i) ∧
      OracleWalshInitializedRange r (factorPtr i) (choices i))
    (hInput : ∀ (after : State) work,
      Exec lim P (d+1) (selectorLowSparseScheduleBody pLayer)
        ⟨frame [rankA,weightA,rankB,weightB,dim,descriptors,count 0],μ⟩ after work →
      stable after.mem → ∀ j < count dim,
      (base : ℤ)+after.mem ((selectorLowPrivateBuffers rankA rankB dim).1+j) ∈ r) :
    let args : List ℤ := [rankA,weightA,rankB,weightB,dim,descriptors,count 0,count dim,
      (selectorLowPrivateBuffers weightA weightB dim).1,base]
    Exec lim P d (selectorLowSparseGatherBody pSchedule pGather) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSparseGatherBody pSchedule pGather)
      ⟨frame args,μ⟩ out t r ready := by
  intro args h
  refine oracleLightSelectorLowSparseGather_initialized hSchedule hGather h ?_
  intro after work actualArgs hRun
  obtain ⟨ready,hTrack,hR,hW,hCount,hRL,hWL,hStable'⟩ :=
    oracleLightSelectorLowSparseSchedule_fromRecords_initialized count choices deltaPtr factorPtr stable
      hLayer hExtend hRec hFields hLayerFrame hStable hRank hWeight hDesc hColumns hRun
  refine ⟨ready,hTrack,hRL,?_,?_⟩
  · change OracleWalshInitializedRange ready (↑(selectorLowPrivateBuffers weightA weightB dim).1) ↑(count dim)
    rw [← hW]
    exact hWL
  · intro i hi hI
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hj : j < count dim := by exact_mod_cast (show (j : ℤ) < count dim from hI)
    change (base : ℤ)+after.mem (after.loc 0+(j : ℤ)).toNat ∈ ready
    rw [hR,← Nat.cast_add,Int.toNat_natCast]
    exact hTrack.keeps (hInput after work hRun hStable' j hj)

/-- Run the canonical counted evaluator from the exact output of the
support-window pass. Counting, seed writes, and sparse expansion all use
the same descriptor state on the actual executable trace. -/
theorem oracleLightSelectorLowCountedSupportGather_fromWindow_initialized
    {lim : Limits} {P : Program}
    {d t dim input scratch ranks weights descriptors rankA weightA rankB weightB base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {seed scale : ℤ}
    (C : SelectorLowCanonicalJobCode P)
    (choices : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop) :
    let count := fun i => ∏ j ∈ Finset.range i, choices j
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => weights+4*i
    let producerArgs : List ℤ := [dim,input,scratch,ranks,weights,descriptors]
    let args : List ℤ := producerArgs ++ [↑rankA,↑weightA,↑rankB,↑weightB,seed,
      ↑((selectorLowPrivateBuffers weightA weightB dim).1),↑base,scale]
    descriptors+3*dim ≤ lim.space → (lim.space : ℤ) ≤ lim.word → (3 : ℤ) ≤ lim.word →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) → (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ mem, stable mem → ∀ i < dim,
      mem (descriptors+3*i) = (choices i : ℤ) ∧ mem (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
        mem (descriptors+3*i+2) = (factorPtr i : ℤ)) →
    (∀ i < dim, ∀ mem after work, stable mem →
      Exec lim P (d+3) (selectorLowSparseLayerBody C.extend)
        ⟨frame [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
          (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
          count i,choices i,deltaPtr i,factorPtr i],mem⟩ after work → stable after.mem) →
    rankA ≠ weightA →
    (∀ mem, stable mem → stable (Function.update (Function.update mem rankA seed) weightA scale)) →
    (∀ (initial : ℕ → ℤ) (after : State) work, stable initial →
      initial rankA = seed → initial weightA = scale →
      Exec lim P (d+2) (selectorLowSparseScheduleBody C.layer)
        ⟨frame [rankA,weightA,rankB,weightB,dim,descriptors,count 0],initial⟩ after work →
      stable after.mem → ∀ j < count dim,
      (base : ℤ)+after.mem ((selectorLowPrivateBuffers rankA rankB dim).1+j) ∈ r) →
    Exec lim P d (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse) ⟨frame args,μ⟩ out t →
    (∀ mid work,
      Exec lim P (d+1) (selectorLowSupportWindowBody C.dispatch) ⟨frame producerArgs,μ⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) (selectorLowSupportWindowBody C.dispatch)
        ⟨frame producerArgs,μ⟩ mid work r ready ∧
        OracleWalshInitializedRange ready descriptors (((3*dim : ℕ) : ℤ)) ∧ stable mid.mem ∧
        (∀ i < dim, OracleWalshInitializedRange ready (deltaPtr i) (choices i) ∧
          OracleWalshInitializedRange ready (factorPtr i) (choices i))) →
    ∃ ready, OracleNativeInitializedExec lim P d
      (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse) ⟨frame args,μ⟩ out t r ready := by
  intro count deltaPtr factorPtr producerArgs args hDesc hSpace hSmall hChoices hCounts
    hFields hLayerFrame hDistinct hSeeds hCoeff hRun hWindow
  let details (mid : State) (ready : Set ℤ) := stable mid.mem ∧
    ∀ i < dim, OracleWalshInitializedRange ready (deltaPtr i) (choices i) ∧
      OracleWalshInitializedRange ready (factorPtr i) (choices i)
  refine oracleLightSelectorLowCountedSupportGather_initialized details (count dim)
    C.hRecords C.hCount C.hSeed C.hSparse hRun ?_ ?_ ?_
  · intro mid work loadedArgs hRun'
    obtain ⟨ready,hTrack,hLive,hStable,hCols⟩ := hWindow mid work hRun'
    exact ⟨ready,hTrack,
      by simpa [args,producerArgs,frame,Nat.cast_mul] using hLive,hStable,hCols⟩
  · intro mid ready hDetails
    have hCountRun := selectorLowSupportCount_meets (d := d+1) (μ := mid.mem)
      choices C.hCount hDesc hSpace hSmall
      (fun i hi => (hFields mid.mem hDetails.1 i hi).1) hChoices hCounts
    exact ⟨_,by simpa [args,producerArgs,frame,count] using hCountRun.mono le_rfl (fun _ _ h => h.1)⟩
  · intro mid seeded after work ready hDetails hMem hKeep hLive seedReady sparseArgs hExec
    have hMem' : seeded.mem = Function.update (Function.update mid.mem rankA seed) weightA scale := by
      simpa [args,producerArgs,frame] using hMem
    have hR : OracleWalshInitializedRange seedReady rankA (count 0) := by
      intro i hi hI
      have hZero : i = 0 := by simp [count] at hI; omega
      subst i
      simpa [seedReady,args,producerArgs,frame] using
        Set.mem_insert_of_mem (weightA : ℤ) (Set.mem_insert (rankA : ℤ) ready)
    have hW : OracleWalshInitializedRange seedReady weightA (count 0) := by
      intro i hi hI
      have hZero : i = 0 := by simp [count] at hI; omega
      subst i
      simpa [seedReady,args,producerArgs,frame] using
        Set.mem_insert (weightA : ℤ) (insert (rankA : ℤ) ready)
    have hLive' : OracleWalshInitializedRange seedReady descriptors (((3*dim : ℕ) : ℤ)) := by
      simpa [seedReady,args,producerArgs,frame,Nat.cast_mul] using
        hLive.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
    have hCols (i : ℕ) (hi : i < dim) : OracleWalshInitializedRange seedReady (deltaPtr i) (choices i) ∧
        OracleWalshInitializedRange seedReady (factorPtr i) (choices i) := by
      have hh : ready ⊆ seedReady := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
      exact ⟨(hDetails.2 i hi).1.mono hh,(hDetails.2 i hi).2.mono hh⟩
    exact oracleLightSelectorLowSparseGather_fromRecords_initialized count choices deltaPtr factorPtr stable
      C.hSchedule C.hGather C.hLayer C.hExtend
      (fun i hi => by simp [count,Finset.prod_range_succ,mul_comm]) hFields hLayerFrame
      (hMem'.symm ▸ hSeeds mid.mem hDetails.1) hR hW hLive' hCols
      (fun afterSchedule time hScheduleRun hs j hj =>
        (hKeep.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
          (hCoeff seeded.mem afterSchedule time (hMem'.symm ▸ hSeeds mid.mem hDetails.1)
            (by simp [hMem',Function.update_of_ne hDistinct]) (by simp [hMem']) hScheduleRun hs j hj))
      (by simpa [sparseArgs,args,producerArgs,frame,count] using hExec)

/-- Connect the canonical coefficient evaluator to the actual shared
root job that stores its result in the compact matrix operand. -/
theorem oracleLightSelectorLowCanonicalSharedRootJob_initialized
    {lim : Limits} {P : Program} {d t context row dst : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (C : SelectorLowCanonicalJobCode P)
    (hContext : OracleWalshInitializedRange r (((context+19*row : ℕ) : ℤ)) 19)
    (h : Exec lim P d (selectorLowSharedRootJobBody C.derived) ⟨frame [context,row,dst],μ⟩ out t) :
    let incoming : State := ⟨frame (selectorLowSharedRootJobArgs μ context row),μ⟩
    0 ≤ incoming.loc 3 →
    OracleWalshInitializedRange r (incoming.loc 0) (4*(2*incoming.loc 3)) →
    (∀ (seeded mid after : State) seedTime coordTime work ready, r ⊆ ready →
      Exec lim P (d+2) selectorLowWeightSeedBody
        ⟨frame [incoming.loc 0,2*incoming.loc 3,incoming.loc 18],incoming.mem⟩ seeded seedTime →
      Exec lim P (d+3) (selectorLowCoordinateFlagsScheduleBody C.flags C.fields)
        ⟨frame [incoming.loc 0,incoming.loc 1,incoming.loc 2,incoming.loc 3,incoming.loc 14],incoming.mem⟩ mid coordTime →
      OracleWalshInitializedRange ready (incoming.loc 2) (5*(incoming.loc 3+incoming.loc 3)) →
      let args := [incoming.loc 3+incoming.loc 3,incoming.loc 2,incoming.loc 4,incoming.loc 5,
        incoming.loc 6,incoming.loc 7,incoming.loc 8,incoming.loc 9,incoming.loc 10,incoming.loc 11,
        incoming.loc 15*incoming.loc 16+incoming.loc 17,incoming.loc 12,incoming.loc 13,seeded.loc 0]
      Exec lim P (d+3) (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse)
        ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+3)
        (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse)
        ⟨frame args,mid.mem⟩ after work ready final) →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSharedRootJobBody C.derived)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ (dst : ℤ) ∈ ready := by
  intro incoming hk hSrc hMain
  exact oracleLightSelectorLowSharedRootJob_initialized C.hDerived hContext h
    (fun after work hRun => oracleLightSelectorLowCanonicalGather_initialized C hRun hk hSrc hMain)

private theorem sparseExtendLoop_frame
    {lim : Limits} {P : Program} {d t z : ℕ} {a b : State} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 7 <' v 4) (sparseExtendStep ;; .set 7 (v 7 +' k 1)))
    (hStart : 0 ≤ a.loc 7)
    (hR : (z : ℤ) < a.loc 2 ∨ a.loc 2+a.loc 4 ≤ z)
    (hW : (z : ℤ) < a.loc 3 ∨ a.loc 3+a.loc 4 ≤ z) :
    b.mem z = a.mem z := by
  induction h with
  | whileFalse => rfl
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hi : start.loc 7 < start.loc 4 := hc
    cases hRound with | seq hStep hInc =>
    unfold sparseExtendStep at hStep
    cases hStep with | seq hA hB =>
    cases hA with | store ha hv hf =>
    cases hB with | store hb hw hg =>
    cases hInc with | set hInc =>
    have hRnn : 0 ≤ start.loc 2+start.loc 7 := hf.1
    have hWnn : 0 ≤ start.loc 3+start.loc 7 := hg.1
    have hnR : z ≠ (start.loc 2+start.loc 7).toNat := by omega
    have hnW : z ≠ (start.loc 3+start.loc 7).toNat := by omega
    refine (ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hR) (by simpa [Function.update_of_ne] using hW)).trans ?_
    simp [Expr.val,Op.eval,Function.update_of_ne hnR,Function.update_of_ne hnW]
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem sparseExtend_frame
    {lim : Limits} {P : Program} {d t z : ℕ} {a b : State}
    (h : Exec lim P d selectorLowSparseExtendBody a b t)
    (hR : (z : ℤ) < a.loc 2 ∨ a.loc 2+a.loc 4 ≤ z)
    (hW : (z : ℤ) < a.loc 3 ∨ a.loc 3+a.loc 4 ≤ z) :
    b.mem z = a.mem z := by
  unfold selectorLowSparseExtendBody Stmt.for at h
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  have hFrame := sparseExtendLoop_frame (z := z) hLoop rfl (by simp [Expr.val])
    (by simpa [Function.update_of_ne] using hR) (by simpa [Function.update_of_ne] using hW)
  exact hFrame

private theorem sparseLayerLoop_frame
    {lim : Limits} {P : Program} {d t z pExtend : ℕ} {a b : State} {code : Stmt}
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 8 <' v 5) (.call pExtend sparseLayerArgs 9 ;; .set 8 (v 8 +' k 1)))
    (hStart : 0 ≤ a.loc 8) (hWidth : 0 ≤ a.loc 4)
    (hR : (z : ℤ) < a.loc 2 ∨ a.loc 2+a.loc 5*a.loc 4 ≤ z)
    (hW : (z : ℤ) < a.loc 3 ∨ a.loc 3+a.loc 5*a.loc 4 ≤ z) :
    b.mem z = a.mem z := by
  induction h with
  | whileFalse => rfl
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hi : start.loc 8 < start.loc 5 := hc
    cases hRound with | seq hCall hInc =>
    cases hCall with | @call _ _ after _ _ _ _ _ hArgs hCode hDepth hRun =>
    rw [hExtend,Option.some.injEq] at hCode
    cases hCode
    cases hInc with | set hInc =>
    have hLo : 0 ≤ start.loc 8*start.loc 4 := mul_nonneg hStart hWidth
    have hHi := mul_le_mul_of_nonneg_right (show start.loc 8+1 ≤ start.loc 5 by omega) hWidth
    rw [add_mul,one_mul] at hHi
    refine (ih rfl (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hWidth)
      (by simpa [Function.update_of_ne] using hR) (by simpa [Function.update_of_ne] using hW)).trans ?_
    apply sparseExtend_frame hRun
    · change (z : ℤ) < start.loc 2+start.loc 8*start.loc 4 ∨
        start.loc 2+start.loc 8*start.loc 4+start.loc 4 ≤ z
      omega
    · change (z : ℤ) < start.loc 3+start.loc 8*start.loc 4 ∨
        start.loc 3+start.loc 8*start.loc 4+start.loc 4 ≤ z
      omega
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Sparse expansion preserves every cell outside its two destination
columns on the actual machine trace. -/
theorem oracleLightSelectorLowSparseLayer_frame
    {lim : Limits} {P : Program} {d t z pExtend : ℕ} {a b : State}
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d (selectorLowSparseLayerBody pExtend) a b t)
    (hWidth : 0 ≤ a.loc 4)
    (hR : (z : ℤ) < a.loc 2 ∨ a.loc 2+a.loc 5*a.loc 4 ≤ z)
    (hW : (z : ℤ) < a.loc 3 ∨ a.loc 3+a.loc 5*a.loc 4 ≤ z) :
    b.mem z = a.mem z := by
  unfold selectorLowSparseLayerBody Stmt.for at h
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  have hFrame := sparseLayerLoop_frame (z := z) hExtend hLoop rfl (by simp [Expr.val])
    (by simpa [Function.update_of_ne] using hWidth)
    (by simpa [Function.update_of_ne] using hR) (by simpa [Function.update_of_ne] using hW)
  exact hFrame

/-- A concrete sparse layout needs only destination separation to
retain its protected descriptor and coefficient memory between layers. -/
theorem oracleLightSelectorLowSparseLayer_kept
    {lim : Limits} {P : Program} {d t pExtend rankIn weightIn rankOut weightOut width choices delta factor : ℕ}
    {μ mem : ℕ → ℤ} {out : State}
    (keep : ℕ → Prop)
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (h : Exec lim P d (selectorLowSparseLayerBody pExtend)
      ⟨frame [rankIn,weightIn,rankOut,weightOut,width,choices,delta,factor],mem⟩ out t)
    (hKeep : ∀ z, keep z → mem z = μ z)
    (hSep : ∀ z, keep z → Outside rankOut (choices*width) z ∧ Outside weightOut (choices*width) z) :
    ∀ z, keep z → out.mem z = μ z := by
  intro z hz
  obtain ⟨hRank,hWeight⟩ := hSep z hz
  unfold Outside at hRank hWeight
  refine (oracleLightSelectorLowSparseLayer_frame hExtend h
    (by change (0 : ℤ) ≤ width; positivity) ?_ ?_).trans (hKeep z hz)
  · change (z : ℤ) < rankOut ∨ (rankOut : ℤ)+(choices : ℤ)*width ≤ z
    exact_mod_cast hRank
  · change (z : ℤ) < weightOut ∨ (weightOut : ℤ)+(choices : ℤ)*width ≤ z
    exact_mod_cast hWeight

end APSPResearch

end

/-! ### merged from `OracleLightCanonicalLayoutInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The support-window producer initializes exactly the columns declared by its
canonical coordinate rows. The caller supplies its established workspace geometry. -/
theorem oracleLightSelectorLowSupportWindowRecords_initialized
    {lim : Limits} {P : Program}
    {d t entry dim input scratch ranks weights descriptors : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (C : SelectorLowCanonicalJobCode P) (kind : ℕ → SelectorLowLocalRow)
    (left right : ℕ → Bool) (stride : ℕ → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSupportWindowBody C.dispatch))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hInput : input+5*dim ≤ lim.space) (hScratch : scratch+4 ≤ lim.space)
    (hRank : ranks+4*dim ≤ lim.space) (hWeight : weights+4*dim ≤ lim.space)
    (hDesc : descriptors+3*dim ≤ lim.space)
    (hSep : Apart ranks (4*dim) weights (4*dim))
    (hSR : Apart scratch 4 ranks (4*dim)) (hSW : Apart scratch 4 weights (4*dim))
    (hSD : Apart scratch 4 descriptors (3*dim))
    (hDR : Apart descriptors (3*dim) ranks (4*dim))
    (hDW : Apart descriptors (3*dim) weights (4*dim))
    (hFields : ∀ i < dim, ∀ j < 5,
      μ (input+5*i+j) = selectorLowSupportRowField (kind i) (left i) (right i) (stride i) j)
    (hKeep : ∀ i < dim, ∀ j < 5, keep (input+5*i+j))
    (hProtected : ∀ z, keep z →
      Outside ranks (4*dim) z ∧ Outside weights (4*dim) z ∧ Outside descriptors (3*dim) z)
    (hKeepScratch : ∀ z, keep z → Outside scratch 4 z)
    (hStride : ∀ i < dim, (((selectorLowLocalRowWords (kind i) (left i) (right i)).length*stride i : ℕ) : ℤ)
      ≤ lim.word)
    (hInputLive : OracleWalshInitializedRange ready input (((5*dim : ℕ) : ℤ)))
    (h : Exec lim P d (selectorLowSupportWindowBody C.dispatch)
      ⟨frame [dim,input,scratch,ranks,weights,descriptors],μ⟩ out t) :
    let count := fun i => let words := selectorLowLocalRowWords (kind i) (left i) (right i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowSupportWindowBody C.dispatch)
      ⟨frame [dim,input,scratch,ranks,weights,descriptors],μ⟩ out t ready final ∧
      OracleWalshInitializedRange final descriptors (((3*dim : ℕ) : ℤ)) ∧
      (∀ i < dim, OracleWalshInitializedRange final (ranks+4*i : ℕ) (count i) ∧
        OracleWalshInitializedRange final (weights+4*i : ℕ) (count i)) ∧
      (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (left i) (right i) (stride i)
        (ranks+4*i) (weights+4*i) (descriptors+3*i) out.mem) ∧
      (∀ z, keep z → out.mem z = μ z) := by
  intro count
  let inv (mem : ℕ → ℤ) := ∀ z, keep z → mem z = μ z
  let args : List ℤ := [dim,input,scratch,ranks,weights,descriptors]
  obtain ⟨final,hTrack,hDescriptors,hCols,hFrame⟩ :=
    oracleLightSelectorLowCanonicalSupportWindow_initialized C (fun i => count i.toNat) inv h
      (by simpa [frame,Nat.cast_mul] using hInputLive) (fun _ _ => rfl) (by
    intro before hLoc hLo hHi hStable
    have hI : before.loc 6 < (dim : ℤ) := hHi
    let i := (before.loc 6).toNat
    have hIndex : (i : ℤ) = before.loc 6 := Int.toNat_of_nonneg hLo
    have hi : i < dim := by exact_mod_cast (hIndex ▸ hI)
    have h0 : before.loc 1 = (input : ℤ) := hLoc 1 (by decide) (by decide)
    have h2 : before.loc 2 = (scratch : ℤ) := hLoc 2 (by decide) (by decide)
    have h3 : before.loc 3 = (ranks : ℤ) := hLoc 3 (by decide) (by decide)
    have h4 : before.loc 4 = (weights : ℤ) := hLoc 4 (by decide) (by decide)
    have h5 : before.loc 5 = (descriptors : ℤ) := hLoc 5 (by decide) (by decide)
    have hLoad (j : ℕ) (hj : j < 5) :
        before.mem (input+5*i+j) = selectorLowSupportRowField (kind i) (left i) (right i) (stride i) j :=
      (hStable _ (hKeep i hi j hj)).trans (hFields i hi j hj)
    have hLoad0 : before.mem (input+5*i) =
        selectorLowSupportRowField (kind i) (left i) (right i) (stride i) 0 := by
      simpa only [Nat.add_zero] using hLoad 0 (by decide)
    have hAddress0 : ((input : ℤ)+5*(i : ℤ)).toNat = input+5*i := by omega
    have hAddress (j : ℤ) (hj : 0 ≤ j) :
        ((input : ℤ)+5*(i : ℤ)+j).toNat = input+5*i+j.toNat := by omega
    let words := selectorLowLocalRowWords (kind i) (left i) (right i)
    let radix := words.length
    let localArgs : List ℤ := [scratch,selectorLowLocalRowBit (left i),selectorLowLocalRowBit (right i),
      ((ranks+4*i : ℕ) : ℤ),((weights+4*i : ℕ) : ℤ),stride i,radix,((descriptors+3*i : ℕ) : ℤ)]
    have hArgs : oracleLightSupportWindowArgs.map (·.val before) =
        ((selectorLowLocalRowTag (kind i) : ℕ) : ℤ) :: localArgs := by
      change ([M (v 1 +' k 5 *' v 6),v 2,M (v 1 +' k 5 *' v 6 +' k 1),
        M (v 1 +' k 5 *' v 6 +' k 2),v 3 +' k 4 *' v 6,v 4 +' k 4 *' v 6,
        M (v 1 +' k 5 *' v 6 +' k 3),M (v 1 +' k 5 *' v 6 +' k 4),v 5 +' k 3 *' v 6] :
        List Expr).map (·.val before) = _
      simp [Expr.val,Op.eval,
        h0,h2,h3,h4,h5,← hIndex,hAddress0,hAddress 1 (by decide),hAddress 2 (by decide),
        hAddress 3 (by decide),hAddress 4 (by decide),hLoad0,hLoad 1 (by decide),hLoad 2 (by decide),
        hLoad 3 (by decide),hLoad 4 (by decide),selectorLowSupportRowField,localArgs,radix,words,
        Nat.cast_add,Nat.cast_mul]
    let procedure := match kind i with
      | .insideNormal => C.inNormal | .insideOpposite => C.inOpposite
      | .outsideNormal => C.outNormal | .outsideOpposite => C.outOpposite
    have hRadix : radix ≤ 4 := selectorLowLocalRowWords_length_le (kind i) (left i) (right i)
    have hRun := selectorLowLocalSupportRecord_meets (d := d+2) (μ := before.mem)
      (scratch := scratch) (dstRank := ranks+4*i) (dstWeight := weights+4*i)
      (stride := stride i) (descriptor := descriptors+3*i) (kind i) (left i) (right i)
      (C.hRecord (kind i)) (C.hBuild (kind i)) (C.hRow (kind i)) C.hCompact (by omega) hSpace
      (by omega) (by omega)
      (by change scratch+radix ≤ lim.space; omega)
      (by change ranks+4*i+radix ≤ lim.space; omega)
      (by change weights+4*i+radix ≤ lim.space; omega)
      (by change Apart (ranks+4*i) radix (weights+4*i) radix; unfold Apart at *; omega)
      (by change Apart scratch radix (ranks+4*i) radix; unfold Apart at *; omega)
      (by change Apart scratch radix (weights+4*i) radix; unfold Apart at *; omega)
      (by change Apart (descriptors+3*i) 3 (ranks+4*i) radix; unfold Apart at *; omega)
      (by change Apart (descriptors+3*i) 3 (weights+4*i) radix; unfold Apart at *; omega)
      (hStride i hi) (fun j hj =>
        (selectorLowLocalRowWords_abs_le (kind i) (left i) (right i) ⟨j,hj⟩).trans (by omega))
    have hDispatch := selectorLowSupportDispatch_meets (kind i) localArgs rfl C.hDispatch
      (by omega) (by omega) hRun
    rw [hArgs]
    refine ⟨?_,?_,?_⟩
    · cases hKind : kind i <;> simp [frame,localArgs,radix,words,hKind,selectorLowLocalRowTag,selectorLowLocalRowWords]
    · refine ⟨90*radix+175,?_⟩
      have hMap : (List.range 8).map (fun j => frame (↑(selectorLowLocalRowTag (kind i)) :: localArgs) (j+1)) = localArgs := by
        rfl
      rw [hMap]
      have hProc : (if frame (↑(selectorLowLocalRowTag (kind i)) :: localArgs) 0 = 0 then C.inNormal
          else if frame (↑(selectorLowLocalRowTag (kind i)) :: localArgs) 0 = 1 then C.inOpposite
          else if frame (↑(selectorLowLocalRowTag (kind i)) :: localArgs) 0 = 2 then C.outNormal else C.outOpposite)
          = procedure := by
        cases hKind : kind i <;> simp [frame,procedure,hKind,selectorLowLocalRowTag]
      rw [hProc]
      refine hRun.mono le_rfl ?_
      intro _ mem hPost
      have hCell := hPost.1 0 (by change 0 < 3; decide)
      change mem ((↑(descriptors+3*i) : ℤ).toNat) = (count i : ℤ)
      rw [Int.toNat_natCast]
      simpa using hCell
    · refine ⟨_,hDispatch.mono le_rfl ?_⟩
      intro _ mem hPost z hz
      obtain ⟨hr,hw,hd⟩ := hProtected z hz
      have hs := hKeepScratch z hz
      exact (hPost.2.2 z
        (by change Outside scratch radix z; unfold Outside at *; omega)
        (by change Outside (ranks+4*i) radix z; unfold Outside at *; omega)
        (by change Outside (weights+4*i) radix z; unfold Outside at *; omega)
        (by change Outside (descriptors+3*i) 3 z; unfold Outside at *; omega)).trans (hStable z hz))
  have hSem := selectorLowSupportWindowRecords_meets kind left right stride C.build C.row keep
    he C.hDispatch C.hRecord C.hBuild C.hRow C.hCompact hDepth hSpace hSmall hInput hScratch
    hRank hWeight hDesc hSep hSR hSW hSD hDR hDW hFields hKeep hProtected hKeepScratch hStride
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique h hRef).1
  subst reference
  refine ⟨final,hTrack,?_,?_,hPost.1,hFrame⟩
  · simpa [frame,Nat.cast_mul,mul_comm] using hDescriptors
  · intro i hi
    have hI : (i : ℤ) < (frame ([dim,input,scratch,ranks,weights,descriptors] : List ℤ) 0) :=
      by change (i : ℤ) < (dim : ℤ); exact_mod_cast hi
    simpa [frame,Nat.cast_add,Nat.cast_mul] using hCols (i : ℤ) (by positivity) hI

private theorem loadedSupportRecord_congr
    {kind : SelectorLowLocalRow} {left right : Bool} {stride ranks weights descriptor : ℕ}
    {mem after : ℕ → ℤ}
    (h : selectorLowSupportRecordLoaded kind left right stride ranks weights descriptor mem)
    (hD : ∀ j < 3, after (descriptor+j) = mem (descriptor+j))
    (hR : ∀ j < 4, after (ranks+j) = mem (ranks+j))
    (hW : ∀ j < 4, after (weights+j) = mem (weights+j)) :
    selectorLowSupportRecordLoaded kind left right stride ranks weights descriptor after := by
  refine ⟨h.1.congr (fun j hj => hD j hj),?_⟩
  intro j hj hn
  let words := selectorLowLocalRowWords kind left right
  let weight := fun i : ℕ => words[i]?.getD 0
  have hBound := (selectorLowLocalSupportCount_le weight j).trans_lt
    (hj.trans_le (selectorLowLocalRowWords_length_le kind left right))
  obtain ⟨hr,hw⟩ := h.2 j hj hn
  exact ⟨(hR _ hBound).trans hr,(hW _ hBound).trans hw⟩

/-- The concrete job arena supplies every address, initialized local
support column, and separation guard used by the counted evaluator. -/
theorem oracleLightSelectorLowCountedSupportGather_fromArena_initialized
    {lim : Limits} {P : Program} {d t k base : ℕ} {keep : ℕ → Prop}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {seed scale : ℤ}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (kind : ℕ → SelectorLowLocalRow) (left right : ℕ → Bool) (stride rank : ℕ → ℕ) :
    let dim := k+k
    let choices := fun i => let words := selectorLowLocalRowWords (kind i) (left i) (right i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    let count := fun i => ∏ j ∈ Finset.range i, choices j
    let rankA := A.arena
    let weightA := A.arena+A.capacity
    let rankB := A.arena+2*A.capacity
    let weightB := A.arena+3*A.capacity
    let keepArenaCells (z : ℕ) := keep z ∨ ¬ Outside A.input (5*dim) z ∨
      ¬ Outside A.ranks (4*dim) z ∨ ¬ Outside A.localWeights (4*dim) z ∨
      ¬ Outside A.descriptors (3*dim) z
    let stable (mem : ℕ → ℤ) := (∀ z, keep z → mem z = μ z) ∧
      ∀ i < dim, selectorLowSupportRecordLoaded (kind i) (left i) (right i) (stride i)
        (A.ranks+4*i) (A.localWeights+4*i) (A.descriptors+3*i) mem
    let args : List ℤ := [↑dim,↑A.input,↑A.scratch,↑A.ranks,↑A.localWeights,↑A.descriptors,
      ↑rankA,↑weightA,↑rankB,↑weightB,seed,↑((selectorLowPrivateBuffers weightA weightB dim).1),↑base,scale]
    d+4 < lim.depth → (lim.space : ℤ) ≤ lim.word → (5 : ℤ) ≤ lim.word →
    0 < A.capacity → (∀ i ≤ dim, count i ≤ A.capacity) →
    (∀ i < dim, ∀ j < 5,
      μ (A.input+5*i+j) = selectorLowSupportRowField (kind i) (left i) (right i) (stride i) j) →
    (∀ i < dim, (((selectorLowLocalRowWords (kind i) (left i) (right i)).length*stride i : ℕ) : ℤ)
      ≤ lim.word) →
    OracleWalshInitializedRange ready A.input (((5*dim : ℕ) : ℤ)) →
    (∀ j < count dim, (((base+rank j : ℕ) : ℤ)) ∈ ready) →
    (∀ mem, stable mem → mem rankA = seed → mem weightA = scale →
      ∃ fuel, Meets lim P C.schedule (d+2)
        [rankA,weightA,rankB,weightB,dim,A.descriptors,1] mem fuel
        (fun _ after => ∀ j < count dim,
          after ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ))) →
    Exec lim P d (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorLowCountedSupportGatherBody C.records C.count C.seed C.sparse) ⟨frame args,μ⟩ out t ready final := by
  intro dim choices count rankA weightA rankB weightB keepArenaCells stable args
    hDepth hSpace hSmall hCap hCounts hFields hStride hInput hRoot hSchedule h
  have hProtected z (hz : keepArenaCells z) : Outside A.arena (4*A.capacity) z := by
    apply A.keepArena z
    unfold keepArenaCells at hz
    tauto
  have hCongr (mem after : ℕ → ℤ) (hs : stable mem)
      (hFrame : ∀ z, keepArenaCells z → after z = mem z) : stable after := by
    refine ⟨fun z hz => (hFrame z (Or.inl hz)).trans (hs.1 z hz),?_⟩
    intro i hi
    refine loadedSupportRecord_congr (hs.2 i hi) ?_ ?_ ?_
    · intro j hj
      apply hFrame
      exact Or.inr (Or.inr (Or.inr (Or.inr (by unfold Outside; omega))))
    · intro j hj
      apply hFrame
      exact Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))
    · intro j hj
      apply hFrame
      exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold Outside; omega))))
  have hLocalLen (i : ℕ) : choices i ≤ 4 :=
    (selectorLowLocalSupportCount_le _ _).trans (selectorLowLocalRowWords_length_le _ _ _)
  have hChoiceFit (i : ℕ) (_ : i < dim) : (choices i : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (hLocalLen i)).trans (by omega)
  have hCountFit (i : ℕ) (hi : i ≤ dim) : (count i : ℤ) ≤ lim.word := by
    have hBound := hCounts i hi
    have hFit := A.arenaFit
    omega
  refine oracleLightSelectorLowCountedSupportGather_fromWindow_initialized C choices stable
    A.descriptorsFit hSpace (by omega) hChoiceFit hCountFit ?_ ?_ ?_ ?_ ?_ h ?_
  · intro mem hs i hi
    have hD := (hs.2 i hi).1
    exact ⟨by simpa [choices] using hD 0 (by change 0 < 3; decide),
      by simpa using hD 1 (by change 1 < 3; decide),by simpa using hD 2 (by change 2 < 3; decide)⟩
  · intro i hi mem after work hs hRun
    apply hCongr mem after.mem hs
    intro z hz
    have hVol : choices i * count i ≤ A.capacity := by
      simpa [count,Finset.prod_range_succ,mul_comm] using hCounts (i+1) (by omega)
    have hSep (y : ℕ) (hy : keepArenaCells y) :
        Outside (selectorLowPrivateBuffers rankA rankB i).2 (choices i*count i) y ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (choices i*count i) y := by
      have hOut := hProtected y hy
      rcases selectorLowPrivateBuffers_cases rankA rankB i with hr|hr <;>
        rcases selectorLowPrivateBuffers_cases weightA weightB i with hw|hw <;>
        simp only [hr,hw] <;> unfold Outside at * <;>
        dsimp only [rankA,rankB,weightA,weightB] at * <;> omega
    exact oracleLightSelectorLowSparseLayer_kept keepArenaCells C.hExtend hRun
      (fun _ _ => rfl) hSep z hz
  · dsimp [rankA,weightA]; omega
  · intro mem hs
    apply hCongr mem _ hs
    intro z hz
    have hOut := hProtected z hz
    have hR : z ≠ rankA := by unfold Outside at hOut; dsimp [rankA]; omega
    have hW : z ≠ weightA := by unfold Outside at hOut; dsimp [weightA]; omega
    rw [Function.update_of_ne hW,Function.update_of_ne hR]
  · intro initial after work hs hSeed hScale hRun hs' j hj
    obtain ⟨_,code,hCode,reference,_,hRef,_,hPost⟩ := hSchedule initial hs hSeed hScale
    rw [C.hSchedule,Option.some.injEq] at hCode
    subst code
    simp only [Finset.range_zero,Finset.prod_empty,Nat.cast_one] at hRun
    have hEq := (oracleNativeExec_unique hRun hRef).1
    subst reference
    rw [hPost j hj]
    simpa only [Nat.cast_add] using hRoot j hj
  · intro mid work hRun
    let frameKeep (z : ℕ) := keep z ∨ ¬ Outside A.input (5*dim) z
    have hKeepInput : ∀ i < dim, ∀ j < 5, frameKeep (A.input+5*i+j) := by
      intro i hi j hj
      exact Or.inr (by unfold Outside; omega)
    obtain ⟨final,hTrack,hLive,hCols,hRecords,hFrame⟩ := oracleLightSelectorLowSupportWindowRecords_initialized
      C kind left right stride frameKeep C.hRecords (by omega) hSpace hSmall A.inputFit A.scratchFit
      A.ranksFit A.weightsFit A.descriptorsFit A.ranksWeights A.scratchRanks A.scratchWeights
      A.scratchDescriptors A.descriptorsRanks A.descriptorsWeights hFields hKeepInput A.keepSupport
      A.keepScratch hStride hInput hRun
    exact ⟨final,hTrack,hLive,⟨fun z hz => hFrame z (Or.inl hz),hRecords⟩,hCols⟩

/-- The executable canonical job consumes its ordinary arena ABI.
Both the actual weight seed and coordinate-field outputs are authenticated
against the existing semantic theorems before the counted evaluator runs. -/
theorem oracleLightSelectorLowCanonicalJobSpec_initialized
    {lim : Limits} {P : Program} {d t M k base stride : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+7 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (SelectorLowCanonicalJobSpec.order i))))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity)
    (hSource : OracleWalshInitializedRange r q.src (((4*(k+k) : ℕ) : ℤ))) :
    let dim := k+k
    let row := fun i => if hi : i < dim then
      selectorLowOuterRow q.inside q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)
      else (SelectorLowLocalRow.insideNormal,false,false)
    let place := fun i => if hi : i < dim then
      selectorLowOuterWordPlace (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)*(2^M*stride) else 0
    let seed := (selectorLowPrivateChannelRank (q.normalRare side)).val*stride+q.degree
    let scale := (∏ i ∈ q.slot.val, if q.group.1 i then (-1 : ℤ) else 1)*q.channelFactor side
    let rank (i : ℕ) := if hi : i < q.terms then q.Offset side stride (q.outer ⟨i,hi⟩) else 0
    (∀ i < q.terms, (((base+rank i : ℕ) : ℤ)) ∈ r) →
    (∀ i < dim, (((selectorLowLocalRowWords (row i).1 (row i).2.1 (row i).2.2).length*place i : ℕ) : ℤ)
      ≤ lim.word) →
    (∀ mem, (∀ i < dim, selectorLowSupportRecordLoaded (row i).1 (row i).2.1 (row i).2.2
      (place i) (A.ranks+4*i) (A.localWeights+4*i) (A.descriptors+3*i) mem) →
      mem A.arena = (seed : ℤ) → mem (A.arena+A.capacity) = scale →
      ∃ fuel, Meets lim P C.schedule (d+4)
        [A.arena,A.arena+A.capacity,A.arena+2*A.capacity,A.arena+3*A.capacity,dim,A.descriptors,1] mem fuel
        (fun _ after => ∀ j < q.terms,
          after ((selectorLowPrivateBuffers A.arena (A.arena+2*A.capacity) dim).1+j) = (rank j : ℤ))) →
    Exec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top)
      ⟨frame (A.args q side base stride),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top)
      ⟨frame (A.args q side base stride),μ⟩ out t r final := by
  intro dim row place seed scale rank hRoots hPlace hSchedule h
  have hTable : (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ) ≤ lim.word := by omega
  have hN : (2^M*stride : ℕ) ≤ (4^k*3^k)*(2^M*stride) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hWidth : (((2^M*stride : ℕ) : ℤ)) ≤ lim.word :=
    (Int.ofNat_le.mpr hN).trans hTable
  obtain ⟨hFactor,_,_,_⟩ := selectorLowSharedDerivedSeeds_fit side q.channel hDegree hWidth
  have hData' : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (finSumFinEquiv.symm i))) := hData
  have hWeight := selectorLowWindowWeightSeed_meets (d := d+1) q.inside q.cap q.group q.slot
    C.hWeightSeed hSrc hSpace (by omega) hFactor hData'
  have hCoord := selectorLowCoordinateFlagsSchedule_meets (d := d+2) q.inside q.cap q.group q.slot
    C.hCoordinate C.hFlags C.hFlagLocal C.hFields C.hOpposite C.hNormal C.hCoordinateRow
    (by omega) hSrc A.flagsFit A.inputFit hSrcFlags A.flagsInput hSpace hSmall hTable hData'
  let choice (i : ℕ) := let words := selectorLowLocalRowWords (row i).1 (row i).2.1 (row i).2.2
    selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
  have hChoice (i : ℕ) (hi : i < dim) : choice i = q.choices i := by
    simp [choice,row,SelectorLowCanonicalJobSpec.choices,selectorLowOuterScheduleWords,dim,hi]
  have hCount (i : ℕ) (hi : i ≤ dim) :
      (∏ j ∈ Finset.range i, choice j) = selectorLowProductCount q.choices i := by
    rw [selectorLowProductCount_eq]
    exact Finset.prod_congr rfl fun j hj => hChoice j ((Finset.mem_range.mp hj).trans_le hi)
  have hPos (i : ℕ) (hi : i < dim) : 0 < q.choices i := by
    rw [← hChoice i hi]
    exact selectorLowLocalRowSupport_pos (row i).1 (row i).2.1 (row i).2.2
  have hCap (i : ℕ) (hi : i ≤ dim) : (∏ j ∈ Finset.range i, choice j) ≤ A.capacity := by
    rw [hCount i hi]
    exact (selectorLowProductCount_monoOn q.choices hPos hi le_rfl).trans hTerms
  have hCapPos : 0 < A.capacity := by
    have hp := hCap 0 (Nat.zero_le dim)
    exact Nat.succ_le_iff.mp (by simpa using hp)
  refine oracleLightSelectorLowCanonicalGather_initialized C h (by change (0 : ℤ) ≤ k; positivity)
    (by simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs,frame,dim,Nat.cast_mul,Nat.cast_add,two_mul]
      using hSource) ?_
  intro seeded mid after seedTime coordTime work live hKeep hSeedRun hCoordRun hFieldsLive actualArgs hRun
  obtain ⟨body,hwCode,refSeed,_,hWRef,_,hWPost⟩ := hWeight
  rw [C.hWeightSeed,Option.some.injEq] at hwCode
  subst body
  have hSeedRun' : Exec lim P (d+1) selectorLowWeightSeedBody
      ⟨frame [q.src,((k+k : ℕ) : ℤ),q.channelFactor side],μ⟩ seeded seedTime := by
    simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs,frame,Nat.cast_add,two_mul] using hSeedRun
  have hSeedEq := (oracleNativeExec_unique hSeedRun' hWRef).1
  subst refSeed
  have hScale : seeded.loc 0 = scale := hWPost.1
  obtain ⟨body,hcCode,refCoord,_,hCRef,_,hCPost⟩ := hCoord
  rw [C.hCoordinate,Option.some.injEq] at hcCode
  subst body
  have hCoordEq := (oracleNativeExec_unique hCoordRun hCRef).1
  subst refCoord
  have hFields (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 5) :
      mid.mem (A.input+5*i+j) = selectorLowSupportRowField (row i).1 (row i).2.1 (row i).2.2 (place i) j := by
    simpa [row,place,dim,hi,SelectorLowCanonicalJobSpec.order] using hCPost.1 ⟨i,hi⟩ j hj
  refine oracleLightSelectorLowCountedSupportGather_fromArena_initialized C A
    (fun i => (row i).1) (fun i => (row i).2.1) (fun i => (row i).2.2) place rank
    (by omega) hSpace hSmall hCapPos hCap hFields hPlace ?_ ?_ ?_ ?_
  · simpa [SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs,frame,Nat.cast_mul,Nat.cast_add,dim]
      using hFieldsLive
  · intro j hj
    change j < ∏ x ∈ Finset.range dim, choice x at hj
    rw [hCount dim le_rfl] at hj
    exact hKeep (hRoots j hj)
  · intro mem hs hSeed hScale'
    obtain ⟨fuel,hProof⟩ := hSchedule mem hs.2 hSeed (hScale'.trans hScale)
    exact ⟨fuel,hProof.mono le_rfl (fun _ _ h j hj => h j (by
      change j < ∏ x ∈ Finset.range dim, choice x at hj
      rw [hCount dim le_rfl] at hj
      exact hj))⟩
  · simpa [actualArgs,SelectorLowCanonicalJobArena.args,selectorLowSharedDerivedSeedJobArgs,
      frame,dim,seed,hScale,Nat.cast_mul,Nat.cast_add] using hRun

/-- The canonical arena and checked step bounds provide the schedule
value proof required by the initialized canonical job. -/
theorem oracleLightCanonicalJobSchedule_meets
    {lim : Limits} {P : Program} {d M k base stride : ℕ} {μ : ℕ → ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+1 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity) :
    let dim := k+k
    let row := fun i => if hi : i < dim then
      selectorLowOuterRow q.inside q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)
      else (SelectorLowLocalRow.insideNormal,false,false)
    let place := fun i => if hi : i < dim then
      selectorLowOuterWordPlace (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)*(2^M*stride) else 0
    let seed := (selectorLowPrivateChannelRank (q.normalRare side)).val*stride+q.degree
    let scale := (∏ i ∈ q.slot.val, if q.group.1 i then (-1 : ℤ) else 1)*q.channelFactor side
    let rank (i : ℕ) := if hi : i < q.terms then q.Offset side stride (q.outer ⟨i,hi⟩) else 0
    (∀ i < dim, selectorLowSupportRecordLoaded (row i).1 (row i).2.1 (row i).2.2 (place i)
      (A.ranks+4*i) (A.localWeights+4*i) (A.descriptors+3*i) μ) →
    μ A.arena = (seed : ℤ) → μ (A.arena+A.capacity) = scale →
    ∃ fuel, Meets lim P C.schedule d
      [A.arena,A.arena+A.capacity,A.arena+2*A.capacity,A.arena+3*A.capacity,dim,A.descriptors,1] μ fuel
      (fun _ after => ∀ j < q.terms,
        after ((selectorLowPrivateBuffers A.arena (A.arena+2*A.capacity) dim).1+j) = (rank j : ℤ)) := by
  intro dim row place seed scale rank hRecords hSeed hScale
  let protect (z : ℕ) := (keep z ∨ ¬ Outside A.input (5*dim) z) ∨
    ¬ Outside A.ranks (4*dim) z ∨ ¬ Outside A.localWeights (4*dim) z ∨
    ¬ Outside A.descriptors (3*dim) z
  have hPos (i : ℕ) (hi : i < dim) : 0 < q.choices i := by
    have hi' : i < k+k := hi
    let r := selectorLowOuterRow q.inside q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)
    simpa only [SelectorLowCanonicalJobSpec.choices,selectorLowOuterScheduleWords,dif_pos hi']
      using selectorLowLocalRowSupport_pos r.1 r.2.1 r.2.2
  obtain ⟨hBuffers,hOutSep,hInSep,hKeepSep⟩ :=
    selectorLowSparseContiguousBuffers q.choices protect hPos hTerms A.arenaFit A.keepArena
  have hChoiceLen (i : ℕ) (hi : i < dim) : q.choices i ≤ 4 := by
    have hi' : i < k+k := hi
    let r := selectorLowOuterRow q.inside q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order ⟨i,hi⟩)
    simpa only [SelectorLowCanonicalJobSpec.choices,selectorLowOuterScheduleWords,dif_pos hi'] using
      (selectorLowLocalSupportCount_le (fun j => (selectorLowLocalRowWords r.1 r.2.1 r.2.2)[j]?.getD 0) _).trans
        (selectorLowLocalRowWords_length_le r.1 r.2.1 r.2.2)
  have hCount (i : ℕ) (hi : i ≤ dim) : (selectorLowProductCount q.choices i : ℤ) ≤ lim.word := by
    have hh := (selectorLowProductCount_monoOn q.choices hPos hi le_rfl).trans hTerms
    have hf := A.arenaFit
    omega
  have hChoices (i : ℕ) (hi : i < dim) : (q.choices i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hChoiceLen i hi)).trans (by omega)
  have hLocal (i : ℕ) (hi : i < dim) :
      (A.ranks+4*i)+q.choices i ≤ lim.space ∧ (A.localWeights+4*i)+q.choices i ≤ lim.space := by
    have hn := hChoiceLen i hi
    have hr := A.ranksFit
    have hw := A.weightsFit
    dsimp [dim] at hi
    omega
  have hDescKeep (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 3) : protect (A.descriptors+3*i+j) :=
    Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))
  have hLocalKeep (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < q.choices i) :
      protect (A.ranks+4*i+j) ∧ protect (A.localWeights+4*i+j) := by
    have hn := hChoiceLen i hi
    exact ⟨Or.inr (Or.inl (by unfold Outside; omega)),Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))⟩
  have hData (i : Fin dim) :
      let r := selectorLowOuterRow q.inside q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (A.ranks+4*i.val) (A.localWeights+4*i.val) (A.descriptors+3*i.val) μ := by
    simpa [row,i.isLt] using hRecords i.val i.isLt
  have hTable : (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ) ≤ lim.word := by omega
  have hWidthNat : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_left _ (by positivity)
  have hWidth : (((2^M*stride : ℕ) : ℤ)) ≤ lim.word := (Int.ofNat_le.mpr hWidthNat).trans hTable
  obtain ⟨hFactor,_,_,_⟩ := selectorLowSharedDerivedSeeds_fit side q.channel hDegree hWidth
  have hValues := selectorLowCanonicalSteps_wordFits (degree := q.degree) (q.normalRare side)
    (q.channelFactor side) SelectorLowCanonicalJobSpec.order q.inside q.cap q.group q.slot hDegree hTable hFactor
  have hDim : ((k+k : ℕ) : ℤ) ≤ lim.word := by have := A.descriptorsFit; omega
  have hSchedule := selectorLowSparseOuterSchedule_meets (stride := stride) (degree := q.degree)
    (q.normalRare side) (q.channelFactor side) SelectorLowCanonicalJobSpec.order q.inside q.cap q.group q.slot
    (fun i => A.ranks+4*i) (fun i => A.localWeights+4*i) protect C.hSchedule C.hLayer C.hExtend
    hDepth hSpace (by omega) hDim A.descriptorsFit hCount hChoices hData hDescKeep hSeed hScale
    hBuffers hOutSep hInSep hKeepSep hLocal hLocalKeep hValues
  exact ⟨_,hSchedule.mono le_rfl (fun _ _ h j hj => by
    have hv := (h.2.1 j hj).1
    simp only [rank,dif_pos hj,SelectorLowCanonicalJobSpec.Offset,
      SelectorLowCanonicalJobSpec.outer,dim] at hv ⊢
    split at hv
    · exact hv
    · rename_i hbad
      exact (hbad hj).elim)⟩

/-- The native canonical coefficient job is fully instantiated by its
serialized request and the live root and coordinate regions. -/
theorem oracleLightSelectorLowCanonicalJobSpec_closed_initialized
    {lim : Limits} {P : Program} {d t M k base stride : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+7 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (SelectorLowCanonicalJobSpec.order i))))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity)
    (hSource : OracleWalshInitializedRange r q.src (((4*(k+k) : ℕ) : ℤ)))
    (hRoots : ∀ i : Fin q.terms, (((base+q.Offset side stride (q.outer i) : ℕ) : ℤ)) ∈ r)
    (h : Exec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top)
      ⟨frame (A.args q side base stride),μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowDerivedSeedGatherBody C.rankSeed C.weightSeed C.top)
      ⟨frame (A.args q side base stride),μ⟩ out t r final := by
  have hTable : (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ) ≤ lim.word := by omega
  refine oracleLightSelectorLowCanonicalJobSpec_initialized C A q side hSpace hSmall hDepth
    hBase hSrc hSrcFlags hData hDegree hTerms hSource ?_ ?_
    (fun mem => oracleLightCanonicalJobSchedule_meets (d := d+4) (μ := mem) C A q side hSpace hSmall
      (by omega) hBase hDegree hTerms) h
  · intro i hi
    simpa only [dif_pos hi] using hRoots ⟨i,hi⟩
  · intro i hi
    let coord := SelectorLowCanonicalJobSpec.order ⟨i,hi⟩
    have hRadix := (selectorLowOuterRow_exact q.inside q.cap q.group q.slot coord).1
    have hRadixPlace : coord.elim (fun _ => 4) (fun _ => 3)*selectorLowOuterWordPlace coord ≤ 4^k*3^k := by
      cases coord with
      | inl j =>
        change 4*(4^(k-1-j.val)*3^k) ≤ 4^k*3^k
        rw [← Nat.mul_assoc,Nat.mul_comm 4 (4^(k-1-j.val)),← pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      | inr j =>
        change 3*3^(k-1-j.val) ≤ 4^k*3^k
        rw [Nat.mul_comm 3,← pow_succ]
        exact (Nat.pow_le_pow_right (by decide) (show k-1-j.val+1 ≤ k by omega)).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
    have hLocal : _ ≤ (4^k*3^k)*(2^M*stride) := Nat.mul_le_mul_right (2^M*stride) hRadixPlace
    exact (Int.ofNat_le.mpr (by
      simpa only [dif_pos hi,← Nat.mul_assoc,coord,hRadix] using hLocal)).trans hTable

/-- The native shared-root row loader runs the fully checked canonical job
and writes its initialized compact operand coefficient. -/
theorem oracleLightSelectorLowCanonicalSharedRootJobSpec_initialized
    {lim : Limits} {P : Program} {d t M k base stride context row dst : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} {keep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDepth : d+8 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (SelectorLowCanonicalJobSpec.order i))))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity)
    (hSource : OracleWalshInitializedRange r q.src (((4*(k+k) : ℕ) : ℤ)))
    (hRoots : ∀ i : Fin q.terms, (((base+q.Offset side stride (q.outer i) : ℕ) : ℤ)) ∈ r)
    (hRow : Seg μ (context+19*row) (A.args q side base stride))
    (hContext : OracleWalshInitializedRange r (((context+19*row : ℕ) : ℤ)) 19)
    (h : Exec lim P d (selectorLowSharedRootJobBody C.derived) ⟨frame [context,row,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSharedRootJobBody C.derived)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ (dst : ℤ) ∈ ready := by
  refine oracleLightSelectorLowSharedRootJob_initialized C.hDerived hContext h ?_
  intro after work hRun
  rw [selectorLowSharedRootJobArgs_of_seg (by rfl) hRow] at hRun ⊢
  exact oracleLightSelectorLowCanonicalJobSpec_closed_initialized C A q side hSpace hSmall
    (by omega) hBase hSrc hSrcFlags hData hDegree hTerms hSource hRoots hRun

/-- Sweep the native packed block loop, exposing the authenticated request
index and destination pointer to each executed call. -/
theorem oracleLightSelectorLowOuterBlocksIndexed_initialized
    {lim : Limits} {P : Program} {d t pBlock context dst : ℕ} {a b : State} {r : Set ℤ} {block : Stmt}
    {remaining : ℕ} (width : ℤ)
    (inv : (ℕ → ℤ) → Prop)
    (hBlock : P[pBlock]? = some block)
    (h : Exec lim P d (selectorLowOuterBlocksBody pBlock) a b t)
    (hCount : a.loc 2 = (remaining : ℤ)) (hIndex : a.loc 4 = 0)
    (hContext : a.loc 0 = (context : ℤ)) (hDst : a.loc 1 = (dst : ℤ)) (hStepWidth : a.loc 3 = width) (hInv : inv a.mem)
    (hNext : ∀ (before after : State) work live,
      r ⊆ live → inv before.mem →
      ∀ j < remaining, before.loc 0 = (context : ℤ) → before.loc 4 = (j : ℤ) →
      before.loc 1 = (dst : ℤ)+(j : ℤ)*width →
      Exec lim P (d+1) block ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) block
        ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work live ready ∧
        OracleWalshInitializedRange ready (before.loc 1) width ∧ inv after.mem) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pBlock) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) ((remaining : ℤ)*width) ∧ inv b.mem := by
  suffices aux : ∀ work code start finish (known : Set ℤ) (left : ℕ),
      Exec lim P d code start finish work → code = selectorLowOuterBlocksBody pBlock →
      r ⊆ known → start.loc 2 = (left : ℤ) → start.loc 3 = width → inv start.mem →
      left ≤ remaining → start.loc 0 = (context : ℤ) → start.loc 4 = ((remaining-left : ℕ) : ℤ) →
      start.loc 1 = (dst : ℤ)+((remaining-left : ℕ) : ℤ)*width →
      ∃ ready, OracleNativeInitializedExec lim P d code start finish work known ready ∧
        OracleWalshInitializedRange ready (start.loc 1) ((left : ℤ)*width) ∧ inv finish.mem by
    exact aux t _ a b r remaining h rfl Set.Subset.rfl hCount hStepWidth hInv le_rfl hContext
      (by simpa using hIndex) (by simpa using hDst)
  clear h hCount hStepWidth hInv hIndex hContext hDst
  intro work code start finish known left hExec hCode hKeep hLeft hW hStable hBound hCtx hIdx hOut
  unfold selectorLowOuterBlocksBody at hCode
  induction hExec generalizing known left with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hL : left = 0 := by simp only [Cond.Holds,Expr.val,hLeft] at hc; omega
    subst left
    exact ⟨known,.whileFalse hs hc (by trivial),by intro i hi hI; simp at hI; omega,hStable⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hL : 0 < left := by simpa [Cond.Holds,Expr.val,hLeft] using hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
    cases hRound with | seq hCall hTail =>
    cases hCall with | @call _ _ next _ _ _ _ cost hArgs hCode hDep hRun =>
    rw [hBlock,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨live,hTrack,hThis,hFrame⟩ := hNext start next cost known hKeep hStable (remaining-(n+1)) (by omega) hCtx hIdx hOut
      (by simpa [Expr.val] using hRun)
    cases hTail with | seq hShift hTail =>
    cases hShift with | set hShift =>
    cases hTail with | seq hDec hIndexStep =>
    cases hDec with | set hDec =>
    cases hIndexStep with | set hIndexStep =>
    obtain ⟨ready,hTail,hRemaining,hInv'⟩ := ih hNext live n rfl (hKeep.trans hTrack.keeps)
      (by simp [Expr.val,Op.eval,hLeft]) (by simp [Function.update_of_ne,hW]) hFrame (by omega)
      (by simpa [Function.update_of_ne] using hCtx)
      (by
        have he : ((remaining-n : ℕ) : ℤ) = ((remaining-(n+1) : ℕ) : ℤ)+1 := by omega
        simp [Expr.val,Op.eval,Function.update_of_ne,hIdx,he])
      (by
        have he : ((remaining-n : ℕ) : ℤ) = ((remaining-(n+1) : ℕ) : ℤ)+1 := by omega
        simp [Expr.val,Op.eval,Function.update_of_ne,hOut,hW,he,add_mul,add_assoc])
    refine ⟨ready,.whileTrue hs hc (by trivial)
      (.seq (.call (σ' := next) hArgs (by simp [OracleNativeExpressionReads]) hBlock hDep ?_)
        (.seq (.set hShift (by trivial)) (.seq (.set hDec (by trivial)) (.set hIndexStep (by trivial)))))
      hTail,?_,hInv'⟩
    · simpa [Expr.val] using hTrack
    · intro i hi hI
      by_cases hSmall : i < width
      · exact hTail.keeps (hThis i hi hSmall)
      · have hRest : i-width < (n : ℤ)*width := by
          push_cast at hI
          rw [add_mul,one_mul] at hI
          omega
        have hCell := hRemaining (i-width) (by omega) hRest
        have hBase : start.loc 1+width+(i-width) = start.loc 1+i := by omega
        simpa [Expr.val,Op.eval,hW,hBase] using hCell
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The semantic shared-root row proof supplies the memory frame for
the native sweep. The frame follows the actual execution by determinism. -/
theorem oracleLightSelectorLowCanonicalSharedRootJob_memFrame
    {lim : Limits} {P : Program} {d t M k base stride context row dst pJob : ℕ}
    {μ : ℕ → ℤ} {out : State} {keep stableKeep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (q : SelectorLowCanonicalJobSpec M k) (side : Bool)
    (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (hEntry : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hDepth : d+8 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : q.src+4*(k+k) ≤ lim.space) (hSrcFlags : Apart q.src (4*(k+k)) A.flags (4*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (q.src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside q.cap q.group q.slot
        (SelectorLowCanonicalJobSpec.order i))))
    (hRows : context+19*row+19 ≤ lim.space) (hDst : dst < lim.space)
    (hKeepDst : ¬ stableKeep dst) (hProtected : ∀ z, stableKeep z → keep z)
    (hRoots : SelectorLowSharedRootsLoaded side raw opposite base stride μ)
    (hOpp : lowRunPrivateOpposite side q.channel = opposite)
    (hRootKeep : ∀ outer, keep (base+q.Offset side stride outer))
    (hDegree : q.degree < stride) (hTerms : q.terms ≤ A.capacity) (hSum : q.SumFits lim side raw)
    (hRow : Seg μ (context+19*row) (A.args q side base stride))
    (h : Exec lim P d (selectorLowSharedRootJobBody C.derived)
      ⟨frame [context,row,dst],μ⟩ out t) :
    out.mem dst = q.value side raw ∧ ∀ z, stableKeep z → out.mem z = μ z := by
  have hGather := selectorLowCanonicalJobSpec_meets (d := d+1) C A q side raw opposite
    hRoots hOpp hSpace (by omega) (by omega) hBase hSrc hSrcFlags hData hRootKeep
    hDegree hTerms hSum hRow
  have hMeet := selectorLowSharedRootJob_meets (dst := dst) stableKeep hEntry (by omega) hRows hDst
    hSpace hSmall (q.valueFits hSum) hKeepDst
    (hGather.mono le_rfl (fun _ _ hp => ⟨hp.1,fun z hz => hp.2 z (hProtected z hz)⟩))
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hMeet
  rw [hEntry,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

/-- Execute the packed shared-root request schedule. Each actual job loads
its own row and initializes one new compact coefficient slot. -/
theorem oracleLightSelectorLowCanonicalSharedRootJobs_closed_initialized
    {lim : Limits} {P : Program} {d t M k base stride context count dst pJob : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {keep stableKeep : ℕ → Prop}
    (C : SelectorLowCanonicalJobCode P) (A : SelectorLowCanonicalJobArena lim k keep)
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (side : Bool)
    (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hDepth : d+9 < lim.depth) (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hDegree : ∀ i, (request i).degree < stride) (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSource : ∀ i, OracleWalshInitializedRange r (request i).src (((4*(k+k) : ℕ) : ℤ)))
    (hRoots : ∀ (j : Fin count) (i : Fin (request j).terms),
      (((base+(request j).Offset side stride ((request j).outer i) : ℕ) : ℤ)) ∈ r)
    (hContext : ∀ j : Fin count, OracleWalshInitializedRange r (((context+19*j.val : ℕ) : ℤ)) 19)
    (hData : ∀ (j : Fin count) (i : Fin (k+k)), Seg μ ((request j).src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request j).inside
        (request j).cap (request j).group (request j).slot (SelectorLowCanonicalJobSpec.order i))))
    (hRow : ∀ j : Fin count, Seg μ (context+19*j.val) (A.args (request j) side base stride))
    (hSourceKeep : ∀ (j : Fin count) b, b < 4*(k+k) → stableKeep ((request j).src+b))
    (hRowKeep : ∀ (j : Fin count) b, b < 19 → stableKeep (context+19*j.val+b))
    (hLoaded : SelectorLowSharedRootsLoaded side raw opposite base stride μ)
    (hOpp : ∀ i, lowRunPrivateOpposite side (request i).channel = opposite)
    (hSum : ∀ i, (request i).SumFits lim side raw)
    (hProtectRoot : ∀ z, base ≤ z → z < base+(4^k*3^k)*(2^M*stride) → stableKeep z)
    (hProtected : ∀ z, stableKeep z → keep z)
    (hKeepDst : ∀ j < count, ¬ stableKeep (dst+j))
    (hContextFit : context+19*count ≤ lim.space) (hDstFit : dst+count ≤ lim.space)
    (h : Exec lim P d (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,dst,count,1,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,dst,count,1,0],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst count ∧ ∀ z, stableKeep z → out.mem z = μ z := by
  let stable := fun (mem : ℕ → ℤ) => ∀ z, stableKeep z → mem z = μ z
  have hSweep := oracleLightSelectorLowOuterBlocksIndexed_initialized (r := r) (remaining := count)
    (context := context) (dst := dst) 1 stable hJob h (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (fun _ _ => rfl)
  obtain ⟨ready,hRun,hRange,hStable⟩ := hSweep (by
    intro before after work live hLive hStable j hj hCtx hIdx hDst hRun
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hArgs : [before.loc 0,before.loc 4,before.loc 1] = [(context : ℤ),↑j,↑(dst+j)] := by
      simp [hCtx,hIdx,hDst,Nat.cast_add]
    rw [hArgs] at hRun
    have hData' (a : Fin (k+k)) : Seg before.mem (q.src+4*a.val)
        (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource q.inside
          q.cap q.group q.slot (SelectorLowCanonicalJobSpec.order a))) := by
      intro b hb
      have hb' : b < 4 := hb
      have ha := a.isLt
      have hKeep := hStable _ (hSourceKeep i (4*a.val+b) (by omega))
      rw [← Nat.add_assoc] at hKeep
      exact hKeep.trans (hData i a b hb)
    have hRow' : Seg before.mem (context+19*j) (A.args q side base stride) := by
      intro b hb
      have hb' : b < 19 := hb
      exact (hStable _ (hRowKeep i b hb')).trans (hRow i b hb)
    obtain ⟨next,hTrack,hCell⟩ := oracleLightSelectorLowCanonicalSharedRootJobSpec_initialized
      C A q side hSpace (by omega) (by omega) hBase (hSrc i) (hSrcFlags i) hData' (hDegree i) (hTerms i)
      (fun z hz hl => hLive (hSource i z hz hl)) (fun a => hLive (hRoots i a)) hRow'
      (fun z hz hl => hLive (hContext i z hz hl)) hRun
    have hLoaded' := hLoaded.frame (fun z hL hU => hStable z (hProtectRoot z hL hU))
    have hRootKeep (word : LowRunOuterLetters k) : keep (base+q.Offset side stride word) := by
      have hoff := selectorLowRootWindowOffset_lt (q.normalRare side) (hDegree i)
        (selectorLowOuterWordRank word).isLt
      exact hProtected _ (hProtectRoot _ (Nat.le_add_right ..) (Nat.add_lt_add_left hoff base))
    have hFrame := oracleLightSelectorLowCanonicalSharedRootJob_memFrame C A q side raw opposite
      hJob hSpace hSmall (by omega) hBase (hSrc i) (hSrcFlags i) hData' (by omega) (by omega)
      (hKeepDst j hj) hProtected hLoaded' (hOpp i) hRootKeep (hDegree i) (hTerms i) (hSum i) hRow' hRun
    refine ⟨next,by rwa [hArgs],?_,fun z hz => (hFrame.2 z hz).trans (hStable z hz)⟩
    intro z hz hlt
    have hz0 : z = 0 := by omega
    simpa [hz0,hDst,Nat.cast_add] using hCell)
  exact ⟨ready,hRun,by simpa [frame] using hRange,hStable⟩

/-- The one-time root producer and the closed coefficient sweep execute
as the native shared-root batch, with the same charged running time as
the semantic batch proof. -/
theorem oracleLightSelectorLowCanonicalSharedRootsBatch_initialized
    {lim : Limits} {P : Program}
    {d t entry pBins pJobs pJob context base stride jobs dst count binTime M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {bins : Stmt}
    (side : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (C : SelectorLowCanonicalJobCode P) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (keep : ℕ → Prop)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pJobs))
    (hBins : P[pBins]? = some bins)
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody C.derived))
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hBinsSem : Meets lim P pBins (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ binTime
      (fun _ out => SelectorLowSharedRootsLoaded side raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z))
    (hBinsLive : ∀ mid work,
      Exec lim P (d+1) bins
        ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) bins
        ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid work live ready ∧
        OracleWalshInitializedRange ready base (((4^k*3^k)*(2^M*stride) : ℕ) : ℤ))
    (hOpp : ∀ i, lowRunPrivateOpposite side (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim side raw)
    (hSrc : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hSourceLive : ∀ i, OracleWalshInitializedRange live (request i).src (((4*(k+k) : ℕ) : ℤ)))
    (hRecordLive : ∀ i : Fin count, OracleWalshInitializedRange live (((jobs+19*i.val : ℕ) : ℤ)) 19)
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) side base stride))
    (h : Exec lim P d (selectorLowSharedRootsBatchBody pBins pJobs)
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSharedRootsBatchBody pBins pJobs)
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count],μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready dst count ∧
      t ≤ binTime+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40 ∧
      (∀ i : Fin count, out.mem (dst+i.val) = (request i).value side raw) ∧
      SelectorLowSharedRootsLoaded side raw opposite base stride out.mem ∧
      ∀ z, keep z → out.mem z = μ z := by
  have hSem := selectorLowSharedCanonicalBatch_meets side raw opposite C request keep A he hJobs hJob
    hDepth hSpace hSmall hJobsFit hDst hRoot hRootDst hKeepDst hBinsSem hOpp hDegree hTerms hSum
    hSrc hSrcFlags hSourceKeep hRecordKeep hData hRow
  obtain ⟨batch,hBatch,reference,spent,hRef,hTime,hResult⟩ := hSem
  rw [he,Option.some.injEq] at hBatch
  subst batch
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  unfold selectorLowSharedRootsBatchBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ firstTime hFirstArgs hFirstCode hFirstDep hFirst =>
  rw [hBins,Option.some.injEq] at hFirstCode
  cases hFirstCode
  have hFirst' : Exec lim P (d+1) bins
      ⟨frame [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0],μ⟩ mid firstTime := by
    simpa [frame,Expr.val] using hFirst
  obtain ⟨rootLive,hRootRun,hRootLive⟩ := hBinsLive mid firstTime hFirst'
  obtain ⟨binCode,hBinCode,binRef,_,hBinRef,_,hBinPost⟩ := hBinsSem
  rw [hBins,Option.some.injEq] at hBinCode
  subst binCode
  have hBinEq := (oracleNativeExec_unique hBinRef hFirst').1
  subst binRef
  cases hSecond with | @call _ _ after _ _ _ _ secondTime hSecondArgs hSecondCode hSecondDep hSecond =>
  rw [hJobs,Option.some.injEq] at hSecondCode
  cases hSecondCode
  have hSecond' : Exec lim P (d+1) (selectorLowOuterBlocksBody pJob)
      ⟨frame [jobs,dst,count,1,0],mid.mem⟩ after secondTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hSecond
  let protect (z : ℕ) := keep z ∨ base ≤ z ∧ z < base+(4^k*3^k)*(2^M*stride)
  have hProtected : ∀ z, protect z →
      selectorLowCanonicalBatchKeep keep base ((4^k*3^k)*(2^M*stride)) dst count z :=
    fun _ hz => hz.elim Or.inl (fun hh => Or.inr (Or.inl hh))
  have hNewDst : ∀ j < count, ¬ protect (dst+j) := by
    intro j hj hp
    rcases hp with hp | hp
    · exact hKeepDst j hj hp
    · unfold Apart at hRootDst
      omega
  have hData' (i : Fin count) (j : Fin (k+k)) : Seg mid.mem ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))) := by
    intro z hz
    have hz' : z < 4 := hz
    have hj := j.isLt
    rw [Nat.add_assoc,hBinPost.2 _ (hSourceKeep i (4*j.val+z) (by omega)),← Nat.add_assoc]
    exact hData i j z hz
  have hRow' (i : Fin count) : Seg mid.mem (jobs+19*i.val) (A.args (request i) side base stride) := by
    intro z hz
    exact (hBinPost.2 _ (hRecordKeep i z hz)).trans (hRow i z hz)
  have hRootCells (j : Fin count) (i : Fin (request j).terms) :
      (((base+(request j).Offset side stride ((request j).outer i) : ℕ) : ℤ)) ∈ rootLive := by
    have hOff := selectorLowRootWindowOffset_lt ((request j).normalRare side) (hDegree j)
      (selectorLowOuterWordRank ((request j).outer i)).isLt
    simpa only [Nat.cast_add] using hRootLive ((request j).Offset side stride ((request j).outer i))
      (by positivity) (by exact_mod_cast hOff)
  obtain ⟨ready,hJobsRun,hReady,_⟩ := oracleLightSelectorLowCanonicalSharedRootJobs_closed_initialized
    C A request side raw opposite hJob hSpace hSmall (by omega) hRoot hSrc hSrcFlags hDegree hTerms
    (fun i z hz hl => hRootRun.keeps (hSourceLive i z hz hl)) hRootCells
    (fun i z hz hl => hRootRun.keeps (hRecordLive i z hz hl)) hData' hRow'
    (fun i j hj => Or.inl (hSourceKeep i j hj)) (fun i j hj => Or.inl (hRecordKeep i j hj))
    hBinPost.1 hOpp hSum (fun _ hL hU => Or.inr ⟨hL,hU⟩) hProtected hNewDst hJobsFit hDst hSecond'
  refine ⟨ready,.seq (r' := rootLive)
    (.call (σ' := mid) hFirstArgs (by simp [OracleNativeExpressionReads]) hBins hFirstDep ?_)
    (.call (σ' := after) hSecondArgs (by simp [OracleNativeExpressionReads]) hJobs hSecondDep ?_),
      hReady,hTime,hResult⟩
  · simpa [frame,Expr.val] using hRootRun
  · simpa [frame,Expr.val,Function.update_of_ne] using hJobsRun

end APSPResearch

end

/-! ### merged from `SelectorLowPackedChannelRecords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowOppositeFactorPrefix (rare : ℕ → Bool) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, if rare i then 1 else 2

private theorem selectorLowOppositeFactorPrefix_le (rare : ℕ → Bool) (n : ℕ) :
    selectorLowOppositeFactorPrefix rare n ≤ 2^n := by
  calc
    selectorLowOppositeFactorPrefix rare n ≤ ∏ _ ∈ Finset.range n, (2 : ℕ) := by
      unfold selectorLowOppositeFactorPrefix
      apply Finset.prod_le_prod'
      intro i _
      cases rare i <;> decide
    _ = _ := by simp

private theorem selectorLowOppositeFactorPrefix_exact {M : ℕ} (rare : ℕ → Bool) :
    ((selectorLowOppositeFactorPrefix rare M : ℕ) : ℤ) =
      (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter (fun i => ¬ rare i.val)).card := by
  unfold selectorLowOppositeFactorPrefix
  rw [Nat.cast_prod,← Fin.prod_univ_eq_prod_range]
  simp only [Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one]
  simp_rw [show ∀ i : Fin M, (if rare i.val then (1 : ℤ) else 2) =
    (if ¬ rare i.val then 2 else 1) by intro i; split <;> simp_all]
  rw [Finset.prod_ite]
  simp

/-- Compute the common-opposite scale from its packed Horner word.
The scan subtracts each set high bit, or doubles the scale for an
unset bit. It never writes memory. ABI `[packed,dim,powers]`. -/
def selectorLowPackedOppositeFactorBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.set 5 (M (v 2 +' (v 1 -' (v 4 +' k 1)))) ;;
      .ite (v 0 <' v 5) (.set 3 (k 2 *' v 3)) (.set 0 (v 0 -' v 5))) ;;
  .set 0 (v 3)

def selectorLowPackedOppositeFactorTime (dim : ℕ) : ℕ := 55*dim+30

set_option maxHeartbeats 1000000 in
theorem selectorLowPackedOppositeFactor_meets {lim : Limits} {P : Program}
    {d entry dim powers : ℕ} {μ : ℕ → ℤ} (rare : ℕ → Bool)
    (he : P[entry]? = some selectorLowPackedOppositeFactorBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hPow : powers+dim ≤ lim.space) (hBound : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i<dim, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [((selectorLowPackedCoordinateLane rare dim : ℕ) : ℤ),dim,powers] μ
      (selectorLowPackedOppositeFactorTime dim) (fun ret out =>
        ret=(2 : ℤ)^((Finset.univ : Finset (Fin dim)).filter (fun i => ¬ rare i.val)).card ∧ out=μ) := by
  let suffix (j : ℕ) := selectorLowPackedCoordinateLane (fun i => rare (j+i)) (dim-j)
  let pref := selectorLowOppositeFactorPrefix rare
  let args (j : ℕ) (last : ℤ) : List ℤ := [suffix j,dim,powers,pref j,j,last]
  let Inv (j : ℕ) (σ : State) := ∃ (last : ℤ), σ = ⟨frame (args j last),μ⟩
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  have hFit (j : ℕ) (hj : j≤dim) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hBound
  have hPrefix (j : ℕ) (hj : j≤dim) : (pref j : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowOppositeFactorPrefix_le rare j)).trans (hFit j hj)
  apply Meets.of_body he
  unfold selectorLowPackedOppositeFactorBody selectorLowPackedOppositeFactorTime
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := 55*dim+10)
    (Ends.for (Q := Inv dim) Inv dim 45 ?_ ?_ ?_ ?_ hDim ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [update_frame_setLocal]
    have hFrame := frame_append_zeros
      [((selectorLowPackedCoordinateLane rare dim : ℕ) : ℤ),(dim : ℤ),(powers : ℤ),1,0] 1
    exact congrArg (fun s => State.mk s μ) (by
      simpa [args,suffix,pref,selectorLowOppositeFactorPrefix,setLocal] using hFrame.symm)
  · intro j σ hj _ hInv
    obtain ⟨last,rfl⟩ := hInv
    let exp := dim-(j+1)
    let threshold := 2^exp
    have hExp : exp < dim := by dsimp [exp]; omega
    have hRem : suffix (j+1) < threshold := selectorLowPackedCoordinateLane_lt _ _
    have hTail : suffix j = (if rare j then threshold+suffix (j+1) else suffix (j+1)) := by
      have hLen : dim-j = exp+1 := by dsimp [exp]; omega
      unfold suffix
      rw [hLen,selectorLowPackedCoordinateLane_cons]
      simp only [Nat.add_zero]
      have heq : (fun i => rare (j+(i+1))) = fun i => rare (j+1+i) := by
        funext i
        congr 1
        omega
      rw [heq]
      cases rare j <;> simp [threshold,exp]
    have hNow : (suffix j : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (selectorLowPackedCoordinateLane_lt _ _).le).trans
        (hFit (dim-j) (Nat.sub_le _ _))
    have hPowWord : (threshold : ℤ) ≤ lim.word := hFit exp hExp.le
    have hOld := hPrefix j hj.le
    have hNew := hPrefix (j+1) (by omega)
    have hInt : (dim : ℤ)-((j : ℤ)+1) = (exp : ℤ) := by dsimp [exp]; omega
    have hAddr : ((powers : ℤ)+(exp : ℤ)).toNat = powers+exp := by omega
    have hRead : μ (powers+exp) = (threshold : ℤ) := hPowers exp hExp
    light_set (threshold : ℤ) using args,hInt,hAddr,hRead
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hLess
      have hLess' : (suffix j : ℤ) < threshold := by
        simpa [args,Cond.Holds,Expr.val,Op.eval,setLocal] using hLess
      have hRare : rare j = false := by
        cases h : rare j
        · rfl
        · have hR : (suffix j : ℤ) = (threshold : ℤ)+suffix (j+1) := by
            exact_mod_cast (by simpa [h] using hTail : suffix j = threshold+suffix (j+1))
          omega
      have hS : suffix j = suffix (j+1) := by simpa [hRare] using hTail
      have hF : (pref (j+1) : ℤ) = 2*(pref j : ℤ) := by
        have hs : pref (j+1) = 2*pref j := by
          simp [pref,selectorLowOppositeFactorPrefix,Finset.prod_range_succ,hRare,Nat.mul_comm]
        exact_mod_cast hs
      have hDoubled : (2 : ℤ)*(pref j : ℤ) ≤ lim.word := by rwa [← hF]
      refine Ends.setTo (pref (j+1) : ℤ) ?_
        (by light_side [args,hF]) (by light_time)
      refine ⟨rfl,(threshold : ℤ),?_⟩
      simp [args,hS,update_frame_setLocal,setLocal]
    · intro hNotLess
      have hNotLess' : ¬ (suffix j : ℤ) < threshold := by
        simpa [args,Cond.Holds,Expr.val,Op.eval,setLocal] using hNotLess
      have hRare : rare j = true := by
        cases h : rare j
        · have hs : suffix j = suffix (j+1) := by simpa [h] using hTail
          exact (hNotLess' (by exact_mod_cast hs ▸ hRem)).elim
        · rfl
      have hS : (suffix j : ℤ)-(threshold : ℤ) = (suffix (j+1) : ℤ) := by
        have hh : suffix j = threshold+suffix (j+1) := by simpa [hRare] using hTail
        exact sub_eq_of_eq_add' (by exact_mod_cast hh)
      have hF : pref (j+1) = pref j := by
        simp [pref,selectorLowOppositeFactorPrefix,Finset.prod_range_succ,hRare]
      have hSuffix : (suffix (j+1) : ℤ) ≤ lim.word :=
        (Int.ofNat_le.mpr hRem.le).trans hPowWord
      refine Ends.setTo (suffix (j+1) : ℤ) ?_
        (by light_side [args,hS]) (by light_time)
      refine ⟨rfl,(threshold : ℤ),?_⟩
      simp [args,hF,update_frame_setLocal,setLocal]
  · intro σ _ h
    exact h
  · intro j σ _ _ h
    obtain ⟨last,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    obtain ⟨last,rfl⟩ := h
    have hEnd := hPrefix dim le_rfl
    exact Ends.setTo (pref dim : ℤ) ⟨selectorLowOppositeFactorPrefix_exact rare,rfl⟩
      (by light_side [args]) (by light_time)
  · light_time

theorem selectorLowPrivateChannelRank_eq_horner (rare : ℕ → Bool) (M : ℕ) :
    (selectorLowPrivateChannelRank (fun i : Fin M => rare i.val)).val =
      selectorLowPackedCoordinateLane rare M := by
  induction M generalizing rare with
  | zero => simp [selectorLowPrivateChannelRank,selectorLowPackedCoordinateLane,selectorKeyRank]
  | succ M ih =>
    have he : (fun i : Fin (M+1) => if rare i.val then (1 : Fin 2) else 0) =
        Fin.cons (if rare 0 then 1 else 0) (fun i : Fin M => if rare (i.val+1) then 1 else 0) := by
      funext i
      exact Fin.cases (by cases h : rare 0 <;> simp [h]) (fun j => by simp) i
    unfold selectorLowPrivateChannelRank
    rw [he,selectorLowWordRank_cons,selectorLowPackedCoordinateLane_cons]
    change ((if rare 0 then (1 : Fin 2) else 0).val*2^M) +
      (selectorLowPrivateChannelRank (fun i : Fin M => rare (i.val+1))).val = _
    rw [ih (fun i => rare (i+1))]
    cases rare 0 <;> simp

def selectorLowOppositeRareBit {M : ℕ} (right : Bool) (channel : Finset (LowRunSite M))
    (i : ℕ) : Bool :=
  if hi : i<M then decide ((if right then Sum.inl ⟨i,hi⟩ else Sum.inr ⟨i,hi⟩) ∈ channel) else false

/-- Read the factor of a packed opposite mask and write the compact
channel record, preserving all other cells. ABI
`[normalRank,degree,oppositeRank,powers,dim,dst]`. -/
def selectorLowPackedChannelRecordBody (pFactor : ℕ) : Stmt :=
  .call pFactor [v 2,v 4,v 3] 6 ;;
  .store (v 5) (v 0) ;;
  .store (v 5 +' k 1) (v 1) ;;
  .store (v 5 +' k 2) (v 6)

def selectorLowPackedChannelRecordTime (dim : ℕ) : ℕ :=
  selectorLowPackedOppositeFactorTime dim+45

theorem selectorLowPackedChannelRecord_meets {lim : Limits} {P : Program}
    {d entry pFactor powers dst M k : ℕ} {μ : ℕ → ℤ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool)
    (he : P[entry]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (_hDegree : (q.degree : ℤ) ≤ lim.word)
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,
      ((selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M : ℕ) : ℤ),
      powers,M,dst] μ (selectorLowPackedChannelRecordTime M)
      (fun _ out => Seg out dst (q.gatherChannel right) ∧ SameOutside μ out dst 3) := by
  let rare := selectorLowOppositeRareBit right q.channel
  let nr := (selectorLowPrivateChannelRank (q.normalRare right)).val
  let factor := q.channelFactor right
  have hNormalWord : (nr : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowPrivateChannelRank (q.normalRare right)).isLt.le).trans hBound
  have hOppWord : ((selectorLowPackedCoordinateLane rare M : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowPackedCoordinateLane_lt rare M).le).trans hBound
  have hF : ((selectorLowOppositeFactorPrefix rare M : ℕ) : ℤ) = factor := by
    rw [selectorLowOppositeFactorPrefix_exact]
    simp [factor,SelectorLowCanonicalJobSpec.channelFactor,rare,selectorLowOppositeRareBit]
  have hFactorWord : |factor| ≤ lim.word := by
    rw [← hF,abs_of_nonneg (by positivity)]
    exact (Int.ofNat_le.mpr (selectorLowOppositeFactorPrefix_le rare M)).trans hBound
  have hRun := selectorLowPackedOppositeFactor_meets (d := d+1) (μ := μ)
    rare hFactor hSpace hSmall hPow hBound hPowers
  have hRun' : Meets lim P pFactor (d+1)
      [((selectorLowPackedCoordinateLane rare M : ℕ) : ℤ),M,powers] μ
      (selectorLowPackedOppositeFactorTime M) (fun ret out => ret=factor ∧ out=μ) := by
    refine hRun.mono le_rfl (fun _ _ h => ⟨?_,h.2⟩)
    rw [h.1,← selectorLowOppositeFactorPrefix_exact,hF]
  change Meets lim P entry d [nr,q.degree,((selectorLowPackedCoordinateLane rare M : ℕ) : ℤ),powers,M,dst]
    μ _ _
  apply Meets.of_body he
  unfold selectorLowPackedChannelRecordBody selectorLowPackedChannelRecordTime
  light_call hRun' with ret mid hOut
  obtain ⟨hr,hm⟩ := hOut
  subst ret mid
  light_store dst (nr : ℤ)
  light_store (dst+1) (q.degree : ℤ)
  light_store (dst+2) factor
  refine ⟨?_,?_⟩
  · intro i hi
    have hi' : i<3 := hi
    interval_cases i <;> simp [SelectorLowCanonicalJobSpec.gatherChannel,nr,factor,
      Function.update_of_ne]
  · intro z hz
    unfold Outside at hz
    simp only [Function.update_of_ne (show z ≠ dst+2 by omega),
      Function.update_of_ne (show z ≠ dst+1 by omega),Function.update_of_ne (show z ≠ dst by omega)]

end APSPResearch

end

/-! ### merged from `SelectorLowPackedChannelRecordBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The source words of a channel request, including the packed mask of
the opposite half. The factor itself is computed by the job. -/
def SelectorLowCanonicalJobSpec.packedChannelArgs {M k : ℕ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) : List ℤ :=
  [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,
    ((selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M : ℕ) : ℤ)]

/-- Load a request's packed masks from the source table named by context.
Context stores `[source,powers,dim]`; the sweep supplies `[context,row,dst]`. -/
def selectorLowPackedChannelJobBody (pRecord : ℕ) : Stmt :=
  .set 3 (M (v 0) +' k 3 *' v 1) ;;
  .call pRecord [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),
    M (v 0 +' k 1),M (v 0 +' k 2),v 2] 0

def selectorLowPackedChannelJobTime (dim : ℕ) : ℕ :=
  selectorLowPackedChannelRecordTime dim+90

theorem selectorLowPackedChannelJob_meets {lim : Limits} {P : Program}
    {d entry pRecord pFactor context row dst source powers M k : ℕ} {μ : ℕ → ℤ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool)
    (he : P[entry]? = some (selectorLowPackedChannelJobBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hContext : context+3 ≤ lim.space) (hSource : source+3*row+3 ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (hDegree : (q.degree : ℤ) ≤ lim.word)
    (hCtx : Seg μ context [source,powers,M])
    (hPacked : Seg μ (source+3*row) (q.packedChannelArgs right))
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [context,row,dst] μ (selectorLowPackedChannelJobTime M)
      (fun _ out => Seg out dst (q.gatherChannel right) ∧ SameOutside μ out dst 3) := by
  let addr := source+3*row
  let nr := (selectorLowPrivateChannelRank (q.normalRare right)).val
  let opp := selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M
  have hC0 : μ context = (source : ℤ) := by simpa using hCtx.get (i := 0) (by simp)
  have hC1 : μ (context+1) = (powers : ℤ) := hCtx.get (i := 1) (by simp)
  have hC2 : μ (context+2) = (M : ℤ) := hCtx.get (i := 2) (by simp)
  have hS0 : μ addr = (nr : ℤ) := by
    simpa [addr,SelectorLowCanonicalJobSpec.packedChannelArgs,nr] using hPacked.get (i := 0) (by change 0<3; decide)
  have hS1 : μ (addr+1) = (q.degree : ℤ) := hPacked.get (i := 1) (by change 1<3; decide)
  have hS2 : μ (addr+2) = (opp : ℤ) := hPacked.get (i := 2) (by change 2<3; decide)
  have hA : (addr : ℤ) = (source : ℤ)+3*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hCAddr (j : ℤ) (hj : 0 ≤ j) : ((context : ℤ)+j).toNat = context+j.toNat := by omega
  have hSAddr (j : ℤ) (hj : 0 ≤ j) : ((addr : ℤ)+j).toNat = addr+j.toNat := by omega
  have hNorm : (nr : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowPrivateChannelRank (q.normalRare right)).isLt.le).trans hBound
  have hOpp : (opp : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowPackedCoordinateLane_lt _ _).le).trans hBound
  have hRun := selectorLowPackedChannelRecord_meets (d := d+1) (μ := μ) q right
    hRecord hFactor hDepth hSpace (by omega) hPow hDst hBound hDegree hPowers
  change Meets lim P pRecord (d+1) [nr,q.degree,opp,powers,M,dst] μ _ _ at hRun
  apply Meets.of_body he
  unfold selectorLowPackedChannelJobBody selectorLowPackedChannelJobTime
  light_set (addr : ℤ) using hC0,hA
  have hAddrEnd : addr+3 ≤ lim.space := hSource
  refine Ends.callTo hRun ?_
    (by light_side [hCAddr _ (by decide : (0 : ℤ) ≤ 1),hCAddr _ (by decide : (0 : ℤ) ≤ 2),
      hSAddr _ (by decide : (0 : ℤ) ≤ 1),hSAddr _ (by decide : (0 : ℤ) ≤ 2),
      hC1,hC2,hS0,hS1,hS2]) (by omega) (by light_time)
  intro _ out hOut
  exact hOut

def selectorLowPackedChannelBatchTime (dim count : ℕ) : ℕ :=
  count*(selectorLowPackedChannelJobTime dim+55)+5

set_option maxHeartbeats 1000000 in
/-- Produce the compact channel side table expected by the 19-word
gather-descriptor sweep, with all shared powers and source rows framed. -/
theorem selectorLowPackedChannelBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pRecord pFactor context source powers dst count M k : ℕ} {μ : ℕ → ℤ}
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (right : Bool) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedChannelJobBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hContext : context+3 ≤ lim.space) (hSource : source+3*count ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3*count ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (hDegree : ∀ i, ((request i).degree : ℤ) ≤ lim.word)
    (hKeepDst : ∀ z, keep z → Outside dst (3*count) z)
    (hKeepCtx : ∀ i<3, keep (context+i))
    (hKeepRecord : ∀ i : Fin count, ∀ j<3, keep (source+3*i.val+j))
    (hKeepPower : ∀ i<M, keep (powers+i))
    (hCtx : Seg μ context [source,powers,M])
    (hPacked : ∀ i : Fin count, Seg μ (source+3*i.val) ((request i).packedChannelArgs right))
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [context,dst,count,3,0] μ (selectorLowPackedChannelBatchTime M count)
      (fun _ out => (∀ i : Fin count, Seg out (dst+3*i.val) ((request i).gatherChannel right)) ∧
        ∀ z, keep z → out z = μ z) := by
  let record (i : Fin count) := (request i).gatherChannel right
  let cell (i j : ℕ) := if h : i<count then (record ⟨i,h⟩)[j]?.getD 0 else 0
  refine (selectorLowOuterBlocks_meets (width := 3) (base := dst) (count := count)
    cell keep (fun _ => selectorLowPackedChannelJobTime M) he (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_).mono ?_ ?_
  · intro j hj mid hFrame
    let i : Fin count := ⟨j,hj⟩
    have hCtxNow : Seg mid context [source,powers,M] := by
      intro b hb
      exact (hFrame _ (hKeepCtx b hb)).trans (hCtx b hb)
    have hPackedNow : Seg mid (source+3*j) ((request i).packedChannelArgs right) := by
      intro b hb
      exact (hFrame _ (hKeepRecord i b hb)).trans (hPacked i b hb)
    have hRun := selectorLowPackedChannelJob_meets (d := d+1) (dst := dst+j*3)
      (request i) right hJob hRecord hFactor hDepth hSpace hSmall hContext (by omega)
      hPow (by omega) hBound (hDegree i) hCtxNow hPackedNow
      (fun b hb => (hFrame _ (hKeepPower b hb)).trans (hPowers b hb))
    refine hRun.mono le_rfl ?_
    intro _ out hOut
    refine ⟨?_,?_⟩
    · intro b hb
      have hb' : b<(record i).length := hb
      simp only [cell,dif_pos hj]
      change out (dst+j*3+b) = (record i)[b]?.getD 0
      rw [List.getElem?_eq_getElem hb']
      exact hOut.1 b hb'
    · intro z hz
      apply hOut.2 z
      unfold Outside
      rcases hz with hz | hz
      · have hh := hKeepDst z hz
        unfold Outside at hh
        omega
      · omega
  · simp [selectorLowPackedChannelBatchTime]
  · intro _ out h
    refine ⟨?_,h.2⟩
    intro i b hb
    have hb' : b<3 := hb
    have hh := h.1 i.val i.isLt b hb'
    change out (dst+i.val*3+b) = cell i.val b at hh
    simpa only [cell,dif_pos i.isLt,record,List.getElem?_eq_getElem hb,Option.getD_some,
      Nat.mul_comm 3] using hh

end APSPResearch

end

/-! ### merged from `OracleLightPackedChannelSourceInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedFactorRound : Stmt :=
  .set 5 (M (v 2 +' (v 1 -' (v 4 +' k 1)))) ;;
  .ite (v 0 <' v 5) (.set 3 (k 2 *' v 3)) (.set 0 (v 0 -' v 5))

private theorem packedFactorRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d packedFactorRound a b t)
    (hRead : a.loc 2+(a.loc 1-(a.loc 4+1)) ∈ r) :
    OracleNativeInitializedExec lim P d packedFactorRound a b t r r := by
  unfold packedFactorRound at h ⊢
  cases h with | seq hLoad hBranch =>
  cases hLoad with | set hLoad =>
  refine .seq (.set hLoad ⟨⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩,hRead⟩) ?_
  cases hBranch with
  | iteTrue hs hc hStep =>
    cases hStep with | set hStep =>
    exact .iteTrue hs hc (by trivial) (.set hStep (by trivial))
  | iteFalse hs hc hStep =>
    cases hStep with | set hStep =>
    exact .iteFalse hs hc (by trivial) (.set hStep (by trivial))

private theorem packedFactorLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 4 <' v 1) (packedFactorRound ;; .set 4 (v 4 +' k 1)))
    (hSpan : OracleWalshInitializedRange r (a.loc 2) (a.loc 1))
    (hIndex : 0 ≤ a.loc 4) :
    OracleNativeInitializedExec lim P d body a b t r r := by
  induction h with
  | whileFalse hs hc => cases hBody; exact .whileFalse hs hc (by trivial)
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with | seq hFirst hInc =>
    have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
    have h2 := hFirst.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
    have h4 := hFirst.loc_eq_of_notMem_assigns (y := 4) (by decide +revert)
    have hLt : before.loc 4 < before.loc 1 := hc
    have hRead := hSpan (before.loc 1-(before.loc 4+1)) (by omega) (by omega)
    cases hInc with | set hInc =>
    exact .whileTrue hs hc (by trivial)
      (.seq (packedFactorRound_initialized hFirst hRead) (.set hInc (by trivial)))
      (ih rfl (by simpa [Function.update_of_ne,h1,h2] using hSpan)
        (by simp [Expr.val,Op.eval,h4]; omega))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

theorem oracleLightSelectorLowPackedOppositeFactor_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowPackedOppositeFactorBody a b t)
    (hPow : OracleWalshInitializedRange r (a.loc 2) (a.loc 1)) :
    OracleNativeInitializedExec lim P d selectorLowPackedOppositeFactorBody a b t r r := by
  unfold selectorLowPackedOppositeFactorBody at h ⊢
  cases h with | seq hInit h =>
  cases h with | seq hLoop hRet =>
  cases hInit with | set hInit =>
  cases hLoop with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  exact .seq (.set hInit (by trivial)) (.seq (.seq (.set hIdx (by trivial))
    (packedFactorLoop_initialized hLoop rfl
      (by simpa [Function.update_of_ne] using hPow) (by simp [Expr.val])))
    (.set hRet (by trivial)))


/-- Produce one authenticated channel source row and preserve all
unrelated input tables. -/
theorem oracleLightSelectorLowPackedChannelRecord_initialized
    {lim : Limits} {P : Program} {d t entry pFactor powers dst M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool)
    (he : P[entry]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (hDegree : (q.degree : ℤ) ≤ lim.word)
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowerLive : OracleWalshInitializedRange r powers M) :
    let args : List ℤ := [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,
      ((selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M : ℕ) : ℤ),
      powers,M,dst]
    Exec lim P d (selectorLowPackedChannelRecordBody pFactor) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedChannelRecordBody pFactor)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst 3 ∧
      Seg out.mem dst (q.gatherChannel right) ∧ SameOutside μ out.mem dst 3 ∧
      t ≤ selectorLowPackedChannelRecordTime M := by
  intro args h
  obtain ⟨code,hCode,reference,_,hRef,hCost,hRow,hFrame⟩ :=
    selectorLowPackedChannelRecord_meets (d := d) (μ := μ) q right he hFactor hDepth hSpace hSmall
      hPow hDst hBound hDegree hPowers
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  unfold selectorLowPackedChannelRecordBody at h ⊢
  cases h with | seq hCall h =>
  cases h with | seq h0 h =>
  cases h with | seq h1 h2 =>
  cases hCall with | @call _ _ result _ _ _ _ work hArgs hC hDepth hFactorRun =>
  rw [hFactor,Option.some.injEq] at hC
  cases hC
  have hFactorTrack := oracleLightSelectorLowPackedOppositeFactor_initialized hFactorRun
    (by exact hPowerLive)
  cases h0 with | store h0a h0v h0fit =>
  cases h1 with | store h1a h1v h1fit =>
  cases h2 with | store h2a h2v h2fit =>
  let ready := insert ((dst : ℤ)+2) (insert ((dst : ℤ)+1) (insert (dst : ℤ) r))
  refine ⟨ready,.seq (.call (σ' := result) hArgs (by simp [OracleNativeExpressionReads])
    hFactor hDepth hFactorTrack) (.seq
      (.store h0a h0v h0fit (by trivial) (by trivial))
      (.seq (.store h1a h1v h1fit (by trivial) (by trivial))
        (.store h2a h2v h2fit (by trivial) (by trivial)))),?_,hRow,hFrame,hCost⟩
  intro i hi hi'
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hCases with rfl|rfl|rfl <;> simp [ready]


theorem oracleLightSelectorLowPackedChannelJob_initialized
    {lim : Limits} {P : Program} {d t entry pRecord pFactor context row dst source powers M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool)
    (he : P[entry]? = some (selectorLowPackedChannelJobBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hContext : context+3 ≤ lim.space) (hSource : source+3*row+3 ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3 ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (hDegree : (q.degree : ℤ) ≤ lim.word)
    (hCtx : Seg μ context [source,powers,M])
    (hPacked : Seg μ (source+3*row) (q.packedChannelArgs right))
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCtxLive : OracleWalshInitializedRange r context 3)
    (hPackedLive : OracleWalshInitializedRange r (((source+3*row : ℕ) : ℤ)) 3)
    (hPowerLive : OracleWalshInitializedRange r powers M)
    (h : Exec lim P d (selectorLowPackedChannelJobBody pRecord) ⟨frame [context,row,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedChannelJobBody pRecord)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst 3 ∧
      Seg out.mem dst (q.gatherChannel right) ∧ SameOutside μ out.mem dst 3 ∧
      t ≤ selectorLowPackedChannelJobTime M := by
  let addr := source+3*row
  let nr := (selectorLowPrivateChannelRank (q.normalRare right)).val
  let opp := selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M
  have hC0 : μ context = (source : ℤ) := by simpa using hCtx.get (i := 0) (by simp)
  have hC1 : μ (context+1) = (powers : ℤ) := hCtx.get (i := 1) (by simp)
  have hC2 : μ (context+2) = (M : ℤ) := hCtx.get (i := 2) (by simp)
  have hS0 : μ addr = (nr : ℤ) := by
    simpa [addr,SelectorLowCanonicalJobSpec.packedChannelArgs,nr] using hPacked.get (i := 0) (by change 0<3; decide)
  have hS1 : μ (addr+1) = (q.degree : ℤ) := hPacked.get (i := 1) (by change 1<3; decide)
  have hS2 : μ (addr+2) = (opp : ℤ) := hPacked.get (i := 2) (by change 2<3; decide)
  have hA : (addr : ℤ) = (source : ℤ)+3*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hRead (base j : ℕ) : ((base : ℤ)+j).toNat = base+j := by omega
  have hEval : (μ context : ℤ)+3*(row : ℤ) = (addr : ℤ) := by rw [hC0,hA]
  obtain ⟨code,hCode,reference,_,hRef,hTime,hRow,hFrame⟩ :=
    selectorLowPackedChannelJob_meets (d := d) q right he hRecord hFactor hDepth hSpace hSmall
      hContext hSource hPow hDst hBound hDegree hCtx hPacked hPowers
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  unfold selectorLowPackedChannelJobBody at h ⊢
  cases h with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ written _ _ _ _ work hArgs hCode hCallDepth hRun =>
  rw [hRecord,Option.some.injEq] at hCode
  cases hCode
  have hRun' : Exec lim P (d+1) (selectorLowPackedChannelRecordBody pFactor)
      ⟨frame [nr,q.degree,opp,powers,M,dst],μ⟩ written work := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hEval,
      show ((addr : ℤ)+1).toNat = addr+1 by omega,
      show ((addr : ℤ)+2).toNat = addr+2 by omega,
      show ((context : ℤ)+1).toNat = context+1 by omega,
      show ((context : ℤ)+2).toNat = context+2 by omega,hS0,hS1,hS2,hC1,hC2] using hRun
  obtain ⟨ready,hTrack,hLive,_,_,_⟩ := oracleLightSelectorLowPackedChannelRecord_initialized
    q right hRecord hFactor hDepth hSpace (by omega) hPow hDst hBound hDegree hPowers hPowerLive hRun'
  refine ⟨ready,.seq (.set hSet ?_) (.call (σ' := written) hArgs ?_ hRecord hCallDepth ?_),
    hLive,hRow,hFrame,hTime⟩
  · exact ⟨⟨trivial,by simpa using hCtxLive 0 (by decide) (by decide)⟩,⟨trivial,trivial⟩⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨trivial,?_⟩
      change μ context+3*(row : ℤ) ∈ r
      rw [hEval]
      simpa only [addr,Int.add_zero] using hPackedLive 0 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      change μ context+3*(row : ℤ)+1 ∈ r
      rw [hEval]
      exact hPackedLive 1 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      change μ context+3*(row : ℤ)+2 ∈ r
      rw [hEval]
      exact hPackedLive 2 (by decide) (by decide)
    · exact ⟨⟨trivial,trivial⟩,hCtxLive 1 (by decide) (by decide)⟩
    · exact ⟨⟨trivial,trivial⟩,hCtxLive 2 (by decide) (by decide)⟩
    · trivial
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,hEval,
      show ((addr : ℤ)+1).toNat = addr+1 by omega,
      show ((addr : ℤ)+2).toNat = addr+2 by omega,
      show ((context : ℤ)+1).toNat = context+1 by omega,
      show ((context : ℤ)+2).toNat = context+2 by omega,hS0,hS1,hS2,hC1,hC2] using hTrack


/-- Authenticate the full channel source table before any bucket gather. -/
theorem oracleLightSelectorLowPackedChannelBatch_initialized
    {lim : Limits} {P : Program} {d t entry pJob pRecord pFactor context source powers dst count M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (right : Bool) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedChannelJobBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowPackedChannelRecordBody pFactor))
    (hFactor : P[pFactor]? = some selectorLowPackedOppositeFactorBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hContext : context+3 ≤ lim.space) (hSource : source+3*count ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDst : dst+3*count ≤ lim.space)
    (hBound : ((2^M : ℕ) : ℤ) ≤ lim.word) (hDegree : ∀ i, ((request i).degree : ℤ) ≤ lim.word)
    (hKeepDst : ∀ z, keep z → Outside dst (3*count) z)
    (hKeepCtx : ∀ i<3, keep (context+i))
    (hKeepRecord : ∀ i : Fin count, ∀ j<3, keep (source+3*i.val+j))
    (hKeepPower : ∀ i<M, keep (powers+i))
    (hCtx : Seg μ context [source,powers,M])
    (hPacked : ∀ i : Fin count, Seg μ (source+3*i.val) ((request i).packedChannelArgs right))
    (hPowers : ∀ i<M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCtxLive : OracleWalshInitializedRange r context 3)
    (hPackedLive : OracleWalshInitializedRange r source (((3*count : ℕ) : ℤ)))
    (hPowerLive : OracleWalshInitializedRange r powers M)
    (h : Exec lim P d (selectorLowOuterBlocksBody pJob) ⟨frame [context,dst,count,3,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,dst,count,3,0],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (((3*count : ℕ) : ℤ)) ∧
      (∀ i : Fin count, Seg out.mem (dst+3*i.val) ((request i).gatherChannel right)) ∧
      (∀ z, keep z → out.mem z = μ z) ∧ t ≤ selectorLowPackedChannelBatchTime M count := by
  let inv (mem : ℕ → ℤ) := ∀ z, keep z → mem z = μ z
  obtain ⟨code,hCode,reference,_,hRef,hCost,hRows,hKeep⟩ :=
    selectorLowPackedChannelBatch_meets (d := d) request right keep he hJob hRecord hFactor hDepth
      hSpace hSmall hContext hSource hPow hDst hBound hDegree hKeepDst hKeepCtx hKeepRecord
      hKeepPower hCtx hPacked hPowers
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  obtain ⟨ready,hTrack,hLive,_⟩ := oracleLightSelectorLowOuterBlocksIndexed_initialized
    (r := r) 3 inv hJob h rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun before after work live hLive hInv j hj hC hJ hDstJ hExec => by
      let i : Fin count := ⟨j,hj⟩
      have hCtx' : Seg before.mem context [source,powers,M] :=
        hCtx.congr (fun a ha => hInv _ (hKeepCtx a ha))
      have hPacked' : Seg before.mem (source+3*j) ((request i).packedChannelArgs right) :=
        (hPacked i).congr (fun a ha => hInv _ (hKeepRecord i a ha))
      have hRowLive : OracleWalshInitializedRange live (((source+3*j : ℕ) : ℤ)) 3 := by
        intro a ha hA
        have hA' := hPackedLive ((3 : ℤ)*j+a) (by positivity) (by push_cast; omega)
        simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using hLive hA'
      have hExec' : Exec lim P (d+1) (selectorLowPackedChannelJobBody pRecord)
          ⟨frame [context,j,((dst+3*j : ℕ) : ℤ)],before.mem⟩ after work := by
        simpa [hC,hJ,hDstJ,Nat.cast_add,Nat.cast_mul,mul_comm] using hExec
      obtain ⟨next,hNext,hWrite,_,hFrame,_⟩ := oracleLightSelectorLowPackedChannelJob_initialized
        (request i) right hJob hRecord hFactor (by omega) hSpace hSmall hContext (by omega) hPow
        (by omega) hBound (hDegree i) hCtx' hPacked' (fun a ha => (hInv _ (hKeepPower a ha)).trans (hPowers a ha))
        (hCtxLive.mono hLive) hRowLive (hPowerLive.mono hLive) hExec'
      refine ⟨next,?_,?_,?_⟩
      · simpa [hC,hJ,hDstJ,Nat.cast_add,Nat.cast_mul,mul_comm] using hNext
      · simpa [hDstJ,Nat.cast_add,Nat.cast_mul,mul_comm] using hWrite
      · intro z hz
        have hz' := hKeepDst z hz
        exact (hFrame z (by unfold Outside at *; omega)).trans (hInv z hz))
  exact ⟨ready,hTrack,by simpa [frame,Nat.cast_mul,mul_comm] using hLive,hRows,hKeep,hCost⟩

end APSPResearch

end

/-! ### merged from `OracleLightPackedBucketRowsInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedBucketRowCopyArgs (width : ℕ) : List Expr :=
  [v 2 +' k width *' M (v 0 +' v 4),v 3 +' k width *' v 4,k width]

/-- Gather selected fixed-width records from the source table in bucket order. -/
def selectorLowPackedBucketRowsBody (pCopy width : ℕ) : Stmt :=
  .for 4 (v 1) (.call pCopy (packedBucketRowCopyArgs width) 5) ;;
  .set 0 (k 0)

private theorem packedBucketRowsApart {ids count base width i : ℕ}
    (hSep : Apart ids count base (width*count)) (hi : i < count) :
    Outside base (width*count) (ids+i) := by
  unfold Apart Outside at *
  omega

theorem oracleLightSelectorLowPackedBucketRows_initialized
    {lim : Limits} {P : Program} {d t pCopy width ids count source total dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (request : ℕ → ℕ)
    (hCopy : P[pCopy]? = some copyBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : source+width*total ≤ lim.space) (hDst : dst+width*count ≤ lim.space)
    (hIdsSep : Apart ids count dst (width*count))
    (hSrcSep : Apart source (width*total) dst (width*count))
    (hIds : ∀ i < count, request i < total ∧ μ (ids+i) = (request i : ℤ))
    (hIdsLive : OracleWalshInitializedRange r ids count)
    (hSrcLive : OracleWalshInitializedRange r source (((width*total : ℕ) : ℤ)))
    (h : Exec lim P d (selectorLowPackedBucketRowsBody pCopy width)
      ⟨frame [ids,count,source,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedBucketRowsBody pCopy width)
      ⟨frame [ids,count,source,dst],μ⟩ out t r ready ∧
      (∀ i < count, OracleWalshInitializedRange ready (((dst+width*i : ℕ) : ℤ)) width) ∧
      SameOutside μ out.mem dst (width*count) := by
  let want (i : ℤ) : Set ℤ := {z | ∃ j : ℤ, 0 ≤ j ∧ j < width ∧ z = (dst : ℤ)+width*i+j}
  unfold selectorLowPackedBucketRowsBody at h ⊢
  cases h with | seq hLoop hSet =>
  cases hSet with | set hSet =>
  obtain ⟨ready,hTrack,hWrites,hFrame⟩ := oracleTrackedCallFor_withFrame_initialized
    (by decide) (by decide) (by decide) want (fun mem => SameOutside μ mem dst (width*count))
    hCopy hLoop SameOutside.refl (fun τ after live work hLoc hKeep hLo hHi hFrame hRun => by
      let i := (τ.loc 4).toNat
      have hI : (i : ℤ) = τ.loc 4 := Int.toNat_of_nonneg hLo
      have hi : i < count := by change τ.loc 4 < (count : ℤ) at hHi; omega
      obtain ⟨hr,hLoad⟩ := hIds i hi
      have hIdsPtr : τ.loc 0 = (ids : ℤ) := hLoc 0 (by decide) (by decide)
      have hSrcPtr : τ.loc 2 = (source : ℤ) := hLoc 2 (by decide) (by decide)
      have hDstPtr : τ.loc 3 = (dst : ℤ) := hLoc 3 (by decide) (by decide)
      have hAddr : ((ids : ℤ)+τ.loc 4).toNat = ids+i := by omega
      have hId : τ.mem ((ids : ℤ)+τ.loc 4).toNat = (request i : ℤ) := by
        rw [hAddr]
        exact (hFrame _ (packedBucketRowsApart hIdsSep hi)).trans hLoad
      have hId' : τ.mem (ids+i) = (request i : ℤ) := by simpa only [hAddr] using hId
      have hSrcRoom := Nat.mul_le_mul_left width (show request i+1 ≤ total by omega)
      have hDstRoom := Nat.mul_le_mul_left width (show i+1 ≤ count by omega)
      rw [Nat.mul_add,Nat.mul_one] at hSrcRoom hDstRoom
      have hRun' : Exec lim P (d+1) copyBody
          ⟨frame [((source+width*request i : ℕ) : ℤ),((dst+width*i : ℕ) : ℤ),width],τ.mem⟩ after work := by
        simpa [packedBucketRowCopyArgs,Expr.val,Op.eval,hIdsPtr,hSrcPtr,hDstPtr,hId',← hI,Nat.cast_add,Nat.cast_mul]
          using hRun
      have hInput : OracleWalshInitializedRange live (((source+width*request i : ℕ) : ℤ)) width := by
        intro j hj hJ
        have hBound : (((width*request i : ℕ) : ℤ)) + width ≤ ((width*total : ℕ) : ℤ) := by
          exact_mod_cast hSrcRoom
        have h := hSrcLive (((width*request i : ℕ) : ℤ)+j)
          (by positivity) (by omega)
        apply hKeep
        simpa [Nat.cast_add,add_assoc] using h
      obtain ⟨final,hCopyTrack,hCopyOut⟩ := oracleLightCopy_initialized hRun' (by exact hInput)
      have hPost := copy_meets (d := d+1) (μ := τ.mem) (src := source+width*request i)
        (dst := dst+width*i) (n := width) hCopy hSpace (by omega) (by omega)
        (by unfold Apart at *; omega)
      obtain ⟨code,hCode,reference,_,hRef,_,_,hOutside⟩ := hPost
      rw [hCopy,Option.some.injEq] at hCode
      subst code
      have hEq := (oracleNativeExec_unique hRun' hRef).1
      subst reference
      refine ⟨?_,final,?_,?_,?_⟩
      · intro e he
        simp [packedBucketRowCopyArgs] at he
        rcases he with rfl|rfl|rfl
        · exact ⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,by
            simpa [Expr.val,Op.eval,hIdsPtr] using hKeep (hIdsLive (τ.loc 4) hLo hHi)⟩⟩⟩
        · trivial
        · trivial
      · simpa [packedBucketRowCopyArgs,Expr.val,Op.eval,hIdsPtr,hSrcPtr,hDstPtr,hId',← hI,Nat.cast_add,Nat.cast_mul]
          using hCopyTrack
      · intro z hz
        obtain ⟨j,hj,hJ,rfl⟩ := hz
        simpa [frame,← hI,Nat.cast_add,Nat.cast_mul,add_assoc] using hCopyOut j hj hJ
      · intro z hz
        exact (hOutside z (by unfold Outside at *; omega)).trans (hFrame z hz))
  refine ⟨ready,.seq hTrack (.set hSet (by trivial)),?_,hFrame⟩
  intro i hi j hj hJ
  have hi' : (i : ℤ) < (count : ℤ) := by exact_mod_cast hi
  apply hWrites (i : ℤ) (by positivity) hi'
  exact ⟨j,hj,hJ,by simp [Nat.cast_add,Nat.cast_mul]⟩


def selectorLowPackedBucketRowsTime (width count : ℕ) : ℕ :=
  count*(copyTime width+65)+20

theorem selectorLowPackedBucketRows_meets {lim : Limits} {P : Program}
    {d entry pCopy width ids count source total dst : ℕ} {μ : ℕ → ℤ}
    (request : ℕ → ℕ) (row : ℕ → List ℤ)
    (he : P[entry]? = some (selectorLowPackedBucketRowsBody pCopy width))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word) (hIds : ids+count ≤ lim.space)
    (hSrc : source+width*total ≤ lim.space) (hDst : dst+width*count ≤ lim.space)
    (hIdsSep : Apart ids count dst (width*count))
    (hSrcSep : Apart source (width*total) dst (width*count))
    (hInput : ∀ i < count, request i < total ∧ μ (ids+i) = (request i : ℤ))
    (hRows : ∀ i < total, (row i).length = width ∧ Seg μ (source+width*i) (row i)) :
    Meets lim P entry d [ids,count,source,dst] μ (selectorLowPackedBucketRowsTime width count)
      (fun _ out => (∀ i < count, Seg out (dst+width*i) (row (request i))) ∧
        SameOutside μ out dst (width*count)) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, Seg mem (dst+width*j) (row (request j))) ∧ SameOutside μ mem dst (width*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPackedBucketRowsBody selectorLowPackedBucketRowsTime packedBucketRowCopyArgs
  refine Ends.next (count*(copyTime width+65)+10)
    (Ends.forScratch [5] inv count (copyTime width+55)
      ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hr,hId⟩ := hInput j hj
    obtain ⟨hLen,hRow⟩ := hRows _ hr
    have hIdNat : mem (ids+j) = (request j : ℤ) :=
      (hInv.2 _ (packedBucketRowsApart hIdsSep hj)).trans hId
    have hIdInt : mem ((ids : ℤ)+j).toNat = (request j : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hIdNat]
    have hMulR := Nat.mul_le_mul_left width (show request j+1 ≤ total by omega)
    have hMulJ := Nat.mul_le_mul_left width (show j+1 ≤ count by omega)
    rw [Nat.mul_add,Nat.mul_one] at hMulR hMulJ
    have hRun := copy_meets (d := d+1) (μ := mem) (src := source+width*request j)
      (dst := dst+width*j) (n := width) hCopy hSpace (by omega) (by omega)
      (by unfold Apart at *; omega)
    refine Ends.callTo hRun ?_ (by light_side [hIdNat,hIdInt,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro _ out ⟨hWritten,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro i hi
    by_cases h : i = j
    · subst i
      intro off hoff
      have ho : off < width := by omega
      change out (dst+width*j+off) = _
      rw [hWritten _ ho,hInv.2 _ (by unfold Outside; unfold Apart at hSrcSep; omega)]
      exact hRow off hoff
    · apply (hInv.1 i (by omega)).congr
      intro off hOff
      have hLenI := (hRows _ (hInput i (by omega)).1).1
      have hMulI := Nat.mul_le_mul_left width (show i+1 ≤ j by omega)
      rw [Nat.mul_add,Nat.mul_one] at hMulI
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count
      (show 1+(copyTime width+55)+7 ≤ copyTime width+65 by omega)
    omega
  · light_time


/-- Combine the exact row transport and the initialized copy trace.
Instantiating widths eight and three gives the packed key and channel records. -/
theorem oracleLightSelectorLowPackedBucketRows_exact_initialized
    {lim : Limits} {P : Program} {d t entry pCopy width ids count source total dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (request : ℕ → ℕ) (row : ℕ → List ℤ)
    (he : P[entry]? = some (selectorLowPackedBucketRowsBody pCopy width))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (width : ℤ) ≤ lim.word) (hIds : ids+count ≤ lim.space)
    (hSrc : source+width*total ≤ lim.space) (hDst : dst+width*count ≤ lim.space)
    (hIdsSep : Apart ids count dst (width*count))
    (hSrcSep : Apart source (width*total) dst (width*count))
    (hInput : ∀ i < count, request i < total ∧ μ (ids+i) = (request i : ℤ))
    (hRows : ∀ i < total, (row i).length = width ∧ Seg μ (source+width*i) (row i))
    (hIdsLive : OracleWalshInitializedRange r ids count)
    (hSrcLive : OracleWalshInitializedRange r source (((width*total : ℕ) : ℤ)))
    (h : Exec lim P d (selectorLowPackedBucketRowsBody pCopy width)
      ⟨frame [ids,count,source,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedBucketRowsBody pCopy width)
      ⟨frame [ids,count,source,dst],μ⟩ out t r ready ∧
      (∀ i < count, OracleWalshInitializedRange ready (((dst+width*i : ℕ) : ℤ)) width ∧
        Seg out.mem (dst+width*i) (row (request i))) ∧
      SameOutside μ out.mem dst (width*count) ∧ t ≤ selectorLowPackedBucketRowsTime width count := by
  obtain ⟨ready,hTrack,hLive,hOutside⟩ := oracleLightSelectorLowPackedBucketRows_initialized
    request hCopy hSpace hSrc hDst hIdsSep hSrcSep hInput hIdsLive hSrcLive h
  obtain ⟨code,hCode,reference,spent,hRef,hCost,hRows',_⟩ :=
    selectorLowPackedBucketRows_meets request row he hCopy hDepth hSpace hWidth hIds hSrc hDst
      hIdsSep hSrcSep hInput hRows
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  exact ⟨ready,hTrack,fun i hi => ⟨hLive i hi,hRows' i hi⟩,hOutside,hCost⟩


/-- Gather the key and channel records for the same stable bucket slice. -/
def selectorLowGatherPackedBucketBody (pKeys pChannels : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3] 6 ;;
  .call pChannels [v 0,v 1,v 4,v 5] 0

theorem oracleLightSelectorLowGatherPackedBucket_initialized
    {lim : Limits} {P : Program} {d t pKeys pChannels pCopy ids count
      keySource keys channelSource channels total : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (request : ℕ → ℕ) (keyRow channelRow : ℕ → List ℤ)
    (hKeys : P[pKeys]? = some (selectorLowPackedBucketRowsBody pCopy 8))
    (hChannels : P[pChannels]? = some (selectorLowPackedBucketRowsBody pCopy 3))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (8 : ℤ) ≤ lim.word) (hIds : ids+count ≤ lim.space)
    (hKeySource : keySource+8*total ≤ lim.space)
    (hChannelSource : channelSource+3*total ≤ lim.space)
    (hKeyDest : keys+8*count ≤ lim.space) (hChannelDest : channels+3*count ≤ lim.space)
    (hIdsKey : Apart ids count keys (8*count))
    (hIdsChannel : Apart ids count channels (3*count))
    (hKeySep : Apart keySource (8*total) keys (8*count))
    (hChannelSep : Apart channelSource (3*total) channels (3*count))
    (hChannelKey : Apart channelSource (3*total) keys (8*count))
    (hDests : Apart keys (8*count) channels (3*count))
    (hInput : ∀ i < count, request i < total ∧ μ (ids+i) = (request i : ℤ))
    (hKeyRows : ∀ i < total, (keyRow i).length = 8 ∧ Seg μ (keySource+8*i) (keyRow i))
    (hChannelRows : ∀ i < total, (channelRow i).length = 3 ∧ Seg μ (channelSource+3*i) (channelRow i))
    (hIdsLive : OracleWalshInitializedRange r ids count)
    (hKeyLive : OracleWalshInitializedRange r keySource (((8*total : ℕ) : ℤ)))
    (hChannelLive : OracleWalshInitializedRange r channelSource (((3*total : ℕ) : ℤ)))
    (h : Exec lim P d (selectorLowGatherPackedBucketBody pKeys pChannels)
      ⟨frame [ids,count,keySource,keys,channelSource,channels],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowGatherPackedBucketBody pKeys pChannels)
      ⟨frame [ids,count,keySource,keys,channelSource,channels],μ⟩ out t r ready ∧
      (∀ i < count, OracleWalshInitializedRange ready (((keys+8*i : ℕ) : ℤ)) 8 ∧
        Seg out.mem (keys+8*i) (keyRow (request i)) ∧
        OracleWalshInitializedRange ready (((channels+3*i : ℕ) : ℤ)) 3 ∧
        Seg out.mem (channels+3*i) (channelRow (request i))) ∧
      (∀ z, Outside keys (8*count) z → Outside channels (3*count) z → out.mem z = μ z) ∧
      t ≤ selectorLowPackedBucketRowsTime 8 count+selectorLowPackedBucketRowsTime 3 count+30 := by
  unfold selectorLowGatherPackedBucketBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ first _ _ _ _ firstTime hFirstArgs hFirstCode hFirstDepth hFirst =>
  cases hSecond with | @call _ _ second _ _ _ _ secondTime hSecondArgs hSecondCode hSecondDepth hSecond =>
  rw [hKeys,Option.some.injEq] at hFirstCode
  rw [hChannels,Option.some.injEq] at hSecondCode
  cases hFirstCode
  cases hSecondCode
  have hFirst' : Exec lim P (d+1) (selectorLowPackedBucketRowsBody pCopy 8)
      ⟨frame [ids,count,keySource,keys],μ⟩ first firstTime := hFirst
  obtain ⟨firstLive,hFirstTrack,hFirstPost,hFirstFrame,hFirstCost⟩ :=
    oracleLightSelectorLowPackedBucketRows_exact_initialized request keyRow hKeys hCopy hDepth hSpace hWidth
      hIds hKeySource hKeyDest hIdsKey hKeySep hInput hKeyRows hIdsLive hKeyLive hFirst'
  have hInput' (i : ℕ) (hi : i < count) : request i < total ∧ first.mem (ids+i) = (request i : ℤ) :=
    ⟨(hInput i hi).1,(hFirstFrame _ (packedBucketRowsApart hIdsKey hi)).trans (hInput i hi).2⟩
  have hRows' (i : ℕ) (hi : i < total) :
      (channelRow i).length = 3 ∧ Seg first.mem (channelSource+3*i) (channelRow i) := by
    obtain ⟨hLen,hSeg⟩ := hChannelRows i hi
    refine ⟨hLen,hSeg.congr (fun j hj => hFirstFrame _ ?_)⟩
    unfold Outside
    unfold Apart at hChannelKey
    omega
  have hSecond' : Exec lim P (d+1) (selectorLowPackedBucketRowsBody pCopy 3)
      ⟨frame [ids,count,channelSource,channels],first.mem⟩ second secondTime := hSecond
  obtain ⟨ready,hSecondTrack,hSecondPost,hSecondFrame,hSecondCost⟩ :=
    oracleLightSelectorLowPackedBucketRows_exact_initialized request channelRow hChannels hCopy hDepth
      hSpace (by omega) hIds hChannelSource hChannelDest hIdsChannel hChannelSep hInput' hRows'
      (hIdsLive.mono hFirstTrack.keeps) (hChannelLive.mono hFirstTrack.keeps) hSecond'
  refine ⟨ready,.seq (.call (σ' := first) hFirstArgs (by simp [OracleNativeExpressionReads])
    hKeys hFirstDepth hFirstTrack) (.call (σ' := second) hSecondArgs
    (by simp [OracleNativeExpressionReads]) hChannels hSecondDepth hSecondTrack),?_,?_,?_⟩
  · intro i hi
    obtain ⟨hKeyInit,hKeySeg⟩ := hFirstPost i hi
    refine ⟨hKeyInit.mono hSecondTrack.keeps,hKeySeg.congr (fun j hj => hSecondFrame _ ?_),
      (hSecondPost i hi).1,(hSecondPost i hi).2⟩
    have hLen := (hKeyRows _ (hInput i hi).1).1
    unfold Outside
    unfold Apart at hDests
    omega
  · intro z hz hz'
    exact (hSecondFrame z hz').trans (hFirstFrame z hz)
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]
    omega

end APSPResearch

end

/-! ### merged from `OracleLightGatheredPackedPhaseInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def gatheredPackedPhaseOffsets : List ℕ := [62,63,79,68,80,81]

private def gatheredPackedPhaseExprs : List Expr :=
  gatheredPackedPhaseOffsets.map fun i => M (v 0 +' k i)

def selectorLowGatheredPackedPhaseArgs (μ : ℕ → ℤ) (cfg : ℕ) : List ℤ :=
  gatheredPackedPhaseOffsets.map fun i => μ (cfg+i)

/-- Gather both packed input tables before entering the installed planner.
Slots 79 and 80 name the source tables. Slot 81 names the compact channel table. -/
def selectorLowGatheredPackedPhaseBody (pGather pBatch : ℕ) : Stmt :=
  .call pGather gatheredPackedPhaseExprs 3 ;;
  .call pBatch [v 0,v 1,v 2] 0

theorem selectorLowGatheredPackedPhaseArgs_eq {μ : ℕ → ℤ}
    {cfg ids count keySource keys channelSource channels : ℕ}
    (hId : μ (cfg+62) = (ids : ℤ)) (hCount : μ (cfg+63) = (count : ℤ))
    (hKeySource : μ (cfg+79) = (keySource : ℤ)) (hKeys : μ (cfg+68) = (keys : ℤ))
    (hChannelSource : μ (cfg+80) = (channelSource : ℤ))
    (hChannels : μ (cfg+81) = (channels : ℤ)) :
    selectorLowGatheredPackedPhaseArgs μ cfg = [ids,count,keySource,keys,channelSource,channels] := by
  simp [selectorLowGatheredPackedPhaseArgs,gatheredPackedPhaseOffsets,hId,hCount,hKeySource,hKeys,
    hChannelSource,hChannels]

private theorem gatheredPackedPhaseExprs_eval (μ : ℕ → ℤ) (cfg record dst : ℕ) :
    gatheredPackedPhaseExprs.map (·.val ⟨frame [cfg,record,dst],μ⟩) =
      selectorLowGatheredPackedPhaseArgs μ cfg := by
  unfold gatheredPackedPhaseExprs selectorLowGatheredPackedPhaseArgs
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  change μ ((cfg : ℤ)+(i : ℤ)).toNat = μ (cfg+i)
  rw [← Nat.cast_add,Int.toNat_natCast]

/-- Forward authenticated gathered rows at the actual batch call state. -/
theorem oracleLightSelectorLowGatheredPackedPhase_initialized
    {lim : Limits} {P : Program} {d t cfg record dst pGather pBatch : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {gather batch : Stmt}
    (Ready Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hGather : P[pGather]? = some gather) (hBatch : P[pBatch]? = some batch)
    (hFields : ∀ i ∈ gatheredPackedPhaseOffsets, (cfg : ℤ)+i ∈ live)
    (h : Exec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hPrepare : ∀ after work,
      Exec lim P (d+1) gather ⟨frame (selectorLowGatheredPackedPhaseArgs μ cfg),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) gather
        ⟨frame (selectorLowGatheredPackedPhaseArgs μ cfg),μ⟩ after work live ready ∧ Ready after.mem ready)
    (hRun : ∀ (before after : State) work ready, live ⊆ ready → Ready before.mem ready →
      Exec lim P (d+1) batch ⟨frame [cfg,record,dst],before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) batch
        ⟨frame [cfg,record,dst],before.mem⟩ after work ready final ∧ Result after.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t live final ∧ Result out.mem final := by
  have hEval := gatheredPackedPhaseExprs_eval μ cfg record dst
  unfold selectorLowGatheredPackedPhaseBody at h ⊢
  cases h with | seq hPrep hCall =>
  cases hPrep with | @call _ _ gathered _ _ _ _ prepTime hPrepArgs hPrepCode hPrepDepth hPrep =>
  cases hCall with | @call _ _ output _ _ _ _ runTime hRunArgs hRunCode hRunDepth hRunTrace =>
  rw [hGather,Option.some.injEq] at hPrepCode
  rw [hBatch,Option.some.injEq] at hRunCode
  cases hPrepCode
  cases hRunCode
  rw [hEval] at hPrep
  obtain ⟨ready,hPrepTrack,hReady⟩ := hPrepare gathered prepTime hPrep
  obtain ⟨final,hRunTrack,hResult⟩ := hRun gathered output runTime ready hPrepTrack.keeps hReady
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRunTrace)
  refine ⟨final,.seq (r' := ready) (.call (σ' := gathered) hPrepArgs ?_ hGather hPrepDepth ?_)
    (.call (σ' := output) hRunArgs (by simp [OracleNativeExpressionReads]) hBatch hRunDepth ?_),hResult⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact ⟨⟨trivial,trivial⟩,hFields i hi⟩
  · rwa [hEval]
  · simpa [frame,Expr.val,Function.update_of_ne] using hRunTrack


/-- Run the concrete gather and ABI relay, supplying all exact row
certificates to the packed planner at its actual entry state. -/
theorem oracleLightSelectorLowGatheredConfiguredPackedPhase_initialized
    {lim : Limits} {P : Program} {d t pGather pBatch pPacked pKeys pChannels pCopy
      cfg record dst ids count keySource keys channelSource channels total : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {packed : Stmt}
    (request : ℕ → ℕ) (keyRow channelRow : ℕ → List ℤ)
    (Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hGather : P[pGather]? = some (selectorLowGatherPackedBucketBody pKeys pChannels))
    (hBatch : P[pBatch]? = some (selectorLowConfiguredPackedPhaseBody pPacked))
    (hPacked : P[pPacked]? = some packed)
    (hKeys : P[pKeys]? = some (selectorLowPackedBucketRowsBody pCopy 8))
    (hChannels : P[pChannels]? = some (selectorLowPackedBucketRowsBody pCopy 3))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (8 : ℤ) ≤ lim.word) (hIds : ids+count ≤ lim.space)
    (hKeySource : keySource+8*total ≤ lim.space)
    (hChannelSource : channelSource+3*total ≤ lim.space)
    (hKeyDest : keys+8*count ≤ lim.space) (hChannelDest : channels+3*count ≤ lim.space)
    (hIdsKey : Apart ids count keys (8*count))
    (hIdsChannel : Apart ids count channels (3*count))
    (hKeySep : Apart keySource (8*total) keys (8*count))
    (hChannelSep : Apart channelSource (3*total) channels (3*count))
    (hChannelKey : Apart channelSource (3*total) keys (8*count))
    (hDests : Apart keys (8*count) channels (3*count))
    (hInput : ∀ i < count, request i < total ∧ μ (ids+i) = (request i : ℤ))
    (hKeyRows : ∀ i < total, (keyRow i).length = 8 ∧ Seg μ (keySource+8*i) (keyRow i))
    (hChannelRows : ∀ i < total, (channelRow i).length = 3 ∧ Seg μ (channelSource+3*i) (channelRow i))
    (hIdsLive : OracleWalshInitializedRange live ids count)
    (hKeyLive : OracleWalshInitializedRange live keySource (((8*total : ℕ) : ℤ)))
    (hChannelLive : OracleWalshInitializedRange live channelSource (((3*total : ℕ) : ℤ)))
    (hIdField : (cfg : ℤ)+62 ∈ live) (hCountField : (cfg : ℤ)+63 ∈ live)
    (hStaticLive : OracleWalshInitializedRange live ((cfg : ℤ)+68) 14)
    (hArgs : selectorLowGatheredPackedPhaseArgs μ cfg = [ids,count,keySource,keys,channelSource,channels])
    (h : Exec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hRun : ∀ (before after : State) work ready, live ⊆ ready →
      (∀ i < count, OracleWalshInitializedRange ready (((keys+8*i : ℕ) : ℤ)) 8 ∧
        Seg before.mem (keys+8*i) (keyRow (request i)) ∧
        OracleWalshInitializedRange ready (((channels+3*i : ℕ) : ℤ)) 3 ∧
        Seg before.mem (channels+3*i) (channelRow (request i))) →
      (∀ z, Outside keys (8*count) z → Outside channels (3*count) z → before.mem z = μ z) →
      Exec lim P (d+2) packed ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) packed
        ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work ready final ∧
        Result after.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t live final ∧ Result out.mem final := by
  let Ready (mem : ℕ → ℤ) (r : Set ℤ) :=
    (∀ i < count, OracleWalshInitializedRange r (((keys+8*i : ℕ) : ℤ)) 8 ∧
      Seg mem (keys+8*i) (keyRow (request i)) ∧
      OracleWalshInitializedRange r (((channels+3*i : ℕ) : ℤ)) 3 ∧
      Seg mem (channels+3*i) (channelRow (request i))) ∧
    (∀ z, Outside keys (8*count) z → Outside channels (3*count) z → mem z = μ z)
  refine oracleLightSelectorLowGatheredPackedPhase_initialized Ready Result hGather hBatch ?_ h ?_ ?_
  · intro i hi
    simp only [gatheredPackedPhaseOffsets,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hIdField
    · exact hCountField
    · convert hStaticLive 11 (by decide) (by decide) using 1 <;> omega
    · convert hStaticLive 0 (by decide) (by decide) using 1 <;> omega
    · convert hStaticLive 12 (by decide) (by decide) using 1 <;> omega
    · convert hStaticLive 13 (by decide) (by decide) using 1 <;> omega
  · intro after work hTrace
    rw [hArgs] at hTrace
    obtain ⟨ready,hInit,hRows,hKeep,_⟩ := oracleLightSelectorLowGatherPackedBucket_initialized
      request keyRow channelRow hKeys hChannels hCopy (by omega) hSpace hWidth hIds hKeySource
      hChannelSource hKeyDest hChannelDest hIdsKey hIdsChannel hKeySep hChannelSep hChannelKey hDests
      hInput hKeyRows hChannelRows hIdsLive hKeyLive hChannelLive hTrace
    exact ⟨ready,by rwa [hArgs],hRows,hKeep⟩
  · intro before after work ready hKeep hReady hTrace
    have hTail : OracleWalshInitializedRange ready ((cfg : ℤ)+68) 11 := fun i h0 h11 =>
      hKeep (hStaticLive i h0 (by omega))
    exact oracleLightSelectorLowConfiguredPackedPhase_initialized Result hPacked (hKeep hCountField)
      hTail hTrace (fun after' work' hRunTrace =>
        hRun before after' work' ready hKeep hReady.1 hReady.2 hRunTrace)

end APSPResearch

end

/-! ### merged from `OracleLightPackedKeySourceSweepInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

private theorem packedKeyJob_relay_initialized
    {lim : Limits} {P : Program} {d t pWork context row dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {code : Stmt}
    (Result : (ℕ → ℤ) → Set ℤ → Prop) (fuel : ℕ)
    (hWork : P[pWork]? = some code)
    (hContext : OracleWalshInitializedRange r (((context+8*row : ℕ) : ℤ)) 8)
    (h : Exec lim P d (selectorLowPackedKeyJobBody pWork) ⟨frame [context,row,dst],μ⟩ out t)
    (hRun : ∀ after work,
      Exec lim P (d+1) code ⟨frame (selectorLowPackedKeyJobArgs μ context row dst),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) code
        ⟨frame (selectorLowPackedKeyJobArgs μ context row dst),μ⟩ after work r ready ∧
        Result after.mem ready ∧ work ≤ fuel) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedKeyJobBody pWork)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ Result out.mem ready ∧ t ≤ fuel+100 := by
  unfold selectorLowPackedKeyJobBody at h ⊢
  cases h with | seq hSet hCall =>
  cases hSet with | set hSet =>
  cases hCall with | @call _ _ written _ _ _ _ work hArgs hCode hDepth hRun' =>
  rw [hWork,Option.some.injEq] at hCode
  cases hCode
  let inputs : List Expr := (List.range 9).map fun j => if j = 8 then v 2 else M (v 3 +' k j)
  let caller := State.mk (Function.update (frame [context,row,dst]) 3 ((context : ℤ)+8*row)) μ
  have hArgsEq : inputs.map (·.val caller) = selectorLowPackedKeyJobArgs μ context row dst := by
    simp only [inputs,selectorLowPackedKeyJobArgs,List.map_map]
    apply List.map_congr_left
    intro j _
    by_cases hJ : j = 8
    · simp [hJ,caller,frame,Expr.val,Function.update_of_ne]
    · have hAddr : ((context : ℤ)+8*row+j).toNat = context+8*row+j := by omega
      simp [hJ,caller,Expr.val,Op.eval,hAddr]
  change Exec lim P (d+1) code ⟨frame (inputs.map (·.val caller)),μ⟩ written work at hRun'
  rw [hArgsEq] at hRun'
  obtain ⟨ready,hTrack,hResult,hCost⟩ := hRun written work hRun'
  refine ⟨ready,.seq (.set hSet (by simp [OracleNativeExpressionReads]))
    (.call (σ' := written) hArgs ?_ hWork hDepth ?_),hResult,?_⟩
  · intro e he
    change e ∈ inputs at he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    by_cases hLast : j = 8
    · simp [hLast,OracleNativeExpressionReads]
    · simp only [hLast,ite_false]
      refine ⟨⟨trivial,trivial⟩,?_⟩
      have hj' := List.mem_range.mp hj
      change (context : ℤ)+8*(row : ℤ)+(j : ℤ) ∈ r
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hContext j (by positivity) (by omega)
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame (inputs.map (·.val caller)),μ⟩ _ _ _ _
    rwa [hArgsEq]
  · have hArgCost : (inputs.map Expr.cost).sum ≤ 65 := by decide +kernel
    change (v 0 +' k 8 *' v 1).cost+1+((inputs.map Expr.cost).sum+2+work) ≤ fuel+100
    simp only [Expr.cost]
    omega

private theorem packedKeySourceSweep_indexed_initialized
    {lim : Limits} {P : Program} {d t pBlock context dst count fuel : ℕ}
    {a b : State} {r : Set ℤ} {block : Stmt}
    (inv : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hBlock : P[pBlock]? = some block)
    (h : Exec lim P d (selectorLowOuterBlocksBody pBlock) a b t)
    (hCount : a.loc 2 = (count : ℤ)) (hIndex : a.loc 4 = 0)
    (hContext : a.loc 0 = (context : ℤ)) (hDst : a.loc 1 = (dst : ℤ))
    (hWidth : a.loc 3 = 8) (hInv : inv 0 a.mem r)
    (hNext : ∀ (before after : State) work live j, j < count → r ⊆ live → inv j before.mem live →
      before.loc 0 = (context : ℤ) → before.loc 4 = (j : ℤ) →
      before.loc 1 = (dst : ℤ)+(j : ℤ)*8 →
      Exec lim P (d+1) block ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) block
        ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work live ready ∧
        inv (j+1) after.mem ready ∧ work ≤ fuel) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pBlock) a b t r ready ∧
      inv count b.mem ready ∧ t ≤ count*(fuel+55)+5 := by
  suffices aux : ∀ work code start finish (live : Set ℤ) (left : ℕ),
      Exec lim P d code start finish work → code = selectorLowOuterBlocksBody pBlock →
      r ⊆ live → start.loc 2 = (left : ℤ) → start.loc 3 = 8 →
      left ≤ count → inv (count-left) start.mem live →
      start.loc 0 = (context : ℤ) → start.loc 4 = ((count-left : ℕ) : ℤ) →
      start.loc 1 = (dst : ℤ)+((count-left : ℕ) : ℤ)*8 →
      ∃ ready, OracleNativeInitializedExec lim P d code start finish work live ready ∧
        inv count finish.mem ready ∧ work ≤ left*(fuel+55)+5 by
    exact aux t _ a b r count h rfl Set.Subset.rfl hCount hWidth le_rfl
      (by simpa using hInv) hContext (by simpa using hIndex) (by simpa using hDst)
  clear h hCount hIndex hContext hDst hWidth hInv
  intro work code start finish live left hExec hCode hKeep hLeft hWidth hBound hInv hCtx hIdx hOut
  unfold selectorLowOuterBlocksBody at hCode
  induction hExec generalizing live left with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hL : left = 0 := by simp only [Cond.Holds,Expr.val,hLeft] at hc; omega
    subst left
    exact ⟨live,.whileFalse hs hc (by trivial),by simpa using hInv,by simp [Cond.cost,Expr.cost]⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hL : 0 < left := by simpa [Cond.Holds,Expr.val,hLeft] using hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
    cases hRound with | seq hCall hTail =>
    cases hCall with | @call _ _ next _ _ _ _ cost hArgs hC hDep hRun =>
    rw [hBlock,Option.some.injEq] at hC
    cases hC
    obtain ⟨ready,hTrack,hNextInv,hCost⟩ := hNext start next cost live (count-(n+1))
      (by omega) hKeep hInv hCtx hIdx hOut (by simpa [Expr.val] using hRun)
    cases hTail with | seq hShift hTail =>
    cases hShift with | set hShift =>
    cases hTail with | seq hDec hIndexStep =>
    cases hDec with | set hDec =>
    cases hIndexStep with | set hIndexStep =>
    have hNat : count-(n+1)+1 = count-n := by omega
    have hInt : ((count-n : ℕ) : ℤ) = ((count-(n+1) : ℕ) : ℤ)+1 := by omega
    obtain ⟨final,hTail,hFinal,hTailCost⟩ := ih hNext ready n rfl (hKeep.trans hTrack.keeps)
      (by simp [Expr.val,Op.eval,hLeft]) (by simp [Function.update_of_ne,hWidth]) (by omega)
      (by simpa only [hNat] using hNextInv) (by simpa [Function.update_of_ne] using hCtx)
      (by simp [Expr.val,Op.eval,Function.update_of_ne,hIdx,hInt])
      (by simp [Expr.val,Op.eval,Function.update_of_ne,hOut,hWidth,hInt,add_mul,add_assoc])
    refine ⟨final,.whileTrue hs hc (by trivial)
      (.seq (.call (σ' := next) hArgs (by simp [OracleNativeExpressionReads]) hBlock hDep ?_)
        (.seq (.set hShift (by trivial)) (.seq (.set hDec (by trivial)) (.set hIndexStep (by trivial)))))
      hTail,hFinal,?_⟩
    · simpa [Expr.val] using hTrack
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,Cond.cost,Nat.succ_mul]
      omega
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode


namespace SelectorLowPackedMaskRequest

noncomputable def keyInput {k : ℕ} (q : SelectorLowPackedMaskRequest k) (scratch : ℕ) :
    SelectorLowPackedKeyInput k :=
  SelectorLowPackedKeyInput.ofMasks scratch q.inside q.cap q.labels q.slot

theorem keyInput_cell {k : ℕ} (q : SelectorLowPackedMaskRequest k) (scratch z : ℕ)
    (h : (q.keyInput scratch).InputCell z) : ¬ Outside scratch (6*(k+k)) z := by
  have hSlots : (q.keyInput scratch).slots ≤ k+k := by
    change (retainedIndices (selectorLowFlatSlotMask q.slot)).length ≤ k+k
    rw [retainedIndices_length]
    simpa using Finset.card_le_univ (selectorLowFlatSlotMask q.slot)
  change ¬ Outside scratch (k+k) z ∨ ¬ Outside (scratch+(k+k)) (k+k) z ∨
    ¬ Outside (scratch+2*(k+k)) (k+k) z ∨
    ¬ Outside (scratch+4*(k+k)) (q.keyInput scratch).slots z at h
  unfold Outside at *
  omega

end SelectorLowPackedMaskRequest

/-- The descriptor and every backing range are available together. -/
structure SelectorLowPackedKeySourceReady {k : ℕ} (q : SelectorLowPackedKeyInput k)
    (mem : ℕ → ℤ) (live : Set ℤ) (addr powers radices : ℕ) : Prop where
  descriptor : Seg mem addr (q.args powers radices)
  descriptorLive : OracleWalshInitializedRange live addr 8
  loaded : q.Loaded mem
  labelsA : OracleWalshInitializedRange live q.labelsA (k+k : ℕ)
  labelsB : OracleWalshInitializedRange live q.labelsB (k+k : ℕ)
  window : OracleWalshInitializedRange live q.window (k+k : ℕ)
  sites : OracleWalshInitializedRange live q.sites q.slots

/-- Decode all incoming mask requests into independently preserved
backing arenas, writing the corresponding table of packed key descriptors. -/
theorem oracleLightSelectorLowPackedKeySourceSweep_initialized
    {lim : Limits} {P : Program} {d t pJob pPrepare pDecode pWrite pBits pLists
      context dst count k powers : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (request : Fin count → SelectorLowPackedMaskRequest k) (scratch : Fin count → ℕ)
    (keep : ℕ → Prop)
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pPrepare))
    (hPrepare : P[pPrepare]? = some (selectorLowPackedKeySourceRecordBody pDecode pWrite))
    (hDecode : P[pDecode]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hWrite : P[pWrite]? = some selectorLowPackedKeyInputWriteBody)
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hDst : dst+8*count ≤ lim.space)
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hScratch : ∀ i, scratch i+6*(k+k) ≤ lim.space)
    (hPowSep : ∀ i, Apart powers (k+k) (scratch i) (6*(k+k)))
    (hScratchOut : ∀ i, Apart (scratch i) (6*(k+k)) dst (8*count))
    (hScratchSep : ∀ i j, i ≠ j → Apart (scratch i) (6*(k+k)) (scratch j) (6*(k+k)))
    (hKeepDst : ∀ z, keep z → Outside dst (8*count) z)
    (hKeepScratch : ∀ i z, keep z → Outside (scratch i) (6*(k+k)) z)
    (hKeepContext : ∀ i : Fin count, ∀ o < 8, keep (context+8*i.val+o))
    (hKeepPower : ∀ i < k+k, keep (powers+i))
    (hRows : ∀ i : Fin count, Seg μ (context+8*i.val) ((request i).args powers (scratch i)))
    (hContextLive : ∀ i : Fin count, OracleWalshInitializedRange r (((context+8*i.val : ℕ) : ℤ)) 8)
    (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowerLive : OracleWalshInitializedRange r powers (k+k : ℕ))
    (hWords : ∀ i, ∀ w ∈ ((request i).keyInput (scratch i)).args powers (powers+(k+k)+1),
      |w| ≤ lim.word)
    (h : Exec lim P d (selectorLowOuterBlocksBody pJob) ⟨frame [context,dst,count,8,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pJob)
      ⟨frame [context,dst,count,8,0],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (((8*count : ℕ) : ℤ)) ∧
      (∀ i : Fin count,
        SelectorLowPackedKeySourceReady ((request i).keyInput (scratch i)) out.mem ready
          (dst+8*i.val) powers (powers+(k+k)+1)) ∧
      (∀ z, keep z → out.mem z = μ z) ∧
      t ≤ count*(selectorLowKeyInputsFromMasksTime (k+k)+255)+5 := by
  let inv (j : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :=
    (∀ z, keep z → mem z = μ z) ∧
    ∀ i : Fin count, i.val < j →
      SelectorLowPackedKeySourceReady ((request i).keyInput (scratch i)) mem live
        (dst+8*i.val) powers (powers+(k+k)+1)
  have hInit : inv 0 μ r := ⟨fun _ _ => rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨ready,hTrack,hFinal,hCost⟩ := packedKeySourceSweep_indexed_initialized
    (fuel := selectorLowKeyInputsFromMasksTime (k+k)+200)
    inv hJob h rfl rfl rfl rfl rfl hInit (fun before after work live j hj hKeep hInv hC hJ hD hExec => by
      let i : Fin count := ⟨j,hj⟩
      let q := request i
      let addr := dst+8*j
      have hRow : Seg before.mem (context+8*j) (q.args powers (scratch i)) :=
        (hRows i).congr (fun o ho => hInv.1 _ (hKeepContext i o (by simpa [q,SelectorLowPackedMaskRequest.args] using ho)))
      have hRun : Exec lim P (d+1) (selectorLowPackedKeyJobBody pPrepare)
          ⟨frame [context,j,addr],before.mem⟩ after work := by
        simpa [hC,hJ,hD,addr,Nat.cast_add,Nat.cast_mul,mul_comm] using hExec
      have hAddrSep : Apart (scratch i) (6*(k+k)) addr 8 := by
        have hSep := hScratchOut i
        unfold Apart at *
        dsimp [addr]
        omega
      let Result (mem : ℕ → ℤ) (live : Set ℤ) := inv (j+1) mem live
      obtain ⟨next,hNext,hStep,hFuel⟩ := packedKeyJob_relay_initialized Result
        (selectorLowKeyInputsFromMasksTime (k+k)+100) hPrepare
        ((hContextLive i).mono hKeep) hRun (fun written spent hWork => by
          rw [selectorLowPackedKeyJobArgs_of_loaded (by simp [q,SelectorLowPackedMaskRequest.args]) hRow] at hWork
          obtain ⟨final,hAuth,hLoaded,hA,hB,hWin,hSites,hRowLive,hWritten,hFrame,hTime⟩ :=
            oracleLightSelectorLowPackedKeySourceRecord_initialized q.inside q.cap q.labels q.slot
              hDecode hWrite hBits hLists (by omega) hSpace hSmall hPow (hScratch i) (hPowSep i) hBound
              (fun a ha => (hInv.1 _ (hKeepPower a ha)).trans (hPowers a ha))
              (hPowerLive.mono hKeep) (by dsimp [addr]; omega) hAddrSep (hWords i) hWork
          refine ⟨final,?_,⟨?_,?_⟩,hTime⟩
          · rwa [selectorLowPackedKeyJobArgs_of_loaded (by simp [q,SelectorLowPackedMaskRequest.args]) hRow]
          · intro z hz
            exact (hFrame z (hKeepScratch i _ hz) (by
              have hOut := hKeepDst z hz
              unfold Outside at *
              dsimp [addr]
              omega)).trans (hInv.1 z hz)
          · intro x hx
            by_cases heq : x = i
            · subst x
              exact ⟨hWritten,hRowLive,hLoaded,hA,hB,hWin,hSites⟩
            · have hxj : x.val < j := by
                have hNe : x.val ≠ j := fun hEq => heq (Fin.ext hEq)
                omega
              have hOld := hInv.2 x hxj
              have hScratch' := hScratchOut x
              have hTable := hScratchOut i
              have hPair := hScratchSep x i heq
              have hLoaded' : ((request x).keyInput (scratch x)).Loaded written.mem := hOld.loaded.frame (fun z hz => by
                have hz' := (request x).keyInput_cell (scratch x) z hz
                unfold Outside Apart at *
                dsimp [addr] at *
                exact hFrame z (by omega) (by omega))
              have hSeg' : Seg written.mem (dst+8*x.val) (((request x).keyInput (scratch x)).args
                  powers (powers+(k+k)+1)) := hOld.descriptor.congr (fun o ho => by
                have ho' : o < 8 := ho
                unfold Outside Apart at *
                dsimp [addr] at *
                exact hFrame _ (by omega) (by omega))
              exact ⟨hSeg',hOld.descriptorLive.mono hAuth.keeps,hLoaded',
                hOld.labelsA.mono hAuth.keeps,hOld.labelsB.mono hAuth.keeps,
                hOld.window.mono hAuth.keeps,hOld.sites.mono hAuth.keeps⟩)
      refine ⟨next,?_,hStep,by omega⟩
      simpa [hC,hJ,hD,addr,Nat.cast_add,Nat.cast_mul,mul_comm] using hNext)
  have hRows' (i : Fin count) := hFinal.2 i i.isLt
  refine ⟨ready,hTrack,?_,hRows',hFinal.1,by
    simpa [Nat.add_assoc] using hCost⟩
  intro z hz hz'
  let j := z.toNat/8
  let off := z.toNat%8
  have hj : j < count := by dsimp [j]; omega
  let i : Fin count := ⟨j,hj⟩
  have hOff : off < 8 := Nat.mod_lt _ (by decide)
  have hSum : (dst : ℤ)+z = ((dst+8*j : ℕ) : ℤ)+(off : ℤ) := by dsimp [j,off]; omega
  rw [hSum]
  exact (hRows' i).descriptorLive off (by positivity) (by exact_mod_cast hOff)


/-- A gather changes the descriptor address while retaining the
authenticated backing arrays referenced by that descriptor. -/
theorem SelectorLowPackedKeySourceReady.gather {k : ℕ}
    {q : SelectorLowPackedKeyInput k} {mem out : ℕ → ℤ} {live ready : Set ℤ}
    {src dst powers radices : ℕ}
    (hSource : SelectorLowPackedKeySourceReady q mem live src powers radices)
    (hLive : live ⊆ ready)
    (hRow : Seg out dst (q.args powers radices))
    (hRowLive : OracleWalshInitializedRange ready dst 8)
    (hFrame : ∀ z, q.InputCell z → out z = mem z) :
    SelectorLowPackedKeySourceReady q out ready dst powers radices :=
  ⟨hRow,hRowLive,hSource.loaded.frame hFrame,hSource.labelsA.mono hLive,hSource.labelsB.mono hLive,
    hSource.window.mono hLive,hSource.sites.mono hLive⟩

/-- Recover the planner-ready key descriptor and its live backing spans
for each row of the bucket, in the same order as the gathered channel rows. -/
theorem selectorLowGatheredPackedKeySources_ready
    {k total count keySource keyContext channels powers radices : ℕ}
    {μ mem : ℕ → ℤ} {live ready : Set ℤ}
    (source : Fin total → SelectorLowPackedMaskRequest k) (scratch : Fin total → ℕ)
    (select : Fin count → Fin total)
    (hSource : ∀ i, SelectorLowPackedKeySourceReady ((source i).keyInput (scratch i)) μ live
      (keySource+8*i.val) powers radices)
    (hLive : live ⊆ ready)
    (hGatherRows : ∀ i : Fin count, Seg mem (keyContext+8*i.val)
      (((source (select i)).keyInput (scratch (select i))).args powers radices))
    (hGatherLive : ∀ i : Fin count, OracleWalshInitializedRange ready (((keyContext+8*i.val : ℕ) : ℤ)) 8)
    (hKeep : ∀ z, Outside keyContext (8*count) z → Outside channels (3*count) z → mem z = μ z)
    (hKeysScratch : ∀ i, Apart (scratch i) (6*(k+k)) keyContext (8*count))
    (hChannelsScratch : ∀ i, Apart (scratch i) (6*(k+k)) channels (3*count)) :
    ∀ i : Fin count, SelectorLowPackedKeySourceReady ((source (select i)).keyInput (scratch (select i)))
      mem ready (keyContext+8*i.val) powers radices := by
  intro i
  refine (hSource (select i)).gather hLive (hGatherRows i) (hGatherLive i) ?_
  intro z hz
  have hWithin := (source (select i)).keyInput_cell (scratch (select i)) z hz
  have hKeySep := hKeysScratch (select i)
  have hChannelSep := hChannelsScratch (select i)
  unfold Outside Apart at *
  exact hKeep z (by omega) (by omega)

/-- Reindex one authenticated source table by the same natural request
IDs used by the actual gather, including the length check for each row. -/
theorem selectorLowPackedKeySources_rows
    {k total keySource powers radices : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (source : Fin total → SelectorLowPackedMaskRequest k) (scratch : Fin total → ℕ)
    (hSource : ∀ i, SelectorLowPackedKeySourceReady ((source i).keyInput (scratch i)) μ r
      (keySource+8*i.val) powers radices) :
    let row := fun i => if hi : i < total then
      (((source ⟨i,hi⟩).keyInput (scratch ⟨i,hi⟩)).args powers radices) else []
    ∀ i < total, (row i).length = 8 ∧ Seg μ (keySource+8*i) (row i) := by
  intro row i hi
  have hRow : row i = (((source ⟨i,hi⟩).keyInput (scratch ⟨i,hi⟩)).args powers radices) :=
    dif_pos hi
  rw [hRow]
  exact ⟨rfl,(hSource ⟨i,hi⟩).descriptor⟩


/-- At the actual packed planner call, each compact descriptor refers to
the same authenticated backing arrays produced by the all-request sweep. -/
theorem oracleLightSelectorLowGatheredPackedPhase_fromSource_initialized
    {lim : Limits} {P : Program} {d t pGather pBatch pPacked pKeys pChannels pCopy
      cfg record dst ids count keySource keys channelSource channels total k M powers radices : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {packed : Stmt}
    (source : Fin total → SelectorLowPackedMaskRequest k) (scratch : Fin total → ℕ)
    (channel : Fin total → SelectorLowCanonicalJobSpec M k) (right : Bool)
    (select : Fin count → Fin total)
    (Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hGather : P[pGather]? = some (selectorLowGatherPackedBucketBody pKeys pChannels))
    (hBatch : P[pBatch]? = some (selectorLowConfiguredPackedPhaseBody pPacked))
    (hPacked : P[pPacked]? = some packed)
    (hKeys : P[pKeys]? = some (selectorLowPackedBucketRowsBody pCopy 8))
    (hChannels : P[pChannels]? = some (selectorLowPackedBucketRowsBody pCopy 3))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : (8 : ℤ) ≤ lim.word) (hIds : ids+count ≤ lim.space)
    (hKeySource : keySource+8*total ≤ lim.space)
    (hChannelSource : channelSource+3*total ≤ lim.space)
    (hKeyDest : keys+8*count ≤ lim.space) (hChannelDest : channels+3*count ≤ lim.space)
    (hIdsKey : Apart ids count keys (8*count))
    (hIdsChannel : Apart ids count channels (3*count))
    (hKeySep : Apart keySource (8*total) keys (8*count))
    (hChannelSep : Apart channelSource (3*total) channels (3*count))
    (hChannelKey : Apart channelSource (3*total) keys (8*count))
    (hDests : Apart keys (8*count) channels (3*count))
    (hInput : ∀ i : Fin count, μ (ids+i.val) = ((select i).val : ℤ))
    (hSources : ∀ i, SelectorLowPackedKeySourceReady ((source i).keyInput (scratch i)) μ live
      (keySource+8*i.val) powers radices)
    (hChannelRows : ∀ i : Fin total, Seg μ (channelSource+3*i.val) ((channel i).gatherChannel right))
    (hKeysScratch : ∀ i, Apart (scratch i) (6*(k+k)) keys (8*count))
    (hChannelsScratch : ∀ i, Apart (scratch i) (6*(k+k)) channels (3*count))
    (hIdsLive : OracleWalshInitializedRange live ids count)
    (hKeyLive : OracleWalshInitializedRange live keySource (((8*total : ℕ) : ℤ)))
    (hChannelLive : OracleWalshInitializedRange live channelSource (((3*total : ℕ) : ℤ)))
    (hIdField : (cfg : ℤ)+62 ∈ live) (hCountField : (cfg : ℤ)+63 ∈ live)
    (hStaticLive : OracleWalshInitializedRange live ((cfg : ℤ)+68) 14)
    (hArgs : selectorLowGatheredPackedPhaseArgs μ cfg = [ids,count,keySource,keys,channelSource,channels])
    (h : Exec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hRun : ∀ (before after : State) work ready, live ⊆ ready →
      (∀ i : Fin count, SelectorLowPackedKeySourceReady ((source (select i)).keyInput (scratch (select i)))
        before.mem ready (keys+8*i.val) powers radices) →
      (∀ i : Fin count, OracleWalshInitializedRange ready (((channels+3*i.val : ℕ) : ℤ)) 3 ∧
        Seg before.mem (channels+3*i.val) ((channel (select i)).gatherChannel right)) →
      (∀ z, Outside keys (8*count) z → Outside channels (3*count) z → before.mem z = μ z) →
      Exec lim P (d+2) packed ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) packed
        ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work ready final ∧
        Result after.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGatheredPackedPhaseBody pGather pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t live final ∧ Result out.mem final := by
  let request (i : ℕ) := if hi : i < count then (select ⟨i,hi⟩).val else 0
  let keyRow (i : ℕ) := if hi : i < total then
    (((source ⟨i,hi⟩).keyInput (scratch ⟨i,hi⟩)).args powers radices) else []
  let channelRow (i : ℕ) := if hi : i < total then (channel ⟨i,hi⟩).gatherChannel right else []
  refine oracleLightSelectorLowGatheredConfiguredPackedPhase_initialized request keyRow channelRow Result
    hGather hBatch hPacked hKeys hChannels hCopy hDepth hSpace hWidth hIds hKeySource hChannelSource
    hKeyDest hChannelDest hIdsKey hIdsChannel hKeySep hChannelSep hChannelKey hDests ?_ ?_ ?_
    hIdsLive hKeyLive hChannelLive hIdField hCountField hStaticLive hArgs h ?_
  · intro i hi
    simpa [request,hi] using And.intro (select ⟨i,hi⟩).isLt (hInput ⟨i,hi⟩)
  · exact selectorLowPackedKeySources_rows source scratch hSources
  · intro i hi
    exact ⟨by simp [channelRow,hi,SelectorLowCanonicalJobSpec.gatherChannel],
      by simpa [channelRow,hi] using hChannelRows ⟨i,hi⟩⟩
  · intro before after work ready hLive hRows hKeep hExec
    have hKeyRows (i : Fin count) : Seg before.mem (keys+8*i.val)
        (((source (select i)).keyInput (scratch (select i))).args powers radices) := by
      simpa [request,keyRow,i.isLt,(select i).isLt] using (hRows i.val i.isLt).2.1
    have hChannelRows' (i : Fin count) : OracleWalshInitializedRange ready
        (((channels+3*i.val : ℕ) : ℤ)) 3 ∧
        Seg before.mem (channels+3*i.val) ((channel (select i)).gatherChannel right) := by
      simpa [request,channelRow,i.isLt,(select i).isLt] using (hRows i.val i.isLt).2.2
    have hReady := selectorLowGatheredPackedKeySources_ready source scratch select hSources hLive
      hKeyRows (fun i => (hRows i.val i.isLt).1) hKeep hKeysScratch hChannelsScratch
    exact hRun before after work ready hLive hReady hChannelRows' hKeep hExec

end APSPResearch

end

/-! ### merged from `OracleLightRankedLowPhaseInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Track the existing ranked job's five configuration reads and pass
the decoded record, including its initialized span, to the phase body. -/
theorem oracleLightSelectorLowRankedPhaseJob_initialized
    {lim : Limits} {P : Program} {d t pDecode pPhase cfg rank dst divisors fr powers bits record : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {decode phase : Stmt}
    (Decoded Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hDecode : P[pDecode]? = some decode) (hPhase : P[pPhase]? = some phase)
    (hFields : Seg μ cfg [divisors,fr,powers,bits,record])
    (hFieldsLive : OracleWalshInitializedRange live cfg 5)
    (h : Exec lim P d (selectorLowRankedPhaseJobBody pDecode pPhase)
      ⟨frame [cfg,rank,dst],μ⟩ out t)
    (hPrepare : ∀ after work,
      Exec lim P (d+1) decode
        ⟨frame [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7],μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) decode
        ⟨frame [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7],μ⟩ after work live ready ∧
        OracleWalshInitializedRange ready record 8 ∧ Decoded after.mem ready)
    (hRun : ∀ (before after : State) work ready, live ⊆ ready →
      OracleWalshInitializedRange ready record 8 → Decoded before.mem ready →
      Exec lim P (d+1) phase ⟨frame [cfg,record,dst],before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) phase
        ⟨frame [cfg,record,dst],before.mem⟩ after work ready final ∧ Result after.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRankedPhaseJobBody pDecode pPhase)
      ⟨frame [cfg,rank,dst],μ⟩ out t live final ∧ Result out.mem final := by
  have hLoad (j : ℕ) (hj : j < 5) :
      μ ((cfg : ℤ)+j).toNat = ([divisors,fr,powers,bits,record] : List ℤ)[j]'hj := by
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hFields j hj
  have h0 : μ cfg = (divisors : ℤ) := by simpa using hFields.get (i := 0) (by simp)
  have h1 : μ ((cfg : ℤ)+1).toNat = (fr : ℤ) := hLoad 1 (by decide)
  have h2 : μ ((cfg : ℤ)+2).toNat = (powers : ℤ) := hLoad 2 (by decide)
  have h3 : μ ((cfg : ℤ)+3).toNat = (bits : ℤ) := hLoad 3 (by decide)
  have h4 : μ ((cfg : ℤ)+4).toNat = (record : ℤ) := hLoad 4 (by decide)
  have h1N : μ (cfg+1) = (fr : ℤ) := hFields.get (i := 1) (by simp)
  unfold selectorLowRankedPhaseJobBody at h ⊢
  cases h with | seq hSet h =>
  cases h with | seq hApply hRunTrace =>
  cases hSet with | set hSet =>
  cases hApply with | @call _ _ prepared _ _ _ _ stepTime hArgs hCode hDepth hApply =>
  cases hRunTrace with | @call _ _ finished _ _ _ _ runTime hFinishArgs hFinishCode hFinishDepth hRunTrace =>
  rw [hDecode,Option.some.injEq] at hCode
  rw [hPhase,Option.some.injEq] at hFinishCode
  cases hCode
  cases hFinishCode
  obtain ⟨ready,hTrack,hRecord,hReady⟩ := hPrepare prepared stepTime (by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,h0,h1,h1N,h2,h3,h4,Nat.cast_add] using hApply)
  obtain ⟨final,hFinish,hResult⟩ := hRun prepared finished runTime ready hTrack.keeps hRecord hReady
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,h4] using hRunTrace)
  refine ⟨final,.seq (.set hSet ?_) (.seq (r' := ready) (.call (σ' := prepared) hArgs ?_ hDecode hDepth ?_)
    (.call (σ' := finished) hFinishArgs (by simp [OracleNativeExpressionReads]) hPhase hFinishDepth ?_)),hResult⟩
  · exact ⟨⟨trivial,trivial⟩,hFieldsLive 4 (by decide) (by decide)⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · trivial
    · exact ⟨trivial,by simpa using hFieldsLive 0 (by decide) (by decide)⟩
    · exact ⟨⟨trivial,trivial⟩,hFieldsLive 1 (by decide) (by decide)⟩
    · exact ⟨⟨trivial,trivial⟩,hFieldsLive 2 (by decide) (by decide)⟩
    · exact ⟨⟨trivial,trivial⟩,hFieldsLive 3 (by decide) (by decide)⟩
    · trivial
    · trivial
    · trivial
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,h0,h1,h1N,h2,h3,h4,Nat.cast_add] using hTrack
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,h4] using hFinish


private def rankedLowDecodeRound (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,M (v 1 +' v 8),v 2,v 3,v 4,v 6] 9 ;;
  .set 0 (M (v 6)) ;;
  .store (v 5 +' v 8) (v 9)

private theorem rankedLowDecodeRound_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDivisor : a.loc 1+a.loc 8 ∈ r)
    (hPowers : oracleLightDenseSpan r (a.loc 3) (a.loc 4))
    (h : Exec lim P d (rankedLowDecodeRound pDiv) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (rankedLowDecodeRound pDiv) a b t r ready ∧
      a.loc 5+a.loc 8 ∈ ready ∧ a.loc 6 ∈ ready := by
  unfold rankedLowDecodeRound at h ⊢
  cases h with | seq hCall h =>
  cases h with | seq hR hS =>
  cases hCall with | @call _ _ divided _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hDiv,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨mid,hTrack,hRemainder⟩ := selectorNatDivmod_initialized hMod hQuot hRun (by exact hPowers)
  have hRem : a.loc 6 ∈ mid := hRemainder
  cases hR with | set hSet =>
  cases hS with | store hA hV hFit =>
  let ready := insert (a.loc 5+a.loc 8) mid
  refine ⟨ready,.seq (r' := mid) (.call (σ' := divided) hArgs ?_ hDiv hDepth hTrack)
    (.seq (.set hSet ?_) ?_),Set.mem_insert _ _,Set.mem_insert_of_mem _ hRem⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · trivial
    · exact ⟨⟨trivial,trivial⟩,hDivisor⟩
    · trivial
    · trivial
    · trivial
    · trivial
  · change True ∧ _ ∈ mid
    simpa [Expr.val,Function.update_of_ne] using hRem
  · have hWrite := OracleNativeInitializedExec.store (P := P) (d := d) (r := mid)
      hA hV hFit (by trivial) (by trivial)
    simpa [ready,Expr.val,Op.eval,Function.update_of_ne] using hWrite

private theorem rankedLowDecodeLoop_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ} {code : Stmt}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 8 <' v 7) (rankedLowDecodeRound pDiv ;; .set 8 (v 8 +' k 1)))
    (hDivisors : OracleWalshInitializedRange ready (a.loc 1) (a.loc 7))
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4))
    (hTail : a.loc 6 ∈ ready)
    (hIndex : 0 ≤ a.loc 8)
    (hPrefix : OracleWalshInitializedRange ready (a.loc 5) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d code a b t ready final ∧
      OracleWalshInitializedRange final (a.loc 5) (a.loc 7) ∧ a.loc 6 ∈ final := by
  induction h generalizing ready with
  | @whileFalse dep before cond body hs hc =>
    cases hCode
    have hn : ¬ before.loc 8 < before.loc 7 := hc
    exact ⟨ready,.whileFalse hs hc (by trivial),fun i hi hl => hPrefix i hi (by omega),hTail⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hCode
    have hIdx : before.loc 8 < before.loc 7 := hc
    cases hRound with | seq hFirst hInc =>
    obtain ⟨live,hTrack,hWrite,hRem⟩ :=
      rankedLowDecodeRound_initialized hDiv hMod hQuot (hDivisors _ hIndex hIdx) hPowers hFirst
    have h1 := hFirst.loc_eq_of_notMem_assigns (y := 1) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h3 := hFirst.loc_eq_of_notMem_assigns (y := 3) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h4 := hFirst.loc_eq_of_notMem_assigns (y := 4) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h5 := hFirst.loc_eq_of_notMem_assigns (y := 5) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h6 := hFirst.loc_eq_of_notMem_assigns (y := 6) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h7 := hFirst.loc_eq_of_notMem_assigns (y := 7) (by simp [rankedLowDecodeRound,Stmt.assigns])
    have h8 := hFirst.loc_eq_of_notMem_assigns (y := 8) (by simp [rankedLowDecodeRound,Stmt.assigns])
    cases hInc with | set hInc =>
    obtain ⟨final,hRest,hOut,hLast⟩ := ih (ready := live) rfl
      (by simpa [Function.update_of_ne,h1,h7] using hDivisors.mono hTrack.keeps)
      (by simpa [Function.update_of_ne,h3,h4,oracleLightDenseSpan] using fun i hi hl => hTrack.keeps (hPowers i hi hl))
      (by simpa [Function.update_of_ne,h6] using hRem)
      (by simp [Expr.val,Op.eval,h8]; omega)
      (by
        intro i hi hl
        simp [Function.update_of_ne,h5,Expr.val,Op.eval,h8] at hl ⊢
        by_cases hI : i = before.loc 8
        · rwa [hI]
        · exact hTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hRest,
      by simpa [Function.update_of_ne,h5,h7] using hOut,by simpa [Function.update_of_ne,h6] using hLast⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Native long-division trace for the existing seven coordinates and
the final remainder. All eight decoded record cells are initialized. -/
theorem oracleLightSelectorLowPhaseDecode_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot rank divisors fr powers bits record : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDivisors : OracleWalshInitializedRange r divisors 7)
    (hPowers : oracleLightDenseSpan r powers bits)
    (h : Exec lim P d (selectorLowPhaseDecodeBody pDiv)
      ⟨frame [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPhaseDecodeBody pDiv)
      ⟨frame [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready record 8 := by
  unfold selectorLowPhaseDecodeBody at h ⊢
  cases h with | seq hInit h =>
  cases h with | seq hLoop hRet =>
  cases hInit with | store hA hV hFit =>
  cases hLoop with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  let live := insert (((record+7 : ℕ) : ℤ)) r
  have hKeep : r ⊆ live := Set.subset_insert ..
  obtain ⟨ready,hTrace,hDigits,hLast⟩ :=
    rankedLowDecodeLoop_initialized (ready := live) hDiv hMod hQuot hLoop rfl
      (by simpa [frame,Function.update_of_ne] using hDivisors.mono hKeep)
      (by simpa [frame,Function.update_of_ne,oracleLightDenseSpan] using fun i hi hl => hKeep (hPowers i hi hl))
      (Set.mem_insert _ _)
      (by simp [Expr.val]) (by intro i hi hl; simp [Expr.val] at hl; omega)
  refine ⟨ready,.seq (.store hA hV hFit (by trivial) (by trivial))
    (.seq (.seq (.set hIdx (by trivial)) hTrace) (.set hRet (by trivial))),?_⟩
  intro i hi hl
  by_cases hSeven : i < 7
  · exact hDigits i hi hSeven
  · have he : i = 7 := by omega
    subst i
    simpa [Nat.cast_add] using hLast


/-- Combine the exact rank-decoder semantics with its native execution
and pass the resulting record to the actual phase initializer. -/
theorem oracleLightSelectorLowRankedPhaseJob_fromDecode_initialized
    {lim : Limits} {P : Program} {d t pDecode pPhase pDiv pMod pQuot cfg rank dst
      divisors fr powers bits record fuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {live : Set ℤ} {phase : Stmt}
    (words : List ℤ) (keep : ℕ → Prop) (Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hDecode : P[pDecode]? = some (selectorLowPhaseDecodeBody pDiv))
    (hPhase : P[pPhase]? = some phase)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hFields : Seg μ cfg [divisors,fr,powers,bits,record])
    (hFieldsLive : OracleWalshInitializedRange live cfg 5)
    (hDivisors : OracleWalshInitializedRange live divisors 7)
    (hPowers : oracleLightDenseSpan live powers bits)
    (hSpec : Meets lim P pDecode (d+1)
      [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7] μ fuel
      (fun _ out => Seg out record words ∧ ∀ z, keep z → out z = μ z))
    (h : Exec lim P d (selectorLowRankedPhaseJobBody pDecode pPhase)
      ⟨frame [cfg,rank,dst],μ⟩ out t)
    (hRun : ∀ (before after : State) work ready, live ⊆ ready →
      OracleWalshInitializedRange ready record 8 → Seg before.mem record words →
      (∀ z, keep z → before.mem z = μ z) →
      Exec lim P (d+1) phase ⟨frame [cfg,record,dst],before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) phase
        ⟨frame [cfg,record,dst],before.mem⟩ after work ready final ∧ Result after.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRankedPhaseJobBody pDecode pPhase)
      ⟨frame [cfg,rank,dst],μ⟩ out t live final ∧ Result out.mem final := by
  let Decoded (mem : ℕ → ℤ) (_ : Set ℤ) :=
    Seg mem record words ∧ ∀ z, keep z → mem z = μ z
  refine oracleLightSelectorLowRankedPhaseJob_initialized Decoded Result hDecode hPhase hFields hFieldsLive h ?_ ?_
  · intro after work hTrace
    obtain ⟨ready,hTrack,hLive⟩ := oracleLightSelectorLowPhaseDecode_initialized
      hDiv hMod hQuot hDivisors hPowers hTrace
    obtain ⟨code,hCode,reference,_,hReference,_,hPost⟩ := hSpec
    rw [hDecode,Option.some.injEq] at hCode
    subst code
    obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hTrace hReference
    exact ⟨ready,hTrack,hLive,hPost⟩
  · intro before after work ready hKeep hReady hPost hTrace
    exact hRun before after work ready hKeep hReady hPost.1 hPost.2 hTrace

end APSPResearch

end

/-! ### merged from `OracleLightVisitLowBucketsInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def lowVisitBucketCondition : Cond := M (v 1 +' v 4) <' M (v 1 +' v 4 +' k 1)

private def lowVisitBucketArguments : List Expr :=
  [v 3,v 4,v 2 +' M (v 1 +' v 4),M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4)]

private def lowVisitBucketRound (pTile : ℕ) : Stmt :=
  .ite lowVisitBucketCondition (.call pTile lowVisitBucketArguments 5) .skip ;;
  .set 4 (v 4 +' k 1)

/-- Native execution of the stable bucket visitor, with the exact ID
slice and count passed to the occupied phase. -/
theorem oracleLightSelectorVisitLowBuckets_initialized
    {lim : Limits} {P : Program} {d t pTile buckets offsets ids cfg : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {tile : Stmt}
    (start : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hTile : P[pTile]? = some tile)
    (hMonotone : Monotone start)
    (hOffsets : OracleWalshInitializedRange r offsets (((buckets+1 : ℕ) : ℤ)))
    (hInit : inv 0 μ r)
    (hStart : ∀ j ≤ buckets, ∀ mem live, inv j mem live →
      ∀ i ≤ buckets, mem (offsets+i) = (start i : ℤ))
    (hEmpty : ∀ i < buckets, ∀ mem live, inv i mem live →
      start i = start (i+1) → inv (i+1) mem live)
    (hRun : ∀ i < buckets, ∀ (before after : State) work live,
      r ⊆ live → inv i before.mem live → start i < start (i+1) →
      Exec lim P (d+1) tile
        ⟨frame [cfg,i,((ids+start i : ℕ) : ℤ),((start (i+1)-start i : ℕ) : ℤ)],before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) tile
        ⟨frame [cfg,i,((ids+start i : ℕ) : ℤ),((start (i+1)-start i : ℕ) : ℤ)],before.mem⟩ after work live final ∧
        inv (i+1) after.mem final)
    (h : Exec lim P d (selectorVisitBucketsBody pTile) ⟨frame [buckets,offsets,ids,cfg],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorVisitBucketsBody pTile)
      ⟨frame [buckets,offsets,ids,cfg],μ⟩ out t r ready ∧ inv buckets out.mem ready := by
  have loop {depth u : ℕ} {before after : State} {code : Stmt}
      (hr : Exec lim P depth code before after u) (hDepth : depth = d)
      (hCode : code = .while (v 4 <' v 0) (lowVisitBucketRound pTile))
      (live : Set ℤ) (i : ℕ) (hi : i ≤ buckets)
      (hLive : r ⊆ live) (hInv : inv i before.mem live)
      (h0 : before.loc 0 = (buckets : ℤ)) (h1 : before.loc 1 = (offsets : ℤ))
      (h2 : before.loc 2 = (ids : ℤ)) (h3 : before.loc 3 = (cfg : ℤ))
      (h4 : before.loc 4 = (i : ℤ)) :
      ∃ ready, OracleNativeInitializedExec lim P depth code before after u live ready ∧
        inv buckets after.mem ready := by
    clear h
    induction hr generalizing i live with
    | @whileFalse dep before c step hs hc =>
      cases hCode
      have hBound : ¬ before.loc 4 < before.loc 0 := hc
      have heq : i = buckets := by omega
      exact ⟨live,.whileFalse hs hc (by trivial),heq ▸ hInv⟩
    | @whileTrue dep before mid after c step cost rest hs hc hFirst _ _ ih =>
      cases hCode
      have hBound : before.loc 4 < before.loc 0 := hc
      have hi' : i < buckets := by omega
      have hA := hStart i hi _ _ hInv i hi
      have hB := hStart i hi _ _ hInv (i+1) (by omega)
      have hReadA : before.mem ((offsets : ℤ)+(i : ℤ)).toNat = (start i : ℤ) := by
        rwa [← Nat.cast_add,Int.toNat_natCast]
      have hReadB : before.mem ((offsets : ℤ)+(i : ℤ)+1).toNat = (start (i+1) : ℤ) := by
        have he : ((offsets : ℤ)+(i : ℤ)+1).toNat = offsets+(i+1) := by omega
        rwa [he]
      have hOffsetsA : (offsets : ℤ)+i ∈ live :=
        hLive (hOffsets i (by positivity) (by omega))
      have hOffsetsB : (offsets : ℤ)+i+1 ∈ live := by
        have he : (offsets : ℤ)+i+1 = (offsets : ℤ)+((i+1 : ℕ) : ℤ) := by omega
        rw [he]
        exact hLive (hOffsets (i+1 : ℕ) (by positivity) (by omega))
      have hReads : OracleNativeConditionReads before live lowVisitBucketCondition :=
        ⟨⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,h1,h4] using hOffsetsA⟩,
          ⟨⟨⟨trivial,trivial⟩,trivial⟩,by simpa [Expr.val,Op.eval,h1,h4] using hOffsetsB⟩⟩
      cases hFirst with | @seq _ _ branchEnd _ _ _ branchTime _ hBranch hInc =>
      have hNext : ∃ ready, OracleNativeInitializedExec lim P dep
          (.ite lowVisitBucketCondition (.call pTile lowVisitBucketArguments 5) .skip) before branchEnd branchTime live ready ∧
          inv (i+1) branchEnd.mem ready := by
        cases hBranch with
        | @iteTrue _ _ _ _ _ _ _ hSafe hTrue hCall =>
          have ht : start i < start (i+1) := by
            have ht' : before.mem ((offsets : ℤ)+(i : ℤ)).toNat <
                before.mem ((offsets : ℤ)+(i : ℤ)+1).toNat := by
              simpa [lowVisitBucketCondition,Cond.Holds,Expr.val,Op.eval,h1,h4] using hTrue
            rw [hReadA,hReadB] at ht'
            exact_mod_cast ht'
          cases hCall with | @call _ _ result _ _ _ _ work hArgs hCode hD hCall =>
          rw [hTile,Option.some.injEq] at hCode
          cases hCode
          have ha : lowVisitBucketArguments.map (·.val before) =
              ([cfg,i,((ids+start i : ℕ) : ℤ),((start (i+1)-start i : ℕ) : ℤ)] : List ℤ) := by
            simp [lowVisitBucketArguments,Expr.val,Op.eval,h1,h2,h3,h4,hReadA,hReadB,hA,hB,Nat.cast_add,
              Int.ofNat_sub (hMonotone (Nat.le_succ i))]
          subst dep
          have hCall' := hCall
          rw [ha] at hCall'
          obtain ⟨ready,ht',hi'⟩ := hRun i hi' before result work live hLive hInv ht hCall'
          refine ⟨ready,.iteTrue hSafe hTrue hReads (.call (σ' := result) hArgs ?_ hTile hD ?_),hi'⟩
          · intro e he
            simp only [lowVisitBucketArguments,List.mem_cons,List.not_mem_nil,or_false] at he
            rcases he with rfl|rfl|rfl|rfl
            · trivial
            · trivial
            · exact ⟨trivial,⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,h1,h4] using hOffsetsA⟩⟩
            · exact ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,by simpa [Expr.val,Op.eval,h1,h4] using hOffsetsB⟩,
                ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,h1,h4] using hOffsetsA⟩⟩
          · rwa [ha]
        | @iteFalse _ _ _ _ _ _ _ hSafe hFalse hSkip =>
          cases hSkip
          have hh : ¬ (start i : ℤ) < (start (i+1) : ℤ) := by
            simpa [lowVisitBucketCondition,Cond.Holds,Expr.val,Op.eval,h1,h4,hReadA,hReadB,hA,hB] using hFalse
          exact ⟨live,.iteFalse hSafe hFalse hReads .skip,
            hEmpty i hi' _ live hInv (le_antisymm (hMonotone (Nat.le_succ i)) (by exact_mod_cast (le_of_not_gt hh)))⟩
      obtain ⟨ready,hBranchTrack,hInv'⟩ := hNext
      have hB0 := hBranch.loc_eq_of_notMem_assigns (y := 0) (by simp [Stmt.assigns])
      have hB1 := hBranch.loc_eq_of_notMem_assigns (y := 1) (by simp [Stmt.assigns])
      have hB2 := hBranch.loc_eq_of_notMem_assigns (y := 2) (by simp [Stmt.assigns])
      have hB3 := hBranch.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
      have hB4 := hBranch.loc_eq_of_notMem_assigns (y := 4) (by simp [Stmt.assigns])
      cases hInc with | set hInc =>
      obtain ⟨final,hRest,hDone⟩ := ih hDepth rfl ready (i+1) (by omega)
        (hLive.trans hBranchTrack.keeps) hInv'
        (by simpa [Function.update_of_ne,hB0] using h0)
        (by simpa [Function.update_of_ne,hB1] using h1)
        (by simpa [Function.update_of_ne,hB2] using h2)
        (by simpa [Function.update_of_ne,hB3] using h3)
        (by simp [Expr.val,Op.eval,hB4,h4,Nat.cast_add])
      exact ⟨final,.whileTrue hs hc (by trivial) (.seq hBranchTrack (.set hInc (by trivial))) hRest,hDone⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorVisitBucketsBody at h ⊢
  cases h with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  obtain ⟨ready,hTrack,hFinal⟩ := loop hLoop rfl rfl r 0 (by omega) Set.Subset.rfl hInit
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  exact ⟨ready,.seq (.set hSet (by trivial)) hTrack,hFinal⟩

end APSPResearch

end

/-! ### merged from `OracleLightLowPhaseRestoreInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

private def lowRestoreAddr : Expr := v 3 +' M (v 0 +' v 4)
private def lowRestoreValue : Expr := M (v 2 +' v 4)

/-- Write the sorted coefficients to their authenticated original IDs. -/
theorem oracleLightSelectorLowRestoreRequestOrder_initialized
    {lim : Limits} {P : Program} {d t entry ids n source dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSource : source+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hIdsSep : Apart ids n dst n) (hSourceSep : Apart source n dst n)
    (hPlaced : ∀ i < n, μ (ids+sortPos keyOf n i) = (i : ℤ))
    (hValue : ∀ i < n, μ (source+sortPos keyOf n i) = value i)
    (hWord : ∀ i < n, |value i| ≤ lim.word)
    (hIdsLive : OracleWalshInitializedRange r ids n)
    (hSourceLive : OracleWalshInitializedRange r source n)
    (h : Exec lim P d selectorLowRestoreRequestOrderBody ⟨frame [ids,n,source,dst],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowRestoreRequestOrderBody
      ⟨frame [ids,n,source,dst],μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst n ∧
      (∀ i < n, out.mem (dst+i) = value i) ∧ SameOutside μ out.mem dst n ∧ t ≤ 45*n+20 := by
  obtain ⟨code,hCode,reference,_,hRef,hTime,hValues,hFrame⟩ :=
    selectorLowRestoreRequestOrder_meets (d := d) keyOf value he hSpace hIds hSource hDst
      hIdsSep hSourceSep hPlaced hValue hWord
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  have loop {depth u : ℕ} {a b : State} {code : Stmt}
      (hr : Exec lim P depth code a b u)
      (hCode : code = .while (v 4 <' v 1) (.store lowRestoreAddr lowRestoreValue ;; .set 4 (v 4 +' k 1)))
      (live : Set ℤ) (hKeep : r ⊆ live)
      (h0 : a.loc 0 = (ids : ℤ)) (h1 : a.loc 1 = (n : ℤ))
      (h2 : a.loc 2 = (source : ℤ)) (h3 : a.loc 3 = (dst : ℤ))
      (hIdx : 0 ≤ a.loc 4)
      (hSafeMem : SameOutside μ a.mem dst n)
      (hPrefix : ∀ i < n, (sortPos keyOf n i : ℤ) < a.loc 4 → (dst : ℤ)+i ∈ live) :
      ∃ ready, OracleNativeInitializedExec lim P depth code a b u live ready ∧
        OracleWalshInitializedRange ready dst n := by
    clear h hValues hFrame hTime
    induction hr generalizing live with
    | @whileFalse dep a c body hs hc =>
      cases hCode
      have hStop : ¬ a.loc 4 < a.loc 1 := hc
      refine ⟨live,.whileFalse hs hc (by trivial),?_⟩
      intro i hi hl
      have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      have hn : i.toNat < n := by omega
      have hPos := sortPos_lt (kf := keyOf) hn
      simpa [he] using hPrefix i.toNat hn (by omega)
    | @whileTrue dep a mid b c body cost rest hs hc hRound _ _ ih =>
      cases hCode
      have hCond : a.loc 4 < a.loc 1 := hc
      let j := (a.loc 4).toNat
      have hjCast : (j : ℤ) = a.loc 4 := Int.toNat_of_nonneg hIdx
      have hj : j < n := by omega
      obtain ⟨i,hi,hPos⟩ := exists_sortPos_eq keyOf hj
      have hIdNat : a.mem (ids+j) = (i : ℤ) := by
        rw [hSafeMem _ (by unfold Outside Apart at *; omega),← hPos]
        exact hPlaced i hi
      have hId : a.mem ((ids : ℤ)+a.loc 4).toNat = (i : ℤ) := by
        have he : ((ids : ℤ)+a.loc 4).toNat = ids+j := by omega
        rwa [he]
      have hAddress : lowRestoreAddr.val a = (dst : ℤ)+i := by
        simp [lowRestoreAddr,Expr.val,Op.eval,h0,h3,hId]
      cases hRound with | seq hStore hInc =>
      cases hStore with | store hAS hVS hAddr =>
      let midLive := insert (lowRestoreAddr.val a) live
      have hStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAS hVS hAddr
        (by exact ⟨trivial,⟨⟨trivial,trivial⟩,by
          simpa [Expr.val,Op.eval,h0] using hKeep (hIdsLive (a.loc 4) hIdx (by omega))⟩⟩)
        (by exact ⟨⟨trivial,trivial⟩,by
          simpa [Expr.val,Op.eval,h2] using hKeep (hSourceLive (a.loc 4) hIdx (by omega))⟩)
      cases hInc with | set hInc =>
      have hSafeNext : SameOutside μ
          (Function.update a.mem (lowRestoreAddr.val a).toNat (lowRestoreValue.val a)) dst n := by
        apply hSafeMem.write
        rw [hAddress]
        unfold Outside
        omega
      obtain ⟨ready,hRest,hOut⟩ := ih rfl midLive (hKeep.trans (Set.subset_insert ..))
        (by simpa [Function.update_of_ne] using h0) (by simpa [Function.update_of_ne] using h1)
        (by simpa [Function.update_of_ne] using h2) (by simpa [Function.update_of_ne] using h3)
        (by simp [Expr.val,Op.eval]; omega) hSafeNext (by
          intro x hx hEarlier
          simp only [Function.update_self,Expr.val,Op.eval] at hEarlier
          change (dst : ℤ)+x ∈ midLive
          by_cases he : x = i
          · subst x
            unfold midLive
            rw [hAddress]
            exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ (hPrefix x hx ?_)
            by_contra! hh
            have hEq : sortPos keyOf n x = sortPos keyOf n i := by omega
            exact he (eq_of_sortPos_eq (kf := keyOf) hx hi hEq))
      exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hStore (.set hInc (by trivial))) hRest,hOut⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold selectorLowRestoreRequestOrderBody at h ⊢
  cases h with | seq hMain hRet =>
  cases hMain with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hLive⟩ := loop hLoop rfl r Set.Subset.rfl rfl rfl rfl rfl
    (by simp [Expr.val]) SameOutside.refl (by
      intro i hi hLt
      simp [Expr.val] at hLt; omega)
  exact ⟨ready,.seq (.seq (.set hIdx (by trivial)) hTrack) (.set hRet (by trivial)),
    hLive,hValues,hFrame,hTime⟩

end APSPResearch

end

/-! ### merged from `OracleLightLowPhaseScheduleInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Use the initialized sorting output to drive the actual phase visitor.
Each occupied call receives its exact sorted ID slice. -/
theorem oracleLightSelectorLowSortPhaseRequests_initialized
    {lim : Limits} {P : Program} {d t pRoute pVisit pTile n source ids keys phases offsets cfg : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {route tile : Stmt}
    (keyOf : ℕ → ℕ) (progress : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hRoute : P[pRoute]? = some route)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some tile)
    (h : Exec lim P d (selectorLowSortPhaseRequestsBody pRoute pVisit)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg],μ⟩ out t)
    (hSort : ∀ after work,
      Exec lim P (d+1) route ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) route
        ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ after work r ready ∧
        OracleWalshInitializedRange ready ids n ∧
        OracleWalshInitializedRange ready offsets (((phases+1 : ℕ) : ℤ)) ∧
        (∀ i ≤ phases, after.mem (offsets+i) = (cntLt keyOf i n : ℤ)) ∧
        (∀ i < n, after.mem (ids+sortPos keyOf n i) = (i : ℤ)) ∧ progress 0 after.mem ready)
    (hEmpty : ∀ i < phases, ∀ mem live, progress i mem live →
      cntEq keyOf i n = 0 → progress (i+1) mem live)
    (hRun : ∀ i < phases, ∀ (before after : State) work live,
      r ⊆ live → progress i before.mem live → 0 < cntEq keyOf i n →
      OracleWalshInitializedRange live ids n →
      (∀ j ≤ phases, before.mem (offsets+j) = (cntLt keyOf j n : ℤ)) →
      (∀ j < n, before.mem (ids+sortPos keyOf n j) = (j : ℤ)) →
      Exec lim P (d+2) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work live ready ∧
        progress (i+1) after.mem ready ∧
        (∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) → after.mem z = before.mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSortPhaseRequestsBody pRoute pVisit)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg],μ⟩ out t r ready ∧
      progress phases out.mem ready ∧ OracleWalshInitializedRange ready ids n ∧
      (∀ i ≤ phases, out.mem (offsets+i) = (cntLt keyOf i n : ℤ)) ∧
      (∀ i < n, out.mem (ids+sortPos keyOf n i) = (i : ℤ)) := by
  unfold selectorLowSortPhaseRequestsBody at h ⊢
  cases h with | seq hSorted hVisited =>
  cases hSorted with | @call _ _ sorted _ _ _ _ sortTime hSortArgs hSortCode hSortDepth hSorted =>
  cases hVisited with | @call _ _ visited _ _ _ _ visitTime hVisitArgs hVisitCode hVisitDepth hVisited =>
  rw [hRoute,Option.some.injEq] at hSortCode
  rw [hVisit,Option.some.injEq] at hVisitCode
  cases hSortCode
  cases hVisitCode
  obtain ⟨ready,hSortTrack,hIds,hOffsets,hStart,hIdsLoaded,hInitial⟩ :=
    hSort sorted sortTime hSorted
  let start (i : ℕ) := cntLt keyOf i n
  let inv (i : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :=
    progress i mem live ∧ OracleWalshInitializedRange live ids n ∧
    (∀ j ≤ phases, mem (offsets+j) = (cntLt keyOf j n : ℤ)) ∧
    (∀ j < n, mem (ids+sortPos keyOf n j) = (j : ℤ))
  have hMono : Monotone start := fun _ _ hij => cntLt_mono_left (kf := keyOf) hij n
  have hVisitTrace : Exec lim P (d+1) (selectorVisitBucketsBody pTile)
      ⟨frame [phases,offsets,ids,cfg],sorted.mem⟩ visited visitTime := hVisited
  obtain ⟨final,hTrack,hDone⟩ := oracleLightSelectorVisitLowBuckets_initialized start inv hTile hMono hOffsets
    ⟨hInitial,hIds,hStart,hIdsLoaded⟩ (fun _ _ _ _ hInv => hInv.2.2.1)
    (fun i hi mem live hInv hSame => by
      have hStep := cntLt_succ_left keyOf i n
      change cntLt keyOf i n = cntLt keyOf (i+1) n at hSame
      exact ⟨hEmpty i hi mem live hInv.1 (by omega),hInv.2⟩) (fun i hi before after work live hLive hInv hLt hExec => by
      have hStep := cntLt_succ_left keyOf i n
      have hCount : start (i+1)-start i = cntEq keyOf i n := by dsimp [start]; omega
      have hNonempty : 0 < cntEq keyOf i n := by omega
      obtain ⟨next,hNext,hProgress,hFrame⟩ := hRun i hi before after work live
        (hSortTrack.keeps.trans hLive) hInv.1 hNonempty hInv.2.1 hInv.2.2.1 hInv.2.2.2 (by
          simpa [start,hCount] using hExec)
      refine ⟨next,by simpa [start,hCount] using hNext,hProgress,hInv.2.1.mono hNext.keeps,?_,?_⟩
      · intro j hj
        exact (hFrame _ (Or.inr ⟨by omega,by omega⟩)).trans (hInv.2.2.1 j hj)
      · intro j hj
        have hPos := sortPos_lt (kf := keyOf) hj
        exact (hFrame _ (Or.inl ⟨by omega,by omega⟩)).trans (hInv.2.2.2 j hj)) hVisitTrace
  exact ⟨final,.seq (.call (σ' := sorted) hSortArgs (by simp [OracleNativeExpressionReads])
    hRoute hSortDepth hSortTrack) (.call (σ' := visited) hVisitArgs
    (by simp [OracleNativeExpressionReads]) hVisit hVisitDepth hTrack),hDone⟩


/-- Execute the installed low schedule and scatter its initialized
coefficients back to the original request order. -/
theorem oracleLightSelectorLowSortPhaseRestore_initialized
    {lim : Limits} {P : Program} {d t pGrouped pRestore n source ids keys phases offsets cfg sorted output : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {grouped : Stmt}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ)
    (hGrouped : P[pGrouped]? = some grouped) (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIDsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hWord : ∀ i < n, |value i| ≤ lim.word)
    (h : Exec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t)
    (hRun : ∀ after work,
      Exec lim P (d+1) grouped ⟨frame [n,source,ids,keys,phases,offsets,cfg],μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) grouped
        ⟨frame [n,source,ids,keys,phases,offsets,cfg],μ⟩ after work r ready ∧
        OracleWalshInitializedRange ready ids n ∧ OracleWalshInitializedRange ready sorted n ∧
        (∀ i < n, after.mem (ids+sortPos keyOf n i) = (i : ℤ)) ∧
        ∀ i < n, after.mem (sorted+sortPos keyOf n i) = value i) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready output n ∧ ∀ i < n, out.mem (output+i) = value i := by
  unfold selectorLowSortPhaseRestoreBody at h ⊢
  cases h with | seq hGroup hDone =>
  cases hGroup with | @call _ _ before _ _ _ _ groupTime hGroupArgs hGroupCode hGroupDepth hGroup =>
  cases hDone with | @call _ _ finished _ _ _ _ restoreTime hRestoreArgs hRestoreCode hRestoreDepth hDone =>
  rw [hGrouped,Option.some.injEq] at hGroupCode
  rw [hRestore,Option.some.injEq] at hRestoreCode
  cases hGroupCode
  cases hRestoreCode
  obtain ⟨ready,hTrack,hIDsLive,hSortedLive,hID,hValue⟩ := hRun before groupTime hGroup
  have hFinish : Exec lim P (d+1) selectorLowRestoreRequestOrderBody
      ⟨frame [ids,n,sorted,output],before.mem⟩ finished restoreTime := hDone
  obtain ⟨final,hRestoreTrack,hOutputLive,hOut,_,_⟩ := oracleLightSelectorLowRestoreRequestOrder_initialized
    keyOf value hRestore hSpace hIds hSorted hOutput hIDsOutput hSortedOutput
    hID hValue hWord hIDsLive hSortedLive hFinish
  exact ⟨final,.seq (.call (σ' := before) hGroupArgs (by simp [OracleNativeExpressionReads])
    hGrouped hGroupDepth hTrack) (.call (σ' := finished) hRestoreArgs
    (by simp [OracleNativeExpressionReads]) hRestore hRestoreDepth hRestoreTrack),hOutputLive,hOut⟩


/-- Track the existing identity fill before stable sorting and expose
the real initialized source input to the counting-sort call. -/
theorem oracleLightSelectorRequestBuckets_initialized
    {lim : Limits} {P : Program} {d t pSort n source ids keys phases offsets : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {sort : Stmt}
    (Result : (ℕ → ℤ) → Set ℤ → Prop)
    (hSort : P[pSort]? = some sort)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSource : source+n ≤ lim.space)
    (h : Exec lim P d (selectorRequestBucketsBody pSort)
      ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ out t)
    (hRun : ∀ (before after : State) work live, r ⊆ live →
      OracleWalshInitializedRange live source n →
      before.mem = wrote μ source (fun i : ℕ => (i : ℤ)) n →
      Exec lim P (d+1) sort ⟨frame [n,source,ids,keys,1,0,phases,offsets],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) sort
        ⟨frame [n,source,ids,keys,1,0,phases,offsets],before.mem⟩ after work live ready ∧
        Result after.mem ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorRequestBucketsBody pSort)
      ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ out t r ready ∧ Result out.mem ready := by
  let f := fun i : ℕ => (i : ℤ)
  have hSpec : Ends lim P d (pass 6 (v 0) (v 1) (v 6))
      ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ (13*n+6)
      (fun σ => σ.mem = wrote μ source f n ∧
        σ.loc = Function.update (frame [n,source,ids,keys,phases,offsets]) 6 n) :=
    Ends.pass (c := 6) (x := 0) (y := 1) (e := v 6) (T := 13*n+6)
      f (fun i hi => by simp [f,Expr.Safe,Expr.val]) ⟨rfl,rfl⟩ hSpace hSource rfl rfl
  unfold selectorRequestBucketsBody at h ⊢
  cases h with | @seq _ _ before _ _ _ fillTime sortTime hFill hCall =>
  obtain ⟨reference,_,hRef,_,hMem,hLoc⟩ := hSpec
  have hSame := (oracleNativeExec_unique hFill hRef).1
  subst reference
  obtain ⟨live,hTrack,hRange⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(source : ℤ)+i} : Set ℤ)) hFill (by
      intro σ live hLoc' _ _ _
      refine ⟨by trivial,by trivial,?_⟩
      have h1 : σ.loc 1 = (source : ℤ) := hLoc' 1 (by decide)
      simp [Expr.val,Op.eval,h1])
  have hLive : OracleWalshInitializedRange live source n :=
    fun i hi hl => hRange i hi hl (Set.mem_singleton _)
  cases hCall with | @call _ _ result _ _ _ _ work hArgs hCode hDepth hCall =>
  rw [hSort,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hSorted,hPost⟩ := hRun before result work live hTrack.keeps hLive hMem
    (by simpa [Expr.val,hLoc,Function.update_of_ne] using hCall)
  refine ⟨ready,.seq hTrack (.call (σ' := result) hArgs (by simp [OracleNativeExpressionReads])
    hSort hDepth ?_),hPost⟩
  simpa [Expr.val,hLoc,Function.update_of_ne] using hSorted


theorem oracleLightSelectorLowSortPhaseRestore_fromBuckets_initialized
    {lim : Limits} {P : Program} {d t pGrouped pRestore pRoute pVisit pTile n source ids keys phases offsets cfg sorted output : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {route tile : Stmt}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hWord : ∀ i < n, |value i| ≤ lim.word)
    (hRoute : P[pRoute]? = some route)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some tile)
    (h : Exec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t)
    (hSort : ∀ after work,
      Exec lim P (d+2) route ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) route
        ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ after work r ready ∧
        OracleWalshInitializedRange ready ids n ∧
        OracleWalshInitializedRange ready offsets (((phases+1 : ℕ) : ℤ)) ∧
        (∀ i ≤ phases, after.mem (offsets+i) = (cntLt keyOf i n : ℤ)) ∧
        (∀ i < n, after.mem (ids+sortPos keyOf n i) = (i : ℤ)) ∧ progress 0 after.mem ready)
    (hEmpty : ∀ i < phases, ∀ mem live, progress i mem live →
      cntEq keyOf i n = 0 → progress (i+1) mem live)
    (hRun : ∀ i < phases, ∀ (before after : State) work live,
      r ⊆ live → progress i before.mem live → 0 < cntEq keyOf i n →
      OracleWalshInitializedRange live ids n →
      (∀ j ≤ phases, before.mem (offsets+j) = (cntLt keyOf j n : ℤ)) →
      (∀ j < n, before.mem (ids+sortPos keyOf n j) = (j : ℤ)) →
      Exec lim P (d+3) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+3) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work live ready ∧
        progress (i+1) after.mem ready ∧
        (∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) → after.mem z = before.mem z))
    (hValues : ∀ mem ready, progress phases mem ready →
      OracleWalshInitializedRange ready sorted n ∧
      ∀ i < n, mem (sorted+sortPos keyOf n i) = value i) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready output n ∧ ∀ i < n, out.mem (output+i) = value i := by
  refine oracleLightSelectorLowSortPhaseRestore_initialized keyOf value hGrouped hRestore hSpace
    hIds hSorted hOutput hIdsOutput hSortedOutput hWord h ?_
  intro after work hExec
  obtain ⟨ready,hTrack,hDone,hIdsLive,_,hPlaced⟩ :=
    oracleLightSelectorLowSortPhaseRequests_initialized keyOf progress hRoute hVisit hTile hExec hSort hEmpty hRun
  obtain ⟨hSortedLive,hExact⟩ := hValues after.mem ready hDone
  exact ⟨ready,hTrack,hIdsLive,hSortedLive,hPlaced,hExact⟩

end APSPResearch

end

/-! ### merged from `OracleLightCountSortInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light CountSort ThreeSumApsp

private def countSortFixed (A : CountSort.Args) (i : ℕ) (s : State) : Prop :=
  ∃ (c p : ℤ), s = A.state i c p s.mem

/-- Initialize the complete adaptive bucket count block before any read. -/
theorem oracleLightCountSortZero_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (h : Exec lim P d csZero (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csZero (A.state idx c p μ) out t r ready ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ OracleWalshInitializedRange live A.cnt i
  unfold csZero at h ⊢
  obtain ⟨ready,hTrack,_,hLive⟩ := oracleNativeFor_initialized (m := A.nb+1) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,
      by intro i hi hi'; simp at hi'; omega⟩ (fun i s live hInv => by
        obtain ⟨c,p,hs⟩ := hInv.1
        have hl := congrArg State.loc hs
        simp [frame,Expr.val,Op.eval,Nat.cast_add,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hMem := hInv.2
      have hLocState := congrArg State.loc hState
      cases hRun with | store hA hV hFit =>
      have hTrack := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by trivial)
      refine ⟨_,hTrack,⟨c,p,?_⟩,?_⟩
      · conv_lhs => rw [hState]
        simp [Expr.val,Op.eval,Nat.cast_add,update_frame_setLocal,hLocState,frame]
      · intro i hi hi'
        have he : (v Cnt +' v Idx).val before = (A.cnt : ℤ)+j := by
          simp [Expr.val,Op.eval,hLocState,frame]
        by_cases hI : i = j
        · rw [hI,← he]
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hMem i hi (by omega)))
  exact ⟨ready,hTrack,hLive⟩


theorem oracleLightCountSortPrefix_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (hLive : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csPrefix (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csPrefix (A.state idx c p μ) out t r ready ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ r ⊆ live
  unfold csPrefix at h ⊢
  obtain ⟨ready,hTrack,_,hKeep⟩ := oracleNativeFor_initialized (m := A.nb) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,Set.Subset.rfl⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hLoc := congrArg State.loc hState
      have hPrev : (A.cnt : ℤ)+j ∈ live := hInv.2 (hLive j (by positivity) (by omega))
      have hCurrent : (A.cnt : ℤ)+j+1 ∈ live := by
        have he : (A.cnt : ℤ)+j+1 = (A.cnt : ℤ)+((j+1 : ℕ) : ℤ) := by omega
        rw [he]
        exact hInv.2 (hLive (j+1 : ℕ) (by positivity) (by omega))
      cases hRun with | store hA hV hFit =>
      have hStep := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by
          refine ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
          · simpa [Expr.val,Op.eval,hLoc,frame] using hCurrent
          · simpa [Expr.val,Op.eval,hLoc,frame] using hPrev)
      refine ⟨_,hStep,⟨c,p,?_⟩,hInv.2.trans (Set.subset_insert ..)⟩
      conv_lhs => rw [hState]
      simp [Expr.val,Op.eval,Nat.cast_add,update_frame_setLocal,hLoc,frame])
  exact ⟨ready,hTrack,hLive.mono hKeep⟩

private theorem countSortShiftLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (k 0 <' v Idx)
      (.store (v Cnt +' v Idx) (M (v Cnt +' v Idx -' k 1)) ;; .set Idx (v Idx -' k 1)))
    (nb : ℤ) (hIndex : a.loc Idx ≤ nb)
    (hLive : OracleWalshInitializedRange r (a.loc Cnt) (nb+1)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready := by
  induction h generalizing r with
  | whileFalse hs hc => cases hCode; exact ⟨r,.whileFalse hs hc (by trivial)⟩
  | @whileTrue dep before mid after c body work rest hs hc hRound _ _ ih =>
    cases hCode
    have hPos : 0 < before.loc Idx := hc
    have hAddress : before.loc Cnt+before.loc Idx-1 ∈ r := by
      have he : before.loc Cnt+before.loc Idx-1 = before.loc Cnt+(before.loc Idx-1) := by omega
      rw [he]
      exact hLive (before.loc Idx-1) (by omega) (by omega)
    cases hRound with | seq hStore hSet =>
    cases hStore with | store hA hV hFit =>
    cases hSet with | set hSet =>
    let live := insert (before.loc Cnt + before.loc Idx) r
    obtain ⟨ready,hTail⟩ := ih (r := live) rfl
      (by simp [Expr.val,Op.eval]; omega) (by
        simpa [Function.update_of_ne] using hLive.mono (Set.subset_insert (before.loc Cnt+before.loc Idx) r))
    have hStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := r)
      hA hV hFit (by trivial) (by
        exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,hAddress⟩)
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hStore (.set hSet (by trivial))) hTail⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightCountSortShift_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (hLive : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csShift (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csShift (A.state idx c p μ) out t r ready := by
  unfold csShift at h ⊢
  cases h with | seq hInit h =>
  cases h with | seq hLoop hEnd =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hTrace⟩ := countSortShiftLoop_initialized hLoop rfl A.nb
    (by simp [Expr.val,frame]) (by simpa [Nat.cast_add] using hLive)
  cases hEnd with | store hA hV hFit =>
  exact ⟨_,.seq (.set hInit (by trivial)) (.seq hTrace (.store hA hV hFit (by trivial) (by trivial)))⟩


private theorem countSortKey_reads
    {lim : Limits} {A : CountSort.Args} {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {live : Set ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    {i : ℕ} (hi : i < A.n) (c p : ℤ)
    (hSrc : OracleWalshInitializedRange live A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ live) :
    OracleNativeExpressionReads (A.state i c p mem) live csKey := by
  have hItem := pre.item same hi
  have hRead : mem ((A.src : ℤ)+(i : ℤ)).toNat = (it i : ℤ) := by
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hItem
  unfold csKey
  refine ⟨⟨⟨trivial,⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩⟩,trivial⟩,?_⟩
  · exact hSrc i (by positivity) (by exact_mod_cast hi)
  · simpa [Expr.val,Op.eval,frame,hRead,hItem,CountSort.Args.keyCell,Nat.cast_add,Nat.cast_mul]
      using hKeys i hi

theorem oracleLightCountSortCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (hCnt : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csCount (A.state idx c p mem) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csCount (A.state idx c p mem) out t r ready := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ A.Same μ s.mem ∧ r ⊆ live
  unfold csCount at h ⊢
  obtain ⟨ready,hTrack,_⟩ := oracleNativeFor_initialized (m := A.n) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,same,Set.Subset.rfl⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hLoc := congrArg State.loc hState
      have hKey : csKey.val before = (kf j : ℤ) := by
        have hVal := (csKey_gives pre hInv.2.1 hj c p).2
        rwa [← hState] at hVal
      have hCell : (v Cnt +' csKey +' k 1).val before = (A.cnt : ℤ)+kf j+1 := by
        change before.loc Cnt+csKey.val before+1 = _
        rw [hKey]
        simp [frame,hLoc]
      have hAddrNat : ((A.cnt : ℤ)+(kf j : ℤ)+1).toNat = A.cnt+(kf j+1) := by omega
      have hLt := pre.keyLt j hj
      have hReadCell : (A.cnt : ℤ)+kf j+1 ∈ live := by
        have he : (A.cnt : ℤ)+kf j+1 = (A.cnt : ℤ)+((kf j+1 : ℕ) : ℤ) := by omega
        rw [he]
        exact hInv.2.2 (hCnt (kf j+1 : ℕ) (by positivity) (by omega))
      have hReadKey : OracleNativeExpressionReads before live csKey := by
        let hR := countSortKey_reads pre hInv.2.1 hj c p (hSrc.mono hInv.2.2)
          (fun j hj => hInv.2.2 (hKeys j hj))
        rwa [← hState] at hR
      cases hRun with | seq hSet hStore =>
      cases hSet with | set hSet =>
      cases hStore with | store hA hV hFit =>
      have hStep := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by
          refine ⟨⟨trivial,?_⟩,trivial⟩
          simpa [Expr.val,Op.eval,Function.update_self,hLoc,hKey,frame] using hReadCell)
      refine ⟨_,.seq (.set hSet ⟨⟨trivial,hReadKey⟩,trivial⟩) hStep,
        ⟨((A.cnt : ℤ)+kf j+1),p,?_⟩,?_,hInv.2.2.trans (Set.subset_insert ..)⟩
      · have h := congrArg State.loc hState
        change {loc := Function.update (Function.update before.loc Cell _) Idx _,mem := _} =
          A.state (j+1 : ℕ) ((A.cnt : ℤ)+kf j+1) p _
        simp [Expr.val,Op.eval,Nat.cast_add,Function.update_of_ne,hKey,hLoc,frame,update_frame_setLocal]
      · change A.Same μ (Function.update before.mem _ _)
        have hz : (v Cell).val ⟨Function.update before.loc Cell ((v Cnt +' csKey +' k 1).val before),before.mem⟩ =
            (A.cnt : ℤ)+kf j+1 := by simp [Expr.val,Op.eval,hKey,hLoc,frame]
        rw [hz,hAddrNat]
        exact hInv.2.1.update (Or.inr ⟨by omega,by omega⟩) _)
  exact ⟨ready,hTrack⟩


theorem oracleLightCountSortPlace_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    (hSummed : CsSummed A kf A.nb mem)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (hCnt : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csPlace (A.state idx c p mem) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csPlace (A.state idx c p mem) out t r ready ∧
      OracleWalshInitializedRange ready A.dst A.n := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ A.Same μ s.mem ∧ CsPlaced A it kf i s.mem ∧ r ⊆ live ∧
      ∀ j < i, (A.dst : ℤ)+sortPos kf A.n j ∈ live
  unfold csPlace at h ⊢
  obtain ⟨ready,hTrack,hReady⟩ := oracleNativeFor_initialized (m := A.n) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,same,
      CsPlaced.start hSummed,Set.Subset.rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨⟨c,p,hState⟩,hSame,hPlaced,hKeep,hEarlier⟩ := hInv
      have hLoc := congrArg State.loc hState
      have hKey : csKey.val before = (kf j : ℤ) := by
        have hVal := (csKey_gives pre hSame hj c p).2
        rwa [← hState] at hVal
      let cell := A.cnt+kf j
      let place := sortPos kf A.n j
      have hk := pre.keyLt j hj
      have hPos : place < A.n := sortPos_lt kf hj
      have hCell : (v Cnt +' csKey).val before = (cell : ℤ) := by
        simp [Expr.val,Op.eval,hKey,hLoc,frame,cell,Nat.cast_add]
      have hPlace : before.mem cell = (place : ℤ) := hPlaced.next _ hk
      have hPlace' : before.mem (A.cnt+kf j) = (place : ℤ) := hPlace
      have hItem := pre.item hSame hj
      have hCellLive : (cell : ℤ) ∈ live := by
        simpa [cell,Nat.cast_add] using hKeep (hCnt (kf j) (by positivity) (by omega))
      have hItemLive : (A.src : ℤ)+j ∈ live := hKeep (hSrc j (by positivity) (by exact_mod_cast hj))
      have hReadKey : OracleNativeExpressionReads before live csKey := by
        let hR := countSortKey_reads pre hSame hj c p (hSrc.mono hKeep)
          (fun j hj => hKeep (hKeys j hj))
        rwa [← hState] at hR
      cases hRun with | seq hSetCell h =>
      cases h with | seq hSetPlace h =>
      cases h with | seq hStoreDst hStoreCell =>
      cases hSetCell with | set hSetCell =>
      cases hSetPlace with | set hSetPlace =>
      cases hStoreDst with | store hA hV hFit =>
      cases hStoreCell with | store hA' hV' hFit' =>
      let base := before
      have hLoc' : before.loc = (A.state j c p base.mem).loc := hLoc
      let step1 : State := ⟨Function.update before.loc Cell (cell : ℤ),before.mem⟩
      let step2 : State := ⟨Function.update step1.loc Place (place : ℤ),before.mem⟩
      have hPlaceRead : (M (v Cell)).val step1 = (place : ℤ) := by
        simp [step1,Expr.val,hPlace]
      have hDstAddr : (v Dst +' v Place).val step2 = ((A.dst+place : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,step1,step2,hLoc',frame,Nat.cast_add]
      have hItemRead : (M (v Src +' v Idx)).val step2 = (it j : ℤ) := by
        simp [Expr.val,Op.eval,step1,step2,hLoc',frame,hItem]
      have hCellAddr : (v Cell).val step2 = (cell : ℤ) := by simp [Expr.val,step1,step2]
      have hCellValue : (v Place +' k 1).val step2 = ((place+1 : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,step2,Nat.cast_add]
      let step3 : State := ⟨step2.loc,Function.update before.mem (A.dst+place) (it j : ℤ)⟩
      let live3 := insert (((A.dst+place : ℕ) : ℤ)) live
      have hBody : OracleNativeInitializedExec lim P d
          (.set Cell (v Cnt +' csKey) ;; .set Place (M (v Cell)) ;;
            .store (v Dst +' v Place) (M (v Src +' v Idx)) ;;
            .store (v Cell) (v Place +' k 1)) before
          ⟨step2.loc,Function.update step3.mem cell ((place+1 : ℕ) : ℤ)⟩
          ((v Cnt +' csKey).cost+1+((M (v Cell)).cost+1+
            ((v Dst +' v Place).cost+(M (v Src +' v Idx)).cost+1+
              ((v Cell).cost+(v Place +' k 1).cost+1)))) live (insert (cell : ℤ) live3) := by
        have hx := OracleNativeInitializedExec.set (P := P) (d := d) (r := live) (x := Cell) hSetCell ⟨trivial,hReadKey⟩
        rw [hCell] at hx hSetPlace hA hV hFit hA' hV' hFit'
        have hy := OracleNativeInitializedExec.set (P := P) (d := d) (r := live) (x := Place) hSetPlace
          (by exact ⟨trivial,hCellLive⟩)
        change Expr.val step1 (M (v Cell)) = _ at hPlaceRead
        rw [hPlaceRead] at hy hA hV hFit hA' hV' hFit'
        have hz := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
          hA hV hFit (by trivial) (by
            refine ⟨⟨trivial,trivial⟩,?_⟩
            simpa [Expr.val,Op.eval,step1,step2,hLoc',frame] using hItemLive)
        rw [hDstAddr,hItemRead,Int.toNat_natCast] at hz hA' hV' hFit'
        have hw := OracleNativeInitializedExec.store (P := P) (d := d) (r := live3)
          hA' hV' hFit' (by trivial) (by trivial)
        have hw' : OracleNativeInitializedExec lim P d (.store (v Cell) (v Place +' k 1)) step3
            ⟨step2.loc,Function.update step3.mem cell ((place+1 : ℕ) : ℤ)⟩
            ((v Cell).cost+(v Place +' k 1).cost+1) live3 (insert (cell : ℤ) live3) := by
          simpa [Expr.val,Op.eval,step1,step2,step3,Nat.cast_add,Function.update_of_ne] using hw
        exact .seq hx (.seq hy (.seq hz hw'))
      have hSame' := (hSame.update (c := A.dst+place) (Or.inl ⟨by omega,by omega⟩) (it j : ℤ)).update
        (c := cell) (Or.inr ⟨by dsimp [cell]; omega,by dsimp [cell]; omega⟩) ((place+1 : ℕ) : ℤ)
      have hPlaced' := hPlaced.succ pre hj
      refine ⟨insert (cell : ℤ) live3,?_,⟨(cell : ℤ),(place : ℤ),?_⟩,?_,?_,?_,?_⟩
      · simpa [step1,step2,step3,live3,Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell] using hBody
      · simp [Expr.val,Op.eval,Nat.cast_add,hKey,hPlace',hItem,cell,hLoc',frame,update_frame_setLocal]
      · simpa [Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell] using hSame'
      · simpa [Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell,place] using hPlaced'
      · exact (hKeep.trans (Set.subset_insert ..)).trans (Set.subset_insert ..)
      · intro x hx
        by_cases hEq : x = j
        · subst x
          exact Set.mem_insert_of_mem _ (by simpa [live3,place,Nat.cast_add] using (Set.mem_insert (((A.dst+place : ℕ) : ℤ)) live))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hEarlier x (by omega))))
  refine ⟨ready,hTrack,?_⟩
  intro i hi hl
  obtain ⟨j,hj,hPos⟩ := exists_sortPos_eq kf (show i.toNat < A.n by omega)
  have hNat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  simpa [hPos,hNat] using hReady.2.2.2.2 j hj


/-- Native trace for the reused stable counting-sort implementation.
The existing semantic proof supplies the exact intermediate and final
count maps while this proof authenticates the actual heap accesses. -/
theorem oracleLightCountSort_initialized
    {lim : Limits} {P : Program} {d t entry : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ}
    (he : P[entry]? = some countSortBody)
    (pre : CountSort.Pre lim μ A it kf)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (h : Exec lim P d countSortBody
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d countSortBody
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready A.dst A.n ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) ∧
      CountSort.Post μ A it kf out.mem ∧ t ≤ countSortTime A.n A.nb := by
  obtain ⟨code,hCode,reference,_,hRef,hTime,hPost⟩ := countSort_meets (d := d) he pre
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  have hInitial : CsState μ A 0 (fun _ => True)
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ :=
    ⟨0,0,μ,by rw [← frame_append_zeros _ 3]; rfl,.refl,trivial⟩
  unfold countSortBody at h ⊢
  cases h with | @seq _ _ zeroedState _ _ _ _ _ hZero h =>
  cases h with | @seq _ _ countedState _ _ _ _ _ hCount h =>
  cases h with | @seq _ _ summedState _ _ _ _ _ hPrefix h =>
  cases h with | @seq _ _ placedState _ _ _ _ _ hPlace hShift =>
  have hStart : (⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ : State) =
      A.state 0 0 0 μ := by rw [← frame_append_zeros _ 3]; rfl
  obtain ⟨rZero,hTrackZero,hCntZero⟩ := oracleLightCountSortZero_initialized
    (A := A) (idx := 0) (c := 0) (p := 0) (by rwa [← hStart])
  obtain ⟨z,_,hz,_,hZeroState⟩ := csZero_ends (P := P) (d := d) pre hInitial
  have hZEq := (oracleNativeExec_unique hZero hz).1
  subst z
  obtain ⟨counted,_,hc,_,hCountState⟩ := csCount_ends (P := P) (d := d) pre hZeroState
  have hCEq := (oracleNativeExec_unique hCount hc).1
  subst counted
  obtain ⟨summed,_,hs,_,hSumState⟩ := csPrefix_ends (P := P) (d := d) pre hCountState
  have hSEq := (oracleNativeExec_unique hPrefix hs).1
  subst summed
  obtain ⟨placed,_,hp,_,hPlacedState⟩ := csPlace_ends (P := P) (d := d) pre hSumState
  have hPEq := (oracleNativeExec_unique hPlace hp).1
  subst placed
  obtain ⟨zc,zp,zm,hZeroEq,hZeroSame,_⟩ := hZeroState
  obtain ⟨cc,cp,cm,hCountEq,_,_⟩ := hCountState
  obtain ⟨sc,sp,sm,hSumEq,hSumSame,hSummed⟩ := hSumState
  obtain ⟨pc,pp,pm,hPlaceEq,_,_⟩ := hPlacedState
  rw [hZeroEq] at hCount hTrackZero
  rw [hCountEq] at hPrefix
  rw [hSumEq] at hPlace
  rw [hPlaceEq] at hShift
  obtain ⟨rCount,hTrackCount⟩ := oracleLightCountSortCount_initialized pre hZeroSame
    (hSrc.mono hTrackZero.keeps) (fun i hi => hTrackZero.keeps (hKeys i hi)) hCntZero hCount
  obtain ⟨rPrefix,hTrackPrefix,hCntPrefix⟩ := oracleLightCountSortPrefix_initialized
    (hCntZero.mono hTrackCount.keeps) hPrefix
  have hPrefixKeep := hTrackZero.keeps.trans (hTrackCount.keeps.trans hTrackPrefix.keeps)
  obtain ⟨rPlace,hTrackPlace,hDst⟩ := oracleLightCountSortPlace_initialized pre hSumSame hSummed
    (hSrc.mono hPrefixKeep) (fun i hi => hPrefixKeep (hKeys i hi)) hCntPrefix hPlace
  obtain ⟨ready,hTrackShift⟩ := oracleLightCountSortShift_initialized
    (hCntPrefix.mono hTrackPlace.keeps) hShift
  refine ⟨ready,.seq (σ' := zeroedState) (r' := rZero) ?_
    (.seq (σ' := countedState) (r' := rCount) ?_
      (.seq (σ' := summedState) (r' := rPrefix) ?_
        (.seq (σ' := placedState) (r' := rPlace) ?_ ?_))),
    hDst.mono hTrackShift.keeps,hCntPrefix.mono (hTrackPlace.keeps.trans hTrackShift.keeps),hPost,hTime⟩
  · rwa [hStart,hZeroEq]
  · rwa [hZeroEq]
  · rwa [hCountEq]
  · rwa [hSumEq]
  · rwa [hPlaceEq]


/-- The request router starts with only the key array initialized. The
identity fill and reused counting sort authenticate all sorted IDs and starts. -/
theorem oracleLightSelectorRequestBuckets_fromKeys_initialized
    {lim : Limits} {P : Program} {d t entry pSort n source ids keys phases offsets protect : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (keyOf : ℕ → ℕ)
    (he : P[entry]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hKeys : ∀ i < n, μ (keys+i) = (keyOf i : ℤ))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDepth : d < lim.depth)
    (hKeysLive : OracleWalshInitializedRange r keys n)
    (h : Exec lim P d (selectorRequestBucketsBody pSort)
      ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorRequestBucketsBody pSort)
      ⟨frame [n,source,ids,keys,phases,offsets],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready ids n ∧
      OracleWalshInitializedRange ready offsets (((phases+1 : ℕ) : ℤ)) ∧
      (∀ i ≤ phases, out.mem (offsets+i) = (cntLt keyOf i n : ℤ)) ∧
      (∀ i < n, out.mem (ids+sortPos keyOf n i) = (i : ℤ)) ∧ Kept μ out.mem protect ∧
      t ≤ 13*n+countSortTime n phases+35 := by
  obtain ⟨code,hCode,reference,_,hRef,hTime,hPlaced,hStart,_,hKeep⟩ :=
    selectorRequestBuckets_meets (d := d) he hSort hKeys hKey hSource hIDs hKeyFit hOffsets
      hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne hDepth
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  let Result (_ : ℕ → ℤ) (live : Set ℤ) :=
    OracleWalshInitializedRange live ids n ∧
    OracleWalshInitializedRange live offsets (((phases+1 : ℕ) : ℤ))
  obtain ⟨ready,hTrack,hIdLive,hOffsetLive⟩ :=
    oracleLightSelectorRequestBuckets_initialized Result hSort hSpace hSource h
      (fun before after work live hSubset hSrcLive hMem hExec => by
        let A : CountSort.Args := ⟨n,source,ids,keys,1,0,phases,offsets⟩
        have pre : CountSort.Pre lim before.mem A id keyOf :=
          { hw := hSpace
            srcB := hSource
            dstB := hIDs
            cntB := hOffsets
            items := fun i hi => by rw [hMem]; exact wrote_done hi
            keyB := fun i hi => by change i < n at hi; simp [A,CountSort.Args.keyCell]; omega
            keys := fun i hi => by
              change i < n at hi
              simp only [A,CountSort.Args.keyCell,id_eq,Nat.mul_one,Nat.add_zero]
              rw [hMem,wrote_rest (by unfold Apart at hSK; omega)]
              exact hKeys i hi
            keyLt := hKey
            srcDst := hSI
            srcCnt := hSO
            dstCnt := hIO
            keyDst := fun i hi => by
              change i < n at hi
              simp only [A,CountSort.Args.keyCell,id_eq,Nat.mul_one,Nat.add_zero]
              unfold Outside Apart at *
              omega
            keyCnt := fun i hi => by
              change i < n at hi
              simp only [A,CountSort.Args.keyCell,id_eq,Nat.mul_one,Nat.add_zero]
              unfold Outside Apart at *
              omega }
        obtain ⟨final,hSortTrack,hIdLive,hOffsetLive,_,_⟩ :=
          oracleLightCountSort_initialized hSort pre hSrcLive (fun i hi => by
            change i < n at hi
            simpa [A,CountSort.Args.keyCell,Nat.cast_add] using
              hSubset (hKeysLive i (by positivity) (by exact_mod_cast hi))) hExec
        exact ⟨final,hSortTrack,hIdLive,hOffsetLive⟩)
  exact ⟨ready,hTrack,hIdLive,hOffsetLive,hStart,hPlaced,hKeep,hTime⟩


/-- The concrete stable sort prepares the native outer low evaluator. -/
theorem oracleLightSelectorLowSortPhaseRestore_fromKeys_initialized
    {lim : Limits} {P : Program} {d t pGrouped pRestore pRoute pSort pVisit pTile n source ids keys phases offsets cfg sorted output protect : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {tile : Stmt}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hWord : ∀ i < n, |value i| ≤ lim.word)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some tile)
    (h : Exec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t)
    (hKeys : ∀ i < n, μ (keys+i) = (keyOf i : ℤ))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hKeyFit : keys+n ≤ lim.space)
    (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hKeysLive : OracleWalshInitializedRange r keys n)
    (hStart : ∀ mem ready, r ⊆ ready → Kept μ mem protect → progress 0 mem ready)
    (hEmpty : ∀ i < phases, ∀ mem live, progress i mem live →
      cntEq keyOf i n = 0 → progress (i+1) mem live)
    (hRun : ∀ i < phases, ∀ (before after : State) work live,
      r ⊆ live → progress i before.mem live → 0 < cntEq keyOf i n →
      OracleWalshInitializedRange live ids n →
      (∀ j ≤ phases, before.mem (offsets+j) = (cntLt keyOf j n : ℤ)) →
      (∀ j < n, before.mem (ids+sortPos keyOf n j) = (j : ℤ)) →
      Exec lim P (d+3) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+3) tile
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work live ready ∧
        progress (i+1) after.mem ready ∧
        (∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) → after.mem z = before.mem z))
    (hValues : ∀ mem ready, progress phases mem ready →
      OracleWalshInitializedRange ready sorted n ∧
      ∀ i < n, mem (sorted+sortPos keyOf n i) = value i) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready output n ∧ ∀ i < n, out.mem (output+i) = value i := by
  refine oracleLightSelectorLowSortPhaseRestore_fromBuckets_initialized keyOf value progress
    hGrouped hRestore hSpace hIds hSorted hOutput hIdsOutput hSortedOutput hWord
    hRoute hVisit hTile h ?_ hEmpty hRun hValues
  intro after work hExec
  obtain ⟨ready,hTrack,hIdsLive,hOffsetsLive,hOffset,hPlaced,hKeep,_⟩ :=
    oracleLightSelectorRequestBuckets_fromKeys_initialized keyOf hRoute hSort hKeys hKey hSource
      hIds hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne hDepth hKeysLive hExec
  exact ⟨ready,hTrack,hIdsLive,hOffsetsLive,hOffset,hPlaced,hStart after.mem ready hTrack.keeps hKeep⟩


/-- The exact source request associated with each copied row in one
stable bucket, with a live subrange of the complete sorted ID array. -/
theorem selectorLowPackedBucketSelection {n phase ids : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (keyOf : ℕ → ℕ)
    (hPlaced : ∀ i < n, mem (ids+sortPos keyOf n i) = (i : ℤ))
    (hLive : OracleWalshInitializedRange live ids n) :
    let start := cntLt keyOf phase n
    let count := cntEq keyOf phase n
    ∃ select : Fin count → Fin n,
      (∀ i, keyOf (select i).val = phase ∧ sortPos keyOf n (select i).val = start+i.val ∧
        mem (ids+start+i.val) = ((select i).val : ℤ)) ∧
      OracleWalshInitializedRange live (((ids+start : ℕ) : ℤ)) count := by
  intro start count
  have hStep : cntLt keyOf (phase+1) n = start+count := cntLt_succ_left keyOf phase n
  have hEnd := cntLt_le (kf := keyOf) (phase+1) n
  have hExist (i : Fin count) : ∃ j : Fin n, keyOf j.val = phase ∧
      sortPos keyOf n j.val = start+i.val ∧ mem (ids+start+i.val) = (j.val : ℤ) := by
    obtain ⟨j,⟨hj,hKey,hPos,hID⟩,_⟩ := selectorBucket_request_at hPlaced
      (b := phase) (pos := start+i.val) (by dsimp [start]; omega) (by have := i.isLt; omega)
    exact ⟨⟨j,hj⟩,hKey,hPos,by simpa [Nat.add_assoc] using hID⟩
  choose select hSelect using hExist
  refine ⟨select,hSelect,?_⟩
  intro i hi hI
  have h := hLive ((start : ℤ)+i) (by positivity) (by omega)
  simpa [Nat.cast_add,add_assoc] using h

/-- At the boundary before phase i, the sorted output prefix contains
the exact coefficients for every smaller phase key. -/
structure SelectorLowSortedOutputProgress (keyOf : ℕ → ℕ) (n sorted : ℕ) (value : ℕ → ℤ)
    (phase : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  liveRange : OracleWalshInitializedRange live sorted (cntLt keyOf phase n : ℕ)
  exactValues : ∀ i < n, sortPos keyOf n i < cntLt keyOf phase n →
    mem (sorted+sortPos keyOf n i) = value i

theorem SelectorLowSortedOutputProgress.init
    {keyOf : ℕ → ℕ} {n sorted : ℕ} {value : ℕ → ℤ}
    {mem : ℕ → ℤ} {live : Set ℤ} :
    SelectorLowSortedOutputProgress keyOf n sorted value 0 mem live := by
  constructor
  · intro i hi hl
    simp at hl
    omega
  · intro i hi hl
    simp at hl

theorem SelectorLowSortedOutputProgress.empty
    {keyOf : ℕ → ℕ} {n sorted phase : ℕ} {value : ℕ → ℤ}
    {mem : ℕ → ℤ} {live : Set ℤ}
    (h : SelectorLowSortedOutputProgress keyOf n sorted value phase mem live)
    (hEmpty : cntEq keyOf phase n = 0) :
    SelectorLowSortedOutputProgress keyOf n sorted value (phase+1) mem live := by
  have he : cntLt keyOf (phase+1) n = cntLt keyOf phase n := by rw [cntLt_succ_left,hEmpty,Nat.add_zero]
  exact ⟨by simpa only [he] using h.liveRange,by simpa only [he] using h.exactValues⟩

theorem SelectorLowSortedOutputProgress.step
    {keyOf : ℕ → ℕ} {n sorted phase : ℕ} {value : ℕ → ℤ}
    {mem out : ℕ → ℤ} {live ready : Set ℤ}
    (h : SelectorLowSortedOutputProgress keyOf n sorted value phase mem live)
    (hKeep : live ⊆ ready)
    (hPrefix : ∀ i < cntLt keyOf phase n, out (sorted+i) = mem (sorted+i))
    (select : Fin (cntEq keyOf phase n) → Fin n)
    (hPositions : ∀ i, sortPos keyOf n (select i).val = cntLt keyOf phase n+i.val)
    (hValues : ∀ i, out (sorted+cntLt keyOf phase n+i.val) = value (select i).val)
    (hLive : OracleWalshInitializedRange ready
      (((sorted+cntLt keyOf phase n : ℕ) : ℤ)) (cntEq keyOf phase n : ℕ)) :
    SelectorLowSortedOutputProgress keyOf n sorted value (phase+1) out ready := by
  have hStep := cntLt_succ_left keyOf phase n
  constructor
  · intro i hi hl
    by_cases hOld : i < (cntLt keyOf phase n : ℤ)
    · exact hKeep (h.liveRange i hi hOld)
    · let j := i-(cntLt keyOf phase n : ℤ)
      have hj : j < (cntEq keyOf phase n : ℤ) := by dsimp [j]; omega
      have hNew := hLive j (by dsimp [j]; omega) hj
      have hz : (((sorted+cntLt keyOf phase n : ℕ) : ℤ))+j = (sorted : ℤ)+i := by dsimp [j]; omega
      rwa [hz] at hNew
  · intro i hi hPos
    by_cases hOld : sortPos keyOf n i < cntLt keyOf phase n
    · exact (hPrefix _ hOld).trans (h.exactValues _ hi hOld)
    · let j := sortPos keyOf n i-cntLt keyOf phase n
      have hj : j < cntEq keyOf phase n := by dsimp [j]; omega
      let ix : Fin (cntEq keyOf phase n) := ⟨j,hj⟩
      have hEq : sortPos keyOf n (select ix).val = sortPos keyOf n i := by
        have h := hPositions ix
        change sortPos keyOf n (select ix).val = cntLt keyOf phase n+j at h
        dsimp [j] at h
        omega
      have hId := eq_of_sortPos_eq (kf := keyOf) (select ix).isLt hi hEq
      have hv := hValues ix
      rw [hId] at hv
      have hAddr : sorted+cntLt keyOf phase n+ix.val = sorted+sortPos keyOf n i := by
        change sorted+cntLt keyOf phase n+j = _
        dsimp [j]
        omega
      rwa [hAddr] at hv

theorem SelectorLowSortedOutputProgress.done
    {keyOf : ℕ → ℕ} {n sorted phases : ℕ} {value : ℕ → ℤ}
    {mem : ℕ → ℤ} {live : Set ℤ}
    (h : SelectorLowSortedOutputProgress keyOf n sorted value phases mem live)
    (hKeys : ∀ i < n, keyOf i < phases) :
    OracleWalshInitializedRange live sorted n ∧
      ∀ i < n, mem (sorted+sortPos keyOf n i) = value i := by
  have hn := cntLt_of_forall_lt (kf := keyOf) hKeys
  exact ⟨by simpa only [hn] using h.liveRange,fun i hi => h.exactValues i hi (by
    rw [hn]
    exact sortPos_lt (kf := keyOf) hi)⟩


/-- Close the sorted-prefix invariant around the concrete bucket entry. -/
theorem oracleLightSelectorLowSortPhaseRestore_fromOccupied_initialized
    {lim : Limits} {P : Program} {d t pGrouped pRestore pRoute pSort pVisit pTile pRanked n source ids keys phases offsets cfg sorted output protect : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ) (Static : (ℕ → ℤ) → Set ℤ → Prop)
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hWord : ∀ i < n, |value i| ≤ lim.word)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorLowBucketRankedPhaseBody pRanked))
    (h : Exec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t)
    (hKeys : ∀ i < n, μ (keys+i) = (keyOf i : ℤ))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hKeyFit : keys+n ≤ lim.space)
    (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hKeysLive : OracleWalshInitializedRange r keys n)
    (hStart : ∀ mem ready, r ⊆ ready → Kept μ mem protect → Static mem ready)
    (hOccupied : ∀ i < phases, ∀ (before after : State) work live,
      r ⊆ live → Static before.mem live → 0 < cntEq keyOf i n →
      ∀ select : Fin (cntEq keyOf i n) → Fin n,
      (∀ j, keyOf (select j).val = i ∧
        sortPos keyOf n (select j).val = cntLt keyOf i n+j.val ∧
        before.mem (ids+cntLt keyOf i n+j.val) = ((select j).val : ℤ)) →
      OracleWalshInitializedRange live (((ids+cntLt keyOf i n : ℕ) : ℤ)) (cntEq keyOf i n : ℕ) →
      Exec lim P (d+3) (selectorLowBucketRankedPhaseBody pRanked)
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+3) (selectorLowBucketRankedPhaseBody pRanked)
        ⟨frame [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)],before.mem⟩ after work live ready ∧
        Static after.mem ready ∧
        OracleWalshInitializedRange ready (((sorted+cntLt keyOf i n : ℕ) : ℤ)) (cntEq keyOf i n : ℕ) ∧
        (∀ j, after.mem (sorted+cntLt keyOf i n+j.val) = value (select j).val) ∧
        (∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) ∨
          (sorted ≤ z ∧ z < sorted+cntLt keyOf i n) → after.mem z = before.mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSortPhaseRestoreBody pGrouped pRestore)
      ⟨frame [n,source,ids,keys,phases,offsets,cfg,sorted,output],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready output n ∧ ∀ i < n, out.mem (output+i) = value i := by
  let Progress (i : ℕ) (mem : ℕ → ℤ) (ready : Set ℤ) :=
    Static mem ready ∧ SelectorLowSortedOutputProgress keyOf n sorted value i mem ready
  refine oracleLightSelectorLowSortPhaseRestore_fromKeys_initialized keyOf value Progress
    hGrouped hRestore hSpace hIds hSorted hOutput hIdsOutput hSortedOutput hWord hRoute hSort hVisit hTile h
    hKeys hKey hSource hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hOne hDepth hKeysLive
    ?_ ?_ ?_ ?_
  · intro mem ready hLive hKept
    exact ⟨hStart mem ready hLive hKept,SelectorLowSortedOutputProgress.init⟩
  · intro i hi mem ready hProgress hEmpty
    exact ⟨hProgress.1,hProgress.2.empty hEmpty⟩
  · intro i hi before after work live hLive hProgress hNonempty hIdsLive _ hIDs hExec
    obtain ⟨select,hSelection,hBucketLive⟩ := selectorLowPackedBucketSelection (phase := i) keyOf hIDs hIdsLive
    obtain ⟨ready,hTrack,hStatic,hOutLive,hValues,hFrame⟩ := hOccupied i hi before after work live
      hLive hProgress.1 hNonempty select hSelection hBucketLive hExec
    have hPreserve : ∀ j < cntLt keyOf i n, after.mem (sorted+j) = before.mem (sorted+j) :=
      fun j hj => hFrame _ (Or.inr (Or.inr ⟨by omega,by omega⟩))
    refine ⟨ready,hTrack,⟨hStatic,hProgress.2.step hTrack.keeps hPreserve select
      (fun j => (hSelection j).2.1) hValues hOutLive⟩,?_⟩
    intro z hz
    exact hFrame z (hz.imp_right Or.inl)
  · intro mem ready hProgress
    exact hProgress.2.done hKey

end APSPResearch

end

/-! ### merged from `OracleLightHighPhysicalScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 APSP.PriceCertificate
open scoped Matrix

set_option maxRecDepth 1800 in
open Classical in
/-- Read the actual rank-major bank through a single logical column.
No column copy is required to apply the owner-group scatter algebra. -/
theorem selectorHighSeededScatter_rankMajor_numerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {w total : ℕ} (tiles : ℕ → SelectorTileScheduledJob w) (target : ℤ)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Query → I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (raw : Tag → Job → (I → Option (Bool × Bool)) → ℤ)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job)
    (hc : ∀ u (i : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm i).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group)
    (hCopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b)
    (hSelect : ∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g))
    (hRoute : ∀ u g k, select u g k → g ∈ route u)
    (rows : {r : SelectorScheduledRow (total := total) tiles // r.target = target} ≃ ↥(route q)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites (query q))
    let observe := raw (request q) col
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites (query q)).card a t observe
    let value := fun b tag j => mem (base tag+jobs*(rank b).val+jobIndex j)
    (∀ i : Fin count, mem (base (request q)+jobs*i.val+jobIndex col) = (alignedCappedZetaTable sites cap seed).get i) →
    (∀ row, let g := rows row
      row.val.value = alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) →
    (∑ v ∈ Finset.range total, (tiles v).contribution target) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), observe ((alignedDescendantEquiv (query q)).symm u).val := by
  intro count rank H observe seed value hTable hRows
  let column (i : ℕ) := mem (base (request q)+jobs*i+jobIndex col)
  apply selectorHighSeededScatter_numerator tiles target sites cap query a t hat raw column
    (fun _ _ => 0) q col hc copied key route request select owner hCopy hSelect hRoute rows
  · intro i
    simpa only [column,zero_add,seed,H,observe] using hTable i
  · intro row
    exact (hRows row).trans (by
      let g := (rows row).val
      change (∑ k : K g, (if select q g k then (1 : ℤ) else 0) *
        alignedCompressedOwnerValue copied key (fun b => value b (request q) col) g k) =
        ∑ k : K g, (if select q g k then (1 : ℤ) else 0) *
          alignedCompressedOwnerValue copied key (fun b => column (0+(rank b).val)) g k
      simp only [value,column,zero_add])


/-- The high dictionary uses the same translated and cropped raw values
as the physical regional low/high decomposition. -/
noncomputable def selectorHighCachedRegionalRawOperands
    {M k : ℕ} {Region : Type*} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    (WalshOperandWords (M+k) → ℤ) × (WalshOperandWords (M+k) → ℤ) :=
  if sourceGates then
    walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR i j run
  else
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let left' := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let right' := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  ⟨walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false (if phaseMasks then {QL} else good) Γ Ξ left' run w.1 w.2),
    walshRegionalCrop regions sites capR capL
      (fun w => walshGlobalOperand true (if phaseMasks then {QR} else good) Γ Ξ right' run w.1 w.2)⟩

open Classical in
/-- A dictionary numerator for a genuine cached regional translation is
the exact LCM-scaled high summand of the physical run. -/
theorem selectorHighSeededScatter_cachedRegionalRun
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (numerator : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let operands := selectorHighCachedRegionalRawOperands good Γ Ξ left right QL QR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    numerator = (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val) →
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      highRunNumerator
        (if sourceGates then selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR
          normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run
        else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks) cutoff := by
  intro operands signsL signsR query raw hNumerator
  have hCount : Fintype.card (alignedBasePrivateSites query) = 2*M :=
    (highWalshQuery_sharedCounts position QL QR normalL normalR signsL signsR).1
  have hScale : (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) =
      (Nat.lcmUpto (2*M) : ℤ) := by rw [hCount]
  rw [hScale] at hNumerator
  cases sourceGates <;>
    exact selectorHighSeededScatter_scalarRun position operands.1 operands.2 QL QR
      normalL normalR signsL signsR cutoff numerator hNumerator

/-- The high slab uses the precise request-major run rank of the
translated count loop. -/
def selectorHighCountRunCell {requests left right dim : ℕ}
    (hi : ℕ) (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)) : ℕ :=
  hi+q.val*(left*(right*(2*dim+1)))+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val

/-- A zero-initialized scatter cell decodes to the physical high
summand when the scheduled contributions have that exact integer sum. -/
theorem selectorHighCountRunSlab_toInt
    {w total requests left right dim H : ℕ}
    (tiles : ℕ → SelectorTileScheduledJob w) (hi : ℕ) (tracked : Set ℤ)
    (mid next : ℤ → BitVec w) (high : Fin requests → Fin left → Fin right → ℤ → ℤ)
    (hw : 0 < w)
    (hEffect : ∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
      (∑ t ∈ Finset.range total, (tiles t).contribution z))
    (hTrack : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      ((selectorHighCountRunCell hi q i j r : ℕ) : ℤ) ∈ tracked)
    (hZero : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)), mid (selectorHighCountRunCell hi q i j r) = 0)
    (hSum : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      (∑ t ∈ Finset.range total, (tiles t).contribution (selectorHighCountRunCell hi q i j r)) =
        (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim))
    (hFit : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      |(Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)| < (2 : ℤ)^(w-1)) :
    ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      (next (selectorHighCountRunCell hi q i j r)).toInt =
        (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim) := by
  intro q i j r
  rw [hEffect _ (hTrack q i j r),hZero q i j r,hSum q i j r]
  change (BitVec.ofNat w 0 + _).toInt = _
  rw [BitVec.zero_add]
  obtain ⟨hL,hR⟩ := abs_lt.mp (hFit q i j r)
  exact BitVec.toInt_ofInt_eq_self hw (by omega) hR

open Classical in
/-- Dictionary contraction of one physical query, translation pair and signed run. -/
noncomputable def selectorHighCachedRegionalDictionaryNumerator
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    ℤ :=
    let operands := selectorHighCachedRegionalRawOperands good Γ Ξ left right QL QR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val)

open Classical in
/-- The physical dictionary numerator and scalar high summand coincide
before any word-size conversion. -/
theorem selectorHighCachedRegionalDictionaryNumerator_eq
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ left right QL QR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run cutoff phaseMasks sourceGates =
      (Nat.lcmUpto (2*M) : ℤ)*highRunNumerator
        (if sourceGates then selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR
          normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run
        else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks) cutoff := by
  exact selectorHighSeededScatter_cachedRegionalRun position good Γ Ξ left right QL QR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run cutoff _ phaseMasks sourceGates rfl

open Classical in
/-- Read the whole high numerator slab after the scheduled scatter,
at precisely the addresses consumed by the translated count loop. -/
theorem selectorHighCountRunSlab_cachedRegional
    {I : Type} [Fintype I] [DecidableEq I] {M k w total requests : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : Fin requests → WalshBandTransform ℤ M k)
    (QL QR : Fin requests → WalshBandBlock M k)
    (normalL normalR aL aR : Fin requests → Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin requests → Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (tiles : ℕ → SelectorTileScheduledJob w) (hi : ℕ) (tracked : Set ℤ)
    (mid next : ℤ → BitVec w) (hw : 0 < w)
    (hEffect : ∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
      (∑ t ∈ Finset.range total, (tiles t).contribution z))
    (phaseMasks : Bool := false) :
    let high := fun q i j r => highRunNumerator
      (selectorLowCachedRegionalFoldFactors good Γ Ξ (left q) (right q) (QL q) (QR q)
        (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions sites capL capR i j r phaseMasks)
      (cutoff q i j r)
    let target := fun (q : Fin requests) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
      (r : Fin (2*(M+k)+1)) => selectorHighCountRunCell hi q i j r
    (∀ q i j r, (target q i j r : ℤ) ∈ tracked) →
    (∀ q i j r, mid (target q i j r) = 0) →
    (∀ q i j r, let run := (r.val : ℤ)-(M+k : ℕ)
      (∑ t ∈ Finset.range total, (tiles t).contribution (target q i j r)) =
        selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ (left q) (right q) (QL q) (QR q)
          (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions sites capL capR i j run
          (cutoff q i j run) phaseMasks) →
    (∀ q i j (r : Fin (2*(M+k)+1)),
      |(Nat.lcmUpto (2*M) : ℤ)*high q i j ((r.val : ℤ)-(M+k : ℕ))| < (2 : ℤ)^(w-1)) →
    ∀ q i j r, (next (target q i j r)).toInt =
      (Nat.lcmUpto (2*M) : ℤ)*high q i j ((r.val : ℤ)-(M+k : ℕ)) := by
  intro high target hTrack hZero hSum hFit
  refine selectorHighCountRunSlab_toInt (H := 2*M) tiles hi tracked mid next high hw hEffect
    hTrack hZero ?_ hFit
  intro q i j r
  exact (hSum q i j r).trans (selectorHighCachedRegionalDictionaryNumerator_eq position good Γ Ξ
    (left q) (right q) (QL q) (QR q) (normalL q) (normalR q) (aL q) (aR q)
    shiftsL shiftsR regions sites capL capR i j _ _ phaseMasks)


theorem selectorHighCountRunCell_inSlab {requests left right dim : ℕ}
    (hi : ℕ) (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)) :
    hi ≤ selectorHighCountRunCell hi q i j r ∧
      selectorHighCountRunCell hi q i j r < hi+requests*(left*(right*(2*dim+1))) := by
  let stride := left*(right*(2*dim+1))
  have hNext := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt q.isLt)
  rw [Nat.succ_mul] at hNext
  have hRank := (selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).isLt
  change _ < stride at hRank
  unfold selectorHighCountRunCell
  change _ ≤ hi+q.val*stride+_ ∧ hi+q.val*stride+_ < hi+requests*stride
  omega

/-- Supply the high slab zero precondition from the real compiled
visitor's immutable-memory frame, before the first scatter. -/
theorem selectorHighCountRunSlab_midZero
    {lim : Limits} {w requests left right dim : ℕ} {μ : ℕ → ℤ} {mid : ℤ → BitVec w}
    (hi : ℕ) (immutable : Set ℕ)
    (hFrame : ∀ z, Limits.Addr lim z → z.toNat ∈ immutable → mid z = BitVec.ofInt w (μ z.toNat))
    (hFit : hi+requests*(left*(right*(2*dim+1))) ≤ lim.space)
    (hZeros : ∀ x, hi ≤ x → x < hi+requests*(left*(right*(2*dim+1))) → x ∈ immutable ∧ μ x = 0) :
    ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      mid (selectorHighCountRunCell hi q i j r) = 0 := by
  intro q i j r
  let x := selectorHighCountRunCell hi q i j r
  obtain ⟨hx,hX⟩ := selectorHighCountRunCell_inSlab hi q i j r
  obtain ⟨hRead,hZero⟩ := hZeros x hx hX
  have hAddr : Limits.Addr lim (x : ℤ) := by
    unfold Limits.Addr
    omega
  rw [hFrame _ hAddr (by simpa only [Int.toNat_natCast] using hRead),Int.toNat_natCast,hZero]
  simp


/-- Ranked entries cover the entire high slab, including the degenerate
empty slab when either translation list is empty. -/
theorem selectorHighCountRunSlab_ready_of_ranks
    {requests left right dim : ℕ} {ready : Set ℤ} (hi : ℕ)
    (hRank : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      ((selectorHighCountRunCell hi q i j r : ℕ) : ℤ) ∈ ready) :
    oracleLightDenseSpan ready hi (requests*(left*(right*(2*dim+1))) : ℕ) := by
  let stride := left*(right*(2*dim+1))
  intro z hz hZ
  have hCast := Int.toNat_of_nonneg hz
  have hBound : z.toNat < requests*stride := by
    change z < (requests*stride : ℤ) at hZ
    omega
  obtain ⟨⟨q,u⟩,hQu⟩ := finProdFinEquiv.surjective ⟨z.toNat,hBound⟩
  obtain ⟨⟨i,j,r⟩,hu⟩ := (selectorTranslatedRunRank left right (2*dim+1)).surjective u
  have hVal : u.val+stride*q.val = z.toNat := by
    exact congrArg Fin.val hQu
  have hAddr : (selectorHighCountRunCell hi q i j r : ℤ) = (hi : ℤ)+z := by
    unfold selectorHighCountRunCell
    rw [hu,Nat.mul_comm q.val]
    change ((hi+stride*q.val+u.val : ℕ) : ℤ) = (hi : ℤ)+z
    rw [Nat.add_assoc,Nat.add_comm (stride*q.val),hVal,Nat.cast_add,hCast]
  exact hAddr ▸ hRank q i j r

end APSPResearch

end

/-! ### merged from `OracleLightHighOwnerRankMajor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- Contract one original request over its routed owners using the rank-major bank. -/
theorem selectorHighRankMajor_ownerNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Query → I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (raw : Tag → Job → (I → Option (Bool × Bool)) → ℤ)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job)
    (hc : ∀ u (i : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm i).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group)
    (hCopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b)
    (hSelect : ∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g))
    (hRoute : ∀ u g k, select u g k → g ∈ route u) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites (query q))
    let observe := raw (request q) col
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites (query q)).card a t observe
    let value := fun b tag j => mem (base tag+jobs*(rank b).val+jobIndex j)
    (∀ i : Fin count, mem (base (request q)+jobs*i.val+jobIndex col) = (alignedCappedZetaTable sites cap seed).get i) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), observe ((alignedDescendantEquiv (query q)).symm u).val := by
  intro count rank H observe seed value hTable
  let anchor := alignedAnchorCappedBase sites cap (query q) a (hc q)
  let incident := fun u b => b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u))
  rw [alignedOwnerCoefficientProduct_readout copied key route request select value incident owner
    hCopy hSelect hRoute q col]
  calc
    _ = ∑ i, value (anchor i) (request q) col := by
      symm
      apply Fintype.sum_of_injective anchor anchor.injective
      · intro b hb
        exact if_neg (show ¬ incident q b from hb)
      · intro i
        exact (if_pos (show incident q (anchor i) from ⟨i,rfl⟩)).symm
    _ = _ := by
      have hSum := alignedSharedRedistribution_lcmKeySum sites cap (query q) a t hat observe (hc q)
      dsimp only at hSum
      rw [← hSum]
      apply Finset.sum_congr rfl
      intro i _
      exact hTable (rank (anchor i))

open scoped Matrix in
open Classical in
/-- The rank-major owner readout consumes the seed column used by the
collapsed high slab. With source-local gates, the seed observation is
shared across all query masks in the band pair. -/
theorem selectorHighRankMajor_regionalNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {M k : ℕ} {Region : Type*} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (QL QR : Query → WalshBandBlock M k) (normalL normalR aL aR : Query → Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (regionSites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (hat : a ≤ t)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) (sourceGates : Bool := false) :
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u) (normalL u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QL u))ᵀ *ᵥ walshVectorEquiv k (aR u))))
      (highWalshQueryHalf (QR u) (normalR u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QR u))ᵀ *ᵥ walshVectorEquiv k (aL u)))) ∘
        position.symm
    let operands := if sourceGates then
      walshRegionalSourceGatedOperands good Γ Ξ left right
        shiftsL shiftsR regions regionSites capL capR i j run
      else selectorHighCachedRegionalRawOperands good Γ Ξ left right (QL q) (QR q)
        shiftsL shiftsR regions regionSites capL capR i j run true
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a t observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ left right (QL q) (QR q)
        (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions regionSites capL capR
        i j run t true sourceGates := by
  intro query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  let signsL := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QL q))ᵀ *ᵥ walshVectorEquiv k (aR q))
  let signsR := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QR q))ᵀ *ᵥ walshVectorEquiv k (aL q))
  have hCounts : Fintype.card (alignedBasePrivateSites (query q)) = 2*M ∧
      (ordinaryLeafSites (query q)).card = 2*k :=
    highWalshQuery_sharedCounts position (QL q) (QR q) (normalL q) (normalR q) signsL signsR
  refine selectorHighRankMajor_ownerNumerator sites cap query a t hat (fun _ _ => observe)
    mem base jobs jobIndex q col hc copied key route request select owner hCopy hSelect hRoute ?_
  intro b
  rw [hCounts.1,hCounts.2]
  exact hTable b

end APSPResearch

end

/-! ### merged from `SelectorHighZetaColumns` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Copy one contiguous final zeta layer into its job column. The
destination starts at that column's offset in the rank-major bank. -/
def selectorHighZetaColumnStoreBody : Stmt :=
  .for 4 (v 0) (.store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4))) ;;
  .set 0 (k 0)

def selectorHighZetaColumnStoreTime (count : ℕ) : ℕ := 35*count+20

/-- The strided write preserves every other job column and every
source cell. -/
theorem selectorHighZetaColumnStore_meets
    {lim : Limits} {P : Program} {d entry count src dst jobs col : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighZetaColumnStoreBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCol : col < jobs) (_hJobs : jobs ≤ lim.space)
    (hSrc : src+count ≤ lim.space) (hDst : dst+count*jobs ≤ lim.space)
    (_hStart : dst+col ≤ lim.space)
    (hApart : Apart src count dst (count*jobs))
    (hWord : ∀ i < count, |μ (src+i)| ≤ lim.word) :
    Meets lim P entry d [count,src,dst+col,jobs] μ (selectorHighZetaColumnStoreTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i*jobs+col) = μ (src+i)) ∧
        ∀ z, (∀ i < count, z ≠ dst+i*jobs+col) → out z = μ z) := by
  let address (i : ℕ) := dst+i*jobs+col
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (address j) = μ (src+j)) ∧
    (∀ z, (∀ j < i, z ≠ address j) → mem z = μ z)
  have hAddrFit {i : ℕ} (hi : i < count) : address i < dst+count*jobs := by
    have hStep := Nat.mul_le_mul_right jobs (show i+1 ≤ count by omega)
    rw [Nat.add_mul,Nat.one_mul] at hStep
    unfold address
    omega
  have hInv : Inv 0 μ := ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaColumnStoreBody selectorHighZetaColumnStoreTime
  refine Ends.next (35*count+10) (Ends.forScratch [] Inv count 24 hInv
    ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hDone
    have hRead : mem (src+i) = μ (src+i) := by
      apply hDone.2
      intro j hj
      have hOut := hAddrFit (show j < count by omega)
      unfold address at *
      unfold Apart at hApart
      omega
    have hDstFit : address i < lim.space := (hAddrFit hi).trans_le hDst
    have hMulFit : i*jobs < lim.space := by unfold address at hDstFit; omega
    have hAddrZ : ((dst+col : ℕ) : ℤ)+(i : ℤ)*jobs = (address i : ℤ) := by
      push_cast
      unfold address
      push_cast
      ring
    have hReadZ : ((src : ℤ)+i).toNat = src+i := by omega
    have hWriteZ : ((dst+col : ℕ) : ℤ)+(i : ℤ)*jobs ≤ lim.word := hAddrZ ▸ (by omega)
    have hMulZ : (i : ℤ)*jobs ≤ lim.word := by
      exact_mod_cast (by omega : ((i*jobs : ℕ) : ℤ) ≤ lim.word)
    have hVal := abs_le.mp (hWord i hi)
    refine Ends.storeTo (address i) (μ (src+i)) ?_
      (by light_side [hAddrZ,hReadZ,hRead,hDstFit,hMulZ,Nat.cast_add]) (by light_time)
    change Inv (i+1) (Function.update mem (address i) (μ (src+i)))
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases hj' : j = i
      · subst j
        simp
      · have hLt : j < i := by omega
        have hBefore := Nat.mul_lt_mul_of_pos_right hLt (by omega : 0 < jobs)
        have hNe : address j ≠ address i := by unfold address; omega
        rw [Function.update_of_ne hNe]
        exact hDone.1 j hLt
    · intro z hz
      rw [Function.update_of_ne (hz i (by omega))]
      exact hDone.2 z (fun j hj => hz j (by omega))
  · intro loc mem hEnd
    exact Ends.setTo 0 ⟨rfl,hEnd.1,hEnd.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

/-- All strided copies of one job are compatible with the CSR reader's
rank-major addressing, and different jobs cannot alias. -/
theorem selectorHighZetaColumnStore_distinct {base jobs i j c e : ℕ}
    (hc : c < jobs) (he : e < jobs) (hne : c ≠ e) :
    base+i*jobs+c ≠ base+j*jobs+e := by
  intro h
  have hEq : i*jobs+c = j*jobs+e := by omega
  have hMod := congrArg (· % jobs) hEq
  rw [Nat.mul_comm i,Nat.mul_comm j,Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt he] at hMod
  exact hne hMod

/-- Feed one copied column into the rank-major bank without disturbing
any column already produced for the same coefficient class. -/
theorem selectorHighZetaColumnStore_updateBank
    {μ out : ℕ → ℤ} {count jobs src dst : ℕ} (col : Fin jobs)
    (value : Fin count → Fin jobs → ℤ)
    (hSrc : ∀ i : Fin count, μ (src+i.val) = value i col)
    (hOld : ∀ (j : Fin jobs), j ≠ col → ∀ i : Fin count,
      μ (dst+jobs*i.val+j.val) = value i j)
    (hColumn : ∀ i < count, out (dst+i*jobs+col.val) = μ (src+i))
    (hKeep : ∀ z, (∀ i < count, z ≠ dst+i*jobs+col.val) → out z = μ z) :
    ∀ (i : Fin count) (j : Fin jobs), out (dst+jobs*i.val+j.val) = value i j := by
  intro i j
  by_cases h : j = col
  · subst j
    rw [Nat.mul_comm jobs,hColumn i.val i.isLt]
    exact hSrc i
  · rw [hKeep _ (fun r _ => ?_),hOld j h i]
    rw [Nat.mul_comm jobs i.val]
    exact selectorHighZetaColumnStore_distinct j.isLt col.isLt (fun hEq => h (Fin.ext hEq))

private def highZetaColumnStoreStep : Stmt :=
  .store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4))

private def highZetaColumnStoreLoop : Stmt :=
  .while (v 4 <' v 0) (highZetaColumnStoreStep ;; .set 4 (v 4 +' k 1))

private theorem highZetaColumnStoreLoop_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {body : Stmt} {before after : State}
    {count src dst jobs : ℤ}
    (h : Exec lim P d body before after time) (hBody : body = highZetaColumnStoreLoop)
    (hLoc : before.loc 0 = count ∧ before.loc 1 = src ∧ before.loc 2 = dst ∧ before.loc 3 = jobs)
    (hIdx : 0 ≤ before.loc 4)
    {ready : Set ℤ} (hSource : oracleLightDenseSpan ready src count) :
    ∃ final, OracleNativeInitializedExec lim P d body before after time ready final ∧
      ∀ i : ℤ, before.loc 4 ≤ i → i < count → dst+i*jobs ∈ final := by
  unfold highZetaColumnStoreLoop at hBody
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hBody
    refine ⟨ready,.whileFalse hSafe hStop (by trivial),?_⟩
    intro i hi hCount
    exact False.elim (hStop (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hCount))
  | @whileTrue dep a mid _ _ _ _ _ hSafe hYes hRound _ _ ih =>
    cases hBody
    have hi : a.loc 4 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hYes
    cases hRound with | seq hStore hInc =>
    unfold highZetaColumnStoreStep at hStore
    cases hStore with | store hAddr hValue hMem =>
    cases hInc with | set hIncSafe =>
    have hRead : OracleNativeExpressionReads a ready (M (v 1 +' v 4)) := by
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc.2.1] using hSource (a.loc 4) hIdx hi
    have hWrite : (v 2 +' (v 4 *' v 3)).val a = dst+a.loc 4*jobs := by
      simp [Expr.val,Op.eval,hLoc.2.2.1,hLoc.2.2.2]
    let live := insert (dst+a.loc 4*jobs) ready
    have hTrackStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready) hAddr hValue hMem
      (by trivial) hRead
    let mid : State := ⟨Function.update a.loc 4 (a.loc 4+1),
      Function.update a.mem ((v 2 +' (v 4 *' v 3)).val a).toNat ((M (v 1 +' v 4)).val a)⟩
    have hRawTrack := OracleNativeInitializedExec.seq hTrackStore
      (.set (x := 4) hIncSafe (by trivial))
    have hLiveEq : insert ((v 2 +' (v 4 *' v 3)).val a) ready = live := by
      rw [hWrite]
    have hTrack := hLiveEq ▸ hRawTrack
    have hLoc' : mid.loc 0 = count ∧ mid.loc 1 = src ∧ mid.loc 2 = dst ∧ mid.loc 3 = jobs := by
      simpa [mid,Expr.val] using hLoc
    obtain ⟨final,hTail,hRows⟩ := ih rfl hLoc' (by simp [Expr.val,Op.eval]; omega)
      (ready := live) (fun j hj hj' => Set.mem_insert_of_mem _ (hSource j hj hj'))
    refine ⟨final,.whileTrue hSafe hYes (by trivial) hTrack hTail,?_⟩
    intro i hlo hhi
    by_cases he : i = a.loc 4
    · subst i
      exact hTail.keeps (Set.mem_insert _ _)
    · exact hRows i (by simp [Expr.val,Op.eval]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The actual column copy reads only the initialized final layer and
adds every addressed coefficient to the ready set. -/
theorem selectorHighZetaColumnStore_initialized
    {lim : Limits} {P : Program} {d time count src dst jobs col : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaColumnStoreBody
      ⟨frame [count,src,dst+col,jobs],μ⟩ out time)
    (hSource : oracleLightDenseSpan ready src count) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaColumnStoreBody
      ⟨frame [count,src,dst+col,jobs],μ⟩ out time ready final ∧
      ∀ i : Fin count, ((dst+i.val*jobs+col : ℕ) : ℤ) ∈ final := by
  unfold selectorHighZetaColumnStoreBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInitSafe =>
  cases hRet with | set hRetSafe =>
  obtain ⟨final,hLoop',hRows⟩ := highZetaColumnStoreLoop_initialized hLoop rfl
    (count := count) (src := src) (dst := dst+col) (jobs := jobs)
    (by simp [frame,Expr.val]) (by simp [Expr.val]) hSource
  refine ⟨final,.seq (.seq (.set (x := 4) hInitSafe trivial) hLoop') (.set (x := 0) hRetSafe trivial),?_⟩
  intro i
  have hi : (i.val : ℤ) < count := by exact_mod_cast i.isLt
  have hCell := hRows i.val (by simp [Expr.val]) hi
  push_cast
  convert hCell using 1
  ring

end APSPResearch

end

/-! ### merged from `OracleLightHighSeededZetaColumn` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Generate a final zeta table, then publish it in the job column of
the rank-major bank. The four copy arguments follow the zeta frame. -/
def oracleLightHighSeededZetaColumnBody (pZeta pStore : ℕ) : Stmt :=
  .call pZeta (selectorHighSeededDictionaryLocalArgs 0 116) 120 ;;
  .call pStore [v 116,v 117,v 118,v 119] 0

def oracleLightHighSeededZetaColumnArgs (zeta : List ℤ) (count src bank jobs col : ℕ) : List ℤ :=
  zeta++[(count : ℤ),src,((bank+col : ℕ) : ℤ),jobs]

private theorem highZetaColumnArgs_zeta (zeta : List ℤ) (tail : List ℤ)
    (hLen : zeta.length = 116) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 0 116).map (·.val ⟨frame (zeta++tail),μ⟩)) = zeta := by
  rw [← hLen]
  exact selectorHighDictionaryLocalArgs_span [] zeta tail 0 rfl _ (by intros; rfl)

private theorem highZetaColumnArgs_copy (zeta : List ℤ) (count src bank jobs col : ℕ)
    (hLen : zeta.length = 116) (ret : ℤ) (mem : ℕ → ℤ) :
    ([v 116,v 117,v 118,v 119].map
      (·.val ⟨Function.update (frame (oracleLightHighSeededZetaColumnArgs zeta count src bank jobs col))
        120 ret,mem⟩)) = [(count : ℤ),src,((bank+col : ℕ) : ℤ),jobs] := by
  let tail : List ℤ := [count,src,((bank+col : ℕ) : ℤ),jobs]
  change (selectorHighSeededDictionaryLocalArgs 116 tail.length).map
    (·.val ⟨Function.update (frame (zeta++tail)) 120 ret,mem⟩) = tail
  refine selectorHighDictionaryLocalArgs_span zeta tail [] 116 hLen _ ?_
  intro i hi
  have hBound : i < 4 := hi
  have hNe : 116+i ≠ 120 := by omega
  simp only [List.append_nil,Function.update_of_ne hNe]

private theorem highZetaColumnLocals_safe (lim : Limits) (a : State) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs 0 116, e.Safe lim a := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem highZetaColumnLocals_reads (a : State) (ready : Set ℤ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs 0 116, OracleNativeExpressionReads a ready e := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

/-- The actual copy publishes the exact zeta values at CSR addresses
and preserves protected input cells and all other job columns. -/
theorem oracleLightHighSeededZetaColumn_meets
    {lim : Limits} {P : Program} {d entry pZeta pStore tz count src bank jobs col : ℕ}
    {μ : ℕ → ℤ}
    (zeta : List ℤ) (hLen : zeta.length = 116)
    (value : Fin count → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (oracleLightHighSeededZetaColumnBody pZeta pStore))
    (hStore : P[pStore]? = some selectorHighZetaColumnStoreBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCol : col < jobs) (hJobs : jobs ≤ lim.space)
    (hSrc : src+count ≤ lim.space) (hBank : bank+count*jobs ≤ lim.space)
    (hStart : bank+col ≤ lim.space) (hApart : Apart src count bank (count*jobs))
    (hKeep : ∀ z, keep z → ∀ i < count, z ≠ bank+i*jobs+col)
    (hWord : ∀ i : Fin count, |value i| ≤ lim.word)
    (hZeta : Meets lim P pZeta (d+1) zeta μ tz (fun _ mem =>
      (∀ i : Fin count, mem (src+i.val) = value i) ∧ ∀ z, keep z → mem z = μ z)) :
    Meets lim P entry d (oracleLightHighSeededZetaColumnArgs zeta count src bank jobs col) μ
      (tz+selectorHighZetaColumnStoreTime count+124) (fun ret out => ret = 0 ∧
        (∀ i : Fin count, out (bank+jobs*i.val+col) = value i) ∧
        ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold oracleLightHighSeededZetaColumnBody
  refine Ends.seq (tz+118) (selectorHighZetaColumnStoreTime count+6) ?_ (by omega)
  refine Ends.callTo hZeta ?_ ⟨highZetaColumnLocals_safe _ _,?_⟩ hDepth ?_
  · intro ret mem ⟨hValue,hFrame⟩
    have hCopy := selectorHighZetaColumnStore_meets (d := d+1) hStore hSpace hOne
      hCol hJobs hSrc hBank hStart hApart (fun i hi => hValue ⟨i,hi⟩ ▸ hWord ⟨i,hi⟩)
    refine Ends.callTo hCopy ?_ ⟨by light_side,?_⟩ hDepth (by simp [Expr.cost,Nat.add_comm])
    · intro r out ⟨hRet,hCells,hKept⟩
      refine ⟨?_,?_,fun z hz => (hKept z (hKeep z hz)).trans (hFrame z hz)⟩
      · change frame (setLocal _ 0 r) 0 = 0
        simpa only [← update_frame_setLocal,Function.update_self] using hRet
      · intro i
        change out (bank+jobs*i.val+col) = value i
        rw [Nat.mul_comm jobs,hCells i.val i.isLt,hValue i]
    · simpa only [← update_frame_setLocal,Nat.cast_add] using highZetaColumnArgs_copy zeta count src bank jobs col hLen ret mem
  · exact highZetaColumnArgs_zeta zeta _ hLen μ
  · simp [selectorHighSeededDictionaryLocalArgs,List.map_map,Expr.cost,Function.comp_def]
    omega

/-- In an actual execution, each entry of the published job column is
initialized by the copy from the final zeta span. -/
theorem oracleLightHighSeededZetaColumn_initialized
    {lim : Limits} {P : Program} {d t pZeta pStore pPair pSeedZeta count src bank jobs col : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (zeta : List ℤ) (hLen : zeta.length = 116)
    (hz : P[pZeta]? = some (oracleLightHighSeededZetaBody pPair pSeedZeta))
    (hs : P[pStore]? = some selectorHighZetaColumnStoreBody)
    (h : Exec lim P d (oracleLightHighSeededZetaColumnBody pZeta pStore)
      ⟨frame (oracleLightHighSeededZetaColumnArgs zeta count src bank jobs col),μ⟩ out t)
    (hZeta : ∀ {mid fuel},
      Exec lim P (d+1) (oracleLightHighSeededZetaBody pPair pSeedZeta) ⟨frame zeta,μ⟩ mid fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) (oracleLightHighSeededZetaBody pPair pSeedZeta)
        ⟨frame zeta,μ⟩ mid fuel ready live ∧ oracleLightDenseSpan live src count) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededZetaColumnBody pZeta pStore)
      ⟨frame (oracleLightHighSeededZetaColumnArgs zeta count src bank jobs col),μ⟩ out t ready final ∧
      ∀ i : Fin count, ((bank+jobs*i.val+col : ℕ) : ℤ) ∈ final := by
  unfold oracleLightHighSeededZetaColumnBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafe hCode hDepth hRun =>
  rw [hz,Option.some.injEq] at hCode
  subst hCode
  rw [show (selectorHighSeededDictionaryLocalArgs 0 116).map
    (·.val ⟨frame (oracleLightHighSeededZetaColumnArgs zeta count src bank jobs col),μ⟩) = zeta from
      highZetaColumnArgs_zeta zeta _ hLen μ] at hRun
  obtain ⟨live,hTrack,hSource⟩ := hZeta hRun
  cases hSecond with | call hSafe' hCode' hDepth' hRun' =>
  rw [hs,Option.some.injEq] at hCode'
  subst hCode'
  rw [highZetaColumnArgs_copy zeta count src bank jobs col hLen] at hRun'
  obtain ⟨final,hCopy,hCells⟩ := selectorHighZetaColumnStore_initialized
    (dst := bank) (col := col) hRun' hSource
  refine ⟨final,.seq (.call (r' := live) hSafe (highZetaColumnLocals_reads _ _) hz hDepth ?_)
    (.call (r := live) hSafe' ?_ hs hDepth' ?_),?_⟩
  · simpa only [oracleLightHighSeededZetaColumnArgs,highZetaColumnArgs_zeta zeta _ hLen μ] using hTrack
  · simp [OracleNativeExpressionReads]
  · rwa [highZetaColumnArgs_copy zeta count src bank jobs col hLen]
  · intro i
    simpa only [Nat.mul_comm jobs] using hCells i

end APSPResearch

end

/-! ### merged from `OracleLightHighSeededZetaBank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def highZetaColumnRecordArgs : List Expr :=
  ((List.range 116).map fun i => M (v 0 +' k i))++[v 1,v 2,v 3,v 4]

/-- The fixed-width record supplies the seeded zeta frame. The caller
supplies the copy parameters, including the current job's column. -/
def oracleLightHighSeededZetaRecordBody (pColumn : ℕ) : Stmt :=
  .call pColumn highZetaColumnRecordArgs 0

def oracleLightHighSeededZetaRecordTime (tick : ℕ) : ℕ := tick+470

private theorem highZetaColumnRecordArgs_at
    {μ : ℕ → ℤ} {record count src bank jobs col : ℕ} {words : List ℤ}
    (hLen : words.length = 116) (hRecord : Seg μ record words) :
    highZetaColumnRecordArgs.map (·.val ⟨frame [record,count,src,bank+col,jobs],μ⟩) =
      oracleLightHighSeededZetaColumnArgs words count src bank jobs col := by
  unfold highZetaColumnRecordArgs oracleLightHighSeededZetaColumnArgs
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp [hLen]
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range,Expr.val,Op.eval,frame,List.getD_cons_zero]
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hRecord i hj

/-- Load the real descriptor fields and forward the job's column
without changing the publisher's postcondition. -/
theorem oracleLightHighSeededZetaRecord_meets
    {lim : Limits} {P : Program} {d entry pColumn tick record count src bank jobs col : ℕ}
    {μ : ℕ → ℤ} {words : List ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightHighSeededZetaRecordBody pColumn))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : record+116 ≤ lim.space)
    (hLen : words.length = 116) (hRecord : Seg μ record words)
    (hColumn : Meets lim P pColumn (d+1)
      (oracleLightHighSeededZetaColumnArgs words count src bank jobs col) μ tick Q) :
    Meets lim P entry d [record,count,src,bank+col,jobs] μ (oracleLightHighSeededZetaRecordTime tick) Q := by
  apply Meets.of_body he
  unfold oracleLightHighSeededZetaRecordBody oracleLightHighSeededZetaRecordTime
  refine Ends.callTo hColumn (fun _ _ h => by simpa [← update_frame_setLocal] using h) ?_ hDepth ?_
  · refine ⟨?_,highZetaColumnRecordArgs_at hLen hRecord⟩
    intro e he'
    rw [highZetaColumnRecordArgs,List.mem_append] at he'
    rcases he' with he'|he'
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he'
      have hi' := List.mem_range.mp hi
      simp [Expr.Safe,Expr.val,Op.eval,frame,Limits.Addr,abs_le]
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
      rcases he' with rfl|rfl|rfl|rfl <;> trivial
  · have hCost : (highZetaColumnRecordArgs.map Expr.cost).sum+2 = 470 := by decide +kernel
    omega

/-- The bank sweep reuses the same contiguous zeta scratch for every
job and selects a fresh rank-major output column on each call. -/
def oracleLightHighSeededZetaBankBody (pRecord : ℕ) : Stmt :=
  .for 5 (v 0) (.call pRecord [v 2 +' (k 116 *' v 5),v 1,v 3,v 4 +' v 5,v 0] 6) ;;
  .set 0 (k 0)

def oracleLightHighSeededZetaBankTime (jobs tick : ℕ) : ℕ :=
  jobs*(oracleLightHighSeededZetaRecordTime tick+50)+20

/-- The actual outer loop populates all columns, with a uniform per-job
time bound. Previously copied columns and immutable records survive. -/
theorem oracleLightHighSeededZetaBank_meets
    {lim : Limits} {P : Program} {d entry pRecord pColumn tick jobs count records src bank : ℕ}
    {μ : ℕ → ℤ}
    (words : Fin jobs → List ℤ) (value : Fin count → Fin jobs → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (oracleLightHighSeededZetaBankBody pRecord))
    (hRecordCode : P[pRecord]? = some (oracleLightHighSeededZetaRecordBody pColumn))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRecords : records+jobs*116 ≤ lim.space) (hOffsets : bank+jobs ≤ lim.space)
    (hOne : 1 ≤ lim.word)
    (hLen : ∀ j, (words j).length = 116)
    (hData : ∀ j : Fin jobs, Seg μ (records+116*j.val) (words j))
    (hKeepRecord : ∀ z, ¬ Outside records (jobs*116) z → keep z)
    (hColumn : ∀ (j : Fin jobs) mem, (∀ z, keep z → mem z = μ z) →
      Meets lim P pColumn (d+2) (oracleLightHighSeededZetaColumnArgs (words j) count src bank jobs j.val)
        mem tick (fun _ out =>
          (∀ i : Fin count, out (bank+jobs*i.val+j.val) = value i j) ∧
          (∀ i : Fin count, ∀ e : Fin jobs, e.val < j.val →
            out (bank+jobs*i.val+e.val) = mem (bank+jobs*i.val+e.val)) ∧
          ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [jobs,count,records,src,bank] μ (oracleLightHighSeededZetaBankTime jobs tick)
      (fun ret out => ret = 0 ∧ (∀ i j, out (bank+jobs*i.val+j.val) = value i j) ∧
        ∀ z, keep z → out z = μ z) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i : Fin count, ∀ j : Fin jobs, j.val < n → mem (bank+jobs*i.val+j.val) = value i j) ∧
    ∀ z, keep z → mem z = μ z
  have hJobs : (jobs : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightHighSeededZetaBankBody oracleLightHighSeededZetaBankTime
  refine Ends.next (jobs*(oracleLightHighSeededZetaRecordTime tick+50)+10)
    (Ends.forScratch [6] Inv jobs (oracleLightHighSeededZetaRecordTime tick+35)
      ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hJobs ?_) ?_
  · intro j loc mem hj hInv
    let c : Fin jobs := ⟨j,hj⟩
    have hPrefix := Nat.mul_le_mul_left 116 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ,Nat.mul_comm 116 jobs] at hPrefix
    have hRowFit : records+116*j+116 ≤ lim.space := by omega
    have hConst : (116 : ℤ) ≤ lim.word := by omega
    have hMul : (116 : ℤ)*j ≤ lim.word := by
      have hN : ((116*j : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hN
    have hRecordNow : Seg mem (records+116*j) (words c) := (hData c).congr (by
      intro i hi
      rw [hLen] at hi
      apply hInv.2
      apply hKeepRecord
      unfold Outside
      omega)
    have hRun := oracleLightHighSeededZetaRecord_meets (d := d+1) hRecordCode
      (by omega) hSpace hRowFit (hLen c) hRecordNow (hColumn c mem hInv.2)
    dsimp only [c] at hRun
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega)
      (by light_time)
    intro ret out ⟨hNew,hPrev,hKept⟩
    refine ⟨?_,fun z hz => (hKept _ hz).trans (hInv.2 _ hz)⟩
    intro i e he'
    by_cases h : e = c
    · simpa only [h] using hNew i
    · have hLt : e.val < j := by
        have hNe : e.val ≠ j := fun heq => h (Fin.ext heq)
        omega
      exact (hPrev i e hLt).trans (hInv.1 i e hLt)
  · intro loc mem hInv
    exact Ends.setTo 0 ⟨rfl,fun i j => hInv.1 i j j.isLt,hInv.2⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have hStep := Nat.mul_le_mul_left jobs
      (show 1+(oracleLightHighSeededZetaRecordTime tick+35)+7 ≤
        oracleLightHighSeededZetaRecordTime tick+50 by omega)
    omega
  · light_time

/-- Compose the zeta workers with the strided copy and record loop.
Each worker preserves the occupied portions of the bank while its
result is still in the contiguous source span. -/
theorem oracleLightHighSeededZetaBank_fromWorkers_meets
    {lim : Limits} {P : Program}
    {d entry pRecord pColumn pZeta pStore tz jobs count records src bank : ℕ} {μ : ℕ → ℤ}
    (words : Fin jobs → List ℤ) (value : Fin count → Fin jobs → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (oracleLightHighSeededZetaBankBody pRecord))
    (hr : P[pRecord]? = some (oracleLightHighSeededZetaRecordBody pColumn))
    (hc : P[pColumn]? = some (oracleLightHighSeededZetaColumnBody pZeta pStore))
    (hs : P[pStore]? = some selectorHighZetaColumnStoreBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRecords : records+jobs*116 ≤ lim.space) (hOffsets : bank+jobs ≤ lim.space)
    (hSrc : src+count ≤ lim.space) (hBank : bank+count*jobs ≤ lim.space)
    (hApart : Apart src count bank (count*jobs))
    (hLen : ∀ j, (words j).length = 116)
    (hData : ∀ j : Fin jobs, Seg μ (records+116*j.val) (words j))
    (hKeepRecord : ∀ z, ¬ Outside records (jobs*116) z → keep z)
    (hKeep : ∀ z, keep z → ∀ (i : Fin count) (j : Fin jobs), z ≠ bank+i.val*jobs+j.val)
    (hWord : ∀ i j, |value i j| ≤ lim.word)
    (hZeta : ∀ (j : Fin jobs) mem, (∀ z, keep z → mem z = μ z) →
      Meets lim P pZeta (d+3) (words j) mem tz (fun _ out =>
        (∀ i : Fin count, out (src+i.val) = value i j) ∧
        (∀ i : Fin count, ∀ e : Fin jobs, e.val < j.val →
          out (bank+jobs*i.val+e.val) = mem (bank+jobs*i.val+e.val)) ∧
        ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [jobs,count,records,src,bank] μ
      (oracleLightHighSeededZetaBankTime jobs (tz+selectorHighZetaColumnStoreTime count+124))
      (fun ret out => ret = 0 ∧ (∀ i j, out (bank+jobs*i.val+j.val) = value i j) ∧
        ∀ z, keep z → out z = μ z) := by
  refine oracleLightHighSeededZetaBank_meets words value keep he hr (by omega)
    hSpace hRecords hOffsets hOne hLen hData hKeepRecord ?_
  intro j mem hMem
  let keepColumn (z : ℕ) :=
    keep z ∨ ∃ (i : Fin count) (e : Fin jobs), e.val < j.val ∧ z = bank+jobs*i.val+e.val
  have hProtected (z : ℕ) (hz : keepColumn z) (i : ℕ) (hi : i < count) :
      z ≠ bank+i*jobs+j.val := by
    rcases hz with hk | ⟨r,e,he,rfl⟩
    · exact hKeep z hk ⟨i,hi⟩ j
    · rw [Nat.mul_comm jobs r.val]
      exact selectorHighZetaColumnStore_distinct e.isLt j.isLt (by omega)
  have hWorker : Meets lim P pZeta (d+3) (words j) mem tz (fun _ out =>
      (∀ i : Fin count, out (src+i.val) = value i j) ∧
      ∀ z, keepColumn z → out z = mem z) := by
    refine (hZeta j mem hMem).mono le_rfl ?_
    rintro _ out ⟨hValues,hPrev,hKept⟩
    refine ⟨hValues,?_⟩
    intro z hz
    rcases hz with hk | ⟨i,e,he,rfl⟩
    · exact hKept z hk
    · exact hPrev i e he
  have hColumn := oracleLightHighSeededZetaColumn_meets (words j) (hLen j)
    (fun i => value i j) keepColumn hc hs hDepth hSpace hOne j.isLt (by omega)
    hSrc hBank (by omega) hApart hProtected (fun i => hWord i j) hWorker
  exact hColumn.mono le_rfl (by
    rintro _ out ⟨_,hValues,hKept⟩
    exact ⟨hValues,fun i e he => hKept _ (Or.inr ⟨i,e,he,rfl⟩),
      fun z hz => hKept z (Or.inl hz)⟩)

/-- The record loader reads only the initialized descriptor and the
five scalar parameters of its caller. -/
theorem oracleLightHighSeededZetaRecord_initialized
    {lim : Limits} {P : Program} {d time pColumn record count src bank jobs col : ℕ}
    {μ : ℕ → ℤ} {words : List ℤ} {out : State} {ready : Set ℤ} {body : Stmt}
    (Inv : (ℕ → ℤ) → Prop)
    (hCode : P[pColumn]? = some body)
    (h : Exec lim P d (oracleLightHighSeededZetaRecordBody pColumn)
      ⟨frame [record,count,src,bank+col,jobs],μ⟩ out time)
    (hLen : words.length = 116) (hRecord : Seg μ record words)
    (hRecordReady : oracleLightDenseSpan ready record 116)
    (hColumn : ∀ {result fuel}, Exec lim P (d+1) body
      ⟨frame (oracleLightHighSeededZetaColumnArgs words count src bank jobs col),μ⟩ result fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (oracleLightHighSeededZetaColumnArgs words count src bank jobs col),μ⟩ result fuel ready final ∧
        Inv result.mem ∧ ∀ i : Fin count, ((bank+jobs*i.val+col : ℕ) : ℤ) ∈ final) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededZetaRecordBody pColumn)
      ⟨frame [record,count,src,bank+col,jobs],μ⟩ out time ready final ∧
      Inv out.mem ∧ ∀ i : Fin count, ((bank+jobs*i.val+col : ℕ) : ℤ) ∈ final := by
  unfold oracleLightHighSeededZetaRecordBody at h ⊢
  cases h with | call hSafe hBody hDepth hRun =>
  rw [hCode,Option.some.injEq] at hBody
  subst hBody
  rw [highZetaColumnRecordArgs_at hLen hRecord] at hRun
  obtain ⟨final,hTrack,hInv,hCells⟩ := hColumn hRun
  refine ⟨final,.call hSafe ?_ hCode hDepth ?_,hInv,hCells⟩
  · intro e he
    rw [highZetaColumnRecordArgs,List.mem_append] at he
    rcases he with he|he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hi' : (i : ℤ) < 116 := by exact_mod_cast List.mem_range.mp hi
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame] using
        hRecordReady i (by positivity) hi'
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> trivial
  · rwa [highZetaColumnRecordArgs_at hLen hRecord]

private def highZetaBankJobArgs : List Expr :=
  [v 2 +' (k 116 *' v 5),v 1,v 3,v 4 +' v 5,v 0]

private def highZetaBankLoop (pRecord : ℕ) : Stmt :=
  .while (v 5 <' v 0) (.call pRecord highZetaBankJobArgs 6 ;; .set 5 (v 5 +' k 1))

private theorem highZetaBankLoop_initialized
    {lim : Limits} {P : Program} {d time pRecord : ℕ} {recordCode body : Stmt}
    {a b initial : State} {known ready : Set ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (hCode : P[pRecord]? = some recordCode)
    (h : Exec lim P d body a b time) (hBody : body = highZetaBankLoop pRecord)
    (hLoc : ∀ i ≠ 5, i ≠ 6 → a.loc i = initial.loc i)
    (hIdx : 0 ≤ a.loc 5) (hInv : Inv a.mem) (hKnown : known ⊆ ready)
    (hJob : ∀ {before out fuel live}, Inv before.mem → known ⊆ live →
      0 ≤ before.loc 5 → before.loc 5 < initial.loc 0 →
      (∀ i ≠ 5, i ≠ 6 → before.loc i = initial.loc i) →
      Exec lim P (d+1) recordCode ⟨frame (highZetaBankJobArgs.map (·.val before)),before.mem⟩ out fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+1) recordCode
        ⟨frame (highZetaBankJobArgs.map (·.val before)),before.mem⟩ out fuel live next ∧
        Inv out.mem ∧
        ∀ r : ℤ, 0 ≤ r → r < initial.loc 1 →
          initial.loc 4+initial.loc 0*r+before.loc 5 ∈ next) :
    ∃ final, OracleNativeInitializedExec lim P d body a b time ready final ∧ Inv b.mem ∧
      ∀ c r : ℤ, a.loc 5 ≤ c → c < initial.loc 0 → 0 ≤ r → r < initial.loc 1 →
        initial.loc 4+initial.loc 0*r+c ∈ final := by
  unfold highZetaBankLoop at hBody
  induction h generalizing ready with
  | whileFalse hSafe hNo =>
    cases hBody
    refine ⟨ready,.whileFalse hSafe hNo (by trivial),hInv,?_⟩
    intro c r hc hlt _ _
    exact False.elim (hNo (by
      simpa only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc.trans_lt hlt))
  | @whileTrue dep before mid _ _ _ _ _ hSafe hYes hStep _ _ ih =>
    cases hBody
    have hLt : before.loc 5 < initial.loc 0 := by
      simpa only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hYes
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hCallSafe hActual hDepth hRun =>
    rw [hCode,Option.some.injEq] at hActual
    subst hActual
    obtain ⟨next,hColumn,hInv',hCol⟩ := hJob hInv hKnown hIdx hLt hLoc hRun
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hOut,hMore⟩ := ih rfl
      (by
        intro i h5 h6
        simpa only [Function.update_of_ne h5,Function.update_of_ne h6] using hLoc i h5 h6)
      (by simp [Expr.val,Op.eval]; omega)
      hInv' (hKnown.trans hColumn.keeps) (@hJob)
    refine ⟨final,.whileTrue hSafe hYes (by trivial)
      (.seq (.call hCallSafe (by simp [highZetaBankJobArgs,OracleNativeExpressionReads]) hCode hDepth hColumn)
        (.set hIncSafe (by trivial))) hTail,hOut,?_⟩
    intro c r hc hEnd hr hr'
    by_cases he : c = before.loc 5
    · subst c
      exact hTail.keeps (hCol r hr hr')
    · exact hMore c r (by simp [Expr.val,Op.eval]; omega) hEnd hr hr'
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- Each job contributes one initialized column; the outer loop
preserves the whole prefix of columns already produced. -/
theorem oracleLightHighSeededZetaBank_initialized
    {lim : Limits} {P : Program} {d time pRecord : ℕ} {recordCode : Stmt}
    {a b : State} {ready : Set ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (hCode : P[pRecord]? = some recordCode)
    (h : Exec lim P d (oracleLightHighSeededZetaBankBody pRecord) a b time) (hInv : Inv a.mem)
    (hJob : ∀ {before out fuel live}, Inv before.mem → ready ⊆ live →
      0 ≤ before.loc 5 → before.loc 5 < a.loc 0 →
      (∀ i ≠ 5, i ≠ 6 → before.loc i = a.loc i) →
      Exec lim P (d+1) recordCode ⟨frame (highZetaBankJobArgs.map (·.val before)),before.mem⟩ out fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+1) recordCode
        ⟨frame (highZetaBankJobArgs.map (·.val before)),before.mem⟩ out fuel live next ∧
        Inv out.mem ∧
        ∀ r : ℤ, 0 ≤ r → r < a.loc 1 → a.loc 4+a.loc 0*r+before.loc 5 ∈ next) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededZetaBankBody pRecord)
      a b time ready final ∧ Inv b.mem ∧
      ∀ c r : ℤ, 0 ≤ c → c < a.loc 0 → 0 ≤ r → r < a.loc 1 →
        a.loc 4+a.loc 0*r+c ∈ final := by
  unfold oracleLightHighSeededZetaBankBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInitSafe =>
  cases hRet with | set hRetSafe =>
  obtain ⟨final,hTrack,hMem,hBank⟩ := highZetaBankLoop_initialized Inv hCode hLoop rfl
    (initial := a) (fun _ h5 _ => Function.update_of_ne h5 _ _) (by simp [Expr.val])
    hInv Set.Subset.rfl (@hJob)
  refine ⟨final,.seq (.seq (.set (x := 5) hInitSafe trivial) hTrack) (.set (x := 0) hRetSafe trivial),
    hMem,?_⟩
  simpa [Expr.val] using hBank

/-- Dispatch every descriptor through the actual loader. This final
ready span is the rank-major bank consumed by the CSR tile reader. -/
theorem oracleLightHighSeededZetaBank_fromRecords_initialized
    {lim : Limits} {P : Program} {d time pRecord pColumn jobs count records src bank : ℕ}
    {columnCode : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (words : Fin jobs → List ℤ) (Inv : (ℕ → ℤ) → Prop)
    (hRecord : P[pRecord]? = some (oracleLightHighSeededZetaRecordBody pColumn))
    (hColumn : P[pColumn]? = some columnCode)
    (h : Exec lim P d (oracleLightHighSeededZetaBankBody pRecord)
      ⟨frame [jobs,count,records,src,bank],μ⟩ out time)
    (hInv : Inv μ) (hLen : ∀ j, (words j).length = 116)
    (hData : ∀ mem, Inv mem → ∀ j : Fin jobs, Seg mem (records+116*j.val) (words j))
    (hRecordsReady : oracleLightDenseSpan ready records (jobs*116 : ℕ))
    (hPublish : ∀ (j : Fin jobs) {mem ret fuel live},
      Inv mem → ready ⊆ live →
      Exec lim P (d+2) columnCode
        ⟨frame (oracleLightHighSeededZetaColumnArgs (words j) count src bank jobs j.val),mem⟩ ret fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+2) columnCode
        ⟨frame (oracleLightHighSeededZetaColumnArgs (words j) count src bank jobs j.val),mem⟩ ret fuel live next ∧
        Inv ret.mem ∧ ∀ i : Fin count, ((bank+jobs*i.val+j.val : ℕ) : ℤ) ∈ next) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededZetaBankBody pRecord)
      ⟨frame [jobs,count,records,src,bank],μ⟩ out time ready final ∧
      Inv out.mem ∧ oracleLightDenseSpan final bank (count*jobs : ℕ) := by
  obtain ⟨final,hTrack,hMem,hCells⟩ := oracleLightHighSeededZetaBank_initialized Inv hRecord h hInv (by
    intro before ret fuel live hNow hIncl hLo hHi hLoc hRun
    have hHi' : before.loc 5 < (jobs : ℤ) := by simpa [frame] using hHi
    let j : Fin jobs := ⟨(before.loc 5).toNat,by omega⟩
    have hJ : (j.val : ℤ) = before.loc 5 := Int.toNat_of_nonneg hLo
    have hArgs : highZetaBankJobArgs.map (·.val before) =
        [((records+116*j.val : ℕ) : ℤ),count,src,((bank+j.val : ℕ) : ℤ),jobs] := by
      simp [highZetaBankJobArgs,Expr.val,Op.eval,frame,Nat.cast_add,Nat.cast_mul,hJ,
        hLoc 0 (by decide) (by decide),hLoc 1 (by decide) (by decide),hLoc 2 (by decide) (by decide),
        hLoc 3 (by decide) (by decide),hLoc 4 (by decide) (by decide)]
    rw [hArgs] at hRun ⊢
    have hSpan : oracleLightDenseSpan live (records+116*j.val : ℕ) 116 := by
      intro i hi hEnd
      have hNext := Nat.mul_le_mul_left 116 (Nat.succ_le_of_lt j.isLt)
      rw [Nat.mul_succ,Nat.mul_comm 116 jobs] at hNext
      have hNextZ : 116*(j.val : ℤ)+116 ≤ (jobs*116 : ℕ) := by exact_mod_cast hNext
      have hCell := hIncl (hRecordsReady (116*(j.val : ℤ)+i) (by positivity) (by omega))
      push_cast
      convert hCell using 1
      ring
    obtain ⟨next,hStep,hPost,hCol⟩ := oracleLightHighSeededZetaRecord_initialized Inv hColumn hRun
      (hLen j) (hData before.mem hNow j) hSpan (hPublish j hNow hIncl)
    refine ⟨next,hStep,hPost,?_⟩
    intro r hr hEnd
    have hEnd' : r < (count : ℤ) := by simpa [frame] using hEnd
    let row : Fin count := ⟨r.toNat,by omega⟩
    have hRow : (row.val : ℤ) = r := Int.toNat_of_nonneg hr
    simpa [frame,Nat.cast_add,Nat.cast_mul,hRow,hJ] using hCol row)
  refine ⟨final,hTrack,hMem,?_⟩
  by_cases hj : jobs = 0
  · intro i hi hEnd
    simp [hj] at hEnd
    omega
  have hJobs : 0 < (jobs : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  rw [Nat.cast_mul]
  apply oracleLightDenseSpan_of_rows hJobs
  intro i hi hEnd c hc hc'
  have hCell := hCells c i hc (by simpa [frame] using hc') hi (by simpa [frame] using hEnd)
  simpa [frame,add_assoc,mul_comm] using hCell

end APSPResearch

end

/-! ### merged from `OracleLightHighBankCSRInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Any coefficient read by CSR falls in the initialized rank-major
bank and outside any work region separated from that bank. -/
theorem oracleLightHighBankCSR_coefficient
    {I G : Type} [Fintype I] [LinearOrder I] {lim : Limits}
    {μ : ℕ → ℤ} {ready : Set ℤ} {zetaBase jobs : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)] :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    ∀ value : Fin count → Fin jobs → ℤ,
    zetaBase+count*jobs+2 ≤ lim.space →
    oracleLightDenseSpan ready zetaBase (count*jobs : ℕ) →
    (∀ (i : Fin count) (j : Fin jobs), μ (zetaBase+jobs*i.val+j.val) = value i j) →
    (∀ i j, |value i j| ≤ lim.word) →
    ∀ (b : {x // AlignedBaseWithinCaps sites cap x}) (j : Fin jobs),
      let addr := zetaBase+jobs*(rank b).val+j.val
      zetaBase+jobs*(rank b).val+jobs+2 ≤ lim.space ∧
      μ addr = value (rank b) j ∧ |value (rank b) j| ≤ lim.word ∧ (addr : ℤ) ∈ ready ∧
      ∀ work len, Apart zetaBase (count*jobs) work len → Outside work len addr := by
  intro count rank value hFit hReady hData hWord b j addr
  have hCap := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (rank b).isLt)
  rw [Nat.mul_succ,Nat.mul_comm jobs count] at hCap
  have hj := j.isLt
  have hOff : jobs*(rank b).val+j.val < count*jobs := by omega
  have hLive := hReady (jobs*(rank b).val+j.val : ℕ) (by positivity) (by exact_mod_cast hOff)
  refine ⟨by omega,hData (rank b) j,hWord (rank b) j,?_,?_⟩
  · simpa [addr,Nat.cast_add,add_assoc] using hLive
  · intro work len hApart
    unfold Apart at hApart
    unfold Outside
    dsimp [addr]
    omega

/-- Each positive row/column tag pair encodes a real coefficient
address. Padded tags never need an initialized coefficient. -/
theorem oracleLightHighBankCSR_taggedRead
    {ready : Set ℤ} {bank ranks jobs rowCount colCount : ℕ}
    (rowRank colRank : ℕ → ℕ)
    (hRows : ∀ i < rowCount, rowRank i < ranks)
    (hCols : ∀ j < colCount, colRank j < jobs)
    (hBank : oracleLightDenseSpan ready bank (ranks*jobs : ℕ))
    (i j : ℕ)
    (hRow : 0 < selectorHighAxisTag rowCount bank jobs rowRank i)
    (hCol : 0 < selectorHighAxisTag colCount 0 1 colRank j) :
    let row := selectorHighAxisTag rowCount bank jobs rowRank i
    let col := selectorHighAxisTag colCount 0 1 colRank j
    row+col-2 = bank+jobs*rowRank i+colRank j ∧ ((row+col-2 : ℕ) : ℤ) ∈ ready := by
  intro row col
  have hi : i < rowCount := by
    by_contra hn
    simp [selectorHighAxisTag,hn] at hRow
  have hj : j < colCount := by
    by_contra hn
    simp [selectorHighAxisTag,hn] at hCol
  have hAddr : row+col-2 = bank+jobs*rowRank i+colRank j := by
    simp [row,col,selectorHighAxisTag,hi,hj]
    omega
  refine ⟨hAddr,?_⟩
  rw [hAddr]
  have hNext := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (hRows i hi))
  rw [Nat.mul_succ,Nat.mul_comm jobs ranks] at hNext
  have hOff : jobs*rowRank i+colRank j < ranks*jobs := by have := hCols j hj; omega
  simpa [Nat.cast_add,add_assoc] using
    hBank (jobs*rowRank i+colRank j : ℕ) (by positivity) (by exact_mod_cast hOff)

/-- The two tags fit even when either axis is padded. The two-word
bank margin accommodates the positive tag encodings. -/
theorem oracleLightHighBankCSR_tagBounds
    {lim : Limits} {bank ranks jobs rowCount colCount : ℕ}
    (rowRank colRank : ℕ → ℕ)
    (hFit : bank+ranks*jobs+2 ≤ lim.space) (hJobs : jobs ≤ lim.space)
    (hRows : ∀ i < rowCount, rowRank i < ranks)
    (hCols : ∀ j < colCount, colRank j < jobs)
    (i j : ℕ) :
    selectorHighAxisTag rowCount bank jobs rowRank i+
      selectorHighAxisTag colCount 0 1 colRank j ≤ lim.space := by
  unfold selectorHighAxisTag
  split
  · rename_i hi
    have hNext := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (hRows i hi))
    rw [Nat.mul_succ,Nat.mul_comm jobs ranks] at hNext
    split
    · rename_i hj
      have := hCols j hj
      omega
    · omega
  · split
    · rename_i hj
      have := hCols j hj
      omega
    · omega

private def highAxisTagsStep : Stmt :=
  .ite (v 6 <' v 1)
    (.store (v 3 +' v 6) (v 4 +' v 5 *' M (v 2 +' v 6) +' k 1))
    (.store (v 3 +' v 6) (k 0))

/-- The padded axis reads only the occupied ID prefix and initializes
every affine tag, including the zero padding. -/
theorem oracleLightSelectorHighAxisTags_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighAxisTagsBody a b time)
    (hSource : oracleLightDenseSpan ready (a.loc 2) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighAxisTagsBody a b time ready final ∧
      oracleLightDenseSpan final (a.loc 3) (a.loc 0) := by
  change Exec lim P d (.for 6 (v 0) highAxisTagsStep ;; .set 0 (k 0)) a b time at h
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let Inv (s : State) := ∀ i ≠ 6, s.loc i = a.loc i
  have hWork : ∀ {before after fuel live}, Inv before → ready ⊆ live →
      0 ≤ before.loc 6 → before.loc 6 < a.loc 0 → before.loc 0 = a.loc 0 →
      oracleLightDenseSpan live (a.loc 3) (1*before.loc 6) →
      Exec lim P d highAxisTagsStep before after fuel →
      ∃ next, OracleNativeInitializedExec lim P d highAxisTagsStep before after fuel live next ∧
        oracleLightDenseSpan next (a.loc 3+1*before.loc 6) 1 ∧ after.loc 6 = before.loc 6 ∧
        (Function.update after.loc 6 (before.loc 6+1)) 0 = a.loc 0 ∧
        Inv {after with loc := Function.update after.loc 6 (before.loc 6+1)} := by
    intro before after fuel live hLoc hIncl hLo _ _ _ hStep
    have hAddr : (v 3 +' v 6).val before = a.loc 3+before.loc 6 := by
      simp [Expr.val,Op.eval,hLoc 3 (by decide)]
    have hInside {j : ℤ} (hj : 0 ≤ j) (hj' : j < 1) : j = 0 := by omega
    have hAfter (s : State) (hS : s.loc = before.loc) :
        (Function.update s.loc 6 (before.loc 6+1)) 0 = a.loc 0 ∧
        Inv {s with loc := Function.update s.loc 6 (before.loc 6+1)} := by
      refine ⟨?_,?_⟩
      · simpa only [hS,Function.update_of_ne (show 0 ≠ 6 by decide)] using hLoc 0 (by decide)
      · intro i hi
        simpa only [hS,Function.update_of_ne hi] using hLoc i hi
    unfold highAxisTagsStep at hStep ⊢
    cases hStep with
    | iteTrue hSafe hYes hStore =>
      cases hStore with | store hAddrSafe hValSafe hMem =>
      have hLt : before.loc 6 < a.loc 1 := by
        simpa [Cond.Holds,Expr.val,hLoc 1 (by decide)] using hYes
      have hRead := hIncl (hSource (before.loc 6) hLo hLt)
      have hExpr : OracleNativeExpressionReads before live (v 4 +' v 5 *' M (v 2 +' v 6) +' k 1) := by
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc 2 (by decide),hRead]
      refine ⟨_,.iteTrue hSafe hYes (by trivial) (.store hAddrSafe hValSafe hMem (by trivial) hExpr),
        ?_,rfl,(hAfter _ rfl).1,(hAfter _ rfl).2⟩
      intro j hj hj'
      have := hInside hj hj'
      subst j
      simpa only [hAddr,one_mul,add_zero] using
        (Set.mem_insert ((v 3 +' v 6).val before) live)
    | iteFalse hSafe hNo hStore =>
      cases hStore with | store hAddrSafe hValSafe hMem =>
      refine ⟨_,.iteFalse hSafe hNo (by trivial) (.store hAddrSafe hValSafe hMem (by trivial) trivial),
        ?_,rfl,(hAfter _ rfl).1,(hAfter _ rfl).2⟩
      intro j hj hj'
      have := hInside hj hj'
      subst j
      simpa only [hAddr,one_mul,add_zero] using
        (Set.mem_insert ((v 3 +' v 6).val before) live)
  obtain ⟨final,hTrace,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized Inv hLoop rfl
    (base := a.loc 3) (width := 1) (count := a.loc 0)
    (by decide) (fun _ hi => Function.update_of_ne hi _ _) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega) hWork
  exact ⟨final,.seq (.seq (.set (x := 6) hZero trivial) hTrace)
    (.set (x := 0) hRet trivial),by simpa only [one_mul] using hSpan⟩

/-- Read the actual CSR interval endpoints, then give the affine-tag
worker the corresponding initialized ID slice. -/
theorem oracleLightSelectorHighCSRAxis_initialized
    {lim : Limits} {P : Program} {d time pTag capacity group ptr ids dst base stride lo hi : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (h : Exec lim P d (selectorHighCSRAxisBody pTag)
      ⟨frame [capacity,group,ptr,ids,dst,base,stride],μ⟩ out time)
    (hLo : μ (ptr+group) = (lo : ℤ)) (hHi : μ (ptr+group+1) = (hi : ℤ)) (hOrder : lo ≤ hi)
    (hPointer : oracleLightDenseSpan ready (ptr+group : ℕ) 2)
    (hIDs : oracleLightDenseSpan ready (ids+lo : ℕ) (hi-lo : ℕ)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighCSRAxisBody pTag)
      ⟨frame [capacity,group,ptr,ids,dst,base,stride],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst capacity := by
  unfold selectorHighCSRAxisBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hTail with | seq hSecond hCall =>
  cases hFirst with | set hFirstSafe =>
  cases hSecond with | set hSecondSafe =>
  cases hCall with | @call _ _ result _ _ _ _ fuel hCallSafe hCode hDepth hRun =>
  rw [hTag,Option.some.injEq] at hCode
  subst hCode
  have hPtr : ((ptr : ℤ)+group).toNat = ptr+group := by omega
  have hPtr1 : ((ptr : ℤ)+group+1).toNat = ptr+group+1 := by omega
  have hCount : ((hi-lo : ℕ) : ℤ) = (hi : ℤ)-lo := Nat.cast_sub hOrder
  have hRun' : Exec lim P (d+1) selectorHighAxisTagsBody
      ⟨frame [capacity,((hi-lo : ℕ) : ℤ),((ids+lo : ℕ) : ℤ),dst,base,stride],μ⟩ result fuel := by
    simpa [frame,Expr.val,Op.eval,hPtr,hPtr1,hLo,hHi,Nat.cast_add,hCount] using hRun
  obtain ⟨final,hTrace,hSpan⟩ := oracleLightSelectorHighAxisTags_initialized
    (ready := ready) hRun' (by simpa [frame] using hIDs)
  have hReady0 := hPointer 0 (by decide) (by decide)
  have hReady1 := hPointer 1 (by decide) (by decide)
  refine ⟨final,.seq (.set hFirstSafe ?_) (.seq (.set hSecondSafe ?_)
    (.call hCallSafe ?_ hTag hDepth ?_)),?_⟩
  · simpa [OracleNativeExpressionReads,frame,Expr.val,Op.eval,Nat.cast_add] using hReady0
  · simpa [OracleNativeExpressionReads,frame,Expr.val,Op.eval,Nat.cast_add] using hReady1
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,hPtr,hPtr1,hLo,hHi,Nat.cast_add,hCount] using hTrace
  · simpa [frame] using hSpan

set_option maxHeartbeats 900000 in
/-- The actual CSR input entry authenticates both padded tag tables
before invoking the compact gather. The gather can read the produced
tag cells and the original rank-major coefficients. -/
theorem oracleLightHighCSRInputs_initialized
    {lim : Limits} {P : Program} {d time pAxis pTag pCompact rows cols rowGroup rowPtr rowIDs
      rowTags bank jobs colGroup colPtr colIDs colTags rowTmp colTmp table dst
      rlo rhi clo chi rowFuel colFuel bankSize : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {compact : Stmt}
    (rowRank colRank : ℕ → ℕ)
    (hAxis : P[pAxis]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hCompact : P[pCompact]? = some compact)
    (hRLo : μ (rowPtr+rowGroup) = (rlo : ℤ)) (hRHi : μ (rowPtr+rowGroup+1) = (rhi : ℤ))
    (hCLo : μ (colPtr+colGroup) = (clo : ℤ)) (hCHi : μ (colPtr+colGroup+1) = (chi : ℤ))
    (hROrd : rlo ≤ rhi) (hCOrd : clo ≤ chi)
    (hRowPointer : oracleLightDenseSpan ready (rowPtr+rowGroup : ℕ) 2)
    (hColPointer : oracleLightDenseSpan ready (colPtr+colGroup : ℕ) 2)
    (hRowIDs : oracleLightDenseSpan ready (rowIDs+rlo : ℕ) (rhi-rlo : ℕ))
    (hColIDs : oracleLightDenseSpan ready (colIDs+clo : ℕ) (chi-clo : ℕ))
    (hPointerSep : Apart rowTags rows (colPtr+colGroup) 2)
    (hTagSep : Apart rowTags rows colTags cols)
    (hRowBank : Apart bank bankSize rowTags rows) (hColBank : Apart bank bankSize colTags cols)
    (hBankReady : oracleLightDenseSpan ready bank bankSize)
    (hRowSpec : Meets lim P pAxis (d+1) [rows,rowGroup,rowPtr,rowIDs,rowTags,bank,jobs] μ rowFuel
      (fun _ mem => (∀ i < rows, mem (rowTags+i) = (selectorHighAxisTag (rhi-rlo) bank jobs rowRank i : ℤ)) ∧
        SameOutside μ mem rowTags rows))
    (hColSpec : ∀ mem, SameOutside μ mem rowTags rows →
      Meets lim P pAxis (d+1) [cols,colGroup,colPtr,colIDs,colTags,0,1] mem colFuel
        (fun _ out => (∀ i < cols, out (colTags+i) = (selectorHighAxisTag (chi-clo) 0 1 colRank i : ℤ)) ∧
          SameOutside mem out colTags cols)) :
    let args : List ℤ :=
      [rows,cols,rowGroup,rowPtr,rowIDs,rowTags,bank,jobs,colGroup,colPtr,colIDs,colTags,rowTmp,colTmp,table,dst]
    Exec lim P d (selectorHighCSRInputsBody pAxis pCompact) ⟨frame args,μ⟩ out time →
    (∀ {before after fuel live}, ready ⊆ live →
      oracleLightDenseSpan live rowTags rows → oracleLightDenseSpan live colTags cols →
      (∀ i < rows, before (rowTags+i) = (selectorHighAxisTag (rhi-rlo) bank jobs rowRank i : ℤ)) →
      (∀ i < cols, before (colTags+i) = (selectorHighAxisTag (chi-clo) 0 1 colRank i : ℤ)) →
      oracleLightDenseSpan live bank bankSize →
      (∀ i < bankSize, before (bank+i) = μ (bank+i)) →
      SameOutside2 μ before rowTags rows colTags cols →
      Exec lim P (d+1) compact ⟨frame [rows,cols,rowTags,colTags,rowTmp,colTmp,table,dst],before⟩ after fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) compact
        ⟨frame [rows,cols,rowTags,colTags,rowTmp,colTmp,table,dst],before⟩ after fuel live final ∧
        oracleLightDenseSpan final dst (rows*cols : ℕ)) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighCSRInputsBody pAxis pCompact)
      ⟨frame args,μ⟩ out time ready final ∧ oracleLightDenseSpan final dst (rows*cols : ℕ) := by
  intro args h hGather
  unfold selectorHighCSRInputsBody at h ⊢
  cases h with | seq hRow hTail =>
  cases hTail with | seq hCol hPack =>
  have hRowPost := oracleLightNativeCall_post (by simpa [args,frame,Expr.val] using hRowSpec) hRow
  cases hRow with | @call _ _ mid _ _ _ _ tRow hRSafe hRCode hRDepth hRExec =>
  rw [hAxis,Option.some.injEq] at hRCode
  subst hRCode
  have hColPost := oracleLightNativeCall_post (by
    simpa [args,frame,Expr.val] using hColSpec mid.mem hRowPost.2) hCol
  have hRowExec : Exec lim P (d+1) (selectorHighCSRAxisBody pTag)
      ⟨frame [rows,rowGroup,rowPtr,rowIDs,rowTags,bank,jobs],μ⟩ mid tRow := by
    simpa [args,frame,Expr.val] using hRExec
  obtain ⟨rowLive,hRowTrack,hRowTags⟩ := oracleLightSelectorHighCSRAxis_initialized hTag
    hRowExec hRLo hRHi hROrd hRowPointer hRowIDs
  have hCLo' : mid.mem (colPtr+colGroup) = (clo : ℤ) :=
    (hRowPost.2 _ (by unfold Apart Outside at *; omega)).trans hCLo
  have hCHi' : mid.mem (colPtr+colGroup+1) = (chi : ℤ) :=
    (hRowPost.2 _ (by unfold Apart Outside at *; omega)).trans hCHi
  cases hCol with | @call _ _ second _ _ _ _ tCol hCSafe hCCode hCDepth hCExec =>
  rw [hAxis,Option.some.injEq] at hCCode
  subst hCCode
  have hColExec : Exec lim P (d+1) (selectorHighCSRAxisBody pTag)
      ⟨frame [cols,colGroup,colPtr,colIDs,colTags,0,1],mid.mem⟩ second tCol := by
    simpa [args,frame,Expr.val] using hCExec
  obtain ⟨colLive,hColTrack,hColTags⟩ := oracleLightSelectorHighCSRAxis_initialized hTag
    hColExec hCLo' hCHi' hCOrd
    (fun i hi hi' => hRowTrack.keeps (hColPointer i hi hi'))
    (fun i hi hi' => hRowTrack.keeps (hColIDs i hi hi'))
  cases hPack with | @call _ _ written _ _ _ _ tWrite hPSafe hPCode hPDepth hPExec =>
  rw [hCompact,Option.some.injEq] at hPCode
  subst hPCode
  have hPackExec : Exec lim P (d+1) compact
      ⟨frame [rows,cols,rowTags,colTags,rowTmp,colTmp,table,dst],second.mem⟩ written tWrite := by
    simpa [args,frame,Expr.val] using hPExec
  obtain ⟨final,hPackTrack,hOut⟩ := hGather (hRowTrack.keeps.trans hColTrack.keeps)
    (fun i hi hi' => hColTrack.keeps (hRowTags i hi hi')) hColTags
    (fun i hi => (hColPost.2 _ (by unfold Apart Outside at *; omega)).trans (hRowPost.1 i hi))
    hColPost.1 (fun i hi hi' => hColTrack.keeps (hRowTrack.keeps (hBankReady i hi hi')))
    (fun i hi => (hColPost.2 _ (by unfold Apart Outside at *; omega)).trans
      (hRowPost.2 _ (by unfold Apart Outside at *; omega)))
    (fun z hz => (hColPost.2 z hz.2).trans (hRowPost.2 z hz.1)) hPackExec
  refine ⟨final,.seq (.call (r' := rowLive) hRSafe ?_ hAxis hRDepth ?_)
    (.seq (.call (r := rowLive) (r' := colLive) hCSafe ?_ hAxis hCDepth ?_)
      (.call (r := colLive) hPSafe ?_ hCompact hPDepth ?_)),hOut⟩
  · simp [OracleNativeExpressionReads]
  · simpa [args,frame,Expr.val] using hRowTrack
  · simp [OracleNativeExpressionReads]
  · simpa [args,frame,Expr.val] using hColTrack
  · simp [OracleNativeExpressionReads]
  · simpa [args,frame,Expr.val] using hPackTrack

end APSPResearch

end

/-! ### merged from `OracleLightHighTileTagExpansionInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The first pass repeats the supplied scalar. The second pass loads
exactly the corresponding compact column tag for each output cell. -/
theorem oracleLightHighExpandTileTagRow_initialized
    {lim : Limits} {P : Program} {d t : ℕ}
    {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorExpandTileTagRowBody a b t)
    (hCol : oracleLightDenseSpan ready (a.loc 5) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorExpandTileTagRowBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 1) (a.loc 0) ∧
      oracleLightDenseSpan final (a.loc 2) (a.loc 0) := by
  unfold selectorExpandTileTagRowBody at h ⊢
  cases h with | @seq _ _ mid _ _ _ _ _ hRow hRest =>
  cases hRest with | seq hColRun hRet =>
  cases hRet with | set hRetSafe =>
  obtain ⟨live,hRowTrack,hRows⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hRow (ready := ready) (by
      intro pre ran hRegs _ _ _
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      simp only [Set.singleton_subset_iff,Expr.val,Op.eval,hRegs 1 (by decide)]
      exact Set.mem_insert _ _)
  have hReg (j : ℕ) (hj : j ≠ 4) : mid.loc j = a.loc j :=
    hRow.loc_eq_of_notMem_assigns (by simpa [pass,Stmt.for,Stmt.assigns] using hj)
  obtain ⟨final,hColTrack,hCols⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 2+i} : Set ℤ)) hColRun (ready := live) (by
      intro pre ran hRegs hLive hi hI
      have hRead := hLive (hRowTrack.keeps (hCol _ hi (by
        simpa only [hReg 0 (by decide)] using hI)))
      refine ⟨⟨trivial,trivial⟩,?_,?_⟩
      · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hRegs 5 (by decide),hReg 5 (by decide)]
          using hRead
      · simp only [Set.singleton_subset_iff,Expr.val,Op.eval,hRegs 2 (by decide),hReg 2 (by decide)]
        exact Set.mem_insert _ _)
  exact ⟨final,.seq hRowTrack (.seq hColTrack (.set hRetSafe trivial)),
    fun i hi hI => hColTrack.keeps (hRows i hi hI (Set.mem_singleton _)),
    fun i hi hI => hCols i hi (by simpa [hReg 0 (by decide)] using hI) (Set.mem_singleton _)⟩


private def expandTileTagArgs : List Expr :=
  [v 1,v 4 +' v 6 *' v 1,v 5 +' v 6 *' v 1,M (v 2 +' v 6),k 0,v 3]

private def expandTileTagLoop (p : ℕ) : Stmt :=
  .while (v 6 <' v 0) (.call p expandTileTagArgs 7 ;; .set 6 (v 6 +' k 1))

private theorem oracleLightHighExpandTileTagsLoop_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {code : Stmt}
    {root a b : State} {ready live : Set ℤ}
    (he : P[pRow]? = some selectorExpandTileTagRowBody)
    (h : Exec lim P d code a b t) (hCode : code = expandTileTagLoop pRow)
    (hReg : ∀ j ≠ 6, j ≠ 7 → a.loc j = root.loc j)
    (hStart : 0 ≤ a.loc 6) (hReady : ready ⊆ live)
    (hRow : oracleLightDenseSpan ready (root.loc 2) (root.loc 0))
    (hCol : oracleLightDenseSpan ready (root.loc 3) (root.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d code a b t live final ∧
      ∀ i : ℤ, a.loc 6 ≤ i → i < root.loc 0 →
        oracleLightDenseSpan final (root.loc 4+i*root.loc 1) (root.loc 1) ∧
        oracleLightDenseSpan final (root.loc 5+i*root.loc 1) (root.loc 1) := by
  induction h generalizing live with
  | @whileFalse _ a _ _ hs hc =>
    cases hCode
    refine ⟨live,.whileFalse hs hc ⟨trivial,trivial⟩,?_⟩
    intro i hi hI
    exfalso
    apply hc
    change a.loc 6 < a.loc 0
    rw [hReg 0 (by decide) (by decide)]
    omega
  | @whileTrue _ a _ _ _ _ _ _ hs hc hStep _ _ ih =>
    cases hCode
    have hBound : a.loc 6 < root.loc 0 := by
      change a.loc 6 < a.loc 0 at hc
      simpa [hReg 0 (by decide) (by decide)] using hc
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hs' hLookup hDepth hRun =>
    rw [he,Option.some.injEq] at hLookup
    cases hLookup
    have hRowRead := hReady (hRow _ hStart hBound)
    have hReads : ∀ e ∈ expandTileTagArgs, OracleNativeExpressionReads a live e := by
      simp [expandTileTagArgs,OracleNativeExpressionReads,Expr.val,Op.eval,
        hReg 2 (by decide) (by decide),hRowRead]
    have hCol' : oracleLightDenseSpan live (root.loc 3) (root.loc 1) :=
      fun j hj hJ => hReady (hCol j hj hJ)
    obtain ⟨next,hRun',hLeft,hRight⟩ := oracleLightHighExpandTileTagRow_initialized hRun (by
      simpa [expandTileTagArgs,frame,Expr.val,hReg 1 (by decide) (by decide),
        hReg 3 (by decide) (by decide)] using hCol')
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hLater⟩ := ih rfl (by
      intro j h6 h7
      simpa only [Function.update_of_ne h6,Function.update_of_ne h7] using hReg j h6 h7)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (hReady.trans hRun'.keeps)
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.call hs' hReads he hDepth hRun') (.set hIncSafe ⟨trivial,trivial⟩)) hTail,?_⟩
    intro i hi hI
    by_cases hEq : i = a.loc 6
    · subst i
      constructor
      · intro j hj hJ
        apply hTail.keeps
        have hLive := hLeft j hj (by
          simpa [expandTileTagArgs,Expr.val,frame,hReg 1 (by decide) (by decide)] using hJ)
        simpa [expandTileTagArgs,Expr.val,Op.eval,frame,hReg 4 (by decide) (by decide),
          hReg 1 (by decide) (by decide)] using hLive
      · intro j hj hJ
        apply hTail.keeps
        have hLive := hRight j hj (by
          simpa [expandTileTagArgs,Expr.val,frame,hReg 1 (by decide) (by decide)] using hJ)
        simpa [expandTileTagArgs,Expr.val,Op.eval,frame,hReg 5 (by decide) (by decide),
          hReg 1 (by decide) (by decide)] using hLive
    · exact hLater i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hI
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The exact native tag expansion initializes both row-major arrays.
Only the compact row and column spans need to be ready on entry. -/
theorem oracleLightHighExpandTileTags_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ}
    {a b : State} {ready : Set ℤ}
    (he : P[pRow]? = some selectorExpandTileTagRowBody)
    (h : Exec lim P d (selectorExpandTileTagsBody pRow) a b t)
    (hCols : 0 ≤ a.loc 1)
    (hRow : oracleLightDenseSpan ready (a.loc 2) (a.loc 0))
    (hCol : oracleLightDenseSpan ready (a.loc 3) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorExpandTileTagsBody pRow) a b t ready final ∧
      oracleLightDenseSpan final (a.loc 4) (a.loc 0*a.loc 1) ∧
      oracleLightDenseSpan final (a.loc 5) (a.loc 0*a.loc 1) := by
  unfold selectorExpandTileTagsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZeroSafe =>
  cases hRet with | set hRetSafe =>
  obtain ⟨final,hTrack,hEach⟩ := oracleLightHighExpandTileTagsLoop_initialized he hLoop rfl
    (root := a) (by intro j h6 _; exact Function.update_of_ne h6 ..)
    (by simp [Expr.val]) Set.Subset.rfl hRow hCol
  have hEach' (i : ℤ) (hi : 0 ≤ i) (hI : i < a.loc 0) :=
    hEach i (by simpa [Expr.val] using hi) hI
  refine ⟨final,.seq (.seq (.set hZeroSafe trivial) hTrack) (.set hRetSafe trivial),?_,?_⟩
  · rcases hCols.lt_or_eq with hPos | hZero
    · exact oracleLightDenseSpan_of_rows hPos (fun i hi hI => (hEach' i hi hI).1)
    · rw [← hZero,mul_zero]
      intro i hi hI
      omega
  · rcases hCols.lt_or_eq with hPos | hZero
    · exact oracleLightDenseSpan_of_rows hPos (fun i hi hI => (hEach' i hi hI).2)
    · rw [← hZero,mul_zero]
      intro i hi hI
      omega

end APSPResearch

end

/-! ### merged from `OracleLightHighCompactGatherInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def highTileOperandMapStore : Stmt :=
  .ite (v 5 =' k 0) (.store (v 3 +' v 4) (k 0))
    (.ite (v 6 =' k 0) (.store (v 3 +' v 4) (k 0))
      (.store (v 3 +' v 4) (v 5 +' (v 6 -' k 1))))

private def highTileOperandMapStep : Stmt :=
  .set 5 (M (v 1 +' v 4)) ;;
  .set 6 (M (v 2 +' v 4)) ;;
  highTileOperandMapStore

private theorem highTileOperandMapStore_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highTileOperandMapStore a b t) :
    OracleNativeInitializedExec lim P d highTileOperandMapStore a b t ready
      (insert ((v 3 +' v 4).val a) ready) ∧ b.loc = a.loc := by
  unfold highTileOperandMapStore at h ⊢
  cases h with
  | iteTrue hSafe hYes hStore =>
    cases hStore with | store hAddr hVal hMem =>
    exact ⟨.iteTrue hSafe hYes (by trivial) (.store hAddr hVal hMem (by trivial) (by trivial)),rfl⟩
  | iteFalse hSafe hNo hTail =>
    cases hTail with
    | iteTrue hSafe' hYes hStore =>
      cases hStore with | store hAddr hVal hMem =>
      exact ⟨.iteFalse hSafe hNo (by trivial)
        (.iteTrue hSafe' hYes (by trivial) (.store hAddr hVal hMem (by trivial) (by trivial))),rfl⟩
    | iteFalse hSafe' hNo' hStore =>
      cases hStore with | store hAddr hVal hMem =>
      exact ⟨.iteFalse hSafe hNo (by trivial)
        (.iteFalse hSafe' hNo' (by trivial) (.store hAddr hVal hMem (by trivial) (by trivial))),rfl⟩

/-- Both expanded tag arrays are read before computing each source
pointer. Every pointer cell, including padded cells, is initialized. -/
theorem oracleLightSelectorTileOperandMap_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorTileOperandMapBody a b time)
    (hRow : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCol : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorTileOperandMapBody a b time ready final ∧
      oracleLightDenseSpan final (a.loc 3) (a.loc 0) := by
  change Exec lim P d (.for 4 (v 0) highTileOperandMapStep ;; .set 0 (k 0)) a b time at h
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let Inv (s : State) := ∀ i ≠ 4, i ≠ 5 → i ≠ 6 → s.loc i = a.loc i
  have hWork : ∀ {before after fuel live}, Inv before → ready ⊆ live →
      0 ≤ before.loc 4 → before.loc 4 < a.loc 0 → before.loc 0 = a.loc 0 →
      oracleLightDenseSpan live (a.loc 3) (1*before.loc 4) →
      Exec lim P d highTileOperandMapStep before after fuel →
      ∃ next, OracleNativeInitializedExec lim P d highTileOperandMapStep before after fuel live next ∧
        oracleLightDenseSpan next (a.loc 3+1*before.loc 4) 1 ∧ after.loc 4 = before.loc 4 ∧
        (Function.update after.loc 4 (before.loc 4+1)) 0 = a.loc 0 ∧
        Inv {after with loc := Function.update after.loc 4 (before.loc 4+1)} := by
    intro before after fuel live hLoc hIncl hLo hHi _ _ hStep
    unfold highTileOperandMapStep at hStep ⊢
    cases hStep with | seq hGetRow hRest =>
    cases hRest with | seq hGetCol hStore =>
    cases hGetRow with | set hRowSafe =>
    cases hGetCol with | set hColSafe =>
    obtain ⟨hStoreTrack,hStoreLoc⟩ := highTileOperandMapStore_initialized (ready := live) hStore
    have hLoc' (i : ℕ) (h5 : i ≠ 5) (h6 : i ≠ 6) : after.loc i = before.loc i := by
      rw [hStoreLoc]
      change Function.update (Function.update before.loc 5 _) 6 _ i = before.loc i
      rw [Function.update_of_ne h6,Function.update_of_ne h5]
    have hRowLoc := hLoc 1 (by decide) (by decide) (by decide)
    have hColLoc := hLoc 2 (by decide) (by decide) (by decide)
    have hDstLoc := hLoc 3 (by decide) (by decide) (by decide)
    refine ⟨_,.seq (.set hRowSafe ?_) (.seq (.set hColSafe ?_) hStoreTrack),
      ?_,hLoc' 4 (by decide) (by decide),?_,?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hRowLoc] using
        hIncl (hRow (before.loc 4) hLo hHi)
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hColLoc] using
        hIncl (hCol (before.loc 4) hLo hHi)
    · intro j hj hj'
      have hZero : j = 0 := by omega
      subst j
      simp [Expr.val,Op.eval,hDstLoc]
    · simpa [Function.update_of_ne,hLoc' 0 (by decide) (by decide)] using
        hLoc 0 (by decide) (by decide) (by decide)
    · intro i hi h5 h6
      simpa [Function.update_of_ne hi,hLoc' i h5 h6] using hLoc i hi h5 h6
  obtain ⟨final,hTrace,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized Inv hLoop rfl
    (base := a.loc 3) (width := 1) (count := a.loc 0)
    (by decide) (fun _ hi _ _ => Function.update_of_ne hi _ _) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega) hWork
  exact ⟨final,.seq (.seq (.set (x := 4) hZero trivial) hTrace)
    (.set (x := 0) hRet trivial),by simpa only [one_mul] using hSpan⟩

/-- Follow map construction and the actual gather. The semantic map
specification authenticates the pointer used by the native packer. -/
theorem oracleLightSelectorMaterializeTileOperand_initialized
    {lim : Limits} {P : Program} {d time pMap pPack count row col table dst mapFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (source : ℕ → ℕ)
    (hMap : P[pMap]? = some selectorTileOperandMapBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hSep : Apart dst count table count)
    (hRow : oracleLightDenseSpan ready row count) (hCol : oracleLightDenseSpan ready col count)
    (hRead : ∀ i < count, 0 < source i → ((source i : ℤ)-1) ∈ ready)
    (hSpec : Meets lim P pMap (d+1) [count,row,col,table] μ mapFuel
      (fun _ mem => ∀ j < count, mem (table+j) = (source j : ℤ)))
    (h : Exec lim P d (selectorMaterializeTileOperandBody pMap pPack)
      ⟨frame [count,row,col,table,dst],μ⟩ out time) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorMaterializeTileOperandBody pMap pPack)
      ⟨frame [count,row,col,table,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count := by
  unfold selectorMaterializeTileOperandBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hData := oracleLightNativeCall_post (by simpa [Expr.val,frame] using hSpec) hFirst
  cases hFirst with | @call _ _ mid _ _ _ _ tMap hMapSafe hCode hMapDepth hRun =>
  rw [hMap,Option.some.injEq] at hCode
  subst hCode
  have hMapRun : Exec lim P (d+1) selectorTileOperandMapBody
      ⟨frame [count,row,col,table],μ⟩ mid tMap := by
    simpa [Expr.val,frame] using hRun
  obtain ⟨live,hMapTrack,hMapReady⟩ := oracleLightSelectorTileOperandMap_initialized
    hMapRun (by simpa [frame] using hRow) (by simpa [frame] using hCol)
  cases hSecond with | @call _ _ written _ _ _ _ tPack hPackSafe hCode' hPackDepth hRun' =>
  rw [hPack,Option.some.injEq] at hCode'
  subst hCode'
  have hPackRun : Exec lim P (d+1) selectorPackTileOperandBody
      ⟨frame [count,table,dst],mid.mem⟩ written tPack := by
    simpa [Expr.val,frame] using hRun'
  have hSep' : (table : ℤ)+count ≤ dst ∨ (dst : ℤ)+count ≤ table := by
    unfold Apart at hSep
    exact_mod_cast hSep.symm
  obtain ⟨final,hTrace,hOut⟩ := oracleLightSelectorPackTileOperand_initialized
    (fun i => source i.toNat) hPackRun (by simp [frame]) (by simp [frame])
    (by simpa [frame] using hSep') (by simpa [frame,OracleWalshInitializedRange,oracleLightDenseSpan] using hMapReady) (by
      intro i hi0 hi
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      have hj : j < count := by
        have hBound : (j : ℤ) < count := by simpa [frame] using hi
        exact_mod_cast hBound
      change mid.mem ((table : ℤ)+(j : ℤ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
      simpa only [Int.toNat_natCast] using hData j hj) (by
      intro i hi0 hi hp
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      have hj : j < count := by
        have hBound : (j : ℤ) < count := by simpa [frame] using hi
        exact_mod_cast hBound
      exact hMapTrack.keeps (hRead j hj (by exact_mod_cast hp)))
  refine ⟨final,.seq (.call (r' := live) hMapSafe ?_ hMap hMapDepth ?_)
    (.call (r := live) hPackSafe ?_ hPack hPackDepth ?_),?_⟩
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame] using hMapTrack
  · simp [OracleNativeExpressionReads]
  · simpa [Expr.val,frame] using hTrace
  · simpa [frame,OracleWalshInitializedRange,oracleLightDenseSpan] using hOut

set_option maxHeartbeats 900000 in
/-- The actual compact gather expands the axes, maps live bank
addresses, and initializes the padded rectangular operand. -/
theorem oracleLightSelectorPackCompactTile_initialized
    {lim : Limits} {P : Program} {d time pExpand pRow pMaterialize pMap pPack rows cols
      rowSrc colSrc rowDst colDst table dst tExpand : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (rowTag colTag : ℕ → ℕ)
    (hExpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hRowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hMaterialize : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hMap : P[pMap]? = some selectorTileOperandMapBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRowFit : rowDst+rows*cols ≤ lim.space) (hColFit : colDst+rows*cols ≤ lim.space)
    (hTable : table+rows*cols ≤ lim.space)
    (hSepR : Apart table (rows*cols) rowDst (rows*cols))
    (hSepC : Apart table (rows*cols) colDst (rows*cols))
    (hSep : Apart dst (rows*cols) table (rows*cols))
    (hCap : ∀ i < rows, ∀ j < cols, rowTag i+colTag j ≤ lim.space)
    (hRead : ∀ i < rows, ∀ j < cols, 0 < rowTag i → 0 < colTag j →
      ((rowTag i+colTag j-2 : ℕ) : ℤ) ∈ ready)
    (hExpandSpec : Meets lim P pExpand (d+1) [rows,cols,rowSrc,colSrc,rowDst,colDst] μ tExpand
      (fun _ mem => ∀ i < rows, ∀ j < cols, mem (rowDst+(i*cols+j)) = (rowTag i : ℤ) ∧
        mem (colDst+(i*cols+j)) = (colTag j : ℤ)))
    (hRowsLive : oracleLightDenseSpan ready rowSrc rows)
    (hColsLive : oracleLightDenseSpan ready colSrc cols)
    (h : Exec lim P d (selectorPackCompactTileBody pExpand pMaterialize)
      ⟨frame [rows,cols,rowSrc,colSrc,rowDst,colDst,table,dst],μ⟩ out time) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorPackCompactTileBody pExpand pMaterialize)
      ⟨frame [rows,cols,rowSrc,colSrc,rowDst,colDst,table,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst (rows*cols : ℕ) := by
  unfold selectorPackCompactTileBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hValues := oracleLightNativeCall_post (by simpa [frame,Expr.val] using hExpandSpec) hFirst
  cases hFirst with | @call _ _ mid _ _ _ _ tFirst hFirstSafe hCode hFirstDepth hRun =>
  rw [hExpand,Option.some.injEq] at hCode
  subst hCode
  have hRun' : Exec lim P (d+1) (selectorExpandTileTagsBody pRow)
      ⟨frame [rows,cols,rowSrc,colSrc,rowDst,colDst],μ⟩ mid tFirst := by
    simpa [frame,Expr.val] using hRun
  obtain ⟨live,hFirstTrack,hRowSpan,hColSpan⟩ := oracleLightHighExpandTileTags_initialized
    hRowCode hRun' (ready := ready) (by simp [frame]) (by simpa [frame] using hRowsLive)
    (by simpa [frame] using hColsLive)
  have hRowReady : oracleLightDenseSpan live rowDst (rows*cols : ℕ) := by
    simpa [frame,Nat.cast_mul] using hRowSpan
  have hColReady : oracleLightDenseSpan live colDst (rows*cols : ℕ) := by
    simpa [frame,Nat.cast_mul] using hColSpan
  cases hSecond with | @call _ _ result _ _ _ _ tSecond hSecondSafe hCode' hSecondDepth hCopy =>
  rw [hMaterialize,Option.some.injEq] at hCode'
  subst hCode'
  have hCopy' : Exec lim P (d+1) (selectorMaterializeTileOperandBody pMap pPack)
      ⟨frame [((rows*cols : ℕ) : ℤ),rowDst,colDst,table,dst],mid.mem⟩ result tSecond := by
    simpa [frame,Expr.val,Op.eval,Nat.cast_mul] using hCopy
  let rt (k : ℕ) := rowTag (k/cols)
  let ct (k : ℕ) := colTag (k%cols)
  have hIndex {k : ℕ} (hk : k < rows*cols) : k/cols < rows ∧ k%cols < cols := by
    have hp : 0 < cols := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hk
    exact ⟨(Nat.div_lt_iff_lt_mul hp).2 hk,Nat.mod_lt _ hp⟩
  have hTags {k : ℕ} (hk : k < rows*cols) :
      mid.mem (rowDst+k) = (rt k : ℤ) ∧ mid.mem (colDst+k) = (ct k : ℤ) := by
    have hSplit : k/cols*cols+k%cols = k := by
      simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k cols
    simpa only [hSplit] using hValues (k/cols) (hIndex hk).1 (k%cols) (hIndex hk).2
  let source (k : ℕ) := if rt k = 0 ∨ ct k = 0 then 0 else rt k+ct k-1
  have hSource (k : ℕ) (hk : k < rows*cols) (hp : 0 < source k) : ((source k : ℤ)-1) ∈ live := by
    have hPositive : 0 < rt k ∧ 0 < ct k := by
      dsimp only [source] at hp
      split at hp <;> omega
    have hLive := hFirstTrack.keeps (hRead _ (hIndex hk).1 _ (hIndex hk).2 hPositive.1 hPositive.2)
    have hCast : (source k : ℤ)-1 = ((rt k+ct k-2 : ℕ) : ℤ) := by
      simp only [source,show rt k ≠ 0 by omega,show ct k ≠ 0 by omega,or_self,ite_false]
      omega
    rwa [hCast]
  have hMapSpec := (selectorTileOperandMap_meets (d := d+2) rt ct hMap
    (fun _ hk => (hTags hk).1) (fun _ hk => (hTags hk).2)
    (fun _ hk => hCap _ (hIndex hk).1 _ (hIndex hk).2)
    hRowFit hColFit hTable hSepR hSepC hSpace hOne).mono le_rfl (fun _ _ h => h.1)
  obtain ⟨final,hTrace,hOut⟩ := oracleLightSelectorMaterializeTileOperand_initialized
    source hMap hPack hSep hRowReady hColReady hSource hMapSpec hCopy'
  refine ⟨final,.seq (.call (r' := live) hFirstSafe ?_ hExpand hFirstDepth ?_)
    (.call (r := live) hSecondSafe ?_ hMaterialize hSecondDepth ?_),hOut⟩
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val] using hFirstTrack
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Nat.cast_mul] using hTrace

private theorem highCSR_axisOutside {base count other len i : ℕ}
    (h : Apart base count other len) (hi : i < len) : Outside base count (other+i) := by
  unfold Apart at h
  unfold Outside
  omega

set_option maxHeartbeats 1500000 in
/-- Concrete CSR handoff for the rank-major bank. The caller supplies
the two interval specifications and the workspace geometry; all native
packing steps then follow the actual program. -/
theorem oracleLightHighCSRInputs_fromBank_initialized
    {lim : Limits} {P : Program} {d time pAxis pTag pCompact pExpand pRow pMaterialize pMap pPack
      rows cols rowGroup rowPtr rowIDs rowTags bank ranks jobs colGroup colPtr colIDs colTags
      rowTmp colTmp table dst rlo rhi clo chi : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (rowRank colRank : ℕ → ℕ)
    (hAxis : P[pAxis]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hCompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hExpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hRow : P[pRow]? = some selectorExpandTileTagRowBody)
    (hMat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hMap : P[pMap]? = some selectorTileOperandMapBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRLo : μ (rowPtr+rowGroup) = (rlo : ℤ)) (hRHi : μ (rowPtr+rowGroup+1) = (rhi : ℤ))
    (hCLo : μ (colPtr+colGroup) = (clo : ℤ)) (hCHi : μ (colPtr+colGroup+1) = (chi : ℤ))
    (hROrd : rlo ≤ rhi) (hCOrd : clo ≤ chi)
    (hRowPointer : oracleLightDenseSpan ready (rowPtr+rowGroup : ℕ) 2)
    (hColPointer : oracleLightDenseSpan ready (colPtr+colGroup : ℕ) 2)
    (hRowIDs : oracleLightDenseSpan ready (rowIDs+rlo : ℕ) (rhi-rlo : ℕ))
    (hColIDs : oracleLightDenseSpan ready (colIDs+clo : ℕ) (chi-clo : ℕ))
    (hPointerSep : Apart rowTags rows (colPtr+colGroup) 2)
    (hTagSep : Apart rowTags rows colTags cols)
    (hRowBank : Apart bank (ranks*jobs) rowTags rows)
    (hColBank : Apart bank (ranks*jobs) colTags cols)
    (hBankReady : oracleLightDenseSpan ready bank (ranks*jobs : ℕ))
    (hBank : bank+ranks*jobs+2 ≤ lim.space) (hJobs : jobs ≤ lim.space)
    (hRowRank : ∀ i < rhi-rlo, rowRank i < ranks)
    (hColRank : ∀ j < chi-clo, colRank j < jobs)
    (hRCap : rhi-rlo ≤ rows) (hCCap : chi-clo ≤ cols)
    (hRPtr : rowPtr+rowGroup+2 ≤ lim.space) (hCPtr : colPtr+colGroup+2 ≤ lim.space)
    (hRIds : rowIDs+rhi ≤ lim.space) (hCIds : colIDs+chi ≤ lim.space)
    (hRIdsSep : Apart (rowIDs+rlo) (rhi-rlo) rowTags rows)
    (hCIdsSep : Apart (colIDs+clo) (chi-clo) colTags cols)
    (hCIdsKeep : Apart rowTags rows (colIDs+clo) (chi-clo))
    (hRData : ∀ i < rhi-rlo, μ (rowIDs+rlo+i) = (rowRank i : ℤ))
    (hCData : ∀ i < chi-clo, μ (colIDs+clo+i) = (colRank i : ℤ))
    (hRowTagsFit : rowTags+rows ≤ lim.space) (hColTagsFit : colTags+cols ≤ lim.space)
    (hRowFit : rowTmp+rows*cols ≤ lim.space) (hColFit : colTmp+rows*cols ≤ lim.space)
    (hTableFit : table+rows*cols ≤ lim.space)
    (hTmpSep : Apart rowTmp (rows*cols) colTmp (rows*cols))
    (hTmpRR : Apart rowTmp (rows*cols) rowTags rows)
    (hTmpRC : Apart rowTmp (rows*cols) colTags cols)
    (hTmpCR : Apart colTmp (rows*cols) rowTags rows)
    (hTmpCC : Apart colTmp (rows*cols) colTags cols)
    (hTableR : Apart table (rows*cols) rowTmp (rows*cols))
    (hTableC : Apart table (rows*cols) colTmp (rows*cols))
    (hDstTable : Apart dst (rows*cols) table (rows*cols)) :
    let args : List ℤ :=
      [rows,cols,rowGroup,rowPtr,rowIDs,rowTags,bank,jobs,colGroup,colPtr,colIDs,colTags,rowTmp,colTmp,table,dst]
    Exec lim P d (selectorHighCSRInputsBody pAxis pCompact) ⟨frame args,μ⟩ out time →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighCSRInputsBody pAxis pCompact)
      ⟨frame args,μ⟩ out time ready final ∧ oracleLightDenseSpan final dst (rows*cols : ℕ) := by
  intro args h
  let rt := selectorHighAxisTag (rhi-rlo) bank jobs rowRank
  let ct := selectorHighAxisTag (chi-clo) 0 1 colRank
  have hCap : ∀ i j, rt i+ct j ≤ lim.space :=
    oracleLightHighBankCSR_tagBounds rowRank colRank hBank hJobs hRowRank hColRank
  have hRowWord (i : ℕ) : (rt i : ℤ) ≤ lim.word := by
    exact (Nat.cast_le.mpr ((Nat.le_add_right (rt i) (ct 0)).trans (hCap i 0))).trans hSpace
  have hColWord (j : ℕ) : (ct j : ℤ) ≤ lim.word := by
    exact (Nat.cast_le.mpr ((Nat.le_add_left (ct j) (rt 0)).trans (hCap 0 j))).trans hSpace
  have hRowSpec := selectorHighCSRAxis_meets (d := d+1) rowRank hAxis hTag
    (by omega) hSpace hOne hRPtr hRLo hRHi hROrd hRCap hRIds hRowTagsFit hRIdsSep hRData
    (fun i hi => by simpa [rt,selectorHighAxisTag,hi] using hRowWord i)
  have hColSpec (mem : ℕ → ℤ) (hFrame : SameOutside μ mem rowTags rows) :
      Meets lim P pAxis (d+1) [cols,colGroup,colPtr,colIDs,colTags,0,1] mem
        (selectorHighAxisTagsTime cols+40)
        (fun _ out => (∀ i < cols, out (colTags+i) = (ct i : ℤ)) ∧
          SameOutside mem out colTags cols) := by
    have hOffPtr (i : ℕ) (hi : i < 2) : Outside rowTags rows (colPtr+colGroup+i) :=
      highCSR_axisOutside hPointerSep hi
    have hCLo' : mem (colPtr+colGroup) = (clo : ℤ) :=
      (hFrame _ (by simpa only [Nat.add_zero] using hOffPtr 0 (by decide))).trans hCLo
    have hCHi' : mem (colPtr+colGroup+1) = (chi : ℤ) :=
      (hFrame _ (hOffPtr 1 (by decide))).trans hCHi
    have hCData' (i : ℕ) (hi : i < chi-clo) : mem (colIDs+clo+i) = (colRank i : ℤ) := by
      have hOff : Outside rowTags rows (colIDs+clo+i) :=
        highCSR_axisOutside hCIdsKeep hi
      exact (hFrame _ hOff).trans (hCData i hi)
    exact selectorHighCSRAxis_meets (d := d+1) (base := 0) (stride := 1) colRank hAxis hTag
      (by omega) hSpace hOne hCPtr hCLo' hCHi' hCOrd hCCap hCIds hColTagsFit hCIdsSep hCData'
      (fun i hi => by simpa [ct,selectorHighAxisTag,hi] using hColWord i)
  refine oracleLightHighCSRInputs_initialized rowRank colRank hAxis hTag hCompact hRLo hRHi hCLo hCHi
    hROrd hCOrd hRowPointer hColPointer hRowIDs hColIDs hPointerSep hTagSep hRowBank hColBank
    hBankReady hRowSpec hColSpec h ?_
  intro before after fuel live _ hRowsLive hColsLive hRows hCols hBankLive _ _ hCopy
  have hExpandSpec := (selectorExpandTileTags_meets (d := d+2) (μ := before) rt ct
    hExpand hRow hRows hCols (fun i _ => hRowWord i) (fun j _ => hColWord j)
    hRowTagsFit hColTagsFit hRowFit hColFit hTmpSep hTmpRR hTmpRC hTmpCR hTmpCC hSpace
    hDepth).mono le_rfl (fun _ _ h => h.1)
  exact oracleLightSelectorPackCompactTile_initialized rt ct hExpand hRow hMat hMap hPack
    hSpace hOne hRowFit hColFit hTableFit hTableR hTableC hDstTable
    (fun i _ j _ => hCap i j)
    (fun i _ j _ hi hj => (oracleLightHighBankCSR_taggedRead rowRank colRank hRowRank hColRank
      hBankLive i j hi hj).2) hExpandSpec hRowsLive hColsLive hCopy

/-- Feed the initialized CSR operand to the existing tensor-order
packer. The resulting right input can be used by the rectangular kernel. -/
theorem oracleLightHighCSRTensorInput_initialized
    {lim : Limits} {P : Program} {d time pCSR pAxis pCompact pTensor pGenerate pStage pRow pCopy pPack
      a b n rowGroup rowPtr rowIDs rowTagBase zetaBase jobs colGroup colPtr colIDs colTagBase
      rowTmp colTmp table src tensorMap dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hCSR : P[pCSR]? = some (selectorHighCSRInputsBody pAxis pCompact))
    (hTensor : P[pTensor]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : tensorMap+(a*b)^n ≤ lim.space) (hSrcFit : src+(a*b)^n ≤ lim.space)
    (hSep : Apart dst ((a*b)^n) tensorMap ((a*b)^n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth) :
    let csrArgs : List ℤ := [((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),
      rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,src]
    let args : List ℤ := csrArgs++[(n : ℤ),a,b,tensorMap,dst]
    Exec lim P d (selectorHighCSRTensorInputBody pCSR pTensor) ⟨frame args,μ⟩ out time →
    (∀ {mid fuel}, Exec lim P (d+1) (selectorHighCSRInputsBody pAxis pCompact)
      ⟨frame csrArgs,μ⟩ mid fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) (selectorHighCSRInputsBody pAxis pCompact)
        ⟨frame csrArgs,μ⟩ mid fuel ready live ∧ oracleLightDenseSpan live src ((a^n*b^n : ℕ) : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighCSRTensorInputBody pCSR pTensor)
      ⟨frame args,μ⟩ out time ready final ∧ oracleLightDenseSpan final dst (((a*b)^n : ℕ) : ℤ) := by
  intro csrArgs args h hCSRTrack
  unfold selectorHighCSRTensorInputBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ tFirst hFirstSafe hCode hFirstDepth hRun =>
  rw [hCSR,Option.some.injEq] at hCode
  subst hCode
  have hCSRRun : Exec lim P (d+1) (selectorHighCSRInputsBody pAxis pCompact)
      ⟨frame csrArgs,μ⟩ mid tFirst := by
    simpa [args,csrArgs,frame,Expr.val] using hRun
  obtain ⟨live,hTrace,hInput⟩ := hCSRTrack hCSRRun
  cases hSecond with | @call _ _ result _ _ _ _ tSecond hSecondSafe hCode' hSecondDepth hRun' =>
  rw [hTensor,Option.some.injEq] at hCode'
  subst hCode'
  have hTensorRun : Exec lim P (d+1) (selectorGenerateAndPackTensorOperandBody pGenerate pPack)
      ⟨frame [n,a,b,((b^n : ℕ) : ℤ),src,tensorMap,(((a*b)^n : ℕ) : ℤ),dst],mid.mem⟩ result tSecond := by
    simpa [args,csrArgs,frame,Expr.val,Op.eval,Nat.cast_mul,mul_pow] using hRun'
  have hInput' : OracleWalshInitializedRange live src (((a*b)^n : ℕ) : ℤ) := by
    simpa [OracleWalshInitializedRange,oracleLightDenseSpan,mul_pow] using hInput
  obtain ⟨final,hPacking,hReady⟩ := oracleLightSelectorGenerateAndPackTensorOperand_initialized
    hGenerate hStage hRow hCopy hPack ha hb hN hA hB hMul hMapFit hSrcFit hSep hSpace
    (by omega) hInput' hTensorRun
  refine ⟨final,.seq (.call (r' := live) hFirstSafe ?_ hCSR hFirstDepth ?_)
    (.call (r := live) hSecondSafe ?_ hTensor hSecondDepth ?_),?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    trivial
  · simpa [args,csrArgs,frame,Expr.val] using hTrace
  · simp [OracleNativeExpressionReads]
  · simpa [args,csrArgs,frame,Expr.val,Op.eval,Nat.cast_mul,mul_pow] using hPacking
  · exact hReady

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersMRouteCountNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

private theorem rcn_q1 (m : ℕ) : (89*m^4)*((3*m)*(50^2)) = 667500*m^5 := by ring
private theorem rcn_q2 (m : ℕ) : (89*m^4)*((3*m)*(50^23)) = (89*3*50^23)*m^5 := by ring
private theorem rcn_q3 (m : ℕ) : (2^64*m^27)*m^5 = 2^64*m^32 := by ring
private theorem rcn_q4 (m : ℕ) : (89*m^4)*((25*m)*(2^130*m^15)) = (89*25*2^130)*m^20 := by ring
private theorem rcn_q5 (m : ℕ) : (2^64*m^12)*m^20 = 2^64*m^32 := by ring

theorem h2q3nmr_rc_num (n mid S F R : ℕ) (hn : 0 < n) (hS : S ≤ 21*mid+2) (hF : F ≤ S)
    (hR : R ≤ 89*n^4) (hmid : 1 ≤ mid → 2^(8*(mid-1)) ≤ n) (h1 : mid = 1 → 16 ≤ n) :
    R*((n+S+1)*(2^F*25^S)) ≤ 2^64*(n+1)^32 := by
  have hP : 2^F*25^S ≤ 50^S := by
    calc 2^F*25^S ≤ 2^S*25^S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hF)
      _ = 50^S := by rw [← mul_pow]; norm_num
  have hm1 : 1 ≤ n+1 := by omega
  rcases Nat.eq_zero_or_pos mid with h0 | hpos
  · subst h0
    have hS2 : S ≤ 2 := by omega
    have h50 : 50^S ≤ 50^2 := Nat.pow_le_pow_right (by norm_num) hS2
    have a1 : n+S+1 ≤ 3*(n+1) := by omega
    have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
    have a3 : (n+1)^5 ≤ (n+1)^32 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((3*(n+1))*(50^2)) :=
          Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1 (hP.trans h50))
      _ = 667500*(n+1)^5 := rcn_q1 _
      _ ≤ 2^64*(n+1)^32 := Nat.mul_le_mul (by norm_num) a3
  · by_cases hm : mid = 1
    · subst hm
      have hn16 := h1 rfl
      have hS2 : S ≤ 23 := by omega
      have h50 : 50^S ≤ 50^23 := Nat.pow_le_pow_right (by norm_num) hS2
      have a1 : n+S+1 ≤ 2*(n+1) + 22 := by omega
      have a1' : n+S+1 ≤ 3*(n+1) := by omega
      have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      have a3 : 17^27 ≤ (n+1)^27 := Nat.pow_le_pow_left (by omega) _
      calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((3*(n+1))*(50^23)) :=
            Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1' (hP.trans h50))
        _ = (89*3*50^23)*(n+1)^5 := rcn_q2 _
        _ ≤ (2^64*17^27)*(n+1)^5 := Nat.mul_le_mul (by norm_num) le_rfl
        _ ≤ (2^64*(n+1)^27)*(n+1)^5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ a3) le_rfl
        _ = 2^64*(n+1)^32 := rcn_q3 _
    · have h2m : 2 ≤ mid := by omega
      have hn' := hmid hpos
      have hn256 : 256 ≤ n := by
        have : 2^8 ≤ 2^(8*(mid-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hmn : mid ≤ n+1 := by
        have h8 : mid-1 < 2^(mid-1) := Nat.lt_two_pow_self
        have h9 : 2^(mid-1) ≤ 2^(8*(mid-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq : ∃ q, mid = q+1 := ⟨mid-1, by omega⟩
      obtain ⟨q, rfl⟩ := hq
      simp only [Nat.add_sub_cancel] at hn'
      -- 50^S ≤ 2^130 * n^15
      have e1 : 50^S ≤ 50^(21*q+23) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 50^(21*q+23) = 50^23*(50^21)^q := by rw [← pow_mul, ← pow_add]; ring_nf
      have e3 : (50:ℕ)^21 ≤ (2^8)^15 := by norm_num
      have e4 : ((50:ℕ)^21)^q ≤ ((2^8)^15)^q := Nat.pow_le_pow_left e3 _
      have e5 : ((2^8)^15)^q = (2^(8*q))^15 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have e6 : (2^(8*q))^15 ≤ n^15 := Nat.pow_le_pow_left hn' _
      have e7 : (50:ℕ)^23 ≤ 2^130 := by norm_num
      have a1 : n+S+1 ≤ 25*(n+1) := by omega
      have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      have a2' : n^15 ≤ (n+1)^15 := Nat.pow_le_pow_left (by omega) _
      have a3 : 257^12 ≤ (n+1)^12 := Nat.pow_le_pow_left (by omega) _
      have hPP : 2^F*25^S ≤ 2^130*(n+1)^15 := by
        calc 2^F*25^S ≤ 50^S := hP
          _ ≤ 50^23*(50^21)^q := e1.trans e2.le
          _ ≤ 2^130*n^15 := Nat.mul_le_mul e7 ((e4.trans e5.le).trans e6)
          _ ≤ 2^130*(n+1)^15 := Nat.mul_le_mul_left _ a2'
      calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((25*(n+1))*(2^130*(n+1)^15)) :=
            Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1 hPP)
        _ = (89*25*2^130)*(n+1)^20 := rcn_q4 _
        _ ≤ (2^64*257^12)*(n+1)^20 := Nat.mul_le_mul (by norm_num) le_rfl
        _ ≤ (2^64*(n+1)^12)*(n+1)^20 := Nat.mul_le_mul (Nat.mul_le_mul_left _ a3) le_rfl
        _ = 2^64*(n+1)^32 := rcn_q5 _

end Frontier
end APSPResearch


end

-- ported by pkg/scripts/port.py

import Submission.M4
import Submission.M63
import Submission.M64
import Submission.M72
import Submission.M74
import Submission.M77
import Submission.M83
import Submission.M84
import Submission.M87

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightGoodCatalogSubsetInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The subset suffix initializes its whole coordinate interval. -/
theorem oracleLightGoodCatalogSubsetSuffix_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorSubsetSuffixBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorSubsetSuffixBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 1) (a.loc 0) := by
  unfold selectorSubsetSuffixBody pass at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hFor (ready := ready) (by
      intro current live hLoc _ _ _
      refine ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc 1 (by decide)]
      exact Set.mem_insert _ _)
  exact ⟨final,.seq hTrack (.set hDone trivial),
    fun i hi hj => hWrite i hi hj (Set.mem_singleton _)⟩

private def subsetPivotCond : Cond := M (v 2 +' v 4) <' (v 1 -' v 0 +' v 4)
private def subsetPivotStep : Stmt := .ite subsetPivotCond (.set 3 (v 4 +' k 1)) .skip

private theorem subsetPivotLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b origin : State} {ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 0) (subsetPivotStep ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i, i ≠ 3 → i ≠ 4 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 4)
    (hSpan : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 0)) :
    OracleNativeInitializedExec lim P d s a b t ready ready := by
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact .whileFalse hs hf ⟨trivial,trivial⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using ht
    have hRead : OracleNativeConditionReads a ready subsetPivotCond := by
      change ((True ∧ True) ∧ _ ∈ ready) ∧ ((True ∧ True) ∧ True)
      simpa [Expr.val,Op.eval,hLoc] using
        (show ((True ∧ True) ∧ origin.loc 2+a.loc 4 ∈ ready) ∧
          ((True ∧ True) ∧ True) from ⟨⟨⟨trivial,trivial⟩,hSpan _ hStart hj⟩,⟨⟨trivial,trivial⟩,trivial⟩⟩)
    cases hStep with | seq hIf hInc =>
    unfold subsetPivotStep at hIf
    cases hIf with
    | iteTrue hSafe hOn hSet =>
      cases hSet with | set hWrite =>
      cases hInc with | set hInc =>
      exact .whileTrue hs ht ⟨trivial,trivial⟩
        (.seq (.iteTrue hSafe hOn hRead (.set hWrite ⟨trivial,trivial⟩)) (.set hInc ⟨trivial,trivial⟩))
        (ihTail rfl (by intro i h3 h4; simp [Function.update_of_ne,h3,h4,hLoc])
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega))
    | iteFalse hSafe hOff hSkip =>
      cases hSkip
      cases hInc with | set hInc =>
      exact .whileTrue hs ht ⟨trivial,trivial⟩
        (.seq (.iteFalse hSafe hOff hRead .skip) (.set hInc ⟨trivial,trivial⟩))
        (ihTail rfl (by intro i h3 h4; simp [Function.update_of_ne,h3,h4,hLoc])
          (by simp [Expr.val,Op.eval]; omega))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodCatalogSubsetPivot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorSubsetPivotBody a b t)
    (hSpan : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    OracleNativeInitializedExec lim P d selectorSubsetPivotBody a b t ready ready := by
  unfold selectorSubsetPivotBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSet =>
  cases hRet with | set hDone =>
  refine .seq (.seq (.set hSet trivial) (subsetPivotLoop_initialized hLoop rfl ?_ ?_ hSpan))
    (.set hDone trivial)
  · intro i _ hi
    simp [Function.update_of_ne,hi]
  · simp [Expr.val]


theorem oracleLightGoodCatalogSubsetStep_initialized
    {lim : Limits} {P : Program} {d t pPivot pSuffix k n ptr : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (a : ℕ → ℕ)
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word)
    (hSpan : oracleLightDenseSpan ready ptr k)
    (h : Exec lim P d (selectorSubsetStepBody pPivot pSuffix)
      ⟨frame [k,n,ptr],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorSubsetStepBody pPivot pSuffix)
      ⟨frame [k,n,ptr],μ⟩ out t ready final ∧ oracleLightDenseSpan final ptr k := by
  let p := selectorSubsetPivot a n k k
  have hpk : p ≤ k := (selectorSubsetPivot_spec a n k k).1
  unfold selectorSubsetStepBody at h ⊢
  cases h with | seq hCall hBranch =>
  have hSpec := selectorSubsetPivot_meets (d := d+1) a hPivot ha haFit hk hp hn hw hone
  have hPost := oracleLightNativeCall_post (by simpa [frame,Expr.val] using hSpec) hCall
  cases hCall with | call hSafe hBody hD hRun =>
  rw [hPivot,Option.some.injEq] at hBody
  cases hBody
  have hTracked := oracleLightGoodCatalogSubsetPivot_initialized hRun
    (by simpa [frame,Expr.val] using hSpan)
  have hOne := OracleNativeInitializedExec.call (x := 3) hSafe
    (by simp [OracleNativeExpressionReads]) hPivot hD hTracked
  have hRet := hPost.1
  simp only [Function.update_self] at hRet
  cases hBranch with
  | iteFalse hSafe' hCond hSet =>
    cases hSet with | set hSet =>
    exact ⟨ready,.seq hOne (.iteFalse hSafe' hCond ⟨trivial,trivial⟩ (.set hSet trivial)),hSpan⟩
  | iteTrue hSafe' hCond hCall =>
    have hpos : 0 < p := by
      simpa [Cond.Holds,Expr.val,frame,Function.update_self,hRet,p] using hCond
    cases hCall with | call hArgs hActual hDepth hRun' =>
    rw [hSuffix,Option.some.injEq] at hActual
    cases hActual
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := ready) hRun'
    have hPivotLive := hSpan ((p : ℤ)-1) (by omega) (by omega)
    refine ⟨final,.seq hOne (.iteTrue hSafe' hCond ⟨trivial,trivial⟩ (.call hArgs ?_
      hSuffix hDepth hTrack)),fun i hi hj => hTrack.keeps (hSpan i hi hj)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl)
    · exact ⟨⟨trivial,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨trivial,trivial⟩⟩
    · refine ⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,?_⟩,trivial⟩
      simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hRet,p] using hPivotLive


private theorem subsetCall_keepsLocal
    {lim : Limits} {P : Program} {d t p slot : ℕ} {args : List Expr} {a b : State}
    (h : Exec lim P d (.call p args slot) a b t) (i : ℕ) (hi : i ≠ slot) :
    b.loc i = a.loc i := by
  cases h
  simp [Function.update_of_ne hi]

private theorem subsetVisitLoop_initialized
    {lim : Limits} {P : Program} {d t pVisit pStep : ℕ} {s : Stmt} {a b origin : State}
    {ready : Set ℤ} (Inv : Light.State → Set ℤ → Prop) (Seen : Light.State → Set ℤ → Prop)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (k 0 <' v 4)
      (.call pVisit [v 0,v 2,v 3] 5 ;; .call pStep [v 0,v 1,v 2] 4))
    (hLoc : ∀ i < 4, a.loc i = origin.loc i)
    (hInv : Inv a ready)
    (hVisit : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = origin.loc i) → 0 < start.loc 4 → Inv start live →
      Exec lim P d (.call pVisit [v 0,v 2,v 3] 5) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pVisit [v 0,v 2,v 3] 5)
        start stop work live next ∧ Seen stop next)
    (hStep : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = origin.loc i) → Seen start live →
      Exec lim P d (.call pStep [v 0,v 1,v 2] 4) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pStep [v 0,v 1,v 2] 4)
        start stop work live next ∧ Inv stop next) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧ Inv b final ∧
      b.loc 4 ≤ 0 := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,hInv,
      by simpa [Cond.Holds,Expr.val] using hf⟩
  | whileTrue hs ht hBody hTail _ ihTail =>
    cases hCode
    cases hBody with | seq hV hS =>
    obtain ⟨middle,hV',hSeen⟩ := hVisit hLoc (by simpa [Cond.Holds,Expr.val] using ht) hInv hV
    have hLoc' i (hi : i < 4) :=
      (subsetCall_keepsLocal hV i (by omega)).trans (hLoc i hi)
    obtain ⟨next,hS',hInv'⟩ := hStep hLoc' hSeen hS
    have hLoc'' i (hi : i < 4) :=
      (subsetCall_keepsLocal hS i (by omega)).trans (hLoc' i hi)
    obtain ⟨final,hTail',hEnd,hStop⟩ := ihTail rfl hLoc'' hInv' hVisit hStep
    exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq hV' hS') hTail',hEnd,hStop⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track every native subset visit and advance. Invariants may use the
heap and the initialization set at the transition boundaries. -/
theorem oracleLightGoodCatalogVisitSubsets_initialized
    {lim : Limits} {P : Program} {d t pVisit pStep : ℕ} {a b : State} {ready : Set ℤ}
    (Inv Seen : Light.State → Set ℤ → Prop)
    (h : Exec lim P d (selectorVisitSubsetsBody pVisit pStep) a b t)
    (hInit : Inv ⟨Function.update a.loc 4 1,a.mem⟩ ready)
    (hVisit : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = a.loc i) → 0 < start.loc 4 → Inv start live →
      Exec lim P d (.call pVisit [v 0,v 2,v 3] 5) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pVisit [v 0,v 2,v 3] 5)
        start stop work live next ∧ Seen stop next)
    (hStep : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = a.loc i) → Seen start live →
      Exec lim P d (.call pStep [v 0,v 1,v 2] 4) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pStep [v 0,v 1,v 2] 4)
        start stop work live next ∧ Inv stop next) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorVisitSubsetsBody pVisit pStep)
      a b t ready final ∧ ∃ before : State, before.mem = b.mem ∧ Inv before final ∧ before.loc 4 ≤ 0 := by
  unfold selectorVisitSubsetsBody at h ⊢
  cases h with | seq hInitRun hRest =>
  cases hInitRun with | set hInitSafe =>
  cases hRest with | @seq _ _ before _ _ _ _ _ hWhile hSet =>
  cases hSet with | set hDone =>
  obtain ⟨final,hTrack,hInv,hStop⟩ := subsetVisitLoop_initialized
    (origin := a) Inv Seen hWhile rfl
    (by intro i hi; simp [Function.update_of_ne (show i ≠ 4 by omega)]) hInit hVisit hStep
  refine ⟨final,.seq (.set hInitSafe trivial) (.seq hTrack (.set hDone trivial)),?_⟩
  exact ⟨before,rfl,hInv,hStop⟩


theorem oracleLightGoodCatalogInitVisitSubsets_initialized
    {lim : Limits} {P : Program} {d t pInit pLoop pVisit pStep : ℕ}
    {a b : State} {ready : Set ℤ} (Q : (ℕ → ℤ) → Set ℤ → Prop)
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (h : Exec lim P d (selectorInitVisitSubsetsBody pInit pLoop) a b t)
    (hRunLoop : ∀ mem (next : Set ℤ) (stop : State) steps,
      ready ⊆ next → oracleLightDenseSpan next (a.loc 2) (a.loc 0) →
      Exec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps next final ∧ Q stop.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorInitVisitSubsetsBody pInit pLoop)
      a b t ready final ∧ Q b.mem final := by
  unfold selectorInitVisitSubsetsBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafe hCode hDepth hRun =>
  rw [hInit,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨mid,hTrack,hSpan⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := ready) hRun
  cases hSecond with | call hSafe' hCode' hDepth' hExec =>
  rw [hLoop,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hDone⟩ := hRunLoop _ mid _ _
    hTrack.keeps (by simpa [frame,Expr.val] using hSpan)
    (by simpa [Expr.val,Function.update_of_ne] using hExec)
  refine ⟨final,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hInit hDepth hTrack)
    (.call hSafe' (by simp [OracleNativeExpressionReads]) hLoop hDepth' ?_),hDone⟩
  simpa [Expr.val,Function.update_of_ne] using hTrack'

theorem oracleLightGoodCatalogBuild_initialized
    {lim : Limits} {P : Program} {d t pVisit pInit pLoop : ℕ}
    {a b : State} {ready : Set ℤ} (Q : (ℕ → ℤ) → Set ℤ → Prop)
    (hVisit : P[pVisit]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (h : Exec lim P d (selectorBuildGoodCatalogBody pVisit) a b t)
    (hScan : ∀ stop steps,
      Exec lim P (d+1) (selectorInitVisitSubsetsBody pInit pLoop)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],Function.update a.mem (a.loc 4).toNat 0⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorInitVisitSubsetsBody pInit pLoop)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],Function.update a.mem (a.loc 4).toNat 0⟩ stop steps
        (insert (a.loc 4) ready) final ∧ Q stop.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorBuildGoodCatalogBody pVisit)
      a b t ready final ∧ Q b.mem final := by
  unfold selectorBuildGoodCatalogBody at h ⊢
  cases h with | seq hStore hRest =>
  cases hStore with | store hAddr hValue hFit =>
  cases hRest with | seq hCall hSet =>
  cases hCall with | call hArgs hCode hDepth hRun =>
  rw [hVisit,Option.some.injEq] at hCode
  cases hCode
  cases hSet with | set hRet =>
  obtain ⟨final,hTrack,hDone⟩ := hScan _ _ (by simpa [Expr.val] using hRun)
  refine ⟨final,.seq (.store hAddr hValue hFit trivial trivial) (.seq
    (.call hArgs (by simp [OracleNativeExpressionReads]) hVisit hDepth ?_)
    (.set hRet ?_)),hDone⟩
  · simpa [Expr.val] using hTrack
  · refine ⟨trivial,?_⟩
    simpa [Expr.val,Function.update_of_ne] using hTrack.keeps
      (Set.mem_insert (a.loc 4) ready)

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogComplementInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def goodComplementCheck : Cond := M (v 0 +' v 4) =' k 1
private def goodComplementStep : Stmt :=
  .ite goodComplementCheck (.set 6 (v 6 +' M (v 3 +' v 4)))
    (.store (v 2 +' v 5) (v 4) ;; .set 5 (v 5 +' k 1))

private theorem goodComplementLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 1) (goodComplementStep ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i < 4, a.loc i = origin.loc i) (hStart : 0 ≤ a.loc 4)
    (hKeep : known ⊆ ready)
    (hFlags : oracleLightDenseSpan known (origin.loc 0) (origin.loc 1))
    (hPowers : oracleLightDenseSpan known (origin.loc 3) (origin.loc 1))
    (hDst : oracleLightDenseSpan ready (origin.loc 2) (a.loc 5)) (hPos : 0 ≤ a.loc 5) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 2) (b.loc 5) := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,hDst⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hLoc 1 (by decide)] using ht
    have hRead : OracleNativeConditionReads a ready goodComplementCheck := by
      change ((True ∧ True) ∧ _ ∈ ready) ∧ True
      refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
      simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hKeep (hFlags _ hStart hj)
    cases hStep with | seq hIf hInc =>
    unfold goodComplementStep at hIf
    cases hIf with
    | iteTrue hSafe hOn hSet =>
      cases hSet with | set hSet =>
      cases hInc with | set hInc =>
      obtain ⟨final,hRest,hSpan⟩ := ihTail rfl (by intro i hi; simp [Function.update_of_ne,
        show i ≠ 4 by omega,show i ≠ 6 by omega,hLoc i hi])
        (by simp [Expr.val,Op.eval]; omega) hKeep
        (by simpa [Function.update_of_ne]) (by simpa [Function.update_of_ne])
      refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq (.iteTrue hSafe hOn hRead
        (.set hSet ?_)) (.set hInc ⟨trivial,trivial⟩)) hRest,hSpan⟩
      refine ⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩
      simpa [Expr.val,Op.eval,hLoc 3 (by decide)] using hKeep (hPowers _ hStart hj)
    | iteFalse hSafe hOff hWrite =>
      cases hWrite with | seq hStore hNext =>
      cases hStore with | store hA hV hF =>
      cases hNext with | set hNext =>
      cases hInc with | set hInc =>
      let next := insert ((v 2 +' v 5).val a) ready
      have hSpan : oracleLightDenseSpan next (origin.loc 2) (a.loc 5+1) := by
        intro i hi hj
        by_cases he : i = a.loc 5
        · subst i
          simp [next,Expr.val,Op.eval,hLoc 2 (by decide)]
        · exact Set.mem_insert_of_mem _ (hDst i hi (by omega))
      obtain ⟨final,hRest,hDone⟩ := ihTail (ready := next) rfl
        (by intro i hi; simp [Function.update_of_ne,show i ≠ 4 by omega,show i ≠ 5 by omega,hLoc i hi])
        (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
        (hKeep.trans (Set.subset_insert _ _))
        (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hSpan)
        (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq (.iteFalse hSafe hOff hRead
        (.seq (.store hA hV hF ⟨trivial,trivial⟩ trivial) (.set hNext ⟨trivial,trivial⟩)))
        (.set hInc ⟨trivial,trivial⟩)) hRest,hDone⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The complement scan reads exactly the initialized flag and power
intervals. Its physical output prefix ends at the native omission counter. -/
theorem oracleLightGoodCatalogComplement_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodComplementBody a b t)
    (hCount : a.loc 5 = 0)
    (hFlags : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodComplementBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 2) (b.loc 5) := by
  unfold selectorGoodComplementBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := goodComplementLoop_initialized (origin := a)
    (known := ready) hLoop rfl
    (by intro i hi; simp [Function.update_of_ne,show i ≠ 4 by omega])
    (by simp [Expr.val]) Set.Subset.rfl hFlags hPowers
    (by intro i hi hj; simp [Function.update_of_ne,Expr.val,hCount] at hj; omega)
    (by simp [Function.update_of_ne,hCount])
  exact ⟨final,.seq (.seq (.set hSet trivial) hTrack) (.set hDone ⟨trivial,trivial⟩),
    by simpa [Function.update_of_ne] using hSpan⟩


/-- Fill and scatter make the full flag array live before the native
complement scan. The scan's return-state counter can then certify exactly
the prefix consumed by the right restriction test. -/
theorem oracleLightGoodCatalogPrepare_initialized
    {lim : Limits} {P : Program} {d t pFill pScatter pComplement : ℕ}
    {a b : State} {ready : Set ℤ} {omissions : ℤ}
    (hFill : P[pFill]? = some fillBody) (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hSites : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 3))
    (h : Exec lim P d (selectorGoodPrepareCandidateBody pFill pScatter pComplement) a b t)
    (hOmissions : ∀ mem next work,
      Exec lim P (d+1) selectorGoodComplementBody
        ⟨frame [a.loc 2,a.loc 3,a.loc 4,a.loc 5],mem⟩ next work → omissions ≤ next.loc 5) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodPrepareCandidateBody pFill pScatter pComplement)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 4) omissions := by
  unfold selectorGoodPrepareCandidateBody at h ⊢
  cases h with | seq hFirst hRest =>
  obtain ⟨r₁,hFillTrack,hFlags⟩ := oracleLightFillCall_initialized hFill hFirst
    (by simp [OracleNativeExpressionReads])
  cases hFirst with | call hSafe hCode hD hRun =>
  cases hRest with | seq hSecond hThird =>
  obtain ⟨r₂,hScatterTrack⟩ := oracleLightScatterCall_initialized hScatter hSecond
    (by simp [OracleNativeExpressionReads])
    (by
      intro i hi hj
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hSites i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  cases hSecond with | call hSafe' hCode' hD' hRun' =>
  cases hThird with | call hSafe'' hCode'' hD'' hRun'' =>
  rw [hComplement,Option.some.injEq] at hCode''
  cases hCode''
  obtain ⟨final,hComplementTrack,hOmitted⟩ := oracleLightGoodCatalogComplement_initialized
    (ready := r₂) hRun'' (by simp [frame,Expr.val,Function.update_of_ne])
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hFlags i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hPowers i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  have hCount := hOmissions _ _ _ (by simpa [frame,Expr.val,Function.update_of_ne] using hRun'')
  refine ⟨final,.seq hFillTrack (.seq hScatterTrack (.call hSafe''
    (by simp [OracleNativeExpressionReads]) hComplement hD'' hComplementTrack)),?_⟩
  intro i hi hj
  have h := hOmitted i hi (hj.trans_le hCount)
  simpa [frame,Expr.val,Function.update_of_ne] using h

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogRestrictionInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def restrictionRowValue := M (v 0 +' M (v 3 +' v 4))
private def restrictionRowAddress := v 1 +' v 4

private theorem restrictionRowLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {columns : ℤ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 2)
      (.store restrictionRowAddress restrictionRowValue ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i, i ≠ 4 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 4) (hKeep : known ⊆ ready)
    (hSites : oracleLightDenseSpan known (origin.loc 3) (origin.loc 2))
    (hSource : oracleLightDenseSpan known (origin.loc 0) columns)
    (hSitesEnd : origin.loc 3+origin.loc 2 ≤ origin.loc 1)
    (hBase : 0 ≤ origin.loc 1) (hSitesBase : 0 ≤ origin.loc 3)
    (hFrame : ∀ z : ℕ, (z : ℤ) < origin.loc 1 → a.mem z = origin.mem z)
    (hItem : ∀ i : ℤ, 0 ≤ i → i < origin.loc 2 →
      0 ≤ origin.mem (origin.loc 3+i).toNat ∧ origin.mem (origin.loc 3+i).toNat < columns) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      (∀ i : ℤ, a.loc 4 ≤ i → i < origin.loc 2 → origin.loc 1+i ∈ final) ∧
      ∀ z : ℕ, (z : ℤ) < origin.loc 1 → b.mem z = origin.mem z := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 4 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide)] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,fun i hi hj => (hStop (hi.trans_lt hj)).elim,hFrame⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide)] using ht
    cases hStep with | seq hStore hInc =>
    cases hStore with | store ha hv hf =>
    cases hInc with | set hi =>
    let dst := origin.loc 1+a.loc 4
    let next := insert (restrictionRowAddress.val a) ready
    have hDst : restrictionRowAddress.val a = dst := by
      simp [restrictionRowAddress,dst,Expr.val,Op.eval,hLoc]
    have hBelow : ((origin.loc 3+a.loc 4).toNat : ℤ) < origin.loc 1 := by omega
    have hVal := hFrame _ hBelow
    have hReads : OracleNativeExpressionReads a ready restrictionRowValue := by
      unfold restrictionRowValue
      change (True ∧ ((True ∧ True) ∧ _ ∈ ready)) ∧ _ ∈ ready
      refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc] using hKeep (hSites _ hStart hj)
      · have hIndex := hItem _ hStart hj
        simpa [Expr.val,Op.eval,hLoc,hVal] using
          hKeep (hSource _ hIndex.1 hIndex.2)
    have hTracked := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready) ha hv hf
      (by simp [restrictionRowAddress,OracleNativeExpressionReads]) hReads
    obtain ⟨final,hRest,hWritten,hFinalFrame⟩ := ihTail (ready := next) rfl
      (by intro i hn; simp [Function.update_of_ne,hn,hLoc])
      (by simp [Expr.val,Op.eval]; omega)
      (hKeep.trans (Set.subset_insert _ _)) (by
        intro z hz
        change Function.update a.mem (restrictionRowAddress.val a).toNat (restrictionRowValue.val a) z = _
        rw [hDst,Function.update_of_ne (by dsimp [dst]; omega)]
        exact hFrame z hz)
    refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq hTracked (.set hi ⟨trivial,trivial⟩)) hRest,?_,hFinalFrame⟩
    intro i hlo hhi
    by_cases he : i = a.loc 4
    · subst i
      change dst ∈ final
      rw [← hDst]
      exact hRest.keeps (Set.mem_insert _ _)
    · exact hWritten i (by simp [Expr.val,Op.eval]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodRestrictionRow_initialized
    {lim : Limits} {P : Program} {d t src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodRestrictionRowBody ⟨frame [src,dst,size,sites],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src columns) (hSites : oracleLightDenseSpan ready sites size)
    (hSitesEnd : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodRestrictionRowBody
      ⟨frame [src,dst,size,sites],μ⟩ out t ready final ∧ oracleLightDenseSpan final dst size ∧
      ∀ z < dst, out.mem z = μ z := by
  let origin : State := ⟨frame [src,dst,size,sites],μ⟩
  unfold selectorGoodRestrictionRowBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨final,hTrack,hWrote,hFrame⟩ := restrictionRowLoop_initialized
    (columns := columns) (origin := origin) (known := ready) (ready := ready) hLoop rfl
    (by intro i hi; simp [origin,Function.update_of_ne,hi]) (by simp [Expr.val])
    Set.Subset.rfl (by simpa [origin,frame] using hSites) (by simpa [origin,frame] using hSource)
    (by simp [origin,frame]; exact_mod_cast hSitesEnd) (by simp [origin,frame]) (by simp [origin,frame])
    (by intro z hz; rfl) (by
      intro i hi hj
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj' : j < size := by exact_mod_cast (show (j : ℤ) < size by simpa [origin,frame] using hj)
      change 0 ≤ μ ((sites : ℤ)+(j : ℤ)).toNat ∧ μ ((sites : ℤ)+(j : ℤ)).toNat < (columns : ℤ)
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hItem j hj')
  refine ⟨final,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),
    by simpa [origin,frame,Expr.val,oracleLightDenseSpan] using hWrote,?_⟩
  intro z hz
  exact hFrame z (by simpa [origin,frame] using (show (z : ℤ) < dst by exact_mod_cast hz))


private def restrictionArgs : List Expr := [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3]

private theorem restrictionRows_initialized
    {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {s : Stmt} {a b : State} {known ready : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.call pRow restrictionArgs 6 ;; .set 5 (v 5 +' k 1)))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = frame [src,columns,size,sites,dst] i)
    (hStart : 0 ≤ a.loc 5) (hKeep : known ⊆ ready)
    (hSource : oracleLightDenseSpan known src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan known sites size)
    (hSep : sites+size ≤ dst)
    (hFrame : ∀ z < dst, a.mem z = μ z)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      (∀ i : ℕ, a.loc 5 ≤ (i : ℤ) → i < size →
        oracleLightDenseSpan final (dst+i*size : ℕ) size) ∧
      ∀ z < dst, b.mem z = μ z := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 5 < (size : ℤ) := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide),frame] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,
      fun i hi hj => (hStop (hi.trans_lt (by exact_mod_cast hj))).elim,hFrame⟩
  | @whileTrue dep a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hAt : a.loc 5 < (size : ℤ) := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide),frame] using ht
    obtain ⟨row,hRowIndex⟩ := Int.eq_ofNat_of_zero_le hStart
    have hr : row < size := by rw [hRowIndex] at hAt; exact_mod_cast hAt
    have hMul : row*columns+columns ≤ size*columns := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right columns hr
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hSafe hCode hDepth hRun =>
    rw [hRow,Option.some.injEq] at hCode
    cases hCode
    cases hInc with | set hInc =>
    obtain ⟨next,hTrack,hCurrent,hAfter⟩ := oracleLightGoodRestrictionRow_initialized
      (src := src+row*columns) (dst := dst+row*size) (size := size) (sites := sites) (columns := columns)
      (ready := ready)
      (by simpa [restrictionArgs,Expr.val,Op.eval,hLoc,hRowIndex,frame,Nat.cast_add,Nat.cast_mul] using hRun)
      (by
        intro i hi hj
        have hFirst : (row : ℤ)*columns+i < (size*columns : ℕ) := by
          exact (Int.add_lt_add_left hj _).trans_le (by exact_mod_cast hMul)
        simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using
          hKeep (hSource ((row : ℤ)*columns+i) (by positivity) hFirst))
      (fun i hi hj => hKeep (hSites i hi hj)) (by omega)
      (by intro i hi; rw [hFrame _ (by omega)]; exact hItem i hi)
    obtain ⟨final,hTail',hLater,hDone⟩ := ihTail (ready := next) rfl
      (by intro i h5 h6; simp [Function.update_of_ne,h5,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKeep.trans hTrack.keeps)
      (by intro z hz; exact (hAfter z (by omega)).trans (hFrame z hz))
    refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq (.call hSafe (by simp [restrictionArgs,OracleNativeExpressionReads]) hRow hDepth ?_)
        (.set hInc ⟨trivial,trivial⟩)) hTail',?_,hDone⟩
    · simpa [restrictionArgs,Expr.val,Op.eval,hLoc,hRowIndex,frame,Nat.cast_add,Nat.cast_mul] using hTrack
    · intro i hi hj j hj₀ hjEnd
      by_cases he : i = row
      · subst i
        exact hTail'.keeps (hCurrent j hj₀ hjEnd)
      · exact hLater i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hj j hj₀ hjEnd
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every contiguous restriction row is initialized before elimination. -/
theorem oracleLightGoodRestriction_initialized
    {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (size*size : ℕ) ∧ ∀ z < dst, out.mem z = μ z := by
  unfold selectorGoodRestrictionBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hRows,hFrame⟩ :=
    restrictionRows_initialized hRow hLoop rfl (known := ready)
      (by intro i h5 h6; simp [Function.update_of_ne,h5]) (by simp [Expr.val])
      Set.Subset.rfl hSource hSites hSep (by intro z hz; rfl) hItem
  refine ⟨final,.seq (.seq (.set hSet trivial) hTrack) (.set hDone trivial),?_,hFrame⟩
  intro i hi hj
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hj' : j < size*size := by exact_mod_cast hj
  have hPos : 0 < size := by
    cases size with
    | zero => simp at hj'
    | succ _ => omega
  have hRowFit : j/size < size := (Nat.div_lt_iff_lt_mul hPos).mpr hj'
  have hColFit : j%size < size := Nat.mod_lt _ hPos
  have hColFitZ : ((j%size : ℕ) : ℤ) < size := by exact_mod_cast hColFit
  have hCell := hRows (j/size) (by exact Int.natCast_nonneg _) hRowFit (j%size : ℕ) (by positivity) hColFitZ
  have hDecode : dst+j/size*size+j%size = dst+j := by
    have he := Nat.div_add_mod j size
    rw [Nat.mul_comm] at he
    omega
  rw [← Nat.cast_add,← hDecode]
  simpa only [Nat.cast_add] using hCell


/-- The restriction-test wrapper invokes elimination on the matrix
initialized by its first call. -/
theorem oracleLightGoodRestrictionTest_initialized
    {lim : Limits} {P : Program} {d t pRestrict pRow pDet pStage src columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (h : Exec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns)
    (hRunDet : ∀ mem stop work (live : Set ℤ), ready ⊆ live →
      oracleLightDenseSpan live dst (size*size : ℕ) →
      (∀ z < dst, mem z = μ z) →
      Exec lim P (d+1) (selectorGoodBinaryDeterminantBody pStage)
        ⟨frame [dst,size,scratch],mem⟩ stop work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorGoodBinaryDeterminantBody pStage)
        ⟨frame [dst,size,scratch],mem⟩ stop work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t ready final := by
  unfold selectorGoodRestrictionTestBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hRestrict,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨mid,hTracked,hLive,hFrame⟩ := oracleLightGoodRestriction_initialized (ready := ready)
    hRow (by simpa [frame,Expr.val] using hRun) hSource hSites hSep hItem
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hDet,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hDetTrack⟩ := hRunDet _ _ _ mid hTracked.keeps hLive hFrame
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRun')
  refine ⟨final,.seq (.call (r' := mid) hArgs (by simp [OracleNativeExpressionReads]) hRestrict hDepth ?_)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hDet hDepth' ?_)⟩
  · simpa [frame,Expr.val] using hTracked
  · simpa [frame,Expr.val,Function.update_of_ne] using hDetTrack

end APSPResearch

end

/-! ### merged from `OracleLightGoodCatalogRestrictionTestInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Track the actual two-call restriction tester from initialized source
and index tables through the complete native GF(2) determinant. -/
theorem oracleLightGoodRestrictionTestConcrete_initialized
    {lim : Limits} {P : Program}
    {d t pRestrict pRow pDet pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd
      src columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t ready final := by
  refine oracleLightGoodRestrictionTest_initialized hRestrict hRow hDet h hSource hSites hSep hItem ?_
  intro mem stop work live _ hLive _ hRun
  exact oracleLightGoodBinaryDeterminant_initialized hStage hFind hMaybeSwap hSwap hCopy hEliminate hAdd
    hRun (by simpa [frame,Nat.cast_mul] using hLive)

end APSPResearch

end

/-! ### merged from `FrontierP_Cover_CatalogScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized execution of the concrete good-catalog scan

`selectorGoodCatalogConcrete_meets` gives the functional behaviour of the native scan. This
file tracks the initialized heap reads of the same scan. The heap facts needed are:
* the two loaded matrices, the powers table and the tester context are live;
* the whole region from the coordinate buffer to the end of the tester scratch is live.
  The catalog phase makes this region live with one `fill` before the scan.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- A verified procedure specification applies to any execution of its body. -/
theorem pcMeets_post {lim : Limits} {P : Program} {p d T t : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} {body : Stmt} {out : State}
    (hMeets : Meets lim P p d vals μ T Q) (hCode : P[p]? = some body)
    (h : Exec lim P d body ⟨frame vals,μ⟩ out t) : Q (out.loc 0) out.mem := by
  obtain ⟨b,hb,ref,tRef,hRef,_,hPost⟩ := hMeets
  rw [hCode,Option.some.injEq] at hb
  subst hb
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

theorem pcDenseSpan_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hr : r ⊆ r') : oracleLightDenseSpan r' base len :=
  fun i hi hl => hr (h i hi hl)

theorem pcDenseSpan_sub {r : Set ℤ} {base len base' len' : ℕ}
    (h : oracleLightDenseSpan r base len) (hb : base ≤ base') (hl : base'+len' ≤ base+len) :
    oracleLightDenseSpan r base' len' := by
  intro i hi hl'
  have := h (base'-base+i) (by omega) (by omega)
  convert this using 1
  omega

/-- Fill, scatter and complement read only initialized cells, given the sites and powers. -/
theorem pcPrepare_initialized
    {lim : Limits} {P : Program} {d t pFill pScatter pComplement : ℕ}
    {a b : State} {ready : Set ℤ}
    (hFill : P[pFill]? = some fillBody) (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hSites : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 3))
    (h : Exec lim P d (selectorGoodPrepareCandidateBody pFill pScatter pComplement) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorGoodPrepareCandidateBody pFill pScatter pComplement) a b t ready final := by
  unfold selectorGoodPrepareCandidateBody at h ⊢
  cases h with | seq hFirst hRest =>
  obtain ⟨r₁,hFillTrack,hFlags⟩ := oracleLightFillCall_initialized hFill hFirst
    (by simp [OracleNativeExpressionReads])
  cases hFirst with | call hSafe hCode hD hRun =>
  cases hRest with | seq hSecond hThird =>
  obtain ⟨r₂,hScatterTrack⟩ := oracleLightScatterCall_initialized hScatter hSecond
    (by simp [OracleNativeExpressionReads])
    (by
      intro i hi hj
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hSites i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  cases hSecond with | call hSafe' hCode' hD' hRun' =>
  cases hThird with | call hSafe'' hCode'' hD'' hRun'' =>
  rw [hComplement,Option.some.injEq] at hCode''
  cases hCode''
  obtain ⟨final,hComplementTrack,_⟩ := oracleLightGoodCatalogComplement_initialized
    (ready := r₂) hRun'' (by simp [frame,Expr.val,Function.update_of_ne])
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hFlags i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hPowers i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  exact ⟨final,.seq hFillTrack (.seq hScatterTrack (.call hSafe''
    (by simp [OracleNativeExpressionReads]) hComplement hD'' hComplementTrack))⟩

set_option maxHeartbeats 2000000 in
/-- The concrete candidate tester reads only initialized cells when the matrices, the
selected sites, the powers and its whole scratch are live. -/
theorem pcCandidateTest_initialized
    {lim : Limits} {P : Program} {d t pPrepare pTest pFill pScatter pComplement pRestrict pRow
      pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd m k srcLeft srcRight sites powers fr
      omitted work scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k)
    (pick : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, pick i = j)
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
    (hOm : omitted = fr+(m+k)) (hWk : work = omitted+(m+k))
    (hSc : scratch = work+(m+k)*(m+k)+(m+k))
    (hA : ∀ i j, μ (srcLeft+i.val*(m+k)+j.val) = ((M.1 i j).val : ℤ))
    (_hB : ∀ i j, μ (srcRight+i.val*(m+k)+j.val) = ((M.2 i j).val : ℤ))
    (hPick : ∀ i : Fin m, μ (sites+i.val) = ((pick i).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hLeftLive : oracleLightDenseSpan ready srcLeft (m*(m+k) : ℕ))
    (hRightLive : oracleLightDenseSpan ready srcRight (k*(m+k) : ℕ))
    (hSitesLive : oracleLightDenseSpan ready sites m)
    (hPowLive : oracleLightDenseSpan ready powers (m+k : ℕ))
    (hScrLive : oracleLightDenseSpan ready fr (selectorGoodCandidateScratch (m+k) : ℕ))
    (h : Exec lim P d (selectorGoodCandidateTestBody pPrepare pTest)
      ⟨frame [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCandidateTestBody pPrepare pTest)
      ⟨frame [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch],μ⟩ out t ready final := by
  subst hOm hWk hSc
  let n := m+k
  have hScratchSpace : fr+n+n+n*n+n+n ≤ lim.space := by
    unfold selectorGoodCandidateScratch at hRoom; dsimp [n]; nlinarith
  have hM : m ≤ n := by dsimp [n]; omega
  have hK : k ≤ n := by dsimp [n]; omega
  have hM2 : m*m ≤ n*n := Nat.mul_le_mul hM hM
  have hK2 : k*k ≤ n*n := Nat.mul_le_mul hK hK
  have hN : (n : ℤ) ≤ lim.word := by
    have : n < 2^n := Nat.lt_two_pow_self
    have : ((n : ℕ) : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast this.le
    exact this.trans hWord
  have hScr (a len : ℕ) (ha : fr ≤ a) (hl : a+len ≤ fr+n+n+n*n+n+n) :
      oracleLightDenseSpan ready a len :=
    pcDenseSpan_sub hScrLive ha (by unfold selectorGoodCandidateScratch; dsimp [n] at hl ⊢; nlinarith)
  unfold selectorGoodCandidateTestBody at h ⊢
  cases h with | seq hPrep hRest =>
  cases hPrep with | @call _ _ prepared _ _ _ _ tP hSafe hCode hD hRun =>
  rw [hPrepare,Option.some.injEq] at hCode
  cases hCode
  have hRunP : Exec lim P (d+1) (selectorGoodPrepareCandidateBody pFill pScatter pComplement)
      ⟨frame [sites,m,fr,((m+k : ℕ) : ℤ),((fr+(m+k) : ℕ) : ℤ),powers],μ⟩ prepared tP := by
    simpa [frame,Expr.val,Op.eval] using hRun
  obtain ⟨r₁,hPrepTrack⟩ := pcPrepare_initialized (ready := ready) hFill hScatter hComplement
    (by simpa [frame] using hSitesLive) (by simpa [frame] using hPowLive) hRunP
  -- prepare semantics
  let rank (i : ℕ) := if hi : i < m then (pick ⟨i,hi⟩).val else 0
  have hRank (i : ℕ) (hi : i < m) : rank i < m+k ∧ μ (sites+i) = (rank i : ℤ) := by
    simp only [rank,dif_pos hi]
    exact ⟨(pick ⟨i,hi⟩).isLt,hPick ⟨i,hi⟩⟩
  have hMem (j : Fin (m+k)) : j ∈ s.val ↔ ∃ i < m, rank i = j.val := by
    rw [hSelected]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,by simp [rank,i.isLt]⟩
    · rintro ⟨i,hi,heq⟩
      exact ⟨⟨i,hi⟩,Fin.ext (by simpa [rank,hi] using heq)⟩
  have hPrepMeets := selectorGoodPrepareCandidate_meets (d := d+1) (dst := fr+(m+k)) (flags := fr)
    (μ := μ) s rank hPrepare hFill hScatter hComplement
    (by omega) hSpace hWord hOne (by omega) (by omega) (by omega) (by omega)
    (Or.inr hSites) (Or.inr hPowers) (Or.inl le_rfl) (Or.inl (by omega))
    hRank hMem hPow
  have hPrepPost := pcMeets_post hPrepMeets hPrepare hRunP
  obtain ⟨_,hOmitVals,hPrepFrame⟩ := hPrepPost
  have hOmitLen := selectorGoodOmittedPrefix_length s
  have hKeepP (z : ℕ) (hz : z < fr) : prepared.mem z = μ z :=
    hPrepFrame z ⟨Or.inl hz,Or.inl (by omega)⟩
  -- left restriction test
  cases hRest with | seq hLeftCall hBranch =>
  cases hLeftCall with | @call _ _ lefted _ _ _ _ tL hSafeL hCodeL hDL hRunL =>
  rw [hTest,Option.some.injEq] at hCodeL
  cases hCodeL
  have hRunL' : Exec lim P (d+1) (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [srcLeft,((m+k : ℕ) : ℤ),m,sites,((fr+(m+k)+(m+k) : ℕ) : ℤ),
        ((fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k) : ℕ) : ℤ)],prepared.mem⟩ lefted tL := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRunL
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
  have hLoadedL (i : Fin m) (j : Fin n) :
      prepared.mem (srcLeft+i.val*n+j.val) = ((M.1 i j).val : ℤ) :=
    (hKeepP _ (hLeftIndex i j)).trans (hA i j)
  have hReadL (i : Fin m) : prepared.mem (sites+i.val) = ((pick i).val : ℤ) :=
    (hKeepP _ (by have := i.isLt; omega)).trans (hPick i)
  obtain ⟨r₂,hLeftTrack⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r₁)
    hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRunL'
    (pcDenseSpan_mono (by simpa [Nat.mul_comm] using hLeftLive) hPrepTrack.keeps)
    (pcDenseSpan_mono hSitesLive hPrepTrack.keeps) (by omega)
    (by
      intro i hi
      have := hReadL ⟨i,hi⟩
      simp only at this
      rw [this]
      exact ⟨by positivity,by exact_mod_cast (pick ⟨i,hi⟩).isLt⟩)
  have hLeftMeets := selectorGoodRestrictionTest_meets (d := d+1) M.1 pick hTest hRestrict hRow hDet
    hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hOne hN
    (hLeft.trans (by omega)) (dst := fr+(m+k)+(m+k)) (scratch := fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k))
    (by dsimp [n] at hScratchSpace; nlinarith) (hSites.trans (by omega))
    (by dsimp [n] at hScratchSpace; nlinarith)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by dsimp [n] at hM2; nlinarith))
    hLoadedL hReadL
  have hLeftPost := pcMeets_post hLeftMeets hTest hRunL'
  obtain ⟨_,hLeftFrame⟩ := hLeftPost
  have hCallP := OracleNativeInitializedExec.call (x := 10) hSafe (by simp [OracleNativeExpressionReads])
    hPrepare hD (by simpa [frame,Expr.val,Op.eval] using hPrepTrack)
  have hCallL := OracleNativeInitializedExec.call (x := 11) hSafeL (by simp [OracleNativeExpressionReads])
    hTest hDL (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hLeftTrack)
  cases hBranch with
  | iteFalse hc hh hElse =>
    cases hElse with | set hs =>
    exact ⟨r₂,.seq hCallP (.seq hCallL (.iteFalse hc hh ⟨trivial,trivial⟩ (.set hs trivial)))⟩
  | iteTrue hc hh hThen =>
    cases hThen with | seq hRightCall hLast =>
    cases hRightCall with | @call _ _ righted _ _ _ _ tR hSafeR hCodeR hDR hRunR =>
    rw [hTest,Option.some.injEq] at hCodeR
    cases hCodeR
    have hRunR' : Exec lim P (d+1) (selectorGoodRestrictionTestBody pRestrict pDet)
        ⟨frame [srcRight,((m+k : ℕ) : ℤ),k,((fr+(m+k) : ℕ) : ℤ),((fr+(m+k)+(m+k) : ℕ) : ℤ),
          ((fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k) : ℕ) : ℤ)],lefted.mem⟩ righted tR := by
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRunR
    obtain ⟨r₃,hRightTrack⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r₂)
      hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRunR'
      (pcDenseSpan_mono (by simpa [Nat.mul_comm] using hRightLive)
        (hPrepTrack.keeps.trans hLeftTrack.keeps))
      (pcDenseSpan_mono (hScr _ _ (by omega) (by omega)) (hPrepTrack.keeps.trans hLeftTrack.keeps))
      (by omega)
      (by
        intro i hi
        have hl : i < (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length := by
          rw [hOmitLen]; exact hi
        have hKeep : lefted.mem (fr+(m+k)+i) = prepared.mem (fr+(m+k)+i) :=
          hLeftFrame _ ⟨Or.inl (by omega),Or.inl (by omega)⟩
        rw [hKeep,hOmitVals i hl]
        have hmem := List.getElem_mem hl
        have hlt := List.mem_range.mp (List.mem_filter.mp hmem).1
        exact ⟨by positivity,by exact_mod_cast hlt⟩)
    have hCallR := OracleNativeInitializedExec.call (x := 11) hSafeR (by simp [OracleNativeExpressionReads])
      hTest hDR (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRightTrack)
    refine ⟨r₃,?_⟩
    cases hLast with
    | iteTrue hc' hh' hs' =>
      cases hs' with | set hs =>
      exact .seq hCallP (.seq hCallL (.iteTrue hc hh ⟨trivial,trivial⟩
        (.seq hCallR (.iteTrue hc' hh' ⟨trivial,trivial⟩ (.set hs trivial)))))
    | iteFalse hc' hh' hs' =>
      cases hs' with | set hs =>
      exact .seq hCallP (.seq hCallL (.iteTrue hc hh ⟨trivial,trivial⟩
        (.seq hCallR (.iteFalse hc' hh' ⟨trivial,trivial⟩ (.set hs trivial)))))

/-- Variant of `oracleLightGoodCatalogInitVisitSubsets_initialized` whose loop premise sees
the memory produced by the actual suffix call. -/
theorem pcInitVisit_initialized
    {lim : Limits} {P : Program} {d t pInit pLoop pVisit pStep : ℕ}
    {a b : State} {ready : Set ℤ} (R : (ℕ → ℤ) → Prop)
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (h : Exec lim P d (selectorInitVisitSubsetsBody pInit pLoop) a b t)
    (hSuffix : ∀ mid steps, Exec lim P (d+1) selectorSubsetSuffixBody
      ⟨frame [a.loc 0,a.loc 2,0],a.mem⟩ mid steps → R mid.mem)
    (hRunLoop : ∀ mem (next : Set ℤ) (stop : State) steps, ready ⊆ next → R mem →
      Exec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps next final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorInitVisitSubsetsBody pInit pLoop)
      a b t ready final := by
  unfold selectorInitVisitSubsetsBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafe hCode hDepth hRun =>
  rw [hInit,Option.some.injEq] at hCode
  cases hCode
  have hR := hSuffix _ _ (by simpa [Expr.val] using hRun)
  obtain ⟨mid,hTrack,_⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := ready) hRun
  cases hSecond with | call hSafe' hCode' hDepth' hExec =>
  rw [hLoop,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack'⟩ := hRunLoop _ mid _ _ hTrack.keeps hR
    (by simpa [Expr.val,Function.update_of_ne] using hExec)
  refine ⟨final,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hInit hDepth hTrack)
    (.call hSafe' (by simp [OracleNativeExpressionReads]) hLoop hDepth' ?_)⟩
  simpa [Expr.val,Function.update_of_ne] using hTrack'

/-- The visitor's current subset as an embedding (a copy of the private
`selectorGoodVisitorPick`). -/
noncomputable def pcVisitorPick (m k j : ℕ) : Fin m ↪ Fin (m+k) :=
  (SelectorSubset.embeddingEquiv (m+k) m (selectorSubsetSequence (Nat.le_add_right _ _) j)).toEmbedding

theorem pcVisitorPick_val {m k j : ℕ} (i : Fin m) :
    (pcVisitorPick m k j i).val =
      (selectorSubsetSequence (Nat.le_add_right m k) j).coords i.val := by
  rw [SelectorSubset.coords,dif_pos i.isLt]
  rfl

theorem pcVisitorPick_mem {m k j : ℕ} (hj : j < (m+k).choose m) (i : Fin (m+k)) :
    i ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔ ∃ r : Fin m, pcVisitorPick m k j r = i := by
  rw [selectorGoodLocatorRank_mem (Nat.le_add_right m k) hj]
  constructor
  · rintro ⟨r,hr,heq⟩
    exact ⟨⟨r,hr⟩,Fin.ext ((pcVisitorPick_val ⟨r,hr⟩).trans heq)⟩
  · rintro ⟨r,hr⟩
    exact ⟨r.val,r.isLt,(pcVisitorPick_val r).symm.trans (congrArg Fin.val hr)⟩

theorem pcCatalogPrefix_length_le (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length ≤ j := by
  rw [selectorGoodCatalogPrefix_length]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

/-! ## The scan environment -/

/-- Layout, values and live cells of one concrete catalog scan, with base memory `ν`. -/
structure PCScanEnv (lim : Limits) {m k : ℕ} (M : BinaryLocatorMatrixPair m k)
    (srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch : ℕ)
    (ν : ℕ → ℤ) (ready : Set ℤ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  small : 17 ≤ lim.word
  word : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word
  leftLe : srcLeft+m*(m+k) ≤ sites
  rightLe : srcRight+k*(m+k) ≤ sites
  powLe : powers+(m+k) ≤ sites
  ctxLe : ctx+18 ≤ sites
  hDst : dst = sites+m
  hCur : cursor = dst+(m+k).choose m
  hFr : fr = cursor+1
  hOm : omitted = fr+(m+k)
  hWk : work = omitted+(m+k)
  hSc : scratch = work+(m+k)*(m+k)+(m+k)
  room : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space
  A : ∀ i q, ν (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ)
  B : ∀ i q, ν (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ)
  pow : ∀ i < m+k, ν (powers+i) = ((2^i : ℕ) : ℤ)
  seg : Seg ν ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch]
  curField : ν (ctx+16) = (cursor : ℤ)
  dstField : ν (ctx+17) = (dst : ℤ)
  leftLive : oracleLightDenseSpan ready srcLeft (m*(m+k) : ℕ)
  rightLive : oracleLightDenseSpan ready srcRight (k*(m+k) : ℕ)
  powLive : oracleLightDenseSpan ready powers (m+k : ℕ)
  ctxLive : oracleLightDenseSpan ready ctx 18
  regionLive : oracleLightDenseSpan ready sites
    (m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k) : ℕ)

/-- Cells outside the coordinates, the tester scratch, the cursor and the tag buffer keep
their base values. -/
def PCStable (ν mem : ℕ → ℤ) (m k sites dst cursor fr : ℕ) : Prop :=
  ∀ x, Outside sites m x → Outside fr (selectorGoodCandidateScratch (m+k)) x → x ≠ cursor →
    Outside dst ((m+k).choose m) x → mem x = ν x

set_option maxHeartbeats 4000000 in
/-- One emit step of the scan: initialized, and it appends the tag of the current subset. -/
theorem pcScanEmit_initialized
    {lim : Limits} {P : Program} {entry D j m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {ν mem : ℕ → ℤ} {ready live : Set ℤ} {start stop : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch ν ready)
    (hDepth : D+8 < lim.depth) (hj : j < (m+k).choose m)
    (hStream : SelectorTagStream cursor dst
      (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) j) mem)
    (hStable : PCStable ν mem m k sites dst cursor fr)
    (hCoords : ∀ i < m, mem (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hLive : ready ⊆ live)
    (h0 : start.loc 0 = m) (h2 : start.loc 2 = sites) (h3 : start.loc 3 = ctx)
    (hMem : start.mem = mem)
    (h : Exec lim P D (.call L.emit [v 0,v 2,v 3] 5) start stop t) :
    ∃ next, OracleNativeInitializedExec lim P D (.call L.emit [v 0,v 2,v 3] 5) start stop t
        live next ∧ ready ⊆ next ∧
      SelectorTagStream cursor dst
        (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) stop.mem ∧
      PCStable ν stop.mem m k sites dst cursor fr ∧
      (∀ i < m, stop.mem (sites+i) =
        ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ)) := by
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,hA,hB,hPow,
    hSeg,hCurField,hDstField,hLeftLive,hRightLive,hPowLive,hCtxLive,hRegionLive⟩ := E
  subst hDst hCur hFr hOm hWk hSc
  set n := m+k with hn
  set cap := n.choose m with hcap
  set span := selectorGoodCandidateScratch n with hspan
  set tag := selectorGoodLocatorTag M with htag
  have hSpanN' : span = n*n+4*n := rfl
  have hn2 : n ≤ n*n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left n h)
  have hReg (a len : ℕ) (ha : sites ≤ a) (hl : a+len ≤ sites+m+cap+1+span) :
      oracleLightDenseSpan live a len :=
    pcDenseSpan_mono (pcDenseSpan_sub hRegionLive ha (by dsimp [cap,span,n] at hl ⊢; omega)) hLive
  -- the memory facts used by the tester
  have hKeep (x : ℕ) (hx : x < sites) : mem x = ν x :=
    hStable x (Or.inl hx) (Or.inl (by omega)) (by omega) (Or.inl (by omega))
  have hSrcIndex (rows src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ sites) :
      src+i.val*n+q.val < sites := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hA' (i : Fin m) (q : Fin n) : mem (srcLeft+i.val*n+q.val) = ((M.1 i q).val : ℤ) :=
    (hKeep _ (hSrcIndex _ _ i q hLeft)).trans (hA i q)
  have hB' (i : Fin k) (q : Fin n) : mem (srcRight+i.val*n+q.val) = ((M.2 i q).val : ℤ) :=
    (hKeep _ (hSrcIndex _ _ i q hRight)).trans (hB i q)
  have hPow' (i : ℕ) (hi : i < n) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (by omega)).trans (hPow i hi)
  have hContext : Seg mem ctx [srcLeft,srcRight,k,sites+m+cap+1,sites+m+cap+1+n,powers,
      sites+m+cap+1+n+n,sites+m+cap+1+n+n+n*n+n] := by
    apply hSeg.congr
    intro i hi
    exact hKeep _ (by change i < 8 at hi; omega)
  have h16 : mem (ctx+16) = ((sites+m+cap : ℕ) : ℤ) := (hKeep _ (by omega)).trans hCurField
  have h17 : mem (ctx+17) = ((sites+m : ℕ) : ℤ) := (hKeep _ (by omega)).trans hDstField
  -- the visitor specification
  have hVisitor := selectorGoodCatalogVisitor_rank_meets (d := D+2) (μ := mem) M L.tester hj
    (by omega) hSpace (by omega) hWord (hLeft.trans (by omega)) (hRight.trans (by omega))
    (by omega) (hPowers.trans (by omega)) hRoom (by omega) hA' hB' hCoords hPow' hContext
  have hCap : 0 < tag j → (selectorGoodCatalogPrefix tag j).length < cap :=
    fun _ => (pcCatalogPrefix_length_le tag j).trans_lt hj
  have hTagW : |tag j| ≤ lim.word := by
    let s := selectorGoodLocatorRank m k ⟨j,hj⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^n :=
      (walshWordIndex n (fun i => decide (i ∈ s.val))).isLt
    have hTag := (Nat.cast_le.mpr hBound).trans hWord
    unfold tag selectorGoodLocatorTag
    rw [dif_pos hj]
    change |if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0| ≤ lim.word
    cases hGood : binaryLocatorGood M s
    · simp
      omega
    · simp only [ite_true]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hTag
  have hEmitMeets := selectorEmitMaskTag_stream (lookupTime := selectorGoodCatalogVisitorTime m k)
    (d := D+1) (add := m) (innerPtr := sites) (capacity := cap) (cursor := sites+m+cap)
    (dst := sites+m) (scratch := sites+m+cap+1) (span := span)
    (selectorGoodCatalogPrefix tag j) (tag j) L.emitCode L.sinkCode
    (by omega) (by omega) (by omega) hCap (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by have := pcCatalogPrefix_length_le tag j; omega)) (Or.inl (by omega))
    h16 h17 hStream (by omega) (by omega) hSpace hSmall hTagW (by omega) hVisitor
  -- semantics of the actual call
  have hArgs : [v 0,v 2,v 3].map (·.val start) = [(m : ℤ),(sites : ℤ),(ctx : ℤ)] := by
    simp [Expr.val,h0,h2,h3]
  have hPost := oracleLightNativeCall_post (by rw [hArgs,hMem]; exact hEmitMeets) h
  obtain ⟨_,hStream',hFrame⟩ := hPost
  -- initialization
  cases h with | call hSafe hCode hD hRun =>
  rw [L.emitCode,Option.some.injEq] at hCode
  cases hCode
  rw [hArgs,hMem] at hRun
  obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogEmit_initialized (ready := live)
    (tag := tag j) (cursor := sites+m+cap) (dst := sites+m)
    (used := (selectorGoodCatalogPrefix tag j).length)
    L.tester.visitor L.sinkCode
    (by have := hCtxLive 16 (by omega) (by omega); exact hLive (by push_cast; exact this))
    (by have := hCtxLive 17 (by omega) (by omega); exact hLive (by push_cast; exact this))
    (by
      have := hReg (sites+m+cap) 1 (by omega) (by omega) 0 le_rfl (by omega)
      simpa using this)
    hRun (by
      intro mid steps hVis
      have hVisPost := pcMeets_post hVisitor L.tester.visitor hVis
      obtain ⟨hRet,hSame⟩ := hVisPost
      refine ⟨⟨hRet,?_,?_,?_⟩,?_⟩
      · rw [hSame _ (Or.inl (by omega)),h16]
      · rw [hSame _ (Or.inl (by omega)),h17]
      · rw [hSame _ (Or.inl (by omega)),hStream.1]
      · unfold selectorGoodCatalogVisitorBody at hVis
        exact oracleLightGoodCatalogVisitor_initialized L.tester.testerCode hContext
          (pcDenseSpan_mono hCtxLive hLive |> fun h => by
            intro i hi hl; exact h i hi (by omega)) hVis (by
            intro tstop tsteps hTest
            have hTest' : Exec lim P (D+3) (selectorGoodCandidateTestBody L.tester.prepare L.tester.test)
                ⟨frame [srcLeft,srcRight,m,k,sites,sites+m+cap+1,sites+m+cap+1+n,powers,
                  sites+m+cap+1+n+n,sites+m+cap+1+n+n+n*n+n],mem⟩ tstop tsteps := hTest
            exact pcCandidateTest_initialized M (selectorGoodLocatorRank m k ⟨j,hj⟩)
              (pcVisitorPick m k j) (pcVisitorPick_mem hj)
              L.tester.prepareCode L.tester.fillCode L.tester.scatterCode L.tester.complementCode
              L.tester.testCode L.tester.restrictCode L.tester.rowCode L.tester.determinantCode
              L.tester.stageCode L.tester.findCode L.tester.chooseSwapCode L.tester.swapCode
              L.tester.copyCode L.tester.eliminateCode L.tester.addRowCode (by omega) hSpace
              (by omega) hWord (hLeft.trans (by omega)) (hRight.trans (by omega)) (by omega)
              (hPowers.trans (by omega)) hRoom rfl rfl rfl hA' hB'
              (fun i => by rw [pcVisitorPick_val]; exact hCoords i.val i.isLt) hPow'
              (pcDenseSpan_mono hLeftLive hLive) (pcDenseSpan_mono hRightLive hLive)
              (hReg sites m le_rfl (by omega)) (pcDenseSpan_mono hPowLive hLive)
              (hReg (sites+m+cap+1) span (by omega) (by omega)) hTest'))
  refine ⟨next,?_,hLive.trans hTrack.keeps,?_,?_,?_⟩
  · refine .call hSafe (by simp [OracleNativeExpressionReads]) L.emitCode hD ?_
    rw [hArgs,hMem]
    exact hTrack
  · rwa [selectorGoodCatalogPrefix_succ]
  · intro x hp hScr hc hd
    refine (hFrame x hScr (fun _ => ⟨hc,?_⟩)).trans ?_
    · have := pcCatalogPrefix_length_le tag j
      change Outside (sites+m) cap x at hd
      unfold Outside at hd
      omega
    · exact hStable x hp hScr hc hd
  · intro i hi
    rw [hFrame _ (Or.inl (by omega)) (fun _ => ⟨by omega,by omega⟩)]
    exact hCoords i hi

set_option maxHeartbeats 2000000 in
/-- One subset step of the scan: initialized, and it advances the coordinates. -/
theorem pcScanStep_initialized
    {lim : Limits} {P : Program} {entry D j m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {ν : ℕ → ℤ} {ready live : Set ℤ} {start stop : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch ν ready)
    (hDepth : D+1 < lim.depth) (hj : j < (m+k).choose m)
    (hStream : SelectorTagStream cursor dst
      (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) start.mem)
    (hStable : PCStable ν start.mem m k sites dst cursor fr)
    (hCoords : ∀ i < m, start.mem (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hLive : ready ⊆ live)
    (h0 : start.loc 0 = m) (h1 : start.loc 1 = ((m+k : ℕ) : ℤ)) (h2 : start.loc 2 = sites)
    (h : Exec lim P D (.call L.step [v 0,v 1,v 2] 4) start stop t) :
    ∃ next, OracleNativeInitializedExec lim P D (.call L.step [v 0,v 1,v 2] 4) start stop t
        live next ∧ ready ⊆ next ∧
      (0 < stop.loc 4 → j+1 < (m+k).choose m) ∧
      SelectorTagStream cursor dst
        (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) stop.mem ∧
      PCStable ν stop.mem m k sites dst cursor fr ∧
      (j+1 < (m+k).choose m → ∀ i < m, stop.mem (sites+i) =
        ((selectorSubsetSequence (Nat.le_add_right m k) (j+1)).coords i : ℤ)) := by
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,_,_,_,
    _,_,_,_,_,_,_,hRegionLive⟩ := E
  subst hDst hCur hFr hOm hWk hSc
  have hkn : m ≤ m+k := Nat.le_add_right m k
  let a := (selectorSubsetSequence hkn j).coords
  have haFit : ∀ i < m, a i < m+k := fun i hi => (selectorSubsetSequence hkn j).coords_valid.1 i hi
  have hN : ((m+k : ℕ) : ℤ) ≤ lim.word := by
    have : m+k < 2^(m+k) := Nat.lt_two_pow_self
    have : ((m+k : ℕ) : ℤ) ≤ ((2^(m+k) : ℕ) : ℤ) := by exact_mod_cast this.le
    exact this.trans hWord
  have hScrRoom : sites+m+(m+k).choose m+1 ≤ lim.space := by
    have := hRoom; omega
  have hMeets := selectorSubsetStep_meets (d := D+1) (k := m) (n := m+k) (ptr := sites) (μ := start.mem)
    a L.stepCode L.pivotCode L.suffixCode hCoords haFit hkn (by omega) hN hSpace (by omega) (by omega)
  have hArgs : [v 0,v 1,v 2].map (·.val start) = [(m : ℤ),((m+k : ℕ) : ℤ),(sites : ℤ)] := by
    simp [Expr.val,h0,h1,h2]
  have hPost := oracleLightNativeCall_post (by rw [hArgs]; exact hMeets) h
  cases h with | call hSafe hCode hD hRun =>
  rw [L.stepCode,Option.some.injEq] at hCode
  cases hCode
  rw [hArgs] at hRun
  obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := live) a
    L.pivotCode L.suffixCode hCoords haFit hkn (by omega) hN hSpace (by omega)
    (pcDenseSpan_mono (pcDenseSpan_sub hRegionLive le_rfl (by omega)) hLive) hRun
  refine ⟨next,.call hSafe (by simp [OracleNativeExpressionReads]) L.stepCode hD
    (by rw [hArgs]; exact hTrack),hLive.trans hTrack.keeps,?_⟩
  have hStop := selectorSubsetSequence_stop hkn hj
  simp only [Function.update_self] at hPost ⊢
  change (if selectorSubsetPivot a (m+k) m m = 0 then _ else _) at hPost
  by_cases hp : selectorSubsetPivot a (m+k) m m = 0
  · simp only [hp,↓reduceIte] at hPost
    obtain ⟨hRet,hSame⟩ := hPost
    refine ⟨fun hpos => by omega,?_,?_,?_⟩
    · rw [hSame]; exact hStream
    · rw [hSame]; exact hStable
    · intro hlt; exact absurd hlt (hStop.mp hp)
  · simp only [hp,↓reduceIte] at hPost
    obtain ⟨hRet,hNew,hSame⟩ := hPost
    have hNext : j+1 < (m+k).choose m := by
      by_contra hc; exact hp (hStop.mpr hc)
    have hLen := (pcCatalogPrefix_length_le (selectorGoodLocatorTag M) (j+1))
    refine ⟨fun _ => hNext,?_,?_,?_⟩
    · exact selectorTagStream_preserved hStream hSame (Or.inr (by omega)) (Or.inr (by omega))
    · intro x hx hs hc hd
      rw [hSame x hx]
      exact hStable x hx hs hc hd
    · intro _ i hi
      rw [hNew i hi,selectorSubsetSequence_step hkn hj hi]
      simp only [a,hp,false_or]

set_option maxHeartbeats 4000000 in
/-- The concrete good-catalog scan (`selectorGoodCatalogConcrete_meets`) reads only
initialized cells. -/
theorem pcCatalogScan_initialized
    {lim : Limits} {P : Program} {entry d m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {μ : ℕ → ℤ} {ready : Set ℤ} {out : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch μ ready)
    (hDepth : d+10 < lim.depth)
    (h : Exec lim P d (selectorBuildGoodCatalogBody L.visit)
      ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx,cursor],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorBuildGoodCatalogBody L.visit)
      ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx,cursor],μ⟩ out t ready final := by
  have E' := E
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,_,_,_,
    _,_,_,_,_,_,_,hRegionLive⟩ := E'
  have hkn : m ≤ m+k := Nat.le_add_right m k
  let cap := (m+k).choose m
  let tag := selectorGoodLocatorTag M
  let seed := Function.update μ cursor 0
  have hCapPos : 0 < cap := Nat.choose_pos hkn
  have hCurLive : (cursor : ℤ) ∈ ready := by
    have := hRegionLive (cursor-sites) (by omega) (by omega)
    convert this using 1; omega
  -- the loop invariants
  let Inv : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j ≤ cap,
    (0 < st.loc 4 → j < cap) ∧
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag j) st.mem ∧
    PCStable μ st.mem m k sites dst cursor fr ∧
    (j < cap → ∀ i < m, st.mem (sites+i) = ((selectorSubsetSequence hkn j).coords i : ℤ))
  let Seen : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j < cap,
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag (j+1)) st.mem ∧
    PCStable μ st.mem m k sites dst cursor fr ∧
    (∀ i < m, st.mem (sites+i) = ((selectorSubsetSequence hkn j).coords i : ℤ))
  have hLoopRun : ∀ (mem : ℕ → ℤ) (next : Set ℤ) (stop : State) steps, ready ⊆ next →
      (∀ i < m, mem (sites+i) = (i : ℤ)) ∧ SameOutside seed mem sites m →
      Exec lim P (d+2) (selectorVisitSubsetsBody L.emit L.step)
        ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (selectorVisitSubsetsBody L.emit L.step)
        ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx],mem⟩ stop steps next final := by
    intro mem next stop steps hNext ⟨hFirst,hSame⟩ hRun
    have hl0 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 0 = m := rfl
    have hl1 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 1 = ((m+k : ℕ) : ℤ) := rfl
    have hl2 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 2 = sites := rfl
    have hl3 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 3 = ctx := rfl
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogVisitSubsets_initialized Inv Seen hRun
      (by
        refine ⟨hNext,0,Nat.zero_le _,fun _ => hCapPos,⟨?_,by simp [selectorGoodCatalogPrefix]⟩,?_,?_⟩
        · change mem cursor = _
          rw [hSame cursor (Or.inr (by omega))]
          simp [seed,selectorGoodCatalogPrefix]
        · intro x hx _ hc _
          change mem x = μ x
          rw [hSame x hx]
          exact Function.update_of_ne hc ..
        · intro _ i hi
          change mem (sites+i) = _
          rw [hFirst i hi,selectorSubsetSequence_first hkn i hi])
      (by
        intro work start stp live hLoc hPos hInv hCall
        obtain ⟨hReady,j,hjle,hjlt,hStream,hStable,hCoords⟩ := hInv
        have hj := hjlt hPos
        obtain ⟨nx,hT,hR,hS,hSt,hC⟩ := pcScanEmit_initialized (D := d+2) (j := j) L E (by omega) hj
          hStream hStable (hCoords hj) hReady
          ((hLoc 0 (by decide)).trans hl0) ((hLoc 2 (by decide)).trans hl2)
          ((hLoc 3 (by decide)).trans hl3) rfl hCall
        exact ⟨nx,hT,hR,j,hj,hS,hSt,hC⟩)
      (by
        intro work start stp live hLoc hSeen hCall
        obtain ⟨hReady,j,hj,hStream,hStable,hCoords⟩ := hSeen
        obtain ⟨nx,hT,hR,hFlag,hS,hSt,hC⟩ := pcScanStep_initialized (D := d+2) (j := j) L E
          (by omega) hj hStream hStable hCoords hReady
          ((hLoc 0 (by decide)).trans hl0) ((hLoc 1 (by decide)).trans hl1)
          ((hLoc 2 (by decide)).trans hl2) hCall
        exact ⟨nx,hT,hR,j+1,hj,hFlag,hS,hSt,hC⟩)
    exact ⟨final,hTrack⟩
  obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogBuild_initialized (Q := fun _ _ => True)
    L.visitCode h (by
      intro stop steps hRun
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast] at hRun ⊢
      obtain ⟨final,hT⟩ := pcInitVisit_initialized (ready := insert (cursor : ℤ) ready)
        (fun mem => (∀ i < m, mem (sites+i) = (i : ℤ)) ∧ SameOutside seed mem sites m)
        L.initCode L.loopCode hRun
        (by
          intro mid steps hSuf
          have hSufMeets := selectorSubsetSuffix_meets (d := d+2) (len := m) (ptr := sites) (first := 0)
            (μ := seed) L.initCode (by omega) (by
              have : m < 2^(m+k) := (Nat.lt_two_pow_self).trans_le' (by omega)
              have : ((m : ℕ) : ℤ) ≤ ((2^(m+k) : ℕ) : ℤ) := by exact_mod_cast this.le
              simpa using this.trans hWord) hSpace (by omega)
          have hPost := pcMeets_post hSufMeets L.initCode (by simpa [frame] using hSuf)
          exact ⟨fun i hi => by simpa using hPost.2.1 i hi,hPost.2.2⟩)
        (by
          intro mem next stop steps hNext hR hExec
          exact hLoopRun mem next stop steps ((Set.subset_insert _ _).trans hNext) hR
            (by simpa [frame] using hExec))
      exact ⟨final,by simpa [frame] using hT,trivial⟩)
  exact ⟨final,hTrack⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BankBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the run of the bank body (generic in the callees)

`l2wbBody_iends`: an initialized run of `l2wbBody` from the frame `[0,r,fr]`, given the plan
header words at `r+1`, `r+2` and callbacks for the alloc and fill procedures. The callees'
postconditions stay abstract (`RA`, `RF`); `FrontierL2_Build_Bank.lean` instantiates them.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- The bank body (frame `[0,r,fr]`; locals `len, bt, lay, B, e, f`). -/
def l2wbBody (pCopy pAlloc pFill : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;;
  .set 4 ((v 2 +' k 5) +' k 8 *' v 3) ;;
  .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;;
  .store (v 2 +' k 1) (v 2 +' k 5) ;;
  .store (v 2 +' k 2) (v 3) ;;
  .store (v 2 +' k 3) (v 5) ;;
  .store (v 2 +' k 4) (v 6) ;;
  .call pCopy [M (v 1 +' k 1), v 2 +' k 5, k 8 *' v 3] 7 ;;
  .call pAlloc [v 1, v 4] 7 ;;
  .call pFill [v 1, v 4, v 7] 8 ;;
  .store (v 2) (v 8) ;;
  .store (v 8) (v 8 +' k 5) ;;
  .store (v 8 +' k 1) (v 2) ;;
  .store (v 8 +' k 2) (v 4) ;;
  .store (v 8 +' k 3) (v 5) ;;
  .store (v 8 +' k 4) (v 6) ;;
  .set 0 (v 8)

/-- The memory after the header stores and the table copy. -/
def L2WBCopied (mem : ℕ → ℤ) (live : Set ℤ) (fr tab len lay B : ℕ) (μ : ℕ → ℤ) (live' : Set ℤ) :
    Prop :=
  live ⊆ live' ∧ (∀ z, (z < fr ∨ fr+5+8*len ≤ z) → μ z = mem z) ∧
  μ (fr+1) = ((fr+5 : ℕ) : ℤ) ∧ μ (fr+2) = (len : ℤ) ∧ μ (fr+3) = (lay : ℤ) ∧ μ (fr+4) = (B : ℤ) ∧
  (∀ i < 8*len, μ (fr+5+i) = mem (tab+i)) ∧
  ((fr+1 : ℕ) : ℤ) ∈ live' ∧ ((fr+2 : ℕ) : ℤ) ∈ live' ∧ ((fr+3 : ℕ) : ℤ) ∈ live' ∧
  ((fr+4 : ℕ) : ℤ) ∈ live' ∧ oracleLightDenseSpan live' (fr+5) (8*len)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wb_gives_var (l : List ℤ) (μ : ℕ → ℤ) (i : ℕ) (z : ℤ) (h : l.getD i 0 = z) :
    (v i).Gives lim ⟨frame l, μ⟩ z := ⟨trivial, by simpa [Expr.val, frame] using h⟩

set_option maxHeartbeats 8000000 in
theorem l2wbBody_iends {pCopy pAlloc pFill : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr tab len lay B e keep scr TA TF : ℕ}
    {RA RF : (ℕ → ℤ) → Set ℤ → Prop}
    (hCopy : P[pCopy]? = some copyBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hm1 : mem (r+1) = (tab : ℤ)) (hm2 : mem (r+2) = (len : ℤ))
    (hm3 : mem (r+3) = (lay : ℤ)) (hm4 : mem (r+4) = (B : ℤ))
    (hl1 : ((r+1 : ℕ) : ℤ) ∈ live) (hl2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (hl3 : ((r+3 : ℕ) : ℤ) ∈ live) (hl4 : ((r+4 : ℕ) : ℤ) ∈ live)
    (hr : r+5 ≤ fr) (htab : tab+8*len ≤ fr) (hspT : oracleLightDenseSpan live tab (8*len))
    (he : fr+5+8*len ≤ e) (hkeep : keep ≤ e) (hspace : e+scr+5 ≤ lim.space)
    (hA : ∀ μ₂ live₂, L2WBCopied mem live fr tab len lay B μ₂ live₂ →
      IMeets lim P pAlloc (d+1) [(r : ℤ),((fr+5+8*len : ℕ) : ℤ)] μ₂ live₂ TA fun ret μ₃ live₃ =>
        ret = (e : ℤ) ∧ live₂ ⊆ live₃ ∧
        (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) ∧ RA μ₃ live₃)
    (hF : ∀ μ₂ live₂ μ₃ live₃, L2WBCopied mem live fr tab len lay B μ₂ live₂ → live₂ ⊆ live₃ →
      (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) → RA μ₃ live₃ →
      IMeets lim P pFill (d+1) [(r : ℤ),((fr+5+8*len : ℕ) : ℤ),(e : ℤ)] μ₃ live₃ TF fun ret μ₄ live₄ =>
        ∃ f : ℕ, ret = (f : ℤ) ∧ e ≤ f ∧ f ≤ e+scr ∧ live₃ ⊆ live₄ ∧
          (∀ z < keep, μ₄ z = μ₃ z) ∧ RF μ₄ live₄) :
    IEnds lim P d (l2wbBody pCopy pAlloc pFill) ⟨frame [0,(r : ℤ),(fr : ℤ)], mem⟩ live
      (150+128*len+TA+TF) fun σ' live' =>
        ∃ (f : ℕ) (μ₂ μ₃ μ₄ : ℕ → ℤ) (live₂ live₃ live₄ : Set ℤ),
          σ'.loc 0 = (f : ℤ) ∧ e ≤ f ∧ f ≤ e+scr ∧
          L2WBCopied mem live fr tab len lay B μ₂ live₂ ∧ live₂ ⊆ live₃ ∧
          (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) ∧ RA μ₃ live₃ ∧
          live₃ ⊆ live₄ ∧ (∀ z < keep, μ₄ z = μ₃ z) ∧ RF μ₄ live₄ ∧
          σ'.mem = Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update μ₄
            fr (f : ℤ)) f ((f+5 : ℕ) : ℤ)) (f+1) (fr : ℤ)) (f+2) ((fr+5+8*len : ℕ) : ℤ))
            (f+3) (lay : ℤ)) (f+4) (B : ℤ) ∧
          live' = insert ((f+4 : ℕ) : ℤ) (insert ((f+3 : ℕ) : ℤ) (insert ((f+2 : ℕ) : ℤ)
            (insert ((f+1 : ℕ) : ℤ) (insert (f : ℤ) (insert (fr : ℤ) live₄))))) := by
  have hfr : fr+5+8*len+5 ≤ lim.space := by omega
  have hspw (z : ℕ) (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hl1' : (r : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hl2' : (r : ℤ)+2 ∈ live := by exact_mod_cast hl2
  have hl3' : (r : ℤ)+3 ∈ live := by exact_mod_cast hl3
  have hl4' : (r : ℤ)+4 ∈ live := by exact_mod_cast hl4
  have hm2' : mem ((r : ℤ)+2).toNat = (len : ℤ) := by
    rw [show ((r : ℤ)+2).toNat = r+2 by omega]; exact hm2
  have hm3' : mem ((r : ℤ)+3).toNat = (lay : ℤ) := by
    rw [show ((r : ℤ)+3).toNat = r+3 by omega]; exact hm3
  have hm4' : mem ((r : ℤ)+4).toNat = (B : ℤ) := by
    rw [show ((r : ℤ)+4).toNat = r+4 by omega]; exact hm4
  unfold l2wbBody
  -- v3 := len
  refine IEnds.setToThen (len : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm2']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl2']
  -- v4 := bt
  refine IEnds.setToThen ((fr+5+8*len : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  -- v5 := lay, v6 := B
  refine IEnds.setToThen (lay : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm3']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl3']
  refine IEnds.setToThen (B : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm4']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl4']
  -- the new header
  refine IEnds.storeToThen (fr+1) ((fr+5 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+2) (len : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+3) (lay : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+4) (B : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  -- copy the job table
  set μ₁ := Function.update (Function.update (Function.update (Function.update mem (fr+1)
    ((fr+5 : ℕ) : ℤ)) (fr+2) (len : ℤ)) (fr+3) (lay : ℤ)) (fr+4) (B : ℤ) with hμ₁
  have hμ₁o : ∀ z, (z < fr ∨ fr+5 ≤ z) → μ₁ z = mem z := by
    intro z hz
    rw [hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  have hmU : μ₁ ((r : ℤ)+1).toNat = (tab : ℤ) := by
    rw [show ((r : ℤ)+1).toNat = r+1 by omega,hμ₁o _ (Or.inl (by omega))]
    exact hm1
  have hlU : oracleLightDenseSpan (insert ((fr+4 : ℕ) : ℤ) (insert ((fr+3 : ℕ) : ℤ)
      (insert ((fr+2 : ℕ) : ℤ) (insert ((fr+1 : ℕ) : ℤ) live)))) tab (8*len) :=
    fun i h1 h2 => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hspT i h1 h2))))
  refine IEnds.callToThen (copy_imeets (d := d+1) (src := tab) (dst := fr+5) (n := 8*len) hCopy hsw
    (by omega) (by omega) (Or.inl (by omega)) (by exact_mod_cast hlU)) ⟨?_,?_⟩ ?_ hd
    (by simp [Expr.cost,copyTime]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side [hmU]
  · simp only [List.map_cons,List.map_nil]
    have := hmU
    simp [Expr.val,Op.eval,frame,setLocal] at this ⊢
    exact this
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl1']
  rintro ret₁ μ₂ live₂ ⟨hc1,hc2,hc3,hc4⟩
  have hCop : L2WBCopied mem live fr tab len lay B μ₂ live₂ := by
    have ins : ∀ z ∈ live, z ∈ live₂ := fun z hz => hc3 (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))))
    refine ⟨ins,fun z hz => ?_,?_,?_,?_,?_,fun i hi => ?_,hc3 (by simp),hc3 (by simp),
      hc3 (by simp),hc3 (by simp),by exact_mod_cast hc4⟩
    · rw [hc2 z (by omega),hμ₁o z (by omega)]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_self]
    · rw [hc1 i hi,hμ₁o _ (Or.inl (by omega))]
  -- alloc
  refine IEnds.callToThen (hA μ₂ live₂ hCop) ⟨?_,?_⟩ ?_ hd (by simp [Expr.cost]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₃ live₃ ⟨rfl,ha1,ha2,ha3⟩
  -- fill
  refine IEnds.callToThen (hF μ₂ live₂ μ₃ live₃ hCop ha1 ha2 ha3) ⟨?_,?_⟩ ?_ hd
    (by simp [Expr.cost]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₄ live₄ ⟨f,rfl,hf1,hf2,hf3,hf4,hf5⟩
  -- the record
  refine IEnds.storeToThen fr (f : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen f ((f+5 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+1) (fr : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+2) ((fr+5+8*len : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+3) (lay : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+4) (B : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.setTo (f : ℤ) ?_ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  exact ⟨f,μ₂,μ₃,μ₄,live₂,live₃,live₄,by simp [frame,setLocal],hf1,hf2,hCop,ha1,ha2,ha3,hf3,hf4,
    hf5,rfl,rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKDirRadix` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: a word radix sort (`np` stable counting passes)

`l2bkRadixBody np pc pp` from `[n, key, stride, cnt, nb, perm]`: write the identity at `perm`, then
for `t < np` one stable counting pass (`radixPass`, library) by the digit at `key+i·stride+t`
(digits `< nb`). The list at `perm` ends sorted by `Σ_{t<np} dig i t · nb^t`: offset `np-1` is
the most significant digit. Generalizes `selectorGoodCatalogRadixBody` (binary digits).
-/

namespace APSPResearch
open Light ThreeSumApsp

def l2bkRadixBody (np pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (k np) (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) ;;
  .set 0 (k 0)

def l2bkRadixTime (n np nb : ℕ) : ℕ := 24*n+np*(84*n+58*nb+215)+60

/-- The code of item `i` after the passes `< p`. -/
def l2bkCode (dig : ℕ → ℕ → ℕ) (nb p i : ℕ) : ℕ := ∑ t ∈ Finset.range p, dig i t*nb^t

theorem l2bkCode_lt {dig : ℕ → ℕ → ℕ} {nb i : ℕ} (h : ∀ t, dig i t < nb) (p : ℕ) :
    l2bkCode dig nb p i < nb^p := by
  induction p with
  | zero => simp [l2bkCode]
  | succ p ih =>
    unfold l2bkCode at ih ⊢
    rw [Finset.sum_range_succ,pow_succ]
    have := Nat.mul_le_mul_right (nb^p) (Nat.succ_le_of_lt (h p))
    rw [Nat.succ_mul] at this
    have : nb^p*nb = nb*nb^p := Nat.mul_comm _ _
    nlinarith

set_option maxHeartbeats 2400000 in
theorem l2bkRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (l2bkRadixBody np pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb) :
    Meets lim P entry d [n,key,stride,cnt,nb,perm] μ (l2bkRadixTime n np nb)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN out perm π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·) ∧
        (∀ z < perm, out z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → out z = μ z) := by
  let dg (i t : ℕ) : ℕ := if t < np then dig i t else 0
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN mem perm π ∧
    (π.map (l2bkCode dg nb j)).Pairwise (· ≤ ·) ∧
    (∀ z < perm, mem z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → mem z = μ z
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hKeyW : (key : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hNbW : (nb : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold l2bkRadixBody l2bkRadixTime
  let input : List ℤ := [n,key,stride,cnt,nb,perm,n]
  refine Ends.pieceThen (T₁ := 24*n+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f n)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) n 16 wrote_zero.symm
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
    change initMem = wrote μ perm f n at hInit
    refine Ends.pieceThen (T₁ := np*(84*n+58*nb+215)+25)
      (Ends.forScratch (Q := fun σ => inv np σ.mem) [7] inv np (84*n+58*nb+200) ?_ ?_ ?_ ?_ ?_ ?_ hNp ?_) ?_
        (by light_time)
    · refine ⟨List.range n,List.Perm.refl _,?_,?_,?_,?_⟩
      · intro j hj
        have hj' : j < n := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · have h0 : l2bkCode dg nb 0 = fun _ => 0 := by funext i; simp [l2bkCode]
        rw [h0,List.pairwise_map]
        exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inr (by omega))
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep,hKeep'⟩ := hInv
      let kd (i : ℕ) : ℕ := dg i j
      let args : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
      have hLen : π.length = n := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < n := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
        have hs := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at hs
        have := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
        omega
      have hKeyV (i : ℕ) (hi : i < n) : mem (key+i*stride+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi j hj]
        simp [kd,dg,hj]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKeyV,fun i hi => by simp [args,kd,dg,hj]; exact hDig i hi j hj,
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := v 4) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz),
        fun z hz => (hPost.2.same z (Or.inr (by dsimp [args]; omega))).trans (hKeep' z hz)⟩
      have hPair := hStable.sorted (B := nb^j)
        (fun i _ => l2bkCode_lt (fun t => by
          by_cases ht : t < np
          · simp only [dg,ht,ite_true]
            exact hDig i (hLt i ‹_›) t ht
          · simp only [dg,ht,ite_false]
            rcases Nat.eq_zero_or_pos nb with h0|h0
            · exfalso; exact absurd (hDig i (hLt i ‹_›) j hj) (by omega)
            · exact h0) j) hSorted
      have hNext (i : ℕ) : l2bkCode dg nb (j+1) i = kd i*nb^j+l2bkCode dg nb j i := by
        rw [l2bkCode,Finset.sum_range_succ,← l2bkCode,Nat.add_comm]
      have hfun : l2bkCode dg nb (j+1) = fun i => kd i*nb^j+l2bkCode dg nb j i := funext hNext
      rw [hfun]
      exact hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩
        (by light_side [input]) (by light_time)

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem l2bkRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ a.loc 4 = A.nb)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t ready final ∧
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
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,v 4,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,v 4,v 3] =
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



theorem l2bkRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy np n key stride cnt nb perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' k np)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = key ∧ a.loc 2 = stride ∧ a.loc 3 = cnt ∧ a.loc 4 = nb ∧
      a.loc 5 = perm)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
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
    have hj : a.loc 6 < np := by simpa [Cond.Holds,Expr.val] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < np := by exact_mod_cast (show (j : ℤ) < np by simpa [hjEq] using hj)
    let A : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
    let kd (i : ℕ) : ℕ := dig i j
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
      have hh := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (key+i*stride+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi j hj']
      · intro i hi
        exact hDig i hi j hj'
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      l2bkRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2.2,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,hLoc.2.2.2.2.1⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi j hj')) hPass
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

private def l2bkIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem l2bkIdentity_ends
    {lim : Limits} {P : Program} {d n key stride cnt nb perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([key,stride,cnt,nb] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d l2bkIdentity ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,key,stride,cnt,nb,perm,n] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have h1 := hMisc key (by simp)
  have h2 := hMisc stride (by simp)
  have h3 := hMisc cnt (by simp)
  have h4 := hMisc nb (by simp)
  unfold l2bkIdentity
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

/-- The radix body only reads initialized keys, and the final permutation is initialized. -/
theorem l2bkRadix_initialized
    {lim : Limits} {P : Program} {d t np pCount pCopy n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+nb+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hStrideW : (stride : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (h : Exec lim P d (l2bkRadixBody np pCount pCopy) ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (l2bkRadixBody np pCount pCopy)
      ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n := by
  unfold l2bkRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d l2bkIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    l2bkIdentity_ends (P := P) (d := d) (n := n) (key := key) (stride := stride)
      (cnt := cnt) (nb := nb) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> omega)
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
  obtain ⟨final,hTrack,hLive,-⟩ := l2bkRadixLoop_initialized dig hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hStride hKey hCnt hRoom
    hInitTrack.keeps hDigits hData hDig (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),hLive⟩

end APSPResearch

namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp

theorem l2bkRadix_imeets {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (l2bkRadixBody np pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ)] μ r
      (l2bkRadixTime n np nb) (fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n) := by
  have hM := l2bkRadix_meets (d := d) dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom
    hData hDig
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl⟩ := l2bkRadix_initialized (ready := r) dig hc hp hRoom hSpace hStride hKey hCnt
      hStrideW hLive hData hDig hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨h0,π,h1,h2,h3,h4,h5⟩,h6,h7⟩
    exact ⟨h0,⟨π,h1,h2,h3⟩,h4,h5,h6,h7⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_TablesInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialization statements for the tables phase

Initialized forms of `oracleLightPhysicalRegionalPackedInversesConcrete_meets` and
`oracleLightPhysicalRegionalCatalogTablesConcrete_meets`: under the hypotheses of the Meets lemma,
when every input and scratch region of the procedure is already live, each execution of the
body is an initialized execution. The binders are copied from the two Meets lemmas.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate
open scoped Matrix

set_option linter.unusedVariables false

/-- (T-init-1) Initialization of the packed inversion driver. -/
def PCPackedInversesInit : Prop :=
  ∀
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
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)),
    ∀ (live : Set ℤ) (out : State) (t : ℕ),
    oracleLightDenseSpan live packed blocks → oracleLightDenseSpan live powers (M+k) →
    oracleLightDenseSpan live siteScratch (M+k) → oracleLightDenseSpan live ordered ((M+k)*blocks) →
    oracleLightDenseSpan live source (M*(M+k)) → oracleLightDenseSpan live src (M*M*blocks) →
    oracleLightDenseSpan live dst (M*M*blocks) → oracleLightDenseSpan live work (M*M+M) →
    oracleLightDenseSpan live scratch M →
    Exec lim P d (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert)
      ⟨frame [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch],μ⟩ out t →
    ∃ live', OracleNativeInitializedExec lim P d
      (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert)
      ⟨frame [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch],μ⟩ out t
      live live'

/-- (T-init-2) Initialization of the table builder over the catalog. -/
def PCCatalogTablesInit : Prop :=
  ∀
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
    (hSix : 6 ≤ lim.word),
    ∀ (live : Set ℤ) (out : State) (t : ℕ),
    oracleLightDenseSpan live tables (2^M*blocks) → oracleLightDenseSpan live contexts (6*blocks) →
    oracleLightDenseSpan live scratch M → oracleLightDenseSpan live powers M →
    (∀ b < blocks, oracleLightDenseSpan live (matrix b) (M*M)) →
    (∀ b < blocks, oracleLightDenseSpan live (rows b) (2*count)) →
    (∀ b < blocks, ∀ r < count, oracleLightDenseSpan live (mask b r) M) →
    Exec lim P d (oracleLightPhysicalRegionalCatalogTablesBody pBuild)
      ⟨frame [tables,((2^M : ℕ) : ℤ),blocks,contexts],μ⟩ out t →
    ∃ live', OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalCatalogTablesBody pBuild)
      ⟨frame [tables,((2^M : ℕ) : ℤ),blocks,contexts],μ⟩ out t live live'

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_InvInitA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Inversion init, part A: the native inverse side

Initialized-execution lemmas for the inverse side of the packed inversion driver:
basis column, Cramer preparation, inverse entry, inverse row, inverse matrix and the catalog
inversion loop. None of these needs memory contents: every heap read lands in a region that is
live from the start (the restricted catalog and the determinant work area).
-/

namespace APSPResearch
namespace Frontier

open Light

/-- A procedure body runs initialized from every state satisfying `pre`, at every depth. -/
def PCInvInitOn (lim : Limits) (P : Program) (body : Stmt) (pre : State → Set ℤ → Prop) : Prop :=
  ∀ dep σ after work live, pre σ live → Exec lim P dep body σ after work →
    ∃ final, OracleNativeInitializedExec lim P dep body σ after work live final

theorem pcInvDense_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hr : r ⊆ r') : oracleLightDenseSpan r' base len :=
  fun i hi hl => hr (h i hi hl)

/-- One block of a dense span of `B` blocks of length `n`. -/
theorem pcInvDense_block {r : Set ℤ} {base n B b : ℤ} (h : oracleLightDenseSpan r base (n*B))
    (hn : 0 ≤ n) (hb0 : 0 ≤ b) (hb : b < B) : oracleLightDenseSpan r (base+n*b) n := by
  intro i hi hl
  have h1 : 0 ≤ n*b+i := by positivity
  have h2 : n*b+i < n*B := by nlinarith
  simpa [add_assoc] using h (n*b+i) h1 h2

theorem pcInvBasis_init {lim : Limits} {P : Program} :
    PCInvInitOn lim P oracleLightPhysicalRegionalBasisColumnBody (fun _ _ => True) := by
  intro dep σ after work live _ h
  exact oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (fun _ _ h _ => by simp at h) (by decide) live

/-- Cramer preparation: copy the restriction, then rewrite one column. -/
theorem pcInvPrepare_init {lim : Limits} {P : Program} {pCopy pBasis : ℕ}
    (hCopy : P[pCopy]? = some copyBody)
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis)
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2)) := by
  intro dep σ after work live hSrc h
  unfold oracleLightPhysicalRegionalCramerPrepareBody at h ⊢
  cases h with | seq hC hB =>
  cases hC with | call hArgs hCode hDepth hRun =>
  rw [hCopy,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨r1,hT1,_⟩ := oracleLightCopy_initialized (r := live) hRun
    (fun i hi hl => by
      simpa [frame,Expr.val,Op.eval] using hSrc i hi (by simpa [frame,Expr.val,Op.eval] using hl))
  cases hB with | call hArgs' hCode' hDepth' hRun' =>
  rw [hBasis,Option.some.injEq] at hCode'
  subst hCode'
  obtain ⟨r2,hT2⟩ := pcInvBasis_init _ _ _ _ r1 trivial hRun'
  exact ⟨r2,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hCopy hDepth hT1)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hBasis hDepth' hT2)⟩

/-- An inverse entry: Cramer preparation, then the determinant on the work area. -/
theorem pcInvEntry_init {lim : Limits} {P : Program}
    {pPrepare pDet pBasis pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd : ℕ}
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet)
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2) ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 2*σ.loc 2)) := by
  intro dep σ after work live ⟨hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalComputeInverseEntryBody at h ⊢
  cases h with | seq hC hD =>
  cases hC with | call hArgs hCode hDepth hRun =>
  rw [hPrep,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨r1,hT1⟩ := pcInvPrepare_init hCopy hBasis _ _ _ _ live
    (by simpa [frame,Expr.val,Op.eval] using hSrc) hRun
  cases hD with | call hArgs' hCode' hDepth' hRun' =>
  rw [hDet,Option.some.injEq] at hCode'
  subst hCode'
  obtain ⟨r2,hT2⟩ := oracleLightGoodBinaryDeterminant_initialized (ready := r1)
    hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRun'
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using pcInvDense_mono hWork hT1.keeps)
  exact ⟨r2,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hPrep hDepth hT1)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hDet hDepth' hT2)⟩

/-- An inverse row: one entry call and one output store per column. -/
theorem pcInvRow_init {lim : Limits} {P : Program} {pEntry : ℕ} {entry : Stmt}
    (hEntry : P[pEntry]? = some entry)
    (hEntryInit : PCInvInitOn lim P entry
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2) ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 2*σ.loc 2))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalInverseRowBody pEntry)
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalInverseRowBody at h ⊢
  cases h with | seq hFor hRet =>
  let Inv : ℕ → State → Set ℤ → Prop := fun j st r =>
    (∀ i, i ≠ 6 → i ≠ 7 → st.loc i = σ.loc i) ∧ st.loc 6 = (j : ℤ) ∧
      oracleLightDenseSpan r (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
      oracleLightDenseSpan r (σ.loc 2) (σ.loc 3*σ.loc 3)
  obtain ⟨final,hT,_⟩ := oracleNativeFor_initialized (m := (σ.loc 3).toNat) (r := live) _ _ Inv hFor
    ⟨fun i h6 _ => by simp [Function.update_of_ne h6],by simp,hSrc,hWork⟩
    (by
      intro i st r ⟨hLoc,hIdx,_,_⟩
      refine ⟨hIdx,?_,trivial⟩
      simp only [Expr.val,hLoc 3 (by decide) (by decide)]
      omega)
    (by
      intro j hj a b work' r ⟨hLoc,hIdx,hS,hW⟩ hRun
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hArgs hCode hDepth hSub =>
      rw [hEntry,Option.some.injEq] at hCode
      subst hCode
      obtain ⟨r1,hT1⟩ := hEntryInit _ _ _ _ r
        (by
          simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
            hLoc 1 (by decide) (by decide),hLoc 2 (by decide) (by decide),
            hLoc 3 (by decide) (by decide)]
          exact ⟨hS,hW⟩) hSub
      cases hStore with | store ha he haddr =>
      refine ⟨_,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hEntry hDepth hT1)
        (.store ha he haddr (by simp [OracleNativeExpressionReads])
          (by simp [OracleNativeExpressionReads])),?_⟩
      refine ⟨fun i h6 h7 => ?_,?_,pcInvDense_mono hS (hT1.keeps.trans (Set.subset_insert _ _)),
        pcInvDense_mono hW (hT1.keeps.trans (Set.subset_insert _ _))⟩
      · simp [Function.update_of_ne h6,Function.update_of_ne h7,hLoc i h6 h7]
      · simp [Expr.val,Op.eval,hIdx])
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

/-- The inverse matrix: one row call per row. -/
theorem pcInvMatrix_init {lim : Limits} {P : Program} {pRow : ℕ} {row : Stmt}
    (hRowCode : P[pRow]? = some row)
    (hRowInit : PCInvInitOn lim P row
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalInverseMatrixBody pRow)
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalInverseMatrixBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_⟩ := oracleTrackedCallFor_initialized (ready := live) (by decide) (by decide)
    (by decide) (fun _ => ∅) hRowCode hFor (by
      intro τ after' live' work' hLoc hKeep _ _ hRun
      refine ⟨by simp [OracleNativeExpressionReads],?_⟩
      obtain ⟨fin,hT⟩ := hRowInit _ _ _ _ live'
        (by
          simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
            hLoc 1 (by decide) (by decide),hLoc 2 (by decide) (by decide),
            hLoc 3 (by decide) (by decide)]
          exact ⟨hM,pcInvDense_mono hSrc hKeep,pcInvDense_mono hWork hKeep⟩) hRun
      exact ⟨fin,hT,Set.empty_subset _⟩)
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

/-- The catalog inversion loop: one inverse-matrix call per block. -/
theorem pcInvCatalog_init {lim : Limits} {P : Program} {pInverse : ℕ} {inverse : Stmt}
    (hInvCode : P[pInverse]? = some inverse)
    (hInvInit : PCInvInitOn lim P inverse
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalCatalogInversesBody pInverse)
      (fun σ live => 0 ≤ σ.loc 3 ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3*σ.loc 5) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalCatalogInversesBody at h ⊢
  cases h with | seq hSet hRest =>
  cases hSet with | set hSet =>
  cases hRest with | seq hFor hRet =>
  obtain ⟨final,hT,_⟩ := oracleTrackedCallFor_initialized (ready := live) (by decide) (by decide)
    (by decide) (fun _ => ∅) hInvCode hFor (by
      intro τ after' live' work' hLoc hKeep hLo hHi hRun
      have hL (i : ℕ) (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) : τ.loc i = σ.loc i := by
        rw [hLoc i h7 h8]
        simp [Function.update_of_ne h6]
      have h6 : τ.loc 6 = σ.loc 3*σ.loc 3 := by
        rw [hLoc 6 (by decide) (by decide)]
        simp [Expr.val,Op.eval]
      have hHi' : τ.loc 7 < σ.loc 5 := by
        simpa [Function.update_of_ne] using hHi
      refine ⟨by simp [OracleNativeExpressionReads],?_⟩
      obtain ⟨fin,hT⟩ := hInvInit _ _ _ _ live'
        (by
          simp only [List.map,Expr.val,Op.eval,frame,List.getD_cons_succ,List.getD_cons_zero,
            hL 1 (by decide) (by decide) (by decide),hL 2 (by decide) (by decide) (by decide),
            hL 3 (by decide) (by decide) (by decide),h6]
          exact ⟨hM,pcInvDense_block (pcInvDense_mono hSrc hKeep) (by positivity) hLo hHi',
            pcInvDense_mono hWork hKeep⟩) hRun
      exact ⟨fin,hT,Set.empty_subset _⟩)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.set hSet (by trivial)) (.seq hT (.set hRet (by trivial)))⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_InvInitB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Inversion init, part B: restrictions, ordered sites and the packed driver

The restriction reader dereferences the ordered site array, so these lemmas carry memory facts:
the site words are in range and are not overwritten by the restriction output. The existing
`oracleLightGoodRestriction_initialized` asks for `sites+size ≤ dst`; here the two regions are
only `Apart`, so the row and matrix readers are tracked again with that weaker separation.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- A verified procedure specification applies to any execution of its body. -/
theorem pcInvMeets_post {lim : Limits} {P : Program} {p d T t : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} {body : Stmt} {out : State}
    (hMeets : Meets lim P p d vals μ T Q) (hCode : P[p]? = some body)
    (h : Exec lim P d body ⟨frame vals,μ⟩ out t) : Q (out.loc 0) out.mem := by
  obtain ⟨b,hb,ref,tRef,hRef,_,hPost⟩ := hMeets
  rw [hCode,Option.some.injEq] at hb
  subst hb
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

theorem pcInvDense_sub {r : Set ℤ} {base len base' len' : ℕ}
    (h : oracleLightDenseSpan r base len) (hb : base ≤ base') (hl : base'+len' ≤ base+len) :
    oracleLightDenseSpan r base' len' := by
  intro i hi hl'
  have := h (base'-base+i) (by omega) (by omega)
  convert this using 1
  omega

/-- One restriction row, with the site array merely apart from the output row. -/
theorem pcInvRestrictRow_init {lim : Limits} {P : Program} {d t src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorGoodRestrictionRowBody ⟨frame [src,dst,size,sites],μ⟩ out t)
    (hSource : oracleLightDenseSpan r src columns) (hSites : oracleLightDenseSpan r sites size)
    (hApart : Apart dst size sites size)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodRestrictionRowBody
      ⟨frame [src,dst,size,sites],μ⟩ out t r final ∧ ∀ z, Outside dst size z → out.mem z = μ z := by
  unfold selectorGoodRestrictionRowBody at h ⊢
  cases h with | seq hFor hRet =>
  let Inv : ℕ → State → Set ℤ → Prop := fun j st live =>
    (∀ i, i ≠ 4 → st.loc i = frame [(src : ℤ),dst,size,sites] i) ∧ st.loc 4 = (j : ℤ) ∧ r ⊆ live ∧
      ∀ z, Outside dst size z → st.mem z = μ z
  obtain ⟨final,hT,_,_,_,hMem⟩ := oracleNativeFor_initialized (m := size) (r := r) _ _ Inv hFor
    ⟨fun i h4 => by simp [Function.update_of_ne h4],by simp,subset_rfl,fun _ _ => rfl⟩
    (by
      intro i st live ⟨hLoc,hIdx,_,_⟩
      refine ⟨hIdx,?_,trivial⟩
      simp [Expr.val,hLoc 2 (by decide),frame])
    (by
      intro j hj a b work live ⟨hLoc,hIdx,hKeep,hMem⟩ hRun
      cases hRun with | store ha he haddr =>
      have hS : a.mem (sites+j) = μ (sites+j) :=
        hMem _ (by simp only [Outside]; simp only [Apart] at hApart; omega)
      have hI := hItem j hj
      obtain ⟨c,hc⟩ : ∃ c : ℕ, μ (sites+j) = c := ⟨(μ (sites+j)).toNat,by omega⟩
      have hc' : c < columns := by omega
      have e1 : ((sites : ℤ)+(j : ℤ)).toNat = sites+j := by omega
      have hL0 := hLoc 0 (by decide)
      have hL1 := hLoc 1 (by decide)
      have hL3 := hLoc 3 (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL3
      refine ⟨_,.store ha he haddr (by simp [OracleNativeExpressionReads]) ?_,?_⟩
      · refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩,?_⟩
        · simpa [Expr.val,Op.eval,hL3,hIdx] using
            hKeep (hSites j (by positivity) (by exact_mod_cast hj))
        · simpa [Expr.val,Op.eval,hL0,hL3,hIdx,e1,hS,hc] using
            hKeep (hSource c (by positivity) (by exact_mod_cast hc'))
      · refine ⟨fun i h4 => ?_,?_,hKeep.trans (Set.subset_insert _ _),fun z hz => ?_⟩
        · simp [Function.update_of_ne h4,hLoc i h4]
        · simp [Expr.val,Op.eval,hIdx]
        · simp only [Expr.val,Op.eval,hL1,hIdx]
          rw [Function.update_of_ne (by simp only [Outside] at hz; omega)]
          exact hMem z hz)
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial)),hMem⟩

/-- The restriction reader, with the site array merely apart from the output matrix. -/
theorem pcInvRestrict_init {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (selectorGoodRestrictionBody pRow) ⟨frame [src,columns,size,sites,dst],μ⟩ out t)
    (hSource : oracleLightDenseSpan r src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan r sites size)
    (hApart : Apart dst (size*size) sites size)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t r final ∧
      ∀ z, Outside dst (size*size) z → out.mem z = μ z := by
  unfold selectorGoodRestrictionBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_,hMem⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside dst (size*size) z → mem z = μ z) hRow hFor (fun _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL0 := hLoc 0 (by decide) (by decide)
      have hL1 := hLoc 1 (by decide) (by decide)
      have hL2 := hLoc 2 (by decide) (by decide)
      have hL3 := hLoc 3 (by decide) (by decide)
      have hL4 := hLoc 4 (by decide) (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4 hHi
      have hnS : n < size := by omega
      have hRowEnd : n*size+size ≤ size*size := by
        have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hnS)
        rwa [Nat.succ_mul] at this
      have hColEnd : n*columns+columns ≤ size*columns := by
        have := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt hnS)
        rwa [Nat.succ_mul] at this
      have hEq : [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3].map (·.val τ) =
          [((src+n*columns : ℕ) : ℤ),((dst+n*size : ℕ) : ℤ),(size : ℤ),(sites : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,hn]
      rw [hEq] at hRun ⊢
      obtain ⟨fin,hTr,hFr⟩ := pcInvRestrictRow_init (r := live) (columns := columns) hRun
        (pcInvDense_sub (pcInvDense_mono hSource hKeep) (by omega) (by omega))
        (pcInvDense_mono hSites hKeep)
        (by simp only [Apart] at hApart ⊢; omega)
        (by
          intro i hi
          rw [hInv _ (by simp only [Outside]; simp only [Apart] at hApart; omega)]
          exact hItem i hi)
      refine ⟨by simp [OracleNativeExpressionReads],fin,hTr,Set.empty_subset _,fun z hz => ?_⟩
      exact (hFr z (by simp only [Outside] at hz ⊢; omega)).trans (hInv z hz))
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial)),hMem⟩

/-- The catalog restriction loop. -/
theorem pcInvRestrictions_init {lim : Limits} {P : Program} {d t pRestrict pRow : ℕ}
    {source cols M ordered restricted blocks : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalRestrictionsBody pRestrict)
      ⟨frame [source,cols,M,ordered,restricted,blocks],μ⟩ out t)
    (hSource : oracleLightDenseSpan r source (M*cols : ℕ))
    (hOrdered : oracleLightDenseSpan r ordered (cols*blocks : ℕ))
    (hM : M ≤ cols)
    (hOrderSep : Apart restricted (M*M*blocks) ordered (cols*blocks))
    (hItem : ∀ b < blocks, ∀ i < M,
      0 ≤ μ (ordered+cols*b+i) ∧ μ (ordered+cols*b+i) < cols) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRestrictionsBody pRestrict)
      ⟨frame [source,cols,M,ordered,restricted,blocks],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalRestrictionsBody at h ⊢
  cases h with | seq hSet hRest =>
  cases hSet with | set hSet =>
  cases hRest with | seq hFor hRet =>
  obtain ⟨final,hT,_,_⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside restricted (M*M*blocks) z → mem z = μ z) hRestrict hFor
    (fun _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL (i : ℕ) (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) :
          τ.loc i = frame [(source : ℤ),cols,M,ordered,restricted,blocks] i := by
        rw [hLoc i h7 h8]
        simp [Function.update_of_ne h6]
      have hL0 := hL 0 (by decide) (by decide) (by decide)
      have hL1 := hL 1 (by decide) (by decide) (by decide)
      have hL2 := hL 2 (by decide) (by decide) (by decide)
      have hL3 := hL 3 (by decide) (by decide) (by decide)
      have hL4 := hL 4 (by decide) (by decide) (by decide)
      have h6 : τ.loc 6 = (M : ℤ)*M := by
        rw [hLoc 6 (by decide) (by decide)]
        simp [Expr.val,Op.eval,frame]
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4
      have hnB : n < blocks := by
        simp [Function.update_of_ne,frame] at hHi
        omega
      have hMatEnd : M*M*n+M*M ≤ M*M*blocks := by
        have := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hSiteEnd : cols*n+cols ≤ cols*blocks := by
        have := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hEq : [v 0,v 1,v 2,v 3 +' v 1 *' v 7,v 4 +' v 6 *' v 7].map (·.val τ) =
          [(source : ℤ),(cols : ℤ),(M : ℤ),((ordered+cols*n : ℕ) : ℤ),
            ((restricted+M*M*n : ℕ) : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,h6,hn]
      rw [hEq] at hRun ⊢
      obtain ⟨fin,hTr,hFr⟩ := pcInvRestrict_init (r := live) hRow hRun
        (pcInvDense_mono hSource hKeep)
        (pcInvDense_sub (pcInvDense_mono hOrdered hKeep) (by omega) (by omega))
        (by simp only [Apart] at hOrderSep ⊢; omega)
        (by
          intro i hi
          rw [hInv _ (by simp only [Outside]; simp only [Apart] at hOrderSep; omega)]
          exact hItem n hnB i hi)
      refine ⟨by simp [OracleNativeExpressionReads],fin,hTr,Set.empty_subset _,fun z hz => ?_⟩
      exact (hFr z (by simp only [Outside] at hz ⊢; omega)).trans (hInv z hz))
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.set hSet (by trivial)) (.seq hT (.set hRet (by trivial)))⟩

/-- Restrict, then invert the restricted catalog. -/
theorem pcInvRestrictInvert_init {lim : Limits} {P : Program}
    {d t pRestrictCatalog pRestrict pRestrictRow pInvertCatalog : ℕ} {invBody : Stmt}
    {source cols M ordered restricted blocks inverses work scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some invBody)
    (hInvInit : PCInvInitOn lim P invBody
      (fun σ live => 0 ≤ σ.loc 3 ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3*σ.loc 5) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)))
    (h : Exec lim P d (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog)
      ⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan r source (M*cols : ℕ))
    (hOrdered : oracleLightDenseSpan r ordered (cols*blocks : ℕ))
    (hRestricted : oracleLightDenseSpan r restricted (M*M*blocks : ℕ))
    (hWork : oracleLightDenseSpan r work (M*M : ℕ))
    (hM : M ≤ cols)
    (hOrderSep : Apart restricted (M*M*blocks) ordered (cols*blocks))
    (hItem : ∀ b < blocks, ∀ i < M,
      0 ≤ μ (ordered+cols*b+i) ∧ μ (ordered+cols*b+i) < cols) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog)
      ⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalRestrictInvertBody at h ⊢
  cases h with | seq hC1 hC2 =>
  cases hC1 with | call hArgs1 hCode1 hDepth1 hRun1 =>
  rw [hRestrictCatalog,Option.some.injEq] at hCode1
  subst hCode1
  have hEq1 : [v 0,v 1,v 2,v 3,v 4,v 5].map (·.val
      (⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ : State)) =
      [(source : ℤ),(cols : ℤ),(M : ℤ),(ordered : ℤ),(restricted : ℤ),(blocks : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEq1] at hRun1
  obtain ⟨r1,hT1⟩ := pcInvRestrictions_init hRestrict hRestrictRow hRun1 hSource hOrdered hM
    hOrderSep hItem
  rw [← hEq1] at hT1
  cases hC2 with | call hArgs2 hCode2 hDepth2 hRun2 =>
  rw [hInvertCatalog,Option.some.injEq] at hCode2
  subst hCode2
  obtain ⟨r2,hT2⟩ := hInvInit _ _ _ _ r1
    (by
      simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),Function.update_of_ne (by decide : (2 : ℕ) ≠ 9),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 9),Function.update_of_ne (by decide : (7 : ℕ) ≠ 9)]
      refine ⟨by positivity,?_,?_⟩
      · have := pcInvDense_mono hRestricted hT1.keeps
        push_cast at this
        exact this
      · have := pcInvDense_mono hWork hT1.keeps
        push_cast at this
        exact this) hRun2
  exact ⟨r2,.seq (.call hArgs1 (by simp [OracleNativeExpressionReads]) hRestrictCatalog hDepth1 hT1)
    (.call hArgs2 (by simp [OracleNativeExpressionReads]) hInvertCatalog hDepth2 hT2)⟩

/-- The ordered-site decoder: one packed mask locator call per block. -/
theorem pcInvOrderedSites_init {lim : Limits} {P : Program}
    {d t pLocator pBits pLists packed powers scratch ordered M k blocks : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} (Q : ℕ → WalshBandBlock M k)
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart scratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) scratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) scratch (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ))
    (hPackedLive : oracleLightDenseSpan r packed blocks)
    (hPowLive : oracleLightDenseSpan r powers (M+k : ℕ))
    (h : Exec lim P d (oracleLightPhysicalRegionalOrderedSitesBody pLocator)
      ⟨frame [packed,powers,scratch,ordered,M,k,blocks],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalOrderedSitesBody pLocator)
      ⟨frame [packed,powers,scratch,ordered,M,k,blocks],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalOrderedSitesBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_,_⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside ordered ((M+k)*blocks) z → Outside scratch (M+k) z → mem z = μ z)
    hLocator hFor (fun _ _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL0 := hLoc 0 (by decide) (by decide)
      have hL1 := hLoc 1 (by decide) (by decide)
      have hL2 := hLoc 2 (by decide) (by decide)
      have hL3 := hLoc 3 (by decide) (by decide)
      have hL4 := hLoc 4 (by decide) (by decide)
      have hL5 := hLoc 5 (by decide) (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4 hL5 hHi
      have hnB : n < blocks := by omega
      have hEnd : (M+k)*n+(M+k) ≤ (M+k)*blocks := by
        have := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hPk : τ.mem (packed+n) =
          ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q n).val))).val : ℤ) := by
        rw [hInv _ (by simp only [Outside]; simp only [Apart] at hPackOrder; omega)
          (by simp only [Outside]; simp only [Apart] at hPackScratch; omega)]
        exact hMask n hnB
      have hPowersτ (i : ℕ) (hi : i < M+k) : τ.mem (powers+i) = ((2^i : ℕ) : ℤ) := by
        rw [hInv _ (by simp only [Outside]; simp only [Apart] at hPowOrder; omega)
          (by simp only [Outside]; simp only [Apart] at hPowScratch; omega)]
        exact hPowers i hi
      have e1 : ((packed : ℤ)+(n : ℤ)).toNat = packed+n := by omega
      have hEq : [Light.M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5].map (·.val τ) =
          [((walshWordIndex (M+k) (fun j => decide (j ∈ (Q n).val))).val : ℤ),(powers : ℤ),
            (scratch : ℤ),((ordered+(M+k)*n : ℕ) : ℤ),(M : ℤ),(k : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,hL5,hn,e1,hPk]
      have hReads : ∀ e ∈ [Light.M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5],
          OracleNativeExpressionReads τ live e := by
        have hIn := hKeep (hPackedLive n (by positivity) (by exact_mod_cast hnB))
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hL0,hn]
        exact hIn
      rw [hEq] at hRun ⊢
      have hDstSep : Apart scratch (M+k) (ordered+(M+k)*n) (M+k) := by
        simp only [Apart] at hOrderScratch ⊢; omega
      obtain ⟨fin,hTr,_⟩ := oracleLightWalshPackedMaskLocator_initialized (r := live) (Q n)
        hBits hLists hPowersτ hPow hScratch hPowScratch hDstSep hSpace hOne hBound
        (pcInvDense_mono hPowLive hKeep) hRun
      obtain ⟨_,_,hFr⟩ := pcInvMeets_post (walshPackedMaskLocator_meets (d := d+1) (Q n) hLocator
        hBits hLists hDepth hPowersτ hPow hScratch (by omega) hPowScratch hDstSep hSpace hOne
        hBound) hLocator hRun
      refine ⟨hReads,fin,hTr,Set.empty_subset _,fun z h1 h2 => ?_⟩
      exact (hFr z h2 (by simp only [Outside] at h1 ⊢; omega)).trans (hInv z h1 h2))
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_InvInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialization of the packed inversion driver

`pcPackedInversesInit_proof` proves `PCPackedInversesInit`. The ordered-site decoder is tracked
with the mask and power words; its functional specification
(`oracleLightPhysicalRegionalOrderedSites_meets`) then supplies the in-range site words that the
restriction reader dereferences. The inverse side reads only live regions.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem pcPackedInversesInit_proof : PCPackedInversesInit := by
  intro lim P d entry pSites pLocator pBits pLists pRestrictInvert pRestrictCatalog pRestrict
    pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap
    pSwap pCopy pEliminate pAdd dst src work scratch M k blocks source ordered packed powers
    siteScratch μ Γ Q he hSiteCode hLocator hBits hLists hRestrictInvert hRestrictCatalog hRestrict
    hRestrictRow hInvertCatalog hInverse hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap
    hSwap hCopy hEliminate hAdd hDepth hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth hDstWork
    hDstScratch hSrcDst hSrcWork hSrcScratch hWorkScratch hSource hOrder hSourceSep hOrderSep hCols
    hProduct hΓ hPacked hPowerRoom hSiteScratch hPackOrder hPackScratch hPowOrder hPowScratch
    hOrderScratch hΓOrder hΓScratch hBound hPowers hMask live out t lPacked lPowers lSiteScratch
    lOrdered lSource lSrc lDst lWork lScratch h
  -- the inverse side
  have hEntryI := pcInvEntry_init (lim := lim) hPrep hBasis hDet hStage hFind hChooseSwap hSwap
    hCopy hEliminate hAdd
  have hRowI := pcInvRow_init hEntry hEntryI
  have hMatI := pcInvMatrix_init hRowCode hRowI
  have hCatI := pcInvCatalog_init hInverse hMatI
  unfold oracleLightPhysicalRegionalPackedInversesBody at h ⊢
  cases h with | seq hC1 hC2 =>
  cases hC1 with | @call _ _ sites _ _ _ _ tS hArgs1 hCode1 hDepth1 hRun1 =>
  rw [hSiteCode,Option.some.injEq] at hCode1
  subst hCode1
  have hEq1 : [v 0,v 1,v 2,v 3,v 4,v 5,v 6].map (·.val (⟨frame [packed,powers,siteScratch,ordered,
      M,k,blocks,source,src,dst,work,scratch],μ⟩ : State)) =
      [(packed : ℤ),(powers : ℤ),(siteScratch : ℤ),(ordered : ℤ),(M : ℤ),(k : ℤ),(blocks : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEq1] at hRun1
  obtain ⟨r1,hT1⟩ := pcInvOrderedSites_init (r := live) Q hLocator hBits hLists (by omega)
    hPowerRoom hSiteScratch hOrder hPackOrder hPackScratch hPowOrder hPowScratch hOrderScratch
    hSpace hOne hBound hPowers hMask lPacked lPowers hRun1
  obtain ⟨_,hSiteVals,_⟩ := pcInvMeets_post
    (oracleLightPhysicalRegionalOrderedSites_meets (d := d+1) Q hSiteCode hLocator hBits hLists
      (by omega) hPacked hPowerRoom hSiteScratch hOrder hPackOrder hPackScratch hPowOrder
      hPowScratch hOrderScratch hSpace hOne hCols hBound hPowers hMask) hSiteCode hRun1
  rw [← hEq1] at hT1
  cases hC2 with | call hArgs2 hCode2 hDepth2 hRun2 =>
  rw [hRestrictInvert,Option.some.injEq] at hCode2
  subst hCode2
  have hEq2 : [v 7,v 4 +' v 5,v 4,v 3,v 8,v 6,v 9,v 10,v 11].map (·.val (⟨Function.update
      (frame [(packed : ℤ),powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch]) 12
      (sites.loc 0),sites.mem⟩ : State)) =
      [(source : ℤ),((M+k : ℕ) : ℤ),(M : ℤ),(ordered : ℤ),(src : ℤ),(blocks : ℤ),(dst : ℤ),
        (work : ℤ),(scratch : ℤ)] := by
    simp [Expr.val,Op.eval,frame,Function.update_of_ne]
  rw [hEq2] at hRun2
  have hk := pcInvDense_mono lWork hT1.keeps
  obtain ⟨r2,hT2⟩ := pcInvRestrictInvert_init (cols := M+k) hRestrictCatalog hRestrict hRestrictRow
    hInvertCatalog hCatI hRun2
    (pcInvDense_mono lSource hT1.keeps) (pcInvDense_mono lOrdered hT1.keeps)
    (pcInvDense_mono lSrc hT1.keeps) (pcInvDense_sub hk le_rfl (by omega)) (by omega) hOrderSep
    (by
      intro b hb i hi
      rw [hSiteVals b hb ⟨i,hi⟩]
      exact ⟨by positivity,by exact_mod_cast (Fin.isLt _)⟩)
  rw [← hEq2] at hT2
  exact ⟨r2,.seq (.call hArgs1 (by simp [OracleNativeExpressionReads]) hSiteCode hDepth1 hT1)
    (.call hArgs2 (by simp [OracleNativeExpressionReads]) hRestrictInvert hDepth2 hT2)⟩

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.pcPackedInversesInit_proof

end

/-! ### merged from `FrontierP_Cover_TabInitA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# T-init-2, part A: initialized runs of the inverse decoder and the cap scan

Leaves of the catalog table builder: the frequency factor (register-only reads), the
frequency factor driver (reads the power table), the sign conversion (reads scratch),
the inverse decoder, and the retained-cap scan (reads cap records, masks and scratch).
Every read lands in a region that is live on entry; the live set only grows.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- Memory agrees with `μ` away from the cells `base+i`, `0 ≤ i < n`. -/
def pcTabFrame (base n : ℤ) (μ μ' : ℕ → ℤ) : Prop :=
  ∀ z : ℕ, (∀ i : ℤ, 0 ≤ i → i < n → (base+i).toNat ≠ z) → μ' z = μ z

theorem pcTabFrame.trans {base n : ℤ} {μ μ' μ'' : ℕ → ℤ}
    (h₁ : pcTabFrame base n μ μ') (h₂ : pcTabFrame base n μ' μ'') : pcTabFrame base n μ μ'' :=
  fun z hz => (h₂ z hz).trans (h₁ z hz)

theorem pcTabFrame.rfl' {base n : ℤ} {μ : ℕ → ℤ} : pcTabFrame base n μ μ := fun _ _ => rfl

/-- The frequency factor stores one sign at `a.loc 2`; it reads registers only. -/
theorem pcTabFactor_initialized {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshFrequencyFactorBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshFrequencyFactorBody a b t r r' ∧
      ∀ z, z ≠ (a.loc 2).toNat → b.mem z = a.mem z := by
  unfold walshFrequencyFactorBody at h ⊢
  cases h with
  | iteTrue hs hc hb =>
    cases hb with | seq hSt hSet =>
    cases hSt with | store h1 h2 h3 =>
    cases hSet with | set h4 =>
    exact ⟨_,.iteTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
      (.seq (.store h1 h2 h3 (by simp [OracleNativeExpressionReads])
        (by simp [OracleNativeExpressionReads])) (.set h4 (by simp [OracleNativeExpressionReads]))),
      fun z hz => by simp [Expr.val] at hz ⊢; exact Function.update_of_ne hz ..⟩
  | iteFalse hs hc hb =>
    cases hb with | store h1 h2 h3 =>
    exact ⟨_,.iteFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
      (.store h1 h2 h3 (by simp [OracleNativeExpressionReads])
        (by simp [OracleNativeExpressionReads])),
      fun z hz => by simp [Expr.val] at hz ⊢; exact Function.update_of_ne hz ..⟩

/-- The factor driver reads `powers+i` and writes `dst+i` for `i < bits`
(frame `[w,dst,powers,bits]`). -/
theorem pcTabFactors_initialized {lim : Limits} {P : Program} {d t pFactor : ℕ}
    {a b : State} {r : Set ℤ}
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (h : Exec lim P d (walshFrequencyFactorsBody pFactor) a b t)
    (hPow : OracleWalshInitializedRange r (a.loc 2) (a.loc 3)) :
    ∃ r', OracleNativeInitializedExec lim P d (walshFrequencyFactorsBody pFactor) a b t r r' ∧
      pcTabFrame (a.loc 1) (a.loc 3) a.mem b.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (k 0 <' v 3) (.set 3 (v 3 -' k 1) ;;
        .call pFactor [v 0,M (v 2 +' v 3),v 1 +' v 3] 0))
      (live : Set ℤ) (hLive : r ⊆ live)
      (h1 : before.loc 1 = a.loc 1) (h2 : before.loc 2 = a.loc 2)
      (h3 : before.loc 3 ≤ a.loc 3)
      (hMem : pcTabFrame (a.loc 1) (a.loc 3) a.mem before.mem) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work live r' ∧
        pcTabFrame (a.loc 1) (a.loc 3) a.mem after.mem := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hPos : 0 < before.loc 3 := by simpa [Cond.Holds,Expr.val] using hCond
      cases hStep with | seq hDec hCall =>
      cases hDec with | set hDec =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hFactor,Option.some.injEq] at hLink
      cases hLink
      obtain ⟨ready,hTrace,hFr⟩ := pcTabFactor_initialized (r := live) hSub
      have hRead : OracleNativeExpressionReads
          { before with loc := Function.update before.loc 3 ((v 3 -' k 1).val before) } live
          (M (v 2 +' v 3)) := by
        have := hLive (hPow (before.loc 3 - 1) (by omega) (by omega))
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h2] using this
      have hCallTrace := OracleNativeInitializedExec.call (x := 0) hArgs
        (by simpa [OracleNativeExpressionReads] using hRead) hFactor hDepth hTrace
      obtain ⟨final,hTail,hEnd⟩ := ih rfl ready (hLive.trans hTrace.keeps)
        (by simpa using h1) (by simpa using h2) (by simp [Expr.val,Op.eval]; omega)
        (by
          refine hMem.trans ?_
          intro z hz
          refine hFr z ?_
          have := hz (before.loc 3 - 1) (by omega) (by omega)
          exact Ne.symm (by simpa [frame,Expr.val,Op.eval,h1] using this))
      exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]) (.seq (.set hDec (by simp [OracleNativeExpressionReads]))
          hCallTrace) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshFrequencyFactorsBody at h ⊢
  exact loop h rfl r subset_rfl rfl rfl le_rfl pcTabFrame.rfl'

/-- The sign conversion reads and writes `dst+i` for `i < bits` (frame `[dst,bits]`). -/
theorem pcTabSigns_initialized {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshSignsToBitsBody a b t)
    (hDst : OracleWalshInitializedRange r (a.loc 0) (a.loc 1)) :
    ∃ r', OracleNativeInitializedExec lim P d walshSignsToBitsBody a b t r r' ∧
      pcTabFrame (a.loc 0) (a.loc 1) a.mem b.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (v 2 <' v 1) (.ite (M (v 0 +' v 2) <' k 0)
        (.store (v 0 +' v 2) (k 1)) (.store (v 0 +' v 2) (k 0)) ;; .set 2 (v 2 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (h0 : before.loc 0 = a.loc 0) (h1 : before.loc 1 = a.loc 1) (h2 : 0 ≤ before.loc 2)
      (hMem : pcTabFrame (a.loc 0) (a.loc 1) a.mem before.mem) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work live r' ∧
        pcTabFrame (a.loc 0) (a.loc 1) a.mem after.mem := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 2 < a.loc 1 := by simpa [Cond.Holds,Expr.val,h1] using hCond
      have hIn : a.loc 0 + before.loc 2 ∈ live := hLive (hDst _ h2 hLt)
      have hRead : OracleNativeExpressionReads before live (M (v 0 +' v 2)) := by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h0] using hIn
      have hCondR : OracleNativeConditionReads before live (M (v 0 +' v 2) <' k 0) :=
        ⟨hRead,trivial⟩
      have hFr : ∀ z, (∀ i : ℤ, 0 ≤ i → i < a.loc 1 → (a.loc 0+i).toNat ≠ z) →
          (a.loc 0 + before.loc 2).toNat ≠ z := fun z hz => hz _ h2 hLt
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      cases hBody with
      | iteTrue hs hc hSt =>
        cases hSt with | store s1 s2 s3 =>
        obtain ⟨final,hTail,hEnd⟩ := ih rfl _ (hLive.trans (Set.subset_insert _ _))
          (by simpa using h0) (by simpa using h1) (by simp [Expr.val,Op.eval]; omega)
          (by
            refine hMem.trans ?_
            intro z hz
            have := hFr z hz
            simp only [Expr.val,Op.eval,h0] at this ⊢
            exact Function.update_of_ne (Ne.symm this) ..)
        exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.iteTrue hs hc hCondR
            (.store s1 s2 s3 (by simp [OracleNativeExpressionReads]) trivial))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
      | iteFalse hs hc hSt =>
        cases hSt with | store s1 s2 s3 =>
        obtain ⟨final,hTail,hEnd⟩ := ih rfl _ (hLive.trans (Set.subset_insert _ _))
          (by simpa using h0) (by simpa using h1) (by simp [Expr.val,Op.eval]; omega)
          (by
            refine hMem.trans ?_
            intro z hz
            have := hFr z hz
            simp only [Expr.val,Op.eval,h0] at this ⊢
            exact Function.update_of_ne (Ne.symm this) ..)
        exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.iteFalse hs hc hCondR
            (.store s1 s2 s3 (by simp [OracleNativeExpressionReads]) trivial))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshSignsToBitsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hFr⟩ := loop hLoop rfl r subset_rfl (by simp) (by simp) (by simp [Expr.val])
    pcTabFrame.rfl'
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by simp [OracleNativeExpressionReads])) hTrace)
    (.set hRet (by simp [OracleNativeExpressionReads])),hFr⟩

/-- The inverse decoder (frame `[w,scratch,powers,bits,matrix]`) reads the power table,
the scratch column and the matrix rows; it writes only the scratch column. -/
theorem pcTabDecode_initialized {lim : Limits} {P : Program}
    {d t pFactors pFactor pConvert pRank pRow : ℕ} {a b : State} {r : Set ℤ}
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (walshInverseDecodeBody pFactors pConvert pRank) a b t)
    (hS : OracleWalshInitializedRange r (a.loc 1) (a.loc 3))
    (hP : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      OracleWalshInitializedRange r (a.loc 4+i*a.loc 3) (a.loc 3)) :
    ∃ r', OracleNativeInitializedExec lim P d (walshInverseDecodeBody pFactors pConvert pRank)
      a b t r r' ∧ pcTabFrame (a.loc 1) (a.loc 3) a.mem b.mem := by
  have reg (σ : State) (live : Set ℤ) (es : List Expr)
      (hes : ∀ e ∈ es, oracleNativeRegisterExpr e = true) :
      ∀ e ∈ es, OracleNativeExpressionReads σ live e :=
    fun e he => oracleNativeRegisterExpr_reads (hes e he) σ live
  unfold walshInverseDecodeBody at h ⊢
  cases h with | seq c1 h =>
  cases h with | seq c2 h =>
  cases h with | seq c3 h =>
  cases h with | seq c4 h =>
  cases h with | seq c5 c6 =>
  -- first factor expansion
  cases c1 with | call a1 l1 d1 s1 =>
  rw [hFactors,Option.some.injEq] at l1
  cases l1
  obtain ⟨r1,t1,f1⟩ := pcTabFactors_initialized hFactor s1 (by simpa [frame,Expr.val] using hP)
  -- first conversion
  cases c2 with | call a2 l2 d2 s2 =>
  rw [hConvert,Option.some.injEq] at l2
  cases l2
  obtain ⟨r2,t2,f2⟩ := pcTabSigns_initialized (r := r1) s2
    (by simpa [frame,Expr.val] using hS.mono t1.keeps)
  -- rank
  cases c3 with | call a3 l3 d3 s3 =>
  rw [hRank,Option.some.injEq] at l3
  cases l3
  obtain ⟨t3,f3⟩ := oracleLightWalshLocatorRank_initialized (r := r2) hRow
    (by simpa [frame,Expr.val,Function.update_of_ne] using hS.mono (t1.keeps.trans t2.keeps))
    (by
      intro i hi hb
      have := hRows i hi (by simpa [frame,Expr.val,Function.update_of_ne] using hb)
      simpa [frame,Expr.val,Function.update_of_ne] using this.mono (t1.keeps.trans t2.keeps)) s3
  -- second factor expansion
  cases c4 with | call a4 l4 d4 s4 =>
  rw [hFactors,Option.some.injEq] at l4
  cases l4
  obtain ⟨r4,t4,f4⟩ := pcTabFactors_initialized (r := r2) hFactor s4
    (by simpa [frame,Expr.val,Function.update_of_ne] using hP.mono (t1.keeps.trans t2.keeps))
  -- second conversion
  cases c5 with | call a5 l5 d5 s5 =>
  rw [hConvert,Option.some.injEq] at l5
  cases l5
  obtain ⟨r5,t5,f5⟩ := pcTabSigns_initialized (r := r4) s5
    (by simpa [frame,Expr.val,Function.update_of_ne] using
      hS.mono (t1.keeps.trans (t2.keeps.trans t4.keeps)))
  cases c6 with | set a6 =>
  refine ⟨r5,.seq (.call a1 (reg _ _ _ (by decide)) hFactors d1 t1)
    (.seq (.call a2 (reg _ _ _ (by decide)) hConvert d2 t2)
    (.seq (.call a3 (reg _ _ _ (by decide)) hRank d3 t3)
    (.seq (.call a4 (reg _ _ _ (by decide)) hFactors d4 t4)
    (.seq (.call a5 (reg _ _ _ (by decide)) hConvert d5 t5)
      (.set a6 (by simp [OracleNativeExpressionReads])))))),?_⟩
  simp only [frame,Expr.val,List.map,List.getD_cons_succ,List.getD_cons_zero,
    Function.update_of_ne (show (1:ℕ) ≠ 5 by decide),
    Function.update_of_ne (show (3:ℕ) ≠ 5 by decide),
    Function.update_of_ne (show (1:ℕ) ≠ 6 by decide),
    Function.update_of_ne (show (3:ℕ) ≠ 6 by decide)]
    at f1 f2 f3 f4 f5 ⊢
  exact f1.trans (f2.trans (fun z _ => by rw [f3]) |>.trans (f4.trans f5))

/-- Statements without stores or calls. -/
def pcTabPure : Stmt → Bool
  | .skip | .set _ _ => true
  | .store _ _ | .call _ _ _ => false
  | .seq s t => pcTabPure s && pcTabPure t
  | .ite _ s t => pcTabPure s && pcTabPure t
  | .while _ s => pcTabPure s

theorem pcTabPure_mem {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State}
    (h : Exec lim P d s a b t) (hs : pcTabPure s = true) : b.mem = a.mem := by
  induction h with
  | skip | set => rfl
  | store => simp [pcTabPure] at hs
  | call => simp [pcTabPure] at hs
  | seq _ _ ih₁ ih₂ =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact (ih₂ hs.2).trans (ih₁ hs.1)
  | iteTrue _ _ _ ih =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact ih hs.1
  | iteFalse _ _ _ ih =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact ih hs.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ =>
    exact (ih₂ hs).trans (ih₁ (by simpa [pcTabPure] using hs))

/-- The retained-cap scan (frame `[scratch,count,bits,rows]`) reads each cap record, the
mask it points to and the scratch column; it writes nothing. -/
theorem pcTabCaps_initialized {lim : Limits} {P : Program} {d t pCount : ℕ}
    {a b : State} {r : Set ℤ}
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalRetainedCapsBody pCount) a b t)
    (hS : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hRec : OracleWalshInitializedRange r (a.loc 3) (2*a.loc 1))
    (hMask : ∀ j : ℤ, 0 ≤ j → j < a.loc 1 →
      OracleWalshInitializedRange r (a.mem (a.loc 3+2*j).toNat) (a.loc 2)) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRetainedCapsBody pCount)
      a b t r r ∧ b.mem = a.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (v 6 <' v 1)
        ((.call pCount [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1] 5 ;;
          .ite (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) (.set 4 (k 0)) .skip ;;
          .set 5 (k 0)) ;; .set 6 (v 6 +' k 1)))
      (hLoc : ∀ j < 4, before.loc j = a.loc j) (h6 : 0 ≤ before.loc 6)
      (hMem : before.mem = a.mem) :
      OracleNativeInitializedExec lim P dep code before after work r r ∧ after.mem = a.mem := by
    induction hRun with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have h0 := hLoc 0 (by decide)
      have h1 := hLoc 1 (by decide)
      have h2 := hLoc 2 (by decide)
      have h3 := hLoc 3 (by decide)
      have hLt : before.loc 6 < a.loc 1 := by simpa [Cond.Holds,Expr.val,h1] using hCond
      have hR0 : a.loc 3 + 2*before.loc 6 ∈ r := hRec _ (by omega) (by omega)
      have hR1 : a.loc 3 + 2*before.loc 6 + 1 ∈ r := by
        have := hRec (2*before.loc 6+1) (by omega) (by omega)
        rwa [← add_assoc] at this
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      cases hBody with | seq hCall hRest =>
      cases hRest with | seq hIte hZero =>
      cases hZero with | set hZero =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hCount,Option.some.injEq] at hLink
      cases hLink
      have hSubMem := pcTabPure_mem hSub (by decide)
      have hTrace := walshRegionalCount_initialized (r := r) hSub (by
        intro i hi hb
        simp only [frame,Expr.val,Op.eval,List.map,List.getD_cons_succ,List.getD_cons_zero,
          h0,h2,h3,hMem] at hb ⊢
        exact ⟨hMask _ h6 hLt i hi hb,hS i hi hb⟩)
      have hReadArgs : ∀ e ∈ [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1],
          OracleNativeExpressionReads before r e := by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h3] using hR0
      have hCallTrace :=
        OracleNativeInitializedExec.call (x := 5) hArgs hReadArgs hCount hDepth hTrace
      have hCondR (σ : State) (hσ3 : σ.loc 3 = a.loc 3) (hσ6 : σ.loc 6 = before.loc 6) :
          OracleNativeConditionReads σ r (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) := by
        simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,
          hσ3,hσ6] using hR1
      cases hIte with
      | iteTrue hs hc hSet =>
        cases hSet with | set hSet =>
        obtain ⟨hTail,hEnd⟩ := ih rfl
          (fun j hj => by
            have : j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 := by omega
            simp [Function.update_of_ne this.1,Function.update_of_ne this.2.1,
              Function.update_of_ne this.2.2,hLoc j hj])
          (by simp [Expr.val,Op.eval]; omega) (by simpa using hSubMem.trans hMem)
        exact ⟨.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.seq hCallTrace (.seq (.iteTrue hs hc
            (hCondR _ (by simp [Function.update_of_ne,h3]) (by simp [Function.update_of_ne]))
            (.set hSet (by simp [OracleNativeExpressionReads])))
            (.set hZero (by simp [OracleNativeExpressionReads]))))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
      | iteFalse hs hc hSkip =>
        cases hSkip
        obtain ⟨hTail,hEnd⟩ := ih rfl
          (fun j hj => by
            have : j ≠ 5 ∧ j ≠ 6 := by omega
            simp [Function.update_of_ne this.1,Function.update_of_ne this.2,hLoc j hj])
          (by simp [Expr.val,Op.eval]; omega) (by simpa using hSubMem.trans hMem)
        exact ⟨.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.seq hCallTrace (.seq (.iteFalse hs hc
            (hCondR _ (by simp [Function.update_of_ne,h3]) (by simp [Function.update_of_ne])) .skip)
            (.set hZero (by simp [OracleNativeExpressionReads]))))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalRetainedCapsBody Stmt.for at h ⊢
  cases h with | seq hOne h =>
  cases hOne with | set hOne =>
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨hTrace,hMem⟩ := loop hLoop rfl
    (fun j hj => by
      have : j ≠ 4 ∧ j ≠ 6 := by omega
      simp [Function.update_of_ne this.1,Function.update_of_ne this.2])
    (by simp [Expr.val]) rfl
  cases hRet with | set hRet =>
  exact ⟨.seq (.set hOne (by simp [OracleNativeExpressionReads]))
    (.seq (.seq (.set hZero (by simp [OracleNativeExpressionReads])) hTrace)
      (.set hRet (by simp [OracleNativeExpressionReads]))),hMem⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_TabInitB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# T-init-2, part B: the address evaluator, the table builder and the catalog loop

The address evaluator reads its six-word context, runs the decoder (which writes only the
scratch column) and the cap scan. The table builder is the ordinal-row loop with a callee
that may write outside a kept region (`pcTabTranslation_initialized`, the scratch-writing
analogue of `oracleLightWalshTranslationTable_initialized`). The catalog loop gives each
block its table row and context. Together they prove `PCCatalogTablesInit`.
-/

namespace APSPResearch
namespace Frontier

open Light

theorem pcTabFrame.outside {base n z : ℕ} {μ μ' : ℕ → ℤ}
    (h : pcTabFrame (base : ℤ) (n : ℤ) μ μ') (hz : Outside base n z) : μ' z = μ z :=
  h z fun i hi hb => by unfold Outside at hz; omega

/-- The address evaluator (frame `[_,_,w,ctx]`) reads the context `ctx..ctx+5`, then the
decoder and cap-scan inputs; it writes only the scratch column. -/
theorem pcTabAddress_initialized {lim : Limits} {P : Program}
    {d t pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M scratch powers matrix count rows ctx : ℕ} {mask : ℕ → ℕ} {a b : State} {r : Set ℤ}
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalAddressBody pDecode pCaps) a b t)
    (hA3 : a.loc 3 = (ctx : ℤ))
    (hCtx : Seg a.mem ctx [scratch,powers,M,matrix,count,rows])
    (hRecs : ∀ j < count, a.mem (rows+2*j) = (mask j : ℤ))
    (hCtxApart : Apart scratch M ctx 6) (hRowsApart : Apart scratch M rows (2*count))
    (hCtxL : OracleWalshInitializedRange r ctx 6)
    (hSL : OracleWalshInitializedRange r scratch M)
    (hPL : OracleWalshInitializedRange r powers M)
    (hML : OracleWalshInitializedRange r matrix ((M*M : ℕ) : ℤ))
    (hRL : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hMaskL : ∀ j < count, OracleWalshInitializedRange r (mask j) M) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalAddressBody pDecode pCaps)
      a b t r r' ∧ pcTabFrame scratch M a.mem b.mem := by
  have hc (j : ℕ) (hj : j < 6) : a.mem ((ctx : ℤ)+j).toNat =
      [(scratch : ℤ),powers,M,matrix,count,rows].getD j 0 := by
    rw [show ((ctx : ℤ)+j).toNat = ctx+j by omega]
    have := hCtx j (by simpa using hj)
    rw [this]
    interval_cases j <;> rfl
  have h0 := hc 0 (by decide)
  have h0' : a.mem ctx = scratch := by simpa using hCtx 0 (by simp)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat,Nat.cast_one,List.getD_cons_zero,
    List.getD_cons_succ] at h0 h1 h2 h3 h4 h5
  have hcl (j : ℕ) (hj : j < 6) : (ctx : ℤ)+j ∈ r := hCtxL j (by omega) (by omega)
  unfold oracleLightPhysicalRegionalAddressBody at h ⊢
  cases h with | seq c1 c2 =>
  cases c1 with | call a1 l1 d1 s1 =>
  rw [hDecoder,Option.some.injEq] at l1
  cases l1
  have hArgs1 : [v 2,Light.M (v 3),Light.M (v 3 +' k 1),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 3)].map (·.val a) =
      [a.loc 2,(scratch : ℤ),powers,M,matrix] := by
    have e0 : a.mem ((ctx : ℤ)).toNat = scratch := by simpa using h0
    simp only [List.map,Expr.val,Op.eval,hA3,e0,Nat.cast_one,Nat.cast_ofNat,h1,h2,h3]
  rw [hArgs1] at s1
  obtain ⟨r1,t1,f1⟩ := pcTabDecode_initialized hFactors hFactor hConvert hRank hRow s1
    (by simpa [frame] using hSL) (by simpa [frame] using hPL)
    (by
      intro i hi hb
      simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at hb ⊢
      intro j hj hjb
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hn : n < M := by exact_mod_cast hb
      have hm : m < M := by exact_mod_cast hjb
      have hlt : n*M+m < M*M := by nlinarith
      have := hML ((n*M+m : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt)
      simpa [add_assoc] using this)
  simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at f1
  rw [← hArgs1] at t1
  have hReads1 : ∀ e ∈ [v 2,Light.M (v 3),Light.M (v 3 +' k 1),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 3)],
      OracleNativeExpressionReads a r e := by
    have := hcl 0 (by decide); have := hcl 1 (by decide); have := hcl 2 (by decide)
    have := hcl 3 (by decide)
    simp_all [OracleNativeExpressionReads,Expr.val,Op.eval]
  have T1 := OracleNativeInitializedExec.call (x := 4) a1 hReads1 hDecoder d1 t1
  -- memory after the decoder
  set σ1 : State := ⟨Function.update a.loc 4 _,_⟩ with hσ1
  have hKeepCtx (j : ℕ) (hj : j < 6) : σ1.mem ((ctx : ℤ)+j).toNat = a.mem ((ctx : ℤ)+j).toNat := by
    rw [show ((ctx : ℤ)+j).toNat = ctx+j by omega]
    exact f1.outside (by unfold Apart at hCtxApart; unfold Outside; omega)
  have hσ3 : σ1.loc 3 = (ctx : ℤ) := by simp [hσ1,Function.update_of_ne,hA3]
  cases c2 with | call a2 l2 d2 s2 =>
  rw [hCaps,Option.some.injEq] at l2
  cases l2
  have hArgs2 : [Light.M (v 3),Light.M (v 3 +' k 4),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 5)].map (·.val σ1) =
      [(scratch : ℤ),count,M,rows] := by
    have k0 := hKeepCtx 0 (by decide); have k2 := hKeepCtx 2 (by decide)
    have k4 := hKeepCtx 4 (by decide); have k5 := hKeepCtx 5 (by decide)
    simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat] at k0 k2 k4 k5
    simp only [List.map,Expr.val,Op.eval,hσ3,Nat.cast_ofNat,k0,k2,k4,k5,h0,h2,h4,h5]
  rw [hArgs2] at s2
  obtain ⟨t2,m2⟩ := pcTabCaps_initialized (r := r1) hCount s2
    (by simpa [frame] using hSL.mono t1.keeps)
    (by simpa [frame] using hRL.mono t1.keeps)
    (by
      intro j hj hjb
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hn : n < count := by simpa [frame] using hjb
      have hEq : σ1.mem ((rows : ℤ)+2*(n : ℤ)).toNat = (mask n : ℤ) := by
        rw [show ((rows : ℤ)+2*(n : ℤ)).toNat = rows+2*n by omega]
        rw [f1.outside (by unfold Apart at hRowsApart; unfold Outside; omega)]
        exact hRecs n hn
      simpa [frame,hEq] using (hMaskL n hn).mono t1.keeps)
  rw [← hArgs2] at t2
  have hReads2 : ∀ e ∈ [Light.M (v 3),Light.M (v 3 +' k 4),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 5)],
      OracleNativeExpressionReads σ1 r1 e := by
    have := t1.keeps (hcl 0 (by decide)); have := t1.keeps (hcl 2 (by decide))
    have := t1.keeps (hcl 4 (by decide)); have := t1.keeps (hcl 5 (by decide))
    simp_all [OracleNativeExpressionReads,Expr.val,Op.eval]
  exact ⟨r1,.seq T1 (.call a2 hReads2 hCaps d2 t2),fun z hz => by simp only [m2]; exact f1 z hz⟩

/-- The ordinal-row loop when the callee may write outside a kept region: each callee run
is initialized and preserves the kept cells. -/
theorem pcTabTranslation_initialized
    {lim : Limits} {P : Program} {d t pRoute : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hRoute : P[pRoute]? = some callee)
    (h : Exec lim P d (walshTranslationTableBody pRoute) a b t)
    (hSearch : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ mem after work live, r ⊆ live →
      (∀ z, keep z → mem z = a.mem z) →
      Exec lim P (d+1) callee ⟨frame [a.loc 2,a.loc 3,i,a.loc 4],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame [a.loc 2,a.loc 3,i,a.loc 4],mem⟩ after work live final ∧
        ∀ z, keep z → after.mem z = mem z) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute) a b t r final ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  let body := .call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 5 <' v 1) (body ;; .set 5 (v 5 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j ≠ 5, j ≠ 6 → before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 5)
      (hStable : ∀ z, keep z → before.mem z = a.mem z) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        (∀ z, keep z → after.mem z = a.mem z) := by
    induction hRun generalizing live with
    | @whileFalse dep before c step hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by trivial),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j ≠ 5) (hk : j ≠ 6) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by simp [body,hj,hk])).trans (hLoc j hj hk)
      cases hStep with | seq hBody hInc =>
      change Exec lim P dep
        (.call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)) _ _ _ at hBody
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
      obtain ⟨ready,hTrace,hKept⟩ := hSearch _ hIndex hLt _ _ _ live hLive hStable hSub
      cases hStore with | store hs0 hs1 hs2 =>
      cases hInc with | set hSet =>
      have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := ready)
        hs0 hs1 hs2 (by trivial) (by trivial)
      obtain ⟨final,hTail,hPreserved⟩ := ih rfl rfl _
        (hLive.trans (hTrace.keeps.trans hStored.keeps))
        hFixed (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz
          simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 6),
            Function.update_of_ne (by decide : 5 ≠ 6),hLoc 0 (by decide) (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hKept z hz]
          exact hStable z hz)
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRoute hDepth
          (by rwa [hArgsEq])) hStored) (.set hSet (by trivial))) hTail,hPreserved⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshTranslationTableBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hPreserved⟩ := loop hLoop rfl rfl r Set.Subset.rfl
    (fun j hj _ => by simp [Function.update_of_ne hj]) (by simp [Expr.val]) (fun _ _ => rfl)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial)),hPreserved⟩

/-- One block's table row (frame `[dst,2^M,_,_,ctx]`): writes only `dst..dst+2^M` and
the scratch column. -/
theorem pcTabBuild_initialized {lim : Limits} {P : Program}
    {d t pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M scratch powers matrix count rows ctx dst : ℕ} {mask : ℕ → ℕ} {a b : State} {r : Set ℤ}
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (walshTranslationTableBody pEval) a b t)
    (hA0 : a.loc 0 = (dst : ℤ)) (hA1 : a.loc 1 = ((2^M : ℕ) : ℤ)) (hA4 : a.loc 4 = (ctx : ℤ))
    (hCtx : Seg a.mem ctx [scratch,powers,M,matrix,count,rows])
    (hRecs : ∀ j < count, a.mem (rows+2*j) = (mask j : ℤ))
    (hCtxApart : Apart scratch M ctx 6) (hRowsApart : Apart scratch M rows (2*count))
    (hCtxDst : Apart dst (2^M) ctx 6) (hRowsDst : Apart dst (2^M) rows (2*count))
    (hCtxL : OracleWalshInitializedRange r ctx 6)
    (hSL : OracleWalshInitializedRange r scratch M)
    (hPL : OracleWalshInitializedRange r powers M)
    (hML : OracleWalshInitializedRange r matrix ((M*M : ℕ) : ℤ))
    (hRL : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hMaskL : ∀ j < count, OracleWalshInitializedRange r (mask j) M) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTranslationTableBody pEval) a b t r r' ∧
      ∀ z, Outside dst (2^M) z → Outside scratch M z → b.mem z = a.mem z := by
  let keep : ℕ → Prop := fun z => Outside dst (2^M) z ∧ Outside scratch M z
  obtain ⟨final,hTrace,hKeep⟩ := pcTabTranslation_initialized keep
    (by
      intro i hi hb z hz
      rw [hA0]
      rw [hA1] at hb
      have := hz.1
      unfold Outside at this
      omega) hEval h
    (by
      intro i hi hb mem after work live hLive hStable hRun
      have hCtx' : Seg mem ctx [scratch,powers,M,matrix,count,rows] := by
        intro j hj
        have hj' : j < 6 := by simpa using hj
        rw [hStable _ ⟨by unfold Apart at hCtxDst; unfold Outside; omega,
          by unfold Apart at hCtxApart; unfold Outside; omega⟩]
        exact hCtx j hj
      have hRecs' : ∀ j < count, mem (rows+2*j) = (mask j : ℤ) := by
        intro j hj
        rw [hStable _ ⟨by unfold Apart at hRowsDst; unfold Outside; omega,
          by unfold Apart at hRowsApart; unfold Outside; omega⟩]
        exact hRecs j hj
      obtain ⟨r',hT,hF⟩ := pcTabAddress_initialized (ctx := ctx) (mask := mask)
        hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hRun
        (by simp [frame,hA4]) hCtx' hRecs' hCtxApart hRowsApart (hCtxL.mono hLive)
        (hSL.mono hLive) (hPL.mono hLive) (hML.mono hLive) (hRL.mono hLive)
        (fun j hj => (hMaskL j hj).mono hLive)
      exact ⟨r',hT,fun z hz => hF.outside hz.2⟩)
  exact ⟨final,hTrace,fun z h1 h2 => hKeep z ⟨h1,h2⟩⟩

/-- (T-init-2) Every catalog table run with dense-live inputs is initialized. -/
theorem pcCatalogTablesInit_proof : PCCatalogTablesInit := by
  intro d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow M kk
    tables blocks contexts scratch powers count lim P μ Γ Q B sites cap matrix rows mask
    he hBuild hEval hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hDepth hGood
    hInverse hTables hContexts hApart hScratch hPowers hMatrix hRows hMask hKeep hPowData
    hMatrixData hCtxData hMaskData hRecords hCap hSpace hWidth hBlocks hSix live out t
    hTL hCL hSL hPL hML hRL hMkL hExec
  have hc := hKeep contexts (6*blocks) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 4 <' v 2)
        (.call pBuild [v 0 +' v 1 *' v 4,v 1,k 1,k 0,v 3 +' k 6 *' v 4] 5 ;; .set 4 (v 4 +' k 1)))
      (cur : Set ℤ) (hLive : live ⊆ cur)
      (h0 : before.loc 0 = tables) (h1 : before.loc 1 = ((2^M : ℕ) : ℤ))
      (h2 : before.loc 2 = blocks) (h3 : before.loc 3 = contexts) (h4 : 0 ≤ before.loc 4)
      (hMem : ∀ z, Outside tables (2^M*blocks) z → Outside scratch M z → before.mem z = μ z) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work cur r' := by
    induction hRun generalizing cur with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨cur,.whileFalse hSafe hStop (by trivial)⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 4 < blocks := by simpa [Cond.Holds,Expr.val,h2] using hCond
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h4
      have hnb : n < blocks := by omega
      have hW := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hnb)
      rw [Nat.mul_succ] at hW
      have hm := hKeep (matrix n) (M*M) (Or.inr (Or.inr ⟨n,hnb,Or.inl ⟨rfl,rfl⟩⟩))
      have hr := hKeep (rows n) (2*count) (Or.inr (Or.inr ⟨n,hnb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
      have hRead {base len : ℕ}
          (h : Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
          (j : ℕ) (hj : j < len) : before.mem (base+j) = μ (base+j) := by
        obtain ⟨hd,hs⟩ := h
        unfold Apart at hd hs
        exact hMem _ (by unfold Outside; omega) (by unfold Outside; omega)
      cases hStep with | seq hCall hInc =>
      cases hInc with | set hInc =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hBuild,Option.some.injEq] at hLink
      cases hLink
      subst dep
      obtain ⟨r',hT,hF⟩ := pcTabBuild_initialized (r := cur) (dst := tables+2^M*n)
        (ctx := contexts+6*n) (matrix := matrix n) (rows := rows n) (mask := mask n)
        (scratch := scratch) (powers := powers) (count := count)
        hEval hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hSub
        (by simp [frame,Expr.val,Op.eval,h0,h1,hn])
        (by simp [frame,Expr.val,h1])
        (by simp [frame,Expr.val,Op.eval,h3,hn])
        (by
          intro j hj
          have hj' : j < 6 := by simpa using hj
          rw [Nat.add_assoc,hRead hc _ (by omega),← Nat.add_assoc]
          exact hCtxData n hnb j hj)
        (by
          intro j hj
          rw [hRead hr _ (by omega)]
          simpa using hRecords n hnb j hj 0 (by simp))
        (by have := hc.2; unfold Apart at this ⊢; omega)
        hr.2
        (by have := hc.1; unfold Apart at this ⊢; omega)
        (by have := hr.1; unfold Apart at this ⊢; omega)
        (fun i hi hb => hLive (by
          have := hCL (6*n+i) (by omega) (by omega)
          push_cast at this ⊢
          rwa [add_assoc]))
        (fun i hi hb => hLive (hSL i hi hb)) (fun i hi hb => hLive (hPL i hi hb))
        (fun i hi hb => hLive (by
          have := hML n hnb i hi (by push_cast at hb ⊢; exact hb)
          exact this))
        (fun i hi hb => hLive (by
          have := hRL n hnb i hi (by push_cast at hb ⊢; exact hb)
          exact this))
        (fun j hj i hi hb => hLive (hMkL n hnb j hj i hi hb))
      obtain ⟨final,hTail⟩ := ih rfl rfl r' (hLive.trans hT.keeps)
        (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
        (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
        (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz hs
          refine (hF z (by unfold Outside at hz ⊢; omega) hs).trans (hMem z hz hs))
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.call hArgs (fun e he => oracleNativeRegisterExpr_reads
          (by simp at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hBuild hDepth hT)
          (.set hInc (by trivial))) hTail⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalCatalogTablesBody Stmt.for at hExec ⊢
  cases hExec with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace⟩ := loop hLoop rfl rfl live subset_rfl (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [Expr.val])
    (fun _ _ _ => rfl)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial))⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageWr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: write windows and straight-line rules

`WrR outB F o len μ μ' r r'`: from `μ` to `μ'` the window `[outB+o, outB+o+len)` was filled with
`F (o+q)` at `outB+o+q`, nothing else changed, and the live set grew by the window.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

def WrR (outB : ℕ) (F : ℕ → ℤ) (o len : ℕ) (μ μ' : ℕ → ℤ) (r r' : Set ℤ) : Prop :=
  (∀ z, (z < outB+o ∨ outB+o+len ≤ z) → μ' z = μ z) ∧
  (∀ q < len, μ' (outB+o+q) = F (o+q)) ∧ r ⊆ r' ∧ ∀ q < len, ((outB+o+q : ℕ) : ℤ) ∈ r'

theorem WrR.zero {outB : ℕ} {F : ℕ → ℤ} {o : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} :
    WrR outB F o 0 μ μ r r :=
  ⟨fun _ _ => rfl, fun q hq => absurd hq (by omega), le_rfl, fun q hq => absurd hq (by omega)⟩

theorem WrR.trans {outB : ℕ} {F : ℕ → ℤ} {o l1 l2 : ℕ} {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ}
    (h1 : WrR outB F o l1 μ μ1 r r1) (h2 : WrR outB F (o+l1) l2 μ1 μ2 r1 r2) :
    WrR outB F o (l1+l2) μ μ2 r r2 := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  refine ⟨fun z hz => ?_, fun q hq => ?_, a3.trans b3, fun q hq => ?_⟩
  · rw [b1 z (by omega), a1 z (by omega)]
  · by_cases hq1 : q < l1
    · rw [b1 _ (by omega)]; exact a2 q hq1
    · have := b2 (q-l1) (by omega)
      rw [show outB+o+q = outB+(o+l1)+(q-l1) by omega, this]
      congr 1; omega
  · by_cases hq1 : q < l1
    · exact b3 (a4 q hq1)
    · have := b4 (q-l1) (by omega)
      rw [show outB+o+q = outB+(o+l1)+(q-l1) by omega]; exact this

theorem WrR.snoc {outB : ℕ} {F : ℕ → ℤ} {o len : ℕ} {μ μ1 : ℕ → ℤ} {r r1 : Set ℤ} {v : ℤ}
    (h : WrR outB F o len μ μ1 r r1) (hv : v = F (o+len)) :
    WrR outB F o (len+1) μ (Function.update μ1 (outB+o+len) v) r
      (insert (((outB+o+len : ℕ)) : ℤ) r1) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨fun z hz => ?_, fun q hq => ?_, a3.trans (Set.subset_insert _ _), fun q hq => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact a1 z (by omega)
  · by_cases hq1 : q < len
    · rw [Function.update_of_ne (by omega)]; exact a2 q hq1
    · obtain rfl : q = len := by omega
      rw [Function.update_self, hv]
  · by_cases hq1 : q < len
    · exact Set.mem_insert_of_mem _ (a4 q hq1)
    · obtain rfl : q = len := by omega
      exact Set.mem_insert _ _

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setAtThen' {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he hre le_rfl ⟨by rw [hev], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `OracleLightLowRaggedReadoutBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Exact clock of the verified ragged restore and shared-table low
readout. The endpoint count includes the signed-run coordinate. -/
def oracleLightRaggedToLowReadoutTime (sites translations width endpoints : ℕ) : ℕ :=
  let copies := selectorLowChannelCardPrefix sites translations width
  selectorLowRaggedRestoreZeroTime (endpoints*copies) width+
    selectorLowChannelCardinalityTime sites translations width+
    selectorLowResidualWeightsTime sites width+
    (endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90)+31+22

/-- Recover the same per-endpoint readout charge used by the low phase.
The shared Pascal preparation contributes one cubic term per trial. -/
theorem oracleLightRaggedToLowReadoutTime_le {sites translations width endpoints : ℕ}
    (hWidth : width ≤ sites) (hEndpoints : 1 ≤ endpoints) :
    oracleLightRaggedToLowReadoutTime sites translations width endpoints ≤
      8*(endpoints*selectorLowWitnessReadoutTime
        (selectorLowChannelCardPrefix sites translations width) 1 width)+1000*(sites+1)^3 := by
  let copies := selectorLowChannelCardPrefix sites translations width
  let batch := selectorLowMatchedScalarBatchTime copies width
  have hRestore := selectorLowRaggedRestoreZeroTime_le (endpoints*copies) width
  unfold selectorLowRaggedRestoreTime at hRestore
  have hFinish : selectorLowEndpointRecordTime ≤ 300 := by decide +kernel
  have hShared : width*(60*(sites+1)^2+195) ≤ 255*(sites+1)^3 := calc
    _ ≤ (sites+1)*(60*(sites+1)^2+195*(sites+1)^2) := by
      have hOne : 1 ≤ (sites+1)^2 := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hCard : width*(13*copies) ≤ endpoints*(13*copies*width) := by
    rw [show width*(13*copies) = 13*copies*width by ring]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hPer : (40*width+250)*2*copies +
      (13*copies*width + selectorLowEndpointRecordTime+100+batch+160) ≤
      8*selectorLowWitnessReadoutTime copies 1 width := by
    unfold selectorLowWitnessReadoutTime
    simp only [Nat.mul_one,Nat.one_mul]
    nlinarith [Nat.zero_le (copies*width),Nat.zero_le batch]
  have hPaid := Nat.mul_le_mul_left endpoints hPer
  change endpoints*((40*width+250)*2*copies +
      (13*copies*width + selectorLowEndpointRecordTime+100+batch+160)) ≤ _ at hPaid
  have hOne : 1 ≤ (sites+1)^3 := Nat.one_le_pow _ _ (by omega)
  unfold oracleLightRaggedToLowReadoutTime selectorLowChannelCardinalityTime selectorLowResidualWeightsTime
  change selectorLowRaggedRestoreZeroTime (endpoints*copies) width+
    (width*(30*(sites+1)^2+13*copies+130)+25)+(width*(30*(sites+1)^2+65)+25)+
      (endpoints*(selectorLowEndpointRecordTime+100)+20+(endpoints*(batch+160)+20)+90)+31+22 ≤ _
  have hSplit : width*(30*(sites+1)^2+13*copies+130)+width*(30*(sites+1)^2+65) =
      width*(60*(sites+1)^2+195)+width*(13*copies) := by ring
  nlinarith only [hRestore,hShared,hCard,hPaid,hOne,hSplit]

theorem oracleLightLowChannelCardPrefix_eq (M translations width : ℕ) :
    selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) translations width =
      (lowRunChannels M width).card*translations := by
  rw [lowRunChannels_card,selectorLowChannelCardPrefix]
  simp [LowRunSite,Fintype.card_sum,two_mul]

/-- The binary physical bands fit all three native low accumulator
guards at the canonical workspace word bound. -/
theorem oracleLightPhysicalLowReadout_word_le
    {n M k left right : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hMiddle : 3*M ≤ Nat.log 2 n+1) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    let width := selectorLowFullFoldCutoff M
    let copies := selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (left*right) width
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    let W := (2 : ℤ)^Fintype.card (LowRunSite M)
    B ≤ (2*n : ℤ)^132 ∧ W ≤ (2*n : ℤ)^132 ∧
      (width : ℤ)*B^2 ≤ (2*n : ℤ)^132 ∧
      (width : ℤ)^2*W*B^2 ≤ (2*n : ℤ)^132 ∧
      (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ (2*n : ℤ)^132 := by
  intro width copies B W
  let L := Nat.log 2 n+1
  have hSites : Fintype.card (LowRunSite M) = 2*M := by simp [LowRunSite, two_mul]
  have hChannels : (lowRunChannels M width).card ≤ 2^(2*M) := by
    unfold lowRunChannels
    simpa only [Finset.card_powerset, Finset.card_univ, hSites] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (LowRunSite M)).powerset)
        (fun s => s.card < width))
  have hCopies : copies ≤ 2^(4*L) := calc
    _ = (lowRunChannels M width).card*(left*right) :=
      oracleLightLowChannelCardPrefix_eq M (left*right) width
    _ ≤ 2^(2*M)*(2^M*2^M) := Nat.mul_le_mul hChannels (Nat.mul_le_mul hLeft hRight)
    _ = 2^(4*M) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [L] at *; omega)
  have hWidth : width ≤ 2^(4*L) :=
    (selectorLowFullFoldCutoff_legal hM).2.2.1.trans
      ((show 2*M ≤ 4*L by dsimp [L] at *; omega).trans Nat.lt_two_pow_self.le)
  have hBase : (2 : ℤ)^L ≤ 2*n := by
    exact_mod_cast (show 2^L ≤ 2*n from by
      unfold L
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have hPower : (2 : ℤ)^(21*(4*L)) ≤ (2*n : ℤ)^132 := by
    rw [show 21*(4*L) = L*84 by omega,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hBase _).trans
      (pow_le_pow_right₀ (by omega) (by decide : 84 ≤ 132))
  obtain ⟨hB,hW,hDot,hCopy,hBatch⟩ := selectorLowRegionalBatchWord_le
    (M := M) (k := k) (inputBound := 1) hDim (Nat.one_le_pow _ _ (by decide)) hCopies hWidth
  simp only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] at hB hDot hCopy hBatch
  change (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) ≤ _ at hB
  simpa only [W,hSites,B] using
    And.intro (hB.trans hPower) (And.intro (hW.trans hPower)
      (And.intro (hDot.trans hPower) (And.intro (hCopy.trans hPower) (hBatch.trans hPower))))

/-- Under logarithmic shape bounds, the executed restore and readout cost
one low-channel inventory times a fourth power of the input logarithm. -/
theorem oracleLightRaggedToLowReadout_gridFuel_le {M endpoints translations L K : ℕ}
    (hM : 0 < M) (hL : 1 ≤ L) (hMiddle : 3*M ≤ L)
    (hEndpoints : 1 ≤ endpoints) (hTranslations : translations ≤ K*L^2) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let channels := (lowRunChannels M width).card
    oracleLightRaggedToLowReadoutTime sites translations width endpoints ≤
      (21000*K+12000)*(endpoints*(channels+1))*L^4 := by
  intro sites width channels
  let copies := selectorLowChannelCardPrefix sites translations width
  have hCopies : copies = channels*translations := oracleLightLowChannelCardPrefix_eq M translations width
  have hSites : sites = 2*M := by simp [sites,Fintype.card_sum,two_mul]
  have hWidth : width ≤ sites := hSites.symm ▸ (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hW : width+1 ≤ 2*L := by omega
  have hS : sites+1 ≤ 2*L := by omega
  have hBound : selectorLowWitnessReadoutTime copies 1 width ≤ 650*copies*(width+1)^2+130 := by
    simpa only [selectorLowWitnessReadoutTime,Nat.mul_one] using
      selectorLowCyclicReadoutTime_le copies 1 width (by decide)
  have hTerm : 650*copies*(width+1)^2 ≤ 2600*K*channels*L^4 := calc
    _ ≤ 650*(channels*(K*L^2))*(2*L)^2 := by
      rw [hCopies]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTranslations))
        (Nat.pow_le_pow_left hW _)
    _ = _ := by ring
  have hCube : (sites+1)^3 ≤ 8*L^4 := calc
    _ ≤ (2*L)^3 := Nat.pow_le_pow_left hS _
    _ = 8*L^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hOne : 1 ≤ L^4 := Nat.one_le_pow _ _ hL
  have hPos : 1 ≤ endpoints*(channels+1) :=
    Nat.mul_pos (by omega) (by omega)
  have hBase := oracleLightRaggedToLowReadoutTime_le (translations := translations) hWidth hEndpoints
  have hSum : selectorLowWitnessReadoutTime copies 1 width ≤ (2600*K+130)*(channels+1)*L^4 := by
    have hA : 130 ≤ 130*((channels+1)*L^4) := Nat.le_mul_of_pos_right _ (by positivity)
    have hB : 2600*K*channels*L^4 ≤ 2600*K*(channels+1)*L^4 := by gcongr; omega
    nlinarith only [hBound,hTerm,hA,hB]
  have hShared : 1000*(sites+1)^3 ≤ 8000*(endpoints*(channels+1))*L^4 := calc
    _ ≤ 1000*(8*L^4) := Nat.mul_le_mul_left _ hCube
    _ = 8000*L^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hPos)
  have hMain := Nat.mul_le_mul_left (8*endpoints) hSum
  change oracleLightRaggedToLowReadoutTime sites translations width endpoints ≤ _ at hBase
  calc
    _ ≤ 8*(endpoints*selectorLowWitnessReadoutTime copies 1 width)+1000*(sites+1)^3 := hBase
    _ ≤ (8*endpoints)*((2600*K+130)*(channels+1)*L^4)+8000*(endpoints*(channels+1))*L^4 := by
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add hMain hShared
    _ ≤ _ := by
      rw [show (8*endpoints)*((2600*K+130)*(channels+1)*L^4)+8000*(endpoints*(channels+1))*L^4 =
        (20800*K+9040)*(endpoints*(channels+1))*L^4 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

set_option maxHeartbeats 1200000 in
/-- Charge the concrete ragged low readout at saved slot 8. The
translation-pair and signed-run counts are logarithmic shape parameters. -/
theorem oracleLightHostRaggedToLowReadout_le (threshold inflation degree J : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (endpoints translations : ℕ),
        x.n = n → 1 < x.p → 0 < x.s → x.s = fullFoldWitnessBlock n →
        1 ≤ x.U → 3*x.U ≤ n^degree → x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
          (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
        1 ≤ endpoints → endpoints ≤ x.len*(Nat.log 2 n+1)^5 →
        translations ≤ J*(Nat.log 2 n+1)^2 →
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (oracleLightRaggedToLowReadoutTime (Fintype.card (LowRunSite M)) translations
          (selectorLowFullFoldCutoff M) endpoints : ℝ) ≤
          C*(n : ℝ)^(oraclePhaseRate phase ⟨8,by simp [savedFullFoldPhaseSavings]⟩) := by
  let ε : ℝ := 1/10^14
  let δ : ℝ := 1/10^13
  let ψ := binomialEntropy 1 (8024864471460624/10^17)
  let A : ℝ := (21000*(J : ℝ)+12000)*2*(8^ψ+1)*(2/Real.log 2)^10
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hδ : 0 < δ := by norm_num [δ]
  refine ⟨A,hA,?_⟩
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop (10 : ℝ) hδ).eventuallyLE
  filter_upwards [hLog,fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation
    (show 0 < ε by norm_num [ε]),oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hLog hMod hFourth hn
  intro x hp factors endpoints translations hx hp' hs hBlock hU hDegree hpLe hLen hPool hEndpoints hRequest hTranslations
    M phase
  let L := Nat.log 2 n+1
  let width := selectorLowFullFoldCutoff M
  let channels := (lowRunChannels M width).card
  let B := 3-fullFoldWitnessBlockExponent
  let E := (fullFoldWitnessBlockExponent+(phase+ε))*ψ
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hM : 0 < M := by
    change 0 < Nat.clog 4 (x.s*x.p)
    exact Nat.clog_pos (by decide) (by nlinarith)
  have hFit : oracleLightPhysicalTrialFits 4 n x.s x.p := by
    rw [hBlock]
    exact ⟨hn,hFourth x.U x.p factors hU hDegree hpLe hLen hPool⟩
  have hMiddle : 3*M ≤ L := oracleLightPhysicalTrialFits_middle le_rfl hFit
  have hPR : (x.p : ℝ) ≤ (x.n : ℝ)^(phase+ε) := by
    rw [hx]
    exact ((Nat.cast_le (α := ℝ)).mpr hpLe).trans (hMod (3*x.U) hDegree (by omega) factors hLen hPool).2
  obtain ⟨hW0,hHalf,hW,hRatio⟩ := selectorLowFullFoldCutoff_legal hM
  have hBlock' : x.s ≤ fullFoldWitnessBlock x.n := by rw [hx,hBlock]
  have hChan := selectorLowChannels_of_phase (index := 0) (threshold := width) hp (by omega) hs hBlock' 1 (phase+ε) zero_le_one
    (by rwa [one_mul]) hW0 hHalf hRatio
  change (channels : ℝ) ≤ (width : ℝ)*((8 : ℝ)*1)^ψ*(x.n : ℝ)^E at hChan
  rw [hx,mul_one] at hChan
  have hPhase : 0 ≤ phase := by dsimp [phase,fullFoldWitnessBlockExponent]; positivity
  have hPsi : 0 ≤ ψ := by
    unfold ψ binomialEntropy
    simp only [div_one,one_mul]
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have he := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog,neg_mul,sub_eq_add_neg] using he
  have hExp : 0 ≤ E := by
    have hb : 0 ≤ fullFoldWitnessBlockExponent := by norm_num [fullFoldWitnessBlockExponent]
    exact mul_nonneg (add_nonneg hb (add_nonneg hPhase (by norm_num [ε]))) hPsi
  have hOne : (1 : ℝ) ≤ (L : ℝ)*(n : ℝ)^E := by
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)
    exact one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hnR hExp)
  have hChan' : (channels : ℝ)+1 ≤ (8^ψ+1)*(L : ℝ)*(n : ℝ)^E := by
    have hW' : (width : ℝ) ≤ L := by exact_mod_cast (show width ≤ L by omega)
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (by positivity : 0 ≤ (8 : ℝ)^ψ))
      (by positivity : 0 ≤ (n : ℝ)^E)
    linarith only [hChan,hh,hOne,show (8^ψ+1)*(L : ℝ)*(n : ℝ)^E =
      (L : ℝ)*8^ψ*(n : ℝ)^E + (L : ℝ)*(n : ℝ)^E by ring]
  have hLen : (x.len : ℝ) ≤ 2*(n : ℝ)^B := by
    simpa [OracleInst.len,walshNativeBlockCount,Nat.mul_assoc,hx,hBlock,B] using
      selectorWitnessBlockMajorRequests_le hn₁
  have hEP : (endpoints : ℝ) ≤ (2*(n : ℝ)^B)*(L : ℝ)^5 := by
    exact ((Nat.cast_le (α := ℝ)).mpr hRequest).trans
      (by
        push_cast
        rw [show ((Nat.log 2 n : ℕ) : ℝ)+1 = (L : ℝ) by simp [L]]
        exact mul_le_mul_of_nonneg_right hLen (by positivity))
  have hRateLog : (L : ℝ)^10 ≤ (2/Real.log 2)^10*(n : ℝ)^δ := by
    have hLL : (L : ℝ) ≤ (2/Real.log 2)*Real.log n := by
      have h := equalityStageBudget_log_le (degree := 1) (by omega : 2 ≤ n) (show n ≤ n^1 by simp)
      norm_num [L] at h ⊢
      exact h
    have hLog' : (Real.log n)^10 ≤ (n : ℝ)^δ :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hnPos.le δ)] using hLog)
    calc
      _ ≤ ((2/Real.log 2)*Real.log n)^10 := pow_le_pow_left₀ (by positivity) hLL _
      _ = (2/Real.log 2)^10*(Real.log n)^10 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog' (by positivity)
  have hLocal := oracleLightRaggedToLowReadout_gridFuel_le hM (by dsimp [L]; omega)
    hMiddle hEndpoints hTranslations
  dsimp only at hLocal
  calc
    _ ≤ (21000*(J : ℝ)+12000)*((endpoints : ℝ)*(channels+1))*(L : ℝ)^4 := by exact_mod_cast hLocal
    _ ≤ (21000*(J : ℝ)+12000)*(((2*(n : ℝ)^B)*(L : ℝ)^5)*((8^ψ+1)*(L : ℝ)*(n : ℝ)^E))*(L : ℝ)^4 := by
      gcongr
    _ = ((21000*(J : ℝ)+12000)*2*(8^ψ+1))*((n : ℝ)^B*(n : ℝ)^E)*(L : ℝ)^10 := by ring
    _ ≤ ((21000*(J : ℝ)+12000)*2*(8^ψ+1))*((n : ℝ)^B*(n : ℝ)^E)*
        ((2/Real.log 2)^10*(n : ℝ)^δ) := by gcongr
    _ = A*(n : ℝ)^(B+E+δ) := by rw [Real.rpow_add hnPos,Real.rpow_add hnPos]; unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hA
  have hSaved := selectorLowChannelRate_le_saved phase 0 hPhase
  have hPsiOne : ψ ≤ 1 := by
    unfold ψ binomialEntropy
    simp only [div_one,one_mul]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [one_mul,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog,
      neg_mul,sub_eq_add_neg] using (Real.binEntropy_le_log_two (p := (8024864471460624/10^17 : ℝ)))
  have hSave : 3-fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+phase)*ψ ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨8,by simp [savedFullFoldPhaseSavings]⟩ := by
    simpa only [sub_zero,List.get_eq_getElem] using hSaved
  have hSmall := mul_le_mul_of_nonneg_left hPsiOne (show 0 ≤ ε by norm_num [ε])
  simp only [mul_one] at hSmall
  have hReserve : fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+ε+δ ≤ (1 : ℝ)/(2*10^12) := by
    norm_num [ε,δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  dsimp only [B,E,oraclePhaseRate]
  rw [show (fullFoldWitnessBlockExponent+(phase+ε))*ψ =
      (fullFoldWitnessBlockExponent+phase)*ψ+ε*ψ by ring]
  calc
    _ ≤ (3-fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+phase)*ψ)+ε+δ := by
      linarith only [hSmall]
    _ ≤ (3-(savedFullFoldPhaseSavings phase).get ⟨8,by simp [savedFullFoldPhaseSavings]⟩)+ε+δ :=
      add_le_add (add_le_add hSave (le_refl ε)) (le_refl δ)
    _ ≤ _ := by linarith only [hReserve]

end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmodFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Two-sided frames for calls (and for `emod`)

The library's `emod_meets` only keeps the cells below the free pointer (`Kept μ μ' fr`). Stages
that keep data *above* the scratch of a call also need the cells from the scratch end on.

* `Exec.of_space_le`: a run in a smaller memory is a run in a larger one.
* `Meets.space_frame`: a procedure proved under `{lim with space := S}` runs under `lim` and keeps
  every cell from `S` on (`Exec.mem_outside`).
* `emod_imeets_frame`: `emod(x, M, fr)` as an initialized run that changes only the
  `log₂(V+1)+2` cells from `fr` (its table has at most `log₂(V+1)+1` entries).
* `emod_imeets`: the `Kept` form (the shape of `l2wp_emod_imeets`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Emod

section SpaceMono

variable {P : Program}

theorem Expr.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ e : Expr, e.Safe { lim with space := S } σ → e.Safe lim σ
  | .const _, h => h
  | .var _, h => h
  | .op _ a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2.1, h.2.2⟩
  | .load a, h => ⟨Expr.safe_of_space_le hS a h.1, h.2.1, lt_of_lt_of_le h.2.2 (by exact_mod_cast hS)⟩

theorem Cond.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ c : Cond, c.Safe { lim with space := S } σ → c.Safe lim σ
  | .lt a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩
  | .eq a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩

/-- A run in the first `S` cells is a run in the whole memory. -/
theorem Exec.of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {d : ℕ} {s : Stmt}
    {σ σ' : State} {c : ℕ} (h : Exec { lim with space := S } P d s σ σ' c) :
    Exec lim P d s σ σ' c := by
  induction h with
  | skip => exact .skip
  | set hs => exact .set (Expr.safe_of_space_le hS _ hs)
  | store ha he hA =>
    exact .store (Expr.safe_of_space_le hS _ ha) (Expr.safe_of_space_le hS _ he)
      ⟨hA.1, lt_of_lt_of_le hA.2 (by exact_mod_cast hS)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue hc hh _ ih => exact .iteTrue (Cond.safe_of_space_le hS _ hc) hh ih
  | iteFalse hc hh _ ih => exact .iteFalse (Cond.safe_of_space_le hS _ hc) hh ih
  | whileFalse hc hh => exact .whileFalse (Cond.safe_of_space_le hS _ hc) hh
  | whileTrue hc hh _ _ ih₁ ih₂ => exact .whileTrue (Cond.safe_of_space_le hS _ hc) hh ih₁ ih₂
  | call ha hb hd _ ih =>
    exact .call (fun e he => Expr.safe_of_space_le hS e (ha e he)) hb hd ih

/-- **Upper frame by a smaller memory.** A procedure that meets `R` in the first `S` cells meets
it in the whole memory and keeps every cell from `S` on. -/
theorem Meets.space_frame {lim : Limits} {S p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    ∃ body, P[p]? = some body ∧ ∃ σ' c, Exec lim P d body ⟨frame vals, μ⟩ σ' c ∧ c ≤ T ∧
      R (σ'.loc 0) σ'.mem ∧ SameOn (S ≤ ·) μ σ'.mem := by
  obtain ⟨body, hb, σ', c, he, hc, hR⟩ := h
  exact ⟨body, hb, σ', c, Exec.of_space_le hS he, hc, hR, fun a ha => he.mem_outside a ha⟩

end SpaceMono

section Emod

variable {lim : Limits} {P : Program} {d : ℕ}

/-- **emod with both frames.** `emod(x, M, fr)` has an initialized run (from any live set `r`)
that returns `x % M` and changes only the `log₂(V+1)+2` cells from `fr`. -/
theorem emod_imeets_frame {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ SameOutside μ μ' fr (Nat.log 2 (V+1)+2) ∧
        r ⊆ r') := by
  have hS : fr+(Nat.log 2 (V+1)+2) ≤ lim.space := F.free
  have F' : Emod.Pre { lim with space := fr+(Nat.log 2 (V+1)+2) } Mo V fr :=
    ⟨F.mod_pos, le_trans (by exact_mod_cast hS) F.space, F.word, le_rfl⟩
  obtain ⟨body, hb, σ', c, he, hc, ⟨hret, hkept⟩, hup⟩ :=
    Meets.space_frame hS (emod_meets (d := d) (μ := μ) (x := xv) hP F' hx)
  rw [hP, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI⟩ := oracleLightEmod_initialized (r := r) he
  refine ⟨emodBody, hP, σ', c, r', hI, hc, hret, fun z hz => ?_, hI.keeps⟩
  rcases hz with hz | hz
  · exact hkept z hz
  · exact hup z hz

/-- **emod, lower frame only** (the shape used by `l2wp_emod_imeets`). -/
theorem emod_imeets {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ Kept μ μ' fr ∧ r ⊆ r') :=
  (emod_imeets_frame hP F hx).mono le_rfl fun _ _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, fun z hz => h2 z (Or.inl hz), h3⟩

end Emod

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsRadix` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: a word radix sort (`np` stable counting passes)

`h2q3crRadixBody np pc pp` from `[n, key, stride, cnt, nb, perm]`: write the identity at `perm`, then
for `t < np` one stable counting pass (`radixPass`, library) by the digit at `key+i·stride+t`
(digits `< nb`). The list at `perm` ends sorted by `Σ_{t<np} dig i t · nb^t`: offset `np-1` is
the most significant digit. Generalizes `selectorGoodCatalogRadixBody` (binary digits).
-/

namespace APSPResearch
open Light ThreeSumApsp

def h2q3crRadixBody (pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (v 8) (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) ;;
  .set 0 (k 0)

def h2q3crRadixTime (n np nb : ℕ) : ℕ := 24*n+np*(84*n+58*nb+215)+60

set_option maxHeartbeats 2400000 in
theorem h2q3crRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb) :
    Meets lim P entry d [n,key,stride,cnt,nb,perm,0,0,np] μ (h2q3crRadixTime n np nb)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN out perm π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·) ∧
        (∀ z < perm, out z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → out z = μ z) := by
  let dg (i t : ℕ) : ℕ := if t < np then dig i t else 0
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN mem perm π ∧
    (π.map (l2bkCode dg nb j)).Pairwise (· ≤ ·) ∧
    (∀ z < perm, mem z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → mem z = μ z
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hKeyW : (key : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hNbW : (nb : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold h2q3crRadixBody h2q3crRadixTime
  let input : List ℤ := [n,key,stride,cnt,nb,perm,n,0,np]
  refine Ends.pieceThen (T₁ := 24*n+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f n)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) n 16 wrote_zero.symm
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
    change initMem = wrote μ perm f n at hInit
    refine Ends.pieceThen (T₁ := np*(84*n+58*nb+215)+25)
      (Ends.forScratch (Q := fun σ => inv np σ.mem) [7] inv np (84*n+58*nb+200) ?_ ?_ ?_ ?_ ?_ ?_ hNp ?_) ?_
        (by light_time)
    · refine ⟨List.range n,List.Perm.refl _,?_,?_,?_,?_⟩
      · intro j hj
        have hj' : j < n := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · have h0 : l2bkCode dg nb 0 = fun _ => 0 := by funext i; simp [l2bkCode]
        rw [h0,List.pairwise_map]
        exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inr (by omega))
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep,hKeep'⟩ := hInv
      let kd (i : ℕ) : ℕ := dg i j
      let args : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
      have hLen : π.length = n := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < n := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
        have hs := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at hs
        have := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
        omega
      have hKeyV (i : ℕ) (hi : i < n) : mem (key+i*stride+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi j hj]
        simp [kd,dg,hj]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKeyV,fun i hi => by simp [args,kd,dg,hj]; exact hDig i hi j hj,
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := v 4) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz),
        fun z hz => (hPost.2.same z (Or.inr (by dsimp [args]; omega))).trans (hKeep' z hz)⟩
      have hPair := hStable.sorted (B := nb^j)
        (fun i _ => l2bkCode_lt (fun t => by
          by_cases ht : t < np
          · simp only [dg,ht,ite_true]
            exact hDig i (hLt i ‹_›) t ht
          · simp only [dg,ht,ite_false]
            rcases Nat.eq_zero_or_pos nb with h0|h0
            · exfalso; exact absurd (hDig i (hLt i ‹_›) j hj) (by omega)
            · exact h0) j) hSorted
      have hNext (i : ℕ) : l2bkCode dg nb (j+1) i = kd i*nb^j+l2bkCode dg nb j i := by
        rw [l2bkCode,Finset.sum_range_succ,← l2bkCode,Nat.add_comm]
      have hfun : l2bkCode dg nb (j+1) = fun i => kd i*nb^j+l2bkCode dg nb j i := funext hNext
      rw [hfun]
      exact hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩
        (by light_side [input]) (by light_time)

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem h2q3crRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ a.loc 4 = A.nb)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t ready final ∧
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
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,v 4,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,v 4,v 3] =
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



theorem h2q3crRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy np n key stride cnt nb perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' v 8)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = key ∧ a.loc 2 = stride ∧ a.loc 3 = cnt ∧ a.loc 4 = nb ∧
      a.loc 5 = perm ∧ a.loc 8 = np)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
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
    have hj : a.loc 6 < np := by simpa [Cond.Holds,Expr.val,hLoc.2.2.2.2.2.2] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < np := by exact_mod_cast (show (j : ℤ) < np by simpa [hjEq] using hj)
    let A : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
    let kd (i : ℕ) : ℕ := dig i j
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
      have hh := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (key+i*stride+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi j hj']
      · intro i hi
        exact hDig i hi j hj'
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      h2q3crRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2.2.1,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,hLoc.2.2.2.2.1⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi j hj')) hPass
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

private def h2q3crIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem h2q3crIdentity_ends
    {lim : Limits} {P : Program} {d n key stride cnt nb perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([key,stride,cnt,nb] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d h2q3crIdentity ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,key,stride,cnt,nb,perm,n,0,np] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have h1 := hMisc key (by simp)
  have h2 := hMisc stride (by simp)
  have h3 := hMisc cnt (by simp)
  have h4 := hMisc nb (by simp)
  unfold h2q3crIdentity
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

/-- The radix body only reads initialized keys, and the final permutation is initialized. -/
theorem h2q3crRadix_initialized
    {lim : Limits} {P : Program} {d t np pCount pCopy n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+nb+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hStrideW : (stride : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (h : Exec lim P d (h2q3crRadixBody pCount pCopy) ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (h2q3crRadixBody pCount pCopy)
      ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n := by
  unfold h2q3crRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d h2q3crIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    h2q3crIdentity_ends (P := P) (d := d) (n := n) (key := key) (stride := stride)
      (cnt := cnt) (nb := nb) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> omega)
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
  obtain ⟨final,hTrack,hLive,-⟩ := h2q3crRadixLoop_initialized dig hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hStride hKey hCnt hRoom
    hInitTrack.keeps hDigits hData hDig (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),hLive⟩

end APSPResearch

namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp

theorem h2q3crRadix_imeets {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ),0,0,(np : ℤ)] μ r
      (h2q3crRadixTime n np nb) (fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n) := by
  have hM := h2q3crRadix_meets (d := d) dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom
    hData hDig
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl⟩ := h2q3crRadix_initialized (ready := r) dig hc hp hRoom hSpace hStride hKey hCnt
      hStrideW hLive hData hDig hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨h0,π,h1,h2,h3,h4,h5⟩,h6,h7⟩
    exact ⟨h0,⟨π,h1,h2,h3⟩,h4,h5,h6,h7⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the generic writing loop

`for i < n` whose round `j` fills the window `[outB+ob+j·len, outB+ob+(j+1)·len)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbrLoopWr {σ : State} {r : Set ℤ} {i k : ℕ} {body : Stmt} {outB ob n len Tb T : ℕ}
    {F : ℕ → ℤ} (keep : ℕ → Prop) (hik : i ≠ k) (hkeepk : keep k)
    (lk : σ.loc k = n) (hn : (n : ℤ) ≤ lim.word)
    (round : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc i = j →
      (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) →
      (∀ z, (z < outB+ob ∨ outB+ob+j*len ≤ z) → σ'.mem z = σ.mem z) → r ⊆ r' →
      IEnds lim P d body σ' r' Tb fun σ'' r'' =>
        WrR outB F (ob+j*len) len σ'.mem σ''.mem r' r'' ∧ σ''.loc i = σ'.loc i ∧
        ∀ y, keep y → y ≠ i → σ''.loc y = σ'.loc y)
    (hT : n*(1+Tb+7)+6 ≤ T) :
    IEnds lim P d (Stmt.for i (v k) body) σ r T fun σ' r' =>
      (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) ∧ WrR outB F ob (n*len) σ.mem σ'.mem r r' := by
  refine IEnds.for (i := i) (hi := v k)
    (fun j σ' r' => (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) ∧
      WrR outB F ob (j*len) σ.mem σ'.mem r r') n Tb ?_ ?_ (fun _ _ _ h => h) ?_ hn
    (by simp [Expr.cost]; omega)
  · exact ⟨fun y hy hyi => by simp [Function.update_apply, hyi], by simpa using WrR.zero⟩
  · rintro j σ' r' hj hc ⟨gl, gW⟩
    have := round j hj σ' r' hc gl (fun z hz => gW.1 z (by omega)) gW.2.2.1
    refine this.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hi, hl⟩
    refine ⟨hi.trans hc, fun y hy hyi => ?_, ?_⟩
    · simp [Function.update_apply, hyi, hl y hy hyi, gl y hy hyi]
    · show WrR outB F ob ((j+1)*len) σ.mem σ''.mem r r''
      rw [Nat.succ_mul]; exact gW.trans hw
  · rintro j σ' r' hj hc ⟨gl, -⟩
    exact ⟨trivial, by simp [Expr.val, gl k hkeepk (Ne.symm hik), lk], reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

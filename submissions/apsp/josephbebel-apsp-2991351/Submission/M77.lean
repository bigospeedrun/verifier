import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Submission.M37
import Submission.M39
import Submission.M4
import Submission.M44
import Submission.M67
import Submission.M69
import Submission.M70
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightPanelPackingInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The existing copy routine reads and writes a contiguous range. -/
theorem oracleLightCopy_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d copyBody a b t)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d copyBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 2) := by
  change Exec lim P d (.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3)))) a b t at h
  obtain ⟨ready,hTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) h (ready := r) (by
      intro next live hLoc hKeep hLo hHi
      refine ⟨by trivial,⟨by trivial,?_⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hKeep (hSrc (next.loc 3) hLo hHi)
      · rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,hLoc 1 (by decide)]
        exact Set.mem_insert _ _)
  exact ⟨ready,hTrack,fun i hi hI => hWrites i hi hI (Set.mem_singleton _)⟩

/-- Copy the live prefix of a row and initialize the remainder using
the actual zero-fill routine. -/
theorem oracleLightSelectorLowGroupedStoredPadRow_initialized
    {lim : Limits} {P : Program} {d t pCopy pFill : ℕ} {a b : State} {r : Set ℤ}
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (h : Exec lim P d (selectorLowGroupedStoredPadRowBody pCopy pFill) a b t)
    (hCols : 0 ≤ a.loc 3) (hFit : a.loc 3 ≤ a.loc 4)
    (hSrc : a.loc 0 < a.loc 2 → OracleWalshInitializedRange r
      (a.loc 1+a.loc 0*a.loc 3) (a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowGroupedStoredPadRowBody pCopy pFill)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 5) (a.loc 4) := by
  unfold selectorLowGroupedStoredPadRowBody at h ⊢
  cases h with
  | iteFalse hs hc hRest =>
    cases hRest with | call hArgs hCode hDepth hRun =>
    rw [hFill,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ready,hTrack,hLive⟩ := oracleLightFill_initialized (r := r) hRun
    exact ⟨ready,.iteFalse hs hc (by trivial) (.call hArgs (by simp [OracleNativeExpressionReads])
      hFill hDepth hTrack),by simpa [OracleWalshInitializedRange,frame,Expr.val] using hLive⟩
  | iteTrue hs hc hRest =>
    cases hRest with | seq hLive hTail =>
    cases hLive with | @call _ _ copied _ _ _ _ _ hCopyArgs hCopyCode hCopyDepth hCopyRun =>
    rw [hCopy,Option.some.injEq] at hCopyCode
    cases hCopyCode
    obtain ⟨live,hCopyTrack,hPrefix⟩ := oracleLightCopy_initialized hCopyRun (by
      simpa [frame,Expr.val,Op.eval] using hSrc hc)
    cases hTail with | @call _ _ filled _ _ _ _ _ hFillArgs hFillCode hFillDepth hFillRun =>
    rw [hFill,Option.some.injEq] at hFillCode
    cases hFillCode
    obtain ⟨ready,hFillTrack,hSuffix⟩ := oracleLightFill_initialized (r := live) hFillRun
    refine ⟨ready,.iteTrue hs hc (by trivial) (.seq (.call (σ' := copied) hCopyArgs
      (by simp [OracleNativeExpressionReads]) hCopy hCopyDepth hCopyTrack)
      (.call (σ' := filled) hFillArgs (by simp [OracleNativeExpressionReads]) hFill hFillDepth hFillTrack)),?_⟩
    intro i hi hI
    by_cases hSmall : i < a.loc 3
    · exact hFillTrack.keeps (hPrefix i hi (by simpa [frame,Expr.val] using hSmall))
    · have hBig : i-a.loc 3 < a.loc 4-a.loc 3 := by omega
      have hCell := hSuffix (i-a.loc 3) (by omega) (by simpa [frame,Expr.val,Op.eval] using hBig)
      simpa [frame,Expr.val,Op.eval,show a.loc 5+a.loc 3+(i-a.loc 3) = a.loc 5+i by omega] using hCell

private def storedPadArgs : List Expr := [v 6,v 2,v 3,v 4,v 1,v 5 +' v 6 *' v 1]

/-- Every padded row is initialized, including entirely padded rows. -/
theorem oracleLightSelectorLowGroupedStoredPad_initialized
    {lim : Limits} {P : Program} {d t pRow pCopy pFill : ℕ} {a b : State} {r : Set ℤ}
    (hRow : P[pRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (h : Exec lim P d (selectorLowGroupedStoredPadBody pRow) a b t)
    (hCols : 0 ≤ a.loc 4) (hFit : a.loc 4 ≤ a.loc 1) (hWidth : 0 < a.loc 1)
    (hSrc : OracleWalshInitializedRange r (a.loc 2) (a.loc 3*a.loc 4)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowGroupedStoredPadBody pRow) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 5) (a.loc 0*a.loc 1) := by
  unfold selectorLowGroupedStoredPadBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  let want : ℤ → Set ℤ := fun i => {x | ∃ j : ℤ, 0 ≤ j ∧ j < a.loc 1 ∧ x = a.loc 5+i*a.loc 1+j}
  have hFor' : Exec lim P d (.for 6 (v 0) (.call pRow storedPadArgs 7)) a _ _ := hFor
  obtain ⟨ready,hTrack,hRows⟩ := oracleTrackedCallFor_initialized (by decide) (by decide) (by decide)
    want hRow hFor' (ready := r) (by
      intro before after live work hLoc hKeep hLo _ hRun
      have h1 := hLoc 1 (by decide) (by decide)
      have h2 := hLoc 2 (by decide) (by decide)
      have h3 := hLoc 3 (by decide) (by decide)
      have h4 := hLoc 4 (by decide) (by decide)
      have h5 := hLoc 5 (by decide) (by decide)
      have hColumn (hi : before.loc 6 < a.loc 3) :
          OracleWalshInitializedRange live (a.loc 2+before.loc 6*a.loc 4) (a.loc 4) := by
        intro q hq hQ
        have hEnd := mul_le_mul_of_nonneg_right (show before.loc 6+1 ≤ a.loc 3 by omega) hCols
        rw [add_mul,one_mul] at hEnd
        exact hKeep (by simpa only [add_assoc] using
          (hSrc (before.loc 6*a.loc 4+q) (by positivity) (by omega)))
      obtain ⟨final,hTracked,hWritten⟩ := oracleLightSelectorLowGroupedStoredPadRow_initialized hCopy hFill
        hRun (by simpa [storedPadArgs,frame,Expr.val,h4] using hCols)
        (by simpa [storedPadArgs,frame,Expr.val,h1,h4] using hFit) (by
          simpa [storedPadArgs,frame,Expr.val,h2,h3,h4] using hColumn)
      refine ⟨?_,final,hTracked,?_⟩
      · simp [storedPadArgs,OracleNativeExpressionReads]
      · rintro x ⟨j,hJ,hLt,rfl⟩
        simpa [storedPadArgs,frame,Expr.val,Op.eval,h1,h5] using
          hWritten j hJ (by simpa [storedPadArgs,frame,Expr.val,h1] using hLt))
  refine ⟨ready,.seq hTrack (.set hRet trivial),oracleLightDenseSpan_of_rows hWidth ?_⟩
  intro i hi hI j hj hJ
  exact hRows i hi hI ⟨j,hj,hJ,rfl⟩

private def packTileRound : Stmt :=
  .set 4 (M (v 1 +' v 3)) ;;
  .ite (k 0 <' v 4)
    (.store (v 2 +' v 3) (M (v 4 -' k 1)))
    (.store (v 2 +' v 3) (k 0))

private theorem packTileRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d packTileRound a b t)
    (hCell : a.loc 1+a.loc 3 ∈ r)
    (hPointer : 0 < a.mem (a.loc 1+a.loc 3).toNat → a.mem (a.loc 1+a.loc 3).toNat-1 ∈ r) :
    OracleNativeInitializedExec lim P d packTileRound a b t r (insert (a.loc 2+a.loc 3) r) ∧
      ∀ z : ℕ, z ≠ (a.loc 2+a.loc 3).toNat → b.mem z = a.mem z := by
  unfold packTileRound at h ⊢
  cases h with | seq hRead hTail =>
  cases hRead with | set hRead =>
  cases hTail with
  | iteTrue hs hc hStore =>
    cases hStore with | store ha hv hf =>
    have hPos : 0 < a.mem (a.loc 1+a.loc 3).toNat := hc
    exact ⟨.seq (.set hRead ⟨⟨trivial,trivial⟩,hCell⟩) (.iteTrue hs hc (by trivial)
      (.store ha hv hf (by trivial) ⟨⟨trivial,trivial⟩,hPointer hPos⟩)),
      fun _ hz => Function.update_of_ne hz ..⟩
  | iteFalse hs hc hStore =>
    cases hStore with | store ha hv hf =>
    exact ⟨.seq (.set hRead ⟨⟨trivial,trivial⟩,hCell⟩) (.iteFalse hs hc (by trivial)
      (.store ha hv hf (by trivial) trivial)),fun _ hz => Function.update_of_ne hz ..⟩

private theorem packTileLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    {count table dst : ℤ} (source : ℤ → ℤ)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 3 <' v 0) (packTileRound ;; .set 3 (v 3 +' k 1)))
    (hCount : a.loc 0 = count) (hTable : a.loc 1 = table) (hDst : a.loc 2 = dst)
    (hStart : 0 ≤ a.loc 3) (hTableNonneg : 0 ≤ table) (hDstNonneg : 0 ≤ dst)
    (hSep : table+count ≤ dst ∨ dst+count ≤ table)
    (hRead : OracleWalshInitializedRange r table count)
    (hMap : ∀ i : ℤ, 0 ≤ i → i < count → a.mem (table+i).toNat = source i)
    (hPointer : ∀ i : ℤ, 0 ≤ i → i < count → 0 < source i → source i-1 ∈ r)
    (hPrefix : OracleWalshInitializedRange r dst (a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready dst count := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hh : count ≤ start.loc 3 := by simp only [Cond.Holds,Expr.val,hCount] at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),fun i hi hI => hPrefix i hi (by omega)⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 3 < count := by simpa [Cond.Holds,Expr.val,hCount] using hc
    cases hRound with | seq hStep hInc =>
    have hLoc (j : ℕ) (hj : j ≠ 4) :=
      hStep.loc_eq_of_notMem_assigns (y := j) (by simp [packTileRound,Stmt.assigns,hj])
    obtain ⟨hTrack,hFrame⟩ := packTileRound_initialized hStep
      (by simpa [hTable] using hRead (start.loc 3) hStart hI) (by
        intro hPos
        rw [hTable,hMap _ hStart hI] at hPos ⊢
        exact hPointer _ hStart hI hPos)
    cases hInc with | set hInc =>
    obtain ⟨ready,hNext,hOut⟩ := ih rfl
      (by simpa [Function.update_of_ne] using (hLoc 0 (by decide)).trans hCount)
      (by simpa [Function.update_of_ne] using (hLoc 1 (by decide)).trans hTable)
      (by simpa [Function.update_of_ne] using (hLoc 2 (by decide)).trans hDst)
      (by simp [Expr.val,Op.eval,hLoc 3 (by decide)]; omega)
      (hRead.mono hTrack.keeps)
      (by
        intro i hi hLt
        refine (hFrame _ ?_).trans (hMap i hi hLt)
        rw [hDst]
        omega)
      (fun i hi hl hpos => hTrack.keeps (hPointer i hi hl hpos))
      (by
        intro i hi hLt
        simp [Expr.val,Op.eval,hLoc 3 (by decide)] at hLt
        by_cases hNew : i = start.loc 3
        · rw [hNew,← hDst]; exact Set.mem_insert _ _
        · exact hTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hNext,hOut⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The existing packer reads only live table entries and the indicated
operand cells, and initializes the packed operand used by the tile. -/
theorem oracleLightSelectorPackTileOperand_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} (source : ℤ → ℤ)
    (h : Exec lim P d selectorPackTileOperandBody a b t)
    (hTableNonneg : 0 ≤ a.loc 1) (hDstNonneg : 0 ≤ a.loc 2)
    (hSep : a.loc 1+a.loc 0 ≤ a.loc 2 ∨ a.loc 2+a.loc 0 ≤ a.loc 1)
    (hRead : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (hMap : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → a.mem (a.loc 1+i).toNat = source i)
    (hPointer : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < source i → source i-1 ∈ r) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorPackTileOperandBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 0) := by
  unfold selectorPackTileOperandBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨ready,hTrack,hOut⟩ := packTileLoop_initialized source hLoop rfl rfl rfl rfl
    (by simp [Expr.val]) hTableNonneg hDstNonneg hSep hRead hMap hPointer
    (by intro i hLo hHi; simp [Expr.val] at hHi; omega)
  exact ⟨ready,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),hOut⟩

/-- The tensor-map copier reads live addresses and initializes the
destination interval after adding the coordinate offset. -/
theorem oracleLightSelectorTensorMapCopy_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorTensorMapCopyBody a b t)
    (hSrc : OracleWalshInitializedRange r (a.loc 1) (a.loc 0)) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorTensorMapCopyBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 0) := by
  unfold selectorTensorMapCopyBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 2+i} : Set ℤ)) hFor (ready := r) (by
      intro next live hLoc hKeep hLo hHi
      refine ⟨by trivial,⟨⟨by trivial,?_⟩,trivial⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc 1 (by decide)] using hKeep (hSrc (next.loc 4) hLo hHi)
      · rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,hLoc 2 (by decide)]
        exact Set.mem_insert _ _)
  exact ⟨ready,.seq hTrack (.set hRet trivial),fun i hi hI => hWrites i hi hI (Set.mem_singleton _)⟩

private def tensorRowStep (pCopy : ℕ) : Stmt :=
  .ite (k 0 <' v 6 +' v 8)
    (.call pCopy [v 1,v 2,v 2 +' (v 6 +' v 8) *' v 1,v 7 +' v 8 *' v 4] 9)
    .skip

private theorem tensorRowStep_initialized
    {lim : Limits} {P : Program} {d t pCopy : ℕ} {a b : State} {r : Set ℤ}
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d (tensorRowStep pCopy) a b t)
    (hSrc : OracleWalshInitializedRange r (a.loc 2) (a.loc 1))
    (hIndex : 0 ≤ a.loc 6+a.loc 8) :
    ∃ ready, OracleNativeInitializedExec lim P d (tensorRowStep pCopy) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2+(a.loc 6+a.loc 8)*a.loc 1) (a.loc 1) := by
  unfold tensorRowStep at h ⊢
  cases h with
  | iteFalse hs hc hSkip =>
    cases hSkip
    have hZero : a.loc 6+a.loc 8 = 0 := by
      change ¬ 0 < a.loc 6+a.loc 8 at hc
      omega
    exact ⟨r,.iteFalse hs hc (by trivial) .skip,by simpa [hZero] using hSrc⟩
  | iteTrue hs hc hCall =>
    cases hCall with | call hArgs hCode hDepth hRun =>
    rw [hCopy,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ready,hTrack,hDst⟩ := oracleLightSelectorTensorMapCopy_initialized hRun
      (by simpa [frame,Expr.val] using hSrc)
    exact ⟨ready,.iteTrue hs hc (by trivial)
      (.call hArgs (by simp [OracleNativeExpressionReads]) hCopy hDepth hTrack),
      by simpa [frame,Expr.val,Op.eval] using hDst⟩

private theorem tensorRowLoop_initialized
    {lim : Limits} {P : Program} {d t pCopy : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    {count table len rowBase : ℤ}
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 8 <' v 0) (tensorRowStep pCopy ;; .set 8 (v 8 +' k 1)))
    (hCount : a.loc 0 = count) (hLen : a.loc 1 = len) (hTable : a.loc 2 = table)
    (hBase : a.loc 6 = rowBase) (hRowBase : 0 ≤ rowBase) (hStart : 0 ≤ a.loc 8)
    (hSrc : OracleWalshInitializedRange r table len)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < a.loc 8 →
      OracleWalshInitializedRange r (table+(rowBase+i)*len) len) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      ∀ i : ℤ, 0 ≤ i → i < count → OracleWalshInitializedRange ready (table+(rowBase+i)*len) len := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hEnd : count ≤ start.loc 8 := by simp only [Cond.Holds,Expr.val,hCount] at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),fun i hi hI => hPrefix i hi (by omega)⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hTrack hInc =>
    have hLoc (j : ℕ) (hj : j ≠ 9) :=
      hTrack.loc_eq_of_notMem_assigns (y := j) (by simp [tensorRowStep,Stmt.assigns,hj])
    obtain ⟨live,hStep,hOut⟩ := tensorRowStep_initialized hCopy hTrack
      (by simpa only [hTable,hLen] using hSrc) (by rw [hBase]; omega)
    cases hInc with | set hInc =>
    obtain ⟨ready,hTail,hWrites⟩ := ih rfl
      (by simpa [Function.update_of_ne] using (hLoc 0 (by decide)).trans hCount)
      (by simpa [Function.update_of_ne] using (hLoc 1 (by decide)).trans hLen)
      (by simpa [Function.update_of_ne] using (hLoc 2 (by decide)).trans hTable)
      (by simpa [Function.update_of_ne] using (hLoc 6 (by decide)).trans hBase)
      (by simp [Expr.val,Op.eval,hLoc 8 (by decide)]; omega)
      (hSrc.mono hStep.keeps) (by
        intro i hi hI
        simp [Expr.val,Op.eval,hLoc 8 (by decide)] at hI
        by_cases hNow : i = start.loc 8
        · simpa only [hNow,hLen,hBase,hTable] using hOut
        · exact (hPrefix i hi (by omega)).mono hStep.keeps)
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hStep (.set hInc (by trivial))) hTail,hWrites⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each row extends the source map to all column digits. -/
theorem oracleLightSelectorTensorMapRow_initialized
    {lim : Limits} {P : Program} {d t pCopy : ℕ} {a b : State} {r : Set ℤ}
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d (selectorTensorMapRowBody pCopy) a b t)
    (hCount : 0 ≤ a.loc 0) (hRow : 0 ≤ a.loc 5)
    (hLen : 0 < a.loc 1)
    (hSrc : OracleWalshInitializedRange r (a.loc 2) (a.loc 1)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorTensorMapRowBody pCopy) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2+a.loc 5*a.loc 0*a.loc 1) (a.loc 0*a.loc 1) := by
  unfold selectorTensorMapRowBody Stmt.for at h ⊢
  cases h with | seq hSet0 hTail =>
  cases hSet0 with | set hSet0 =>
  cases hTail with | seq hSet1 hTail =>
  cases hSet1 with | set hSet1 =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hOut⟩ := tensorRowLoop_initialized hCopy hLoop rfl rfl rfl rfl rfl
    (by simp [Expr.val,Op.eval]; positivity) (by simp [Expr.val]) hSrc
    (by intro i hi hI; simp [Expr.val] at hI; omega)
  refine ⟨ready,.seq (.set hSet0 (by trivial)) (.seq (.set hSet1 (by trivial))
    (.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial))),?_⟩
  refine oracleLightDenseSpan_of_rows hLen ?_
  intro i hi hI
  simpa [OracleWalshInitializedRange,oracleLightDenseSpan,Expr.val,Op.eval,add_mul,add_assoc] using hOut i hi hI

private def tensorStageArgs : List Expr := [v 1,v 2,v 3,v 4,v 5,v 6]

/-- Completing a tensor-map stage initializes the entire enlarged map. -/
theorem oracleLightSelectorTensorMapStage_initialized
    {lim : Limits} {P : Program} {d t pRow pCopy : ℕ} {a b : State} {r : Set ℤ}
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d (selectorTensorMapStageBody pRow) a b t)
    (hCols : 0 < a.loc 1) (hLen : 0 < a.loc 2)
    (hSrc : OracleWalshInitializedRange r (a.loc 3) (a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorTensorMapStageBody pRow) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 3) (a.loc 0*(a.loc 1*a.loc 2)) := by
  unfold selectorTensorMapStageBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  let want : ℤ → Set ℤ := fun i => {x | ∃ j : ℤ, 0 ≤ j ∧ j < a.loc 1*a.loc 2 ∧
    x = a.loc 3+i*(a.loc 1*a.loc 2)+j}
  have hFor' : Exec lim P d (.for 6 (v 0) (.call pRow tensorStageArgs 7)) a _ _ := hFor
  obtain ⟨ready,hTrack,hRows⟩ := oracleTrackedCallFor_initialized (by decide) (by decide) (by decide)
    want hRow hFor' (ready := r) (by
      intro before after live work hLoc hKeep hLo _ hRun
      have h1 := hLoc 1 (by decide) (by decide)
      have h2 := hLoc 2 (by decide) (by decide)
      have h3 := hLoc 3 (by decide) (by decide)
      obtain ⟨final,hTracked,hWritten⟩ := oracleLightSelectorTensorMapRow_initialized hCopy hRun
        (by simpa [tensorStageArgs,frame,Expr.val,h1] using hCols.le)
        (by simpa [tensorStageArgs,frame,Expr.val] using hLo)
        (by simpa [tensorStageArgs,frame,Expr.val,h2] using hLen)
        (by simpa [tensorStageArgs,frame,Expr.val,h2,h3] using hSrc.mono hKeep)
      refine ⟨?_,final,hTracked,?_⟩
      · simp [tensorStageArgs,OracleNativeExpressionReads]
      · rintro x ⟨j,hJ,hLt,rfl⟩
        simpa [tensorStageArgs,frame,Expr.val,h1,h2,h3,mul_assoc] using
          hWritten j hJ (by simpa [tensorStageArgs,frame,Expr.val,h1,h2] using hLt))
  refine ⟨ready,.seq hTrack (.set hRet trivial),oracleLightDenseSpan_of_rows (by positivity) ?_⟩
  intro i hi hI j hj hJ
  exact hRows i hi hI ⟨j,hj,hJ,rfl⟩

private def tensorGenerateStep (pStage : ℕ) : Stmt :=
  .call pStage [v 1,v 2,v 6,v 5,v 7,v 8] 10 ;;
  .set 6 (v 6 *' (v 1 *' v 2)) ;;
  .set 7 (v 7 *' v 1) ;;
  .set 8 (v 8 *' v 2)

private theorem tensorGenerateLoop_initialized
    {lim : Limits} {P : Program} {d t pStage pRow pCopy remaining : ℕ}
    {a b : State} {r : Set ℤ} {code : Stmt}
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 9 <' v 0) (tensorGenerateStep pStage ;; .set 9 (v 9 +' k 1)))
    (hCount : a.loc 0 = a.loc 9+(remaining : ℤ))
    (hA : 0 < a.loc 1) (hB : 0 < a.loc 2) (hLen : 0 < a.loc 6)
    (hSrc : OracleWalshInitializedRange r (a.loc 5) (a.loc 6)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 5) (a.loc 6*(a.loc 1*a.loc 2)^remaining) := by
  induction h generalizing r remaining with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hN : remaining = 0 := by simp only [Cond.Holds,Expr.val,hCount] at hc; omega
    subst remaining
    exact ⟨r,.whileFalse hs hc (by trivial),by simpa using hSrc⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hN : 0 < remaining := by
      simp only [Cond.Holds,Expr.val,hCount] at hc
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    cases hRound with | seq hStep hInc =>
    unfold tensorGenerateStep at hStep
    cases hStep with | seq hCall hTail =>
    cases hCall with | @call _ _ after _ _ _ _ _ hArgs hBody hDepth hRun =>
    rw [hStage,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨live,hTrack,hWritten⟩ := oracleLightSelectorTensorMapStage_initialized hRow hCopy hRun
      (by simpa [frame,Expr.val] using hB) (by simpa [frame,Expr.val] using hLen)
      (by simpa [frame,Expr.val] using hSrc)
    cases hTail with | seq hSetLen hTail =>
    cases hSetLen with | set hSetLen =>
    cases hTail with | seq hSetRow hSetCol =>
    cases hSetRow with | set hSetRow =>
    cases hSetCol with | set hSetCol =>
    cases hInc with | set hInc =>
    obtain ⟨ready,hNext,hOut⟩ := ih rfl (remaining := n)
      (by simp [Expr.val,Op.eval,hCount,Nat.cast_add,Int.add_assoc,Int.add_left_comm,Int.add_comm])
      (by simpa [Function.update_of_ne] using hA) (by simpa [Function.update_of_ne] using hB)
      (by simp [Expr.val,Op.eval]; positivity)
      (by simpa [Expr.val,Op.eval,frame,mul_assoc,mul_comm,mul_left_comm] using hWritten)
    refine ⟨ready,.whileTrue hs hc (by trivial)
      (.seq (.seq (.call (σ' := after) hArgs (by simp [OracleNativeExpressionReads]) hStage hDepth hTrack)
        (.seq (.set hSetLen (by trivial)) (.seq (.set hSetRow (by trivial)) (.set hSetCol (by trivial)))))
        (.set hInc (by trivial))) hNext,?_⟩
    simpa [Expr.val,Op.eval,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hOut
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The executable generator initializes the complete tensor operand
address map from its single initialized seed. -/
theorem oracleLightSelectorTensorMapGenerate_initialized
    {lim : Limits} {P : Program} {d t pStage pRow pCopy n : ℕ} {a b : State} {r : Set ℤ}
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (h : Exec lim P d (selectorTensorMapGenerateBody pStage) a b t)
    (hCount : a.loc 0 = (n : ℤ)) (hA : 0 < a.loc 1) (hB : 0 < a.loc 2) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorTensorMapGenerateBody pStage) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 5) ((a.loc 1*a.loc 2)^n) := by
  unfold selectorTensorMapGenerateBody Stmt.for at h ⊢
  cases h with | seq hStore hTail =>
  cases hStore with | store ha hv hf =>
  cases hTail with | seq hLen hTail =>
  cases hLen with | set hLen =>
  cases hTail with | seq hRowVal hTail =>
  cases hRowVal with | set hRowVal =>
  cases hTail with | seq hColVal hTail =>
  cases hColVal with | set hColVal =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  have hSeed : OracleWalshInitializedRange (insert (a.loc 5) r) (a.loc 5) 1 := by
    intro i hi hI
    have hZero : i = 0 := by omega
    simpa [hZero] using Set.mem_insert (a.loc 5) r
  obtain ⟨ready,hTrack,hOut⟩ := tensorGenerateLoop_initialized hStage hRow hCopy hLoop rfl
    (remaining := n) (by simpa [Expr.val] using hCount) hA hB (by simp [Expr.val]) hSeed
  refine ⟨ready,.seq (.store ha hv hf trivial (by trivial)) (.seq (.set hLen trivial)
    (.seq (.set hRowVal trivial) (.seq (.set hColVal trivial)
      (.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial))))),?_⟩
  simpa [Expr.val] using hOut

/-- Generate the actual address map, authenticate it via the existing
semantic proof, and pack the live matrix operand. -/
theorem oracleLightSelectorGenerateAndPackTensorOperand_initialized
    {lim : Limits} {P : Program}
    {d t pGenerate pStage pRow pCopy pPack a b n src table dst : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ}
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth)
    (hSource : OracleWalshInitializedRange r src (((a*b)^n : ℕ) : ℤ)) :
    let args : List ℤ := [↑n,↑a,↑b,((b^n : ℕ) : ℤ),↑src,↑table,(((a*b)^n : ℕ) : ℤ),↑dst]
    Exec lim P d (selectorGenerateAndPackTensorOperandBody pGenerate pPack) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorGenerateAndPackTensorOperandBody pGenerate pPack)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst (((a*b)^n : ℕ) : ℤ) := by
  intro args h
  unfold selectorGenerateAndPackTensorOperandBody at h ⊢
  cases h with | seq hMapCall hPackCall =>
  cases hMapCall with | @call _ _ mid _ _ _ _ mapTime hMapArgs hMapCode hMapDepth hMapRun =>
  rw [hGenerate,Option.some.injEq] at hMapCode
  cases hMapCode
  have hGenRun : Exec lim P (d+1) (selectorTensorMapGenerateBody pStage)
      ⟨frame [n,a,b,b^n,src,table],μ⟩ mid mapTime := by
    simpa [args,frame,Expr.val,Nat.cast_pow] using hMapRun
  obtain ⟨live,hMapTrack,hMapLive⟩ := oracleLightSelectorTensorMapGenerate_initialized (n := n) (r := r)
    hStage hRow hCopy hGenRun rfl (by simpa [frame] using ha) (by simpa [frame] using hb)
  obtain ⟨body,hBody,reference,_,hRef,_,hPost⟩ :=
    selectorTensorMapGenerate_meets (d := d+1) (μ := μ) hGenerate hStage hRow hCopy ha hb
      hN hA hB hMul hTable hSrc hSpace (by omega)
  rw [hGenerate,Option.some.injEq] at hBody
  subst body
  have hEq := (oracleNativeExec_unique hGenRun hRef).1
  subst reference
  cases hPackCall with | @call _ _ packed _ _ _ _ packTime hPackArgs hPackCode hPackDepth hPackRun =>
  rw [hPack,Option.some.injEq] at hPackCode
  cases hPackCode
  have hPackRun' : Exec lim P (d+1) selectorPackTileOperandBody
      ⟨frame [(((a*b)^n : ℕ) : ℤ),table,dst],mid.mem⟩ packed packTime := by
    simpa [args,frame,Expr.val,Function.update_of_ne] using hPackRun
  let source (j : ℤ) : ℤ := (selectorTensorOperandSource a b n src j.toNat : ℤ)
  obtain ⟨ready,hTrack,hWritten⟩ := oracleLightSelectorPackTileOperand_initialized source hPackRun'
    (by simp [frame]) (by simp [frame]) (by
      change (table : ℤ)+(((a*b)^n : ℕ) : ℤ) ≤ dst ∨ (dst : ℤ)+(((a*b)^n : ℕ) : ℤ) ≤ table
      unfold Apart at hDstMap
      exact_mod_cast hDstMap.symm)
    (by simpa [frame,Nat.cast_pow,Nat.cast_mul] using hMapLive)
    (by
      intro i hi hI
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj : j < (a*b)^n := by exact_mod_cast (show (j : ℤ) < (((a*b)^n : ℕ) : ℤ) from hI)
      change mid.mem ((table : ℤ)+(j : ℤ)).toNat = source (j : ℤ)
      rw [← Nat.cast_add,Int.toNat_natCast]
      simpa [source] using hPost.1 j hj)
    (by
      intro i hi hI _
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj : j < (a*b)^n := by exact_mod_cast (show (j : ℤ) < (((a*b)^n : ℕ) : ℤ) from hI)
      let digits := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((a*b)^n))
      have hBound := selectorTensorRowMajor_lt digits
      have hLive := hMapTrack.keeps (hSource (selectorTensorRowMajor digits) (by positivity) (by exact_mod_cast hBound))
      simpa [source,selectorTensorOperandSource,hj,digits,Nat.cast_add] using hLive)
  refine ⟨ready,.seq (r' := live)
    (.call (σ' := mid) hMapArgs (by simp [OracleNativeExpressionReads]) hGenerate hMapDepth ?_)
    (.call (σ' := packed) hPackArgs (by simp [OracleNativeExpressionReads]) hPack hPackDepth ?_),?_⟩
  · simpa [args,frame,Expr.val,Nat.cast_pow] using hMapTrack
  · simpa [args,frame,Expr.val,Function.update_of_ne] using hTrack
  · simpa [frame] using hWritten

/-- The stored-panel adapter reads the live compact panel, performs the
actual padded copy, and initializes the packed operand for multiplication. -/
theorem oracleLightSelectorLowGroupedStoredPadPack_initialized
    {lim : Limits} {P : Program}
    {d t pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst inner cols : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ}
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : padded+(a*b)^n ≤ lim.space)
    (hCols : cols ≤ b^n) (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth)
    (hSource : OracleWalshInitializedRange r compact ((inner*cols : ℕ) : ℤ)) :
    let args : List ℤ := [↑n,↑a,↑b,((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),↑compact,↑inner,↑cols,↑padded,↑table,
      (((a*b)^n : ℕ) : ℤ),↑dst]
    Exec lim P d (selectorLowGroupedStoredPadPackBody pPad pPack) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowGroupedStoredPadPackBody pPad pPack)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst (((a*b)^n : ℕ) : ℤ) := by
  intro args h
  unfold selectorLowGroupedStoredPadPackBody at h ⊢
  cases h with | seq hPadCall hPackCall =>
  cases hPadCall with | @call _ _ mid _ _ _ _ padTime hPadArgs hPadCode hPadDepth hPadRun =>
  rw [hPad,Option.some.injEq] at hPadCode
  cases hPadCode
  have hCols' : (cols : ℤ) ≤ ((b^n : ℕ) : ℤ) := by exact_mod_cast hCols
  have hWidth : (0 : ℤ) < ((b^n : ℕ) : ℤ) := by exact_mod_cast (pow_pos hb n)
  obtain ⟨live,hPadTrack,hPadLive⟩ := oracleLightSelectorLowGroupedStoredPad_initialized hPadRow hCopy hFill
    hPadRun (by simp [args,frame,Expr.val]) (by simpa [args,frame,Expr.val] using hCols')
    (by simpa [args,frame,Expr.val] using hWidth) (by simpa [args,frame,Expr.val,Nat.cast_mul] using hSource)
  have hPadded : OracleWalshInitializedRange live padded (((a*b)^n : ℕ) : ℤ) := by
    simpa [args,frame,Expr.val,mul_pow,Nat.cast_mul] using hPadLive
  cases hPackCall with | @call _ _ packed _ _ _ _ packTime hPackArgs hPackCode hPackDepth hPackRun =>
  rw [hPack,Option.some.injEq] at hPackCode
  cases hPackCode
  have hPackRun' : Exec lim P (d+1) (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile)
      ⟨frame [↑n,↑a,↑b,((b^n : ℕ) : ℤ),↑padded,↑table,(((a*b)^n : ℕ) : ℤ),↑dst],mid.mem⟩ packed packTime := by
    simpa [args,frame,Expr.val,Function.update_of_ne] using hPackRun
  obtain ⟨ready,hTrack,hWritten⟩ := oracleLightSelectorGenerateAndPackTensorOperand_initialized
    hGenerate hStage hRow hMapCopy hPackTile ha hb hN hA hB hMul hTable hSrc hDstMap hSpace (by omega) hPadded hPackRun'
  refine ⟨ready,.seq (.call (σ' := mid) hPadArgs (by simp [OracleNativeExpressionReads]) hPad hPadDepth hPadTrack)
    (.call (σ' := packed) hPackArgs (by simp [OracleNativeExpressionReads]) hPack hPackDepth ?_),hWritten⟩
  simpa [args,frame,Expr.val,Function.update_of_ne] using hTrack

/-- Run the actual panel population and attach the verified packing
pass at the compact producer output. -/
theorem oracleLightSelectorLowCroppedPanelBuildPack_initialized
    {lim : Limits} {P : Program}
    {d t pPopulate pPadPack pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst inner cols context base stride jobs rsrc rdst M k srcPrivate dstPrivate powers : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} {populate : Stmt}
    (hPopulate : P[pPopulate]? = some populate)
    (hPadPack : P[pPadPack]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : padded+(a*b)^n ≤ lim.space)
    (hCols : cols ≤ b^n) (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+5 < lim.depth) :
    let populateArgs : List ℤ := [↑context,↑base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),
      ↑jobs,↑compact,((inner*cols : ℕ) : ℤ),↑rsrc,↑rdst,↑M,↑stride,0,1,↑srcPrivate,↑dstPrivate,↑powers,
      ((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)]
    let args : List ℤ := populateArgs ++ [↑n,↑a,↑b,((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),↑inner,↑cols,↑padded,
      ↑table,(((a*b)^n : ℕ) : ℤ),↑dst]
    Exec lim P d (selectorLowCroppedPanelBuildPackBody pPopulate pPadPack) ⟨frame args,μ⟩ out t →
    (∀ mid work, Exec lim P (d+1) populate ⟨frame populateArgs,μ⟩ mid work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) populate ⟨frame populateArgs,μ⟩ mid work r live ∧
        OracleWalshInitializedRange live compact ((inner*cols : ℕ) : ℤ)) →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCroppedPanelBuildPackBody pPopulate pPadPack)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready dst (((a*b)^n : ℕ) : ℤ) := by
  intro populateArgs args h hTrackPopulation
  unfold selectorLowCroppedPanelBuildPackBody at h ⊢
  cases h with | seq hLoad hPackCall =>
  cases hLoad with | @call _ _ mid _ _ _ _ loadTime hLoadArgs hLoadCode hLoadDepth hLoadRun =>
  rw [hPopulate,Option.some.injEq] at hLoadCode
  cases hLoadCode
  obtain ⟨live,hLoaded,hSource⟩ := hTrackPopulation mid loadTime (by
    simpa [args,populateArgs,frame,Expr.val] using hLoadRun)
  cases hPackCall with | @call _ _ packed _ _ _ _ packTime hPackArgs hPackCode hPackDepth hPackRun =>
  rw [hPadPack,Option.some.injEq] at hPackCode
  cases hPackCode
  have hRun : Exec lim P (d+1) (selectorLowGroupedStoredPadPackBody pPad pPack)
      ⟨frame [↑n,↑a,↑b,((a^n : ℕ) : ℤ),((b^n : ℕ) : ℤ),↑compact,↑inner,↑cols,↑padded,↑table,
        (((a*b)^n : ℕ) : ℤ),↑dst],mid.mem⟩ packed packTime := by
    simpa [args,populateArgs,frame,Expr.val,Function.update_of_ne] using hPackRun
  obtain ⟨ready,hTrack,hWritten⟩ := oracleLightSelectorLowGroupedStoredPadPack_initialized
    hPad hPadRow hCopy hFill hPack hGenerate hStage hRow hMapCopy hPackTile
    ha hb hN hA hB hMul hTable hSrc hCols hDstMap hSpace (by omega) hSource hRun
  refine ⟨ready,.seq (r' := live)
    (.call (σ' := mid) hLoadArgs (by simp [OracleNativeExpressionReads]) hPopulate hLoadDepth ?_)
    (.call (σ' := packed) hPackArgs (by simp [OracleNativeExpressionReads]) hPadPack hPackDepth ?_),hWritten⟩
  · simpa [args,populateArgs,frame,Expr.val] using hLoaded
  · simpa [args,populateArgs,frame,Expr.val,Function.update_of_ne] using hTrack

private def sharedRootJobExpr (i : ℕ) : Expr := M (v 3 +' k i)

/-- Track the actual coefficient gather from a live 19-word job
descriptor and the store to the compact panel. -/
theorem oracleLightSelectorLowSharedRootJob_initialized
    {lim : Limits} {P : Program} {d t pGather context row dst : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} {gather : Stmt}
    (hGather : P[pGather]? = some gather)
    (hContext : OracleWalshInitializedRange r (((context+19*row : ℕ) : ℤ)) 19)
    (h : Exec lim P d (selectorLowSharedRootJobBody pGather) ⟨frame [context,row,dst],μ⟩ out t)
    (hContinue : ∀ after work,
      Exec lim P (d+1) gather ⟨frame (selectorLowSharedRootJobArgs μ context row),μ⟩ after work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) gather
        ⟨frame (selectorLowSharedRootJobArgs μ context row),μ⟩ after work r live) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowSharedRootJobBody pGather)
      ⟨frame [context,row,dst],μ⟩ out t r ready ∧ (dst : ℤ) ∈ ready := by
  unfold selectorLowSharedRootJobBody at h ⊢
  cases h with | seq hSet hTail =>
  cases hSet with | set hSet =>
  cases hTail with | seq hCall hTail =>
  cases hCall with | @call _ _ after _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hGather,Option.some.injEq] at hCode
  cases hCode
  let args := (List.range 19).map sharedRootJobExpr
  let state := State.mk (Function.update (frame [context,row,dst]) 3 ((context : ℤ)+19*row)) μ
  have hArgsEq : args.map (·.val state) = selectorLowSharedRootJobArgs μ context row := by
    simp only [args,selectorLowSharedRootJobArgs,List.map_map]
    apply List.map_congr_left
    intro i _
    change μ (((context : ℤ)+19*(row : ℤ))+(i : ℤ)).toNat = _
    congr 1
  change Exec lim P (d+1) gather ⟨frame (args.map (·.val state)),μ⟩ after work at hRun
  obtain ⟨live,hTrack⟩ := hContinue after work (by rw [← hArgsEq]; exact hRun)
  cases hTail with | seq hStore hRet =>
  cases hStore with | store hAddr hVal hFit =>
  cases hRet with | set hRet =>
  have hReads : ∀ e ∈ args, OracleNativeExpressionReads state r e := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i < 19 := List.mem_range.mp hi
    refine ⟨⟨trivial,trivial⟩,?_⟩
    change (context : ℤ)+19*(row : ℤ)+(i : ℤ) ∈ r
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      hContext i (by positivity) (by exact_mod_cast hi')
  refine ⟨insert (dst : ℤ) live,.seq (.set hSet (by trivial)) (.seq (r' := live)
    (.call (σ' := after) hArgs hReads hGather hDep ?_)
    (.seq (.store hAddr hVal hFit trivial trivial) (.set hRet trivial))),Set.mem_insert _ _⟩
  change OracleNativeInitializedExec lim P (d+1) _ ⟨frame (args.map (·.val state)),μ⟩ _ _ _ _
  rwa [hArgsEq]

/-- The native root batch passes the initialized root arena to its
coefficient sweep and returns the initialized compact panel. -/
theorem oracleLightSelectorLowSharedRootsBatch_initialized
    {lim : Limits} {P : Program} {d t pBins pJobs : ℕ} {a b : State} {r : Set ℤ}
    {bins jobs : Stmt}
    (hBins : P[pBins]? = some bins) (hJobs : P[pJobs]? = some jobs)
    (h : Exec lim P d (selectorLowSharedRootsBatchBody pBins pJobs) a b t)
    (hRoot : ∀ mid work,
      Exec lim P (d+1) bins ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,0],a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) bins
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,0],a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (a.loc 1) (a.loc 2*a.loc 3))
    (hPanel : ∀ (mid after : State) work ready, r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 2*a.loc 3) →
      Exec lim P (d+1) jobs ⟨frame [a.loc 4,a.loc 5,a.loc 6,1,0],mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) jobs
        ⟨frame [a.loc 4,a.loc 5,a.loc 6,1,0],mid.mem⟩ after work ready final ∧
        OracleWalshInitializedRange final (a.loc 5) (a.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowSharedRootsBatchBody pBins pJobs)
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 5) (a.loc 6) := by
  unfold selectorLowSharedRootsBatchBody at h ⊢
  cases h with | seq hMake hRead =>
  cases hMake with | @call _ _ mid _ _ _ _ makeTime hArgs hCode hDepth hRun =>
  rw [hBins,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hSpan⟩ := hRoot mid makeTime (by simpa [Expr.val] using hRun)
  cases hRead with | @call _ _ after _ _ _ _ readTime hReadArgs hReadCode hReadDepth hReadRun =>
  rw [hJobs,Option.some.injEq] at hReadCode
  cases hReadCode
  obtain ⟨final,hPart,hOut⟩ := hPanel mid after readTime ready hTrack.keeps hSpan (by
    simpa [Expr.val,Function.update_of_ne] using hReadRun)
  refine ⟨final,.seq (r' := ready)
    (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hBins hDepth ?_)
    (.call (σ' := after) hReadArgs (by simp [OracleNativeExpressionReads]) hJobs hReadDepth ?_),hOut⟩
  · simpa [Expr.val] using hTrack
  · simpa [Expr.val,Function.update_of_ne] using hPart

/-- Track the canonical population pipeline from the actual context
writer through its root and coefficient batch. -/
theorem oracleLightSelectorLowContextCanonicalBatch_initialized
    {lim : Limits} {P : Program} {d t pContext pBatch : ℕ} {a b : State} {r : Set ℤ}
    {context batch : Stmt}
    (hContext : P[pContext]? = some context) (hBatch : P[pBatch]? = some batch)
    (h : Exec lim P d (selectorLowContextCanonicalBatchBody pContext pBatch) a b t)
    (hWrite : ∀ mid work,
      let args := [a.loc 0,a.loc 2,a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11,a.loc 12,
        a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 3,a.loc 17]
      Exec lim P (d+1) context ⟨frame args,a.mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) context ⟨frame args,a.mem⟩ mid work r ready ∧
        OracleWalshInitializedRange ready (a.loc 0) (11*a.loc 2))
    (hPopulation : ∀ (mid after : State) work ready, r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 0) (11*a.loc 2) →
      let args := [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6]
      Exec lim P (d+1) batch ⟨frame args,mid.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) batch ⟨frame args,mid.mem⟩ after work ready final ∧
        OracleWalshInitializedRange final (a.loc 5) (a.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowContextCanonicalBatchBody pContext pBatch)
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 5) (a.loc 6) := by
  unfold selectorLowContextCanonicalBatchBody at h ⊢
  cases h with | seq hMake hRead =>
  cases hMake with | @call _ _ mid _ _ _ _ makeTime hArgs hCode hDepth hRun =>
  rw [hContext,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hSpan⟩ := hWrite mid makeTime (by simpa [Expr.val] using hRun)
  cases hRead with | @call _ _ after _ _ _ _ readTime hReadArgs hReadCode hReadDepth hReadRun =>
  rw [hBatch,Option.some.injEq] at hReadCode
  cases hReadCode
  obtain ⟨final,hPart,hOut⟩ := hPopulation mid after readTime ready hTrack.keeps hSpan (by
    simpa [Expr.val,Function.update_of_ne] using hReadRun)
  refine ⟨final,.seq (r' := ready)
    (.call (σ' := mid) hArgs (by simp [OracleNativeExpressionReads]) hContext hDepth ?_)
    (.call (σ' := after) hReadArgs (by simp [OracleNativeExpressionReads]) hBatch hReadDepth ?_),hOut⟩
  · simpa [Expr.val] using hTrack
  · simpa [Expr.val,Function.update_of_ne] using hPart

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTilePrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowGroupedArgumentExpr (reg i : ℕ) : Expr :=
  M (v reg +' k i)

def selectorLowGroupedOperandArgs (μ : ℕ → ℤ) (base width : ℕ) : List ℤ :=
  (List.range width).map (fun i => μ (base+i))

/-- Invoke the native selector and native stored-coefficient builders from
their two fixed-width argument records. -/
def selectorLowGroupedTilePrepareBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft ((List.range 18).map (selectorLowGroupedArgumentExpr 0)) 2 ;;
  .call pRight ((List.range 13).map (selectorLowGroupedArgumentExpr 1)) 0

private theorem selectorLowGroupedArguments_give {lim : Limits}
    {state : State} {reg base width : ℕ}
    (hbase : state.loc reg = (base : ℤ)) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hEnd : base+width ≤ lim.space) :
    (∀ e ∈ (List.range width).map (selectorLowGroupedArgumentExpr reg), e.Safe lim state) ∧
    ((List.range width).map (selectorLowGroupedArgumentExpr reg)).map (Expr.val state) =
      selectorLowGroupedOperandArgs state.mem base width := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp hi
    simp [selectorLowGroupedArgumentExpr,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hbase,abs_le]
    omega
  · rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,selectorLowGroupedArgumentExpr,Expr.val,Op.eval,hbase]
    rw [← Nat.cast_add,Int.toNat_natCast]

theorem selectorLowGroupedTilePrepare_calls_meets {lim : Limits} {P : Program}
    {d entry pLeft pRight leftArgs rightArgs costL costR : ℕ} {μ : ℕ → ℤ}
    {LeftReady RightReady : (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowGroupedTilePrepareBody pLeft pRight))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeftEnd : leftArgs+18 ≤ lim.space) (hRightEnd : rightArgs+13 ≤ lim.space)
    (hL : Meets lim P pLeft (d+1) (selectorLowGroupedOperandArgs μ leftArgs 18) μ costL
      (fun _ out => LeftReady out))
    (hR : ∀ mid, LeftReady mid →
      Meets lim P pRight (d+1) (selectorLowGroupedOperandArgs mid rightArgs 13) mid costR
        (fun _ out => RightReady out)) :
    Meets lim P entry d [leftArgs,rightArgs] μ (costL+costR+240)
      (fun _ out => RightReady out) := by
  have hCostL : (List.map (Expr.cost ∘ selectorLowGroupedArgumentExpr 0) (List.range 18)).sum ≤ 126 := by
    decide +kernel
  have hCostR : (List.map (Expr.cost ∘ selectorLowGroupedArgumentExpr 1) (List.range 13)).sum ≤ 91 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowGroupedTilePrepareBody
  refine Ends.callToThen hL ?_
    (selectorLowGroupedArguments_give (reg := 0) rfl hSpace hLeftEnd) hDepth ?_
  · intro ret mid hMid
    refine Ends.callTo (hR mid hMid) (fun _ _ h => h) ?_ hDepth ?_
    · exact selectorLowGroupedArguments_give (reg := 1) rfl hSpace hRightEnd
    · light_time [selectorLowGroupedArgumentExpr]
  · light_time [selectorLowGroupedArgumentExpr]

/-- The descriptors, constants, and routing information needed before
the two operand constructors have run. -/
structure SelectorTileScheduledJob.LightNonOperands {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  rowEnd : row+11 ≤ lim.space
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  metadataEnd : J.p.metadata.start+51 ≤ lim.space
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j

theorem SelectorTileScheduledJob.LightNonOperands.ready {w : ℕ} {J : SelectorTileScheduledJob w}
    {lim : Limits} {μ : ℕ → ℤ} {row : ℕ} (cert : J.LightNonOperands lim μ row)
    (left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      μ (J.p.leftInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inl word))
    (right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      μ (J.p.rightInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inr word)) :
    J.LightPrepared lim μ row :=
  ⟨cert.rowData,cert.rowEnd,cert.metadata,cert.metadataEnd,cert.coefficients,
    cert.scatter,cert.scatterEnd,cert.leftEnd,cert.rightEnd,left,right,cert.ids,cert.offsets⟩

/-- The selected panel values certified by the two builders are precisely
the raw tensor evaluator's operand ABI. -/
theorem SelectorTileScheduledJob.LightNonOperands.ready_ofPaddedGroup {w rows inner cols : ℕ}
    {J : SelectorTileScheduledJob w} {lim : Limits} {μ : ℕ → ℤ} {row : ℕ}
    (cert : J.LightNonOperands lim μ row)
    (A : Matrix (Fin rows) (Fin inner) ℤ) (B : Matrix (Fin inner) (Fin cols) ℤ)
    (hA : J.A = selectorLowGroupedPaddedMatrix A) (hB : J.B = selectorLowGroupedPaddedMatrix B)
    (left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      μ (J.p.leftInput+(finFunctionFinEquiv word).val) =
        match selectorLowPrefixLive (live := rows)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
          selectorLowPrefixLive (live := inner)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
        | some r, some c => A r c
        | _, _ => 0)
    (right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      μ (J.p.rightInput+(finFunctionFinEquiv word).val) =
        match selectorLowPrefixLive (live := inner)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
          selectorLowPrefixLive (live := cols)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
        | some r, some c => B r c
        | _, _ => 0) :
    J.LightPrepared lim μ row := by
  apply cert.ready
  · intro word
    rw [hA]
    exact left word
  · intro word
    rw [hB]
    exact right word

/-- The paired runtime preparation builds both tensor inputs and leaves
the native rectangular dispatcher ready to launch. Its two callees are
the verified lane build/pad/pack and coefficient build/pad/pack paths. -/
theorem selectorLowGroupedTilePrepare_meets {lim : Limits} {P : Program}
    {d entry pLeft pRight leftArgs rightArgs costL costR row w : ℕ} {μ : ℕ → ℤ}
    (J : SelectorTileScheduledJob w) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedTilePrepareBody pLeft pRight))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeftEnd : leftArgs+18 ≤ lim.space) (hRightEnd : rightArgs+13 ≤ lim.space)
    (hL : Meets lim P pLeft (d+1) (selectorLowGroupedOperandArgs μ leftArgs 18) μ costL
      (fun _ out => (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
        out (J.p.leftInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
        ∀ z, keep z → out z = μ z))
    (hR : ∀ mid, (∀ z, keep z → mid z = μ z) →
      Meets lim P pRight (d+1) (selectorLowGroupedOperandArgs mid rightArgs 13) mid costR
        (fun _ out => J.LightNonOperands lim out row ∧
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
          ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              mid (J.p.leftInput+(finFunctionFinEquiv word).val))) :
    Meets lim P entry d [leftArgs,rightArgs] μ (costL+costR+240)
      (fun _ out => J.LightPrepared lim out row) := by
  refine selectorLowGroupedTilePrepare_calls_meets he hDepth hSpace hLeftEnd hRightEnd hL ?_
  intro mid ⟨hLeft,hKeep⟩
  refine (hR mid hKeep).mono le_rfl ?_
  intro _ out ⟨hMeta,hRight,hPreserve⟩
  exact hMeta.ready (fun word => (hPreserve word).trans (hLeft word)) hRight

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRaggedStarts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

def selectorLowRaggedPrefix (len : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 * ∑ i ∈ Finset.range j, len i

theorem selectorLowRaggedPrefix_succ (len : ℕ → ℕ) (j : ℕ) :
    selectorLowRaggedPrefix len (j+1) = selectorLowRaggedPrefix len j + 2*len j := by
  simp [selectorLowRaggedPrefix,Finset.sum_range_succ,Nat.mul_add]

theorem selectorLowRaggedPrefix_mono (len : ℕ → ℕ) :
    Monotone (selectorLowRaggedPrefix len) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [selectorLowRaggedPrefix_succ]
  omega

/-- The scatter target is independent of the tile owning the request. -/
def selectorLowRaggedTarget (len : ℕ → ℕ) (copy : ℕ) (side : Bool) (degree : ℕ) : ℕ :=
  selectorLowRaggedPrefix len copy + (if side then len copy else 0) + degree

theorem selectorLowRaggedTarget_lt_end (len : ℕ → ℕ) (copy : ℕ) (side : Bool) {degree : ℕ}
    (h : degree < len copy) :
    selectorLowRaggedTarget len copy side degree < selectorLowRaggedPrefix len (copy+1) := by
  rw [selectorLowRaggedPrefix_succ]
  cases side <;> simp [selectorLowRaggedTarget] <;> omega

theorem selectorLowRaggedTarget_lt_of_copy_lt (len : ℕ → ℕ)
    {i j x y : ℕ} (left right : Bool) (h : i < j) (hx : x < len i) :
    selectorLowRaggedTarget len i left x < selectorLowRaggedTarget len j right y :=
  (selectorLowRaggedTarget_lt_end len i left hx).trans_le
    ((selectorLowRaggedPrefix_mono len h).trans (by unfold selectorLowRaggedTarget; omega))

theorem selectorLowRaggedTarget_inj (len : ℕ → ℕ)
    {i j x y : ℕ} {left right : Bool} (hx : x < len i) (hy : y < len j)
    (he : selectorLowRaggedTarget len i left x = selectorLowRaggedTarget len j right y) :
    i = j ∧ left = right ∧ x = y := by
  have hCopy : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (ne_of_lt (selectorLowRaggedTarget_lt_of_copy_lt len left right h hx) he).elim
    · exact h
    · exact (ne_of_lt (selectorLowRaggedTarget_lt_of_copy_lt len right left h hy) he.symm).elim
  subst j
  cases left <;> cases right <;> simp [selectorLowRaggedTarget] at he ⊢ <;> omega

/-- Create two adjacent result intervals for each copy, using its actual
degree length. Return the exact number of required result words. -/
def selectorLowRaggedStartsBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 0) ;;
  .while (v 3 <' v 1) (
    .set 5 (M (v 0 +' v 3)) ;;
    .set 6 (v 2 +' k 2 *' v 3) ;;
    .store (v 6) (v 4) ;;
    .store (v 6 +' k 1) (v 4 +' v 5) ;;
    .set 4 (v 4 +' k 2 *' v 5) ;;
    .set 3 (v 3 +' k 1) ;;
    .set 5 (k 0) ;;
    .set 6 (k 0)) ;;
  .set 0 (v 4)

def selectorLowRaggedStartsTime (copies : ℕ) : ℕ := 150*copies+50

set_option maxHeartbeats 2000000 in
theorem selectorLowRaggedStarts_meets {lim : Limits} {P : Program}
    {d entry lengths copies starts : ℕ} {μ : ℕ → ℤ} (len : ℕ → ℕ)
    (he : P[entry]? = some selectorLowRaggedStartsBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hLength : lengths+copies ≤ lim.space) (hStarts : starts+2*copies ≤ lim.space)
    (hApart : Apart lengths copies starts (2*copies))
    (hTotal : (selectorLowRaggedPrefix len copies : ℤ) ≤ lim.word)
    (hRead : ∀ i < copies, μ (lengths+i) = (len i : ℤ)) :
    Meets lim P entry d [lengths,copies,starts] μ (selectorLowRaggedStartsTime copies)
      (fun ret out => ret = (selectorLowRaggedPrefix len copies : ℤ) ∧
        (∀ j < copies, out (starts+2*j) = (selectorLowRaggedPrefix len j : ℤ) ∧
          out (starts+2*j+1) = ((selectorLowRaggedPrefix len j+len j : ℕ) : ℤ)) ∧
        SameOutside μ out starts (2*copies)) := by
  let pref := selectorLowRaggedPrefix len
  let W (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (starts+2*i) = (pref i : ℤ) ∧
      mem (starts+2*i+1) = ((pref i+len i : ℕ) : ℤ)) ∧ SameOutside μ mem starts (2*copies)
  let Inv (j : ℕ) (σ : State) :=
    σ.loc = frame [lengths,copies,starts,j,pref j] ∧ W j σ.mem
  have hZero : pref 0 = 0 := by simp [pref,selectorLowRaggedPrefix]
  have hBound (j : ℕ) (hj : j ≤ copies) : (pref j : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowRaggedPrefix_mono len hj)).trans hTotal
  apply Meets.of_body he
  unfold selectorLowRaggedStartsBody selectorLowRaggedStartsTime
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  have hLoop : Ends lim P d
      (.while (v 3 <' v 1) (
        .set 5 (M (v 0 +' v 3)) ;;
        .set 6 (v 2 +' k 2 *' v 3) ;;
        .store (v 6) (v 4) ;;
        .store (v 6 +' k 1) (v 4 +' v 5) ;;
        .set 4 (v 4 +' k 2 *' v 5) ;;
        .set 3 (v 3 +' k 1) ;;
        .set 5 (k 0) ;;
        .set 6 (k 0)))
      ⟨frame [lengths,copies,starts,0,0],μ⟩ (150*copies+20) (Inv copies) := by
    refine (Ends.while (Q := Inv copies) Inv copies (fun _ => 130) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · exact ⟨by simp [hZero],by simp [W,SameOn.refl]⟩
    · intro j σ hj hInv
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hloc,hVals,hFrame⟩ := hInv
      change loc = frame [lengths,copies,starts,j,pref j] at hloc
      subst loc
      dsimp only at hVals hFrame
      let addr := starts+2*j
      have hStep : pref (j+1) = pref j+2*len j := selectorLowRaggedPrefix_succ len j
      have hStepZ : (pref (j+1) : ℤ) = (pref j : ℤ)+2*(len j : ℤ) := by exact_mod_cast hStep
      have hBoundJ := hBound j (by omega)
      have hBoundNext := hBound (j+1) (by omega)
      have hLenMem : mem (lengths+j) = (len j : ℤ) := by
        rw [hFrame _ (by unfold Outside Apart at *; omega),hRead j hj]
      have hLenZ : mem ((lengths : ℤ)+(j : ℤ)).toNat = (len j : ℤ) := by
        rwa [show ((lengths : ℤ)+(j : ℤ)).toNat = lengths+j by omega]
      refine ⟨by light_side,by light_side,?_⟩
      light_set (len j : ℤ) using hLenMem,hLenZ
      light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
      light_store addr (pref j : ℤ)
      light_store (addr+1) ((pref j+len j : ℕ) : ℤ) using Nat.cast_add
      light_set (pref (j+1) : ℤ) using hStepZ
      light_set ((j+1 : ℕ) : ℤ)
      light_set (0 : ℤ)
      light_set (0 : ℤ)
      refine ⟨?_,?_,?_⟩
      · have h := frame_append_zeros [↑lengths,↑copies,↑starts,(j : ℤ)+1,↑(pref (j+1))] 2
        simpa [setLocal,Nat.cast_add] using h
      · intro i hi
        dsimp only
        by_cases hEq : i = j
        · subst i
          constructor <;> simp [addr]
        · obtain ⟨h0,h1⟩ := hVals i (by omega)
          have ht : starts+2*i+1 < addr := by dsimp [addr]; omega
          exact ⟨by rw [Function.update_of_ne (by omega : starts+2*i ≠ addr+1),
              Function.update_of_ne (by omega : starts+2*i ≠ addr),h0],
            by rw [Function.update_of_ne (by omega : starts+2*i+1 ≠ addr+1),
              Function.update_of_ne (by omega : starts+2*i+1 ≠ addr),h1]⟩
      · dsimp only
        exact (hFrame.write (by unfold Outside; dsimp [addr]; omega) _).write
          (by unfold Outside; dsimp [addr]; omega) _
    · intro σ hσ
      have hloc := hσ.1
      change σ.loc = _ at hloc
      exact ⟨by light_side [hloc],by light_side [hloc],hσ⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ hσ
  obtain ⟨hloc,hRows,hFrame⟩ := hσ
  have hf := hBound copies le_rfl
  rcases σ with ⟨loc,mem⟩
  change loc = frame [lengths,copies,starts,copies,pref copies] at hloc
  subst loc
  exact Ends.setTo (pref copies : ℤ) ⟨rfl,hRows,hFrame⟩ (by light_side) (by light_time)

/-- A repeated tensor source may serve distinct read requests. Their
distinct result addresses keep the additive tile scatter collision-free. -/
theorem selectorLowRaggedScatter_single {Request : Type*} [DecidableEq Request]
    (jobs : Finset Request) (len : ℕ → ℕ) (copy : Request → ℕ)
    (side : Request → Bool) (degree : Request → ℕ) (value : Request → ℤ)
    (hLive : ∀ a ∈ jobs, degree a < len (copy a))
    (hUnique : ∀ a ∈ jobs, ∀ b ∈ jobs,
      copy a = copy b → side a = side b → degree a = degree b → a = b)
    (a : Request) (ha : a ∈ jobs) :
    (∑ b ∈ jobs, if selectorLowRaggedTarget len (copy a) (side a) (degree a) =
      selectorLowRaggedTarget len (copy b) (side b) (degree b) then value b else 0) = value a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    apply if_neg
    intro he
    obtain ⟨hc,hs,hd⟩ := selectorLowRaggedTarget_inj len (hLive a ha) (hLive b hb) he
    exact hba (hUnique a ha b hb hc hs hd).symm
  · exact fun hn => (hn ha).elim

/-- Read a prepared interval start and compute the request ID used by
the tile's output scatter. -/
def selectorLowRaggedTargetBody : Stmt :=
  .set 0 (M (v 0 +' (k 2 *' v 1 +' v 2)) +' v 3)

theorem selectorLowRaggedTarget_meets {lim : Limits} {P : Program}
    {d entry starts copy degree : ℕ} {μ : ℕ → ℤ} (len : ℕ → ℕ) (side : Bool)
    (he : P[entry]? = some selectorLowRaggedTargetBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (2 : ℤ) ≤ lim.word)
    (hAddr : starts+(2*copy+(if side then 1 else 0)) < lim.space)
    (hTarget : (selectorLowRaggedTarget len copy side degree : ℤ) ≤ lim.word)
    (hStart : μ (starts+(2*copy+(if side then 1 else 0))) =
      ((selectorLowRaggedPrefix len copy+(if side then len copy else 0) : ℕ) : ℤ)) :
    Meets lim P entry d [starts,copy,((if side then 1 else 0 : ℕ) : ℤ),degree] μ 20
      (fun ret out => ret = (selectorLowRaggedTarget len copy side degree : ℤ) ∧ out = μ) := by
  let bit : ℕ := if side then 1 else 0
  have hAddress : ((starts : ℤ)+(2*(copy : ℤ)+(bit : ℤ))).toNat = starts+(2*copy+bit) := by
    omega
  have hRead : μ (starts+(2*copy+bit)) =
      (selectorLowRaggedPrefix len copy : ℤ) + ((if side then len copy else 0 : ℕ) : ℤ) := by
    simpa [bit,Nat.cast_add] using hStart
  have hValue : (selectorLowRaggedTarget len copy side degree : ℤ) =
      (selectorLowRaggedPrefix len copy : ℤ) + ((if side then len copy else 0 : ℕ) : ℤ) +
      (degree : ℤ) := by simp [selectorLowRaggedTarget,Nat.cast_add]
  change Meets lim P entry d [starts,copy,bit,degree] μ 20 _
  apply Meets.of_body he
  unfold selectorLowRaggedTargetBody
  cases side
  · have ha : ((starts : ℤ)+2*(copy : ℤ)).toNat = starts+2*copy := by omega
    simp [bit,selectorLowRaggedTarget,Nat.cast_add] at hRead hTarget hAddr ⊢
    exact Ends.setTo _ ⟨rfl,rfl⟩ (by light_side [ha,hRead]) (by light_time)
  · have ha : ((starts : ℤ)+(2*(copy : ℤ)+1)).toNat = starts+(2*copy+1) := by omega
    simp [bit,selectorLowRaggedTarget,Nat.cast_add] at hRead hTarget hAddr ⊢
    exact Ends.setTo _ ⟨rfl,rfl⟩ (by light_side [ha,hRead]) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRaggedScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Read back one complete full-fold coefficient from the additive tile
scatter. Tile requests may repeat a source, but each live degree has one
destination in this batch. -/
theorem selectorLowGroupedRaggedScatter_readback {w count : ℕ}
    (len copy degree : ℕ → ℕ) (side : ℕ → Bool) (value : ℕ → ℤ)
    (base : ℤ) (m next : ℤ → BitVec w) (hw : 0 < w)
    (hLive : ∀ j < count, degree j < len (copy j))
    (hUnique : ∀ j < count, ∀ k < count,
      copy j = copy k → side j = side k → degree j = degree k → j = k)
    (j : ℕ) (hj : j < count)
    (hZero : m (base+selectorLowRaggedTarget len (copy j) (side j) (degree j)) = 0)
    (hWord : |value j| < (2 : ℤ)^(w-1))
    (hScatter : next (base+selectorLowRaggedTarget len (copy j) (side j) (degree j)) =
      m (base+selectorLowRaggedTarget len (copy j) (side j) (degree j)) + BitVec.ofInt w
        (∑ k ∈ Finset.range count,
          if base+selectorLowRaggedTarget len (copy j) (side j) (degree j) =
            base+selectorLowRaggedTarget len (copy k) (side k) (degree k) then value k else 0)) :
    (next (base+selectorLowRaggedTarget len (copy j) (side j) (degree j))).toInt = value j := by
  have hSum := selectorLowRaggedScatter_single (Finset.range count) len copy side degree value
    (fun i hi => hLive i (Finset.mem_range.mp hi))
    (fun i hi k hk => hUnique i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk))
    j (Finset.mem_range.mpr hj)
  have hCond (k : ℕ) :
      (base+(selectorLowRaggedTarget len (copy j) (side j) (degree j) : ℤ) =
        base+(selectorLowRaggedTarget len (copy k) (side k) (degree k) : ℤ)) ↔
      selectorLowRaggedTarget len (copy j) (side j) (degree j) =
        selectorLowRaggedTarget len (copy k) (side k) (degree k) := by omega
  simp_rw [hCond] at hScatter
  rw [hScatter,hZero,hSum]
  change (0#w + BitVec.ofInt w (value j)).toInt = value j
  rw [BitVec.zero_add]
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hWord).1.le (abs_lt.mp hWord).2

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler EndStatement
open scoped BigOperators

/-- Attach live grouped requests to a physical tile. Requests from
different tiles may read the same matrix entry, but the scheduler writes
a unique result cell for each prescribed coefficient. -/
structure SelectorLowGroupedScheduledRoute {w : ℕ} (job : SelectorTileScheduledJob w)
    (len : ℕ → ℕ) (base : ℤ) where
  copy : ℕ → ℕ
  side : ℕ → Bool
  degree : ℕ → ℕ
  coefficient : ℕ → ℤ
  live : ∀ r < job.b.count, degree r < len (copy r)
  base_eq : job.scatter.base = base
  id_eq : ∀ r < job.b.count, job.request r = selectorLowRaggedTarget len (copy r) (side r) (degree r)
  product_eq : ∀ r < job.b.count, job.b.value r = coefficient r

/-- The verified dispatcher computes the sum of the prescribed live
coefficients, expressed directly in the ragged result addressing format. -/
theorem selectorLowGroupedSchedule_dispatch {w : ℕ} {sz : Sizes w}
    {state : State} {q : ℕ} {m : ℤ → BitVec w}
    (jobs : ℕ → SelectorTileScheduledJob w) (base total t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (len : ℕ → ℕ) (resultBase : ℤ)
    (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) len resultBase)
    (before after : List EndStatement.Instr) (baseCell countCell : ℕ) (hw : 0 < w)
    (frame : Framed sz state q m)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < sz.lim.space) (hCountFit : countCell < sz.lim.space)
    (hb : state.mem baseCell = (base : ℤ)) (hc : state.mem countCell = (total : ℤ))
    (prepared : ∀ j < total, (jobs j).LightPrepared sz.lim state.mem (base+11*j)) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        exec P t (before.length+1083) next ∧
      SelectorTileBatchDispatchCursor next base total total ∧
      (∀ z ∈ tracked, next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, ∑ r ∈ Finset.range (jobs j).b.count,
          if z = resultBase+selectorLowRaggedTarget len ((route j).copy r) ((route j).side r)
            ((route j).degree r) then (route j).coefficient r else 0)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  obtain ⟨next,hExec,hCursor,hValues,hFrame⟩ :=
    selectorTileScheduledDispatch_fromLightHeap jobs base total t tracked layout before after
      baseCell countCell hw frame hBaseCell hCountCell hBaseFit hCountFit hb hc prepared
  refine ⟨next,hExec,hCursor,?_,hFrame⟩
  intro z hz
  rw [hValues z hz]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold SelectorTileScheduledJob.contribution
  apply Finset.sum_congr rfl
  intro r hr
  have h := Finset.mem_range.mp hr
  rw [(route j).base_eq,(route j).id_eq r h,← (jobs j).value r h,(route j).product_eq r h]

/-- Exact readback after any number of tiles. Reusing matrix source
cells across requests is permitted. The destination triple is unique. -/
theorem selectorLowGroupedSchedule_readback {w total : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (len : ℕ → ℕ) (resultBase : ℤ)
    (route : ∀ j, SelectorLowGroupedScheduledRoute (jobs j) len resultBase)
    (m next : ℤ → BitVec w) (hw : 0 < w)
    (unique : ∀ t < total, ∀ j < (jobs t).b.count, ∀ u < total, ∀ k < (jobs u).b.count,
      (route t).copy j = (route u).copy k →
      (route t).side j = (route u).side k →
      (route t).degree j = (route u).degree k → t = u ∧ j = k)
    (t j : ℕ) (ht : t < total) (hj : j < (jobs t).b.count)
    (z : ℤ)
    (hz : z = resultBase+selectorLowRaggedTarget len ((route t).copy j) ((route t).side j) ((route t).degree j))
    (hZero : m z = 0) (hWord : |(route t).coefficient j| < (2 : ℤ)^(w-1))
    (hNext : next z = m z + BitVec.ofInt w
      (∑ u ∈ Finset.range total, ∑ k ∈ Finset.range (jobs u).b.count,
        if z = resultBase+selectorLowRaggedTarget len ((route u).copy k) ((route u).side k)
          ((route u).degree k) then (route u).coefficient k else 0)) :
    (next z).toInt = (route t).coefficient j := by
  have hEq (u k : ℕ) (hu : u < total) (hk : k < (jobs u).b.count)
      (he : z = resultBase+selectorLowRaggedTarget len ((route u).copy k) ((route u).side k) ((route u).degree k)) :
      t = u ∧ j = k := by
    have hTarget : selectorLowRaggedTarget len ((route t).copy j) ((route t).side j) ((route t).degree j) =
        selectorLowRaggedTarget len ((route u).copy k) ((route u).side k) ((route u).degree k) := by omega
    obtain ⟨hc,hs,hd⟩ := selectorLowRaggedTarget_inj len ((route t).live j hj) ((route u).live k hk) hTarget
    exact unique t ht j hj u hu k hk hc hs hd
  have hSum : (∑ u ∈ Finset.range total, ∑ k ∈ Finset.range (jobs u).b.count,
        if z = resultBase+selectorLowRaggedTarget len ((route u).copy k) ((route u).side k)
          ((route u).degree k) then (route u).coefficient k else 0) = (route t).coefficient j := by
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single j]
      · simp [hz]
      · intro k hk hne
        apply if_neg
        intro he
        exact hne (hEq t k ht (Finset.mem_range.mp hk) he).2.symm
      · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim
    · intro u hu hne
      apply Finset.sum_eq_zero
      intro k hk
      apply if_neg
      intro he
      exact hne (hEq u k (Finset.mem_range.mp hu) (Finset.mem_range.mp hk) he).1.symm
    · exact fun hn => (hn (Finset.mem_range.mpr ht)).elim
  rw [hNext,hZero,hSum]
  change (0#w + BitVec.ofInt w ((route t).coefficient j)).toInt = (route t).coefficient j
  rw [BitVec.zero_add]
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hWord).1.le (abs_lt.mp hWord).2

end APSPResearch

end

/-! ### merged from `SelectorLowNativeLoadedRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate
open scoped Matrix

/-- A native gate checks the two route tables at the inverse-shifted
middle coordinates. Its correctness depends only on the loaded ordinal
predicates. -/
def walshKeepLoadedTranslation {M : ℕ}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) (shifted : FoldMiddle M) : Bool :=
  decide (routeTranslation shiftsL acceptL ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
    routeTranslation shiftsR acceptR ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)

theorem walshKeepLoadedTranslation_ordinals {M : ℕ}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) (shifted : FoldMiddle M) :
    let l := (walshMiddleShift (shiftsL.get i)).symm shifted.1
    let r := (walshMiddleShift (shiftsR.get j)).symm shifted.2
    walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR shifted =
      decide (walshTranslationOrdinal shiftsL acceptL l = i.val ∧
        walshTranslationOrdinal shiftsR acceptR r = j.val) := by
  simp only [walshKeepLoadedTranslation,walshTranslationOrdinal_eq_iff]


set_option maxHeartbeats 1000000 in
open Classical in
theorem walshRoutedShiftedLookup_loadedRoute_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M powers leftTable rightTable freq ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hFreq : (freq : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
    (hMiss : walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR shifted = false → Q 0 μ)
    (hSink : walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR shifted = true →
      let orig := ((walshMiddleShift (shiftsL.get i)).symm shifted.1,
        (walshMiddleShift (shiftsR.get j)).symm shifted.2)
      Meets lim P pSink (d+2) [ctx,(walshMiddleLayout M orig).val,freq] μ fuel Q) :
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val,
      powers,leftTable,rightTable,i.val,j.val,freq,ctx] μ (2*(80*M+20)+(fuel+55)+45) Q := by
  let orig := ((walshMiddleShift (shiftsL.get i)).symm shifted.1,
    (walshMiddleShift (shiftsR.get j)).symm shifted.2)
  have hpow : ((2^M : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.le_mul_of_pos_right (2^M) (by positivity : 0 < (2 : ℕ)^M) :
      ((2^M : ℕ) : ℤ) ≤ ((2^M*2^M : ℕ) : ℤ)).trans hCap
  have hi : (i.val : ℤ) ≤ lim.word := (by exact_mod_cast i.isLt.le : _ ≤ (shiftsL.length : ℤ)).trans hLenL
  have hj : (j.val : ℤ) ≤ lim.word := (by exact_mod_cast j.isLt.le : _ ≤ (shiftsR.length : ℤ)).trans hLenR
  let oL := walshTranslationOrdinal shiftsL acceptL orig.1
  let oR := walshTranslationOrdinal shiftsR acceptR orig.2
  have hLo : (oL : ℤ) ≤ lim.word :=
    (by exact_mod_cast (List.findIdx_le_length : oL ≤ shiftsL.length) :
      (oL : ℤ) ≤ shiftsL.length).trans hLenL
  have hRo : (oR : ℤ) ≤ lim.word :=
    (by exact_mod_cast (List.findIdx_le_length : oR ≤ shiftsR.length) :
      (oR : ℤ) ≤ shiftsR.length).trans hLenR
  have hk : walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR shifted =
      decide (oL = i.val ∧ oR = j.val) :=
    walshKeepLoadedTranslation_ordinals shiftsL shiftsR i j acceptL acceptR shifted
  have hGate := walshTranslationPairGate_meets (d := d+1) orig i.val j.val oL oR hg (by omega)
    (hLeft orig.1) (hRight orig.2) hLeftRegion hRightRegion hSpace hOne hCap hi hj hLo hRo hFreq hCtx
    (fun hn => hMiss (by rw [hk]; exact decide_eq_false hn))
    (fun hy => hSink (by rw [hk]; exact decide_eq_true hy))
  exact walshRoutedShiftedLookup_meets shifted (shiftsL.get i) (shiftsR.get j) he hx (by omega)
    hPowers hPowersRegion ((by exact_mod_cast (Nat.le_add_right leftTable (2^M)).trans hLeftRegion :
      (leftTable : ℤ) ≤ lim.space).trans hSpace)
    ((by exact_mod_cast (Nat.le_add_right rightTable (2^M)).trans hRightRegion :
      (rightTable : ℤ) ≤ lim.space).trans hSpace) hSpace hOne hpow hi hj hFreq hCtx hGate

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshRoutedPhysicalBandLookup_loadedRoute_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers leftTable rightTable ctx base : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hLeft : WalshTranslationTableLoaded μ leftTable shiftsL
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
    (hCtx : ctx+3 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table)
    (hValue : ∀ middle, |table Q.val normal freq middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val,
      powers,leftTable,rightTable,i.val,j.val,(walshWordIndex k freq).val,ctx] μ
      (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)
      (fun ret out =>
        ret = walshMaskBand (walshTranslatedBand table s t) keep Q.val normal freq shifted ∧ out = μ) := by
  intro s t keep
  have hWidthPos : 0 < selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    exact Nat.mul_pos (Finset.card_pos.mpr ⟨Q.val,Q.property⟩) (by positivity)
  have hCapNat : 2^M*2^M ≤ lim.space :=
    (Nat.le_mul_of_pos_right _ hWidthPos).trans (by omega)
  have hCap : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hCapNat).trans hSpace
  have hFreqNat : (walshWordIndex k freq).val ≤ lim.space := by
    have ht : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
    have hw : 4^k ≤ selectorPhysicalBandWidth good := by
      unfold selectorPhysicalBandWidth
      have ht' := Nat.mul_le_mul_right (4^k)
        (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨Q.val,Q.property⟩))
      simpa only [Nat.one_mul] using ht'
    have hroom : selectorPhysicalBandWidth good ≤ lim.space :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2^M*2^M : ℕ))).trans (by omega)
    exact (walshWordIndex k freq).isLt.le.trans (ht.trans (hw.trans hroom))
  refine walshRoutedShiftedLookup_loadedRoute_meets shiftsL shiftsR i j acceptL acceptR shifted
    he hx hg hDepth hPowers hPowersRegion hLeftRegion hRightRegion hSpace (by omega)
    hCap hLenL hLenR ((Int.ofNat_le.mpr hFreqNat).trans hSpace) (by omega) hLeft hRight ?_ ?_
  · intro hmiss
    change keep shifted = false at hmiss
    simp [walshMaskBand,hmiss]
  · intro hhit orig
    have hh : keep shifted = true := hhit
    have hLookup := walshPhysicalBandLookup_meets (d := d+2) good table Q normal freq orig hSink
      hCtx hTwo hSpace hRegion hBase hWidth hSlice hLoaded (hValue orig)
    refine hLookup.mono le_rfl ?_
    intro ret out hout
    simpa [walshMaskBand,walshTranslatedBand,hh,orig,s,t] using hout

/-- Materialize the accepted ordinal for the unused axis with the
existing linear fill routine. -/
theorem walshSourceGateConstantRoute_meets
    {lim : Limits} {P : Program} {entry d M base ordinal : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some fillBody) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2^M ≤ lim.space) :
    Meets lim P entry d [base,(2^M : ℕ),ordinal] μ (fillTime (2^M))
      (fun _ out => (∀ q : Fin M → Bool,
        out (base+(walshWordIndex M q).val) = (ordinal : ℤ)) ∧
        SameOutside μ out base (2^M)) := by
  refine (fill_meets (d := d) (x := (ordinal : ℤ)) he hSpace hFit).mono le_rfl ?_
  rintro _ out ⟨hSeg,hFrame⟩
  refine ⟨fun q => ?_,hFrame⟩
  have h := hSeg (walshWordIndex M q).val (by simpa using (walshWordIndex M q).isLt)
  simpa using h

/-- Build one constant ordinal row per shift. Every band and every
shift pair may reuse these rows. -/
def walshSourceGateConstantCatalogBody (pFill : ℕ) : Stmt :=
  .for 3 (v 2) (.call pFill [v 0 +' v 1 *' v 3,v 1,v 3] 4) ;;
  .set 0 (k 0)

def walshSourceGateConstantCatalogTime (M count : ℕ) : ℕ :=
  count*(fillTime (2^M)+55)+25

theorem walshSourceGateConstantCatalogTime_le (M count : ℕ) :
    walshSourceGateConstantCatalogTime M count ≤
      2^M*(walshFindTranslationTime count (80*M+75)+35)+25 := by
  have hPow : 1 ≤ (2 : ℕ)^M := Nat.one_le_pow _ _ (by decide)
  have hFill : fillTime (2^M)+55 ≤ 2^M*(80*M+130) := calc
    _ ≤ 2^M*74 := by unfold fillTime; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold walshSourceGateConstantCatalogTime walshFindTranslationTime
  calc
    _ ≤ count*(2^M*(80*M+130))+25 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hFill) _
    _ = 2^M*(count*(80*M+130))+25 := by ring
    _ ≤ _ := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        Nat.add_le_add_right (Nat.mul_le_mul_left (2^M) (Nat.le_add_right (count*(80*M+130)) 65)) 25

theorem walshSourceGateConstantCatalog_meets
    {lim : Limits} {P : Program} {entry pFill d M dst count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshSourceGateConstantCatalogBody pFill))
    (hf : P[pFill]? = some fillBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word) (hDst : dst+2^M*count ≤ lim.space) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),count] μ
      (walshSourceGateConstantCatalogTime M count) (fun ret out =>
        ret = 0 ∧
        (∀ b < count, ∀ q : Fin M → Bool, out (dst+2^M*b+(walshWordIndex M q).val) = (b : ℤ)) ∧
        SameOutside μ out dst (2^M*count)) := by
  let inv (b : ℕ) (mem : ℕ → ℤ) :=
    (∀ c < b, ∀ q : Fin M → Bool, mem (dst+2^M*c+(walshWordIndex M q).val) = (c : ℤ)) ∧
      SameOutside μ mem dst (2^M*count)
  apply Meets.of_body he
  unfold walshSourceGateConstantCatalogBody walshSourceGateConstantCatalogTime
  refine Ends.next (count*(fillTime (2^M)+55)+15)
    (Ends.forScratch [4] inv count (fillTime (2^M)+45)
      ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro b loc mem hb hInv
    have hEnd := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hEnd
    have hFit : dst+2^M*b+2^M ≤ lim.space := by omega
    have hDest : ((dst+2^M*b : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr ((Nat.le_add_right (dst+2^M*b) (2^M)).trans hFit)).trans hSpace
    have hOff : ((2^M*b : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (Nat.le_add_left (2^M*b) dst)).trans hDest
    have hNonneg : (0 : ℤ) ≤ ((2^M*b : ℕ) : ℤ) := Int.ofNat_zero_le _
    push_cast at hDest hOff hNonneg hWidth
    have hRun := walshSourceGateConstantRoute_meets (μ := mem) (M := M) (ordinal := b)
      (d := d+1) hf hSpace hFit
    light_call hRun using Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨hWords,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro c hc q
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hc
      · have hIndex := (walshWordIndex M q).isLt
        have hEarlier := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hEarlier
        exact (hKeep _ (Or.inl (by omega))).trans (hInv.1 c hlt q)
      · exact hWords q
    · intro z hz
      exact (hKeep z (by unfold Outside at hz ⊢; omega)).trans (hInv.2 z hz)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Classical in
/-- The native pair gate implements a source-local gate by using a
constant route table on the other axis. -/
theorem walshRoutedPhysicalBandLookup_sourceGated_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers leftTable rightTable ctx base : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Q : ↥good) (normal freq : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hLeftRegion : leftTable+2^M ≤ lim.space) (hRightRegion : rightTable+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else
        (walshTranslationOrdinal shiftsL
          (fun q s => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then
        (walshTranslationOrdinal shiftsR
          (fun q s => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) s) q : ℤ)
      else (j.val : ℤ))
    (hCtx : ctx+3 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ middle, |walshTransformBand table Q.val normal freq middle| ≤ lim.word) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val,
      powers,leftTable,rightTable,i.val,j.val,(walshWordIndex k freq).val,ctx] μ
      (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)
      (fun ret out =>
        ret = walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap Q.val normal freq shifted ∧ out = μ) := by
  classical
  have hConstant (shifts : List (Fin M → ZMod 2)) (idx : Fin shifts.length) (h : shifts.Nodup)
      (q : Fin M → Bool) :
      walshTranslationOrdinal shifts (fun _ t => decide (t = shifts.get idx)) q = idx.val := by
    apply (walshTranslationOrdinal_eq_iff shifts _ q idx).mpr
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨idx.isLt, by simp, ?_⟩
    intro n hn
    simp only [decide_eq_true_eq]
    intro he
    have heq := (List.nodup_iff_injective_get.mp h)
      (show shifts.get ⟨n,hn.trans idx.isLt⟩ = shifts.get idx from he)
    exact (Nat.ne_of_lt hn) (congrArg Fin.val heq)
  let accept (q : Fin M → Bool) (s : Fin M → ZMod 2) :=
    walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) s
  let acceptL := if right then (fun _ t => decide (t = shiftsL.get i)) else accept
  let acceptR := if right then accept else (fun _ t => decide (t = shiftsR.get j))
  have hL : WalshTranslationTableLoaded μ leftTable shiftsL acceptL := by
    intro q
    rw [hLeft]
    by_cases hr : right = true
    · simp only [acceptL, hr, ite_true]
      exact_mod_cast (hConstant shiftsL i (hUnusedL hr) q).symm
    · have hf := Bool.eq_false_of_not_eq_true hr
      simp [acceptL,hf,accept]
  have hR : WalshTranslationTableLoaded μ rightTable shiftsR acceptR := by
    intro q
    rw [hRight]
    by_cases hr : right = true
    · simp [acceptR,hr,accept]
    · have hf := Bool.eq_false_of_not_eq_true hr
      simp only [acceptR, hf, Bool.false_eq_true, ite_false]
      exact_mod_cast (hConstant shiftsR j (hUnusedR hf) q).symm
  have hKeep : walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR shifted =
      (if right then
        decide (routeTranslation shiftsR accept ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)
      else
        decide (routeTranslation shiftsL accept ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val)) := by
    rw [walshKeepLoadedTranslation_ordinals]
    by_cases hr : right = true
    · simp only [acceptL,acceptR,hr,ite_true]
      rw [hConstant shiftsL i (hUnusedL hr)]
      simp only [true_and,walshTranslationOrdinal_eq_iff]
    · have hf := Bool.eq_false_of_not_eq_true hr
      simp only [acceptL,acceptR,hf,Bool.false_eq_true,ite_false]
      rw [hConstant shiftsR j (hUnusedR hf)]
      simp only [and_true,walshTranslationOrdinal_eq_iff]
  exact (walshRoutedPhysicalBandLookup_loadedRoute_meets good (walshTransformBand table)
    Q normal freq shiftsL shiftsR i j acceptL acceptR shifted he hx hg hSink hDepth hPowers
    hPowersRegion hLeftRegion hRightRegion hSpace hTwo hLenL hLenR hL hR
    hCtx hRegion hBase hWidth hSlice hLoaded hValue).mono le_rfl (by
      intro ret out h
      simpa only [walshMaskBand, hKeep, walshRegionalSourceGatedBand, walshMaskBandByBlock, accept] using h)

open Classical in
/-- Select the authenticated ordinal row for the decoded source mask.
Only that row and the shared inactive-axis row enter the lookup. -/
theorem walshRoutedPhysicalBandLookup_sourceCatalog_meets
    {lim : Limits} {P : Program} {d entry pXor pGate pSink M k powers catalog constant ctx base : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (order : ↥good ≃ Fin good.card) (Q : ↥good) (normal freq : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifted : FoldMiddle M)
    (he : P[entry]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hSink : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ r < M, μ (powers+r) = ((2^r : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space)
    (hCatalog : catalog+2^M*good.card ≤ lim.space) (hConstant : constant+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hLenL : (shiftsL.length : ℤ) ≤ lim.word) (hLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hOrdinals : ∀ b : Fin good.card,
      let block := (order.symm b).val
      if right then WalshTranslationTableLoaded μ (catalog+2^M*b.val) shiftsR
        (fun q s => walshRegionalTranslationGood Γ block regions sites cap (walshVectorEquiv M q) s)
      else WalshTranslationTableLoaded μ (catalog+2^M*b.val) shiftsL
        (fun q s => walshRegionalTranslationGood Γ block regions sites cap (walshVectorEquiv M q) s))
    (hConstantWords : ∀ q : Fin M → Bool,
      μ (constant+(walshWordIndex M q).val) = if right then (i.val : ℤ) else (j.val : ℤ))
    (hCtx : ctx+3 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ ctx = (base : ℤ))
    (hWidth : μ (ctx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hSlice : μ (ctx+2) = ((selectorPhysicalGoodRank good Q).val*4^k+
      (walshWordIndex k normal).val*2^k : ℕ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ middle, |walshTransformBand table Q.val normal freq middle| ≤ lim.word) :
    let selected := catalog+2^M*(order Q).val
    let leftTable := if right then constant else selected
    let rightTable := if right then selected else constant
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d [(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,M,((2^M : ℕ) : ℤ),
      (walshWordIndex M (fun r => walshBitEquiv.symm (s r))).val,
      (walshWordIndex M (fun r => walshBitEquiv.symm (t r))).val,
      powers,leftTable,rightTable,i.val,j.val,(walshWordIndex k freq).val,ctx] μ
      (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)
      (fun ret out =>
        ret = walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap Q.val normal freq shifted ∧ out = μ) := by
  intro selected leftTable rightTable s t
  have hRow : selected+2^M ≤ lim.space := by
    have h := Nat.mul_le_mul_left (2^M : ℕ) (Nat.succ_le_of_lt (order Q).isLt)
    rw [Nat.mul_succ] at h
    dsimp only [selected]
    omega
  have hLoadedRow := hOrdinals (order Q)
  simp only [Equiv.symm_apply_apply] at hLoadedRow
  refine walshRoutedPhysicalBandLookup_sourceGated_meets right good table Q normal freq
    shiftsL shiftsR i j Γ regions sites cap shifted he hx hg hSink hDepth hPowers hPowersRegion
    ?_ ?_ hSpace hTwo hLenL hLenR hUnusedL hUnusedR ?_ ?_
    hCtx hRegion hBase hWidth hSlice hLoaded hValue
  · cases right
    · exact hRow
    · exact hConstant
  · cases right
    · exact hConstant
    · exact hRow
  · intro q
    cases right
    · exact (show WalshTranslationTableLoaded μ selected shiftsL _ from hLoadedRow) q
    · exact hConstantWords q
  · intro q
    cases right
    · exact hConstantWords q
    · exact (show WalshTranslationTableLoaded μ selected shiftsR _ from hLoadedRow) q

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshRawPhysicalBandLookup_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧ out = μ) := by
  intro s t sr tr fields Q bit hFields hSlice
  let h := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
  let shifted := if right then h.swap else h
  let f := walshRawAddress Ξ opposite 1
  have hLocal := walshRoutedPhysicalBandLookup_loadedRoute_meets (d := d+2) good table Q bit f
    shiftsL shiftsR i j acceptL acceptR shifted hRoute hx hg hSink (by omega) hPowers hPowersRegion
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
      (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧ out = μ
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
        (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧ out = μ
    let band := walshMaskBand (walshTranslatedBand table s t)
      (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)
    have hExact := walshGlobalRead_of_good right good Γ Ξ band normal opposite hc hgood
    change walshGlobalRead right good Γ Ξ band normal opposite = band Q.val bit f shifted at hExact
    exact ⟨hout.1.trans hExact.symm,hout.2⟩
  have hFinal := walshBandLocatorPairRanks_meets (fuel := routeCost+70) (Q := post)
    right Γ Ξ normal opposite he hRank hRow (by omega)
    hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hCtxFit hInnerPow hOuterPow hNext
  refine hFinal.mono_time ?_
  unfold walshRawPhysicalRouteFuel routeCost
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Read a raw source-gated operand using the active source row and the
constant row for the other axis. -/
theorem walshRawPhysicalBandLookup_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hBase : μ lookupCtx = (base : ℤ))
    (hWidth : μ (lookupCtx+1) = (selectorPhysicalBandWidth good : ℤ))
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word) :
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
        (walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap) normal opposite ∧ out = μ) := by
  intro s t sr tr fields Q bit hFields hSlice
  let h := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
  let shifted := if right then h.swap else h
  let f := walshRawAddress Ξ opposite 1
  have hLocal := walshRoutedPhysicalBandLookup_sourceGated_meets (d := d+2) right good table Q bit f
    shiftsL shiftsR i j Γ regions sites cap shifted hRoute hx hg hSink (by omega) hPowers hPowersRegion
    hLeftRegion hRightRegion hSpace (by omega) hLenL hLenR hUnusedL hUnusedR hLeft hRight hLookup hRegion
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
  let band := walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap
  let post : ℤ → (ℕ → ℤ) → Prop := fun ret out =>
    ret = walshGlobalRead right good Γ Ξ band normal opposite ∧ out = μ
  let routeCost := 2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45
  have hNext : Meets lim P pContext (d+1)
      [routeCtx,(walshWordIndex M shifted.1).val,(walshWordIndex M shifted.2).val,
        (walshWordIndex k f).val] μ (routeCost+70) post := by
    refine walshPhysicalRouteContext_meets hContext (by omega) hRouteRegion hSpace hRouteFit ?_
    simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9]
    refine hLocal.mono le_rfl ?_
    intro ret out hout
    have hExact := walshGlobalRead_of_good right good Γ Ξ band normal opposite hc hgood
    change walshGlobalRead right good Γ Ξ band normal opposite = band Q.val bit f shifted at hExact
    exact ⟨hout.1.trans hExact.symm,hout.2⟩
  have hFinal := walshBandLocatorPairRanks_meets (fuel := routeCost+70) (Q := post)
    right Γ Ξ normal opposite he hRank hRow (by omega)
    hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hCtxFit hInnerPow hOuterPow hNext
  refine hFinal.mono_time ?_
  unfold walshRawPhysicalRouteFuel routeCost
  omega

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshPreparedPhysicalLookup_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧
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
      acceptL := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      acceptR := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hRouteEq (i : ℕ) (hi : i < 10) : mid (routeCtx+i) = μ (routeCtx+i) :=
    hKeep _ (by unfold Apart at hRouteSep; unfold Outside; omega)
  have hLoaded' := walshPhysicalLookupPrepare_preserves_loaded hLoaded hKeep hTableSep
  have hRun := walshRawPhysicalBandLookup_loadedRoute_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j acceptL acceptR hc hgood hLookupCode hRank hRow hContext hRouteCode hx hg hSink
    (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    (fun r hr => (pref _ (by omega)).trans (hPowers r hr)) hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    (fun r hr => by rw [hRouteEq r hr]; exact hRouteFit r hr) hRegion
    (by rwa [← hBandBase] at hBase) hWidth hLoaded' hValue
    (fun r => (hRouteEq r.val r.isLt).trans (hFields r))
    (by rwa [hSlice] at hSlice')
  exact hRun.mono le_rfl (fun _ _ hh => ⟨hh.1,hh.2⟩)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Install the physical lookup context and read the source-gated operand,
framing the route tables and the original transformed band. -/
theorem walshPreparedPhysicalLookup_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRouteFit : ∀ offset < 10, |μ (routeCtx+offset)| ≤ lim.word)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
        (walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap) normal opposite ∧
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
  have hRouteEq (i : ℕ) (hi : i < 10) : mid (routeCtx+i) = μ (routeCtx+i) :=
    hKeep _ (by unfold Apart at hRouteSep; unfold Outside; omega)
  have hLoaded' := walshPhysicalLookupPrepare_preserves_loaded hLoaded hKeep hTableSep
  have hRun := walshRawPhysicalBandLookup_sourceGated_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j regions sites cap hc hgood hLookupCode hRank hRow hContext hRouteCode hx hg hSink
    (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    (fun r hr => (pref _ (by omega)).trans (hPowers r hr)) hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hUnusedL hUnusedR
    (fun q => (pref _ (by have := (walshWordIndex M q).isLt; omega)).trans (hLeft q))
    (fun q => (pref _ (by have := (walshWordIndex M q).isLt; omega)).trans (hRight q))
    hLookup hRouteRegion
    (fun r hr => by rw [hRouteEq r hr]; exact hRouteFit r hr) hRegion
    (by rwa [← hBandBase] at hBase) hWidth hLoaded' hValue
    (fun r => (hRouteEq r.val r.isLt).trans (hFields r))
    (by rwa [hSlice] at hSlice')
  exact hRun.mono le_rfl (fun _ _ hh => ⟨hh.1,hh.2⟩)

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshPhysicalLookupRelay_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧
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
      acceptL := by
    intro word
    have h := (hpref _ hl).2
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      acceptR := by
    intro word
    have h := (hpref _ hr).2
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hLoaded' : WalshPhysicalBandTableLoaded mid base good table :=
    walshPhysicalLookupRelay_preservesTable hLoaded (fun z h _ => hKeep z h) hTableRouteSep hTableSep
  have hBand' : mid route = (band : ℤ) :=
    (by simpa using hRouteData 0 (by decide) : mid route = μ route).trans hBand
  exact walshPreparedPhysicalLookup_loadedRoute_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j acceptL acceptR hc hgood hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour
    hInnerPow hOuterPow (fun r h => (pref _ (by have := (hpref _ hp).2; omega)).trans (hPowers r h))
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    hFits hRegion hLoaded' hValue hRoute hBand' hBandBase hArgBounds hLookupArgs hGroup hBlocks
    ⟨(hpref _ hn).1,(hpref _ ho).1,(hpref _ hg').1,(hpref _ hx').1,
      (hpref _ hp).1,(hpref _ hl).1,(hpref _ hr).1⟩
    hRouteSep hTableSep hFields mask normalRank ((hRouteData 1 (by decide)).trans hMask)
    ((hRouteData 2 (by decide)).trans hNormalRank) hSlice hRanks hSliceFit

set_option maxHeartbeats 1000000 in
open Classical in
/-- Forward a selected source row through the existing route descriptor
while preserving the oracle input prefix. -/
theorem walshPhysicalLookupRelay_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      plane width shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
        (walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap) normal opposite ∧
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
  have hLoaded' : WalshPhysicalBandTableLoaded mid base good (walshTransformBand table) :=
    walshPhysicalLookupRelay_preservesTable hLoaded (fun z h _ => hKeep z h) hTableRouteSep hTableSep
  have hBand' : mid route = (band : ℤ) :=
    (by simpa using hRouteData 0 (by decide) : mid route = μ route).trans hBand
  exact walshPreparedPhysicalLookup_sourceGated_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j regions sites cap hc hgood hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN' hO' hΓ' hΞ' hNormal hOpp hGamma hXi hSpace hFour
    hInnerPow hOuterPow (fun r h => (pref _ (by have := (hpref _ hp).2; omega)).trans (hPowers r h))
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hUnusedL hUnusedR
    (fun q => (pref _ (by have := (hpref _ hl).2; have := (walshWordIndex M q).isLt; omega)).trans (hLeft q))
    (fun q => (pref _ (by have := (hpref _ hr).2; have := (walshWordIndex M q).isLt; omega)).trans (hRight q))
    hLookup hRouteRegion
    hFits hRegion hLoaded' hValue hRoute hBand' hBandBase hArgBounds hLookupArgs hGroup hBlocks
    ⟨(hpref _ hn).1,(hpref _ ho).1,(hpref _ hg').1,(hpref _ hx').1,
      (hpref _ hp).1,(hpref _ hl).1,(hpref _ hr).1⟩
    hRouteSep hTableSep hFields mask normalRank ((hRouteData 1 (by decide)).trans hMask)
    ((hRouteData 2 (by decide)).trans hNormalRank) hSlice hRanks hSliceFit

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshPhysicalLookupRelay_acceptedLoadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧
        Kept μ out fr) := by
  intro suffix hMask hNormalRank s t
  have hWidth := hArgBounds (selectorPhysicalBandWidth good) (by simp)
  have hSlice := walshPhysicalNativeSlice_lt good suffix.1 suffix.2.1
  have hMaskBound : (selectorPhysicalGoodRank good suffix.1).val ≤
      (selectorPhysicalGoodRank good suffix.1).val*4^k := Nat.le_mul_of_pos_right _ (by positivity)
  have hRankBound : (walshWordIndex k suffix.2.1).val ≤
      (walshWordIndex k suffix.2.1).val*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  have hRanks : ∀ a ∈ ([(selectorPhysicalGoodRank good suffix.1).val,
      (walshWordIndex k suffix.2.1).val] : List ℕ), (a : ℤ) ≤ lim.word := by
    intro a ha
    have ha' : a ≤ selectorPhysicalBandWidth good := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> omega
    exact (Nat.cast_le.mpr ha').trans hWidth
  refine walshPhysicalLookupRelay_loadedRoute_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j acceptL acceptR hc hgood he hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink hDepth hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace
    hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft
    hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute hBand hBandBase hArgBounds
    hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr
    hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    (selectorPhysicalGoodRank good suffix.1).val (walshWordIndex k suffix.2.1).val
    hMask hNormalRank rfl hRanks ((Nat.cast_le.mpr hSlice.le).trans hWidth)

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshRankedPhysicalLookup_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧
        Kept μ out fr) := by
  intro suffix rank hRankBound hRankBits s t
  refine walshRankedPhysicalLookup_meets good normal hc hgood frequency _ rfl rfl he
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
      acceptL := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hLeft word
  have hRight' : WalshTranslationTableLoaded mid rightTable shiftsR
      acceptR := by
    intro word
    rw [pref _ (by have := (walshWordIndex M word).isLt; omega)]
    exact hRight word
  have hTable' : WalshPhysicalBandTableLoaded mid base good table := by
    intro Q n f middle
    have hM := (walshMiddleLayout M middle).isLt
    have hS := (selectorPhysicalSortedSuffixRank good (Q,n,f)).isLt
    have hMul := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hM)
    rw [Nat.succ_mul] at hMul
    have hCell : walshPhysicalBandCell base good Q n f middle < route := by
      unfold walshPhysicalBandCell
      omega
    exact (pref _ hCell).trans (hLoaded Q n f middle)
  refine (walshPhysicalLookupRelay_acceptedLoadedRoute_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j acceptL acceptR hc hgood frequency hRelay hDescriptor hWrite hPrepared hPrepare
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

set_option maxHeartbeats 1000000 in
open Classical in
/-- The decoded source-mask rank selects the active catalog row before
the physical relay reads the transformed band. -/
theorem walshRankedPhysicalLookup_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pSource pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool)
    (he : P[entry]? = some (walshRankedPhysicalLookupBody pDecode pSource))
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
    (hLeftSelect : leftTable = if right then leftBase else leftBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M)
    (hRightSelect : rightTable = if right then rightBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M else rightBase)
    (hLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (hRightSize : rightBase+good.card*2^M ≤ lim.space) :
    let suffix := walshAcceptedNormalSuffix good normal hc hgood frequency
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
    rank ≤ V → rank < 2^bits →
    let s := shiftsL.get i
    let t := shiftsR.get j
    Meets lim P entry d (([route,arena,side,blocks,block,bands,stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,lookupCtx,
      selectorPhysicalBandWidth good,gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx] : List ℤ) ++
      ([shiftTableL,shiftTableR,powers,leftBase,rightBase,i.val,j.val] : List ℤ) ++
      ([rank,selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),routeFr,decodePowers,bits] : List ℤ)) μ
      (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshSourceRouteRelayTime
          (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))+45)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap) normal opposite ∧
        Kept μ out fr) := by
  intro suffix rank hRankBound hRankBits s t
  let order := selectorPhysicalGoodRank good
  have hMaskBound := (order suffix.1).isLt
  have hOffset := Nat.mul_le_mul_right (2^M : ℕ) hMaskBound.le
  refine walshRankedPhysicalLookup_sourceRoute_meets right good order normal hc hgood frequency
    _ rfl rfl he hDecode hDiv hMod hQuot hSource (by omega) hSpace (by omega) (by omega)
    (hLookupArgs _ (by simp)) rfl rfl rfl rfl hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow
    hDecodeRegion hDecodeFr hDecodeSep ?_ ?_ ?_ ?_ hRankBound hRankBits ?_
  · change ((order suffix.1).val : ℤ) ≤ lim.word
    have hCard := Nat.le_mul_of_pos_right good.card (by positivity : 0 < (2^M : ℕ))
    omega
  · change (((order suffix.1).val*2^M : ℕ) : ℤ) ≤ lim.word
    omega
  · change ((leftBase+(order suffix.1).val*2^M : ℕ) : ℤ) ≤ lim.word
    omega
  · change ((rightBase+(order suffix.1).val*2^M : ℕ) : ℤ) ≤ lim.word
    omega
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
  have hTable' : WalshPhysicalBandTableLoaded mid base good (walshTransformBand table) := by
    intro Q n f middle
    have hM := (walshMiddleLayout M middle).isLt
    have hS := (selectorPhysicalSortedSuffixRank good (Q,n,f)).isLt
    have hMul := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hM)
    rw [Nat.succ_mul] at hMul
    have hCell : walshPhysicalBandCell base good Q n f middle < route := by
      unfold walshPhysicalBandCell
      omega
    exact (pref _ hCell).trans (hLoaded Q n f middle)
  have hLeftArg : leftTable = if right then leftBase else leftBase+(order suffix.1).val*2^M :=
    hLeftSelect
  have hRightArg : rightTable = if right then rightBase+(order suffix.1).val*2^M else rightBase :=
    hRightSelect
  have hRanks : ∀ a ∈ ([(order suffix.1).val,(walshWordIndex k suffix.2.1).val] : List ℕ),
      (a : ℤ) ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · have hCard := Nat.le_mul_of_pos_right good.card (by positivity : 0 < (2^M : ℕ))
      omega
    · exact (Nat.cast_le.mpr (walshWordIndex k suffix.2.1).isLt.le).trans (hArgBounds _ (by simp))
  have hSliceFit : (((order suffix.1).val*4^k+(walshWordIndex k suffix.2.1).val*2^k : ℕ) : ℤ) ≤ lim.word := by
    have hSlice := walshPhysicalNativeSlice_lt good suffix.1 suffix.2.1
    exact (Nat.cast_le.mpr hSlice.le).trans (hArgBounds _ (by simp))
  have hCall := walshPhysicalLookupRelay_sourceGated_meets right good table Γ Ξ normal opposite
    shiftsL shiftsR i j regions sites cap hc hgood hRelay hDescriptor hWrite hPrepared hPrepare
    hLookupCode hRank hRow hContext hRouteCode hx hg hSink (by omega) hN' hO' hΓ' hΞ' hNormal hOpp
    hGamma hXi hSpace hFour hInnerPow hOuterPow (fun r h => (pref _ (by omega)).trans (hPowers r h))
    hPowersRegion hLeftRegion hRightRegion hLenL hLenR hUnusedL hUnusedR
    (fun q => (pref _ (by have := (walshWordIndex M q).isLt; omega)).trans (hLeft q))
    (fun q => (pref _ (by have := (walshWordIndex M q).isLt; omega)).trans (hRight q))
    hLookup hRouteRegion hRegion
    hTable' hValue hRoute hBand hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    (fun a => (pref _ (by have := a.isLt; omega)).trans (hShiftL a))
    (fun b => (pref _ (by have := b.isLt; omega)).trans (hShiftR b))
    hRouteSep hTableSep (order suffix.1).val (walshWordIndex k suffix.2.1).val
    hMask hNormalRank rfl hRanks hSliceFit
  rw [hLeftArg,hRightArg] at hCall
  exact hCall.mono le_rfl (fun _ _ h =>
    ⟨h.1,fun z hz => (h.2 z hz).trans (pref z (hz.trans_le hSavedFr))⟩)

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshLocatorPhysicalLookup_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
          (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)) normal opposite ∧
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
  have hReadCall := walshRankedPhysicalLookup_loadedRoute_meets (d := d+1)
    right good table Γ Ξ normal opposite shiftsL shiftsR i j acceptL acceptR hc hgood frequency
    hRead hRelay hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma
    hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hLeft hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute
    hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep
    hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow hDecodeRegion
    hDecodeSep hBeforeRoute hRankBound hRankBits
  exact walshLocatorPhysicalLookup_meets _ _ rfl rfl rfl rfl he (by omega) hPackCall hReadCall

set_option maxHeartbeats 1000000 in
open Classical in
/-- Compute the accepted packed rank and pass the resulting source
ordinal through the catalog-selecting physical reader. -/
theorem walshLocatorPhysicalLookup_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pSource pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (he : P[entry]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pSource))
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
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
    (hDepth : d+8 < lim.depth)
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
    (hLeftSelect : leftTable = if right then leftBase else leftBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M)
    (hRightSelect : rightTable = if right then rightBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M else rightBase)
    (hLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (hRightSize : rightBase+good.card*2^M ≤ lim.space)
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
      shiftTableL shiftTableR powers leftBase rightBase i.val j.val routeFr decodePowers bits right) μ
      ((45*(M+k)+70*maskLevels+130+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
        (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
        walshSourceRouteRelayTime
          (walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))+45)+55)
      (fun ret out => ret = walshGlobalRead right good Γ Ξ
        (walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap) normal opposite ∧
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
  have hReadCall := walshRankedPhysicalLookup_sourceGated_meets (d := d+1)
    right good table Γ Ξ normal opposite shiftsL shiftsR i j regions sites cap hc hgood frequency
    hRead hSource hRelay hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode
    hRank hRow hContext hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma
    hXi hSpace hFour hInnerPow hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion
    hLenL hLenR hUnusedL hUnusedR hLeft hRight hLookup hRouteRegion hRegion hLoaded hValue hRoute
    hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix hRouteDataSep hTableRouteSep
    hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL hShiftR hRouteSep hTableSep
    hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow hDecodeRegion
    hDecodeSep hBeforeRoute hLeftSelect hRightSelect hLeftSize hRightSize hRankBound hRankBits
  exact walshLocatorPhysicalLookup_meets _ _ rfl rfl rfl rfl he (by omega) hPackCall hReadCall

set_option maxHeartbeats 1000000 in
open Classical in
theorem walshConcreteLocatorWeightedOperand_loadedRoute_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pContextRead pOperandLookup pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
      (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    Seg μ ctx args →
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
  have hMaskCtxWord : μ (ctx+2) = (maskCtx : ℤ) := hLoad.get (i := 2) (by change 2 < 43; decide)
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
  have hReadRun := walshLocatorPhysicalLookup_loadedRoute_meets (d := d+2) right good table Γ Ξ normal
    opposite shiftsL shiftsR i j acceptL acceptR hc hgood hLookupEntry hPack hRead hMaskCode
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
  rw [walshLocatorPhysicalContextArgs_of_seg hLoad]
  refine hReadRun.mono ?_ (fun _ _ h => h)
  have hRouteCost := selectorBandRouteTime_le (width := selectorPhysicalBandWidth good)
    (labels := 2^k) (bits := bits) hrBits
  dsimp only [frequency] at hRouteCost
  dsimp only [rankTime,maskTime,baseReadTime]
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Execute the guarded, weighted source-gated scalar read. Rejected
masks return zero through the inherited operand guard. -/
theorem walshConcreteLocatorWeightedOperand_sourceGated_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pContextRead pOperandLookup pPack pRead pMask pNormal pFrequency pFreqRow pMaskKey pMaskFind pMaskSearch pMaskStep pSource pRelay pDecode pDivmod pMod pQuot pDescriptor pWrite pPrepared pPrepare pLookup pRank pRow pContext pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup))
    (hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead))
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pSource))
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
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
    (hDepth : d+10 < lim.depth)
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
    (hLeftSelect : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good), leftTable = if right then leftBase else leftBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M)
    (hRightSelect : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good), rightTable = if right then rightBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M else rightBase)
    (hLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (hRightSize : rightBase+good.card*2^M ≤ lim.space)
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
    let masked := walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftBase rightBase i.val j.val routeFr decodePowers bits right
    Seg μ ctx args →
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
      (walshConcreteLocatorWeightedTime M k maskLevels bits+80)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ masked run normal opposite ∧
        Kept μ out fr) := by
  intro frequency masked args hLoad hRanks hOutput
  let maskTime := 45*(M+k)+70*maskLevels+130
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshSourceRouteRelayTime (walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k)))+45
  have hTime : walshConcreteLocatorWeightedTime M k maskLevels bits+80 =
      2*walshRawCountTime (M+k)+(maskTime+25)+
        (rankTime+(216*bits+326+baseReadTime)+55+225)+150 := by
    unfold walshConcreteLocatorWeightedTime
    dsimp only [rankTime,maskTime,baseReadTime,walshSourceRouteRelayTime]
    omega
  rw [hTime]
  change Meets lim P entry d _ μ
    (2*walshRawCountTime (M+k)+(maskTime+25)+
      (rankTime+(216*bits+326+baseReadTime)+55+225)+150) _
  have hMaskCtxWord : μ (ctx+2) = (maskCtx : ℤ) := hLoad.get (i := 2) (by change 2 < 43; decide)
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
  have hReadRun := walshLocatorPhysicalLookup_sourceGated_meets (d := d+2) right good table Γ Ξ normal
    opposite shiftsL shiftsR i j regions sites cap hc hgood hLookupEntry hPack hRead hSource hMaskCode
    hMaskKey hMaskFind hMaskSearch hMaskStep hNormalCode hFrequencyCode hFrequencyRow hRelay
    hDecode hDiv hMod hQuot hDescriptor hWrite hPrepared hPrepare hLookupCode hRank hRow hContext
    hRouteCode hx hg hSink (by omega) hN hO hΓ hΞ hNormal hOpp hGamma hXi hSpace hFour hInnerPow
    hOuterPow hPowers hPowersRegion hLeftRegion hRightRegion hLenL hLenR hUnusedL hUnusedR (hLeft hc hgood) (hRight hc hgood) hLookup
    hRouteRegion hRegion hLoaded hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks
    hReadPrefix hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion
    hShiftL hShiftR hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW
    hMaxL hDecodePow hDecodeRegion hDecodeSep hBeforeRoute (hLeftSelect hc hgood) (hRightSelect hc hgood) hLeftSize hRightSize hMaskCtx hMaskCap hMask0 hMask1
    hMask2 hMask3 hMask4 hMaskMono hMaskLevels hMaskLevelFit hMaskFit hMaskKeys hMaskPay
    hMaskPowers hMaskPow hMaskKeysFit hMaskPayFit hMaskSound hMaskComplete hrV hrBits hrFit
  rw [walshLocatorPhysicalContextArgs_of_seg hLoad]
  refine hReadRun.mono ?_ (fun _ _ h => h)
  have hRouteCost := selectorBandRouteTime_le (width := selectorPhysicalBandWidth good)
    (labels := 2^k) (bits := bits) hrBits
  dsimp only [frequency] at hRouteCost
  dsimp only [rankTime,maskTime,baseReadTime]
  omega

set_option maxHeartbeats 1000000 in
open Classical in
private theorem selectorLowOperandMatrixAddr_lt {rows cols : ℕ}
    (i : Fin rows) (j : Fin cols) : i.val*cols+j.val < rows*cols := by
  have hh := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hh
  have hj := j.isLt
  omega

private theorem selectorLowOperandBandOffset_lt {M k : ℕ}
    {good : Finset (WalshBandBlock M k)} (Q : ↥good) (n f : Fin k → Bool)
    (middle : FoldMiddle M) :
    (walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
      (selectorPhysicalSortedSuffixRank good (Q,n,f)).val <
        (2^M*2^M)*selectorPhysicalBandWidth good := by
  have hm := (walshMiddleLayout M middle).isLt
  have hf := (selectorPhysicalSortedSuffixRank good (Q,n,f)).isLt
  have hh := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hm)
  rw [Nat.succ_mul] at hh
  change _ < selectorPhysicalBandWidth good at hf
  omega

theorem selectorLowConcreteOperand_loadedRoute_of_frame_meets
    {lim : Limits} {P : Program}
    {d entry M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ mem : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (C : SelectorLowConcreteOperandCode P entry)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ a : Fin (M+k), mem (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), mem (oppositePtr+a.val) = ((opposite a).val : ℤ))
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
      acceptL)
    (hRight : WalshTranslationTableLoaded μ rightTable shiftsR
      acceptR)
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
      (walshKeepLoadedTranslation shiftsL shiftsR i j acceptL acceptR)
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    Seg μ ctx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →
    (∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions gamma xi
      powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k →
      ∀ off < n, mem (p+off) = μ (p+off)) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] mem
      (walshConcreteLocatorWeightedTime M k maskLevels bits)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ masked run normal opposite ∧
        Kept mem out fr) := by
  intro frequency masked args hLoad hRanks hOutput hStable
  have hKeep (p n off : ℕ) (hRegion : (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k) (hOff : off < n) :
      mem (p+off) = μ (p+off) := hStable p n hRegion off hOff
  have hGamma' (a : Fin M) (b : Fin (M+k)) :
      mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have heq := hKeep gamma (M*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΓ a b
  have hXi' (a : Fin k) (b : Fin (M+k)) :
      mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have heq := hKeep xi (k*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΞ a b
  have hPowers' (r : ℕ) (hr : r < M) : mem (powers+r) = ((2^r : ℕ) : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hr).trans (hPowers r hr)
  have hLeft' : WalshTranslationTableLoaded mem leftTable shiftsL
      acceptL := fun w =>
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hLeft w)
  have hRight' : WalshTranslationTableLoaded mem rightTable shiftsR
      acceptR := fun w =>
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) (walshWordIndex M w).isLt).trans
      (hRight w)
  have hLoaded' : WalshPhysicalBandTableLoaded mem base good table := by
    intro Q n f middle
    rw [← hLoaded Q n f middle]
    unfold walshPhysicalBandCell
    rw [Nat.add_assoc]
    exact hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions])
      (selectorLowOperandBandOffset_lt Q n f middle)
  have hShiftL' (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) a.isLt).trans (hShiftL a)
  have hShiftR' (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) b.isLt).trans (hShiftR b)
  have hDecodePow' : Seg mem decodePowers (powList 2 bits) := by
    intro off hoff
    have hh : off < bits := by simpa only [length_powList] using hoff
    exact (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hh).trans
      (hDecodePow off hoff)
  have hMaskCtx' (a : ℕ) (ha : a < 5) : mem (maskCtx+a) = μ (maskCtx+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hKeys' (a : ℕ) (ha : a < maskCount) : mem (maskKeys+a) = μ (maskKeys+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hPayload' (a : ℕ) (ha : a < maskCount) : mem (maskPayload+a) = μ (maskPayload+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hWordPow' (a : ℕ) (ha : a ≤ M+k) : mem (weightPowers+a) = (2 : ℤ)^a :=
    (hKeep weightPowers (M+k+1) a (by simp [selectorLowConcreteOperandReadRegions])
      (by omega)).trans (hWeightPow a ha)
  have hLoad' : Seg mem ctx args := by
    intro a ha
    have ha' : a < 43 := ha
    exact (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha').trans (hLoad a ha)
  refine walshConcreteLocatorWeightedOperand_loadedRoute_meets (μ := mem) right run good table Γ Ξ normal opposite
    shiftsL shiftsR i j acceptL acceptR C.he C.hCount C.hGuard C.hContextRead C.hLookupEntry C.hPack
    C.hRead C.hMaskCode C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep C.hNormalCode
    C.hFrequencyCode C.hFrequencyRow C.hRelay C.hDecode C.hDiv C.hMod C.hQuot C.hDescriptor
    C.hWrite C.hPrepared C.hPrepare C.hLookupCode C.hRank C.hRow C.hContext C.hRouteCode C.hx C.hg
    C.hSink hDepth hN hO hGamma' hXi' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    hPowers' hPowersRegion hLeftRegion hRightRegion hLenL hLenR hLeft' hRight' hLookup hRouteRegion
    hRegion hLoaded' hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL' hShiftR'
    hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow'
    hDecodeRegion hDecodeSep hBeforeRoute hMaskCtx hMaskCap
    ((by simpa only [Nat.add_zero] using hMaskCtx' 0 (by decide) : mem maskCtx = μ maskCtx).trans hMask0)
    ((hMaskCtx' 1 (by decide)).trans hMask1) ((hMaskCtx' 2 (by decide)).trans hMask2)
    ((hMaskCtx' 3 (by decide)).trans hMask3) ((hMaskCtx' 4 (by decide)).trans hMask4)
    (fun a b hab hb => by rw [hKeys' a (by omega),hKeys' b hb]; exact hMaskMono a b hab hb)
    hMaskLevels hMaskLevelFit hMaskFit hMaskKeys hMaskPay hMaskPowers
    (fun a ha => (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha).trans (hMaskPow a ha))
    (fun a ha => by rw [hKeys' a ha]; exact hMaskKeysFit a ha)
    (fun a ha => by rw [hPayload' a ha]; exact hMaskPayFit a ha)
    ?_ ?_ hContextFit hLarge hWordPow' hWeightRegion hFr hRun hWeight hLoad' hRanks hOutput
  · intro a ha
    rw [hKeys' a ha,hPayload' a ha]
    exact hMaskSound a ha
  · intro Q
    obtain ⟨a,ha,heq⟩ := hMaskComplete Q
    exact ⟨a,ha,(hKeys' a ha).trans heq⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- The source-gated weighted operand can run after per-cell scratch
writes that preserve its selected catalog rows and read-only regions. -/
theorem selectorLowConcreteOperand_sourceGated_of_frame_meets
    {lim : Limits} {P : Program}
    {d entry M k gamma xi normalPtr oppositePtr
      routeCtx powers leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands band stride
      shiftTableL shiftTableR fr routeFr decodePowers bits V maskCtx maskLevels maskCount maskKeys maskPowers maskPayload ctx weightPowers : ℕ} {μ mem : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    {Region : Type*} (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (C : SelectorLowConcreteOperandCode P entry true)
    (hDepth : d+10 < lim.depth)
    (hN : ∀ a : Fin (M+k), mem (normalPtr+a.val) = ((normal a).val : ℤ))
    (hO : ∀ a : Fin (M+k), mem (oppositePtr+a.val) = ((opposite a).val : ℤ))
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
    (hUnusedL : right = true → shiftsL.Nodup)
    (hUnusedR : right = false → shiftsR.Nodup)
    (hLeft : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q, μ (leftTable+(walshWordIndex M q).val) =
      if right then (i.val : ℤ) else (walshTranslationOrdinal shiftsL
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ))
    (hRight : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q, μ (rightTable+(walshWordIndex M q).val) =
      if right then (walshTranslationOrdinal shiftsR
        (fun q s => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
          regions sites cap (walshVectorEquiv M q) s) q : ℤ) else (j.val : ℤ))
    (hLookup : lookupCtx+3 ≤ lim.space)
    (hRouteRegion : routeCtx+10 ≤ lim.space)
    (hRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good (walshTransformBand table))
    (hValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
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
    (hLeftSelect : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good), leftTable = if right then leftBase else leftBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M)
    (hRightSelect : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hgood : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good), rightTable = if right then rightBase+
      (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hgood⟩).val*2^M else rightBase)
    (hLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (hRightSize : rightBase+good.card*2^M ≤ lim.space)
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
    let masked := walshRegionalSourceGatedBand right table Γ shiftsL shiftsR i j regions sites cap
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers leftBase rightBase i.val j.val routeFr decodePowers bits right
    Seg μ ctx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := band*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →
    (∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions gamma xi
      powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k →
      ∀ off < n, mem (p+off) = μ (p+off)) →
    Meets lim P entry d [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,
      weightPowers,ctx] mem
      (walshConcreteLocatorWeightedTime M k maskLevels bits+80)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ masked run normal opposite ∧
        Kept mem out fr) := by
  intro frequency masked args hLoad hRanks hOutput hStable
  have hKeep (p n off : ℕ) (hRegion : (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi powers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL shiftTableR
      shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels ctx weightPowers M k) (hOff : off < n) :
      mem (p+off) = μ (p+off) := hStable p n hRegion off hOff
  have hGamma' (a : Fin M) (b : Fin (M+k)) :
      mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
    have heq := hKeep gamma (M*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΓ a b
  have hXi' (a : Fin k) (b : Fin (M+k)) :
      mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
    have heq := hKeep xi (k*(M+k)) (a.val*(M+k)+b.val)
      (by simp [selectorLowConcreteOperandReadRegions]) (selectorLowOperandMatrixAddr_lt a b)
    rw [Nat.add_assoc,heq]
    simpa only [Nat.add_assoc] using hΞ a b
  have hPowers' (r : ℕ) (hr : r < M) : mem (powers+r) = ((2^r : ℕ) : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hr).trans (hPowers r hr)
  have hLoaded' : WalshPhysicalBandTableLoaded mem base good (walshTransformBand table) := by
    intro Q n f middle
    rw [← hLoaded Q n f middle]
    unfold walshPhysicalBandCell
    rw [Nat.add_assoc]
    exact hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions])
      (selectorLowOperandBandOffset_lt Q n f middle)
  have hShiftL' (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) a.isLt).trans (hShiftL a)
  have hShiftR' (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
    (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) b.isLt).trans (hShiftR b)
  have hDecodePow' : Seg mem decodePowers (powList 2 bits) := by
    intro off hoff
    have hh : off < bits := by simpa only [length_powList] using hoff
    exact (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) hh).trans
      (hDecodePow off hoff)
  have hMaskCtx' (a : ℕ) (ha : a < 5) : mem (maskCtx+a) = μ (maskCtx+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hKeys' (a : ℕ) (ha : a < maskCount) : mem (maskKeys+a) = μ (maskKeys+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hPayload' (a : ℕ) (ha : a < maskCount) : mem (maskPayload+a) = μ (maskPayload+a) :=
    hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha
  have hWordPow' (a : ℕ) (ha : a ≤ M+k) : mem (weightPowers+a) = (2 : ℤ)^a :=
    (hKeep weightPowers (M+k+1) a (by simp [selectorLowConcreteOperandReadRegions])
      (by omega)).trans (hWeightPow a ha)
  have hLoad' : Seg mem ctx args := by
    intro a ha
    have ha' : a < 43 := ha
    exact (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha').trans (hLoad a ha)
  refine walshConcreteLocatorWeightedOperand_sourceGated_meets (μ := mem) right run good table Γ Ξ normal opposite
    shiftsL shiftsR i j regions sites cap C.he C.hCount C.hGuard C.hContextRead C.hLookupEntry C.hPack
    C.hRead.1 C.hRead.2 C.hMaskCode C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep C.hNormalCode
    C.hFrequencyCode C.hFrequencyRow C.hRelay C.hDecode C.hDiv C.hMod C.hQuot C.hDescriptor
    C.hWrite C.hPrepared C.hPrepare C.hLookupCode C.hRank C.hRow C.hContext C.hRouteCode C.hx C.hg
    C.hSink hDepth hN hO hGamma' hXi' hNormal hOpp hGamma hXi hSpace hFour hInnerPow hOuterPow
    hPowers' hPowersRegion hLeftRegion hRightRegion hLenL hLenR hUnusedL hUnusedR
    (fun hc hg q => (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions])
      (walshWordIndex M q).isLt).trans (hLeft hc hg q))
    (fun hc hg q => (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions])
      (walshWordIndex M q).isLt).trans (hRight hc hg q)) hLookup hRouteRegion
    hRegion hLoaded' hValue hRoute hBandBase hArgBounds hLookupArgs hGroup hBlocks hReadPrefix
    hRouteDataSep hTableRouteSep hRouteFr hLookupFr hShiftLRegion hShiftRRegion hShiftL' hShiftR'
    hRouteSep hTableSep hDecodeFr hSavedFr hDecodeWidth hDecodeLabels hMaxW hMaxL hDecodePow'
    hDecodeRegion hDecodeSep hBeforeRoute hLeftSelect hRightSelect hLeftSize hRightSize hMaskCtx hMaskCap
    ((by simpa only [Nat.add_zero] using hMaskCtx' 0 (by decide) : mem maskCtx = μ maskCtx).trans hMask0)
    ((hMaskCtx' 1 (by decide)).trans hMask1) ((hMaskCtx' 2 (by decide)).trans hMask2)
    ((hMaskCtx' 3 (by decide)).trans hMask3) ((hMaskCtx' 4 (by decide)).trans hMask4)
    (fun a b hab hb => by rw [hKeys' a (by omega),hKeys' b hb]; exact hMaskMono a b hab hb)
    hMaskLevels hMaskLevelFit hMaskFit hMaskKeys hMaskPay hMaskPowers
    (fun a ha => (hKeep _ _ _ (by simp [selectorLowConcreteOperandReadRegions]) ha).trans (hMaskPow a ha))
    (fun a ha => by rw [hKeys' a ha]; exact hMaskKeysFit a ha)
    (fun a ha => by rw [hPayload' a ha]; exact hMaskPayFit a ha)
    ?_ ?_ hContextFit hLarge hWordPow' hWeightRegion hFr hRun hWeight hLoad' hRanks hOutput
  · intro a ha
    rw [hKeys' a ha,hPayload' a ha]
    exact hMaskSound a ha
  · intro Q
    obtain ⟨a,ha,heq⟩ := hMaskComplete Q
    exact ⟨a,ha,(hKeys' a ha).trans heq⟩


open Classical in
/-- The physical pointers to certify for a source-gated cell. A rejected
mask keeps the bases because the native guard skips the lookup. -/
noncomputable def walshSourceGatedRoutePointers {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (right : Bool) (leftBase rightBase : ℕ) : ℕ × ℕ :=
  let rank :=
    if hc : (alignedNormalPrivate normal).card = M then
      if hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good then
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val
      else 0
    else 0
  (if right then leftBase else leftBase+rank*2^M,
    if right then rightBase+rank*2^M else rightBase)

theorem walshSourceGatedRoutePointers_of_good {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (right : Bool) (leftBase rightBase : ℕ)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) :
    let rank := (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val
    walshSourceGatedRoutePointers good normal right leftBase rightBase =
      (if right then leftBase else leftBase+rank*2^M,
        if right then rightBase+rank*2^M else rightBase) := by
  simp [walshSourceGatedRoutePointers,hc,hg]

/-- Uniform row bounds for the two bases. The maximum only matters
when the catalog is empty, in which case the mask guard rejects. -/
theorem walshSourceGatedRoutePointers_le {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (right : Bool) (leftBase rightBase : ℕ) :
    let ptr := walshSourceGatedRoutePointers good normal right leftBase rightBase
    ptr.1+2^M ≤ leftBase+(if right then 1 else max 1 good.card)*2^M ∧
    ptr.2+2^M ≤ rightBase+(if right then max 1 good.card else 1)*2^M := by
  classical
  unfold walshSourceGatedRoutePointers
  split <;> rename_i h
  · split <;> rename_i hgood
    · have hr := (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,h⟩,hgood⟩).isLt
      have hm := Nat.mul_le_mul_right (2^M : ℕ) ((Nat.succ_le_of_lt hr).trans (le_max_right 1 good.card))
      rw [Nat.succ_mul] at hm
      cases right <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.fst,Prod.snd,Nat.one_mul] <;> omega
    · have hm := Nat.mul_le_mul_right (2^M : ℕ) (le_max_left 1 good.card)
      cases right <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.fst,Prod.snd,
        Nat.zero_mul,Nat.add_zero,Nat.one_mul] at hm ⊢ <;> omega
  · have hm := Nat.mul_le_mul_right (2^M : ℕ) (le_max_left 1 good.card)
    cases right <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.fst,Prod.snd,
      Nat.zero_mul,Nat.add_zero,Nat.one_mul] at hm ⊢ <;> omega

/-- The extra relay cost fits the same squared-logarithmic reader budget
with an increased absolute constant. -/
theorem walshSourceGatedWeightedTime_logSq_le {n M k maskLevels bits maskScale bitScale : ℕ}
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1)) :
    walshConcreteLocatorWeightedTime M k maskLevels bits+80 ≤
      (9580+140*maskScale+216*bitScale)*(Nat.log 2 n+1)^2 := by
  have hBase := walshConcreteLocatorWeightedTime_logSq_le hM hk hMask hBits
  have hRelay : 80 ≤ 80*(Nat.log 2 n+1)^2 := by
    simpa using Nat.mul_le_mul_left 80 (show 1 ≤ (Nat.log 2 n+1)^2 by simpa using Nat.pow_le_pow_left (show 1 ≤ Nat.log 2 n+1 by omega) 2)
  have hSum := Nat.add_le_add hBase hRelay
  rw [← Nat.add_mul] at hSum
  convert hSum using 1
  ring

/-- Regional route tables implement the physical pair gate exactly. -/
theorem walshKeepLoadedTranslation_regional {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ) :
    walshKeepLoadedTranslation shiftsL shiftsR i j
      (fun q shift => walshRegionalTranslationGood Γ QL regions sites capL (walshVectorEquiv M q) shift)
      (fun q shift => walshRegionalTranslationGood Γ QR regions sites capR (walshVectorEquiv M q) shift) =
    walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR := rfl

/-- The right operand has no pair gate. Reuse the same lookup code with
one chosen shift per axis and constant-zero ordinal tables. -/
theorem walshKeepLoadedTranslation_singleton {M : ℕ} (s t : Fin M → ZMod 2)
    (x : FoldMiddle M) :
    walshKeepLoadedTranslation [s] [t] ⟨0,by simp⟩ ⟨0,by simp⟩
      (fun _ _ => true) (fun _ _ => true) x = true := by
  simp [walshKeepLoadedTranslation,routeTranslation]

theorem walshTranslationTableLoaded_singleton {M : ℕ} {mem : ℕ → ℤ}
    (base : ℕ) (s : Fin M → ZMod 2)
    (h : ∀ w : Fin M → Bool, mem (base+(walshWordIndex M w).val) = 0) :
    WalshTranslationTableLoaded mem base [s] (fun _ _ => true) := by
  intro w
  rw [h w]
  simp [walshTranslationOrdinal]

theorem walshMaskedTranslatedBand_singleton {M k : ℕ}
    (table : WalshBandTransform ℤ M k) (s t : Fin M → ZMod 2) :
    walshMaskBand (walshTranslatedBand table s t)
      (walshKeepLoadedTranslation [s] [t] ⟨0,by simp⟩ ⟨0,by simp⟩
        (fun _ _ => true) (fun _ _ => true)) = walshTranslatedBand table s t := by
  funext Q n f x
  exact if_pos (walshKeepLoadedTranslation_singleton s t x)

end APSPResearch

end

/-! ### merged from `SelectorLowConcreteCroppedRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

set_option maxHeartbeats 1000000 in
/-- Run native physical digit generation, all regional crop checks, and
the actual translated table reader on an aligned Cartesian row. -/
theorem selectorLowConcreteCroppedCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead pCrop pCaps pCap pCount regionsCount capRows M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx maskCount maskKeys maskPowers
      maskPayload readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {Region : Type*}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin regionsCount ≃ ↥regions) (mask : Fin regionsCount → ℕ)
    (hCropCode : P[pCrop]? = some (selectorLowRegionalCroppedOperandBody pCaps pRead))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hCapRows : capRows+3*regionsCount ≤ fr) (hCropCtx : readerCtx+45 ≤ fr)
    (hCountField : mem (readerCtx+43) = (regionsCount : ℤ))
    (hRowsField : mem (readerCtx+44) = (capRows : ℤ))
    (hMask : ∀ r, mask r+(M+k) ≤ fr)
    (hMasks : ∀ (r : Fin regionsCount) (t : Fin (M+k)),
      mem (mask r+t.val) = walshLocatorBitWord (decide (t ∈ sites (index r).val)))
    (hRowData : ∀ r : Fin regionsCount, Seg mem (capRows+3*r.val)
      [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin regionsCount, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin regionsCount, (capO (index r).val : ℤ) ≤ lim.word)
    (readerCode : SelectorLowConcreteOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pCrop))
    (ha : a < 4^k*3^k)
    (hDepth : d+11 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readLeft : WalshTranslationTableLoaded mem leftTable shiftsL
      acceptL)
    (readRight : WalshTranslationTableLoaded mem rightTable shiftsR
      acceptR)
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoaded mem base good table)
    (readValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+5 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readMask0 : mem maskCtx = (maskLevels : ℤ))
    (readMask1 : mem (maskCtx+1) = (maskCount : ℤ))
    (readMask2 : mem (maskCtx+2) = (maskKeys : ℤ))
    (readMask3 : mem (maskCtx+3) = (maskPowers : ℤ))
    (readMask4 : mem (maskCtx+4) = (maskPayload : ℤ))
    (readMaskMono : ∀ a b, a ≤ b → b < maskCount → mem (maskKeys+a) ≤ mem (maskKeys+b))
    (readMaskLevels : maskCount < 2^maskLevels)
    (readMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (readMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (readMaskKeys : maskKeys+maskCount ≤ lim.space)
    (readMaskPay : maskPayload+maskCount ≤ lim.space)
    (readMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (readMaskPow : ∀ a < maskLevels, mem (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (readMaskKeysFit : ∀ a < maskCount, |mem (maskKeys+a)| ≤ lim.word)
    (readMaskPayFit : ∀ a < maskCount, |mem (maskPayload+a)| ≤ lim.word)
    (readMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      mem (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (readMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → p+n ≤ fr) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get translationL) (shiftsR.get translationR))
      (walshKeepLoadedTranslation shiftsL shiftsR translationL translationR acceptL acceptR)
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftTable rightTable translationL.val translationR.val routeFr decodePowers bits right
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →

    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
        selectorLowRegionalCapsTime regionsCount (M+k)+90)
      (fun ret out => ret = selectorLowRawBlock (selectorLowCroppedAlignedRaw right run good Γ Ξ masked QN QO regions sites capN capO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite frequency masked args hLoad hRanks hOutput
  have hWords := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  refine selectorLowCroppedCartesianOperand_meets i o QN QO right run good Γ Ξ masked
    regions sites capN capO index mask hCropCode hCaps hCap hCount readFr readSpace hFortyFour readNormal readOpp
    hCapRows hCropCtx hCountField hRowsField hMask hMasks hRowData hCapN hCapO he (by omega)
    hScratch hTail (hWords.mono le_rfl (fun _ _ h => h.2)) ?_
  intro mid hN hO hPreserved
  refine selectorLowConcreteOperand_loadedRoute_of_frame_meets (μ := mem) (mem := mid)
    right run good table Γ Ξ normal opposite shiftsL shiftsR translationL translationR
    acceptL acceptR readerCode (by omega) hN hO
    readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
    readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readLeft readRight
    readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
    readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
    readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
    readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readMaskCtx readMaskCap readMask0 readMask1
    readMask2 readMask3 readMask4 readMaskMono readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay
    readMaskPowers readMaskPow readMaskKeysFit readMaskPayFit readMaskSound readMaskComplete readContextFit readLarge readWeightPow
    readWeightRegion readFr readRun readWeight
    hLoad hRanks hOutput ?_
  intro p n hRegion off hOff
  exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


end APSPResearch

end

/-! ### merged from `SelectorLowCroppedTilePrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate

private def selectorLowCroppedArg (reg offset : ℕ) : Expr := M (v reg +' k offset)

/-- Authenticate a packed constructor argument list in a later memory
state after the other panel producer preserves its record. -/
theorem selectorLowCroppedOperandArgs_ofSeg {μ mem : ℕ → ℤ} {base width : ℕ}
    (words : List ℤ) (hLen : words.length = width) (hSeg : Seg μ base words)
    (hf : ∀ i < width, mem (base+i) = μ (base+i)) :
    selectorLowGroupedOperandArgs mem base width = words := by
  apply List.ext_getElem
  · simp [selectorLowGroupedOperandArgs,hLen]
  · intro i hi hw
    simp only [selectorLowGroupedOperandArgs,List.getElem_map,List.getElem_range]
    exact (hf i (by omega)).trans (hSeg i hw)

/-- The selector record remains 18 words. The cropped right panel needs
the 29-word root, padding, and pack record. -/
def selectorLowCroppedTilePrepareBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft ((List.range 18).map (selectorLowCroppedArg 0)) 2 ;;
  .call pRight ((List.range 29).map (selectorLowCroppedArg 1)) 0

private theorem selectorLowCroppedArg_gives {lim : Limits} {s : State} {reg base width : ℕ}
    (hReg : s.loc reg = (base : ℤ)) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hEnd : base+width ≤ lim.space) :
    (∀ e ∈ (List.range width).map (selectorLowCroppedArg reg), e.Safe lim s) ∧
      ((List.range width).map (selectorLowCroppedArg reg)).map (Expr.val s) =
        selectorLowGroupedOperandArgs s.mem base width := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp hi
    simp [selectorLowCroppedArg,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hReg,abs_le]
    omega
  · rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,selectorLowCroppedArg,Expr.val,Op.eval,hReg]
    rw [← Nat.cast_add,Int.toNat_natCast]

/-- Cells of the scheduled tile that must survive both panel producers. -/
def SelectorTileScheduledJob.LowPanelMetadataCell {w : ℕ}
    (J : SelectorTileScheduledJob w) (row x : ℕ) : Prop :=
  (∃ j < J.rowWords.length, x = row+j) ∨
  (∃ j < (J.p.packedMetadata J.h).length, x = J.p.metadata.start+j) ∨
  (∃ j < (J.p.coefficientWords J.F).length, x = J.p.leftCoef+j) ∨
  (∃ j < J.scatterWords.length, x = J.scatter.desc.toNat+j) ∨
  (∃ j < J.b.count, x = (J.ids+j).toNat) ∨
  (∃ j < J.b.count, x = (J.offsets+J.request j).toNat)

theorem SelectorTileScheduledJob.LightNonOperands.lowPanel_frame {w : ℕ}
    {J : SelectorTileScheduledJob w} {lim : Limits} {μ out : ℕ → ℤ} {row : ℕ}
    (h : J.LightNonOperands lim μ row)
    (hf : ∀ x, J.LowPanelMetadataCell row x → out x = μ x) :
    J.LightNonOperands lim out row := by
  refine ⟨?_,h.rowEnd,?_,h.metadataEnd,?_,?_,h.scatterEnd,h.leftEnd,h.rightEnd,?_,?_⟩
  · exact h.rowData.congr (fun j hj => hf _ (Or.inl ⟨j,hj,rfl⟩))
  · exact h.metadata.congr (fun j hj => hf _ (Or.inr (Or.inl ⟨j,hj,rfl⟩)))
  · exact h.coefficients.congr (fun j hj => hf _ (Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩))))
  · exact h.scatter.congr (fun j hj => hf _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))))
  · intro j hj
    exact ⟨(h.ids j hj).1,
      (hf _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))))).trans (h.ids j hj).2⟩
  · intro j hj
    exact ⟨(h.offsets j hj).1,
      (hf _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))))).trans (h.offsets j hj).2⟩

/-- Run both native panel builders and prove the exact scheduled-tile
operand representation, retaining the descriptor and routing frame. -/
theorem selectorLowCroppedTilePrepare_meets {lim : Limits} {P : Program}
    {d entry pLeft pRight leftArgs rightArgs row w costL costR M k inner cols : ℕ} {μ : ℕ → ℤ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (side : Bool) (raw : AlignedRawHalf M k → ℤ)
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowCroppedTilePrepareBody pLeft pRight))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeftEnd : leftArgs+18 ≤ lim.space) (hRightEnd : rightArgs+29 ≤ lim.space)
    (hMeta : J.LightNonOperands lim μ row)
    (hKeepMeta : ∀ x, J.LowPanelMetadataCell row x → keep x)
    (hKeepLeft : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      keep (J.p.leftInput+(finFunctionFinEquiv word).val))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot side raw (channel col)) degree))
    (hL : Meets lim P pLeft (d+1) (selectorLowGroupedOperandArgs μ leftArgs 18) μ costL
      (fun _ out => (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
        out (J.p.leftInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
        ∀ z, keep z → out z = μ z))
    (hR : ∀ mid, (∀ z, keep z → mid z = μ z) →
      Meets lim P pRight (d+1) (selectorLowGroupedOperandArgs mid rightArgs 29) mid costR
        (fun _ out =>
          (∀ word : Fin J.p.depth → Fin (J.p.inner*J.p.cols),
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              match selectorLowPrefixLive (live := inner)
                  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
                selectorLowPrefixLive (live := cols)
                  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
              | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
                  (fun col => lowRunChannelRoot side raw (channel col)) degree r c
              | _, _ => 0) ∧
          ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d [leftArgs,rightArgs] μ (costL+costR+350)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z, keep z → out z = μ z) := by
  have hCostL : (List.map (Expr.cost ∘ selectorLowCroppedArg 0) (List.range 18)).sum ≤ 126 := by
    decide +kernel
  have hCostR : (List.map (Expr.cost ∘ selectorLowCroppedArg 1) (List.range 29)).sum ≤ 203 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowCroppedTilePrepareBody
  refine Ends.callToThen hL ?_ (selectorLowCroppedArg_gives (reg := 0) rfl hSpace hLeftEnd) hDepth ?_
  · intro ret mid ⟨hLeft,hLeftFrame⟩
    refine Ends.callTo (hR mid hLeftFrame) ?_ ?_ hDepth ?_
    · intro _ out ⟨hRight,hRightFrame⟩
      have hf (z : ℕ) (hz : keep z) : out z = μ z := (hRightFrame z hz).trans (hLeftFrame z hz)
      have hMeta' := hMeta.lowPanel_frame (fun x hx => hf x (hKeepMeta x hx))
      exact ⟨hMeta'.ready (fun word => (hRightFrame _ (hKeepLeft word)).trans (hLeft word))
        (selectorLowStoredPanel_traceReady J inside cap group coordinate side raw degree channel hB hRight),hf⟩
    · exact selectorLowCroppedArg_gives (reg := 1) rfl hSpace hRightEnd
    · light_time [selectorLowCroppedArg]
  · light_time [selectorLowCroppedArg]


set_option maxHeartbeats 650000 in
/-- Run the concrete Cartesian row entry throughout the root sweep and
pass the populated panel directly to the native pad/map-pack entry. -/
theorem selectorLowConcreteRowsBuildPack_meets {lim : Limits} {P : Program}
    {d entry pPopulate pPadPack pPad pPadRow pCopy pFill pPack pGenerate pStage pMapRow pMapCopy pPackTile
      aRadix bRadix n padded table packed rankBits bits maskLevels regionsCount
      pContext pRow pBatch pJobs pJob context base stride jobs dst inner cols M k pInput ctx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep (selectorLowGeneratedContextKeep keep context (4^k*3^k))
        base ((4^k*3^k)*(2^M*stride)) dst (inner*cols)))
    (he : P[entry]? = some (selectorLowCroppedPanelBuildPackBody pPopulate pPadPack))
    (hPopulate : P[pPopulate]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hContextRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hBatch : P[pBatch]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hContextKeep : ∀ i, keep i → Outside context (11*(4^k*3^k)) i)
    (hContextDst : Apart context (11*(4^k*3^k)) dst (inner*cols))
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = a)
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (fuel : ℕ → ℕ)
    (hSharedInput : P[rootCode.input]? = some (selectorLowCartesianSharedInputBody pInput))
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ctx+18 = L.src) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hCtxDst : Outside L.dst (4^M) ctx) (hCtxWord : |μ ctx| ≤ lim.word)
    (hFuel : ∀ a < 4^k*3^k, fuel a+165 ≤ L.fuel a)
    (hConcrete : ∀ (a : ℕ), a < 4^k*3^k → ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      Meets lim P inputCode.operand (d+11)
        ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1)
        mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
          selectorLowRegionalCapsTime regionsCount (M+k)+90) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*(inner*cols) ≤ lim.space) (hDstJobs : dst+(inner*cols) ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst (inner*cols))
    (hKeepDst : ∀ j < (inner*cols), ¬ keep (dst+j))
    (hConcreteFuel : ∀ a < 4^k*3^k,
      selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
        selectorLowRegionalCapsTime regionsCount (M+k)+90 ≤ fuel a)
    (hPadPack : P[pPadPack]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pMapRow))
    (hMapRow : P[pMapRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < aRadix) (hb : 0 < bRadix) (hN : (n : ℤ) ≤ lim.word)
    (hA : (aRadix : ℤ) ≤ lim.word) (hB : (bRadix : ℤ) ≤ lim.word) (hMul : ((aRadix*bRadix : ℕ) : ℤ) ≤ lim.word)
    (hInner : inner ≤ aRadix^n) (hCols : cols ≤ bRadix^n)
    (hTableRoom : table+(aRadix*bRadix)^n ≤ lim.space) (hCompactRoom : dst+inner*cols ≤ lim.space)
    (hPaddedRoom : padded+(aRadix*bRadix)^n ≤ lim.space) (hPackedRoom : packed+(aRadix*bRadix)^n ≤ lim.space)
    (hCompactSep : Apart dst (inner*cols) padded ((aRadix*bRadix)^n))
    (hSrcMap : Apart padded ((aRadix*bRadix)^n) table ((aRadix*bRadix)^n))
    (hDstMap : Apart packed ((aRadix*bRadix)^n) table ((aRadix*bRadix)^n))
    (hDstSrc : Apart packed ((aRadix*bRadix)^n) padded ((aRadix*bRadix)^n))
    (hValueFit : ∀ (i : Fin inner) (j : Fin cols),
      |selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot right raw (channel col)) degree i j| ≤ lim.word)
    (hPackKeep : ∀ z, keep z → Outside padded ((aRadix*bRadix)^n) z ∧
      Outside table ((aRadix*bRadix)^n) z ∧ Outside packed ((aRadix*bRadix)^n) z)
    : let request := fun i : Fin (inner*cols) =>
      selectorLowGroupedStoredRequest inside cap group coordinate
        (scratch+4*(k+k)*i.val) degree channel i
    (∀ i, lowRunPrivateOpposite right (request i).channel = opposite) →
    (∀ i, (request i).degree < stride) →
    (∀ i, (request i).terms ≤ A.capacity) →
    (∀ i, (request i).SumFits lim right raw) →
    (∀ i, (request i).src+4*(k+k) ≤ lim.space) →
    (∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k))) →
    (∀ i, ∀ j < 4*(k+k), keep ((request i).src+j)) →
    (∀ i : Fin (inner*cols), ∀ j < 19, keep (jobs+19*i.val+j)) →
    (∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j)))) →
    (∀ i : Fin (inner*cols), Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) →
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,inner*cols,
        L.rsrc,L.rdst,M,stride,0,1,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ),
        n,aRadix,bRadix,aRadix^n,bRadix^n,inner,cols,padded,table,(aRadix*bRadix)^n,packed] μ
      ((115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin (inner*cols), (request i).terms)+
        (inner*cols)*(1220*(k+k)+805)+5)+40)+80)+
        selectorLowGroupedStoredPadTime (aRadix^n) (bRadix^n)+
        selectorTensorMapGenerateTime aRadix bRadix n+45*((aRadix*bRadix)^n)+230)
      (fun _ out =>
        (∀ word : Fin n → Fin (aRadix*bRadix), out (packed+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := inner)
              (finFunctionFinEquiv (fun t => (finProdFinEquiv.symm (word t)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun t => (finProdFinEquiv.symm (word t)).2)) with
          | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
              (fun col => lowRunChannelRoot right raw (channel col)) degree r c
          | _, _ => 0) ∧
        ∀ z, keep z → out z = μ z) := by
  intro request hOpp hDegree hTerms hSum hSrcJobs hSrcFlags hSourceKeep hRecordKeep hData hRow
  have hPanel := selectorLowBuiltCartesianGroupedPanel_meets (d := d+1)
    right raw opposite rootCode jobCode inside cap group coordinate scratch degree channel keep L A
    hPopulate hContext hContextRow hBatch hContextKeep hContextDst hDescriptor inputCode fuel hSharedInput
    hSrc hDst hPow hRoute hFr hSep hSP hDP hRS hRD hRP hCtx hCtxKeep hCtxDst hCtxWord hFuel
    (fun a ha i hi mem hm => (hConcrete a ha i hi mem hm).mono (hConcreteFuel a ha) (fun _ _ h => h))
    hJobs hJob (by omega) hSpace hSmall hJobsFit hDstJobs hRoot hRootDst hKeepDst
    hOpp hDegree hTerms hSum hSrcJobs hSrcFlags hSourceKeep hRecordKeep hData hRow
  exact selectorLowCroppedPanelBuildPack_meets inside cap group coordinate degree channel right raw keep
    he hPadPack hPad hPadRow hCopy hFill hPack hGenerate hStage hMapRow hMapCopy hPackTile ha hb hN
    hA hB hMul hInner hCols hTableRoom hCompactRoom hPaddedRoom hPackedRoom hCompactSep hSrcMap hDstMap
    hDstSrc hValueFit hPackKeep (hPanel.mono le_rfl (fun _ _ h => ⟨h.1,h.2.2⟩)) hSpace (by omega)

/-- Authenticate the mathematical coefficient attached to every live
scatter row of a grouped tile. The runtime dispatcher's readback theorem
can consume this route after native operand preparation. -/
noncomputable def selectorLowGroupedChannelRoute
    {w M k rows inner cols : ℕ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin cols → LowRunOuterLetters k → ℤ[X])
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (side : Bool) (operand : Fin rows → Fin cols → AlignedRawHalf M k → ℤ)
    (rowOf : ℕ → Fin rows) (colOf : ℕ → Fin cols)
    (len copy : ℕ → ℕ) (resultBase : ℤ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (hGroup : ∀ t < J.b.count, lowWindowMixedGroupKey inside (labels (rowOf t)) = group)
    (hRow : ∀ t < J.b.count, J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows (rowOf t)))
    (hCol : ∀ t < J.b.count, J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols (colOf t)))
    (hWindow : ∀ t < J.b.count,
      lowWindowRestrictedMixedRead inside cap (labels (rowOf t)) (raw (colOf t)) =
        lowRunChannelPolynomial side (operand (rowOf t) (colOf t)) (channel (colOf t)))
    (hLive : ∀ t < J.b.count, degree (colOf t) < len (copy t))
    (hBase : J.scatter.base = resultBase)
    (hID : ∀ t < J.b.count,
      J.request t = selectorLowRaggedTarget len (copy t) side (degree (colOf t))) :
    SelectorLowGroupedScheduledRoute J len resultBase where
  copy := copy
  side := fun _ => side
  degree := fun t => degree (colOf t)
  coefficient := fun t => (lowRunChannelPolynomial side
    (operand (rowOf t) (colOf t)) (channel (colOf t))).coeff (degree (colOf t))
  live := hLive
  base_eq := hBase
  id_eq := hID
  product_eq := by
    intro t ht
    rw [selectorLowGroupedPaddedTile_coeff J inside cap group coordinate labels raw degree
      hRows hInner hCols hA hB (rowOf t) (colOf t) (hGroup t ht) t ht (hRow t ht) (hCol t ht),
      hWindow t ht]

/-- A grouped tile's routed output now carries the cropped regional
channel coefficient itself, including the row's actual outer labels. -/
noncomputable def selectorLowGroupedRegionalRoute
    {w M k rows inner cols : ℕ} {Region : Type*}
    (J : SelectorTileScheduledJob w)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin rows → Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [decL : DecidablePred insideL] [decR : DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (side : Bool) (channel : Fin cols → Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [dec : DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin cols → LowRunOuterLetters k → ℤ[X]) (degree : Fin cols → ℕ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (rowOf : ℕ → Fin rows) (colOf : ℕ → Fin cols)
    (len copy : ℕ → ℕ) (resultBase : ℤ)
    (hGroup : ∀ t < J.b.count, lowWindowMixedGroupKey inside (labels (rowOf t)) = group)
    (hr : ∀ t < J.b.count, J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows (rowOf t)))
    (hc : ∀ t < J.b.count, J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols (colOf t)))
    (hInside : inside = if side then insideR else insideL)
    (hCap : cap = if side then capR rR+capL rL else capL rL+capR rR)
    (hLabel : ∀ r, labels r = if side
      then Sum.elim (fun j => (normalR r j,signsR r j)) (fun j => (normalL r j,signsL r j))
      else Sum.elim (fun j => (normalL r j,signsL r j)) (fun j => (normalR r j,signsR r j)))
    (hRaw : ∀ j, raw j = if side
      then lowRunChannelRoot true (fun a => walshRegionalCrop regions sites capR capL right
        (a.1 ∘ (binaryLocatorIndex M k QR).symm,a.2 ∘ (binaryLocatorIndex M k QL).symm)) (channel j)
      else lowRunChannelRoot false (fun a => walshRegionalCrop regions sites capL capR left
        (a.1 ∘ (binaryLocatorIndex M k QL).symm,a.2 ∘ (binaryLocatorIndex M k QR).symm)) (channel j))
    (hLive : ∀ t < J.b.count, degree (colOf t) < len (copy t))
    (hBase : J.scatter.base = resultBase)
    (hID : ∀ t < J.b.count, J.request t = selectorLowRaggedTarget len (copy t) side (degree (colOf t))) :
    SelectorLowGroupedScheduledRoute J len resultBase where
  copy := copy
  side := fun _ => side
  degree := fun t => degree (colOf t)
  coefficient := fun t =>
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let r := rowOf t
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR (normalL r) (normalR r) (signsL r) (signsR r)
    (lowRunChannelPolynomial side (if side then factors.right else factors.left)
      (channel (colOf t))).coeff (degree (colOf t))
  live := hLive
  base_eq := hBase
  id_eq := hID
  product_eq := by
    intro t ht
    exact selectorLowGroupedCroppedTile_coeff J left right QL QR
      (normalL (rowOf t)) (normalR (rowOf t)) (signsL (rowOf t)) (signsR (rowOf t))
      regions sites capL capR rL rR hrL hrR insideL insideR hLN hLO hRN hRO side (channel (colOf t))
      inside cap group coordinate labels raw degree hRows hInner hCols hA hB (rowOf t) (colOf t)
      (hGroup t ht) t ht (hr t ht) (hc t ht) hInside hCap (hLabel (rowOf t)) (hRaw (colOf t))

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileKeyBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Load a group's tile geometry from a four-word directory entry and
write one original-source-indexed tile key. The context
is `[groupOf,rowOf,colOf,geometry,fr,powers,bits,tmp]`. -/
def selectorLowGroupedTileKeyJobBody (pKey : ℕ) : Stmt :=
  .set 3 (M (M (v 0) +' v 1)) ;;
  .set 4 (M (v 0 +' k 3) +' k 4 *' v 3) ;;
  .call pKey [M (M (v 0 +' k 1) +' v 1),M (M (v 0 +' k 2) +' v 1),
    M (v 4 +' k 1),M (v 4 +' k 2),M (v 4),M (v 4 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),M (v 0 +' k 6),M (v 0 +' k 7)] 5 ;;
  .store (v 2) (v 5)

def selectorLowGroupedTileKeyJobTime (row col height width bits : ℕ) : ℕ :=
  selectorLowGroupedTileKeyTime row col height width bits+190

set_option maxHeartbeats 1600000 in
theorem selectorLowGroupedTileKeyJob_meets {lim : Limits} {P : Program}
    {d entry pKey pDiv pMod pQuot ctx j dst groupTable rowTable colTable geometry group
      first colTiles height width row col fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedTileKeyJobBody pKey))
    (hKeyCode : P[pKey]? = some (selectorLowGroupedTileKeyBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hSmall : (7 : ℤ) ≤ lim.word)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : row ≤ V) (hc : col ≤ V)
    (hrBits : row/height < 2^bits) (hcBits : col/width < 2^bits)
    (hhWord : (height : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp)
    (hTiles : (colTiles : ℤ) ≤ lim.word)
    (hKey : (selectorLowGroupedTileKey first colTiles height width row col : ℤ) ≤ lim.word)
    (hCtx : Seg μ ctx [groupTable,rowTable,colTable,geometry,fr,powers,bits,tmp])
    (hCtxFit : ctx+8 ≤ lim.space) (hDst : dst < fr)
    (hGroupFit : groupTable+j < lim.space) (hGroup : μ (groupTable+j) = (group : ℤ))
    (hRowFit : rowTable+j < lim.space) (hRow : μ (rowTable+j) = (row : ℤ))
    (hColFit : colTable+j < lim.space) (hCol : μ (colTable+j) = (col : ℤ))
    (hGeoFit : geometry+4*group+4 ≤ lim.space)
    (hGeo : Seg μ (geometry+4*group) [first,height,width,colTiles]) :
    Meets lim P entry d [ctx,j,dst] μ (selectorLowGroupedTileKeyJobTime row col height width bits)
      (fun _ out => out dst = (selectorLowGroupedTileKey first colTiles height width row col : ℤ) ∧
        ∀ i < fr, i ≠ tmp → i ≠ dst → out i = μ i) := by
  let addr := geometry+4*group
  have hSpace := hHeight.space
  have hFree := hHeight.free
  have hWord := hHeight.word
  have hNonneg : 0 ≤ (selectorLowGroupedTileKey first colTiles height width row col : ℤ) := by positivity
  have h0 : μ ctx = (groupTable : ℤ) := by
    simpa using hCtx.get (i := 0) (by change 0 < 8; decide)
  have h1 : μ (ctx+1) = (rowTable : ℤ) := hCtx.get (i := 1) (by change 1 < 8; decide)
  have h2 : μ (ctx+2) = (colTable : ℤ) := hCtx.get (i := 2) (by change 2 < 8; decide)
  have h3 : μ (ctx+3) = (geometry : ℤ) := hCtx.get (i := 3) (by change 3 < 8; decide)
  have h4 : μ (ctx+4) = (fr : ℤ) := hCtx.get (i := 4) (by change 4 < 8; decide)
  have h5 : μ (ctx+5) = (powers : ℤ) := hCtx.get (i := 5) (by change 5 < 8; decide)
  have h6 : μ (ctx+6) = (bits : ℤ) := hCtx.get (i := 6) (by change 6 < 8; decide)
  have h7 : μ (ctx+7) = (tmp : ℤ) := hCtx.get (i := 7) (by change 7 < 8; decide)
  have hg0 : μ addr = (first : ℤ) := by
    simpa [addr] using hGeo.get (i := 0) (by change 0 < 4; decide)
  have hg1 : μ (addr+1) = (height : ℤ) := hGeo.get (i := 1) (by change 1 < 4; decide)
  have hg2 : μ (addr+2) = (width : ℤ) := hGeo.get (i := 2) (by change 2 < 4; decide)
  have hg3 : μ (addr+3) = (colTiles : ℤ) := hGeo.get (i := 3) (by change 3 < 4; decide)
  have hNat (x y : ℕ) : ((x : ℤ)+(y : ℤ)).toNat = x+y := by omega
  have hx (x : ℤ) (hx : 0 ≤ x) : ((ctx : ℤ)+x).toNat = ctx+x.toNat := by omega
  have hy (x : ℤ) (hx : 0 ≤ x) : ((addr : ℤ)+x).toNat = addr+x.toNat := by omega
  have hMult : ((4*group : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowGroupedTileKey_meets (d := d+1) hKeyCode hDiv hMod hQuot
    (by omega) hHeight hWidth hr hc hrBits hcBits hhWord hwWord hPowers hPowerEnd hTmp hSep hTiles hKey
  apply Meets.of_body he
  unfold selectorLowGroupedTileKeyJobBody selectorLowGroupedTileKeyJobTime
  light_set (group : ℤ) using h0,hGroup,hNat groupTable j
  light_set (addr : ℤ) using h3,addr,Nat.cast_add,Nat.cast_mul,hx _ (by decide : (0 : ℤ) ≤ 3)
  light_call hRun using h1,h2,h4,h5,h6,h7,hRow,hCol,hg0,hg1,hg2,hg3,
    hNat rowTable j,hNat colTable j,
    hx _ (by decide : (0 : ℤ) ≤ 1),hx _ (by decide : (0 : ℤ) ≤ 2),hx _ (by decide : (0 : ℤ) ≤ 4),
    hx _ (by decide : (0 : ℤ) ≤ 5),hx _ (by decide : (0 : ℤ) ≤ 6),hx _ (by decide : (0 : ℤ) ≤ 7),
    hy _ (by decide : (0 : ℤ) ≤ 1),hy _ (by decide : (0 : ℤ) ≤ 2),hy _ (by decide : (0 : ℤ) ≤ 3)
    with ret out hPost
  obtain ⟨rfl,hKeep⟩ := hPost
  light_store dst (selectorLowGroupedTileKey first colTiles height width row col : ℤ)
  refine ⟨Function.update_self ..,?_⟩
  intro i hi ht hd
  exact (Function.update_of_ne hd _ _).trans (hKeep i hi ht)

set_option maxHeartbeats 2600000 in
/-- Compute all tile bucket keys from the source-indexed ranks. The
`selectorRequestBuckets` stable sorter consumes this exact key table. -/
theorem selectorLowGroupedTileKeyBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pKey pDiv pMod pQuot ctx count dst groupTable rowTable colTable geometry
      fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (group row col first height width colTiles : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowGroupedTileKeyJobBody pKey))
    (hKeyCode : P[pKey]? = some (selectorLowGroupedTileKeyBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hSmall : (7 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hHeight : ∀ j < count, Emod.Pre lim (height (group j)) V fr)
    (hWidth : ∀ j < count, Emod.Pre lim (width (group j)) V fr)
    (hr : ∀ j < count, row j ≤ V) (hc : ∀ j < count, col j ≤ V)
    (hrBits : ∀ j < count, row j/height (group j) < 2^bits)
    (hcBits : ∀ j < count, col j/width (group j) < 2^bits)
    (hhWord : ∀ j < count, (height (group j) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : ∀ j < count, (width (group j) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hTmpDst : Outside dst count tmp)
    (hTiles : ∀ j < count, (colTiles (group j) : ℤ) ≤ lim.word)
    (hKey : ∀ j < count, (selectorLowGroupedTileKey (first (group j)) (colTiles (group j))
      (height (group j)) (width (group j)) (row j) (col j) : ℤ) ≤ lim.word)
    (hCtx : Seg μ ctx [groupTable,rowTable,colTable,geometry,fr,powers,bits,tmp])
    (hCtxFit : ctx+8 ≤ fr) (hDst : dst+count ≤ fr)
    (hGroupFit : groupTable+count ≤ fr) (hGroup : ∀ j < count, μ (groupTable+j) = (group j : ℤ))
    (hRowFit : rowTable+count ≤ fr) (hRow : ∀ j < count, μ (rowTable+j) = (row j : ℤ))
    (hColFit : colTable+count ≤ fr) (hCol : ∀ j < count, μ (colTable+j) = (col j : ℤ))
    (hGeoFit : ∀ j < count, geometry+4*group j+4 ≤ fr)
    (hGeo : ∀ j < count, Seg μ (geometry+4*group j)
      [first (group j),height (group j),width (group j),colTiles (group j)])
    (hCtxTmp : Outside ctx 8 tmp) (hGroupTmp : Outside groupTable count tmp)
    (hRowTmp : Outside rowTable count tmp) (hColTmp : Outside colTable count tmp)
    (hGeoTmp : ∀ j < count, Outside (geometry+4*group j) 4 tmp)
    (hCtxDst : Apart ctx 8 dst count) (hPowerDst : Apart powers bits dst count)
    (hGroupDst : Apart groupTable count dst count)
    (hRowDst : Apart rowTable count dst count) (hColDst : Apart colTable count dst count)
    (hGeoDst : ∀ j < count, Apart (geometry+4*group j) 4 dst count) :
    let key := fun j => selectorLowGroupedTileKey (first (group j)) (colTiles (group j))
      (height (group j)) (width (group j)) (row j) (col j)
    Meets lim P entry d [ctx,dst,count,1,0] μ
      ((∑ j ∈ Finset.range count,
        (selectorLowGroupedTileKeyJobTime (row j) (col j) (height (group j)) (width (group j)) bits+55))+5)
      (fun _ out => (∀ i < count, out (dst+i) = (key i : ℤ)) ∧
        ∀ i < fr, i ≠ tmp → Outside dst count i → out i = μ i) := by
  intro key
  let keep := fun i => i < fr ∧ i ≠ tmp ∧ Outside dst count i
  let fuel := fun j => selectorLowGroupedTileKeyJobTime (row j) (col j) (height (group j)) (width (group j)) bits
  refine (selectorLowOuterBlocks_meets (base := dst) (width := 1)
    (fun j _ => (key j : ℤ)) keep fuel he (by omega) (by omega)
    (by omega) (by simpa using (show ((dst+count : ℕ) : ℤ) ≤ lim.word by omega))
    (by omega) ?_).mono le_rfl ?_
  · intro j hj mid hKeep
    have hp : Seg mid powers (powList 2 bits) := by
      apply hPowers.congr
      intro i hi
      rw [length_powList] at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hs : Seg mid ctx [groupTable,rowTable,colTable,geometry,fr,powers,bits,tmp] := by
      apply hCtx.congr
      intro i hi
      change i < 8 at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hGroup' : mid (groupTable+j) = (group j : ℤ) :=
      (hKeep _ (by unfold keep Outside Apart at *; omega)).trans (hGroup j hj)
    have hRow' : mid (rowTable+j) = (row j : ℤ) :=
      (hKeep _ (by unfold keep Outside Apart at *; omega)).trans (hRow j hj)
    have hCol' : mid (colTable+j) = (col j : ℤ) :=
      (hKeep _ (by unfold keep Outside Apart at *; omega)).trans (hCol j hj)
    have hg := hGeoFit j hj
    have hgt := hGeoTmp j hj
    have hgd := hGeoDst j hj
    have hGeo' : Seg mid (geometry+4*group j)
        [first (group j),height (group j),width (group j),colTiles (group j)] := by
      apply (hGeo j hj).congr
      intro i hi
      change i < 4 at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    simp only [Nat.mul_one]
    refine (selectorLowGroupedTileKeyJob_meets (dst := dst+j) (d := d+1) hJob hKeyCode hDiv hMod hQuot
      (by omega) hSmall (hHeight j hj) (hWidth j hj) (hr j hj) (hc j hj)
      (hrBits j hj) (hcBits j hj) (hhWord j hj) (hwWord j hj) hp hPowerEnd hTmp hSep
      (hTiles j hj) (hKey j hj) hs (by omega) (by omega) (by omega) hGroup'
      (by omega) hRow' (by omega) hCol' (by omega) hGeo').mono le_rfl ?_
    intro _ out h
    refine ⟨?_,?_⟩
    · intro i hi
      have hZ : i = 0 := by omega
      simpa [hZ,key] using h.1
    · intro i hi
      rcases hi with ⟨hF,hT,hD⟩ | ⟨hLo,hHi⟩
      · exact h.2 i hF hT (by unfold Outside at hD; omega)
      · exact h.2 i (by omega) (by unfold Outside at hTmpDst; omega) (by omega)
  · intro _ out h
    refine ⟨fun i hi => ?_,fun i hi ht ho => h.2 i ⟨hi,ht,ho⟩⟩
    simpa using h.1 i hi 0 (by decide)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileBucketSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- After deriving each tile key, use the native stable sorter to
materialize the exact tile request buckets. -/
def selectorLowGroupedTileBucketScheduleBody (pKeys pBuckets : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,k 1,k 0] 7 ;;
  .call pBuckets [v 2,v 3,v 4,v 1,v 5,v 6] 0

theorem selectorLowGroupedTileBucketSchedule_meets {lim : Limits} {P : Program}
    {d entry pKeys pBuckets pSort ctx key n src ids buckets ptr protect keyTime : ℕ} {μ : ℕ → ℤ}
    (keyOf : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowGroupedTileBucketScheduleBody pKeys pBuckets))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (_hCtx : ctx ≤ lim.space)
    (hKey : key+n ≤ lim.space) (hKeys : ∀ i < n, keyOf i < buckets)
    (hSource : src+n ≤ lim.space) (hIds : ids+n ≤ lim.space)
    (hPtr : ptr+(buckets+1) ≤ lim.space)
    (hSrcIds : Apart src n ids n) (hSrcKey : Apart src n key n) (hSrcPtr : Apart src n ptr (buckets+1))
    (hIdsKey : Apart ids n key n) (hIdsPtr : Apart ids n ptr (buckets+1))
    (hKeyPtr : Apart key n ptr (buckets+1))
    (hPS : protect ≤ src) (hPI : protect ≤ ids) (hPP : protect ≤ ptr)
    (hBuild : Meets lim P pKeys (d+1) [ctx,key,n,1,0] μ keyTime
      (fun _ out => (∀ i < n, out (key+i) = (keyOf i : ℤ)) ∧ Kept μ out protect)) :
    Meets lim P entry d [ctx,key,n,src,ids,buckets,ptr] μ
      (keyTime+13*n+countSortTime n buckets+100) (fun _ out =>
        (∀ i < n, out (ids+sortPos keyOf n i) = (i : ℤ)) ∧
        (∀ t ≤ buckets, out (ptr+t) = (cntLt keyOf t n : ℤ)) ∧
        (∀ i < n, out (key+i) = (keyOf i : ℤ)) ∧ Kept μ out protect) := by
  apply Meets.of_body he
  unfold selectorLowGroupedTileBucketScheduleBody
  light_call hBuild with ret mid hBuilt
  have hRun := selectorRequestBuckets_meets (d := d+1) hBuckets hSort hBuilt.1 hKeys hSource
    hIds hKey hPtr hSrcIds hSrcKey hSrcPtr hIdsKey hIdsPtr hKeyPtr hPS hPI hPP hSpace hOne (by omega)
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out h
  exact ⟨h.1,h.2.1,fun i hi => (h.2.2.1 i hi).trans (hBuilt.1 i hi),
    fun i hi => (h.2.2.2 i hi).trans (hBuilt.2 i hi)⟩

/-- Two source requests with equal bucket keys have the same physical
tile when the group-key ranges are disjoint. -/
theorem selectorLowGroupedTileKey_grouped_iff
    (group row col first height width rowTiles colTiles : ℕ → ℕ)
    (hGroup : ∀ a b, a ≠ b →
      first a+rowTiles a*colTiles a ≤ first b ∨ first b+rowTiles b*colTiles b ≤ first a)
    (hRow : ∀ i, row i/height (group i) < rowTiles (group i))
    (hCol : ∀ i, col i/width (group i) < colTiles (group i))
    (i j : ℕ) :
    selectorLowGroupedTileKey (first (group i)) (colTiles (group i))
      (height (group i)) (width (group i)) (row i) (col i) =
    selectorLowGroupedTileKey (first (group j)) (colTiles (group j))
      (height (group j)) (width (group j)) (row j) (col j) ↔
    group i = group j ∧
      row i/height (group i) = row j/height (group j) ∧
      col i/width (group i) = col j/width (group j) := by
  constructor
  · intro h
    have hg : group i = group j := by
      by_contra hn
      have hI := selectorLowGroupedTileKey_lt (first := first (group i)) (hRow i) (hCol i)
      have hJ := selectorLowGroupedTileKey_lt (first := first (group j)) (hRow j) (hCol j)
      rcases hGroup (group i) (group j) hn with hDisj | hDisj
      · have hLower : first (group j) ≤
          selectorLowGroupedTileKey (first (group j)) (colTiles (group j))
            (height (group j)) (width (group j)) (row j) (col j) := by
          unfold selectorLowGroupedTileKey
          exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
        omega
      · have hLower : first (group i) ≤
          selectorLowGroupedTileKey (first (group i)) (colTiles (group i))
            (height (group i)) (width (group i)) (row i) (col i) := by
          unfold selectorLowGroupedTileKey
          exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
        omega
    have hPos : 0 < colTiles (group i) := Nat.zero_lt_of_lt (hCol i)
    have hCol' := hCol j
    rw [← hg] at h hCol' ⊢
    exact ⟨rfl,(selectorLowGroupedTileKey_same_iff hPos (hCol i) hCol').mp h⟩
  · rintro ⟨hg,hr,hc⟩
    rw [← hg] at hr hc ⊢
    unfold selectorLowGroupedTileKey
    rw [hr,hc]

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileGeometry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLowTileGeometryPrefix (rowTiles colTiles : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, rowTiles i*colTiles i

theorem selectorLowTileGeometryPrefix_succ (rowTiles colTiles : ℕ → ℕ) (j : ℕ) :
    selectorLowTileGeometryPrefix rowTiles colTiles (j+1) =
      selectorLowTileGeometryPrefix rowTiles colTiles j + rowTiles j*colTiles j :=
  Finset.sum_range_succ _ j

theorem selectorLowTileGeometryPrefix_mono (rowTiles colTiles : ℕ → ℕ) :
    Monotone (selectorLowTileGeometryPrefix rowTiles colTiles) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [selectorLowTileGeometryPrefix_succ]
  exact Nat.le_add_right _ _

theorem selectorLowTileGeometryPrefix_apart (rowTiles colTiles : ℕ → ℕ) {i j : ℕ}
    (h : i ≠ j) :
    selectorLowTileGeometryPrefix rowTiles colTiles i+rowTiles i*colTiles i ≤
      selectorLowTileGeometryPrefix rowTiles colTiles j ∨
    selectorLowTileGeometryPrefix rowTiles colTiles j+rowTiles j*colTiles j ≤
      selectorLowTileGeometryPrefix rowTiles colTiles i := by
  rcases lt_or_gt_of_ne h with h | h
  · left
    rw [← selectorLowTileGeometryPrefix_succ]
    exact selectorLowTileGeometryPrefix_mono rowTiles colTiles h
  · right
    rw [← selectorLowTileGeometryPrefix_succ]
    exact selectorLowTileGeometryPrefix_mono rowTiles colTiles h

/-- Convert each group shape `[height,width,rowTiles,colTiles]` into
the live routing geometry `[first,height,width,colTiles]`. The final
prefix is the exact key range of the stable tile sorter. -/
def selectorLowTileGeometryBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 0) ;;
  .while (v 3 <' v 1) (
    .set 5 (v 0 +' k 4 *' v 3) ;;
    .set 6 (v 2 +' k 4 *' v 3) ;;
    .set 7 (M (v 5 +' k 3)) ;;
    .store (v 6) (v 4) ;;
    .store (v 6 +' k 1) (M (v 5)) ;;
    .store (v 6 +' k 2) (M (v 5 +' k 1)) ;;
    .store (v 6 +' k 3) (v 7) ;;
    .set 4 (v 4 +' M (v 5 +' k 2) *' v 7) ;;
    .set 3 (v 3 +' k 1) ;;
    .set 5 (k 0) ;;
    .set 6 (k 0) ;;
    .set 7 (k 0)) ;;
  .set 0 (v 4)

def selectorLowTileGeometryTime (groups : ℕ) : ℕ := 220*groups+50

set_option maxHeartbeats 2200000 in
theorem selectorLowTileGeometry_meets {lim : Limits} {P : Program}
    {d entry source groups dst : ℕ} {μ : ℕ → ℤ}
    (height width rowTiles colTiles : ℕ → ℕ)
    (he : P[entry]? = some selectorLowTileGeometryBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hSource : source+4*groups ≤ lim.space) (hDst : dst+4*groups ≤ lim.space)
    (hSep : Apart source (4*groups) dst (4*groups))
    (hTotal : (selectorLowTileGeometryPrefix rowTiles colTiles groups : ℤ) ≤ lim.word)
    (hWords : ∀ i < groups, (height i : ℤ) ≤ lim.word ∧ (width i : ℤ) ≤ lim.word ∧
      (rowTiles i : ℤ) ≤ lim.word ∧ (colTiles i : ℤ) ≤ lim.word)
    (hInput : ∀ i < groups, Seg μ (source+4*i) [height i,width i,rowTiles i,colTiles i]) :
    Meets lim P entry d [source,groups,dst] μ (selectorLowTileGeometryTime groups)
      (fun ret out => ret = (selectorLowTileGeometryPrefix rowTiles colTiles groups : ℤ) ∧
        (∀ j < groups, Seg out (dst+4*j)
          [selectorLowTileGeometryPrefix rowTiles colTiles j,height j,width j,colTiles j]) ∧
        SameOutside μ out dst (4*groups)) := by
  let pref := selectorLowTileGeometryPrefix rowTiles colTiles
  let W (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+4*i) [pref i,height i,width i,colTiles i]) ∧
    SameOutside μ mem dst (4*groups)
  let Inv (j : ℕ) (σ : State) := σ.loc = frame [source,groups,dst,j,pref j] ∧ W j σ.mem
  have hZero : pref 0 = 0 := by simp [pref,selectorLowTileGeometryPrefix]
  have hBound (j : ℕ) (hj : j ≤ groups) : (pref j : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (selectorLowTileGeometryPrefix_mono rowTiles colTiles hj)).trans hTotal
  apply Meets.of_body he
  unfold selectorLowTileGeometryBody selectorLowTileGeometryTime
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  have hLoop : Ends lim P d
      (.while (v 3 <' v 1) (
        .set 5 (v 0 +' k 4 *' v 3) ;;
        .set 6 (v 2 +' k 4 *' v 3) ;;
        .set 7 (M (v 5 +' k 3)) ;;
        .store (v 6) (v 4) ;;
        .store (v 6 +' k 1) (M (v 5)) ;;
        .store (v 6 +' k 2) (M (v 5 +' k 1)) ;;
        .store (v 6 +' k 3) (v 7) ;;
        .set 4 (v 4 +' M (v 5 +' k 2) *' v 7) ;;
        .set 3 (v 3 +' k 1) ;;
        .set 5 (k 0) ;;
        .set 6 (k 0) ;;
        .set 7 (k 0)))
      ⟨frame [source,groups,dst,0,0],μ⟩ (220*groups+20) (Inv groups) := by
    refine (Ends.while (Q := Inv groups) Inv groups (fun _ => 200) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · exact ⟨by simp [hZero],by simp [W,SameOn.refl]⟩
    · intro j σ hj hInv
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hloc,hVals,hFrame⟩ := hInv
      change loc = frame [source,groups,dst,j,pref j] at hloc
      subst loc
      dsimp only at hVals hFrame
      let src := source+4*j
      let addr := dst+4*j
      let m0 := Function.update mem addr (pref j : ℤ)
      let m1 := Function.update m0 (addr+1) (height j : ℤ)
      let m2 := Function.update m1 (addr+2) (width j : ℤ)
      let m3 := Function.update m2 (addr+3) (colTiles j : ℤ)
      have hSrcFit : src+4 ≤ lim.space := by dsimp [src]; omega
      have hAddrFit : addr+4 ≤ lim.space := by dsimp [addr]; omega
      have hStep : pref (j+1) = pref j+rowTiles j*colTiles j :=
        selectorLowTileGeometryPrefix_succ rowTiles colTiles j
      have hStepZ : (pref (j+1) : ℤ) = (pref j : ℤ)+(rowTiles j : ℤ)*colTiles j := by exact_mod_cast hStep
      have hBoundJ := hBound j (by omega)
      have hBoundNext := hBound (j+1) (by omega)
      have hProd : 0 ≤ (rowTiles j : ℤ)*colTiles j := by positivity
      obtain ⟨hH,hW,hR,hC⟩ := hWords j hj
      have hInputFrame (i : ℕ) (hi : i < 4) : Outside dst (4*groups) (src+i) := by
        unfold Outside Apart at *
        dsimp [src]
        omega
      have hW0 : SameOutside μ m0 dst (4*groups) :=
        hFrame.write (by unfold Outside; dsimp [addr]; omega) _
      have hW1 : SameOutside μ m1 dst (4*groups) :=
        hW0.write (by unfold Outside; dsimp [addr]; omega) _
      have hW2 : SameOutside μ m2 dst (4*groups) :=
        hW1.write (by unfold Outside; dsimp [addr]; omega) _
      have hW3 : SameOutside μ m3 dst (4*groups) :=
        hW2.write (by unfold Outside; dsimp [addr]; omega) _
      have hHeight : m0 src = (height j : ℤ) := by
        simpa using (hW0 _ (hInputFrame 0 (by decide))).trans ((hInput j hj).get (i := 0) (by change 0 < 4; decide))
      have hWidth : m1 (src+1) = (width j : ℤ) :=
        (hW1 _ (hInputFrame 1 (by decide))).trans ((hInput j hj).get (i := 1) (by change 1 < 4; decide))
      have hRows : m3 (src+2) = (rowTiles j : ℤ) :=
        (hW3 _ (hInputFrame 2 (by decide))).trans ((hInput j hj).get (i := 2) (by change 2 < 4; decide))
      have hCols : mem (src+3) = (colTiles j : ℤ) :=
        (hFrame _ (hInputFrame 3 (by decide))).trans ((hInput j hj).get (i := 3) (by change 3 < 4; decide))
      have hSrcZ (i : ℤ) (hi : 0 ≤ i) : ((src : ℤ)+i).toNat = src+i.toNat := by omega
      refine ⟨by light_side,by light_side,?_⟩
      light_set (src : ℤ) using src,Nat.cast_add,Nat.cast_mul
      light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
      light_set (colTiles j : ℤ) using hCols,hSrcZ _ (by decide : (0 : ℤ) ≤ 3)
      light_store addr (pref j : ℤ)
      light_store (addr+1) (height j : ℤ) using hHeight,m0
      light_store (addr+2) (width j : ℤ) using hWidth,m1,m0,hSrcZ _ (by decide : (0 : ℤ) ≤ 1)
      light_store (addr+3) (colTiles j : ℤ)
      light_set (pref (j+1) : ℤ) using hStepZ,hRows,m3,m2,m1,m0,hSrcZ _ (by decide : (0 : ℤ) ≤ 2)
      light_set ((j+1 : ℕ) : ℤ)
      light_set (0 : ℤ)
      light_set (0 : ℤ)
      light_set (0 : ℤ)
      refine ⟨?_,?_,hW3⟩
      · have h := frame_append_zeros [↑source,↑groups,↑dst,(j : ℤ)+1,↑(pref (j+1))] 3
        simpa [setLocal,Nat.cast_add] using h
      · intro i hi x hx
        change x < 4 at hx
        change m3 (dst+4*i+x) = _
        by_cases hEq : i = j
        · subst i
          interval_cases x <;> simp [addr,m0,m1,m2,m3]
        · have hi' : i < j := by omega
          have ht : dst+4*i+x < addr := by dsimp [addr]; omega
          dsimp [m3,m2,m1,m0]
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact hVals i hi' x hx
    · intro σ hσ
      have hloc := hσ.1
      change σ.loc = _ at hloc
      exact ⟨by light_side [hloc],by light_side [hloc],hσ⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ hσ
  obtain ⟨hloc,hRows,hFrame⟩ := hσ
  have hf := hBound groups le_rfl
  rcases σ with ⟨loc,mem⟩
  change loc = frame [source,groups,dst,groups,pref groups] at hloc
  subst loc
  exact Ends.setTo (pref groups : ℤ) ⟨rfl,hRows,hFrame⟩ (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileExtents` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Compute both ceil-divided tile counts for the group's chosen shape;
the result can feed the shared tile geometry prefix pass. -/
def selectorLowTileExtentsBody (pDiv : ℕ) : Stmt :=
  .set 9 (v 2 -' k 1) ;;
  .set 10 (v 3 -' k 1) ;;
  .call pDiv [v 0 +' v 9,v 2,v 4,v 5,v 6,v 7] 11 ;;
  .call pDiv [v 1 +' v 10,v 3,v 4,v 5,v 6,v 7] 12 ;;
  .store (v 8) (v 2) ;;
  .store (v 8 +' k 1) (v 3) ;;
  .store (v 8 +' k 2) (v 11) ;;
  .store (v 8 +' k 3) (v 12) ;;
  .set 0 (k 0)

def selectorLowTileExtentsTime (rows cols height width bits : ℕ) : ℕ :=
  selectorNatDivmodTime (rows+(height-1)) height bits+
    selectorNatDivmodTime (cols+(width-1)) width bits+180

set_option maxHeartbeats 1600000 in
theorem selectorLowTileExtents_meets {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rows cols height width fr powers bits tmp dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowTileExtentsBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hSmall : (3 : ℤ) ≤ lim.word)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : rows+(height-1) ≤ V) (hc : cols+(width-1) ≤ V)
    (hrBits : (rows ⌈/⌉ height) < 2^bits) (hcBits : (cols ⌈/⌉ width) < 2^bits)
    (hhWord : (height : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp)
    (hDst : dst+4 ≤ fr) :
    Meets lim P entry d [rows,cols,height,width,fr,powers,bits,tmp,dst] μ
      (selectorLowTileExtentsTime rows cols height width bits)
      (fun ret out => ret = 0 ∧ Seg out dst [height,width,((rows ⌈/⌉ height : ℕ) : ℤ),((cols ⌈/⌉ width : ℕ) : ℤ)] ∧
        ∀ i < fr, i ≠ tmp → Outside dst 4 i → out i = μ i) := by
  have hWord := hHeight.word
  have hSpace := hHeight.space
  have hFree := hHeight.free
  have hWidthWord := hWidth.word
  have hH := hHeight.mod_pos
  have hW := hWidth.mod_pos
  have hR : rows ⌈/⌉ height = (rows+(height-1))/height := by rw [Nat.ceilDiv_eq_add_pred_div,show rows+height-1 = rows+(height-1) by omega]
  have hC : cols ⌈/⌉ width = (cols+(width-1))/width := by rw [Nat.ceilDiv_eq_add_pred_div,show cols+width-1 = cols+(width-1) by omega]
  have hrSub : ((height-1 : ℕ) : ℤ) = (height : ℤ)-1 := by omega
  have hcSub : ((width-1 : ℕ) : ℤ) = (width : ℤ)-1 := by omega
  have hQuotR := Nat.div_le_self (rows+(height-1)) height
  have hQuotC := Nat.div_le_self (cols+(width-1)) width
  have hRRun := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hHeight hr (by simpa [← hR] using hrBits) hhWord hPowers hPowerEnd hTmp
  apply Meets.of_body he
  unfold selectorLowTileExtentsBody selectorLowTileExtentsTime
  light_set ((height-1 : ℕ) : ℤ) using hrSub
  light_set ((width-1 : ℕ) : ℤ) using hcSub
  light_call hRRun using Nat.cast_add,hrSub with rq mid hRPost
  obtain ⟨rfl,_,hKeep⟩ := hRPost
  have hPowM : Seg mid powers (powList 2 bits) := by
    apply hPowers.congr
    intro j hj
    rw [length_powList] at hj
    exact hKeep _ (by omega) (by unfold Outside at hSep; omega)
  have hCRun := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hWidth hc (by simpa [← hC] using hcBits) hwWord hPowM hPowerEnd hTmp
  light_call hCRun using Nat.cast_add,hcSub with cq ready hCPost
  obtain ⟨rfl,_,hKeep'⟩ := hCPost
  have hRLe : (rows ⌈/⌉ height) ≤ V := by rw [hR]; omega
  have hCLe : (cols ⌈/⌉ width) ≤ V := by rw [hC]; omega
  light_store dst (height : ℤ)
  light_store (dst+1) (width : ℤ)
  light_store (dst+2) ((rows ⌈/⌉ height : ℕ) : ℤ) using hR,Nat.cast_add
  light_store (dst+3) ((cols ⌈/⌉ width : ℕ) : ℤ) using hC,Nat.cast_add
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro j hj
    change j < 4 at hj
    dsimp only
    interval_cases j <;> simp
  · intro i hi ht ho
    have hf : SameOutside ready ready dst 4 := SameOn.refl
    have hh := (((hf.write (b := dst) (by unfold Outside; omega) (height : ℤ)).write
      (b := dst+1) (by unfold Outside; omega) (width : ℤ)).write
      (b := dst+2) (by unfold Outside; omega) ((rows ⌈/⌉ height : ℕ) : ℤ)).write
      (b := dst+3) (by unfold Outside; omega) ((cols ⌈/⌉ width : ℕ) : ℤ)
    exact (hh i ho).trans ((hKeep' i hi ht).trans (hKeep i hi ht))

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileGeometryBuild` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A geometry job loads the live shape row `[rows,cols,height,width]`.
Its shared context is `[shapes,fr,powers,bits,tmp]`. -/
def selectorLowTileExtentsJobBody (pExtents : ℕ) : Stmt :=
  .set 3 (M (v 0) +' k 4 *' v 1) ;;
  .call pExtents [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),
    M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),M (v 0 +' k 4),v 2] 0

def selectorLowTileExtentsJobTime (rows cols height width bits : ℕ) : ℕ :=
  selectorLowTileExtentsTime rows cols height width bits+130

set_option maxHeartbeats 1800000 in
theorem selectorLowTileExtentsJob_meets {lim : Limits} {P : Program}
    {d entry pExtents pDiv pMod pQuot ctx j shapes rows cols height width fr powers bits tmp dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowTileExtentsJobBody pExtents))
    (hExtents : P[pExtents]? = some (selectorLowTileExtentsBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hSmall : (4 : ℤ) ≤ lim.word)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : rows+(height-1) ≤ V) (hc : cols+(width-1) ≤ V)
    (hrBits : rows ⌈/⌉ height < 2^bits) (hcBits : cols ⌈/⌉ width < 2^bits)
    (hhWord : (height : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hDst : dst+4 ≤ fr)
    (hCtxFit : ctx+5 ≤ lim.space) (hShapesFit : shapes+4*j+4 ≤ lim.space)
    (hCtx : Seg μ ctx [shapes,fr,powers,bits,tmp])
    (hShape : Seg μ (shapes+4*j) [rows,cols,height,width]) :
    Meets lim P entry d [ctx,j,dst] μ (selectorLowTileExtentsJobTime rows cols height width bits)
      (fun ret out => ret = 0 ∧ Seg out dst
        [height,width,((rows ⌈/⌉ height : ℕ) : ℤ),((cols ⌈/⌉ width : ℕ) : ℤ)] ∧
        ∀ i < fr, i ≠ tmp → Outside dst 4 i → out i = μ i) := by
  let addr := shapes+4*j
  have hWord := hHeight.word
  have hWord' := hWidth.word
  have hFree := hHeight.free
  have hSpace := hHeight.space
  have h0 : μ ctx = (shapes : ℤ) := by simpa using hCtx.get (i := 0) (by change 0 < 5; decide)
  have h1 : μ (ctx+1) = (fr : ℤ) := hCtx.get (i := 1) (by change 1 < 5; decide)
  have h2 : μ (ctx+2) = (powers : ℤ) := hCtx.get (i := 2) (by change 2 < 5; decide)
  have h3 : μ (ctx+3) = (bits : ℤ) := hCtx.get (i := 3) (by change 3 < 5; decide)
  have h4 : μ (ctx+4) = (tmp : ℤ) := hCtx.get (i := 4) (by change 4 < 5; decide)
  have hS0 : μ addr = (rows : ℤ) := by
    simpa [addr] using hShape.get (i := 0) (by change 0 < 4; decide)
  have hS1 : μ (addr+1) = (cols : ℤ) := hShape.get (i := 1) (by change 1 < 4; decide)
  have hS2 : μ (addr+2) = (height : ℤ) := hShape.get (i := 2) (by change 2 < 4; decide)
  have hS3 : μ (addr+3) = (width : ℤ) := hShape.get (i := 3) (by change 3 < 4; decide)
  have hx (i : ℤ) (hi : 0 ≤ i) : ((ctx : ℤ)+i).toNat = ctx+i.toNat := by omega
  have hy (i : ℤ) (hi : 0 ≤ i) : ((addr : ℤ)+i).toNat = addr+i.toNat := by omega
  have hMult : ((4*j : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowTileExtents_meets (d := d+1) hExtents hDiv hMod hQuot (by omega)
    (by omega) hHeight hWidth hr hc hrBits hcBits hhWord hwWord hPowers hPowerEnd hTmp hSep hDst
  apply Meets.of_body he
  unfold selectorLowTileExtentsJobBody selectorLowTileExtentsJobTime
  light_set (addr : ℤ) using h0,addr,Nat.cast_add,Nat.cast_mul
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [h1,h2,h3,h4,hS0,hS1,hS2,hS3,hx _ (by decide : (0 : ℤ) ≤ 1),
      hx _ (by decide : (0 : ℤ) ≤ 2),hx _ (by decide : (0 : ℤ) ≤ 3),hx _ (by decide : (0 : ℤ) ≤ 4),
      hy _ (by decide : (0 : ℤ) ≤ 1),hy _ (by decide : (0 : ℤ) ≤ 2),hy _ (by decide : (0 : ℤ) ≤ 3)])
    (by omega) (by light_time)

def selectorLowTileExtentsSweepTime (rows cols height width : ℕ → ℕ) (groups bits : ℕ) : ℕ :=
  (∑ j ∈ Finset.range groups, (selectorLowTileExtentsJobTime (rows j) (cols j) (height j) (width j) bits+55))+5

set_option maxHeartbeats 2400000 in
/-- Execute the native extent jobs in the same group order as the
shape source. Each call reuses the same remainder cell. -/
theorem selectorLowTileExtentsSweep_meets {lim : Limits} {P : Program}
    {d entry pJob pExtents pDiv pMod pQuot ctx dst groups shapes fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ}
    (rows cols height width : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowTileExtentsJobBody pExtents))
    (hExtents : P[pExtents]? = some (selectorLowTileExtentsBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hSmall : (4 : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hHeight : ∀ j < groups, Emod.Pre lim (height j) V fr)
    (hWidth : ∀ j < groups, Emod.Pre lim (width j) V fr)
    (hr : ∀ j < groups, rows j+(height j-1) ≤ V)
    (hc : ∀ j < groups, cols j+(width j-1) ≤ V)
    (hrBits : ∀ j < groups, rows j ⌈/⌉ height j < 2^bits)
    (hcBits : ∀ j < groups, cols j ⌈/⌉ width j < 2^bits)
    (hhWord : ∀ j < groups, (height j : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hwWord : ∀ j < groups, (width j : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hTmpDst : Outside dst (4*groups) tmp)
    (hCtxFit : ctx+5 ≤ fr) (hShapesFit : shapes+4*groups ≤ fr) (hDst : dst+4*groups ≤ fr)
    (hCtxTmp : Outside ctx 5 tmp) (hShapeTmp : Outside shapes (4*groups) tmp)
    (hCtxDst : Apart ctx 5 dst (4*groups)) (hShapeDst : Apart shapes (4*groups) dst (4*groups))
    (hPowerDst : Apart powers bits dst (4*groups))
    (hCtx : Seg μ ctx [shapes,fr,powers,bits,tmp])
    (hShape : ∀ j < groups, Seg μ (shapes+4*j) [rows j,cols j,height j,width j]) :
    Meets lim P entry d [ctx,dst,groups,4,0] μ
      (selectorLowTileExtentsSweepTime rows cols height width groups bits)
      (fun _ out => (∀ j < groups, Seg out (dst+4*j)
        [height j,width j,((rows j ⌈/⌉ height j : ℕ) : ℤ),((cols j ⌈/⌉ width j : ℕ) : ℤ)]) ∧
        ∀ i < fr, i ≠ tmp → Outside dst (4*groups) i → out i = μ i) := by
  let keep := fun i => i < fr ∧ i ≠ tmp ∧ Outside dst (4*groups) i
  let fuel := fun j => selectorLowTileExtentsJobTime (rows j) (cols j) (height j) (width j) bits
  let words := fun j => ([height j,width j,
    ((rows j ⌈/⌉ height j : ℕ) : ℤ),((cols j ⌈/⌉ width j : ℕ) : ℤ)] : List ℤ)
  unfold selectorLowTileExtentsSweepTime
  refine (selectorLowOuterBlocks_meets (base := dst) (width := 4)
    (fun j i => (words j)[i]!) keep fuel he (by omega) (by omega) (by omega)
    (by rw [Nat.mul_comm]; omega) (by omega) ?_).mono le_rfl ?_
  · intro j hj mid hKeep
    have hp : Seg mid powers (powList 2 bits) := by
      apply hPowers.congr
      intro i hi
      rw [length_powList] at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hc' : Seg mid ctx [shapes,fr,powers,bits,tmp] := by
      apply hCtx.congr
      intro i hi
      change i < 5 at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hg : Seg mid (shapes+4*j) [rows j,cols j,height j,width j] := by
      apply (hShape j hj).congr
      intro i hi
      change i < 4 at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hRun := selectorLowTileExtentsJob_meets (d := d+1) (dst := dst+j*4) (j := j)
      hJob hExtents hDiv hMod hQuot (by omega) hSmall (hHeight j hj) (hWidth j hj) (hr j hj) (hc j hj)
      (hrBits j hj) (hcBits j hj) (hhWord j hj) (hwWord j hj) hp hPowerEnd hTmp hSep
      (by omega) (by omega) (by omega) hc' hg
    refine hRun.mono le_rfl ?_
    intro _ out h
    refine ⟨?_,?_⟩
    · intro i hi
      have hi' : i < (words j).length := hi
      rw [getElem!_pos (words j) i hi']
      exact h.2.1 i hi'
    · intro i hi
      rcases hi with ⟨hF,hT,hD⟩ | ⟨hLo,hHi⟩
      · exact h.2.2 i hF hT (by unfold Outside at hD; omega)
      · exact h.2.2 i (by omega) (by unfold Outside at hTmpDst; omega) (by unfold Outside; omega)
  · intro _ out h
    refine ⟨?_,fun i hi ht ho => h.2 i ⟨hi,ht,ho⟩⟩
    intro j hj i hi
    have hi' : i < 4 := hi
    have h := h.1 j hj i hi'
    rw [getElem!_pos (words j) i hi,Nat.mul_comm j 4] at h
    exact h

/-- Compute each live shape's tile counts, then prefix them into one
disjoint tile key range per group. Return the total bucket count. -/
def selectorLowTileGeometryBuildBody (pExtentsSweep pGeometry : ℕ) : Stmt :=
  .call pExtentsSweep [v 0,v 1,v 2,k 4,k 0] 4 ;;
  .call pGeometry [v 1,v 2,v 3] 0

/-- Compose the checked native group sweep and geometry-prefix pass.
Only the extent scratch, remainder cell and geometry table may change
inside the protected heap range. -/
theorem selectorLowTileGeometryBuild_meets {lim : Limits} {P : Program}
    {d entry pExtentsSweep pGeometry ctx extent geometry groups fr tmp bits : ℕ} {μ : ℕ → ℤ}
    (rows cols height width : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowTileGeometryBuildBody pExtentsSweep pGeometry))
    (hGeometry : P[pGeometry]? = some selectorLowTileGeometryBody)
    (hDepth : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (_hCtx : ctx ≤ lim.space)
    (hExtent : extent+4*groups ≤ fr) (hFr : fr ≤ lim.space) (hGeo : geometry+4*groups ≤ lim.space)
    (hSep : Apart extent (4*groups) geometry (4*groups))
    (hTotal : (selectorLowTileGeometryPrefix (fun j => rows j ⌈/⌉ height j)
      (fun j => cols j ⌈/⌉ width j) groups : ℤ) ≤ lim.word)
    (hWords : ∀ j < groups, (height j : ℤ) ≤ lim.word ∧ (width j : ℤ) ≤ lim.word ∧
      ((rows j ⌈/⌉ height j : ℕ) : ℤ) ≤ lim.word ∧
      ((cols j ⌈/⌉ width j : ℕ) : ℤ) ≤ lim.word)
    (hSweep : Meets lim P pExtentsSweep (d+1) [ctx,extent,groups,4,0] μ
      (selectorLowTileExtentsSweepTime rows cols height width groups bits)
      (fun _ out => (∀ j < groups, Seg out (extent+4*j)
        [height j,width j,((rows j ⌈/⌉ height j : ℕ) : ℤ),((cols j ⌈/⌉ width j : ℕ) : ℤ)]) ∧
        ∀ i < fr, i ≠ tmp → Outside extent (4*groups) i → out i = μ i)) :
    let first := selectorLowTileGeometryPrefix (fun j => rows j ⌈/⌉ height j) (fun j => cols j ⌈/⌉ width j)
    Meets lim P entry d [ctx,extent,groups,geometry] μ
      (selectorLowTileExtentsSweepTime rows cols height width groups bits+selectorLowTileGeometryTime groups+70)
      (fun ret out => ret = (first groups : ℤ) ∧
        (∀ j < groups, Seg out (geometry+4*j)
          [first j,height j,width j,((cols j ⌈/⌉ width j : ℕ) : ℤ)]) ∧
        ∀ i < fr, i ≠ tmp → Outside extent (4*groups) i → Outside geometry (4*groups) i → out i = μ i) := by
  intro first
  apply Meets.of_body he
  unfold selectorLowTileGeometryBuildBody
  light_call hSweep with scratch mid hPost
  have hBuild := selectorLowTileGeometry_meets (d := d+1) (μ := mid)
    height width (fun j => rows j ⌈/⌉ height j) (fun j => cols j ⌈/⌉ width j) hGeometry
    hw hSmall (hExtent.trans hFr) hGeo hSep hTotal hWords hPost.1
  refine Ends.callTo hBuild ?_ (by light_side) hDepth (by light_time)
  intro _ out h
  exact ⟨h.1,h.2.1,fun i hi ht he hg => (h.2.2 i hg).trans (hPost.2 i hi ht he)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileGeometrySort` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Use the native geometry builder's returned bucket count directly in
the stable tile sorter. Return that count to the dispatcher. -/
def selectorLowTileGeometrySortBody (pBuild pSchedule : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3] 10 ;;
  .call pSchedule [v 4,v 5,v 6,v 7,v 8,v 10,v 9] 11 ;;
  .set 0 (v 10)

def selectorLowTileGeometryFirst (rows cols height width : ℕ → ℕ) : ℕ → ℕ :=
  selectorLowTileGeometryPrefix (fun j => rows j ⌈/⌉ height j) (fun j => cols j ⌈/⌉ width j)

def selectorLowTileGeometryKey (rows cols height width group row col : ℕ → ℕ) (i : ℕ) : ℕ :=
  selectorLowGroupedTileKey (selectorLowTileGeometryFirst rows cols height width (group i))
    (cols (group i) ⌈/⌉ width (group i)) (height (group i)) (width (group i)) (row i) (col i)

set_option maxHeartbeats 1800000 in
theorem selectorLowTileGeometrySort_meets {lim : Limits} {P : Program}
    {d entry pBuild pSchedule pKeys pBuckets pSort geoCtx extent groups geometry keyCtx key n src ids ptr
      protect buildTime keyTime : ℕ} {μ : ℕ → ℤ}
    (rows cols height width group row col : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowTileGeometrySortBody pBuild pSchedule))
    (hSchedule : P[pSchedule]? = some (selectorLowGroupedTileBucketScheduleBody pKeys pBuckets))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hCtx : geoCtx ≤ lim.space ∧ keyCtx ≤ lim.space)
    (hGeometry : extent+4*groups ≤ lim.space ∧ geometry+4*groups ≤ lim.space)
    (hKey : key+n ≤ lim.space) (hSource : src+n ≤ lim.space) (hIds : ids+n ≤ lim.space)
    (hGroup : ∀ i < n, group i < groups)
    (hRow : ∀ i < n, row i < rows (group i)) (hCol : ∀ i < n, col i < cols (group i))
    (hHeight : ∀ i < n, 0 < height (group i)) (hWidth : ∀ i < n, 0 < width (group i))
    (hPS : protect ≤ src) (hPI : protect ≤ ids) (hPP : protect ≤ ptr)
    (hSrcIds : Apart src n ids n) (hSrcKey : Apart src n key n) (hIdsKey : Apart ids n key n)
    (hTables : let first := selectorLowTileGeometryFirst rows cols height width
      ptr+(first groups+1) ≤ lim.space ∧
      Apart src n ptr (first groups+1) ∧ Apart ids n ptr (first groups+1) ∧ Apart key n ptr (first groups+1))
    (hBuild : let first := selectorLowTileGeometryFirst rows cols height width
      Meets lim P pBuild (d+1) [geoCtx,extent,groups,geometry] μ buildTime (fun ret out =>
        ret = (first groups : ℤ) ∧ Kept μ out protect ∧
        ∀ j < groups, Seg out (geometry+4*j) [first j,height j,width j,((cols j ⌈/⌉ width j : ℕ) : ℤ)]))
    (hKeyBuild : ∀ mid, (∀ j < groups, Seg mid (geometry+4*j)
          [selectorLowTileGeometryFirst rows cols height width j,height j,width j,((cols j ⌈/⌉ width j : ℕ) : ℤ)]) →
        Kept μ mid protect →
        Meets lim P pKeys (d+2) [keyCtx,key,n,1,0] mid keyTime (fun _ out =>
          (∀ i < n, out (key+i) = (selectorLowTileGeometryKey rows cols height width group row col i : ℤ)) ∧
          Kept mid out protect)) :
    let first := selectorLowTileGeometryFirst rows cols height width
    let keyOf := selectorLowTileGeometryKey rows cols height width group row col
    Meets lim P entry d [geoCtx,extent,groups,geometry,keyCtx,key,n,src,ids,ptr] μ
      (buildTime+keyTime+13*n+countSortTime n (first groups)+190) (fun ret out =>
        ret = (first groups : ℤ) ∧
        (∀ i < n, out (ids+sortPos keyOf n i) = (i : ℤ)) ∧
        (∀ t ≤ first groups, out (ptr+t) = (cntLt keyOf t n : ℤ)) ∧
        (∀ i < n, out (key+i) = (keyOf i : ℤ)) ∧ Kept μ out protect) := by
  intro first keyOf
  obtain ⟨hPtr,hSrcPtr,hIdsPtr,hKeyPtr⟩ := hTables
  have hKeys (i : ℕ) (hi : i < n) : keyOf i < first groups := by
    have hR : row i/height (group i) < rows (group i) ⌈/⌉ height (group i) :=
      (Nat.div_lt_iff_lt_mul (hHeight i hi)).mpr
        ((hRow i hi).trans_le (Nat.le_ceilDiv_mul (hHeight i hi)))
    have hC : col i/width (group i) < cols (group i) ⌈/⌉ width (group i) :=
      (Nat.div_lt_iff_lt_mul (hWidth i hi)).mpr
        ((hCol i hi).trans_le (Nat.le_ceilDiv_mul (hWidth i hi)))
    have hStep := selectorLowTileGeometryPrefix_succ
      (fun j => rows j ⌈/⌉ height j) (fun j => cols j ⌈/⌉ width j) (group i)
    change first (group i+1) = first (group i) +
      (rows (group i) ⌈/⌉ height (group i))*(cols (group i) ⌈/⌉ width (group i)) at hStep
    refine (selectorLowGroupedTileKey_lt hR hC).trans_le ?_
    rw [← hStep]
    exact selectorLowTileGeometryPrefix_mono _ _ (hGroup i hi)
  have hCount : (first groups : ℤ) ≤ lim.word := by
    change ptr+(first groups+1) ≤ lim.space at hPtr
    omega
  have hCount' : (selectorLowTileGeometryFirst rows cols height width groups : ℤ) ≤ lim.word := hCount
  have hGroups : (groups : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowTileGeometrySortBody
  light_call hBuild with total mid hBuilt
  obtain ⟨rfl,hKeep,hGeo⟩ := hBuilt
  have hRun := selectorLowGroupedTileBucketSchedule_meets (d := d+1)
    (buckets := selectorLowTileGeometryFirst rows cols height width groups)
    keyOf hSchedule hBuckets hSort (by omega) hSpace hOne hCtx.2 hKey hKeys hSource hIds hPtr
    hSrcIds hSrcKey hSrcPtr hIdsKey hIdsPtr hKeyPtr hPS hPI hPP (hKeyBuild mid hGeo hKeep)
  light_call hRun using first with ret out hSorted
  exact Ends.setTo _ ⟨rfl,hSorted.1,hSorted.2.1,hSorted.2.2.1,
    fun i hi => (hSorted.2.2.2 i hi).trans (hKeep i hi)⟩ (by light_side [first]) (by light_time [first])

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRouteRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Project one live tile's packed five-word records
`[localRow,localCol,copy,side,degree]` into the dispatcher ABI. The
result ID is derived from the ragged interval and the read offset from
the paired-radix inverse map. -/
def selectorLowGroupedRouteBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (v 1 +' k 5 *' v 7) ;;
    .set 9 (M (v 8)) ;;
    .set 10 (M (v 8 +' k 1)) ;;
    .set 11 (M (v 2 +' (k 2 *' M (v 8 +' k 2) +' M (v 8 +' k 3))) +' M (v 8 +' k 4)) ;;
    .store (v 3 +' v 7) (v 11) ;;
    .store (v 4 +' v 11) (M (v 5 +' (v 9 *' v 6 +' v 10)))) ;;
  .set 0 (v 0)

def selectorLowGroupedRouteTime (count : ℕ) : ℕ := 160*count+25

set_option maxHeartbeats 2000000 in
theorem selectorLowGroupedRoute_meets {lim : Limits} {P : Program}
    {d entry count records starts ids offsets inverse a b n copies capacity : ℕ} {μ : ℕ → ℤ}
    (len copy degree : ℕ → ℕ) (side : ℕ → Bool)
    (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (he : P[entry]? = some selectorLowGroupedRouteBody)
    (ha : 0 < a) (hb : 0 < b) (hw : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (5 : ℤ) ≤ lim.word)
    (hRecords : records+5*count ≤ lim.space) (hStarts : starts+2*copies ≤ lim.space)
    (hIds : ids+count ≤ lim.space) (hOffsets : offsets+capacity ≤ lim.space)
    (hInverse : inverse+(a*b)^n ≤ lim.space)
    (hCap : selectorLowRaggedPrefix len copies ≤ capacity)
    (hRI : Apart records (5*count) ids count) (hRO : Apart records (5*count) offsets capacity)
    (hSI : Apart starts (2*copies) ids count) (hSO : Apart starts (2*copies) offsets capacity)
    (hVI : Apart inverse ((a*b)^n) ids count) (hVO : Apart inverse ((a*b)^n) offsets capacity)
    (hIO : Apart ids count offsets capacity)
    (hCopy : ∀ j < count, copy j < copies)
    (hLive : ∀ j < count, degree j < len (copy j))
    (hUnique : ∀ i < count, ∀ j < count,
      copy i = copy j → side i = side j → degree i = degree j → i = j)
    (hInput : ∀ j < count,
      Seg μ (records+5*j) [(rowOf j).val,(colOf j).val,copy j,
        ((if side j then 1 else 0 : ℕ) : ℤ),degree j])
    (hBegin : ∀ c < copies,
      μ (starts+2*c) = (selectorLowRaggedPrefix len c : ℤ) ∧
      μ (starts+2*c+1) = ((selectorLowRaggedPrefix len c+len c : ℕ) : ℤ))
    (hInv : ∀ word : Fin n → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val) :
    let target := fun j => selectorLowRaggedTarget len (copy j) (side j) (degree j)
    Meets lim P entry d [count,records,starts,ids,offsets,inverse,b^n] μ
      (selectorLowGroupedRouteTime count)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ j < count, out (ids+j) = (target j : ℤ) ∧
          out (offsets+target j) = ((selectorTensorOutputRank (rowOf j) (colOf j)).val : ℤ)) ∧
        SameOutside2 μ out ids count offsets capacity) := by
  intro target
  let result (j : ℕ) : ℤ := (selectorTensorOutputRank (rowOf j) (colOf j)).val
  let Inv (s : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < s, mem (ids+j) = (target j : ℤ) ∧ mem (offsets+target j) = result j) ∧
    SameOutside2 μ mem ids count offsets capacity
  have hColumn : b^n ≤ (a*b)^n := by rw [mul_pow]; exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  have hRow : a^n ≤ (a*b)^n := by rw [mul_pow]; exact Nat.le_mul_of_pos_right _ (pow_pos hb _)
  have hTarget (j : ℕ) (hj : j < count) : target j < capacity :=
    (selectorLowRaggedTarget_lt_end len (copy j) (side j) (hLive j hj)).trans_le
      ((selectorLowRaggedPrefix_mono len (by have := hCopy j hj; omega)).trans hCap)
  have hInj (i j : ℕ) (hi : i < count) (hj : j < count) (heq : target i = target j) : i = j := by
    obtain ⟨hc,hs,hd⟩ := selectorLowRaggedTarget_inj len (hLive i hi) (hLive j hj) heq
    exact hUnique i hi j hj hc hs hd
  apply Meets.of_body he
  unfold selectorLowGroupedRouteBody selectorLowGroupedRouteTime
  refine Ends.next (160*count+15)
    (Ends.forScratch [8,9,10,11] Inv count 145
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj h
    obtain ⟨hWritten,hFrame⟩ := h
    let addr := records+5*j
    let bit : ℕ := if side j then 1 else 0
    let ix := (rowOf j).val*b^n+(colOf j).val
    let start := selectorLowRaggedPrefix len (copy j)+(if side j then len (copy j) else 0)
    have hBit : bit ≤ 1 := by dsimp [bit]; split <;> omega
    have hCopyJ := hCopy j hj
    have hTargetJ := hTarget j hj
    have hRecEnd : addr+5 ≤ lim.space := by dsimp [addr]; omega
    have hRead (i : ℕ) (hi : i < 5) : mem (addr+i) = μ (addr+i) :=
      hFrame _ (by unfold Outside Apart at *; dsimp [addr]; omega)
    have h0 : mem addr = ((rowOf j).val : ℤ) := by
      simpa [addr] using (hRead 0 (by decide)).trans ((hInput j hj).get (i := 0) (by change 0 < 5; decide))
    have h1 : mem (addr+1) = ((colOf j).val : ℤ) :=
      (hRead 1 (by decide)).trans ((hInput j hj).get (i := 1) (by change 1 < 5; decide))
    have h2 : mem (addr+2) = (copy j : ℤ) :=
      (hRead 2 (by decide)).trans ((hInput j hj).get (i := 2) (by change 2 < 5; decide))
    have h3 : mem (addr+3) = (bit : ℤ) :=
      (hRead 3 (by decide)).trans ((hInput j hj).get (i := 3) (by change 3 < 5; decide))
    have h4 : mem (addr+4) = (degree j : ℤ) :=
      (hRead 4 (by decide)).trans ((hInput j hj).get (i := 4) (by change 4 < 5; decide))
    have hStart : mem (starts+(2*copy j+bit)) = (start : ℤ) := by
      rw [hFrame _ (by unfold Outside Apart at *; omega)]
      have hv := hBegin (copy j) hCopyJ
      cases hs : side j
      · simpa [bit,start,hs] using hv.1
      · simpa [bit,start,hs,Nat.add_assoc] using hv.2
    have hStartAddr : ((starts : ℤ)+(2*(copy j : ℤ)+(bit : ℤ))).toNat = starts+(2*copy j+bit) := by omega
    have hRecAddr (v : ℤ) (hV : 0 ≤ v) : ((addr : ℤ)+v).toNat = addr+v.toNat := by omega
    have hTargetEq : (target j : ℤ) = (start : ℤ)+(degree j : ℤ) := by simp [target,selectorLowRaggedTarget,start,Nat.cast_add]
    have hIx : ix < (a*b)^n := by
      rw [mul_pow]
      have h := Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt (rowOf j).isLt)
      rw [Nat.succ_mul] at h
      have := (colOf j).isLt
      dsimp [ix]
      omega
    have hIxEq : ((rowOf j).val : ℤ)*(b : ℤ)^n+(colOf j).val = (ix : ℤ) := by
      simp [ix,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have hIxProd : ((rowOf j).val : ℤ)*(b : ℤ)^n ≤ lim.word := by
      rw [← Nat.cast_pow,← Nat.cast_mul]
      dsimp [ix] at hIx
      omega
    have hIxPos : 0 ≤ ((rowOf j).val : ℤ)*(b : ℤ)^n := by positivity
    have hResult := (selectorTensorOutputRank (rowOf j) (colOf j)).isLt
    have hRowJ := (rowOf j).isLt
    have hColJ := (colOf j).isLt
    have hIxAddr : ((inverse : ℤ)+((rowOf j).val*(b : ℤ)^n+(colOf j).val)).toNat = inverse+ix := by
      rw [hIxEq]
      omega
    have hOut : |result j| ≤ lim.word := by dsimp [result]; rw [abs_of_nonneg (by positivity)]; omega
    have hVal : mem (inverse+ix) = result j :=
      (hFrame _ (by unfold Outside Apart at *; omega)).trans (selectorTensorInverseMap_at hInv (rowOf j) (colOf j))
    have hWrite : ids+j ≠ inverse+ix := by unfold Apart at hVI; omega
    have hReadVal : Function.update mem (ids+j) (target j : ℤ) (inverse+ix) = result j := by
      rwa [Function.update_of_ne hWrite.symm]
    have hRecMult : ((5*j : ℕ) : ℤ) ≤ lim.word := by dsimp [addr] at hRecEnd; omega
    light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
    light_set ((rowOf j).val : ℤ) using h0
    light_set ((colOf j).val : ℤ) using h1,hRecAddr _ (by decide : (0 : ℤ) ≤ 1)
    light_set (target j : ℤ) using h2,h3,h4,hStart,hStartAddr,hTargetEq,
      hRecAddr _ (by decide : (0 : ℤ) ≤ 2),hRecAddr _ (by decide : (0 : ℤ) ≤ 3),
      hRecAddr _ (by decide : (0 : ℤ) ≤ 4)
    light_store (ids+j) (target j : ℤ)
    light_store (offsets+target j) (result j) using hReadVal,hIxAddr,hIxEq,Nat.cast_pow
    refine ⟨?_,?_⟩
    · intro k hk
      have hk' : k < count := by omega
      have hTK := hTarget k hk'
      have hSep (i : ℕ) (hi : i < count) (p : ℕ) (hp : p < capacity) :
          ids+i ≠ offsets+p := by unfold Apart at hIO; omega
      dsimp only
      by_cases hEq : k = j
      · subst k
        simp [Function.update_of_ne (hSep j hj (target j) hTargetJ)]
      · obtain ⟨hId,hOff⟩ := hWritten k (by omega)
        have hTI : target k ≠ target j := fun ht => hEq (hInj k j hk' hj ht)
        exact ⟨by rw [Function.update_of_ne (hSep k hk' _ hTargetJ),
            Function.update_of_ne (by omega),hId],
          by rw [Function.update_of_ne (by omega),Function.update_of_ne (hSep j hj _ hTK).symm,hOff]⟩
    · intro z hz
      have hl : z ≠ ids+j := by have h := hz.1; unfold Outside at h; omega
      have hr : z ≠ offsets+target j := by have h := hz.2; unfold Outside at h; omega
      dsimp only
      rw [Function.update_of_ne hr,Function.update_of_ne hl]
      exact hFrame z hz
  · intro loc mem hm
    exact Ends.setTo (count : ℤ) ⟨rfl,hm⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRouteBuild` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Build the output-axis tensor inverse once per tile, then project the
live request records. Ragged interval starts are shared across tiles. -/
def selectorLowGroupedRouteBuildBody (pMap pInv pRoute : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3,k 0,v 5] 12 ;;
  .call pInv [v 4,k 0,v 5,v 6] 12 ;;
  .call pRoute [v 7,v 8,v 9,v 10,v 11,v 6,v 3] 0

def selectorLowGroupedRouteBuildTime (a b n count : ℕ) : ℕ :=
  selectorTensorMapGenerateTime a b n + selectorTensorInverseMapTime ((a*b)^n) +
    selectorLowGroupedRouteTime count + 130

set_option maxHeartbeats 1400000 in
theorem selectorLowGroupedRouteBuild_meets {lim : Limits} {P : Program}
    {d entry pMap pStage pRow pCopy pInv pRoute count records starts ids offsets map inverse a b n copies capacity : ℕ}
    {μ : ℕ → ℤ}
    (len copy degree : ℕ → ℕ) (side : ℕ → Bool) (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (he : P[entry]? = some (selectorLowGroupedRouteBuildBody pMap pInv pRoute))
    (hMap : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopyCode : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInv : P[pInv]? = some selectorTensorInverseMapBody)
    (hRoute : P[pRoute]? = some selectorLowGroupedRouteBody)
    (ha : 0 < a) (hb : 0 < b) (hw : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (5 : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth)
    (hN : (n : ℤ) ≤ lim.word) (hA : (a : ℤ) ≤ lim.word)
    (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hRecords : records+5*count ≤ lim.space) (hStarts : starts+2*copies ≤ lim.space)
    (hIds : ids+count ≤ lim.space) (hOffsets : offsets+capacity ≤ lim.space)
    (hMapFit : map+(a*b)^n ≤ lim.space) (hInverse : inverse+(a*b)^n ≤ lim.space)
    (hCap : selectorLowRaggedPrefix len copies ≤ capacity)
    (hRI : Apart records (5*count) ids count) (hRO : Apart records (5*count) offsets capacity)
    (hSI : Apart starts (2*copies) ids count) (hSO : Apart starts (2*copies) offsets capacity)
    (hVI : Apart inverse ((a*b)^n) ids count) (hVO : Apart inverse ((a*b)^n) offsets capacity)
    (hIO : Apart ids count offsets capacity)
    (hMapInv : Apart inverse ((a*b)^n) map ((a*b)^n))
    (hRMap : Apart records (5*count) map ((a*b)^n))
    (hRInv : Apart records (5*count) inverse ((a*b)^n))
    (hSMap : Apart starts (2*copies) map ((a*b)^n))
    (hSInv : Apart starts (2*copies) inverse ((a*b)^n))
    (hCopy : ∀ j < count, copy j < copies)
    (hLive : ∀ j < count, degree j < len (copy j))
    (hUnique : ∀ i < count, ∀ j < count,
      copy i = copy j → side i = side j → degree i = degree j → i = j)
    (hInput : ∀ j < count,
      Seg μ (records+5*j) [(rowOf j).val,(colOf j).val,copy j,
        ((if side j then 1 else 0 : ℕ) : ℤ),degree j])
    (hBegin : ∀ c < copies,
      μ (starts+2*c) = (selectorLowRaggedPrefix len c : ℤ) ∧
      μ (starts+2*c+1) = ((selectorLowRaggedPrefix len c+len c : ℕ) : ℤ)) :
    let target := fun j => selectorLowRaggedTarget len (copy j) (side j) (degree j)
    Meets lim P entry d [n,a,b,b^n,(a*b)^n,map,inverse,count,records,starts,ids,offsets] μ
      (selectorLowGroupedRouteBuildTime a b n count)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ j < count, out (ids+j) = (target j : ℤ) ∧
          out (offsets+target j) = ((selectorTensorOutputRank (rowOf j) (colOf j)).val : ℤ)) ∧
        ∀ z, Outside map ((a*b)^n) z → Outside inverse ((a*b)^n) z →
          Outside ids count z → Outside offsets capacity z → out z = μ z) := by
  intro target
  have hSource : 0+(a*b)^n ≤ lim.space := by omega
  have hMapRun := selectorTensorMapGenerate_meets (d := d+1) (μ := μ)
    hMap hStage hRow hCopyCode ha hb hN hA hB hMul hMapFit hSource hw (by omega)
  apply Meets.of_body he
  unfold selectorLowGroupedRouteBuildBody selectorLowGroupedRouteBuildTime
  light_call hMapRun with ret mid hMapPost
  have hInvRun := selectorTensorInverseMap_meets (d := d+1) (dst := inverse)
    hInv hMapPost.1 hSource hMapFit hInverse hMapInv hw
  light_call hInvRun with ret2 ready hInvPost
  have hFacts (z : ℕ) (hzM : Outside map ((a*b)^n) z) (hzI : Outside inverse ((a*b)^n) z) :
      ready z = μ z := (hInvPost.2 z hzI).trans (hMapPost.2 z hzM)
  have hInput' (j : ℕ) (hj : j < count) :
      Seg ready (records+5*j) [(rowOf j).val,(colOf j).val,copy j,
        ((if side j then 1 else 0 : ℕ) : ℤ),degree j] := by
    apply (hInput j hj).congr
    intro i hi
    change i < 5 at hi
    apply hFacts <;> unfold Outside Apart at * <;> omega
  have hBegin' (c : ℕ) (hc : c < copies) :
      ready (starts+2*c) = (selectorLowRaggedPrefix len c : ℤ) ∧
      ready (starts+2*c+1) = ((selectorLowRaggedPrefix len c+len c : ℕ) : ℤ) := by
    constructor
    · rw [hFacts _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
      exact (hBegin c hc).1
    · rw [hFacts _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
      exact (hBegin c hc).2
  have hRun := selectorLowGroupedRoute_meets (d := d+1) len copy degree side rowOf colOf hRoute
    ha hb hw hSmall hRecords hStarts hIds hOffsets hInverse hCap hRI hRO hSI hSO hVI hVO hIO
    hCopy hLive hUnique hInput' hBegin' hInvPost.1
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out h
  exact ⟨h.1,h.2.1,fun z hm hv hi ho => (h.2.2 z ⟨hi,ho⟩).trans (hFacts z hm hv)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRouteRecord` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Finish a live full-fold route record after decoding its original
coefficient source rank. The first two cells hold tile-local ranks. -/
def selectorLowGroupedRouteTailBody : Stmt :=
  .store (v 0 +' k 2) (v 1) ;;
  .store (v 0 +' k 3) (v 2) ;;
  .store (v 0 +' k 4) (v 3) ;;
  .set 0 (k 0)

theorem selectorLowGroupedRouteTail_meets {lim : Limits} {P : Program}
    {d entry dst copy side degree : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowGroupedRouteTailBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hFit : dst+5 ≤ lim.space)
    (_hc : (copy : ℤ) ≤ lim.word) (_hs : (side : ℤ) ≤ lim.word) (_hd : (degree : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,copy,side,degree,0] μ 55 (fun ret out =>
      ret = 0 ∧ out (dst+2) = (copy : ℤ) ∧ out (dst+3) = (side : ℤ) ∧
      out (dst+4) = (degree : ℤ) ∧ SameOutside μ out (dst+2) 3) := by
  apply Meets.of_body he
  unfold selectorLowGroupedRouteTailBody
  light_store (dst+2) (copy : ℤ)
  light_store (dst+3) (side : ℤ)
  light_store (dst+4) (degree : ℤ)
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_,?_⟩ (by light_side) (by light_time)
  · simp
  · simp
  · simp
  · exact (((SameOn.refl : SameOutside μ μ (dst+2) 3).write (by unfold Outside; omega) _).write
      (by unfold Outside; omega) _).write (by unfold Outside; omega) _

/-- Derive row and column offsets from the physical tile starts, then
decode the full-fold source rank to finish the packed route row.
ABI: [dst,globalRow,globalCol,rowStart,colStart,rank,span,fr,powers,bits,tmp]. -/
def selectorLowGroupedRouteRecordBody (pDecode : ℕ) : Stmt :=
  .store (v 0) (v 1 -' v 3) ;;
  .store (v 0 +' k 1) (v 2 -' v 4) ;;
  .call pDecode [v 5,v 6,k 1,v 7,v 8,v 9,v 10,v 0] 0

def selectorLowGroupedRouteRecordTime (rank span bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank span bits+selectorNatDivmodTime (rank/span) 2 bits+
    selectorNatDivmodTime (rank%span) 1 bits+270

theorem selectorLowGroupedRouteRecord_meets
    {lim : Limits} {P : Program}
    {d entry pDecode pDiv pTail pMod pQuot dst row col rowStart colStart rank span fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedRouteRecordBody pDecode))
    (hDecode : P[pDecode]? = some (selectorLowCyclicSourceDispatchBody pDiv pTail))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hTail : P[pTail]? = some selectorLowGroupedRouteTailBody)
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hSmall : (4 : ℤ) ≤ lim.word)
    (hSpan : Emod.Pre lim span V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim 1 V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hSpanWord : (span : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hTmpDst : Outside dst 5 tmp)
    (hFit : dst+5 ≤ fr) (hPowDst : Apart powers bits dst 5)
    (hRow : rowStart ≤ row) (hCol : colStart ≤ col)
    (hRowW : (row : ℤ) ≤ lim.word) (hColW : (col : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,row,col,rowStart,colStart,rank,span,fr,powers,bits,tmp] μ
      (selectorLowGroupedRouteRecordTime rank span bits)
      (fun ret out => ret = 0 ∧
        Seg out dst [((row-rowStart : ℕ) : ℤ),((col-colStart : ℕ) : ℤ),
          ((rank/span/2 : ℕ) : ℤ),((rank/span%2 : ℕ) : ℤ),((rank%span : ℕ) : ℤ)] ∧
        ∀ z < fr, z ≠ tmp → Outside dst 5 z → out z = μ z) := by
  let r := row-rowStart
  let c := col-colStart
  let afterRow := Function.update μ dst (r : ℤ)
  let prepared := Function.update afterRow (dst+1) (c : ℤ)
  have hR : (r : ℤ) = (row : ℤ)-(rowStart : ℤ) := Nat.cast_sub hRow
  have hC : (c : ℤ) = (col : ℤ)-(colStart : ℤ) := Nat.cast_sub hCol
  have hw := hSpan.space
  have hf := hSpan.free
  have hRankWord := hSpan.word
  have hPreparedFrame (z : ℕ) (hz : Outside dst 5 z) : prepared z = μ z := by
    unfold Outside at hz
    simp [prepared,afterRow,Function.update_of_ne (by omega : z ≠ dst+1),
      Function.update_of_ne (by omega : z ≠ dst)]
  have hPreparedPowers : Seg prepared powers (powList 2 bits) := by
    apply hPow.congr
    intro i hi
    rw [length_powList] at hi
    exact hPreparedFrame _ (by unfold Outside Apart at *; omega)
  have hPreparedRow : prepared dst = (r : ℤ) := by simp [prepared,afterRow]
  have hPreparedCol : prepared (dst+1) = (c : ℤ) := by simp [prepared]
  have hRun := selectorLowCyclicSourceDispatch_meets (d := d+1) (μ := prepared) (ctx := dst)
    (tick := 55) hDecode hDiv hm hq (by omega)
    hSpan hTwo hQ hRank hBits hSpanWord hTwoWord (by omega)
    hPreparedPowers hRegion hTmp hSep (by omega) (post := fun ret out => ret = 0 ∧
      Seg out dst [((r : ℕ) : ℤ),((c : ℕ) : ℤ),((rank/span/2 : ℕ) : ℤ),
        ((rank/span%2 : ℕ) : ℤ),((rank%span : ℕ) : ℤ)] ∧
      ∀ z < fr, z ≠ tmp → Outside dst 5 z → out z = μ z) ?_
  · apply Meets.of_body he
    unfold selectorLowGroupedRouteRecordBody selectorLowGroupedRouteRecordTime
    light_store dst (r : ℤ) using hR
    light_store (dst+1) (c : ℤ) using hC
    exact Ends.callTo hRun (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · intro mid hKeep
    have hCopy := (Nat.div_le_self (rank/span) 2).trans (Nat.div_le_self rank span)
    have hSide := (Nat.mod_le (rank/span) 2).trans (Nat.div_le_self rank span)
    have hDegree := Nat.mod_le rank span
    simp only [Nat.div_one,Nat.mod_one,Nat.cast_zero]
    refine (selectorLowGroupedRouteTail_meets (d := d+2) (μ := mid) (dst := dst)
      (copy := rank/span/2) (side := rank/span%2) (degree := rank%span) hTail hw hSmall (by omega)
      (by omega) (by omega) (by omega)).mono le_rfl ?_
    intro _ out ⟨hRet,hJob,hSide',hDegree',hFrame⟩
    refine ⟨hRet,?_,fun z hz hn hs => (hFrame z (by unfold Outside at *; omega)).trans
      ((hKeep z hz hn).trans (hPreparedFrame z hs))⟩
    intro j hj
    change j < 5 at hj
    interval_cases j
    · simpa using (hFrame dst (by unfold Outside; omega)).trans
        ((hKeep dst (by omega) (by unfold Outside at hTmpDst; omega)).trans hPreparedRow)
    · exact (hFrame (dst+1) (by unfold Outside; omega)).trans
        ((hKeep (dst+1) (by omega) (by unfold Outside at hTmpDst; omega)).trans hPreparedCol)
    · exact hJob
    · exact hSide'
    · exact hDegree'

/-- The exact coordinates written for a full-fold rank from the native
phase incidence enumeration. -/
theorem selectorLowGroupedRouteRecord_coords {copies width : ℕ}
    (r : Fin (copies*(2*(width*1)))) :
    let x := (selectorLowCyclicSourceRank copies width 1).symm r
    r.val/width/2 = x.1.val ∧
    r.val/width%2 = x.2.1.val ∧
    r.val%width = x.2.2.1.val := by
  intro x
  obtain ⟨hCopy,hSide,hDegree,_⟩ := selectorLowCyclicSourceDispatch_coords r
  simpa only [Nat.mul_one,Nat.div_one] using And.intro hCopy (And.intro hSide hDegree)

theorem selectorLowGroupedRouteRecord_local_ranks {row col rowStart colStart rows cols : ℕ}
    (hr : rowStart ≤ row) (hrEnd : row < rowStart+rows)
    (hc : colStart ≤ col) (hcEnd : col < colStart+cols) :
    row-rowStart < rows ∧ col-colStart < cols := by omega

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedRouteRecordLoad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Drive the native route record producer directly from a sorted bucket
of original source ranks. The two global rank tables are indexed by that
original rank. Context layout:
`[ids,rowRanks,colRanks,rowStart,colStart,span,fr,powers,bits,tmp]`. -/
def selectorLowGroupedRouteRecordLoadBody (pRecord : ℕ) : Stmt :=
  .set 3 (M (M (v 0) +' v 1)) ;;
  .call pRecord [v 2,M (M (v 0 +' k 1) +' v 3),M (M (v 0 +' k 2) +' v 3),
    M (v 0 +' k 3),M (v 0 +' k 4),v 3,M (v 0 +' k 5),M (v 0 +' k 6),
    M (v 0 +' k 7),M (v 0 +' k 8),M (v 0 +' k 9)] 0

def selectorLowGroupedRouteRecordLoadTime (rank span bits : ℕ) : ℕ :=
  selectorLowGroupedRouteRecordTime rank span bits+160

set_option maxHeartbeats 1600000 in
theorem selectorLowGroupedRouteRecordLoad_meets
    {lim : Limits} {P : Program}
    {d entry pRecord pDecode pDiv pTail pMod pQuot ctx j dst ids rowRanks colRanks
      row col rowStart colStart rank span fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowGroupedRouteRecordLoadBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowGroupedRouteRecordBody pDecode))
    (hDecode : P[pDecode]? = some (selectorLowCyclicSourceDispatchBody pDiv pTail))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hTail : P[pTail]? = some selectorLowGroupedRouteTailBody)
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hSmall : (9 : ℤ) ≤ lim.word)
    (hSpan : Emod.Pre lim span V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim 1 V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hSpanWord : (span : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hTmpDst : Outside dst 5 tmp)
    (hFit : dst+5 ≤ fr) (hPowDst : Apart powers bits dst 5)
    (hRow : rowStart ≤ row) (hCol : colStart ≤ col)
    (hRowW : (row : ℤ) ≤ lim.word) (hColW : (col : ℤ) ≤ lim.word)
    (hCtxFit : ctx+10 ≤ lim.space) (hIdFit : ids+j < lim.space)
    (hRowFit : rowRanks+rank < lim.space) (hColFit : colRanks+rank < lim.space)
    (hCtx : Seg μ ctx [ids,rowRanks,colRanks,rowStart,colStart,span,fr,powers,bits,tmp])
    (hId : μ (ids+j) = (rank : ℤ))
    (hRowRead : μ (rowRanks+rank) = (row : ℤ)) (hColRead : μ (colRanks+rank) = (col : ℤ)) :
    Meets lim P entry d [ctx,j,dst] μ (selectorLowGroupedRouteRecordLoadTime rank span bits)
      (fun ret out => ret = 0 ∧
        Seg out dst [((row-rowStart : ℕ) : ℤ),((col-colStart : ℕ) : ℤ),
          ((rank/span/2 : ℕ) : ℤ),((rank/span%2 : ℕ) : ℤ),((rank%span : ℕ) : ℤ)] ∧
        ∀ z < fr, z ≠ tmp → Outside dst 5 z → out z = μ z) := by
  have hSpace := hSpan.space
  have hRankWord := hSpan.word
  have hCtx0 : μ ctx = (ids : ℤ) := by
    simpa using hCtx.get (i := 0) (by change 0 < 10; decide)
  have hCtx1 : μ (ctx+1) = (rowRanks : ℤ) := hCtx.get (i := 1) (by change 1 < 10; decide)
  have hCtx2 : μ (ctx+2) = (colRanks : ℤ) := hCtx.get (i := 2) (by change 2 < 10; decide)
  have hCtx3 : μ (ctx+3) = (rowStart : ℤ) := hCtx.get (i := 3) (by change 3 < 10; decide)
  have hCtx4 : μ (ctx+4) = (colStart : ℤ) := hCtx.get (i := 4) (by change 4 < 10; decide)
  have hCtx5 : μ (ctx+5) = (span : ℤ) := hCtx.get (i := 5) (by change 5 < 10; decide)
  have hCtx6 : μ (ctx+6) = (fr : ℤ) := hCtx.get (i := 6) (by change 6 < 10; decide)
  have hCtx7 : μ (ctx+7) = (powers : ℤ) := hCtx.get (i := 7) (by change 7 < 10; decide)
  have hCtx8 : μ (ctx+8) = (bits : ℤ) := hCtx.get (i := 8) (by change 8 < 10; decide)
  have hCtx9 : μ (ctx+9) = (tmp : ℤ) := hCtx.get (i := 9) (by change 9 < 10; decide)
  have hNat (v u : ℕ) : ((v : ℤ)+(u : ℤ)).toNat = v+u := by omega
  have hAddr (u : ℤ) (hu : 0 ≤ u) : ((ctx : ℤ)+u).toNat = ctx+u.toNat := by omega
  have hRun := selectorLowGroupedRouteRecord_meets (d := d+1) hRecord hDecode hDiv hTail hm hq
    (by omega) (by omega) hSpan hTwo hQ hRank hBits hSpanWord hTwoWord hPow hRegion hTmp hSep hTmpDst
    hFit hPowDst hRow hCol hRowW hColW
  apply Meets.of_body he
  unfold selectorLowGroupedRouteRecordLoadBody selectorLowGroupedRouteRecordLoadTime
  light_set (rank : ℤ) using hCtx0,hId,hNat ids j
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [hCtx1,hCtx2,hCtx3,hCtx4,hCtx5,hCtx6,hCtx7,hCtx8,hCtx9,hRowRead,hColRead,
      hNat rowRanks rank,hNat colRanks rank,hAddr _ (by decide : (0 : ℤ) ≤ 1),
      hAddr _ (by decide : (0 : ℤ) ≤ 2),hAddr _ (by decide : (0 : ℤ) ≤ 3),
      hAddr _ (by decide : (0 : ℤ) ≤ 4),hAddr _ (by decide : (0 : ℤ) ≤ 5),
      hAddr _ (by decide : (0 : ℤ) ≤ 6),hAddr _ (by decide : (0 : ℤ) ≤ 7),
      hAddr _ (by decide : (0 : ℤ) ≤ 8),hAddr _ (by decide : (0 : ℤ) ≤ 9)])
    (by omega) (by light_time)

set_option maxHeartbeats 1800000 in
/-- Materialize a tile's packed route request stream from its sorted
bucket and the two source-indexed global rank tables. -/
theorem selectorLowGroupedRouteRecords_meets
    {lim : Limits} {P : Program}
    {d entry pLoad pRecord pDecode pDiv pTail pMod pQuot ctx dst ids rowRanks colRanks count
      rowStart colStart span fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (rank row col : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowGroupedRouteRecordLoadBody pRecord))
    (hRecord : P[pRecord]? = some (selectorLowGroupedRouteRecordBody pDecode))
    (hDecode : P[pDecode]? = some (selectorLowCyclicSourceDispatchBody pDiv pTail))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hTail : P[pTail]? = some selectorLowGroupedRouteTailBody)
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+4 < lim.depth) (hSmall : (9 : ℤ) ≤ lim.word)
    (hSpan : Emod.Pre lim span V fr) (hTwo : Emod.Pre lim 2 V fr) (hQ : Emod.Pre lim 1 V fr)
    (hRank : ∀ j < count, rank j ≤ V) (hBits : ∀ j < count, rank j < 2^bits)
    (hSpanWord : (span : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTwoWord : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hSep : Outside powers bits tmp) (hTmpDst : Outside dst (5*count) tmp)
    (hFit : dst+5*count ≤ fr) (hPowDst : Apart powers bits dst (5*count))
    (hRow : ∀ j < count, rowStart ≤ row j) (hCol : ∀ j < count, colStart ≤ col j)
    (hRowW : ∀ j < count, (row j : ℤ) ≤ lim.word) (hColW : ∀ j < count, (col j : ℤ) ≤ lim.word)
    (hCtxFit : ctx+10 ≤ fr) (hIdsFit : ids+count ≤ fr)
    (hCtxOut : Apart ctx 10 dst (5*count)) (hIdOut : Apart ids count dst (5*count))
    (hCtxTmp : Outside ctx 10 tmp) (hIdTmp : Outside ids count tmp)
    (hRowAddr : ∀ j < count, rowRanks+rank j < fr ∧ rowRanks+rank j ≠ tmp ∧
      Outside dst (5*count) (rowRanks+rank j))
    (hColAddr : ∀ j < count, colRanks+rank j < fr ∧ colRanks+rank j ≠ tmp ∧
      Outside dst (5*count) (colRanks+rank j))
    (hCtx : Seg μ ctx [ids,rowRanks,colRanks,rowStart,colStart,span,fr,powers,bits,tmp])
    (hId : ∀ j < count, μ (ids+j) = (rank j : ℤ))
    (hRowRead : ∀ j < count, μ (rowRanks+rank j) = (row j : ℤ))
    (hColRead : ∀ j < count, μ (colRanks+rank j) = (col j : ℤ)) :
    let words := fun j => [((row j-rowStart : ℕ) : ℤ),((col j-colStart : ℕ) : ℤ),
      ((rank j/span/2 : ℕ) : ℤ),((rank j/span%2 : ℕ) : ℤ),((rank j%span : ℕ) : ℤ)]
    Meets lim P entry d [ctx,dst,count,5,0] μ
      ((∑ j ∈ Finset.range count, (selectorLowGroupedRouteRecordLoadTime (rank j) span bits+55))+5)
      (fun _ out => (∀ j < count, Seg out (dst+5*j) (words j)) ∧
        ∀ z < fr, z ≠ tmp → Outside dst (5*count) z → out z = μ z) := by
  intro words
  let keep := fun z => z < fr ∧ z ≠ tmp ∧ Outside dst (5*count) z
  let fuel := fun j => selectorLowGroupedRouteRecordLoadTime (rank j) span bits
  have hSpace := hSpan.space
  have hFree := hSpan.free
  refine (selectorLowOuterBlocks_meets (width := 5) (base := dst) (fun j i => (words j)[i]!) keep fuel he (by omega)
    (by omega) (by omega) (by rw [Nat.mul_comm]; omega) (by omega) ?_).mono le_rfl ?_
  · intro j hj mid hKeep
    have hp : Seg mid powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hc : Seg mid ctx [ids,rowRanks,colRanks,rowStart,colStart,span,fr,powers,bits,tmp] := by
      apply hCtx.congr
      intro i hi
      change i < 10 at hi
      apply hKeep
      unfold keep Outside Apart at *
      omega
    have hhId : mid (ids+j) = (rank j : ℤ) :=
      (hKeep _ (by unfold keep Outside Apart at *; omega)).trans (hId j hj)
    obtain ⟨hRL,hRT,hRO⟩ := hRowAddr j hj
    obtain ⟨hCL,hCT,hCO⟩ := hColAddr j hj
    have hRun := selectorLowGroupedRouteRecordLoad_meets (d := d+1) (dst := dst+j*5) (j := j)
      hLoad hRecord hDecode hDiv hTail hm hq (by omega) hSmall hSpan hTwo hQ (hRank j hj) (hBits j hj)
      hSpanWord hTwoWord hp hRegion hTmp hSep (by unfold Outside at *; omega)
      (by omega) (by unfold Apart at *; omega) (hRow j hj) (hCol j hj) (hRowW j hj) (hColW j hj)
      (by omega) (by omega) (by omega) (by omega) hc hhId
      ((hKeep _ ⟨hRL,hRT,hRO⟩).trans (hRowRead j hj)) ((hKeep _ ⟨hCL,hCT,hCO⟩).trans (hColRead j hj))
    refine hRun.mono le_rfl ?_
    intro _ out h
    refine ⟨?_,?_⟩
    · intro i hi
      have hi' : i < (words j).length := hi
      rw [getElem!_pos (words j) i hi']
      exact h.2.1 i hi'
    · intro z hz
      rcases hz with ⟨hFr,hTmp',hOut⟩ | ⟨hLo,hHi⟩
      · exact h.2.2 z hFr hTmp' (by unfold Outside at *; omega)
      · exact h.2.2 z (by omega) (by unfold Outside at hTmpDst; omega) (by unfold Outside; omega)
  · intro _ out h
    refine ⟨?_,fun z hz ht ho => h.2 z ⟨hz,ht,ho⟩⟩
    intro j hj i hi
    have hi' : i < 5 := hi
    simpa [Nat.mul_comm 5 j,getElem!_pos,hi] using h.1 j hj i hi'

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileOrigins` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A tile starts where the representative's rank minus remainder lies. -/
def selectorLowTileOrigin (rank side : ℕ) : ℕ := rank-rank%side

theorem selectorLowTileOrigin_eq (rank side : ℕ) :
    selectorLowTileOrigin rank side = side*(rank/side) := by
  have h := Nat.div_add_mod rank side
  unfold selectorLowTileOrigin
  omega

theorem selectorLowTileOrigin_local {rank side : ℕ} (hs : 0 < side) :
    selectorLowTileOrigin rank side ≤ rank ∧ rank-selectorLowTileOrigin rank side < side := by
  unfold selectorLowTileOrigin
  have h := Nat.mod_lt rank hs
  have hm := Nat.mod_le rank side
  omega

/-- One representative from a nonempty sorted tile bucket determines
the group and both tile starts for every source in the bucket. -/
theorem selectorLowTileBucket_origins
    (rows cols height width group row col : ℕ → ℕ) {requests ids groups bucket firstSource : ℕ}
    {μ : ℕ → ℤ}
    (hSorted : ∀ i < requests,
      μ (ids+sortPos (selectorLowTileGeometryKey rows cols height width group row col) requests i) = (i : ℤ))
    (_hGroup : ∀ i < requests, group i < groups)
    (hRow : ∀ i < requests, row i < rows (group i))
    (hCol : ∀ i < requests, col i < cols (group i))
    (hHeight : ∀ i < requests, 0 < height (group i))
    (hWidth : ∀ i < requests, 0 < width (group i))
    (hFirst : firstSource < requests)
    (hBucket : selectorLowTileGeometryKey rows cols height width group row col firstSource = bucket) :
    let key := selectorLowTileGeometryKey rows cols height width group row col
    let rowStart := selectorLowTileOrigin (row firstSource) (height (group firstSource))
    let colStart := selectorLowTileOrigin (col firstSource) (width (group firstSource))
    ∀ j < cntEq key bucket requests, ∃! i,
      i < requests ∧ key i = bucket ∧ sortPos key requests i = cntLt key bucket requests+j ∧
      μ (ids+(cntLt key bucket requests+j)) = (i : ℤ) ∧
      group i = group firstSource ∧
      rowStart ≤ row i ∧ row i-rowStart < height (group firstSource) ∧
      colStart ≤ col i ∧ col i-colStart < width (group firstSource) := by
  intro key rowStart colStart j hj
  obtain ⟨i,⟨hi,hKey,hPos,hRead⟩,hUnique⟩ :=
    selectorBucket_request_at hSorted
      (show cntLt key bucket requests ≤ cntLt key bucket requests+j by omega)
      (show cntLt key bucket requests+j < cntLt key (bucket+1) requests by
        rw [cntLt_succ_left]; omega)
  let R := fun i => rows i ⌈/⌉ height i
  let C := fun i => cols i ⌈/⌉ width i
  classical
  let keep : ℕ → ℕ := fun i => if i < requests then i else firstSource
  have hKeep (i : ℕ) : keep i < requests := by unfold keep; split <;> omega
  let g := group ∘ keep
  let r := row ∘ keep
  let c := col ∘ keep
  have hr (u : ℕ) : r u/height (g u) < R (g u) :=
    (Nat.div_lt_iff_lt_mul (hHeight _ (hKeep u))).mpr
      ((hRow _ (hKeep u)).trans_le (Nat.le_ceilDiv_mul (hHeight _ (hKeep u))))
  have hc (u : ℕ) : c u/width (g u) < C (g u) :=
    (Nat.div_lt_iff_lt_mul (hWidth _ (hKeep u))).mpr
      ((hCol _ (hKeep u)).trans_le (Nat.le_ceilDiv_mul (hWidth _ (hKeep u))))
  have hEqual := (selectorLowGroupedTileKey_grouped_iff g r c
    (selectorLowTileGeometryPrefix R C) height width R C
    (fun _ _ h => selectorLowTileGeometryPrefix_apart R C h) hr hc i firstSource).mp (by
      simpa [g,r,c,keep,hi,hFirst,R,C,key,selectorLowTileGeometryKey,selectorLowTileGeometryFirst] using hKey.trans hBucket.symm)
  have hEq' : group i = group firstSource ∧
      row i/height (group i) = row firstSource/height (group firstSource) ∧
      col i/width (group i) = col firstSource/width (group firstSource) := by
    simpa [g,r,c,keep,hi,hFirst] using hEqual
  obtain ⟨hg,hrEq,hcEq⟩ := hEq'
  have hOr : selectorLowTileOrigin (row i) (height (group i)) = rowStart := by
    unfold rowStart
    rw [selectorLowTileOrigin_eq,selectorLowTileOrigin_eq,hrEq,hg]
  have hOc : selectorLowTileOrigin (col i) (width (group i)) = colStart := by
    unfold colStart
    rw [selectorLowTileOrigin_eq,selectorLowTileOrigin_eq,hcEq,hg]
  have hRowLocal := selectorLowTileOrigin_local (rank := row i) (hHeight i hi)
  have hColLocal := selectorLowTileOrigin_local (rank := col i) (hWidth i hi)
  rw [hOr,hg] at hRowLocal
  rw [hOc,hg] at hColLocal
  refine ⟨i,⟨hi,hKey,hPos,hRead,hg,hRowLocal.1,hRowLocal.2,hColLocal.1,hColLocal.2⟩,?_⟩
  rintro z ⟨hz,hk,hp,hm,_⟩
  exact hUnique z ⟨hz,hk,hp,hm⟩

/-- The first original source can be read directly at the returned
stable sort's bucket start. Empty buckets never trigger an origin read. -/
theorem selectorLowTileBucket_first {key : ℕ → ℕ} {requests ids bucket : ℕ} {μ : ℕ → ℤ}
    (hSorted : ∀ i < requests, μ (ids+sortPos key requests i) = (i : ℤ))
    (hLive : 0 < cntEq key bucket requests) :
    ∃! i, i < requests ∧ key i = bucket ∧
      sortPos key requests i = cntLt key bucket requests ∧
      μ (ids+cntLt key bucket requests) = (i : ℤ) :=
  selectorBucket_request_at hSorted le_rfl (by rw [cntLt_succ_left]; omega)

/-- Recover tile origins from an occupied-bucket representative's two
axis ranks. Only two remainders are required. -/
def selectorLowTileOriginsBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 2,v 4] 6 ;;
  .call pMod [v 1,v 3,v 4] 7 ;;
  .store (v 5) (v 0 -' v 6) ;;
  .store (v 5 +' k 1) (v 1 -' v 7) ;;
  .set 0 (k 0)

def selectorLowTileOriginsTime (row col height width : ℕ) : ℕ :=
  emodTime row height+emodTime col width+110

theorem selectorLowTileOrigins_meets {lim : Limits} {P : Program}
    {d entry pMod row col height width fr dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowTileOriginsBody pMod))
    (hm : P[pMod]? = some emodBody)
    (hDepth : d < lim.depth) (hOne : (1 : ℤ) ≤ lim.word)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : row ≤ V) (hc : col ≤ V) (hDst : dst+2 ≤ fr) :
    Meets lim P entry d [row,col,height,width,fr,dst] μ (selectorLowTileOriginsTime row col height width)
      (fun ret out => ret = 0 ∧
        Seg out dst [selectorLowTileOrigin row height,selectorLowTileOrigin col width] ∧
        ∀ i < fr, Outside dst 2 i → out i = μ i) := by
  have hFree := hHeight.free
  have hSpace := hHeight.space
  have hWord := hHeight.word
  have hR := Nat.mod_le row height
  have hC := Nat.mod_le col width
  have hROrigin : (selectorLowTileOrigin row height : ℤ) = (row : ℤ)-((row%height : ℕ) : ℤ) :=
    Nat.cast_sub hR
  have hCOrigin : (selectorLowTileOrigin col width : ℤ) = (col : ℤ)-((col%width : ℕ) : ℤ) :=
    Nat.cast_sub hC
  have hRM := emod_meets (d := d+1) (μ := μ) (x := (row : ℤ)) hm hHeight
    (by simpa using hr)
  apply Meets.of_body he
  unfold selectorLowTileOriginsBody selectorLowTileOriginsTime
  light_call hRM using Int.natAbs_natCast with rm mid hrm
  obtain ⟨hRm,hKeep⟩ := hrm
  have hRInt : rm = ((row%height : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hRm
  subst rm
  have hCM := emod_meets (d := d+1) (μ := mid) (x := (col : ℤ)) hm hWidth
    (by simpa using hc)
  light_call hCM using Int.natAbs_natCast with cm out hcm
  obtain ⟨hCm,hKeep'⟩ := hcm
  have hCInt : cm = ((col%width : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hCm
  subst cm
  light_store dst (selectorLowTileOrigin row height : ℤ) using hROrigin
  light_store (dst+1) (selectorLowTileOrigin col width : ℤ) using hCOrigin
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    change i < 2 at hi
    dsimp only
    interval_cases i <;> simp
  · intro i hi ho
    have hne0 : i ≠ dst := by unfold Outside at ho; omega
    have hne1 : i ≠ dst+1 := by unfold Outside at ho; omega
    dsimp only
    rw [Function.update_of_ne hne1,Function.update_of_ne hne0,hKeep' _ hi,hKeep _ hi]

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileRouteContext` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Route context built from the representative of a nonempty bucket.
Load the group's chosen height and width and write the ten fields
consumed by the checked route-record sweep. -/
def selectorLowTileRouteContextBody (pOrigins : ℕ) : Stmt :=
  .set 11 (M (v 0)) ;;
  .set 12 (M (v 1 +' v 11)) ;;
  .set 13 (v 4 +' k 4 *' v 12) ;;
  .call pOrigins [M (v 2 +' v 11),M (v 3 +' v 11),M (v 13 +' k 1),M (v 13 +' k 2),
    v 6,v 10 +' k 3] 14 ;;
  .store (v 10) (v 0) ;;
  .store (v 10 +' k 1) (v 2) ;;
  .store (v 10 +' k 2) (v 3) ;;
  .store (v 10 +' k 5) (v 5) ;;
  .store (v 10 +' k 6) (v 6) ;;
  .store (v 10 +' k 7) (v 7) ;;
  .store (v 10 +' k 8) (v 8) ;;
  .store (v 10 +' k 9) (v 9) ;;
  .set 0 (v 12)

def selectorLowTileRouteContextTime (row col height width : ℕ) : ℕ :=
  selectorLowTileOriginsTime row col height width+230

set_option maxHeartbeats 1600000 in
theorem selectorLowTileRouteContext_meets {lim : Limits} {P : Program}
    {d entry pOrigins pMod ids groupTable rowTable colTable geometry span fr powers bits tmp dst id group
      row col height width V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowTileRouteContextBody pOrigins))
    (hOrigins : P[pOrigins]? = some (selectorLowTileOriginsBody pMod))
    (hm : P[pMod]? = some emodBody)
    (hDepth : d+1 < lim.depth) (hSmall : (9 : ℤ) ≤ lim.word)
    (hHeight : Emod.Pre lim height V fr) (hWidth : Emod.Pre lim width V fr)
    (hr : row ≤ V) (hc : col ≤ V) (hDst : dst+10 ≤ fr)
    (hIdsFit : ids < lim.space) (hGroupFit : groupTable+id < lim.space)
    (hRowFit : rowTable+id < lim.space) (hColFit : colTable+id < lim.space)
    (hGeoFit : geometry+4*group+4 ≤ lim.space)
    (hId : μ ids = (id : ℤ)) (hGroup : μ (groupTable+id) = (group : ℤ))
    (hRow : μ (rowTable+id) = (row : ℤ)) (hCol : μ (colTable+id) = (col : ℤ))
    (hH : μ (geometry+4*group+1) = (height : ℤ)) (hW : μ (geometry+4*group+2) = (width : ℤ))
    (_hSpanWord : (span : ℤ) ≤ lim.word) (_hPowWord : (powers : ℤ) ≤ lim.word)
    (_hBitsWord : (bits : ℤ) ≤ lim.word) (_hTmpWord : (tmp : ℤ) ≤ lim.word) :
    Meets lim P entry d [ids,groupTable,rowTable,colTable,geometry,span,fr,powers,bits,tmp,dst] μ
      (selectorLowTileRouteContextTime row col height width)
      (fun ret out => ret = (group : ℤ) ∧ Seg out dst [ids,rowTable,colTable,
          selectorLowTileOrigin row height,selectorLowTileOrigin col width,span,fr,powers,bits,tmp] ∧
        ∀ i < fr, Outside dst 10 i → out i = μ i) := by
  let a := geometry+4*group
  have hSpace := hHeight.space
  have hFree := hHeight.free
  have hWord := hHeight.word
  have hNat (i j : ℕ) : ((i : ℤ)+(j : ℤ)).toNat = i+j := by omega
  have h1 : ((a : ℤ)+1).toNat = a+1 := by omega
  have h2 : ((a : ℤ)+2).toNat = a+2 := by omega
  have hH' : μ (a+1) = (height : ℤ) := hH
  have hW' : μ (a+2) = (width : ℤ) := hW
  have hG : ((4*group : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowTileOrigins_meets (μ := μ) (d := d+1) (dst := dst+3) hOrigins hm (by omega)
    (by omega) hHeight hWidth hr hc (by omega)
  apply Meets.of_body he
  unfold selectorLowTileRouteContextBody selectorLowTileRouteContextTime
  light_set (id : ℤ) using hId
  light_set (group : ℤ) using hGroup,hNat groupTable id
  light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
  light_call hRun using hRow,hCol,hNat rowTable id,hNat colTable id,h1,h2,hH',hW',Nat.cast_add
    with ret mid hMid
  obtain ⟨_,hStart,hKeep⟩ := hMid
  have hStartR : mid (dst+3) = (selectorLowTileOrigin row height : ℤ) := by
    simpa using hStart.get (i := 0) (by change 0 < 2; decide)
  have hStartC : mid (dst+4) = (selectorLowTileOrigin col width : ℤ) := by
    simpa [Nat.add_assoc] using hStart.get (i := 1) (by change 1 < 2; decide)
  light_store dst (ids : ℤ)
  light_store (dst+1) (rowTable : ℤ)
  light_store (dst+2) (colTable : ℤ)
  light_store (dst+5) (span : ℤ)
  light_store (dst+6) (fr : ℤ)
  light_store (dst+7) (powers : ℤ)
  light_store (dst+8) (bits : ℤ)
  light_store (dst+9) (tmp : ℤ)
  refine Ends.setTo (group : ℤ) ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    change i < 10 at hi
    dsimp only
    interval_cases i <;> simp [hStartR,hStartC]
  · intro i hi h
    have h0 : SameOutside mid mid dst 10 := SameOn.refl
    have h1 := h0.write (b := dst) (by unfold Outside; omega) (ids : ℤ)
    have h2 := h1.write (b := dst+1) (by unfold Outside; omega) (rowTable : ℤ)
    have h3 := h2.write (b := dst+2) (by unfold Outside; omega) (colTable : ℤ)
    have h5 := h3.write (b := dst+5) (by unfold Outside; omega) (span : ℤ)
    have h6 := h5.write (b := dst+6) (by unfold Outside; omega) (fr : ℤ)
    have h7 := h6.write (b := dst+7) (by unfold Outside; omega) (powers : ℤ)
    have h8 := h7.write (b := dst+8) (by unfold Outside; omega) (bits : ℤ)
    have h9 := h8.write (b := dst+9) (by unfold Outside; omega) (tmp : ℤ)
    exact (h9 i h).trans (hKeep _ hi (by unfold Outside at *; omega))

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileRoutePipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- For one occupied bucket, initialize its route context, decode its
rank records in stable order, and write native request IDs and offsets.
The same context, records, and inverse-map scratch can be reused. -/
def selectorLowTileRoutePipelineBody (pContext pRecords pRoute : ℕ) : Stmt :=
  .call pContext [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 23 ;;
  .call pRecords [v 10,v 11,v 12,k 5,k 0] 23 ;;
  .call pRoute [v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 12,v 11,v 13,v 14,v 15] 0

set_option maxHeartbeats 1800000 in
theorem selectorLowTileRoutePipeline_meets {lim : Limits} {P : Program}
    {d entry pContext pRecords pRoute ids groupTable rowTable colTable geometry span fr powers bits tmp ctx
      records count starts outIds offsets depth a b map inverse group rowStart colStart timeCtx timeRecords timeRoute : ℕ}
    {μ : ℕ → ℤ}
    (row col rank : ℕ → ℕ) (keep : ℕ → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowTileRoutePipelineBody pContext pRecords pRoute))
    (hDepth : d < lim.depth)
    (hWords : ∀ x ∈ ([ids,groupTable,rowTable,colTable,geometry,span,fr,powers,bits,tmp,ctx,records,count,
      starts,outIds,offsets,depth,a,b,b^depth,(a*b)^depth,map,inverse] : List ℕ), (x : ℤ) ≤ lim.word)
    (hSmall : (5 : ℤ) ≤ lim.word)
    (hContext : Meets lim P pContext (d+1)
      [ids,groupTable,rowTable,colTable,geometry,span,fr,powers,bits,tmp,ctx] μ timeCtx (fun ret out =>
        ret = (group : ℤ) ∧
        Seg out ctx [ids,rowTable,colTable,rowStart,colStart,span,fr,powers,bits,tmp] ∧
        ∀ z, keep z → out z = μ z))
    (hRecords : ∀ mid, Seg mid ctx [ids,rowTable,colTable,rowStart,colStart,span,fr,powers,bits,tmp] →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pRecords (d+1) [ctx,records,count,5,0] mid timeRecords (fun _ out =>
        (∀ j < count, Seg out (records+5*j) [((row j-rowStart : ℕ) : ℤ),((col j-colStart : ℕ) : ℤ),
          ((rank j/span/2 : ℕ) : ℤ),((rank j/span%2 : ℕ) : ℤ),((rank j%span : ℕ) : ℤ)]) ∧
        ∀ z, keep z → out z = mid z))
    (hRoute : ∀ ready, (∀ j < count, Seg ready (records+5*j)
      [((row j-rowStart : ℕ) : ℤ),((col j-colStart : ℕ) : ℤ),
        ((rank j/span/2 : ℕ) : ℤ),((rank j/span%2 : ℕ) : ℤ),((rank j%span : ℕ) : ℤ)]) →
      (∀ z, keep z → ready z = μ z) →
      Meets lim P pRoute (d+1)
        [depth,a,b,b^depth,(a*b)^depth,map,inverse,count,records,starts,outIds,offsets] ready timeRoute post) :
    Meets lim P entry d [ids,groupTable,rowTable,colTable,geometry,span,fr,powers,bits,tmp,ctx,records,count,
      starts,outIds,offsets,depth,a,b,b^depth,(a*b)^depth,map,inverse] μ
      (timeCtx+timeRecords+timeRoute+170) post := by
  have hIds := hWords ids (by simp)
  have hGroupTable := hWords groupTable (by simp)
  have hRows := hWords rowTable (by simp)
  have hCols := hWords colTable (by simp)
  have hGeometry := hWords geometry (by simp)
  have hSpan := hWords span (by simp)
  have hFr := hWords fr (by simp)
  have hPowers := hWords powers (by simp)
  have hBits := hWords bits (by simp)
  have hTmp := hWords tmp (by simp)
  have hCtx := hWords ctx (by simp)
  have hRecordsFit := hWords records (by simp)
  have hCount := hWords count (by simp)
  have hStarts := hWords starts (by simp)
  have hOutIds := hWords outIds (by simp)
  have hOffsets := hWords offsets (by simp)
  have hDep := hWords depth (by simp)
  have hA := hWords a (by simp)
  have hB := hWords b (by simp)
  have hBP := hWords (b^depth) (by simp)
  have hABP := hWords ((a*b)^depth) (by simp)
  have hMap := hWords map (by simp)
  have hInv := hWords inverse (by simp)
  apply Meets.of_body he
  unfold selectorLowTileRoutePipelineBody
  light_call hContext with ret mid hC
  light_call (hRecords mid hC.2.1 hC.2.2) with ret2 ready hR
  exact Ends.callTo (hRoute ready hR.1 (fun z hz => (hR.2 z hz).trans (hC.2.2 z hz)))
    (fun _ _ h => h) (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileBucketRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

private def selectorLowTileBucketRouteExpr (i : ℕ) : Expr :=
  if i = 0 then v 2 else if i = 12 then v 3
  else M (v 4 +' k (if i < 12 then i-1 else i-2))

/-- The sorted bucket visitor supplies original-ID span and bucket count.
Read the remaining route-pipeline arguments from the selected tile's
21-word configuration row. -/
def selectorLowTileBucketRouteBody (pPipeline : ℕ) : Stmt :=
  .set 4 (v 0 +' k 21 *' v 1) ;;
  .call pPipeline ((List.range 23).map selectorLowTileBucketRouteExpr) 0

def selectorLowTileBucketRouteArgs (μ : ℕ → ℤ) (config tile ids count : ℕ) : List ℤ :=
  (List.range 23).map fun i => if i = 0 then (ids : ℤ) else if i = 12 then (count : ℤ)
    else μ (config+21*tile+(if i < 12 then i-1 else i-2))

theorem selectorLowTileBucketRoute_meets {lim : Limits} {P : Program}
    {d entry pPipeline config tile ids count time : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowTileBucketRouteBody pPipeline))
    (hDepth : d < lim.depth) (hFit : config+21*tile+21 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : Meets lim P pPipeline (d+1) (selectorLowTileBucketRouteArgs μ config tile ids count) μ time post) :
    Meets lim P entry d [config,tile,ids,count] μ (time+190) post := by
  let addr := config+21*tile
  have hMult : ((21*tile : ℕ) : ℤ) ≤ lim.word := by omega
  have hSafe (i : ℕ) (hi : i < 23) :
      (selectorLowTileBucketRouteExpr i).Safe lim ⟨frame [config,tile,ids,count,addr],μ⟩ := by
    by_cases hz : i = 0
    · simp [selectorLowTileBucketRouteExpr,hz,Expr.Safe]
    · by_cases hm : i = 12
      · simp [selectorLowTileBucketRouteExpr,hm,Expr.Safe]
      · have hs : (if i < 12 then i-1 else i-2) < 21 := by split <;> omega
        simp [selectorLowTileBucketRouteExpr,hz,hm,Expr.Safe,Limits.Addr,abs_le]
        dsimp [addr]
        omega
  have hRead (i : ℕ) :
      (selectorLowTileBucketRouteExpr i).val ⟨frame [config,tile,ids,count,addr],μ⟩ =
        if i = 0 then (ids : ℤ) else if i = 12 then (count : ℤ)
        else μ (config+21*tile+(if i < 12 then i-1 else i-2)) := by
    by_cases hz : i = 0
    · simp [selectorLowTileBucketRouteExpr,hz,Expr.val]
    · by_cases hm : i = 12
      · simp [selectorLowTileBucketRouteExpr,hm,Expr.val]
      · simp only [selectorLowTileBucketRouteExpr,hz,hm,ite_false,Expr.val,Op.eval]
        change μ ((addr : ℤ)+↑(if i < 12 then i-1 else i-2 : ℕ)).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast]
  have hArgsCost : (List.map (Expr.cost ∘ selectorLowTileBucketRouteExpr) (List.range 23)).sum ≤ 155 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowTileBucketRouteBody
  light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · unfold selectorLowTileBucketRouteArgs
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hRead i)
  · simp only [List.map_map,Expr.cost]
    omega

/-- Drive the route pipeline only for occupied buckets. The exact sorted
source IDs that justify the tile origin also enter the native route call. -/
theorem selectorLowTileBucketRoutes_meets {lim : Limits} {P : Program}
    {d entry pBucket pPipeline buckets ptr ids config requests : ℕ} {μ : ℕ → ℤ}
    (key fuel : ℕ → ℕ) (ready : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorLowTileBucketRouteBody pPipeline))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPtr : ptr+buckets+1 ≤ lim.space) (hIds : ids+requests ≤ lim.space)
    (hConfig : config+21*buckets ≤ lim.space)
    (hInit : ready 0 μ)
    (hKeys : ∀ i < requests, key i < buckets)
    (hStarts : ∀ j ≤ buckets, ∀ mem, ready j mem →
      ∀ i ≤ buckets, mem (ptr+i) = (cntLt key i requests : ℤ))
    (hSorted : ∀ j ≤ buckets, ∀ mem, ready j mem →
      ∀ i < requests, mem (ids+sortPos key requests i) = (i : ℤ))
    (hEmpty : ∀ b < buckets, ∀ mem, ready b mem → cntEq key b requests = 0 → ready (b+1) mem)
    (hRoute : ∀ b < buckets, ∀ mem, ready b mem → 0 < cntEq key b requests →
      (∀ j < cntEq key b requests, ∃! i, i < requests ∧ key i = b ∧
        sortPos key requests i = cntLt key b requests+j ∧
        mem (ids+(cntLt key b requests+j)) = (i : ℤ)) →
      Meets lim P pPipeline (d+2)
        (selectorLowTileBucketRouteArgs mem config b (ids+cntLt key b requests) (cntEq key b requests))
        mem (fuel b) (fun _ out => ready (b+1) out)) :
    Meets lim P entry d [buckets,ptr,ids,config] μ
      (selectorVisitBucketsTime buckets (fun b => cntLt key b requests) (fun b => fuel b+190))
      (fun _ out => ready buckets out) := by
  refine selectorVisitSortedBuckets_meets key (fun b => fuel b+190) ready he hInit hKeys
    hStarts hSorted hPtr hIds hSpace (by omega) hEmpty ?_
  intro b hb mem hReady hLive hIdsAt
  exact selectorLowTileBucketRoute_meets hBucket (by omega) (by omega) hSpace
    (hRoute b hb mem hReady hLive hIdsAt)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileArenaBucket` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowTileArenaBucketExpr (i : ℕ) : Expr :=
  if i = 14 then v 1 else M (v 0 +' k (if i < 14 then i else i-1))

/-- The sorted occupied-bucket visitor supplies the live count at
runtime. Arena metadata and both raw dispatcher rows use that same
count through the existing preparation entrypoint. -/
def selectorLowTileArenaBucketBody (pPrepare : ℕ) : Stmt :=
  .call pPrepare ((List.range 20).map selectorLowTileArenaBucketExpr) 0

def selectorLowTileArenaBucketArgs (μ : ℕ → ℤ) (config count : ℕ) : List ℤ :=
  (List.range 20).map fun i => if i = 14 then (count : ℤ)
    else μ (config+(if i < 14 then i else i-1))

/-- Remove the dynamic count from the static arena argument record. -/
def SelectorTileScheduledJob.bucketArenaConfig {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch row : ℕ) : List ℤ :=
  (J.prepareArgs scratch row).take 14 ++ (J.prepareArgs scratch row).drop 15

@[simp] theorem SelectorTileScheduledJob.prepareArgs_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch row : ℕ) :
    (J.prepareArgs scratch row).length = 20 := rfl

@[simp] theorem SelectorTileScheduledJob.bucketArenaConfig_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch row : ℕ) :
    (J.bucketArenaConfig scratch row).length = 19 := rfl

theorem SelectorTileScheduledJob.bucketArenaConfig_args {w : ℕ}
    {μ : ℕ → ℤ} {config scratch row : ℕ} (J : SelectorTileScheduledJob w)
    (hLoad : Seg μ config (J.bucketArenaConfig scratch row)) :
    selectorLowTileArenaBucketArgs μ config J.b.count = J.prepareArgs scratch row := by
  apply List.ext_getElem
  · simp [selectorLowTileArenaBucketArgs]
  · intro i hi hi'
    have hit : i < 20 := by simpa using hi'
    simp only [selectorLowTileArenaBucketArgs,List.getElem_map,List.getElem_range]
    by_cases hEq : i = 14
    · subst i
      rfl
    · rw [if_neg hEq]
      let k := if i < 14 then i else i-1
      have hk : k < 19 := by dsimp [k]; split <;> omega
      have hr := hLoad.get (i := k) (by simpa using hk)
      change μ (config+k) = _
      rw [hr]
      by_cases hLt : i < 14
      · have he : k = i := if_pos hLt
        subst k
        simp [SelectorTileScheduledJob.bucketArenaConfig,hLt,List.getElem_append_left]
      · have hG : 14 ≤ k := by dsimp [k]; simp [hLt]; omega
        have he : k-14+15 = i := by dsimp [k]; simp [hLt]; omega
        have hLen : ((J.prepareArgs scratch row).take 14).length = 14 := by simp
        unfold SelectorTileScheduledJob.bucketArenaConfig
        rw [List.getElem_append_right (by omega),List.getElem_drop]
        congr 1
        omega

theorem selectorLowTileArenaBucket_meets {lim : Limits} {P : Program}
    {d entry pPrepare config count time : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowTileArenaBucketBody pPrepare))
    (hDepth : d < lim.depth) (hFit : config+19 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : Meets lim P pPrepare (d+1) (selectorLowTileArenaBucketArgs μ config count) μ time post) :
    Meets lim P entry d [config,count] μ (time+170) post := by
  have hSafe (i : ℕ) (hi : i < 20) :
      (selectorLowTileArenaBucketExpr i).Safe lim ⟨frame [config,count],μ⟩ := by
    by_cases h : i = 14
    · simp [selectorLowTileArenaBucketExpr,h,Expr.Safe]
    · have hi' : (if i < 14 then i else i-1) < 19 := by split <;> omega
      simp [selectorLowTileArenaBucketExpr,h,Expr.Safe,Limits.Addr,abs_le]
      omega
  have hRead (i : ℕ) :
      (selectorLowTileArenaBucketExpr i).val ⟨frame [config,count],μ⟩ =
        if i = 14 then (count : ℤ) else μ (config+(if i < 14 then i else i-1)) := by
    by_cases h : i = 14
    · simp [selectorLowTileArenaBucketExpr,h,Expr.val]
    · simp only [selectorLowTileArenaBucketExpr,h,ite_false,Expr.val,Op.eval]
      change μ ((config : ℤ)+↑(if i < 14 then i else i-1 : ℕ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  have hArgsCost : (List.map (Expr.cost ∘ selectorLowTileArenaBucketExpr) (List.range 20)).sum ≤ 140 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowTileArenaBucketBody
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · unfold selectorLowTileArenaBucketArgs
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hRead i)
  · simp only [List.map_map]
    omega

theorem selectorLowTileArenaBucket_prepare_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pPrepare config pFormula pGenerate pShapes pShape pPlace pEmit pCoef pRow pScatter scratch row : ℕ}
    {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (he : P[entry]? = some (selectorLowTileArenaBucketBody pPrepare))
    (hentry : P[pPrepare]? = some (selectorArenaPrepareJobBody pFormula pRow pScatter))
    (hConfig : config+19 ≤ lim.space)
    (hLoad : Seg μ config (J.bucketArenaConfig scratch row))
    (hFormula : P[pFormula]? = some (selectorArenaPrepareFormulaBody pGenerate pCoef))
    (hGen : P[pGenerate]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (selectorArenaMetadataFromShapesBody pEmit))
    (hEmit : P[pEmit]? = some selectorArenaMetadataBody)
    (hCoef : P[pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F)))
    (hRow : P[pRow]? = some selectorJobDispatchRowBody)
    (hScatter : P[pScatter]? = some selectorJobScatterBody)
    (hScratch : scratch+9 ≤ lim.space) (hArena : J.p.endAddress ≤ lim.space)
    (hRowPlace : row+11 ≤ J.p.start)
    (hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start)
    (hApart : Apart row 11 J.scatter.desc.toNat 6)
    (hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word)
    (hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth) :
    Meets lim P entry d [config,J.b.count] μ
      (3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
        selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
        selectorJobDispatchRowTime+selectorJobScatterTime+810) fun _ out =>
      (Seg out J.p.metadata.start (J.p.packedMetadata J.h) ∧ Seg out J.p.leftCoef (J.p.coefficientWords J.F) ∧
        Seg out row J.rowWords ∧ Seg out J.scatter.desc.toNat J.scatterWords) ∧
      ∀ z, Outside scratch 9 z → Outside J.p.metadata.start 51 z →
        Outside J.p.leftCoef (J.p.coefficientWords J.F).length z → Outside row 11 z →
        Outside J.scatter.desc.toNat 6 z → out z = μ z := by
  have hRun := selectorArenaPrepareJob_meets (μ := μ) (d := d+1) J hentry hFormula hGen hShapes hShape
    hPlace hEmit hCoef hRow hScatter hScratch hArena hRowPlace hScatterPlace hApart hCoefficient hAbi hBase hw (by omega)
  rw [← J.bucketArenaConfig_args hLoad] at hRun
  refine (selectorLowTileArenaBucket_meets he (by omega) hConfig hw hRun).mono ?_ (fun _ _ h => h)
  omega

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileReady` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A dispatchable tile's route arrays, produced from the sorted bucket. -/
structure SelectorTileScheduledJob.LightRouted {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) : Prop where
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j

theorem SelectorTileScheduledJob.LightRouted.frame {w : ℕ} {J : SelectorTileScheduledJob w}
    {lim : Limits} {μ out : ℕ → ℤ} (h : J.LightRouted lim μ)
    (hIds : ∀ j < J.b.count, out (J.ids+j).toNat = μ (J.ids+j).toNat)
    (hOffsets : ∀ j < J.b.count, out (J.offsets+J.request j).toNat = μ (J.offsets+J.request j).toNat) :
    J.LightRouted lim out :=
  ⟨fun j hj => ⟨(h.ids j hj).1,(hIds j hj).trans (h.ids j hj).2⟩,
    fun j hj => ⟨(h.offsets j hj).1,(hOffsets j hj).trans (h.offsets j hj).2⟩⟩

/-- Convert the exact natural ID and offset writes of the low route
pipeline to the scheduled raw job's signed-address interface. -/
theorem SelectorTileScheduledJob.LightRouted.ofLowRoute {w : ℕ}
    {J : SelectorTileScheduledJob w} {lim : Limits} {μ : ℕ → ℤ} {ids offsets capacity : ℕ}
    (target result : ℕ → ℕ)
    (hIds : J.ids = (ids : ℤ)) (hOffsets : J.offsets = (offsets : ℤ))
    (hIdsFit : ids+J.b.count ≤ lim.space) (hOffsetsFit : offsets+capacity ≤ lim.space)
    (hTarget : ∀ j < J.b.count, target j < capacity)
    (hRequest : ∀ j < J.b.count, J.request j = (target j : ℤ))
    (hOffset : ∀ j < J.b.count, J.offset j = (result j : ℤ))
    (hRoute : ∀ j < J.b.count, μ (ids+j) = (target j : ℤ) ∧
      μ (offsets+target j) = (result j : ℤ)) :
    J.LightRouted lim μ := by
  constructor
  · intro j hj
    rw [hIds,hRequest j hj,← Nat.cast_add,Int.toNat_natCast]
    exact ⟨by unfold Limits.Addr; omega,(hRoute j hj).1⟩
  · intro j hj
    rw [hOffsets,hRequest j hj,hOffset j hj,← Nat.cast_add,Int.toNat_natCast]
    have ht := hTarget j hj
    exact ⟨by unfold Limits.Addr; omega,(hRoute j hj).2⟩

/-- Combine the descriptor and formula writes with the independently
generated runtime route arrays. -/
theorem SelectorTileScheduledJob.LightRouted.arenaPrepared {w : ℕ}
    {J : SelectorTileScheduledJob w} {lim : Limits} {μ : ℕ → ℤ} {row : ℕ}
    (route : J.LightRouted lim μ)
    (hMeta : Seg μ J.p.metadata.start (J.p.packedMetadata J.h))
    (hCoeffs : Seg μ J.p.leftCoef (J.p.coefficientWords J.F))
    (hRow : Seg μ row J.rowWords) (hScatter : Seg μ J.scatter.desc.toNat J.scatterWords)
    (hRoom : row+11 ≤ lim.space) (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hLeft : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRight : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space) :
    J.LightNonOperands lim μ row :=
  ⟨hRow,hRoom,hMeta,hMetaEnd,hCoeffs,hScatter,hScatterEnd,hLeft,hRight,route.ids,route.offsets⟩

/-- Execute the occupied bucket route, count-injected arena preparation,
and the paired operand builders in one call. -/
def selectorLowGroupedTileReadyBody (pBucket pArena pOperands : ℕ) : Stmt :=
  .call pBucket [v 0,v 1,v 2,v 3] 7 ;;
  .call pArena [v 4,v 3] 7 ;;
  .call pOperands [v 5,v 6] 0

/-- The fixed Light entry takes the bucket visitor's source span and
count, and returns the exact input state of the raw scheduled evaluator. -/
theorem selectorLowGroupedTileReady_meets {lim : Limits} {P : Program}
    {d entry pBucket pArena pOperands routeConfig tile ids arenaConfig leftArgs rightArgs
      row w routeTime arenaTime operandTime : ℕ} {μ : ℕ → ℤ}
    (J : SelectorTileScheduledJob w) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedTileReadyBody pBucket pArena pOperands))
    (hDepth : d < lim.depth)
    (hFit : ∀ x ∈ ([routeConfig,tile,ids,J.b.count,arenaConfig,leftArgs,rightArgs] : List ℕ),
      (x : ℤ) ≤ lim.word)
    (hBucket : Meets lim P pBucket (d+1) [routeConfig,tile,ids,J.b.count] μ routeTime
      (fun _ out => J.LightRouted lim out ∧ ∀ z, keep z → out z = μ z))
    (hArena : ∀ routed, J.LightRouted lim routed → (∀ z, keep z → routed z = μ z) →
      Meets lim P pArena (d+1) [arenaConfig,J.b.count] routed arenaTime
        (fun _ out => J.LightRouted lim out ∧
          Seg out J.p.metadata.start (J.p.packedMetadata J.h) ∧
          Seg out J.p.leftCoef (J.p.coefficientWords J.F) ∧
          Seg out row J.rowWords ∧ Seg out J.scatter.desc.toNat J.scatterWords ∧
          ∀ z, keep z → out z = routed z))
    (hRoom : row+11 ≤ lim.space) (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hLeft : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRight : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hOperands : ∀ ready, J.LightNonOperands lim ready row → (∀ z, keep z → ready z = μ z) →
      Meets lim P pOperands (d+1) [leftArgs,rightArgs] ready operandTime
        (fun _ out => J.LightPrepared lim out row ∧ ∀ z, keep z → out z = ready z)) :
    Meets lim P entry d [routeConfig,tile,ids,J.b.count,arenaConfig,leftArgs,rightArgs] μ
      (routeTime+arenaTime+operandTime+80)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z, keep z → out z = μ z) := by
  have hRC := hFit routeConfig (by simp)
  have hTile := hFit tile (by simp)
  have hIds := hFit ids (by simp)
  have hCount := hFit J.b.count (by simp)
  have hAC := hFit arenaConfig (by simp)
  have hLA := hFit leftArgs (by simp)
  have hRA := hFit rightArgs (by simp)
  apply Meets.of_body he
  unfold selectorLowGroupedTileReadyBody
  light_call hBucket with ret routed hB
  light_call (hArena routed hB.1 hB.2) with ret2 ready hA
  obtain ⟨hRoute,hMeta,hCoeffs,hRow,hScatter,hKeep⟩ := hA
  have hPrep := hRoute.arenaPrepared hMeta hCoeffs hRow hScatter hRoom hScatterEnd hMetaEnd hLeft hRight
  have hK : ∀ z, keep z → ready z = μ z := fun z hz => (hKeep z hz).trans (hB.2 z hz)
  exact Ends.callTo (hOperands ready hPrep hK)
    (fun _ _ h => ⟨h.1,fun z hz => (h.2 z hz).trans (hK z hz)⟩) (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSampledRanks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem selectorHighSampledRanks_order {width : ℕ} (sample : Finset (Fin width))
    (weight : ℕ → ℤ) (hFlag : ∀ i : Fin width, weight i.val ≠ 0 ↔ i ∈ sample) :
    ∃ hCount : selectorLowLocalSupportCount weight width = sample.card,
      ∀ i : Fin sample.card,
        let rank := sample.orderEmbOfFin rfl i
        selectorLowLocalSupportCount weight rank.val = i.val := by
  let e : {j : Fin width // weight j.val ≠ 0} ≃ ↥sample :=
    Equiv.subtypeEquivRight hFlag
  let rankE := selectorLowLocalSupportEquiv weight width
  have hCount : selectorLowLocalSupportCount weight width = sample.card := by
    have h := Fintype.card_congr (rankE.symm.trans e)
    simpa only [Fintype.card_fin,Fintype.card_coe] using h
  refine ⟨hCount,?_⟩
  let code : ↥sample ≃ Fin sample.card := (e.symm.trans rankE).trans (finCongr hCount)
  have hCode (j : ↥sample) : (code j).val = selectorLowLocalSupportCount weight j.val.val := rfl
  have hStrict : StrictMono code := by
    intro i j h
    show (code i).val < (code j).val
    rw [hCode,hCode]
    have hi : weight i.val.val ≠ 0 := (hFlag i.val).mpr i.property
    have hlt : i.val.val < j.val.val := h
    have hstep := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt hlt)
    rw [selectorLowLocalSupportCount,if_neg hi] at hstep
    omega
  have hOrder : (fun j => (code.symm j).val) = sample.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun j => (code.symm j).property) (fun i j h => by
      change (code.symm i : ↥sample) < code.symm j
      by_contra! hn
      have hp := hStrict.monotone hn
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hp
      exact (not_le.mpr h) hp)
  intro i
  change selectorLowLocalSupportCount weight (sample.orderEmbOfFin rfl i).val = i.val
  rw [← hOrder,← hCode,Equiv.apply_symm_apply]

/-- Compact the authenticated sampled-membership row in numeric rank
order. The output matches the canonical sorted catalog used by the
directory and native decoder. -/
theorem selectorHighOwnerSampledRanks_meets {lim : Limits} {P : Program}
    {d entry src width dstRanks dstWeights : ℕ} {μ : ℕ → ℤ}
    (sample : Finset (Fin width)) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowLocalSupportBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : src+width ≤ lim.space)
    (hRanks : dstRanks+width ≤ lim.space) (hWeights : dstWeights+width ≤ lim.space)
    (hSep : Apart dstRanks width dstWeights width)
    (hSR : Apart src width dstRanks width) (hSW : Apart src width dstWeights width)
    (hData : ∀ j < width, μ (src+j) = weight j ∧ |weight j| ≤ lim.word)
    (hFlag : ∀ i : Fin width, weight i.val ≠ 0 ↔ i ∈ sample) :
    Meets lim P entry d [src,width,dstRanks,dstWeights,1] μ (90*width+20)
      (fun ret out =>
        ret = (sample.card : ℤ) ∧
        (∀ i : Fin sample.card,
          let rank := sample.orderEmbOfFin rfl i
          out (dstRanks+i.val) = (rank.val : ℤ) ∧ out (dstWeights+i.val) = weight rank.val) ∧
        ∀ z, Outside dstRanks width z → Outside dstWeights width z → out z = μ z) := by
  obtain ⟨hc,hOrder⟩ := selectorHighSampledRanks_order sample weight hFlag
  refine (selectorLowLocalSupport_meets (d := d) weight he hSpace hOne hSrc hRanks hWeights
    hSep hSR hSW hData (by simp; omega)).mono le_rfl ?_
  intro ret out h
  refine ⟨by simpa only [hc] using h.1,?_,h.2.2⟩
  intro i
  let rank := sample.orderEmbOfFin rfl i
  have hm : rank ∈ sample := sample.orderEmbOfFin_mem rfl i
  have hr := h.2.1 rank.val rank.isLt ((hFlag rank).mpr hm)
  have hRank : selectorLowLocalSupportCount weight rank.val = i.val := hOrder i
  simpa only [Nat.mul_one,hRank] using hr

/-- Pass the actual compacted rank count into the catalog decoder. -/
def selectorHighOwnerSampledDecodeBody (pCompact pDecode : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3,k 1] 11 ;;
  .call pDecode [v 11,v 4,v 2,v 5,v 6,v 7,v 8,v 9,v 10] 0

theorem selectorHighOwnerSampledDecode_meets {lim : Limits} {P : Program}
    {d entry pCompact pDecode src width dstRanks dstWeights size places radix fr powers bits dst fuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (sample : Finset (Fin width)) (weight : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighOwnerSampledDecodeBody pCompact pDecode))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : src+width ≤ lim.space)
    (hRanks : dstRanks+width ≤ lim.space) (hWeights : dstWeights+width ≤ lim.space)
    (hSep : Apart dstRanks width dstWeights width)
    (hSR : Apart src width dstRanks width) (hSW : Apart src width dstWeights width)
    (hData : ∀ j < width, μ (src+j) = weight j ∧ |weight j| ≤ lim.word)
    (hFlag : ∀ i : Fin width, weight i.val ≠ 0 ↔ i ∈ sample)
    (hDecode : ∀ mid,
      (∀ i : Fin sample.card,
        let rank := sample.orderEmbOfFin rfl i
        mid (dstRanks+i.val) = (rank.val : ℤ) ∧ mid (dstWeights+i.val) = weight rank.val) →
      (∀ z, Outside dstRanks width z → Outside dstWeights width z → mid z = μ z) →
      Meets lim P pDecode (d+1) [sample.card,size,dstRanks,places,radix,fr,powers,bits,dst] mid fuel Post) :
    Meets lim P entry d [src,width,dstRanks,dstWeights,size,places,radix,fr,powers,bits,dst] μ
      (90*width+20+fuel+25) Post := by
  apply Meets.of_body he
  unfold selectorHighOwnerSampledDecodeBody
  have hCompactRun := selectorHighOwnerSampledRanks_meets (d := d+1) sample weight hCompact
    hSpace hOne hSrc hRanks hWeights hSep hSR hSW hData hFlag
  light_call hCompactRun with ret mid hPost
  obtain ⟨rfl,hRankData,hFrame⟩ := hPost
  exact Ends.callTo (hDecode mid hRankData hFrame) (fun _ _ h => h) (by light_side)
    hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileOccupied` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Compute the live request count for every tile from the sorted
bucket directory. Zero counts become absent entries in the compactor. -/
def selectorLowOccupiedTileCountsBody : Stmt :=
  .for 3 (v 0) (
    .store (v 2 +' v 3) (M (v 1 +' v 3 +' k 1) -' M (v 1 +' v 3))) ;;
  .set 0 (k 0)

theorem selectorLowOccupiedTileCounts_meets {lim : Limits} {P : Program}
    {d entry buckets ptr counts requests : ℕ} {μ : ℕ → ℤ} (start : ℕ → ℕ)
    (he : P[entry]? = some selectorLowOccupiedTileCountsBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hPtr : ptr+buckets+1 ≤ lim.space) (hCounts : counts+buckets ≤ lim.space)
    (hFit : (requests : ℤ) ≤ lim.word) (hLast : start buckets ≤ requests)
    (hSep : Apart ptr (buckets+1) counts buckets) (hMono : Monotone start)
    (hRead : ∀ j ≤ buckets, μ (ptr+j) = (start j : ℤ)) :
    Meets lim P entry d [buckets,ptr,counts] μ (50*buckets+20) (fun _ out =>
      (∀ j < buckets, out (counts+j) = ((start (j+1)-start j : ℕ) : ℤ)) ∧
      SameOutside μ out counts buckets) := by
  let f (j : ℕ) : ℤ := ((start (j+1)-start j : ℕ) : ℤ)
  apply Meets.of_body he
  unfold selectorLowOccupiedTileCountsBody
  refine Ends.next (50*buckets+10) (Ends.forScratch [] (fun j mem => mem = wrote μ counts f j)
    buckets 40 wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj h
    subst mem
    have hs := hMono (show j ≤ buckets by omega)
    have ht := hMono (show j+1 ≤ buckets by omega)
    have hNext : ((ptr : ℤ)+(j : ℤ)+1).toNat = ptr+(j+1) := by omega
    have hCur : ((ptr : ℤ)+(j : ℤ)).toNat = ptr+j := by omega
    have hr0 : wrote μ counts f j (ptr+j) = (start j : ℤ) :=
      (wrote_rest (by unfold Apart at hSep; omega)).trans (hRead j hj.le)
    have hr1 : wrote μ counts f j (ptr+(j+1)) = (start (j+1) : ℤ) :=
      (wrote_rest (by unfold Apart at hSep; omega)).trans (hRead (j+1) (by omega))
    have hf : f j = (start (j+1) : ℤ)-(start j : ℤ) := Nat.cast_sub (hMono (by omega))
    exact Ends.storeTo (counts+j) (f j) (wrote_succ (μ := μ) (dst := counts) (f := f) (j := j))
      (by light_side [hNext,hCur,hr0,hr1,hf]) (by light_time)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := counts) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := counts) (f := f) le_rfl⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

/-- Materialize the list of occupied dense tile keys and retain each
tile's request count. The list is in the stable sort's key order. -/
def selectorLowOccupiedTilesBody (pCounts pCompact : ℕ) : Stmt :=
  .call pCounts [v 0,v 1,v 2] 5 ;;
  .call pCompact [v 2,v 0,v 3,v 4,k 1] 0

theorem selectorLowOccupiedTiles_meets {lim : Limits} {P : Program}
    {d entry pCounts pCompact buckets ptr counts keys sizes requests : ℕ} {μ : ℕ → ℤ}
    (start : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOccupiedTilesBody pCounts pCompact))
    (hCountsCode : P[pCounts]? = some selectorLowOccupiedTileCountsBody)
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d < lim.depth)
    (hPtr : ptr+buckets+1 ≤ lim.space) (hCounts : counts+buckets ≤ lim.space)
    (hKeys : keys+buckets ≤ lim.space) (hSizes : sizes+buckets ≤ lim.space)
    (hFit : (requests : ℤ) ≤ lim.word) (hLast : start buckets ≤ requests)
    (hSep : Apart ptr (buckets+1) counts buckets) (hMono : Monotone start)
    (hCountKeys : Apart counts buckets keys buckets) (hCountSizes : Apart counts buckets sizes buckets)
    (hKeysSizes : Apart keys buckets sizes buckets)
    (hRead : ∀ j ≤ buckets, μ (ptr+j) = (start j : ℤ)) :
    let live := (Finset.univ : Finset (Fin buckets)).filter (fun i => start i.val < start (i.val+1))
    Meets lim P entry d [buckets,ptr,counts,keys,sizes] μ (140*buckets+100) (fun ret out =>
      ret = (live.card : ℤ) ∧
      (∀ i : Fin live.card,
        let key := live.orderEmbOfFin rfl i
        out (keys+i.val) = (key.val : ℤ) ∧ out (sizes+i.val) = ((start (key.val+1)-start key.val : ℕ) : ℤ)) ∧
      ∀ z, Outside counts buckets z → Outside keys buckets z → Outside sizes buckets z → out z = μ z) := by
  intro live
  let weight (j : ℕ) : ℤ := ((start (j+1)-start j : ℕ) : ℤ)
  have hFlag (i : Fin buckets) : weight i.val ≠ 0 ↔ i ∈ live := by
    simp [live,weight]
    omega
  have hRun := selectorLowOccupiedTileCounts_meets (d := d+1) (μ := μ) start hCountsCode
    hSpace hOne hPtr hCounts hFit hLast hSep hMono hRead
  apply Meets.of_body he
  unfold selectorLowOccupiedTilesBody
  light_call hRun with ret mid hCountsPost
  have hData (j : ℕ) (hj : j < buckets) : mid (counts+j) = weight j ∧ |weight j| ≤ lim.word := by
    refine ⟨hCountsPost.1 j hj,?_⟩
    have ht := hMono (show j+1 ≤ buckets by omega)
    unfold weight
    rw [abs_of_nonneg (by positivity)]
    omega
  have hRun' := selectorHighOwnerSampledRanks_meets (d := d+1) live weight hCompact hSpace hOne
    hCounts hKeys hSizes hKeysSizes hCountKeys hCountSizes hData hFlag
  exact Ends.callTo hRun' (fun _ out h => ⟨h.1,h.2.1,fun z hc hk hs =>
    (h.2.2 z hk hs).trans (hCountsPost.2 z hc)⟩) (by light_side) hDepth (by light_time)

/-- Every occupied tile owns at least one routed request. -/
theorem selectorLowOccupiedTileCount_le {buckets : ℕ} (start : ℕ → ℕ) (hMono : Monotone start) :
    ((Finset.univ : Finset (Fin buckets)).filter (fun i => start i.val < start (i.val+1))).card ≤
      start buckets := by
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ i : Fin buckets, (start (i.val+1)-start i.val) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = ∑ i ∈ Finset.range buckets, (start (i+1)-start i) := Fin.sum_univ_eq_sum_range (fun i => start (i+1)-start i) buckets
    _ = start buckets-start 0 := by
      induction buckets with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        have h₀ := hMono (show 0 ≤ n by omega)
        have h₁ := hMono (show n ≤ n+1 by omega)
        omega
    _ ≤ _ := Nat.sub_le ..

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileCompactArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowTileCompactArenaExpr (i : ℕ) : Expr :=
  if i = 7 then v 1 +' k 11 *' v 2
  else if i = 14 then v 3
  else M (v 0 +' k (if i < 7 then i else if i < 14 then i-1 else i-2))

/-- Prepare the raw arena for one occupied tile. Insert its live
request count and its compact descriptor row, computed from the
occupied ordinal and the shared dispatch table base. -/
def selectorLowTileCompactArenaBody (pPrepare : ℕ) : Stmt :=
  .call pPrepare ((List.range 20).map selectorLowTileCompactArenaExpr) 0

def selectorLowTileCompactArenaArgs (μ : ℕ → ℤ) (config base ordinal count : ℕ) : List ℤ :=
  (List.range 20).map fun i => if i = 7 then ((base+11*ordinal : ℕ) : ℤ)
    else if i = 14 then (count : ℤ)
    else μ (config+(if i < 7 then i else if i < 14 then i-1 else i-2))

def SelectorTileScheduledJob.compactArenaConfig {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch : ℕ) : List ℤ :=
  let all := J.prepareArgs scratch 0
  all.take 7 ++ (all.drop 8).take 6 ++ all.drop 15

@[simp] theorem SelectorTileScheduledJob.compactArenaConfig_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch : ℕ) :
    (J.compactArenaConfig scratch).length = 18 := rfl

theorem SelectorTileScheduledJob.compactArenaConfig_args {w : ℕ}
    {μ : ℕ → ℤ} {config scratch base ordinal : ℕ} (J : SelectorTileScheduledJob w)
    (hLoad : Seg μ config (J.compactArenaConfig scratch)) :
    selectorLowTileCompactArenaArgs μ config base ordinal J.b.count = J.prepareArgs scratch (base+11*ordinal) := by
  apply List.ext_getElem
  · simp [selectorLowTileCompactArenaArgs]
  · intro i hi hi'
    have h20 : i < 20 := by simpa using hi'
    have hr (j : ℕ) (hj : j < 18) := hLoad.get (i := j) (by simpa using hj)
    simp only [selectorLowTileCompactArenaArgs,List.getElem_map,List.getElem_range]
    interval_cases i <;>
      simp [SelectorTileScheduledJob.compactArenaConfig,SelectorTileScheduledJob.prepareArgs,
        SelectorTileScheduledJob.dispatchRowArgs] at hr ⊢ <;>
      first | rfl | simpa using hr 0 (by decide) | (apply hr; decide)

theorem selectorLowTileCompactArena_meets {lim : Limits} {P : Program}
    {d entry pPrepare config base ordinal count time : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowTileCompactArenaBody pPrepare))
    (hDepth : d < lim.depth) (hConfig : config+18 ≤ lim.space)
    (hRow : base+11*ordinal+11 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (11 : ℤ) ≤ lim.word)
    (hRun : Meets lim P pPrepare (d+1) (selectorLowTileCompactArenaArgs μ config base ordinal count) μ time post) :
    Meets lim P entry d [config,base,ordinal,count] μ (time+175) post := by
  have hMul : (11 : ℤ)*ordinal ≤ lim.word := by omega
  have hAddr : ((base+11*ordinal : ℕ) : ℤ) = (base : ℤ)+11*(ordinal : ℤ) := by
    simp [Nat.cast_add,Nat.cast_mul]
  have hSafe (i : ℕ) (hi : i < 20) :
      (selectorLowTileCompactArenaExpr i).Safe lim ⟨frame [config,base,ordinal,count],μ⟩ := by
    by_cases h : i = 7
    · subst i
      light_side [selectorLowTileCompactArenaExpr]
    · by_cases hc : i = 14
      · simp [selectorLowTileCompactArenaExpr,hc,Expr.Safe]
      · have hi' : (if i < 7 then i else if i < 14 then i-1 else i-2) < 18 := by
          split <;> (try split) <;> omega
        simp [selectorLowTileCompactArenaExpr,h,hc,Expr.Safe,Limits.Addr,abs_le]
        omega
  have hRead (i : ℕ) :
      (selectorLowTileCompactArenaExpr i).val ⟨frame [config,base,ordinal,count],μ⟩ =
        if i = 7 then ((base+11*ordinal : ℕ) : ℤ) else if i = 14 then (count : ℤ)
        else μ (config+(if i < 7 then i else if i < 14 then i-1 else i-2)) := by
    by_cases h : i = 7
    · subst i
      simp [selectorLowTileCompactArenaExpr,Expr.val,Op.eval,hAddr]
    · by_cases hc : i = 14
      · simp [selectorLowTileCompactArenaExpr,hc,Expr.val]
      · simp only [selectorLowTileCompactArenaExpr,h,hc,ite_false,Expr.val,Op.eval]
        change μ ((config : ℤ)+↑(if i < 7 then i else if i < 14 then i-1 else i-2 : ℕ)).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast]
  have hArgsCost : (List.map (Expr.cost ∘ selectorLowTileCompactArenaExpr) (List.range 20)).sum ≤ 155 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowTileCompactArenaBody
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · unfold selectorLowTileCompactArenaArgs
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hRead i)
  · simp only [List.map_map]
    omega

/-- Execute the occupied bucket route, count-injected arena preparation,
and the paired operand builders in one call. -/
def selectorLowGroupedTileCompactReadyBody (pBucket pArena pOperands : ℕ) : Stmt :=
  .call pBucket [v 0,v 1,v 2,v 3] 9 ;;
  .call pArena [v 4,v 5,v 6,v 3] 9 ;;
  .call pOperands [v 7,v 8] 0

/-- The fixed Light entry takes the bucket visitor's source span and
count, and returns the exact input state of the raw scheduled evaluator. -/
theorem selectorLowGroupedTileCompactReady_meets {lim : Limits} {P : Program}
    {d entry pBucket pArena pOperands routeConfig tile ids arenaConfig base ordinal leftArgs rightArgs
      w routeTime arenaTime operandTime : ℕ} {μ : ℕ → ℤ}
    (J : SelectorTileScheduledJob w) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedTileCompactReadyBody pBucket pArena pOperands))
    (hDepth : d < lim.depth)
    (hFit : ∀ x ∈ ([routeConfig,tile,ids,J.b.count,arenaConfig,base,ordinal,leftArgs,rightArgs] : List ℕ),
      (x : ℤ) ≤ lim.word)
    (hBucket : Meets lim P pBucket (d+1) [routeConfig,tile,ids,J.b.count] μ routeTime
      (fun _ out => J.LightRouted lim out ∧ ∀ z, keep z → out z = μ z))
    (hArena : ∀ routed, J.LightRouted lim routed → (∀ z, keep z → routed z = μ z) →
      Meets lim P pArena (d+1) [arenaConfig,base,ordinal,J.b.count] routed arenaTime
        (fun _ out => J.LightRouted lim out ∧
          Seg out J.p.metadata.start (J.p.packedMetadata J.h) ∧
          Seg out J.p.leftCoef (J.p.coefficientWords J.F) ∧
          Seg out (base+11*ordinal) J.rowWords ∧ Seg out J.scatter.desc.toNat J.scatterWords ∧
          ∀ z, keep z → out z = routed z))
    (hRoom : base+11*ordinal+11 ≤ lim.space) (hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space)
    (hMetaEnd : J.p.metadata.start+51 ≤ lim.space)
    (hLeft : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space)
    (hRight : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space)
    (hOperands : ∀ ready, J.LightNonOperands lim ready (base+11*ordinal) → (∀ z, keep z → ready z = μ z) →
      Meets lim P pOperands (d+1) [leftArgs,rightArgs] ready operandTime
        (fun _ out => J.LightPrepared lim out (base+11*ordinal) ∧ ∀ z, keep z → out z = ready z)) :
    Meets lim P entry d [routeConfig,tile,ids,J.b.count,arenaConfig,base,ordinal,leftArgs,rightArgs] μ
      (routeTime+arenaTime+operandTime+95)
      (fun _ out => J.LightPrepared lim out (base+11*ordinal) ∧ ∀ z, keep z → out z = μ z) := by
  have hRC := hFit routeConfig (by simp)
  have hTile := hFit tile (by simp)
  have hIds := hFit ids (by simp)
  have hCount := hFit J.b.count (by simp)
  have hAC := hFit arenaConfig (by simp)
  have hBase := hFit base (by simp)
  have hOrd := hFit ordinal (by simp)
  have hLA := hFit leftArgs (by simp)
  have hRA := hFit rightArgs (by simp)
  apply Meets.of_body he
  unfold selectorLowGroupedTileCompactReadyBody
  light_call hBucket with ret routed hB
  light_call (hArena routed hB.1 hB.2) with ret2 ready hA
  obtain ⟨hRoute,hMeta,hCoeffs,hRow,hScatter,hKeep⟩ := hA
  have hPrep := hRoute.arenaPrepared hMeta hCoeffs hRow hScatter hRoom hScatterEnd hMetaEnd hLeft hRight
  have hK : ∀ z, keep z → ready z = μ z := fun z hz => (hKeep z hz).trans (hB.2 z hz)
  exact Ends.callTo (hOperands ready hPrep hK)
    (fun _ _ h => ⟨h.1,fun z hz => (h.2 z hz).trans (hK z hz)⟩) (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowPackedGatherJobRecords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A packed-mask request and its selected channel and degree describe
the same canonical coefficient job as the key sweep. -/
def SelectorLowPackedMaskRequest.toCanonicalJob {M k : ℕ}
    (q : SelectorLowPackedMaskRequest k) (src degree : ℕ)
    (channel : Finset (LowRunSite M)) : SelectorLowCanonicalJobSpec M k where
  src := src
  degree := degree
  inside := q.inside
  insideDecidable := q.insideDecidable
  cap := q.cap
  group := lowWindowMixedGroupKey q.inside q.labels
  slot := q.slot
  channel := channel

theorem SelectorLowPackedMaskRequest.keys_toCanonicalJob {M k : ℕ}
    (q : SelectorLowPackedMaskRequest k) (src degree : ℕ) (channel : Finset (LowRunSite M)) :
    let job := q.toCanonicalJob src degree channel
    q.keys = selectorLowPackedWindowSourceKeys job.inside job.cap job.group job.slot := rfl

theorem selectorLowPrivateBuffers_double (a b k : ℕ) :
    selectorLowPrivateBuffers a b (k+k) = (a,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+(k+1) = (k+k)+1+1 by omega]
    simp [selectorLowPrivateBuffers,ih]

private def selectorLowGatherJobRecordExprs : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 9 +' v 10,v 9 +' k 2 *' v 10,v 9 +' k 3 *' v 10,
    v 9 +' v 10,v 11,v 12 *' v 13,v 14,v 13,v 15,v 16]

/-- Derive the ping-pong bases and the root volume while emitting a row.
The input consists of the output base, the shared arena and root scalars,
then the three request-specific channel scalars. -/
def selectorLowGatherJobRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowGatherJobRecordExprs

def selectorLowGatherJobRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowGatherJobRecordExprs

theorem selectorLowGatherJobRecord_meets {lim : Limits} {P : Program}
    {d entry dst src flags fields k scratch ranks weights descriptors arena capacity base rootCount
      stride channelRank degree : ℕ} {factor : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowGatherJobRecordBody)
    (hDst : dst+19 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word)
    (hWords : ∀ w ∈ ([src,flags,fields,k,scratch,ranks,weights,descriptors,arena,capacity,base,
      rootCount,stride,channelRank,degree] : List ℤ), w ≤ lim.word)
    (hArena : ((arena+3*capacity : ℕ) : ℤ) ≤ lim.word)
    (hVolume : ((rootCount*stride : ℕ) : ℤ) ≤ lim.word) (_hFactor : |factor| ≤ lim.word) :
    Meets lim P entry d
      [dst,src,flags,fields,k,scratch,ranks,weights,descriptors,arena,capacity,base,
        rootCount,stride,channelRank,degree,factor] μ selectorLowGatherJobRecordTime
      (fun _ out => Seg out dst (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks
        weights descriptors arena (arena+capacity) (arena+2*capacity) (arena+3*capacity)
        (arena+capacity) base (rootCount*stride) channelRank stride degree factor) ∧
        SameOutside μ out dst 19) := by
  let loc : List ℤ := [dst,src,flags,fields,k,scratch,ranks,weights,descriptors,arena,capacity,base,
    rootCount,stride,channelRank,degree,factor]
  let words := selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks weights
    descriptors arena (arena+capacity) (arena+2*capacity) (arena+3*capacity)
    (arena+capacity) base (rootCount*stride) channelRank stride degree factor
  have hs := hWords src (by simp)
  have hf := hWords flags (by simp)
  have hI := hWords fields (by simp)
  have hk := hWords k (by simp)
  have hS := hWords scratch (by simp)
  have hR := hWords ranks (by simp)
  have hW := hWords weights (by simp)
  have hD := hWords descriptors (by simp)
  have hA := hWords arena (by simp)
  have hC := hWords capacity (by simp)
  have hB := hWords base (by simp)
  have hN := hWords rootCount (by simp)
  have hSt := hWords stride (by simp)
  have hCh := hWords channelRank (by simp)
  have hDe := hWords degree (by simp)
  have hMult : 0 ≤ (rootCount : ℤ)*(stride : ℤ) := by positivity
  have hV : (rootCount : ℤ)*(stride : ℤ) ≤ lim.word := by exact_mod_cast hVolume
  apply Meets.of_body he
  unfold selectorLowGatherJobRecordBody selectorLowGatherJobRecordTime
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowGatherJobRecordExprs words μ
    rfl (by simpa [selectorLowGatherJobRecordExprs] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hi' : i < 19 := hi
    interval_cases i <;>
      light_side [loc,words,selectorLowGatherJobRecordExprs,selectorLowSharedDerivedSeedJobArgs,
        Nat.cast_add,Nat.cast_mul]
  · intro out h
    simpa [selectorLowGatherJobRecordExprs,words] using h

private def selectorLowGatherJobSharedExprs : List Expr :=
  (List.range 13).map fun i => M (v 0 +' k i)

private def selectorLowGatherJobChannelExprs : List Expr :=
  (List.range 3).map fun i => M (v 3 +' k i)

/-- The shared input is thirteen common argument words followed by the
pointer to a three-word-per-request channel table. -/
def selectorLowGatherJobRecordLoadBody (pRow : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 13) +' k 3 *' v 1) ;;
  .call pRow (v 2::(selectorLowGatherJobSharedExprs ++ selectorLowGatherJobChannelExprs)) 0

theorem selectorLowGatherJobRecordLoad_meets {lim : Limits} {P : Program}
    {d entry pRow context row dst channels rowTime : ℕ}
    {commons channel : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowGatherJobRecordLoadBody pRow))
    (hDepth : d < lim.depth) (hContext : context+14 ≤ lim.space)
    (hChannel : channels+3*row+3 ≤ lim.space) (_hDst : dst ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (13 : ℤ) ≤ lim.word)
    (hCommonsLen : commons.length=13) (hChannelLen : channel.length=3)
    (hCommons : Seg μ context commons) (hChannels : μ (context+13) = (channels : ℤ))
    (hRead : Seg μ (channels+3*row) channel)
    (hRow : Meets lim P pRow (d+1) ((dst : ℤ)::(commons++channel)) μ rowTime post) :
    Meets lim P entry d [context,row,dst] μ (rowTime+170) post := by
  let addr := channels+3*row
  let loc : List ℤ := [context,row,dst,addr]
  have hAddr : ((context : ℤ)+13).toNat = context+13 := by omega
  have hNat : (addr : ℤ) = (channels : ℤ)+3*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hCtxFit (i : ℕ) (hi : i<13) : (context : ℤ)+i ≤ lim.word := by omega
  have hRowFit (i : ℕ) (hi : i<3) : (addr : ℤ)+i ≤ lim.word := by dsimp [addr]; omega
  have hCtxPtr (i : ℕ) (hi : i<13) : ((context : ℤ)+i).toNat = context+i := by omega
  have hRowPtr (i : ℕ) (hi : i<3) : ((addr : ℤ)+i).toNat = addr+i := by omega
  have hSafeCtx : ∀ e ∈ selectorLowGatherJobSharedExprs, e.Safe lim ⟨frame loc,μ⟩ := by
    intro e hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    have := hCtxFit i hi'
    simp [loc,Limits.Addr,abs_le]
    omega
  have hSafeRow : ∀ e ∈ selectorLowGatherJobChannelExprs, e.Safe lim ⟨frame loc,μ⟩ := by
    intro e hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    have := hRowFit i hi'
    simp [loc,Limits.Addr,abs_le]
    dsimp [addr] at *
    omega
  have hValuesCtx : selectorLowGatherJobSharedExprs.map (fun e => e.val ⟨frame loc,μ⟩) = commons := by
    apply List.ext_getElem
    · simp [selectorLowGatherJobSharedExprs,hCommonsLen]
    · intro i hi hi'
      have h := hCommons.get hi'
      have hi13 : i<13 := by omega
      simpa [selectorLowGatherJobSharedExprs,loc,Expr.val,Op.eval,hCtxPtr i hi13] using h
  have hValuesRow : selectorLowGatherJobChannelExprs.map (fun e => e.val ⟨frame loc,μ⟩) = channel := by
    apply List.ext_getElem
    · simp [selectorLowGatherJobChannelExprs,hChannelLen]
    · intro i hi hi'
      have h := hRead.get hi'
      have hi3 : i<3 := by omega
      have hp := hRowPtr i hi3
      rw [hNat] at hp
      simpa [selectorLowGatherJobChannelExprs,loc,Expr.val,Op.eval,hp,addr] using h
  have hExprTime : ((v 2::(selectorLowGatherJobSharedExprs ++ selectorLowGatherJobChannelExprs)).map Expr.cost).sum ≤ 100 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowGatherJobRecordLoadBody
  light_set (addr : ℤ) using hAddr,hChannels,hNat
  refine Ends.callTo hRow (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · light_side
      · exact (List.mem_append.mp hm).elim (hSafeCtx e) (hSafeRow e)
    · change (v 2::(selectorLowGatherJobSharedExprs ++ selectorLowGatherJobChannelExprs)).map
          (fun e => e.val ⟨frame loc,μ⟩) = _
      simp only [List.map_cons,List.map_append,hValuesCtx,hValuesRow]
      rfl
  · simp only [Expr.cost]
    omega

def SelectorLowCanonicalJobArena.gatherCommons {lim : Limits} {k : ℕ} {keep : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep) (src base rootCount stride : ℕ) : List ℤ :=
  [src,A.flags,A.input,k,A.scratch,A.ranks,A.localWeights,A.descriptors,A.arena,A.capacity,
    base,rootCount,stride]

def SelectorLowCanonicalJobSpec.gatherChannel {M k : ℕ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) : List ℤ :=
  [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,q.channelFactor right]

def selectorLowGatherJobRecordsTime (count : ℕ) : ℕ :=
  count*(selectorLowGatherJobRecordTime+225)+5

set_option maxHeartbeats 1400000 in
/-- Build the complete 19-word descriptor table for the same canonical
packed-mask requests that populate the parallel key table. The shared
scratch and root pointers are read once per request. -/
theorem selectorLowPackedGatherJobRecords_meets {lim : Limits} {P : Program}
    {d entry pLoad pRow context channels base jobBase count k M src stride : ℕ} {μ : ℕ → ℤ}
    {arenaKeep : ℕ → Prop} (A : SelectorLowCanonicalJobArena lim k arenaKeep)
    (request : Fin count → SelectorLowPackedMaskRequest k)
    (degree : Fin count → ℕ) (channel : Fin count → Finset (LowRunSite M))
    (right : Bool) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowGatherJobRecordLoadBody pRow))
    (hRow : P[pRow]? = some selectorLowGatherJobRecordBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (19 : ℤ) ≤ lim.word)
    (hCtx : context+14 ≤ lim.space) (hChannel : channels+3*count ≤ lim.space)
    (hDst : jobBase+19*count ≤ lim.space)
    (hKeepDst : ∀ z, keep z → Outside jobBase (19*count) z)
    (hKeepCtx : ∀ i<14, keep (context+i))
    (hKeepChannel : ∀ i : Fin count, ∀ j<3, keep (channels+3*i.val+j))
    (hCommons : Seg μ context (A.gatherCommons src base (2^M) stride))
    (hChannels : μ (context+13) = (channels : ℤ))
    (hChannelRow : ∀ i : Fin count, Seg μ (channels+3*i.val)
      (((request i).toCanonicalJob src (degree i) (channel i)).gatherChannel right))
    (hCommonsWord : ∀ w ∈ A.gatherCommons src base (2^M) stride, w ≤ lim.word)
    (hChannelWord : ∀ i : Fin count, ∀ w ∈
      (((request i).toCanonicalJob src (degree i) (channel i)).gatherChannel right),
      |w| ≤ lim.word)
    (hVolume : ((2^M*stride : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [context,jobBase,count,19,0] μ (selectorLowGatherJobRecordsTime count)
      (fun _ out => (∀ i : Fin count, Seg out (jobBase+19*i.val)
        (A.args ((request i).toCanonicalJob src (degree i) (channel i)) right base stride)) ∧
        ∀ z, keep z → out z = μ z) := by
  let record (i : Fin count) := A.args ((request i).toCanonicalJob src (degree i) (channel i)) right base stride
  let cell (i j : ℕ) := if h : i<count then (record ⟨i,h⟩)[j]?.getD 0 else 0
  have hArena : ((A.arena+3*A.capacity : ℕ) : ℤ) ≤ lim.word := by
    have h := A.arenaFit
    exact (Int.ofNat_le.mpr (by omega)).trans hSpace
  refine (selectorLowOuterBlocks_meets (width := 19) (base := jobBase) (count := count)
    cell keep (fun _ => selectorLowGatherJobRecordTime+170) he (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_).mono ?_ ?_
  · intro j hj mid hFrame
    let i : Fin count := ⟨j,hj⟩
    let q := (request i).toCanonicalJob src (degree i) (channel i)
    let nr := (selectorLowPrivateChannelRank (q.normalRare right)).val
    let f := q.channelFactor right
    have hFacts (w : ℤ) (hw : w ∈ ([src,A.flags,A.input,k,A.scratch,A.ranks,A.localWeights,
        A.descriptors,A.arena,A.capacity,base,((2^M : ℕ) : ℤ),stride,nr,q.degree] : List ℤ)) :
        w ≤ lim.word := by
      rw [show ([src,A.flags,A.input,k,A.scratch,A.ranks,A.localWeights,A.descriptors,A.arena,
        A.capacity,base,((2^M : ℕ) : ℤ),stride,nr,q.degree] : List ℤ) =
        A.gatherCommons src base (2^M) stride ++ [(nr : ℤ),(q.degree : ℤ)] by rfl,List.mem_append] at hw
      rcases hw with h | h
      · exact hCommonsWord w h
      · have hb := hChannelWord i w (by
          change w ∈ ([nr,q.degree,f] : List ℤ)
          simp at h
          rcases h with rfl | rfl <;> simp)
        exact (abs_le.mp hb).2
    have hFactor := hChannelWord i f (by change f ∈ ([nr,q.degree,f] : List ℤ); simp)
    have hRun := selectorLowGatherJobRecord_meets (d := d+2) (μ := mid)
      (dst := jobBase+j*19) hRow (by omega) hSpace (by omega)
      hFacts hArena hVolume hFactor
    have hRecordEq :
        selectorLowSharedDerivedSeedJobArgs src A.flags A.input k A.scratch A.ranks A.localWeights
          A.descriptors A.arena (A.arena+A.capacity) (A.arena+2*A.capacity) (A.arena+3*A.capacity)
          (A.arena+A.capacity) base (2^M*stride) nr stride q.degree f = record i := by
      change _ = A.args q right base stride
      simp [SelectorLowCanonicalJobArena.args,selectorLowPrivateBuffers_double,q,nr,f,
        SelectorLowPackedMaskRequest.toCanonicalJob]
    have hCommonsNow : Seg mid context (A.gatherCommons src base (2^M) stride) := by
      intro a ha
      have ha' : a<13 := ha
      exact (hFrame _ (hKeepCtx a (by omega))).trans (hCommons a ha)
    have hChanNow : Seg mid (channels+3*j) (q.gatherChannel right) := by
      intro a ha
      have ha' : a<3 := ha
      exact (hFrame _ (hKeepChannel i a ha')).trans (hChannelRow i a ha)
    have hLoadRun := selectorLowGatherJobRecordLoad_meets (d := d+1) (μ := mid) hLoad (by omega)
      hCtx (by omega) (by omega) hSpace (by omega)
      (show (A.gatherCommons src base (2^M) stride).length=13 from rfl)
      (show (q.gatherChannel right).length=3 from rfl) hCommonsNow
      ((hFrame _ (hKeepCtx 13 (by decide))).trans hChannels) hChanNow hRun
    refine hLoadRun.mono le_rfl ?_
    intro _ out hOut
    rw [hRecordEq] at hOut
    refine ⟨?_,?_⟩
    · intro a ha
      have ha' : a<(record i).length := ha
      simp only [cell,dif_pos hj]
      change out (jobBase+j*19+a) = (record i)[a]?.getD 0
      rw [List.getElem?_eq_getElem ha']
      exact hOut.1 a ha'
    · intro z hz
      apply hOut.2 z
      unfold Outside
      rcases hz with hz | hz
      · have hh := hKeepDst z hz
        unfold Outside at hh
        omega
      · omega
  · unfold selectorLowGatherJobRecordsTime
    simp [Nat.add_assoc]
  · intro _ out h
    refine ⟨?_,h.2⟩
    intro i a ha
    have ha' : a<19 := ha
    have hh := h.1 i.val i.isLt a ha'
    change out (jobBase+i.val*19+a) = cell i.val a at hh
    simpa only [cell,dif_pos i.isLt,record,List.getElem?_eq_getElem ha,Option.getD_some,
      Nat.mul_comm 19] using hh

end APSPResearch

end

/-! ### merged from `OracleLightPackedBucketInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowPackedBucketMemory (μ : ℕ → ℤ) (cfg ids start count : ℕ) :=
  Function.update (Function.update μ (cfg+62) (((ids+start : ℕ) : ℤ))) (cfg+63) (count : ℤ)

/-- Track the existing bucket entry. It installs both live dynamic
configuration fields and calls the ranked phase at the bucket's output cursor. -/
theorem oracleLightSelectorLowBucketRankedPhase_initialized
    {lim : Limits} {P : Program} {d t pRanked cfg rank ids output start count : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {ranked : Stmt}
    (hRanked : P[pRanked]? = some ranked)
    (hIDsBase : μ (cfg+64) = (ids : ℤ)) (hOutBase : μ (cfg+65) = (output : ℤ))
    (hIDsLive : (cfg : ℤ)+64 ∈ r) (hOutLive : (cfg : ℤ)+65 ∈ r)
    (h : Exec lim P d (selectorLowBucketRankedPhaseBody pRanked)
      ⟨frame [cfg,rank,((ids+start : ℕ) : ℤ),count],μ⟩ out t)
    (hRun : ∀ after work ready, r ⊆ ready → (cfg : ℤ)+62 ∈ ready → (cfg : ℤ)+63 ∈ ready →
      Exec lim P (d+1) ranked
        ⟨frame [cfg,rank,((output+start : ℕ) : ℤ)],selectorLowPackedBucketMemory μ cfg ids start count⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) ranked
        ⟨frame [cfg,rank,((output+start : ℕ) : ℤ)],selectorLowPackedBucketMemory μ cfg ids start count⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowBucketRankedPhaseBody pRanked)
      ⟨frame [cfg,rank,((ids+start : ℕ) : ℤ),count],μ⟩ out t r final := by
  let ready := insert ((cfg : ℤ)+63) (insert ((cfg : ℤ)+62) r)
  have hKeep : r ⊆ ready := fun _ hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
  have hIDs : (selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+64).toNat = (ids : ℤ) := by
    rw [show ((cfg : ℤ)+64).toNat = cfg+64 by omega]
    simpa [selectorLowPackedBucketMemory,Function.update_of_ne (show cfg+64 ≠ cfg+62 by omega),
      Function.update_of_ne (show cfg+64 ≠ cfg+63 by omega)] using hIDsBase
  have hOut : (selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+65).toNat = (output : ℤ) := by
    rw [show ((cfg : ℤ)+65).toNat = cfg+65 by omega]
    simpa [selectorLowPackedBucketMemory,Function.update_of_ne (show cfg+65 ≠ cfg+62 by omega),
      Function.update_of_ne (show cfg+65 ≠ cfg+63 by omega)] using hOutBase
  unfold selectorLowBucketRankedPhaseBody at h ⊢
  cases h with | seq hSaveIDs hTail =>
  cases hTail with | seq hSaveCount hTail =>
  cases hTail with | seq hIndex hCall =>
  cases hSaveIDs with | store hSaveIDsAddr hSaveIDVal hSaveIDsFit =>
  cases hSaveCount with | store hSaveCountAddr hSaveCountVal hSaveCountFit =>
  cases hIndex with | set hIndex =>
  cases hCall with | @call _ _ result _ _ _ _ work hArgs hCode hDepth hCall =>
  rw [hRanked,Option.some.injEq] at hCode
  cases hCode
  have hCall' : Exec lim P (d+1) ranked
      ⟨frame [cfg,rank,((output+start : ℕ) : ℤ)],selectorLowPackedBucketMemory μ cfg ids start count⟩ result work := by
    change Exec lim P (d+1) ranked
      ⟨frame [cfg,rank,(selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+65).toNat +
        ((((ids+start : ℕ) : ℤ)) - (selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+64).toNat)],
        selectorLowPackedBucketMemory μ cfg ids start count⟩ result work at hCall
    simpa [hIDs,hOut,Nat.cast_add] using hCall
  obtain ⟨final,hTrack⟩ := hRun result work ready hKeep (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _) hCall'
  refine ⟨final,.seq
    (.store hSaveIDsAddr hSaveIDVal hSaveIDsFit (by trivial) (by trivial))
    (.seq (.store hSaveCountAddr hSaveCountVal hSaveCountFit (by trivial) (by trivial))
      (.seq (.set hIndex ?_) (.call (σ' := result) hArgs ?_ hRanked hDepth ?_)))⟩
  · exact ⟨trivial,⟨⟨trivial,trivial⟩,hKeep hIDsLive⟩⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · exact ⟨⟨⟨trivial,trivial⟩,hKeep hOutLive⟩,trivial⟩
  · change OracleNativeInitializedExec lim P (d+1) ranked
      ⟨frame [cfg,rank,(selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+65).toNat +
        ((((ids+start : ℕ) : ℤ)) - (selectorLowPackedBucketMemory μ cfg ids start count) ((cfg : ℤ)+64).toNat)],
        selectorLowPackedBucketMemory μ cfg ids start count⟩ result work ready final
    simpa [hIDs,hOut,Nat.cast_add] using hTrack

/-- The concrete bucket updates leave the authenticated static tail
available and insert precisely the current bucket's request count. -/
theorem selectorLowConfiguredPackedPhaseArgs_afterBucket {μ : ℕ → ℤ}
    {cfg dst ids start keyContext keys count k powers radices recordContext jobs
      rootContext rootBase rootCount rootWidth : ℕ}
    (hStatic : Seg μ (cfg+68) ([keyContext,keys,k,powers,radices,recordContext,
      jobs,rootContext,rootBase,rootCount,rootWidth] : List ℤ)) :
    selectorLowConfiguredPackedPhaseArgs
      (selectorLowPackedBucketMemory μ cfg ids start count) cfg dst =
        ([keyContext,keys,count,k,powers,radices,
          recordContext,jobs,rootContext,rootBase,rootCount,rootWidth,dst] : List ℤ) := by
  apply selectorLowConfiguredPackedPhaseArgs_eq
  · exact Function.update_self ..
  · apply hStatic.congr
    intro i hi
    simp [selectorLowPackedBucketMemory,Function.update_of_ne (show cfg+68+i ≠ cfg+62 by omega),
      Function.update_of_ne (show cfg+68+i ≠ cfg+63 by omega)]

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_cost`: the extra terms of the fill work are polynomial in the site count
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3mm_rest (T NC F L ℓ nmax m S : ℕ) (hT : (T : ℝ) ≤ (24*((m : ℝ)+1))^F) (hm : m ≤ S)
    (hF : F ≤ S) (hL : L+1 ≤ ℓ) (hn : nmax+2 ≤ 11*(S+1)) (hNC : NC = (nmax+1)^(F*(L+1))) :
    ((T*NC*(F*(L+1)+1)+T*(S+F+1)+1 : ℕ) : ℝ) ≤
      (24^F*11^(F*ℓ)*(ℓ+1)+2*24^F+1)*((S : ℝ)+1)^(F+F*ℓ+1) := by
  set Y : ℝ := (S : ℝ)+1 with hY
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by linarith
  have hmY : (m : ℝ)+1 ≤ Y := by
    have : (m : ℝ) ≤ S := by exact_mod_cast hm
    linarith
  have hFY : (F : ℝ) ≤ S := by exact_mod_cast hF
  have hT' : (T : ℝ) ≤ 24^F*Y^F := by
    refine hT.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnY : ((nmax : ℝ)+1) ≤ 11*Y := by
    have : (nmax : ℝ)+2 ≤ 11*((S : ℝ)+1) := by exact_mod_cast hn
    linarith
  have hNC' : (NC : ℝ) ≤ 11^(F*ℓ)*Y^(F*ℓ) := by
    rw [hNC]; push_cast
    calc ((nmax : ℝ)+1)^(F*(L+1)) ≤ (11*Y)^(F*(L+1)) :=
          pow_le_pow_left₀ (by positivity) hnY _
      _ ≤ (11*Y)^(F*ℓ) := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hL)
      _ = _ := mul_pow _ _ _
  have hℓ : (L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
  have hc : ((F : ℝ)*(L+1)+1) ≤ (ℓ+1)*Y := by
    have h1 : (F : ℝ)*(L+1) ≤ S*ℓ := mul_le_mul hFY hℓ (by positivity) hS0
    have h2 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  have hYp : ∀ k : ℕ, k ≤ F+F*ℓ+1 → Y^k ≤ Y^(F+F*ℓ+1) := fun k hk =>
    pow_le_pow_right₀ hY1 hk
  have hTn : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hNn : (0 : ℝ) ≤ NC := Nat.cast_nonneg _
  have t1 : (T : ℝ)*NC*(F*(L+1)+1) ≤ (24^F*Y^F)*(11^(F*ℓ)*Y^(F*ℓ))*((ℓ+1)*Y) :=
    mul_le_mul (mul_le_mul hT' hNC' hNn (by positivity)) hc (by positivity) (by positivity)
  have t1' : (24^F*Y^F)*(11^(F*ℓ)*Y^(F*ℓ))*((ℓ+1)*Y) =
      24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1) := by ring
  have t2 : (T : ℝ)*(S+F+1) ≤ 24^F*Y^F*(2*Y) := by
    refine mul_le_mul hT' (by linarith) (by positivity) (by positivity)
  have t2' : (24 : ℝ)^F*Y^F*(2*Y) = 2*24^F*Y^(F+1) := by ring
  have y2 := hYp (F+1) (by omega)
  have y3 := hYp 0 (by omega)
  simp only [pow_zero] at y3
  push_cast
  have k1 : (0 : ℝ) ≤ 24^F*11^(F*ℓ)*(ℓ+1) := by positivity
  have k2 : (0 : ℝ) ≤ 2*24^F := by positivity
  calc (T : ℝ)*NC*(F*(L+1)+1)+T*(S+F+1)+1
      ≤ 24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1)+2*24^F*Y^(F+1)+1 := by
        rw [← t1', ← t2']; linarith
    _ ≤ 24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1)+2*24^F*Y^(F+F*ℓ+1)+Y^(F+F*ℓ+1) := by
        have := mul_le_mul_of_nonneg_left y2 k2
        linarith
    _ = _ := by ring

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

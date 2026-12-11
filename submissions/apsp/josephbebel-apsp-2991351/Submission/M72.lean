import Submission.M32
import Submission.M33
import Submission.M36
import Submission.M39
import Submission.M4
import Submission.M62
import Submission.M63
import Submission.M67
import Submission.M69
import Submission.M70
import Submission.M71

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorLowCyclicGroupedRestore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2 ThreeSumApsp APSP.PriceCertificate Polynomial

/-- Expand the per-copy-side keys, then reuse the occupied-phase
sort, dispatch, and request-order restore. -/
def selectorLowCyclicGroupedRestoreBody (pExpand pRestore : ℕ) : Stmt :=
  .call pExpand [v 0,v 1,v 6,v 2] 13 ;;
  .call pRestore [v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0

theorem selectorLowCyclicGroupedRestore_meets
    {lim : Limits} {P : Program}
    {d entry pExpand pRestore pLoad pStrip copies width q ctx source ids keys phases
      offsets cfg sorted output restoreTick : ℕ} {μ : ℕ → ℤ}
    (key : ℕ → ℕ) (value : Fin (copies*(2*(width*q))) → ℤ)
    (he : P[entry]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : keys+(width*q)*(2*copies) ≤ lim.space) (hCtx : ctx+1+2*copies ≤ lim.space)
    (hApart : Apart ctx (1+2*copies) keys ((width*q)*(2*copies)))
    (hSpan : μ ctx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*copies, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [2*copies,ctx,width*q,copies*(2*(width*q)),source,ids,keys,phases,
      offsets,cfg,sorted,output], (x : ℤ) ≤ lim.word)
    (hRestore : ∀ mem,
      SameOutside μ mem keys ((width*q)*(2*copies)) →
      (∀ r : Fin (copies*(2*(width*q))), let x := (selectorLowCyclicSourceRank copies width q).symm r
        mem (keys+r.val) = (key (2*x.1.val+x.2.1.val) : ℤ)) →
      Meets lim P pRestore (d+1)
        [copies*(2*(width*q)),source,ids,keys,phases,offsets,cfg,sorted,output] mem restoreTick
        (fun _ out => ∀ r : Fin (copies*(2*(width*q))), out (output+r.val) = value r)) :
    Meets lim P entry d
      [2*copies,ctx,width*q,copies*(2*(width*q)),source,ids,keys,phases,offsets,cfg,sorted,output] μ
      ((2*copies)*(40*(width*q)+125)+20+restoreTick+55)
      (fun _ out => ∀ c side i u,
        out (output+(selectorLowCyclicSourceRank copies width q (c,side,i,u)).val) =
          value (selectorLowCyclicSourceRank copies width q (c,side,i,u))) := by
  have hRowsW := hArgs (2*copies) (by simp)
  have hCtxW := hArgs ctx (by simp)
  have hSpanW := hArgs (width*q) (by simp)
  have hCountW := hArgs (copies*(2*(width*q))) (by simp)
  have hSourceW := hArgs source (by simp)
  have hIDsW := hArgs ids (by simp)
  have hKeyW := hArgs keys (by simp)
  have hPhasesW := hArgs phases (by simp)
  have hOffsetsW := hArgs offsets (by simp)
  have hCfgW := hArgs cfg (by simp)
  have hSortedW := hArgs sorted (by simp)
  have hOutputW := hArgs output (by simp)
  have hRun := selectorLowCyclicPhaseKeysExpand_meets (d := d+1) key hExpand hLoad hStrip
    (by omega) hFit hCtx hSpanW hSpace hApart hSpan hKeys
  apply Meets.of_body he
  unfold selectorLowCyclicGroupedRestoreBody
  light_call hRun with _ mid hPost
  obtain ⟨hWritten,hFrame⟩ := hPost
  have hPlaced (r : Fin (copies*(2*(width*q)))) :
      let x := (selectorLowCyclicSourceRank copies width q).symm r
      mid (keys+r.val) = (key (2*x.1.val+x.2.1.val) : ℤ) := by
    intro x
    have hc := x.1.isLt
    have hs := x.2.1.isLt
    have hu := x.2.2.2.isLt
    have hd := Nat.mul_le_mul_left q (Nat.succ_le_of_lt x.2.2.1.isLt)
    rw [Nat.mul_succ,Nat.mul_comm q width] at hd
    have hi : x.2.2.2.val+q*x.2.2.1.val < width*q := by omega
    have hr := selectorLowCyclicSourceRank_val x.1 x.2.1 x.2.2.1 x.2.2.2
    have hx : selectorLowCyclicSourceRank copies width q (x.1,x.2.1,x.2.2.1,x.2.2.2) = r :=
      (selectorLowCyclicSourceRank copies width q).apply_symm_apply r
    rw [hx] at hr
    rw [hr]
    simpa only [Nat.mul_comm (width*q) (2*x.1.val+x.2.1.val),Nat.add_assoc] using
      hWritten (2*x.1.val+x.2.1.val) (by omega) _ hi
  exact Ends.callTo (hRestore mid hFrame hPlaced) (fun _ _ h c side i u => h _)
    (by light_side) (by omega) (by light_time)

/-- A packed low request grid uses the standard occupied-phase executor.
Only the tile contract depends on the coefficient computation itself. -/
theorem selectorLowCyclicGroupedRestore_sorted_meets
    {lim : Limits} {P : Program}
    {d entry pExpand pRestore pLoad pStrip pGrouped pRestoreRows pRoute pSort pVisit pTile
      copies width q ctx n source ids keys phases offsets cfg protect sorted output : ℕ} {μ : ℕ → ℤ}
    (key keyOf work : ℕ → ℕ) (value : Fin n → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (hN : n = copies*(2*(width*q)))
    (he : P[entry]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hRestoreEntry : P[pRestore]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestoreRows))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx+1+2*copies ≤ lim.space)
    (hApart : Apart ctx (1+2*copies) keys n)
    (hSpan : μ ctx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*copies, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output],
      (x : ℤ) ≤ lim.word)
    (hProtect : protect ≤ keys)
    (hKeyOf : ∀ r : Fin (copies*(2*(width*q))), let x := (selectorLowCyclicSourceRank copies width q).symm r
      keyOf r.val = key (2*x.1.val+x.2.1.val))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestoreRows]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+4)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ r : Fin n,
      mem (sorted+sortPos keyOf n r.val) = value r)
    (hWord : ∀ r : Fin n, |value r| ≤ lim.word) :
    Meets lim P entry d [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output] μ
      ((2*copies)*(40*(width*q)+125)+20+
        (13*n+countSortTime n phases+35+
          selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+55)
      (fun _ out => ∀ r : Fin n, out (output+r.val) = value r) := by
  subst n
  have hCount : (width*q)*(2*copies) = copies*(2*(width*q)) := by ring
  refine (selectorLowCyclicGroupedRestore_meets key value he hExpand hLoad hStrip
    (by omega) hSpace (by rwa [hCount]) hCtx (by rwa [hCount]) hSpan hKeys hArgs ?_).mono le_rfl ?_
  · intro mem hFrame hPlaced
    rw [hCount] at hFrame
    let val (r : ℕ) := if h : r < copies*(2*(width*q)) then value ⟨r,h⟩ else 0
    have hVal (r : Fin (copies*(2*(width*q)))) : val r.val = value r := by simp [val,r.isLt]
    have hPresent (r : ℕ) (hr : r < copies*(2*(width*q))) : mem (keys+r) = (keyOf r : ℤ) := by
      have h := hPlaced ⟨r,hr⟩
      have h' := hKeyOf ⟨r,hr⟩
      exact h.trans (congrArg (fun k : ℕ => (k : ℤ)) h').symm
    have hRun := selectorLowSortPhaseRestore_meets (d := d+1) keyOf work val progress
      hRestoreEntry hGrouped hRestore hRoute hSort hVisit hPresent hKey hSource hIDs
      hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega)
      (fun m hm => hStart m (fun a ha => (hm a ha).trans
        (hFrame a (by unfold Outside; omega)))) hEmpty hPhase hSorted hOutput hIdsOutput hSortedOutput
      (fun m hm i hi => (hValues m hm ⟨i,hi⟩).trans (hVal ⟨i,hi⟩).symm)
      (fun i hi => by rw [hVal ⟨i,hi⟩]; exact hWord ⟨i,hi⟩)
    exact hRun.mono le_rfl (fun _ _ h r => (h r.val r.isLt).trans (hVal r))
  · intro _ out h r
    let x := (selectorLowCyclicSourceRank copies width q).symm r
    have hr := h x.1 x.2.1 x.2.2.1 x.2.2.2
    have hx : selectorLowCyclicSourceRank copies width q (x.1,x.2.1,x.2.2.1,x.2.2.2) = r :=
      (selectorLowCyclicSourceRank copies width q).apply_symm_apply r
    rw [hx] at hr
    exact hr

/-- After a phase, only the output interval belonging to that phase
may have changed in the sorted coefficient bank. -/
theorem selectorLowSortedCoefficient_progress_succ
    {keyOf : ℕ → ℕ} {n sorted phase : ℕ} {mem out : ℕ → ℤ}
    (value : Fin n → ℤ)
    (hPrev : ∀ r : Fin n, keyOf r.val < phase →
      mem (sorted+sortPos keyOf n r.val) = value r)
    (hCurrent : ∀ r : Fin n, keyOf r.val = phase →
      out (sorted+sortPos keyOf n r.val) = value r)
    (hPreserve : ∀ j < cntLt keyOf phase n, out (sorted+j) = mem (sorted+j)) :
    ∀ r : Fin n, keyOf r.val < phase+1 → out (sorted+sortPos keyOf n r.val) = value r := by
  intro r hr
  by_cases hk : keyOf r.val = phase
  · exact hCurrent r hk
  · have hOld : keyOf r.val < phase := by omega
    have hpos := sortPos_lt_cntLt_succ (kf := keyOf) r.isLt
    have hmono := cntLt_mono_left (kf := keyOf) (Nat.succ_le_of_lt hOld) n
    exact (hPreserve _ (hpos.trans_le hmono)).trans (hPrev r hOld)

/-- Empty phases leave the sorted coefficient invariant unchanged. -/
theorem selectorLowSortedCoefficient_progress_empty
    {keyOf : ℕ → ℕ} {n sorted phase : ℕ} {mem : ℕ → ℤ}
    (value : Fin n → ℤ) (hEmpty : cntEq keyOf phase n = 0)
    (hPrev : ∀ r : Fin n, keyOf r.val < phase →
      mem (sorted+sortPos keyOf n r.val) = value r) :
    ∀ r : Fin n, keyOf r.val < phase+1 → mem (sorted+sortPos keyOf n r.val) = value r := by
  apply selectorLowSortedCoefficient_progress_succ value hPrev ?_ (fun _ _ => rfl)
  intro r hr
  obtain ⟨hLo,hHi⟩ := (selectorSortPos_in_bucket_iff keyOf r.isLt).mpr hr
  rw [cntLt_succ_left,hEmpty,Nat.add_zero] at hHi
  exact (Nat.not_lt_of_ge hLo hHi).elim

/-- A phase only needs to authenticate its own coefficients and
preserve the already written prefix of the sorted bank. -/
theorem selectorLowCyclicGroupedRestore_tiles_meets
    {lim : Limits} {P : Program}
    {d entry pExpand pRestore pLoad pStrip pGrouped pRestoreRows pRoute pSort pVisit pTile
      copies width q ctx n source ids keys phases offsets cfg protect sorted output : ℕ} {μ : ℕ → ℤ}
    (key keyOf work : ℕ → ℕ) (value : Fin n → ℤ) (ready : ℕ → (ℕ → ℤ) → Prop)
    (hN : n = copies*(2*(width*q)))
    (he : P[entry]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hRestoreEntry : P[pRestore]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestoreRows))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx+1+2*copies ≤ lim.space)
    (hApart : Apart ctx (1+2*copies) keys n)
    (hSpan : μ ctx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*copies, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output],
      (x : ℤ) ≤ lim.word)
    (hProtect : protect ≤ keys)
    (hKeyOf : ∀ r : Fin (copies*(2*(width*q))), let x := (selectorLowCyclicSourceRank copies width q).symm r
      keyOf r.val = key (2*x.1.val+x.2.1.val))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestoreRows]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word)
    (hStart : ∀ mem, Kept μ mem protect → ready 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, ready i mem →
      cntEq keyOf i n = 0 → ready (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, ready i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+4)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => ready (i+1) out ∧
          (∀ r : Fin n, keyOf r.val = i → out (sorted+sortPos keyOf n r.val) = value r) ∧
          (∀ j < cntLt keyOf i n, out (sorted+j) = mem (sorted+j)) ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hWord : ∀ r : Fin n, |value r| ≤ lim.word) :
    Meets lim P entry d [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output] μ
      ((2*copies)*(40*(width*q)+125)+20+
        (13*n+countSortTime n phases+35+
          selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+55)
      (fun _ out => ∀ r : Fin n, out (output+r.val) = value r) := by
  let progress (phase : ℕ) (mem : ℕ → ℤ) :=
    ready phase mem ∧ ∀ r : Fin n, keyOf r.val < phase →
      mem (sorted+sortPos keyOf n r.val) = value r
  apply selectorLowCyclicGroupedRestore_sorted_meets key keyOf work value progress hN
    he hExpand hLoad hStrip hRestoreEntry hDepth hSpace hCtx hApart hSpan hKeys hArgs hProtect hKeyOf
    hGrouped hRestore hRoute hSort hVisit hKey hSource hIDs hKeyFit hOffsets
    hSI hSK hSO hIK hIO hKO hPS hPI hPO hOne ?_ ?_ ?_ hSorted hOutput hIdsOutput hSortedOutput ?_ hWord
  · intro mem hm
    exact ⟨hStart mem hm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · intro i hi mem h hz
    exact ⟨hEmpty i hi mem h.1 hz,selectorLowSortedCoefficient_progress_empty value hz h.2⟩
  · intro i hi mem h hn hIDsAt
    refine (hPhase i hi mem h.1 hn hIDsAt).mono le_rfl ?_
    intro _ out ⟨hReady,hCurrent,hPreserve,hTables⟩
    exact ⟨⟨hReady,selectorLowSortedCoefficient_progress_succ value h.2 hCurrent hPreserve⟩,
      hTables⟩
  · intro mem h r
    exact h.2 r (hKey r.val r.isLt)

/-- Phase startup is charged on the copy-side keys. Repeating a key
across a nonempty coefficient row creates no new occupied phases. -/
theorem selectorLowCyclicPhase_nonempty_iff (key : ℕ → ℕ) (phase rows span : ℕ)
    (hSpan : 0 < span) :
    0 < cntEq (fun j => key (j/span)) phase (span*rows) ↔ 0 < cntEq key phase rows := by
  have hWitness (f : ℕ → ℕ) (n : ℕ) :
      0 < cntEq f phase n ↔ ∃ i < n, f i = phase := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [cntEq_succ]
      by_cases h : f n = phase
      · simp only [if_pos h]
        exact ⟨fun _ => ⟨n,by omega,h⟩,fun _ => by omega⟩
      · simp only [if_neg h,Nat.add_zero]
        rw [ih]
        exact ⟨fun ⟨i,hi,hk⟩ => ⟨i,by omega,hk⟩,fun ⟨i,hi,hk⟩ =>
          ⟨i,by have hne : i ≠ n := fun he => h (he ▸ hk); omega,hk⟩⟩
  rw [hWitness,hWitness]
  constructor
  · rintro ⟨j,hj,hk⟩
    exact ⟨j/span,(Nat.div_lt_iff_lt_mul hSpan).2 (by rwa [Nat.mul_comm]),hk⟩
  · rintro ⟨j,hj,hk⟩
    refine ⟨span*j,Nat.mul_lt_mul_of_pos_left hj hSpan,?_⟩
    rw [Nat.mul_comm span j,Nat.mul_div_cancel _ hSpan,hk]

/-- Include phase-key expansion, sorting, traversal and restoration in
the same ledger. Linear bookkeeping is charged once per expanded ID. -/
theorem selectorLowCyclicGroupedRestoreTime_le (key work startup : ℕ → ℕ)
    {rows span phases : ℕ} (perRequest : ℕ) (hSpan : 0 < span)
    (hKey : ∀ j < rows, key j < phases)
    (hWork : ∀ phase < phases, 0 < cntEq (fun j => key (j/span)) phase (span*rows) →
      work phase ≤ startup phase+perRequest*cntEq (fun j => key (j/span)) phase (span*rows)) :
    let keyOf := fun j => key (j/span)
    let n := span*rows
    rows*(40*span+125)+20+(13*n+countSortTime n phases+35+
      selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+55 ≤
    (∑ i ∈ Finset.range phases, if 0 < cntEq key i rows then startup i else 0)+
      (perRequest+291)*n+138*phases+282 := by
  intro keyOf n
  have hKeys (j : ℕ) (hj : j < n) : keyOf j < phases :=
    hKey _ ((Nat.div_lt_iff_lt_mul hSpan).2 (by simpa [n,Nat.mul_comm] using hj))
  have h := selectorLowSortPhaseRequestsTime_le keyOf work startup perRequest hKeys hWork
  have hOccupied (i : ℕ) : 0 < cntEq keyOf i n ↔ 0 < cntEq key i rows :=
    selectorLowCyclicPhase_nonempty_iff key i rows span hSpan
  simp_rw [hOccupied] at h
  have hRows : rows ≤ n := Nat.le_mul_of_pos_left rows hSpan
  have hLinear := Nat.mul_le_mul_left 125 hRows
  have hExpand : rows*(40*span+125) = 40*n+125*rows := by dsimp [n]; ring
  rw [hExpand]
  simp only [Nat.add_mul] at h ⊢
  omega

/-- Batch the endpoint dimension outside the channel and translation
copies, while keeping the phase key free to be shared across endpoints. -/
def selectorLowGlobalSourceRank (requests copies width q : ℕ) :
    Fin requests × Fin copies × Fin 2 × Fin width × Fin q ≃
      Fin ((requests*copies)*(2*(width*q))) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
      (selectorLowCyclicSourceRank (requests*copies) width q))

theorem selectorLowGlobalSourceRank_val {requests copies width q : ℕ}
    (request : Fin requests) (copy : Fin copies) (side : Fin 2) (degree : Fin width) (u : Fin q) :
    (selectorLowGlobalSourceRank requests copies width q (request,copy,side,degree,u)).val =
      request.val*(copies*(2*(width*q)))+
        (selectorLowCyclicSourceRank copies width q (copy,side,degree,u)).val := by
  change (selectorLowCyclicSourceRank (requests*copies) width q
    (finProdFinEquiv (request,copy),side,degree,u)).val = _
  rw [selectorLowCyclicSourceRank_val,selectorLowCyclicSourceRank_val]
  change (2*(copy.val+copies*request.val)+side.val)*(width*q)+u.val+q*degree.val = _
  ring

/-- Read an endpoint's strided source rows from the global restore.
Each endpoint sees its own contiguous slice of the shared output bank. -/
theorem selectorLowGlobalSourceRank_batchRead
    {requests copies width q src : ℕ} [NeZero q] (mem : ℕ → ℤ)
    (len : Fin requests → Fin copies → ℕ)
    (read : Fin requests → Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hLen : ∀ r c, len r c ≤ width)
    (hRestored : ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q),
      i.val < len r c → mem (src+(selectorLowGlobalSourceRank requests copies width q
        (r,c,if side then 1 else 0,i,u)).val) =
        read r c side i.val (ZMod.finEquiv q u))
    (r : Fin requests) (c : Fin copies) (side : Bool) (i : ℕ) (hi : i < len r c) (u : ZMod q) :
    mem (src+r.val*(copies*(2*(width*q)))+
      (2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) = read r c side i u := by
  have hLocal (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q) (hi : i.val < len r c) :
      mem (src+r.val*(copies*(2*(width*q)))+
        (selectorLowCyclicSourceRank copies width q (c,if side then 1 else 0,i,u)).val) =
        read r c side i.val (ZMod.finEquiv q u) := by
    have h := hRestored r c side i u hi
    rw [selectorLowGlobalSourceRank_val,← Nat.add_assoc] at h
    exact h
  exact selectorLowCyclicSourceRank_read mem (len r) (read r) (hLen r) hLocal c side i hi u

/-- A single residue-row pad at the end of the coefficient bank
suffices for the conservative span checks of every endpoint readout. -/
theorem selectorLowGlobalSourceRank_region
    {requests copies width q src scratch scratchLen : ℕ}
    (r : Fin requests) (c : Fin copies) (side : Fin 2) (len : ℕ) (hLen : len ≤ width)
    (hApart : Apart src ((requests*copies)*(2*(width*q))+q) scratch scratchLen) :
    let base := src+r.val*(copies*(2*(width*q)))+(2*c.val+side.val)*(width*q)
    base+q+q*len ≤ src+((requests*copies)*(2*(width*q))+q) ∧
      Apart base (q+q*len) scratch scratchLen := by
  intro base
  let span := width*q
  let chunk := copies*(2*span)
  have hr := Nat.mul_le_mul_right chunk (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul] at hr
  have hc := c.isLt
  have hs := side.isLt
  have hCol := Nat.mul_le_mul_right span (show 2*c.val+side.val+1 ≤ 2*copies by omega)
  rw [Nat.add_mul] at hCol
  have hChunk : (2*copies)*span = chunk := by dsimp [chunk]; ring
  have hTotal : requests*chunk = (requests*copies)*(2*(width*q)) := by
    dsimp [chunk,span]; ring
  have hLenSpan : q*len ≤ span := by
    simpa only [span,Nat.mul_comm q width] using Nat.mul_le_mul_left q hLen
  change src+r.val*chunk+(2*c.val+side.val)*span+q+q*len ≤ _ ∧ _
  have hEnd : src+r.val*chunk+(2*c.val+side.val)*span+q+q*len ≤ src+(requests*chunk+q) := by
    rw [hChunk] at hCol
    simp only [Nat.one_mul] at hCol
    omega
  rw [hTotal] at hEnd
  refine ⟨hEnd,?_⟩
  unfold Apart at *
  change src+r.val*chunk+(2*c.val+side.val)*span+(q+q*len) ≤ scratch ∨
    scratch+scratchLen ≤ src+r.val*chunk+(2*c.val+side.val)*span
  omega

/-- Read out each endpoint after the global coefficient restore. The
callback may reuse scratch, while the loop accumulates the final numerators. -/
def selectorLowGlobalReadoutBody (pRead : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRead [v 1,v 3] 4 ;; .store (v 2 +' v 3) (v 4)) ;;
  .set 0 (k 0)

theorem selectorLowGlobalReadout_meets
    {lim : Limits} {P : Program} {entry pRead d requests ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pRead))
    (hDepth : d < lim.depth) (hDst : dst+requests ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ready μ)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hRead : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRead (d+1) [ctx,i] mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst] μ (requests*(tick+50)+20)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) := ready mem ∧ ∀ j < i, mem (dst+j) = value j
  have hCount : (requests : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowGlobalReadoutBody
  refine Ends.next (requests*(tick+50)+10) (Ends.forScratch [4] inv requests (tick+40)
    ⟨hInit,fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_ ?_ ?_
    (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hw := abs_le.mp (hValue i hi)
    refine Ends.callToThen (hRead i hi mem h.1) ?_ (by light_side) hDepth (by light_time)
    intro ret mid ⟨hRet,hReady,hKeep⟩
    subst ret
    refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [Nat.cast_add]) (by light_time)
    refine ⟨hStore mid hReady i hi,?_⟩
    intro j hj
    by_cases hEq : j = i
    · subst j
      exact Function.update_self ..
    · change Function.update mid (dst+i) (value i) (dst+j) = value j
      rw [Function.update_of_ne (by omega)]
      exact (hKeep j (by omega)).trans (h.2 j (by omega))
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left requests (show 1+(tick+40)+7 ≤ tick+50 by omega)
    omega
  · light_time

/-- Build the residual weights once, then reuse them across all endpoints. -/
def selectorLowGlobalWeightedReadoutBody (pWeights pGlobal : ℕ) : Stmt :=
  .call pWeights [v 3,v 4,v 5,v 6] 7 ;;
  .call pGlobal [v 0,v 1,v 2] 0

theorem selectorLowGlobalWeightedReadout_meets
    {lim : Limits} {P : Program} {entry pWeights pBinom pGlobal pRead d requests ctx dst
      weights sites cutoff pas tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hW : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pRead))
    (std : Std lim) (hDepth : d+1 < lim.depth) (hCutoff : cutoff ≤ sites)
    (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space) (hWP : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hDst : dst+requests ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ∀ mem, (∀ i < cutoff, mem (weights+i) = lowRunResidualWeight sites i cutoff ∧
        |mem (weights+i)| ≤ ((2^sites : ℕ) : ℤ)) →
      SameOutside2 μ mem weights cutoff pas (sites+2) → ready mem)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hRead : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRead (d+2) [ctx,i] mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst,weights,sites,cutoff,pas] μ
      (selectorLowResidualWeightsTime sites cutoff+requests*(tick+50)+65)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  have hSpace := std.space_le
  have hWeightsRun := selectorLowResidualWeights_meets (μ := μ) (d := d+1)
    hW hBinom std (by omega) hCutoff hWeights hPas hWP hWord
  apply Meets.of_body he
  unfold selectorLowGlobalWeightedReadoutBody
  light_call hWeightsRun with _ mid hPost
  obtain ⟨hTable,hKeep⟩ := hPost
  have hReady := hInit mid (fun i hi =>
    ⟨hTable i hi,by rw [hTable i hi]; exact lowRunResidualWeight_abs_le sites i cutoff⟩) hKeep
  have hRun := selectorLowGlobalReadout_meets (d := d+1) value ready hGlobal (by omega)
    hDst hCtx hSpace hValue hReady hStore hRead
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side) (by omega) (by light_time)

/-- The selector entries are bits, so the output word bound depends
only on the number of selected coordinates and the stored word bound. -/
theorem selectorLowGroupedDegreeCoeff_abs_le
    {M k rows inner jobs : ℕ}
    (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside) (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin jobs → LowRunOuterLetters k → ℤ[X]) (degree : Fin jobs → ℕ)
    (row : Fin rows) (job : Fin jobs) (channel : Finset (LowRunSite M))
    (operand : AlignedRawHalf M k → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hGroup : lowWindowMixedGroupKey inside (labels row) = group)
    (hWindow : lowWindowRestrictedMixedRead inside cap (labels row) (raw job) =
      lowRunChannelPolynomial right operand channel)
    (hStored : ∀ i, |selectorLowGroupedDegreeStored inside cap coordinate group raw degree i job| ≤ B) :
    |(lowRunChannelPolynomial right operand channel).coeff (degree job)| ≤ (inner : ℤ)*B := by
  rw [← hWindow, ← selectorLowGroupedDegreeProduct_eq inside cap coordinate group labels raw degree row job hGroup]
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin inner, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hBit : |selectorLowGroupedDegreeSelector inside cap coordinate labels row i| ≤ 1 := by
        unfold selectorLowGroupedDegreeSelector lowWindowSelectorRow
        split <;> norm_num
      exact (mul_le_mul hBit (hStored i) (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)).trans_eq (one_mul B)
    _ = _ := by simp [nsmul_eq_mul]

/-- Produce the copy descriptors from one endpoint slice, then run
the verified readout on the newly written table. -/
def selectorLowEndpointSetupReadBody (pSetup pCore : ℕ) : Stmt :=
  .call pSetup [v 0,v 1 +' k 3,v 2,v 3,v 4] 12 ;;
  .call pCore [v 0,v 1,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0

theorem selectorLowEndpointSetupRead_meets
    {lim : Limits} {P : Program} {d entry pSetup pCore copies ctx source span lengths
      rows block width jobs sizes weights q setupTick coreTick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [copies,ctx,source,span,lengths,rows,block,width,jobs,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hCtx : ((ctx+3 : ℕ) : ℤ) ≤ lim.word)
    (hSetup : Meets lim P pSetup (d+1) [copies,(ctx+3 : ℕ),source,span,lengths] μ setupTick
      (fun _ mem => ready mem))
    (hCore : ∀ mem, ready mem → Meets lim P pCore (d+1)
      [copies,ctx,rows,block,width,jobs,sizes,weights,q] mem coreTick post) :
    Meets lim P entry d [copies,ctx,source,span,lengths,rows,block,width,jobs,sizes,weights,q] μ
      (setupTick+coreTick+65) post := by
  have hC := hArgs copies (by simp)
  have hCtxW := hArgs ctx (by simp)
  have hSrc := hArgs source (by simp)
  have hSpan := hArgs span (by simp)
  have hLengths := hArgs lengths (by simp)
  have hRows := hArgs rows (by simp)
  have hBlock := hArgs block (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs jobs (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hQ := hArgs q (by simp)
  have hThree : (3 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowEndpointSetupReadBody
  light_call hSetup using Nat.cast_add with _ mem hReady
  exact Ends.callTo (hCore mem hReady) (fun _ _ h => h) (by light_side) hDepth (by light_time)

private def selectorLowEndpointLoadExprs : List Expr :=
  (List.range 12).map fun i => M (v 2 +' k i)

/-- Load the endpoint's setup and readout argument record. -/
def selectorLowEndpointLoadBody (pRun : ℕ) : Stmt :=
  .set 2 (v 0 +' k 12 *' v 1) ;;
  .call pRun selectorLowEndpointLoadExprs 0

theorem selectorLowEndpointLoad_meets
    {lim : Limits} {P : Program} {d entry pRun ctx j tick : ℕ} {μ : ℕ → ℤ}
    {words : List ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowEndpointLoadBody pRun))
    (hDepth : d < lim.depth) (hFit : ctx+12*j+12 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : words.length = 12)
    (hRecord : Seg μ (ctx+12*j) words)
    (hRun : Meets lim P pRun (d+1) words μ tick post) :
    Meets lim P entry d [ctx,j] μ (tick+100) post := by
  let addr := ctx+12*j
  let loc : List ℤ := [ctx,j,addr]
  have hAddr : (addr : ℤ) = (ctx : ℤ)+12*j := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSmall : (12 : ℤ) ≤ lim.word := by omega
  have hPtr (i : ℕ) : ((addr : ℤ)+i).toNat = addr+i := by omega
  have hBound (i : ℕ) (hi : i < 12) : (addr : ℤ)+i < lim.space := by
    dsimp [addr]; omega
  have hSafe : ∀ e ∈ selectorLowEndpointLoadExprs, e.Safe lim ⟨frame loc,μ⟩ := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hb := hBound i (List.mem_range.mp hi)
    simp [loc,Limits.Addr,abs_le]
    omega
  have hValues : selectorLowEndpointLoadExprs.map (fun e => e.val ⟨frame loc,μ⟩) = words := by
    apply List.ext_getElem
    · simp [selectorLowEndpointLoadExprs,hLen]
    · intro i hi hi'
      have h := hRecord.get hi'
      simpa [selectorLowEndpointLoadExprs,loc,Expr.val,Op.eval,hPtr i] using h
  have hTime : (selectorLowEndpointLoadExprs.map Expr.cost).sum ≤ 80 := by decide +kernel
  apply Meets.of_body he
  unfold selectorLowEndpointLoadBody
  light_set (addr : ℤ) using hAddr
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · exact ⟨hSafe,hValues⟩
  · simp only [Expr.cost]; omega

/-- Execute the global readout over authenticated endpoint records. -/
theorem selectorLowGlobalReadout_records_meets
    {lim : Limits} {P : Program} {entry pLoad pRun d requests ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (words : ℕ → List ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hDepth : d+1 < lim.depth) (hDst : dst+requests ≤ lim.space)
    (hCtx : ctx+12*requests ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ready μ)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hWords : ∀ i < requests, (words i).length = 12)
    (hRecords : ∀ mem, ready mem → ∀ i < requests, Seg mem (ctx+12*i) (words i))
    (hRun : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRun (d+2) (words i) mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst] μ (requests*(tick+150)+20)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  refine selectorLowGlobalReadout_meets value ready he (by omega) hDst (by omega) hSpace
    hValue hInit hStore ?_
  intro i hi mem hm
  exact selectorLowEndpointLoad_meets hLoad (by omega) (by omega) hSpace
    (hWords i hi) (hRecords mem hm i hi) (hRun i hi mem hm)

private def selectorLowEndpointRecordExprs : List Expr :=
  [v 2,v 3,v 4 +' v 5 *' v 1,v 6,v 7 +' v 2 *' v 1,v 8,v 9,v 10,v 11,v 12,v 13,v 14]

/-- Emit the common readout fields plus the two endpoint-local pointers. -/
def selectorLowEndpointRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowEndpointRecordExprs

def selectorLowEndpointRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowEndpointRecordExprs

def selectorLowEndpointRecordWords (j copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ) :
    List ℤ :=
  [copies,ctx,(src+stride*j : ℕ),span,(lengths+copies*j : ℕ),rows,block,width,jobs,sizes,weights,q]

theorem selectorLowEndpointRecord_meets
    {lim : Limits} {P : Program}
    {d entry dst j copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowEndpointRecordBody)
    (hDst : dst+12 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hSrc : src+stride*j ≤ lim.space) (hLengths : lengths+copies*j ≤ lim.space) :
    Meets lim P entry d [dst,j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q]
      μ selectorLowEndpointRecordTime (fun _ out =>
        Seg out dst (selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q) ∧
        SameOutside μ out dst 12) := by
  let loc : List ℤ := [dst,j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q]
  let words := selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q
  have hJ := hArgs j (by simp)
  have hC := hArgs copies (by simp)
  have hCtx := hArgs ctx (by simp)
  have hS := hArgs src (by simp)
  have hStride := hArgs stride (by simp)
  have hSpan := hArgs span (by simp)
  have hL := hArgs lengths (by simp)
  have hR := hArgs rows (by simp)
  have hBlock := hArgs block (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs jobs (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hQ := hArgs q (by simp)
  have hSource : (src : ℤ)+(stride : ℤ)*j ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hSrc).trans hSpace
  have hLength : (lengths : ℤ)+(copies : ℤ)*j ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hLengths).trans hSpace
  have hSourceP : 0 ≤ (stride : ℤ)*j := by positivity
  have hLengthP : 0 ≤ (copies : ℤ)*j := by positivity
  apply Meets.of_body he
  unfold selectorLowEndpointRecordBody selectorLowEndpointRecordTime
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowEndpointRecordExprs words μ
    rfl (by simpa [selectorLowEndpointRecordExprs] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hi' : i < 12 := hi
    interval_cases i <;>
      light_side [loc,words,selectorLowEndpointRecordExprs,selectorLowEndpointRecordWords,
        Nat.cast_add,Nat.cast_mul]
  · intro out h
    simpa [selectorLowEndpointRecordExprs,words] using h

/-- Build the endpoint records from shared geometry and scratch bases. -/
def selectorLowEndpointRecordsBody (pRow : ℕ) : Stmt :=
  .for 15 (v 0) (.call pRow
    [v 1 +' k 12 *' v 15,v 15,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 16) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
theorem selectorLowEndpointRecords_meets
    {lim : Limits} {P : Program}
    {d entry pRow requests dst copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowEndpointRecordsBody pRow))
    (hr : P[pRow]? = some selectorLowEndpointRecordBody)
    (hDepth : d < lim.depth) (hDst : dst+12*requests ≤ lim.space)
    (hSrc : src+stride*requests ≤ lim.space) (hLengths : lengths+copies*requests ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q],
      (x : ℤ) ≤ lim.word) :
    Meets lim P entry d [requests,dst,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q] μ
      (requests*(selectorLowEndpointRecordTime+100)+20)
      (fun _ out => (∀ j < requests, Seg out (dst+12*j)
        (selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q)) ∧
        SameOutside μ out dst (12*requests)) := by
  let words j := selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+12*i) (words i)) ∧ SameOutside μ mem dst (12*requests)
  have hCount : (requests : ℤ) ≤ lim.word := by omega
  have hC := hArgs copies (by simp)
  have hCtx := hArgs ctx (by simp)
  have hS := hArgs src (by simp)
  have hStride := hArgs stride (by simp)
  have hSpan := hArgs span (by simp)
  have hL := hArgs lengths (by simp)
  have hR := hArgs rows (by simp)
  have hBlock := hArgs block (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs jobs (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hQ := hArgs q (by simp)
  apply Meets.of_body he
  unfold selectorLowEndpointRecordsBody
  refine Ends.next (requests*(selectorLowEndpointRecordTime+100)+10)
    (Ends.forScratch [16] inv requests (selectorLowEndpointRecordTime+80)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    have hJ : (j : ℤ) ≤ lim.word := by omega
    have h12 : (12 : ℤ) ≤ lim.word := by omega
    have hS' := Nat.mul_le_mul_left stride hj.le
    have hL' := Nat.mul_le_mul_left copies hj.le
    have hRun := selectorLowEndpointRecord_meets (μ := mem) (d := d+1) (j := j) (dst := dst+12*j)
      (src := src) (stride := stride) (copies := copies) (ctx := ctx) (span := span) (lengths := lengths)
      (rows := rows) (block := block) (width := width) (jobs := jobs) (sizes := sizes)
      (weights := weights) (q := q)
      hr (by omega) hSpace (fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ hJ) (hArgs a))
      (by omega) (by omega)
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth ?_
    · intro _ out ⟨hWritten,hFrame⟩
      refine ⟨?_,fun a ha => (hFrame a (by unfold Outside at *; omega)).trans (h.2 a ha)⟩
      intro i hi
      by_cases heq : i = j
      · subst i
        exact hWritten
      · apply (h.1 i (by omega)).congr
        intro a ha
        have ha' : a < 12 := ha
        exact hFrame _ (by unfold Outside; omega)
    · light_time
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left requests (show 1+(selectorLowEndpointRecordTime+80)+7 ≤
      selectorLowEndpointRecordTime+100 by omega)
    omega
  · light_time

/-- Make endpoint records once and run the shared-weight readout over them. -/
def selectorLowGlobalReadoutPrepareBody (pRecords pWeighted : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 19 ;;
  .call pWeighted [v 0,v 1,v 15,v 13,v 16,v 10,v 17] 0

theorem selectorLowGlobalReadoutPrepare_meets
    {lim : Limits} {P : Program} {entry pRecords pRecord pWeighted d requests table copies ctx src
      stride span lengths rows block width jobs sizes weights q output sites pas tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowGlobalReadoutPrepareBody pRecords pWeighted))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRecord))
    (hRecord : P[pRecord]? = some selectorLowEndpointRecordBody)
    (hDepth : d+1 < lim.depth) (hTable : table+12*requests ≤ lim.space)
    (hSrc : src+stride*requests ≤ lim.space) (hLengths : lengths+copies*requests ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q,
      output,sites,pas], (x : ℤ) ≤ lim.word)
    (hRun : ∀ mem, (∀ j < requests, Seg mem (table+12*j)
        (selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q)) →
      SameOutside μ mem table (12*requests) →
      Meets lim P pWeighted (d+1) [requests,table,output,weights,sites,width,pas] mem tick post) :
    Meets lim P entry d [requests,table,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q,
      output,sites,pas] μ (requests*(selectorLowEndpointRecordTime+100)+20+tick+75) post := by
  have hc := hArgs copies (by simp)
  have hctx := hArgs ctx (by simp)
  have hs := hArgs src (by simp)
  have hstride := hArgs stride (by simp)
  have hspan := hArgs span (by simp)
  have hl := hArgs lengths (by simp)
  have hr := hArgs rows (by simp)
  have hb := hArgs block (by simp)
  have hw := hArgs width (by simp)
  have hj := hArgs jobs (by simp)
  have hsz := hArgs sizes (by simp)
  have hwt := hArgs weights (by simp)
  have hq := hArgs q (by simp)
  have ho := hArgs output (by simp)
  have hsite := hArgs sites (by simp)
  have hpas := hArgs pas (by simp)
  have hTableRun := selectorLowEndpointRecords_meets (μ := μ) (d := d+1) (ctx := ctx)
    (span := span) (rows := rows) (block := block) (width := width) (jobs := jobs)
    (sizes := sizes) (weights := weights) (q := q)
    hRecords hRecord (by omega) hTable hSrc hLengths hSpace
    (fun x hx => hArgs x (by simp only [List.mem_cons, List.mem_singleton] at hx ⊢; tauto))
  apply Meets.of_body he
  unfold selectorLowGlobalReadoutPrepareBody
  light_call hTableRun with _ mid hPost
  obtain ⟨hRows,hFrame⟩ := hPost
  exact Ends.callTo (hRun mid hRows hFrame) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

/-- Generate the common weights and load each packed endpoint record
before the endpoint-specific contraction. -/
theorem selectorLowGlobalWeightedReadout_records_meets
    {lim : Limits} {P : Program} {entry pWeights pBinom pGlobal pLoad pRun d requests ctx dst
      weights sites cutoff pas tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (words : ℕ → List ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hW : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (std : Std lim) (hDepth : d+2 < lim.depth) (hCutoff : cutoff ≤ sites)
    (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space) (hWP : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hDst : dst+requests ≤ lim.space) (hCtx : ctx+12*requests ≤ lim.space)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ∀ mem, (∀ i < cutoff, mem (weights+i) = lowRunResidualWeight sites i cutoff ∧
        |mem (weights+i)| ≤ ((2^sites : ℕ) : ℤ)) →
      SameOutside2 μ mem weights cutoff pas (sites+2) → ready mem)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hWords : ∀ i < requests, (words i).length = 12)
    (hRecords : ∀ mem, ready mem → ∀ i < requests, Seg mem (ctx+12*i) (words i))
    (hRun : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRun (d+3) (words i) mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst,weights,sites,cutoff,pas] μ
      (selectorLowResidualWeightsTime sites cutoff+requests*(tick+150)+65)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  have hSpace := std.space_le
  have hRead (i : ℕ) (hi : i < requests) (mem : ℕ → ℤ) (hm : ready mem) :
      Meets lim P pLoad (d+2) [ctx,i] mem (tick+100) (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j)) :=
    selectorLowEndpointLoad_meets hLoad (by omega) (by omega) hSpace
      (hWords i hi) (hRecords mem hm i hi) (hRun i hi mem hm)
  exact selectorLowGlobalWeightedReadout_meets value ready he hW hBinom hGlobal std
    (by omega) hCutoff hWeights hPas hWP hWord hDst (by omega) hValue hInit hStore hRead

end APSPResearch

end

/-! ### merged from `SelectorLowEndpointReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

set_option maxHeartbeats 300000 in
/-- One endpoint's source slice supplies both its descriptor builder and
its verified cyclic contraction. -/
theorem selectorLowEndpointSetupRead_prepared_meets
    {lim : Limits} {P : Program}
    {entry pSetup pRow pCore pSizes pSizeLoad pStrip pBatch pLoad pSweep pPrepare pComplement pPair
      pDegreeCopy pContract pCopy pDot d copies ctx src q width lengths rows sizes weights sites : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ)
    (read : Fin copies → Bool → ℕ → ZMod q → ℤ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [copies,ctx,src,width*q,lengths,rows,(2*width)*q,width,copies*q,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hCtxFit : ctx+3+3*copies ≤ lim.space)
    (hLengthsFit : lengths+copies ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)+q ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)+q) ctx (3+3*copies))
    (hSourceRows : Apart src ((2*copies)*(width*q)+q) rows (((2*width)*q)*copies))
    (hSourceSizes : Apart src ((2*copies)*(width*q)+q) sizes (q*copies))
    (hLengthsCtx : Apart lengths copies ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hE : μ ctx = (ell.val : ℤ)) (hQ : μ (ctx+1) = (q : ℤ)) (hWidth : μ (ctx+2) = (width : ℤ))
    (hLen : ∀ j < copies, 0 < len j ∧ len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (hRead : ∀ (c : Fin copies) (u : ZMod q) (side : Bool) i, i < len c.val →
      μ (src+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) = read c side i u)
    (hWeights : ∀ i < width, μ (weights+i) = lowRunResidualWeight sites i width)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hCoeffs : ∀ c u side i, i < len c.val → |read c side i u| ≤ B)
    (hWeightBound : ∀ i < width, |μ (weights+i)| ≤ W)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [copies,ctx,src,width*q,lengths,rows,(2*width)*q,width,copies*q,sizes,weights,q] μ
      ((copies*(selectorLowCyclicSourceDescriptorTime+70)+20)+
        ((copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
          selectorLowMatchedScalarBatchTime (copies*q) width+65)+65)
      (fun ret out =>
        ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len c.val) ell (read c)) ∧
        ∀ a, Outside (ctx+3) (3*copies) a → Outside rows (((2*width)*q)*copies) a →
          Outside sizes (q*copies) a → out a = μ a) := by
  let span := width*q
  let left (j : ℕ) := src+2*j*span
  let right (j : ℕ) := src+(2*j+1)*span
  let ready (mem : ℕ → ℤ) :=
    (∀ j < copies, Seg mem (ctx+3+3*j) [left j,right j,len j]) ∧
      SameOutside μ mem (ctx+3) (3*copies)
  have hLengthsSep : Apart lengths copies (ctx+3) (3*copies) := by
    unfold Apart at hLengthsCtx ⊢; omega
  have hSpanWord := hArgs (width*q) (by simp)
  have hWWord := hArgs width (by simp)
  have hThree : (3 : ℤ) ≤ lim.word := by omega
  have hSetupRun : Meets lim P pSetup (d+1) [copies,ctx+3,src,span,lengths] μ
      (copies*(selectorLowCyclicSourceDescriptorTime+70)+20) (fun _ mem => ready mem) :=
    selectorLowCyclicSourceDescriptors_meets (μ := μ) (d := d+1)
    (span := span) (src := src) (dst := ctx+3) len hSetup hRow (by omega)
    hCtxFit hLengthsFit hLengthsSep (by change src+(2*copies)*(width*q) ≤ _; omega)
    hSpanWord hThree hSpace (fun j hj => ⟨(hLen j hj).2.2,by
      have h := (hLen j hj).2.1; exact (Int.ofNat_le.mpr h).trans hWWord⟩)
  refine selectorLowEndpointSetupRead_meets ready he (by omega) hArgs (by omega)
    hSetupRun ?_
  intro mem hReady
  obtain ⟨hDesc,hFrame⟩ := hReady
  have hKeepHeader (i : ℕ) (hi : i < 3) : mem (ctx+i) = μ (ctx+i) :=
    hFrame _ (by unfold Outside; omega)
  have hBank (a : ℕ) (ha : a < (2*copies)*(width*q)+q) : mem (src+a) = μ (src+a) :=
    hFrame _ (by unfold Outside; unfold Apart at hSourceCtx; omega)
  have hWeightsKeep (i : ℕ) (hi : i < width) : mem (weights+i) = μ (weights+i) :=
    hFrame _ (by unfold Outside; unfold Apart at hWeightsCtx; omega)
  have hBoundRows (j : ℕ) (hj : j < copies) (side : Fin 2) :
      src+(2*j+side.val)*span+q+q*len j ≤ src+(2*copies)*span+q := by
    have h := Nat.mul_le_mul_right span (show 2*j+side.val+1 ≤ 2*copies by have := side.isLt; omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have hLenSpan : q*len j ≤ span := by
      simpa only [span,Nat.mul_comm q width] using Nat.mul_le_mul_left q (hLen j hj).2.1
    omega
  have hLeft (j : ℕ) (hj : j < copies) : left j+q+q*len j ≤ src+(2*copies)*span+q :=
    hBoundRows j hj 0
  have hRight (j : ℕ) (hj : j < copies) : right j+q+q*len j ≤ src+(2*copies)*span+q :=
    hBoundRows j hj 1
  have hInputs (j : ℕ) (hj : j < copies) :
      left j+q+q*len j ≤ lim.space ∧ right j+q+q*len j ≤ lim.space ∧
      Apart (left j) (q+q*len j) rows (((2*width)*q)*copies) ∧
      Apart (right j) (q+q*len j) rows (((2*width)*q)*copies) ∧
      Apart (left j) (q+q*len j) sizes (q*copies) ∧ Apart (right j) (q+q*len j) sizes (q*copies) := by
    have hl := hLeft j hj
    have hr := hRight j hj
    have hBaseL : src ≤ left j := Nat.le_add_right .. 
    have hBaseR : src ≤ right j := Nat.le_add_right ..
    have hFit : src+(2*copies)*span+q ≤ lim.space := hSourceFit
    change Apart src ((2*copies)*span+q) rows _ at hSourceRows
    change Apart src ((2*copies)*span+q) sizes _ at hSourceSizes
    refine ⟨hl.trans hFit,hr.trans hFit,?_,?_,?_,?_⟩
    · unfold Apart at hSourceRows ⊢; omega
    · unfold Apart at hSourceRows ⊢; omega
    · unfold Apart at hSourceSizes ⊢; omega
    · unfold Apart at hSourceSizes ⊢; omega
  have hData (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ) (hi : i < len c.val) :
      mem ((if side then right c.val else left c.val)+u.val+q*i) = read c side i u := by
    have hMul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hMul
    have hU := u.val_lt
    have hL' := hLeft c.val c.isLt
    have hR' := hRight c.val c.isLt
    dsimp only [left,right,span] at hL' hR'
    change _ ≤ src+(2*copies)*(width*q)+q at hL' hR'
    cases side
    · simp only [Bool.false_eq_true,ite_false,left,span]
      rw [Nat.add_assoc src,Nat.add_assoc src,hBank _ (by omega)]
      simpa [Nat.add_assoc] using hRead c u false i hi
    · simp only [ite_true,right,span]
      rw [Nat.add_assoc src,Nat.add_assoc src,hBank _ (by omega)]
      simpa [Nat.add_assoc] using hRead c u true i hi
  have hCoreArgs (x : ℕ) (hx : x ∈
      [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q]) : (x : ℤ) ≤ lim.word := by
    exact hArgs x ((List.Sublist.cons_cons copies (List.Sublist.cons_cons ctx
      (List.Sublist.cons src (List.Sublist.cons (width*q) (List.Sublist.cons lengths
        (List.Sublist.refl [rows,(2*width)*q,width,copies*q,sizes,weights,q])))))).subset hx)
  have hDescriptors (j : ℕ) (hj : j < copies) :
      mem (ctx+3+3*j) = (left j : ℤ) ∧
      mem (ctx+3+3*j+1) = (right j : ℤ) ∧ mem (ctx+3+3*j+2) = (len j : ℤ) := by
    have h := hDesc j hj
    refine ⟨?_,h 1 (by change 1 < 3; decide),h 2 (by change 2 < 3; decide)⟩
    have h0 : mem (ctx+3+3*j+0) = (left j : ℤ) := h 0 (by change 0 < 3; decide)
    exact h0
  have hCoreRun :
      Meets lim P pCore (d+1) [copies,ctx,rows,(2*width)*q,width,copies*q,sizes,weights,q] mem
        ((copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
          selectorLowMatchedScalarBatchTime (copies*q) width+65) (fun ret out =>
          ret = (∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len c.val) ell (read c)) ∧
          ∀ a, Outside rows (((2*width)*q)*copies) a → Outside sizes (q*copies) a → out a = mem a) :=
    selectorLowCyclicReadout_prepared_meets (μ := mem) (d := d+1) (sites := sites)
      ell left right len read B W hCore hSizeCode hSizeLoad hStrip hBatch hLoad hSweep hPrep hm hp hdc
      hContract hCopy hDot (by omega)
      hCoreArgs
      hSpace (by omega) hRowsFit hSizesFit hCtxFit hWeightsFit hCtxRows hCtxSizes hSizesRows
      hWeightsRows hWeightsSizes
      ((by simpa using hKeepHeader 0 (by decide) : mem ctx = μ ctx).trans hE)
      ((hKeepHeader 1 (by decide)).trans hQ) ((hKeepHeader 2 (by decide)).trans hWidth)
      hDescriptors
      (fun j hj => ⟨(hLen j hj).1,(hLen j hj).2.1⟩) hInputs hData
      (fun i hi => (hWeightsKeep i hi).trans (hWeights i hi)) hB hW hBW hWW hCoeffs
      (fun i hi => by rw [hWeightsKeep i hi]; exact hWeightBound i hi)
      hDotWord hCopyWord hBatchWord
  exact hCoreRun.mono le_rfl (fun _ out ⟨hRet,hOutside⟩ =>
    ⟨hRet,fun a hc hr hs => (hOutside a hr hs).trans (hFrame a hc)⟩)

end APSPResearch

end

/-! ### merged from `SelectorLowEndpointWeightedBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The common runtime spans protected by all endpoint calls. -/
def selectorLowEndpointInputRegions
    (table ctx src lengths requests copies width q : ℕ) : List (ℕ × ℕ) :=
  [(table,12*requests),(ctx,3),(src,(2*copies)*(width*q)*requests+q),(lengths,copies*requests)]

def selectorLowEndpointTick (copies q width : ℕ) : ℕ :=
  ((copies*(selectorLowCyclicSourceDescriptorTime+70)+20)+
    ((copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
      selectorLowMatchedScalarBatchTime (copies*q) width+65)+65)

private theorem selectorLowEndpointOutside_of_apart {a base len dst span : ℕ}
    (h : Apart base len dst span) (ha : base ≤ a) (hb : a < base+len) :
    Outside dst span a := by
  unfold Apart at h
  unfold Outside
  omega

set_option maxHeartbeats 600000 in
theorem selectorLowEndpointWeightedBatch_meets
    {lim : Limits} {P : Program}
    {entry pWeights pBinom pGlobal pLoad pRun pSetup pRow pCore pSizes pSizeLoad pStrip
      pBatch pReadLoad pSweep pPrepare pComplement pPair pDegreeCopy pContract pCopy pDot
      d requests table copies ctx src q width lengths rows sizes weights sites pas dst : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hWeightCode : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Sec2.binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pReadLoad))
    (hReadLoad : P[pReadLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+9 < lim.depth) (hCutoff : width ≤ sites)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hTableFit : table+12*requests ≤ lim.space)
    (hLengthsFit : lengths+copies*requests ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)*requests+q ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space) (hPas : pas+(sites+2) ≤ lim.space)
    (hDst : dst+requests ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)*requests+q) ctx (3+3*copies))
    (hLengthsCtx : Apart lengths (copies*requests) ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hWeightsPas : Apart weights width pas (sites+2))
    (hWeightsDst : Apart weights width dst requests)
    (hDstCtx : Apart dst requests ctx (3+3*copies))
    (hDstRows : Apart dst requests rows (((2*width)*q)*copies))
    (hDstSizes : Apart dst requests sizes (q*copies))
    (hInputSep : ∀ base length,
      (base,length) ∈ selectorLowEndpointInputRegions table ctx src lengths requests copies width q →
      Apart base length (ctx+3) (3*copies) ∧
      Apart base length rows (((2*width)*q)*copies) ∧ Apart base length sizes (q*copies) ∧
      Apart base length weights width ∧ Apart base length pas (sites+2) ∧ Apart base length dst requests)
    (hArgs : ∀ j < requests, ∀ x ∈
      [copies,ctx,src+((2*copies)*(width*q))*j,width*q,lengths+copies*j,
        rows,(2*width)*q,width,copies*q,sizes,weights,q], (x : ℤ) ≤ lim.word)
    (hE : μ ctx = (ell.val : ℤ)) (hQ : μ (ctx+1) = (q : ℤ)) (hWidth : μ (ctx+2) = (width : ℤ))
    (hLength : ∀ j < requests, ∀ c < copies, 0 < len j c ∧ len j c ≤ width ∧
      μ (lengths+copies*j+c) = (len j c : ℤ))
    (hRead : ∀ j < requests, ∀ (c : Fin copies) (u : ZMod q) (side : Bool) i, i < len j c.val →
      μ ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
        read j c side i u)
    (hRows : ∀ j < requests, Seg μ (table+12*j)
      (selectorLowEndpointRecordWords j copies ctx src ((2*copies)*(width*q)) (width*q)
        lengths rows ((2*width)*q) width (copies*q) sizes weights q))
    (hB : 0 ≤ B) (hBW : B ≤ lim.word) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCoeffs : ∀ j < requests, ∀ c u side i, i < len j c.val → |read j c side i u| ≤ B)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2) ≤ lim.word)
    (hValueWord : ∀ j < requests,
      |∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)| ≤ lim.word) :
    Meets lim P entry d [requests,table,dst,weights,sites,width,pas] μ
      (selectorLowResidualWeightsTime sites width+requests*(selectorLowEndpointTick copies q width+150)+65)
      (fun _ out => ∀ j < requests, out (dst+j) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)) := by
  let W : ℤ := ((2^sites : ℕ) : ℤ)
  let stride := (2*copies)*(width*q)
  let regions := selectorLowEndpointInputRegions table ctx src lengths requests copies width q
  let keep (a : ℕ) := ∃ base len, (base,len) ∈ regions ∧ base ≤ a ∧ a < base+len
  let value (j : ℕ) := ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)
  let words (j : ℕ) := selectorLowEndpointRecordWords j copies ctx src stride (width*q)
    lengths rows ((2*width)*q) width (copies*q) sizes weights q
  let ready (mem : ℕ → ℤ) := (∀ a, keep a → mem a = μ a) ∧
    ∀ i < width, mem (weights+i) = lowRunResidualWeight sites i width ∧ |mem (weights+i)| ≤ W
  have hKeep (a : ℕ) (ha : keep a) :
      Outside (ctx+3) (3*copies) a ∧ Outside rows (((2*width)*q)*copies) a ∧
      Outside sizes (q*copies) a ∧ Outside weights width a ∧ Outside pas (sites+2) a ∧ Outside dst requests a := by
    obtain ⟨base,length,hreg,hl,hr⟩ := ha
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hInputSep base length hreg
    exact ⟨selectorLowEndpointOutside_of_apart h₁ hl hr,selectorLowEndpointOutside_of_apart h₂ hl hr,
      selectorLowEndpointOutside_of_apart h₃ hl hr,selectorLowEndpointOutside_of_apart h₄ hl hr,
      selectorLowEndpointOutside_of_apart h₅ hl hr,selectorLowEndpointOutside_of_apart h₆ hl hr⟩
  have hIn (base length a : ℕ) (hm : (base,length) ∈ regions) (ha : a < length) :
      keep (base+a) := ⟨base,length,hm,by omega,by omega⟩
  refine (selectorLowGlobalWeightedReadout_records_meets value words ready he hWeightCode hBinom
    hGlobal hLoad std (by omega) hCutoff hWeightsFit hPas hWeightsPas hWord hDst hTableFit
    hValueWord ?_ ?_ (fun _ _ => rfl) ?_ ?_).mono le_rfl (fun _ _ h => h.2)
  · intro mem hw hf
    exact ⟨fun a ha => hf a ⟨(hKeep a ha).2.2.2.1, (hKeep a ha).2.2.2.2.1⟩,hw⟩
  · intro mem hm j hj
    refine ⟨fun a ha => ?_,fun i hi => ?_⟩
    · rw [Function.update_of_ne (by have := (hKeep a ha).2.2.2.2.2; unfold Outside at this; omega)]
      exact hm.1 a ha
    · rw [Function.update_of_ne (by unfold Apart at hWeightsDst; omega)]
      exact hm.2 i hi
  · intro mem hm j hj
    apply (hRows j hj).congr
    intro i hi
    have hi' : i < 12 := hi
    rw [Nat.add_assoc]
    have hMul := Nat.mul_le_mul_left 12 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hMul
    exact hm.1 _ (hIn table (12*requests) (12*j+i) (by simp [regions,selectorLowEndpointInputRegions]) (by omega))
  · intro j hj mem hm'
    let srcj := src+stride*j
    let lenj := lengths+copies*j
    have hSpanSum : stride*j+stride ≤ stride*requests := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hj)
    have hLenSum : copies*j+copies ≤ copies*requests := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left copies (Nat.succ_le_of_lt hj)
    have hLeft : src ≤ srcj := Nat.le_add_right ..
    have hLFit : srcj+(stride+q) ≤ src+(stride*requests+q) := by dsimp [srcj]; omega
    have hLenHigh : lenj+copies ≤ lengths+copies*requests := by dsimp [lenj]; omega
    have hSrcCtx : Apart srcj (stride+q) ctx (3+3*copies) := by
      rcases hSourceCtx with h | h
      · exact Or.inl (hLFit.trans h)
      · exact Or.inr (h.trans hLeft)
    have hSR := (hInputSep src (stride*requests+q) (by simp [stride,selectorLowEndpointInputRegions])).2.1
    have hSS := (hInputSep src (stride*requests+q) (by simp [stride,selectorLowEndpointInputRegions])).2.2.1
    have hSrcRows : Apart srcj (stride+q) rows (((2*width)*q)*copies) := by
      rcases hSR with h | h
      · exact Or.inl (hLFit.trans h)
      · exact Or.inr (h.trans hLeft)
    have hSrcSizes : Apart srcj (stride+q) sizes (q*copies) := by
      rcases hSS with h | h
      · exact Or.inl (hLFit.trans h)
      · exact Or.inr (h.trans hLeft)
    have hLenCtx : Apart lenj copies ctx (3+3*copies) := by
      rcases hLengthsCtx with h | h
      · exact Or.inl (hLenHigh.trans h)
      · exact Or.inr (h.trans (Nat.le_add_right ..))
    have hHeader (i : ℕ) (hi : i < 3) : mem (ctx+i) = μ (ctx+i) :=
      hm'.1 _ (hIn ctx 3 i (by simp [regions,selectorLowEndpointInputRegions]) hi)
    have hLengths' (c : ℕ) (hc : c < copies) :
        0 < len j c ∧ len j c ≤ width ∧ mem (lenj+c) = (len j c : ℤ) := by
      obtain ⟨hp,hw,hv⟩ := hLength j hj c hc
      refine ⟨hp,hw,?_⟩
      rw [show lenj+c = lengths+(copies*j+c) by simp [lenj,Nat.add_assoc]]
      exact (hm'.1 _ (hIn lengths (copies*requests) _ (by simp [regions,selectorLowEndpointInputRegions])
        (by omega))).trans (by simpa only [Nat.add_assoc] using hv)
    have hRead' (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ) (hi : i < len j c.val) :
        mem (srcj+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) = read j c side i u := by
      let off := (2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i
      have hm₁ := Nat.mul_le_mul_right (width*q)
        (show 2*c.val+(if side then 1 else 0)+1 ≤ 2*copies by have := c.isLt; cases side <;> simp <;> omega)
      rw [Nat.add_mul,Nat.one_mul] at hm₁
      have hm₂ := Nat.mul_le_mul_left q (show i+1 ≤ width from (Nat.succ_le_of_lt hi).trans (hLength j hj c.val c.isLt).2.1)
      rw [Nat.mul_succ,Nat.mul_comm q width] at hm₂
      have hu := u.val_lt
      have hoff : off < stride := by dsimp [off,stride]; omega
      have heq : srcj+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i =
          src+(stride*j+off) := by simp [srcj,off,Nat.add_assoc]
      rw [heq]
      exact (hm'.1 _ (hIn src (stride*requests+q) _ (by simp [regions,stride,selectorLowEndpointInputRegions])
        (by omega))).trans (by simpa only [stride,off,Nat.add_assoc] using hRead j hj c u side i hi)
    have hE' : mem ctx = (ell.val : ℤ) := (hHeader 0 (by decide)).trans hE
    have hEnd := selectorLowEndpointSetupRead_prepared_meets (μ := mem) (d := d+3)
      (src := srcj) (lengths := lenj) ell (len j) (read j) B W hRun hSetup hRow hCore hSizeCode
      hSizeLoad hStrip hBatch hReadLoad hSweep hPrep hm hp hdc hContract hCopy hDot (by omega)
      std.space_le (hArgs j hj) hCtxFit (hLenHigh.trans hLengthsFit) hRowsFit hSizesFit hWeightsFit
      (by simpa only [Nat.add_assoc] using hLFit.trans (by simpa only [Nat.add_assoc] using hSourceFit)) hSrcCtx hSrcRows hSrcSizes hLenCtx hCtxRows hCtxSizes hSizesRows
      hWeightsCtx hWeightsRows hWeightsSizes hE'
      ((hHeader 1 (by decide)).trans hQ) ((hHeader 2 (by decide)).trans hWidth)
      hLengths' hRead' (fun i hi => (hm'.2 i hi).1) hB (by positivity) hBW hWord
      (hCoeffs j hj) (fun i hi => (hm'.2 i hi).2) hDotWord hCopyWord hBatchWord
    refine hEnd.mono le_rfl ?_
    intro ret out ⟨hv,hFrame⟩
    refine ⟨hv,⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨hc,hr,hs,_,_,_⟩ := hKeep a ha
      exact (hFrame a hc hr hs).trans (hm'.1 a ha)
    · intro i hi
      have ha : weights ≤ weights+i := Nat.le_add_right ..
      have hb : weights+i < weights+width := Nat.add_lt_add_left hi _
      rw [hFrame (weights+i)
        (by have h := selectorLowEndpointOutside_of_apart hWeightsCtx ha hb; unfold Outside at h ⊢; omega)
        (selectorLowEndpointOutside_of_apart hWeightsRows ha hb)
        (selectorLowEndpointOutside_of_apart hWeightsSizes ha hb)]
      exact hm'.2 i hi
    · intro i hi
      exact hFrame _
        (by have h := selectorLowEndpointOutside_of_apart hDstCtx (Nat.le_add_right dst i)
              (Nat.add_lt_add_left hi dst); unfold Outside at h ⊢; omega)
        (selectorLowEndpointOutside_of_apart hDstRows (by omega) (by omega))
        (selectorLowEndpointOutside_of_apart hDstSizes (by omega) (by omega))

end APSPResearch

end

/-! ### merged from `SelectorLowEndpointWeightedPrepared` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem selectorLowEndpointPreserved {μ mem : ℕ → ℤ} {a base len table span : ℕ}
    (hf : SameOutside μ mem table span) (h : Apart base len table span)
    (ha : base ≤ a) (hb : a < base+len) : mem a = μ a := by
  apply hf
  unfold Apart at h
  unfold Outside
  omega

set_option maxHeartbeats 600000 in
/-- Emit canonical endpoint records and execute the weighted contraction batch. -/
theorem selectorLowEndpointWeightedPrepared_meets
    {lim : Limits} {P : Program}
    {entry pRecords pRecord pWeighted pWeights pBinom pGlobal pLoad pRun pSetup pRow pCore pSizes pSizeLoad pStrip
      pBatch pReadLoad pSweep pPrepare pComplement pPair pDegreeCopy pContract pCopy pDot
      d requests table copies ctx src q width lengths rows sizes weights sites pas dst : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorLowGlobalReadoutPrepareBody pRecords pWeighted))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRecord))
    (hRecord : P[pRecord]? = some selectorLowEndpointRecordBody)
    (hWeighted : P[pWeighted]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hWeightCode : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Sec2.binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pReadLoad))
    (hReadLoad : P[pReadLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+10 < lim.depth) (hCutoff : width ≤ sites)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hTableFit : table+12*requests ≤ lim.space)
    (hLengthsFit : lengths+copies*requests ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)*requests+q ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space) (hPas : pas+(sites+2) ≤ lim.space)
    (hDst : dst+requests ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)*requests+q) ctx (3+3*copies))
    (hLengthsCtx : Apart lengths (copies*requests) ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hWeightsPas : Apart weights width pas (sites+2))
    (hWeightsDst : Apart weights width dst requests)
    (hDstCtx : Apart dst requests ctx (3+3*copies))
    (hDstRows : Apart dst requests rows (((2*width)*q)*copies))
    (hDstSizes : Apart dst requests sizes (q*copies))
    (hInputSep : ∀ base length,
      (base,length) ∈ selectorLowEndpointInputRegions table ctx src lengths requests copies width q →
      Apart base length (ctx+3) (3*copies) ∧
      Apart base length rows (((2*width)*q)*copies) ∧ Apart base length sizes (q*copies) ∧
      Apart base length weights width ∧ Apart base length pas (sites+2) ∧ Apart base length dst requests)
    (hArgs : ∀ j < requests, ∀ x ∈
      [copies,ctx,src+((2*copies)*(width*q))*j,width*q,lengths+copies*j,
        rows,(2*width)*q,width,copies*q,sizes,weights,q], (x : ℤ) ≤ lim.word)
    (hE : μ ctx = (ell.val : ℤ)) (hQ : μ (ctx+1) = (q : ℤ)) (hWidth : μ (ctx+2) = (width : ℤ))
    (hLength : ∀ j < requests, ∀ c < copies, 0 < len j c ∧ len j c ≤ width ∧
      μ (lengths+copies*j+c) = (len j c : ℤ))
    (hRead : ∀ j < requests, ∀ (c : Fin copies) (u : ZMod q) (side : Bool) i, i < len j c.val →
      μ ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
        read j c side i u)
    (hHeaderTable : Apart ctx 3 table (12*requests))
    (hLengthsTable : Apart lengths (copies*requests) table (12*requests))
    (hSourceTable : Apart src ((2*copies)*(width*q)*requests+q) table (12*requests))
    (hEmitArgs : ∀ x ∈ [copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas], (x : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hBW : B ≤ lim.word) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCoeffs : ∀ j < requests, ∀ c u side i, i < len j c.val → |read j c side i u| ≤ B)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2) ≤ lim.word)
    (hValueWord : ∀ j < requests,
      |∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)| ≤ lim.word) :
    Meets lim P entry d [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas] μ
      (requests*(selectorLowEndpointRecordTime+100)+20+
        (selectorLowResidualWeightsTime sites width+requests*(selectorLowEndpointTick copies q width+150)+65)+75)
      (fun _ out => ∀ j < requests, out (dst+j) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)) := by
  refine selectorLowGlobalReadoutPrepare_meets (stride := (2*copies)*(width*q))
    he hRecords hRecord (by omega)
    hTableFit (Nat.le_trans (Nat.le_add_right ..) hSourceFit) hLengthsFit std.space_le hEmitArgs ?_
  intro mem hRecordsReady hf
  have hHeader (i : ℕ) (hi : i < 3) : mem (ctx+i) = μ (ctx+i) :=
    selectorLowEndpointPreserved hf hHeaderTable (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)
  have hLen (j : ℕ) (hj : j < requests) (c : ℕ) (hc : c < copies) :
      0 < len j c ∧ len j c ≤ width ∧ mem (lengths+copies*j+c) = (len j c : ℤ) := by
    obtain ⟨hpos,hfit,hval⟩ := hLength j hj c hc
    have hmul := Nat.mul_le_mul_left copies (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hmul
    exact ⟨hpos,hfit,(selectorLowEndpointPreserved hf hLengthsTable (by omega) (by omega)).trans hval⟩
  have hSource (j : ℕ) (hj : j < requests) (c : Fin copies) (u : ZMod q) (side : Bool)
      (i : ℕ) (hi : i < len j c.val) :
      mem ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
        read j c side i u := by
    have hmul := Nat.mul_le_mul_left ((2*copies)*(width*q)) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hmul
    have hRow : 2*c.val+(if side then 1 else 0)+1 ≤ 2*copies := by
      have := c.isLt
      cases side <;> simp; omega
    have hrow := Nat.mul_le_mul_right (width*q) hRow
    rw [Nat.add_mul,Nat.one_mul] at hrow
    have hd := Nat.mul_le_mul_left q ((Nat.succ_le_of_lt hi).trans (hLength j hj c.val c.isLt).2.1)
    rw [Nat.mul_succ, Nat.mul_comm q width] at hd
    have := u.val_lt
    exact (selectorLowEndpointPreserved hf hSourceTable (by omega) (by omega)).trans
      (hRead j hj c u side i hi)
  exact selectorLowEndpointWeightedBatch_meets ell len read B hWeighted hWeightCode hBinom hGlobal hLoad hRun
    hSetup hRow hCore hSizeCode hSizeLoad hStrip hBatch hReadLoad hSweep hPrep hm hp hdc hContract hCopy hDot
    std (by omega) hCutoff hCtxFit hTableFit hLengthsFit hSourceFit hRowsFit hSizesFit hWeightsFit hPas hDst
    hSourceCtx hLengthsCtx hCtxRows hCtxSizes hSizesRows hWeightsCtx hWeightsRows hWeightsSizes hWeightsPas
    hWeightsDst hDstCtx hDstRows hDstSizes hInputSep hArgs ((hHeader 0 (by decide)).trans hE)
    ((hHeader 1 (by decide)).trans hQ) ((hHeader 2 (by decide)).trans hWidth)
    hLen hSource hRecordsReady hB hBW hWord hCoeffs hDotWord hCopyWord hBatchWord hValueWord

end APSPResearch

end

/-! ### merged from `SelectorLowEndpointInputSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowEndpointHeaderBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3]

def selectorLowEndpointHeaderTime : ℕ :=
  selectorArenaEmitTime (v 0) [v 1,v 2,v 3]

theorem selectorLowEndpointHeader_meets {lim : Limits} {P : Program}
    {entry d ctx residue q width : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowEndpointHeaderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hCtx : ctx+3 ≤ lim.space)
    (_hResidue : (residue : ℤ) ≤ lim.word) (_hQ : (q : ℤ) ≤ lim.word)
    (_hWidth : (width : ℤ) ≤ lim.word) :
    Meets lim P entry d [ctx,residue,q,width] μ selectorLowEndpointHeaderTime
      (fun _ out => Seg out ctx [residue,q,width] ∧ SameOutside μ out ctx 3) := by
  let loc : List ℤ := [ctx,residue,q,width]
  apply Meets.of_body he
  unfold selectorLowEndpointHeaderBody selectorLowEndpointHeaderTime
  refine (selectorArenaEmit_ends loc (v 0) ctx 0 [v 1,v 2,v 3] [residue,q,width] μ
    rfl hCtx hSpace (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hi' : i < 3 := hi
    interval_cases i <;> light_side [loc]
  · intro out h
    simpa using h

/-- Read the scheduled strip lengths, write the scalar endpoint header, then
enter the verified endpoint record generation and contraction routine. -/
def selectorLowEndpointInputSetupBody (pCopy pHeader pReadout : ℕ) : Stmt :=
  .call pCopy [v 0 *' v 2,v 19,v 7,k 0] 20 ;;
  .call pHeader [v 3,v 18,v 14,v 10] 20 ;;
  .call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17] 0

theorem selectorLowEndpointInputSetup_meets {lim : Limits} {P : Program}
    {entry pCopy pHeader pReadout d requests table copies ctx src stride span lengths rows block width
      jobs sizes weights q output sites pas residue schedule tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (len : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowEndpointInputSetupBody pCopy pHeader pReadout))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hHeader : P[pHeader]? = some selectorLowEndpointHeaderBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSchedule : schedule+requests*copies ≤ lim.space)
    (hLengths : lengths+requests*copies ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space)
    (hScheduleLengths : Apart schedule (requests*copies) lengths (requests*copies))
    (hLengthsCtx : Apart lengths (requests*copies) ctx 3)
    (hRead : ∀ j < requests*copies, μ (schedule+j) = (len j : ℤ))
    (hLenWord : ∀ j < requests*copies, (len j : ℤ) ≤ lim.word)
    (hResidue : (residue : ℤ) ≤ lim.word) (hQ : (q : ℤ) ≤ lim.word) (hWidth : (width : ℤ) ≤ lim.word)
    (_hArgs : ∀ x ∈ [requests,table,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q,
      output,sites,pas,schedule], (x : ℤ) ≤ lim.word)
    (hRun : ∀ mem,
      Seg mem ctx [residue,q,width] →
      (∀ j < requests*copies, mem (lengths+j) = (len j : ℤ)) →
      SameOutside2 μ mem lengths (requests*copies) ctx 3 →
      Meets lim P pReadout (d+1) [requests,table,copies,ctx,src,stride,span,lengths,rows,block,width,
        jobs,sizes,weights,q,output,sites,pas] mem tick post) :
    Meets lim P entry d [requests,table,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q,
      output,sites,pas,residue,schedule] μ
      (19*(requests*copies)+10+selectorLowEndpointHeaderTime+tick+130) post := by
  have hN : ((requests*copies : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show requests*copies ≤ lim.space by omega)).trans hSpace
  have hCopyRun := selectorTensorMapCopy_meets (μ := μ) (d := d+1) (src := schedule)
    (dst := lengths) (len := requests*copies) (delta := 0) len hCopy hRead
    (fun j hj => by simpa using hLenWord j hj) (by omega) hSchedule hLengths hScheduleLengths hSpace
  apply Meets.of_body he
  unfold selectorLowEndpointInputSetupBody
  light_call hCopyRun with _ mid hMid
  have hHeadRun := selectorLowEndpointHeader_meets (d := d+1) (μ := mid) hHeader hSpace hCtx hResidue hQ hWidth
  light_call hHeadRun with _ out hOut
  exact Ends.callTo (hRun out hOut.1
    (fun j hj => (hOut.2 (lengths+j) (by unfold Outside; unfold Apart at hLengthsCtx; omega)).trans
      (by simpa using hMid.1 j hj))
    (fun a ha => (hOut.2 a ha.2).trans (hMid.2 a ha.1))) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

set_option maxHeartbeats 600000 in
/-- Populate the endpoint ABI from scheduled lengths, then run the complete weighted readout. -/
theorem selectorLowEndpointScheduledWeighted_meets
    {lim : Limits} {P : Program}
    {entry pSetupInputCopy pHeader pReadout pRecords pRecord pWeighted pWeights pBinom pGlobal pLoad pRun pSetup pRow pCore pSizes pSizeLoad pStrip
      pBatch pReadLoad pSweep pPrepare pComplement pPair pDegreeCopy pContract pCopy pDot
      d requests table copies ctx src q width lengths rows sizes weights sites pas dst schedule : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorLowEndpointInputSetupBody pSetupInputCopy pHeader pReadout))
    (hSetupInputCopy : P[pSetupInputCopy]? = some selectorTensorMapCopyBody)
    (hHeader : P[pHeader]? = some selectorLowEndpointHeaderBody)
    (hReadout : P[pReadout]? = some (selectorLowGlobalReadoutPrepareBody pRecords pWeighted))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRecord))
    (hRecord : P[pRecord]? = some selectorLowEndpointRecordBody)
    (hWeighted : P[pWeighted]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hWeightCode : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Sec2.binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pReadLoad))
    (hReadLoad : P[pReadLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+11 < lim.depth) (hCutoff : width ≤ sites)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hTableFit : table+12*requests ≤ lim.space)
    (hLengthsFit : lengths+copies*requests ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)*requests+q ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space) (hPas : pas+(sites+2) ≤ lim.space)
    (hDst : dst+requests ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)*requests+q) ctx (3+3*copies))
    (hLengthsCtx : Apart lengths (copies*requests) ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hWeightsPas : Apart weights width pas (sites+2))
    (hWeightsDst : Apart weights width dst requests)
    (hDstCtx : Apart dst requests ctx (3+3*copies))
    (hDstRows : Apart dst requests rows (((2*width)*q)*copies))
    (hDstSizes : Apart dst requests sizes (q*copies))
    (hInputSep : ∀ base length,
      (base,length) ∈ selectorLowEndpointInputRegions table ctx src lengths requests copies width q →
      Apart base length (ctx+3) (3*copies) ∧
      Apart base length rows (((2*width)*q)*copies) ∧ Apart base length sizes (q*copies) ∧
      Apart base length weights width ∧ Apart base length pas (sites+2) ∧ Apart base length dst requests)
    (hArgs : ∀ j < requests, ∀ x ∈
      [copies,ctx,src+((2*copies)*(width*q))*j,width*q,lengths+copies*j,
        rows,(2*width)*q,width,copies*q,sizes,weights,q], (x : ℤ) ≤ lim.word)
    (hSchedule : schedule+requests*copies ≤ lim.space)
    (hScheduleLengths : Apart schedule (requests*copies) lengths (requests*copies))
    (hSourceHeader : Apart src ((2*copies)*(width*q)*requests+q) ctx 3)
    (hSourceLengths : Apart src ((2*copies)*(width*q)*requests+q) lengths (requests*copies))
    (hLength : ∀ j < requests, ∀ c < copies, 0 < len j c ∧ len j c ≤ width ∧
      μ (schedule+(j*copies+c)) = (len j c : ℤ))
    (hTopArgs : ∀ x ∈ [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,
      rows,(2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,schedule], (x : ℤ) ≤ lim.word)
    (hRead : ∀ j < requests, ∀ (c : Fin copies) (u : ZMod q) (side : Bool) i, i < len j c.val →
      μ ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
        read j c side i u)
    (hHeaderTable : Apart ctx 3 table (12*requests))
    (hLengthsTable : Apart lengths (copies*requests) table (12*requests))
    (hSourceTable : Apart src ((2*copies)*(width*q)*requests+q) table (12*requests))
    (hEmitArgs : ∀ x ∈ [copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas], (x : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hBW : B ≤ lim.word) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCoeffs : ∀ j < requests, ∀ c u side i, i < len j c.val → |read j c side i u| ≤ B)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2) ≤ lim.word)
    (hValueWord : ∀ j < requests,
      |∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)| ≤ lim.word) :
    Meets lim P entry d [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,ell.val,schedule] μ
      (19*(requests*copies)+10+selectorLowEndpointHeaderTime+(requests*(selectorLowEndpointRecordTime+100)+20+
        (selectorLowResidualWeightsTime sites width+requests*(selectorLowEndpointTick copies q width+150)+65)+75)+130)
      (fun _ out => ∀ j < requests, out (dst+j) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)) := by
  let lenAt (i : ℕ) := len (i/copies) (i%copies)
  have hBlock (i : ℕ) (hi : i < requests*copies) : i/copies < requests ∧ i%copies < copies := by
    have hc : 0 < copies := by by_contra! h; simp [Nat.le_zero.mp h] at hi
    exact ⟨(Nat.div_lt_iff_lt_mul hc).2 hi,Nat.mod_lt _ hc⟩
  have hIndex (i : ℕ) : i/copies*copies+i%copies = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hScheduleRead (i : ℕ) (hi : i < requests*copies) : μ (schedule+i) = (lenAt i : ℤ) := by
    have h := (hLength (i/copies) (hBlock i hi).1 (i%copies) (hBlock i hi).2).2.2
    rwa [hIndex] at h
  have hWidthWord := hTopArgs width (by simp)
  have hQWord := hTopArgs q (by simp)
  have hEllWord : (ell.val : ℤ) ≤ lim.word := (Int.ofNat_le.mpr ell.val_lt.le).trans hQWord
  have hLenWord (i : ℕ) (hi : i < requests*copies) : (lenAt i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hLength (i/copies) (hBlock i hi).1 (i%copies) (hBlock i hi).2).2.1).trans hWidthWord
  have hLC : Apart lengths (requests*copies) ctx 3 := by
    rw [Nat.mul_comm requests copies]
    rcases hLengthsCtx with h | h
    · exact Or.inl h
    · exact Or.inr ((Nat.add_le_add_left (Nat.le_add_right 3 (3*copies)) ctx).trans h)
  refine selectorLowEndpointInputSetup_meets lenAt he hSetupInputCopy hHeader (by omega) std.space_le
    hSchedule (by simpa [Nat.mul_comm] using hLengthsFit) (by omega) hScheduleLengths hLC
    hScheduleRead hLenWord hEllWord hQWord hWidthWord hTopArgs ?_
  intro mem hh hl hf
  have hHeaderAt (i : ℕ) (hi : i < 3) : mem (ctx+i) = ([ell.val,q,width] : List ℤ)[i] := hh i hi
  have hLen (j : ℕ) (hj : j < requests) (c : ℕ) (hc : c < copies) :
      0 < len j c ∧ len j c ≤ width ∧ mem (lengths+copies*j+c) = (len j c : ℤ) := by
    obtain ⟨hpos,hcap,_⟩ := hLength j hj c hc
    have hb := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hb
    have hi : j*copies+c < requests*copies := by omega
    have hv := hl (j*copies+c) hi
    have hcpos : 0 < copies := by omega
    have hd : (j*copies+c)/copies = j := by
      rw [Nat.mul_comm j copies, Nat.mul_add_div hcpos, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hm' : (j*copies+c)%copies = c := by rw [Nat.mul_comm j copies, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    simp only [lenAt,hd,hm'] at hv
    exact ⟨hpos,hcap,by simpa only [Nat.mul_comm j copies,Nat.add_assoc] using hv⟩
  have hSource (j : ℕ) (hj : j < requests) (c : Fin copies) (u : ZMod q) (side : Bool)
      (i : ℕ) (hi : i < len j c.val) :
      mem ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
        read j c side i u := by
    let a := (src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i
    have hmul := Nat.mul_le_mul_left ((2*copies)*(width*q)) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hmul
    have hRow : 2*c.val+(if side then 1 else 0)+1 ≤ 2*copies := by
      have := c.isLt
      cases side <;> simp; omega
    have hrow := Nat.mul_le_mul_right (width*q) hRow
    rw [Nat.add_mul,Nat.one_mul] at hrow
    have hd := Nat.mul_le_mul_left q ((Nat.succ_le_of_lt hi).trans (hLength j hj c.val c.isLt).2.1)
    rw [Nat.mul_succ,Nat.mul_comm q width] at hd
    have := u.val_lt
    have ha : src ≤ a := by dsimp [a]; omega
    have hb : a < src+((2*copies)*(width*q)*requests+q) := by dsimp [a]; omega
    have hOutside {base span : ℕ} (h : Apart src ((2*copies)*(width*q)*requests+q) base span) :
        Outside base span a := by unfold Apart at h; unfold Outside; omega
    exact (hf a ⟨hOutside hSourceLengths,hOutside hSourceHeader⟩).trans (hRead j hj c u side i hi)
  exact selectorLowEndpointWeightedPrepared_meets ell len read B hReadout hRecords hRecord hWeighted
    hWeightCode hBinom hGlobal hLoad hRun hSetup hRow hCore hSizeCode hSizeLoad hStrip hBatch hReadLoad
    hSweep hPrep hm hp hdc hContract hCopy hDot std (by omega) hCutoff hCtxFit hTableFit hLengthsFit
    hSourceFit hRowsFit hSizesFit hWeightsFit hPas hDst hSourceCtx hLengthsCtx hCtxRows hCtxSizes hSizesRows
    hWeightsCtx hWeightsRows hWeightsSizes hWeightsPas hWeightsDst hDstCtx hDstRows hDstSizes hInputSep
    hArgs (hHeaderAt 0 (by decide)) (hHeaderAt 1 (by decide)) (hHeaderAt 2 (by decide))
    hLen hSource hHeaderTable hLengthsTable hSourceTable hEmitArgs hB hBW hWord hCoeffs hDotWord hCopyWord
    hBatchWord hValueWord

end APSPResearch

end

/-! ### merged from `SelectorLowCoefficientBank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Include the single trailing residue row required by the endpoint address checks. -/
def selectorLowCoefficientBankSize (requests copies width q : ℕ) : ℕ :=
  (requests*copies)*(2*(width*q))+q

def selectorLowCoefficientBankZeroBody : Stmt :=
  pass 2 (v 0) (v 1) (k 0) ;;
  .set 0 (k 0)

def selectorLowCoefficientBankZeroTime (span : ℕ) : ℕ := 13*span+10

theorem selectorLowCoefficientBankZero_meets {lim : Limits} {P : Program}
    {d entry span dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowCoefficientBankZeroBody)
    (hDst : dst+span ≤ lim.space) (hWord : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [span,dst] μ (selectorLowCoefficientBankZeroTime span)
      (fun _ out => (∀ i < span, out (dst+i) = 0) ∧ SameOutside μ out dst span) := by
  let zero : ℕ → ℤ := fun _ => 0
  apply Meets.of_body he
  unfold selectorLowCoefficientBankZeroBody selectorLowCoefficientBankZeroTime
  refine Ends.next (13*span+6)
    (Ends.pass (c := 2) (x := 0) (y := 1) (n := span) (dst := dst) (e := k 0)
      zero ?_ ?_ hWord hDst rfl rfl (hT := by light_time)) (by omega)
  · intro i hi
    light_side [zero]
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun _ hi => wrote_done (μ := μ) (dst := dst) (f := zero) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := zero) le_rfl⟩

theorem selectorLowCoefficientBankSize_eq (requests copies width q : ℕ) :
    selectorLowCoefficientBankSize requests copies width q = (2*copies)*(width*q)*requests+q := by
  unfold selectorLowCoefficientBankSize
  ring

/-- Translate canonical restored ranks into the precise address contract used by
the weighted endpoint. Values at padded degrees need not be read. -/
theorem selectorLowCoefficientBank_endpointRead {requests copies width q src : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hLen : ∀ j < requests, ∀ c : Fin copies, len j c.val ≤ width)
    (hRestored : ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q),
      i.val < len r.val c.val →
        μ (src+(selectorLowGlobalSourceRank requests copies width q
          (r,c,if side then 1 else 0,i,u)).val) = read r.val c side i.val (ZMod.finEquiv q u))
    (j : ℕ) (hj : j < requests) (c : Fin copies) (u : ZMod q) (side : Bool) (i : ℕ)
    (hi : i < len j c.val) :
    μ ((src+((2*copies)*(width*q))*j)+(2*c.val+(if side then 1 else 0))*(width*q)+u.val+q*i) =
      read j c side i u := by
  have hEq : (2*copies)*(width*q)*j = j*(copies*(2*(width*q))) := by ring
  rw [hEq]
  exact selectorLowGlobalSourceRank_batchRead μ (fun r c => len r.val c.val)
    (fun r => read r.val) (fun r c => hLen r.val r.isLt c) hRestored ⟨j,hj⟩ c side i hi u

/-- Arguments 0–19 follow the endpoint setup ABI. The remaining words hold
the grouped-dispatch configuration and the dense dimensions. -/
def selectorLowCoefficientBankReadoutBody (pZero pDispatch pEndpoint : ℕ) : Stmt :=
  .call pZero [v 28 +' v 14,v 4] 30 ;;
  .call pDispatch [v 29,v 20,v 6,v 28,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 4] 30 ;;
  .call pEndpoint [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19] 0

theorem selectorLowCoefficientBankReadout_meets {lim : Limits} {P : Program}
    {d entry pZero pDispatch pEndpoint requests table copies ctx src width q lengths rows sizes weights
      output sites pas residue schedule keyCtx ids keys phases offsets cfg sorted source dispatchTime readTime : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} {ready : (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowCoefficientBankReadoutBody pZero pDispatch pEndpoint))
    (hZero : P[pZero]? = some selectorLowCoefficientBankZeroBody)
    (hDepth : d < lim.depth) (hWord : (lim.space : ℤ) ≤ lim.word)
    (hBank : src+selectorLowCoefficientBankSize requests copies width q ≤ lim.space)
    (_hArgs : ∀ x ∈ [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,output,sites,pas,residue,schedule,keyCtx,source,
      ids,keys,phases,offsets,cfg,sorted,(requests*copies)*(2*(width*q)),2*(requests*copies)],
      (x : ℤ) ≤ lim.word)
    (hDispatch : ∀ mem,
      (∀ i < selectorLowCoefficientBankSize requests copies width q, mem (src+i) = 0) →
      SameOutside μ mem src (selectorLowCoefficientBankSize requests copies width q) →
      Meets lim P pDispatch (d+1)
        [2*(requests*copies),keyCtx,width*q,(requests*copies)*(2*(width*q)),
          source,ids,keys,phases,offsets,cfg,sorted,src] mem dispatchTime (fun _ out => ready out))
    (hEndpoint : ∀ mem, ready mem → Meets lim P pEndpoint (d+1)
      [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,(2*width)*q,width,
        copies*q,sizes,weights,q,output,sites,pas,residue,schedule] mem readTime post) :
    Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,(2*width)*q,width,
        copies*q,sizes,weights,q,output,sites,pas,residue,schedule,keyCtx,source,ids,keys,phases,offsets,
        cfg,sorted,(requests*copies)*(2*(width*q)),2*(requests*copies)] μ
      (selectorLowCoefficientBankZeroTime (selectorLowCoefficientBankSize requests copies width q)+
        dispatchTime+readTime+160) post := by
  have hSpan : ((selectorLowCoefficientBankSize requests copies width q : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show selectorLowCoefficientBankSize requests copies width q ≤ lim.space by omega)).trans hWord
  have hSpanExpr : (requests : ℤ)*copies*(2*((width : ℤ)*q))+q ≤ lim.word := by
    simpa only [selectorLowCoefficientBankSize,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hSpan
  have hSpanEq : ((selectorLowCoefficientBankSize requests copies width q : ℕ) : ℤ) =
      (requests : ℤ)*copies*(2*((width : ℤ)*q))+q := by
    simp only [selectorLowCoefficientBankSize,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hSpanNonneg : 0 ≤ (requests : ℤ)*copies*(2*((width : ℤ)*q))+q := by positivity
  have hZeroRun := selectorLowCoefficientBankZero_meets (d := d+1) (μ := μ) hZero hBank hWord
  apply Meets.of_body he
  unfold selectorLowCoefficientBankReadoutBody
  light_call hZeroRun with _ mid hMid
  light_call (hDispatch mid hMid.1 hMid.2) with _ next hNext
  exact Ends.callTo (hEndpoint next hNext) (fun _ _ h => h) (by light_side) (by omega) (by light_time)


theorem selectorLowSortPhaseRestore_frame_meets {lim : Limits} {P : Program}
    {d entry pGrouped pRestore pRoute pSort pVisit pTile n source ids keys phases offsets cfg protect sorted output : ℕ}
    {μ : ℕ → ℤ} (frame : (ℕ → ℤ) → Prop) (keyOf work : ℕ → ℕ) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestore))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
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
    (hDepth : d+2 < lim.depth)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+3)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ i < n, mem (sorted+sortPos keyOf n i) = value i)
    (hFrame : ∀ mem, progress phases mem → frame mem)
    (hFrameStep : ∀ mem out, frame mem → SameOutside mem out output n → frame out)
    (hWord : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim P entry d [n,source,ids,keys,phases,offsets,cfg,sorted,output] μ
      (13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)
      (fun _ out => (∀ i < n, out (output+i) = value i) ∧ frame out) := by
  have hGroup := selectorLowSortPhaseRequests_meets (d := d+1) keyOf work progress hGrouped
    hRoute hSort hVisit hKeys hKey hSource hIDs hKeyFit hOffsets
    hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega) hStart hEmpty hPhase
  apply Meets.of_body he
  unfold selectorLowSortPhaseRestoreBody
  light_call hGroup with ret mid hPost
  obtain ⟨hProgress,_,hPlaced⟩ := hPost
  have hRun := selectorLowRestoreRequestOrder_meets (d := d+1) keyOf value hRestore hSpace
    hIDs hSorted hOutput hIdsOutput hSortedOutput hPlaced (hValues mid hProgress) hWord
  exact Ends.callTo hRun (fun _ out h => ⟨h.1,hFrameStep mid out (hFrame mid hProgress) h.2⟩) (by light_side) (by omega) (by light_time)


theorem selectorLowCyclicGroupedRestore_frame_meets
    {lim : Limits} {P : Program}
    {d entry pExpand pRestore pLoad pStrip copies width q ctx source ids keys phases
      offsets cfg sorted output restoreTick : ℕ} {μ : ℕ → ℤ} (frame : (ℕ → ℤ) → Prop)
    (key : ℕ → ℕ) (value : Fin (copies*(2*(width*q))) → ℤ)
    (he : P[entry]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : keys+(width*q)*(2*copies) ≤ lim.space) (hCtx : ctx+1+2*copies ≤ lim.space)
    (hApart : Apart ctx (1+2*copies) keys ((width*q)*(2*copies)))
    (hSpan : μ ctx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*copies, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [2*copies,ctx,width*q,copies*(2*(width*q)),source,ids,keys,phases,
      offsets,cfg,sorted,output], (x : ℤ) ≤ lim.word)
    (hRestore : ∀ mem,
      SameOutside μ mem keys ((width*q)*(2*copies)) →
      (∀ r : Fin (copies*(2*(width*q))), let x := (selectorLowCyclicSourceRank copies width q).symm r
        mem (keys+r.val) = (key (2*x.1.val+x.2.1.val) : ℤ)) →
      Meets lim P pRestore (d+1)
        [copies*(2*(width*q)),source,ids,keys,phases,offsets,cfg,sorted,output] mem restoreTick
        (fun _ out => (∀ r : Fin (copies*(2*(width*q))), out (output+r.val) = value r) ∧ frame out)) :
    Meets lim P entry d
      [2*copies,ctx,width*q,copies*(2*(width*q)),source,ids,keys,phases,offsets,cfg,sorted,output] μ
      ((2*copies)*(40*(width*q)+125)+20+restoreTick+55)
      (fun _ out => (∀ c side i u,
        out (output+(selectorLowCyclicSourceRank copies width q (c,side,i,u)).val) =
          value (selectorLowCyclicSourceRank copies width q (c,side,i,u))) ∧ frame out) := by
  have hRowsW := hArgs (2*copies) (by simp)
  have hCtxW := hArgs ctx (by simp)
  have hSpanW := hArgs (width*q) (by simp)
  have hCountW := hArgs (copies*(2*(width*q))) (by simp)
  have hSourceW := hArgs source (by simp)
  have hIDsW := hArgs ids (by simp)
  have hKeyW := hArgs keys (by simp)
  have hPhasesW := hArgs phases (by simp)
  have hOffsetsW := hArgs offsets (by simp)
  have hCfgW := hArgs cfg (by simp)
  have hSortedW := hArgs sorted (by simp)
  have hOutputW := hArgs output (by simp)
  have hRun := selectorLowCyclicPhaseKeysExpand_meets (d := d+1) key hExpand hLoad hStrip
    (by omega) hFit hCtx hSpanW hSpace hApart hSpan hKeys
  apply Meets.of_body he
  unfold selectorLowCyclicGroupedRestoreBody
  light_call hRun with _ mid hPost
  obtain ⟨hWritten,hFrame⟩ := hPost
  have hPlaced (r : Fin (copies*(2*(width*q)))) :
      let x := (selectorLowCyclicSourceRank copies width q).symm r
      mid (keys+r.val) = (key (2*x.1.val+x.2.1.val) : ℤ) := by
    intro x
    have hc := x.1.isLt
    have hs := x.2.1.isLt
    have hu := x.2.2.2.isLt
    have hd := Nat.mul_le_mul_left q (Nat.succ_le_of_lt x.2.2.1.isLt)
    rw [Nat.mul_succ,Nat.mul_comm q width] at hd
    have hi : x.2.2.2.val+q*x.2.2.1.val < width*q := by omega
    have hr := selectorLowCyclicSourceRank_val x.1 x.2.1 x.2.2.1 x.2.2.2
    have hx : selectorLowCyclicSourceRank copies width q (x.1,x.2.1,x.2.2.1,x.2.2.2) = r :=
      (selectorLowCyclicSourceRank copies width q).apply_symm_apply r
    rw [hx] at hr
    rw [hr]
    simpa only [Nat.mul_comm (width*q) (2*x.1.val+x.2.1.val),Nat.add_assoc] using
      hWritten (2*x.1.val+x.2.1.val) (by omega) _ hi
  exact Ends.callTo (hRestore mid hFrame hPlaced) (fun _ _ h => ⟨fun _ _ _ _ => h.1 _,h.2⟩)
    (by light_side) (by omega) (by light_time)

theorem selectorLowCyclicGroupedRestore_sorted_frame_meets
    {lim : Limits} {P : Program}
    {d entry pExpand pRestore pLoad pStrip pGrouped pRestoreRows pRoute pSort pVisit pTile
      copies width q ctx n source ids keys phases offsets cfg protect sorted output : ℕ} {μ : ℕ → ℤ} (frame : (ℕ → ℤ) → Prop)
    (key keyOf work : ℕ → ℕ) (value : Fin n → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (hN : n = copies*(2*(width*q)))
    (he : P[entry]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hRestoreEntry : P[pRestore]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestoreRows))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : ctx+1+2*copies ≤ lim.space)
    (hApart : Apart ctx (1+2*copies) keys n)
    (hSpan : μ ctx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*copies, μ (ctx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output],
      (x : ℤ) ≤ lim.word)
    (hProtect : protect ≤ keys)
    (hKeyOf : ∀ r : Fin (copies*(2*(width*q))), let x := (selectorLowCyclicSourceRank copies width q).symm r
      keyOf r.val = key (2*x.1.val+x.2.1.val))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestoreRows]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+4)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ r : Fin n,
      mem (sorted+sortPos keyOf n r.val) = value r)
    (hFrame : ∀ mem, progress phases mem → frame mem)
    (hFrameStep : ∀ mem out, frame mem → SameOutside mem out output n → frame out)
    (hWord : ∀ r : Fin n, |value r| ≤ lim.word) :
    Meets lim P entry d [2*copies,ctx,width*q,n,source,ids,keys,phases,offsets,cfg,sorted,output] μ
      ((2*copies)*(40*(width*q)+125)+20+
        (13*n+countSortTime n phases+35+
          selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+55)
      (fun _ out => (∀ r : Fin n, out (output+r.val) = value r) ∧ frame out) := by
  subst n
  have hCount : (width*q)*(2*copies) = copies*(2*(width*q)) := by ring
  refine (selectorLowCyclicGroupedRestore_frame_meets frame key value he hExpand hLoad hStrip
    (by omega) hSpace (by rwa [hCount]) hCtx (by rwa [hCount]) hSpan hKeys hArgs ?_).mono le_rfl ?_
  · intro mem hExpandedFrame hPlaced
    rw [hCount] at hExpandedFrame
    let val (r : ℕ) := if h : r < copies*(2*(width*q)) then value ⟨r,h⟩ else 0
    have hVal (r : Fin (copies*(2*(width*q)))) : val r.val = value r := by simp [val,r.isLt]
    have hPresent (r : ℕ) (hr : r < copies*(2*(width*q))) : mem (keys+r) = (keyOf r : ℤ) := by
      have h := hPlaced ⟨r,hr⟩
      have h' := hKeyOf ⟨r,hr⟩
      exact h.trans (congrArg (fun k : ℕ => (k : ℤ)) h').symm
    have hRun := selectorLowSortPhaseRestore_frame_meets (d := d+1) frame keyOf work val progress
      hRestoreEntry hGrouped hRestore hRoute hSort hVisit hPresent hKey hSource hIDs
      hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega)
      (fun m hm => hStart m (fun a ha => (hm a ha).trans
        (hExpandedFrame a (by unfold Outside; omega)))) hEmpty hPhase hSorted hOutput hIdsOutput hSortedOutput
      (fun m hm i hi => (hValues m hm ⟨i,hi⟩).trans (hVal ⟨i,hi⟩).symm)
      hFrame hFrameStep (fun i hi => by rw [hVal ⟨i,hi⟩]; exact hWord ⟨i,hi⟩)
    exact hRun.mono le_rfl (fun _ _ h => ⟨fun r => (h.1 r.val r.isLt).trans (hVal r),h.2⟩)
  · intro _ out h
    refine ⟨?_,h.2⟩
    intro r
    let x := (selectorLowCyclicSourceRank copies width q).symm r
    have hr := h.1 x.1 x.2.1 x.2.2.1 x.2.2.2
    have hx : selectorLowCyclicSourceRank copies width q (x.1,x.2.1,x.2.2.1,x.2.2.2) = r :=
      (selectorLowCyclicSourceRank copies width q).apply_symm_apply r
    rw [hx] at hr
    exact hr

set_option maxHeartbeats 600000 in
/-- Consume restored coefficient ranks with the scheduled strip lengths preserved by dispatch. -/
theorem selectorLowEndpointRestoredWeighted_meets
    {lim : Limits} {P : Program}
    {entry pSetupInputCopy pHeader pReadout pRecords pRecord pWeighted pWeights pBinom pGlobal pLoad pRun pSetup pRow pCore pSizes pSizeLoad pStrip
      pBatch pReadLoad pSweep pPrepare pComplement pPair pDegreeCopy pContract pCopy pDot
      d requests table copies ctx src q width lengths rows sizes weights sites pas dst schedule protect : ℕ}
    [NeZero q] {μ mem : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorLowEndpointInputSetupBody pSetupInputCopy pHeader pReadout))
    (hSetupInputCopy : P[pSetupInputCopy]? = some selectorTensorMapCopyBody)
    (hHeader : P[pHeader]? = some selectorLowEndpointHeaderBody)
    (hReadout : P[pReadout]? = some (selectorLowGlobalReadoutPrepareBody pRecords pWeighted))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRecord))
    (hRecord : P[pRecord]? = some selectorLowEndpointRecordBody)
    (hWeighted : P[pWeighted]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hWeightCode : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Sec2.binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pReadLoad))
    (hReadLoad : P[pReadLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+11 < lim.depth) (hCutoff : width ≤ sites)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hTableFit : table+12*requests ≤ lim.space)
    (hLengthsFit : lengths+copies*requests ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)*requests+q ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space) (hPas : pas+(sites+2) ≤ lim.space)
    (hDst : dst+requests ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)*requests+q) ctx (3+3*copies))
    (hLengthsCtx : Apart lengths (copies*requests) ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hWeightsPas : Apart weights width pas (sites+2))
    (hWeightsDst : Apart weights width dst requests)
    (hDstCtx : Apart dst requests ctx (3+3*copies))
    (hDstRows : Apart dst requests rows (((2*width)*q)*copies))
    (hDstSizes : Apart dst requests sizes (q*copies))
    (hInputSep : ∀ base length,
      (base,length) ∈ selectorLowEndpointInputRegions table ctx src lengths requests copies width q →
      Apart base length (ctx+3) (3*copies) ∧
      Apart base length rows (((2*width)*q)*copies) ∧ Apart base length sizes (q*copies) ∧
      Apart base length weights width ∧ Apart base length pas (sites+2) ∧ Apart base length dst requests)
    (hArgs : ∀ j < requests, ∀ x ∈
      [copies,ctx,src+((2*copies)*(width*q))*j,width*q,lengths+copies*j,
        rows,(2*width)*q,width,copies*q,sizes,weights,q], (x : ℤ) ≤ lim.word)
    (hSchedule : schedule+requests*copies ≤ lim.space)
    (hScheduleLengths : Apart schedule (requests*copies) lengths (requests*copies))
    (hSourceHeader : Apart src ((2*copies)*(width*q)*requests+q) ctx 3)
    (hSourceLengths : Apart src ((2*copies)*(width*q)*requests+q) lengths (requests*copies))
    (hLength : ∀ j < requests, ∀ c < copies, 0 < len j c ∧ len j c ≤ width ∧
      μ (schedule+(j*copies+c)) = (len j c : ℤ))
    (hTopArgs : ∀ x ∈ [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,
      rows,(2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,schedule], (x : ℤ) ≤ lim.word)
    (hKept : Kept μ mem protect)
    (hScheduleKept : schedule+requests*copies ≤ protect)
    (hRestored : ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q),
      i.val < len r.val c.val →
        mem (src+(selectorLowGlobalSourceRank requests copies width q
          (r,c,if side then 1 else 0,i,u)).val) = read r.val c side i.val (ZMod.finEquiv q u))
    (hHeaderTable : Apart ctx 3 table (12*requests))
    (hLengthsTable : Apart lengths (copies*requests) table (12*requests))
    (hSourceTable : Apart src ((2*copies)*(width*q)*requests+q) table (12*requests))
    (hEmitArgs : ∀ x ∈ [copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas], (x : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hBW : B ≤ lim.word) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCoeffs : ∀ j < requests, ∀ c u side i, i < len j c.val → |read j c side i u| ≤ B)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2) ≤ lim.word)
    (hValueWord : ∀ j < requests,
      |∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)| ≤ lim.word) :
    Meets lim P entry d [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,ell.val,schedule] mem
      (19*(requests*copies)+10+selectorLowEndpointHeaderTime+(requests*(selectorLowEndpointRecordTime+100)+20+
        (selectorLowResidualWeightsTime sites width+requests*(selectorLowEndpointTick copies q width+150)+65)+75)+130)
      (fun _ out => ∀ j < requests, out (dst+j) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)) := by
  have hLengths (j : ℕ) (hj : j < requests) (c : ℕ) (hc : c < copies) :
      0 < len j c ∧ len j c ≤ width ∧
        mem (schedule+(j*copies+c)) = (len j c : ℤ) := by
    obtain ⟨hpos,hcap,hval⟩ := hLength j hj c hc
    have hmul := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hmul
    exact ⟨hpos,hcap,(hKept _ (by omega)).trans hval⟩
  have hRead := selectorLowCoefficientBank_endpointRead len read
    (fun j hj c => (hLength j hj c.val c.isLt).2.1) hRestored
  exact selectorLowEndpointScheduledWeighted_meets ell len read B he hSetupInputCopy hHeader hReadout
    hRecords hRecord hWeighted hWeightCode hBinom hGlobal hLoad hRun hSetup hRow hCore hSizeCode hSizeLoad
    hStrip hBatch hReadLoad hSweep hPrep hm hp hdc hContract hCopy hDot std hDepth hCutoff hCtxFit hTableFit
    hLengthsFit hSourceFit hRowsFit hSizesFit hWeightsFit hPas hDst hSourceCtx hLengthsCtx hCtxRows hCtxSizes
    hSizesRows hWeightsCtx hWeightsRows hWeightsSizes hWeightsPas hWeightsDst hDstCtx hDstRows hDstSizes
    hInputSep hArgs hSchedule hScheduleLengths hSourceHeader hSourceLengths hLengths hTopArgs hRead
    hHeaderTable hLengthsTable hSourceTable hEmitArgs hB hBW hWord hCoeffs hDotWord hCopyWord hBatchWord
    hValueWord

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedWeightedPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

set_option maxHeartbeats 600000 in
/-- Zero the bank, run occupied grouped tiles in key order, restore the coefficient ranks,
and run the weighted endpoint batch. Full fold uses q = 1. -/
theorem selectorLowGroupedWeightedPipeline_meets
    {lim : Limits} {P : Program}
    {entry pZero pDispatch pEndpoint pExpand pRestore pKeyLoad pKeyStrip pGrouped pRestoreRows
      pRoute pSort pVisit pTile keyCtx source ids keys phases offsets cfg sorted
      pSetupInputCopy pHeader pReadout pRecords pRecord pWeighted pWeights pBinom pGlobal pLoad pRun pSetup pRow pCore pSizes pSizeLoad pStrip
      pBatch pReadLoad pSweep pPrepare pComplement pPair pDegreeCopy pContract pCopy pDot
      d requests table copies ctx src q width lengths rows sizes weights sites pas dst schedule protect : ℕ}
    [NeZero q] {μ : ℕ → ℤ} (ell : ZMod q) (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod q → ℤ) (B : ℤ)
    (key keyOf work : ℕ → ℕ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (value : Fin ((requests*copies)*(2*(width*q))) → ℤ)
    (he : P[entry]? = some (selectorLowCoefficientBankReadoutBody pZero pDispatch pEndpoint))
    (hZero : P[pZero]? = some selectorLowCoefficientBankZeroBody)
    (hDispatchCode : P[pDispatch]? = some (selectorLowCyclicGroupedRestoreBody pExpand pRestore))
    (hExpand : P[pExpand]? = some (selectorLowCyclicCopyBatchBody pKeyLoad))
    (hKeyLoad : P[pKeyLoad]? = some (selectorLowCyclicPhaseKeyLoadBody pKeyStrip))
    (hKeyStrip : P[pKeyStrip]? = some selectorLowCyclicSizeStripBody)
    (hRestoreEntry : P[pRestore]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestoreRows))
    (hKeyCtx : keyCtx+1+2*(requests*copies) ≤ lim.space)
    (hKeyApart : Apart keyCtx (1+2*(requests*copies)) keys ((requests*copies)*(2*(width*q))))
    (hSpan : μ keyCtx = ((width*q : ℕ) : ℤ))
    (hKeys : ∀ j < 2*(requests*copies), μ (keyCtx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word)
    (hDispatchArgs : ∀ x ∈ [2*(requests*copies),keyCtx,width*q,((requests*copies)*(2*(width*q))),source,ids,keys,phases,offsets,cfg,sorted,src],
      (x : ℤ) ≤ lim.word)
    (hProtect : protect ≤ keys)
    (hKeyOf : ∀ r : Fin ((requests*copies)*(2*(width*q))), let x := (selectorLowCyclicSourceRank (requests*copies) width q).symm r
      keyOf r.val = key (2*x.1.val+x.2.1.val))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestoreRows]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKey : ∀ i < ((requests*copies)*(2*(width*q))), keyOf i < phases)
    (hSource : source+((requests*copies)*(2*(width*q))) ≤ lim.space) (hIDs : ids+((requests*copies)*(2*(width*q))) ≤ lim.space)
    (hKeyFit : keys+((requests*copies)*(2*(width*q))) ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source ((requests*copies)*(2*(width*q))) ids ((requests*copies)*(2*(width*q)))) (hSK : Apart source ((requests*copies)*(2*(width*q))) keys ((requests*copies)*(2*(width*q))))
    (hSO : Apart source ((requests*copies)*(2*(width*q))) offsets (phases+1))
    (hIK : Apart ids ((requests*copies)*(2*(width*q))) keys ((requests*copies)*(2*(width*q)))) (hIO : Apart ids ((requests*copies)*(2*(width*q))) offsets (phases+1))
    (hKO : Apart keys ((requests*copies)*(2*(width*q))) offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hOne : 1 ≤ lim.word)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i ((requests*copies)*(2*(width*q))) = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i ((requests*copies)*(2*(width*q))) →
      (∀ j < cntEq keyOf i ((requests*copies)*(2*(width*q))), ∃! r, r < ((requests*copies)*(2*(width*q))) ∧ keyOf r = i ∧
        sortPos keyOf ((requests*copies)*(2*(width*q))) r = cntLt keyOf i ((requests*copies)*(2*(width*q)))+j ∧
        mem (ids+(cntLt keyOf i ((requests*copies)*(2*(width*q)))+j)) = (r : ℤ)) →
      Meets lim P pTile (d+5)
        [cfg,i,((ids+cntLt keyOf i ((requests*copies)*(2*(width*q))) : ℕ) : ℤ),((cntEq keyOf i ((requests*copies)*(2*(width*q))) : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+((requests*copies)*(2*(width*q)))) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+((requests*copies)*(2*(width*q))) ≤ lim.space) (hOutput : src+((requests*copies)*(2*(width*q))) ≤ lim.space)
    (hIdsOutput : Apart ids ((requests*copies)*(2*(width*q))) src ((requests*copies)*(2*(width*q)))) (hSortedOutput : Apart sorted ((requests*copies)*(2*(width*q))) src ((requests*copies)*(2*(width*q))))
    (hValues : ∀ mem, progress phases mem → ∀ r : Fin ((requests*copies)*(2*(width*q))),
      mem (sorted+sortPos keyOf ((requests*copies)*(2*(width*q))) r.val) = value r)
    (hFrame : ∀ mem, progress phases mem → Kept μ mem protect)
    (hDispatchWord : ∀ r : Fin ((requests*copies)*(2*(width*q))), |value r| ≤ lim.word)
    (hKeyPrefix : keyCtx+1+2*(requests*copies) ≤ protect)
    (hBankPrefix : protect ≤ src)
    (hValue : ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width) (u : Fin q),
      i.val < len r.val c.val →
      value (selectorLowGlobalSourceRank requests copies width q (r,c,if side then 1 else 0,i,u)) =
        read r.val c side i.val (ZMod.finEquiv q u))
    (hEndpointCode : P[pEndpoint]? = some (selectorLowEndpointInputSetupBody pSetupInputCopy pHeader pReadout))
    (hSetupInputCopy : P[pSetupInputCopy]? = some selectorTensorMapCopyBody)
    (hHeader : P[pHeader]? = some selectorLowEndpointHeaderBody)
    (hReadout : P[pReadout]? = some (selectorLowGlobalReadoutPrepareBody pRecords pWeighted))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRecord))
    (hRecord : P[pRecord]? = some selectorLowEndpointRecordBody)
    (hWeighted : P[pWeighted]? = some (selectorLowGlobalWeightedReadoutBody pWeights pGlobal))
    (hWeightCode : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Sec2.binomBody)
    (hGlobal : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowEndpointSetupReadBody pSetup pCore))
    (hSetup : P[pSetup]? = some (selectorLowCyclicSourceDescriptorsBody pRow))
    (hRow : P[pRow]? = some selectorLowCyclicSourceDescriptorBody)
    (hCore : P[pCore]? = some (selectorLowCyclicReadoutBody pSizes pBatch pContract))
    (hSizeCode : P[pSizes]? = some (selectorLowCyclicCopyBatchBody pSizeLoad))
    (hSizeLoad : P[pSizeLoad]? = some (selectorLowCyclicSizeLoadBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowCyclicSizeStripBody)
    (hBatch : P[pBatch]? = some (selectorLowCyclicCopyBatchBody pReadLoad))
    (hReadLoad : P[pReadLoad]? = some (selectorLowCyclicCopyLoadBody pSweep))
    (hSweep : P[pSweep]? = some (selectorLowCyclicDegreeSweepBody pPrepare))
    (hPrep : P[pPrepare]? = some (selectorLowCyclicDegreePrepareBody pComplement pPair))
    (hm : P[pComplement]? = some selectorLowCyclicComplementBody)
    (hp : P[pPair]? = some (selectorLowCyclicDegreePairBody pDegreeCopy))
    (hdc : P[pDegreeCopy]? = some selectorLowCyclicDegreeCopyBody)
    (hContract : P[pContract]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+12 < lim.depth) (hCutoff : width ≤ sites)
    (hCtxFit : ctx+3+3*copies ≤ lim.space) (hTableFit : table+12*requests ≤ lim.space)
    (hLengthsFit : lengths+copies*requests ≤ lim.space)
    (hSourceFit : src+(2*copies)*(width*q)*requests+q ≤ lim.space)
    (hRowsFit : rows+((2*width)*q)*copies ≤ lim.space) (hSizesFit : sizes+q*copies ≤ lim.space)
    (hWeightsFit : weights+width ≤ lim.space) (hPas : pas+(sites+2) ≤ lim.space)
    (hDst : dst+requests ≤ lim.space)
    (hSourceCtx : Apart src ((2*copies)*(width*q)*requests+q) ctx (3+3*copies))
    (hLengthsCtx : Apart lengths (copies*requests) ctx (3+3*copies))
    (hCtxRows : Apart ctx (3+3*copies) rows (((2*width)*q)*copies))
    (hCtxSizes : Apart ctx (3+3*copies) sizes (q*copies))
    (hSizesRows : Apart sizes (q*copies) rows (((2*width)*q)*copies))
    (hWeightsCtx : Apart weights width ctx (3+3*copies))
    (hWeightsRows : Apart weights width rows (((2*width)*q)*copies))
    (hWeightsSizes : Apart weights width sizes (q*copies))
    (hWeightsPas : Apart weights width pas (sites+2))
    (hWeightsDst : Apart weights width dst requests)
    (hDstCtx : Apart dst requests ctx (3+3*copies))
    (hDstRows : Apart dst requests rows (((2*width)*q)*copies))
    (hDstSizes : Apart dst requests sizes (q*copies))
    (hInputSep : ∀ base length,
      (base,length) ∈ selectorLowEndpointInputRegions table ctx src lengths requests copies width q →
      Apart base length (ctx+3) (3*copies) ∧
      Apart base length rows (((2*width)*q)*copies) ∧ Apart base length sizes (q*copies) ∧
      Apart base length weights width ∧ Apart base length pas (sites+2) ∧ Apart base length dst requests)
    (hArgs : ∀ j < requests, ∀ x ∈
      [copies,ctx,src+((2*copies)*(width*q))*j,width*q,lengths+copies*j,
        rows,(2*width)*q,width,copies*q,sizes,weights,q], (x : ℤ) ≤ lim.word)
    (hSchedule : schedule+requests*copies ≤ lim.space)
    (hScheduleLengths : Apart schedule (requests*copies) lengths (requests*copies))
    (hSourceHeader : Apart src ((2*copies)*(width*q)*requests+q) ctx 3)
    (hSourceLengths : Apart src ((2*copies)*(width*q)*requests+q) lengths (requests*copies))
    (hLength : ∀ j < requests, ∀ c < copies, 0 < len j c ∧ len j c ≤ width ∧
      μ (schedule+(j*copies+c)) = (len j c : ℤ))
    (hTopArgs : ∀ x ∈ [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,
      rows,(2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,schedule], (x : ℤ) ≤ lim.word)
    (hScheduleKept : schedule+requests*copies ≤ protect)
    (hHeaderTable : Apart ctx 3 table (12*requests))
    (hLengthsTable : Apart lengths (copies*requests) table (12*requests))
    (hSourceTable : Apart src ((2*copies)*(width*q)*requests+q) table (12*requests))
    (hEmitArgs : ∀ x ∈ [copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas], (x : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hBW : B ≤ lim.word) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCoeffs : ∀ j < requests, ∀ c u side i, i < len j c.val → |read j c side i u| ≤ B)
    (hDotWord : (width : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2 ≤ lim.word)
    (hBatchWord : ((copies*q : ℕ) : ℤ)*((width : ℤ)^2*((2^sites : ℕ) : ℤ)*B^2) ≤ lim.word)
    (hValueWord : ∀ j < requests,
      |∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)| ≤ lim.word) :
    Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,(2*width)*q,width,
        copies*q,sizes,weights,q,dst,sites,pas,ell.val,schedule,keyCtx,source,ids,keys,phases,offsets,cfg,
        sorted,(requests*copies)*(2*(width*q)),2*(requests*copies)] μ
      (selectorLowCoefficientBankZeroTime (selectorLowCoefficientBankSize requests copies width q)+
        ((2*(requests*copies))*(40*(width*q)+125)+20+
          (13*((requests*copies)*(2*(width*q)))+countSortTime ((requests*copies)*(2*(width*q))) phases+35+
            selectorVisitBucketsTime phases (fun i => cntLt keyOf i ((requests*copies)*(2*(width*q)))) work+
            45+(45*((requests*copies)*(2*(width*q)))+20)+45)+55)+
        (19*(requests*copies)+10+selectorLowEndpointHeaderTime+
          (requests*(selectorLowEndpointRecordTime+100)+20+
            (selectorLowResidualWeightsTime sites width+requests*(selectorLowEndpointTick copies q width+150)+65)+75)+130)+160)
      (fun _ out => ∀ j < requests, out (dst+j) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead sites width (width-len j c.val) ell (read j c)) := by
  let n := (requests*copies)*(2*(width*q))
  let ready (mem : ℕ → ℤ) := (∀ r : Fin n, mem (src+r.val) = value r) ∧ Kept μ mem protect
  have hBank : src+selectorLowCoefficientBankSize requests copies width q ≤ lim.space := by
    rw [selectorLowCoefficientBankSize_eq]
    simpa only [Nat.add_assoc] using hSourceFit
  have hOutput : src+n ≤ lim.space :=
    (Nat.add_le_add_left (Nat.le_add_right n q) src).trans hBank
  have hEllWord : (ell.val : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ell.val_lt.le).trans (hTopArgs q (by simp))
  have hArgsCombined : ∀ x ∈ [requests,table,copies,ctx,src,(2*copies)*(width*q),width*q,lengths,rows,
      (2*width)*q,width,copies*q,sizes,weights,q,dst,sites,pas,ell.val,schedule,keyCtx,source,
      ids,keys,phases,offsets,cfg,sorted,n,2*(requests*copies)], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      subst x <;> first
      | exact hEllWord
      | (apply hTopArgs; solve | simp)
      | (apply hDispatchArgs; simp [n])
  refine selectorLowCoefficientBankReadout_meets (ready := ready) he hZero (by omega) std.space_le
    hBank hArgsCombined ?_ ?_
  · intro mid _ hZeroFrame
    have hKeepMid : Kept μ mid protect := fun a ha =>
      hZeroFrame a (by unfold Outside; omega)
    have hDispatchSpan := (hKeepMid keyCtx (by omega)).trans hSpan
    have hDispatchKeys (j : ℕ) (hj : j < 2*(requests*copies)) :
        mid (keyCtx+1+j) = (key j : ℤ) ∧ (key j : ℤ) ≤ lim.word :=
      ⟨(hKeepMid _ (by omega)).trans (hKeys j hj).1,(hKeys j hj).2⟩
    exact selectorLowCyclicGroupedRestore_sorted_frame_meets (μ := mid) (d := d+1)
      (copies := requests*copies) (Kept μ · protect) key keyOf work value progress rfl
      hDispatchCode hExpand hKeyLoad hKeyStrip hRestoreEntry (by omega) std.space_le hKeyCtx hKeyApart
      hDispatchSpan hDispatchKeys hDispatchArgs hProtect hKeyOf hGrouped hRestore hRoute hSort hVisit hKey
      hSource hIDs hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hOne
      (fun mem hm => hStart mem (fun a ha => (hm a ha).trans (hKeepMid a ha))) hEmpty hPhase
      hSorted hOutput hIdsOutput hSortedOutput hValues hFrame
      (fun mem out hm ho a ha => (ho a (Or.inl (ha.trans_le hBankPrefix))).trans (hm a ha))
      hDispatchWord
  · intro mid hm'
    exact selectorLowEndpointRestoredWeighted_meets ell len read B hEndpointCode hSetupInputCopy hHeader
      hReadout hRecords hRecord hWeighted hWeightCode hBinom hGlobal hLoad hRun hSetup hRow hCore hSizeCode
      hSizeLoad hStrip hBatch hReadLoad hSweep hPrep hm hp hdc hContract hCopy hDot std (by omega) hCutoff
      hCtxFit hTableFit hLengthsFit hSourceFit hRowsFit hSizesFit hWeightsFit hPas hDst hSourceCtx hLengthsCtx
      hCtxRows hCtxSizes hSizesRows hWeightsCtx hWeightsRows hWeightsSizes hWeightsPas hWeightsDst hDstCtx
      hDstRows hDstSizes hInputSep hArgs hSchedule hScheduleLengths hSourceHeader hSourceLengths hLength
      hTopArgs hm'.2 hScheduleKept (fun r c side i u hi => (hm'.1 _).trans (hValue r c side i u hi))
      hHeaderTable hLengthsTable hSourceTable hEmitArgs hB hBW hWord hCoeffs hDotWord hCopyWord hBatchWord hValueWord

end APSPResearch

end

/-! ### merged from `SelectorLowFullFoldOutput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp Polynomial

theorem selectorLowPairedPhaseRead_fullFold
    (sites cutoff size : ℕ) (ell : ZMod 1) (read : Bool → ℕ → ZMod 1 → ℤ) :
    selectorLowPairedPhaseRead sites cutoff size ell read =
      selectorLowPairedScalarPhaseRead sites cutoff size (fun side i => read side i 0) := by
  rw [selectorLowPairedPhaseRead_eq_scalarSum]
  have h : ∀ u : ZMod 1, u = 0 := fun u => Subsingleton.elim u 0
  simp only [h]
  rw [Finset.univ_unique,Finset.sum_singleton]

open Classical in
/-- Identify the returned full-fold weighted sum with the retained-leaf
numerator across every matched translation pair. -/
theorem selectorLowFullFoldOutput_eq
    {M k shiftsL shiftsR copies : ℕ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (len : ℕ → ℕ) (ell : ZMod 1) (read : Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hLen : ∀ c : Fin copies, len c.val = cutoff-(rank.symm c).1.val.card)
    (hRead : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR) (side : Bool) (i : ℕ),
      i < len (rank w).val →
      let f := factors w.2.1 w.2.2
      read (rank w) side i 0 = (lowRunChannelPolynomial side
        (if side then f.right else f.left) w.1.val).coeff i) :
    (∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M))
        cutoff (cutoff-len c.val) ell (read c)) =
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff := by
  rw [selectorLowScalarTranslationIncidence_packed factors cutoff hc rank
    (fun c side i => read c side i 0) (fun w side i hi => hRead w side i (by
      rwa [hLen, Equiv.symm_apply_apply]))]
  apply Finset.sum_congr rfl
  intro c _
  have hc' : (rank.symm c).1.val.card < cutoff := by
    have h := (rank.symm c).1.property
    unfold lowRunChannels at h
    exact (Finset.mem_filter.mp h).2
  rw [hLen, Nat.sub_sub_self hc'.le, selectorLowPairedPhaseRead_fullFold]


private theorem selectorLowFullFoldKernel_sum
    {R A B I J : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (left : I → A → R) (right : J → B → R) (kernel : A → B → R) :
    (∑ a, ∑ b, ((∑ i, left i a)*(∑ j, right j b))*kernel a b) =
      ∑ i, ∑ j, ∑ a, ∑ b, left i a*right j b*kernel a b := by
  simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ a, ∑ i : I, ∑ b, ∑ j : J,
        left i a * right j b * kernel a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i : I, ∑ a, ∑ b, ∑ j : J,
        left i a * right j b * kernel a b := Finset.sum_comm
    _ = ∑ i : I, ∑ a, ∑ j : J, ∑ b,
        left i a * right j b * kernel a b := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

/-- The low numerator is bilinear in the two independently routed operands. -/
theorem selectorLowFullFoldNumerator_sum
    {R : Type*} [CommRing R] {M k shiftsL shiftsR : ℕ}
    (left : Fin shiftsL → AlignedRawHalf M k → R)
    (right : Fin shiftsR → AlignedRawHalf M k → R) (cutoff : ℕ) :
    lowRunNumerator ⟨fun a => ∑ i, left i a, fun b => ∑ j, right j b⟩ cutoff =
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator ⟨left i, right j⟩ cutoff := by
  unfold lowRunNumerator
  exact selectorLowFullFoldKernel_sum left right _

open Classical in
/-- Contract the concrete full-fold pipeline output into the low numerator
of the underlying operand pair. The shift restrictions must sum back to
each operand pointwise. -/
theorem selectorLowFullFoldContribution_meets
    {lim : Limits} {P : Program}
    {entry d requests copies table ctx src width lengths rows sizes weights dst pas schedule
      keyCtx source ids keys phases offsets cfg sorted tick M k shiftsL shiftsR : ℕ}
    {μ : ℕ → ℤ}
    (rank : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : ℕ → LowRunFactors ℤ M k)
    (left : ℕ → Fin shiftsL → AlignedRawHalf M k → ℤ)
    (right : ℕ → Fin shiftsR → AlignedRawHalf M k → ℤ)
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hc : width ≤ Fintype.card (LowRunSite M))
    (hLeft : ∀ r < requests, ∀ a, ∑ i, left r i a = (factors r).left a)
    (hRight : ∀ r < requests, ∀ a, ∑ j, right r j a = (factors r).right a)
    (hLen : ∀ r < requests, ∀ c : Fin copies, len r c.val = width-(rank.symm c).1.val.card)
    (hRead : ∀ r < requests,
      ∀ (w : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR) (side : Bool) (i : ℕ),
      i < len r (rank w).val →
      read r (rank w) side i 0 = (lowRunChannelPolynomial side
        (if side then right r w.2.2 else left r w.2.1) w.1.val).coeff i)
    (hRun : Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*1),width*1,lengths,rows,(2*width)*1,width,
        copies*1,sizes,weights,1,dst,Fintype.card (LowRunSite M),pas,(0 : ZMod 1).val,schedule,
        keyCtx,source,ids,keys,phases,offsets,cfg,sorted,(requests*copies)*(2*(width*1)),2*(requests*copies)]
      μ tick (fun _ out => ∀ r < requests, out (dst+r) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M))
          width (width-len r c.val) (0 : ZMod 1) (read r c))) :
    Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*1),width*1,lengths,rows,(2*width)*1,width,
        copies*1,sizes,weights,1,dst,Fintype.card (LowRunSite M),pas,(0 : ZMod 1).val,schedule,
        keyCtx,source,ids,keys,phases,offsets,cfg,sorted,(requests*copies)*(2*(width*1)),2*(requests*copies)]
      μ tick (fun _ out => ∀ r < requests, out (dst+r) = lowRunNumerator (factors r) width) := by
  refine hRun.mono le_rfl ?_
  intro _ out hOut r hr
  rw [hOut r hr, selectorLowFullFoldOutput_eq
    (fun i j => ⟨left r i,right r j⟩) width hc rank (len r) 0 (read r) (hLen r hr) (hRead r hr),
    ← selectorLowFullFoldNumerator_sum (left r) (right r) width]
  have hFactors : (⟨fun a => ∑ i, left r i a,fun a => ∑ j, right r j a⟩ : LowRunFactors ℤ M k) = factors r := by
    cases hf : factors r with
    | mk l rr =>
      simp only [LowRunFactors.mk.injEq]
      exact ⟨by funext a; simpa only [hf] using hLeft r hr a,
        by funext a; simpa only [hf] using hRight r hr a⟩
  rw [hFactors]


/-- The left table carries the regional first-accept gate for both axes.
Both operands read their payload at the same inverse-shifted middle pair. -/
def selectorLowRegionalFullFoldFactors
    {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) : LowRunFactors ℤ M k :=
  walshLowRunFactors good Γ Ξ
    (walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
      (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR))
    (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
    QL QR normalL normalR signsL signsR run

open Classical in
/-- At the full-fold ABI, the weighted output is the sum of the translated
low contributions. Each shift pair can carry its own factor pair and gate. -/
theorem selectorLowFullFoldTranslatedContribution_meets
    {lim : Limits} {P : Program}
    {entry d requests copies table ctx src width lengths rows sizes weights dst pas schedule
      keyCtx source ids keys phases offsets cfg sorted tick M k shiftsL shiftsR : ℕ}
    {μ : ℕ → ℤ}
    (rank : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : ℕ → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hc : width ≤ Fintype.card (LowRunSite M))
    (hLen : ∀ r < requests, ∀ c : Fin copies, len r c.val = width-(rank.symm c).1.val.card)
    (hRead : ∀ r < requests,
      ∀ (w : (↥(lowRunChannels M width)) × Fin shiftsL × Fin shiftsR) (side : Bool) (i : ℕ),
      i < len r (rank w).val →
      let f := factors r w.2.1 w.2.2
      read r (rank w) side i 0 = (lowRunChannelPolynomial side
        (if side then f.right else f.left) w.1.val).coeff i)
    (hRun : Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*1),width*1,lengths,rows,(2*width)*1,width,
        copies*1,sizes,weights,1,dst,Fintype.card (LowRunSite M),pas,(0 : ZMod 1).val,schedule,
        keyCtx,source,ids,keys,phases,offsets,cfg,sorted,(requests*copies)*(2*(width*1)),2*(requests*copies)]
      μ tick (fun _ out => ∀ r < requests, out (dst+r) =
        ∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M))
          width (width-len r c.val) (0 : ZMod 1) (read r c))) :
    Meets lim P entry d
      [requests,table,copies,ctx,src,(2*copies)*(width*1),width*1,lengths,rows,(2*width)*1,width,
        copies*1,sizes,weights,1,dst,Fintype.card (LowRunSite M),pas,(0 : ZMod 1).val,schedule,
        keyCtx,source,ids,keys,phases,offsets,cfg,sorted,(requests*copies)*(2*(width*1)),2*(requests*copies)]
      μ tick (fun _ out => ∀ r < requests, out (dst+r) =
        ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors r i j) width) := by
  refine hRun.mono le_rfl ?_
  intro _ out hOut r hr
  exact (hOut r hr).trans
    (selectorLowFullFoldOutput_eq (factors r) width hc rank (len r) 0 (read r) (hLen r hr) (hRead r hr))

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedSelectorTile` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Produce one row from the tile context:
`[activeTable, rareTable, dimension, columns, rowContext]`. The only
scratch outside the row output is the three-word row context. -/
def selectorLowGroupedSelectorTileRowBody (pRow : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 4)) ;;
  .store (v 4) (M (v 0) +' v 1 *' v 3) ;;
  .store (v 4 +' k 1) (M (v 0 +' k 1)) ;;
  .store (v 4 +' k 2) (v 3) ;;
  .call pRow [M (v 0 +' k 3),v 2,k 1,v 4] 0

def selectorLowGroupedSelectorTileRowTime (dim cols : ℕ) : ℕ :=
  walshDenseSweepTime cols (selectorLowGroupedPredicateTime dim+60)+100

theorem selectorLowGroupedSelectorTileRow_meets {lim : Limits} {P : Program}
    {d entry pRow pCell pTest ctx j dst activeTable rareTable dim cols scratch : ℕ}
    {μ : ℕ → ℤ} (active : ℕ → Bool) (allRare : ℕ → ℕ → Bool)
    (he : P[entry]? = some (selectorLowGroupedSelectorTileRowBody pRow))
    (hRow : P[pRow]? = some (walshDenseSweepBody pCell))
    (hCell : P[pCell]? = some (selectorLowGroupedSelectorCellBody pTest))
    (hTest : P[pTest]? = some selectorLowGroupedPredicateBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word)
    (hCtx : ctx+5 ≤ lim.space) (hScratch : scratch+3 ≤ lim.space) (hDst : dst+cols ≤ lim.space)
    (hActive : activeTable+j*dim+dim ≤ lim.space) (hRare : rareTable+cols*dim ≤ lim.space)
    (hCtxSep : Apart ctx 5 scratch 3)
    (hActSep : Apart (activeTable+j*dim) dim scratch 3)
    (hRareSep : Apart rareTable (cols*dim) scratch 3)
    (hScratchDst : Apart scratch 3 dst cols)
    (hActDst : Apart (activeTable+j*dim) dim dst cols)
    (hRareDst : Apart rareTable (cols*dim) dst cols)
    (h0 : μ ctx = (activeTable : ℤ)) (h1 : μ (ctx+1) = (rareTable : ℤ))
    (h2 : μ (ctx+2) = (dim : ℤ)) (h3 : μ (ctx+3) = (cols : ℤ))
    (h4 : μ (ctx+4) = (scratch : ℤ))
    (hAct : ∀ i < dim, μ (activeTable+j*dim+i) = if active i then 1 else 0)
    (hRar : ∀ c < cols, ∀ i < dim, μ (rareTable+c*dim+i) = if allRare c i then 1 else 0) :
    Meets lim P entry d [ctx,j,dst] μ (selectorLowGroupedSelectorTileRowTime dim cols)
      (fun _ out => (∀ c < cols, out (dst+c) = selectorLowGroupedIndicator active (allRare c) dim) ∧
        ∀ z < lim.space, Outside dst cols z → Outside scratch 3 z → out z = μ z) := by
  let activeBase := activeTable+j*dim
  let m0 := Function.update μ scratch (activeBase : ℤ)
  let m1 := Function.update m0 (scratch+1) (rareTable : ℤ)
  let m2 := Function.update m1 (scratch+2) (dim : ℤ)
  have hJ : ((j*dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hx1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hx2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hx3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have hx4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have hKeep (z : ℕ) (hz : Outside scratch 3 z) : m2 z = μ z := by
    unfold Outside at hz
    simp [m2,m1,m0,Function.update_of_ne (by omega : z ≠ scratch+2),
      Function.update_of_ne (by omega : z ≠ scratch+1),Function.update_of_ne (by omega : z ≠ scratch)]
  have hKeep0 (z : ℕ) (hz : Outside scratch 3 z) : m0 z = μ z := by
    unfold Outside at hz
    exact Function.update_of_ne (by omega) _ _
  have hCtxOut (i : ℕ) (hi : i < 5) : Outside scratch 3 (ctx+i) := by
    unfold Outside Apart at *
    omega
  have hm01 : m0 (ctx+1) = (rareTable : ℤ) := (hKeep0 _ (hCtxOut 1 (by decide))).trans h1
  have hm23 : m2 (ctx+3) = (cols : ℤ) := (hKeep _ (hCtxOut 3 (by decide))).trans h3
  have hScratchHeader : m2 scratch = (activeBase : ℤ) ∧
      m2 (scratch+1) = (rareTable : ℤ) ∧ m2 (scratch+2) = (dim : ℤ) := by
    simp [m2,m1,m0]
  have hCall := selectorLowGroupedSelectorRow_meets (d := d+1) (μ := m2)
    active allRare hRow hCell hTest (by omega) hSpace (by omega) hScratch hDst
    hActive hRare hScratchDst hActDst hRareDst hScratchHeader
    (fun i hi => (hKeep _ (by unfold Outside Apart at *; dsimp [activeBase] at *; omega)).trans (hAct i hi))
    (fun c hc i hi => (hKeep _ (by
      have h := Nat.mul_le_mul_right dim (show c+1 ≤ cols by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      unfold Outside Apart at *
      omega)).trans (hRar c hc i hi))
  apply Meets.of_body he
  unfold selectorLowGroupedSelectorTileRowBody selectorLowGroupedSelectorTileRowTime
  light_set (dim : ℤ) using hx2,h2
  light_set (scratch : ℤ) using hx4,h4
  light_store scratch (activeBase : ℤ) using h0,activeBase,Nat.cast_add,Nat.cast_mul
  light_store (scratch+1) (rareTable : ℤ) using hx1,hm01,m0
  light_store (scratch+2) (dim : ℤ)
  refine Ends.callTo hCall ?_ (by light_side [hx3,hm23,m2,m1,m0]) (by omega) (by light_time)
  intro _ out h
  exact ⟨h.2.1,fun z hz hd hs => (h.2.2 z hz hd).trans (hKeep z hs)⟩

/-- Run the concrete selector-row kernel across a whole tile. The active
and rare coordinate lanes survive the sweep. -/
theorem selectorLowGroupedSelectorTile_meets {lim : Limits} {P : Program}
    {d entry pTileRow pRow pCell pTest ctx dst activeTable rareTable dim rows cols scratch : ℕ}
    {μ : ℕ → ℤ} (active rare : ℕ → ℕ → Bool)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pTileRow))
    (hTileRow : P[pTileRow]? = some (selectorLowGroupedSelectorTileRowBody pRow))
    (hRow : P[pRow]? = some (walshDenseSweepBody pCell))
    (hCell : P[pCell]? = some (selectorLowGroupedSelectorCellBody pTest))
    (hTest : P[pTest]? = some selectorLowGroupedPredicateBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hCols : (cols : ℤ) ≤ lim.word) (hRows : (rows : ℤ) ≤ lim.word)
    (hCtx : ctx+5 ≤ lim.space) (hScratch : scratch+3 ≤ lim.space) (hDst : dst+rows*cols ≤ lim.space)
    (hActive : activeTable+rows*dim ≤ lim.space) (hRare : rareTable+cols*dim ≤ lim.space)
    (hCtxSep : Apart ctx 5 scratch 3) (hCtxTile : Apart ctx 5 dst (rows*cols))
    (hActSep : Apart activeTable (rows*dim) scratch 3)
    (hRareSep : Apart rareTable (cols*dim) scratch 3)
    (hScratchDst : Apart scratch 3 dst (rows*cols))
    (hActDst : Apart activeTable (rows*dim) dst (rows*cols))
    (hRareDst : Apart rareTable (cols*dim) dst (rows*cols))
    (h0 : μ ctx = (activeTable : ℤ)) (h1 : μ (ctx+1) = (rareTable : ℤ))
    (h2 : μ (ctx+2) = (dim : ℤ)) (h3 : μ (ctx+3) = (cols : ℤ))
    (h4 : μ (ctx+4) = (scratch : ℤ))
    (hAct : ∀ j < rows, ∀ i < dim, μ (activeTable+j*dim+i) = if active j i then 1 else 0)
    (hRar : ∀ c < cols, ∀ i < dim, μ (rareTable+c*dim+i) = if rare c i then 1 else 0) :
    Meets lim P entry d [ctx,dst,rows,cols,0] μ
      (rows*(selectorLowGroupedSelectorTileRowTime dim cols+55)+5)
      (fun _ out => (∀ j < rows, ∀ c < cols,
        out (dst+j*cols+c) = selectorLowGroupedIndicator (active j) (rare c) dim) ∧
        ∀ z < lim.space, Outside dst (rows*cols) z → Outside scratch 3 z → out z = μ z) := by
  let keep := fun z => z < lim.space ∧ Outside dst (rows*cols) z ∧ Outside scratch 3 z
  refine (selectorLowOuterBlocks_meets
    (fun j c => selectorLowGroupedIndicator (active j) (rare c) dim)
    keep (fun _ => selectorLowGroupedSelectorTileRowTime dim cols)
    he (by omega) hRows hCols (by omega) (by omega) ?_).mono
      (by simp [Nat.mul_comm]) (fun _ _ h => ⟨h.1,fun z hz hd hs => h.2 z ⟨hz,hd,hs⟩⟩)
  intro j hj mid hKeep
  have hm := Nat.mul_le_mul_right dim (show j+1 ≤ rows by omega)
  have hc := Nat.mul_le_mul_right cols (show j+1 ≤ rows by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm hc
  have hCtxKeep (t : ℕ) (ht : t < 5) : mid (ctx+t) = μ (ctx+t) := by
    apply hKeep
    unfold keep Outside Apart at *
    omega
  have hCtx0 : mid ctx = (activeTable : ℤ) := by
    simpa using (hCtxKeep 0 (by decide)).trans h0
  have hActKeep (i : ℕ) (hi : i < dim) : mid (activeTable+j*dim+i) = μ (activeTable+j*dim+i) := by
    apply hKeep
    unfold keep Outside Apart at *
    omega
  have hRareKeep (c i : ℕ) (hc' : c < cols) (hi : i < dim) :
      mid (rareTable+c*dim+i) = μ (rareTable+c*dim+i) := by
    have h := Nat.mul_le_mul_right dim (show c+1 ≤ cols by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    apply hKeep
    unfold keep Outside Apart at *
    omega
  refine (selectorLowGroupedSelectorTileRow_meets (active j) rare
    hTileRow hRow hCell hTest (by omega) hSpace hSmall hCtx hScratch (by omega) (by omega)
    hRare hCtxSep (by unfold Apart at *; omega) hRareSep (by unfold Apart at *; omega)
    (by unfold Apart at *; omega) (by unfold Apart at *; omega)
    hCtx0 ((hCtxKeep 1 (by decide)).trans h1) ((hCtxKeep 2 (by decide)).trans h2)
    ((hCtxKeep 3 (by decide)).trans h3) ((hCtxKeep 4 (by decide)).trans h4)
    (fun i hi => (hActKeep i hi).trans (hAct j hj i hi))
    (fun c hc i hi => (hRareKeep c i hc hi).trans (hRar c hc i hi))).mono le_rfl ?_
  intro _ out h
  refine ⟨h.1,fun z hz => ?_⟩
  rcases hz with ⟨hl,hd,hs⟩ | ⟨hlo,hhi⟩
  · exact h.2 z hl (by unfold Outside at *; omega) hs
  · exact h.2 z (by omega) (by unfold Outside; omega)
      (by unfold Outside Apart at *; omega)

end APSPResearch

end

/-! ### merged from `SelectorLowPackedKeyProducer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem selectorLowPackedCoordinateLane_succ (bit : ℕ → Bool) (i : ℕ) :
    selectorLowPackedCoordinateLane bit (i+1) =
      selectorLowPackedCoordinateLane bit i*2+(if bit i then 1 else 0) := rfl

theorem selectorLowPackedCoordinateLane_append (bit : ℕ → Bool) (left right : ℕ) :
    selectorLowPackedCoordinateLane bit (left+right) =
      selectorLowPackedCoordinateLane bit left*2^right+
        selectorLowPackedCoordinateLane (fun i => bit (left+i)) right := by
  induction right with
  | zero => simp [selectorLowPackedCoordinateLane,selectorKeyRank]
  | succ j ih =>
    rw [Nat.add_succ,selectorLowPackedCoordinateLane_succ,ih,
      selectorLowPackedCoordinateLane_succ,pow_succ]
    ring

private theorem selectorLowPackedLane_same (a b : ℕ → Bool) (n : ℕ)
    (h : ∀ i<n, a i=b i) :
    selectorLowPackedCoordinateLane a n = selectorLowPackedCoordinateLane b n := by
  unfold selectorLowPackedCoordinateLane
  exact selectorKeyRank_congr (fun _ => 2) _ _ n (fun i hi => by rw [h i hi])

/-- Emit the four assembled packed keys. -/
def selectorLowPackedKeyEmitBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4]

theorem selectorLowPackedKeyEmit_meets {lim : Limits} {P : Program}
    {d entry dst : ℕ} {μ : ℕ → ℤ} (a b c e : ℕ)
    (he : P[entry]? = some selectorLowPackedKeyEmitBody)
    (hDst : dst+4 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_ha : (a : ℤ) ≤ lim.word) (_hb : (b : ℤ) ≤ lim.word)
    (_hc : (c : ℤ) ≤ lim.word) (_hd : (e : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,a,b,c,e] μ 30
      (fun _ out => Seg out dst [a,b,c,e] ∧ SameOutside μ out dst 4) := by
  apply Meets.of_body he
  unfold selectorLowPackedKeyEmitBody
  refine (selectorArenaEmit_ends [dst,a,b,c,e] (v 0) dst 0 [v 1,v 2,v 3,v 4] [a,b,c,e] μ
    rfl (by simp; omega) hSpace (by intro; light_side) ?_).mono (by decide) ?_
  · intro i hi mem
    have hi' : i<4 := hi
    interval_cases i <;> light_side
  · intro out h
    exact h

/-- The two anchors retain the correct half and mask the other half.
The scalar placed in register 15 is the common binary join radix. -/
def selectorLowPackedKeyProducerBody (pRank pSlot pMasked pEmit : ℕ) : Stmt :=
  .call pRank [k 2 *' v 5,v 7,v 2] 9 ;;
  .call pSlot [v 3,v 4,k 2 *' v 5,v 6] 10 ;;
  .call pRank [v 5,v 7,v 0] 11 ;;
  .call pMasked [v 0 +' v 5,v 2 +' v 5,v 5] 12 ;;
  .call pMasked [v 1,v 2,v 5] 13 ;;
  .call pRank [v 5,v 7,v 1 +' v 5] 14 ;;
  .set 15 (M (v 6 +' v 5)) ;;
  .call pEmit [v 8,v 9,v 10,v 11 *' v 15 +' v 12,v 13 *' v 15 +' v 14] 0

def selectorLowPackedKeyProducerTime (k slots : ℕ) : ℕ :=
  3*(40*k+20)+(40*k+20)+selectorLowSparseSlotKeyTime slots+
    2*selectorLowMaskedAnchorLaneTime k+175

private def selectorLowFlatLabel {k : ℕ} (labels : Fin k ⊕ Fin k → Bool × Bool)
    (i : ℕ) : Bool × Bool :=
  if hi : i < k+k then labels (finSumFinEquiv.symm ⟨i,hi⟩) else (false,false)

set_option maxHeartbeats 1600000 in
/-- Compile one ordinary label, one window mask and one sparse slot into
the exact four keys accepted by the packed coefficient loader. Input
arrays are read-only, and the emitter writes exactly four words. -/
theorem selectorLowPackedKeyProducer_meets {lim : Limits} {P : Program}
    {d entry pRank pSlot pMasked pEmit labelsA labelsB window sites slots k powers radices dst : ℕ}
    {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) (enumerate : Fin slots ≃ ↥slot.val)
    (he : P[entry]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hA : labelsA+(k+k) ≤ lim.space) (hB : labelsB+(k+k) ≤ lim.space)
    (hWindow : window+(k+k) ≤ lim.space) (hSites : sites+slots ≤ lim.space)
    (hPowers : powers+(k+k)+1 ≤ lim.space) (hRadices : radices+(k+k) ≤ lim.space)
    (hDst : dst+4 ≤ lim.space) (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hRead : ∀ i : Fin (k+k),
      μ (labelsA+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).1 ∧
      μ (labelsB+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).2 ∧
      μ (window+i.val) = selectorLowCoordinateBit (decide (inside (finSumFinEquiv.symm i))))
    (hSitesRead : ∀ j : Fin slots, μ (sites+j.val) = (((selectorLowSparseSlotSites slot enumerate) j).val : ℤ))
    (hPower : ∀ j ≤ k+k, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hRadix : ∀ j < k+k, μ (radices+j) = 2) :
    Meets lim P entry d [labelsA,labelsB,window,sites,slots,k,powers,radices,dst] μ
      (selectorLowPackedKeyProducerTime k slots) (fun _ out =>
        Seg out dst (selectorLowPackedWindowSourceKeys inside cap (lowWindowMixedGroupKey inside labels) slot) ∧
        SameOutside μ out dst 4) := by
  let group := lowWindowMixedGroupKey inside labels
  let flat := selectorLowFlatLabel labels
  let f := selectorLowPackedWindowSourceFields inside cap group slot
  let bit := fun i => (f i).1
  let a := selectorLowPackedCoordinateLane (fun i => (flat i).1) k
  let b := selectorLowPackedCoordinateLane (fun i => (flat (k+i)).1 && !bit (k+i)) k
  let c := selectorLowPackedCoordinateLane (fun i => (flat i).2 && !bit i) k
  let e := selectorLowPackedCoordinateLane (fun i => (flat (k+i)).2) k
  let first := selectorLowPackedCoordinateLane bit (k+k)
  let second := selectorLowPackedCoordinateLane (fun i => (f i).2.1) (k+k)
  have hAnchorA : selectorLowPackedCoordinateLane (fun i => (f i).2.2.1) (k+k) =
      a*2^k+b := by
    rw [selectorLowPackedCoordinateLane_append]
    congr 1
    · congr 1
      apply selectorLowPackedLane_same
      intro i hi
      have hj : i<k+k := by omega
      have he : finSumFinEquiv.symm (⟨i,hj⟩ : Fin (k+k)) = Sum.inl (⟨i,hi⟩ : Fin k) :=
        finSumFinEquiv_symm_apply_castAdd (n := k) ⟨i,hi⟩
      simpa [f,flat,selectorLowFlatLabel,selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hj,he,group]
        using congrArg Prod.fst (selectorLowGroupAnchor_project inside labels ⟨i,hi⟩).1
    · apply selectorLowPackedLane_same
      intro i hi
      have hj : k+i<k+k := by omega
      have he : finSumFinEquiv.symm (⟨k+i,hj⟩ : Fin (k+k)) = Sum.inr (⟨i,hi⟩ : Fin k) :=
        finSumFinEquiv_symm_apply_natAdd (m := k) ⟨i,hi⟩
      simpa [f,flat,selectorLowFlatLabel,bit,selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hj,he,group]
        using congrArg Prod.fst (selectorLowGroupAnchor_project inside labels ⟨i,hi⟩).2
  have hAnchorB : selectorLowPackedCoordinateLane (fun i => (f i).2.2.2) (k+k) =
      c*2^k+e := by
    rw [selectorLowPackedCoordinateLane_append]
    congr 1
    · congr 1
      apply selectorLowPackedLane_same
      intro i hi
      have hj : i<k+k := by omega
      have he : finSumFinEquiv.symm (⟨i,hj⟩ : Fin (k+k)) = Sum.inl (⟨i,hi⟩ : Fin k) :=
        finSumFinEquiv_symm_apply_castAdd (n := k) ⟨i,hi⟩
      simpa [f,flat,selectorLowFlatLabel,bit,selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hj,he,group]
        using congrArg Prod.snd (selectorLowGroupAnchor_project inside labels ⟨i,hi⟩).1
    · apply selectorLowPackedLane_same
      intro i hi
      have hj : k+i<k+k := by omega
      have he : finSumFinEquiv.symm (⟨k+i,hj⟩ : Fin (k+k)) = Sum.inr (⟨i,hi⟩ : Fin k) :=
        finSumFinEquiv_symm_apply_natAdd (m := k) ⟨i,hi⟩
      simpa [f,flat,selectorLowFlatLabel,selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hj,he,group]
        using congrArg Prod.snd (selectorLowGroupAnchor_project inside labels ⟨i,hi⟩).2
  have hKeys : selectorLowPackedWindowSourceKeys inside cap group slot =
      [(first : ℤ),(second : ℤ),((a*2^k+b : ℕ) : ℤ),((c*2^k+e : ℕ) : ℤ)] := by
    change [(first : ℤ),(second : ℤ),((selectorLowPackedCoordinateLane (fun i => (f i).2.2.1) (k+k) : ℕ) : ℤ),
      ((selectorLowPackedCoordinateLane (fun i => (f i).2.2.2) (k+k) : ℕ) : ℤ)] = _
    rw [hAnchorA,hAnchorB]
  have hRAM (i : ℕ) (hi : i<k+k) :
      μ (labelsA+i) = selectorLowCoordinateBit (flat i).1 ∧
      μ (labelsB+i) = selectorLowCoordinateBit (flat i).2 ∧
      μ (window+i) = selectorLowCoordinateBit (bit i) := by
    simpa [flat,f,bit,selectorLowFlatLabel,selectorLowPackedWindowSourceFields,
      selectorLowCoordinateWindowSource,hi] using hRead ⟨i,hi⟩
  have hKey (digit : ℕ → Bool) (n : ℕ) (hn : n≤k+k) :
      ((selectorLowPackedCoordinateLane digit n : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((selectorLowPackedCoordinateLane_lt digit n).le.trans
      (Nat.pow_le_pow_right (by decide) hn))).trans hFit
  have hPowWord (n : ℕ) (hn : n≤k+k) : ((2^n : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hn)).trans hFit
  have hk : ((2^k : ℕ) : ℤ) ≤ lim.word := hPowWord k (by omega)
  have ha : (a : ℤ) ≤ lim.word := hKey _ k (by omega)
  have hb : (b : ℤ) ≤ lim.word := hKey _ k (by omega)
  have hc : (c : ℤ) ≤ lim.word := hKey _ k (by omega)
  have hd : (e : ℤ) ≤ lim.word := hKey _ k (by omega)
  have hFirst : (first : ℤ) ≤ lim.word := hKey _ (k+k) le_rfl
  have hSecond : (second : ℤ) ≤ lim.word := hKey _ (k+k) le_rfl
  have hJoinA : ((a*2^k+b : ℕ) : ℤ) ≤ lim.word :=
    hAnchorA ▸ hKey _ (k+k) le_rfl
  have hJoinB : ((c*2^k+e : ℕ) : ℤ) ≤ lim.word :=
    hAnchorB ▸ hKey _ (k+k) le_rfl
  have hBinary (digits n : ℕ) (hn:n≤k+k) (hs : digits+n≤lim.space) (digit : ℕ → Bool)
      (hDigit : ∀ i<n, μ (digits+i) = selectorLowCoordinateBit (digit i)) :
      Meets lim P pRank (d+1) [n,radices,digits] μ (40*n+20)
        (fun r mem => r = ((selectorLowPackedCoordinateLane digit n : ℕ) : ℤ) ∧ mem=μ) :=
    selectorKeyRank_meets hRank (fun i hi => hRadix i (by omega))
      (fun i hi => by simpa [selectorLowCoordinateBit] using hDigit i hi)
      (fun i _ => by cases digit i <;> decide)
      (fun i hi => by simpa [selectorBinaryKeySpace] using hPowWord i (by omega))
      (by intros; omega) (by omega) hs hSpace
  have hFirstRun := hBinary window (k+k) le_rfl hWindow bit (fun i hi => (hRAM i hi).2.2)
  have hSecondRun := selectorLowCanonicalSparseSlotKey_meets (d := d+1) inside cap group slot enumerate
    hSlot hSpace (by omega) hSites (by omega) hFit hSitesRead (fun i hi => hPower i hi.le)
  have hSecondRun' : Meets lim P pSlot (d+1) [sites,slots,((k+k : ℕ) : ℤ),powers] μ
      (selectorLowSparseSlotKeyTime slots) (fun ret mem => ret = (second : ℤ) ∧ mem=μ) := by
    exact hSecondRun.mono le_rfl (fun _ _ h => ⟨h.1.trans (by rw [hKeys]; rfl),h.2⟩)
  have hARun := hBinary labelsA k (by omega) (by omega) (fun i => (flat i).1)
    (fun i hi => (hRAM i (by omega)).1)
  have hBRun := selectorLowMaskedAnchorLane_meets (d := d+1) (μ := μ) (dim := k)
    (labels := labelsA+k) (window := window+k) (fun i => (flat (k+i)).1) (fun i => bit (k+i))
    hMasked hSpace (by omega) (by omega) (by omega) hk (by
      intro i hi
      simpa [Nat.add_assoc] using And.intro (hRAM (k+i) (by omega)).1 (hRAM (k+i) (by omega)).2.2)
  have hCRun := selectorLowMaskedAnchorLane_meets (d := d+1) (μ := μ) (dim := k)
    (labels := labelsB) (window := window) (fun i => (flat i).2) bit
    hMasked hSpace (by omega) (by omega) (by omega) hk (by
      intro i hi
      exact (hRAM i (by omega)).2)
  have hERun := hBinary (labelsB+k) k (by omega) (by omega) (fun i => (flat (k+i)).2)
    (fun i hi => by simpa [Nat.add_assoc] using (hRAM (k+i) (by omega)).2.1)
  have hEmitRun := selectorLowPackedKeyEmit_meets (d := d+1) (μ := μ)
    first second (a*2^k+b) (c*2^k+e) hEmit hDst hSpace hFirst hSecond hJoinA hJoinB
  have hDim : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  have hPowerAddr : ((powers : ℤ)+(k : ℤ)).toNat = powers+k := by omega
  have hAt := hPower k (by omega)
  apply Meets.of_body he
  unfold selectorLowPackedKeyProducerBody selectorLowPackedKeyProducerTime
  light_call hFirstRun using hDim with r1 mem1 H1
  obtain ⟨hr1,hm1⟩ := H1
  subst r1 mem1
  light_call hSecondRun' using hDim with r2 mem2 H2
  obtain ⟨hr2,hm2⟩ := H2
  subst r2 mem2
  light_call hARun with r3 mem3 H3
  obtain ⟨hr3,hm3⟩ := H3
  subst r3 mem3
  light_call hBRun using Nat.cast_add with r4 mem4 H4
  obtain ⟨hr4,hm4⟩ := H4
  subst r4 mem4
  light_call hCRun with r5 mem5 H5
  obtain ⟨hr5,hm5⟩ := H5
  subst r5 mem5
  light_call hERun using Nat.cast_add with r6 mem6 H6
  obtain ⟨hr6,hm6⟩ := H6
  subst r6 mem6
  light_set (((2^k : ℕ) : ℤ)) using hPowerAddr,hAt
  have hMulA : 0 ≤ (a : ℤ)*(2 : ℤ)^k := by positivity
  have hMulB : 0 ≤ (c : ℤ)*(2 : ℤ)^k := by positivity
  have hWordA : (a : ℤ)*(2 : ℤ)^k+b ≤ lim.word := by exact_mod_cast hJoinA
  have hWordB : (c : ℤ)*(2 : ℤ)^k+e ≤ lim.word := by exact_mod_cast hJoinB
  dsimp only [a,b,c,e] at hMulA hMulB hWordA hWordB
  refine Ends.callTo hEmitRun ?_ (by light_side [a,b,c,e,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
  intro _ out hOut
  exact ⟨by change Seg out dst (selectorLowPackedWindowSourceKeys inside cap group slot); rw [hKeys]; exact hOut.1,hOut.2⟩

end APSPResearch

end

/-! ### merged from `SelectorLowPackedKeySetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize the binary power and radix tables in caller-provided scratch
and produce all four keys. The nine-word key producer ABI is unchanged. -/
def selectorLowPackedKeySetupBody (pPower pFill pKeys : ℕ) : Stmt :=
  .call pPower [v 6,k 2 *' v 5 +' k 1,k 2] 9 ;;
  .call pFill [v 7,k 2 *' v 5,k 2] 9 ;;
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

def selectorLowPackedKeySetupTime (k slots : ℕ) : ℕ :=
  powTableTime (k+k+1)+fillTime (k+k)+selectorLowPackedKeyProducerTime k slots+55

theorem selectorLowPackedKeySetup_meets {lim : Limits} {P : Program}
    {d entry pPower pFill pKeys pRank pSlot pMasked pEmit labelsA labelsB window sites slots k
      powers radices dst : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) (enumerate : Fin slots ≃ ↥slot.val)
    (he : P[entry]? = some (selectorLowPackedKeySetupBody pPower pFill pKeys))
    (hPowerCode : P[pPower]? = some powTableBody)
    (hFillCode : P[pFill]? = some fillBody)
    (hKeysCode : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hA : labelsA+(k+k) ≤ lim.space) (hB : labelsB+(k+k) ≤ lim.space)
    (hWindow : window+(k+k) ≤ lim.space) (hSites : sites+slots ≤ lim.space)
    (hPowers : powers+(k+k)+1 ≤ lim.space) (hRadices : radices+(k+k) ≤ lim.space)
    (hDst : dst+4 ≤ lim.space) (hFit : ((2^(k+k+1) : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart powers (k+k+1) radices (k+k))
    (hProtect : ∀ z, (labelsA ≤ z ∧ z < labelsA+(k+k)) ∨
      (labelsB ≤ z ∧ z < labelsB+(k+k)) ∨ (window ≤ z ∧ z < window+(k+k)) ∨
      (sites ≤ z ∧ z < sites+slots) →
      Outside powers (k+k+1) z ∧ Outside radices (k+k) z)
    (hRead : ∀ i : Fin (k+k),
      μ (labelsA+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).1 ∧
      μ (labelsB+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).2 ∧
      μ (window+i.val) = selectorLowCoordinateBit (decide (inside (finSumFinEquiv.symm i))))
    (hSitesRead : ∀ j : Fin slots, μ (sites+j.val) = (((selectorLowSparseSlotSites slot enumerate) j).val : ℤ)) :
    Meets lim P entry d [labelsA,labelsB,window,sites,slots,k,powers,radices,dst] μ
      (selectorLowPackedKeySetupTime k slots) (fun _ out =>
        Seg out dst (selectorLowPackedWindowSourceKeys inside cap (lowWindowMixedGroupKey inside labels) slot) ∧
        ∀ z, Outside powers (k+k+1) z → Outside radices (k+k) z → Outside dst 4 z → out z = μ z) := by
  have hPowWord (j : ℕ) (hj : j≤k+k+1) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hFit
  have hPowSpace : powers+(k+k+1) ≤ lim.space := by omega
  have hDim : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  have hDim1 : (2 : ℤ)*(k : ℤ)+1 = ((k+k+1 : ℕ) : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowPackedKeySetupBody selectorLowPackedKeySetupTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (b := 2) hPowerCode hSpace
    hPowSpace hPowWord) ?_ (by light_side [hDim1]) (by omega) (by light_time)
  intro _ mid ⟨hTable,hMid⟩
  refine Ends.callToThen (fill_meets (d := d+1) (μ := mid) (x := 2) hFillCode hSpace hRadices)
    ?_ (by light_side [hDim]) (by omega) (by light_time)
  intro _ ready ⟨hTwos,hReady⟩
  have hSettled (z : ℕ)
      (hz : (labelsA ≤ z ∧ z < labelsA+(k+k)) ∨ (labelsB ≤ z ∧ z < labelsB+(k+k)) ∨
        (window ≤ z ∧ z < window+(k+k)) ∨ (sites ≤ z ∧ z < sites+slots)) :
      ready z = μ z := (hReady z (hProtect z hz).2).trans (hMid z (hProtect z hz).1)
  have hRead' (i : Fin (k+k)) :
      ready (labelsA+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).1 ∧
      ready (labelsB+i.val) = selectorLowCoordinateBit (labels (finSumFinEquiv.symm i)).2 ∧
      ready (window+i.val) = selectorLowCoordinateBit (decide (inside (finSumFinEquiv.symm i))) := by
    have hi := i.isLt
    exact ⟨(hSettled _ (Or.inl (by omega))).trans (hRead i).1,
      (hSettled _ (Or.inr (Or.inl (by omega)))).trans (hRead i).2.1,
      (hSettled _ (Or.inr (Or.inr (Or.inl (by omega))))).trans (hRead i).2.2⟩
  have hSites' (j : Fin slots) : ready (sites+j.val) = (((selectorLowSparseSlotSites slot enumerate) j).val : ℤ) := by
    have hj := j.isLt
    exact (hSettled _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (hSitesRead j)
  have hPowers' (j : ℕ) (hj : j≤k+k) : ready (powers+j) = ((2^j : ℕ) : ℤ) := by
    rw [hReady _ (by unfold Apart Outside at *; omega)]
    have hLt : j < (powList 2 (k+k+1)).length := by simpa [length_powList] using Nat.lt_succ_of_le hj
    simpa [powList] using hTable.get hLt
  have hRadix' (j : ℕ) (hj : j<k+k) : ready (radices+j) = 2 := by
    have hLt : j < (List.replicate (k+k) (2 : ℤ)).length := by simpa using hj
    simpa using hTwos.get hLt
  have hRun := selectorLowPackedKeyProducer_meets (d := d+1) (μ := ready) inside cap labels slot enumerate
    hKeysCode hRank hSlot hMasked hEmit hDepth hSpace hSmall hA hB hWindow hSites hPowers hRadices
    hDst (hPowWord (k+k) (by omega)) hRead' hSites' hPowers' hRadix'
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hOut,hFrame⟩
  exact ⟨hOut,fun z hp hr hd => (hFrame z hd).trans ((hReady z hr).trans (hMid z hp))⟩

end APSPResearch

end

/-! ### merged from `SelectorLowPackedKeyBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowPackedKeyJobExpr (j : ℕ) : Expr :=
  if j = 8 then v 2 else M (v 3 +' k j)

/-- Each descriptor names the existing label, window, slot, and radix
inputs. The sweep supplies the final four-word destination directly. -/
def selectorLowPackedKeyJobBody (pKeys : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pKeys ((List.range 9).map selectorLowPackedKeyJobExpr) 0

def selectorLowPackedKeyJobArgs (mem : ℕ → ℤ) (context row dst : ℕ) : List ℤ :=
  (List.range 9).map fun j => if j = 8 then (dst : ℤ) else mem (context+8*row+j)

theorem selectorLowPackedKeyJob_meets {lim : Limits} {P : Program}
    {d entry pKeys context row dst fuel : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowPackedKeyJobBody pKeys))
    (hDepth : d < lim.depth)
    (hContext : context+8*row+8 ≤ lim.space) (hDst : dst ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hKeys : Meets lim P pKeys (d+1) (selectorLowPackedKeyJobArgs μ context row dst)
      μ fuel post) :
    Meets lim P entry d [context,row,dst] μ (fuel+100) post := by
  let addr := context+8*row
  have hAddr : (addr : ℤ) = (context : ℤ)+8*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSafe (j : ℕ) (hj : j < 9) :
      (selectorLowPackedKeyJobExpr j).Safe lim ⟨frame [context,row,dst,addr],μ⟩ := by
    by_cases h : j = 8
    · simp [selectorLowPackedKeyJobExpr,h]
    · simp [selectorLowPackedKeyJobExpr,h,Limits.Addr,abs_le]
      dsimp [addr]
      omega
  have hValue (j : ℕ) :
      (selectorLowPackedKeyJobExpr j).val ⟨frame [context,row,dst,addr],μ⟩ =
        if j = 8 then (dst : ℤ) else μ (context+8*row+j) := by
    by_cases h : j = 8
    · simp [selectorLowPackedKeyJobExpr,h,Expr.val]
    · simp only [selectorLowPackedKeyJobExpr,h,ite_false,Expr.val,Op.eval]
      change μ ((addr : ℤ)+(j : ℤ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  have hCost : (List.map (Expr.cost ∘ selectorLowPackedKeyJobExpr) (List.range 9)).sum ≤ 65 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowPackedKeyJobBody
  light_set (addr : ℤ) using hAddr
  refine Ends.callTo hKeys (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact hSafe j (List.mem_range.mp hj)
    · unfold selectorLowPackedKeyJobArgs
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => hValue j)
  · simp only [List.map_map,Expr.cost]
    omega

/-- Fill the parallel packed-key table while preserving the label and
slot records and all earlier output rows. -/
theorem selectorLowPackedKeyBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pKeys context base count : ℕ} {μ : ℕ → ℤ}
    (keys : ℕ → List ℤ) (keep : ℕ → Prop) (fuel : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pKeys))
    (hDepth : d+1 < lim.depth)
    (hContext : context+8*count ≤ lim.space) (hTable : base+4*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hCtxKeep : ∀ j < count, ∀ i < 8, keep (context+8*j+i))
    (hLen : ∀ j < count, (keys j).length = 4)
    (hKeys : ∀ j < count, ∀ mid,
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pKeys (d+2) (selectorLowPackedKeyJobArgs μ context j (base+4*j)) mid (fuel j)
        (fun _ out => Seg out (base+4*j) (keys j) ∧
          ∀ z, (keep z ∨ base ≤ z ∧ z < base+4*j) → out z = mid z)) :
    Meets lim P entry d [context,base,count,4,0] μ
      ((∑ j ∈ Finset.range count, (fuel j+155))+5)
      (fun _ out => (∀ j < count, Seg out (base+4*j) (keys j)) ∧
        ∀ z, keep z → out z = μ z) := by
  have hCost := selectorLowOuterBlocks_meets (d := d) (μ := μ) (width := 4) (base := base) (count := count)
    (context := context) (fun j i => (keys j)[i]?.getD 0) keep
    (fun j => fuel j+100) he (by omega) (by omega) hSmall (by omega) (by omega) ?_
  · refine hCost.mono ?_ ?_
    · simp [Nat.add_assoc]
    · intro _ out h
      refine ⟨?_,h.2⟩
      intro j hj i hi
      have hi' : i < 4 := hLen j hj ▸ hi
      simpa only [Nat.mul_comm 4,List.getElem?_eq_getElem hi,Option.getD_some] using h.1 j hj i hi'
  · intro j hj mid hFrame
    have hArgs : selectorLowPackedKeyJobArgs mid context j (base+4*j) =
        selectorLowPackedKeyJobArgs μ context j (base+4*j) := by
      unfold selectorLowPackedKeyJobArgs
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      by_cases h : i = 8
      · simp [h]
      · simp only [h,ite_false]
        exact hFrame _ (hCtxKeep j hj i (by omega))
    have h := hKeys j hj mid hFrame
    rw [← hArgs] at h
    have hRun := selectorLowPackedKeyJob_meets hJob hDepth (by omega) (by omega) hSpace h
    rw [Nat.mul_comm j 4]
    refine hRun.mono le_rfl ?_
    intro _ out hPost
    refine ⟨?_,hPost.2⟩
    intro i hi
    have hi' : i < (keys j).length := by rw [hLen j hj]; exact hi
    simpa only [List.getElem?_eq_getElem hi',Option.getD_some] using hPost.1 i hi'

/-- With shared powers and radices, the table charge depends only on
the number of jobs and the total size of their sparse slots. -/
theorem selectorLowPackedKeyBatchTime_eq (k count : ℕ) (slots : ℕ → ℕ) :
    ((∑ j ∈ Finset.range count, (selectorLowPackedKeyProducerTime k (slots j)+155))+5) =
      count*(250*k+470)+45*(∑ j ∈ Finset.range count, slots j)+5 := by
  have h (j : ℕ) : selectorLowPackedKeyProducerTime k (slots j)+155 =
      (250*k+470)+45*slots j := by
    unfold selectorLowPackedKeyProducerTime selectorLowSparseSlotKeyTime
      selectorLowMaskedAnchorLaneTime
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [nsmul_eq_mul]

end APSPResearch

end

/-! ### merged from `SelectorLowCanonicalPackedKeyBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One key-producing job uses the ordinary labels and the sparse subset
that defines its stored window slot. All jobs share the binary tables. -/
structure SelectorLowPackedKeyInput (k : ℕ) where
  labelsA : ℕ
  labelsB : ℕ
  window : ℕ
  sites : ℕ
  slots : ℕ
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  labels : Fin k ⊕ Fin k → Bool × Bool
  slot : LowWindowCoordinate {i // inside i} cap
  enumerate : Fin slots ≃ ↥slot.val

instance selectorLowPackedKeyInputDecidable {k : ℕ} (q : SelectorLowPackedKeyInput k) : DecidablePred q.inside :=
  q.insideDecidable

namespace SelectorLowPackedKeyInput

variable {k : ℕ} (q : SelectorLowPackedKeyInput k)

def args (powers radices : ℕ) : List ℤ :=
  [q.labelsA,q.labelsB,q.window,q.sites,q.slots,k,powers,radices]

def keys : List ℤ :=
  selectorLowPackedWindowSourceKeys q.inside q.cap (lowWindowMixedGroupKey q.inside q.labels) q.slot

@[simp] theorem keys_length : q.keys.length=4 := rfl

def Loaded (mem : ℕ → ℤ) : Prop :=
  (∀ i : Fin (k+k),
    mem (q.labelsA+i.val) = selectorLowCoordinateBit (q.labels (finSumFinEquiv.symm i)).1 ∧
    mem (q.labelsB+i.val) = selectorLowCoordinateBit (q.labels (finSumFinEquiv.symm i)).2 ∧
    mem (q.window+i.val) = selectorLowCoordinateBit (decide (q.inside (finSumFinEquiv.symm i)))) ∧
  ∀ j : Fin q.slots, mem (q.sites+j.val) = (((selectorLowSparseSlotSites q.slot q.enumerate) j).val : ℤ)

def InputCell (z : ℕ) : Prop :=
  ¬ Outside q.labelsA (k+k) z ∨ ¬ Outside q.labelsB (k+k) z ∨
  ¬ Outside q.window (k+k) z ∨ ¬ Outside q.sites q.slots z

theorem Loaded.frame {q : SelectorLowPackedKeyInput k} {mem out : ℕ → ℤ}
    (h : q.Loaded mem) (hFrame : ∀ z, q.InputCell z → out z = mem z) :
    q.Loaded out := by
  refine ⟨?_,?_⟩
  · intro i
    have hi := i.isLt
    exact ⟨(hFrame _ (Or.inl (by unfold Outside; omega))).trans (h.1 i).1,
      (hFrame _ (Or.inr (Or.inl (by unfold Outside; omega)))).trans (h.1 i).2.1,
      (hFrame _ (Or.inr (Or.inr (Or.inl (by unfold Outside; omega))))).trans (h.1 i).2.2⟩
  · intro j
    have hj := j.isLt
    exact (hFrame _ (Or.inr (Or.inr (Or.inr (by unfold Outside; omega))))).trans (h.2 j)

def Fits (lim : Limits) : Prop :=
  q.labelsA+(k+k) ≤ lim.space ∧ q.labelsB+(k+k) ≤ lim.space ∧
  q.window+(k+k) ≤ lim.space ∧ q.sites+q.slots ≤ lim.space

end SelectorLowPackedKeyInput

theorem selectorLowPackedKeyJobArgs_of_seg {k context row dst powers radices : ℕ}
    (q : SelectorLowPackedKeyInput k) {μ : ℕ → ℤ}
    (h : Seg μ (context+8*row) (q.args powers radices)) :
    selectorLowPackedKeyJobArgs μ context row dst =
      [q.labelsA,q.labelsB,q.window,q.sites,q.slots,k,powers,radices,dst] := by
  have h0 := h.get (i := 0) (by change 0<8; decide)
  have h1 := h.get (i := 1) (by change 1<8; decide)
  have h2 := h.get (i := 2) (by change 2<8; decide)
  have h3 := h.get (i := 3) (by change 3<8; decide)
  have h4 := h.get (i := 4) (by change 4<8; decide)
  have h5 := h.get (i := 5) (by change 5<8; decide)
  have h6 := h.get (i := 6) (by change 6<8; decide)
  have h7 := h.get (i := 7) (by change 7<8; decide)
  simp only [SelectorLowPackedKeyInput.args] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [selectorLowPackedKeyJobArgs,List.range_succ,List.range_zero,List.map_append,List.map_nil,
    List.nil_append,List.singleton_append,List.map_cons,if_pos,
    show (0 : ℕ) ≠ 8 by decide,show (1 : ℕ) ≠ 8 by decide,show (2 : ℕ) ≠ 8 by decide,
    show (3 : ℕ) ≠ 8 by decide,show (4 : ℕ) ≠ 8 by decide,show (5 : ℕ) ≠ 8 by decide,
    show (6 : ℕ) ≠ 8 by decide,show (7 : ℕ) ≠ 8 by decide]
  exact congrArg (fun x : ℤ => [x,μ (context+8*row+1),μ (context+8*row+2),
    μ (context+8*row+3),μ (context+8*row+4),μ (context+8*row+5),
    μ (context+8*row+6),μ (context+8*row+7),dst]) h0 |>.trans
    (by rw [h1,h2,h3,h4,h5,h6,h7]; rfl)

def selectorLowCanonicalPackedKeyBatchTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedKeyInput k) : ℕ :=
  (∑ i : Fin count, (selectorLowPackedKeyProducerTime k (request i).slots+155))+5

set_option maxHeartbeats 1000000 in
/-- The existing outer sweep calls the concrete key producer for each row.
It shares one binary radix table and one power table across all records. -/
theorem selectorLowCanonicalPackedKeyBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pKeys pRank pSlot pMasked pEmit context base count k powers radices : ℕ}
    {μ : ℕ → ℤ}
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
    (hRadixRead : ∀ j < k+k, μ (radices+j) = 2) :
    Meets lim P entry d [context,base,count,4,0] μ (selectorLowCanonicalPackedKeyBatchTime request)
      (fun _ out => (∀ i : Fin count, Seg out (base+4*i.val) (request i).keys) ∧
        ∀ z, keep z → out z = μ z) := by
  let keys (j : ℕ) := if h : j<count then (request ⟨j,h⟩).keys else []
  let fuel (j : ℕ) := if h : j<count then selectorLowPackedKeyProducerTime k (request ⟨j,h⟩).slots else 0
  refine (selectorLowPackedKeyBatch_meets keys keep fuel he hJob (by omega) hContext hTable hSpace hSmall
    (fun j hj => hKeepRecord ⟨j,hj⟩) (fun j hj => by simp [keys,hj]) ?_).mono ?_ ?_
  · intro j hj mid hFrame
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hNow := (hLoaded i).frame (fun z hz => hFrame z (hKeepInput i z hz))
    have hP' (j : ℕ) (hj : j≤k+k) : mid (powers+j) = ((2^j : ℕ) : ℤ) :=
      (hFrame _ (hKeepPowers j hj)).trans (hPowerRead j hj)
    have hR' (j : ℕ) (hj : j<k+k) : mid (radices+j) = 2 :=
      (hFrame _ (hKeepRadices j hj)).trans (hRadixRead j hj)
    obtain ⟨hA,hB,hWindow,hSites⟩ := hInputFit i
    have hRun := selectorLowPackedKeyProducer_meets (d := d+2) (μ := mid) (dst := base+4*j)
      q.inside q.cap q.labels q.slot q.enumerate hKeys hRank hSlot hMasked hEmit hDepth hSpace hSmall
      hA hB hWindow hSites hPowers hRadices (by omega) hFit hNow.1 hNow.2 hP' hR'
    rw [selectorLowPackedKeyJobArgs_of_seg q (hRow i)]
    simp only [fuel,dif_pos hj,keys]
    refine hRun.mono le_rfl ?_
    intro _ out hOut
    refine ⟨hOut.1,?_⟩
    intro z hz
    apply hOut.2 z
    unfold Outside
    rcases hz with hz | hz
    · have ho := hKeepOut z hz
      unfold Outside at ho
      omega
    · omega
  · unfold selectorLowCanonicalPackedKeyBatchTime
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => fuel j+155)]
    simp [fuel]
  · intro _ out h
    exact ⟨fun i => by simpa [keys,i.isLt] using h.1 i.val i.isLt, h.2⟩

end APSPResearch

end

/-! ### merged from `SelectorLowKeyInputsFromMasks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode ordinary label masks, a window mask, and a slot mask into six
consecutive buffers. The sparse slot inventory is the selected-position
list from the verified locator routine. ABI
`[packedA,packedB,packedWindow,packedSlot,powers,dim,scratch]`. -/
def selectorLowKeyInputsFromMasksBody (pBits pLists : ℕ) : Stmt :=
  .call pBits [v 0,v 4,v 6,v 5] 7 ;;
  .call pBits [v 1,v 4,v 6 +' v 5,v 5] 7 ;;
  .call pBits [v 2,v 4,v 6 +' k 2 *' v 5,v 5] 7 ;;
  .call pBits [v 3,v 4,v 6 +' k 3 *' v 5,v 5] 7 ;;
  .call pLists [v 6 +' k 3 *' v 5,v 6 +' k 4 *' v 5,v 6 +' k 5 *' v 5,v 5,k 0,k 0] 0

def selectorLowKeyInputsFromMasksTime (dim : ℕ) : ℕ :=
  4*walshPackedSelectorBitsTime dim+walshMaskLocatorListsTime dim+160

theorem selectorLowKeyInputsFromMasks_meets {lim : Limits} {P : Program}
    {d entry pBits pLists powers dim scratch : ℕ} {μ : ℕ → ℤ}
    (a b window : Fin dim → Bool) (slot : Finset (Fin dim))
    (he : P[entry]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+dim ≤ lim.space) (hScratch : scratch+6*dim ≤ lim.space)
    (hSep : Apart powers dim scratch (6*dim))
    (hBound : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < dim, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d
      [(walshWordIndex dim a).val,(walshWordIndex dim b).val,(walshWordIndex dim window).val,
        (walshWordIndex dim (fun i => decide (i ∈ slot))).val,powers,dim,scratch] μ
      (selectorLowKeyInputsFromMasksTime dim)
      (fun _ out => (∀ i : Fin dim,
        out (scratch+i.val) = selectorLowCoordinateBit (a i) ∧
        out (scratch+dim+i.val) = selectorLowCoordinateBit (b i) ∧
        out (scratch+2*dim+i.val) = selectorLowCoordinateBit (window i)) ∧
        Seg out (scratch+4*dim) ((retainedIndices slot).map fun j => (j.val : ℤ)) ∧
        SameOutside μ out scratch (6*dim)) := by
  have hPtr (c : ℕ) (hc : c ≤ 6) : (scratch : ℤ)+(c : ℤ)*dim ≤ lim.word := by
    have hx := Nat.mul_le_mul_right dim hc
    have hxi := Int.ofNat_le.mpr hx
    push_cast at hxi
    omega
  have hDst (c : ℕ) (hc : c<6) : scratch+c*dim+dim ≤ lim.space := by
    have h := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at h
    omega
  have hPowerSep (c : ℕ) (hc : c<6) : Apart powers dim (scratch+c*dim) dim := by
    have h := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at h
    unfold Apart at *
    omega
  have hCastIndex (w : Fin dim → Bool) : (((walshWordIndex dim w).val : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (walshWordIndex dim w).isLt.le).trans hBound
  have ha := hCastIndex a
  have hb := hCastIndex b
  have hw := hCastIndex window
  have hs := hCastIndex (fun i => decide (i ∈ slot))
  have hSmall1 : (1 : ℤ) ≤ lim.word := by omega
  have hDecode (c : ℕ) (hc : c<6) (w : Fin dim → Bool) (mem : ℕ → ℤ)
      (hp : ∀ i<dim, mem (powers+i) = ((2^i : ℕ) : ℤ)) :
      Meets lim P pBits (d+1) [(walshWordIndex dim w).val,powers,((scratch+c*dim : ℕ) : ℤ),dim] mem
        (walshPackedSelectorBitsTime dim) (fun ret out =>
          ret = 0 ∧ (∀ i : Fin dim, out (scratch+c*dim+i.val) = walshLocatorBitWord (w i)) ∧
          SameOutside mem out (scratch+c*dim) dim) :=
    walshPackedSelectorBits_meets w hBits hp hPow (hDst c hc) (hPowerSep c hc)
      hSpace hSmall1 hBound
  have hPNext {mem out : ℕ → ℤ} {c : ℕ} (hc : c<6)
      (hp : ∀ i<dim, mem (powers+i) = ((2^i : ℕ) : ℤ))
      (hf : SameOutside mem out (scratch+c*dim) dim) :
      ∀ i<dim, out (powers+i) = ((2^i : ℕ) : ℤ) := by
    intro i hi
    have h := hPowerSep c hc
    exact (hf _ (by unfold Apart Outside at *; omega)).trans (hp i hi)
  have hSlotCount : slot.card ≤ dim := by
    simpa using Finset.card_le_univ slot
  have hCompCount : slotᶜ.card ≤ dim := by
    simpa using Finset.card_le_univ slotᶜ
  have hBitsWord (b : Bool) : walshLocatorBitWord b = selectorLowCoordinateBit b := by
    cases b <;> rfl
  apply Meets.of_body he
  unfold selectorLowKeyInputsFromMasksBody selectorLowKeyInputsFromMasksTime
  have hRun0 := hDecode 0 (by decide) a μ hPowers
  light_call hRun0 using Nat.zero_mul,Nat.add_zero with r0 mem0 h0
  have hP0 := hPNext (by decide : 0<6) hPowers h0.2.2
  have hRun1 := hDecode 1 (by decide) b mem0 hP0
  light_call hRun1 using Nat.one_mul,Nat.cast_add with r1 mem1 h1
  have hP1 := hPNext (by decide : 1<6) hP0 h1.2.2
  have hRun2 := hDecode 2 (by decide) window mem1 hP1
  light_call hRun2 using Nat.cast_add,Nat.cast_mul with r2 mem2 h2
  have hP2 := hPNext (by decide : 2<6) hP1 h2.2.2
  have hRun3 := hDecode 3 (by decide) (fun i => decide (i ∈ slot)) mem2 hP2
  light_call hRun3 using Nat.cast_add,Nat.cast_mul with r3 mem3 h3
  have hList := walshMaskLocatorLists_meets (d := d+1) (μ := mem3) slot hLists
    (by omega : scratch+3*dim+dim ≤ lim.space)
    (by omega : scratch+4*dim+slot.card ≤ lim.space)
    (by omega : scratch+5*dim+slotᶜ.card ≤ lim.space)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
    hSpace hSmall1 h3.2.1
  refine Ends.callTo hList ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
  intro _ out hOut
  refine ⟨?_,hOut.2.1,?_⟩
  · intro i
    dsimp only
    have hi := i.isLt
    have hKeep (c : ℕ) (hc : c<3) :
        out (scratch+c*dim+i.val) = mem3 (scratch+c*dim+i.val) := by
      have h := Nat.mul_le_mul_right dim hc.le
      exact hOut.2.2.2 _ (by unfold Outside; omega) (by unfold Outside; omega)
    constructor
    · rw [show scratch+i.val = scratch+0*dim+i.val by simp,hKeep 0 (by decide)]
      rw [h3.2.2 _ (by unfold Outside; omega),h2.2.2 _ (by unfold Outside; omega),
        h1.2.2 _ (by unfold Outside; omega),h0.2.1 i,hBitsWord]
    constructor
    · rw [show scratch+dim+i.val = scratch+1*dim+i.val by simp,hKeep 1 (by decide)]
      rw [h3.2.2 _ (by unfold Outside; omega),h2.2.2 _ (by unfold Outside; omega),
        h1.2.1 i,hBitsWord]
    · rw [hKeep 2 (by decide),h3.2.2 _ (by unfold Outside; omega),h2.2.1 i,hBitsWord]
  · intro z hz
    have hOutBlock (c : ℕ) (hc : c<6) : Outside (scratch+c*dim) dim z := by
      have h := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at h
      unfold Outside at *
      omega
    exact (hOut.2.2.2 z (by have := hOutBlock 4 (by decide); unfold Outside at *; omega)
      (by have := hOutBlock 5 (by decide); unfold Outside at *; omega)).trans
      ((h3.2.2 z (hOutBlock 3 (by decide))).trans
        ((h2.2.2 z (hOutBlock 2 (by decide))).trans
          ((h1.2.2 z (hOutBlock 1 (by decide))).trans (h0.2.2 z (hOutBlock 0 (by decide))))))

def selectorLowSlotFlatten {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) :
    {i // inside i} ↪ Fin (k+k) :=
  (Function.Embedding.subtype _).trans finSumFinEquiv.toEmbedding

def selectorLowFlatSlotMask {k cap : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    (slot : LowWindowCoordinate {i // inside i} cap) : Finset (Fin (k+k)) :=
  slot.val.map (selectorLowSlotFlatten inside)

noncomputable def selectorLowFlatSlotEnumeration {k cap : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    (slot : LowWindowCoordinate {i // inside i} cap) :
    Fin (retainedIndices (selectorLowFlatSlotMask slot)).length ≃ ↥slot.val :=
  ((List.Nodup.getEquiv (retainedIndices (selectorLowFlatSlotMask slot))
    (retainedIndices_nodup _)).trans (Equiv.subtypeEquivRight (mem_retainedIndices _))).trans
      (Finset.equivMap (selectorLowSlotFlatten inside) slot.val).symm

theorem selectorLowFlatSlotEnumeration_value {k cap : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    (slot : LowWindowCoordinate {i // inside i} cap)
    (j : Fin (retainedIndices (selectorLowFlatSlotMask slot)).length) :
    selectorLowSparseSlotSites slot (selectorLowFlatSlotEnumeration slot) j =
      (retainedIndices (selectorLowFlatSlotMask slot)).get j := by
  let E := Finset.equivMap (selectorLowSlotFlatten inside) slot.val
  let x := ((List.Nodup.getEquiv (retainedIndices (selectorLowFlatSlotMask slot))
    (retainedIndices_nodup _)).trans (Equiv.subtypeEquivRight (mem_retainedIndices _))) j
  change (E (E.symm x)).val = _
  exact congrArg Subtype.val (E.apply_symm_apply x)

/-- The decoded arrays directly instantiate the canonical packed-key row.
The sparse slot order is the runtime locator scan's order. -/
noncomputable def SelectorLowPackedKeyInput.ofMasks {k : ℕ}
    (scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) : SelectorLowPackedKeyInput k where
  labelsA := scratch
  labelsB := scratch+(k+k)
  window := scratch+2*(k+k)
  sites := scratch+4*(k+k)
  slots := (retainedIndices (selectorLowFlatSlotMask slot)).length
  inside := inside
  insideDecidable := inferInstance
  cap := cap
  labels := labels
  slot := slot
  enumerate := selectorLowFlatSlotEnumeration slot

theorem selectorLowKeyInputsCanonical_meets {lim : Limits} {P : Program}
    {d entry pBits pLists powers k scratch : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+6*(k+k) ≤ lim.space)
    (hSep : Apart powers (k+k) scratch (6*(k+k)))
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let dim := k+k
    let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
    Meets lim P entry d
      [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
        (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
        (walshWordIndex dim (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
        (walshWordIndex dim (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
        powers,dim,scratch] μ (selectorLowKeyInputsFromMasksTime dim)
      (fun _ out => q.Loaded out ∧ SameOutside μ out scratch (6*dim)) := by
  intro dim q
  refine (selectorLowKeyInputsFromMasks_meets (d := d) (μ := μ)
    (fun i => (labels (finSumFinEquiv.symm i)).1) (fun i => (labels (finSumFinEquiv.symm i)).2)
    (fun i => decide (inside (finSumFinEquiv.symm i))) (selectorLowFlatSlotMask slot)
    he hBits hLists hDepth hSpace hSmall hPow hScratch hSep hBound hPowers).mono le_rfl ?_
  intro _ out hOut
  refine ⟨⟨hOut.1,?_⟩,hOut.2.2⟩
  intro j
  change Fin (retainedIndices (selectorLowFlatSlotMask slot)).length at j
  have hRead := hOut.2.1.get (i := j.val) (by
    simp)
  change out (scratch+4*(k+k)+j.val) =
    (((selectorLowSparseSlotSites slot (selectorLowFlatSlotEnumeration slot)) j).val : ℤ)
  rw [selectorLowFlatSlotEnumeration_value]
  simpa [dim,List.getElem_map] using hRead

end APSPResearch

end

/-! ### merged from `SelectorLowPackedMasksToKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Prepare the three label columns and the sparse slot from four packed
location words, then produce one canonical key row. The power table and
radix table occupy adjacent spans and may be shared by every job. -/
def selectorLowPackedMasksToKeysBody (pInput pKeys : ℕ) : Stmt :=
  .set 9 (k 2 *' v 5) ;;
  .call pInput [v 0,v 1,v 2,v 3,v 4,v 9,v 7] 10 ;;
  .call pKeys [v 7,v 7 +' v 9,v 7 +' k 2 *' v 9,v 7 +' k 4 *' v 9,
    v 6,v 5,v 4,v 4 +' v 9 +' k 1,v 8] 0

def selectorLowPackedMasksToKeysTime (k slots : ℕ) : ℕ :=
  selectorLowKeyInputsFromMasksTime (k+k)+selectorLowPackedKeyProducerTime k slots+90

/-- Eight packed runtime fields; the generic key sweep appends the
four-word output pointer as ninth argument. -/
noncomputable def selectorLowPackedMaskKeyArgs {k : ℕ}
    (powers scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) : List ℤ :=
  let dim := k+k
  let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
  [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
   (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
   (walshWordIndex dim (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
   (walshWordIndex dim (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
   powers,k,q.slots,scratch]

@[simp] theorem selectorLowPackedMaskKeyArgs_length {k : ℕ}
    (powers scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) :
    (selectorLowPackedMaskKeyArgs powers scratch inside cap labels slot).length=8 := rfl

theorem selectorLowPackedMasksToKeys_meets {lim : Limits} {P : Program}
    {d entry pInput pKeys pBits pLists pRank pSlot pMasked pEmit powers k scratch dst : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowPackedMasksToKeysBody pInput pKeys))
    (hInput : P[pInput]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hTables : powers+2*(k+k)+1 ≤ lim.space)
    (hScratch : scratch+6*(k+k) ≤ lim.space) (hDst : dst+4 ≤ lim.space)
    (hSep : Apart powers (2*(k+k)+1) scratch (6*(k+k)))
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i ≤ k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRadix : ∀ i < k+k, μ (powers+(k+k)+1+i) = 2) :
    let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
    Meets lim P entry d (selectorLowPackedMaskKeyArgs powers scratch inside cap labels slot ++ [(dst : ℤ)])
      μ (selectorLowPackedMasksToKeysTime k q.slots) (fun _ out => Seg out dst q.keys ∧
        ∀ z, Outside scratch (6*(k+k)) z → Outside dst 4 z → out z = μ z) := by
  intro q
  let dim := k+k
  have hLen : q.slots ≤ dim := by
    change (retainedIndices (selectorLowFlatSlotMask slot)).length ≤ dim
    rw [retainedIndices_length]
    simpa [dim] using Finset.card_le_univ (selectorLowFlatSlotMask slot)
  have hIndex (w : Fin dim → Bool) : (((walshWordIndex dim w).val : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (walshWordIndex dim w).isLt.le).trans hBound
  have hA := hIndex (fun i => (labels (finSumFinEquiv.symm i)).1)
  have hB := hIndex (fun i => (labels (finSumFinEquiv.symm i)).2)
  have hW := hIndex (fun i => decide (inside (finSumFinEquiv.symm i)))
  have hS := hIndex (fun i => decide (i ∈ selectorLowFlatSlotMask slot))
  have hd : (2 : ℤ)*(k : ℤ) = (dim : ℤ) := by dsimp [dim]; omega
  have hPowersSmall : powers+dim ≤ lim.space := by dsimp [dim]; omega
  have hSepSmall : Apart powers dim scratch (6*dim) := by unfold Apart at *; dsimp [dim] at *; omega
  have hRun := selectorLowKeyInputsCanonical_meets (d := d+1) (μ := μ) inside cap labels slot
    hInput hBits hLists hDepth hSpace hSmall hPowersSmall hScratch hSepSmall hBound
    (fun i hi => hPowers i hi.le)
  change Meets lim P entry d
    [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
      (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
      (walshWordIndex dim (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
      (walshWordIndex dim (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
      powers,k,q.slots,scratch,dst] μ _ _
  apply Meets.of_body he
  unfold selectorLowPackedMasksToKeysBody selectorLowPackedMasksToKeysTime
  change Meets lim P pInput (d+1)
    [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
      (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
      (walshWordIndex dim (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
      (walshWordIndex dim (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
      powers,dim,scratch] μ _ _ at hRun
  light_set (dim : ℤ) using hd
  light_call hRun using hd with ret mid hReady
  have hP' (i : ℕ) (hi : i≤dim) : mid (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hReady.2 _ (by unfold Outside Apart at *; dsimp [dim] at *; omega)).trans (hPowers i hi)
  have hR' (i : ℕ) (hi : i<dim) : mid (powers+dim+1+i) = 2 :=
    (hReady.2 _ (by unfold Outside Apart at *; dsimp [dim] at *; omega)).trans (hRadix i hi)
  have hKeysRun := selectorLowPackedKeyProducer_meets (d := d+1) (μ := mid)
    (labelsA := scratch) (labelsB := scratch+dim) (window := scratch+2*dim)
    (sites := scratch+4*dim) (radices := powers+dim+1) (dst := dst)
    inside cap labels slot (selectorLowFlatSlotEnumeration slot)
    hKeys hRank hSlot hMasked hEmit hDepth hSpace (by omega)
    (by dsimp [dim] at *; omega) (by dsimp [dim] at *; omega) (by dsimp [dim] at *; omega)
    (by change scratch+4*dim+q.slots ≤ _; dsimp [dim] at *; omega)
    (by dsimp [dim] at *; omega) (by dsimp [dim] at *; omega) hDst hBound
    hReady.1.1 hReady.1.2 hP' hR'
  change Meets lim P pKeys (d+1) [scratch,((scratch+dim : ℕ) : ℤ),
    ((scratch+2*dim : ℕ) : ℤ),((scratch+4*dim : ℕ) : ℤ),q.slots,k,powers,
    ((powers+dim+1 : ℕ) : ℤ),dst] mid (selectorLowPackedKeyProducerTime k q.slots) _ at hKeysRun
  refine Ends.callTo hKeysRun ?_ (by light_side [hd,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
  intro _ out ⟨hOut,hFrame⟩
  exact ⟨hOut,fun z hs ho => (hFrame z ho).trans (hReady.2 z hs)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedLaneBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Assemble the active vector from the two ordinary label vectors.
Normal coordinates use the complemented second label. Opposite
coordinates use the first label. -/
def selectorLowGroupedActiveMixBody : Stmt :=
  .for 4 (v 3) (
    .store (v 2 +' v 4) (k 1 -' M (v 1 +' v 4)) ;;
    .store (v 2 +' v 3 +' v 4) (M (v 0 +' v 3 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowGroupedActiveMixTime (k : ℕ) : ℕ := 50*k+20

theorem selectorLowGroupedActiveMix_meets {lim : Limits} {P : Program}
    {d entry a b dst k : ℕ} {μ : ℕ → ℤ}
    (labels : Fin k ⊕ Fin k → Bool × Bool)
    (he : P[entry]? = some selectorLowGroupedActiveMixBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hA : a+(k+k) ≤ lim.space) (hB : b+k ≤ lim.space)
    (hDst : dst+(k+k) ≤ lim.space)
    (hASep : Apart a (k+k) dst (k+k)) (hBSep : Apart b k dst (k+k))
    (ha : ∀ i : Fin k, μ (a+k+i.val) = walshLocatorBitWord (labels (.inr i)).1)
    (hb : ∀ i : Fin k, μ (b+i.val) = walshLocatorBitWord (labels (.inl i)).2) :
    Meets lim P entry d [a,b,dst,k] μ (selectorLowGroupedActiveMixTime k)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin (k+k), out (dst+i.val) =
          walshLocatorBitWord (lowWindowMixedActive labels (finSumFinEquiv.symm i))) ∧
        SameOutside μ out dst (k+k)) := by
  let W (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i : Fin k, i.val < j →
      mem (dst+i.val) = walshLocatorBitWord (!(labels (.inl i)).2) ∧
      mem (dst+k+i.val) = walshLocatorBitWord (labels (.inr i)).1) ∧
    SameOutside μ mem dst (k+k)
  apply Meets.of_body he
  unfold selectorLowGroupedActiveMixBody selectorLowGroupedActiveMixTime
  refine Ends.next (50*k+10) (Ends.forScratch [] W k 40
    ⟨by simp,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hInv
    let i : Fin k := ⟨j,hj⟩
    obtain ⟨hWritten,hKeep⟩ := hInv
    let vA := walshLocatorBitWord (labels (.inr i)).1
    let vB := walshLocatorBitWord (labels (.inl i)).2
    let vN := walshLocatorBitWord (!(labels (.inl i)).2)
    have hComplement : 1 - vB = vN := by
      unfold vB vN
      cases (labels (.inl i)).2 <;> decide
    have hVA : 0 ≤ vA ∧ vA ≤ 1 := by unfold vA; cases (labels (.inr i)).1 <;> decide
    have hVB : 0 ≤ vB ∧ vB ≤ 1 := by unfold vB; cases (labels (.inl i)).2 <;> decide
    have hBRead : mem (b+j) = vB :=
      (hKeep _ (by unfold Outside Apart at *; omega)).trans (hb i)
    have hBReadZ : mem ((b : ℤ)+(j : ℤ)).toNat = vB := by
      rwa [show ((b : ℤ)+(j : ℤ)).toNat = b+j by omega]
    let mid := Function.update mem (dst+j) vN
    have hARead : mid (a+k+j) = vA := by
      have hz : Outside dst (k+k) (a+k+j) := by unfold Outside Apart at *; omega
      exact ((hKeep.write (by unfold Outside; omega) vN) _ hz).trans (ha i)
    have hAReadZ : mid ((a : ℤ)+(k : ℤ)+(j : ℤ)).toNat = vA := by
      rwa [show ((a : ℤ)+(k : ℤ)+(j : ℤ)).toNat = a+k+j by omega]
    light_store (dst+j) vN using hBReadZ,hBRead,hComplement,Nat.cast_add
    light_store (dst+k+j) vA using hAReadZ,hARead,mid,Nat.cast_add
    refine ⟨?_,(hKeep.write (by unfold Outside; omega) _).write (by unfold Outside; omega) _⟩
    intro f hf
    dsimp only
    by_cases hEq : f.val = j
    · have hfEq : f = i := Fin.ext hEq
      subst f
      have hne : dst+j ≠ dst+k+j := by omega
      simp [i,vN,vA,Function.update_of_ne hne]
    · obtain ⟨hN,hO⟩ := hWritten f (by omega)
      have hf' := f.isLt
      exact ⟨by rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hN],
        by rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hO]⟩
  · intro loc out h
    refine Ends.setTo 0 ⟨rfl,?_,h.2⟩ (by light_side) (by light_time)
    intro i
    by_cases hi : i.val < k
    · let j : Fin k := ⟨i.val,hi⟩
      have he : finSumFinEquiv.symm i = Sum.inl j := finSumFinEquiv_symm_apply_castAdd (n := k) j
      rw [he]
      exact (h.1 j hi).1
    · let j : Fin k := ⟨i.val-k,by have := i.isLt; omega⟩
      have hx : k+j.val = i.val := by dsimp [j]; omega
      have hh : (Fin.natAdd k j : Fin (k+k)) = i := Fin.ext hx
      rw [← hh,finSumFinEquiv_symm_apply_natAdd]
      simpa [lowWindowMixedActive,Nat.add_assoc,Nat.add_comm k] using (h.1 j j.isLt).2
  · simp only [Expr.cost]
    omega
  · light_time

/-- Decode the first two packed fields of a live request and materialize
the selector's active lane. The two decoded fields reuse one scratch span
between all rows. ABI: [packedA,packedB,powers,k,scratch,destination]. -/
def selectorLowGroupedActiveFromMasksBody (pBits pMix : ℕ) : Stmt :=
  .set 6 (k 2 *' v 3) ;;
  .call pBits [v 0,v 2,v 4,v 6] 7 ;;
  .call pBits [v 1,v 2,v 4 +' v 6,v 6] 7 ;;
  .call pMix [v 4,v 4 +' v 6,v 5,v 3] 0

def selectorLowGroupedActiveFromMasksTime (k : ℕ) : ℕ :=
  2*walshPackedSelectorBitsTime (k+k)+selectorLowGroupedActiveMixTime k+100

theorem selectorLowGroupedActiveFromMasks_meets {lim : Limits} {P : Program}
    {d entry pBits pMix powers k scratch dst : ℕ} {μ : ℕ → ℤ}
    (labels : Fin k ⊕ Fin k → Bool × Bool)
    (he : P[entry]? = some (selectorLowGroupedActiveFromMasksBody pBits pMix))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hMix : P[pMix]? = some selectorLowGroupedActiveMixBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word)
    (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+2*(k+k) ≤ lim.space)
    (hDst : dst+(k+k) ≤ lim.space)
    (hPowSep : Apart powers (k+k) scratch (2*(k+k)))
    (hDstSep : Apart scratch (2*(k+k)) dst (k+k)) :
    let dim := k+k
    Meets lim P entry d
      [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
        (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
        powers,k,scratch,dst] μ (selectorLowGroupedActiveFromMasksTime k)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin dim, out (dst+i.val) =
          walshLocatorBitWord (lowWindowMixedActive labels (finSumFinEquiv.symm i))) ∧
        ∀ z, Outside dst dim z → Outside scratch (2*dim) z → out z = μ z) := by
  intro dim
  have hDim : dim = k+k := rfl
  have hTime : walshPackedSelectorBitsTime dim = walshPackedSelectorBitsTime (k*2) := by
    congr 1
    omega
  have hWord (w : Fin dim → Bool) : ((walshWordIndex dim w).val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (walshWordIndex dim w).isLt.le).trans hBound
  let a := fun i : Fin dim => (labels (finSumFinEquiv.symm i)).1
  let b := fun i : Fin dim => (labels (finSumFinEquiv.symm i)).2
  have hWa := hWord a
  have hWb := hWord b
  have ha := walshPackedSelectorBits_meets (d := d+1) (dst := scratch) a hBits hPowers hPow
    (by omega) (by unfold Apart at *; omega) hSpace (by omega) hBound
  apply Meets.of_body he
  unfold selectorLowGroupedActiveFromMasksBody selectorLowGroupedActiveFromMasksTime
  light_set (dim : ℤ) using dim
  light_call ha using a with retA outA hOutA
  have hPowA : ∀ i < dim, outA (powers+i) = ((2^i : ℕ) : ℤ) :=
    fun i hi => (hOutA.2.2 _ (by unfold Outside Apart at *; omega)).trans (hPowers i hi)
  have hb := walshPackedSelectorBits_meets (d := d+1) (dst := scratch+dim) b hBits hPowA hPow
    (by omega) (by unfold Apart at *; omega) hSpace (by omega) hBound
  light_call hb using b,Nat.cast_add with retB outB hOutB
  have hA (i : Fin k) : outB (scratch+k+i.val) =
      walshLocatorBitWord (labels (.inr i)).1 := by
    rw [hOutB.2.2 _ (by have := i.isLt; unfold Outside; omega)]
    have hx := hOutA.2.1 (Fin.natAdd k i)
    simp only [a,finSumFinEquiv_symm_apply_natAdd] at hx
    simpa [Nat.add_assoc,Nat.add_comm k] using hx
  have hB (i : Fin k) : outB (scratch+dim+i.val) =
      walshLocatorBitWord (labels (.inl i)).2 := by
    simpa [b] using hOutB.2.1 (Fin.castAdd k i)
  have hRun := selectorLowGroupedActiveMix_meets (d := d+1) labels hMix hSpace (by omega)
    (by omega) (by omega) hDst (by unfold Apart at *; omega) (by unfold Apart at *; omega) hA hB
  refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro ret out hOut
  exact ⟨hOut.1,hOut.2.1,fun z hz hs =>
    ((hOut.2.2 z hz).trans (hOutB.2.2 z (by unfold Outside at *; omega))).trans
      (hOutA.2.2 z (by unfold Outside at *; omega))⟩

/-- A rare lane lives on all physical coordinates, with zero bits beyond
the current window. Full-width lanes produce the exact same indicator as
the smaller finite window. -/
theorem selectorLowGroupedFullLane_entry {k rows cols : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin cols ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool) (r : Fin rows) (c : Fin cols) :
    selectorLowGroupedIndicator
      (fun i => if hi : i < k+k then
        lowWindowMixedActive (labels r) (finSumFinEquiv.symm ⟨i,hi⟩) else false)
      (fun i => if hi : i < k+k then decide (⟨i,hi⟩ ∈ selectorLowFlatSlotMask (coordinate c))
        else false) (k+k) =
      selectorLowGroupedDegreeSelector inside cap coordinate labels r c := by
  unfold selectorLowGroupedIndicator selectorLowGroupedDegreeSelector lowWindowSelectorRow
  congr 1
  apply propext
  constructor
  · intro h u hu
    let i := selectorLowSlotFlatten inside u
    have hi := i.isLt
    have hm : i ∈ selectorLowFlatSlotMask (coordinate c) :=
      Finset.mem_map.mpr ⟨u,hu,rfl⟩
    have hp := h i.val hi (by simp [hi,hm])
    simp [i,selectorLowSlotFlatten] at hp
    simp [hp]
  · intro h i hi hr
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp (show (⟨i,hi⟩ : Fin (k+k)) ∈
      selectorLowFlatSlotMask (coordinate c) by simpa [hi] using hr)
    have ha : lowWindowMixedActive (labels r) u.val = true := by
      simpa using h hu
    simp [hi,← he,selectorLowSlotFlatten,ha]

end APSPResearch

end

/-! ### merged from `SelectorLowPackedMasksKeyBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

theorem selectorLowPackedKeyJobArgs_of_loaded {μ : ℕ → ℤ} {context row dst : ℕ}
    {args : List ℤ} (hLen : args.length = 8) (h : Seg μ (context+8*row) args) :
    selectorLowPackedKeyJobArgs μ context row dst = args ++ [(dst : ℤ)] := by
  apply List.ext_getElem
  · simp [selectorLowPackedKeyJobArgs,hLen]
  · intro i hi hi'
    have hi9 : i < 9 := by simpa [selectorLowPackedKeyJobArgs] using hi
    by_cases hEq : i=8
    · subst i
      simp [selectorLowPackedKeyJobArgs,hLen,List.getElem_append_right]
    · have hi8 : i < 8 := by omega
      have hArg : i < args.length := by omega
      simpa [selectorLowPackedKeyJobArgs,hEq,List.getElem_append_left hArg] using h.get hArg

/-- Abstract fields of an incoming locator request. All bit arrays and the
sparse slot list are generated in one shared scratch arena during the sweep. -/
structure SelectorLowPackedMaskRequest (k : ℕ) where
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  labels : Fin k ⊕ Fin k → Bool × Bool
  slot : LowWindowCoordinate {i // inside i} cap

instance selectorLowPackedMaskRequestDecidable {k : ℕ}
    (q : SelectorLowPackedMaskRequest k) : DecidablePred q.inside := q.insideDecidable

namespace SelectorLowPackedMaskRequest

variable {k : ℕ} (q : SelectorLowPackedMaskRequest k)

noncomputable def args (powers scratch : ℕ) : List ℤ :=
  selectorLowPackedMaskKeyArgs powers scratch q.inside q.cap q.labels q.slot

def keys : List ℤ :=
  selectorLowPackedWindowSourceKeys q.inside q.cap (lowWindowMixedGroupKey q.inside q.labels) q.slot

def slots : ℕ := (retainedIndices (selectorLowFlatSlotMask q.slot)).length

end SelectorLowPackedMaskRequest

def selectorLowPackedMasksKeyBatchTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedMaskRequest k) : ℕ :=
  (∑ i : Fin count, (selectorLowPackedMasksToKeysTime k (request i).slots+155))+5

set_option maxHeartbeats 1000000 in
/-- Read four masks per request and materialize the key rows through the
original eight-word key job loader. The input and producer share the
prepared tables, and each request reuses the same six scratch buffers. -/
theorem selectorLowPackedMasksKeyBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pPrepare pInput pKeys pBits pLists pRank pSlot pMasked pEmit
      context base count k powers scratch : ℕ} {μ : ℕ → ℤ}
    (request : Fin count → SelectorLowPackedMaskRequest k) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowPackedKeyJobBody pPrepare))
    (hPrepare : P[pPrepare]? = some (selectorLowPackedMasksToKeysBody pInput pKeys))
    (hInput : P[pInput]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hKeys : P[pKeys]? = some (selectorLowPackedKeyProducerBody pRank pSlot pMasked pEmit))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hSlot : P[pSlot]? = some selectorLowSparseSlotKeyBody)
    (hMasked : P[pMasked]? = some selectorLowMaskedAnchorLaneBody)
    (hEmit : P[pEmit]? = some selectorLowPackedKeyEmitBody)
    (hDepth : d+3 < lim.depth)
    (hContext : context+8*count ≤ lim.space) (hTable : base+4*count ≤ lim.space)
    (hTables : powers+2*(k+k)+1 ≤ lim.space) (hScratch : scratch+6*(k+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart powers (2*(k+k)+1) scratch (6*(k+k)))
    (hSepOut : Apart base (4*count) scratch (6*(k+k)))
    (hKeepOut : ∀ z, keep z → Outside base (4*count) z)
    (hKeepScratch : ∀ z, keep z → Outside scratch (6*(k+k)) z)
    (hKeepRecord : ∀ i : Fin count, ∀ j<8, keep (context+8*i.val+j))
    (hKeepPowers : ∀ j ≤ k+k, keep (powers+j))
    (hKeepRadix : ∀ j < k+k, keep (powers+(k+k)+1+j))
    (hRow : ∀ i : Fin count, Seg μ (context+8*i.val) ((request i).args powers scratch))
    (hPowers : ∀ j ≤ k+k, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hRadix : ∀ j < k+k, μ (powers+(k+k)+1+j) = 2) :
    Meets lim P entry d [context,base,count,4,0] μ (selectorLowPackedMasksKeyBatchTime request)
      (fun _ out => (∀ i : Fin count, Seg out (base+4*i.val) (request i).keys) ∧
        ∀ z, keep z → out z = μ z) := by
  let key (j : ℕ) := if h : j<count then (request ⟨j,h⟩).keys else []
  let fuel (j : ℕ) := if h : j<count then selectorLowPackedMasksToKeysTime k (request ⟨j,h⟩).slots else 0
  refine (selectorLowPackedKeyBatch_meets key keep fuel he hJob (by omega) hContext hTable hSpace (by omega)
    (fun j hj => hKeepRecord ⟨j,hj⟩) (fun j hj => by simp [key,hj,SelectorLowPackedMaskRequest.keys,
      selectorLowPackedWindowSourceKeys]) ?_).mono ?_ ?_
  · intro j hj mid hFrame
    let i : Fin count := ⟨j,hj⟩
    let q := request i
    have hRun := selectorLowPackedMasksToKeys_meets (d := d+2) (μ := mid) (dst := base+4*j)
      q.inside q.cap q.labels q.slot hPrepare hInput hBits hLists hKeys hRank hSlot hMasked hEmit
      hDepth hSpace hSmall hTables hScratch (by omega) hSep hFit
      (fun n hn => (hFrame _ (hKeepPowers n hn)).trans (hPowers n hn))
      (fun n hn => (hFrame _ (hKeepRadix n hn)).trans (hRadix n hn))
    rw [selectorLowPackedKeyJobArgs_of_loaded (selectorLowPackedMaskKeyArgs_length powers scratch
      q.inside q.cap q.labels q.slot) (hRow i)]
    simp only [key,fuel,dif_pos hj]
    refine hRun.mono le_rfl ?_
    intro _ out hOut
    refine ⟨hOut.1,?_⟩
    intro z hz
    rcases hz with hz | hz
    · apply hOut.2 z (hKeepScratch z hz)
      have hh := hKeepOut z hz
      unfold Outside at *
      omega
    · apply hOut.2 z
      · unfold Outside
        unfold Apart at hSepOut
        omega
      · unfold Outside
        omega
  · unfold selectorLowPackedMasksKeyBatchTime
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => fuel j+155)]
    simp [fuel]
  · intro _ out h
    exact ⟨fun i => by simpa [key,i.isLt] using h.1 i.val i.isLt, h.2⟩

theorem selectorLowPackedMasksKeyBatchTime_eq {k count : ℕ}
    (request : Fin count → SelectorLowPackedMaskRequest k) :
    selectorLowPackedMasksKeyBatchTime request =
      count*(1000*k+820)+45*(∑ i : Fin count, (request i).slots)+5 := by
  unfold selectorLowPackedMasksKeyBatchTime selectorLowPackedMasksToKeysTime
    selectorLowKeyInputsFromMasksTime walshPackedSelectorBitsTime walshMaskLocatorListsTime
    selectorLowPackedKeyProducerTime selectorLowSparseSlotKeyTime selectorLowMaskedAnchorLaneTime
  have h (i : Fin count) :
      4*(75*(k+k)+20)+(75*(k+k)+20)+160+
        (3*(40*k+20)+(40*k+20)+(45*(request i).slots+20)+2*(45*k+20)+175)+90+155 =
      (1000*k+820)+45*(request i).slots := by ring
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [Nat.mul_comm, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedLaneSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- The row loader consumes the very same eight-word live-window records
used by the canonical packed-key sweep. Only the two ordinary masks and
the common powers/layout fields are needed. -/
def selectorLowGroupedActiveScheduleJobBody (pActive : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pActive [M (v 3),M (v 3 +' k 1),M (v 3 +' k 4),
    M (v 3 +' k 5),M (v 3 +' k 7),v 2] 0

def selectorLowGroupedActiveScheduleJobTime (k : ℕ) : ℕ :=
  selectorLowGroupedActiveFromMasksTime k+75

/-- The rare lane is the fourth mask of the same packed record.
It does not read or modify the active lane scratch buffer. -/
def selectorLowGroupedRareScheduleJobBody (pBits : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pBits [M (v 3 +' k 3),M (v 3 +' k 4),v 2,k 2 *' M (v 3 +' k 5)] 0

def selectorLowGroupedRareScheduleJobTime (k : ℕ) : ℕ :=
  walshPackedSelectorBitsTime (k+k)+65

theorem selectorLowGroupedActiveScheduleJob_meets {lim : Limits} {P : Program}
    {d entry pActive pBits pMix ctx row dst powers k scratch : ℕ} {μ : ℕ → ℤ}
    (req : SelectorLowPackedMaskRequest k)
    (he : P[entry]? = some (selectorLowGroupedActiveScheduleJobBody pActive))
    (hCode : P[pActive]? = some (selectorLowGroupedActiveFromMasksBody pBits pMix))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody) (hMix : P[pMix]? = some selectorLowGroupedActiveMixBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word)
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+8*row+8 ≤ lim.space) (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+2*(k+k) ≤ lim.space)
    (hDst : dst+(k+k) ≤ lim.space)
    (hPowSep : Apart powers (k+k) scratch (2*(k+k)))
    (hDstSep : Apart scratch (2*(k+k)) dst (k+k))
    (hRead : Seg μ (ctx+8*row) (req.args powers scratch)) :
    Meets lim P entry d [ctx,row,dst] μ (selectorLowGroupedActiveScheduleJobTime k)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin (k+k), out (dst+i.val) =
          walshLocatorBitWord (lowWindowMixedActive req.labels (finSumFinEquiv.symm i))) ∧
        ∀ z, Outside dst (k+k) z → Outside scratch (2*(k+k)) z → out z = μ z) := by
  let addr := ctx+8*row
  have h0 := hRead.get (i := 0) (by change 0 < 8; decide)
  have h1 := hRead.get (i := 1) (by change 1 < 8; decide)
  have h4 := hRead.get (i := 4) (by change 4 < 8; decide)
  have h5 := hRead.get (i := 5) (by change 5 < 8; decide)
  have h7 := hRead.get (i := 7) (by change 7 < 8; decide)
  simp only [SelectorLowPackedMaskRequest.args,selectorLowPackedMaskKeyArgs,List.getElem_cons_zero,
    List.getElem_cons_succ,Nat.add_zero] at h0 h1 h4 h5 h7
  change μ addr = _ at h0
  change μ (addr+1) = _ at h1
  change μ (addr+4) = _ at h4
  change μ (addr+5) = _ at h5
  change μ (addr+7) = _ at h7
  have hAddr (i : ℤ) (hi : 0 ≤ i) : ((addr : ℤ)+i).toNat = addr+i.toNat := by omega
  have hRun := selectorLowGroupedActiveFromMasks_meets (d := d+1) req.labels hCode hBits hMix
    (by omega) hSpace (by omega) hPowers hBound hPow hScratch hDst hPowSep hDstSep
  have hm : ((8*row : ℕ) : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowGroupedActiveScheduleJobBody selectorLowGroupedActiveScheduleJobTime
  light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [h0,h1,h4,h5,h7,hAddr _ (by decide : (0 : ℤ) ≤ 1),
      hAddr _ (by decide : (0 : ℤ) ≤ 4),hAddr _ (by decide : (0 : ℤ) ≤ 5),
      hAddr _ (by decide : (0 : ℤ) ≤ 7)])
    (by omega) (by light_time)

theorem selectorLowGroupedRareScheduleJob_meets {lim : Limits} {P : Program}
    {d entry pBits ctx row dst powers k scratch : ℕ} {μ : ℕ → ℤ}
    (req : SelectorLowPackedMaskRequest k)
    (he : P[entry]? = some (selectorLowGroupedRareScheduleJobBody pBits))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word)
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+8*row+8 ≤ lim.space) (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(k+k) ≤ lim.space) (hDst : dst+(k+k) ≤ lim.space)
    (hDstSep : Apart powers (k+k) dst (k+k))
    (hRead : Seg μ (ctx+8*row) (req.args powers scratch)) :
    Meets lim P entry d [ctx,row,dst] μ (selectorLowGroupedRareScheduleJobTime k)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin (k+k), out (dst+i.val) =
          walshLocatorBitWord (decide (i ∈ selectorLowFlatSlotMask req.slot))) ∧
        SameOutside μ out dst (k+k)) := by
  let addr := ctx+8*row
  have h3 := hRead.get (i := 3) (by change 3 < 8; decide)
  have h4 := hRead.get (i := 4) (by change 4 < 8; decide)
  have h5 := hRead.get (i := 5) (by change 5 < 8; decide)
  simp only [SelectorLowPackedMaskRequest.args,selectorLowPackedMaskKeyArgs,List.getElem_cons_zero,
    List.getElem_cons_succ] at h3 h4 h5
  change μ (addr+3) = _ at h3
  change μ (addr+4) = _ at h4
  change μ (addr+5) = _ at h5
  have hAddr (i : ℤ) (hi : 0 ≤ i) : ((addr : ℤ)+i).toNat = addr+i.toNat := by omega
  have hRun := walshPackedSelectorBits_meets (d := d+1)
    (fun i => decide (i ∈ selectorLowFlatSlotMask req.slot)) hBits hPowers hPow hDst hDstSep hSpace
    (by omega) hBound
  have hm : ((8*row : ℕ) : ℤ) ≤ lim.word := by omega
  have hk : 2*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  have ht : walshPackedSelectorBitsTime (k+k) = walshPackedSelectorBitsTime (k*2) := by congr 1; omega
  apply Meets.of_body he
  unfold selectorLowGroupedRareScheduleJobBody selectorLowGroupedRareScheduleJobTime
  light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [h3,h4,h5,hk,hAddr _ (by decide : (0 : ℤ) ≤ 3),
      hAddr _ (by decide : (0 : ℤ) ≤ 4),hAddr _ (by decide : (0 : ℤ) ≤ 5)])
    hDepth (by light_time)

/-- This selects the particular fixed row kernel at compile time. The
live row descriptor format is identical for either lane family. -/
def selectorLowGroupedLaneScheduleBody (rare : Bool) (pActive pBits : ℕ) : Stmt :=
  if rare then selectorLowGroupedRareScheduleJobBody pBits
  else selectorLowGroupedActiveScheduleJobBody pActive

def selectorLowGroupedLaneScheduleTime (rare : Bool) (k : ℕ) : ℕ :=
  if rare then selectorLowGroupedRareScheduleJobTime k else selectorLowGroupedActiveScheduleJobTime k

def selectorLowGroupedLaneValue {k : ℕ} (rare : Bool) (req : SelectorLowPackedMaskRequest k)
    (i : Fin (k+k)) : ℤ :=
  walshLocatorBitWord (if rare then decide (i ∈ selectorLowFlatSlotMask req.slot)
    else lowWindowMixedActive req.labels (finSumFinEquiv.symm i))

/-- Sweep the live request or live slot schedule, decoding lanes in its
existing order with one shared reusable scratch span. -/
theorem selectorLowGroupedLaneSchedule_meets {lim : Limits} {P : Program}
    {d entry pJob pActive pBits pMix ctx base powers k scratch count : ℕ} {μ : ℕ → ℤ}
    (rare : Bool) (req : Fin count → SelectorLowPackedMaskRequest k)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowGroupedLaneScheduleBody rare pActive pBits))
    (hCode : P[pActive]? = some (selectorLowGroupedActiveFromMasksBody pBits pMix))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody) (hMix : P[pMix]? = some selectorLowGroupedActiveMixBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word)
    (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+8*count ≤ lim.space) (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+2*(k+k) ≤ lim.space)
    (hDst : base+count*(k+k) ≤ lim.space)
    (hPowSep : Apart powers (k+k) scratch (2*(k+k)))
    (hDstSep : Apart scratch (2*(k+k)) base (count*(k+k)))
    (hCtxSep : Apart ctx (8*count) scratch (2*(k+k)))
    (hCtxDst : Apart ctx (8*count) base (count*(k+k)))
    (hPowDst : Apart powers (k+k) base (count*(k+k)))
    (hRead : ∀ j : Fin count, Seg μ (ctx+8*j.val) ((req j).args powers scratch)) :
    Meets lim P entry d [ctx,base,count,k+k,0] μ
      (count*(selectorLowGroupedLaneScheduleTime rare k+55)+5)
      (fun _ out =>
        (∀ (j : Fin count) (i : Fin (k+k)), out (base+j.val*(k+k)+i.val) =
          selectorLowGroupedLaneValue rare (req j) i) ∧
        ∀ z, Outside base (count*(k+k)) z → Outside scratch (2*(k+k)) z → out z = μ z) := by
  let keep := fun z => Outside base (count*(k+k)) z ∧ Outside scratch (2*(k+k)) z
  let value := fun j i => if hj : j < count then if hi : i < (k+k) then
    selectorLowGroupedLaneValue rare (req ⟨j,hj⟩) ⟨i,hi⟩ else 0 else 0
  change Meets lim P entry d [ctx,base,count,((k+k) : ℤ),0] μ _ _
  refine (selectorLowOuterBlocks_meets value keep (fun _ => selectorLowGroupedLaneScheduleTime rare k)
    he (by omega) (by omega) (by omega) (by omega) (by omega) ?_).mono
      (by simp) ?_
  · intro j hj mid hKeep
    let a : Fin count := ⟨j,hj⟩
    have hC : ctx+8*j+8 ≤ lim.space := by omega
    have hStep := Nat.mul_le_mul_right (k+k) (show j+1 ≤ count by omega)
    rw [Nat.add_mul,Nat.one_mul] at hStep
    have hp : ∀ i < (k+k), mid (powers+i) = ((2^i : ℕ) : ℤ) := by
      intro i hi
      exact (hKeep _ (by unfold keep Outside Apart at *; omega)).trans (hPowers i hi)
    have hr : Seg mid (ctx+8*j) ((req a).args powers scratch) := by
      apply (hRead a).congr
      intro i hi
      change i < 8 at hi
      apply hKeep
      unfold keep Outside Apart at *
      dsimp [a]
      omega
    have hOut (out : ℕ → ℤ)
        (hFrame : ∀ z, Outside (base+j*(k+k)) (k+k) z → Outside scratch (2*(k+k)) z → out z = mid z) :
        ∀ z, (keep z ∨ base ≤ z ∧ z < base+j*(k+k)) → out z = mid z := by
      intro z hz
      rcases hz with ⟨hb,hs⟩ | ⟨hl,hh⟩
      · exact hFrame z (by unfold Outside at *; omega) hs
      · exact hFrame z (by unfold Outside; omega) (by unfold Outside Apart at *; omega)
    cases rare
    · have hCodeJob : P[pJob]? = some (selectorLowGroupedActiveScheduleJobBody pActive) := hJob
      refine (selectorLowGroupedActiveScheduleJob_meets (req a) hCodeJob hCode hBits hMix (by omega)
        hSpace hSmall hBound hC hp hPow hScratch (by omega) hPowSep
        (by unfold Apart at *; omega) hr).mono le_rfl ?_
      intro _ out h
      refine ⟨fun i hi => ?_,hOut out h.2.2⟩
      simpa [value,hj,hi,a,selectorLowGroupedLaneValue] using h.2.1 ⟨i,hi⟩
    · have hCodeJob : P[pJob]? = some (selectorLowGroupedRareScheduleJobBody pBits) := hJob
      refine (selectorLowGroupedRareScheduleJob_meets (req a) hCodeJob hBits (by omega)
        hSpace hSmall hBound hC hp hPow (by omega) (by unfold Apart at *; omega) hr).mono le_rfl ?_
      intro _ out h
      refine ⟨fun i hi => ?_,hOut out (fun z hz _ => h.2.2 z hz)⟩
      simpa [value,hj,hi,a,selectorLowGroupedLaneValue] using h.2.1 ⟨i,hi⟩
  · intro _ out h
    refine ⟨?_,fun z hz hs => h.2 z ⟨hz,hs⟩⟩
    intro j i
    have hj := j.isLt
    have hi := i.isLt
    simpa [value,hj,hi] using h.1 j.val hj i.val hi

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedLaneTile` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Build both lane tables from the live tile records, then materialize the
row-major selector. All three calls have fixed entrypoints. -/
def selectorLowGroupedLaneTileBody (pActive pRare pTile : ℕ) : Stmt :=
  .set 9 (k 2 *' v 8) ;;
  .call pActive [v 0,v 1,v 2,v 9,k 0] 10 ;;
  .call pRare [v 3,v 4,v 5,v 9,k 0] 10 ;;
  .call pTile [v 6,v 7,v 2,v 5,k 0] 0

def selectorLowGroupedLaneTileTime (rows cols k : ℕ) : ℕ :=
  rows*(selectorLowGroupedLaneScheduleTime false k+55)+5+
  (cols*(selectorLowGroupedLaneScheduleTime true k+55)+5)+
  (rows*(selectorLowGroupedSelectorTileRowTime (k+k) cols+55)+5)+90

/-- Compose the two verified lane sweeps with the concrete selector tile
without reloading either input lane from the caller. -/
theorem selectorLowGroupedLaneTile_calls_meets {lim : Limits} {P : Program}
    {d entry pActive pRare pTile ac rc activeBase rareBase ctx dst rows cols k : ℕ}
    {μ : ℕ → ℤ}
    (active : Fin rows → SelectorLowPackedMaskRequest k) (rare : Fin cols → SelectorLowPackedMaskRequest k)
    (keep : ℕ → Prop) (result : ℕ → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowGroupedLaneTileBody pActive pRare pTile))
    (hDepth : d < lim.depth) (_hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hAddr : ac ≤ lim.space ∧ rc ≤ lim.space ∧ activeBase ≤ lim.space ∧ rareBase ≤ lim.space ∧
      ctx ≤ lim.space ∧ dst ≤ lim.space)
    (hWords : (rows : ℤ) ≤ lim.word ∧ (cols : ℤ) ≤ lim.word ∧ ((k+k : ℕ) : ℤ) ≤ lim.word)
    (hActive : Meets lim P pActive (d+1) [ac,activeBase,rows,k+k,0] μ
      (rows*(selectorLowGroupedLaneScheduleTime false k+55)+5)
      (fun _ out =>
        (∀ (j : Fin rows) (i : Fin (k+k)), out (activeBase+j.val*(k+k)+i.val) =
          selectorLowGroupedLaneValue false (active j) i) ∧
        ∀ z, keep z → out z = μ z))
    (hRare : ∀ mid, (∀ z, keep z → mid z = μ z) →
      Meets lim P pRare (d+1) [rc,rareBase,cols,k+k,0] mid
        (cols*(selectorLowGroupedLaneScheduleTime true k+55)+5)
        (fun _ out =>
          (∀ (j : Fin cols) (i : Fin (k+k)), out (rareBase+j.val*(k+k)+i.val) =
            selectorLowGroupedLaneValue true (rare j) i) ∧
          (∀ z, keep z → out z = mid z) ∧
          ∀ (j : Fin rows) (i : Fin (k+k)), out (activeBase+j.val*(k+k)+i.val) =
            mid (activeBase+j.val*(k+k)+i.val)))
    (hTile : ∀ mid, (∀ z, keep z → mid z = μ z) →
      (∀ (j : Fin rows) (i : Fin (k+k)), mid (activeBase+j.val*(k+k)+i.val) =
        selectorLowGroupedLaneValue false (active j) i) →
      (∀ (j : Fin cols) (i : Fin (k+k)), mid (rareBase+j.val*(k+k)+i.val) =
        selectorLowGroupedLaneValue true (rare j) i) →
      Meets lim P pTile (d+1) [ctx,dst,rows,cols,0] mid
        (rows*(selectorLowGroupedSelectorTileRowTime (k+k) cols+55)+5)
        (fun _ out => (∀ r < rows, ∀ c < cols, out (dst+r*cols+c) = result r c) ∧
          ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d [ac,activeBase,rows,rc,rareBase,cols,ctx,dst,k] μ
      (selectorLowGroupedLaneTileTime rows cols k)
      (fun _ out => (∀ r < rows, ∀ c < cols, out (dst+r*cols+c) = result r c) ∧
        ∀ z, keep z → out z = μ z) := by
  obtain ⟨ha,hr,hAct,hRareBase,hCtx,hDst⟩ := hAddr
  obtain ⟨hRows,hCols,hDim⟩ := hWords
  apply Meets.of_body he
  unfold selectorLowGroupedLaneTileBody selectorLowGroupedLaneTileTime
  light_set ((k+k : ℕ) : ℤ)
  light_call hActive with activa mid hA
  light_call (hRare mid hA.2) with rarea ready hR
  have hKeep : ∀ z, keep z → ready z = μ z :=
    fun z hz => (hR.2.1 z hz).trans (hA.2 z hz)
  have hL : ∀ (j : Fin rows) (i : Fin (k+k)), ready (activeBase+j.val*(k+k)+i.val) =
      selectorLowGroupedLaneValue false (active j) i :=
    fun j i => (hR.2.2 j i).trans (hA.1 j i)
  exact Ends.callTo (hTile ready hKeep hL hR.1)
    (fun _ out h => ⟨h.1,fun z hz => (h.2 z hz).trans (hKeep z hz)⟩)
    (by light_side) hDepth (by light_time)

/-- Match the lane values of live rows and live rare slots with the exact
entries of the selector used in the grouped polynomial product. -/
theorem selectorLowGroupedLaneTile_entry {k rows cols : ℕ}
    (active : Fin rows → SelectorLowPackedMaskRequest k) (rare : Fin cols → SelectorLowPackedMaskRequest k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin cols ≃ LowWindowCoordinate {u // inside u} cap)
    (r : Fin rows) (c : Fin cols)
    (hRare : selectorLowFlatSlotMask (rare c).slot = selectorLowFlatSlotMask (coordinate c)) :
    selectorLowGroupedIndicator
      (fun i => if hi : i < k+k then
        lowWindowMixedActive (active r).labels (finSumFinEquiv.symm ⟨i,hi⟩) else false)
      (fun i => if hi : i < k+k then decide (⟨i,hi⟩ ∈ selectorLowFlatSlotMask (rare c).slot)
        else false) (k+k) =
      selectorLowGroupedDegreeSelector inside cap coordinate (fun j => (active j).labels) r c := by
  simp_rw [hRare]
  exact selectorLowGroupedFullLane_entry inside cap coordinate (fun j => (active j).labels) r c

set_option maxHeartbeats 2000000 in
/-- Fixed machine path from the two authenticated packed schedules to
the row-major grouped selector matrix. The wave of lane decodes reuses
one scratch span, and the tile sweep uses its three-word row context. -/
theorem selectorLowGroupedLaneTile_meets {lim : Limits} {P : Program}
    {d entry pActive pRare pTile pActJob pRareJob pAct pBits pMix pTileRow pRow pCell pTest
      ac rc activeBase rareBase ctx dst rows cols k powers laneScratch tileScratch : ℕ}
    {μ : ℕ → ℤ}
    (active : Fin rows → SelectorLowPackedMaskRequest k) (rare : Fin cols → SelectorLowPackedMaskRequest k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin cols ≃ LowWindowCoordinate {u // inside u} cap)
    (hSlots : ∀ j, selectorLowFlatSlotMask (rare j).slot = selectorLowFlatSlotMask (coordinate j))
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedLaneTileBody pActive pRare pTile))
    (hActive : P[pActive]? = some (selectorLowOuterBlocksBody pActJob))
    (hRare : P[pRare]? = some (selectorLowOuterBlocksBody pRareJob))
    (hActJob : P[pActJob]? = some (selectorLowGroupedLaneScheduleBody false pAct pBits))
    (hRareJob : P[pRareJob]? = some (selectorLowGroupedLaneScheduleBody true pAct pBits))
    (hAct : P[pAct]? = some (selectorLowGroupedActiveFromMasksBody pBits pMix))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody) (hMix : P[pMix]? = some selectorLowGroupedActiveMixBody)
    (hTile : P[pTile]? = some (selectorLowOuterBlocksBody pTileRow))
    (hTileRow : P[pTileRow]? = some (selectorLowGroupedSelectorTileRowBody pRow))
    (hRow : P[pRow]? = some (walshDenseSweepBody pCell))
    (hCell : P[pCell]? = some (selectorLowGroupedSelectorCellBody pTest))
    (hTest : P[pTest]? = some selectorLowGroupedPredicateBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hAC : ac+8*rows ≤ lim.space) (hRC : rc+8*cols ≤ lim.space)
    (hPow : powers+(k+k) ≤ lim.space) (hCtx : ctx+5 ≤ lim.space)
    (hLane : laneScratch+2*(k+k) ≤ lim.space) (hTileScratch : tileScratch+3 ≤ lim.space)
    (hActiveFit : activeBase+rows*(k+k) ≤ lim.space) (hRareFit : rareBase+cols*(k+k) ≤ lim.space)
    (hDst : dst+rows*cols ≤ lim.space)
    (hPowers : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hActiveRead : ∀ j : Fin rows, Seg μ (ac+8*j.val) ((active j).args powers laneScratch))
    (hRareRead : ∀ j : Fin cols, Seg μ (rc+8*j.val) ((rare j).args powers laneScratch))
    (hTileRead : μ ctx = (activeBase : ℤ) ∧ μ (ctx+1) = (rareBase : ℤ) ∧
      μ (ctx+2) = ((k+k : ℕ) : ℤ) ∧ μ (ctx+3) = (cols : ℤ) ∧ μ (ctx+4) = (tileScratch : ℤ))
    (hKeepRareRecords : ∀ i < 8*cols, keep (rc+i))
    (hKeepPowers : ∀ i < k+k, keep (powers+i))
    (hKeepTile : ∀ i < 5, keep (ctx+i))
    (hKeep : ∀ z, keep z → z < lim.space ∧ Outside dst (rows*cols) z ∧
      Outside tileScratch 3 z ∧ Outside laneScratch (2*(k+k)) z ∧
      Outside activeBase (rows*(k+k)) z ∧ Outside rareBase (cols*(k+k)) z)
    (hPowSep : Apart powers (k+k) laneScratch (2*(k+k)))
    (hALane : Apart laneScratch (2*(k+k)) activeBase (rows*(k+k)))
    (hRLane : Apart laneScratch (2*(k+k)) rareBase (cols*(k+k)))
    (hACLane : Apart ac (8*rows) laneScratch (2*(k+k)))
    (hRCLane : Apart rc (8*cols) laneScratch (2*(k+k)))
    (hACDst : Apart ac (8*rows) activeBase (rows*(k+k)))
    (hRCDst : Apart rc (8*cols) rareBase (cols*(k+k)))
    (hPowA : Apart powers (k+k) activeBase (rows*(k+k)))
    (hPowR : Apart powers (k+k) rareBase (cols*(k+k)))
    (hAR : Apart activeBase (rows*(k+k)) rareBase (cols*(k+k)))
    (hCtxSep : Apart ctx 5 tileScratch 3) (hCtxTile : Apart ctx 5 dst (rows*cols))
    (hActSep : Apart activeBase (rows*(k+k)) tileScratch 3)
    (hRareSep : Apart rareBase (cols*(k+k)) tileScratch 3)
    (hScratchDst : Apart tileScratch 3 dst (rows*cols))
    (hActDst : Apart activeBase (rows*(k+k)) dst (rows*cols))
    (hRareDst : Apart rareBase (cols*(k+k)) dst (rows*cols)) :
    Meets lim P entry d [ac,activeBase,rows,rc,rareBase,cols,ctx,dst,k] μ
      (selectorLowGroupedLaneTileTime rows cols k)
      (fun _ out => (∀ (r : Fin rows) (c : Fin cols), out (dst+r.val*cols+c.val) =
        selectorLowGroupedDegreeSelector inside cap coordinate (fun j => (active j).labels) r c) ∧
        ∀ z, keep z → out z = μ z) := by
  let a (j i : ℕ) : Bool := if hj : j < rows then if hi : i < k+k then
    lowWindowMixedActive (active ⟨j,hj⟩).labels (finSumFinEquiv.symm ⟨i,hi⟩) else false else false
  let b (j i : ℕ) : Bool := if hj : j < cols then if hi : i < k+k then
    decide (⟨i,hi⟩ ∈ selectorLowFlatSlotMask (rare ⟨j,hj⟩).slot) else false else false
  let v := fun j i => selectorLowGroupedIndicator (a j) (b i) (k+k)
  let T := selectorLowGroupedLaneTile_calls_meets (μ := μ) (d := d) (ac := ac) (rc := rc) (activeBase := activeBase)
    (rareBase := rareBase) (ctx := ctx) (dst := dst) active rare keep v he
    (by omega) hSpace (by omega) (by omega) (by omega)
  refine (T ?_ ?_ ?_).mono le_rfl ?_
  · refine (selectorLowGroupedLaneSchedule_meets false active hActive hActJob hAct hBits hMix
      (by omega) hSpace hSmall hBound hAC hPowers hPow hLane hActiveFit hPowSep hALane hACLane
      hACDst hPowA hActiveRead).mono le_rfl ?_
    intro _ out h
    exact ⟨h.1,fun z hz => h.2 z (hKeep z hz).2.2.2.2.1 (hKeep z hz).2.2.2.1⟩
  · intro mid hMid
    have hp : ∀ i < k+k, mid (powers+i) = ((2^i : ℕ) : ℤ) :=
      fun i hi => (hMid _ (hKeepPowers i hi)).trans (hPowers i hi)
    have hr (j : Fin cols) : Seg mid (rc+8*j.val) ((rare j).args powers laneScratch) := by
      apply (hRareRead j).congr
      intro i hi
      change i < 8 at hi
      have := j.isLt
      exact hMid _ (by rw [Nat.add_assoc]; apply hKeepRareRecords; omega)
    refine (selectorLowGroupedLaneSchedule_meets true rare hRare hRareJob hAct hBits hMix
      (by omega) hSpace hSmall hBound hRC hp hPow hLane hRareFit hPowSep hRLane hRCLane
      hRCDst hPowR hr).mono le_rfl ?_
    intro _ out h
    refine ⟨h.1,fun z hz => h.2 z (hKeep z hz).2.2.2.2.2 (hKeep z hz).2.2.2.1,?_⟩
    intro j i
    have hh := Nat.mul_le_mul_right (k+k) j.isLt
    rw [Nat.succ_mul] at hh
    have := i.isLt
    apply h.2 <;> unfold Apart Outside at * <;> omega
  · intro mid hMid hA hB
    have ht (i : ℕ) (hi : i < 5) : mid (ctx+i) = μ (ctx+i) := hMid _ (hKeepTile i hi)
    have h0 : mid ctx = (activeBase : ℤ) := by simpa using (ht 0 (by decide)).trans hTileRead.1
    refine (selectorLowGroupedSelectorTile_meets a b hTile hTileRow hRow hCell hTest
      (by omega) hSpace (by omega) (by omega) (by omega) hCtx hTileScratch hDst hActiveFit hRareFit
      hCtxSep hCtxTile hActSep hRareSep hScratchDst hActDst hRareDst h0
      ((ht 1 (by decide)).trans hTileRead.2.1) ((ht 2 (by decide)).trans hTileRead.2.2.1)
      ((ht 3 (by decide)).trans hTileRead.2.2.2.1) ((ht 4 (by decide)).trans hTileRead.2.2.2.2)
      ?_ ?_).mono le_rfl ?_
    · intro j hj i hi
      simpa [selectorLowGroupedLaneValue,walshLocatorBitWord,a,hj,hi] using hA ⟨j,hj⟩ ⟨i,hi⟩
    · intro j hj i hi
      simpa [selectorLowGroupedLaneValue,walshLocatorBitWord,b,hj,hi] using hB ⟨j,hj⟩ ⟨i,hi⟩
    · intro _ out h
      exact ⟨h.1,fun z hz => h.2 z (hKeep z hz).1 (hKeep z hz).2.1 (hKeep z hz).2.2.1⟩
  · intro _ out h
    refine ⟨?_,h.2⟩
    intro r c
    rw [h.1 r.val r.isLt c.val c.isLt]
    have hr := r.isLt
    have hc := c.isLt
    simpa [v,a,b,hr,hc] using selectorLowGroupedLaneTile_entry active rare inside cap coordinate r c (hSlots c)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedSelectorPadPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Pad a compact selector panel with zeros and write its paired-radix
operand layout. The native program is identical for either operand. -/
theorem selectorLowGroupedSelectorPadPack_meets {lim : Limits} {P : Program}
    {d entry pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst rows cols : ℕ} {μ : ℕ → ℤ}
    (value : Fin rows → Fin cols → ℤ)
    (he : P[entry]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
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
    (hInner : rows ≤ a^n) (hCols : cols ≤ b^n)
    (hTable : table+(a*b)^n ≤ lim.space) (hCompact : compact+rows*cols ≤ lim.space)
    (hSrc : padded+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hCompactSep : Apart compact (rows*cols) padded ((a*b)^n))
    (hSrcMap : Apart padded ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) padded ((a*b)^n))
    (hLoaded : ∀ (i : Fin rows) (j : Fin cols), μ (compact+(i.val*cols+j.val)) =
      value i j)
    (hWord : ∀ j < rows*cols, |μ (compact+j)| ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+4 < lim.depth) :
    Meets lim P entry d [n,a,b,a^n,b^n,compact,rows,cols,padded,table,(a*b)^n,dst] μ
      (selectorLowGroupedStoredPadTime (a^n) (b^n)+
        selectorTensorMapGenerateTime a b n+45*((a*b)^n)+145) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := rows)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
          | some r, some c => value r c
          | _, _ => 0) ∧
        ∀ z, Outside padded ((a*b)^n) z → Outside table ((a*b)^n) z →
          Outside dst ((a*b)^n) z → out z = μ z) := by
  have hPower : (a*b)^n = a^n*b^n := mul_pow a b n
  have hPadFit : padded+a^n*b^n ≤ lim.space := hPower ▸ hSrc
  have hPadSep : Apart compact (rows*cols) padded (a^n*b^n) := hPower ▸ hCompactSep
  have hRowsAlloc : a^n ≤ (a*b)^n := by rw [hPower]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hColumns : b^n ≤ (a*b)^n := by rw [hPower]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hWordsA : ((a^n : ℕ) : ℤ) ≤ lim.word := by omega
  have hWordsB : ((b^n : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowGroupedStoredPad_meets (d := d+1) (μ := μ)
    hPad hPadRow hCopy hFill (by omega) hSpace hCompact hPadFit hCols hInner hWordsA hWordsB hPadSep
  apply Meets.of_body he
  unfold selectorLowGroupedStoredPadPackBody
  light_call hRun with ret mem hPost
  obtain ⟨hPadLoad,hFrame⟩ := hPost
  have hPadLoad' (i : Fin (a^n)) (j : Fin (b^n)) :
      mem (padded+(i.val*b^n+j.val)) =
        match selectorLowPrefixLive (live := rows) i, selectorLowPrefixLive (live := cols) j with
        | some r, some c => value r c
        | _, _ => 0 := by
    rw [← Nat.add_assoc,hPadLoad i.val i.isLt j.val j.isLt]
    by_cases hi : i.val < rows <;> by_cases hj : j.val < cols
    · have h := hLoaded ⟨i.val,hi⟩ ⟨j.val,hj⟩
      unfold selectorLowPrefixLive
      rw [dif_pos hi,dif_pos hj,if_pos ⟨hi,hj⟩]
      simpa only [Nat.add_assoc] using h
    · simp [selectorLowPrefixLive,hi,hj]
    · simp [selectorLowPrefixLive,hi,hj]
    · simp [selectorLowPrefixLive,hi,hj]
  have hWord' (j : ℕ) (hj : j < (a*b)^n) : |mem (padded+j)| ≤ lim.word := by
    let p := (finProdFinEquiv : Fin (a^n) × Fin (b^n) ≃ Fin (a^n*b^n)).symm ⟨j,hPower ▸ hj⟩
    have hRank : p.1.val*b^n+p.2.val = j := by
      have heq := congrArg Fin.val ((finProdFinEquiv : Fin (a^n) × Fin (b^n) ≃
        Fin (a^n*b^n)).apply_symm_apply ⟨j,hPower ▸ hj⟩)
      change p.2.val+b^n*p.1.val = j at heq
      simpa only [Nat.mul_comm (b^n) p.1.val,Nat.add_comm p.2.val] using heq
    rw [← hRank,← Nat.add_assoc,hPadLoad p.1.val p.1.isLt p.2.val p.2.isLt]
    by_cases h : p.1.val < rows ∧ p.2.val < cols
    · rw [if_pos h,Nat.add_assoc]
      have hProd := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt h.1)
      rw [Nat.succ_mul] at hProd
      exact hWord _ (by omega)
    · simp only [if_neg h,abs_zero]
      omega
  have hPackRun := selectorGenerateAndPackTensorOperand_meets (d := d+1) (μ := mem)
    hPack hGenerate hStage hRow hMapCopy hPackTile ha hb hN hA hB hMul hTable hSrc hDst
    hSrcMap hDstMap hDstSrc hWord' hSpace (by omega)
  refine Ends.callTo hPackRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hKeep⟩
  refine ⟨?_,fun z hz hs ht => (hKeep z hs ht).trans (hFrame z (by simpa only [hPower] using hz))⟩
  intro word
  dsimp only
  rw [hPacked word,selectorTensorRowMajor,hPadLoad']

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedSelectorBuildPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build the live selector panel, then place its zero-padded tensor
representation in the left-input span. -/
def selectorLowGroupedSelectorBuildPackBody (pBuild pPadPack : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 18 ;;
  .call pPadPack [v 9,v 10,v 11,v 12,v 13,v 7,v 2,v 5,v 14,v 15,v 16,v 17] 0

theorem selectorLowGroupedSelectorBuildPack_meets {lim : Limits} {P : Program}
    {d entry pBuild pPadPack pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      ac activeBase rc rareBase ctx compact k a b n padded table dst rows cols : ℕ} {μ : ℕ → ℤ}
    (value : Fin rows → Fin cols → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedSelectorBuildPackBody pBuild pPadPack))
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
    (hRows : rows ≤ a^n) (hCols : cols ≤ b^n)
    (hTable : table+(a*b)^n ≤ lim.space) (hCompact : compact+rows*cols ≤ lim.space)
    (hSrc : padded+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hCompactSep : Apart compact (rows*cols) padded ((a*b)^n))
    (hSrcMap : Apart padded ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) padded ((a*b)^n))
    (hValueFit : ∀ i j, |value i j| ≤ lim.word)
    (hKeep : ∀ z, keep z → Outside padded ((a*b)^n) z ∧
      Outside table ((a*b)^n) z ∧ Outside dst ((a*b)^n) z)
    (hBuild : Meets lim P pBuild (d+1) [ac,activeBase,rows,rc,rareBase,cols,ctx,compact,k] μ
      (selectorLowGroupedLaneTileTime rows cols k)
      (fun _ out => (∀ (i : Fin rows) (j : Fin cols), out (compact+i.val*cols+j.val) = value i j) ∧
        ∀ z, keep z → out z = μ z))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+5 < lim.depth) :
    Meets lim P entry d
      [ac,activeBase,rows,rc,rareBase,cols,ctx,compact,k,n,a,b,a^n,b^n,padded,table,(a*b)^n,dst] μ
      (selectorLowGroupedLaneTileTime rows cols k+selectorLowGroupedStoredPadTime (a^n) (b^n)+
        selectorTensorMapGenerateTime a b n+45*((a*b)^n)+235) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := rows)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
          | some r, some c => value r c
          | _, _ => 0) ∧
        ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowGroupedSelectorBuildPackBody
  light_call hBuild with ret mem hPost
  obtain ⟨hLive,hMem⟩ := hPost
  have hWord (j : ℕ) (hj : j < rows*cols) : |mem (compact+j)| ≤ lim.word := by
    let p := (finProdFinEquiv : Fin rows × Fin cols ≃ Fin (rows*cols)).symm ⟨j,hj⟩
    have hRank : p.1.val*cols+p.2.val = j := by
      have heq := congrArg Fin.val ((finProdFinEquiv : Fin rows × Fin cols ≃
        Fin (rows*cols)).apply_symm_apply ⟨j,hj⟩)
      change p.2.val+cols*p.1.val = j at heq
      simpa only [Nat.mul_comm cols p.1.val,Nat.add_comm p.2.val] using heq
    rw [← hRank,← Nat.add_assoc,hLive p.1 p.2]
    exact hValueFit p.1 p.2
  have hPackRun := selectorLowGroupedSelectorPadPack_meets (d := d+1) (μ := mem)
    value hPadPack hPad hPadRow hCopy hFill hPack hGenerate hStage hRow hMapCopy hPackTile
    ha hb hN hA hB hMul hRows hCols hTable hCompact hSrc hDst hCompactSep hSrcMap hDstMap hDstSrc
    (fun i j => by rw [← Nat.add_assoc]; exact hLive i j) hWord hSpace (by omega)
  refine Ends.callTo hPackRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hPackFrame⟩
  refine ⟨hPacked,fun z hz => ?_⟩
  obtain ⟨hp,ht,hd⟩ := hKeep z hz
  exact (hPackFrame z hp ht hd).trans (hMem z hz)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileProduct` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial
open scoped BigOperators

/-- The paired-radix tile operand represents the compact panel padded
with zeros over both physical axes. -/
def selectorLowGroupedPaddedMatrix {rows cols a b depth : ℕ}
    (M : Matrix (Fin rows) (Fin cols) ℤ) :
    Matrix (Fin depth → Fin a) (Fin depth → Fin b) ℤ :=
  fun x y => match selectorLowPrefixLive (live := rows) (finFunctionFinEquiv x),
      selectorLowPrefixLive (live := cols) (finFunctionFinEquiv y) with
    | some r, some c => M r c
    | _, _ => 0

theorem selectorLowGroupedPaddedMatrix_mul {rows inner cols a b c depth : ℕ}
    (A : Matrix (Fin rows) (Fin inner) ℤ) (B : Matrix (Fin inner) (Fin cols) ℤ)
    (hinner : inner ≤ b^depth) (hr : rows ≤ a^depth) (hc : cols ≤ c^depth)
    (r : Fin rows) (j : Fin cols) :
    (selectorLowGroupedPaddedMatrix (a := a) (b := b) (depth := depth) A *
      selectorLowGroupedPaddedMatrix (a := b) (b := c) (depth := depth) B)
      (finFunctionFinEquiv.symm (Fin.castLE hr r))
      (finFunctionFinEquiv.symm (Fin.castLE hc j)) = (A*B) r j := by
  unfold selectorLowGroupedPaddedMatrix
  simp only [Matrix.mul_apply,selectorLowPrefixLive]
  let f (z : Fin (b^depth)) :=
    (if hz : z.val < inner then A r ⟨z.val,hz⟩ else 0) *
      (if hz : z.val < inner then B ⟨z.val,hz⟩ j else 0)
  calc
    _ = ∑ z : Fin depth → Fin b, f (finFunctionFinEquiv z) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : (finFunctionFinEquiv z).val < inner
      · simp only [f,dif_pos h,Equiv.apply_symm_apply,Fin.val_castLE,Fin.isLt,dite_true,Fin.eta]
      · simp only [f,dif_neg h,Equiv.apply_symm_apply,Fin.val_castLE,Fin.isLt,dite_true]
    _ = ∑ z, f z := Equiv.sum_comp finFunctionFinEquiv f
    _ = _ := by
      have h := alignedPadInner_mul hinner A B r j
      let A' : Matrix (Fin rows) (Fin (b^depth)) ℤ :=
        fun x z => if hz : z.val < inner then A x ⟨z.val,hz⟩ else 0
      let B' : Matrix (Fin (b^depth)) (Fin cols) ℤ :=
        fun z y => if hz : z.val < inner then B ⟨z.val,hz⟩ y else 0
      change (A'*B') r j = (A*B) r j at h
      rw [Matrix.mul_apply] at h
      exact h

/-- When the raw scheduled tile uses the computed compact panels, each
live selected product is the requested folded coefficient. -/
theorem selectorLowGroupedPaddedTile_coeff {w N O : ℕ} {rows inner cols : ℕ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin N ⊕ Fin O → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin N ⊕ Fin O → Bool × Bool)
    (raw : Fin cols → ((u : Fin N ⊕ Fin O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin cols → ℕ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (r : Fin rows) (j : Fin cols)
    (hGroup : lowWindowMixedGroupKey inside (labels r) = group)
    (t : ℕ) (ht : t < J.b.count)
    (hr : J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows r))
    (hc : J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols j)) :
    J.b.value t = (lowWindowRestrictedMixedRead inside cap (labels r) (raw j)).coeff (degree j) := by
  rw [J.value t ht,hA,hB,hr,hc,selectorLowGroupedPaddedMatrix_mul _ _ hInner]
  exact selectorLowGroupedDegreeProduct_eq inside cap coordinate group labels raw degree r j hGroup

end APSPResearch

end

/-! ### merged from `SelectorLowRegionalTileAuth` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate
open scoped Matrix

/-- Regional cropping is applied to the signed-run payload after the two
translated tables and their shared left gate have been chosen. -/
def selectorLowCroppedRegionalFullFoldFactors
    {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) : LowRunFactors ℤ M k :=
  let l := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
    (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)
  let r := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
  let cropL := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false good Γ Ξ l run w.1 w.2)
  let cropR := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true good Γ Ξ r run w.1 w.2)
  lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
    QL QR normalL normalR signsL signsR

open Classical in
/-- The live product of a padded tensor tile is the requested regional
channel coefficient when its stored column uses the cropped translated root. -/
theorem selectorLowGroupedCroppedTile_coeff
    {w M k rows inner cols : ℕ} {Region : Type*}
    (J : SelectorTileScheduledJob w)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [decL : DecidablePred insideL] [decR : DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (side : Bool) (channel : Finset (LowRunSite M))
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
    (r : Fin rows) (j : Fin cols)
    (hGroup : lowWindowMixedGroupKey inside (labels r) = group)
    (t : ℕ) (ht : t < J.b.count)
    (hr : J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows r))
    (hc : J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols j))
    (hInside : inside = if side then insideR else insideL)
    (hCap : cap = if side then capR rR+capL rL else capL rL+capR rR)
    (hLabel : labels r = if side
      then Sum.elim (fun j => (normalR j,signsR j)) (fun j => (normalL j,signsL j))
      else Sum.elim (fun j => (normalL j,signsL j)) (fun j => (normalR j,signsR j)))
    (hRaw : raw j = if side
      then lowRunChannelRoot true (fun a => walshRegionalCrop regions sites capR capL right
        (a.1 ∘ (binaryLocatorIndex M k QR).symm,a.2 ∘ (binaryLocatorIndex M k QL).symm)) channel
      else lowRunChannelRoot false (fun a => walshRegionalCrop regions sites capL capR left
        (a.1 ∘ (binaryLocatorIndex M k QL).symm,a.2 ∘ (binaryLocatorIndex M k QR).symm)) channel) :
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    J.b.value t = (lowRunChannelPolynomial side (if side then factors.right else factors.left)
      channel).coeff (degree j) := by
  rw [selectorLowGroupedPaddedTile_coeff J inside cap group coordinate labels raw degree
    hRows hInner hCols hA hB r j hGroup t ht hr hc]
  have hRegional := selectorLowRegionalWindow_operand left right QL QR normalL normalR signsL signsR
    regions sites capL capR rL rR hrL hrR insideL insideR hLN hLO hRN hRO channel
  dsimp only at hRegional ⊢
  cases side
  · simp only [Bool.false_eq_true,ite_false] at hInside hCap hLabel hRaw ⊢
    subst inside cap
    have hDec : dec = decL := Subsingleton.elim ..
    subst dec
    rw [hLabel,hRaw,hRegional.1]
  · simp only [ite_true] at hInside hCap hLabel hRaw ⊢
    subst inside cap
    have hDec : dec = decR := Subsingleton.elim ..
    subst dec
    rw [hLabel,hRaw,hRegional.2]

/-- Actual regional factors using the sorted cache of first-accept routes.
The input band tables are in native, pre-Walsh coordinates. -/
noncomputable def selectorLowCachedRegionalFoldFactors
    {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) : LowRunFactors R M k :=
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let left' := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let right' := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  let leftRaw := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false (if phaseMasks then {QL} else good) Γ Ξ left' run w.1 w.2)
  let rightRaw := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true (if phaseMasks then {QR} else good) Γ Ξ right' run w.1 w.2)
  lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
    QL QR normalL normalR signsL signsR

/-- Build low/high factors from shared source-gated operands. The
locator selects the contraction, while each operand reads the full catalog. -/
noncomputable def selectorLowSourceGatedRegionalFoldFactors
    {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) : LowRunFactors R M k :=
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
    shiftsL shiftsR regions sites capL capR i j run
  lowRunRawFactors (fun a b => raw.1 (a,b)) (fun a b => raw.2 (a,b))
    QL QR normalL normalR signsL signsR

open Classical in
theorem selectorLowCachedRegionalFold_lowHigh {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) (phaseMasks : Bool := false) :
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let factors := selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  cases phaseMasks
  · exact walshRegionalSortedCatalogLowHigh_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR cutoff coverL coverR
  · exact walshRegionalSortedCatalogLowHigh_singleton_correct good Γ Ξ left right QL QR
      hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
      cutoff coverL coverR

end APSPResearch

end

/-! ### merged from `SelectorLowRegionalStoredProducer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

set_option maxHeartbeats 600000 in
/-- Generate the fixed-opposite channel roots through the Cartesian input
sweep and evaluate the requested grouped panel in row-major order. -/
theorem selectorLowBuiltCartesianGroupedPanel_meets {lim : Limits} {P : Program}
    {d entry pContext pRow pBatch pJobs pJob context base stride jobs dst inner cols M k pInput ctx : ℕ} {μ : ℕ → ℤ}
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
    (he : P[entry]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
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
    (hOperand : ∀ (a : ℕ), a < 4^k*3^k → ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      Meets lim P inputCode.operand (d+10)
        ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1)
        mem (fuel a) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*(inner*cols) ≤ lim.space) (hDstJobs : dst+(inner*cols) ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst (inner*cols))
    (hKeepDst : ∀ j < (inner*cols), ¬ keep (dst+j))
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
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,(inner*cols),
        L.rsrc,L.rdst,M,stride,0,1,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin (inner*cols), (request i).terms)+
        (inner*cols)*(1220*(k+k)+805)+5)+40)+80)
      (fun _ out => (∀ (i : Fin inner) (j : Fin cols), out (dst+(i.val*cols+j.val)) =
          selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree i j) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  intro request hOpp hDegree hTerms hSum hSrcJobs hSrcFlags hSourceKeep hRecordKeep hData hRow
  have hRun := selectorLowBuiltCartesianCanonicalBatch_meets right raw opposite rootCode jobCode request keep
    L A he hContext hContextRow hBatch hContextKeep hContextDst hDescriptor inputCode fuel hSharedInput
    hSrc hDst hPow hRoute hFr hSep hSP hDP hRS hRD hRP hCtx hCtxKeep hCtxDst hCtxWord hFuel hOperand
    hJobs hJob hDepth hSpace hSmall hJobsFit hDstJobs hRoot hRootDst hKeepDst
    hOpp hDegree hTerms hSum hSrcJobs hSrcFlags hSourceKeep hRecordKeep hData hRow
  refine hRun.mono le_rfl ?_
  intro _ out ⟨hValues,hKeepRoots,hKeep⟩
  refine ⟨?_,hKeepRoots,hKeep⟩
  intro i j
  have hCell := hValues (finProdFinEquiv (i,j))
  rw [show (finProdFinEquiv (i,j)).val = i.val*cols+j.val by
    change j.val+cols*i.val = _
    rw [Nat.add_comm,Nat.mul_comm]] at hCell
  rw [hCell]
  dsimp only [request]
  rw [selectorLowGroupedStoredRequest_pair,selectorLowGroupedStoredJob_value]


/-- The padded, radix-packed result of the stored panel producer matches
the exact right operand consumed by the scheduled tile. -/
theorem selectorLowStoredPanel_traceReady {w M k inner cols : ℕ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (side : Bool) (raw : AlignedRawHalf M k → ℤ)
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    {mem : ℕ → ℤ}
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot side raw (channel col)) degree))
    (hPanel : ∀ word : Fin J.p.depth → Fin (J.p.inner*J.p.cols),
      mem (J.p.rightInput+(finFunctionFinEquiv word).val) =
        match selectorLowPrefixLive (live := inner)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
          selectorLowPrefixLive (live := cols)
            (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
        | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot side raw (channel col)) degree r c
        | _, _ => 0) :
    ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
      mem (J.p.rightInput+(finFunctionFinEquiv word).val) =
        selectorTraceReadMatrices J.A J.B (Sum.inr word) := by
  intro word
  rw [hB]
  exact hPanel word

end APSPResearch

end

/-! ### merged from `SelectorLowRegionalCropRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Each region record holds its physical mask address and the two caps
in operand order. The gate multiplies the 0/1 results without heap writes. -/
def selectorLowRegionalCapsBody (pCap : ℕ) : Stmt :=
  .set 5 (k 1) ;;
  .for 7 (v 2)
    (.call pCap [v 0,v 1,M (v 4 +' k 3 *' v 7),v 3,
        M (v 4 +' k 3 *' v 7 +' k 1),M (v 4 +' k 3 *' v 7 +' k 2)] 6 ;;
      .set 5 (v 5 *' v 6) ;;
      .set 6 (k 0)) ;;
  .set 0 (v 5)

def selectorLowRegionalCapsTime (regions len : ℕ) : ℕ :=
  regions*(walshRegionalCapTime len+110)+30

def selectorLowRegionalCapPass {len : ℕ} (normal : Fin len → Fin 4)
    (opposite : Fin len → Fin 3) (sites : Finset (Fin len)) (capN capO : ℕ) : Prop :=
  (alignedNormalRare normal ∩ sites).card ≤ capN ∧
    (alignedOppositeRare opposite ∩ sites).card ≤ capO

set_option maxHeartbeats 400000 in
open Classical in
theorem selectorLowRegionalCaps_meets {lim : Limits} {P : Program}
    {d entry pCap pCount nPtr oPtr count len rows : ℕ} {μ : ℕ → ℤ}
    (normal : Fin len → Fin 4) (opposite : Fin len → Fin 3)
    (sites : ℕ → Finset (Fin len)) (mask capN capO : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d+1 < lim.depth) (hNPtr : nPtr+len ≤ lim.space) (hOPtr : oPtr+len ≤ lim.space)
    (hRows : rows+3*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hN : ∀ j : Fin len, μ (nPtr+j.val) = (normal j).val)
    (hO : ∀ j : Fin len, μ (oPtr+j.val) = (opposite j).val)
    (hMask : ∀ r < count, mask r+len ≤ lim.space)
    (hMaskData : ∀ r < count, ∀ j : Fin len,
      μ (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites r)))
    (hRowsData : ∀ r < count, Seg μ (rows+3*r) [mask r,capN r,capO r])
    (hCapN : ∀ r < count, (capN r : ℤ) ≤ lim.word)
    (hCapO : ∀ r < count, (capO r : ℤ) ≤ lim.word) :
    Meets lim P entry d [nPtr,oPtr,count,len,rows] μ (selectorLowRegionalCapsTime count len)
      (fun ret out => ret = (if ∀ r < count,
        selectorLowRegionalCapPass normal opposite (sites r) (capN r) (capO r) then 1 else 0) ∧
        out = μ) := by
  classical
  let accept r := selectorLowRegionalCapPass normal opposite (sites r) (capN r) (capO r)
  let bit (i : ℕ) : ℤ := if ∀ r < i, accept r then 1 else 0
  let state (j : ℕ) := State.mk (frame [nPtr,oPtr,count,len,rows,bit j,0,j]) μ
  have hBit (j : ℕ) : 0 ≤ bit j ∧ bit j ≤ 1 := by dsimp [bit]; split <;> omega
  have hSucc (j : ℕ) (x : ℤ) (hx : x = if accept j then 1 else 0) :
      bit (j+1) = bit j*x := by
    have hiff : (∀ r < j+1, accept r) ↔ (∀ r < j, accept r) ∧ accept j := by
      constructor
      · exact fun h => ⟨fun r hr => h r (by omega),h j (by omega)⟩
      · rintro ⟨hl,hj⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h|h
        · exact hl r h
        · exact h.symm ▸ hj
    rw [hx]
    simp only [bit,hiff]
    split <;> split <;> split <;> simp_all
  apply Meets.of_body he
  unfold selectorLowRegionalCapsBody selectorLowRegionalCapsTime
  refine Ends.next 4 (Ends.setVal 1 ?_
    (by light_side) (by light_time)) (by light_time)
  refine Ends.next (count*(walshRegionalCapTime len+110)+15)
    (Ends.for (fun j σ => σ = state j) count (walshRegionalCapTime len+100)
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (Function.update (frame [↑nPtr,↑oPtr,↑count,↑len,↑rows]) 5 1) 7 0, μ⟩ : State) = state 0
    congr 1
    funext i
    change Function.update (Function.update (frame [↑nPtr,↑oPtr,↑count,↑len,↑rows]) 5 1) 7 0 i =
      frame [↑nPtr,↑oPtr,↑count,↑len,↑rows,bit 0,0,↑(0 : ℕ)] i
    dsimp only [bit]
    have hz : ∀ r < 0, accept r := fun r h => (Nat.not_lt_zero r h).elim
    rw [if_pos hz]
    by_cases h7 : i = 7
    · subst i; rfl
    by_cases h5 : i = 5
    · subst i; rfl
    rw [Function.update_of_ne h7,Function.update_of_ne h5]
    by_cases hi : i < 8
    · interval_cases i <;> simp_all [frame]
    · simp [frame, show 5 ≤ i by omega, show 8 ≤ i by omega]
  · rintro j σ hj _ rfl
    have hRun := walshRegionalCap_meets (d := d+1) normal opposite (sites j) hCap hCount
      (by omega) hN hO (hMaskData j hj) hNPtr hOPtr (hMask j hj) hSpace (hCapN j hj) (hCapO j hj) hFour
    have hR := hRowsData j hj
    have hR0 : μ (rows+3*j) = (mask j : ℤ) := by
      simpa using hR 0 (by simp)
    have hR1 : μ (rows+3*j+1) = (capN j : ℤ) := hR 1 (by simp)
    have hR2 : μ (rows+3*j+2) = (capO j : ℤ) := hR 2 (by simp)
    have hM := hMask j hj
    have hCN := hCapN j hj
    have hCO := hCapO j hj
    have hJ := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hJ
    have hC (i : ℕ) : ((rows : ℤ)+3*j+i).toNat = rows+3*j+i := by omega
    have hCZ : ((rows : ℤ)+3*j).toNat = rows+3*j := by simpa using hC 0
    have hC1 : ((rows : ℤ)+3*j+1).toNat = rows+3*j+1 := hC 1
    have hC2 : ((rows : ℤ)+3*j+2).toNat = rows+3*j+2 := hC 2
    have hB := hBit j
    refine Ends.callToThen hRun ?_ (by light_side [state, hR0,hR1,hR2,hCZ,hC1,hC2]) (by omega) (by light_time)
    intro ret out ⟨hr,hEq⟩
    subst out
    have hRetEq : ret = if accept j then 1 else 0 := by
      by_cases h : accept j
      · have h' : selectorLowRegionalCapPass normal opposite (sites j) (capN j) (capO j) := h
        rw [if_pos h]
        exact hr.trans (if_pos h')
      · have h' : ¬ selectorLowRegionalCapPass normal opposite (sites j) (capN j) (capO j) := h
        rw [if_neg h]
        exact hr.trans (if_neg h')
    have hStep := hSucc j ret hRetEq
    have hRet : ret = 0 ∨ ret = 1 := by rw [hr]; split <;> simp
    have hNext := hBit (j+1)
    refine Ends.next 12 (Ends.setTo (bit (j+1)) ?_ (by light_side [state,← hStep]) (by light_time)) (by light_time)
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    simp [state,setLocal,update_frame_setLocal]
  · rintro _ _ rfl
    have h := hBit count
    exact Ends.setTo (bit count) ⟨rfl,rfl⟩ (by light_side [state]) (by simp only [Expr.cost]; omega)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · omega


/-- Keep the weighted reader ABI. The two words after its 43-field
context provide the crop record count and base. -/
def selectorLowRegionalCroppedOperandBody (pCaps pRead : ℕ) : Stmt :=
  .call pCaps [v 0,v 1,M (v 6 +' k 43),v 2,M (v 6 +' k 44)] 7 ;;
  .ite (v 7 =' k 1) (.call pRead [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0) (.set 0 (k 0))

def selectorLowRegionalCroppedOperandTime (regions len readTick : ℕ) : ℕ :=
  selectorLowRegionalCapsTime regions len+readTick+90

open Classical in
theorem selectorLowRegionalCroppedOperand_meets {lim : Limits} {P : Program}
    {d entry pCaps pCap pCount pRead normalPtr oppPtr powers ctx fr M k count rows tick : ℕ}
    {μ : ℕ → ℤ} {Region : Type*}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin count ≃ ↥regions)
    (mask : Fin count → ℕ)
    (he : P[entry]? = some (selectorLowRegionalCroppedOperandBody pCaps pRead))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d+2 < lim.depth) (hNPtr : normalPtr+(M+k) ≤ lim.space)
    (hOPtr : oppPtr+(M+k) ≤ lim.space) (hRows : rows+3*count ≤ lim.space)
    (hCtx : ctx+45 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hCountField : μ (ctx+43) = (count : ℤ)) (hRowsField : μ (ctx+44) = (rows : ℤ))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = (normal j).val)
    (hO : ∀ j : Fin (M+k), μ (oppPtr+j.val) = (opposite j).val)
    (hMask : ∀ r, mask r+(M+k) ≤ lim.space)
    (hMaskData : ∀ (r : Fin count) (j : Fin (M+k)),
      μ (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites (index r).val)))
    (hRowsData : ∀ r : Fin count, Seg μ (rows+3*r.val) [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin count, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin count, (capO (index r).val : ℤ) ≤ lim.word)
    (hRead : Meets lim P pRead (d+1) [normalPtr,oppPtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,
      run,powers,ctx] μ tick (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
        Kept μ out fr)) :
    Meets lim P entry d [normalPtr,oppPtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx]
      μ (selectorLowRegionalCroppedOperandTime count (M+k) tick)
      (fun ret out => ret = walshRegionalCrop regions sites capN capO
        (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2) (normal,opposite) ∧ Kept μ out fr) := by
  let extend {α : Type} (default : α) (f : Fin count → α) (r : ℕ) : α :=
    if hr : r < count then f ⟨r,hr⟩ else default
  let mask' := extend 0 mask
  let sites' := extend ∅ (fun j => sites (index j).val)
  let capN' := extend 0 (fun j => capN (index j).val)
  let capO' := extend 0 (fun j => capO (index j).val)
  let cropPass := ∀ r ∈ regions, selectorLowRegionalCapPass normal opposite (sites r) (capN r) (capO r)
  have hEquivalent : (∀ r < count, selectorLowRegionalCapPass normal opposite (sites' r) (capN' r) (capO' r)) ↔ cropPass := by
    constructor
    · intro h r hr
      let j := index.symm ⟨r,hr⟩
      have hi : index j = ⟨r,hr⟩ := index.apply_symm_apply _
      simpa only [sites',capN',capO',extend,dif_pos j.isLt,Fin.eta,hi] using h j.val j.isLt
    · intro h r hr
      simpa only [sites',capN',capO',extend,dif_pos hr] using h _ (index ⟨r,hr⟩).property
  have hCapsRun := selectorLowRegionalCaps_meets (d := d+1) normal opposite sites' mask' capN' capO'
    hCaps hCap hCount (by omega) hNPtr hOPtr hRows hSpace (by omega) hN hO
    (fun r hr => by simpa only [mask',extend,dif_pos hr] using hMask ⟨r,hr⟩)
    (fun r hr j => by simpa only [mask',sites',extend,dif_pos hr] using hMaskData ⟨r,hr⟩ j)
    (fun r hr => by simpa only [mask',capN',capO',extend,dif_pos hr] using hRowsData ⟨r,hr⟩)
    (fun r hr => by simpa only [capN',extend,dif_pos hr] using hCapN ⟨r,hr⟩)
    (fun r hr => by simpa only [capO',extend,dif_pos hr] using hCapO ⟨r,hr⟩)
  have hCapsRun' := hCapsRun.mono le_rfl (fun ret out h =>
    show ret = (if cropPass then (1 : ℤ) else 0) ∧ out = μ by
      exact ⟨by simpa only [hEquivalent] using h.1,h.2⟩)
  have hReadCap : cropPass →
      walshRegionalCrop regions sites capN capO
        (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2) (normal,opposite) =
        walshGlobalOperand right good Γ Ξ band run normal opposite := by
    intro h
    exact if_pos h
  have hRejectCap : ¬ cropPass →
      walshRegionalCrop regions sites capN capO
        (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2) (normal,opposite) = 0 := by
    intro h
    exact if_neg h
  have hC43 : ((ctx : ℤ)+43).toNat = ctx+43 := by omega
  have hC44 : ((ctx : ℤ)+44).toNat = ctx+44 := by omega
  apply Meets.of_body he
  unfold selectorLowRegionalCroppedOperandBody selectorLowRegionalCroppedOperandTime
  light_call hCapsRun' using hCountField,hRowsField,hC43,hC44 with ret out hPost
  obtain ⟨hRet,hSame⟩ := hPost
  subst out
  have hBit : ret = 0 ∨ ret = 1 := by rw [hRet]; split <;> simp
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hPass : cropPass := by
      by_contra hNo
      have hZero := hRet.trans (if_neg hNo)
      simp [Cond.Holds,Expr.val,setLocal,frame,hZero] at h
    exact Ends.callTo hRead (fun _ _ hh => ⟨hh.1.trans (hReadCap hPass).symm,hh.2⟩)
      (by light_side) (by omega) (by light_time)
  · intro h
    have hNo : ¬ cropPass := by
      intro hYes
      have hOne := hRet.trans (if_pos hYes)
      simp [Cond.Holds,Expr.val,setLocal,frame,hOne] at h
    exact Ends.setTo 0 ⟨(hRejectCap hNo).symm,fun _ _ => rfl⟩ (by light_side) (by light_time)

/-- The cropped physical scalar expressed in aligned channel-sweep coordinates. -/
def selectorLowCroppedAlignedRaw {M k : ℕ} {Region : Type*}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (QN QO : WalshBandBlock M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capN capO : Region → ℕ) :
    AlignedRawHalf M k → ℤ :=
  fun w => walshRegionalCrop regions sites capN capO
    (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2)
    (w.1 ∘ (binaryLocatorIndex M k QN).symm,w.2 ∘ (binaryLocatorIndex M k QO).symm)

set_option maxHeartbeats 700000 in
/-- From native scattered digit buffers, apply the cap gate before any
weighted table lookup and return the authentic cropped root input. -/
theorem selectorLowCroppedCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels count capRows pNative pCaps pCap pCount : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {Region : Type*}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin count ≃ ↥regions) (mask : Fin count → ℕ)
    (hCropCode : P[pRead]? = some (selectorLowRegionalCroppedOperandBody pCaps pNative))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hMemFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hNRoom : dstN+(M+k) ≤ lim.space) (hORoom : dstO+(M+k) ≤ lim.space)
    (hCapRows : capRows+3*count ≤ fr) (hCropCtx : readerCtx+45 ≤ fr)
    (hCountField : mem (readerCtx+43) = (count : ℤ)) (hRowsField : mem (readerCtx+44) = (capRows : ℤ))
    (hMask : ∀ r, mask r+(M+k) ≤ fr)
    (hMasks : ∀ (r : Fin count) (j : Fin (M+k)),
      mem (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites (index r).val)))
    (hRowData : ∀ r : Fin count, Seg mem (capRows+3*r.val) [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin count, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin count, (capO (index r).val : ℤ) ≤ lim.word)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (hDepth : d+3 < lim.depth)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ)) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (Meets lim P pWords (d+1)
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx] mem
      (selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80)
      (fun _ out =>
        (∀ j : Fin (M+k), out (dstN+j.val) = ((normal j).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (dstO+j.val) = ((opposite j).val : ℤ)) ∧
        ∀ z < wordsFr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
          Outside dstN (M+k) z → Outside dstO (M+k) z → out z = mem z)) →
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pNative (d+2)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshConcreteLocatorWeightedTime M k maskLevels bits)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
        selectorLowRegionalCapsTime count (M+k)+90)
      (fun ret out => ret = selectorLowRawBlock (selectorLowCroppedAlignedRaw right run good Γ Ξ band QN QO regions sites capN capO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite hWords hRead
  rw [selectorLowOperandRowArgs_of_tail a i.val _ hTail]
  have hOut : selectorLowRawBlock
      (selectorLowCroppedAlignedRaw right run good Γ Ξ band QN QO regions sites capN capO)
      o (selectorLowSharedOuterWordAt k a) i.val =
      walshRegionalCrop regions sites capN capO
        (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2) (normal,opposite) := by
    simp [selectorLowRawBlock,i.isLt,selectorLowCroppedAlignedRaw,w,normal,opposite]
  rw [hOut]
  apply Meets.of_body he
  unfold selectorLowCartesianOperandBody selectorLowCartesianOperandTime
  refine Ends.callToThen hWords ?_ (by light_side) (by omega) (by light_time)
  intro _ mid ⟨hN,hO,hFrame⟩
  have hKept : Kept mem mid fr := by
    intro z hz
    obtain ⟨hfr,hRank,hSrcN,hSrcO,hDstN,hDstO⟩ := hScratch z hz
    exact hFrame z hfr hRank hSrcN hSrcO hDstN hDstO
  have hCtxData43 : mid (readerCtx+43) = (count : ℤ) :=
    (hKept _ (by omega)).trans hCountField
  have hCtxData44 : mid (readerCtx+44) = (capRows : ℤ) :=
    (hKept _ (by omega)).trans hRowsField
  have hMasksMid (r : Fin count) (j : Fin (M+k)) :
      mid (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites (index r).val)) :=
    (hKept _ (Nat.add_lt_add_left j.isLt _ |>.trans_le (hMask r))).trans (hMasks r j)
  have hRowsMid (r : Fin count) : Seg mid (capRows+3*r.val) [mask r,capN (index r).val,capO (index r).val] := by
    apply (hRowData r).congr
    intro j hj
    have hj' : j < 3 := hj
    have hr := r.isLt
    exact hKept _ (by omega)
  have hCropped := selectorLowRegionalCroppedOperand_meets (d := d+1)
    right run good Γ Ξ band normal opposite regions sites capN capO index mask hCropCode hCaps hCap hCount
    (by omega) hNRoom hORoom (hCapRows.trans hMemFr) (hCropCtx.trans hMemFr) hSpace hFortyFour
    hCtxData43 hCtxData44 hN hO (fun r => (hMask r).trans hMemFr) hMasksMid hRowsMid hCapN hCapO
    (hRead mid hN hO hKept)
  refine Ends.callTo hCropped ?_ (by light_side) (by omega)
    (by unfold selectorLowRegionalCroppedOperandTime; light_time)
  intro ret out h
  exact ⟨h.1,fun z hz => (h.2 z hz).trans (hKept z hz)⟩

/-- Adding the cap scan preserves the quadratic logarithmic per-row
charge when region count and word length are logarithmically bounded. -/
theorem selectorLowRegionalCrop_time_le {regions len readTick L rScale lenScale readScale : ℕ}
    (hL : 1 ≤ L) (hRegions : regions ≤ rScale*L) (hLen : len ≤ lenScale*L)
    (hRead : readTick ≤ readScale*L^2) :
    selectorLowRegionalCroppedOperandTime regions len readTick ≤
      (rScale*(110*lenScale+215)+readScale+120)*L^2 := by
  have hSlot : walshRegionalCapTime len+110 ≤ (110*lenScale+215)*L := by
    have h := Nat.mul_le_mul_left 110 hLen
    have h' := Nat.mul_le_mul_left 215 hL
    unfold walshRegionalCapTime walshRegionalCountTime
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hprod := Nat.mul_le_mul hRegions hSlot
  have hs : 1 ≤ L^2 := Nat.one_le_pow 2 _ hL
  calc
    selectorLowRegionalCroppedOperandTime regions len readTick
        ≤ (rScale*L)*((110*lenScale+215)*L)+readScale*L^2+120*L^2 := by
      have hC := Nat.mul_le_mul_left 120 hs
      unfold selectorLowRegionalCroppedOperandTime selectorLowRegionalCapsTime
      omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `OracleLightLowRowAggregationInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightLowRowExpr (j : ℕ) : Expr :=
  if j = 1 then v 1 else M (v 0 +' k (if j = 0 then 0 else j-1))

/-- The actual low row job loads its common 18-word context, inserts the
current private index, and initializes the requested output cell. -/
theorem oracleLightSelectorLowOperandRowJob_initialized
    {lim : Limits} {P : Program} {d t pRead ctx i dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {read : Stmt}
    (hRead : P[pRead]? = some read)
    (hCtx : OracleWalshInitializedRange r ctx 18)
    (h : Exec lim P d (selectorLowOperandRowJobBody pRead) ⟨frame [ctx,i,dst],μ⟩ out t)
    (hOperand : ∀ mid work,
      Exec lim P (d+1) read ⟨frame (selectorLowOperandRowArgs μ ctx i),μ⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame (selectorLowOperandRowArgs μ ctx i),μ⟩ mid work r ready) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowOperandRowJobBody pRead)
      ⟨frame [ctx,i,dst],μ⟩ out t r final ∧ (dst : ℤ) ∈ final := by
  unfold selectorLowOperandRowJobBody at h ⊢
  cases h with
  | seq hCall hTail =>
    cases hCall with
    | @call _ _ mid _ _ _ _ work hs hc hd hRun =>
      rw [hRead,Option.some.injEq] at hc
      cases hc
      let a : State := ⟨frame [ctx,i,dst],μ⟩
      let args := (List.range 19).map oracleLightLowRowExpr
      have hArgs : args.map (·.val a) = selectorLowOperandRowArgs μ ctx i := by
        simp only [args,selectorLowOperandRowArgs,List.map_map,Function.comp_def]
        apply List.map_congr_left
        intro j _
        unfold oracleLightLowRowExpr
        split
        · rfl
        · simp only [a,Expr.val,Op.eval,frame,List.getD_cons_zero,← Nat.cast_add,Int.toNat_natCast]
      change Exec lim P (d+1) read ⟨frame (args.map (·.val a)),μ⟩ mid work at hRun
      rw [hArgs] at hRun
      obtain ⟨ready,hTrack⟩ := hOperand _ _ hRun
      cases hTail with
      | seq hStore hRet =>
        cases hStore with
        | store ha hv hAddr =>
          cases hRet with
          | set hSafe =>
            refine ⟨insert (dst : ℤ) ready,.seq (.call hs ?_ hRead hd ?_)
              (.seq (.store ha hv hAddr (by trivial) (by trivial)) (.set hSafe (by trivial))),
              Set.mem_insert _ _⟩
            · intro e he
              change e ∈ args at he
              obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
              by_cases hj1 : j = 1
              · simp [oracleLightLowRowExpr,hj1,OracleNativeExpressionReads]
              · have hj' := List.mem_range.mp hj
                have hOff : (if j = 0 then 0 else j-1) < 18 := by split <;> omega
                simpa [oracleLightLowRowExpr,hj1,OracleNativeExpressionReads,Expr.val,Op.eval,frame]
                  using hCtx (if j = 0 then 0 else j-1 : ℕ) (by positivity) (by exact_mod_cast hOff)
            · change OracleNativeInitializedExec lim P (d+1) read
                ⟨frame (args.map (·.val a)),μ⟩ mid work r ready
              rwa [hArgs]

set_option maxHeartbeats 1200000 in
/-- Follow the real low row sweep at width one. The semantic job frame
preserves the common input between iterations, and its tracked counterpart
initializes every contiguous result cell. -/
theorem oracleLightSelectorLowOperandRowSweep_initialized
    {lim : Limits} {P : Program} {d t pJob pRead ctx rows dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {read : Stmt}
    (keep : ℕ → Prop)
    (hJob : P[pJob]? = some (selectorLowOperandRowJobBody pRead))
    (hRead : P[pRead]? = some read)
    (hCtx : OracleWalshInitializedRange r ctx 18)
    (hKeep : ∀ z, keep z → Outside dst rows z)
    (h : Exec lim P d (walshDenseSweepBody pJob) ⟨frame [rows,dst,1,ctx],μ⟩ out t)
    (hOperand : ∀ i < rows, ∀ mem mid work live,
      r ⊆ live → (∀ z, keep z → mem z = μ z) →
      Exec lim P (d+2) read ⟨frame (selectorLowOperandRowArgs mem ctx i),mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) read
        ⟨frame (selectorLowOperandRowArgs mem ctx i),mem⟩ mid work live ready)
    (hFrame : ∀ i < rows, ∀ mem,
      (∀ z, keep z → mem z = μ z) →
      ∃ fuel, Meets lim P pJob (d+1) [ctx,i,dst+i] mem fuel
        (fun _ after => ∀ z, z ≠ dst+i → keep z → after z = mem z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshDenseSweepBody pJob)
      ⟨frame [rows,dst,1,ctx],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst rows ∧ ∀ z, keep z → out.mem z = μ z := by
  let Inv (mem : ℕ → ℤ) := ∀ z, keep z → mem z = μ z
  obtain ⟨final,hTrack,hInv,hRows⟩ := walshDenseSweep_initialized Inv hJob h (by
    intro j mem next work live hj hj' hLive hMem hExec
    let i := j.toNat
    have hI : (i : ℤ) = j := Int.toNat_of_nonneg hj
    have hi : i < rows := by
      simp [frame] at hj'
      omega
    have hExec' : Exec lim P (d+1) (selectorLowOperandRowJobBody pRead)
        ⟨frame [ctx,i,dst+i],mem⟩ next work := by
      simpa [frame,← hI,Nat.cast_add] using hExec
    obtain ⟨nextReady,hTracked,hCell⟩ := oracleLightSelectorLowOperandRowJob_initialized hRead
      (hCtx.mono hLive) hExec' (fun mid time hStep => hOperand i hi mem mid time live hLive hMem hStep)
    obtain ⟨_,body,hCode,hEnds⟩ := hFrame i hi mem hMem
    rw [hJob,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ref,_,hRef,_,hPost⟩ := hEnds
    obtain ⟨he,_⟩ := oracleNativeExec_unique hRef hExec'
    rw [he] at hPost
    refine ⟨nextReady,?_,?_,?_⟩
    · simpa [frame,← hI,Nat.cast_add] using hTracked
    · intro q hq hq'
      simp [frame] at hq'
      have hz : q = 0 := by omega
      simpa [frame,← hI,hz,Nat.cast_add] using hCell
    · intro z hz
      have hOut := hKeep z hz
      have hne : z ≠ dst+i := by unfold Outside at hOut; omega
      exact (hPost z hne hz).trans (hMem z hz))
    (fun _ _ => rfl)
  refine ⟨final,hTrack,?_,hInv⟩
  intro i hi hlt
  have hh := hRows i hi (by simpa [frame] using hlt) 0 (by decide) (by simp [frame])
  simpa [frame] using hh


set_option maxHeartbeats 1400000 in
/-- Instantiate row tracking with the same semantic frame and common
context used by the existing Cartesian row correctness theorem. -/
theorem oracleLightSelectorLowCartesianOperandRow_initialized
    {lim : Limits} {P : Program} {d t pJob pRead M ctx dst fr fuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {read : Stmt}
    (raw : ℕ → ℤ) (keep : ℕ → Prop)
    (hJob : P[pJob]? = some (selectorLowOperandRowJobBody pRead))
    (hRead : P[pRead]? = some read)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hTable : dst+4^M ≤ fr) (hCtx : ctx+18 ≤ fr)
    (hCtxSep : Apart ctx 18 dst (4^M))
    (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hWord : ∀ i < 4^M, |raw i| ≤ lim.word)
    (hContext : OracleWalshInitializedRange r ctx 18)
    (h : Exec lim P d (walshDenseSweepBody pJob) ⟨frame [((4^M : ℕ) : ℤ),dst,1,ctx],μ⟩ out t)
    (hReadSpec : ∀ i < 4^M, ∀ mem,
      (∀ z < fr, Outside dst (4^M) z → keep z → mem z = μ z) →
      Meets lim P pRead (d+2) (selectorLowOperandRowArgs μ ctx i) mem fuel
        (fun ret out => ret = raw i ∧ ∀ z < fr, keep z → out z = mem z))
    (hReadTrack : ∀ i < 4^M, ∀ mem mid work live,
      r ⊆ live → (∀ z < fr, Outside dst (4^M) z → keep z → mem z = μ z) →
      Exec lim P (d+2) read ⟨frame (selectorLowOperandRowArgs μ ctx i),mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) read
        ⟨frame (selectorLowOperandRowArgs μ ctx i),mem⟩ mid work live ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshDenseSweepBody pJob)
      ⟨frame [((4^M : ℕ) : ℤ),dst,1,ctx],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst ((4^M : ℕ) : ℤ) ∧
      ∀ z < fr, Outside dst (4^M) z → keep z → out.mem z = μ z := by
  let stableRegion := fun z => z < fr ∧ Outside dst (4^M) z ∧ keep z
  have hArgs (i : ℕ) (mem : ℕ → ℤ) (hMem : ∀ z, stableRegion z → mem z = μ z) :
      selectorLowOperandRowArgs mem ctx i = selectorLowOperandRowArgs μ ctx i := by
    unfold selectorLowOperandRowArgs
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    by_cases h : j = 1
    · simp [h]
    · have hOff : (if j = 0 then 0 else j-1) < 18 := by split <;> omega
      simp only [h,ite_false]
      exact hMem _ ⟨by omega,by unfold Outside Apart at *; omega,hCtxKeep _ hOff⟩
  obtain ⟨ready,hTrack,hLive,hProtected⟩ := oracleLightSelectorLowOperandRowSweep_initialized
    (rows := 4^M) stableRegion hJob hRead hContext (fun _ hz => hz.2.1) h (by
      intro i hi mem mid work live hLive hMem hActual
      rw [hArgs i mem hMem] at hActual ⊢
      exact hReadTrack i hi mem mid work live hLive (fun z hzf hzo hzk => hMem z ⟨hzf,hzo,hzk⟩) hActual)
    (by
      intro i hi mem hMem
      have hSpec := hReadSpec i hi mem (fun z hzf hzo hzk => hMem z ⟨hzf,hzo,hzk⟩)
      rw [← hArgs i mem hMem] at hSpec
      have hJobSpec := selectorLowOperandRowJob_meets (d := d+1) (dst := dst+i)
        stableRegion hJob hDepth (hCtx.trans hFr) (by omega) hSpace
        (by
          have hi' : i ≤ dst+4^M := by omega
          exact (Int.ofNat_le.mpr (hi'.trans (hTable.trans hFr))).trans hSpace)
        (hWord i hi) (hSpec.mono le_rfl (fun _ _ hm => ⟨hm.1,fun z hz => hm.2 z hz.1 hz.2.2⟩))
      exact ⟨_,hJobSpec.mono le_rfl (fun _ _ hm => hm.2)⟩)
  exact ⟨ready,hTrack,hLive,fun z hzf hzo hzk => hProtected z ⟨hzf,hzo,hzk⟩⟩

/-- Track the real paired low route decoder. Both four-word route records
are initialized by the existing division programs. -/
theorem oracleLightSelectorLowNativeRoutePair_initialized
    {lim : Limits} {P : Program} {d t pRoute pDiv pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ}
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 5) (a.loc 6))
    (h : Exec lim P d (selectorLowNativeRoutePairBody pRoute) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowNativeRoutePairBody pRoute) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 7) 4 ∧ OracleWalshInitializedRange ready (a.loc 8) 4 := by
  unfold selectorLowNativeRoutePairBody at h ⊢
  cases h with
  | seq hLeft hTail =>
    have hLoc (i : ℕ) (hi : i ≠ 9) :=
      hLeft.loc_eq_of_notMem_assigns (y := i) (by simpa [Stmt.assigns] using hi)
    cases hLeft with
    | call hSafe hCode hDepth hRun =>
      rw [hRoute,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨live,hLeft',hLeftRange⟩ := oracleLightSelectorBandRoute_initialized
        hDiv hm hq hPowers hRun
      cases hTail with
      | seq hRight hRet =>
        cases hRight with
        | call hSafe' hCode' hDepth' hRun' =>
          rw [hRoute,Option.some.injEq] at hCode'
          cases hCode'
          obtain ⟨ready,hRight',hRightRange⟩ := oracleLightSelectorBandRoute_initialized
            hDiv hm hq
            (by simpa [frame,Expr.val,hLoc 5 (by decide),hLoc 6 (by decide)] using hPowers.mono hLeft'.keeps)
            hRun'
          cases hRet with
          | set hSet =>
            refine ⟨ready,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hRoute hDepth hLeft')
              (.seq (.call hSafe' (by simp [OracleNativeExpressionReads]) hRoute hDepth' hRight')
                (.set hSet (by trivial))),hLeftRange.mono hRight'.keeps,?_⟩
            simpa [frame,Expr.val,hLoc 8 (by decide)] using hRightRange


set_option maxHeartbeats 1500000 in
/-- On one concrete weighted request, authenticate the mask lookup from
the live reader record and the existing key/catalog semantics. The raw
physical reader receives exactly the context arguments loaded at runtime. -/
theorem oracleLightWalshWeightedRequest_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked pKey pFind pSearch pStep
      normal opposite cols powers ctx maskCtx levels count keys maskPowers payload keyFuel maskFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hl : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hKeySpec : Meets lim P pKey (d+3) [normal,cols] μ keyFuel (fun _ mem => mem = μ))
    (hMaskSpec : Meets lim P pMask (d+2) [normal,cols,maskCtx] μ maskFuel (fun _ mem => mem = μ))
    (hMaskPtr : μ (ctx+2) = (maskCtx : ℤ))
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hNormal : OracleWalshInitializedRange r normal cols)
    (hOpposite : OracleWalshInitializedRange r opposite cols)
    (hWeights : OracleWalshInitializedRange r powers ((cols+1 : ℕ) : ℤ))
    (hReaderContext : OracleWalshInitializedRange r ctx 43)
    (hMaskContext : OracleWalshInitializedRange r maskCtx 5)
    (hKeys : OracleWalshInitializedRange r keys count)
    (hPayload : OracleWalshInitializedRange r payload count)
    (hPowers : OracleWalshInitializedRange r maskPowers levels)
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < levels → 0 < μ ((maskPowers : ℤ)+i).toNat)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t)
    (hPhysical : ∀ after work ready,
      r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t r final := by
  refine oracleLightWalshGlobalOperand_fromLoadedLookups_initialized hCount hGood hMask hRead hLookup
    hNormal hOpposite (by simp [frame]) (by simpa [frame,Nat.cast_add] using hWeights) hReaderContext h ?_ ?_
  · intro mem after work hMem hRun
    subst mem
    have hAddr : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr,hMaskPtr] at hRun ⊢
    have hTrack := oracleLightWalshGlobalGoodCatalog_fromInput_initialized hk hf hl hs hKeySpec hMaskFields
      hNormal hMaskContext hKeys hPayload hPowers hPowerValues hRun
    obtain ⟨_,hCode,hEnds⟩ := hMaskSpec
    rw [hMask,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ref,_,hRef,_,hPreserve⟩ := hEnds
    obtain ⟨he,_⟩ := oracleNativeExec_unique hRef hRun
    rw [he] at hPreserve
    exact ⟨r,hTrack,hPreserve⟩
  · intro mem after work ready hKeep hMem
    subst mem
    dsimp only
    intro hExec
    have hAddr (i : ℕ) : ((ctx : ℤ)+(i : ℤ)).toNat = ctx+i := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr] at hExec ⊢
    exact hPhysical after work ready hKeep hExec


set_option maxHeartbeats 1500000 in
/-- The weighted request dispatch carries successful guard evidence to its physical lookup. -/
theorem oracleLightWalshWeightedRequest_fromAccepted_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked pKey pFind pSearch pStep
      normal opposite cols powers ctx maskCtx levels count keys maskPowers payload keyFuel maskFuel guardFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (accepted : Prop)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hl : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hKeySpec : Meets lim P pKey (d+3) [normal,cols] μ keyFuel (fun _ mem => mem = μ))
    (hMaskSpec : Meets lim P pMask (d+2) [normal,cols,maskCtx] μ maskFuel (fun _ mem => mem = μ))
    (hMaskPtr : μ (ctx+2) = (maskCtx : ℤ))
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hNormal : OracleWalshInitializedRange r normal cols)
    (hOpposite : OracleWalshInitializedRange r opposite cols)
    (hWeights : OracleWalshInitializedRange r powers ((cols+1 : ℕ) : ℤ))
    (hReaderContext : OracleWalshInitializedRange r ctx 43)
    (hMaskContext : OracleWalshInitializedRange r maskCtx 5)
    (hKeys : OracleWalshInitializedRange r keys count)
    (hPayload : OracleWalshInitializedRange r payload count)
    (hPowers : OracleWalshInitializedRange r maskPowers levels)
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < levels → 0 < μ ((maskPowers : ℤ)+i).toNat)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t)
    (hGuardSpec : Meets lim P pGood (d+1) [normal,cols,ctx] μ guardFuel (fun ret _ => ret = 1 → accepted))
    (hPhysical : ∀ after work ready,
      accepted → r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t r final := by
  refine oracleLightWalshGlobalOperand_fromAcceptedLoadedLookups_initialized accepted hCount hGood hMask hRead hLookup
    hNormal hOpposite (by simp [frame]) (by simpa [frame,Nat.cast_add] using hWeights) hReaderContext h ?_ (by simpa [frame] using hGuardSpec) ?_
  · intro mem after work hMem hRun
    subst mem
    have hAddr : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr,hMaskPtr] at hRun ⊢
    have hTrack := oracleLightWalshGlobalGoodCatalog_fromInput_initialized hk hf hl hs hKeySpec hMaskFields
      hNormal hMaskContext hKeys hPayload hPowers hPowerValues hRun
    obtain ⟨_,hCode,hEnds⟩ := hMaskSpec
    rw [hMask,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ref,_,hRef,_,hPreserve⟩ := hEnds
    obtain ⟨he,_⟩ := oracleNativeExec_unique hRef hRun
    rw [he] at hPreserve
    exact ⟨r,hTrack,hPreserve⟩
  · intro mem after work ready hAccepted hKeep hMem
    subst mem
    dsimp only
    intro hExec
    have hAddr (i : ℕ) : ((ctx : ℤ)+(i : ℤ)).toNat = ctx+i := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr] at hExec ⊢
    exact hPhysical after work ready hAccepted hKeep hExec


theorem oracleLightWalshWeightedRequest_fixedPhase_fromAccepted_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked pKey
      normal opposite cols powers ctx maskCtx keyFuel guardFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (accepted : Prop)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hMask : P[pMask]? = some (walshFixedPhaseMaskRankBody pKey))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hKeySpec : Meets lim P pKey (d+3) [normal,cols] μ keyFuel (fun _ mem => mem = μ))
    (hMaskPtr : μ (ctx+2) = (maskCtx : ℤ))
    (hNormal : OracleWalshInitializedRange r normal cols)
    (hOpposite : OracleWalshInitializedRange r opposite cols)
    (hWeights : OracleWalshInitializedRange r powers ((cols+1 : ℕ) : ℤ))
    (hReaderContext : OracleWalshInitializedRange r ctx 43)
    (hMaskContext : OracleWalshInitializedRange r maskCtx 2)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t)
    (hGuardSpec : Meets lim P pGood (d+1) [normal,cols,ctx] μ guardFuel (fun ret _ => ret = 1 → accepted))
    (hPhysical : ∀ after work ready,
      accepted → r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalContextArgs normal opposite right (fun i => μ (ctx+i))),μ⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,cols,walshLocatorBitWord right,run,powers,ctx],μ⟩ out t r final := by
  refine oracleLightWalshGlobalOperand_fromAcceptedLoadedLookups_initialized accepted hCount hGood hMask hRead hLookup
    hNormal hOpposite (by simp [frame]) (by simpa [frame,Nat.cast_add] using hWeights) hReaderContext h ?_ (by simpa [frame] using hGuardSpec) ?_
  · intro mem after work hMem hRun
    subst mem
    have hAddr : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr,hMaskPtr] at hRun ⊢
    obtain ⟨hTrack,hPreserve⟩ := oracleLightWalshFixedPhaseMaskRank_initialized hk
      (by simpa [frame] using hNormal) (by simpa [frame] using hMaskContext) hRun (by
        intro target time hKeyRun
        obtain ⟨_,hCode,hEnds⟩ := hKeySpec
        rw [hk,Option.some.injEq] at hCode
        cases hCode
        obtain ⟨ref,_,hRef,_,hMem⟩ := hEnds
        have hKeyRun' : Exec lim P (d+3) walshPrivateMaskKeyBody
            ⟨frame [normal,cols],μ⟩ target time := by
          simpa [frame] using hKeyRun
        rw [(oracleNativeExec_unique hRef hKeyRun').1] at hMem
        exact hMem)
    exact ⟨r,hTrack,hPreserve⟩
  · intro mem after work ready hAccepted hKeep hMem
    subst mem
    dsimp only
    intro hExec
    have hAddr (i : ℕ) : ((ctx : ℤ)+(i : ℤ)).toNat = ctx+i := by omega
    simp only [frame,List.getD_cons_zero,List.getD_cons_succ,hAddr] at hExec ⊢
    exact hPhysical after work ready hAccepted hKeep hExec


/-- The Cartesian request passes its two generated selector words to the
actual regional crop/weighted-reader call without replacing the word buffers. -/
theorem oracleLightSelectorLowCartesianOperand_initialized
    {lim : Limits} {P : Program} {d t pWords pRead : ℕ} {a b : State} {r : Set ℤ}
    {words read : Stmt}
    (hWords : P[pWords]? = some words) (hRead : P[pRead]? = some read)
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead) a b t)
    (hProduce : ∀ mem work,
      Exec lim P (d+1) words ⟨frame ((List.range 13).map a.loc),a.mem⟩ mem work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) words
        ⟨frame ((List.range 13).map a.loc),a.mem⟩ mem work r ready ∧
        OracleWalshInitializedRange ready (a.loc 13) (a.loc 11) ∧
        OracleWalshInitializedRange ready (a.loc 14) (a.loc 11))
    (hConsume : ∀ produced out tp work ready,
      Exec lim P (d+1) words ⟨frame ((List.range 13).map a.loc),a.mem⟩ produced tp →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 13) (a.loc 11) →
      OracleWalshInitializedRange ready (a.loc 14) (a.loc 11) →
      Exec lim P (d+1) read
        ⟨frame [a.loc 13,a.loc 14,a.loc 11,a.loc 15,a.loc 16,a.loc 17,a.loc 18],produced.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame [a.loc 13,a.loc 14,a.loc 11,a.loc 15,a.loc 16,a.loc 17,a.loc 18],produced.mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead) a b t r final := by
  unfold selectorLowCartesianOperandBody at h ⊢
  cases h with
  | seq hProd hReadCall =>
    cases hProd with
    | @call _ _ produced _ _ _ _ tp hSafe hCode hDepth hRun =>
      rw [hWords,Option.some.injEq] at hCode
      cases hCode
      have hRun' : Exec lim P (d+1) words ⟨frame ((List.range 13).map a.loc),a.mem⟩ produced tp := hRun
      obtain ⟨ready,hTracked,hNormal,hOpposite⟩ := hProduce produced tp hRun'
      cases hReadCall with
      | @call _ _ target _ _ _ _ work hSafe' hCode' hDepth' hExec =>
        rw [hRead,Option.some.injEq] at hCode'
        cases hCode'
        obtain ⟨final,hFinal⟩ := hConsume produced target tp work ready hRun'
          hTracked.keeps hNormal hOpposite (by simpa [Expr.val,Function.update_of_ne] using hExec)
        exact ⟨final,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hWords hDepth hTracked)
          (.call hSafe' (by simp [OracleNativeExpressionReads]) hRead hDepth'
            (by simpa [Expr.val,Function.update_of_ne] using hFinal))⟩

/-- The cropped reader first checks the two initialized crop-record fields,
and only an actual accepting caps result enters the weighted reader. -/
theorem oracleLightSelectorLowRegionalCroppedOperand_initialized
    {lim : Limits} {P : Program} {d t pCaps pRead : ℕ} {a b : State} {r : Set ℤ}
    {caps read : Stmt}
    (hCaps : P[pCaps]? = some caps) (hRead : P[pRead]? = some read)
    (hCount : a.loc 6+43 ∈ r) (hRows : a.loc 6+44 ∈ r)
    (h : Exec lim P d (selectorLowRegionalCroppedOperandBody pCaps pRead) a b t)
    (hCheck : ∀ result work,
      Exec lim P (d+1) caps ⟨frame [a.loc 0,a.loc 1,a.mem (a.loc 6+43).toNat,
        a.loc 2,a.mem (a.loc 6+44).toNat],a.mem⟩ result work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) caps
        ⟨frame [a.loc 0,a.loc 1,a.mem (a.loc 6+43).toNat,
          a.loc 2,a.mem (a.loc 6+44).toNat],a.mem⟩ result work r ready)
    (hLookup : ∀ result out tc work ready,
      Exec lim P (d+1) caps ⟨frame [a.loc 0,a.loc 1,a.mem (a.loc 6+43).toNat,
        a.loc 2,a.mem (a.loc 6+44).toNat],a.mem⟩ result tc →
      result.loc 0 = 1 → r ⊆ ready →
      Exec lim P (d+1) read ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],result.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],result.mem⟩ out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRegionalCroppedOperandBody pCaps pRead) a b t r final := by
  unfold selectorLowRegionalCroppedOperandBody at h ⊢
  cases h with
  | seq hCap hTail =>
    cases hCap with
    | @call _ _ result _ _ _ _ tc hSafe hCode hDepth hRun =>
      rw [hCaps,Option.some.injEq] at hCode
      cases hCode
      obtain ⟨next,hTrack⟩ := hCheck result tc hRun
      have hReads : ∀ e ∈ [v 0,v 1,M (v 6 +' k 43),v 2,M (v 6 +' k 44)],
          OracleNativeExpressionReads a r e := by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl
        all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,hCount,hRows]
      cases hTail with
      | iteFalse hs hc hSet =>
        cases hSet with | set hSet => exact ⟨next,.seq (.call hSafe hReads hCaps hDepth hTrack)
          (.iteFalse hs hc (by trivial) (.set hSet (by trivial)))⟩
      | iteTrue hs hc hCall =>
        have hYes : result.loc 0 = 1 := by simpa [Cond.Holds,Expr.val] using hc
        cases hCall with
        | @call _ _ target _ _ _ _ work hSafe' hCode' hDepth' hExec =>
          rw [hRead,Option.some.injEq] at hCode'
          cases hCode'
          have hExec' : Exec lim P (d+1) read ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],result.mem⟩ target work := by
            simpa [Expr.val,Function.update_of_ne] using hExec
          obtain ⟨final,hFinal⟩ := hLookup result target tc work next hRun hYes hTrack.keeps hExec'
          exact ⟨final,.seq (.call hSafe hReads hCaps hDepth hTrack)
            (.iteTrue hs hc (by trivial) (.call hSafe' (by simp [OracleNativeExpressionReads]) hRead hDepth'
              (by simpa [Expr.val,Function.update_of_ne] using hFinal)))⟩

end APSPResearch

end

/-! ### merged from `OracleLightRegionalInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def regionalRound : Stmt :=
  .ite (M (v 1 +' v 5) =' k 1)
    (.ite (M (v 0 +' v 5) =' v 3) (.set 4 (v 4 +' k 1)) .skip)
    .skip

private theorem regionalRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d regionalRound a b t)
    (hMask : a.loc 1+a.loc 5 ∈ r) (hWord : a.loc 0+a.loc 5 ∈ r) :
    OracleNativeInitializedExec lim P d regionalRound a b t r r ∧
      ∀ i ≠ 4, b.loc i = a.loc i := by
  unfold regionalRound at h ⊢
  have hm : OracleNativeConditionReads a r (M (v 1 +' v 5) =' k 1) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval]
  have hw : OracleNativeConditionReads a r (M (v 0 +' v 5) =' v 3) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval]
  cases h with
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc hm .skip, fun _ _ => rfl⟩
  | iteTrue hs hc hInner =>
    cases hInner with
    | iteFalse hs' hc' hSkip =>
      cases hSkip
      exact ⟨.iteTrue hs hc hm (.iteFalse hs' hc' hw .skip),fun _ _ => rfl⟩
    | iteTrue hs' hc' hSet =>
      cases hSet with
      | set hSafe =>
        exact ⟨.iteTrue hs hc hm (.iteTrue hs' hc' hw (.set hSafe ⟨trivial,trivial⟩)),
          fun i hi => Function.update_of_ne hi ..⟩

private theorem regionalLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State} {r : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.seq regionalRound (.set 5 (v 5 +' k 1))))
    (hStart : 0 ≤ a.loc 5)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1+i ∈ r ∧ a.loc 0+i ∈ r) :
    OracleNativeInitializedExec lim P d s a b t r r := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc ⟨trivial,trivial⟩
  | @whileTrue _ beg mid _ _ _ _ _ hs hc hRound hTail _ ihTail =>
    cases hCode
    have hlt : beg.loc 5 < beg.loc 2 := hc
    obtain ⟨hm,hw⟩ := hReady _ hStart hlt
    cases hRound with
    | seq hRound hInc =>
      obtain ⟨hRound',hLoc⟩ := regionalRound_initialized hRound hm hw
      cases hInc with
      | set hSafe =>
        refine .whileTrue hs hc ⟨trivial,trivial⟩ (.seq hRound' (.set hSafe ⟨trivial,trivial⟩)) (ihTail rfl ?_ ?_)
        · simp [Expr.val,Op.eval,hLoc 5 (by decide)]
          omega
        · intro i hi hEnd
          simpa [Function.update_of_ne,hLoc 0 (by decide),hLoc 1 (by decide)] using
            hReady i hi (by simpa [Function.update_of_ne,hLoc 2 (by decide)] using hEnd)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every regional scan read comes from the loaded symbol and region columns.
The calculation leaves the initialization set intact. -/
theorem walshRegionalCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshRegionalCountBody a b t)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1+i ∈ r ∧ a.loc 0+i ∈ r) :
    OracleNativeInitializedExec lim P d walshRegionalCountBody a b t r r := by
  unfold walshRegionalCountBody Stmt.for at h ⊢
  cases h with
  | seq hFor hOut =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hSafe =>
        cases hOut with
        | set hOut =>
          refine .seq (.seq (.set hSafe trivial)
            (regionalLoop_initialized hLoop rfl (by simp [Expr.val]) ?_)) (.set hOut trivial)
          intro i hi hEnd
          simpa [Function.update_of_ne] using hReady i hi (by simpa [Function.update_of_ne] using hEnd)
private theorem regionalCountCall_initialized
    {lim : Limits} {P : Program} {d t p ptr symbol dst : ℕ} {a b : State} {r : Set ℤ}
    (he : P[p]? = some walshRegionalCountBody)
    (h : Exec lim P d (.call p [v ptr,v 2,v 3,k symbol] dst) a b t)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 → a.loc 2+i ∈ r ∧ a.loc ptr+i ∈ r) :
    OracleNativeInitializedExec lim P d (.call p [v ptr,v 2,v 3,k symbol] dst) a b t r r ∧
      ∀ i ≠ dst, b.loc i = a.loc i := by
  cases h with
  | call hs he' hd hCall =>
    rw [he,Option.some.injEq] at he'
    subst_vars
    refine ⟨.call hs (by simp [OracleNativeExpressionReads]) he hd
      (walshRegionalCount_initialized hCall ?_),fun i hi => Function.update_of_ne hi ..⟩
    intro i hi hEnd
    exact hReady i hi hEnd

/-- Both authenticated rare-count calls read only the two input label
columns and their shared region mask. The cap checks use registers only. -/
theorem walshRegionalCap_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {a b : State} {r : Set ℤ}
    (he : P[p]? = some walshRegionalCountBody)
    (h : Exec lim P d (walshRegionalCapBody p) a b t)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      a.loc 2+i ∈ r ∧ a.loc 0+i ∈ r ∧ a.loc 1+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (walshRegionalCapBody p) a b t r r' := by
  unfold walshRegionalCapBody at h ⊢
  cases h with
  | seq hNormal hRest =>
    cases hRest with
    | seq hOpposite hCheck =>
      obtain ⟨hNormal',hLoc⟩ := regionalCountCall_initialized (r := r) he hNormal fun i hi hEnd =>
        ⟨(hReady i hi hEnd).1,(hReady i hi hEnd).2.1⟩
      obtain ⟨hOpposite',_⟩ := regionalCountCall_initialized he hOpposite (r := r) (by
        intro i hi hEnd
        simp only [hLoc 2 (by decide),hLoc 1 (by decide)] at *
        exact ⟨(hReady i hi (by rwa [hLoc 3 (by decide)] at hEnd)).1,
          (hReady i hi (by rwa [hLoc 3 (by decide)] at hEnd)).2.2⟩)
      obtain ⟨r',hCheck'⟩ := oracleNativeInitializedExec_of_noHeapReads
        (allowed := fun _ => false) hCheck (by simp) (by decide) r
      exact ⟨r', .seq hNormal' (.seq hOpposite' hCheck')⟩

end APSPResearch

end

/-! ### merged from `OracleLightRegionalCropInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightRegionalCapsRound (pCap : ℕ) : Stmt :=
  .call pCap [v 0,v 1,M (v 4 +' k 3 *' v 7),v 3,
      M (v 4 +' k 3 *' v 7 +' k 1),M (v 4 +' k 3 *' v 7 +' k 2)] 6 ;;
  .set 5 (v 5 *' v 6) ;;
  .set 6 (k 0)

private theorem oracleLightRegionalCapsLoop_initialized
    {lim : Limits} {P : Program} {d t pCap pCount : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 7 <' v 2) (oracleLightRegionalCapsRound pCap ;; .set 7 (v 7 +' k 1)))
    (hRows : OracleWalshInitializedRange r (a.loc 4) (3*a.loc 2))
    (hNormal : OracleWalshInitializedRange r (a.loc 0) (a.loc 3))
    (hOpposite : OracleWalshInitializedRange r (a.loc 1) (a.loc 3))
    (hMask : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 →
      OracleWalshInitializedRange r (a.mem (a.loc 4+3*i).toNat) (a.loc 3))
    (hStart : 0 ≤ a.loc 7)
    (hFrame : ∀ (mem : ℕ → ℤ) (i : ℤ) (out : State) (work : ℕ),
      0 ≤ i → i < a.loc 2 → mem = a.mem →
      Exec lim P (d+1) (walshRegionalCapBody pCount)
        ⟨frame [a.loc 0,a.loc 1,mem (a.loc 4+3*i).toNat,a.loc 3,
          mem (a.loc 4+3*i+1).toNat,mem (a.loc 4+3*i+2).toNat],mem⟩ out work →
      out.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d body a b t r final ∧ b.mem = a.mem := by
  induction h generalizing r with
  | whileFalse hs hc => cases hBody; exact ⟨r,.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c stmt k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      unfold oracleLightRegionalCapsRound at hCore
      cases hCore with
      | seq hCall hTail =>
        have hC (j : ℕ) (hj : j ≠ 6) :=
          hCall.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
        cases hCall with
        | call hSafe hCode hDepth hRun =>
          rw [hCap,Option.some.injEq] at hCode
          cases hCode
          have hi : before.loc 7 < before.loc 2 := hc
          have hR0 := hRows (3*before.loc 7) (by omega) (by omega)
          have hR1 := hRows (3*before.loc 7+1) (by omega) (by omega)
          have hR2 := hRows (3*before.loc 7+2) (by omega) (by omega)
          obtain ⟨live,hCap'⟩ := walshRegionalCap_initialized hCount hRun (r := r) (by
            intro i hi0 hi'
            have hiLen : i < before.loc 3 := hi'
            exact ⟨hMask _ hStart hi i hi0 hiLen,hNormal i hi0 hiLen,hOpposite i hi0 hiLen⟩)
          have hMem := hFrame before.mem (before.loc 7) _ _ hStart hi rfl hRun
          cases hTail with
          | seq hMul hZero =>
            cases hMul with
            | set hMulSafe =>
              cases hZero with
              | set hZeroSafe =>
                cases hInc with
                | set hIncSafe =>
                  obtain ⟨final,hLoop,hLoopMem⟩ := ih rfl
                    (by simpa [Function.update_of_ne,hC 4 (by decide),hC 2 (by decide)] using hRows.mono hCap'.keeps)
                    (by simpa [Function.update_of_ne,hC 0 (by decide),hC 3 (by decide)] using hNormal.mono hCap'.keeps)
                    (by simpa [Function.update_of_ne,hC 1 (by decide),hC 3 (by decide)] using hOpposite.mono hCap'.keeps)
                    (by
                      intro i h0 h1
                      have h1' : i < before.loc 2 := by simpa [Function.update_of_ne,hC 2 (by decide)] using h1
                      simpa [Function.update_of_ne,hC 4 (by decide),hC 3 (by decide),hMem] using
                        (hMask i h0 h1').mono hCap'.keeps)
                    (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
                    (by
                      intro mem i out work h0 h1 hm hExec
                      simp [Function.update_of_ne,hMem] at h1 hm hExec
                      exact hFrame mem i out work h0 h1 hm hExec)
                  refine ⟨final,.whileTrue hs hc (by trivial) (.seq (.seq (.call hSafe ?_ hCap hDepth hCap')
                    (.seq (.set hMulSafe (by trivial)) (.set hZeroSafe (by trivial)))) (.set hIncSafe (by trivial)))
                    hLoop,hLoopMem.trans hMem⟩
                  intro e he
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
                  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
                    simp [OracleNativeExpressionReads,Expr.val,Op.eval,hR0,add_assoc,hR1,hR2]
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The actual regional caps loop follows the stored mask pointers and
uses the existing cap call's memory frame between consecutive regions. -/
theorem oracleLightSelectorLowRegionalCaps_initialized
    {lim : Limits} {P : Program} {d t pCap pCount normal opposite count len rows : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (mask capN capO : ℕ → ℕ)
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hRows : OracleWalshInitializedRange r rows ((3*count : ℕ) : ℤ))
    (hNormal : OracleWalshInitializedRange r normal len)
    (hOpposite : OracleWalshInitializedRange r opposite len)
    (hMask : ∀ i < count, OracleWalshInitializedRange r (mask i) len)
    (hRecords : ∀ i < count, Seg μ (rows+3*i) [mask i,capN i,capO i])
    (hSpec : ∀ i < count, ∃ fuel, Meets lim P pCap (d+1)
      [normal,opposite,mask i,len,capN i,capO i] μ fuel (fun _ out => out = μ))
    (h : Exec lim P d (selectorLowRegionalCapsBody pCap) ⟨frame [normal,opposite,count,len,rows],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRegionalCapsBody pCap)
      ⟨frame [normal,opposite,count,len,rows],μ⟩ out t r final ∧ out.mem = μ := by
  have hFields (i : ℤ) (hlo : 0 ≤ i) (hhi : i < (count : ℤ)) :
      μ ((rows : ℤ)+3*i).toNat = (mask i.toNat : ℤ) ∧
      μ ((rows : ℤ)+3*i+1).toNat = (capN i.toNat : ℤ) ∧
      μ ((rows : ℤ)+3*i+2).toNat = (capO i.toNat : ℤ) := by
    have hi : i.toNat < count := by omega
    have hC (j : ℕ) : ((rows : ℤ)+3*i+j).toNat = rows+3*i.toNat+j := by omega
    have h0 : μ (((rows : ℤ)+3*i)).toNat = mask i.toNat := by
      have hr : μ (rows+3*i.toNat+0) = (mask i.toNat : ℤ) :=
        hRecords _ hi 0 (by change 0 < 3; decide)
      rw [show ((rows : ℤ)+3*i).toNat = rows+3*i.toNat+0 by omega]
      exact hr
    exact ⟨h0,(congrArg μ (hC 1)).trans (hRecords _ hi 1 (by change 1 < 3; decide)),
      (congrArg μ (hC 2)).trans (hRecords _ hi 2 (by change 2 < 3; decide))⟩
  unfold selectorLowRegionalCapsBody at h ⊢
  cases h with
  | seq hConst hTail =>
    cases hConst with
    | set hSafe =>
      cases hTail with
      | seq hFor hRet =>
        cases hFor with
        | seq hInit hLoop =>
          cases hInit with
          | set hInitSafe =>
            obtain ⟨final,hTrack,hMem⟩ := oracleLightRegionalCapsLoop_initialized hCap hCount hLoop rfl
              (by simpa [Function.update_of_ne,frame] using hRows)
              (by simpa [Function.update_of_ne,frame] using hNormal)
              (by simpa [Function.update_of_ne,frame] using hOpposite)
              (by
                intro i hlo hhi
                have hhi' : i < (count : ℤ) := by simpa [Function.update_of_ne,frame] using hhi
                simpa [Function.update_of_ne,frame,(hFields i hlo hhi').1] using hMask i.toNat (by omega))
              (by simp [Expr.val])
              (by
                intro mem i after work hlo hhi heq hExec
                subst mem
                have hhi' : i < (count : ℤ) := by simpa [Function.update_of_ne,frame] using hhi
                obtain ⟨base,hN,hO⟩ := hFields i hlo hhi'
                have hRun : Exec lim P (d+1) (walshRegionalCapBody pCount)
                    ⟨frame [normal,opposite,mask i.toNat,len,capN i.toNat,capO i.toNat],μ⟩ after work := by
                  simpa [Function.update_of_ne,frame,base,hN,hO] using hExec
                obtain ⟨_,_,hCode,hEnds⟩ := hSpec i.toNat (by omega)
                rw [hCap,Option.some.injEq] at hCode
                cases hCode
                obtain ⟨ref,_,hRef,_,hPost⟩ := hEnds
                obtain ⟨he,_⟩ := oracleNativeExec_unique hRef hRun
                rw [he] at hPost
                exact hPost)
            cases hRet with
            | set hRetSafe =>
              exact ⟨final,.seq (.set hSafe (by trivial))
                (.seq (.seq (.set hInitSafe (by trivial)) hTrack) (.set hRetSafe (by trivial))),hMem⟩


/-- Discharge the actual crop controller's regional caps callback. The
weighted reader is reached only on acceptance and sees the original
request memory preserved by the caps loop. -/
theorem oracleLightSelectorLowRegionalCroppedOperand_fromCaps_initialized
    {lim : Limits} {P : Program} {d t pCaps pCap pCount pRead normal opposite count len rows
      powers ctx : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {side run : ℤ} {read : Stmt}
    (mask capN capO : ℕ → ℕ)
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hRead : P[pRead]? = some read)
    (hRows : OracleWalshInitializedRange r rows ((3*count : ℕ) : ℤ))
    (hNormal : OracleWalshInitializedRange r normal len)
    (hOpposite : OracleWalshInitializedRange r opposite len)
    (hMask : ∀ i < count, OracleWalshInitializedRange r (mask i) len)
    (hRecords : ∀ i < count, Seg μ (rows+3*i) [mask i,capN i,capO i])
    (hSpec : ∀ i < count, ∃ fuel, Meets lim P pCap (d+2)
      [normal,opposite,mask i,len,capN i,capO i] μ fuel (fun _ out => out = μ))
    (hCtx : OracleWalshInitializedRange r ctx 45)
    (hCountField : μ (ctx+43) = (count : ℤ))
    (hRowsField : μ (ctx+44) = (rows : ℤ))
    (h : Exec lim P d (selectorLowRegionalCroppedOperandBody pCaps pRead)
      ⟨frame [normal,opposite,len,side,run,powers,ctx],μ⟩ out t)
    (hWeighted : ∀ target work ready, r ⊆ ready →
      Exec lim P (d+1) read ⟨frame [normal,opposite,len,side,run,powers,ctx],μ⟩ target work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) read
        ⟨frame [normal,opposite,len,side,run,powers,ctx],μ⟩ target work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRegionalCroppedOperandBody pCaps pRead)
      ⟨frame [normal,opposite,len,side,run,powers,ctx],μ⟩ out t r final := by
  have hAddr43 : ((ctx : ℤ)+43).toNat = ctx+43 := by omega
  have hAddr44 : ((ctx : ℤ)+44).toNat = ctx+44 := by omega
  refine oracleLightSelectorLowRegionalCroppedOperand_initialized hCaps hRead
    (hCtx 43 (by decide) (by decide)) (hCtx 44 (by decide) (by decide)) h ?_ ?_
  · intro result work hRun
    have hRun' : Exec lim P (d+1) (selectorLowRegionalCapsBody pCap)
        ⟨frame [normal,opposite,count,len,rows],μ⟩ result work := by
      simpa [frame,hAddr43,hAddr44,hCountField,hRowsField] using hRun
    obtain ⟨ready,hTrack,_⟩ := oracleLightSelectorLowRegionalCaps_initialized mask capN capO
      hCap hCount hRows hNormal hOpposite hMask hRecords hSpec hRun'
    exact ⟨ready,by simpa [frame,hAddr43,hAddr44,hCountField,hRowsField] using hTrack⟩
  · intro result target tc work ready hRun _ hKeep hReadRun
    have hRun' : Exec lim P (d+1) (selectorLowRegionalCapsBody pCap)
        ⟨frame [normal,opposite,count,len,rows],μ⟩ result tc := by
      simpa [frame,hAddr43,hAddr44,hCountField,hRowsField] using hRun
    obtain ⟨_,_,hMem⟩ := oracleLightSelectorLowRegionalCaps_initialized mask capN capO
      hCap hCount hRows hNormal hOpposite hMask hRecords hSpec hRun'
    obtain ⟨final,hTrack⟩ := hWeighted target work ready hKeep (by simpa [frame,hMem] using hReadRun)
    exact ⟨final,by simpa [frame,hMem] using hTrack⟩

end APSPResearch

end

/-! ### merged from `OracleLightCartesianWordsInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Track the native Cartesian rank packer. The actual remainder write
authenticates the second rank's scratch load. -/
theorem oracleLightSelectorLowCartesianPack_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ} {a b : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 6) (a.loc 7))
    (h : Exec lim P d (selectorLowCartesianPackBody pDiv) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCartesianPackBody pDiv) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 8) 2 := by
  unfold selectorLowCartesianPackBody at h ⊢
  cases h with
  | @seq _ _ mid _ _ _ _ _ hCall hTail =>
    have hLoc := hCall.loc_eq_of_notMem_assigns (y := 8) (by simp [Stmt.assigns])
    obtain ⟨r1,hCall',hScratch⟩ := oracleLightSelectorNatDivmodCall_initialized hDiv hm hq
      (by simp [OracleNativeExpressionReads]) hPowers rfl rfl hCall
    have hScratch' : mid.loc 8+1 ∈ r1 := by simpa [frame,Expr.val,Op.eval,hLoc] using hScratch
    cases hTail with
    | seq hFirst hTail =>
      cases hFirst with
      | store ha hv hd =>
        cases hTail with
        | seq hSecond hRet =>
          cases hSecond with
          | store ha' hv' hd' =>
            cases hRet with
            | set hRet =>
              refine ⟨_,.seq hCall' (.seq (.store ha hv hd (by trivial) (by trivial))
                (.seq (.store ha' hv' hd' (by trivial) ?_) (.set hRet (by trivial)))),?_⟩
              · simp [OracleNativeExpressionReads,Expr.val,Op.eval,hScratch']
              · intro j hj hj'
                have hj0 : j = 0 ∨ j = 1 := by omega
                rcases hj0 with rfl|rfl <;> simp [Expr.val,Op.eval,hLoc]

private def oracleLightRadixUnpackRound (pDiv : ℕ) : Stmt :=
  .set 8 (v 6 -' k 1 -' v 7) ;;
  .call pDiv [v 0,v 1,v 2,v 3,v 4,v 5 +' v 8] 0

private theorem oracleLightRadixUnpackLoop_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 7 <' v 6) (oracleLightRadixUnpackRound pDiv ;; .set 7 (v 7 +' k 1)))
    (hPowers : OracleWalshInitializedRange r (a.loc 3) (a.loc 4))
    (hStart : 0 ≤ a.loc 7)
    (hSuffix : ∀ j : ℤ, 0 ≤ j → j < a.loc 6 → a.loc 6-a.loc 7 ≤ j → a.loc 5+j ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d body a b t r r' ∧
      OracleWalshInitializedRange r' (a.loc 5) (a.loc 6) := by
  induction h generalizing r with
  | whileFalse hs hc =>
    cases hBody
    simp only [Cond.Holds,Expr.val] at hc
    exact ⟨r,.whileFalse hs hc (by trivial),fun j hj hj' => hSuffix j hj hj' (by omega)⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      unfold oracleLightRadixUnpackRound at hCore
      cases hCore with
      | seq hOffset hCall =>
        have hLoc (j : ℕ) (hj : j ≠ 0) :=
          hCall.loc_eq_of_notMem_assigns (y := j) (by simpa [Stmt.assigns] using hj)
        cases hOffset with
        | set hOffsetSafe =>
          obtain ⟨r1,hCall',hCell⟩ := oracleLightSelectorNatDivmodCall_initialized hDiv hm hq
            (by simp [OracleNativeExpressionReads]) hPowers rfl rfl hCall
          have hOneCell : before.loc 5+(before.loc 6-1-before.loc 7) ∈ r1 := by
            simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hCell
          have hLT : before.loc 7 < before.loc 6 := hc
          cases hInc with
          | set hIncSafe =>
            obtain ⟨final,hLoop,hRows⟩ := ih rfl
              (by simpa [Function.update_of_ne,hLoc 3 (by decide),hLoc 4 (by decide)] using hPowers.mono hCall'.keeps)
              (by simp [Expr.val,Op.eval,Function.update_of_ne,hLoc 7 (by decide)]; omega)
              (by
                intro j hj hlo hsuf
                simp [Expr.val,Op.eval,Function.update_of_ne,hLoc 5 (by decide),hLoc 6 (by decide),
                  hLoc 7 (by decide)] at hlo hsuf ⊢
                by_cases hEq : j = before.loc 6-1-before.loc 7
                · rwa [hEq]
                · exact hCall'.keeps (hSuffix j hj hlo (by omega)))
            exact ⟨final,.whileTrue hs hc (by trivial)
              (.seq (.seq (.set hOffsetSafe (by trivial)) hCall') (.set hIncSafe (by trivial))) hLoop,
              by simpa [Function.update_of_ne,hLoc 5 (by decide),hLoc 6 (by decide)] using hRows⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The radix decoder initializes the full logical word in decreasing
coordinate order. The induction tracks the suffix actually produced so far. -/
theorem oracleLightSelectorLowRadixUnpack_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ} {a b : State} {r : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 3) (a.loc 4))
    (h : Exec lim P d (selectorLowRadixUnpackBody pDiv) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRadixUnpackBody pDiv) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 5) (a.loc 6) := by
  unfold selectorLowRadixUnpackBody at h ⊢
  cases h with
  | seq hFor hRet =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hSafe =>
        obtain ⟨final,hLoop',hRows⟩ := oracleLightRadixUnpackLoop_initialized hDiv hm hq hLoop rfl
          (by simpa [Function.update_of_ne] using hPowers) (by simp [Expr.val])
          (by intro j hj hj' hjs; simp [Expr.val,Function.update_of_ne] at hj' hjs; omega)
        cases hRet with
        | set hRetSafe =>
          exact ⟨final,.seq (.seq (.set hSafe (by trivial)) hLoop') (.set hRetSafe (by trivial)),
            by simpa [Function.update_of_ne] using hRows⟩


/-- Track the physical scatter job. Its two table-indirect destination
addresses are the actual locator values, with both source cells live. -/
theorem oracleLightSelectorLowCartesianRawScatterJob_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCtx : OracleWalshInitializedRange r (a.loc 0) 6)
    (hSourceN : a.mem (a.loc 0).toNat+a.loc 1 ∈ r)
    (hSourceO : a.mem (a.loc 0+1).toNat+a.loc 1 ∈ r)
    (hLocatorN : a.mem (a.loc 0+2).toNat+a.loc 1 ∈ r)
    (hLocatorO : a.mem (a.loc 0+3).toNat+a.loc 1 ∈ r)
    (h : Exec lim P d selectorLowCartesianRawScatterJob a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowCartesianRawScatterJob a b t r ready ∧
      a.mem (a.loc 0+4).toNat + a.mem (a.mem (a.loc 0+2).toNat+a.loc 1).toNat ∈ ready ∧
      a.mem (a.loc 0+5).toNat + a.mem (a.mem (a.loc 0+3).toNat+a.loc 1).toNat ∈ ready := by
  unfold selectorLowCartesianRawScatterJob at h ⊢
  cases h with | seq hN h =>
  cases hN with | set hN =>
  cases h with | seq hO h =>
  cases hO with | set hO =>
  cases h with | seq hLN h =>
  cases hLN with | set hLN =>
  cases h with | seq hLO h =>
  cases hLO with | set hLO =>
  cases h with | seq hDN h =>
  cases hDN with | set hDN =>
  cases h with | seq hDO h =>
  cases hDO with | set hDO =>
  cases h with | seq hFirst h =>
  cases hFirst with | store hAN hVN hFitN =>
  cases h with | seq hSecond hRet =>
  cases hSecond with | store hAO hVO hFitO =>
  cases hRet with | set hRet =>
  have h0 : a.loc 0 ∈ r := by simpa using hCtx 0 (by decide) (by decide)
  have h1 := hCtx 1 (by decide) (by decide)
  have h2 := hCtx 2 (by decide) (by decide)
  have h3 := hCtx 3 (by decide) (by decide)
  have h4 := hCtx 4 (by decide) (by decide)
  have h5 := hCtx 5 (by decide) (by decide)
  let dstN := a.mem (a.loc 0+4).toNat + a.mem (a.mem (a.loc 0+2).toNat+a.loc 1).toNat
  let dstO := a.mem (a.loc 0+5).toNat + a.mem (a.mem (a.loc 0+3).toNat+a.loc 1).toNat
  refine ⟨insert dstO (insert dstN r),?_,?_⟩
  · refine .seq (.set hN ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,h0]
    refine .seq (.set hO ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,h1,Function.update_of_ne]
    refine .seq (.set hLN ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,h2,Function.update_of_ne]
    refine .seq (.set hLO ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,h3,Function.update_of_ne]
    refine .seq (.set hDN ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,h4,hLocatorN,Function.update_of_ne]
    refine .seq (.set hDO ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,h5,hLocatorO,Function.update_of_ne]
    refine .seq (.store hAN hVN hFitN (by trivial) ?_) ?_
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,hSourceN,Function.update_of_ne]
    refine .seq (.store hAO hVO hFitO (by trivial) ?_) (.set hRet (by trivial))
    apply And.intro trivial
    apply Set.mem_insert_of_mem
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hSourceO
  · exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),Set.mem_insert _ _⟩


/-- After the two actual radix unpacks, the scatter receives both
initialized logical words and forwards initialized physical words. -/
theorem oracleLightSelectorLowCartesianUnpackScatter_initialized
    {lim : Limits} {P : Program} {d t pUnpack pScatter pDiv pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ} {scatter : Stmt} {dstN dstO : ℤ}
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDiv))
    (hScatter : P[pScatter]? = some scatter)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 3) (a.loc 4))
    (h : Exec lim P d (selectorLowCartesianUnpackScatterBody pUnpack pScatter) a b t)
    (hScatterRun : ∀ (first second : State) out normalTime oppositeTime work ready,
      Exec lim P (d+1) (selectorLowRadixUnpackBody pDiv)
        ⟨frame [a.loc 0,4,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 7],a.mem⟩ first normalTime →
      Exec lim P (d+1) (selectorLowRadixUnpackBody pDiv)
        ⟨frame [a.loc 1,3,a.loc 2,a.loc 3,a.loc 4,a.loc 6,a.loc 7],first.mem⟩ second oppositeTime →
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 5) (a.loc 7) →
      OracleWalshInitializedRange ready (a.loc 6) (a.loc 7) →
      Exec lim P (d+1) scatter ⟨frame [a.loc 7,a.loc 8],second.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) scatter
        ⟨frame [a.loc 7,a.loc 8],second.mem⟩ out work ready final ∧
        OracleWalshInitializedRange final dstN (a.loc 7) ∧
        OracleWalshInitializedRange final dstO (a.loc 7)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCartesianUnpackScatterBody pUnpack pScatter)
      a b t r ready ∧ OracleWalshInitializedRange ready dstN (a.loc 7) ∧
      OracleWalshInitializedRange ready dstO (a.loc 7) := by
  unfold selectorLowCartesianUnpackScatterBody at h ⊢
  cases h with
  | seq hN hTail =>
    cases hN with
    | @call _ _ first _ _ _ _ normalTime hns hnc hnd hNRun =>
      rw [hUnpack,Option.some.injEq] at hnc
      cases hnc
      obtain ⟨r1,hN',hNW⟩ := oracleLightSelectorLowRadixUnpack_initialized hDiv hm hq
        (by simpa [frame,Expr.val] using hPowers) hNRun
      cases hTail with
      | seq hO hTail =>
        cases hO with
        | @call _ _ second _ _ _ _ oppositeTime hos hoc hod hORun =>
          rw [hUnpack,Option.some.injEq] at hoc
          cases hoc
          obtain ⟨r2,hO',hOW⟩ := oracleLightSelectorLowRadixUnpack_initialized hDiv hm hq
            (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers.mono hN'.keeps) hORun
          cases hTail with
          | seq hS hRet =>
            cases hS with
            | call hss hsc hsd hSRun =>
              rw [hScatter,Option.some.injEq] at hsc
              cases hsc
              obtain ⟨final,hS',hDstN,hDstO⟩ := hScatterRun first second _ normalTime oppositeTime _ r2
                (by simpa [Expr.val] using hNRun)
                (by simpa [Expr.val,Function.update_of_ne] using hORun) (hN'.keeps.trans hO'.keeps)
                (hNW.mono hO'.keeps) (by simpa [frame,Expr.val,Function.update_of_ne] using hOW)
                (by simpa [Expr.val,Function.update_of_ne] using hSRun)
              cases hRet with
              | set hSafe =>
                exact ⟨final,.seq (.call hns (by simp [OracleNativeExpressionReads]) hUnpack hnd hN')
                  (.seq (.call hos (by simp [OracleNativeExpressionReads]) hUnpack hod hO')
                    (.seq (.call hss (by simp [OracleNativeExpressionReads]) hScatter hsd
                      (by simpa [Expr.val,Function.update_of_ne] using hS')) (.set hSafe (by trivial)))),
                  hDstN,hDstO⟩


/-- The Cartesian raw-word launcher reads both ranks from the actual pack
buffer and passes the two physical word intervals back to the low request. -/
theorem oracleLightSelectorLowCartesianRawWords_initialized
    {lim : Limits} {P : Program} {d t pPack pDecode pDiv pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ} {decode : Stmt} {dstN dstO : ℤ}
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDiv))
    (hDecode : P[pDecode]? = some decode)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 6) (a.loc 7))
    (h : Exec lim P d (selectorLowCartesianRawWordsBody pPack pDecode) a b t)
    (hDecodeRun : ∀ (packed : State) out packTime work ready,
      Exec lim P (d+1) (selectorLowCartesianPackBody pDiv)
        ⟨frame ((List.range 9).map a.loc),a.mem⟩ packed packTime →
      r ⊆ ready →
      let args := [packed.mem (a.loc 8).toNat,packed.mem (a.loc 8+1).toNat,a.loc 5,a.loc 6,a.loc 7,
        a.loc 9,a.loc 10,a.loc 11,a.loc 12]
      Exec lim P (d+1) decode ⟨frame args,packed.mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) decode ⟨frame args,packed.mem⟩ out work ready final ∧
        OracleWalshInitializedRange final dstN (a.loc 11) ∧
        OracleWalshInitializedRange final dstO (a.loc 11)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianRawWordsBody pPack pDecode) a b t r final ∧
      OracleWalshInitializedRange final dstN (a.loc 11) ∧ OracleWalshInitializedRange final dstO (a.loc 11) := by
  unfold selectorLowCartesianRawWordsBody at h ⊢
  cases h with
  | seq hP hD =>
    cases hP with
    | @call _ _ packed _ _ _ _ packTime hsp hcp hdp hPRun =>
      rw [hPack,Option.some.injEq] at hcp
      cases hcp
      obtain ⟨ready,hTrack,hRank⟩ := oracleLightSelectorLowCartesianPack_initialized hDiv hm hq
        (by simpa [frame,Expr.val] using hPowers) hPRun
      have hRank' : OracleWalshInitializedRange ready (a.loc 8) 2 := hRank
      have h0 : a.loc 8 ∈ ready := by simpa using hRank' 0 (by decide) (by decide)
      have h1 := hRank' 1 (by decide) (by decide)
      cases hD with
      | call hsd hcd hdd hDRun =>
        rw [hDecode,Option.some.injEq] at hcd
        cases hcd
        obtain ⟨final,hDecode',hDstN,hDstO⟩ := hDecodeRun packed _ packTime _ ready
          (by simpa [Expr.val,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hPRun) hTrack.keeps
          (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hDRun)
        refine ⟨final,.seq (.call hsp (by simp [OracleNativeExpressionReads]) hPack hdp hTrack)
          (.call hsd ?_ hDecode hdd (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hDecode')),hDstN,hDstO⟩
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,h0,h1]


/-- The physical scatter loop initializes both complete output words. The
per-call contract preserves the common source frame and gives the cells
at that coordinate's two actual locator ranks. -/
theorem oracleLightWalshRawSelectorSweep_initialized
    {lim : Limits} {P : Program} {d t pJob len ctx dstN dstO : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {job : Stmt}
    (eN eO : Fin len ≃ Fin len)
    (Inv : (ℕ → ℤ) → Prop)
    (hLink : P[pJob]? = some job)
    (h : Exec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [len,ctx],μ⟩ out t)
    (hInv : Inv μ)
    (hJob : ∀ (i : Fin len) mem after work ready, r ⊆ ready → Inv mem →
      Exec lim P (d+1) job ⟨frame [ctx,i.val],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [ctx,i.val],mem⟩ after work ready final ∧
        ((dstN+(eN i).val : ℕ) : ℤ) ∈ final ∧ ((dstO+(eO i).val : ℕ) : ℤ) ∈ final ∧ Inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [len,ctx],μ⟩ out t r final ∧
      OracleWalshInitializedRange final dstN len ∧ OracleWalshInitializedRange final dstO len := by
  let want (i : ℤ) : Set ℤ :=
    {j | ∃ hi : i.toNat < len, j = ((dstN+(eN ⟨i.toNat,hi⟩).val : ℕ) : ℤ) ∨
      j = ((dstO+(eO ⟨i.toNat,hi⟩).val : ℕ) : ℤ)}
  unfold walshRawSelectorSweepBody at h ⊢
  cases h with
  | seq hLoop hRet =>
    obtain ⟨final,hTracked,hCells⟩ := oracleTrackedCallFor_memory_initialized
      (ready := r) (by decide) (by decide) (by decide) want Inv hLink hLoop hInv (by
        intro τ after live work hLoc hKeep hlo hhi hInv' hRead
        have hhi' : τ.loc 2 < (len : ℤ) := by simpa [frame] using hhi
        let i : Fin len := ⟨(τ.loc 2).toNat,by omega⟩
        have hiZ : (i.val : ℤ) = τ.loc 2 := Int.toNat_of_nonneg hlo
        have hRead' : Exec lim P (d+1) job ⟨frame [ctx,i.val],τ.mem⟩ after work := by
          simpa [Expr.val,frame,hLoc 1 (by decide) (by decide),hiZ] using hRead
        obtain ⟨ready,hInit,hN,hO,hMem⟩ := hJob i τ.mem after work live hKeep hInv' hRead'
        refine ⟨by simp [OracleNativeExpressionReads],ready,?_,?_,hMem⟩
        · simpa [Expr.val,frame,hLoc 1 (by decide) (by decide),hiZ] using hInit
        · intro j hj
          obtain ⟨_,he|he⟩ := hj
          · rw [he]
            exact hN
          · rw [he]
            exact hO)
    cases hRet with
    | set hSafe =>
      refine ⟨final,.seq hTracked (.set hSafe (by trivial)),?_,?_⟩
      · intro j hj hJ
        let q : Fin len := ⟨j.toNat,by omega⟩
        let i := eN.symm q
        have hiZ : (i.val : ℤ) < len := by exact_mod_cast i.isLt
        apply hCells (i.val : ℤ) (by positivity) (by simpa [frame] using hiZ)
        refine ⟨by simpa using i.isLt,Or.inl ?_⟩
        simp [i,q,Nat.cast_add,Int.toNat_of_nonneg hj]
      · intro j hj hJ
        let q : Fin len := ⟨j.toNat,by omega⟩
        let i := eO.symm q
        have hiZ : (i.val : ℤ) < len := by exact_mod_cast i.isLt
        apply hCells (i.val : ℤ) (by positivity) (by simpa [frame] using hiZ)
        refine ⟨by simpa using i.isLt,Or.inr ?_⟩
        simp [i,q,Nat.cast_add,Int.toNat_of_nonneg hj]


set_option maxHeartbeats 1400000 in
/-- Instantiate the scatter sweep on the actual Cartesian scatter job,
the two locator permutations, and the semantic preservation contract. -/
theorem oracleLightSelectorLowCartesianScatter_initialized
    {lim : Limits} {P : Program} {d t pJob len ctx srcN srcO locN locO dstN dstO : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (eN eO : Fin len ≃ Fin len)
    (Inv : (ℕ → ℤ) → Prop)
    (hLink : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hCtx : OracleWalshInitializedRange r ctx 6)
    (hSrcN : OracleWalshInitializedRange r srcN len)
    (hSrcO : OracleWalshInitializedRange r srcO len)
    (hLocN : OracleWalshInitializedRange r locN len)
    (hLocO : OracleWalshInitializedRange r locO len)
    (h : Exec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [len,ctx],μ⟩ out t)
    (hInv : Inv μ)
    (hFields : ∀ mem, Inv mem → Seg mem ctx [srcN,srcO,locN,locO,dstN,dstO])
    (hRanks : ∀ mem, Inv mem → ∀ i : Fin len,
      mem (locN+i.val) = ((eN i).val : ℤ) ∧ mem (locO+i.val) = ((eO i).val : ℤ))
    (hSpec : ∀ (i : Fin len) mem, Inv mem → ∃ fuel,
      Meets lim P pJob (d+1) [ctx,i.val] mem fuel (fun _ mem' => Inv mem')) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [len,ctx],μ⟩ out t r final ∧
      OracleWalshInitializedRange final dstN len ∧ OracleWalshInitializedRange final dstO len := by
  refine oracleLightWalshRawSelectorSweep_initialized eN eO Inv hLink h hInv ?_
  intro i mem after work ready hKeep hMem hRun
  have hs := hFields mem hMem
  have h0 : mem ctx = (srcN : ℤ) := hs 0 (by change 0 < 6; decide)
  have h1 : mem (ctx+1) = (srcO : ℤ) := hs 1 (by change 1 < 6; decide)
  have h2 : mem (ctx+2) = (locN : ℤ) := hs 2 (by change 2 < 6; decide)
  have h3 : mem (ctx+3) = (locO : ℤ) := hs 3 (by change 3 < 6; decide)
  have h4 : mem (ctx+4) = (dstN : ℤ) := hs 4 (by change 4 < 6; decide)
  have h5 : mem (ctx+5) = (dstO : ℤ) := hs 5 (by change 5 < 6; decide)
  have hAddr1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hAddr2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hAddr3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have hAddr4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have hAddr5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  have hiLo : 0 ≤ (i.val : ℤ) := by positivity
  have hiHi : (i.val : ℤ) < len := by exact_mod_cast i.isLt
  obtain ⟨final,hTrack,hN,hO⟩ := oracleLightSelectorLowCartesianRawScatterJob_initialized
    (hCtx.mono hKeep)
    (by simpa [frame,h0] using hKeep (hSrcN i.val hiLo hiHi))
    (by simpa [frame,hAddr1,h1] using hKeep (hSrcO i.val hiLo hiHi))
    (by simpa [frame,hAddr2,h2] using hKeep (hLocN i.val hiLo hiHi))
    (by simpa [frame,hAddr3,h3] using hKeep (hLocO i.val hiLo hiHi))
    hRun
  have hNAddr : ((locN : ℤ)+i.val).toNat = locN+i.val := by omega
  have hOAddr : ((locO : ℤ)+i.val).toNat = locO+i.val := by omega
  obtain ⟨hn,ho⟩ := hRanks mem hMem i
  obtain ⟨_,_,hCode,hEnds⟩ := hSpec i mem hMem
  rw [hLink,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ref,_,hRef,_,hPost⟩ := hEnds
  obtain ⟨he,_⟩ := oracleNativeExec_unique hRef hRun
  rw [he] at hPost
  exact ⟨final,hTrack,
    by simpa [frame,hAddr2,hAddr4,h2,h4,hNAddr,hn,Nat.cast_add] using hN,
    by simpa [frame,hAddr3,hAddr5,h3,h5,hOAddr,ho,Nat.cast_add] using hO,
    hPost⟩


/-- Compose raw Cartesian word generation through both actual radix
unpacks. Its only continuation is the physical scatter on the resulting
live logical word buffers. -/
theorem oracleLightSelectorLowCartesianRawWords_fromScatter_initialized
    {lim : Limits} {P : Program}
    {d t pPack pDecode pUnpack pScatter pDiv pMod pQuot : ℕ}
    {a b : State} {r : Set ℤ} {scatter : Stmt} {dstN dstO : ℤ}
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDiv))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDiv))
    (hScatter : P[pScatter]? = some scatter)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hPowers : OracleWalshInitializedRange r (a.loc 6) (a.loc 7))
    (h : Exec lim P d (selectorLowCartesianRawWordsBody pPack pDecode) a b t)
    (hScatterRun : ∀ mem out work ready,
      r ⊆ ready →
      OracleWalshInitializedRange ready (a.loc 9) (a.loc 11) →
      OracleWalshInitializedRange ready (a.loc 10) (a.loc 11) →
      Exec lim P (d+2) scatter ⟨frame [a.loc 11,a.loc 12],mem⟩ out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) scatter
        ⟨frame [a.loc 11,a.loc 12],mem⟩ out work ready final ∧
        OracleWalshInitializedRange final dstN (a.loc 11) ∧
        OracleWalshInitializedRange final dstO (a.loc 11)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianRawWordsBody pPack pDecode) a b t r final ∧
      OracleWalshInitializedRange final dstN (a.loc 11) ∧ OracleWalshInitializedRange final dstO (a.loc 11) := by
  refine oracleLightSelectorLowCartesianRawWords_initialized hPack hDecode hDiv hm hq hPowers h ?_
  intro packed after packTime work ready _ hKeep
  dsimp only
  intro hRun
  obtain ⟨final,hTracked,hN,hO⟩ := oracleLightSelectorLowCartesianUnpackScatter_initialized
    (dstN := dstN) (dstO := dstO) hUnpack hScatter hDiv hm hq
    (by simpa [frame] using hPowers.mono hKeep) hRun (by
      intro _ second target _ _ time live _ _ hLive hNormal hOpposite hExec
      exact hScatterRun second.mem target time live (hKeep.trans hLive) hNormal hOpposite hExec)
  exact ⟨final,hTracked,hN,hO⟩

end APSPResearch

end

/-! ### merged from `OracleLightCartesianPhaseSetupInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light APSP.PriceCertificate

private def phaseBitRound : Stmt :=
  .set 4 (v 3 -' k 1 -' v 6) ;;
  .set 7 (M (v 1 +' v 4)) ;;
  .set 5 (k 0) ;;
  walshMiddleXorDropBody 0 ;;
  .store (v 2 +' v 4) (v 5)

private theorem phaseBitRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d phaseBitRound a b t)
    (hCell : a.loc 1+(a.loc 3-1-a.loc 6) ∈ r) :
    OracleNativeInitializedExec lim P d phaseBitRound a b t r
      (insert (a.loc 2+(a.loc 3-1-a.loc 6)) r) := by
  unfold phaseBitRound at h ⊢
  cases h with | seq hAt h =>
  cases hAt with | set hAt =>
  cases h with | seq hPow h =>
  cases hPow with | set hPow =>
  cases h with | seq hZero h =>
  cases hZero with | set hZero =>
  cases h with | @seq _ _ middle _ _ _ _ _ hDrop hStore =>
  have hD2 := hDrop.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
  have hD4 := hDrop.loc_eq_of_notMem_assigns (y := 4) (by decide +revert)
  have hDropFixed {u : ℕ} {first after : State} (hd : Exec lim P d (walshMiddleXorDropBody 0) first after u) :
      OracleNativeInitializedExec lim P d (walshMiddleXorDropBody 0) first after u r r := by
    unfold walshMiddleXorDropBody at hd ⊢
    cases hd with
    | iteTrue hs hc hSkip =>
      cases hSkip
      exact .iteTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) .skip
    | iteFalse hs hc hSeq =>
      cases hSeq with | seq hA hB =>
      cases hA with | set hA =>
      cases hB with | set hB =>
      exact .iteFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq (.set hA (by simp [OracleNativeExpressionReads])) (.set hB (by simp [OracleNativeExpressionReads])))
  cases hStore with | store hAddr hValue hFit =>
  refine .seq (.set hAt (by simp [OracleNativeExpressionReads]))
    (.seq (.set hPow ?_) (.seq (.set hZero trivial) (.seq (hDropFixed hDrop) ?_)))
  · refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hCell
  · have ht : Expr.val middle (v 2 +' v 4) = a.loc 2+(a.loc 3-1-a.loc 6) := by
      simp [Expr.val,Op.eval,hD2,hD4,Function.update_of_ne]
    rw [← ht]
    exact .store hAddr hValue hFit (by simp [OracleNativeExpressionReads]) trivial

/-- The ranked phase's packed-mask decoder fills the entire bit scratch
by reading only its authenticated powers. -/
theorem oracleLightWalshPackedSelectorBits_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshPackedSelectorBitsBody a b t)
    (hPowers : OracleWalshInitializedRange r (a.loc 1) (a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d walshPackedSelectorBitsBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 3) := by
  have loop {u : ℕ} {s : Stmt} {before after : State}
      (hr : Exec lim P d s before after u)
      (hCode : s = .while (v 6 <' v 3) (phaseBitRound ;; .set 6 (v 6 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hP : before.loc 1 = a.loc 1) (hD : before.loc 2 = a.loc 2)
      (hN : before.loc 3 = a.loc 3) (hI : 0 ≤ before.loc 6)
      (hHigh : ∀ j : ℤ, a.loc 3-before.loc 6 ≤ j → j < a.loc 3 → a.loc 2+j ∈ live) :
      ∃ ready, OracleNativeInitializedExec lim P d s before after u live ready ∧
        OracleWalshInitializedRange ready (a.loc 2) (a.loc 3) := by
    clear h
    induction hr generalizing live with
    | @whileFalse dep before cond body hs hc =>
      cases hCode
      have hc' : ¬ before.loc 6 < before.loc 3 := hc
      exact ⟨live,.whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]),
        fun j hj hl => hHigh j (by omega) hl⟩
    | @whileTrue dep before mid after cond body t₁ t₂ hs hc hRound _ _ ih =>
      cases hCode
      have hlt : before.loc 6 < before.loc 3 := hc
      cases hRound with | seq hStep hInc =>
      have h1 := hStep.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
      have h2 := hStep.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
      have h3 := hStep.loc_eq_of_notMem_assigns (y := 3) (by decide +revert)
      have h6 := hStep.loc_eq_of_notMem_assigns (y := 6) (by decide +revert)
      let writeAddr := before.loc 2+(before.loc 3-1-before.loc 6)
      have hCell : before.loc 1+(before.loc 3-1-before.loc 6) ∈ live := by
        rw [hP]
        exact hLive (hPowers _ (by omega) (by omega))
      have hTrack := phaseBitRound_initialized hStep hCell
      cases hInc with | set hInc =>
      obtain ⟨ready,hTail,hAll⟩ := ih rfl (insert writeAddr live) (hLive.trans (Set.subset_insert _ _))
        (by simpa [Function.update_of_ne,h1] using hP) (by simpa [Function.update_of_ne,h2] using hD)
        (by simpa [Function.update_of_ne,h3] using hN) (by simp [Expr.val,Op.eval,h6]; omega) (by
          intro j hj hl
          simp [Expr.val,Op.eval,h6] at hj
          by_cases he : j = before.loc 3-1-before.loc 6
          · apply Or.inl
            simp [writeAddr,he,hD]
          · exact Or.inr (hHigh j (by omega) hl))
      exact ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq hTrack (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hAll⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshPackedSelectorBitsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hLive⟩ := loop hLoop rfl r Set.Subset.rfl
    (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne])
    (by simp [Expr.val]) (by intro j hj hl; simp [Expr.val] at hj; omega)
  exact ⟨ready,.seq (.seq (.set hZero trivial) hTrack) (.set hRet trivial),hLive⟩

set_option maxHeartbeats 2200000 in

private def phaseLocatorCount {n : ℕ} (s : Finset (Fin n)) (idx : ℕ) : ℕ :=
  (s.filter (fun i => n-idx ≤ i.val)).card

private theorem phaseLocatorCount_succ {n idx : ℕ} (s : Finset (Fin n)) (hi : idx < n) :
    phaseLocatorCount s (idx+1) =
      phaseLocatorCount s idx + if (⟨n-1-idx,by omega⟩ : Fin n) ∈ s then 1 else 0 := by
  let next : Fin n := ⟨n-1-idx,by omega⟩
  have hEq : s.filter (fun i => n-(idx+1) ≤ i.val) =
      if next ∈ s then insert next (s.filter (fun i => n-idx ≤ i.val))
      else s.filter (fun i => n-idx ≤ i.val) := by
    ext j
    simp only [Finset.mem_filter]
    by_cases hn : next ∈ s
    · simp only [hn,ite_true,Finset.mem_insert,Finset.mem_filter]
      constructor
      · intro ⟨hj,hl⟩
        by_cases he : j = next
        · exact Or.inl he
        · exact Or.inr ⟨hj,by
            have hh : j.val ≠ next.val := fun heq => he (Fin.ext heq)
            dsimp [next] at hh
            omega⟩
      · rintro (rfl | ⟨hj,hb⟩)
        · exact ⟨hn,by dsimp [next]; omega⟩
        · exact ⟨hj,by omega⟩
    · simp only [hn,ite_false,Finset.mem_filter]
      have he : j ∈ s → j.val ≠ next.val := by
        intro hj he
        exact hn (Fin.ext he ▸ hj)
      constructor
      · intro ⟨hj,hl⟩
        have hj' := he hj
        dsimp [next] at hj'
        exact ⟨hj,by omega⟩
      · exact fun ⟨hj,hl⟩ => ⟨hj,by omega⟩
  unfold phaseLocatorCount
  rw [hEq]
  change _ = _ + if next ∈ s then 1 else 0
  split
  · rename_i h
    rw [Finset.card_insert_of_notMem]
    intro hOld
    have hlt := (Finset.mem_filter.mp hOld).2
    dsimp [next] at hlt
    omega
  · rename_i h
    simp [h]

private def phaseLocatorRound : Stmt :=
  .set 7 (v 3 -' k 1 -' v 6) ;;
    .ite (M (v 0 +' v 7) =' k 1)
      (.store (v 1 +' v 4) (v 7) ;; .set 4 (v 4 +' k 1))
      (.store (v 2 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1))

/-- The selected and complement counters identify the actual packed
positions written by the ranked phase's locator-list builder. -/
theorem oracleLightWalshMaskLocatorLists_initialized
    {lim : Limits} {P : Program} {d t bits chosen excluded n : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (s : Finset (Fin n))
    (hBits : OracleWalshInitializedRange r bits n)
    (hBitChosen : Apart bits n chosen s.card) (hBitExcluded : Apart bits n excluded sᶜ.card)
    (hInput : ∀ j : Fin n, μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)))
    (h : Exec lim P d walshMaskLocatorListsBody ⟨frame [bits,chosen,excluded,n,0,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d walshMaskLocatorListsBody
      ⟨frame [bits,chosen,excluded,n,0,0],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready chosen s.card ∧ OracleWalshInitializedRange ready excluded sᶜ.card := by
  have loop {u : ℕ} {code : Stmt} {before after : State}
      (hr : Exec lim P d code before after u)
      (hCode : code = .while (v 6 <' v 3) (phaseLocatorRound ;; .set 6 (v 6 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live) (idx : ℕ) (hi : idx ≤ n)
      (h0 : before.loc 0 = bits) (h1 : before.loc 1 = chosen) (h2 : before.loc 2 = excluded)
      (h3 : before.loc 3 = n) (h4 : before.loc 4 = phaseLocatorCount s idx)
      (h5 : before.loc 5 = phaseLocatorCount sᶜ idx) (h6 : before.loc 6 = idx)
      (hBitNow : ∀ j : Fin n, before.mem (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)))
      (hChosen : OracleWalshInitializedRange live chosen (phaseLocatorCount s idx))
      (hExcluded : OracleWalshInitializedRange live excluded (phaseLocatorCount sᶜ idx)) :
      ∃ ready, OracleNativeInitializedExec lim P d code before after u live ready ∧
        OracleWalshInitializedRange ready chosen s.card ∧ OracleWalshInitializedRange ready excluded sᶜ.card := by
    clear h
    induction hr generalizing live idx with
    | @whileFalse dep before cond body hs hc =>
      cases hCode
      have hEnd : ¬ before.loc 6 < before.loc 3 := hc
      have hIdx : idx = n := by omega
      subst idx
      simpa [phaseLocatorCount] using
        (show ∃ ready, OracleNativeInitializedExec lim P dep _ before before _ live ready ∧
          OracleWalshInitializedRange ready chosen (phaseLocatorCount s n) ∧
          OracleWalshInitializedRange ready excluded (phaseLocatorCount sᶜ n) from
          ⟨live,.whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]),hChosen,hExcluded⟩)
    | @whileTrue dep before mid after cond body t₁ t₂ hs hc hRound _ _ ih =>
      cases hCode
      have hRun : before.loc 6 < before.loc 3 := hc
      have hI : idx < n := by omega
      let j : Fin n := ⟨n-1-idx,by omega⟩
      have hJ : before.loc 3-1-before.loc 6 = (j.val : ℤ) := by dsimp [j]; omega
      have hL : (bits : ℤ)+(j.val : ℤ) ∈ live := hLive (hBits j.val (by positivity) (by exact_mod_cast j.isLt))
      have hSuccS := phaseLocatorCount_succ s hI
      have hSuccC := phaseLocatorCount_succ sᶜ hI
      change phaseLocatorCount s (idx+1) = phaseLocatorCount s idx + if j ∈ s then 1 else 0 at hSuccS
      change phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx + if j ∈ sᶜ then 1 else 0 at hSuccC
      have hCountBound {q : Finset (Fin n)} : phaseLocatorCount q (idx+1) ≤ q.card := Finset.card_filter_le ..
      let condState : State := ⟨Function.update before.loc 7 (j.val : ℤ),before.mem⟩
      have hCondRead : OracleNativeConditionReads condState live (M (v 0 +' v 7) =' k 1) := by
        refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
        simpa [condState,Expr.val,Op.eval,Function.update_of_ne,h0] using hL
      have hCond : (M (v 0 +' v 7)).val condState = walshLocatorBitWord (decide (j ∈ s)) := by
        change before.mem (before.loc 0+(j.val : ℤ)).toNat = _
        rw [h0,← Nat.cast_add,Int.toNat_natCast]
        exact hBitNow j
      have hExtend {base count : ℕ} (hOld : OracleWalshInitializedRange live base count) :
          OracleWalshInitializedRange (insert ((base : ℤ)+count) live) base (((count+1 : ℕ) : ℤ)) := by
        intro off hOff hLt
        by_cases he : off = (count : ℤ)
        · rw [he]; exact Set.mem_insert _ _
        · exact Or.inr (hOld off hOff (by omega))
      have hKeepBits {base width cnt : ℕ} (hSep : Apart bits n base width) (hCount : cnt < width) (word : ℤ) :
          ∀ t : Fin n, Function.update before.mem (base+cnt) word (bits+t.val) =
            walshLocatorBitWord (decide (t ∈ s)) := by
        intro t
        rw [Function.update_of_ne (show bits+t.val ≠ base+cnt by
          have ht := t.isLt
          unfold Apart at hSep
          omega)]
        exact hBitNow t
      cases hRound with | seq hCore hInc =>
      unfold phaseLocatorRound at hCore
      cases hCore with | seq hIndex hBranch =>
      cases hIndex with | set hIndex =>
      cases hBranch with
      | iteTrue hSafe hTaken hStep =>
        have hIn : j ∈ s := by
          have hh : (M (v 0 +' v 7)).val condState = 1 := by
            change Cond.Holds condState (M (v 0 +' v 7) =' k 1)
            change Cond.Holds ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩
              (M (v 0 +' v 7) =' k 1) at hTaken
            rwa [hJ] at hTaken
          rw [hCond] at hh
          by_contra he
          simp [he,walshLocatorBitWord] at hh
        have hSC : phaseLocatorCount s (idx+1) = phaseLocatorCount s idx+1 := by simpa [hIn] using hSuccS
        have hCC : phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx := by simpa [hIn] using hSuccC
        have hFit : phaseLocatorCount s idx < s.card := by have hB := hCountBound (q := s); omega
        cases hStep with | seq hStore hAdd =>
        cases hStore with | store hAddr hValue hStoreFit =>
        cases hAdd with | set hAdd =>
        cases hInc with | set hInc =>
        let addr := (chosen : ℤ)+phaseLocatorCount s idx
        have hAddrNat : addr.toNat = chosen+phaseLocatorCount s idx := by unfold addr; omega
        dsimp [addr] at hAddrNat
        obtain ⟨ready,hTail,hS,hC⟩ := ih rfl (insert addr live) (hLive.trans (Set.subset_insert _ _)) (idx+1)
          (by omega) (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
          (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h4,hSC,Nat.cast_add])
          (by simp [Function.update_of_ne,h5,hCC])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h6,Nat.cast_add])
          (by simpa [Expr.val,Op.eval,Function.update_of_ne,h1,h4,hJ,hAddrNat] using
            hKeepBits hBitChosen hFit (j.val : ℤ))
          (by simpa [addr,hSC] using hExtend hChosen)
          (by simpa [hCC] using hExcluded.mono (Set.subset_insert addr live))
        refine ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
          (.seq (.seq (.set hIndex (by simp [OracleNativeExpressionReads])) (.iteTrue hSafe hTaken ?_
            (.seq ?_ (.set hAdd (by simp [OracleNativeExpressionReads])))))
             (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hS,hC⟩
        · change OracleNativeConditionReads
            ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩ live (M (v 0 +' v 7) =' k 1)
          rw [hJ]
          exact hCondRead
        · simpa [addr,Expr.val,Op.eval,Function.update_of_ne,h1,h4] using
            OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hValue hStoreFit
              (by simp [OracleNativeExpressionReads]) trivial
      | iteFalse hSafe hTaken hStep =>
        have hOut : j ∉ s := by
          have hh : (M (v 0 +' v 7)).val condState ≠ 1 := by
            change ¬ Cond.Holds condState (M (v 0 +' v 7) =' k 1)
            change ¬ Cond.Holds ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩
              (M (v 0 +' v 7) =' k 1) at hTaken
            rwa [hJ] at hTaken
          rw [hCond] at hh
          intro he
          simp [he,walshLocatorBitWord] at hh
        have hSC : phaseLocatorCount s (idx+1) = phaseLocatorCount s idx := by simpa [hOut] using hSuccS
        have hCC : phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx+1 := by simpa [hOut] using hSuccC
        have hFit : phaseLocatorCount sᶜ idx < sᶜ.card := by have hB := hCountBound (q := sᶜ); omega
        cases hStep with | seq hStore hAdd =>
        cases hStore with | store hAddr hValue hStoreFit =>
        cases hAdd with | set hAdd =>
        cases hInc with | set hInc =>
        let addr := (excluded : ℤ)+phaseLocatorCount sᶜ idx
        have hAddrNat : addr.toNat = excluded+phaseLocatorCount sᶜ idx := by unfold addr; omega
        dsimp [addr] at hAddrNat
        obtain ⟨ready,hTail,hS,hC⟩ := ih rfl (insert addr live) (hLive.trans (Set.subset_insert _ _)) (idx+1)
          (by omega) (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
          (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
          (by simp [Function.update_of_ne,h4,hSC])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h5,hCC,Nat.cast_add])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h6,Nat.cast_add])
          (by simpa [Expr.val,Op.eval,Function.update_of_ne,h2,h5,hJ,hAddrNat] using
            hKeepBits hBitExcluded hFit (j.val : ℤ))
          (by simpa [hSC] using hChosen.mono (Set.subset_insert addr live))
          (by simpa [addr,hCC] using hExtend hExcluded)
        refine ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
          (.seq (.seq (.set hIndex (by simp [OracleNativeExpressionReads])) (.iteFalse hSafe hTaken ?_
            (.seq ?_ (.set hAdd (by simp [OracleNativeExpressionReads])))))
             (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hS,hC⟩
        · change OracleNativeConditionReads
            ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩ live (M (v 0 +' v 7) =' k 1)
          rw [hJ]
          exact hCondRead
        · simpa [addr,Expr.val,Op.eval,Function.update_of_ne,h2,h5] using
            OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hValue hStoreFit
              (by simp [OracleNativeExpressionReads]) trivial
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshMaskLocatorListsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  have hZero (q : Finset (Fin n)) : phaseLocatorCount q 0 = 0 := by
    unfold phaseLocatorCount
    simp only [Nat.sub_zero,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (Nat.not_le_of_gt i.isLt) (Finset.mem_filter.mp hi).2
  obtain ⟨ready,hTrack,hS,hC⟩ := loop hLoop rfl r Set.Subset.rfl 0 (by omega)
    (by simp [frame,Function.update_of_ne]) (by simp [frame,Function.update_of_ne])
    (by simp [frame,Function.update_of_ne]) (by simp [frame,Function.update_of_ne])
    (by simp [frame,Function.update_of_ne,hZero]) (by simp [frame,Function.update_of_ne,hZero])
    (by simp [Expr.val]) hInput (by intro i hi hl; simp [hZero] at hl; omega)
    (by intro i hi hl; simp [hZero] at hl; omega)
  exact ⟨ready,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hS,hC⟩

/-- Decode the actual packed mask and initialize the combined private
and suffix locator array. -/
theorem oracleLightWalshPackedMaskLocator_initialized
    {lim : Limits} {P : Program} {d t pBits pLists powers scratch dst M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (Q : WalshBandBlock M k)
    (hB : P[pBits]? = some walshPackedSelectorBitsBody) (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hPowSep : Apart powers (M+k) scratch (M+k))
    (hDstSep : Apart scratch (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowerLive : OracleWalshInitializedRange r powers (M+k : ℕ))
    (h : Exec lim P d (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,powers,scratch,dst,M,k],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,powers,scratch,dst,M,k],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (M+k : ℕ) := by
  unfold walshPackedMaskLocatorBody at h ⊢
  cases h with | seq hDecode hSplit =>
  cases hDecode with | @call _ _ decoded _ _ _ _ decodeTime hDecodeArgs hDecodeCode hDecodeDepth hDecodeRun =>
  rw [hB,Option.some.injEq] at hDecodeCode
  cases hDecodeCode
  let word := fun j : Fin (M+k) => decide (j ∈ Q.val)
  have hDecode' : Exec lim P (d+1) walshPackedSelectorBitsBody
      ⟨frame [(walshWordIndex (M+k) word).val,powers,scratch,(M+k : ℕ)],μ⟩ decoded decodeTime := by
    simpa [frame,Expr.val,Op.eval,Nat.cast_add,word] using hDecodeRun
  obtain ⟨bitLive,hBitTrack,hBitLive⟩ := oracleLightWalshPackedSelectorBits_initialized hDecode'
    (by simpa [frame] using hPowerLive)
  have hBitSem := walshPackedSelectorBits_meets (d := d+1) word hB hPowers hPow hScratch hPowSep hSpace hOne hBound
  obtain ⟨bitCode,hBitCode,expected,_,hExpected,_,hPost⟩ := hBitSem
  rw [hB,Option.some.injEq] at hBitCode
  subst bitCode
  have hEq := (oracleNativeExec_unique hExpected hDecode').1
  subst expected
  cases hSplit with | @call _ _ final _ _ _ _ splitTime hSplitArgs hSplitCode hSplitDepth hSplitRun =>
  rw [hL,Option.some.injEq] at hSplitCode
  cases hSplitCode
  have hSplit' : Exec lim P (d+1) walshMaskLocatorListsBody
      ⟨frame [scratch,dst,dst+M,((M+k : ℕ) : ℤ),0,0],decoded.mem⟩ final splitTime := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hSplitRun
  have hc : Q.val.card = M := Q.property
  have hcc : Q.valᶜ.card = k := by simp [Finset.card_compl,hc]
  have hBitA : Apart scratch (M+k) dst Q.val.card := by
    unfold Apart at hDstSep ⊢
    omega
  have hBitB : Apart scratch (M+k) (dst+M) Q.valᶜ.card := by
    unfold Apart at hDstSep ⊢
    omega
  obtain ⟨ready,hSplitTrack,hChosen,hExcluded⟩ := oracleLightWalshMaskLocatorLists_initialized Q.val
    (by simpa [frame] using hBitLive) hBitA hBitB hPost.2.1 hSplit'
  refine ⟨ready,.seq (r' := bitLive)
    (.call (σ' := decoded) hDecodeArgs (by simp [OracleNativeExpressionReads]) hB hDecodeDepth ?_)
    (.call (σ' := final) hSplitArgs (by simp [OracleNativeExpressionReads]) hL hSplitDepth ?_),?_⟩
  · simpa [frame,Expr.val,Op.eval,Nat.cast_add,word] using hBitTrack
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hSplitTrack
  · intro i hi hl
    by_cases hInner : i < M
    · exact hChosen i hi (by rwa [hc])
    · have hr := hExcluded (i-M) (by omega) (by omega)
      have he : (((dst+M : ℕ) : ℤ))+(i-M) = (dst : ℤ)+i := by push_cast; omega
      rwa [he] at hr

private def phaseScatterContextBody : Stmt :=
  .store (v 13) (v 6) ;;
  .store (v 13 +' k 1) (v 7) ;;
  .store (v 13 +' k 2) (v 11) ;;
  .store (v 13 +' k 3) (v 12) ;;
  .store (v 13 +' k 4) (v 8) ;;
  .store (v 13 +' k 5) (v 9) ;;
  .set 0 (k 0)

private theorem phaseScatterContext_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d phaseScatterContextBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d phaseScatterContextBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 13) 6 := by
  unfold phaseScatterContextBody at h ⊢
  cases h with | seq h0 h =>
  cases h with | seq h1 h =>
  cases h with | seq h2 h =>
  cases h with | seq h3 h =>
  cases h with | seq h4 h =>
  cases h with | seq h5 hRet =>
  cases h0 with | store hA0 hV0 hF0 =>
  cases h1 with | store hA1 hV1 hF1 =>
  cases h2 with | store hA2 hV2 hF2 =>
  cases h3 with | store hA3 hV3 hF3 =>
  cases h4 with | store hA4 hV4 hF4 =>
  cases h5 with | store hA5 hV5 hF5 =>
  cases hRet with | set hRet =>
  refine ⟨_,.seq (.store hA0 hV0 hF0 trivial trivial)
    (.seq (.store hA1 hV1 hF1 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA2 hV2 hF2 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA3 hV3 hF3 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA4 hV4 hF4 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA5 hV5 hF5 (by simp [OracleNativeExpressionReads]) trivial) (.set hRet trivial)))))),?_⟩
  intro i hi hl
  have hall : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hall with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.val,Op.eval]

/-- The actual phase word setup initializes both locator arrays and
the six-word scatter record in their final shared arena. -/
theorem oracleLightSelectorLowCartesianRawSetup_initialized
    {lim : Limits} {P : Program} {d t pLocator pBits pLists powers arena M k srcN srcO dstN dstO : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (QN QO : WalshBandBlock M k)
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody) (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hArena : arena+3*(M+k)+6 ≤ lim.space)
    (hPowSep : Apart powers (M+k) arena (3*(M+k)+6))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowerLive : OracleWalshInitializedRange r powers (M+k : ℕ))
    (h : Exec lim P d (selectorLowCartesianRawSetupBody pLocator)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,
        (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,
        powers,arena,M,k,srcN,srcO,dstN,dstO],μ⟩ out t) :
    let locN := arena+(M+k)
    let locO := locN+(M+k)
    let ctx := locO+(M+k)
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCartesianRawSetupBody pLocator)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,
        (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,
        powers,arena,M,k,srcN,srcO,dstN,dstO],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready locN (M+k : ℕ) ∧ OracleWalshInitializedRange ready locO (M+k : ℕ) ∧
      OracleWalshInitializedRange ready ctx 6 := by
  intro locN locO ctx
  let n := M+k
  have hScratchSep : Apart powers n arena n := by unfold Apart at *; dsimp [n]; omega
  have hDstNSep : Apart arena n locN n := by unfold Apart; dsimp [locN,n]; omega
  have hDstOSep : Apart arena n locO n := by unfold Apart; dsimp [locO,locN,n]; omega
  unfold selectorLowCartesianRawSetupBody at h ⊢
  cases h with | seq hs10 h =>
  cases h with | seq hs11 h =>
  cases h with | seq hs12 h =>
  cases h with | seq hs13 h =>
  cases h with | seq hCallN h =>
  cases h with | seq hCallO hContext =>
  cases hs10 with | set hs10 =>
  cases hs11 with | set hs11 =>
  cases hs12 with | set hs12 =>
  cases hs13 with | set hs13 =>
  cases hCallN with | @call _ _ afterN _ _ _ _ tN hAN hCN hDN hRunN =>
  cases hCallO with | @call _ _ afterO _ _ _ _ tO hAO hCO hDO hRunO =>
  rw [hLocator,Option.some.injEq] at hCN hCO
  cases hCN
  cases hCO
  have hRunN' : Exec lim P (d+1) (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,powers,arena,locN,M,k],μ⟩ afterN tN := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,locN,Nat.cast_add,n] using hRunN
  obtain ⟨liveN,hTrackN,hLiveN⟩ := oracleLightWalshPackedMaskLocator_initialized QN hB hL
    hPowers hPow (by omega) hScratchSep hDstNSep hSpace hOne hBound hPowerLive hRunN'
  have hNsem := walshPackedMaskLocator_meets (d := d+1) QN hLocator hB hL (by omega)
    hPowers hPow (by omega) (show locN+(M+k) ≤ lim.space by dsimp [locN]; omega)
    hScratchSep hDstNSep hSpace hOne hBound
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ := hNsem
  rw [hLocator,Option.some.injEq] at hCode
  subst code
  have hEq := (oracleNativeExec_unique hRef hRunN').1
  subst reference
  have hPowers' (i : ℕ) (hi : i < M+k) : afterN.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hPost.2.2 _ (by unfold Apart at hPowSep; unfold Outside; omega)
      (by unfold Apart at hPowSep; unfold Outside; dsimp [locN]; omega)).trans (hPowers i hi)
  have hRunO' : Exec lim P (d+1) (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,powers,arena,locO,M,k],afterN.mem⟩
      afterO tO := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,locO,locN,Nat.cast_add,n] using hRunO
  obtain ⟨liveO,hTrackO,hLiveO⟩ := oracleLightWalshPackedMaskLocator_initialized QO hB hL
    hPowers' hPow (by omega) hScratchSep hDstOSep hSpace hOne hBound
    (hPowerLive.mono hTrackN.keeps) hRunO'
  obtain ⟨ready,hCtx,hSpan⟩ := phaseScatterContext_initialized (r := liveO) hContext
  refine ⟨ready,.seq (.set hs10 (by simp [OracleNativeExpressionReads]))
    (.seq (.set hs11 (by simp [OracleNativeExpressionReads])) (.seq (.set hs12 (by simp [OracleNativeExpressionReads]))
    (.seq (.set hs13 (by simp [OracleNativeExpressionReads])) (.seq (r' := liveN)
      (.call (σ' := afterN) hAN (by simp [OracleNativeExpressionReads]) hLocator hDN ?_) (.seq (r' := liveO)
      (.call (σ' := afterO) hAO (by simp [OracleNativeExpressionReads]) hLocator hDO ?_) hCtx))))),?_,?_,?_⟩
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,locN,Nat.cast_add,n] using hTrackN
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,locO,locN,Nat.cast_add,n] using hTrackO
  · exact hLiveN.mono (hTrackO.keeps.trans hCtx.keeps)
  · exact hLiveO.mono hCtx.keeps
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,ctx,locO,locN,Nat.cast_add,n] using hSpan

set_option maxHeartbeats 2300000 in
theorem oracleLightSelectorLowRankedPhysicalPhaseSetup_initialized
    {lim : Limits} {P : Program}
    {d t entry pReader pLocators pLocator pBits pLists fr rankFuel
      natives ctx routeScratch powers arena M k srcN srcO dstN dstO : ℕ}
    {mem : ℕ → ℤ} {out : State} {r : Set ℤ} {reader : Stmt} (phase readerArgs : List ℤ)
    (hLen : phase.length = 36) (hReadLen : readerArgs.length = 43)
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators))
    (hSetupCode : P[pLocators]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space) (hOne : 1 ≤ lim.word)
    (hNatives : frame phase 1 = (natives : ℤ))
    (hDstNArg : frame phase 2 = (dstN : ℤ)) (hDstOArg : frame phase 3 = (dstO : ℤ))
    (hMArg : frame phase 4 = (M : ℤ)) (hkArg : frame phase 5 = (k : ℤ))
    (hPowersArg : frame phase 29 = (powers : ℤ))
    (hNativeRegion : natives+6 ≤ fr)
    (hPowersRegion : powers+(M+k) ≤ fr)
    (hArenaRegion : arena+3*(M+k)+6 ≤ fr)
    (hSrcN : srcN+(M+k) ≤ fr) (hSrcO : srcO+(M+k) ≤ fr)
    (hDstN : dstN+(M+k) ≤ fr) (hDstO : dstO+(M+k) ≤ fr)
    (hPowSeparate : ∀ base len, (base,len) ∈ [(routeScratch,4),(natives,6),(ctx,43),
        (arena,3*(M+k)+6)] → Apart powers (M+k) base len)
    (hKeepLabels : Apart ctx 43 arena (3*(M+k)+6))
    (hKeepMasks : Apart natives 6 arena (3*(M+k)+6))
    (hPowers : ∀ j < M+k, mem (powers+j) = ((2^j : ℕ) : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hReader : P[pReader]? = some reader)
    (hPowersLive : OracleWalshInitializedRange r powers (M+k : ℕ))
    (hFound :
      Meets lim P pReader (d+1) phase
        mem rankFuel (fun _ out =>
          Seg out ctx readerArgs ∧
          out (natives+2) = (selectorPhysicalGoodMask QN : ℤ) ∧
          out (natives+3) = (selectorPhysicalGoodMask QO : ℤ) ∧
          ∀ z, Outside routeScratch 4 z → Outside natives 6 z →
            Outside ctx 43 z → out z = mem z))
    (hReaderTrack : ∀ after work,
      Exec lim P (d+1) reader ⟨frame phase,mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) reader ⟨frame phase,mem⟩ after work r ready ∧
        OracleWalshInitializedRange ready ctx 43 ∧ OracleWalshInitializedRange ready natives 6)
    (h : Exec lim P d (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators)
      ⟨frame (phase ++ ([arena,srcN,srcO] : List ℤ)),mem⟩ out t) :
    let n := M+k
    let locN := arena+n
    let locO := locN+n
    let scatter := locO+n
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators)
      ⟨frame (phase ++ ([arena,srcN,srcO] : List ℤ)),mem⟩ out t r ready ∧
      OracleWalshInitializedRange ready ctx 43 ∧ OracleWalshInitializedRange ready natives 6 ∧
      OracleWalshInitializedRange ready locN n ∧ OracleWalshInitializedRange ready locO n ∧
      OracleWalshInitializedRange ready scatter 6 ∧
      t ≤ selectorLowRankedPhysicalPhaseSetupTime rankFuel M k ∧
      Seg out.mem ctx readerArgs ∧
      (∀ j : Fin 6, out.mem (scatter+j.val) = ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ)) ∧
      (∀ j : Fin n, out.mem (locN+j.val) = ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ)) ∧
      (∀ j : Fin n, out.mem (locO+j.val) = ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ)) ∧
      out.mem (natives+2) = (selectorPhysicalGoodMask QN : ℤ) ∧
      out.mem (natives+3) = (selectorPhysicalGoodMask QO : ℤ) ∧
      ∀ z < fr, Outside routeScratch 4 z → Outside natives 6 z →
        Outside ctx 43 z → Outside arena (3*n+6) z → out.mem z = mem z := by
  intro n locN locO scatter
  have hSem := selectorLowRankedPhysicalPhaseSetup_meets phase readerArgs hLen hReadLen QN QO he hSetupCode
    hLocator hB hL hDepth hSpace hFr hOne hNatives hDstNArg hDstOArg hMArg hkArg hPowersArg
    hNativeRegion hPowersRegion hArenaRegion hSrcN hSrcO hDstN hDstO hPowSeparate hKeepLabels hKeepMasks
    hPowers hWord hFound
  obtain ⟨code,hCode,reference,spent,hRef,hCost,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  let all := phase ++ ([arena,srcN,srcO] : List ℤ)
  have hFrPhase (i : ℕ) (hi : i < 36) : frame all i = frame phase i := by
    have hi' : i < phase.length := by omega
    simp only [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hi',ite_true]
  have hFrTail (j : ℕ) : frame all (36+j) = frame ([arena,srcN,srcO] : List ℤ) j := by
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,
      show ¬ 36+j < 36 by omega]
  have hArgs0 : (List.range 36).map (frame all) = phase := by
    calc
      _ = (List.range 36).map (frame phase) :=
        List.map_congr_left (fun j hj => hFrPhase j (List.mem_range.mp hj))
      _ = phase := by
        apply List.ext_getElem
        · simp [hLen]
        · intro j _ hj
          rw [List.getElem_map,List.getElem_range]
          simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have hF1 := (hFrPhase 1 (by decide)).trans hNatives
  have hF2 := (hFrPhase 2 (by decide)).trans hDstNArg
  have hF3 := (hFrPhase 3 (by decide)).trans hDstOArg
  have hF4 := (hFrPhase 4 (by decide)).trans hMArg
  have hF5 := (hFrPhase 5 (by decide)).trans hkArg
  have hF29 := (hFrPhase 29 (by decide)).trans hPowersArg
  have hF36 : frame all 36 = (arena : ℤ) := hFrTail 0
  have hF37 : frame all 37 = (srcN : ℤ) := hFrTail 1
  have hF38 : frame all 38 = (srcO : ℤ) := hFrTail 2
  unfold selectorLowRankedPhysicalPhaseSetupBody at h ⊢
  cases h with | seq hRead hTail =>
  cases hTail with | seq hLoc hRet =>
  cases hRead with | @call _ _ readOut _ _ _ _ readTime hRArgs hRCode hRDepth hRunRead =>
  cases hLoc with | @call _ _ locOut _ _ _ _ locTime hLArgs hLCode hLDepth hRunLoc =>
  cases hRet with | set hRet =>
  rw [hReader,Option.some.injEq] at hRCode
  rw [hSetupCode,Option.some.injEq] at hLCode
  cases hRCode
  cases hLCode
  have hR : Exec lim P (d+1) reader ⟨frame phase,mem⟩ readOut readTime := by
    change Exec lim P (d+1) reader ⟨frame ((List.range 36).map (frame all)),mem⟩ readOut readTime at hRunRead
    rwa [hArgs0] at hRunRead
  obtain ⟨readLive,hReadTrack,hCtx,hNativesLive⟩ := hReaderTrack readOut readTime hR
  obtain ⟨readerCode,hCode',readerRef,_,hRun',_,hReaderPost⟩ := hFound
  rw [hReader,Option.some.injEq] at hCode'
  subst readerCode
  have hEq := (oracleNativeExec_unique hRun' hR).1
  subst readerRef
  obtain ⟨_,hMaskN,hMaskO,hReaderKeep⟩ := hReaderPost
  have hAddr2 : ((natives : ℤ)+2).toNat = natives+2 := by omega
  have hAddr3 : ((natives : ℤ)+3).toNat = natives+3 := by omega
  let locArgs : List ℤ := [(walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,
    (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,
    powers,arena,M,k,srcN,srcO,dstN,dstO]
  let actualArgs := [readOut.mem (frame all 1+2).toNat,readOut.mem (frame all 1+3).toNat,
    frame all 29,frame all 36,frame all 4,frame all 5,frame all 37,frame all 38,frame all 2,frame all 3]
  have hLocArgsEq : actualArgs = locArgs := by
    dsimp only [actualArgs,locArgs]
    rw [hF1,hF2,hF3,hF4,hF5,hF29,hF36,hF37,hF38,hAddr2,hAddr3,hMaskN,hMaskO]
    rfl
  have hLocRun : Exec lim P (d+1) (selectorLowCartesianRawSetupBody pLocator)
      ⟨frame locArgs,readOut.mem⟩ locOut locTime := by
    change Exec lim P (d+1) (selectorLowCartesianRawSetupBody pLocator)
      ⟨frame actualArgs,readOut.mem⟩ locOut locTime at hRunLoc
    rwa [hLocArgsEq] at hRunLoc
  have hOutside (p len j : ℕ) (hj : j < n) (h : Apart powers n p len) :
      Outside p len (powers+j) := by unfold Apart at h; unfold Outside; omega
  have hPowers' (j : ℕ) (hj : j < n) : readOut.mem (powers+j) = ((2^j : ℕ) : ℤ) := by
    rw [hReaderKeep _
      (hOutside _ _ _ hj (hPowSeparate routeScratch 4 (by simp)))
      (hOutside _ _ _ hj (hPowSeparate natives 6 (by simp)))
      (hOutside _ _ _ hj (hPowSeparate ctx 43 (by simp)))]
    exact hPowers j hj
  obtain ⟨ready,hLocTrack,hLocN,hLocO,hScatter⟩ := oracleLightSelectorLowCartesianRawSetup_initialized QN QO
    hLocator hB hL hDepth hPowers' (hPowersRegion.trans hFr) (hArenaRegion.trans hFr)
    (hPowSeparate arena (3*n+6) (by simp [n])) hSpace hOne hWord (hPowersLive.mono hReadTrack.keeps) hLocRun
  refine ⟨ready,.seq (r' := readLive)
    (.call (σ' := readOut) hRArgs ?_ hReader hRDepth ?_)
    (.seq (.call (σ' := locOut) hLArgs ?_ hSetupCode hLDepth ?_) (.set hRet trivial)),
    hCtx.mono hLocTrack.keeps,hNativesLive.mono hLocTrack.keeps,hLocN,hLocO,hScatter,hCost,hPost.2⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    trivial
  · change OracleNativeInitializedExec lim P (d+1) reader
      ⟨frame ((List.range 36).map (frame all)),mem⟩ _ _ _ _
    rwa [hArgs0]
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      change frame all 1+2 ∈ readLive
      rw [hF1]
      exact hNativesLive 2 (by decide) (by decide)
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      change frame all 1+3 ∈ readLive
      rw [hF1]
      exact hNativesLive 3 (by decide) (by decide)
    all_goals trivial
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame actualArgs,readOut.mem⟩ _ _ _ _
    rwa [hLocArgsEq]

theorem phaseEmitRegisters_initialized
    {lim : Limits} {P : Program} {d t offset base : ℕ} {a b : State} {r : Set ℤ}
    (slots : List ℕ)
    (h : Exec lim P d (selectorArenaEmit (v base) offset (slots.map v)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorArenaEmit (v base) offset (slots.map v))
      a b t r final ∧ OracleWalshInitializedRange final (a.loc base+offset) slots.length := by
  induction slots generalizing offset a b r t with
  | nil =>
    change Exec lim P d (.set 0 (k 0)) a b t at h
    cases h with
    | set hs => exact ⟨r,.set hs trivial,by intro i hi hj; simp at hj; omega⟩
  | cons slot slots ih =>
    simp only [List.map_cons,selectorArenaEmit] at h ⊢
    cases h with | seq hStore hTail =>
    cases hStore with | store hs hv ha =>
    obtain ⟨final,hTrack,hCells⟩ := ih (r := insert (a.loc base+(offset : ℤ)) r) hTail
    refine ⟨final,.seq (.store hs hv ha (by simp [OracleNativeExpressionReads]) trivial) hTrack,?_⟩
    intro i hi hlo
    by_cases hi0 : i = 0
    · simpa [hi0] using hTrack.keeps (Set.mem_insert (a.loc base+(offset : ℤ)) r)
    · have hlt : i-1 < (slots.length : ℤ) := by simp at hlo; omega
      simpa [Nat.cast_add,add_assoc] using hCells (i-1) (by omega) hlt

/-- Read the two actual route headers and their ranked mask keys before
initializing all six native reader metadata words. -/
theorem oracleLightSelectorLowNativeCartesianMeta_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {count : ℕ}
    (hL : OracleWalshInitializedRange r (a.loc 0) 2) (hR : OracleWalshInitializedRange r (a.loc 1) 2)
    (hMask : OracleWalshInitializedRange r (a.loc 2) count)
    (hRanks : (0 ≤ a.mem (a.loc 0+1).toNat ∧ a.mem (a.loc 0+1).toNat < count) ∧
      (0 ≤ a.mem (a.loc 1+1).toNat ∧ a.mem (a.loc 1+1).toNat < count))
    (h : Exec lim P d selectorLowNativeCartesianMetaBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowNativeCartesianMetaBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 6) 6 := by
  unfold selectorLowNativeCartesianMetaBody at h ⊢
  cases h with | seq h7 h =>
  cases h with | seq h8 h =>
  cases h with | seq h9 h =>
  cases h with | seq h10 h =>
  cases h with | seq h11 h =>
  cases h with | seq h12 h =>
  cases h with | seq h13 h =>
  cases h with | seq h14 h =>
  cases h with | seq hHead hTail =>
  cases h7 with | set h7 =>
  cases h8 with | set h8 =>
  cases h9 with | set h9 =>
  cases h10 with | set h10 =>
  cases h11 with | set h11 =>
  cases h12 with | set h12 =>
  cases h13 with | set h13 =>
  cases h14 with | set h14 =>
  cases hHead with | store hAddr hValue hFit =>
  have h0 : a.loc 0 ∈ r := by simpa only [add_zero] using hL 0 (by decide) (by decide)
  have h1 : a.loc 1 ∈ r := by simpa only [add_zero] using hR 0 (by decide) (by decide)
  have hL1 := hL 1 (by decide) (by decide)
  have hR1 := hR 1 (by decide) (by decide)
  have hml := hMask _ hRanks.1.1 hRanks.1.2
  have hmr := hMask _ hRanks.2.1 hRanks.2.2
  obtain ⟨ready,hTailTrack,hSpan⟩ := phaseEmitRegisters_initialized (r := insert (a.loc 6) r)
    (base := 6) (offset := 1) [8,11,12,13,14] hTail
  have hBase : a.loc 6 ∈ ready := hTailTrack.keeps (Set.mem_insert _ _)
  refine ⟨ready,.seq (.set h7 ?_) (.seq (.set h8 ?_) (.seq (.set h9 ?_) (.seq (.set h10 ?_)
    (.seq (.set h11 ?_) (.seq (.set h12 ?_) (.seq (.set h13 (by simp [OracleNativeExpressionReads]))
    (.seq (.set h14 (by simp [OracleNativeExpressionReads])) (.seq (.store hAddr hValue hFit trivial trivial) ?_)))))))),?_⟩
  · exact ⟨trivial,h0⟩
  · exact ⟨trivial,h1⟩
  · exact ⟨⟨trivial,trivial⟩,hL1⟩
  · exact ⟨⟨trivial,trivial⟩,hR1⟩
  · exact ⟨⟨trivial,trivial⟩,hml⟩
  · exact ⟨⟨trivial,trivial⟩,hmr⟩
  · exact hTailTrack
  · intro i hi hlo
    by_cases hn : i = 0
    · simpa [hn] using hBase
    · have hh := hSpan (i-1) (by omega) (by simp; omega)
      have he : a.loc 6+1+(i-1) = a.loc 6+i := by omega
      simpa [Expr.val,Op.eval,Function.update_of_ne,he] using hh

/-- Load the accepted phase's band and two mask ranks into the actual
route headers, then initialize its native reader metadata. -/
theorem oracleLightSelectorLowRankedPhaseMeta_initialized
    {lim : Limits} {P : Program} {d t pMeta count : ℕ} {a b : State} {r : Set ℤ}
    (hMeta : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hPhase : OracleWalshInitializedRange r (a.loc 0) 8)
    (hCatalog : OracleWalshInitializedRange r (a.loc 2) count)
    (hRanks : (0 ≤ a.mem (a.loc 0+3).toNat ∧ a.mem (a.loc 0+3).toNat < count) ∧
      (0 ≤ a.mem (a.loc 0+4).toNat ∧ a.mem (a.loc 0+4).toNat < count))
    (h : Exec lim P d (selectorLowRankedPhaseMetaBody pMeta) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowRankedPhaseMetaBody pMeta) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 6) 6 := by
  unfold selectorLowRankedPhaseMetaBody at h ⊢
  cases h with | seq hReadB h =>
  cases h with | seq hReadL h =>
  cases h with | seq hReadR h =>
  cases h with | seq hWrite0 h =>
  cases h with | seq hWrite1 h =>
  cases h with | seq hWrite2 h =>
  cases h with | seq hWrite3 hCall =>
  cases hReadB with | set hReadB =>
  cases hReadL with | set hReadL =>
  cases hReadR with | set hReadR =>
  cases hWrite0 with | store hA0 hV0 hF0 =>
  cases hWrite1 with | store hA1 hV1 hF1 =>
  cases hWrite2 with | store hA2 hV2 hF2 =>
  cases hWrite3 with | store hA3 hV3 hF3 =>
  cases hCall with | @call _ _ after _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hMeta,Option.some.injEq] at hCode
  cases hCode
  let route := a.loc 1
  let live := insert (route+3) (insert (route+2) (insert (route+1) (insert route r)))
  let band := a.mem (a.loc 0+2).toNat
  let rankL := a.mem (a.loc 0+3).toNat
  let rankR := a.mem (a.loc 0+4).toNat
  let loaded := Function.update (Function.update (Function.update (Function.update a.mem route.toNat band)
    (route+1).toNat rankL) (route+2).toNat band) (route+3).toNat rankR
  have hR0 : 0 ≤ route := hF0.1
  have hNe (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hne : i ≠ j) :
      (route+i).toNat ≠ (route+j).toNat := by omega
  have hAddr : (route+2+1).toNat = (route+3).toNat := by ring_nf
  have hA : r ⊆ live := by
    intro z hz
    exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
  have hLL : OracleWalshInitializedRange live route 2 := by
    intro i hi hl
    have hn : i = 0 ∨ i = 1 := by omega
    rcases hn with rfl|rfl
    · simp only [add_zero]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hRL : OracleWalshInitializedRange live (route+2) 2 := by
    intro i hi hl
    have hn : i = 0 ∨ i = 1 := by omega
    rcases hn with rfl|rfl
    · simp only [add_zero]
      exact Or.inr (Or.inl rfl)
    · have he : route+2+1 = route+3 := by ring
      rw [he]
      exact Set.mem_insert _ _
  have hRun' : Exec lim P (d+1) selectorLowNativeCartesianMetaBody
      ⟨frame [route,route+2,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],loaded⟩ after work := hRun
  have hLoadedL : loaded (route+1).toNat = rankL := by
    unfold loaded
    rw [Function.update_of_ne (hNe 1 3 (by decide) (by decide) (by decide)),
      Function.update_of_ne (hNe 1 2 (by decide) (by decide) (by decide)),Function.update_self]
  have hLoadedR : loaded (route+2+1).toNat = rankR := by rw [hAddr]; exact Function.update_self ..
  obtain ⟨ready,hTrack,hSpan⟩ := oracleLightSelectorLowNativeCartesianMeta_initialized
    (a := ⟨frame [route,route+2,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],loaded⟩)
    hLL hRL (hCatalog.mono hA) (by simpa [frame,hLoadedL,hLoadedR,rankL,rankR] using hRanks) hRun'
  refine ⟨ready,.seq (.set hReadB ?_) (.seq (.set hReadL ?_) (.seq (.set hReadR ?_)
    (.seq (.store hA0 hV0 hF0 trivial trivial)
    (.seq (.store hA1 hV1 hF1 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA2 hV2 hF2 (by simp [OracleNativeExpressionReads]) trivial)
    (.seq (.store hA3 hV3 hF3 (by simp [OracleNativeExpressionReads]) trivial)
      (.call (σ' := after) hArgs (by simp [OracleNativeExpressionReads]) hMeta hDepth hTrack))))))),?_⟩
  · exact ⟨⟨trivial,trivial⟩,hPhase 2 (by decide) (by decide)⟩
  · exact ⟨⟨trivial,trivial⟩,hPhase 3 (by decide) (by decide)⟩
  · exact ⟨⟨trivial,trivial⟩,hPhase 4 (by decide) (by decide)⟩
  · simpa [frame] using hSpan

/-- The native phase context call reads only its initialized six-word
metadata row and writes the full 43-word physical reader context. -/
theorem oracleLightSelectorLowNativeReaderContext_initialized
    {lim : Limits} {P : Program} {d t pWrite : ℕ} {a b : State} {r : Set ℤ}
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hNatives : OracleWalshInitializedRange r (a.loc 1) 6)
    (hSide : 0 ≤ a.loc 16 ∧ a.loc 16 < 6)
    (h : Exec lim P d (selectorLowNativeReaderContextBody pWrite) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowNativeReaderContextBody pWrite) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) 43 := by
  unfold selectorLowNativeReaderContextBody at h ⊢
  cases h with | @call _ _ target _ _ _ _ work hArgs hCode hDepth hRun =>
  rw [hWrite,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hSpan⟩ := oracleLightWalshLocatorPhysicalContextWrite_initialized (r := r) hRun
  refine ⟨ready,.call (σ' := target) hArgs ?_ hWrite hDepth hTrack,?_⟩
  · intro e he
    change e ∈ [v 0,v 2,v 6,v 10,v 12,v 3,v 5,M (v 1 +' v 16),v 13,
      v 7,v 8,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 7,v 8,k 0,k 0,v 21,v 13,v 11,
      v 12,v 2,v 3,v 4,v 5,v 6,v 9,v 16,v 22,v 23,v 24,v 25,M (v 1 +' k 4),
      M (v 1 +' k 5),v 26,v 27,v 28,v 29,v 30] at he
    have h0 := hNatives (a.loc 16) hSide.1 hSide.2
    have h4 := hNatives 4 (by decide) (by decide)
    have h5 := hNatives 5 (by decide) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,Op.eval,h0,h4,h5]
  · exact hSpan

/-- The ranked setup creates the native metadata and the physical
reader context before the phase locator generation consumes them. -/
theorem oracleLightSelectorLowRankedReaderSetup_initialized
    {lim : Limits} {P : Program} {d t pNative pMeta pContext pWrite count : ℕ}
    {a b : State} {r : Set ℤ}
    (hNative : P[pNative]? = some (selectorLowRankedPhaseMetaBody pMeta))
    (hMeta : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hPhase : OracleWalshInitializedRange r (a.loc 31) 8)
    (hCatalog : OracleWalshInitializedRange r (a.loc 33) count)
    (hRanks : (0 ≤ a.mem (a.loc 31+3).toNat ∧ a.mem (a.loc 31+3).toNat < count) ∧
      (0 ≤ a.mem (a.loc 31+4).toNat ∧ a.mem (a.loc 31+4).toNat < count))
    (hSide : 0 ≤ a.loc 16 ∧ a.loc 16 < 6)
    (h : Exec lim P d (selectorLowRankedReaderSetupBody pNative pContext) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowRankedReaderSetupBody pNative pContext)
      a b t r ready ∧ OracleWalshInitializedRange ready (a.loc 0) 43 ∧
      OracleWalshInitializedRange ready (a.loc 1) 6 := by
  unfold selectorLowRankedReaderSetupBody at h ⊢
  cases h with | seq hMetaCall hContextCall =>
  cases hMetaCall with | @call _ _ metaOut _ _ _ _ metaTime hMetaArgs hMetaCode hMetaDepth hMetaRun =>
  rw [hNative,Option.some.injEq] at hMetaCode
  cases hMetaCode
  let metaState : State := ⟨frame [a.loc 31,a.loc 32,a.loc 33,a.loc 34,a.loc 35,a.loc 9,a.loc 1],a.mem⟩
  have hRunMeta : Exec lim P (d+1) (selectorLowRankedPhaseMetaBody pMeta) metaState metaOut metaTime := hMetaRun
  obtain ⟨metaLive,hMetaTrack,hMetaSpan⟩ := oracleLightSelectorLowRankedPhaseMeta_initialized
    (a := metaState) hMeta (by simpa [metaState,frame] using hPhase)
    (by simpa [metaState,frame] using hCatalog) (by simpa [metaState,frame] using hRanks) hRunMeta
  cases hContextCall with | @call _ _ ctxOut _ _ _ _ ctxTime hCtxArgs hCtxCode hCtxDepth hCtxRun =>
  rw [hContext,Option.some.injEq] at hCtxCode
  cases hCtxCode
  let contextState : State := ⟨frame ((List.range 31).map a.loc),metaOut.mem⟩
  have hFrame (j : ℕ) (hj : j < 31) : contextState.loc j = a.loc j := by
    simp [contextState,frame,List.getD_eq_getElem?_getD,hj]
  have hArgs : (List.range 31).map (fun j => Expr.val
      ⟨Function.update a.loc 36 (metaOut.loc 0),metaOut.mem⟩ (v j)) = (List.range 31).map a.loc := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    exact Function.update_of_ne (show j ≠ 36 by omega) _ _
  have hRunCtx : Exec lim P (d+1) (selectorLowNativeReaderContextBody pWrite) contextState ctxOut ctxTime := by
    change Exec lim P (d+1) _ ⟨frame ((List.range 31).map (fun j => Expr.val
      ⟨Function.update a.loc 36 (metaOut.loc 0),metaOut.mem⟩ (v j))),metaOut.mem⟩ _ _ at hCtxRun
    rwa [hArgs] at hCtxRun
  have hm : OracleWalshInitializedRange metaLive (contextState.loc 1) 6 := by
    rw [hFrame 1 (by decide)]
    simpa [metaState,frame] using hMetaSpan
  have hs : 0 ≤ contextState.loc 16 ∧ contextState.loc 16 < 6 := by rw [hFrame 16 (by decide)]; exact hSide
  obtain ⟨ready,hCtxTrack,hCtxSpan⟩ := oracleLightSelectorLowNativeReaderContext_initialized hWrite hm hs hRunCtx
  refine ⟨ready,.seq (r' := metaLive)
    (.call (σ' := metaOut) hMetaArgs (by simp [OracleNativeExpressionReads]) hNative hMetaDepth hMetaTrack)
    (.call (σ' := ctxOut) hCtxArgs ?_ hContext hCtxDepth ?_),
    by simpa only [hFrame 0 (by decide)] using hCtxSpan,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    trivial
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame ((List.range 31).map (fun j => Expr.val
      ⟨Function.update a.loc 36 (metaOut.loc 0),metaOut.mem⟩ (v j))),metaOut.mem⟩ _ _ _ _
    rwa [hArgs]
  · simpa [metaState,frame] using hMetaSpan.mono hCtxTrack.keeps

set_option maxHeartbeats 2100000 in
theorem oracleLightSelectorLowRankedPhysicalPhaseSetup_fromDecoded_initialized
    {lim : Limits} {P : Program}
    {d t entry pReader pLocators pLocator pBits pLists pNative pMeta pContext pWrite ctx natives normal opposite M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits band
      phase routeScratch masks baseL baseR scatterArena srcN srcO fr : ℕ} {μ : ℕ → ℤ} {out : State} {live : Set ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good) (right : Bool)
    (he : P[entry]? = some (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators))
    (hReader : P[pReader]? = some (selectorLowRankedReaderSetupBody pNative pContext))
    (hSetupCode : P[pLocators]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hNative : P[pNative]? = some (selectorLowRankedPhaseMetaBody pMeta))
    (hMetaCode : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d+2 < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hApart : Apart natives 6 ctx 43) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPhase : phase+8 ≤ lim.space) (hRouteScratch : routeScratch+4 ≤ lim.space)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBand : μ (phase+2) = (band : ℤ)) (hBandFit : (band : ℤ) ≤ lim.word)
    (hMaskL : μ (phase+3) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (phase+4) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hMaskSep : Apart masks good.card routeScratch 4)
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word)
    (hFr : fr ≤ lim.space) (hOne : 1 ≤ lim.word)
    (hNativeRegion : natives+6 ≤ fr) (hPowersRegion : decodePowers+(M+k) ≤ fr)
    (hArenaRegion : scatterArena+3*(M+k)+6 ≤ fr)
    (hSrcN : srcN+(M+k) ≤ fr) (hSrcO : srcO+(M+k) ≤ fr)
    (hDstN : normal+(M+k) ≤ fr) (hDstO : opposite+(M+k) ≤ fr)
    (hPowSeparate : ∀ base len, (base,len) ∈ [(routeScratch,4),(natives,6),(ctx,43),
        (scatterArena,3*(M+k)+6)] → Apart decodePowers (M+k) base len)
    (hKeepLabels : Apart ctx 43 scatterArena (3*(M+k)+6))
    (hKeepMasks : Apart natives 6 scatterArena (3*(M+k)+6))
    (hPowers : ∀ j < M+k, μ (decodePowers+j) = ((2^j : ℕ) : ℤ))
    (hLivePhase : OracleWalshInitializedRange live phase 8)
    (hLiveMasks : OracleWalshInitializedRange live masks good.card)
    (hLivePowers : OracleWalshInitializedRange live decodePowers (M+k : ℕ)) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let args := walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      band bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    let loc := selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right
    let phaseArgs := loc ++ ([phase,routeScratch,masks,baseL,baseR] : List ℤ)
    let allArgs := phaseArgs ++ ([scatterArena,srcN,srcO] : List ℤ)
    let n := M+k
    let locN := scatterArena+n
    let locO := locN+n
    let scatter := locO+n
    Exec lim P d (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators)
      ⟨frame allArgs,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators)
      ⟨frame allArgs,μ⟩ out t live ready ∧
      OracleWalshInitializedRange ready ctx 43 ∧ OracleWalshInitializedRange ready natives 6 ∧
      OracleWalshInitializedRange ready locN n ∧ OracleWalshInitializedRange ready locO n ∧
      OracleWalshInitializedRange ready scatter 6 ∧
      t ≤ selectorLowRankedPhysicalPhaseSetupTime selectorLowRankedReaderSetupTime M k ∧
      Seg out.mem ctx args ∧
      (∀ j : Fin 6, out.mem (scatter+j.val) = ([srcN,srcO,locN,locO,normal,opposite][j.val] : ℤ)) ∧
      (∀ j : Fin n, out.mem (locN+j.val) = ((binaryLocatorIndex M k QL.val (finSumFinEquiv.symm j)).val : ℤ)) ∧
      (∀ j : Fin n, out.mem (locO+j.val) = ((binaryLocatorIndex M k QR.val (finSumFinEquiv.symm j)).val : ℤ)) ∧
      out.mem (natives+2) = (selectorPhysicalGoodMask QL.val : ℤ) ∧
      out.mem (natives+3) = (selectorPhysicalGoodMask QR.val : ℤ) ∧
      ∀ z < fr, Outside routeScratch 4 z → Outside natives 6 z →
        Outside ctx 43 z → Outside scatterArena (3*n+6) z → out.mem z = μ z := by
  intro ptrL ptrR args loc phaseArgs allArgs n locN locO scatter hRun
  have hFound := selectorLowRankedReaderSetup_meets (d := d+1) good QL QR right hReader hNative hMetaCode hContext hWrite
    hDepth hDst hMeta hApart hSpace hPhase hRouteScratch hMaskRegion hRegionL hRegionR hBand hBandFit
    hMaskL hMaskR hMaskSep hLoadMask hWord hInputFit
  have hReadTrack (after : State) (work : ℕ)
      (h : Exec lim P (d+1) (selectorLowRankedReaderSetupBody pNative pContext)
        ⟨frame phaseArgs,μ⟩ after work) :
      ∃ ready, OracleNativeInitializedExec lim P (d+1) (selectorLowRankedReaderSetupBody pNative pContext)
        ⟨frame phaseArgs,μ⟩ after work live ready ∧
        OracleWalshInitializedRange ready ctx 43 ∧ OracleWalshInitializedRange ready natives 6 := by
    have hRankL := (selectorPhysicalGoodRank good QL).isLt
    have hRankR := (selectorPhysicalGoodRank good QR).isLt
    have hRanks :
        (0 ≤ μ (phase+3) ∧ μ (phase+3) < good.card) ∧ (0 ≤ μ (phase+4) ∧ μ (phase+4) < good.card) := by
      rw [hMaskL,hMaskR]
      exact ⟨⟨by positivity,by exact_mod_cast hRankL⟩,⟨by positivity,by exact_mod_cast hRankR⟩⟩
    have hAddr3 : ((phase : ℤ)+3).toNat = phase+3 := by omega
    have hAddr4 : ((phase : ℤ)+4).toNat = phase+4 := by omega
    obtain ⟨ready,hTrack,hCtx,hNative⟩ := oracleLightSelectorLowRankedReaderSetup_initialized
      (a := ⟨frame phaseArgs,μ⟩) hNative hMetaCode hContext hWrite (by exact hLivePhase) (by exact hLiveMasks)
      (by
        change (0 ≤ μ ((phase : ℤ)+3).toNat ∧ μ ((phase : ℤ)+3).toNat < good.card) ∧
          (0 ≤ μ ((phase : ℤ)+4).toNat ∧ μ ((phase : ℤ)+4).toNat < good.card)
        rwa [hAddr3,hAddr4])
      (by
        change 0 ≤ walshLocatorBitWord right ∧ walshLocatorBitWord right < 6
        cases right <;> decide) h
    exact ⟨ready,hTrack,hCtx,hNative⟩
  exact oracleLightSelectorLowRankedPhysicalPhaseSetup_initialized phaseArgs args rfl rfl QL.val QR.val
    he hSetupCode hLocator hB hL hDepth hSpace hFr hOne rfl rfl rfl rfl rfl rfl
    hNativeRegion hPowersRegion hArenaRegion hSrcN hSrcO hDstN hDstO hPowSeparate
    hKeepLabels hKeepMasks hPowers hWord hReader hLivePowers hFound hReadTrack hRun


/-- The enclosing phase entry reads its configuration
and decoded record fields, then forwards the initializer's authenticated
memory and live regions to the batch call. -/
theorem oracleLightSelectorLowInitializedPhase_initialized
    {lim : Limits} {P : Program} {d t pSetup pBatch cfg record dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {setup batch : Stmt}
    (phaseReady : (ℕ → ℤ) → Set ℤ → Prop)
    (hSetup : P[pSetup]? = some setup) (hBatch : P[pBatch]? = some batch)
    (hCfg : OracleWalshInitializedRange r cfg 44)
    (hRecord : OracleWalshInitializedRange r record 8)
    (h : Exec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hPrepare : ∀ after work,
      Exec lim P (d+1) setup ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work r ready ∧ phaseReady after.mem ready)
    (hRun : ∀ (before after : State) work ready, r ⊆ ready → phaseReady before.mem ready →
      Exec lim P (d+1) batch ⟨frame [cfg,record,dst],before.mem⟩ after work →
      ∃ ready', OracleNativeInitializedExec lim P (d+1) batch
        ⟨frame [cfg,record,dst],before.mem⟩ after work ready ready') :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t r ready := by
  let phaseExpr (j : ℕ) : Expr := if j = 31 then v 1 else
    match selectorLowPhaseHeaderField j with
    | some off => M (v 1 +' k off)
    | none => M (v 0 +' k (5+j))
  let a := State.mk (frame [cfg,record,dst]) μ
  have hHeader : ((List.range 39).map phaseExpr).map (·.val a) = selectorLowPhaseHeaderArgs μ cfg record := by
    simp only [selectorLowPhaseHeaderArgs,List.map_map]
    apply List.map_congr_left
    intro j hj
    by_cases hPointer : j = 31
    · simp [phaseExpr,a,frame,hPointer,Expr.val]
    · cases hField : selectorLowPhaseHeaderField j with
      | some off =>
        simp only [Function.comp_apply,phaseExpr,hPointer,hField,ite_false]
        change μ ((record : ℤ)+(off : ℤ)).toNat = μ (record+off)
        rw [← Nat.cast_add,Int.toNat_natCast]
      | none =>
        simp only [Function.comp_apply,phaseExpr,hPointer,hField,ite_false]
        change μ ((cfg : ℤ)+((5+j : ℕ) : ℤ)).toNat = μ (cfg+5+j)
        rw [← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
  unfold selectorLowInitializedPhaseBody at h ⊢
  cases h with | seq hPrep hCall =>
  cases hPrep with | @call _ _ initialized _ _ _ _ prepTime hPrepArgs hPrepCode hPrepDepth hPrep =>
  rw [hSetup,Option.some.injEq] at hPrepCode
  cases hPrepCode
  have hPrep' : Exec lim P (d+1) setup ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ initialized prepTime := by
    change Exec lim P (d+1) setup ⟨frame (((List.range 39).map phaseExpr).map (·.val a)),μ⟩
      initialized prepTime at hPrep
    rwa [hHeader] at hPrep
  obtain ⟨ready,hTracked,hReady⟩ := hPrepare initialized prepTime hPrep'
  cases hCall with | @call _ _ batchOut _ _ _ _ batchTime hBatchArgs hBatchCode hBatchDepth hCall =>
  rw [hBatch,Option.some.injEq] at hBatchCode
  cases hBatchCode
  obtain ⟨final,hBatchTrack⟩ := hRun initialized batchOut batchTime ready hTracked.keeps hReady
    (by simpa [frame,Expr.val,Function.update_of_ne] using hCall)
  refine ⟨final,.seq (r' := ready)
    (.call (σ' := initialized) hPrepArgs ?_ hSetup hPrepDepth ?_)
    (.call (σ' := batchOut) hBatchArgs (by simp [OracleNativeExpressionReads]) hBatch hBatchDepth ?_)⟩
  · intro e he
    change e ∈ (List.range 39).map phaseExpr at he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have hJ := List.mem_range.mp hj
    by_cases hPointer : j = 31
    · simp [phaseExpr,hPointer,OracleNativeExpressionReads]
    · cases hField : selectorLowPhaseHeaderField j with
      | some off =>
        have hOff : off < 8 := by
          unfold selectorLowPhaseHeaderField at hField
          split at hField <;> (simp at hField <;> omega)
        simp only [phaseExpr,hPointer,hField,ite_false]
        refine ⟨⟨trivial,trivial⟩,?_⟩
        change (record : ℤ)+off ∈ r
        exact hRecord off (by positivity) (by exact_mod_cast hOff)
      | none =>
        simp only [phaseExpr,hPointer,hField,ite_false]
        refine ⟨⟨trivial,trivial⟩,?_⟩
        change (cfg : ℤ)+((5+j : ℕ) : ℤ) ∈ r
        exact hCfg (5+j) (by positivity) (by omega)
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame (((List.range 39).map phaseExpr).map (·.val a)),μ⟩ _ _ _ _
    rwa [hHeader]
  · simpa [frame,Expr.val,Function.update_of_ne] using hBatchTrack

/-- Track the reads from the decoded phase and native mask pair and the
six metadata stores consumed by the weighted reader. -/
theorem oracleLightSelectorLowNativeMaskPairMeta_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {live : Set ℤ}
    (hPhase : OracleWalshInitializedRange live (a.loc 0) 5)
    (hPair : OracleWalshInitializedRange live (a.loc 1) 2)
    (h : Exec lim P d selectorLowNativeMaskPairMetaBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowNativeMaskPairMetaBody a b t live ready ∧
      OracleWalshInitializedRange ready (a.loc 5) 6 := by
  unfold selectorLowNativeMaskPairMetaBody at h ⊢
  cases h with | seq h6 h =>
  cases h with | seq h7 h =>
  cases h with | seq h8 h =>
  cases h with | seq h9 h =>
  cases h with | seq h10 h =>
  cases h with | seq h11 h =>
  cases h with | seq h12 h =>
  cases h with | seq hHead hTail =>
  cases h6 with | set h6 =>
  cases h7 with | set h7 =>
  cases h8 with | set h8 =>
  cases h9 with | set h9 =>
  cases h10 with | set h10 =>
  cases h11 with | set h11 =>
  cases h12 with | set h12 =>
  cases hHead with | store hAddr hValue hFit =>
  have h2 := hPhase 2 (by decide) (by decide)
  have h3 := hPhase 3 (by decide) (by decide)
  have h4 := hPhase 4 (by decide) (by decide)
  have h0 : a.loc 1 ∈ live := by simpa only [add_zero] using hPair 0 (by decide) (by decide)
  have h1 := hPair 1 (by decide) (by decide)
  obtain ⟨ready,hTailTrack,hSpan⟩ := phaseEmitRegisters_initialized (r := insert (a.loc 5) live)
    (base := 5) (offset := 1) [6,9,10,11,12] hTail
  have hBase : a.loc 5 ∈ ready := hTailTrack.keeps (Set.mem_insert _ _)
  refine ⟨ready,.seq (.set h6 ?_) (.seq (.set h7 ?_) (.seq (.set h8 ?_) (.seq (.set h9 ?_)
    (.seq (.set h10 ?_) (.seq (.set h11 (by simp [OracleNativeExpressionReads]))
    (.seq (.set h12 (by simp [OracleNativeExpressionReads]))
      (.seq (.store hAddr hValue hFit trivial trivial) hTailTrack))))))),?_⟩
  · exact ⟨⟨trivial,trivial⟩,h2⟩
  · exact ⟨⟨trivial,trivial⟩,h3⟩
  · exact ⟨⟨trivial,trivial⟩,h4⟩
  · exact ⟨trivial,h0⟩
  · exact ⟨⟨trivial,trivial⟩,h1⟩
  · intro i hi hlo
    by_cases hn : i = 0
    · simpa [hn] using hBase
    · have hh := hSpan (i-1) (by omega) (by simp; omega)
      have he : a.loc 5+1+(i-1) = a.loc 5+i := by omega
      simpa [Expr.val,Op.eval,Function.update_of_ne,he] using hh

end APSPResearch

end

/-! ### merged from `SelectorArenaFixedMenuInstall` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorArenaMenuWords_source_end (left right : List SelectorArenaMenuAction)
    (a : SelectorArenaMenuAction) :
    let menu := left++a::right
    7*menu.length+(selectorArenaMenuPayload left).length+a.words.length ≤
      (selectorArenaMenuWords menu).length := by
  intro menu
  have hp : (selectorArenaMenuPayload menu).length =
      (selectorArenaMenuPayload left).length+a.words.length+(selectorArenaMenuPayload right).length := by
    simp [menu,selectorArenaMenuPayload,Nat.add_assoc]
  change 7*menu.length+(selectorArenaMenuPayload left).length+a.words.length ≤ (selectorArenaMenuWords menu).length
  simp only [selectorArenaMenuWords,List.length_append,selectorArenaMenuHeaders_length,hp]
  omega

/-- Resolve and install one action from the resident fixed catalog.
The action index selects the coefficients at runtime. -/
def selectorArenaMenuInstallActionBody (pLookup pCopy : ℕ) : Stmt :=
  .call pLookup [v 0,v 1,v 2] 4 ;;
  .call pCopy [v 4,M (v 2),v 3] 0

set_option maxHeartbeats 1300000 in
theorem selectorArenaMenuInstallAction_meets {lim : Limits} {P : Program}
    {d entry pLookup pCopy catalog tmp start : ℕ} {μ : ℕ → ℤ}
    (left right : List SelectorArenaMenuAction) (a : SelectorArenaMenuAction)
    (he : P[entry]? = some (selectorArenaMenuInstallActionBody pLookup pCopy))
    (hl : P[pLookup]? = some selectorArenaMenuLookupBody)
    (hc : P[pCopy]? = some selectorArenaCoefficientCatalogBody)
    (hDepth : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (hSmall : (7 : ℤ) ≤ lim.word)
    (hCatalog : catalog+(selectorArenaMenuWords (left++a::right)).length ≤ lim.space)
    (hTmp : tmp < lim.space)
    (hKeep : Outside catalog (selectorArenaMenuWords (left++a::right)).length tmp)
    (hDest : start+2+a.words.length ≤ lim.space)
    (hApart : Apart catalog (selectorArenaMenuWords (left++a::right)).length (start+2) a.words.length)
    (hLoad : Seg μ catalog (selectorArenaMenuWords (left++a::right))) :
    Meets lim P entry d [catalog,left.length,tmp,start] μ (20*a.words.length+170)
      (fun _ out => Seg out (start+2) a.words ∧
        ∀ z, z ≠ tmp → Outside (start+2) a.words.length z → out z = μ z) := by
  let full := (selectorArenaMenuWords (left++a::right)).length
  let off := 7*(left++a::right).length+(selectorArenaMenuPayload left).length
  have hEnd : off+a.words.length ≤ full := selectorArenaMenuWords_source_end left right a
  have hSrc : catalog+off+a.words.length ≤ lim.space := by
    change catalog+full ≤ lim.space at hCatalog
    omega
  have hForHeader : Outside (catalog+7*left.length) 7 tmp := by
    have hHeaders : 7*left.length+7 ≤ full := by
      unfold full selectorArenaMenuWords
      rw [List.length_append,selectorArenaMenuHeaders_length]
      simp [Nat.mul_add]
      omega
    change Outside catalog full tmp at hKeep
    unfold Outside at *
    omega
  have hRun := selectorArenaMenuLookup_meets (d := d+1) left right a hl hw hSmall hCatalog
    hTmp hForHeader hLoad
  apply Meets.of_body he
  unfold selectorArenaMenuInstallActionBody
  light_call hRun using off with ret mid hMid
  obtain ⟨rfl,hLen,hFrame⟩ := hMid
  have hData := (selectorArenaMenuWords_loaded left right a hLoad).2
  have hDataMid : Seg mid (catalog+off) a.words := by
    apply hData.congr
    intro j hj
    apply hFrame
    change Outside catalog full tmp at hKeep
    unfold Outside at *
    omega
  have hSourceApart : Apart (catalog+off) a.words.length (start+2) a.words.length := by
    change Apart catalog full (start+2) a.words.length at hApart
    unfold Apart at *
    omega
  have hCopy := selectorArenaCoefficientCatalog_meets (d := d+1) a.words hc hw hSrc hDest
    hSourceApart hDataMid
  exact Ends.callTo hCopy (fun _ _ h =>
    ⟨h.1,fun z hne hz => (h.2 z hz).trans (hFrame z (by unfold Outside; omega))⟩)
    (by light_side [off,hLen]) hDepth (by light_time)

end APSPResearch

end

-- ported by pkg/scripts/port.py

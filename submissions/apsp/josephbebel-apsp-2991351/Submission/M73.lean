import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Submission.M37
import Submission.M4
import Submission.M40
import Submission.M45
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M67
import Submission.M68
import Submission.M71
import Submission.M72

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightConfiguredPackedPhaseInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowPackedPhaseOffset (i : ℕ) : ℕ :=
  if i = 2 then 63 else if i < 2 then 68+i else 67+i

private def selectorLowPackedPhaseArg (i : ℕ) : Expr :=
  if i = 12 then v 2 else M (v 0 +' k (selectorLowPackedPhaseOffset i))

/-- Use the saved bucket count and a dedicated static configuration tail
to invoke the packed key, descriptor, and shared-root planner. -/
def selectorLowConfiguredPackedPhaseBody (pPacked : ℕ) : Stmt :=
  .call pPacked ((List.range 13).map selectorLowPackedPhaseArg) 0

def selectorLowConfiguredPackedPhaseArgs (μ : ℕ → ℤ) (cfg dst : ℕ) : List ℤ :=
  (List.range 13).map fun i =>
    if i = 12 then (dst : ℤ) else μ (cfg+selectorLowPackedPhaseOffset i)

/-- The static tail stores the key and root parameters in call order.
The current bucket supplies its own count and the caller supplies its output. -/
theorem selectorLowConfiguredPackedPhaseArgs_eq {μ : ℕ → ℤ}
    {cfg dst keyContext keys count k powers radices recordContext jobs
      rootContext rootBase rootCount rootWidth : ℕ}
    (hCount : μ (cfg+63) = (count : ℤ))
    (hStatic : Seg μ (cfg+68) ([keyContext,keys,k,powers,radices,recordContext,
      jobs,rootContext,rootBase,rootCount,rootWidth] : List ℤ)) :
    selectorLowConfiguredPackedPhaseArgs μ cfg dst = ([keyContext,keys,count,k,powers,radices,
      recordContext,jobs,rootContext,rootBase,rootCount,rootWidth,dst] : List ℤ) := by
  simp [selectorLowConfiguredPackedPhaseArgs,selectorLowPackedPhaseOffset,List.range_succ,hCount]
  exact ⟨hStatic 0 (by simp),hStatic 1 (by simp),hStatic 2 (by simp),
    hStatic 3 (by simp),hStatic 4 (by simp),hStatic 5 (by simp),hStatic 6 (by simp),
    hStatic 7 (by simp),hStatic 8 (by simp),hStatic 9 (by simp),hStatic 10 (by simp)⟩

private theorem selectorLowPackedPhaseOffset_lt {i : ℕ} (hi : i < 12) :
    selectorLowPackedPhaseOffset i < 79 := by
  unfold selectorLowPackedPhaseOffset
  split
  · decide
  · split <;> omega

private theorem selectorLowPackedPhaseArg_val (μ : ℕ → ℤ) (cfg record dst i : ℕ) :
    (selectorLowPackedPhaseArg i).val ⟨frame [cfg,record,dst],μ⟩ =
      if i = 12 then (dst : ℤ) else μ (cfg+selectorLowPackedPhaseOffset i) := by
  unfold selectorLowPackedPhaseArg
  split
  · rfl
  · change μ ((cfg : ℤ)+(selectorLowPackedPhaseOffset i : ℕ)).toNat = _
    rw [← Nat.cast_add,Int.toNat_natCast]

theorem selectorLowConfiguredPackedPhase_meets {lim : Limits} {P : Program}
    {d entry pPacked cfg record dst fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowConfiguredPackedPhaseBody pPacked))
    (hDepth : d < lim.depth) (hCfg : cfg+79 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPacked : Meets lim P pPacked (d+1) (selectorLowConfiguredPackedPhaseArgs μ cfg dst) μ fuel post) :
    Meets lim P entry d [cfg,record,dst] μ (fuel+110) post := by
  apply Meets.of_body he
  unfold selectorLowConfiguredPackedPhaseBody
  refine Ends.callTo hPacked (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hiBound := List.mem_range.mp hi
      unfold selectorLowPackedPhaseArg
      split
      · trivial
      · have ho := selectorLowPackedPhaseOffset_lt (by omega : i < 12)
        simp [Expr.Safe,Limits.Addr,abs_le]
        omega
    · unfold selectorLowConfiguredPackedPhaseArgs
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => selectorLowPackedPhaseArg_val μ cfg record dst i)
  · have hc : ((List.range 13).map selectorLowPackedPhaseArg |>.map Expr.cost).sum ≤ 100 := by decide +kernel
    omega

theorem oracleLightSelectorLowConfiguredPackedPhase_initialized
    {lim : Limits} {P : Program} {d t pPacked cfg record dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {packed : Stmt}
    (Ready : (ℕ → ℤ) → Set ℤ → Prop)
    (hPacked : P[pPacked]? = some packed)
    (hCount : (cfg : ℤ)+63 ∈ r)
    (hTail : OracleWalshInitializedRange r ((cfg : ℤ)+68) 11)
    (h : Exec lim P d (selectorLowConfiguredPackedPhaseBody pPacked)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hRun : ∀ after work,
      Exec lim P (d+1) packed ⟨frame (selectorLowConfiguredPackedPhaseArgs μ cfg dst),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) packed
        ⟨frame (selectorLowConfiguredPackedPhaseArgs μ cfg dst),μ⟩ after work r ready ∧ Ready after.mem ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowConfiguredPackedPhaseBody pPacked)
      ⟨frame [cfg,record,dst],μ⟩ out t r ready ∧ Ready out.mem ready := by
  have hArgs : ((List.range 13).map selectorLowPackedPhaseArg).map
      (·.val ⟨frame [cfg,record,dst],μ⟩) = selectorLowConfiguredPackedPhaseArgs μ cfg dst := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => selectorLowPackedPhaseArg_val μ cfg record dst i)
  unfold selectorLowConfiguredPackedPhaseBody at h ⊢
  cases h with | @call _ _ after _ _ _ _ work hSafe hCode hDepth hTrace =>
  rw [hPacked,Option.some.injEq] at hCode
  cases hCode
  rw [hArgs] at hTrace
  obtain ⟨ready,hTrack,hReady⟩ := hRun after work hTrace
  refine ⟨ready,.call (σ' := after) hSafe ?_ hPacked hDepth ?_,hReady⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hiBound := List.mem_range.mp hi
    unfold selectorLowPackedPhaseArg
    split
    · trivial
    · have ho := selectorLowPackedPhaseOffset_lt (by omega : i < 12)
      refine ⟨⟨trivial,trivial⟩,?_⟩
      change (cfg : ℤ)+(selectorLowPackedPhaseOffset i : ℕ) ∈ r
      by_cases hIsCount : i = 2
      · simpa [selectorLowPackedPhaseOffset,hIsCount] using hCount
      · have hlo : 68 ≤ selectorLowPackedPhaseOffset i := by
          unfold selectorLowPackedPhaseOffset
          rw [if_neg hIsCount]
          split <;> omega
        have heq : (cfg : ℤ)+(selectorLowPackedPhaseOffset i : ℕ) =
            ((cfg : ℤ)+68)+((selectorLowPackedPhaseOffset i-68 : ℕ) : ℤ) := by omega
        rw [heq]
        exact hTail ((selectorLowPackedPhaseOffset i-68 : ℕ) : ℤ)
          (by positivity) (by omega)
  · rwa [hArgs]


/-- The decoded phase's verified setup feeds the packed planner through
the concrete bucket/configuration adapter. -/
theorem oracleLightSelectorLowInitializedPackedPhase_initialized
    {lim : Limits} {P : Program} {d t pSetup pBatch pPacked cfg record dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {setup packed : Stmt}
    (phaseReady : (ℕ → ℤ) → Set ℤ → Prop)
    (hSetup : P[pSetup]? = some setup)
    (hBatch : P[pBatch]? = some (selectorLowConfiguredPackedPhaseBody pPacked))
    (hPacked : P[pPacked]? = some packed)
    (hCfg : OracleWalshInitializedRange r cfg 44)
    (hCount : (cfg : ℤ)+63 ∈ r)
    (hTail : OracleWalshInitializedRange r ((cfg : ℤ)+68) 11)
    (hRecord : OracleWalshInitializedRange r record 8)
    (h : Exec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hPrepare : ∀ after work,
      Exec lim P (d+1) setup ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work r ready ∧ phaseReady after.mem ready)
    (hRun : ∀ (before after : State) work ready, r ⊆ ready → phaseReady before.mem ready →
      Exec lim P (d+2) packed ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) packed
        ⟨frame (selectorLowConfiguredPackedPhaseArgs before.mem cfg dst),before.mem⟩ after work ready final) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t r ready := by
  apply oracleLightSelectorLowInitializedPhase_initialized phaseReady hSetup hBatch hCfg hRecord h hPrepare
  intro before after work ready hKeep hReady hBatchTrace
  obtain ⟨final,hTrack,_⟩ := oracleLightSelectorLowConfiguredPackedPhase_initialized (fun _ _ => True)
    hPacked (hKeep hCount) (hTail.mono hKeep) hBatchTrace (fun after' work' hRunTrace => by
      obtain ⟨final,hRunTrack⟩ := hRun before after' work' ready hKeep hReady hRunTrace
      exact ⟨final,hRunTrack,trivial⟩)
  exact ⟨final,hTrack⟩

end APSPResearch

end

/-! ### merged from `OracleLightPackedPhaseConfigWriterInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedPhaseConfigRegisters : List ℕ := (List.range 11).map (·+1)

/-- Install the static packed planner fields once, leaving the bucket
count and the phase decoder in their existing slots. -/
def selectorLowPackedPhaseConfigWriteBody : Stmt :=
  selectorArenaEmit (v 0) 68 (packedPhaseConfigRegisters.map v)

theorem selectorLowPackedPhaseConfigWrite_meets
    {lim : Limits} {P : Program} {d entry cfg : ℕ} {μ : ℕ → ℤ}
    (fields : List ℤ) (hLen : fields.length = 11)
    (he : P[entry]? = some selectorLowPackedPhaseConfigWriteBody)
    (hCfg : cfg+79 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word) :
    Meets lim P entry d ((cfg : ℤ)::fields) μ 57 (fun _ out =>
      Seg out (cfg+68) fields ∧ SameOutside μ out (cfg+68) 11) := by
  have hLength : (packedPhaseConfigRegisters.map v).length = fields.length := by
    simp [packedPhaseConfigRegisters,hLen]
  apply Meets.of_body he
  unfold selectorLowPackedPhaseConfigWriteBody
  refine (selectorArenaEmit_ends ((cfg : ℤ)::fields) (v 0) cfg 68
    (packedPhaseConfigRegisters.map v) fields μ hLength (by simpa [packedPhaseConfigRegisters] using hCfg)
    hSpace (by intro; light_side) ?_).mono (by decide) ?_
  · intro i hi mem
    have hi' : i < fields.length := hLength ▸ hi
    have hFit := hFields fields[i] (List.getElem_mem hi')
    simp [packedPhaseConfigRegisters,Expr.Gives,frame,List.getD_eq_getElem?_getD,hi',abs_le] at *
  · intro out h
    simpa [packedPhaseConfigRegisters] using h

theorem oracleLightSelectorLowPackedPhaseConfigWrite_initialized
    {lim : Limits} {P : Program} {d t entry cfg : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (fields : List ℤ) (hLen : fields.length = 11)
    (he : P[entry]? = some selectorLowPackedPhaseConfigWriteBody)
    (hCfg : cfg+79 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word)
    (h : Exec lim P d selectorLowPackedPhaseConfigWriteBody
      ⟨frame ((cfg : ℤ)::fields),μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowPackedPhaseConfigWriteBody
      ⟨frame ((cfg : ℤ)::fields),μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready ((cfg : ℤ)+68) 11 ∧
      Seg out.mem (cfg+68) fields ∧ SameOutside μ out.mem (cfg+68) 11 ∧ t ≤ 57 := by
  obtain ⟨ready,hTrack,hLive⟩ := oracleLightStoreRegisterList_initialized
    (r := r) (offset := 68) packedPhaseConfigRegisters h
  obtain ⟨body,hCode,reference,spent,hRef,hTime,hPost⟩ :=
    selectorLowPackedPhaseConfigWrite_meets (d := d) (μ := μ) fields hLen he hCfg hSpace hFields
  rw [he,Option.some.injEq] at hCode
  subst body
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  exact ⟨ready,hTrack,by simpa [frame,packedPhaseConfigRegisters] using hLive,hPost.1,hPost.2,hTime⟩

end APSPResearch

end

/-! ### merged from `OracleLightNormalizeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def pairedNormArgs : List Expr := [M (v 1 +' v 7) +' M (v 2 +' v 7),v 4,v 5,v 6]

private def pairedNormRound (p : ℕ) : Stmt :=
  .seq (.seq (.call p pairedNormArgs 8) (.store (v 0 +' v 7) (v 8))) (.set 7 (v 7 +' k 1))

private def pairedNormLoop (p : ℕ) : Stmt := .while (v 7 <' v 3) (pairedNormRound p)

private theorem pairedNormRound_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {a b : State} {r : Set ℤ}
    (he : P[p]? = some exactQuotientBody)
    (h : Exec lim P d (pairedNormRound p) a b t)
    (hLo : a.loc 1+a.loc 7 ∈ r) (hHi : a.loc 2+a.loc 7 ∈ r)
    (hPowers : oracleLightDenseSpan r (a.loc 5) (a.loc 6)) :
    OracleNativeInitializedExec lim P d (pairedNormRound p) a b t r (insert (a.loc 0+a.loc 7) r) ∧
      (∀ i, i ≠ 7 → i ≠ 8 → b.loc i = a.loc i) ∧ b.loc 7 = a.loc 7+1 := by
  unfold pairedNormRound at h ⊢
  cases h with | seq hStep hInc =>
  cases hStep with | seq hCall hStore =>
  cases hCall with | call hSafe hLookup hDepth hRun =>
  rw [he,Option.some.injEq] at hLookup
  cases hLookup
  have hRun' := oracleLightExactQuotient_initialized hRun
    (by simpa [pairedNormArgs,frame,Expr.val,oracleLightDenseSpan] using hPowers)
  cases hStore with | store hAddr hVal hWrite =>
  cases hInc with | set hStep =>
  refine ⟨.seq (.seq (.call hSafe ?_ he hDepth hRun')
    (.store hAddr hVal hWrite ⟨trivial,trivial⟩ trivial)) (.set hStep ⟨trivial,trivial⟩),?_,?_⟩
  · intro e he
    simp only [pairedNormArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨⟨⟨trivial,trivial⟩,hLo⟩,⟨⟨trivial,trivial⟩,hHi⟩⟩
    · trivial
    · trivial
    · trivial
  · intro i h7 h8
    simp [Function.update_of_ne,h7,h8]
  · simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem pairedNormLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {prog : Stmt} {a b : State} {r : Set ℤ}
    (he : P[p]? = some exactQuotientBody)
    (h : Exec lim P d prog a b t) (hCode : prog = pairedNormLoop p)
    (hStart : 0 ≤ a.loc 7)
    (hLo : oracleLightDenseSpan r (a.loc 1) (a.loc 3))
    (hHi : oracleLightDenseSpan r (a.loc 2) (a.loc 3))
    (hPowers : oracleLightDenseSpan r (a.loc 5) (a.loc 6)) :
    ∃ r', OracleNativeInitializedExec lim P d prog a b t r r' ∧
      ∀ i : ℤ, a.loc 7 ≤ i → i < a.loc 3 → a.loc 0+i ∈ r' := by
  induction h generalizing r with
  | whileFalse hs hc =>
    cases hCode
    refine ⟨r,.whileFalse hs hc ⟨trivial,trivial⟩,?_⟩
    change ¬ _ < _ at hc
    intro i hi hEnd
    exact (hc (lt_of_le_of_lt hi hEnd)).elim
  | @whileTrue _ a mid _ _ _ _ _ hs hc hRound hTail _ ihTail =>
    cases hCode
    have hLT : a.loc 7 < a.loc 3 := hc
    obtain ⟨hRound',hLoc,hInc⟩ := pairedNormRound_initialized he hRound
      (hLo _ hStart hLT) (hHi _ hStart hLT) hPowers
    obtain ⟨r',hTail',hRows⟩ := ihTail rfl (by omega) (by
      rw [hLoc 1 (by decide) (by decide),hLoc 3 (by decide) (by decide)]
      exact fun i hi hEnd => hRound'.keeps (hLo i hi hEnd)) (by
      rw [hLoc 2 (by decide) (by decide),hLoc 3 (by decide) (by decide)]
      exact fun i hi hEnd => hRound'.keeps (hHi i hi hEnd)) (by
      rw [hLoc 5 (by decide) (by decide),hLoc 6 (by decide) (by decide)]
      exact fun i hi hEnd => hRound'.keeps (hPowers i hi hEnd))
    refine ⟨r',.whileTrue hs hc ⟨trivial,trivial⟩ hRound' hTail',?_⟩
    intro i hi hEnd
    by_cases hEq : i = a.loc 7
    · subst i
      exact hTail'.keeps (Set.mem_insert ..)
    · rw [← hLoc 0 (by decide) (by decide)]
      exact hRows i (by omega) (by rwa [hLoc 3 (by decide) (by decide)])
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each quotient reads the two signed numerator arrays and the same
initialized power table, then writes its output to the payload array. -/
theorem normalizePairedCounts_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {a b : State} {r : Set ℤ}
    (he : P[p]? = some exactQuotientBody)
    (h : Exec lim P d (normalizePairedCountsBody p) a b t)
    (hLo : oracleLightDenseSpan r (a.loc 1) (a.loc 3))
    (hHi : oracleLightDenseSpan r (a.loc 2) (a.loc 3))
    (hPowers : oracleLightDenseSpan r (a.loc 5) (a.loc 6)) :
    ∃ r', OracleNativeInitializedExec lim P d (normalizePairedCountsBody p) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) (a.loc 3) := by
  unfold normalizePairedCountsBody Stmt.for at h ⊢
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hOut with | set hOut =>
  obtain ⟨r',hLoop',hRows⟩ := pairedNormLoop_initialized he hLoop rfl (by simp [Expr.val])
    (by simpa [Function.update_of_ne] using hLo) (by simpa [Function.update_of_ne] using hHi)
    (by simpa [Function.update_of_ne] using hPowers)
  refine ⟨r',.seq (.seq (.set hSafe trivial) hLoop') (.set hOut trivial),?_⟩
  intro i hi hEnd
  exact hRows i hi hEnd


/-- Run native bit-count and power-table preparation before the
normalizer. The only initialized input ranges are the two signed
numerator arrays. -/
theorem prepareFoldedNormalize_initialized
    {lim : Limits} {P : Program} {d t pBits pPow pNorm pQuot s : ℕ}
    {a b : State} {r : Set ℤ}
    (hBits : P[pBits]? = some blockBitsBody)
    (hPow : P[pPow]? = some powTableBody)
    (hNorm : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (prepareFoldedNormalizeBody pBits pPow pNorm) a b t)
    (hS : a.loc 6 = s)
    (hSizeFit : (Nat.size s : ℤ) ≤ lim.word)
    (hMax : (2 : ℤ)^Nat.size s ≤ lim.word)
    (hDest : 0 ≤ a.loc 5)
    (hLo : oracleLightDenseSpan r (a.loc 1) (a.loc 3))
    (hHi : oracleLightDenseSpan r (a.loc 2) (a.loc 3)) :
    ∃ r', OracleNativeInitializedExec lim P d (prepareFoldedNormalizeBody pBits pPow pNorm) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) (a.loc 3) := by
  unfold prepareFoldedNormalizeBody at h ⊢
  cases h with | seq hBitsCall hTail =>
  have hbitSpec := oracleLightNativeCall_post
    (by simpa [Expr.val,hS] using blockBits_meets (d := d+1) (μ := a.mem) hBits hMax hSizeFit)
    hBitsCall
  cases hBitsCall with | @call _ _ counted _ _ _ _ _ hSafeBits hLookBits hDBits hExecBits =>
  rw [hBits,Option.some.injEq] at hLookBits
  cases hLookBits
  have hBit : counted.loc 0 = (Nat.size s : ℤ) := hbitSpec.1
  obtain ⟨rBits,hTrackBits⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hExecBits (by simp) (by decide) r
  cases hTail with | seq hPowCall hTail =>
  cases hPowCall with | call hSafePow hLookPow hDPow hExecPow =>
  rw [hPow,Option.some.injEq] at hLookPow
  cases hLookPow
  obtain ⟨rPow,hTrackPow,hPowers,_⟩ := oracleNativePowerTable_initialized (r := rBits)
    hExecPow (by simpa [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne] using hDest)
    (by simp [Light.PowTable.Len,frame,Expr.val,hBit])
  cases hTail with | seq hNormCall hOut =>
  cases hNormCall with | call hSafeNorm hLookNorm hDNorm hExecNorm =>
  rw [hNorm,Option.some.injEq] at hLookNorm
  cases hLookNorm
  have hp : oracleLightDenseSpan rPow (a.loc 5) (Nat.size s) := by
    intro i hi hEnd
    have hP := hPowers i.toNat (by
      simpa [Light.PowTable.Len,frame,Expr.val,hBit,Int.toNat_of_nonneg hi] using hEnd)
    simpa [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne,Int.toNat_of_nonneg hi] using hP.1
  obtain ⟨rNorm,hTrackNorm,hOutSpan⟩ := normalizePairedCounts_initialized hQuot hExecNorm
    (by simpa [frame,Expr.val,Function.update_of_ne] using
      (show oracleLightDenseSpan rPow (a.loc 1) (a.loc 3) from
        fun i hi he => hTrackPow.keeps (hTrackBits.keeps (hLo i hi he))))
    (by simpa [frame,Expr.val,Function.update_of_ne] using
      (show oracleLightDenseSpan rPow (a.loc 2) (a.loc 3) from
        fun i hi he => hTrackPow.keeps (hTrackBits.keeps (hHi i hi he))))
    (by simpa [frame,Expr.val,Function.update_of_ne,hBit] using hp)
  cases hOut with | set hOut =>
  refine ⟨rNorm,.seq (.call hSafeBits (by simp [OracleNativeExpressionReads]) hBits hDBits hTrackBits)
    (.seq (.call hSafePow (by simp [OracleNativeExpressionReads]) hPow hDPow hTrackPow)
      (.seq (.call hSafeNorm (by simp [OracleNativeExpressionReads]) hNorm hDNorm hTrackNorm)
        (.set hOut trivial))),?_⟩
  simpa [frame,Expr.val,Function.update_of_ne] using hOutSpan

end APSPResearch

end

/-! ### merged from `OracleLightRequestTableInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The request kernel reads one signed AB entry and the quotient power
table. Its actual store initializes the right request rank. -/
theorem oracleLightRequestKernel_initialized
    {lim : Limits} {P : Program} {d t pMod pQuot : ℕ} {a out : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleRequestKernelBody pMod pQuot) a out t)
    (hAB : a.loc 0+a.loc 1 ∈ ready)
    (hPowers : oracleLightDenseSpan ready (a.loc 7) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleRequestKernelBody pMod pQuot)
      a out t ready final ∧ a.loc 9 ∈ final := by
  unfold oracleRequestKernelBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | call hs hEntry hDepth hRun =>
  rw [hm,Option.some.injEq] at hEntry
  cases hEntry
  obtain ⟨r₁,hFirst⟩ := oracleLightEmod_initialized (r := ready) hRun
  cases hTail with | seq hSecond hTail =>
  cases hSecond with | call hs' hEntry hDepth' hRun =>
  rw [hm,Option.some.injEq] at hEntry
  cases hEntry
  obtain ⟨r₂,hSecond⟩ := oracleLightEmod_initialized (r := r₁) hRun
  cases hTail with | seq hQuot hTail =>
  cases hQuot with | call hsq hEntry hDepthq hRun =>
  rw [hq,Option.some.injEq] at hEntry
  cases hEntry
  have hPow₂ : oracleLightDenseSpan r₂ (a.loc 7) (a.loc 8) :=
    fun i hi hj => hSecond.keeps (hFirst.keeps (hPowers i hi hj))
  have hQuot := oracleLightExactQuotient_initialized (r := r₂) hRun
    (by simpa [frame,Expr.val,Function.update_of_ne,oracleLightDenseSpan] using hPow₂)
  cases hTail with | seq hStore hReturn =>
  cases hStore with | store ha he hAddr =>
  cases hReturn with | set hRet =>
  refine ⟨_,.seq (.call hs ?_ hm hDepth hFirst)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hm hDepth' hSecond)
      (.seq (.call hsq (by simp [OracleNativeExpressionReads]) hq hDepthq hQuot)
        (.seq (.store ha he hAddr trivial (by simp [OracleNativeExpressionReads])) (.set hRet (by simp [OracleNativeExpressionReads]))))),?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨⟨trivial,trivial⟩,hAB⟩
    · trivial
    · trivial
  · simp [Expr.val,Function.update_of_ne]

/-- A single actual request-table iteration stores both ranks at the
same flat pair offset in their respective columns. -/
theorem oracleLightRequestTableStep_initialized
    {lim : Limits} {P : Program} {d t pKernel pMod pQuot : ℕ} {a out : State} {ready : Set ℤ}
    (hk : P[pKernel]? = some (oracleRequestKernelBody pMod pQuot))
    (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleRequestTableStep pKernel) a out t)
    (hAB : a.loc 0+(a.loc 9*a.loc 3+a.loc 10) ∈ ready)
    (hPowers : oracleLightDenseSpan ready (a.loc 7) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleRequestTableStep pKernel)
      a out t ready final ∧
      a.loc 1+(a.loc 9*a.loc 3+a.loc 10) ∈ final ∧
      a.loc 2+(a.loc 9*a.loc 3+a.loc 10) ∈ final ∧
      ∀ i, i ≠ 11 → i ≠ 12 → out.loc i = a.loc i := by
  unfold oracleRequestTableStep at h ⊢
  cases h with | seq hIndex hTail =>
  cases hIndex with | set hw =>
  cases hTail with | seq hCall hStore =>
  cases hCall with | call hs hEntry hDepth hRun =>
  rw [hk,Option.some.injEq] at hEntry
  cases hEntry
  obtain ⟨next,hTrack,hCell⟩ := oracleLightRequestKernel_initialized (ready := ready)
    hm hq hRun (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hAB)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers)
  cases hStore with | store hs₁ hs₂ hAddr =>
  refine ⟨_,.seq (.set hw (by simp [OracleNativeExpressionReads]))
    (.seq (.call hs (by simp [OracleNativeExpressionReads]) hk hDepth hTrack)
      (.store hs₁ hs₂ hAddr (by simp [OracleNativeExpressionReads]) trivial)),?_,?_,?_⟩
  · exact Set.mem_insert _ _
  · apply Set.mem_insert_of_mem
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hCell
  · intro i hi₁ hi₂
    simp [Function.update_of_ne hi₁,Function.update_of_ne hi₂]

private theorem requestCountedLoop_initialized
    {lim : Limits} {P : Program} {d t index : ℕ} {code step : Stmt} {n : ℤ}
    {a out : State} {ready live : Set ℤ}
    (R : State → Prop) (G : ℤ → Set ℤ → Prop)
    (hMono : ∀ i {r r' : Set ℤ}, r ⊆ r' → G i r → G i r')
    (hIndex : index ≠ 3)
    (hUpdate : ∀ s z, R s → R {s with loc := Function.update s.loc index z})
    (h : Exec lim P d code a out t)
    (hCode : code = .while (v index <' v 3) (step ;; .set index (v index +' k 1)))
    (hBound : a.loc 3 = n) (hStart : 0 ≤ a.loc index) (hR : R a) (hLive : ready ⊆ live)
    (hStep : ∀ {s next : State} {work : ℕ} {r : Set ℤ}, R s → ready ⊆ r →
      s.loc 3 = n → 0 ≤ s.loc index → s.loc index < n →
      Exec lim P d step s next work →
      ∃ r', OracleNativeInitializedExec lim P d step s next work r r' ∧
        R next ∧ next.loc 3 = n ∧ next.loc index = s.loc index ∧ G (s.loc index) r') :
    ∃ final, OracleNativeInitializedExec lim P d code a out t live final ∧
      R out ∧ out.loc 3 = n ∧ ∀ i, a.loc index ≤ i → i < n → G i final := by
  induction h generalizing live with
  | @whileFalse _ start _ _ hs hc =>
    cases hCode
    refine ⟨live,.whileFalse hs hc ⟨trivial,trivial⟩,hR,hBound,?_⟩
    change ¬ start.loc index < start.loc 3 at hc
    intro i hi hj
    exact (hc (by omega)).elim
  | @whileTrue _ start mid _ _ _ _ _ hs hc hRound hTail _ ih =>
    cases hCode
    cases hRound with | seq hStepRun hInc =>
    have hLt : start.loc index < n := by
      change start.loc index < start.loc 3 at hc
      omega
    obtain ⟨next,hTrack,hR',hBound',hSame,hG⟩ := hStep hR hLive hBound hStart hLt hStepRun
    cases hInc with | set hSafe =>
    obtain ⟨final,hRest,hR'',hBound'',hRows⟩ := ih rfl
      (by simpa [Function.update_of_ne hIndex.symm] using hBound')
      (by simp [Expr.val,Op.eval,hSame]; omega) (hUpdate _ _ hR')
      (hLive.trans hTrack.keeps) hStep
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq hTrack (.set hSafe ⟨trivial,trivial⟩)) hRest,hR'',hBound'',?_⟩
    intro i hi hj
    by_cases hEq : i = start.loc index
    · exact hMono _ hRest.keeps (hEq.symm ▸ hG)
    · exact hRows i (by simp [Expr.val,Op.eval,hSame]; omega) hj
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem requestCountedFor_initialized
    {lim : Limits} {P : Program} {d t index : ℕ} {step : Stmt} {n : ℤ}
    {a out : State} {ready : Set ℤ}
    (R : State → Prop) (G : ℤ → Set ℤ → Prop)
    (hMono : ∀ i {r r' : Set ℤ}, r ⊆ r' → G i r → G i r')
    (hIndex : index ≠ 3)
    (hUpdate : ∀ s z, R s → R {s with loc := Function.update s.loc index z})
    (h : Exec lim P d (.for index (v 3) step) a out t)
    (hBound : a.loc 3 = n) (hR : R a)
    (hStep : ∀ {s next : State} {work : ℕ} {r : Set ℤ}, R s → ready ⊆ r →
      s.loc 3 = n → 0 ≤ s.loc index → s.loc index < n →
      Exec lim P d step s next work →
      ∃ r', OracleNativeInitializedExec lim P d step s next work r r' ∧
        R next ∧ next.loc 3 = n ∧ next.loc index = s.loc index ∧ G (s.loc index) r') :
    ∃ final, OracleNativeInitializedExec lim P d (.for index (v 3) step) a out t ready final ∧
      R out ∧ out.loc 3 = n ∧ ∀ i, 0 ≤ i → i < n → G i final := by
  unfold Stmt.for at h ⊢
  cases h with | seq hInit hLoop =>
  cases hInit with | set hs =>
  obtain ⟨final,hRun,hInv,hEnd,hRows⟩ := requestCountedLoop_initialized R G hMono hIndex hUpdate
    hLoop rfl (by simpa [Function.update_of_ne hIndex.symm] using hBound)
    (by simp [Expr.val]) (hUpdate _ _ hR) Set.Subset.rfl hStep
  exact ⟨final,.seq (.set hs trivial) hRun,hInv,hEnd,by simpa [Expr.val] using hRows⟩

/-- Track both native loops. Each pair creates the same offset in both
columns, giving the contiguous initialized ranges used by the locators. -/
theorem oracleLightRequestTable_initialized
    {lim : Limits} {P : Program} {d t pKernel pMod pQuot : ℕ}
    {a out : State} {ready : Set ℤ}
    (hk : P[pKernel]? = some (oracleRequestKernelBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleRequestTableBody pKernel) a out t)
    (hn : 0 < a.loc 3)
    (hAB : oracleLightDenseSpan ready (a.loc 0) (a.loc 3*a.loc 3))
    (hPowers : oracleLightDenseSpan ready (a.loc 7) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleRequestTableBody pKernel) a out t ready final ∧
      oracleLightDenseSpan final (a.loc 1) (a.loc 3*a.loc 3) ∧
      oracleLightDenseSpan final (a.loc 2) (a.loc 3*a.loc 3) := by
  let n := a.loc 3
  let Fixed (s : State) := ∀ j : ℕ, j < 9 → s.loc j = a.loc j
  let Cells (i j : ℤ) (r : Set ℤ) := a.loc 1+(i*n+j) ∈ r ∧ a.loc 2+(i*n+j) ∈ r
  let Row (i : ℤ) (r : Set ℤ) := ∀ j : ℤ, 0 ≤ j → j < n → Cells i j r
  unfold oracleRequestTableBody at h ⊢
  cases h with | @seq _ _ middle _ _ _ loopWork _ hLoop hZero =>
  suffices hAll : ∃ final, OracleNativeInitializedExec lim P d
      (.for 9 (v 3) (.for 10 (v 3) (oracleRequestTableStep pKernel))) a middle loopWork ready final ∧
      Fixed middle ∧ middle.loc 3 = n ∧ ∀ i, 0 ≤ i → i < n → Row i final by
    obtain ⟨final,hTrack,_,_,hRows⟩ := hAll
    cases hZero with | set hSafe =>
    have hCells (k : ℤ) (hk : 0 ≤ k) (hEnd : k < n*n) :
        a.loc 1+k ∈ final ∧ a.loc 2+k ∈ final := by
      have hDiv : 0 ≤ k/n := Int.ediv_nonneg hk hn.le
      have hDivEnd : k/n < n := (Int.ediv_lt_iff_lt_mul hn).2 hEnd
      have hRem : 0 ≤ k%n := Int.emod_nonneg _ (by omega)
      have hRemEnd : k%n < n := Int.emod_lt_of_pos _ hn
      have hPair : k/n*n+k%n = k := by
        simpa only [mul_comm,add_comm] using Int.emod_add_mul_ediv k n
      have hRow := hRows (k/n) hDiv hDivEnd (k%n) hRem hRemEnd
      simpa only [Cells,hPair] using hRow
    exact ⟨final,.seq hTrack (.set hSafe trivial),fun k hi hj => (hCells k hi hj).1,
      fun k hi hj => (hCells k hi hj).2⟩
  refine requestCountedFor_initialized Fixed Row
    (fun _ _ _ hSub hRow j hj hj' => ⟨hSub (hRow j hj hj').1,hSub (hRow j hj hj').2⟩)
    (by decide : (9 : ℕ) ≠ 3)
    (fun s z hFixed j hj => by
      change Function.update s.loc 9 z j = a.loc j
      rw [Function.update_of_ne (by omega : j ≠ 9)]
      exact hFixed j hj)
    hLoop rfl (fun _ _ => rfl) ?_
  intro s next work live hFixed hLive hN hRow0 hRowN hRun
  let InnerFixed (y : State) := Fixed y ∧ y.loc 9 = s.loc 9
  suffices hAllCols : ∃ r', OracleNativeInitializedExec lim P d
      (.for 10 (v 3) (oracleRequestTableStep pKernel)) s next work live r' ∧
      InnerFixed next ∧ next.loc 3 = n ∧ ∀ j, 0 ≤ j → j < n → Cells (s.loc 9) j r' by
    obtain ⟨r',hInner,hInnerFixed,hBound,hCols⟩ := hAllCols
    exact ⟨r',hInner,hInnerFixed.1,hBound,hInnerFixed.2,hCols⟩
  refine requestCountedFor_initialized
    (ready := live) InnerFixed (Cells (s.loc 9))
    (fun _ _ _ hSub hCells => ⟨hSub hCells.1,hSub hCells.2⟩)
    (by decide : (10 : ℕ) ≠ 3)
    (fun y z hY => ⟨fun j hj => by
      change Function.update y.loc 10 z j = a.loc j
      rw [Function.update_of_ne (by omega : j ≠ 10)]
      exact hY.1 j hj, hY.2⟩)
    hRun hN ⟨hFixed,rfl⟩ ?_
  intro y after c now hY hNow hLen hj hj' hStep
  have hRow : (s.loc 9+1)*n ≤ n*n := mul_le_mul_of_nonneg_right (by omega) hn.le
  rw [add_mul,one_mul] at hRow
  have hOffset : 0 ≤ s.loc 9*n+y.loc 10 := add_nonneg (mul_nonneg hRow0 hn.le) hj
  have hOffsetEnd : s.loc 9*n+y.loc 10 < n*n := by omega
  have hab := hNow (hLive (hAB _ hOffset hOffsetEnd))
  rw [← hY.1 0 (by decide),← hY.2,← hLen] at hab
  have hpow : oracleLightDenseSpan now (y.loc 7) (y.loc 8) := by
    rw [hY.1 7 (by decide),hY.1 8 (by decide)]
    exact fun i hi hi' => hNow (hLive (hPowers i hi hi'))
  obtain ⟨last,hTracked,hL,hR,hRegs⟩ := oracleLightRequestTableStep_initialized hk hm hq hStep hab hpow
  refine ⟨last,hTracked,⟨fun i hi => (hRegs i (by omega) (by omega)).trans (hY.1 i hi),
    (hRegs 9 (by decide) (by decide)).trans hY.2⟩,
    (hRegs 3 (by decide) (by decide)).trans hLen,hRegs 10 (by decide) (by decide),?_⟩
  simpa only [Cells,hY.1 1 (by decide),hY.1 2 (by decide),hY.2,hLen] using And.intro hL hR


/-- Build the quotient powers, then use them in the actual two-column
request scan. All three live intervals are exposed to the evaluator. -/
theorem oracleLightPackedInput_initialized
    {lim : Limits} {P : Program} {d t pPow pTable pKernel pMod pQuot : ℕ}
    {a out : State} {ready : Set ℤ}
    (hp : P[pPow]? = some powTableBody)
    (ht : P[pTable]? = some (oracleRequestTableBody pKernel))
    (hk : P[pKernel]? = some (oracleRequestKernelBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oraclePackedInputBody pPow pTable) a out t)
    (hn : 0 < a.loc 0) (hFree : 0 ≤ a.loc 7) (hBits : 0 ≤ a.loc 9)
    (hAB : oracleLightDenseSpan ready (a.loc 2) (a.loc 0*a.loc 0)) :
    let N := a.loc 0*a.loc 0
    ∃ final, OracleNativeInitializedExec lim P d (oraclePackedInputBody pPow pTable) a out t ready final ∧
      oracleLightDenseSpan final (a.loc 7) N ∧
      oracleLightDenseSpan final (a.loc 7+N) N ∧
      oracleLightDenseSpan final (a.loc 7+N+N) (a.loc 9) := by
  dsimp only
  unfold oraclePackedInputBody at h ⊢
  cases h with | seq hN rest =>
  cases hN with | set hsN =>
  cases rest with | seq hR rest =>
  cases hR with | set hsR =>
  cases rest with | seq hP rest =>
  cases hP with | set hsP =>
  cases rest with | seq hTmp rest =>
  cases hTmp with | set hsTmp =>
  cases rest with | seq hPower hTable =>
  cases hPower with | call hsp hBody hDepth hRun =>
  rw [hp,Option.some.injEq] at hBody
  cases hBody
  have hBase : 0 ≤ a.loc 7+a.loc 0*a.loc 0+a.loc 0*a.loc 0 :=
    add_nonneg (add_nonneg hFree (mul_nonneg hn.le hn.le)) (mul_nonneg hn.le hn.le)
  obtain ⟨r,hPow,hPows,_⟩ := oracleNativePowerTable_initialized (r := ready) hRun
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hBase)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hBits)
  have hPowers : oracleLightDenseSpan r (a.loc 7+a.loc 0*a.loc 0+a.loc 0*a.loc 0) (a.loc 9) := by
    intro i hi hj
    have hNat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
    have hJ := (hPows i.toNat (by simpa [frame,Expr.val,hNat,Function.update_of_ne] using hj)).1
    simpa [frame,Expr.val,Op.eval,hNat,Function.update_of_ne] using hJ
  cases hTable with | call hst hBody hDepth' hRun =>
  rw [ht,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTable,hLeft,hRight⟩ := oracleLightRequestTable_initialized (ready := r) hk hm hq hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hn)
    (by simpa [frame,Expr.val,Function.update_of_ne] using
      (show oracleLightDenseSpan r (a.loc 2) (a.loc 0*a.loc 0) from fun i hi hj => hPow.keeps (hAB i hi hj)))
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hPowers)
  refine ⟨final,.seq (.set hsN (by simp [OracleNativeExpressionReads]))
    (.seq (.set hsR (by simp [OracleNativeExpressionReads]))
      (.seq (.set hsP (by simp [OracleNativeExpressionReads]))
        (.seq (.set hsTmp (by simp [OracleNativeExpressionReads]))
          (.seq (.call hsp (by simp [OracleNativeExpressionReads]) hp hDepth hPow)
            (.call hst (by simp [OracleNativeExpressionReads]) ht hDepth' hTable))))),?_,?_,?_⟩
  · simpa [frame,Expr.val,Function.update_of_ne] using hLeft
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRight
  · exact fun i hi hj => hTable.keeps (hPowers i hi hj)

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepLaunchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The launch computes the first coefficient in a local and passes only
locals to the ranked encoder, with the same tracked heap at entry. -/
theorem oracleLightDenseSweepLaunch_initialized
    {lim : Limits} {P : Program} {d t pRanked : ℕ}
    {σ σ' : State} {ready : Set ℤ} {ranked : Stmt}
    (hCode : P[pRanked]? = some ranked)
    (hRun : Exec lim P d (walshDenseSweepLaunchBody pRanked) σ σ' t)
    (hRanked : ∀ {τ after : State} {work : ℕ},
      Exec lim P (d+1) ranked
        ⟨frame (([19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20].map v).map (·.val τ)),τ.mem⟩
        after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) ranked
        ⟨frame (([19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20].map v).map (·.val τ)),τ.mem⟩
        after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepLaunchBody pRanked)
      σ σ' t ready final := by
  unfold walshDenseSweepLaunchBody at hRun ⊢
  cases hRun with
  | seq hFirst hCall =>
    cases hFirst with
    | set hSafe =>
      cases hCall with
      | call hArgs hLink hDepth hBody =>
        rw [hCode,Option.some.injEq] at hLink
        cases hLink
        obtain ⟨final,hTrack⟩ := hRanked hBody
        refine ⟨final,.seq (.set hSafe (by trivial)) (.call hArgs ?_ hCode hDepth hTrack)⟩
        intro e he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        trivial

/-- Both live and padded middle decoding initialize all three descriptor
words. In the live arm the divmod routine writes the residue first. -/
theorem oracleLightWalshBandMiddlePrepare_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot : ℕ}
    {σ σ' : State} {ready : Set ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody)
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hRun : Exec lim P d (walshBandMiddlePrepareBody pDiv) σ σ' t)
    (hPowers : oracleLightDenseSpan ready (σ.loc 6) (σ.loc 7)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshBandMiddlePrepareBody pDiv)
      σ σ' t ready final ∧
      σ.loc 8 ∈ final ∧ σ.loc 8+1 ∈ final ∧ σ.loc 8+2 ∈ final := by
  unfold walshBandMiddlePrepareBody at hRun ⊢
  cases hRun with
  | iteTrue hSafe hTest hLive =>
    cases hLive with | seq hCall hTail =>
    cases hCall with | call hArgs hLink hDepth hDivRun =>
    rw [hDiv,Option.some.injEq] at hLink
    cases hLink
    obtain ⟨mid,hTrack,hResidue⟩ := selectorNatDivmod_initialized hMod hQuot hDivRun
      (by simpa [Expr.val,frame] using hPowers)
    have hRes : σ.loc 8+2 ∈ mid := by simpa [Expr.val,frame] using hResidue
    cases hTail with | seq hLiveWord hTail2 =>
    cases hTail2 with | seq hVert hRet =>
    cases hLiveWord with | store hAddr hOne hAddrOk =>
    cases hVert with | store hAddr' hVert' hAddrOk' =>
    cases hRet with | set hRet' =>
    refine ⟨_,.iteTrue hSafe hTest (by trivial)
      (.seq (.call hArgs ?_ hDiv hDepth hTrack)
        (.seq (.store hAddr hOne hAddrOk trivial trivial)
          (.seq (.store hAddr' hVert' hAddrOk' (by trivial) (by trivial)) (.set hRet' trivial)))),?_⟩
    · simp [OracleNativeExpressionReads]
    · simp [Expr.val,Function.update_of_ne,hRes]
  | iteFalse hSafe hTest hPad =>
    cases hPad with | seq hLiveWord hTail =>
    cases hTail with | seq hVert hTail2 =>
    cases hTail2 with | seq hRes hRet =>
    cases hLiveWord with | store hAddr hZero hAddrOk =>
    cases hVert with | store hAddr' hVert' hAddrOk' =>
    cases hRes with | store hAddr'' hZero' hAddrOk'' =>
    cases hRet with | set hRet' =>
    refine ⟨_,.iteFalse hSafe hTest (by trivial)
      (.seq (.store hAddr hZero hAddrOk trivial trivial)
        (.seq (.store hAddr' hVert' hAddrOk' (by trivial) (by trivial))
          (.seq (.store hAddr'' hZero' hAddrOk'' (by trivial) (by trivial)) (.set hRet' trivial)))),?_⟩
    simp [Expr.val]

def oracleLightDenseBandArgs : List Expr :=
  [v 0,v 1,v 2,M (v 17 +' k 1),M (v 17 +' k 2),v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13]

/-- The ranked native leg authenticates its own descriptor reads. A
padded middle initializes the entire arena by zeroing it. The live
case hands authenticated middle operands to the dense encoder. -/
theorem oracleLightWalshDenseBandRanked_withMiddle_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDense pDiv pMod pQuot : ℕ}
    {σ σ' : State} {ready : Set ℤ} {dense : Stmt}
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody)
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDense : P[pDense]? = some dense)
    (hRun : Exec lim P d (walshDenseBandRankedBody pPrepare pDense) σ σ' t)
    (hPowers : oracleLightDenseSpan ready (σ.loc 7) (σ.loc 8))
    (middleInv : State → Prop)
    (hMiddleInv : ∀ {mid : State} {work : ℕ},
      Exec lim P (d+1) (walshBandMiddlePrepareBody pDiv)
        ⟨frame ([v 14,v 15,v 4,v 16,v 2,v 6,v 7,v 8,v 17].map (·.val σ)),σ.mem⟩ mid work →
      middleInv ⟨Function.update σ.loc 18 (mid.loc 0),mid.mem⟩)
    (hLive : ∀ {τ after : State} {work : ℕ} {r : Set ℤ},
      middleInv τ →
      (M (v 17) =' k 1).Holds τ →
      ready ⊆ r →
      (∀ i ≠ 18, τ.loc i = σ.loc i) →
      Exec lim P (d+1) dense
        ⟨frame (oracleLightDenseBandArgs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) dense
        ⟨frame (oracleLightDenseBandArgs.map (·.val τ)),τ.mem⟩ after work r final ∧
        oracleLightDenseSpan final (σ.loc 10) (σ.loc 11)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseBandRankedBody pPrepare pDense)
      σ σ' t ready final ∧ oracleLightDenseSpan final (σ.loc 10) (σ.loc 11) := by
  unfold walshDenseBandRankedBody at hRun ⊢
  cases hRun with | seq hPrep hBranch =>
  cases hPrep with | call hArgs hLink hDepth hBody =>
  rw [hPrepare,Option.some.injEq] at hLink
  cases hLink
  obtain ⟨mid,hTrack,hFlag,hVert,hRes⟩ :=
    oracleLightWalshBandMiddlePrepare_initialized hDiv hMod hQuot hBody
      (by simpa [Expr.val,frame] using hPowers)
  simp [Expr.val,frame] at hFlag hVert hRes
  have hKeep : ready ⊆ mid := hTrack.keeps
  have hPrepTrack := OracleNativeInitializedExec.call (x := 18) hArgs
    (by simp [OracleNativeExpressionReads]) hPrepare hDepth hTrack
  cases hBranch with
  | iteTrue hSafe hTest hEncode =>
    cases hEncode with | call hArgs' hLink' hDepth' hBody' =>
    rw [hDense,Option.some.injEq] at hLink'
    cases hLink'
    obtain ⟨final,hEncodeTrack,hSpan⟩ := hLive (hMiddleInv hBody) hTest hKeep
      (by intro i hi; simp [Function.update_of_ne hi]) hBody'
    refine ⟨final,.seq hPrepTrack (.iteTrue hSafe hTest ?_
      (.call hArgs' ?_ hDense hDepth' hEncodeTrack)),hSpan⟩
    · simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val] using hFlag
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals trivial
  | iteFalse hSafe hTest hPad =>
    cases hPad with | seq hFill hRet =>
    obtain ⟨final,hFillTrack,hSpan⟩ := oracleTrackedStoreFor_initialized
      (by decide : 19 ≠ 11) (fun i => ({σ.loc 10+i} : Set ℤ)) hFill (ready := mid) (by
        intro τ live hLoc _ _ _
        refine ⟨by trivial,by trivial,?_⟩
        rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,hLoc 10 (by decide),Function.update_of_ne (by decide : 10 ≠ 18)]
        exact Set.mem_insert _ _)
    cases hRet with | set hReturn =>
    refine ⟨final,.seq hPrepTrack (.iteFalse hSafe hTest ?_ (.seq hFillTrack (.set hReturn trivial))),?_⟩
    · simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val] using hFlag
    · intro i hi hend
      exact hSpan i hi (by simpa only [Function.update_of_ne (by decide : 11 ≠ 18)] using hend)
        (Set.mem_singleton _)

/-- The ranked path with a caller-supplied live encoder predicate. -/
theorem oracleLightWalshDenseBandRanked_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDense pDiv pMod pQuot : ℕ}
    {σ σ' : State} {ready : Set ℤ} {dense : Stmt}
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody)
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDense : P[pDense]? = some dense)
    (hRun : Exec lim P d (walshDenseBandRankedBody pPrepare pDense) σ σ' t)
    (hPowers : oracleLightDenseSpan ready (σ.loc 7) (σ.loc 8))
    (hLive : ∀ {τ after : State} {work : ℕ} {r : Set ℤ},
      ready ⊆ r →
      (∀ i ≠ 18, τ.loc i = σ.loc i) →
      Exec lim P (d+1) dense
        ⟨frame (oracleLightDenseBandArgs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) dense
        ⟨frame (oracleLightDenseBandArgs.map (·.val τ)),τ.mem⟩ after work r final ∧
        oracleLightDenseSpan final (σ.loc 10) (σ.loc 11)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseBandRankedBody pPrepare pDense)
      σ σ' t ready final ∧ oracleLightDenseSpan final (σ.loc 10) (σ.loc 11) := by
  exact oracleLightWalshDenseBandRanked_withMiddle_initialized hPrepare hDiv hMod hQuot hDense
    hRun hPowers (fun _ => True) (by intros; trivial) (by
      intro τ after work r _ _ hKeep hLoc hExec
      exact hLive hKeep hLoc hExec)

/-- Validate an actual native indicator call. The live branch reads the
cache only at an in-range quotient row and reads the freshly written
remainder. Padding requires neither source. -/
theorem oracleLightWalshBandIndicator_initialized
    {lim : Limits} {P : Program} {d t pDiv pMod pQuot rank side n vertex residue cache
      p fr powers bits tmp V : ℕ} {μ : ℕ → ℤ} {σ' : State} {ready : Set ℤ} {shift : ℤ}
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody)
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPre : Emod.Pre lim side V fr)
    (hRank : rank ≤ V) (hN : n ≤ 2^bits) (hVertex : vertex < n)
    (hMax : (side : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hTableEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr)
    (hPowers : oracleLightDenseSpan ready (powers : ℤ) (bits : ℤ))
    (hCache : oracleLightDenseSpan ready (cache : ℤ) ((n*n : ℕ) : ℤ))
    (hRun : Exec lim P d (walshBandIndicatorBody pDiv pMod)
      ⟨frame [rank,side,n,vertex,residue,cache,p,shift,fr,powers,bits,tmp],μ⟩ σ' t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshBandIndicatorBody pDiv pMod)
      ⟨frame [rank,side,n,vertex,residue,cache,p,shift,fr,powers,bits,tmp],μ⟩ σ' t ready final := by
  unfold walshBandIndicatorBody at hRun ⊢
  cases hRun with
  | iteFalse hSafe hTest hSet =>
    cases hSet with | set hValue =>
    exact ⟨ready,.iteFalse hSafe hTest (by trivial) (.set hValue trivial)⟩
  | iteTrue hSafe hTest hSeq =>
    have hLiveZ : (rank : ℤ) < (n : ℤ)*side := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame] using hTest
    have hLiveN : rank < n*side := by exact_mod_cast hLiveZ
    have hRow : rank/side < n := (Nat.div_lt_iff_lt_mul hPre.mod_pos).2 hLiveN
    cases hSeq with | seq hQuo hTail =>
    cases hQuo with | call hArgs hCode hEntry hQuoRun =>
    rw [hDiv,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨mid,hQuoTrack,hRem⟩ := selectorNatDivmod_initialized hMod hQuot hQuoRun
      (by simpa [Expr.val,frame] using hPowers)
    have hRem' : (tmp : ℤ) ∈ mid := by simpa [Expr.val,frame] using hRem
    have spec := selectorNatDivmod_meets (d := d+1) (μ := μ) hDiv hMod hQuot (by omega)
      hPre hRank (hRow.trans_le hN) hMax hTable hTableEnd hTmp
    have hSpec := oracleLightNativeCall_post (retSlot := 12)
      (by simpa [Expr.val,frame] using spec)
      (Exec.call (x := 12) hArgs hDiv hEntry hQuoRun)
    have hQuoRet := hSpec.1
    simp only [Function.update_self] at hQuoRet
    have hOffset : n*(rank/side)+vertex < n*n := by
      calc
        _ < n*(rank/side)+n := Nat.add_lt_add_left hVertex _
        _ = n*(rank/side+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hCacheRead : (cache : ℤ)+(n : ℤ)*((rank/side : ℕ) : ℤ)+(vertex : ℤ) ∈ mid := by
      have h := hQuoTrack.keeps (hCache ((n*(rank/side)+vertex : ℕ) : ℤ) (by positivity)
        (by exact_mod_cast hOffset))
      push_cast at h
      simpa [add_assoc] using h
    cases hTail with | seq hReduce hResult =>
    cases hReduce with | call hArgs' hCode' hEntry' hReduceRun =>
    rw [hMod,Option.some.injEq] at hCode'
    cases hCode'
    obtain ⟨final,hModTrack⟩ := oracleLightEmod_initialized (r := mid) hReduceRun
    refine ⟨final,.iteTrue hSafe hTest (by trivial)
      (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hDiv hEntry hQuoTrack)
        (.seq (.call hArgs' ?_ hMod hEntry' hModTrack) ?_))⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Function.update_of_ne,hQuoRet]
          using And.intro hCacheRead hRem'
      · trivial
      · trivial
    · cases hResult with
      | iteTrue hs ht hx =>
        cases hx with | set hv =>
        exact .iteTrue hs ht (by trivial) (.set hv trivial)
      | iteFalse hs ht hx =>
        cases hx with | set hv =>
        exact .iteFalse hs ht (by trivial) (.set hv trivial)

end APSPResearch

end

/-! ### merged from `OracleLightDenseBandInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

def oracleLightDenseIndicatorArgs : List Expr :=
  [v 0 +' v 16,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11]

private def oracleLightDenseBandStep (pIndicator : ℕ) : Stmt :=
  .call pIndicator oracleLightDenseIndicatorArgs 17 ;;
    .store (v 12 +' v 16) (v 17)

private theorem oracleLightDenseBandLoop_initialized
    {lim : Limits} {P : Program} {d t pIndicator : ℕ}
    {origin σ σ' : State} {known ready : Set ℤ} {indicator s : Stmt}
    (hCode : P[pIndicator]? = some indicator)
    (hRun : Exec lim P d s σ σ' t)
    (hLoop : s = .while (v 16 <' v 13)
      (oracleLightDenseBandStep pIndicator ;; .set 16 (v 16 +' k 1)))
    (inv : (ℕ → ℤ) → Prop)
    (hInv : inv σ.mem)
    (hStep : ∀ {τ after : State} {work : ℕ} {live : Set ℤ},
      (∀ j ≠ 16, j ≠ 17 → τ.loc j = origin.loc j) →
      0 ≤ τ.loc 16 → τ.loc 16 < origin.loc 13 → known ⊆ live → inv τ.mem →
      Exec lim P (d+1) indicator
        ⟨frame (oracleLightDenseIndicatorArgs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) indicator
        ⟨frame (oracleLightDenseIndicatorArgs.map (·.val τ)),τ.mem⟩ after work live final ∧
        inv (Function.update after.mem (τ.loc 12+τ.loc 16).toNat (after.loc 0)))
    (hLoc : ∀ j ≠ 16, j ≠ 17 → σ.loc j = origin.loc j)
    (hKnown : known ⊆ ready) (hStart : 0 ≤ σ.loc 16)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 12) (σ.loc 16)) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      oracleLightDenseSpan final (origin.loc 12) (origin.loc 13) := by
  induction hRun generalizing ready with
  | whileFalse hSafe hFalse =>
    cases hLoop
    refine ⟨ready,.whileFalse hSafe hFalse (by trivial),?_⟩
    intro i hi hlt
    simp only [Cond.Holds,Expr.val,hLoc 13 (by decide) (by decide)] at hFalse
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hSafe hTest hRound _ _ ih =>
    cases hLoop
    cases hRound with | seq hBody hInc =>
    unfold oracleLightDenseBandStep at hBody
    cases hBody with | seq hCall hStore =>
    cases hCall with | call hArgs hEntry hDepth hInner =>
    rw [hCode,Option.some.injEq] at hEntry
    cases hEntry
    have hlt : before.loc 16 < origin.loc 13 := by
      simpa only [Cond.Holds,Expr.val,hLoc 13 (by decide) (by decide)] using hTest
    obtain ⟨live,hInit,hInv'⟩ := hStep hLoc hStart hlt hKnown hInv hInner
    cases hStore with | store hAddr hVal hAddrOk =>
    cases hInc with | set hIncrement =>
    have hProof := OracleNativeInitializedExec.seq
      (.seq (.call (x := 17) hArgs (by simp [oracleLightDenseIndicatorArgs,OracleNativeExpressionReads])
        hCode hDepth hInit) (.store hAddr hVal hAddrOk (by trivial) (by trivial)))
      (.set (x := 16) hIncrement (by trivial))
    obtain ⟨final,hTail,hSpan⟩ := ih (ready := insert (before.loc 12+before.loc 16) live) rfl
      (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hInv')
      hStep
      (fun j h₁ h₂ => by simpa only [Function.update_of_ne h₁,Function.update_of_ne h₂] using hLoc j h₁ h₂)
      ((hKnown.trans hInit.keeps).trans (Set.subset_insert ..))
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (by
        intro i hi hBefore
        simp only [Expr.val,Op.eval,Function.update_self,Function.update_of_ne (by decide : 16 ≠ 17)] at hBefore
        by_cases heq : i = before.loc 16
        · exact Set.mem_insert_iff.mpr (Or.inl (by rw [hLoc 12 (by decide) (by decide),heq]))
        · exact Set.mem_insert_of_mem _ (hInit.keeps (hPrefix i hi (by omega))))
    exact ⟨final,.whileTrue hSafe hTest (by trivial) hProof hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hLoop

/-- The contiguous native fill initializes every output before the
in-place fast Walsh transform consumes it. -/
theorem oracleLightWalshDenseBand_initialized
    {lim : Limits} {P : Program} {d t pIndicator pTransform pPow pLoop pStage pBlock
      arena bits powers : ℕ} {σ σ' : State} {ready : Set ℤ} {indicator : Stmt}
    (hCode : P[pIndicator]? = some indicator)
    (ht : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hRun : Exec lim P d (walshDenseBandBody pIndicator pTransform) σ σ' t)
    (hArena : σ.loc 12 = (arena : ℤ)) (hWidth : σ.loc 13 = (2 : ℤ)^bits)
    (hBits : σ.loc 14 = (bits : ℤ)) (hPowers : σ.loc 15 = (powers : ℤ))
    (hSep : Apart arena (2^bits) powers bits)
    (inv : (ℕ → ℤ) → Prop) (hInv : inv σ.mem)
    (hStep : ∀ {τ after : State} {work : ℕ} {live : Set ℤ},
      (∀ j ≠ 16, j ≠ 17 → τ.loc j = σ.loc j) →
      0 ≤ τ.loc 16 → τ.loc 16 < σ.loc 13 → ready ⊆ live → inv τ.mem →
      Exec lim P (d+1) indicator
        ⟨frame (oracleLightDenseIndicatorArgs.map (·.val τ)),τ.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) indicator
        ⟨frame (oracleLightDenseIndicatorArgs.map (·.val τ)),τ.mem⟩ after work live final ∧
        inv (Function.update after.mem (τ.loc 12+τ.loc 16).toNat (after.loc 0))) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseBandBody pIndicator pTransform)
      σ σ' t ready final ∧ oracleLightDenseSpan final (arena : ℤ) ((2 : ℤ)^bits) := by
  unfold walshDenseBandBody at hRun ⊢
  cases hRun with | seq hFill hTransform =>
  have hOld (i : ℕ) (h₁ : i ≠ 16) (h₂ : i ≠ 17) := hFill.loc_eq_of_notMem_assigns (y := i)
    (by simpa [Stmt.assigns,Stmt.for] using And.intro h₁ (And.intro h₂ h₁))
  cases hFill with | seq hStart hWhile =>
  cases hStart with | set hStartSafe =>
  obtain ⟨live,hInit,hSpan⟩ := oracleLightDenseBandLoop_initialized hCode hWhile rfl inv hInv hStep
    (fun j hj _ => by simp [Function.update_of_ne hj]) (Set.Subset.refl ready)
    (by simp [Expr.val]) (by intro i hi hlt; simp [Expr.val] at hlt; omega)
  have hLive : OracleWalshInitializedRange live (arena : ℤ) ((2 : ℤ)^bits) := by
    simpa [OracleWalshInitializedRange,oracleLightDenseSpan,hArena,hWidth] using hSpan
  cases hTransform with | call hArgs hEntry hDepth hBody =>
  rw [ht,Option.some.injEq] at hEntry
  cases hEntry
  have hReady := oracleWalshButterflyInit_initialized hp hl hs hb hBody
    (by simp [frame,Expr.val,hOld 12 (by decide) (by decide),hArena])
    (by simp [frame,Expr.val,hOld 14 (by decide) (by decide),hBits])
    (by simp [frame,Expr.val,hOld 15 (by decide) (by decide),hPowers]) hLive hSep
  refine ⟨_,.seq (.seq (.set hStartSafe (by trivial)) hInit) (.call hArgs ?_ ht hDepth hReady),?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · exact hLive.mono hReady.keeps

end APSPResearch

end

/-! ### merged from `OracleLightDenseBandConcreteInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- An initialized division table and residue cache suffice for the
complete live encoder. The indicator and contiguous stores preserve
both inputs through the scan. -/
theorem oracleLightWalshDenseBandConcrete_initialized
    {lim : Limits} {P : Program} {d t pIndicator pTransform pPow pLoop pStage pBlock
      pDiv pMod pQuot first side n vertex residue cache p fr divPowers divBits tmp arena
      bits powers V : ℕ} {μ : ℕ → ℤ} {σ' : State} {ready : Set ℤ} {shift : ℤ}
    (hCode : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (ht : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hSide : Emod.Pre lim side V fr) (hMod : Emod.Pre lim p V fr)
    (hRank : first+2^bits ≤ V) (hN : n ≤ 2^divBits) (hVertex : vertex < n)
    (hMax : (side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hCacheEnd : cache+n*n ≤ fr) (hTmp : tmp < fr)
    (hTmpTable : Outside divPowers divBits tmp) (hTmpCache : Outside cache (n*n) tmp)
    (hArenaTable : Apart arena (2^bits) divPowers divBits)
    (hArenaCache : Apart arena (2^bits) cache (n*n))
    (hSep : Apart arena (2^bits) powers bits)
    (hShift : |shift| *(side : ℤ) ≤ lim.word)
    (hValue : ∀ i < 2^bits, ∀ row < n,
      |μ (cache+n*row+vertex)+shift*((((first+i)%side : ℕ) : ℤ))| ≤ V)
    (hPowersReady : oracleLightDenseSpan ready (divPowers : ℤ) (divBits : ℤ))
    (hCacheReady : oracleLightDenseSpan ready (cache : ℤ) ((n*n : ℕ) : ℤ))
    (hRun : Exec lim P d (walshDenseBandBody pIndicator pTransform)
      ⟨frame [first,side,n,vertex,residue,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers],μ⟩ σ' t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseBandBody pIndicator pTransform)
      ⟨frame [first,side,n,vertex,residue,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers],μ⟩ σ' t ready final ∧
      oracleLightDenseSpan final (arena : ℤ) ((2 : ℤ)^bits) := by
  let inv (mem : ℕ → ℤ) :=
    (∀ i < divBits, mem (divPowers+i) = μ (divPowers+i)) ∧
    (∀ i < n*n, mem (cache+i) = μ (cache+i))
  refine oracleLightWalshDenseBand_initialized hCode ht hp hl hs hb hRun
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) hSep inv ⟨by simp,by simp⟩ ?_
  intro τ after work live hLoc hLow hHigh hKeep hInv hIndicator
  let i := (τ.loc 16).toNat
  have hiZ : (i : ℤ) = τ.loc 16 := Int.toNat_of_nonneg hLow
  have hi : i < 2^bits := by
    simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at hHigh
    exact_mod_cast (show (i : ℤ) < ((2^bits : ℕ) : ℤ) by rwa [hiZ])
  have hArgs : oracleLightDenseIndicatorArgs.map (·.val τ) =
      [((first+i : ℕ) : ℤ),side,n,vertex,residue,cache,p,shift,fr,divPowers,divBits,tmp] := by
    have hh (j : ℕ) (h₁ : j ≠ 16) (h₂ : j ≠ 17) := hLoc j h₁ h₂
    simp [oracleLightDenseIndicatorArgs,Expr.val,Op.eval,hh,frame,← hiZ]
  rw [hArgs] at hIndicator
  have hTable' : Seg τ.mem divPowers (powList 2 divBits) := by
    intro j hj
    have hj' : j < divBits := by simpa using hj
    exact (hInv.1 j hj').trans (hTable j hj)
  have hBound : first+i ≤ V := by omega
  have hValue' (row : ℕ) (hRow : row < n) :
      |τ.mem (cache+n*row+vertex)+shift*((((first+i)%side : ℕ) : ℤ))| ≤ V := by
    have hz : n*row+vertex < n*n := by
      calc
        _ < n*row+n := Nat.add_lt_add_left hVertex _
        _ = n*(row+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    rw [add_assoc,hInv.2 _ hz,← add_assoc]
    exact hValue i hi row hRow
  obtain ⟨final,hInit⟩ := oracleLightWalshBandIndicator_initialized hd hm hq (by omega)
    hSide hBound hN hVertex hMax hTable' hTableEnd hTmp
    (fun z hz hend => hKeep (hPowersReady z hz hend))
    (fun z hz hend => hKeep (hCacheReady z hz hend)) hIndicator
  refine ⟨final,by rw [hArgs]; exact hInit,?_⟩
  have hSpec := walshBandIndicator_meets (d := d+1) (μ := τ.mem) (residue := residue) shift
    hCode hd hm hq (by omega) hSide hMod hBound hN hMax hTable' hTableEnd hVertex
    hTmp hCacheEnd hTmpCache hShift hValue'
  obtain ⟨_,hLinked,ref,spent,hExec,_,hPost⟩ := hSpec
  rw [hCode,Option.some.injEq] at hLinked
  cases hLinked
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hExec hIndicator
  have hStore : (τ.loc 12+τ.loc 16).toNat = arena+i := by
    rw [← hiZ,hLoc 12 (by decide) (by decide)]
    change ((arena : ℤ)+(i : ℤ)).toNat = arena+i
    rw [← Nat.cast_add,Int.toNat_natCast]
  rw [hStore]
  constructor
  · intro j hj
    rw [Function.update_of_ne (by unfold Apart at hArenaTable; omega)]
    exact (hPost.2 _ (by omega) (by unfold Outside at hTmpTable; omega)).trans (hInv.1 j hj)
  · intro j hj
    rw [Function.update_of_ne (by unfold Apart at hArenaCache; omega)]
    exact (hPost.2 _ (by omega) (by unfold Outside at hTmpCache; omega)).trans (hInv.2 j hj)

end APSPResearch

end

/-! ### merged from `OracleLightDenseRankedConcreteInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Track the complete ranked encoder. The checked middle descriptor
determines the live vertex and residue, and preserves the division
powers and residue cache needed by the live encoder. -/
theorem oracleLightWalshDenseRankedConcrete_initialized
    {lim : Limits} {P : Program} {d t pPrepare pDense pIndicator pTransform pPow pLoop pStage pBlock
      pDiv pMod pQuot first side n cache p fr divPowers divBits tmp arena bits powers V rank start
      vertices dst : ℕ} {μ : ℕ → ℤ} {σ' : State} {ready : Set ℤ} {shift : ℤ}
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hCode : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (ht : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim side V fr) (hMod : Emod.Pre lim p V fr)
    (hRank : first+2^bits ≤ V) (hN : n ≤ 2^divBits)
    (hMiddleRank : rank ≤ V) (hSpan : start+vertices ≤ n)
    (hVertices : vertices ≤ 2^divBits) (hNWord : (n : ℤ) ≤ lim.word)
    (hMax : (side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hPMax : (p : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hCacheEnd : cache+n*n ≤ fr) (hTmp : tmp < fr) (hDst : dst+3 ≤ fr)
    (hTmpTable : Outside divPowers divBits tmp) (hTmpCache : Outside cache (n*n) tmp)
    (hArenaTable : Apart arena (2^bits) divPowers divBits)
    (hArenaCache : Apart arena (2^bits) cache (n*n))
    (hDstTable : Apart dst 3 divPowers divBits) (hDstCache : Apart dst 3 cache (n*n))
    (hSep : Apart arena (2^bits) powers bits)
    (hShift : |shift| *(side : ℤ) ≤ lim.word)
    (hValue : rank < vertices*p → ∀ i < 2^bits, ∀ row < n,
      |μ (cache+n*row+(start+rank/p))+shift*((((first+i)%side : ℕ) : ℤ))| ≤ V)
    (hPowersReady : oracleLightDenseSpan ready (divPowers : ℤ) (divBits : ℤ))
    (hCacheReady : oracleLightDenseSpan ready (cache : ℤ) ((n*n : ℕ) : ℤ))
    (hRun : Exec lim P d (walshDenseBandRankedBody pPrepare pDense)
      ⟨frame [first,side,n,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers,rank,start,vertices,dst],μ⟩ σ' t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseBandRankedBody pPrepare pDense)
      ⟨frame [first,side,n,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers,rank,start,vertices,dst],μ⟩ σ' t ready final ∧
      oracleLightDenseSpan final (arena : ℤ) ((2 : ℤ)^bits) := by
  let desc := walshNativeDescriptor n start vertices p rank 0
  let middleInv (τ : State) :=
    τ.mem dst = (if rank < vertices*p then 1 else 0) ∧
    τ.mem (dst+1) = (desc.1 : ℤ) ∧ τ.mem (dst+2) = (desc.2.1 : ℤ) ∧
    ∀ j < fr, Outside dst 3 j → τ.mem j = μ j
  have spec := walshBandMiddlePrepare_meets (d := d+1) (μ := μ)
    hPrepare hd hm hq (by omega) hMod hMiddleRank hSpan hVertices hNWord hTwo hPMax
    hTable hTableEnd hDst
  obtain ⟨final,hInit,hOutput⟩ := oracleLightWalshDenseBandRanked_withMiddle_initialized
    hPrepare hd hm hq hDense hRun (by simpa [frame] using hPowersReady) middleInv (by
      intro mid work hMid
      obtain ⟨_,hLinked,expected,spent,hExec,_,hPost⟩ := spec
      rw [hPrepare,Option.some.injEq] at hLinked
      cases hLinked
      have hMid' : Exec lim P (d+1) (walshBandMiddlePrepareBody pDiv)
          ⟨frame [rank,start,p,vertices,n,fr,divPowers,divBits,dst],μ⟩ mid work := by
        simpa [Expr.val,frame] using hMid
      obtain ⟨rfl,_⟩ := oracleNativeExec_unique hExec hMid'
      exact hPost.2) (by
      intro τ after work r hInv hTest hKeep hLoc hLive
      obtain ⟨hFlag,hVert,hResidue,hFrame⟩ := hInv
      have hDstLoc : τ.loc 17 = (dst : ℤ) := by simpa [frame] using hLoc 17 (by decide)
      have hFlagOne : τ.mem dst = 1 := by
        simpa [Cond.Holds,Expr.val,hDstLoc] using hTest
      have hValid : rank < vertices*p := by
        by_contra hInvalid
        simp [hInvalid] at hFlag
        omega
      simp [desc,walshNativeDescriptor,hValid] at hVert hResidue
      have hArgs : oracleLightDenseBandArgs.map (·.val τ) =
          [(first : ℤ),side,n,((start+rank/p : ℕ) : ℤ),((rank%p : ℕ) : ℤ),cache,p,shift,fr,
            divPowers,divBits,tmp,arena,((2^bits : ℕ) : ℤ),bits,powers] := by
        have hh (j : ℕ) (hj : j ≠ 18) := hLoc j hj
        have h₁ : ((dst : ℤ)+1).toNat = dst+1 := by omega
        have h₂ : ((dst : ℤ)+2).toNat = dst+2 := by omega
        simp [oracleLightDenseBandArgs,Expr.val,Op.eval,hh,frame,h₁,h₂,hVert,hResidue]
      rw [hArgs] at hLive
      have hVertex : start+rank/p < n := by
        have := (Nat.div_lt_iff_lt_mul hMod.mod_pos).2 hValid
        omega
      have hTable' : Seg τ.mem divPowers (powList 2 divBits) := by
        intro j hj
        have hj' : j < divBits := by simpa using hj
        exact (hFrame _ (by omega) (by unfold Outside Apart at *; omega)).trans (hTable j hj)
      have hValue' (i : ℕ) (hi : i < 2^bits) (row : ℕ) (hRow : row < n) :
          |τ.mem (cache+n*row+(start+rank/p))+shift*((((first+i)%side : ℕ) : ℤ))| ≤ V := by
        have hz : n*row+(start+rank/p) < n*n := by
          calc
            _ < n*row+n := Nat.add_lt_add_left hVertex _
            _ = n*(row+1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        have hMem := hFrame (cache+(n*row+(start+rank/p))) (by omega)
          (by rcases hDstCache with h | h
              · exact Or.inr (h.trans (Nat.le_add_right _ _))
              · exact Or.inl ((Nat.add_lt_add_left hz cache).trans_le h))
        rw [show cache+n*row+(start+rank/p) = cache+(n*row+(start+rank/p)) by omega,hMem,← add_assoc]
        exact hValue hValid i hi row hRow
      obtain ⟨finished,hTrack,hReady⟩ := oracleLightWalshDenseBandConcrete_initialized
        hCode ht hp hl hs hb hd hm hq (by omega) hSide hMod hRank hN hVertex hMax
        hTable' hTableEnd hCacheEnd hTmp hTmpTable hTmpCache hArenaTable hArenaCache hSep hShift hValue'
        (fun z hz hEnd => hKeep (hPowersReady z hz hEnd))
        (fun z hz hEnd => hKeep (hCacheReady z hz hEnd)) hLive
      exact ⟨finished,by rw [hArgs]; exact hTrack,by simpa [frame] using hReady⟩)
  exact ⟨final,hInit,by simpa [frame] using hOutput⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepConcreteLaunchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The concrete native launch tracks every heap read in its ranked encoder. -/
theorem oracleLightDenseSweepConcreteLaunch_initialized
    {lim : Limits} {P : Program} {d t pRanked pPrepare pDense pIndicator pTransform pPow pLoop pStage pBlock
      pDiv pMod pQuot band slice bandWidth side n cache p fr divPowers divBits tmp arena bits powers V rank start
      vertices dst : ℕ} {μ : ℕ → ℤ} {σ' : State} {ready : Set ℤ} {shift : ℤ}
    (hRanked : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hCode : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (ht : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+4 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSide : Emod.Pre lim side V fr) (hMod : Emod.Pre lim p V fr)
    (hRank : band*bandWidth+slice*2^bits+2^bits ≤ V) (hN : n ≤ 2^divBits)
    (hMiddleRank : rank ≤ V) (hSpan : start+vertices ≤ n)
    (hVertices : vertices ≤ 2^divBits) (hNWord : (n : ℤ) ≤ lim.word)
    (hMax : (side : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hPMax : (p : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hTable : Seg μ divPowers (powList 2 divBits)) (hTableEnd : divPowers+divBits ≤ fr)
    (hCacheEnd : cache+n*n ≤ fr) (hTmp : tmp < fr) (hDst : dst+3 ≤ fr)
    (hTmpTable : Outside divPowers divBits tmp) (hTmpCache : Outside cache (n*n) tmp)
    (hArenaTable : Apart arena (2^bits) divPowers divBits)
    (hArenaCache : Apart arena (2^bits) cache (n*n))
    (hDstTable : Apart dst 3 divPowers divBits) (hDstCache : Apart dst 3 cache (n*n))
    (hSep : Apart arena (2^bits) powers bits)
    (hShift : |shift| *(side : ℤ) ≤ lim.word)
    (hValue : rank < vertices*p → ∀ i < 2^bits, ∀ row < n,
      |μ (cache+n*row+(start+rank/p))+shift*((((band*bandWidth+slice*2^bits+i)%side : ℕ) : ℤ))| ≤ V)
    (hPowersReady : oracleLightDenseSpan ready (divPowers : ℤ) (divBits : ℤ))
    (hCacheReady : oracleLightDenseSpan ready (cache : ℤ) ((n*n : ℕ) : ℤ))
    (hRun : Exec lim P d (walshDenseSweepLaunchBody pRanked)
      ⟨frame [band,side,n,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers,rank,start,vertices,slice,bandWidth,0,dst],μ⟩ σ' t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepLaunchBody pRanked)
      ⟨frame [band,side,n,cache,p,shift,fr,divPowers,divBits,tmp,arena,
        ((2^bits : ℕ) : ℤ),bits,powers,rank,start,vertices,slice,bandWidth,0,dst],μ⟩ σ' t ready final ∧
      oracleLightDenseSpan final (arena : ℤ) ((2 : ℤ)^bits) := by
  unfold walshDenseSweepLaunchBody at hRun ⊢
  cases hRun with | seq hFirst hCall =>
  cases hFirst with | set hSafe =>
  cases hCall with | call hArgs hEntry hDepth' hBody =>
  rw [hRanked,Option.some.injEq] at hEntry
  cases hEntry
  let first := band*bandWidth+slice*2^bits
  obtain ⟨final,hTrack,hSpan'⟩ := oracleLightWalshDenseRankedConcrete_initialized
    hPrepare hDense hCode ht hp hl hs hb hd hm hq (by omega) hTwo hSide hMod hRank hN
    hMiddleRank hSpan hVertices hNWord hMax hPMax hTable hTableEnd hCacheEnd hTmp hDst
    hTmpTable hTmpCache hArenaTable hArenaCache hDstTable hDstCache hSep hShift hValue
    hPowersReady hCacheReady (by
      simpa [first,Expr.val,Op.eval,frame,Nat.cast_add,Nat.cast_mul] using hBody)
  refine ⟨final,.seq (.set hSafe (by trivial)) (.call hArgs ?_ hRanked hDepth' ?_),hSpan'⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    trivial
  · simpa [first,Expr.val,Op.eval,frame,Nat.cast_add,Nat.cast_mul] using hTrack

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPhysicalLaunchInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Decoder divisions recover the physical side, block, band, middle
and selector-slice ranks of the canonical vector. -/
theorem walshDenseSweepNativeCoordinates_divmod {M k blocks bands : ℕ}
    (good : Finset (WalshBandBlock M k)) (right : Bool)
    (block : Fin blocks) (band : Fin bands) (Q : ↥good)
    (normal : Fin k → Bool) (middle : FoldMiddle M) :
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let j := (walshDenseSweepNativeCoordinates good blocks bands
      (right,block,band,Q,normal,middle)).val
    j/slices/middleCap/bands/blocks = (finTwoEquiv.symm right).val ∧
    j/slices/middleCap/bands%blocks = block.val ∧
    j/slices/middleCap%bands = band.val ∧
    j/slices%middleCap = (walshMiddleLayout M middle).val ∧
    j%slices = (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val := by
  dsimp only
  rw [walshDenseSweepNativeCoordinates_val]
  let slice : Fin (good.card*2^k) :=
    finProdFinEquiv (selectorPhysicalGoodRank good Q,walshWordIndex k normal)
  have hs : slice.val = (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val := by
    change (walshWordIndex k normal).val+2^k*(selectorPhysicalGoodRank good Q).val = _
    ring
  rw [← hs]
  exact walshDenseSweepRank_divmod (finTwoEquiv.symm right) block band (walshMiddleLayout M middle) slice

private theorem densePhysicalLaunch_apart_of_outside {ptr len q width : ℕ}
    (hlen : 0 < len) (hwidth : 0 < width)
    (h : ∀ z, ptr ≤ z → z < ptr+len → Outside q width z) :
    Apart ptr len q width := by
  by_contra! hn
  have hh := h (max ptr q) (le_max_left _ _) (max_lt (by omega) hn.1)
  have hm : max ptr q < q+width := max_lt hn.2 (by omega)
  exact hh.elim (fun H => (Nat.not_lt_of_ge (le_max_right ptr q)) H) (Nat.not_le_of_gt hm)

set_option maxHeartbeats 2200000 in
/-- The selected physical sweep coordinate supplies every bound and
pointer for the native launch. The decoder frame preserves the actual
cached residue and division-power inputs across its five-word write. -/
theorem oracleLightDenseSweepPhysicalLaunch_initialized
    {lim : Limits} {P : Program}
    {d t pRanked pPrepare pDense pIndicator pDiv pMod pQuot pTransform pPow pLoop pStage pBlock
      bc ac fr divPowers tmp base k walshPowers descriptor decodeDst sideTable blockTable : ℕ}
    {x : OracleInst} [NeZero x.p] (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    {original μ mem mid : ℕ → ℤ} {after : State} {ready live : Set ℤ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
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
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let encBits := walshDenseUnitDivBits x.n
    let V := walshDenseUnitMagnitude x.n x.p
    let keep := walshDenseSweepKeeps walshPowers k descriptor tmp decodeDst
    let pinned := fun p l => ∀ z, p ≤ z → z < p+l →
      z < fr ∧ Outside base (count*2^k) z ∧ keep z
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space → (8*(V : ℤ)) ≤ lim.word →
    base+count*2^k ≤ fr → Apart base (count*2^k) walshPowers k →
    descriptor+3 ≤ fr → tmp < fr →
    divPowers+encBits ≤ fr → bc+x.n*x.n ≤ fr → ac+x.n*x.n ≤ fr →
    pinned sideTable 4 → pinned blockTable (2*blocks) →
    pinned divPowers encBits → pinned bc (x.n*x.n) → pinned ac (x.n*x.n) →
    (μ sideTable = (bc : ℤ) ∧ μ (sideTable+1) = 1 ∧
      μ (sideTable+2) = (ac : ℤ) ∧ μ (sideTable+3) = -(side : ℤ)) →
    (∀ b < blocks, μ (blockTable+2*b) = ((b*x.s : ℕ) : ℤ) ∧
      μ (blockTable+2*b+1) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ)) →
    Seg μ divPowers (powList 2 encBits) →
    (∀ i < x.n*x.n, μ (bc+i) = original (x.bc+i) % (x.p : ℤ)) →
    (∀ i < x.n*x.n, μ (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) →
    (∀ z < fr, Outside base (count*2^k) z → keep z → mem z = μ z) →
    (∀ z < fr, Outside decodeDst 5 z → mid z = mem z) →
    ready ⊆ live →
    oracleLightDenseSpan ready (divPowers : ℤ) (encBits : ℤ) →
    oracleLightDenseSpan ready (bc : ℤ) ((x.n*x.n : ℕ) : ℤ) →
    oracleLightDenseSpan ready (ac : ℤ) ((x.n*x.n : ℕ) : ℤ) →
    ∀ (right : Bool) (block : Fin blocks) (band : Fin bands)
      (Q : ↥good) (normal : Fin k → Bool) (middle : FoldMiddle M),
    let j := (walshDenseSweepNativeCoordinates good blocks bands
      (right,block,band,Q,normal,middle)).val
    let arena := base+j*2^k
    let sideRank := (finTwoEquiv.symm right).val
    let slice := (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val
    let rank := (walshMiddleLayout M middle).val
    let args : List ℤ := [band.val,side,x.n,mem (sideTable+2*sideRank),x.p,
      mem (sideTable+2*sideRank+1),fr,divPowers,encBits,tmp,arena,((2^k : ℕ) : ℤ),k,walshPowers,
      rank,mem (blockTable+2*block.val),mem (blockTable+2*block.val+1),slice,bandWidth,0,descriptor]
    Exec lim P d (walshDenseSweepLaunchBody pRanked) ⟨frame args,mid⟩ after t →
    ∃ next, OracleNativeInitializedExec lim P d (walshDenseSweepLaunchBody pRanked)
      ⟨frame args,mid⟩ after t live next ∧ oracleLightDenseSpan next (arena : ℤ) ((2 : ℤ)^k) := by
  intro side M slices middleCap bandWidth blocks bands count encBits V keep pinned
    hFree hWord hOutput hPowers hDst hTmp hEP hBC hAC hPinSide hPinBlock hPinEP hPinBC hPinAC
    hSideData hBlockData hEPData hBCData hACData hFrame hDecodeFrame hLive hEPReady hBCReady hACReady
    right block band Q normal middle j arena sideRank slice rank args hExec
  let index := block.val*(x.n*x.n)
  let layout := oracleUnitPackedLayout x index hp
  let cache := if right then ac else bc
  let shift : ℤ := if right then -(side : ℤ) else 1
  let start := walshMiddleBlockStart x index
  let vertices := walshMiddleBlockVertices x index
  obtain ⟨hPreSide,hPreP,hNBits,hMaxSide,hMaxP,hMaxShift⟩ :=
    walshDenseUnit_wordGuards hn hp hSpace hFree (by exact_mod_cast hWord)
  have hVWord : (V : ℤ) ≤ lim.word := by omega
  have hNWord : (x.n : ℤ) ≤ lim.word := by
    have hNV : x.n ≤ V := by
      have H := Nat.le_mul_of_pos_right (x.n+1) hp
      dsimp [V,walshDenseUnitMagnitude]
      nlinarith only [H]
    exact (by exact_mod_cast hNV : (x.n : ℤ) ≤ V).trans hVWord
  have hTwo : (2 : ℤ) ≤ lim.word := by
    have := hPreP.word
    omega
  have hRead (ptr len i : ℕ) (hPin : pinned ptr len) (hi : i < len) :
      mem (ptr+i) = μ (ptr+i) := by
    obtain ⟨hf,ho,hk⟩ := hPin (ptr+i) (by omega) (by omega)
    exact hFrame _ hf ho hk
  have hReadMid (ptr len i : ℕ) (hPin : pinned ptr len) (hi : i < len) :
      mid (ptr+i) = μ (ptr+i) := by
    obtain ⟨hf,_,hk⟩ := hPin (ptr+i) (by omega) (by omega)
    exact (hDecodeFrame _ hf hk.2.2.2).trans (hRead ptr len i hPin hi)
  have hPinCache : pinned cache (x.n*x.n) := by cases right <;> simpa [cache]
  have hCache : cache+x.n*x.n ≤ fr := by cases right <;> simpa [cache]
  have hCacheData (i : ℕ) (hi : i < x.n*x.n) :
      mid (cache+i) = (if right then -original (x.ac+i) else original (x.bc+i)) % (x.p : ℤ) := by
    rw [hReadMid _ _ _ hPinCache hi]
    cases right <;> simp [cache,hBCData i hi,hACData i hi]
  have hEPSeg : Seg mid divPowers (powList 2 encBits) := by
    apply hEPData.congr
    intro z hz
    rw [length_powList] at hz
    exact hReadMid _ _ _ hPinEP hz
  have hCacheReady : oracleLightDenseSpan live (cache : ℤ) ((x.n*x.n : ℕ) : ℤ) := by
    intro z hz hend
    apply hLive
    cases right <;> simp only [cache,Bool.false_eq_true,ite_false,ite_true]
    · exact hBCReady z hz hend
    · exact hACReady z hz hend
  have hJ : j < count := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).isLt
  have hArenaInside (z : ℕ) (hz : ¬ Outside arena (2^k) z) : ¬ Outside base (count*2^k) z := by
    have hh := Nat.mul_le_mul_right (2^k) hJ
    rw [Nat.succ_mul] at hh
    unfold Outside at *
    dsimp [arena] at *
    omega
  have hArenaApart (ptr len : ℕ) (hlen : 0 < len) (hPin : pinned ptr len) :
      Apart arena (2^k) ptr len := by
    apply densePhysicalLaunch_apart_of_outside (by positivity) hlen
    intro z hza hz
    by_contra! ho
    have hro := (hPin z ho.1 ho.2).2.1
    exact (hArenaInside z (by unfold Outside; omega)) hro
  have hArenaApartWP : Apart arena (2^k) walshPowers k := by
    have hh := Nat.mul_le_mul_right (2^k) hJ
    rw [Nat.succ_mul] at hh
    rcases hPowers with h | h
    · exact Or.inl (by dsimp [arena]; omega)
    · exact Or.inr (h.trans (Nat.le_add_right _ _))
  have hPinnedDesc {ptr len : ℕ} (hlen : 0 < len) (hPin : pinned ptr len) :
      Apart descriptor 3 ptr len :=
    (densePhysicalLaunch_apart_of_outside hlen (by decide)
      (fun z hz hz' => (hPin z hz hz').2.2.2.1)).symm
  have hPinnedTmp {ptr len : ℕ} (hPin : pinned ptr len) : Outside ptr len tmp := by
    by_contra hh
    unfold Outside at hh
    exact (hPin tmp (by omega) (by omega)).2.2.2.2.1 rfl
  have hCachePos : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hEncBitsPos : 0 < encBits := by dsimp [encBits,walshDenseUnitDivBits]; omega
  have hSideRank : sideRank < 2 := (finTwoEquiv.symm right).isLt
  have hSideCache : mem (sideTable+2*sideRank) = (cache : ℤ) := by
    rw [hRead _ _ _ hPinSide (show 2*sideRank < 4 by omega)]
    cases right <;> simpa [sideRank,cache] using (by first | exact hSideData.1 | exact hSideData.2.2.1)
  have hSideShift : mem (sideTable+2*sideRank+1) = shift := by
    rw [Nat.add_assoc,hRead _ _ _ hPinSide (show 2*sideRank+1 < 4 by omega)]
    cases right <;> simpa [sideRank,shift] using (by first | exact hSideData.2.1 | exact hSideData.2.2.2)
  have ⟨hStart,hVertices⟩ := walshDenseSweepBlockTable_native hn block.val
  have hBlockStart : mem (blockTable+2*block.val) = (start : ℤ) := by
    rw [hRead _ _ _ hPinBlock (show 2*block.val < 2*blocks by have := block.isLt; omega)]
    exact (hBlockData _ block.isLt).1.trans (by exact_mod_cast hStart.symm)
  have hBlockVertices : mem (blockTable+2*block.val+1) = (vertices : ℤ) := by
    rw [Nat.add_assoc,hRead _ _ _ hPinBlock (show 2*block.val+1 < 2*blocks by have := block.isLt; omega)]
    exact (hBlockData _ block.isLt).2.trans (by exact_mod_cast hVertices.symm)
  have hSpan : start+vertices ≤ x.n := by
    have hStartLe : start ≤ x.n := by
      rw [show start = block.val*x.s from hStart]
      exact ((walshNativeBlockCount_live (n := x.n) hs).1 _ block.isLt).le
    have hv : vertices ≤ x.n-start := min_le_right ..
    omega
  obtain ⟨hRank,hFirst,hVerticesBits⟩ :=
    walshDenseUnit_rankBounds (index := index) hn hs hsn hp good hFit band Q normal middle
  have hFirstEq := walshDenseSweepLaunch_first good Q band.val normal
  have hFirst' : band.val*bandWidth+slice*2^k+2^k ≤ V := by
    change band.val*selectorPhysicalBandWidth good+slice*2^k+2^k ≤ V
    rw [hFirstEq]
    exact hFirst
  have hValue : rank < vertices*x.p → ∀ i < 2^k, ∀ row < x.n,
      |mid (cache+x.n*row+(start+rank/x.p))+
        shift*((((band.val*bandWidth+slice*2^k+i)%side : ℕ) : ℤ))| ≤ V := by
    intro hValid i hi row hr
    have hVertex : start+rank/x.p < x.n := by
      have := (Nat.div_lt_iff_lt_mul hp).2 hValid
      omega
    exact walshDenseUnit_cachedValue (index := index) hp original mid right _ row
      (band.val*bandWidth+slice*2^k+i) hVertex hr hCacheData
  simp only [args,hSideCache,hSideShift,hBlockStart,hBlockVertices] at hExec ⊢
  exact oracleLightDenseSweepConcreteLaunch_initialized he hPrepare hDense hInd hTransform hPow hLoop
    hStage hBlock hDiv hModCode hQuot hDepth hTwo hPreSide hPreP hFirst' hNBits hRank hSpan
    hVerticesBits hNWord hMaxSide hMaxP hEPSeg hEP hCache hTmp hDst
    (hPinnedTmp hPinEP) (hPinnedTmp hPinCache)
    (hArenaApart _ _ hEncBitsPos hPinEP) (hArenaApart _ _ hCachePos hPinCache)
    (hPinnedDesc hEncBitsPos hPinEP) (hPinnedDesc hCachePos hPinCache) hArenaApartWP
    (hMaxShift right) hValue (fun z hz hEnd => hLive (hEPReady z hz hEnd)) hCacheReady hExec

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepTrialLoopInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Row-wise initialization covers the entire packed coefficient array. -/
theorem oracleLightDenseSpan_of_rows
    {ready : Set ℤ} {base count width : ℤ} (hWidth : 0 < width)
    (hRows : ∀ j : ℤ, 0 ≤ j → j < count →
      oracleLightDenseSpan ready (base+j*width) width) :
    oracleLightDenseSpan ready base (count*width) := by
  intro i hi he
  have hDiv : 0 ≤ i/width := Int.ediv_nonneg hi hWidth.le
  have hRem : 0 ≤ i%width := Int.emod_nonneg i hWidth.ne'
  have hRemLt : i%width < width := Int.emod_lt_of_pos i hWidth
  have hEq : i/width*width+i%width = i := by
    exact Int.ediv_mul_add_emod i width
  have hRank : i/width < count := by
    by_contra! hGe
    have hProd := mul_le_mul_of_nonneg_right hGe hWidth.le
    omega
  have hCell := hRows (i/width) hDiv hRank (i%width) hRem hRemLt
  rwa [add_assoc,hEq] at hCell

def oracleLightDenseTrialVectorCount (σ : State) (blocks : ℤ) : ℤ :=
  2*blocks*σ.loc 10*σ.loc 9*σ.loc 8

/-- Compose the actual metadata and power preparation with the sweep
controller. Each job receives its flat rank and physical row address.
The output includes the whole initialized table as one span. -/
theorem oracleLightDenseSweepTrial_loop_initialized
    {lim : Limits} {P : Program} {d t pSetup pPowers pSweep pPow pJob : ℕ}
    {setup job : Stmt} {σ out : State} {ready : Set ℤ}
    {R : State → Set ℤ → Prop} {blocks : ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (hSetup : P[pSetup]? = some setup)
    (hPowers : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hSweep : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some job)
    (h : Exec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep) σ out t)
    (hWidth : 0 < σ.loc 19)
    (hSetupRun : ∀ {after : State} {work : ℕ},
      Exec lim P (d+1) setup ⟨frame ((List.range 24).map σ.loc),σ.mem⟩ after work →
      ∃ r, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame ((List.range 24).map σ.loc),σ.mem⟩ after work ready r ∧
        OracleLightDensePowerContext (σ.loc 0) after.mem r ∧ after.loc 0 = blocks ∧ R after r)
    (hInv : ∀ {metadata powered : State} {powerWork : ℕ} {r r' : Set ℤ},
      R metadata r →
      OracleNativeInitializedExec lim P (d+1) (walshDenseSweepPowersBody pPow)
        ⟨frame [σ.loc 0],metadata.mem⟩ powered powerWork r r' →
      Inv powered.mem)
    (hRankRun : ∀ {metadata : State} {r poweredReady : Set ℤ}
        {i : ℤ} {μ : ℕ → ℤ} {result : State} {work : ℕ} {live : Set ℤ},
      R metadata r → r ⊆ poweredReady →
      OracleLightDensePowerTables (σ.loc 0) metadata.mem poweredReady →
      poweredReady ⊆ live → Inv μ → 0 ≤ i → i < oracleLightDenseTrialVectorCount σ blocks →
      Exec lim P (d+2) job ⟨frame [σ.loc 0,i,σ.loc 24+i*σ.loc 19],μ⟩ result work →
      ∃ next, OracleNativeInitializedExec lim P (d+2) job
        ⟨frame [σ.loc 0,i,σ.loc 24+i*σ.loc 19],μ⟩ result work live next ∧
        oracleLightDenseSpan next (σ.loc 24+i*σ.loc 19) (σ.loc 19) ∧ Inv result.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep)
      σ out t ready final ∧ Inv out.mem ∧
      oracleLightDenseSpan final (σ.loc 24) (oracleLightDenseTrialVectorCount σ blocks * σ.loc 19) := by
  refine oracleLightDenseSweepTrial_initialized
    (R := fun metadata r => metadata.loc 0 = blocks ∧ R metadata r)
    (Q := fun _ mem live => Inv mem ∧
      oracleLightDenseSpan live (σ.loc 24) (oracleLightDenseTrialVectorCount σ blocks * σ.loc 19))
     hSetup hPowers hPow hSweep h (@hSetupRun) ?_
  intro metadata powered after powerWork work r r' hMeta hPower hTables before hRun
  have hArgs : [2*before.loc 25*before.loc 10*before.loc 9*before.loc 8,
      before.loc 24,before.loc 19,before.loc 0] =
    [oracleLightDenseTrialVectorCount σ blocks,σ.loc 24,σ.loc 19,σ.loc 0] := by
    simp [before,oracleLightDenseSweepTrialBefore,oracleLightDenseTrialVectorCount,
      Function.update_of_ne,hMeta.1]
  rw [hArgs] at hRun ⊢
  have hInv' : Inv before.mem := hInv (powered := powered) hMeta.2 hPower
  obtain ⟨next,hLoop,hPost,hRows⟩ := walshDenseSweep_initialized (ready := r') Inv hJob hRun
    (by
      intro i μ result work live hLo hHi hSubset hState hCall
      exact hRankRun hMeta.2 hPower.keeps hTables hSubset hState hLo hHi hCall)
    hInv'
  exact ⟨next,hLoop,hPost,oracleLightDenseSpan_of_rows hWidth hRows⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepSemanticInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The immutable metadata ranges and the two quotient power ranges used
during the dense sweep. -/
structure OracleLightDenseMetadataLayout where
  context : ℕ
  sideTable : ℕ
  blockTable : ℕ
  blocks : ℕ
  n : ℕ
  s : ℕ
  bc : ℕ
  ac : ℕ
  digitSide : ℕ
  powers : ℕ
  bits : ℕ
  encPowers : ℕ
  encBits : ℕ

structure OracleLightDenseMetadata (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (μ : ℕ → ℤ) : Prop where
  context : ∀ i < 21, μ (l.context+i) = words[i]!
  sides : μ l.sideTable = (l.bc : ℤ) ∧ μ (l.sideTable+1) = 1 ∧
    μ (l.sideTable+2) = (l.ac : ℤ) ∧ μ (l.sideTable+3) = -(l.digitSide : ℤ)
  blockRows : ∀ i < l.blocks, μ (l.blockTable+2*i) = ((i*l.s : ℕ) : ℤ) ∧
    μ (l.blockTable+2*i+1) = ((min l.s (l.n-i*l.s) : ℕ) : ℤ)

structure OracleLightDenseMetadataApart (l : OracleLightDenseMetadataLayout) : Prop where
  context : Apart l.powers l.bits l.context 21
  encContext : Apart l.encPowers l.encBits l.context 21
  side : Apart l.powers l.bits l.sideTable 4
  encSide : Apart l.encPowers l.encBits l.sideTable 4
  block : Apart l.powers l.bits l.blockTable (2*l.blocks)
  encBlock : Apart l.encPowers l.encBits l.blockTable (2*l.blocks)

structure OracleLightDensePoweredMetadata (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (μ : ℕ → ℤ) : Prop where
  metadata : OracleLightDenseMetadata l words μ
  powers : Seg μ l.powers (powList 2 l.bits)
  encPowers : Seg μ l.encPowers (powList 2 l.encBits)

private theorem denseMetadata_kept {l : OracleLightDenseMetadataLayout}
    {words : List ℤ} {μ mem : ℕ → ℤ} (h : OracleLightDenseMetadata l words μ)
    (apart : OracleLightDenseMetadataApart l)
    (hFrame : SameOutside2 μ mem l.powers l.bits l.encPowers l.encBits) :
    OracleLightDenseMetadata l words mem := by
  have keep {base len : ℕ} (hP : Apart l.powers l.bits base len)
      (hE : Apart l.encPowers l.encBits base len) (i : ℕ) (hi : i < len) :
      mem (base+i) = μ (base+i) := by
    apply hFrame
    unfold Apart at hP hE
    unfold Outside
    constructor <;> omega
  refine ⟨fun i hi => (keep apart.context apart.encContext i hi).trans (h.context i hi),?_,?_⟩
  obtain ⟨hBC,hOne,hAC,hShift⟩ := h.sides
  · exact ⟨by simpa using (keep apart.side apart.encSide 0 (by decide)).trans (by simpa using hBC),
      (keep apart.side apart.encSide 1 (by decide)).trans hOne,
      (keep apart.side apart.encSide 2 (by decide)).trans hAC,
      (keep apart.side apart.encSide 3 (by decide)).trans hShift⟩
  · intro i hi
    obtain ⟨hStart,hExtent⟩ := h.blockRows i hi
    exact ⟨(keep apart.block apart.encBlock (2*i) (by omega)).trans hStart,
      by simpa only [Nat.add_assoc] using
        (keep apart.block apart.encBlock (2*i+1) (by omega)).trans
          (by simpa only [Nat.add_assoc] using hExtent)⟩

/-- The exact relational outcome of the actual power phase retains all
metadata and populates both quotient power tables. -/
theorem oracleLightDenseSweepPowered_metadata
    {lim : Limits} {P : Program} {d t entry pPow : ℕ}
    {l : OracleLightDenseMetadataLayout} {words : List ℤ}
    {μ : ℕ → ℤ} {powered : State}
    (he : P[entry]? = some (walshDenseSweepPowersBody pPow))
    (hp : P[pPow]? = some powTableBody)
    (hDepth : d < lim.depth)
    (hContextFit : l.context+21 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 12 ≤ lim.word)
    (hMeta : OracleLightDenseMetadata l words μ)
    (hFields : words[5]! = (l.powers : ℤ) ∧ words[6]! = (l.bits : ℤ) ∧
      words[11]! = (l.encPowers : ℤ) ∧ words[12]! = (l.encBits : ℤ))
    (hPowFit : l.powers+l.bits ≤ lim.space)
    (hEncFit : l.encPowers+l.encBits ≤ lim.space)
    (hApart : OracleLightDenseMetadataApart l)
    (hSep : Apart l.powers l.bits l.encPowers l.encBits)
    (hPowBound : ((2^l.bits : ℕ) : ℤ) ≤ lim.word)
    (hEncBound : ((2^l.encBits : ℕ) : ℤ) ≤ lim.word)
    (hRun : Exec lim P d (walshDenseSweepPowersBody pPow) ⟨frame [l.context],μ⟩ powered t) :
    OracleLightDensePoweredMetadata l words powered.mem := by
  have hValues := walshDenseSweepPowers_meets he hp hDepth hContextFit hSpace hSmall
    ((hMeta.context 5 (by decide)).trans hFields.1)
    ((hMeta.context 6 (by decide)).trans hFields.2.1)
    ((hMeta.context 11 (by decide)).trans hFields.2.2.1)
    ((hMeta.context 12 (by decide)).trans hFields.2.2.2)
    hPowFit hEncFit hApart.context hSep hPowBound hEncBound
  obtain ⟨body,hCode,out,time,hOut,_,hPost⟩ := hValues
  rw [he,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hOut hRun
  obtain ⟨hPow,hEnc,hFrame⟩ := hPost
  exact ⟨denseMetadata_kept hMeta hApart hFrame,hPow,hEnc⟩


/-- Convert the actual setup outcome to the metadata contract consumed
by the powered sweep. Ready spans and exact values refer to the same
execution. -/
theorem oracleLightDenseSweepSetup_metadata
    {lim : Limits} {P : Program} {d t entry pTables pContext pCount pSide pBlock budget : ℕ}
    {l : OracleLightDenseMetadataLayout} {words args : List ℤ}
    {μ : ℕ → ℤ} {after : State} {ready : Set ℤ}
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hEntry : P[entry]? = some (walshDenseSweepSetupBody pTables pContext))
    (hBase : frame args 0 = l.context) (hn : frame args 1 = l.n) (hs : frame args 2 = l.s)
    (hSBase : frame args 6 = l.sideTable) (hBBase : frame args 7 = l.blockTable)
    (hBlocks : l.blocks = walshNativeBlockCount l.n l.s)
    (hsPos : 0 < l.s) (hnFit : (l.n : ℤ) ≤ lim.word) (hsFit : (l.s : ℤ) ≤ lim.word)
    (hApart : Apart l.powers l.bits l.context 21)
    (hFields : words[5]! = (l.powers : ℤ) ∧ words[6]! = (l.bits : ℤ) ∧
      words[11]! = (l.encPowers : ℤ) ∧ words[12]! = (l.encBits : ℤ))
    (hRun : Exec lim P d (walshDenseSweepSetupBody pTables pContext) ⟨frame args,μ⟩ after t)
    (hSpec : Meets lim P entry d args μ budget (fun ret mem =>
      ret = (l.blocks : ℤ) ∧ (∀ i < 21, mem (l.context+i) = words[i]!) ∧
      (mem l.sideTable = (l.bc : ℤ) ∧ mem (l.sideTable+1) = 1 ∧
        mem (l.sideTable+2) = (l.ac : ℤ) ∧ mem (l.sideTable+3) = -(l.digitSide : ℤ)) ∧
      (∀ i < l.blocks, mem (l.blockTable+2*i) = ((i*l.s : ℕ) : ℤ) ∧
        mem (l.blockTable+2*i+1) = ((min l.s (l.n-i*l.s) : ℕ) : ℤ)))) :
    ∃ next, OracleNativeInitializedExec lim P d (walshDenseSweepSetupBody pTables pContext)
      ⟨frame args,μ⟩ after t ready next ∧
      OracleLightDensePowerContext l.context after.mem next ∧
      oracleLightDenseSpan next l.sideTable 4 ∧
      oracleLightDenseSpan next l.blockTable (2*(l.blocks : ℤ)) ∧
      after.loc 0 = (l.blocks : ℤ) ∧ OracleLightDenseMetadata l words after.mem := by
  have hSpec' : Meets lim P entry d args μ budget (fun ret mem =>
      mem (l.context+5) = (l.powers : ℤ) ∧ mem (l.context+6) = (l.bits : ℤ) ∧
      mem (l.context+11) = (l.encPowers : ℤ) ∧ mem (l.context+12) = (l.encBits : ℤ) ∧
      ret = (l.blocks : ℤ) ∧ OracleLightDenseMetadata l words mem) := by
    obtain ⟨body,hCode,out,time,hOut,hTime,hRet,hCtx,hSide,hBlock⟩ := hSpec
    refine ⟨body,hCode,out,time,hOut,hTime,(hCtx 5 (by decide)).trans hFields.1,
      (hCtx 6 (by decide)).trans hFields.2.1,(hCtx 11 (by decide)).trans hFields.2.2.1,
      (hCtx 12 (by decide)).trans hFields.2.2.2,hRet,⟨hCtx,hSide,hBlock⟩⟩
  obtain ⟨next,hExec,hPowerContext,hSideSpan,hBlockSpan,hRet,hMeta⟩ :=
    oracleLightDenseSweepSetup_powerContext (ready := ready) hTables hContext hCount hSide
      hBlock hEntry hBase hn hs hsPos hnFit hsFit hApart hRun hSpec'
  exact ⟨next,hExec,hPowerContext,hSBase ▸ hSideSpan,hBBase ▸ hBlocks.symm ▸ hBlockSpan,hRet,hMeta⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepInvariant` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Values stable across all ranks of a physical trial. The Walsh
transform's own power table is temporary workspace for each rank. -/
structure OracleLightDenseSweepInvariant (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (source μ : ℕ → ℤ) : Prop where
  powered : OracleLightDensePoweredMetadata l words μ
  leftCache : ∀ i < l.n*l.n, μ (l.bc+i) = source (l.bc+i)
  rightCache : ∀ i < l.n*l.n, μ (l.ac+i) = source (l.ac+i)

/-- A ranked job's allowed writes cover its own output row and the
fixed Walsh, descriptor, and remainder scratch regions. -/
def OracleLightDenseRankFrame (a : WalshDenseSweepArena) (k row width : ℕ)
    (μ out : ℕ → ℤ) : Prop :=
  ∀ z < a.free, Outside row width z → Outside a.walshPowers k z →
    Outside a.encoderDescriptor 3 z → z ≠ a.temp →
    Outside a.decoderDescriptor 5 z → out z = μ z

private theorem densePinned_congr
    {a : WalshDenseSweepArena} {k row width tableSlots ptr len : ℕ}
    {μ out : ℕ → ℤ}
    (hFrame : OracleLightDenseRankFrame a k row width μ out)
    (hRow : a.table ≤ row) (hEnd : row+width ≤ a.table+tableSlots)
    (hPin : a.pinned k tableSlots ptr len) {i : ℕ} (hi : i < len) :
    out (ptr+i) = μ (ptr+i) := by
  obtain ⟨hFree,hTable,hWalsh,hEnc,hTmp,hDec⟩ := hPin (ptr+i) (by omega) (by omega)
  apply hFrame _ hFree _ hWalsh hEnc hTmp hDec
  unfold Outside at *
  omega

theorem OracleLightDenseSweepInvariant.rankFrame
    {a : WalshDenseSweepArena} {l : OracleLightDenseMetadataLayout}
    {k row width tableSlots : ℕ} {words : List ℤ} {source μ out : ℕ → ℤ}
    (h : OracleLightDenseSweepInvariant l words source μ)
    (hFrame : OracleLightDenseRankFrame a k row width μ out)
    (hRow : a.table ≤ row) (hEnd : row+width ≤ a.table+tableSlots)
    (hContext : a.pinned k tableSlots l.context 21)
    (hSide : a.pinned k tableSlots l.sideTable 4)
    (hBlock : a.pinned k tableSlots l.blockTable (2*l.blocks))
    (hPow : a.pinned k tableSlots l.powers l.bits)
    (hEnc : a.pinned k tableSlots l.encPowers l.encBits)
    (hBC : a.pinned k tableSlots l.bc (l.n*l.n))
    (hAC : a.pinned k tableSlots l.ac (l.n*l.n)) :
    OracleLightDenseSweepInvariant l words source out := by
  have preserve {ptr len : ℕ} (hPin : a.pinned k tableSlots ptr len) {i : ℕ} (hi : i < len) :=
    densePinned_congr hFrame hRow hEnd hPin hi
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · exact fun i hi => (preserve hContext hi).trans (h.powered.metadata.context i hi)
  · obtain ⟨h0,h1,h2,h3⟩ := h.powered.metadata.sides
    exact ⟨by simpa using (preserve hSide (i := 0) (by decide)).trans (by simpa using h0),
      (preserve hSide (by decide)).trans h1,(preserve hSide (by decide)).trans h2,
      (preserve hSide (by decide)).trans h3⟩
  · intro i hi
    obtain ⟨hStart,hSize⟩ := h.powered.metadata.blockRows i hi
    exact ⟨(preserve hBlock (i := 2*i) (by omega)).trans hStart,by
      simpa only [Nat.add_assoc] using
        (preserve hBlock (i := 2*i+1) (by omega)).trans (by simpa only [Nat.add_assoc] using hSize)⟩
  · apply h.powered.powers.congr
    intro i hi
    rw [length_powList] at hi
    exact preserve hPow hi
  · apply h.powered.encPowers.congr
    intro i hi
    rw [length_powList] at hi
    exact preserve hEnc hi
  · exact fun i hi => (preserve hBC hi).trans (h.leftCache i hi)
  · exact fun i hi => (preserve hAC hi).trans (h.rightCache i hi)

/-- Explicit placement witnesses for the canonical contiguous trial arena. -/
structure OracleLightDenseMetadataPlaced (l : OracleLightDenseMetadataLayout)
    (a : WalshDenseSweepArena) (bits encBits : ℕ) : Prop where
  context : l.context = a.context
  side : l.sideTable = a.sideTable
  block : l.blockTable = a.blockTable
  powers : l.powers = a.decoderPowers
  encPowers : l.encPowers = a.encoderPowers
  bits_eq : l.bits = bits
  encBits_eq : l.encBits = encBits

theorem OracleLightDenseSweepInvariant.nativeRankFrame
    {start bits encBits k count rank width : ℕ}
    {l : OracleLightDenseMetadataLayout} {words : List ℤ} {source μ out : ℕ → ℤ}
    (h : OracleLightDenseSweepInvariant l words source μ)
    (hRank : rank < count)
    (hBC : l.bc+l.n*l.n ≤ start) (hAC : l.ac+l.n*l.n ≤ start) :
    let a := walshDenseSweepArena start l.blocks bits encBits k (count*width)
    OracleLightDenseMetadataPlaced l a bits encBits →
    OracleLightDenseRankFrame a k (a.table+rank*width) width μ out →
    OracleLightDenseSweepInvariant l words source out := by
  intro a hPlaced hFrame
  obtain ⟨hContext,hSide,hBlock,hPow,hEnc⟩ :=
    walshDenseSweepArena_pinnedMetadata start l.blocks bits encBits k (count*width)
  have hEnd : rank*width+width ≤ count*width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hRank
  exact h.rankFrame hFrame (by omega) (by omega)
    (hPlaced.context ▸ hContext) (hPlaced.side ▸ hSide) (hPlaced.block ▸ hBlock)
    (hPlaced.powers ▸ hPlaced.bits_eq ▸ hPow) (hPlaced.encPowers ▸ hPlaced.encBits_eq ▸ hEnc)
    (walshDenseSweepArena_pinnedInput hBC) (walshDenseSweepArena_pinnedInput hAC)

/-- Any caller-owned Walsh power table in the pinned prefix also survives.
The scratch Walsh table of the active row is regenerated by that row. -/
theorem oracleLightDenseSweep_preservePinnedPowers
    {a : WalshDenseSweepArena} {k row width tableSlots ptr len : ℕ}
    {μ out : ℕ → ℤ}
    (hSeg : Seg μ ptr (powList 2 len))
    (hFrame : OracleLightDenseRankFrame a k row width μ out)
    (hRow : a.table ≤ row) (hEnd : row+width ≤ a.table+tableSlots)
    (hPin : a.pinned k tableSlots ptr len) : Seg out ptr (powList 2 len) := by
  apply hSeg.congr
  intro i hi
  rw [length_powList] at hi
  exact densePinned_congr hFrame hRow hEnd hPin hi


/-- Apply the semantic frame to the same concrete execution tracked by
the initialized rank proof. This preserves the loop invariant and
also exposes any rank-specific semantic postcondition. -/
theorem oracleLightDenseSweepInvariant_of_jobMeets
    {lim : Limits} {P : Program} {d t p tick start bits encBits k count rank width : ℕ}
    {job : Stmt} {l : OracleLightDenseMetadataLayout} {words args : List ℤ}
    {source μ : ℕ → ℤ} {out : State} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[p]? = some job)
    (hRun : Exec lim P d job ⟨frame args,μ⟩ out t)
    (hInv : OracleLightDenseSweepInvariant l words source μ)
    (hRank : rank < count)
    (hBC : l.bc+l.n*l.n ≤ start) (hAC : l.ac+l.n*l.n ≤ start) :
    let a := walshDenseSweepArena start l.blocks bits encBits k (count*width)
    OracleLightDenseMetadataPlaced l a bits encBits →
    Meets lim P p d args μ tick (fun ret mem =>
      Q ret mem ∧ OracleLightDenseRankFrame a k (a.table+rank*width) width μ mem) →
    OracleLightDenseSweepInvariant l words source out.mem ∧ Q (out.loc 0) out.mem := by
  intro a hPlaced hSpec
  obtain ⟨code,hCode,result,time,hResult,_,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hResult hRun
  exact ⟨hInv.nativeRankFrame hRank hBC hAC hPlaced hPost.2,hPost.1⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepCanonicalInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Scalar inputs to one physical trial, before allocating its canonical arena. -/
structure OracleLightDenseTrialGeometry where
  start : ℕ
  n : ℕ
  s : ℕ
  digitSide : ℕ
  bc : ℕ
  ac : ℕ
  slices : ℕ
  middleCap : ℕ
  bands : ℕ
  p : ℕ
  bits : ℕ
  encBits : ℕ
  k : ℕ
  bandWidth : ℕ

namespace OracleLightDenseTrialGeometry

def blocks (g : OracleLightDenseTrialGeometry) := walshNativeBlockCount g.n g.s

def count (g : OracleLightDenseTrialGeometry) := 2*g.blocks*g.bands*g.middleCap*g.slices

def width (g : OracleLightDenseTrialGeometry) : ℕ := 2^g.k

def arena (g : OracleLightDenseTrialGeometry) :=
  walshDenseSweepArena g.start g.blocks g.bits g.encBits g.k (g.count*g.width)

def layout (g : OracleLightDenseTrialGeometry) : OracleLightDenseMetadataLayout :=
  ⟨g.arena.context,g.arena.sideTable,g.arena.blockTable,g.blocks,g.n,g.s,g.bc,g.ac,
    g.digitSide,g.arena.decoderPowers,g.bits,g.arena.encoderPowers,g.encBits⟩

def words (g : OracleLightDenseTrialGeometry) : List ℤ :=
  walshDenseSweepContextWords g.slices g.middleCap g.bands g.blocks g.arena.free
    g.arena.decoderPowers g.bits g.arena.decoderDescriptor g.digitSide g.n g.p
    g.arena.encoderPowers g.encBits g.arena.temp g.width g.k g.arena.sideTable
    g.arena.blockTable g.arena.walshPowers g.bandWidth g.arena.encoderDescriptor

def setupArgs (g : OracleLightDenseTrialGeometry) : List ℤ :=
  [g.arena.context,g.n,g.s,g.digitSide,g.bc,g.ac,g.arena.sideTable,g.arena.blockTable,g.slices,
    g.middleCap,g.bands,g.arena.free,g.arena.decoderPowers,g.bits,g.arena.decoderDescriptor,g.p,
    g.arena.encoderPowers,g.encBits,g.arena.temp,g.width,g.k,g.arena.walshPowers,g.bandWidth,
    g.arena.encoderDescriptor]

def args (g : OracleLightDenseTrialGeometry) : List ℤ := g.setupArgs ++ [(g.arena.table : ℤ)]

def metadataReady (g : OracleLightDenseTrialGeometry) (r : Set ℤ) : Prop :=
  oracleLightDenseSpan r g.arena.context 21 ∧ oracleLightDenseSpan r g.arena.sideTable 4 ∧
    oracleLightDenseSpan r g.arena.blockTable (2*(g.blocks : ℤ))

def powersReady (g : OracleLightDenseTrialGeometry) (r : Set ℤ) : Prop :=
  oracleLightDenseSpan r g.arena.decoderPowers g.bits ∧ oracleLightDenseSpan r g.arena.encoderPowers g.encBits

end OracleLightDenseTrialGeometry

theorem oracleLightDenseSweepCanonical_initialized
    {lim : Limits} {P : Program} {d t pSetup pPowers pSweep pPow pJob
      pTables pContext pCount pSide pBlock : ℕ}
    {job : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (g : OracleLightDenseTrialGeometry)
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hPowers : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hSweep : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some job)
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlock))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlock : P[pBlock]? = some walshDenseSweepBlockTableBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 12 ≤ lim.word)
    (hRoom : g.arena.free ≤ lim.space) (hs : 0 < g.s) (hSFit : (g.s : ℤ) ≤ lim.word)
    (hFit : ∀ z ∈ g.words, |z| ≤ lim.word)
    (hPowBound : ((2^g.bits : ℕ) : ℤ) ≤ lim.word)
    (hEncBound : ((2^g.encBits : ℕ) : ℤ) ≤ lim.word)
    (hBC : g.bc+g.n*g.n ≤ g.start) (hAC : g.ac+g.n*g.n ≤ g.start)
    (hReadyBC : oracleLightDenseSpan ready g.bc ((g.n*g.n : ℕ) : ℤ))
    (hReadyAC : oracleLightDenseSpan ready g.ac ((g.n*g.n : ℕ) : ℤ))
    (hRun : Exec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep) ⟨frame g.args,μ⟩ out t)
    (hRankRun : ∀ {i : ℤ} {mem : ℕ → ℤ} {result : State} {work : ℕ} {live : Set ℤ},
      0 ≤ i → i < (g.count : ℤ) → OracleLightDenseSweepInvariant g.layout g.words μ mem →
      g.metadataReady live → g.powersReady live →
      oracleLightDenseSpan live g.bc ((g.n*g.n : ℕ) : ℤ) →
      oracleLightDenseSpan live g.ac ((g.n*g.n : ℕ) : ℤ) →
      Exec lim P (d+2) job ⟨frame [g.arena.context,i,g.arena.table+i*g.width],mem⟩ result work →
      ∃ next, OracleNativeInitializedExec lim P (d+2) job
        ⟨frame [g.arena.context,i,g.arena.table+i*g.width],mem⟩ result work live next ∧
        oracleLightDenseSpan next (g.arena.table+i*g.width) g.width ∧
        OracleLightDenseSweepInvariant g.layout g.words μ result.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep)
      ⟨frame g.args,μ⟩ out t ready final ∧ OracleLightDenseSweepInvariant g.layout g.words μ out.mem ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) := by
  let a := g.arena
  let σ : State := ⟨frame g.args,μ⟩
  let R (metadata : State) (r : Set ℤ) :=
    g.metadataReady r ∧ ready ⊆ r ∧ OracleLightDenseMetadata g.layout g.words metadata.mem ∧
    ∀ i < g.start, metadata.mem i = μ i
  have hFields : g.words[5]! = (a.decoderPowers : ℤ) ∧ g.words[6]! = (g.bits : ℤ) ∧
      g.words[11]! = (a.encoderPowers : ℤ) ∧ g.words[12]! = (g.encBits : ℤ) :=
    ⟨rfl,rfl,rfl,rfl⟩
  have hNFit : (g.n : ℤ) ≤ lim.word :=
    (abs_le.mp (hFit _ (by simp [OracleLightDenseTrialGeometry.words,walshDenseSweepContextWords]))).2
  obtain ⟨hCtxEnd,hSideEnd,hBlockEnd,hDecEnd,hEncEnd,_⟩ :=
    walshDenseSweepArena_fit g.start g.blocks g.bits g.encBits g.k (g.count*g.width)
  obtain ⟨hSB,hCS,hCB,hDC,hEC,hDE,hDS,hES,hDB,hEB⟩ :=
    walshDenseSweepArena_setupApart g.start g.blocks g.bits g.encBits g.k (g.count*g.width)
  have hSetupSpec := walshDenseSweepSetup_meets (d := d+1) (μ := μ) hSetup hTables hContext
    hCount hSide hBlock hs hSFit (hBC := by
      have hStart : g.start ≤ g.arena.free := by dsimp [OracleLightDenseTrialGeometry.arena,walshDenseSweepArena]; omega
      exact (Nat.cast_le.mpr (show g.bc ≤ lim.space by omega)).trans hSpace)
    (hAC := by
      have hStart : g.start ≤ g.arena.free := by dsimp [OracleLightDenseTrialGeometry.arena,walshDenseSweepArena]; omega
      exact (Nat.cast_le.mpr (show g.ac ≤ lim.space by omega)).trans hSpace)
    (hSideEnd.trans hRoom) (hBlockEnd.trans hRoom) (hCtxEnd.trans hRoom) hSB hCS hCB hSpace
    (by omega) (by omega) hFit
  have hCountValue : oracleLightDenseTrialVectorCount σ g.blocks = (g.count : ℤ) := by
    change 2*(g.blocks : ℤ)*g.bands*g.middleCap*g.slices = (g.count : ℤ)
    simp [OracleLightDenseTrialGeometry.count]
  have hWidth : 0 < σ.loc 19 := by
    change 0 < (g.width : ℤ)
    unfold OracleLightDenseTrialGeometry.width
    positivity
  have hTrial := oracleLightDenseSweepTrial_loop_initialized
    (σ := σ) (blocks := (g.blocks : ℤ)) (R := R) (ready := ready)
    (OracleLightDenseSweepInvariant g.layout g.words μ)
    hSetup hPowers hPow hSweep hJob hRun hWidth ?_ ?_ ?_
  · have hBaseEq : σ.loc 24 = (g.arena.table : ℤ) := rfl
    have hWidthEq : σ.loc 19 = (g.width : ℤ) := rfl
    simpa only [hCountValue,hBaseEq,hWidthEq,Nat.cast_mul] using hTrial
  · intro metadata work hExec
    change Exec lim P (d+1) (walshDenseSweepSetupBody pTables pContext)
      ⟨frame g.setupArgs,μ⟩ metadata work at hExec
    obtain ⟨r,hTrace,hCtx,hSides,hBlocks⟩ :=
      walshDenseSweepSetup_initialized (r := ready) hTables hContext hCount hSide hBlock
        (by rfl) (by rfl) hs hNFit hSFit hExec
    obtain ⟨prog,hProg,result,time,hResult,_,hRet,hWords,hSideData,hBlockData,hFrame⟩ := hSetupSpec
    rw [hSetup,Option.some.injEq] at hProg
    cases hProg
    obtain ⟨rfl,_⟩ := oracleNativeExec_unique hResult hExec
    refine ⟨r,hTrace,?_,hRet,⟨hCtx,hSides,hBlocks⟩,hTrace.keeps,⟨hWords,hSideData,hBlockData⟩,?_⟩
    · apply oracleLightDensePowerContext_of_span _ ((hWords 5 (by decide)).trans hFields.1)
        ((hWords 6 (by decide)).trans hFields.2.1) ((hWords 11 (by decide)).trans hFields.2.2.1)
        ((hWords 12 (by decide)).trans hFields.2.2.2) hDC
      intro i hi
      exact hCtx i (by positivity) (by exact_mod_cast hi)
    · intro i hi
      apply hFrame i <;> dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena,Outside] <;> omega
  · intro metadata powered powerWork r r' hMeta hPower
    obtain ⟨_,_,hSemantic,hPrefix⟩ := hMeta
    have hPowerSpec := walshDenseSweepPowers_meets (d := d+1) hPowers hPow (by omega)
      (hCtxEnd.trans hRoom) hSpace hSmall
      ((hSemantic.context 5 (by decide)).trans hFields.1)
      ((hSemantic.context 6 (by decide)).trans hFields.2.1)
      ((hSemantic.context 11 (by decide)).trans hFields.2.2.1)
      ((hSemantic.context 12 (by decide)).trans hFields.2.2.2)
      (hDecEnd.trans hRoom) (hEncEnd.trans hRoom) hDC hDE hPowBound hEncBound
    have hPowered := oracleLightDenseSweepPowered_metadata hPowers hPow (by omega)
      (hCtxEnd.trans hRoom) hSpace hSmall hSemantic hFields
      (hDecEnd.trans hRoom) (hEncEnd.trans hRoom) ⟨hDC,hEC,hDS,hES,hDB,hEB⟩
      hDE hPowBound hEncBound hPower.exec
    obtain ⟨prog,hProg,result,time,hResult,_,_,_,hFrame⟩ := hPowerSpec
    rw [hPowers,Option.some.injEq] at hProg
    cases hProg
    obtain ⟨hSame,_⟩ := oracleNativeExec_unique hResult hPower.exec
    rw [hSame] at hFrame
    have hKeep (i : ℕ) (hi : i < g.start) : powered.mem i = μ i :=
      (hFrame i (by constructor <;> dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena,Outside] <;> omega)).trans
        (hPrefix i hi)
    exact ⟨hPowered,fun i hi => hKeep (g.bc+i) ((Nat.add_lt_add_left hi g.bc).trans_le hBC),
      fun i hi => hKeep (g.ac+i) ((Nat.add_lt_add_left hi g.ac).trans_le hAC)⟩
  · intro metadata r r' i mem result work live hMeta hSup hPower hLive hInv hLo hHi hExec
    obtain ⟨⟨hCtx,hSides,hBlocks⟩,hSup0,hSemantic,_⟩ := hMeta
    have hMetaLive : g.metadataReady live := by
      refine ⟨?_,?_,?_⟩ <;> intro j hj he
      · exact hLive (hSup (hCtx j hj he))
      · exact hLive (hSup (hSides j hj he))
      · exact hLive (hSup (hBlocks j hj he))
    have hP (j : ℕ) (hj : j < g.bits) : ((a.decoderPowers+j : ℕ) : ℤ) ∈ r' := by
      have h5 : ((a.context : ℤ)+5).toNat = a.context+5 := by omega
      have h6 : ((a.context : ℤ)+6).toNat = a.context+6 := by omega
      have hp := hPower.1 j
      change (_ < metadata.mem ((a.context : ℤ)+6).toNat → metadata.mem ((a.context : ℤ)+5).toNat+j ∈ r') at hp
      have h5Val : metadata.mem (a.context+5) = (a.decoderPowers : ℤ) :=
        (hSemantic.context 5 (by decide)).trans hFields.1
      have h6Val : metadata.mem (a.context+6) = (g.bits : ℤ) :=
        (hSemantic.context 6 (by decide)).trans hFields.2.1
      rw [h5,h6,h5Val,h6Val] at hp
      exact_mod_cast hp (by exact_mod_cast hj)
    have hE (j : ℕ) (hj : j < g.encBits) : ((a.encoderPowers+j : ℕ) : ℤ) ∈ r' := by
      have h11 : ((a.context : ℤ)+11).toNat = a.context+11 := by omega
      have h12 : ((a.context : ℤ)+12).toNat = a.context+12 := by omega
      have hp := hPower.2 j
      change (_ < metadata.mem ((a.context : ℤ)+12).toNat → metadata.mem ((a.context : ℤ)+11).toNat+j ∈ r') at hp
      have h11Val : metadata.mem (a.context+11) = (a.encoderPowers : ℤ) :=
        (hSemantic.context 11 (by decide)).trans hFields.2.2.1
      have h12Val : metadata.mem (a.context+12) = (g.encBits : ℤ) :=
        (hSemantic.context 12 (by decide)).trans hFields.2.2.2
      rw [h11,h12,h11Val,h12Val] at hp
      exact_mod_cast hp (by exact_mod_cast hj)
    have hPowersLive : g.powersReady live := by
      refine ⟨?_,?_⟩ <;> intro j hj he
      · have hAddr : (a.decoderPowers : ℤ)+j = ((a.decoderPowers+j.toNat : ℕ) : ℤ) := by omega
        rw [hAddr]
        exact hLive (hP _ (by omega))
      · have hAddr : (a.encoderPowers : ℤ)+j = ((a.encoderPowers+j.toNat : ℕ) : ℤ) := by omega
        rw [hAddr]
        exact hLive (hE _ (by omega))
    exact hRankRun hLo (hCountValue ▸ hHi) hInv hMetaLive hPowersLive
      (fun j hj he => hLive (hSup (hSup0 (hReadyBC j hj he))))
      (fun j hj he => hLive (hSup (hSup0 (hReadyAC j hj he)))) hExec

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepCanonicalRankSemantic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def oracleLightPhysicalTrialGeometry {x : OracleInst} (hp : 0 < x.p)
    {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (start bc ac : ℕ) : OracleLightDenseTrialGeometry :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let side := oracleUnitSide x.p
  let bandWidth := selectorPhysicalBandWidth good
  ⟨start,x.n,x.s,side,bc,ac,good.card*2^k,2^M*2^M,
    selectorPhysicalBandCount (x.n*side) bandWidth,x.p,walshDenseUnitDivBits (x.n^11),
    walshDenseUnitDivBits x.n,k,bandWidth⟩

/-- Word and space obligations for the canonical dense trial and its
physical per-rank decoder and encoder calls. -/
structure OracleLightPhysicalTrialLimits (lim : Limits) (g : OracleLightDenseTrialGeometry) : Prop where
  localRoom : g.arena.free+(Nat.log 2 (walshDenseUnitMagnitude g.n g.p+1)+2) ≤ lim.space
  flatRoom : g.arena.free+(Nat.log 2 (g.n^11+1)+2) ≤ lim.space
  localWord : 8*(walshDenseUnitMagnitude g.n g.p : ℤ) ≤ lim.word
  flatWord : ((16*(g.n^11+1)^2 : ℕ) : ℤ) ≤ lim.word
  count : g.count ≤ g.n^11
  room : g.arena.free ≤ lim.space
  words : ∀ z ∈ g.words, |z| ≤ lim.word
  powBound : ((2^g.bits : ℕ) : ℤ) ≤ lim.word
  encPowBound : ((2^g.encBits : ℕ) : ℤ) ≤ lim.word
  sFit : (g.s : ℤ) ≤ lim.word
  small : 12 ≤ lim.word

set_option maxHeartbeats 4500000 in
theorem oracleLightPhysicalTrial_limits {lim : Limits} {x : OracleInst} [NeZero x.p]
    {start bc ac k : ℕ} (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpN : x.p ≤ x.n^2)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : start+x.n^13 ≤ lim.space) (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word) :
    OracleLightPhysicalTrialLimits lim (oracleLightPhysicalTrialGeometry hp good start bc ac) := by
  let g := oracleLightPhysicalTrialGeometry hp good start bc ac
  let a := g.arena
  let n := x.n
  let side := oracleUnitSide x.p
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let slices := good.card*2^k
  let middleCap := 2^M*2^M
  let bandWidth := selectorPhysicalBandWidth good
  let blocks := walshNativeBlockCount n x.s
  let bands := selectorPhysicalBandCount (n*side) bandWidth
  let count := 2*(blocks*(bands*(middleCap*slices)))
  let decodeV := n^11
  let bits := walshDenseUnitDivBits decodeV
  let encBits := walshDenseUnitDivBits n
  let V := walshDenseUnitMagnitude n x.p
  have hWidth : 0 < bandWidth := by
    have hc := Finset.card_pos.mpr hGood
    dsimp [bandWidth,selectorPhysicalBandWidth]
    positivity
  have hN : 0 < n := by omega
  have hShape := walshUnitLocatorDim_le (index := 0) hp hN hsn hpN
  have hK : k ≤ 4*(Nat.log 2 n+1) := by
    by_cases hk : 0 < k
    · have h := (oracleUnitPackedLayout x 0 hp).physicalBand_outerBits_lt good hk
        (Finset.card_pos.mpr hGood) hFit
      dsimp [n]
      omega
    · omega
  have hCard : count = Fintype.card (WalshPhysicalSweepVector good blocks bands) :=
    walshDenseSweepNativeCount_eq good blocks bands
  have hSlots : count*2^k ≤ n^11 := by
    rw [hCard]
    exact walshUnitDenseSweepTableSlots_le hn hs hsn hp hpN good hWidth hFit
  have hCount : count ≤ decodeV :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ)^k)).trans hSlots
  have hBlockBound := (Nat.le_mul_of_pos_right blocks (lt_min hs hN)).trans
    (walshNativeBlockCount_mul_cap_le hN hs)
  obtain ⟨hLocal,hFlat,hLocalWord,hFlatWord⟩ :=
    walshDenseSweepArena_limits hn hpN hBlockBound hK hSlots hSpacePoly hWord
  have hArenaEq : a = walshDenseSweepArena g.start g.blocks g.bits g.encBits g.k (count*2^k) := by
    change walshDenseSweepArena start blocks bits encBits k (g.count*2^k) = _
    congr 1
    change (2*blocks*bands*middleCap*slices)*2^k = count*2^k
    dsimp [count]
    ring
  have hLocal' : a.free+(Nat.log 2 (V+1)+2) ≤ lim.space := by
    rw [hArenaEq]
    exact hLocal
  have hFlat' : a.free+(Nat.log 2 (decodeV+1)+2) ≤ lim.space := by
    rw [hArenaEq]
    exact hFlat
  have hFr : a.free ≤ lim.space := (Nat.le_add_right ..).trans hLocal'
  have hBlocks : 0 < blocks := by
    have hl := (walshNativeBlockCount_live (n := n) hs).2
    by_contra h
    have hz : walshNativeBlockCount n x.s = 0 := by dsimp [blocks] at h; omega
    rw [hz,zero_mul] at hl
    omega
  have hBands : 0 < bands := by
    have hl := (selectorPhysicalBandCount_pad (N := n*side) hWidth).1
    have hp' : 0 < n*side := Nat.mul_pos hN (oracleUnitSide_bounds hp).1
    by_contra h
    have hz : selectorPhysicalBandCount (n*side) bandWidth = 0 := by dsimp [bands] at h; omega
    change n*side ≤ selectorPhysicalBandCount (n*side) bandWidth*bandWidth at hl
    rw [hz,zero_mul] at hl
    omega
  have hMid : 0 < middleCap := by dsimp [middleCap]; positivity
  have hSlices : 0 < slices := by dsimp [slices]; exact Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
  have hAssoc : 2*blocks*bands*middleCap*slices = count := by dsimp [count]; ring
  have hBound (z : ℕ) (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hz).trans hSpace
  have hWide (z : ℕ) (hz : z ≤ n^28) : (z : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hz).trans hWord
  have hCountPoly : count ≤ n^28 := hCount.trans (Nat.pow_le_pow_right hN (by decide))
  have hPrefix (u v : ℕ) (hv : 0 < v) : u ≤ u*v := Nat.le_mul_of_pos_right u hv
  have hA : blocks*bands*middleCap*slices ≤ count := by
    rw [← hAssoc]
    calc
      _ = 1*blocks*bands*middleCap*slices := by simp
      _ ≤ _ := by gcongr; decide
  have hProd (u v w z : ℕ) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z) :
      u ≤ u*v*w*z :=
    (hPrefix u v hv).trans ((hPrefix _ w hw).trans (hPrefix _ z hz))
  have hBlocksWord : (blocks : ℤ) ≤ lim.word :=
    hWide _ ((hProd blocks bands middleCap slices hBands hMid hSlices).trans (hA.trans hCountPoly))
  have hBandsWord : (bands : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd bands blocks middleCap slices hBlocks hMid hSlices
    rw [Nat.mul_comm bands blocks] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hMiddleWord : (middleCap : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd middleCap bands blocks slices hBands hBlocks hSlices
    rw [show middleCap*bands*blocks = blocks*bands*middleCap by ring] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hSlicesWord : (slices : ℤ) ≤ lim.word := by
    apply hWide
    have hh := hProd slices bands blocks middleCap hBands hBlocks hMid
    rw [show slices*bands*blocks*middleCap = blocks*bands*middleCap*slices by ring] at hh
    exact hh.trans (hA.trans hCountPoly)
  have hBandWidth : bandWidth = slices*2^k := by
    dsimp [bandWidth,slices,selectorPhysicalBandWidth]
    rw [show (4 : ℕ)^k = 2^k*2^k from mul_pow (2 : ℕ) 2 k]
    ring
  have hSliceCount : slices ≤ count := by
    have hh := hProd slices bands blocks middleCap hBands hBlocks hMid
    rw [show slices*bands*blocks*middleCap = blocks*bands*middleCap*slices by ring] at hh
    exact hh.trans hA
  have hBandWidthWord : (bandWidth : ℤ) ≤ lim.word :=
    hWide _ ((hBandWidth ▸ Nat.mul_le_mul_right (2^k) hSliceCount).trans
      (hSlots.trans (Nat.pow_le_pow_right hN (by decide))))
  have hLengthWord : ((2^k : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^k ≤ slices*2^k := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^k) hSlices
    rw [← hBandWidth] at hh
    exact (Nat.cast_le.mpr hh).trans hBandWidthWord
  have hNPow : n ≤ n^28 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 28 by decide)
  have hPPow : x.p ≤ n^28 := hpN.trans (Nat.pow_le_pow_right hN (by decide))
  have hStart : start ≤ a.free := by dsimp [a,g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena]; omega
  have hScale : 256*n ≤ n^28 := calc
    _ ≤ n^8*n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 8)
    _ = n^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hN (by decide)
  have hLog := Nat.log_le_self 2 n
  have hBits := (walshDenseFlatDecoder_log hN).1
  have hBitsWord : (bits : ℤ) ≤ lim.word := hWide _ (by change walshDenseUnitDivBits (n^11) ≤ _; omega)
  have hEncBitsWord : (encBits : ℤ) ≤ lim.word := hWide _ (by dsimp [encBits,walshDenseUnitDivBits]; omega)
  have hKWord : (k : ℤ) ≤ lim.word := hWide _ (by omega)
  have hPowHead (z : ℕ) (hz : 0 < z) : 2^(walshDenseUnitDivBits z) ≤ 2*z := by
    rw [walshDenseUnitDivBits,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hz))
  have hDecPowWord : ((2^bits : ℕ) : ℤ) ≤ lim.word := by
    apply hWide
    exact (hPowHead decodeV (by dsimp [decodeV]; positivity)).trans (by
      calc
        2*decodeV ≤ n*decodeV := Nat.mul_le_mul_right _ hn
        _ = n^12 := by dsimp [decodeV]; ring
        _ ≤ _ := Nat.pow_le_pow_right hN (by decide))
  have hEncPowWord : ((2^encBits : ℕ) : ℤ) ≤ lim.word :=
    hWide _ ((hPowHead n hN).trans (by omega))
  have hSmall : (12 : ℤ) ≤ lim.word := by
    have h := hWide 12 (by omega)
    exact h
  have hSetupFit : ∀ z ∈ walshDenseSweepContextWords slices middleCap bands blocks a.free
      a.decoderPowers bits a.decoderDescriptor side n x.p a.encoderPowers encBits a.temp
      (2^k) k a.sideTable a.blockTable a.walshPowers bandWidth a.encoderDescriptor, |z| ≤ lim.word := by
    intro z hz
    simp only [walshDenseSweepContextWords,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    any_goals exact hSlicesWord
    any_goals exact hMiddleWord
    any_goals exact hBandsWord
    any_goals exact hBlocksWord
    any_goals exact hBitsWord
    any_goals exact hEncBitsWord
    any_goals exact hKWord
    any_goals exact hLengthWord
    any_goals exact hBandWidthWord
    any_goals exact hWide n hNPow
    any_goals exact hWide x.p hPPow
    any_goals exact hWide side ((oracleUnitSide_bounds hp).2.1.trans hPPow)
    all_goals exact hBound _ (by dsimp [a,g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena] at hFr ⊢; omega)
  have hBase : (a.table : ℤ) ≤ lim.word := hBound _ (by dsimp [a,g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena] at hFr ⊢; omega)
  have hCount' : g.count ≤ decodeV := by
    change 2*blocks*bands*middleCap*slices ≤ decodeV
    rwa [hAssoc]
  refine ⟨hLocal',hFlat',hLocalWord,hFlatWord,hCount',hFr,hSetupFit,
    hDecPowWord,hEncPowWord,hWide _ (hsn.trans hNPow),hSmall⟩

set_option maxHeartbeats 4500000 in
/-- The actual job at a canonical natural sweep rank preserves the
immutable metadata invariant and obeys the precise physical write footprint. -/
theorem oracleLightDenseSweepCanonicalRank_meets
    {lim : Limits} {P : Program}
    {d pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock start bc ac k : ℕ}
    {x : OracleInst} [NeZero x.p] (original source mem : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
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
    (hPowCode : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : start+x.n^13 ≤ lim.space) (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hBC : bc+x.n*x.n ≤ start) (hAC : ac+x.n*x.n ≤ start)
    (hBCData : ∀ i < x.n*x.n, source (bc+i) = original (x.bc+i) % (x.p : ℤ))
    (hACData : ∀ i < x.n*x.n, source (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) :
    let g := oracleLightPhysicalTrialGeometry hp good start bc ac
    let a := g.arena
    let V := walshDenseUnitMagnitude x.n x.p
    let tick := walshDenseBandRankedTime V x.p g.encBits g.width
      (walshDenseBandTime k (walshDenseBandIndicatorBudget g.encBits V))+
      (172*Nat.log 2 (x.n^11+1)+116*g.bits+1005)
    OracleLightDenseSweepInvariant g.layout g.words source mem →
    ∀ i : ℕ, i < g.count →
      Meets lim P pJob (d+1) [a.context,i,((a.table+i*g.width : ℕ) : ℤ)] mem tick
        (fun _ out => OracleLightDenseSweepInvariant g.layout g.words source out ∧
          OracleLightDenseRankFrame a k (a.table+i*g.width) g.width mem out) := by
  intro g a V tick hInv i hi
  let side := oracleUnitSide x.p
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let slices := good.card*2^k
  let middleCap := 2^M*2^M
  let bandWidth := selectorPhysicalBandWidth good
  let blocks := walshNativeBlockCount x.n x.s
  let bands := selectorPhysicalBandCount (x.n*side) bandWidth
  let count := 2*(blocks*(bands*(middleCap*slices)))
  have hCountEq : g.count = count := by
    change 2*blocks*bands*middleCap*slices = count
    dsimp [count]
    ring
  let decodeV := x.n^11
  let bits := walshDenseUnitDivBits decodeV
  let encBits := walshDenseUnitDivBits x.n
  have hWidth : 0 < bandWidth := by
    dsimp [bandWidth,selectorPhysicalBandWidth]
    positivity
  have hN : 0 < x.n := by omega
  have hShape := walshUnitLocatorDim_le (index := 0) hp hN hsn hpN
  have hK : k ≤ 4*(Nat.log 2 x.n+1) := by
    by_cases hk : 0 < k
    · have h := (oracleUnitPackedLayout x 0 hp).physicalBand_outerBits_lt good hk
        (Finset.card_pos.mpr hGood) hFit
      omega
    · omega
  have hCard : count = Fintype.card (WalshPhysicalSweepVector good blocks bands) :=
    walshDenseSweepNativeCount_eq good blocks bands
  have hSlots : count*2^k ≤ x.n^11 := by
    rw [hCard]
    exact walshUnitDenseSweepTableSlots_le hn hs hsn hp hpN good hWidth hFit
  have hCount : count ≤ decodeV :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ)^k)).trans hSlots
  have hBlockBound := (Nat.le_mul_of_pos_right blocks (lt_min hs hN)).trans
    (walshNativeBlockCount_mul_cap_le hN hs)
  have hAEq : a = walshDenseSweepArena start blocks bits encBits k (count*2^k) := by
    change walshDenseSweepArena start blocks bits encBits k (g.count*2^k) = _
    rw [hCountEq]
  obtain ⟨hLocal,hFlat,hLocalWord,hFlatWord⟩ :=
    walshDenseSweepArena_limits hn hpN hBlockBound hK hSlots hSpacePoly hWord
  obtain ⟨hCtxEnd,hSideEnd,hBlockEnd,hDecPowEnd,hEncPowEnd,hWalshEnd,hEncEnd,hDecEnd,hTmpEnd,hOutput⟩ :=
    walshDenseSweepArena_fit start blocks bits encBits k (count*2^k)
  obtain ⟨hPinCtx,hPinSide,hPinBlock,hPinDP,hPinEP⟩ :=
    walshDenseSweepArena_pinnedMetadata start blocks bits encBits k (count*2^k)
  have hPinBC := walshDenseSweepArena_pinnedInput (bits := bits) (encBits := encBits)
    (blocks := blocks) (k := k) (tableSlots := count*2^k) hBC
  have hPinAC := walshDenseSweepArena_pinnedInput (bits := bits) (encBits := encBits)
    (blocks := blocks) (k := k) (tableSlots := count*2^k) hAC
  have hTableApart := walshDenseSweepArena_tableApart start blocks bits encBits k (count*2^k)
  let A := walshDenseSweepArena start blocks bits encBits k (count*2^k)
  have hAShort : a = A := hAEq
  have hCtx : ∀ j < 21, mem (A.context+j) = g.words[j]! := by
    intro j hj
    rw [← hAShort]
    exact hInv.powered.metadata.context j hj
  have hWords : g.words = walshDenseSweepContextWords slices middleCap bands blocks A.free A.decoderPowers
      bits A.decoderDescriptor side x.n x.p A.encoderPowers encBits A.temp (2^k) k A.sideTable
      A.blockTable A.walshPowers bandWidth A.encoderDescriptor := by
    change walshDenseSweepContextWords slices middleCap bands blocks a.free a.decoderPowers
      bits a.decoderDescriptor side x.n x.p a.encoderPowers encBits a.temp (2^k) k a.sideTable
      a.blockTable a.walshPowers bandWidth a.encoderDescriptor = _
    rw [hAEq]
  have hSideData : mem A.sideTable = (bc : ℤ) ∧ mem (A.sideTable+1) = 1 ∧
      mem (A.sideTable+2) = (ac : ℤ) ∧ mem (A.sideTable+3) = -(side : ℤ) := by
    rw [← hAShort]
    exact hInv.powered.metadata.sides
  have hBlockData : ∀ b < blocks, mem (A.blockTable+2*b) = ((b*x.s : ℕ) : ℤ) ∧
      mem (A.blockTable+2*b+1) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ) := by
    rw [← hAShort]
    exact hInv.powered.metadata.blockRows
  have hDPP : Seg mem A.decoderPowers (powList 2 bits) := by
    rw [← hAShort]
    exact hInv.powered.powers
  have hEPP : Seg mem A.encoderPowers (powList 2 encBits) := by
    rw [← hAShort]
    exact hInv.powered.encPowers
  have hRank : i < count := hCountEq ▸ hi
  let coords := walshDenseSweepNativeCoordinates good blocks bands
  let v : WalshPhysicalSweepVector good blocks bands := coords.symm ⟨i,hRank⟩
  have hI : (coords v).val = i := by simp [v]
  have hRun := walshDenseSweepPhysicalRank_meets (decodeV := decodeV) (bc := bc) (ac := ac)
    hN hs hsn hp original mem good hGood hFit hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch
    he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPowCode hLoop hStage hBlock hDepth hSpace
    hLocal hFlat hLocalWord hFlatWord hCount hOutput.le hWalshEnd hTableApart hEncEnd hTmpEnd
    hDecEnd hDecPowEnd hEncPowEnd (hBC.trans (by dsimp [A,walshDenseSweepArena]; omega))
    (hAC.trans (by dsimp [A,walshDenseSweepArena]; omega)) hCtxEnd hSideEnd hBlockEnd
    (fun z _ hz => walshDenseSweepArena_keepsTable start blocks bits encBits k (count*2^k) z
      (by unfold Outside at hz; omega))
    hPinCtx hPinSide hPinBlock hPinDP hPinEP hPinBC hPinAC
    (fun j hj => (hCtx j hj).trans (by rw [hWords]))
    hSideData hBlockData hDPP hEPP
    (fun j hj => (hInv.leftCache j hj).trans (hBCData j hj))
    (fun j hj => (hInv.rightCache j hj).trans (hACData j hj))
    v mem (fun _ _ _ _ => rfl)
  change (walshDenseSweepNativeCoordinates good blocks bands v).val = i at hI
  dsimp only at hRun
  rw [hI] at hRun
  have hPlaced : OracleLightDenseMetadataPlaced g.layout a g.bits g.encBits :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hRun' : Meets lim P pJob (d+1) [a.context,i,((a.table+i*g.width : ℕ) : ℤ)] mem tick
      (fun _ out => OracleLightDenseRankFrame a k (a.table+i*g.width) g.width mem out) := by
    rw [hAEq]
    refine hRun.mono le_rfl ?_
    intro _ out hPost z hz ho hw he ht hd
    exact hPost.2 z hz ho ⟨hw,he,ht,hd⟩
  exact hRun'.mono le_rfl (fun _ _ hFrame => ⟨hInv.nativeRankFrame hi hBC hAC hPlaced hFrame,hFrame⟩)

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepJobInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def denseSweepJobCtx (i : ℕ) : Expr := M (v 0 +' k i)

def oracleLightDenseSweepJobDecodeArgs : List Expr :=
  [v 1,denseSweepJobCtx 0,denseSweepJobCtx 1,denseSweepJobCtx 2,
    denseSweepJobCtx 3,denseSweepJobCtx 4,denseSweepJobCtx 5,denseSweepJobCtx 6,
    denseSweepJobCtx 7]

def oracleLightDenseSweepJobLaunchArgs : List Expr :=
  [M (v 4 +' k 2),denseSweepJobCtx 8,denseSweepJobCtx 9,M (v 5),denseSweepJobCtx 10,
    M (v 5 +' k 1),denseSweepJobCtx 4,denseSweepJobCtx 11,denseSweepJobCtx 12,
    denseSweepJobCtx 13,v 2,denseSweepJobCtx 14,denseSweepJobCtx 15,denseSweepJobCtx 18,
    M (v 4 +' k 3),M (v 6),M (v 6 +' k 1),M (v 4 +' k 4),denseSweepJobCtx 19,
    k 0,denseSweepJobCtx 20]

theorem oracleLightDenseSweepJobDecodeArgs_val (a : State) :
    let ctx := fun i : ℤ => a.mem (a.loc 0+i).toNat
    oracleLightDenseSweepJobDecodeArgs.map (·.val a) =
      [a.loc 1,ctx 0,ctx 1,ctx 2,ctx 3,ctx 4,ctx 5,ctx 6,ctx 7] := by
  simp [oracleLightDenseSweepJobDecodeArgs,denseSweepJobCtx,Expr.val,Op.eval]

theorem oracleLightDenseSweepJobLaunchArgs_val (a : State) :
    let ctx := fun i : ℤ => a.mem (a.loc 0+i).toNat
    let decoded := fun i : ℤ => a.mem (a.loc 4+i).toNat
    oracleLightDenseSweepJobLaunchArgs.map (·.val a) =
      [decoded 2,ctx 8,ctx 9,a.mem (a.loc 5).toNat,ctx 10,a.mem (a.loc 5+1).toNat,
       ctx 4,ctx 11,ctx 12,ctx 13,a.loc 2,ctx 14,ctx 15,ctx 18,decoded 3,
       a.mem (a.loc 6).toNat,a.mem (a.loc 6+1).toNat,decoded 4,ctx 19,0,ctx 20] := by
  simp [oracleLightDenseSweepJobLaunchArgs,denseSweepJobCtx,Expr.val,Op.eval]

private theorem denseSweepJobCtx_read {a : State} {ready : Set ℤ}
    (h : oracleLightDenseSpan ready (a.loc 0) 21) {i : ℕ} (hi : i < 21) :
    OracleNativeExpressionReads a ready (denseSweepJobCtx i) :=
  ⟨⟨trivial,trivial⟩,h i (by positivity) (by exact_mod_cast hi)⟩

/-- Conditions on the emitted decoder record and live side and block tables.
The bounds on the decoded indices ensure that the subsequent pointer
arithmetic lands within those tables. -/
structure OracleLightDenseSweepJobRouting (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop where
  side_nonneg : 0 ≤ mem (mem (context+7).toNat).toNat
  side_lt : mem (mem (context+7).toNat).toNat < 2
  block_nonneg : 0 ≤ mem (mem (context+7).toNat+1).toNat
  block_lt : mem (mem (context+7).toNat+1).toNat < mem (context+3).toNat
  sides : oracleLightDenseSpan ready (mem (context+16).toNat) 4
  blocks : oracleLightDenseSpan ready (mem (context+17).toNat) (2*mem (context+3).toNat)

structure OracleLightDenseSweepJobTables (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop extends OracleLightDenseSweepJobRouting context mem ready where
  decoded : oracleLightDenseSpan ready (mem (context+7).toNat) 5

/-- Use the decoder's coordinate and memory-frame postconditions to
justify routing into the live side and block tables. -/
theorem oracleLightDenseSweepJobRouting_of_decode
    {context dst fr blocks sideTable blockTable side block : ℕ}
    {μ mem : ℕ → ℤ} {ready : Set ℤ}
    (hSide : side < 2) (hBlock : block < blocks)
    (hEnd : context+21 ≤ fr) (hSep : Apart context 21 dst 5)
    (hKeep : ∀ z < fr, Outside dst 5 z → mem z = μ z)
    (hSideValue : mem dst = (side : ℤ)) (hBlockValue : mem (dst+1) = (block : ℤ))
    (hCtxBlocks : μ (context+3) = (blocks : ℤ))
    (hCtxDst : μ (context+7) = (dst : ℤ))
    (hCtxSide : μ (context+16) = (sideTable : ℤ))
    (hCtxBlock : μ (context+17) = (blockTable : ℤ))
    (hSides : oracleLightDenseSpan ready sideTable 4)
    (hBlockTable : oracleLightDenseSpan ready blockTable (2*(blocks : ℤ))) :
    mem ((context : ℤ)+7).toNat = μ ((context : ℤ)+7).toNat ∧
      OracleLightDenseSweepJobRouting context mem ready := by
  have hCtx (i : ℕ) (hi : i < 21) : mem (context+i) = μ (context+i) := by
    apply hKeep _ (by omega)
    unfold Apart at hSep
    unfold Outside
    omega
  have h3 : ((context : ℤ)+3).toNat = context+3 := by omega
  have h7 : ((context : ℤ)+7).toNat = context+7 := by omega
  have h16 : ((context : ℤ)+16).toNat = context+16 := by omega
  have h17 : ((context : ℤ)+17).toNat = context+17 := by omega
  have hDst : mem (context+7) = (dst : ℤ) := (hCtx 7 (by decide)).trans hCtxDst
  have hSidePt : mem (context+16) = (sideTable : ℤ) := (hCtx 16 (by decide)).trans hCtxSide
  have hBlockPt : mem (context+17) = (blockTable : ℤ) := (hCtx 17 (by decide)).trans hCtxBlock
  have hBlockCount : mem (context+3) = (blocks : ℤ) := (hCtx 3 (by decide)).trans hCtxBlocks
  have hDst1 : ((dst : ℤ)+1).toNat = dst+1 := by omega
  refine ⟨by rw [h7]; exact hCtx 7 (by decide), ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [h7,hDst,Int.toNat_natCast,hSideValue]
    positivity
  · rw [h7,hDst,Int.toNat_natCast,hSideValue]
    exact_mod_cast hSide
  · rw [h7,hDst,hDst1,hBlockValue]
    positivity
  · rw [h7,hDst,hDst1,hBlockValue,h3,hBlockCount]
    exact_mod_cast hBlock
  · rwa [h16,hSidePt]
  · rwa [h17,hBlockPt,h3,hBlockCount]

def OracleLightDenseSweepDecodePost (rank slices middleCap bands blocks fr dst : ℕ)
    (μ mem : ℕ → ℤ) : Prop :=
  mem dst = ((rank/slices/middleCap/bands/blocks : ℕ) : ℤ) ∧
  mem (dst+1) = ((rank/slices/middleCap/bands%blocks : ℕ) : ℤ) ∧
  mem (dst+2) = ((rank/slices/middleCap%bands : ℕ) : ℤ) ∧
  mem (dst+3) = ((rank/slices%middleCap : ℕ) : ℤ) ∧
  mem (dst+4) = ((rank%slices : ℕ) : ℤ) ∧
  ∀ z < fr, Outside dst 5 z → mem z = μ z

private theorem denseSweepDecode_post
    {lim : Limits} {P : Program} {d work entry pDiv : ℕ}
    {rank slices middleCap bands blocks fr powers bits dst budget : ℕ}
    {μ : ℕ → ℤ} {out : State}
    (hEntry : P[entry]? = some (walshDenseSweepDecodeBody pDiv))
    (h : Exec lim P d (walshDenseSweepDecodeBody pDiv)
      ⟨frame [rank,slices,middleCap,bands,blocks,fr,powers,bits,dst],μ⟩ out work)
    (hSpec : Meets lim P entry d [rank,slices,middleCap,bands,blocks,fr,powers,bits,dst] μ budget
      (fun _ => OracleLightDenseSweepDecodePost rank slices middleCap bands blocks fr dst μ)) :
    OracleLightDenseSweepDecodePost rank slices middleCap bands blocks fr dst μ out.mem := by
  obtain ⟨_,hBody,ref,tRef,hRef,_,hPost⟩ := hSpec
  rw [hEntry,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

/-- Identify the result of the actual decoder call with its already
verified arithmetic specification, then derive the table routing bounds. -/
theorem oracleLightDenseSweepJobRouting_of_meets
    {lim : Limits} {P : Program} {d work entry pDiv : ℕ}
    {context rank slices middleCap bands blocks fr powers bits dst sideTable blockTable budget : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready live : Set ℤ}
    (hEntry : P[entry]? = some (walshDenseSweepDecodeBody pDiv))
    (h : OracleNativeInitializedExec lim P d (walshDenseSweepDecodeBody pDiv)
      ⟨frame [rank,slices,middleCap,bands,blocks,fr,powers,bits,dst],μ⟩ out work ready live)
    (hSpec : Meets lim P entry d [rank,slices,middleCap,bands,blocks,fr,powers,bits,dst] μ budget
      (fun _ => OracleLightDenseSweepDecodePost rank slices middleCap bands blocks fr dst μ))
    (hRank : rank < 2*blocks*bands*middleCap*slices) (hBlocks : 0 < blocks)
    (hEnd : context+21 ≤ fr) (hSep : Apart context 21 dst 5)
    (hCtxBlocks : μ (context+3) = (blocks : ℤ))
    (hCtxDst : μ (context+7) = (dst : ℤ))
    (hCtxSide : μ (context+16) = (sideTable : ℤ))
    (hCtxBlock : μ (context+17) = (blockTable : ℤ))
    (hSides : oracleLightDenseSpan ready sideTable 4)
    (hBlockTable : oracleLightDenseSpan ready blockTable (2*(blocks : ℤ))) :
    out.mem ((context : ℤ)+7).toNat = μ ((context : ℤ)+7).toNat ∧
      OracleLightDenseSweepJobRouting context out.mem live := by
  obtain ⟨hSideValue,hBlockValue,_,_,_,hKeep⟩ := denseSweepDecode_post hEntry h.exec hSpec
  have hRadices : 0 < slices*middleCap*bands*blocks := by
    by_contra hn
    have hProd : slices*middleCap*bands*blocks = 0 := by omega
    have hZero : 2*blocks*bands*middleCap*slices = 0 := by
      have he : 2*blocks*bands*middleCap*slices = 2*(slices*middleCap*bands*blocks) := by ring
      simp [he,hProd]
    omega
  have hSideLt : rank/slices/middleCap/bands/blocks < 2 := by
    simp only [Nat.div_div_eq_div_mul]
    apply (Nat.div_lt_iff_lt_mul hRadices).2
    convert hRank using 1
    ring
  exact oracleLightDenseSweepJobRouting_of_decode hSideLt (Nat.mod_lt _ hBlocks)
    hEnd hSep hKeep hSideValue hBlockValue hCtxBlocks hCtxDst hCtxSide hCtxBlock
    (fun i hi hj => h.keeps (hSides i hi hj))
    (fun i hi hj => h.keeps (hBlockTable i hi hj))

/-- The concrete job forwards the same decoded coordinates and cache
records as the existing semantic launch specification. -/
theorem oracleLightDenseSweepJobLaunchArgs_of_decode
    {mid : State} {μ : ℕ → ℤ}
    {context rank slices middleCap bands blocks fr powers bits dst digitSide n p encPowers
      encBits tmp arena width k sideTable blockTable walshPowers bandWidth encDst : ℕ}
    (hDecode : OracleLightDenseSweepDecodePost rank slices middleCap bands blocks fr dst μ mid.mem)
    (hContext : ∀ i < 21, μ (context+i) =
      (walshDenseSweepContextWords slices middleCap bands blocks fr powers bits dst
        digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst)[i]!)
    (hContextEnd : context+21 ≤ fr) (hContextSep : Apart context 21 dst 5)
    (hSideEnd : sideTable+2*(rank/slices/middleCap/bands/blocks)+2 ≤ fr)
    (hBlockEnd : blockTable+2*(rank/slices/middleCap/bands%blocks)+2 ≤ fr)
    (hSideSep : Apart (sideTable+2*(rank/slices/middleCap/bands/blocks)) 2 dst 5)
    (hBlockSep : Apart (blockTable+2*(rank/slices/middleCap/bands%blocks)) 2 dst 5)
    (h0 : mid.loc 0 = context) (h2 : mid.loc 2 = arena)
    (h4 : mid.loc 4 = mid.mem ((context : ℤ)+7).toNat)
    (h5 : mid.loc 5 = mid.mem ((context : ℤ)+16).toNat + 2*mid.mem (mid.loc 4).toNat)
    (h6 : mid.loc 6 = mid.mem ((context : ℤ)+17).toNat + 2*mid.mem (mid.loc 4+1).toNat) :
    oracleLightDenseSweepJobLaunchArgs.map (·.val mid) =
      ([(rank/slices/middleCap%bands : ℕ),digitSide,n,
        μ (sideTable+2*(rank/slices/middleCap/bands/blocks)),p,
        μ (sideTable+2*(rank/slices/middleCap/bands/blocks)+1),fr,encPowers,encBits,tmp,
        arena,width,k,walshPowers,(rank/slices%middleCap : ℕ),
        μ (blockTable+2*(rank/slices/middleCap/bands%blocks)),
        μ (blockTable+2*(rank/slices/middleCap/bands%blocks)+1),(rank%slices : ℕ),
        bandWidth,0,encDst] : List ℤ) := by
  obtain ⟨hSide,hBlock,hBand,hMiddle,hSlice,hKeep⟩ := hDecode
  let sideAt := sideTable+2*(rank/slices/middleCap/bands/blocks)
  let blockAt := blockTable+2*(rank/slices/middleCap/bands%blocks)
  have hFrame {base len : ℕ} (hEnd : base+len ≤ fr) (hSep : Apart base len dst 5)
      (i : ℕ) (hi : i < len) : mid.mem (base+i) = μ (base+i) := by
    apply hKeep _ (by omega)
    unfold Apart at hSep
    unfold Outside
    omega
  have hCtx (i : ℕ) (hi : i < 21) : mid.mem (context+i) =
      (walshDenseSweepContextWords slices middleCap bands blocks fr powers bits dst
        digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst)[i]! :=
    (hFrame hContextEnd hContextSep i hi).trans (hContext i hi)
  have hAddr (base : ℕ) (i : ℤ) (hi : 0 ≤ i) :
      ((base : ℤ)+i).toNat = base+i.toNat := by omega
  have hd : mid.loc 4 = (dst : ℤ) := by
    rw [h4,hAddr _ 7 (by decide)]
    exact hCtx 7 (by decide)
  have hs : mid.loc 5 = (sideAt : ℤ) := by
    rw [h5,hAddr _ 16 (by decide),hd,Int.toNat_natCast,hSide]
    have hc : mid.mem (context+16) = (sideTable : ℤ) := hCtx 16 (by decide)
    simp [hc,sideAt,-Int.natCast_ediv]
  have hb : mid.loc 6 = (blockAt : ℤ) := by
    rw [h6,hAddr _ 17 (by decide),hd,hAddr _ 1 (by decide)]
    have hc : mid.mem (context+17) = (blockTable : ℤ) := hCtx 17 (by decide)
    simp [hc,hBlock,blockAt,-Int.natCast_ediv,-Int.natCast_emod]
  have hFrameS0 := hFrame hSideEnd hSideSep 0 (by decide)
  have hFrameS1 := hFrame hSideEnd hSideSep 1 (by decide)
  have hFrameB0 := hFrame hBlockEnd hBlockSep 0 (by decide)
  have hFrameB1 := hFrame hBlockEnd hBlockSep 1 (by decide)
  rw [oracleLightDenseSweepJobLaunchArgs_val]
  dsimp only
  change _ = [↑(rank/slices/middleCap%bands),↑digitSide,↑n,μ sideAt,↑p,μ (sideAt+1),
    ↑fr,↑encPowers,↑encBits,↑tmp,↑arena,↑width,↑k,↑walshPowers,
    ↑(rank/slices%middleCap),μ blockAt,μ (blockAt+1),↑(rank%slices),↑bandWidth,0,↑encDst]
  simp (disch := decide) [h0,h2,hd,hs,hb,hAddr,hBand,hMiddle,hSlice,hCtx,
    walshDenseSweepContextWords,-Int.natCast_emod,-Int.natCast_ediv]
  repeat' constructor
  all_goals first | rfl | assumption

set_option maxHeartbeats 1000000 in
/-- Follow the fixed decode/read/launch sequence of a ranked job. The
decoded indices justify each side and block table read in the launch ABI. -/
theorem oracleLightDenseSweepJob_initialized
    {lim : Limits} {P : Program} {d t pDecode pLaunch pDiv pMod pQuot : ℕ}
    {context rank slices middleCap bands blocks fr powers bits dst sideTable blockTable V
      digitSide n p encPowers encBits tmp arena width k walshPowers bandWidth encDst : ℕ}
    {launch : Stmt} {a b : State} {ready : Set ℤ} {Q : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hd : P[pDecode]? = some (walshDenseSweepDecodeBody pDiv))
    (hv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hl : P[pLaunch]? = some launch)
    (h : Exec lim P d (walshDenseSweepJobBody pDecode pLaunch) a b t)
    (hContext : oracleLightDenseSpan ready (a.loc 0) 21)
    (hPowers : oracleLightDenseSpan ready (a.mem (a.loc 0+5).toNat) (a.mem (a.loc 0+6).toNat))
    (hBase : a.loc 0 = (context : ℤ)) (hJobRank : a.loc 1 = (rank : ℤ))
    (hArena : a.loc 2 = (arena : ℤ))
    (hContextValues : ∀ i < 21, a.mem (context+i) =
      (walshDenseSweepContextWords slices middleCap bands blocks fr powers bits dst
        digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth encDst)[i]!)
    (hRank : rank < 2*blocks*bands*middleCap*slices) (hBlocks : 0 < blocks)
    (hEnd : context+21 ≤ fr) (hSep : Apart context 21 dst 5)
    (hSideEnd : sideTable+2*(rank/slices/middleCap/bands/blocks)+2 ≤ fr)
    (hBlockEnd : blockTable+2*(rank/slices/middleCap/bands%blocks)+2 ≤ fr)
    (hSideSep : Apart (sideTable+2*(rank/slices/middleCap/bands/blocks)) 2 dst 5)
    (hBlockSep : Apart (blockTable+2*(rank/slices/middleCap/bands%blocks)) 2 dst 5)
    (hSides : oracleLightDenseSpan ready sideTable 4)
    (hBlockTable : oracleLightDenseSpan ready blockTable (2*(blocks : ℤ)))
    (hDepth : d+2 < lim.depth)
    (hPre : ∀ r ∈ [slices,middleCap,bands,blocks], Emod.Pre lim r V fr)
    (hMax : ∀ r ∈ [slices,middleCap,bands,blocks], (r : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hV : rank ≤ V) (hBits : rank < 2^bits)
    (hPowValues : Seg a.mem powers (powList 2 bits)) (hPowEnd : powers+bits ≤ fr)
    (hDstEnd : dst+5 ≤ fr) (hPowSep : Apart powers bits dst 5)
    (hLaunch : ∀ {mem : ℕ → ℤ} {after : State} {work : ℕ} {live : Set ℤ},
      ready ⊆ live →
      OracleLightDenseSweepDecodePost rank slices middleCap bands blocks fr dst a.mem mem →
      let args : List ℤ := [(rank/slices/middleCap%bands : ℕ),digitSide,n,
        a.mem (sideTable+2*(rank/slices/middleCap/bands/blocks)),p,
        a.mem (sideTable+2*(rank/slices/middleCap/bands/blocks)+1),fr,encPowers,encBits,tmp,
        arena,width,k,walshPowers,(rank/slices%middleCap : ℕ),
        a.mem (blockTable+2*(rank/slices/middleCap/bands%blocks)),
        a.mem (blockTable+2*(rank/slices/middleCap/bands%blocks)+1),(rank%slices : ℕ),
        bandWidth,0,encDst]
      Exec lim P (d+1) launch ⟨frame args,mem⟩ after work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) launch
        ⟨frame args,mem⟩ after work live next ∧ Q (after.loc 0) after.mem next) :
    ∃ next, OracleNativeInitializedExec lim P d (walshDenseSweepJobBody pDecode pLaunch)
      a b t ready next ∧ Q (b.loc 0) b.mem next := by
  have hReadAddr (i : ℤ) (hi : 0 ≤ i) :
      ((context : ℤ)+i).toNat = context+i.toNat := by omega
  have hDecodeArgs : oracleLightDenseSweepJobDecodeArgs.map (·.val a) =
      ([rank,slices,middleCap,bands,blocks,fr,powers,bits,dst] : List ℤ) := by
    rw [oracleLightDenseSweepJobDecodeArgs_val]
    dsimp only
    have hSlice : a.mem context = (slices : ℤ) := by
      simpa [walshDenseSweepContextWords] using hContextValues 0 (by decide)
    simp (disch := decide) [hBase,hJobRank,hReadAddr,hContextValues,hSlice,
      walshDenseSweepContextWords]
    all_goals simp
  change Exec lim P d
    (.call pDecode oracleLightDenseSweepJobDecodeArgs 3 ;;
     .set 4 (denseSweepJobCtx 7) ;;
     .set 5 (denseSweepJobCtx 16 +' Light.k 2 *' M (v 4)) ;;
     .set 6 (denseSweepJobCtx 17 +' Light.k 2 *' M (v 4 +' Light.k 1)) ;;
     .call pLaunch oracleLightDenseSweepJobLaunchArgs 0) a b t at h
  cases h with | seq hD rest =>
  cases hD with | @call _ _ decoded _ _ _ _ _ hSafe hBody hCallDepth hRun =>
  rw [hd,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨live,hDecode,hDecoded⟩ := walshDenseSweepDecode_initialized hv hm hq hRun (r := ready)
    (by exact hPowers)
  have hNative := hDecode
  rw [hDecodeArgs] at hNative
  have hSpec := walshDenseSweepDecode_meets hd hv hm hq hDepth hPre hMax hV hBits
    hPowValues hPowEnd hDstEnd hPowSep
  have hDecodedValues := denseSweepDecode_post hd hNative.exec hSpec
  obtain ⟨hPtr,hRouting⟩ := oracleLightDenseSweepJobRouting_of_meets hd hNative hSpec
    hRank hBlocks hEnd hSep (hContextValues 3 (by decide)) (hContextValues 7 (by decide))
    (hContextValues 16 (by decide)) (hContextValues 17 (by decide)) hSides hBlockTable
  rw [← hBase] at hPtr hRouting
  have hTable : OracleLightDenseSweepJobTables (a.loc 0) decoded.mem live :=
    ⟨hRouting,by rw [hPtr]; exact hDecoded⟩
  have hContext' := fun i hi hj => hDecode.keeps (hContext i hi hj)
  have hReadD : ∀ e ∈ oracleLightDenseSweepJobDecodeArgs, OracleNativeExpressionReads a ready e := by
    intro e he
    simp only [oracleLightDenseSweepJobDecodeArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · trivial
    all_goals apply denseSweepJobCtx_read hContext; decide
  cases rest with | seq h4 rest =>
  cases h4 with | set hs4 =>
  cases rest with | seq h5 rest =>
  cases h5 with | set hs5 =>
  cases rest with | seq h6 hL =>
  cases h6 with | set hs6 =>
  cases hL with | call hsL hBody hDepth' hRun =>
  rw [hl,Option.some.injEq] at hBody
  cases hBody
  let a3 : State := ⟨Function.update a.loc 3 (decoded.loc 0),decoded.mem⟩
  let a4 : State := {a3 with loc := Function.update a3.loc 4 ((denseSweepJobCtx 7).val a3)}
  let a5 : State :=
    ⟨Function.update a4.loc 5 ((denseSweepJobCtx 16 +' Light.k 2 *' M (v 4)).val a4),a4.mem⟩
  let a6 : State :=
    ⟨Function.update a5.loc 6 ((denseSweepJobCtx 17 +' Light.k 2 *' M (v 4 +' Light.k 1)).val a5),a5.mem⟩
  have hLaunchArgs := oracleLightDenseSweepJobLaunchArgs_of_decode (mid := a6)
    hDecodedValues hContextValues hEnd hSep hSideEnd hBlockEnd hSideSep hBlockSep
    (show a6.loc 0 = context from hBase) (show a6.loc 2 = arena from hArena)
    (by exact congrArg (fun ptr => a6.mem (ptr+7).toNat) hBase)
    (by exact congrArg (fun ptr => a6.mem (ptr+16).toNat + 2*a6.mem (a6.loc 4).toNat) hBase)
    (by exact congrArg (fun ptr => a6.mem (ptr+17).toNat + 2*a6.mem (a6.loc 4+1).toNat) hBase)
  change Exec lim P (d+1) launch
    ⟨frame (oracleLightDenseSweepJobLaunchArgs.map (·.val a6)),a6.mem⟩ _ _ at hRun
  rw [hLaunchArgs] at hRun
  obtain ⟨next,hTracked,hPost⟩ := hLaunch hDecode.keeps hDecodedValues hRun
  rw [← hLaunchArgs] at hTracked
  refine ⟨next,.seq (.call hSafe hReadD hd hCallDepth hDecode)
    (.seq (.set hs4 ?_) (.seq (.set hs5 ?_) (.seq (.set hs6 ?_)
      (.call hsL ?_ hl hDepth' hTracked)))),hPost⟩
  · exact denseSweepJobCtx_read hContext' (by decide)
  · refine ⟨denseSweepJobCtx_read hContext' (by decide), trivial,
      ⟨trivial,?_⟩⟩
    simpa [denseSweepJobCtx,Expr.val,Op.eval] using hTable.decoded 0 (by decide) (by decide)
  · refine ⟨denseSweepJobCtx_read hContext' (by decide), trivial,
      ⟨⟨trivial,trivial⟩,?_⟩⟩
    simpa [denseSweepJobCtx,Expr.val,Op.eval] using hTable.decoded 1 (by decide) (by decide)
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | (apply denseSweepJobCtx_read hContext'; decide) | trivial | skip
    all_goals simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne]
    all_goals first
      | exact hTable.decoded _ (by decide) (by decide)
      | exact hTable.sides _ (by have := hTable.side_nonneg; omega) (by have := hTable.side_lt; omega)
      | exact hTable.blocks _ (by have := hTable.block_nonneg; omega)
          (by have := hTable.block_lt; have := hTable.block_nonneg; omega)
      | simpa only [← add_assoc] using
          hTable.sides (2*decoded.mem (decoded.mem (a.loc 0+7).toNat).toNat+1)
            (by have := hTable.side_nonneg; omega) (by have := hTable.side_lt; omega)
      | simpa only [← add_assoc] using
          hTable.blocks (2*decoded.mem (decoded.mem (a.loc 0+7).toNat+1).toNat+1)
            (by have := hTable.block_nonneg; omega) (by have := hTable.block_lt; omega)

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPhysicalJobInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 2700000 in
/-- The actual physical rank job initializes its entire row. The exact
context and cached residues are supplied by the sweep invariant. -/
theorem oracleLightDenseSweepPhysicalJob_initialized
    {lim : Limits} {P : Program}
    {d t pJob pDecode pLaunch pDecodeDiv pDecodeMod pDecodeQuot pRanked pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock start k bc ac rank : ℕ}
    {x : OracleInst} [NeZero x.p] (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    {original source mem : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (hRanked : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+7 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : start+x.n^13 ≤ lim.space) (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hBC : bc+x.n*x.n ≤ start) (hAC : ac+x.n*x.n ≤ start)
    (hBCValues : ∀ i < x.n*x.n, source (bc+i) = original (x.bc+i) % (x.p : ℤ))
    (hACValues : ∀ i < x.n*x.n, source (ac+i) = (-original (x.ac+i)) % (x.p : ℤ)) :
    let decodeV := x.n^11
    let g := oracleLightPhysicalTrialGeometry hp good start bc ac
    let a := g.arena
    let row := a.table+rank*g.width
    let σ : State := ⟨frame [a.context,rank,row],mem⟩
    a.free+(Nat.log 2 (walshDenseUnitMagnitude x.n x.p+1)+2) ≤ lim.space →
    a.free+(Nat.log 2 (decodeV+1)+2) ≤ lim.space →
    (8*(walshDenseUnitMagnitude x.n x.p : ℤ)) ≤ lim.word →
    ((16*(decodeV+1)^2 : ℕ) : ℤ) ≤ lim.word → g.count ≤ decodeV →
    rank < g.count →
    OracleLightDenseSweepInvariant g.layout g.words source mem →
    g.metadataReady ready → g.powersReady ready →
    oracleLightDenseSpan ready bc ((x.n*x.n : ℕ) : ℤ) →
    oracleLightDenseSpan ready ac ((x.n*x.n : ℕ) : ℤ) →
    Exec lim P (d+1) (walshDenseSweepJobBody pDecode pLaunch) σ out t →
    ∃ next, OracleNativeInitializedExec lim P (d+1) (walshDenseSweepJobBody pDecode pLaunch)
      σ out t ready next ∧ oracleLightDenseSpan next row g.width ∧
      OracleLightDenseSweepInvariant g.layout g.words source out.mem := by
  intro decodeV g a row σ hFreeEnc hFreeDec hWordEnc hWordDec hCount hRank hInv hMeta hPowers hReadyBC hReadyAC hRun
  have hSemantic := oracleLightDenseSweepCanonicalRank_meets original source mem hn hs hsn hp hpN
    good hGood hFit hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch hRanked hPrepare hDense
    hInd hDiv hMod hQuot hTransform hPow hLoop hStage hBlock hDepth hSpace hSpacePoly hWord
    hBC hAC hBCValues hACValues hInv rank hRank
  have hOutInvariant : OracleLightDenseSweepInvariant g.layout g.words source out.mem := by
    obtain ⟨_,hCode,reference,work,hRef,_,hPost⟩ := hSemantic
    rw [hJob,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef hRun
    exact hPost.1
  suffices hJobTrack : ∃ next, OracleNativeInitializedExec lim P (d+1)
      (walshDenseSweepJobBody pDecode pLaunch) σ out t ready next ∧
      oracleLightDenseSpan next row g.width by
    obtain ⟨next,hTrack,hRow⟩ := hJobTrack
    exact ⟨next,hTrack,hRow,hOutInvariant⟩
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  have hCountAssoc : g.count = 2*(g.blocks*(g.bands*(g.middleCap*g.slices))) := by
    unfold OracleLightDenseTrialGeometry.count
    ring
  let coords := walshDenseSweepNativeCoordinates good g.blocks g.bands
  have hRank' : rank < 2*(g.blocks*(g.bands*(2^M*2^M*(good.card*2^k)))) := by
    rw [hCountAssoc] at hRank
    exact hRank
  obtain ⟨⟨right,block,band,Q,normal,middle⟩,hCoord⟩ := coords.surjective ⟨rank,hRank'⟩
  have hCoordVal := congrArg Fin.val hCoord
  have hRadices : ∀ r ∈ [g.slices,g.middleCap,g.bands,g.blocks], 0 < r ∧ r ≤ g.count := by
    have hSlices : 0 < g.slices := by
      have hPos := (selectorPhysicalGoodRank good Q).isLt.pos
      change 0 < good.card*2^k
      exact Nat.mul_pos hPos (pow_pos (by decide) _)
    have hMid : 0 < g.middleCap := by change 0 < 2^M*2^M; positivity
    have hBands := band.isLt.pos
    have hBlocks := block.isLt.pos
    have hProd1 := Nat.mul_pos hMid hSlices
    have hProd2 := Nat.mul_pos hBands hProd1
    have hProd3 := Nat.mul_pos hBlocks hProd2
    have hBound := Nat.le_mul_of_pos_left (g.blocks*(g.bands*(g.middleCap*g.slices))) (by decide : 0 < 2)
    have hMidSlices := (Nat.le_mul_of_pos_left (g.middleCap*g.slices) hBands).trans
      ((Nat.le_mul_of_pos_left (g.bands*(g.middleCap*g.slices)) hBlocks).trans hBound)
    rw [hCountAssoc]
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨hSlices,(Nat.le_mul_of_pos_left _ hMid).trans hMidSlices⟩
    · exact ⟨hMid,(Nat.le_mul_of_pos_right _ hSlices).trans hMidSlices⟩
    · exact ⟨hBands,(Nat.le_mul_of_pos_right _ hProd1).trans
        ((Nat.le_mul_of_pos_left _ hBlocks).trans hBound)⟩
    · exact ⟨hBlocks,(Nat.le_mul_of_pos_right _ hProd2).trans hBound⟩
  have hDecGuards (r : ℕ) (hr : r ∈ [g.slices,g.middleCap,g.bands,g.blocks]) :
      decodeV < 2^g.bits ∧ Emod.Pre lim r decodeV a.free ∧ (r : ℤ)*(2 : ℤ)^g.bits ≤ lim.word :=
    walshDenseFlatDecoder_wordGuards (hRadices r hr).1 ((hRadices r hr).2.trans hCount)
      hSpace hFreeDec hWordDec
  have hRankBits := (hRank.le.trans hCount).trans_lt (hDecGuards g.slices (by simp)).1
  obtain ⟨hCtxEnd,hSideEnd,hBlockEnd,hDecEnd,hEncEnd,_,hDescEnd,hDstEnd,hTmp,hTableEnd⟩ :=
    walshDenseSweepArena_fit start g.blocks g.bits g.encBits k (g.count*g.width)
  obtain ⟨hPinCtx,hPinSide,hPinBlock,hPinDP,hPinEP⟩ :=
    walshDenseSweepArena_pinnedMetadata start g.blocks g.bits g.encBits k (g.count*g.width)
  have hPinBC := walshDenseSweepArena_pinnedInput (bits := g.bits) (encBits := g.encBits)
    (blocks := g.blocks) (k := k) (tableSlots := g.count*g.width) hBC
  have hPinAC := walshDenseSweepArena_pinnedInput (bits := g.bits) (encBits := g.encBits)
    (blocks := g.blocks) (k := k) (tableSlots := g.count*g.width) hAC
  have hTableSep := walshDenseSweepArena_tableApart start g.blocks g.bits g.encBits k (g.count*g.width)
  have hDecodeCoords := walshDenseSweepNativeCoordinates_divmod good right block band Q normal middle
  change (walshDenseSweepNativeCoordinates good g.blocks g.bands
    (right,block,band,Q,normal,middle)).val = rank at hCoordVal
  dsimp only at hDecodeCoords
  rw [show (walshDenseSweepNativeCoordinates good g.blocks g.bands
    (right,block,band,Q,normal,middle)).val = rank from hCoordVal] at hDecodeCoords
  change (rank/g.slices/g.middleCap/g.bands/g.blocks = (finTwoEquiv.symm right).val ∧
    rank/g.slices/g.middleCap/g.bands%g.blocks = block.val ∧ rank/g.slices/g.middleCap%g.bands = band.val ∧
    rank/g.slices%g.middleCap = (walshMiddleLayout M middle).val ∧
    rank%g.slices = (selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val) at hDecodeCoords
  obtain ⟨hSide,hBlockIdx,hBand,hMiddle,hSlice⟩ := hDecodeCoords
  have hCtxSep : Apart a.context 21 a.decoderDescriptor 5 := by
    dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena,Apart]
    omega
  have hDPSep : Apart a.decoderPowers g.bits a.decoderDescriptor 5 := by
    dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena,Apart]
    omega
  have hSideRow : a.sideTable+2*(rank/g.slices/g.middleCap/g.bands/g.blocks)+2 ≤ a.sideTable+4 := by
    have hSideLt := (finTwoEquiv.symm right).isLt
    rw [hSide]
    omega
  have hBlockRow : a.blockTable+2*(rank/g.slices/g.middleCap/g.bands%g.blocks)+2 ≤
      a.blockTable+2*g.blocks := by
    have hBlockLt := block.isLt
    rw [hBlockIdx]
    omega
  have hSideRowSep : Apart (a.sideTable+2*(rank/g.slices/g.middleCap/g.bands/g.blocks)) 2
      a.decoderDescriptor 5 := by
    unfold Apart
    dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena] at *
    omega
  have hBlockRowSep : Apart (a.blockTable+2*(rank/g.slices/g.middleCap/g.bands%g.blocks)) 2
      a.decoderDescriptor 5 := by
    unfold Apart
    dsimp [a,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena] at *
    omega
  have hCtx := hInv.powered.metadata.context
  have hReadyDP : oracleLightDenseSpan ready (mem ((a.context : ℤ)+5).toNat)
      (mem ((a.context : ℤ)+6).toNat) := by
    have he5 : ((a.context : ℤ)+5).toNat = a.context+5 := by omega
    have he6 : ((a.context : ℤ)+6).toNat = a.context+6 := by omega
    have h5 : mem (a.context+5) = (a.decoderPowers : ℤ) := hCtx 5 (by decide)
    have h6 : mem (a.context+6) = (g.bits : ℤ) := hCtx 6 (by decide)
    simpa only [he5,he6,h5,h6] using hPowers.1
  refine oracleLightDenseSweepJob_initialized
    (Q := fun _ _ next => oracleLightDenseSpan next row g.width)
    hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch hRun hMeta.1 hReadyDP
    rfl rfl rfl hCtx hRank block.isLt.pos hCtxEnd hCtxSep
    (hSideRow.trans hSideEnd) (hBlockRow.trans hBlockEnd) hSideRowSep hBlockRowSep
    hMeta.2.1 hMeta.2.2 (by omega) (fun r hr => (hDecGuards r hr).2.1)
    (fun r hr => (hDecGuards r hr).2.2) (hRank.le.trans hCount) hRankBits
    hInv.powered.powers hDecEnd hDstEnd hDPSep ?_
  intro mid result work live hLive hDecoder args hExec
  obtain ⟨_,_,_,_,_,hDecodeFrame⟩ := hDecoder
  have hCountNative : 2*(walshNativeBlockCount x.n x.s *
        (selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good) *
          (2^M*2^M*(good.card*2^k)))) = g.count := hCountAssoc.symm
  have hFreeStart : start ≤ a.free :=
    (Nat.le_add_right start 21).trans hCtxEnd
  have hLaunchRun := oracleLightDenseSweepPhysicalLaunch_initialized
    (d := d+2) (t := work) (bc := bc) (ac := ac) (base := a.table)
    (walshPowers := a.walshPowers) (descriptor := a.encoderDescriptor) (tmp := a.temp)
    (decodeDst := a.decoderDescriptor) (divPowers := a.encoderPowers)
    (sideTable := a.sideTable) (blockTable := a.blockTable)
    (μ := mem) (mem := mem) (mid := mid) (original := original) (after := result)
    (by omega) hs hsn hp good hFit hRanked hPrepare hDense hInd hDiv hMod hQuot
    hTransform hPow hLoop hStage hBlock (by omega) hSpace
    hFreeEnc hWordEnc (by rw [hCountNative]; exact hTableEnd.le)
    (by rw [hCountNative]; exact hTableSep) hDescEnd hTmp hEncEnd
    (hBC.trans hFreeStart) (hAC.trans hFreeStart)
    (by rw [hCountNative]; exact hPinSide)
    (by rw [hCountNative]; exact hPinBlock)
    (by rw [hCountNative]; exact hPinEP)
    (by rw [hCountNative]; exact hPinBC)
    (by rw [hCountNative]; exact hPinAC)
    hInv.powered.metadata.sides hInv.powered.metadata.blockRows hInv.powered.encPowers
    (fun i hi => (hInv.leftCache i hi).trans (hBCValues i hi))
    (fun i hi => (hInv.rightCache i hi).trans (hACValues i hi))
    (fun _ _ _ _ => rfl) hDecodeFrame hLive hPowers.2 hReadyBC hReadyAC
    right block band Q normal middle
  have hArgsNorm : args =
      ([band.val,g.digitSide,g.n,mem (a.sideTable+2*(finTwoEquiv.symm right).val),g.p,
        mem (a.sideTable+2*(finTwoEquiv.symm right).val+1),a.free,a.encoderPowers,g.encBits,
        a.temp,row,g.width,g.k,a.walshPowers,(walshMiddleLayout M middle).val,
        mem (a.blockTable+2*block.val),mem (a.blockTable+2*block.val+1),
        ((selectorPhysicalGoodRank good Q).val*2^k+(walshWordIndex k normal).val : ℕ),g.bandWidth,
        0,a.encoderDescriptor] : List ℤ) := by
    dsimp only [args]
    rw [hSide,hBlockIdx,hBand,hMiddle,hSlice]
  rw [hArgsNorm] at hExec ⊢
  have hCoordNative : (walshDenseSweepNativeCoordinates good
      (walshNativeBlockCount x.n x.s)
      (selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good))
      (right,block,band,Q,normal,middle)).val = rank := hCoordVal
  dsimp only at hLaunchRun
  rw [hCoordNative] at hLaunchRun
  obtain ⟨next,hTrack,hSpan⟩ := hLaunchRun hExec
  refine ⟨next,hTrack,?_⟩
  change oracleLightDenseSpan next ((a.table+rank*2^k : ℕ) : ℤ) ((2^k : ℕ) : ℤ)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hSpan

set_option maxHeartbeats 1700000 in
/-- The canonical physical trial runs real ranked jobs and initializes the
whole coefficient table. Each job preserves the invariant for its successor. -/
theorem oracleLightDenseSweepPhysicalTrial_initialized
    {lim : Limits} {P : Program}
    {d t pSetup pPowers pSweep pTables pContext pCount pSide pBlockTable
      pJob pDecode pLaunch pDecodeDiv pDecodeMod pDecodeQuot pRanked pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock start k bc ac : ℕ}
    {x : OracleInst} [NeZero x.p] (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p)
    (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    {original source : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hPowers : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hSweep : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlockTable))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlockTable : P[pBlockTable]? = some walshDenseSweepBlockTableBody)
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
    (hDecode : P[pDecode]? = some (walshDenseSweepDecodeBody pDecodeDiv))
    (hDecodeDiv : P[pDecodeDiv]? = some (selectorNatDivmodBody pDecodeMod pDecodeQuot))
    (hDecodeMod : P[pDecodeMod]? = some emodBody)
    (hDecodeQuot : P[pDecodeQuot]? = some exactQuotientBody)
    (hLaunch : P[pLaunch]? = some (walshDenseSweepLaunchBody pRanked))
    (hRanked : P[pRanked]? = some (walshDenseBandRankedBody pPrepare pDense))
    (hPrepare : P[pPrepare]? = some (walshBandMiddlePrepareBody pDiv))
    (hDense : P[pDense]? = some (walshDenseBandBody pIndicator pTransform))
    (hInd : P[pIndicator]? = some (walshBandIndicatorBody pDiv pMod))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+8 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : start+x.n^13 ≤ lim.space) (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hBC : bc+x.n*x.n ≤ start) (hAC : ac+x.n*x.n ≤ start)
    (hBCValues : ∀ i < x.n*x.n, source (bc+i) = original (x.bc+i) % (x.p : ℤ))
    (hACValues : ∀ i < x.n*x.n, source (ac+i) = (-original (x.ac+i)) % (x.p : ℤ))
    (hReadyBC : oracleLightDenseSpan ready bc ((x.n*x.n : ℕ) : ℤ))
    (hReadyAC : oracleLightDenseSpan ready ac ((x.n*x.n : ℕ) : ℤ)) :
    let g := oracleLightPhysicalTrialGeometry hp good start bc ac
    Exec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep) ⟨frame g.args,source⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepTrialBody pSetup pPowers pSweep)
      ⟨frame g.args,source⟩ out t ready final ∧
      OracleLightDenseSweepInvariant g.layout g.words source out.mem ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) := by
  intro g hRun
  have hLimits := oracleLightPhysicalTrial_limits (bc := bc) (ac := ac)
    hp good hGood hFit hn hs hsn hpN hSpace hSpacePoly hWord
  refine oracleLightDenseSweepCanonical_initialized g hSetup hPowers hPow hSweep hJob
    hTables hContext hCountCode hSide hBlockTable (by omega) hSpace hLimits.small
    hLimits.room hs hLimits.sFit hLimits.words hLimits.powBound hLimits.encPowBound
    hBC hAC hReadyBC hReadyAC hRun ?_
  intro i mem result work live hi hIndex hInv hMeta hPowReady hBCReady hACReady hExec
  let rank := i.toNat
  have hRankZ : (rank : ℤ) = i := Int.toNat_of_nonneg hi
  have hRank : rank < g.count := by exact_mod_cast (hRankZ.symm ▸ hIndex)
  have hArgs : ([g.arena.context,rank,((g.arena.table+rank*g.width : ℕ) : ℤ)] : List ℤ) =
      ([g.arena.context,i,g.arena.table+i*g.width] : List ℤ) := by
    simp [Nat.cast_add,Nat.cast_mul,hRankZ]
  rw [← hArgs] at hExec ⊢
  obtain ⟨next,hTrack,hSpan,hInv'⟩ := oracleLightDenseSweepPhysicalJob_initialized
    (d := d+1) hn hs hsn hp hpN good hGood hFit hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot
    hLaunch hRanked hPrepare hDense hInd hDiv hMod hQuot hTransform hPow hLoop hStage hBlock
    (by omega) hSpace hSpacePoly hWord hBC hAC hBCValues hACValues
    hLimits.localRoom hLimits.flatRoom hLimits.localWord hLimits.flatWord hLimits.count hRank
    hInv hMeta hPowReady hBCReady hACReady hExec
  exact ⟨next,hTrack,by simpa only [Nat.cast_add,Nat.cast_mul,hRankZ] using hSpan,hInv'⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRawTrialConcreteInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Complete raw dense trial. The signed cache scans, native geometry,
decoder, encoder and in-place Walsh transform give one initialized
execution of the physical coefficient sweep. -/
theorem oracleLightDenseSweepRawPhysicalTrialConcrete_initialized {lim : Limits} {P : Program}
    {d entry pCache pResidues pCacheMod pTrial pSetup pPowers pSweep pTables pContext pCount pSide pBlockTable
      pJob pDecode pLaunch pRanked pDecodeDiv pDecodeMod pDecodeQuot pPrepare pDense pIndicator
      pDiv pMod pQuot pTransform pPow pLoop pStage pBlock cacheStart k : ℕ}
    {x : OracleInst} [NeZero x.p] {t : ℕ} {out : State} {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hRaw : P[entry]? = some (walshDenseSweepRawTrialBody pCache pTrial))
    (hCache : P[pCache]? = some (walshTrialCacheBody pResidues))
    (hResidues : P[pResidues]? = some (oracleOperandResiduesBody pCacheMod))
    (hCacheMod : P[pCacheMod]? = some emodBody)
    (hTrial : P[pTrial]? = some (walshDenseSweepTrialBody pSetup pPowers pSweep))
    (hSetup : P[pSetup]? = some (walshDenseSweepSetupBody pTables pContext))
    (hTables : P[pTables]? = some (walshDenseSweepTablesBody pCount pSide pBlockTable))
    (hContext : P[pContext]? = some walshDenseSweepContextBody)
    (hCountCode : P[pCount]? = some walshRuntimeBlockCountBody)
    (hSide : P[pSide]? = some walshDenseSweepSideTableBody)
    (hBlockTable : P[pBlockTable]? = some walshDenseSweepBlockTableBody)
    (hPower : P[pPowers]? = some (walshDenseSweepPowersBody pPow))
    (hEntry : P[pSweep]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshDenseSweepJobBody pDecode pLaunch))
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
    (hPowCode : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+9 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n))) :
    let n := x.n
    let bc := cacheStart
    let ac := cacheStart+n*n
    let start := cacheStart+2*(n*n)
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    let args : List ℤ := [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
      a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
      ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table]
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.bc : ℤ)+i ∈ ready) →
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.ac : ℤ)+i ∈ ready) →
    Exec lim P d (walshDenseSweepRawTrialBody pCache pTrial)
      ⟨frame (args ++ [(x.bc : ℤ),x.ac,start]),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepRawTrialBody pCache pTrial)
      ⟨frame (args ++ [(x.bc : ℤ),x.ac,start]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final (a.table : ℤ) ((count*2^k : ℕ) : ℤ) ∧
      out.loc 0 = (count : ℤ) ∧
      (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
        WalshPhysicalBandTableLoaded out.mem
          (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
            (finTwoEquiv.symm right).val block.val band.val) good
          ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
            right μ good band.val)) ∧
      ∀ z < cacheStart, out.mem z = μ z := by
  intro n bc ac start side M slices middleCap bandWidth blocks bands count decodeV bits encBits a args
    hSourceBC hSourceAC hRun
  refine oracleLightDenseSweepRawPhysicalTrial_initialized (cacheStart := cacheStart)
    μ hn hs hsn hp hpN good hGood hFit hRaw hCache hResidues hCacheMod hTrial hSetup hTables hContext
    hCountCode hSide hBlockTable hPower hEntry hJob hDecode hDecodeDiv hDecodeMod hDecodeQuot hLaunch
    he hPrepare hDense hInd hDiv hModCode hQuot hTransform hPowCode hLoop hStage hBlock
    hDepth hSpace hSpacePoly hWord hPre hCachePre hSourceBC hSourceAC ?_ hRun
  intro cached after work r hBCValues hACValues hReadyBC hReadyAC hTrialRun
  have hBC : bc+x.n*x.n ≤ start := by dsimp [bc,start,n]; omega
  have hAC : ac+x.n*x.n ≤ start := by dsimp [ac,start,n]; omega
  have hSpaceStart : start+x.n^13 ≤ lim.space := hSpacePoly
  let g := oracleLightPhysicalTrialGeometry hp good start bc ac
  have hCount : g.count = count := by
    simp only [g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.count,count,
      OracleLightDenseTrialGeometry.blocks,blocks,bands,middleCap,slices,M,side,bandWidth,n,Nat.mul_assoc]
  have hArena : g.arena = a := by
    simp only [OracleLightDenseTrialGeometry.arena,hCount]
    rfl
  have hArgs : g.args = args := by
    simp only [OracleLightDenseTrialGeometry.args,OracleLightDenseTrialGeometry.setupArgs,hArena]
    rfl
  have hNative : Exec lim P (d+1) (walshDenseSweepTrialBody pSetup pPowers pSweep)
      ⟨frame g.args,cached⟩ after work := by
    rwa [hArgs]
  obtain ⟨final,hTrack,_,hSpan⟩ : ∃ final, OracleNativeInitializedExec lim P (d+1)
      (walshDenseSweepTrialBody pSetup pPowers pSweep) ⟨frame g.args,cached⟩ after work r final ∧
      OracleLightDenseSweepInvariant g.layout g.words cached after.mem ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) :=
    oracleLightDenseSweepPhysicalTrial_initialized (d := d+1)
      (start := start) (bc := bc) (ac := ac) (original := μ) hn hs hsn hp hpN good hGood hFit
      hSetup hPower hEntry hTables hContext hCountCode hSide hBlockTable hJob hDecode
      hDecodeDiv hDecodeMod hDecodeQuot hLaunch he hPrepare hDense hInd hDiv hModCode
      hQuot hTransform hPowCode hLoop hStage hBlock (by omega) hSpace hSpaceStart hWord hBC hAC
      hBCValues hACValues hReadyBC hReadyAC hNative
  exact ⟨final,by rwa [hArgs] at hTrack,by rwa [hArena,hCount] at hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepNativeProgram` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- The dense trial links the existing packing and residue procedures,
and shares division and transform routines among the sweep jobs. -/
def oracleLightDenseSweepProcedures : Program :=
  oracleLightCacheProcedures ++
    [exactQuotientBody, selectorNatDivmodBody 4 7,
      powTableBody, walshButterflyBlockBody, walshButterflyStageBody 10,
      walshButterflyLoopBody 11, walshButterflyInitBody 9 12,
      walshDenseSweepSideTableBody, walshDenseSweepBlockTableBody, walshDenseSweepContextBody,
      walshDenseSweepTablesBody 2 14 15, walshDenseSweepSetupBody 17 16,
      walshDenseSweepPowersBody 9, walshDenseSweepDecodeBody 8,
      walshBandMiddlePrepareBody 8, walshBandIndicatorBody 8 4, walshDenseBandBody 22 13,
      walshDenseBandRankedBody 21 23, walshDenseSweepLaunchBody 24,
      walshDenseSweepJobBody 20 25, walshDenseSweepBody 26,
      walshDenseSweepTrialBody 18 19 27, walshDenseSweepRawTrialBody 6 28]

def oracleLightDenseSweepNativeBody : Stmt := walshDenseSweepRawTrialBody 6 28

def oracleLightDenseSweepNativeTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let blocks := walshNativeBlockCount x.n x.s
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
  let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
  let decodeV := x.n^11
  let bits := walshDenseUnitDivBits decodeV
  let divBits := walshDenseUnitDivBits x.n
  let V := walshDenseUnitMagnitude x.n x.p
  let tick := walshDenseBandRankedTime V x.p divBits (2^k)
    (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+
    (172*Nat.log 2 (decodeV+1)+116*bits+1005)
  walshDenseSweepRawTrialTime x.n x.U (walshDenseSweepTrialTime
    (walshDenseSweepSetupTime blocks) (walshDenseSweepPowersTime bits divBits)
    (walshDenseSweepTime count tick))

theorem oracleLightDenseSweepNative_width :
    oracleLightDenseSweepNativeBody.width ≤ 29 ∧
    ∀ b ∈ oracleLightDenseSweepProcedures, b.width ≤ 29 := by
  refine ⟨by decide,?_⟩
  have h : (oracleLightDenseSweepProcedures.all fun b => decide (b.width ≤ 29)) = true := by decide
  intro body hb
  exact of_decide_eq_true (List.all_eq_true.mp h body hb)

theorem oracleCompilerCallsFit_mono {F G : ℕ} {allowed : ℕ → Bool} {s : Stmt}
    (hFG : F ≤ G) (h : oracleCompilerCallsFit F allowed s = true) :
    oracleCompilerCallsFit G allowed s = true := by
  induction s with
  | skip | set | store => rfl
  | seq a b ihA ihB | ite _ a b ihA ihB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ihA ha,ihB hb⟩
  | «while» _ body ih => exact ih h
  | call p args ret =>
    obtain ⟨hp,hArgs⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hp,List.all_eq_true.mpr ?_⟩
    intro i hi
    have hFit := of_decide_eq_true (List.all_eq_true.mp hArgs i hi)
    exact decide_eq_true (hFit.trans (Nat.add_le_add_right hFG 2))

theorem oracleLightDenseSweepNative_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightDenseSweepProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim oracleLightDenseSweepProcedures d
      oracleLightDenseSweepNativeBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightDenseSweepNativeBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightDenseSweepProcedures.length)
  have hBodies : oracleLightDenseSweepProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h.append suffix) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightDenseSweepProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth
      (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

set_option maxHeartbeats 1600000 in
/-- Run the fixed linked native body with the verified fuel bound and
retain the coefficient-table semantics and the exact initialized interval. -/
theorem oracleLightDenseSweepNative_ends {lim : Limits} {d cacheStart k : ℕ}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+9 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n))) :
    let n := x.n
    let bc := cacheStart
    let ac := cacheStart+n*n
    let start := cacheStart+2*(n*n)
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    let args : List ℤ := [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
      a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
      ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table]
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.bc : ℤ)+i ∈ ready) →
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.ac : ℤ)+i ∈ ready) →
    ∃ out t final, t ≤ oracleLightDenseSweepNativeTime x hp good ∧
      OracleNativeInitializedExec lim oracleLightDenseSweepProcedures d oracleLightDenseSweepNativeBody
        ⟨frame (args ++ [(x.bc : ℤ),x.ac,start]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final (a.table : ℤ) ((count*2^k : ℕ) : ℤ) ∧
      out.loc 0 = (count : ℤ) ∧
      (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
        WalshPhysicalBandTableLoaded out.mem
          (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
            (finTwoEquiv.symm right).val block.val band.val) good
          ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
            right μ good band.val)) ∧
      ∀ z < cacheStart, out.mem z = μ z := by
  intro n bc ac start side M slices middleCap bandWidth blocks bands count decodeV bits encBits a args
    hSourceBC hSourceAC
  have hSpec := walshDenseSweepRawTrial_meets (P := oracleLightDenseSweepProcedures)
    (d := d) (cacheStart := cacheStart)
    (entry := 29) (pCache := 6) (pResidues := 5) (pCacheMod := 4) (pTrial := 28)
    (pSetup := 18) (pPowers := 19) (pSweep := 27) (pTables := 17) (pContext := 16)
    (pCount := 2) (pSide := 14) (pBlockTable := 15) (pJob := 26) (pDecode := 20)
    (pLaunch := 25) (pRanked := 24) (pDecodeDiv := 8) (pDecodeMod := 4) (pDecodeQuot := 7)
    (pPrepare := 21) (pDense := 23) (pIndicator := 22) (pDiv := 8) (pMod := 4)
    (pQuot := 7) (pTransform := 13) (pPow := 9) (pLoop := 12) (pStage := 11) (pBlock := 10)
    μ hn hs hsn hp hpN good hGood hFit
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hDepth hSpace hSpacePoly hWord hPre hCachePre
  obtain ⟨body,hBody,out,t,hExec,hTime,hResult⟩ := hSpec
  have hLink : oracleLightDenseSweepProcedures[29]? = some oracleLightDenseSweepNativeBody := rfl
  rw [hLink,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hSpan,hCount,hTables,hKeep⟩ :=
    oracleLightDenseSweepRawPhysicalTrialConcrete_initialized (P := oracleLightDenseSweepProcedures)
    (d := d) (cacheStart := cacheStart)
    (entry := 29) (pCache := 6) (pResidues := 5) (pCacheMod := 4) (pTrial := 28)
    (pSetup := 18) (pPowers := 19) (pSweep := 27) (pTables := 17) (pContext := 16)
    (pCount := 2) (pSide := 14) (pBlockTable := 15) (pJob := 26) (pDecode := 20)
    (pLaunch := 25) (pRanked := 24) (pDecodeDiv := 8) (pDecodeMod := 4) (pDecodeQuot := 7)
    (pPrepare := 21) (pDense := 23) (pIndicator := 22) (pDiv := 8) (pMod := 4)
    (pQuot := 7) (pTransform := 13) (pPow := 9) (pLoop := 12) (pStage := 11) (pBlock := 10)
    μ hn hs hsn hp hpN good hGood hFit
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hDepth hSpace hSpacePoly hWord hPre hCachePre hSourceBC hSourceAC hExec
  exact ⟨out,t,final,hTime,hTrack,hSpan,hCount,hTables,hKeep⟩

/-- The linked trial uses the previously certified high-encoder phase
rate, including the cost of its signed cache scans. -/
theorem oracleLightDenseSweepNativeTime_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ),
      x.n = n → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p →
      x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightDenseSweepNativeTime x hp good : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hBound⟩ := walshWitnessDenseSweepRawTrialFuel_saved cutoff gapBits hcut hgap C A hC hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hBound] with n hBound
  intro x hp factors hx hU hPrime hS hProduct hLength hPool M k good phase rate
  have h := hBound x hp factors 0 hx hU hPrime hS hProduct hLength hPool
  subst n
  unfold oracleLightDenseSweepNativeTime
  dsimp only
  rw [walshDenseSweepNativeCount_eq good]
  exact h

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRecordCall` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- A fixed call loads the raw dense trial ABI from one contiguous
28-word record whose address arrives in local zero. -/
def oracleLightDenseSweepRecordArgs : List Expr :=
  (List.range 28).map (fun i => M (v 0 +' k i))

def oracleLightDenseSweepRecordCallBody : Stmt :=
  .call 29 oracleLightDenseSweepRecordArgs 0

def oracleLightDenseSweepRecordCallOverhead : ℕ := 114

def oracleLightDenseSweepRecordCallTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  oracleLightDenseSweepRecordCallOverhead+oracleLightDenseSweepNativeTime x hp good

theorem oracleLightDenseSweepRecordCall_cost :
    (oracleLightDenseSweepRecordArgs.map Expr.cost).sum+2 =
      oracleLightDenseSweepRecordCallOverhead := by decide

private theorem oracleLightDenseSweepRecordArgs_at
    {mem : ℕ → ℤ} {record : ℕ} {words : List ℤ}
    (hLength : words.length = 28) (hRecord : Seg mem record words) :
    oracleLightDenseSweepRecordArgs.map (·.val ⟨frame [record],mem⟩) = words := by
  apply List.ext_getElem
  · simp [oracleLightDenseSweepRecordArgs,hLength]
  intro i hi hi'
  have hAddr : ((record : ℤ)+i).toNat = record+i := by omega
  simpa [oracleLightDenseSweepRecordArgs,Expr.val,Op.eval,frame,hAddr] using hRecord i hi'

/-- Lift a checked native trial run through the actual loads of its
serialized argument record. The caller returns the native count in
local zero and uses precisely 114 additional native steps. -/
theorem oracleLightDenseSweepRecordCall_initialized
    {lim : Limits} {d t record : ℕ} {mem : ℕ → ℤ} {suffix : Program}
    {out : State} {ready final : Set ℤ} {words : List ℤ}
    (hLength : words.length = 28) (hRecord : Seg mem record words)
    (hRecordEnd : record+28 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hReady : oracleLightDenseSpan ready (record : ℤ) 28) (hDepth : d < lim.depth)
    (h : OracleNativeInitializedExec lim oracleLightDenseSweepProcedures (d+1)
      oracleLightDenseSweepNativeBody ⟨frame words,mem⟩ out t ready final) :
    OracleNativeInitializedExec lim (oracleLightDenseSweepProcedures ++ suffix) d
      oracleLightDenseSweepRecordCallBody ⟨frame [record],mem⟩
      ⟨Function.update (frame [record]) 0 (out.loc 0),out.mem⟩
      (oracleLightDenseSweepRecordCallOverhead+t) ready final := by
  unfold oracleLightDenseSweepRecordCallBody
  rw [← oracleLightDenseSweepRecordCall_cost]
  have hCode : (oracleLightDenseSweepProcedures ++ suffix)[29]? =
    some oracleLightDenseSweepNativeBody := rfl
  refine .call ?_ ?_ hCode hDepth ?_
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i < 28 := List.mem_range.mp hi
    simp [Expr.Safe,Limits.Addr,Expr.val,Op.eval,frame,abs_of_nonneg (by positivity : 0 ≤ (record : ℤ)+i)]
    omega
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i < 28 := List.mem_range.mp hi
    refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,frame] using hReady i (by positivity) (by exact_mod_cast hi')
  · rw [oracleLightDenseSweepRecordArgs_at hLength hRecord]
    exact h.append suffix

/-- The serialized-record call and its linked callees meet the actual
compiler frame constraint. -/
theorem oracleLightDenseSweepRecordCall_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightDenseSweepProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightDenseSweepProcedures ++ suffix) d
      oracleLightDenseSweepRecordCallBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightDenseSweepRecordCallBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightDenseSweepProcedures.length)
  have hBodies : oracleLightDenseSweepProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightDenseSweepProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

/-- The outer raw-trial record extends the existing trial geometry ABI
with the original matrix pointers and the first scratch address. -/
def oracleLightDenseSweepRecordWords (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  let start := cacheStart+2*(x.n*x.n)
  let g := oracleLightPhysicalTrialGeometry hp good start cacheStart (cacheStart+x.n*x.n)
  g.args ++ [(x.bc : ℤ),x.ac,start]

theorem oracleLightDenseSweepRecordWords_length (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : (oracleLightDenseSweepRecordWords x hp good cacheStart).length = 28 := rfl

/-- Run the physical sweep through the 28-word record. The returned
state carries the produced coefficient table and the exact native
time bound, including the caller's loads. -/
theorem oracleLightDenseSweepRecordCall_ends {lim : Limits} {d cacheStart k record : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hRecordEnd : record+28 ≤ lim.space)
    (hRecordReady : oracleLightDenseSpan ready (record : ℤ) 28)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n))) :
    let n := x.n
    let start := cacheStart+2*(n*n)
    let side := oracleUnitSide x.p
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let slices := good.card*2^k
    let middleCap := 2^M*2^M
    let bandWidth := selectorPhysicalBandWidth good
    let blocks := walshNativeBlockCount n x.s
    let bands := selectorPhysicalBandCount (n*side) bandWidth
    let count := 2*(blocks*(bands*(middleCap*slices)))
    let decodeV := n^11
    let bits := walshDenseUnitDivBits decodeV
    let encBits := walshDenseUnitDivBits n
    let a := walshDenseSweepArena start blocks bits encBits k (count*2^k)
    Seg μ record (oracleLightDenseSweepRecordWords x hp good cacheStart) →
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.bc : ℤ)+i ∈ ready) →
    (∀ i : ℤ, 0 ≤ i → i < ((n*n : ℕ) : ℤ) → (x.ac : ℤ)+i ∈ ready) →
    ∃ out t final, t ≤ oracleLightDenseSweepRecordCallTime x hp good ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepProcedures ++ suffix) d
        oracleLightDenseSweepRecordCallBody ⟨frame [record],μ⟩ out t ready final ∧
      oracleLightDenseSpan final (a.table : ℤ) ((count*2^k : ℕ) : ℤ) ∧
      out.loc 0 = (count : ℤ) ∧
      (∀ (right : Bool) (block : Fin blocks) (band : Fin bands),
        WalshPhysicalBandTableLoaded out.mem
          (walshDenseSweepBandBase a.table blocks bands middleCap slices (2^k)
            (finTwoEquiv.symm right).val block.val band.val) good
          ((oracleUnitPackedLayout x (block.val*(n*n)) hp).physicalWalshCoefficientTable
            right μ good band.val)) ∧
      ∀ z < cacheStart, out.mem z = μ z := by
  intro n start side M slices middleCap bandWidth blocks bands count decodeV bits encBits a
    hRecord hSourceBC hSourceAC
  let bc := cacheStart
  let ac := cacheStart+n*n
  let args : List ℤ := [a.context,n,x.s,side,bc,ac,a.sideTable,a.blockTable,slices,middleCap,bands,
    a.free,a.decoderPowers,bits,a.decoderDescriptor,x.p,a.encoderPowers,encBits,a.temp,
    ((2^k : ℕ) : ℤ),k,a.walshPowers,bandWidth,a.encoderDescriptor,a.table]
  let g := oracleLightPhysicalTrialGeometry hp good start bc ac
  have hCountEq : g.count = count := by
    simp only [g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.count,count,
      OracleLightDenseTrialGeometry.blocks,blocks,bands,middleCap,slices,M,side,bandWidth,n,Nat.mul_assoc]
  have hArena : g.arena = a := by
    simp only [OracleLightDenseTrialGeometry.arena,hCountEq]
    rfl
  have hArgs : g.args = args := by
    simp only [OracleLightDenseTrialGeometry.args,OracleLightDenseTrialGeometry.setupArgs,hArena]
    rfl
  change Seg μ record (g.args ++ [(x.bc : ℤ),x.ac,start]) at hRecord
  rw [hArgs] at hRecord
  obtain ⟨out,t,final,hTime,hRun,hSpan,hCount,hTables,hKeep⟩ :=
    oracleLightDenseSweepNative_ends (d := d+1) (cacheStart := cacheStart) μ
      hn hs hsn hp hpN good hGood hFit (by omega) hSpace hSpacePoly hWord hPre hCachePre hSourceBC hSourceAC
  have hLength : (args ++ [(x.bc : ℤ),x.ac,start]).length = 28 := rfl
  have hTrack := oracleLightDenseSweepRecordCall_initialized (suffix := suffix)
    hLength hRecord hRecordEnd hSpace hRecordReady (by omega) hRun
  refine ⟨_,oracleLightDenseSweepRecordCallOverhead+t,final,?_,hTrack,hSpan,?_,hTables,hKeep⟩
  · exact Nat.add_le_add_left hTime _
  · simpa only [Function.update_self] using hCount

/-- The fixed serialized call overhead fits the same certified encoder rate. -/
theorem oracleLightDenseSweepRecordCallTime_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ),
      x.n = n → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p →
      x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightDenseSweepRecordCallTime x hp good : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hBound⟩ := oracleLightDenseSweepNativeTime_saved cutoff gapBits hcut hgap C A hC hA
  refine ⟨K+114,by positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro x hp factors hx hU hPrime hS hProduct hLength hPool M k good phase rate
  have hTime := hBound x hp factors hx hU hPrime hS hProduct hLength hPool
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hRateNonneg : 0 ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hPower : 1 ≤ (n : ℝ)^rate :=
    Real.one_le_rpow (by exact_mod_cast hn) hRateNonneg
  unfold oracleLightDenseSweepRecordCallTime oracleLightDenseSweepRecordCallOverhead
  push_cast
  nlinarith only [hTime, mul_le_mul_of_nonneg_left hPower (by norm_num : (0 : ℝ) ≤ 114)]

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRecordWrite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Inputs are the output record address, the matrix and cache addresses,
and the scalar geometry computed by the phase planner. -/
def oracleLightDenseSweepRecordWriteInputs (dst : ℕ) (x : OracleInst) (hp : 0 < x.p)
    {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,g.digitSide,g.blocks,g.slices,g.middleCap,g.bands,
    g.bits,g.encBits,k,g.width,g.bandWidth]

def oracleLightDenseSweepRecordWriteExprs : List Expr :=
  let area := v 1 *' v 1
  let ac := v 6 +' area
  let start := v 6 +' k 2 *' area
  let sides := start +' k 21
  let blocks := sides +' k 4
  let decoder := blocks +' k 2 *' v 8
  let encoder := decoder +' v 12
  let walsh := encoder +' v 13
  let encDesc := walsh +' v 14
  let decDesc := encDesc +' k 3
  let tmp := decDesc +' k 5
  let table := tmp +' k 1
  let free := table +' (k 2 *' v 8 *' v 11 *' v 10 *' v 9 *' v 15)
  [start,v 1,v 2,v 7,v 6,ac,sides,blocks,v 9,v 10,v 11,free,decoder,v 12,decDesc,v 3,
    encoder,v 13,tmp,v 15,v 14,walsh,v 16,encDesc,table,v 4,v 5,start]

def oracleLightDenseSweepRecordWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 oracleLightDenseSweepRecordWriteExprs

/-- Each emitted value is the corresponding word of the same canonical
record that the linked native call consumes. -/
theorem oracleLightDenseSweepRecordWrite_values
    (dst : ℕ) (x : OracleInst) (hp : 0 < x.p) {k cacheStart : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (mem : ℕ → ℤ) :
    oracleLightDenseSweepRecordWriteExprs.map
      (·.val ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),mem⟩) =
      oracleLightDenseSweepRecordWords x hp good cacheStart := by
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  change oracleLightDenseSweepRecordWriteExprs.map
    (·.val ⟨frame [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,g.digitSide,g.blocks,g.slices,g.middleCap,
      g.bands,g.bits,g.encBits,k,g.width,g.bandWidth],mem⟩) = _
  change _ = g.args ++ [(x.bc : ℤ),x.ac,(cacheStart+2*(x.n*x.n) : ℕ)]
  simp [oracleLightDenseSweepRecordWriteExprs,Expr.val,Op.eval,frame,
    OracleLightDenseTrialGeometry.args,OracleLightDenseTrialGeometry.setupArgs,
    OracleLightDenseTrialGeometry.arena,OracleLightDenseTrialGeometry.count,
    walshDenseSweepArena,Nat.cast_add,Nat.cast_mul,g,oracleLightPhysicalTrialGeometry]

set_option maxHeartbeats 1800000 in
/-- The planner's arena bound covers all intermediate words formed by
the straight-line record writer. -/
theorem oracleLightDenseSweepRecordWrite_fits
    {lim : Limits} {dst : ℕ} {x : OracleInst} {k cacheStart : ℕ} {μ : ℕ → ℤ}
    (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty) (hn : 0 < x.n) (hs : 0 < x.s)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    g.arena.free ≤ lim.space →
    ∀ e ∈ oracleLightDenseSweepRecordWriteExprs,
      e.Safe lim ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩ := by
  intro g hRoom e he
  let slots := g.count*g.width
  have hBlocks : 0 < g.blocks := by
    have hCover := (walshNativeBlockCount_live (n := x.n) hs).2
    change 0 < walshNativeBlockCount x.n x.s
    by_contra! hz
    rw [show walshNativeBlockCount x.n x.s = 0 by omega,zero_mul] at hCover
    omega
  have hBands : 0 < g.bands := by
    have hWidth : 0 < selectorPhysicalBandWidth good := by
      unfold selectorPhysicalBandWidth
      exact Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
    have hCover := (selectorPhysicalBandCount_pad (N := x.n*oracleUnitSide x.p) hWidth).1
    have hAxis := Nat.mul_pos hn (oracleUnitSide_bounds hp).1
    change 0 < selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    by_contra! hz
    rw [show selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good) = 0
      by omega,zero_mul] at hCover
    omega
  have hMiddle : 0 < g.middleCap := by
    change 0 < 2^(oracleUnitPackedLayout x 0 hp).middleBits * 2^(oracleUnitPackedLayout x 0 hp).middleBits
    positivity
  have hSlices : 0 < g.slices := Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
  have hWidth : 0 < g.width := by change 0 < 2^k; positivity
  have h5 : g.count ≤ slots := Nat.le_mul_of_pos_right _ hWidth
  have h4 : 2*g.blocks*g.bands*g.middleCap ≤ g.count := Nat.le_mul_of_pos_right _ hSlices
  have h3 : 2*g.blocks*g.bands ≤ 2*g.blocks*g.bands*g.middleCap := Nat.le_mul_of_pos_right _ hMiddle
  have h2 : 2*g.blocks ≤ 2*g.blocks*g.bands := Nat.le_mul_of_pos_right _ hBands
  have h1 : 2 ≤ 2*g.blocks := Nat.le_mul_of_pos_right _ hBlocks
  have hWord (a : ℕ) (ha : a ≤ lim.space) : (a : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ha).trans hSpace
  have hFree : cacheStart+2*(x.n*x.n)+21+4+2*g.blocks+g.bits+g.encBits+k+3+5+1+slots ≤ lim.space :=
    hRoom
  have hAreaBound : x.n*x.n ≤ lim.space := by omega
  have hAreaZ : (x.n : ℤ)*x.n ≤ lim.word := by exact_mod_cast hWord _ hAreaBound
  have hFreeZ := hWord _ hFree
  have hPrefix₂ := hWord _ (h2.trans (h3.trans (h4.trans (h5.trans (show slots ≤ lim.space by omega)))))
  have hPrefix₃ := hWord _ (h3.trans (h4.trans (h5.trans (show slots ≤ lim.space by omega))))
  have hPrefix₄ := hWord _ (h4.trans (h5.trans (show slots ≤ lim.space by omega)))
  have hPrefix₅ := hWord _ (h5.trans (show slots ≤ lim.space by omega))
  have hSlotsZ := hWord _ (show slots ≤ lim.space by omega)
  change ((g.count*g.width : ℕ) : ℤ) ≤ lim.word at hSlotsZ
  change ((g.count : ℕ) : ℤ) ≤ lim.word at hPrefix₅
  simp only [slots,OracleLightDenseTrialGeometry.count,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat] at hFreeZ hPrefix₂ hPrefix₃ hPrefix₄ hPrefix₅ hSlotsZ
  let inputs : List ℤ := [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,g.digitSide,g.blocks,g.slices,
    g.middleCap,g.bands,g.bits,g.encBits,k,g.width,g.bandWidth]
  change e.Safe lim ⟨frame inputs,μ⟩
  simp only [oracleLightDenseSweepRecordWriteExprs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (disch := positivity) [Expr.Safe,Expr.val,Op.eval,frame,inputs,List.getElem?_cons_zero,abs_of_nonneg]
  all_goals repeat' apply And.intro
  all_goals omega

private theorem denseRecordRegisterValue {e : Expr} (he : oracleNativeRegisterExpr e = true)
    {a b : State} (h : a.loc = b.loc) : e.val a = e.val b := by
  induction e with
  | const => rfl
  | var => simp [Expr.val,h]
  | load => simp [oracleNativeRegisterExpr] at he
  | op o a b ihA ihB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    simp only [Expr.val,ihA ha,ihB hb]

private theorem denseRecordRegisterSafe {lim : Limits} {e : Expr} {loc μ mem : ℕ → ℤ}
    (he : oracleNativeRegisterExpr e = true) (h : e.Safe lim ⟨loc,μ⟩) :
    e.Safe lim ⟨loc,mem⟩ := by
  induction e with
  | const | var => exact h
  | load => simp [oracleNativeRegisterExpr] at he
  | op o a b ihA ihB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    have hA := denseRecordRegisterValue (a := ⟨loc,μ⟩) (b := ⟨loc,mem⟩) ha rfl
    have hB := denseRecordRegisterValue (a := ⟨loc,μ⟩) (b := ⟨loc,mem⟩) hb rfl
    exact ⟨ihA ha h.1,ihB hb h.2.1,by rw [← hA,← hB]; exact h.2.2⟩

def oracleLightDenseSweepRecordWriteTime : ℕ :=
  selectorArenaEmitTime (v 0) oracleLightDenseSweepRecordWriteExprs

/-- The canonical record is written by a fixed straight-line procedure.
The caller supplies the scalar geometry and its arithmetic word bounds. -/
theorem oracleLightDenseSweepRecordWrite_ends
    {lim : Limits} {P : Program} {d dst : ℕ} {x : OracleInst}
    {k cacheStart : ℕ} {μ : ℕ → ℤ}
    (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hRoom : dst+28 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : ∀ e ∈ oracleLightDenseSweepRecordWriteExprs,
      e.Safe lim ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩) :
    Ends lim P d oracleLightDenseSweepRecordWriteBody
      ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩
      oracleLightDenseSweepRecordWriteTime (fun after =>
        Seg after.mem dst (oracleLightDenseSweepRecordWords x hp good cacheStart) ∧
        SameOutside μ after.mem dst 28) := by
  let inputs := oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart
  let es := oracleLightDenseSweepRecordWriteExprs
  let words := oracleLightDenseSweepRecordWords x hp good cacheStart
  have hLen : es.length = words.length := rfl
  have hVals (mem : ℕ → ℤ) := oracleLightDenseSweepRecordWrite_values dst x hp good (cacheStart := cacheStart) mem
  have hRoom' : dst+0+es.length ≤ lim.space := hRoom
  unfold oracleLightDenseSweepRecordWriteBody oracleLightDenseSweepRecordWriteTime
  refine (selectorArenaEmit_ends inputs (v 0) dst 0 es words μ hLen hRoom' hSpace
    (fun mem => ⟨trivial,rfl⟩) ?_).mono le_rfl ?_
  · intro i hi mem
    have hr : oracleNativeRegisterExpr es[i] = true := by
      have hAll : es.all oracleNativeRegisterExpr = true := by decide
      exact List.all_eq_true.mp hAll _ (List.getElem_mem hi)
    have hk : es[i].Safe lim ⟨frame inputs,mem⟩ := by
      exact denseRecordRegisterSafe hr (hFit _ (List.getElem_mem hi))
    refine ⟨hk,?_⟩
    have hAt := congrArg (fun l : List ℤ => l[i]?) (hVals mem)
    have hWord : i < words.length := by omega
    simpa [inputs,es,words,List.getElem?_eq_getElem,hWord,hi] using hAt
  · intro out hx
    exact hx

private theorem denseRecordEmit_values
    {lim : Limits} {P : Program} {d t offset : ℕ} {es : List Expr} {a out : State}
    (h : Exec lim P d (selectorArenaEmit (v 0) offset es) a out t)
    (hBase : 0 ≤ a.loc 0)
    (hTerms : ∀ e ∈ es, oracleNativeRegisterExpr e = true) :
    Seg out.mem ((a.loc 0).toNat+offset) (es.map (·.val a)) ∧
      SameOutside a.mem out.mem ((a.loc 0).toNat+offset) es.length := by
  induction es generalizing t offset a out with
  | nil =>
    cases h
    exact ⟨Seg.nil,SameOutside.refl⟩
  | cons e es ih =>
    unfold selectorArenaEmit at h
    cases h with | seq hStore hTail =>
    cases hStore with | store ha he hAddr =>
    let ptr := (a.loc 0).toNat+offset
    let mid : State := {a with mem := Function.update a.mem ptr (e.val a)}
    have hPtr : ((v 0 +' k offset).val a).toNat = ptr := by
      change (a.loc 0+(offset : ℤ)).toNat = _
      omega
    rw [hPtr] at hTail
    obtain ⟨hValues,hFrame⟩ := ih hTail hBase (fun e he => hTerms e (List.mem_cons_of_mem _ he))
    change Seg out.mem ((a.loc 0).toNat+(offset+1)) (es.map (·.val mid)) at hValues
    change SameOutside mid.mem out.mem ((a.loc 0).toNat+(offset+1)) es.length at hFrame
    have hMap : es.map (·.val mid) = es.map (·.val a) := by
      apply List.map_congr_left
      intro f hf
      exact denseRecordRegisterValue (hTerms f (List.mem_cons_of_mem _ hf)) rfl
    rw [hMap] at hValues
    refine ⟨?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        have hZero := hFrame ptr (Or.inl (by dsimp [ptr]; omega))
        simpa [mid,List.getElem!_cons_zero] using hZero
      | succ i =>
        have hi : i < (es.map (·.val a)).length := by simpa using hj
        change out.mem (((a.loc 0).toNat+offset)+i.succ) = (es.map (·.val a))[i]
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm i 1] using hValues i hi
    · intro i hi
      have hOutside : Outside ((a.loc 0).toNat+(offset+1)) es.length i := by
        unfold Outside at hi ⊢
        simp at hi
        omega
      have hNe : i ≠ ptr := by
        unfold Outside at hi
        simp at hi
        dsimp [ptr]
        omega
      exact (hFrame i hOutside).trans (Function.update_of_ne hNe _ _)

/-- The actual record stores publish the canonical words while leaving
all addresses outside the outgoing record unchanged. -/
theorem oracleLightDenseSweepRecordWrite_correct
    {lim : Limits} {P : Program} {d t dst : ℕ} {x : OracleInst}
    {k cacheStart : ℕ} {μ : ℕ → ℤ} {out : State}
    (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (h : Exec lim P d oracleLightDenseSweepRecordWriteBody
      ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩ out t) :
    Seg out.mem dst (oracleLightDenseSweepRecordWords x hp good cacheStart) ∧
      SameOutside μ out.mem dst 28 := by
  obtain ⟨hValues,hFrame⟩ := denseRecordEmit_values h
    (show (0 : ℤ) ≤ dst from by positivity) (by decide)
  rw [oracleLightDenseSweepRecordWrite_values] at hValues
  exact ⟨hValues,hFrame⟩

/-- The writer only reads the argument registers and initializes all 28
words of the outgoing record. -/
theorem oracleLightDenseSweepRecordWrite_initialized
    {lim : Limits} {P : Program} {d t dst : ℕ} {σ out : State} {ready : Set ℤ}
    (h : Exec lim P d oracleLightDenseSweepRecordWriteBody σ out t) (hDst : σ.loc 0 = dst) :
    ∃ final, OracleNativeInitializedExec lim P d oracleLightDenseSweepRecordWriteBody
      σ out t ready final ∧ oracleLightDenseSpan final dst 28 := by
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  refine ⟨final,hTrack,?_⟩
  have hLen : oracleLightDenseSweepRecordWriteExprs.length = 28 := rfl
  simpa only [hDst,hLen,Nat.cast_ofNat,Nat.cast_zero,add_zero] using hSpan

/-- Materialize the record for the verified dense-trial caller, with
both value and readiness guarantees on the same execution. -/
theorem oracleLightDenseSweepRecordWrite_run
    {lim : Limits} {P : Program} {d dst : ℕ} {x : OracleInst}
    {k cacheStart : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hp : 0 < x.p)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hRoom : dst+28 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : ∀ e ∈ oracleLightDenseSweepRecordWriteExprs,
      e.Safe lim ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩) :
    ∃ out t final, t ≤ oracleLightDenseSweepRecordWriteTime ∧
      OracleNativeInitializedExec lim P d oracleLightDenseSweepRecordWriteBody
        ⟨frame (oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart),μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst 28 ∧
      Seg out.mem dst (oracleLightDenseSweepRecordWords x hp good cacheStart) ∧
      SameOutside μ out.mem dst 28 := by
  obtain ⟨out,t,hRun,hTime,hWritten⟩ :=
    oracleLightDenseSweepRecordWrite_ends (P := P) (d := d) hp good hRoom hSpace hFit
  obtain ⟨final,hTracked,hSpan⟩ :=
    oracleLightDenseSweepRecordWrite_initialized (ready := ready) hRun (by rfl)
  exact ⟨out,t,final,hTime,hTracked,hSpan,hWritten⟩

end APSPResearch

end

/-! ### merged from `OracleLightNormalizeCompiled` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

/-- The normalizer links at the length of any existing procedure list.
All its calls remain inside the five appended procedures. -/
def oracleLightNormalizeProcedures (base : ℕ) : Program :=
  [blockBitsBody,powTableBody,exactQuotientBody,normalizePairedCountsBody (base+2),
    prepareFoldedNormalizeBody base (base+1) (base+3)]

def oracleLightNormalizeNativeBody (base : ℕ) : Stmt :=
  prepareFoldedNormalizeBody base (base+1) (base+3)

theorem oracleLightNormalize_symbols (prior suffix : Program) :
    let base := prior.length
    let P := prior ++ oracleLightNormalizeProcedures base ++ suffix
    P[base]? = some blockBitsBody ∧ P[base+1]? = some powTableBody ∧
      P[base+2]? = some exactQuotientBody ∧ P[base+3]? = some (normalizePairedCountsBody (base+2)) ∧
      P[base+4]? = some (oracleLightNormalizeNativeBody base) := by
  intro base P
  have hGet (i : ℕ) (hi : i < 5) : P[base+i]? = (oracleLightNormalizeProcedures base)[i]? := by
    change ((prior ++ oracleLightNormalizeProcedures base) ++ suffix)[base+i]? = _
    rw [List.getElem?_append_left (by simp [oracleLightNormalizeProcedures,base]; omega),
      List.getElem?_append_right (by dsimp [base]; omega)]
    rw [show base+i-prior.length = i by dsimp [base]; omega]
  exact ⟨hGet 0 (by decide),hGet 1 (by decide),hGet 2 (by decide),hGet 3 (by decide),hGet 4 (by decide)⟩

private def oracleLightNormalizeAllowed (base p : ℕ) : Bool :=
  decide (p = base ∨ p = base+1 ∨ p = base+2 ∨ p = base+3)

private theorem oracleLightNormalize_fit (base : ℕ) :
    oracleCompilerCallsFit 29 (oracleLightNormalizeAllowed base) (oracleLightNormalizeNativeBody base) = true := by
  simp [oracleLightNormalizeNativeBody,prepareFoldedNormalizeBody,oracleCompilerCallsFit,oracleLightNormalizeAllowed]
  decide

/-- Compiler tracking for the appended normalizer. Existing procedures and
later link additions are outside the normalizer's call graph. -/
theorem oracleLightNormalize_tracked {W : ℕ} (S : Setting W)
    {prior suffix : Program} (hProgram : S.P = prior ++ oracleLightNormalizeProcedures prior.length ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim S.P d
      (oracleLightNormalizeNativeBody prior.length) σ out t ready final) :
    OracleCompilerTrackedSimulates S d (oracleLightNormalizeNativeBody prior.length) σ out t ready final := by
  obtain ⟨hBits,hPow,hQuot,hNorm,_⟩ := oracleLightNormalize_symbols prior suffix
  refine oracleCompilerTracked_sim S (allowed := oracleLightNormalizeAllowed prior.length) h ?_
    (oracleCompilerCallsFit_mono hWidth (oracleLightNormalize_fit _))
  intro p body hp hb
  change (decide (p = prior.length ∨ p = prior.length+1 ∨ p = prior.length+2 ∨ p = prior.length+3)) = true at hp
  rw [hProgram] at hb
  rcases of_decide_eq_true hp with rfl | rfl | rfl | rfl
  · rw [hBits,Option.some.injEq] at hb
    subst body
    exact oracleCompilerCallsFit_mono hWidth rfl
  · rw [hPow,Option.some.injEq] at hb
    subst body
    exact oracleCompilerCallsFit_mono hWidth rfl
  · rw [hQuot,Option.some.injEq] at hb
    subst body
    exact oracleCompilerCallsFit_mono hWidth rfl
  · rw [hNorm,Option.some.injEq] at hb
    subst body
    apply oracleCompilerCallsFit_mono hWidth
    simp [normalizePairedCountsBody,oracleCompilerCallsFit,oracleLightNormalizeAllowed]
    decide

/-- Verified bounded native execution with an initialized folded payload.
The signed numerator sum determines its exact modular counts. -/
theorem oracleLightNormalizeNative_ends
    {lim : Limits} {d fr lo hi powers scale : ℕ} {x : OracleInst}
    {μ₀ μ : ℕ → ℤ} {ready : Set ℤ} (prior suffix : Program)
    (hDepth : d+1 < lim.depth)
    (hScale : 0 < scale)
    (hScaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hDst : fr+x.len ≤ lim.space) (hLo : lo+x.len ≤ lim.space) (hHi : hi+x.len ≤ lim.space)
    (hPowers : powers+Nat.size x.s ≤ lim.space)
    (hSepLo : Apart fr x.len lo x.len) (hSepHi : Apart fr x.len hi x.len)
    (hSepP : Apart fr x.len powers (Nat.size x.s))
    (hPLo : Apart powers (Nat.size x.s) lo x.len) (hPHi : Apart powers (Nat.size x.s) hi x.len)
    (hPFr : fr ≤ powers) (hSpace : (lim.space : ℤ) ≤ lim.word) (hS : 0 < x.s)
    (hMax : (scale : ℤ)*(2 : ℤ)^Nat.size x.s ≤ lim.word) (hKept : Kept μ₀ μ fr)
    (hLiveLo : oracleLightDenseSpan ready lo x.len) (hLiveHi : oracleLightDenseSpan ready hi x.len) :
    let base := prior.length
    let P := prior ++ oracleLightNormalizeProcedures base ++ suffix
    let σ : State := ⟨frame [fr,lo,hi,x.len,(scale : ℤ),powers,x.s],μ⟩
    ∃ out t final, t ≤ prepareFoldedNormalizeTime x.len x.s ∧
      OracleNativeInitializedExec lim P d (oracleLightNormalizeNativeBody base) σ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro base P σ
  obtain ⟨hBits,hPow,hQuot,hNorm,he⟩ := oracleLightNormalize_symbols prior suffix
  obtain ⟨body,hCode,out,t,hRun,hTime,hPost⟩ :=
    prepareFoldedNormalizeScaled_meets he hBits hPow hNorm hQuot hDepth hScale hScaled hDst hLo hHi
      hPowers hSepLo hSepHi hSepP hPLo hPHi hPFr hSpace hS hMax hKept
  rw [he,Option.some.injEq] at hCode
  cases hCode
  have hPowWord : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) (show (1 : ℤ) ≤ scale by exact_mod_cast hScale)).trans hMax
  have hBitsWord : (Nat.size x.s : ℤ) ≤ lim.word := by omega
  obtain ⟨final,hTrack,hSpan⟩ := prepareFoldedNormalize_initialized (r := ready)
    hBits hPow hNorm hQuot hRun (by rfl) hBitsWord hPowWord (by change 0 ≤ (powers : ℤ); positivity)
    hLiveLo hLiveHi
  exact ⟨out,t,final,hTime,hTrack,hSpan,hPost⟩


/-- Append normalization directly after the fixed dense trial procedures.
Other native phases may still be linked after this block. -/
def oracleLightDenseSweepNormalizeProcedures : Program :=
  oracleLightDenseSweepProcedures ++ oracleLightNormalizeProcedures oracleLightDenseSweepProcedures.length

theorem oracleLightDenseSweepNormalize_entry (suffix : Program) :
    (oracleLightDenseSweepNormalizeProcedures ++ suffix)[34]? =
      some (oracleLightNormalizeNativeBody 30) := by
  exact (oracleLightNormalize_symbols oracleLightDenseSweepProcedures suffix).2.2.2.2

/-- Execute the compiled normalizer with the compiler's initialized
frame and preserve the addresses authenticated by the native result. -/
theorem oracleLightNormalize_compiled {W : ℕ} (S : Setting W)
    {prior suffix : Program} (hProgram : S.P = prior ++ oracleLightNormalizeProcedures prior.length ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d pos q t : ℕ} {σ out : State} {ready final tracked : Set ℤ} {mem : ℤ → BitVec W}
    (h : OracleNativeInitializedExec S.lim S.P d
      (oracleLightNormalizeNativeBody prior.length) σ out t ready final)
    (hStart : Start S d (oracleLightNormalizeNativeBody prior.length) σ pos q mem)
    (hFrame : OracleCompilerFrameInitialized S.toSizes q tracked)
    (hZero : cZERO ∈ tracked) (hNeg : cNEG ∈ tracked) (hInput : ready ⊆ tracked) :
    ∃ mem' steps tracked',
      Finished S (oracleLightNormalizeNativeBody prior.length) out t pos q mem mem' steps ∧
      OracleWordInitializationTrace S.code steps ⟨pos,mem⟩ tracked tracked' ∧
      tracked ⊆ tracked' ∧ final ⊆ tracked' :=
  oracleLightNormalize_tracked S hProgram hWidth h pos q mem tracked hStart hFrame hZero hNeg hInput

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepRecordPhase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

private theorem densePhysicalTables_kept
    {x : OracleInst} [NeZero x.p] {index k band fr : ℕ}
    {μ mem : ℕ → ℤ} (hx : x.toTriInst.Pre μ fr) (hKeep : Kept μ mem fr)
    (layout : OraclePackedLayout x index)
    (good : Finset (WalshBandBlock layout.middleBits k)) (right : Bool) :
    layout.physicalWalshCoefficientTable right mem good band =
      layout.physicalWalshCoefficientTable right μ good band := by
  unfold OraclePackedLayout.physicalWalshCoefficientTable
  apply congrArg walshTransformBand
  funext Q normal a middle
  unfold OraclePackedLayout.physicalWalshBand
  split
  next hQ =>
    let suffix : SelectorPhysicalSuffix good := (⟨Q,hQ⟩,normal,a)
    let decoded := layout.physicalBandDecode (selectorPhysicalBandWidth good) band
      ((selectorPhysicalSortedSuffixRank good) suffix).val
    have hDecoded : layout.physicalBandDecode (selectorPhysicalBandWidth good) band
        ((selectorPhysicalSortedSuffixRank good) suffix).val = decoded := rfl
    change layout.physicalBandSource right mem good (selectorPhysicalSortedSuffixRank good)
      band suffix middle = layout.physicalBandSource right μ good (selectorPhysicalSortedSuffixRank good)
      band suffix middle
    cases hm : layout.middleDecode middle with
    | none =>
      cases right <;> simp [OraclePackedLayout.physicalBandSource,fullFoldWalshLeftOperand,
        fullFoldWalshRightOperand,hm]
    | some t =>
      cases ho : decoded with
      | none =>
        cases right <;> simp [OraclePackedLayout.physicalBandSource,fullFoldWalshLeftOperand,
          fullFoldWalshRightOperand,hm,hDecoded,ho]
      | some r =>
        have ht : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
        have hr : r.1.val*x.n+t.1.val < x.n*x.n := calc
          _ < r.1.val*x.n+x.n := Nat.add_lt_add_left ht _
          _ = (r.1.val+1)*x.n := by rw [Nat.add_mul,Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ r.1.isLt
        have hBC := hKeep (x.bc+r.1.val*x.n+t.1.val) (by have := hx.belowBC; omega)
        have hAC := hKeep (x.ac+r.1.val*x.n+t.1.val) (by have := hx.belowAC; omega)
        cases right <;> simp [OraclePackedLayout.physicalBandSource,fullFoldWalshLeftOperand,
          fullFoldWalshRightOperand,hm,hDecoded,ho,oraclePackedLeft,oraclePackedRight,hBC,hAC]
        all_goals rfl
  next => rfl

/-- The record temporarily occupies the first cache cells. The reader
loads all arguments before either cache scan overwrites those cells. -/
def oracleLightDenseSweepRecordPhaseBody : Stmt :=
  .call 35 ((List.range 17).map v) 17 ;;
  .call 36 [v 0] 0

/-- Extend the dense and normalization prefix with the record writer,
reader and their composed entry. -/
def oracleLightDenseSweepRecordProcedures : Program :=
  oracleLightDenseSweepNormalizeProcedures ++
    [oracleLightDenseSweepRecordWriteBody,oracleLightDenseSweepRecordCallBody,
      oracleLightDenseSweepRecordPhaseBody]

theorem oracleLightDenseSweepRecordPhase_entry (suffix : Program) :
    (oracleLightDenseSweepRecordProcedures ++ suffix)[37]? =
      some oracleLightDenseSweepRecordPhaseBody := rfl

def oracleLightDenseSweepRecordPhaseTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  oracleLightDenseSweepRecordWriteTime+oracleLightDenseSweepRecordCallTime x hp good+22

def OracleLightDenseSweepRecordPhaseResult
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) {k cacheStart : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (μ : ℕ → ℤ) (ret : ℤ) (out : ℕ → ℤ) : Prop :=
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  ret = (g.count : ℤ) ∧
    (∀ (right : Bool) (block : Fin g.blocks) (band : Fin g.bands),
      WalshPhysicalBandTableLoaded out
        (walshDenseSweepBandBase g.arena.table g.blocks g.bands g.middleCap g.slices g.width
          (finTwoEquiv.symm right).val block.val band.val) good
        ((oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp).physicalWalshCoefficientTable
          right μ good band.val)) ∧
    Kept μ out cacheStart

theorem OracleLightDenseSweepRecordPhaseResult.of_kept
    {x : OracleInst} [NeZero x.p] {k cacheStart : ℕ} {μ mem out : ℕ → ℤ} {ret : ℤ}
    {hp : 0 < x.p} {good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)}
    (h : OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good mem ret out)
    (hPre : x.toTriInst.Pre μ cacheStart) (hKeep : Kept μ mem cacheStart) :
    OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ ret out := by
  unfold OracleLightDenseSweepRecordPhaseResult at h ⊢
  dsimp only at h ⊢
  refine ⟨h.1,?_,fun i hi => (h.2.2 i hi).trans (hKeep i hi)⟩
  intro right block band
  have hTable := densePhysicalTables_kept (x := x) (band := band.val) hPre hKeep
    (oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp) good right
  rw [← hTable]
  exact h.2.1 right block band

set_option maxHeartbeats 1800000 in
theorem oracleLightDenseSweepRecordPhase_initialized
    {lim : Limits} {d cacheStart k : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    ∃ out t final, t ≤ oracleLightDenseSweepRecordPhaseTime x hp good ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepRecordProcedures ++ suffix) d
        oracleLightDenseSweepRecordPhaseBody
        ⟨frame (oracleLightDenseSweepRecordWriteInputs cacheStart x hp good cacheStart),μ⟩
        out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ
        (out.loc 0) out.mem := by
  intro g
  let P := oracleLightDenseSweepRecordProcedures ++ suffix
  let inputs := oracleLightDenseSweepRecordWriteInputs cacheStart x hp good cacheStart
  let σ : State := ⟨frame inputs,μ⟩
  have hLimits := oracleLightPhysicalTrial_limits (bc := cacheStart) (ac := cacheStart+x.n*x.n)
    hp good hGood hFit hn hs hsn hpN hSpace hSpacePoly hWord
  have hRoom : cacheStart+28 ≤ lim.space := by
    have hLarge := Nat.pow_le_pow_left hn 13
    omega
  obtain ⟨written,tw,live,hwTime,hwRun,hwSpan,hwData,hwKeep⟩ :=
    oracleLightDenseSweepRecordWrite_run (P := P) (d := d+1) (ready := ready)
      (dst := cacheStart) hp good hRoom hSpace
      (oracleLightDenseSweepRecordWrite_fits hp good hGood (by omega) hs hSpace hLimits.room)
  have hKeep : Kept μ written.mem cacheStart := fun i hi => hwKeep i (Or.inl hi)
  let tail := oracleLightNormalizeProcedures oracleLightDenseSweepProcedures.length ++
      [oracleLightDenseSweepRecordWriteBody,oracleLightDenseSweepRecordCallBody,
        oracleLightDenseSweepRecordPhaseBody] ++ suffix
  have hProgram : oracleLightDenseSweepProcedures ++ tail = P := by
    simp only [P,tail,oracleLightDenseSweepRecordProcedures,oracleLightDenseSweepNormalizeProcedures,
      List.append_assoc]
  obtain ⟨result,tr,final,hrTime,hrRun,hrSpan,hrCount,hrTables,hrKeep⟩ :=
    oracleLightDenseSweepRecordCall_ends (d := d+1) (suffix := tail) (μ := written.mem)
      hn hs hsn hp hpN good hGood hFit (by omega) hSpace hSpacePoly hWord hRoom hwSpan
      (hPre.keep hKeep) hCachePre hwData
      (fun i hi hj => hwRun.keeps (hSourceBC i hi hj))
      (fun i hi hj => hwRun.keeps (hSourceAC i hi hj))
  rw [hProgram] at hrRun
  have hArgs : ((List.range 17).map v).map (·.val σ) = inputs := by rfl
  have hwCode : P[35]? = some oracleLightDenseSweepRecordWriteBody := rfl
  have hrCode : P[36]? = some oracleLightDenseSweepRecordCallBody := rfl
  change OracleNativeInitializedExec lim P (d+1) oracleLightDenseSweepRecordWriteBody
    ⟨frame inputs,μ⟩ written tw ready live at hwRun
  rw [← hArgs] at hwRun
  have hwCall := OracleNativeInitializedExec.call (x := 17)
    (σ := σ) (args := (List.range 17).map v)
    (by intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; trivial)
    (by intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; trivial)
    hwCode (by omega) hwRun
  have hrCall := OracleNativeInitializedExec.call (x := 0)
    (σ := ⟨Function.update σ.loc 17 (written.loc 0),written.mem⟩) (args := [v 0])
    (by intro e he; simp only [List.mem_singleton] at he; subst e; trivial)
    (by intro e he; simp only [List.mem_singleton] at he; subst e; trivial)
    hrCode (by omega) hrRun
  have hCount : g.count = 2*(g.blocks*(g.bands*(g.middleCap*g.slices))) := by
    unfold OracleLightDenseTrialGeometry.count
    ring
  have hArena : g.arena = walshDenseSweepArena g.start g.blocks g.bits g.encBits k
      (2*(g.blocks*(g.bands*(g.middleCap*g.slices)))*2^k) := by
    unfold OracleLightDenseTrialGeometry.arena
    rw [hCount]
    rfl
  unfold OracleLightDenseSweepRecordPhaseResult
  refine ⟨_,_,final,?_,.seq hwCall hrCall,?_,?_,?_,fun z hz => (hrKeep z hz).trans (hKeep z hz)⟩
  · unfold oracleLightDenseSweepRecordPhaseTime
    have hCost : (((List.range 17).map v).map Expr.cost).sum = 17 := by decide
    change (((List.range 17).map v).map Expr.cost).sum+2+tw+(1+2+tr) ≤ _
    omega
  · rw [hArena,hCount]
    exact hrSpan
  · rw [hCount]
    change result.loc 0 = ((2*(g.blocks*(g.bands*(g.middleCap*g.slices))) : ℕ) : ℤ)
    exact hrCount
  · rw [hArena]
    intro right block band
    have hTable := densePhysicalTables_kept (x := x) (band := band.val) hPre hKeep
      (oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp) good right
    rw [← hTable]
    exact hrTables right block band

/-- The fixed phase entry is a native procedure usable by the scalar
planner and later controllers. -/
theorem oracleLightDenseSweepRecordPhase_meets
    {lim : Limits} {d cacheStart k : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    : Meets lim (oracleLightDenseSweepRecordProcedures ++ suffix) 37 d
      (oracleLightDenseSweepRecordWriteInputs cacheStart x hp good cacheStart) μ
      (oracleLightDenseSweepRecordPhaseTime x hp good)
      (OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ) := by
  apply Meets.of_body (oracleLightDenseSweepRecordPhase_entry suffix)
  obtain ⟨out,t,_,hTime,hRun,_,hPost⟩ :=
    oracleLightDenseSweepRecordPhase_initialized (d := d) (suffix := suffix)
      (ready := Set.univ) μ hn hs hsn hp hpN good hGood hFit hDepth hSpace hSpacePoly hWord
      hPre hCachePre (fun _ _ _ => Set.mem_univ _) (fun _ _ _ => Set.mem_univ _)
  exact ⟨out,t,hRun.exec,hTime,hPost⟩

theorem oracleLightDenseSweepRecordPhase_width :
    oracleLightDenseSweepRecordPhaseBody.width ≤ 29 ∧
    ∀ b ∈ oracleLightDenseSweepRecordProcedures, b.width ≤ 29 := by
  refine ⟨by decide,?_⟩
  have h : (oracleLightDenseSweepRecordProcedures.all fun b => decide (b.width ≤ 29)) = true := by
    decide
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

theorem oracleLightDenseSweepRecordPhase_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightDenseSweepRecordProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightDenseSweepRecordProcedures ++ suffix) d
      oracleLightDenseSweepRecordPhaseBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightDenseSweepRecordPhaseBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightDenseSweepRecordProcedures.length)
  have hBodies : oracleLightDenseSweepRecordProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightDenseSweepRecordProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

theorem oracleLightDenseSweepRecordPhaseTime_saved (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p)
      (factors : List ℕ),
      x.n = n → ((x.U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A → 1 < x.p →
      x.s = fullFoldWitnessBlock n → x.p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let M := (oracleUnitPackedLayout x 0 hp).middleBits
      let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
      let good := selectorPhysicalGoodCatalog M k
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightDenseSweepRecordPhaseTime x hp good : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hBound⟩ := oracleLightDenseSweepRecordCallTime_saved cutoff gapBits hcut hgap C A hC hA
  let setup : ℝ := oracleLightDenseSweepRecordWriteTime+22
  have hSetup : 0 ≤ setup := by positivity
  refine ⟨K+setup,by positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1 : ℕ)] with n hBound hn
  intro x hp factors hx hU hPrime hS hProduct hLength hPool M k good phase rate
  have hTime := hBound x hp factors hx hU hPrime hS hProduct hLength hPool
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhase
  have hRateNonneg : 0 ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hPower : 1 ≤ (n : ℝ)^rate :=
    Real.one_le_rpow (by exact_mod_cast hn) hRateNonneg
  unfold oracleLightDenseSweepRecordPhaseTime
  push_cast
  dsimp only [setup] at *
  nlinarith only [hTime,mul_le_mul_of_nonneg_left hPower hSetup]

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPlanner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

theorem oracleLightDenseSweep_delta_eq (M : ℕ) :
    (10107*M ⌈/⌉ 1000)-M = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := by
  congr 1
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by decide : 0 < 1000)).2
    have h := Nat.le_ceil ((10107/1000 : ℝ)*(M : ℝ))
    have hc : (10107 : ℝ)*M ≤ 1000*(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℕ) := by linarith
    exact_mod_cast hc
  · apply Nat.ceil_le.mpr
    have h := le_smul_ceilDiv (a := 1000) (b := 10107*M) (by decide : 0 < (1000 : ℕ))
    change 10107*M ≤ 1000*(10107*M ⌈/⌉ 1000) at h
    have hc : (10107 : ℝ)*M ≤ 1000*((10107*M ⌈/⌉ 1000 : ℕ) : ℝ) := by exact_mod_cast h
    linarith only [hc]

/-- The witness's rounded aspect delta is produced from the native
middle-bit count, leaving memory untouched. -/
def oracleLightDenseSweepDeltaBody (pCount : ℕ) : Stmt :=
  .call pCount [k 10107 *' v 0,k 1000] 1 ;;
  .set 0 (v 1 -' v 0)

def oracleLightDenseSweepDeltaTime (M : ℕ) : ℕ :=
  walshRuntimeBlockCountTime (walshNativeBlockCount (10107*M) 1000)+15

theorem oracleLightDenseSweepDelta_meets
    {lim : Limits} {P : Program} {d entry pCount M : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hc : P[pCount]? = some walshRuntimeBlockCountBody)
    (hDepth : d < lim.depth)
    (hWord : ((10107*M : ℕ) : ℤ) ≤ lim.word)
    (hConst : (10107 : ℤ) ≤ lim.word) :
    Meets lim P entry d [M] μ (oracleLightDenseSweepDeltaTime M)
      (fun ret out => ret = ((⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M : ℕ) : ℤ) ∧ out = μ) := by
  let C := (10107*M ⌈/⌉ 1000)
  have hCount : walshNativeBlockCount (10107*M) 1000 = C := rfl
  have hLe : M ≤ C := by
    have h := le_smul_ceilDiv (a := 1000) (b := 10107*M) (by decide : 0 < (1000 : ℕ))
    change 10107*M ≤ 1000*C at h
    omega
  have hC : C ≤ 10107*M := (ceilDiv_le_iff_le_mul (by decide : 0 < 1000)).2 (by omega)
  have hCWord : (C : ℤ) ≤ lim.word := (by exact_mod_cast hC : (C : ℤ) ≤ (10107*M : ℕ)).trans hWord
  have hSub : (0 : ℤ) ≤ (C : ℤ)-M := by omega
  have hMul : (10107 : ℤ)*(M : ℤ) ≤ lim.word := by exact_mod_cast hWord
  apply Meets.of_body he
  unfold oracleLightDenseSweepDeltaBody oracleLightDenseSweepDeltaTime
  have hCall := walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hc
    (by decide : 0 < (1000 : ℕ)) hWord (by omega)
  light_call hCall using Nat.cast_mul with ret out hResult
  obtain ⟨hRet,hMem⟩ := hResult
  rw [hCount] at hRet
  light_set (((C-M : ℕ) : ℤ)) using hRet,Nat.cast_sub hLe
  refine ⟨?_,hMem⟩
  simpa [frame,setLocal,C] using oracleLightDenseSweep_delta_eq M


theorem oracleLightDenseSweepDivBits_size {n : ℕ} (hn : 0 < n) :
    walshDenseUnitDivBits n = n.size := by
  apply Nat.le_antisymm
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn.ne'))
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)

/-- Compute the scalar writer geometry from the physical side, native
middle dimension and catalog cardinality. All calls before the final
writer use registers only. -/
def oracleLightDenseSweepPlannerPrefixBody (pDelta pPower pCount pBits : ℕ) : Stmt :=
  .call pDelta [v 8] 10 ;;
  .call pPower [k 2,v 10] 11 ;;
  .call pPower [k 4,v 8] 12 ;;
  .call pCount [v 1,v 2] 13 ;;
  .set 14 (v 9 *' v 11) ;;
  .set 15 (v 14 *' v 11) ;;
  .call pCount [v 1 *' v 7,v 15] 16 ;;
  .call pPower [v 1,k 11] 17 ;;
  .call pBits [v 17] 18 ;;
  .call pBits [v 1] 19 ;;
  .skip

def oracleLightDenseSweepPlannerTailArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 13,v 14,v 12,v 16,v 18,v 19,v 10,v 11,v 15]

def oracleLightDenseSweepPlannerBody (pDelta pPower pCount pBits pTail : ℕ) : Stmt :=
  oracleLightDenseSweepPlannerPrefixBody pDelta pPower pCount pBits ;;
  .call pTail oracleLightDenseSweepPlannerTailArgs 0

def oracleLightDenseSweepPlannerInputs (dst : ℕ) (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,oracleUnitSide x.p,
    (oracleUnitPackedLayout x 0 hp).middleBits,good.card]

def oracleLightDenseSweepPlannerPrefixTime (n M k blocks bands : ℕ) : ℕ :=
  oracleLightDenseSweepDeltaTime M + (20*k+15) + (20*M+15) +
    walshRuntimeBlockCountTime blocks + walshRuntimeBlockCountTime bands +
    (20*11+15) + blockBitsTime (n^11) + blockBitsTime n +
    100

set_option maxHeartbeats 2600000 in
/-- The planner emits the very same argument record accepted by the
verified call. Only the catalog cardinality is supplied externally. -/
theorem oracleLightDenseSweepPlannerPrefix_ends
    {lim : Limits} {P : Program} {d pDelta pPower pCount pBits dst cacheStart : ℕ}
    {x : OracleInst} {μ : ℕ → ℤ} (hp : 0 < x.p) (hn : 0 < x.n) (hs : 0 < x.s)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hPower : P[pPower]? = some fullFoldPowerBody)
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody)
    (hDepth : d+1 < lim.depth)
    (hConst : (10107 : ℤ) ≤ lim.word)
    (hSWord : (x.s : ℤ) ≤ lim.word)
    (hAxisWord : ((x.n*oracleUnitSide x.p : ℕ) : ℤ) ≤ lim.word)
    (hDecodeWord : (2 : ℤ)^(x.n^11).size ≤ lim.word)
    (hEncWord : (2 : ℤ)^x.n.size ≤ lim.word) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    ((10107*M : ℕ) : ℤ) ≤ lim.word →
    ((4^M : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d (oracleLightDenseSweepPlannerPrefixBody pDelta pPower pCount pBits)
      ⟨frame (oracleLightDenseSweepPlannerInputs dst x hp good cacheStart),μ⟩
      (oracleLightDenseSweepPlannerPrefixTime x.n M k blocks bands)
      (fun out => out.mem = μ ∧ oracleLightDenseSweepPlannerTailArgs.map (·.val out) =
        oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart) := by
  intro M k blocks bands hMWord hMidWord
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  let width := 2^k
  let slices := good.card*width
  let bandWidth := selectorPhysicalBandWidth good
  let side := oracleUnitSide x.p
  let target := x.n^11
  have hMidGeom : g.middleCap = 4^M := by
    change 2^M*2^M = 4^M
    rw [← mul_pow]
    rfl
  have hEncBits : g.encBits = x.n.size := oracleLightDenseSweepDivBits_size hn
  have hDecBits : g.bits = target.size := oracleLightDenseSweepDivBits_size (pow_pos hn _)
  have hWidthPos : 0 < width := by dsimp [width]; positivity
  have hSlicesPos : 0 < slices := Nat.mul_pos (Finset.card_pos.mpr hGood) hWidthPos
  have hBandEq : slices*width = bandWidth := by
    dsimp [slices,width,bandWidth,selectorPhysicalBandWidth]
    rw [mul_assoc,← mul_pow]
    rfl
  have hBandPos : 0 < bandWidth := by rw [← hBandEq]; positivity
  have hWidthBound : width ≤ bandWidth := by
    rw [← hBandEq]
    exact Nat.le_mul_of_pos_left _ hSlicesPos
  have hSlicesBound : slices ≤ bandWidth := by
    rw [← hBandEq]
    exact Nat.le_mul_of_pos_right _ hWidthPos
  have hBandW : (bandWidth : ℤ) ≤ lim.word := (by exact_mod_cast hFit : (bandWidth : ℤ) ≤
      (x.n*oracleUnitSide x.p : ℕ)).trans hAxisWord
  have hWidthW : (width : ℤ) ≤ lim.word := (by exact_mod_cast hWidthBound : (width : ℤ) ≤ bandWidth).trans hBandW
  have hSliceW : (slices : ℤ) ≤ lim.word := (by exact_mod_cast hSlicesBound : (slices : ℤ) ≤ bandWidth).trans hBandW
  have hkW : (k : ℤ) ≤ lim.word := by
    have h : k ≤ width := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact (by exact_mod_cast h : (k : ℤ) ≤ width).trans hWidthW
  have hMW : (M : ℤ) ≤ lim.word := by
    have h : M ≤ 4^M := (Nat.lt_pow_self (by decide : 1 < 4)).le
    exact (by exact_mod_cast h : (M : ℤ) ≤ (4^M : ℕ)).trans hMidWord
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right x.n (oracleUnitSide_bounds hp).1
    exact (by exact_mod_cast h : (x.n : ℤ) ≤ (x.n*oracleUnitSide x.p : ℕ)).trans hAxisWord
  have hTargetWord : (target : ℤ) ≤ lim.word := by
    have h : (target : ℤ) ≤ (2 : ℤ)^target.size := by exact_mod_cast (Nat.lt_size_self target).le
    exact h.trans hDecodeWord
  have hTargetBitsWord : (target.size : ℤ) ≤ lim.word := by
    have h : (target.size : ℤ) ≤ (2 : ℤ)^target.size := by
      exact_mod_cast (Nat.lt_pow_self (n := target.size) (by decide : 1 < 2)).le
    exact h.trans hDecodeWord
  have hEncoderBitsWord : (x.n.size : ℤ) ≤ lim.word := by
    have h : (x.n.size : ℤ) ≤ (2 : ℤ)^x.n.size := by
      exact_mod_cast (Nat.lt_pow_self (n := x.n.size) (by decide : 1 < 2)).le
    exact h.trans hEncWord
  have hSliceMul : (good.card : ℤ)*(width : ℤ) ≤ lim.word := by exact_mod_cast hSliceW
  have hBandMul : (slices : ℤ)*(width : ℤ) ≤ lim.word := by
    rw [← Nat.cast_mul,hBandEq]
    exact hBandW
  have hWCast : ((width : ℕ) : ℤ) = (2 : ℤ)^k := by simp [width]
  have hSliceMul' : (good.card : ℤ)*(2 : ℤ)^k ≤ lim.word := hWCast ▸ hSliceMul
  have hSlice0 : 0 ≤ (good.card : ℤ)*(2 : ℤ)^k := by positivity
  have hBandMul' : (slices : ℤ)*(2 : ℤ)^k ≤ lim.word := hWCast ▸ hBandMul
  have hBand0 : 0 ≤ (slices : ℤ)*(2 : ℤ)^k := by positivity
  have hAxis0 : 0 ≤ (x.n : ℤ)*(side : ℤ) := by positivity
  have hAxisMul : (x.n : ℤ)*(side : ℤ) ≤ lim.word := by exact_mod_cast hAxisWord
  have hCallK := oracleLightDenseSweepDelta_meets (d := d+1) (μ := μ) hDelta hCount
    (by omega) hMWord hConst
  unfold oracleLightDenseSweepPlannerPrefixBody oracleLightDenseSweepPlannerPrefixTime oracleLightDenseSweepPlannerInputs
  light_call hCallK with ret mem hPost
  obtain ⟨hRet,hSamehPost⟩ := hPost
  subst mem
  have hCallW := fullFoldPower_meets (d := d+1) (μ := μ) hPower
    (by decide : 1 ≤ (2 : ℕ)) hWidthW hkW
  light_call hCallW using hRet with retW mem hPostW
  obtain ⟨hRetW,hSamehPostW⟩ := hPostW
  subst mem
  have hCallM := fullFoldPower_meets (d := d+1) (μ := μ) hPower
    (by decide : 1 ≤ (4 : ℕ)) hMidWord hMW
  light_call hCallM with retM mem hPostM
  obtain ⟨hRetM,hSamehPostM⟩ := hPostM
  subst mem
  unfold blocks bands
  have hCallBlocks := walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hCount hs hNW hSWord
  light_call hCallBlocks using blocks with retB mem hPostB
  obtain ⟨hRetB,hSamehPostB⟩ := hPostB
  subst mem
  light_set (slices : ℤ) using hRetW,Nat.cast_mul,slices,width
  light_set (bandWidth : ℤ) using ← hBandEq,Nat.cast_mul,hRetW,width
  have hBandsEq : selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good) =
      walshNativeBlockCount (x.n*oracleUnitSide x.p) bandWidth := rfl
  rw [hBandsEq]
  have hCallBands := walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hCount hBandPos hAxisWord hBandW
  light_call hCallBands using Nat.cast_mul,side,bands,bandWidth,selectorPhysicalBandCount,walshNativeBlockCount,Nat.ceilDiv_eq_add_pred_div with retBands mem hPostBands
  obtain ⟨hRetBands,hSamehPostBands⟩ := hPostBands
  subst mem
  have hCallV := fullFoldPower_meets (d := d+1) (μ := μ) hPower hn hTargetWord (by omega : (11 : ℤ) ≤ lim.word)
  light_call hCallV with retV mem hPostV
  obtain ⟨hRetV,hSamehPostV⟩ := hPostV
  subst mem
  have hCallDec := blockBits_meets (d := d+1) (μ := μ) hBits hDecodeWord hTargetBitsWord
  light_call hCallDec using hRetV with retDec mem hPostDec
  obtain ⟨hRetDec,hSamehPostDec⟩ := hPostDec
  subst mem
  have hCallEnc := blockBits_meets (d := d+1) (μ := μ) hBits hEncWord hEncoderBitsWord
  light_call hCallEnc with retEnc mem hPostEnc
  obtain ⟨hRetEnc,hSamehPostEnc⟩ := hPostEnc
  subst mem
  have hWriterArgs : oracleLightDenseSweepRecordWriteInputs dst x hp good cacheStart =
      [(dst : ℤ),x.n,x.s,x.p,x.bc,x.ac,cacheStart,side,blocks,slices,((4^M : ℕ) : ℤ),bands,
        target.size,x.n.size,k,width,bandWidth] := by
    change [(dst : ℤ),x.n,x.s,x.p,x.bc,x.ac,cacheStart,g.digitSide,g.blocks,g.slices,g.middleCap,g.bands,
      g.bits,g.encBits,k,g.width,g.bandWidth] = _
    rw [hMidGeom,hEncBits,hDecBits]
    rfl
  refine ⟨rfl,?_⟩
  rw [hWriterArgs]
  simp [oracleLightDenseSweepPlannerTailArgs,Expr.val,frame,setLocal,hRet,hRetW,hRetM,hRetB,
    hRetBands,hRetDec,hRetEnc,k,M,blocks,bands,hBandsEq,target,side,width,bandWidth]

def oracleLightDenseSweepPlannerTime (n M k blocks bands tailTime : ℕ) : ℕ :=
  oracleLightDenseSweepPlannerPrefixTime n M k blocks bands+tailTime+19

def oracleLightDenseSweepLinkedPlannerBody : Stmt :=
  oracleLightDenseSweepPlannerBody 40 38 2 39 37

def oracleLightDenseSweepPlannerSuffix : Program :=
  [fullFoldPowerBody,blockBitsBody,oracleLightDenseSweepDeltaBody 2,oracleLightDenseSweepLinkedPlannerBody]

def oracleLightDenseSweepPlannerProcedures : Program :=
  oracleLightDenseSweepRecordProcedures ++ oracleLightDenseSweepPlannerSuffix

private theorem oracleLightDenseSweepPlannerPrefix_initialized
    {lim : Limits} {d t : ℕ} {σ out : State} {ready : Set ℤ} {suffix : Program}
    (h : Exec lim (oracleLightDenseSweepPlannerProcedures ++ suffix) d
      (oracleLightDenseSweepPlannerPrefixBody 40 38 2 39) σ out t) :
    ∃ live, OracleNativeInitializedExec lim (oracleLightDenseSweepPlannerProcedures ++ suffix) d
      (oracleLightDenseSweepPlannerPrefixBody 40 38 2 39) σ out t ready live := by
  let allowed (p : ℕ) := decide (p = 40 ∨ p = 38 ∨ p = 2 ∨ p = 39)
  refine oracleNativeInitializedExec_of_noHeapReads h (allowed := allowed) ?_ (by decide) ready
  intro p body hp hc
  rcases of_decide_eq_true hp with rfl|rfl|rfl|rfl <;>
    rw [show (oracleLightDenseSweepPlannerProcedures ++ suffix)[_]? = some _ from rfl,
      Option.some.injEq] at hc <;> subst body <;> decide

set_option maxHeartbeats 1700000 in
/-- The linked scalar planner runs using locals and supplies the exact
record-phase ABI. Its final call produces the physical coefficient table. -/
theorem oracleLightDenseSweepLinkedPlanner_initialized
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hConst : (10107 : ℤ) ≤ lim.word)
    (hSWord : (x.s : ℤ) ≤ lim.word)
    (hAxisWord : ((x.n*oracleUnitSide x.p : ℕ) : ℤ) ≤ lim.word)
    (hDecodeWord : (2 : ℤ)^(x.n^11).size ≤ lim.word)
    (hEncWord : (2 : ℤ)^x.n.size ≤ lim.word)
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    ((10107*M : ℕ) : ℤ) ≤ lim.word →
    ((4^M : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ oracleLightDenseSweepPlannerTime x.n M k blocks bands
        (oracleLightDenseSweepRecordPhaseTime x hp good) ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepPlannerProcedures ++ suffix) d
        oracleLightDenseSweepLinkedPlannerBody
        ⟨frame (oracleLightDenseSweepPlannerInputs cacheStart x hp good cacheStart),μ⟩
        out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ (out.loc 0) out.mem := by
  intro M k blocks bands g hMWord hMidWord
  let P := oracleLightDenseSweepPlannerProcedures ++ suffix
  have hPrefix := oracleLightDenseSweepPlannerPrefix_ends (P := P) (d := d)
    (dst := cacheStart) (cacheStart := cacheStart) (μ := μ) hp (by omega) hs good hGood hFit
    (pDelta := 40) (pPower := 38) (pCount := 2) (pBits := 39)
    rfl rfl rfl rfl (by omega) hConst hSWord hAxisWord hDecodeWord hEncWord hMWord hMidWord
  obtain ⟨mid,tp,hExec,hTp,hMem,hArgs⟩ := hPrefix
  obtain ⟨live,hInit⟩ := oracleLightDenseSweepPlannerPrefix_initialized (ready := ready) hExec
  obtain ⟨out,tt,final,hTt,hTail,hSpan,hPost⟩ :=
    oracleLightDenseSweepRecordPhase_initialized (d := d+1) (suffix := oracleLightDenseSweepPlannerSuffix ++ suffix)
      (ready := live) μ hn hs hsn hp hpN good hGood hFit (by omega) hSpace hSpacePoly hWord
      hPre hCachePre (fun i hi hj => hInit.keeps (hSourceBC i hi hj))
      (fun i hi hj => hInit.keeps (hSourceAC i hi hj))
  have hProgram : oracleLightDenseSweepRecordProcedures ++ (oracleLightDenseSweepPlannerSuffix ++ suffix) = P := by
    simp only [P,oracleLightDenseSweepPlannerProcedures,List.append_assoc]
  have hTail' : OracleNativeInitializedExec lim P (d+1) oracleLightDenseSweepRecordPhaseBody
      ⟨frame (oracleLightDenseSweepPlannerTailArgs.map (·.val mid)),mid.mem⟩ out tt live final := by
    rwa [hArgs,hMem,← hProgram]
  have hLink : P[37]? = some oracleLightDenseSweepRecordPhaseBody := rfl
  have hSafe : ∀ e ∈ oracleLightDenseSweepPlannerTailArgs, e.Safe lim mid := by
    intro e he
    simp only [oracleLightDenseSweepPlannerTailArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  have hCall := OracleNativeInitializedExec.call (x := 0) hSafe
    (oracleLightDenseTrialRegisterArgs (by decide : oracleLightDenseSweepPlannerTailArgs.all
      oracleNativeRegisterExpr = true) mid _) hLink (by omega : d < lim.depth) hTail'
  refine ⟨_,tp+(_+2+tt),final,?_,.seq hInit hCall,hSpan,?_⟩
  · change tp+(17+2+tt) ≤ oracleLightDenseSweepPlannerTime x.n M k blocks bands
        (oracleLightDenseSweepRecordPhaseTime x hp good)
    unfold oracleLightDenseSweepPlannerTime
    change tp ≤ oracleLightDenseSweepPlannerPrefixTime x.n M k blocks bands at hTp
    omega
  · simpa only [Function.update_self] using hPost

/-- Scalar planning and its linked dense trial use the same compiler
frame as the record phase. -/
theorem oracleLightDenseSweepLinkedPlanner_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightDenseSweepPlannerProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightDenseSweepPlannerProcedures ++ suffix) d
      oracleLightDenseSweepLinkedPlannerBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightDenseSweepLinkedPlannerBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightDenseSweepPlannerProcedures.length)
  have hBodies : oracleLightDenseSweepPlannerProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightDenseSweepPlannerProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPackedPlanner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Use the existing native packing output for the physical side and
middle dimension. The catalog stage supplies one scalar cardinality. -/
def oracleLightDenseSweepPackedPlannerBody : Stmt :=
  .call 3 [v 1,v 2,v 3,v 6] 8 ;;
  .call 41 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 8,M (v 6 +' k 6),v 7] 0

def oracleLightDenseSweepPackedPlannerProcedures : Program :=
  oracleLightDenseSweepPlannerProcedures ++ [oracleLightDenseSweepPackedPlannerBody]

def oracleLightDenseSweepPackedPlannerInputs (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) (cacheStart : ℕ) :
    List ℤ :=
  [cacheStart,x.n,x.s,x.p,x.bc,x.ac,cacheStart,good.card]

def oracleLightDenseSweepPackedPlannerTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let blocks := walshNativeBlockCount x.n x.s
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
  walshRuntimeShapeTime x.n x.s x.p+walshRuntimeBlockCountTime blocks+50+
    oracleLightDenseSweepPlannerTime x.n M k blocks bands
      (oracleLightDenseSweepRecordPhaseTime x hp good)+21

set_option maxHeartbeats 2300000 in
/-- The packed planner authenticates side and middle-bit inputs from
native packing, and consumes only the supplied catalog cardinality. -/
theorem oracleLightDenseSweepPackedPlanner_initialized
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+13 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hConst : (10107 : ℤ) ≤ lim.word)
    (hSWord : (x.s : ℤ) ≤ lim.word)
    (hAxisWord : ((x.n*oracleUnitSide x.p : ℕ) : ℤ) ≤ lim.word)
    (hDecodeWord : (2 : ℤ)^(x.n^11).size ≤ lim.word)
    (hEncWord : (2 : ℤ)^x.n.size ≤ lim.word)
    (hSideWord : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hOuterWord : ((2^(oracleUnitPackedLayout x 0 hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    ((10107*M : ℕ) : ℤ) ≤ lim.word →
    ((4^M : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ oracleLightDenseSweepPackedPlannerTime x hp good ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepPackedPlannerProcedures ++ suffix) d
        oracleLightDenseSweepPackedPlannerBody
        ⟨frame (oracleLightDenseSweepPackedPlannerInputs x hp good cacheStart),μ⟩ out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
        OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ
          (out.loc 0) out.mem := by
  intro M g hMWord hMidWord
  let P := oracleLightDenseSweepPackedPlannerProcedures ++ suffix
  let input : State := ⟨frame (oracleLightDenseSweepPackedPlannerInputs x hp good cacheStart),μ⟩
  have hPackRoom : cacheStart+10 ≤ lim.space := by
    have hN := Nat.pow_le_pow_left hn 13
    omega
  have hNW : (x.n : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right x.n (oracleUnitSide_bounds hp).1
    exact (by exact_mod_cast h : (x.n : ℤ) ≤ (x.n*oracleUnitSide x.p : ℕ)).trans hAxisWord
  have hCodePack : P[3]? = some (walshRuntimeTrialPackingBody 1 2) := rfl
  have hCodeShape : P[1]? = some (walshRuntimeShapeBody 0) := rfl
  have hCodeLog : P[0]? = some walshPackingLogBody := rfl
  have hCodeCount : P[2]? = some walshRuntimeBlockCountBody := rfl
  have hPacking := walshRuntimeTrialPacking_meets (d := d+1) (index := 0) (μ := μ)
    hp hCodePack hCodeShape hCodeCount hCodeLog (by omega) hSpace hPackRoom
    hs hNW hSWord hSideWord hOuterWord hMidWord
  obtain ⟨body,hBody,packed,tp,hPack,hTp,hSide,_,_,_,_,hMiddle,_,hPackFrame⟩ := hPacking
  rw [hCodePack,Option.some.injEq] at hBody
  cases hBody
  let allowed (p : ℕ) := decide (p < 4)
  have hCodes (p : ℕ) (body : Stmt) (hp : allowed p = true) (h : P[p]? = some body) :
      oracleNativeNoHeapReads allowed body = true := by
    have hp' : p < 4 := of_decide_eq_true hp
    interval_cases p <;> rw [show P[_]? = some _ from rfl,Option.some.injEq] at h <;> subst body <;> decide
  obtain ⟨live,hPackTrack⟩ := oracleNativeInitializedExec_of_noHeapReads hPack hCodes (by decide) ready
  have hPackedReady := oraclePackingBody_written hCodeShape hCodeLog hPackTrack 6 (by decide)
  have hKeep : Kept μ packed.mem cacheStart := fun i hi => hPackFrame i (Or.inl hi)
  have hCall1Args : ([v 1,v 2,v 3,v 6] : List Expr).map (·.val input) =
      [x.n,x.s,x.p,cacheStart] := rfl
  let mid : State := ⟨Function.update input.loc 8 (packed.loc 0),packed.mem⟩
  have hPackCall := OracleNativeInitializedExec.call (P := P) (x := 8)
    (σ := input) (args := [v 1,v 2,v 3,v 6])
    (by intro e he; simp only [List.mem_cons,List.not_mem_nil,or_false] at he;
        rcases he with rfl|rfl|rfl|rfl <;> trivial)
    (oracleLightDenseTrialRegisterArgs (by decide) input ready)
    hCodePack (by omega : d < lim.depth) (by rwa [hCall1Args])
  have hProgram : oracleLightDenseSweepPlannerProcedures ++ ([oracleLightDenseSweepPackedPlannerBody] ++ suffix) = P := by
    simp only [P,oracleLightDenseSweepPackedPlannerProcedures,List.append_assoc]
  obtain ⟨out,tt,final,hTt,hTail,hSpan,hPost⟩ :=
    oracleLightDenseSweepLinkedPlanner_initialized (d := d+1)
      (suffix := [oracleLightDenseSweepPackedPlannerBody] ++ suffix) (ready := live) packed.mem
      hn hs hsn hp hpN good hGood hFit (by omega) hSpace hSpacePoly hWord
      (hPre.keep hKeep) hCachePre hConst hSWord hAxisWord hDecodeWord hEncWord
      (fun i hi hj => hPackTrack.keeps (hSourceBC i hi hj))
      (fun i hi hj => hPackTrack.keeps (hSourceAC i hi hj)) hMWord hMidWord
  let args : List Expr := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 8,Light.M (v 6 +' k 6),v 7]
  have hAddr : ((cacheStart : ℤ)+6).toNat = cacheStart+6 := by omega
  have hCallArgs : args.map (·.val mid) =
      oracleLightDenseSweepPlannerInputs cacheStart x hp good cacheStart := by
    simp [args,mid,input,oracleLightDenseSweepPackedPlannerInputs,oracleLightDenseSweepPlannerInputs,
      Expr.val,Op.eval,frame,hAddr,hSide,hMiddle,oracleUnitPackedLayout]
  have hSafe : ∀ e ∈ args, e.Safe lim mid := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try trivial
    have hNonneg : 0 ≤ (cacheStart : ℤ)+6 := by omega
    simp [Expr.Safe,Limits.Addr,Expr.val,Op.eval,mid,input,oracleLightDenseSweepPackedPlannerInputs,frame,abs_of_nonneg hNonneg]
    omega
  have hReads : ∀ e ∈ args, OracleNativeExpressionReads mid live e := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try trivial
  have hLink : P[41]? = some oracleLightDenseSweepLinkedPlannerBody := rfl
  have hTailCall := OracleNativeInitializedExec.call (x := 0) hSafe hReads hLink
    (by omega : d < lim.depth) (by rwa [hCallArgs,← hProgram])
  refine ⟨_,_ ,final,?_,.seq hPackCall hTailCall,hSpan,?_⟩
  · change 6+tp+(15+tt) ≤ oracleLightDenseSweepPackedPlannerTime x hp good
    dsimp only [oracleLightDenseSweepPackedPlannerTime]
    omega
  · simpa only [Function.update_self] using (hPost.of_kept hPre hKeep)

end APSPResearch

end

/-! ### merged from `OracleLightPackedRequestProgram` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- Link the packed request input after the dense sweep planner. The
request scan shares the prefix's quotient, remainder, and power code. -/
def oracleLightPackedRequestProcedures : Program :=
  oracleLightDenseSweepPackedPlannerProcedures ++
    [oracleRequestKernelBody 4 7,oracleRequestTableBody 43,oraclePackedInputBody 9 44]

theorem oracleLightPackedRequest_entry (suffix : Program) :
    (oracleLightPackedRequestProcedures ++ suffix)[45]? = some (oraclePackedInputBody 9 44) := rfl

set_option maxHeartbeats 1000000 in
theorem oracleLightPackedRequest_ends
    {lim : Limits} {d fr side bits : ℕ} {x : OracleInst}
    {μ : ℕ → ℤ} {ready : Set ℤ} {suffix : Program}
    (hDepth : d+2 < lim.depth)
    (hPre : foldedScratchOracleTask.Pre x μ fr)
    (hFirst : Emod.Pre lim x.p x.U (fr+x.n*x.n+x.n*x.n+bits))
    (hSecond : Emod.Pre lim side x.p (fr+x.n*x.n+x.n*x.n+bits))
    (hFit : x.p ≤ side*2^bits)
    (hWord : (side : ℤ)*((x.n : ℤ)+(2 : ℤ)^bits) ≤ lim.word)
    (hAB : oracleLightDenseSpan ready x.ab ((x.n*x.n : ℕ) : ℤ)) :
    let args := foldedScratchOracleTask.args x ++ [(fr : ℤ),side,bits]
    let right := fr+x.n*x.n
    let powers := right+x.n*x.n
    ∃ out t final, t ≤ oraclePackedInputTime x.n x.U x.p bits ∧
      OracleNativeInitializedExec lim (oracleLightPackedRequestProcedures ++ suffix) d
        (oraclePackedInputBody 9 44) ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final right ((x.n*x.n : ℕ) : ℤ) ∧
      oracleLightDenseSpan final powers bits ∧
      OracleRequestTablePrefix μ out.mem x.ab fr right x.p side x.n fr (x.n*x.n) ∧
      Seg out.mem powers (powList 2 bits) ∧ Kept μ out.mem fr := by
  intro args right powers
  let P := oracleLightPackedRequestProcedures ++ suffix
  have hEntry : P[45]? = some (oraclePackedInputBody 9 44) := oracleLightPackedRequest_entry suffix
  have hp : P[9]? = some powTableBody := rfl
  have ht : P[44]? = some (oracleRequestTableBody 43) := rfl
  have hk : P[43]? = some (oracleRequestKernelBody 4 7) := rfl
  have hm : P[4]? = some emodBody := rfl
  have hq : P[7]? = some exactQuotientBody := rfl
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ :=
    oraclePackedInput_meets hEntry hp ht hk hm hq hDepth hPre hFirst hSecond hFit hWord
  rw [hEntry,Option.some.injEq] at hBody
  cases hBody
  have hn : 0 < x.n := by have := hPre.1.n_pos; omega
  have hnZ : (0 : ℤ) < x.n := by exact_mod_cast hn
  obtain ⟨final,hRun,hLeft,hRight,hPowers⟩ :=
    oracleLightPackedInput_initialized (ready := ready) hp ht hk hm hq hExec
      (by exact hnZ) (by change (0 : ℤ) ≤ fr; positivity)
      (by change (0 : ℤ) ≤ bits; positivity)
      (by change oracleLightDenseSpan ready (x.ab : ℤ) ((x.n : ℤ)*x.n); simpa only [Nat.cast_mul] using hAB)
  refine ⟨out,t,final,hTime,hRun,?_,?_,?_,hPost⟩
  · change oracleLightDenseSpan final (fr : ℤ) ((x.n : ℤ)*x.n) at hLeft
    simpa only [Nat.cast_mul] using hLeft
  · change oracleLightDenseSpan final ((fr : ℤ)+(x.n : ℤ)*x.n) ((x.n : ℤ)*x.n) at hRight
    simpa only [right,Nat.cast_add,Nat.cast_mul] using hRight
  · change oracleLightDenseSpan final ((fr : ℤ)+(x.n : ℤ)*x.n+(x.n : ℤ)*x.n) (bits : ℤ) at hPowers
    simpa only [powers,right,Nat.cast_add,Nat.cast_mul] using hPowers

theorem oracleLightPackedRequest_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightPackedRequestProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightPackedRequestProcedures ++ suffix) d
      (oraclePackedInputBody 9 44) σ out t ready final) :
    OracleCompilerTrackedSimulates S d (oraclePackedInputBody 9 44) σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightPackedRequestProcedures.length)
  have hBodies : oracleLightPackedRequestProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightPackedRequestProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

/-- Charge request preparation through the existing logarithmic residue
budget. The quotient scans and power table use at most logarithmically
many bits per request. -/
theorem oracleLightPackedRequestTime_le
    {n U p bits : ℕ} (hn : 1 ≤ n) (hBits : bits ≤ 3*(Nat.log 2 (n+1)+1)) :
    oraclePackedInputTime n U p bits ≤
      (walshTrialCacheTime n U+40)+(walshTrialCacheTime n p+40)+2*(walshTrialCacheTime n n+40) := by
  have hN : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  have hSq : 1 ≤ n*n := hn.trans hN
  have hBitScaled := Nat.mul_le_mul_left (n*n) hBits
  have hBitSmall : bits ≤ n*n*bits := Nat.le_mul_of_pos_left _ (by omega)
  simp only [walshTrialCacheTime_exact]
  unfold oraclePackedInputTime oracleRequestTableTime oracleRequestTableStepTime exactQuotientTime powTableTime
  nlinarith only [hN,hSq,hBitScaled,hBitSmall]

theorem oracleLightPackedRequestTime_polynomial_weights
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n U p bits : ℕ, 1 ≤ n → p ≤ n^2 →
      bits ≤ 3*(Nat.log 2 (n+1)+1) →
      ((U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A →
      (oraclePackedInputTime n U p bits : ℝ) ≤ K*(n : ℝ)^(21/10 : ℝ) := by
  obtain ⟨Ku,hKu,hu⟩ := walshTrialCacheTime_polynomial_weights C A hC hA
  obtain ⟨Kp,hKp,hp⟩ := walshTrialCacheTime_polynomial_weights 2 2 (by norm_num) (by norm_num)
  obtain ⟨Kn,hKn,hn'⟩ := walshTrialCacheTime_polynomial_weights 2 1 (by norm_num) (by norm_num)
  refine ⟨Ku+Kp+2*Kn,by positivity,?_⟩
  intro n U p bits hn hpN hBits hU
  have hN2 : 1 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn 2
  have hP : ((p+1 : ℕ) : ℝ) ≤ 2*(n : ℝ)^(2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast (show p+1 ≤ 2*n^2 by omega)
  have hNN : ((n+1 : ℕ) : ℝ) ≤ 2*(n : ℝ)^(1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (show n+1 ≤ 2*n by omega)
  have h := (show (oraclePackedInputTime n U p bits : ℝ) ≤
      (((walshTrialCacheTime n U+40)+(walshTrialCacheTime n p+40)+2*(walshTrialCacheTime n n+40) : ℕ) : ℝ)
      by exact_mod_cast oracleLightPackedRequestTime_le hn hBits)
  push_cast at h
  have h1 := hu n U hn hU
  have h2 := hp n p hn hP
  have h3 := hn' n n hn hNN
  push_cast at h1 h2 h3
  nlinarith only [h,h1,h2,h3]

end APSPResearch

end

/-! ### merged from `OracleLightDenseSweepPlannerRate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

private theorem densePlanner_side_le {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n^2) :
    oracleUnitSide p ≤ 2*n := by
  by_contra! h
  have hs := (oracleUnitSide_bounds hp).2.2.2
  have hh := Nat.mul_le_mul h.le h.le
  nlinarith
    only [hs,hh,hpn]

private theorem densePlanner_middle_le {x : OracleInst} (hp : 0 < x.p) (hs : x.s ≤ x.n)
    (hn : 2 ≤ x.n) (hpn : x.p ≤ x.n^2) :
    (oracleUnitPackedLayout x 0 hp).middleBits ≤ 3*(x.n+1) := by
  have h := (walshUnitLocatorDim_le (index := 0) hp (by omega) hs hpn).1
  exact h.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_le_self 2 x.n)))

/-- The runtime planner's repeated-subtraction divisions fit a quadratic
budget even if the band width is only one word. -/
theorem oracleLightDenseSweepPlannerPrefixTime_le
    {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (hn : 2 ≤ x.n)
    (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    oracleLightDenseSweepPlannerPrefixTime x.n M k blocks bands ≤ 20000*x.n^2 := by
  intro M blocks bands
  have hN : 0 < x.n := by omega
  have hLog := Nat.log_le_self 2 x.n
  have hM : M ≤ 3*(x.n+1) := densePlanner_middle_le hp hsn hn hpn
  have hK : k ≤ 4*(x.n+1) := by
    by_cases hPos : 0 < k
    · have hOuter := (oracleUnitPackedLayout x 0 hp).physicalBand_outerBits_lt good hPos
        (Finset.card_pos.mpr hGood) hFit
      have hOuterBound := (walshUnitLocatorDim_le (index := 0) hp hN hsn hpn).2
      omega
    · omega
  have hBlocks : blocks ≤ 2*x.n :=
    (Nat.le_mul_of_pos_right _ (lt_min hs hN)).trans (walshNativeBlockCount_mul_cap_le hN hs)
  have hBandPos : 0 < selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    exact Nat.mul_pos (Finset.card_pos.mpr hGood) (by positivity)
  have hBandCount : bands ≤ x.n*oracleUnitSide x.p := by
    apply (ceilDiv_le_iff_le_mul hBandPos).2
    exact Nat.le_mul_of_pos_left _ hBandPos
  have hBands : bands ≤ 2*x.n^2 := by
    calc
      bands ≤ x.n*oracleUnitSide x.p := hBandCount
      _ ≤ x.n*(2*x.n) := Nat.mul_le_mul_left _ (densePlanner_side_le hp hpn)
      _ = 2*x.n^2 := by ring
  have hCountDelta : walshNativeBlockCount (10107*M) 1000 ≤ 11*M+1 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < (1000 : ℕ))).2
    omega
  have hDec := (walshDenseFlatDecoder_log hN).1
  rw [oracleLightDenseSweepDivBits_size (n := x.n^11) (pow_pos hN _)] at hDec
  have hSize := oracleLightDenseSweepDivBits_size hN
  have hEnc : x.n.size ≤ x.n+1 := by
    rw [← hSize]
    exact Nat.succ_le_succ hLog
  unfold oracleLightDenseSweepPlannerPrefixTime oracleLightDenseSweepDeltaTime
    walshRuntimeBlockCountTime blockBitsTime
  have hSquare : x.n ≤ x.n^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right x.n hN
  omega

/-- Every word used by the fixed scalar planner fits the same word
limit already established for the physical sweep. -/
theorem oracleLightDenseSweepPlanner_wordBounds
    {lim : Limits} {x : OracleInst} (hp : 0 < x.p) (hn : 2 ≤ x.n)
    (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    (10107 : ℤ) ≤ lim.word ∧
    ((x.n*oracleUnitSide x.p : ℕ) : ℤ) ≤ lim.word ∧
    (2 : ℤ)^(x.n^11).size ≤ lim.word ∧ (2 : ℤ)^x.n.size ≤ lim.word ∧
    ((10107*M : ℕ) : ℤ) ≤ lim.word ∧ ((4^M : ℕ) : ℤ) ≤ lim.word := by
  intro M
  have hN : 0 < x.n := by omega
  have hCast (i : ℕ) (h : i ≤ x.n^28) : (i : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr h).trans hWord
  have hConst := hCast 10107 ((by decide : (10107 : ℕ) ≤ 2^28).trans (Nat.pow_le_pow_left hn _))
  have hM := densePlanner_middle_le hp hsn hn hpn
  have h27 : 60642 ≤ x.n^27 := (by decide : (60642 : ℕ) ≤ 2^27).trans (Nat.pow_le_pow_left hn _)
  have hAxis : x.n*oracleUnitSide x.p ≤ x.n^28 := calc
    _ ≤ x.n*(2*x.n) := Nat.mul_le_mul_left _ (densePlanner_side_le hp hpn)
    _ = 2*x.n^2 := by ring
    _ ≤ x.n*x.n^2 := Nat.mul_le_mul_right _ hn
    _ = x.n^3 := by ring
    _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by decide)
  have hPoly : 10107*M ≤ x.n^28 := calc
    _ ≤ 60642*x.n := by change M ≤ 3*(x.n+1) at hM; omega
    _ ≤ x.n^27*x.n := Nat.mul_le_mul_right _ h27
    _ = x.n^28 := by ring
  have hMid : 4^M ≤ x.n^28 := calc
    _ = 2^M*2^M := by rw [← mul_pow]; rfl
    _ ≤ 4*x.s*x.p := (oracleUnitPackedLayout_volume (index := 0) hN hs hp).2.le
    _ ≤ 4*x.n*x.n^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsn) hpn
    _ = 4*x.n^3 := by ring
    _ ≤ x.n^2*x.n^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)
    _ = x.n^5 := by ring
    _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by decide)
  have hPow (e : ℕ) (he : e < 28) : (2 : ℤ)^(x.n^e).size ≤ lim.word := by
    have hPos : 0 < x.n^e := pow_pos hN _
    have hh := (walshDenseUnitDivBits_pow hPos).2
    rw [oracleLightDenseSweepDivBits_size hPos] at hh
    have h : 2^(x.n^e).size ≤ x.n^28 := calc
      _ ≤ 2*x.n^e := hh
      _ ≤ x.n*x.n^e := Nat.mul_le_mul_right _ hn
      _ = x.n^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by omega)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hCast _ h
  exact ⟨hConst,hCast _ hAxis,hPow 11 (by decide),by simpa only [pow_one] using hPow 1 (by decide),
    hCast _ hPoly,hCast _ hMid⟩

theorem oracleLightDenseSweepPlannedPhaseTime_saved (cutoff gapBits : ℕ)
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
      let blocks := walshNativeBlockCount x.n x.s
      let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
      let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (oracleLightDenseSweepPlannerTime x.n M k blocks bands
        (oracleLightDenseSweepRecordPhaseTime x hp good) : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hBound⟩ := oracleLightDenseSweepRecordPhaseTime_saved cutoff gapBits hcut hgap C A hC hA
  refine ⟨K+20019,by positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (2 : ℕ)] with n hBound hn
  intro x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool M k good hFit blocks bands phase rate
  have hPhase := hBound x hp factors hx hU hPrime hS hProduct hLength hPool
  letI : NeZero x.p := ⟨hp.ne'⟩
  have hGood : good.Nonempty := by
    apply Finset.card_pos.mp
    have hDensity := selectorPhysicalGoodCatalog_density M k
    have hChoose : (0 : ℝ) < ((M+k).choose M : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega : M ≤ M+k)
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 81/1024) hChoose).trans_le hDensity
  have hPlanner := oracleLightDenseSweepPlannerPrefixTime_le hp (hx ▸ hn) hs hsn hpn good hGood hFit
  have hPhaseNonneg : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhaseNonneg
  have hRate2 : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hPow : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by simpa using hRate2)
  have hOne := Real.one_le_rpow hN (show 0 ≤ rate by linarith)
  have hPlanner' : (oracleLightDenseSweepPlannerPrefixTime x.n M k blocks bands : ℝ) ≤
      20000*(n : ℝ)^2 := by
    rw [← hx]
    exact_mod_cast hPlanner
  unfold oracleLightDenseSweepPlannerTime
  push_cast
  nlinarith only [hPhase,hPlanner',hPow,hOne]

/-- The linked planner runs under the same polynomial space and word
limits as the dense trial, and supplies the complete initialized table. -/
theorem oracleLightDenseSweepLinkedPlanner_of_limits
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    let blocks := walshNativeBlockCount x.n x.s
    let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    ∃ out t final, t ≤ oracleLightDenseSweepPlannerTime x.n M k blocks bands
        (oracleLightDenseSweepRecordPhaseTime x hp good) ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepPlannerProcedures ++ suffix) d
        oracleLightDenseSweepLinkedPlannerBody
        ⟨frame (oracleLightDenseSweepPlannerInputs cacheStart x hp good cacheStart),μ⟩
        out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
      OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ (out.loc 0) out.mem := by
  intro M k blocks bands g
  obtain ⟨hConst,hAxis,hDecode,hEnc,hM,hMiddle⟩ :=
    oracleLightDenseSweepPlanner_wordBounds hp hn hs hsn hpN hWord
  have hLimits := oracleLightPhysicalTrial_limits (bc := cacheStart) (ac := cacheStart+x.n*x.n)
    hp good hGood hFit hn hs hsn hpN hSpace hSpacePoly hWord
  exact oracleLightDenseSweepLinkedPlanner_initialized (suffix := suffix)
    μ hn hs hsn hp hpN good hGood hFit hDepth hSpace hSpacePoly hWord hPre hCachePre
    hConst hLimits.sFit hAxis hDecode hEnc hSourceBC hSourceAC hM hMiddle

theorem oracleLightDenseSweepLinkedPlanner_entry (suffix : Program) :
    (oracleLightDenseSweepPlannerProcedures ++ suffix)[41]? =
      some oracleLightDenseSweepLinkedPlannerBody := rfl

theorem oracleLightDenseSweepLinkedPlanner_width :
    oracleLightDenseSweepLinkedPlannerBody.width ≤ 29 ∧
    ∀ b ∈ oracleLightDenseSweepPlannerProcedures, b.width ≤ 29 := by
  refine ⟨by decide,?_⟩
  have h : (oracleLightDenseSweepPlannerProcedures.all fun b => decide (b.width ≤ 29)) = true := by
    decide
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

/-- The fixed packed planner requires no extra arithmetic guard beyond
the polynomial limits of its verified dense sweep. -/
theorem oracleLightDenseSweepPackedPlanner_of_limits
    {lim : Limits} {d cacheStart : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+13 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    ∃ out t final, t ≤ oracleLightDenseSweepPackedPlannerTime x hp good ∧
      OracleNativeInitializedExec lim (oracleLightDenseSweepPackedPlannerProcedures ++ suffix) d
        oracleLightDenseSweepPackedPlannerBody
        ⟨frame (oracleLightDenseSweepPackedPlannerInputs x hp good cacheStart),μ⟩ out t ready final ∧
      oracleLightDenseSpan final g.arena.table ((g.count*g.width : ℕ) : ℤ) ∧
        OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ
          (out.loc 0) out.mem := by
  intro M g
  obtain ⟨hConst,hAxis,hDecode,hEnc,hM,hMiddle⟩ :=
    oracleLightDenseSweepPlanner_wordBounds hp hn hs hsn hpN hWord
  have hLimits := oracleLightPhysicalTrial_limits (bc := cacheStart) (ac := cacheStart+x.n*x.n)
    hp good hGood hFit hn hs hsn hpN hSpace hSpacePoly hWord
  have hN : 0 < x.n := by omega
  have hQuad : 4*x.n^2 ≤ x.n^28 := calc
    _ ≤ x.n^2*x.n^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)
    _ = x.n^4 := by ring
    _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by decide)
  have hSide : 4^Nat.clog 4 x.p ≤ 4*x.n^2 := by
    have h := (oracleUnitSide_bounds hp).2.2.2
    change (2^Nat.clog 4 x.p)*(2^Nat.clog 4 x.p) < 4*x.p at h
    rw [← mul_pow] at h
    exact h.le.trans (Nat.mul_le_mul_left _ hpN)
  have hOuter : 2^(oracleUnitPackedLayout x 0 hp).outerBits ≤ 4*x.n^2 := calc
    _ ≤ 2*x.n*oracleUnitSide x.p := (oracleUnitPackedLayout_volume (index := 0) hN hs hp).1.le
    _ ≤ 2*x.n*(2*x.n) := Nat.mul_le_mul_left _ (densePlanner_side_le hp hpN)
    _ = _ := by ring
  have hSideWord := (Nat.cast_le.mpr (hSide.trans hQuad)).trans hWord
  have hOuterWord := (Nat.cast_le.mpr (hOuter.trans hQuad)).trans hWord
  exact oracleLightDenseSweepPackedPlanner_initialized (suffix := suffix)
    μ hn hs hsn hp hpN good hGood hFit hDepth hSpace hSpacePoly hWord hPre hCachePre
    hConst hLimits.sFit hAxis hDecode hEnc hSideWord hOuterWord hSourceBC hSourceAC hM hMiddle

theorem oracleLightDenseSweepPackedPlanner_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightDenseSweepPackedPlannerProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightDenseSweepPackedPlannerProcedures ++ suffix) d
      oracleLightDenseSweepPackedPlannerBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightDenseSweepPackedPlannerBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightDenseSweepPackedPlannerProcedures.length)
  have hBodies : oracleLightDenseSweepPackedPlannerProcedures.all
      (oracleCompilerCallsFit 29 allowed) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightDenseSweepPackedPlannerProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

theorem oracleLightDenseSweepPackedPlannerTime_saved (cutoff gapBits : ℕ)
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
      (oracleLightDenseSweepPackedPlannerTime x hp good : ℝ) ≤ K*(n : ℝ)^rate := by
  obtain ⟨K,hK,hBound⟩ := oracleLightDenseSweepPlannedPhaseTime_saved cutoff gapBits hcut hgap C A hC hA
  refine ⟨K+1121,by positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (2 : ℕ)] with n hBound hn
  intro x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool M k good hFit phase rate
  let blocks := walshNativeBlockCount x.n x.s
  have hPhase := hBound x hp factors hx hs hsn hpn hU hPrime hS hProduct hLength hPool hFit
  have hPhaseNonneg : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hRate := savedHighEncoder_volumeExponent (phase := phase) hPhaseNonneg
  have hRate2 : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hRate ⊢
    linarith only [hRate]
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hPow : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by simpa using hRate2)
  have hPack := walshRuntimeTrialPackingTime_le (by omega : 0 < x.n) hs hsn hp hpn
  have hPack' : (((walshRuntimeShapeTime x.n x.s x.p+walshRuntimeBlockCountTime blocks+50 : ℕ)) : ℝ) ≤
      410*(n : ℝ)+690 := by
    rw [← hx]
    exact_mod_cast hPack
  have hLinear : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hN]
  have hUnit : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hN]
  unfold oracleLightDenseSweepPackedPlannerTime
  push_cast at hPack' ⊢
  nlinarith only [hPhase,hPack',hPow,hLinear,hUnit]

end APSPResearch

end

/-! ### merged from `OracleLightPackedDenseRequestSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

/-- Build the packed dense table, then the two request tables above it.
The request routine leaves the dense region intact. -/
def oracleLightPackedDenseRequestSetupBody : Stmt :=
  .call 42 [v 7,v 0,v 5,v 6,v 3,v 4,v 7,v 8] 12 ;;
  .call 45 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 9,v 10,v 11] 13 ;;
  .set 0 (v 12)

def oracleLightPackedDenseRequestSetupProcedures : Program :=
  oracleLightPackedRequestProcedures ++ [oracleLightPackedDenseRequestSetupBody]

def oracleLightPackedDenseRequestSetupInputs (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart requestBase bits : ℕ) : List ℤ :=
  [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,cacheStart,good.card,requestBase,oracleUnitSide x.p,bits]

def oracleLightPackedDenseRequestSetupTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) (bits : ℕ) : ℕ :=
  oracleLightDenseSweepPackedPlannerTime x hp good+oraclePackedInputTime x.n x.U x.p bits+24

/-- Every physical lookup address is contained in the dense slab. -/
theorem walshDenseSweepPhysicalCell_lt_end {M k blocks bands base : ℕ}
    (good : Finset (WalshBandBlock M k))
    (right : Bool) (block : Fin blocks) (band : Fin bands)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    let count := 2*blocks*bands*(2^M*2^M)*(good.card*2^k)
    let bandBase := walshDenseSweepBandBase base blocks bands (2^M*2^M) (good.card*2^k)
      (2^k) (finTwoEquiv.symm right).val block.val band.val
    walshPhysicalBandCell bandBase good Q normal freq middle < base+count*2^k := by
  intro count bandBase
  let j := (walshDenseSweepNativeCoordinates good blocks bands
    (right,block,band,Q,normal,middle)).val
  let f := (walshWordIndex k freq).val
  have hj : j < count := by
    have h := (walshDenseSweepNativeCoordinates good blocks bands
      (right,block,band,Q,normal,middle)).isLt
    simpa only [j,count,Nat.mul_assoc] using h
  have hf : f < 2^k := (walshWordIndex k freq).isLt
  have hOff : j*2^k+f < count*2^k := calc
    _ < j*2^k+2^k := Nat.add_lt_add_left hf _
    _ = (j+1)*2^k := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hj
  have hCell : base+j*2^k+f = walshPhysicalBandCell bandBase good Q normal freq middle := by
    rw [show j = _ from walshDenseSweepNativeCoordinates_val good blocks bands right block band Q normal middle]
    exact walshDenseSweep_cell good base blocks bands (finTwoEquiv.symm right) block band Q normal freq middle
  omega

set_option maxHeartbeats 2300000 in
/-- Complete dense and AB setup on disjoint output arenas. Both data
specifications refer to the original matrices and all cells in both
outputs are initialized by the same native execution. -/
theorem oracleLightPackedDenseRequestSetup_initialized
    {lim : Limits} {d cacheStart requestBase bits : ℕ} {suffix : Program}
    {x : OracleInst} [NeZero x.p] {ready : Set ℤ} (μ : ℕ → ℤ)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hp : 0 < x.p) (hpN : x.p ≤ x.n^2)
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
        (oracleUnitPackedLayout x 0 hp).middleBits)))
    (hGood : good.Nonempty) (hFit : selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p)
    (hDepth : d+14 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSpacePoly : cacheStart+2*(x.n*x.n)+x.n^13 ≤ lim.space)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word)
    (hPre : x.toTriInst.Pre μ cacheStart)
    (hCachePre : Emod.Pre lim x.p x.U (cacheStart+2*(x.n*x.n)))
    (hFirst : Emod.Pre lim x.p x.U (requestBase+x.n*x.n+x.n*x.n+bits))
    (hSecond : Emod.Pre lim (oracleUnitSide x.p) x.p (requestBase+x.n*x.n+x.n*x.n+bits))
    (hReqFit : x.p ≤ oracleUnitSide x.p*2^bits)
    (hReqWord : (oracleUnitSide x.p : ℤ)*((x.n : ℤ)+(2 : ℤ)^bits) ≤ lim.word)
    (hSourceAB : oracleLightDenseSpan ready x.ab ((x.n*x.n : ℕ) : ℤ))
    (hSourceBC : oracleLightDenseSpan ready x.bc ((x.n*x.n : ℕ) : ℤ))
    (hSourceAC : oracleLightDenseSpan ready x.ac ((x.n*x.n : ℕ) : ℤ)) :
    let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
      cacheStart (cacheStart+x.n*x.n)
    let right := requestBase+x.n*x.n
    let powers := right+x.n*x.n
    g.arena.free ≤ requestBase →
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
  intro g right powers hSeparated
  let P := oracleLightPackedDenseRequestSetupProcedures ++ suffix
  let tail : Program := [oracleRequestKernelBody 4 7,oracleRequestTableBody 43,oraclePackedInputBody 9 44,
    oracleLightPackedDenseRequestSetupBody] ++ suffix
  let input : State := ⟨frame (oracleLightPackedDenseRequestSetupInputs x hp good cacheStart requestBase bits),μ⟩
  have hProgram : oracleLightDenseSweepPackedPlannerProcedures ++ tail = P := by
    simp only [P,tail,oracleLightPackedDenseRequestSetupProcedures,oracleLightPackedRequestProcedures,
      List.append_assoc,List.cons_append,List.nil_append]
  have hReqProgram : oracleLightPackedRequestProcedures ++
      ([oracleLightPackedDenseRequestSetupBody] ++ suffix) = P := by
    simp only [P,oracleLightPackedDenseRequestSetupProcedures,List.append_assoc]
  obtain ⟨dense,td,live,hTd,hDense,hDenseReady,hDensePost⟩ :=
    oracleLightDenseSweepPackedPlanner_of_limits (d := d+1) (suffix := tail) (ready := ready)
      (cacheStart := cacheStart) μ hn hs hsn hp hpN good hGood hFit (by omega) hSpace hSpacePoly hWord
      hPre hCachePre hSourceBC hSourceAC
  have hDenseKeep : Kept μ dense.mem cacheStart := hDensePost.2.2
  have hTableEnd : g.arena.table+g.count*g.width ≤ requestBase := hSeparated
  have hCacheBefore : cacheStart ≤ requestBase := by
    have h : cacheStart ≤ g.arena.table := by
      dsimp [g,oracleLightPhysicalTrialGeometry,OracleLightDenseTrialGeometry.arena,walshDenseSweepArena]
      omega
    omega
  have hReqPre : foldedScratchOracleTask.Pre x dense.mem requestBase :=
    ⟨(hPre.keep hDenseKeep).mono hCacheBefore,hs,hsn,hp⟩
  obtain ⟨requests,tr,final,hTr,hReq,hLeft,hRight,hPowers,hReqPost,hPowerSeg,hReqKeep⟩ :=
    oracleLightPackedRequest_ends (d := d+1) (suffix := [oracleLightPackedDenseRequestSetupBody] ++ suffix)
      (fr := requestBase) (ready := live) (side := oracleUnitSide x.p) (bits := bits)
      (by omega) hReqPre hFirst hSecond hReqFit hReqWord
      (fun i hi hend => hDense.keeps (hSourceAB i hi hend))
  let denseArgs : List Expr := [v 7,v 0,v 5,v 6,v 3,v 4,v 7,v 8]
  have hDenseArgs : denseArgs.map (·.val input) =
      oracleLightDenseSweepPackedPlannerInputs x hp good cacheStart := rfl
  have hDenseCall := OracleNativeInitializedExec.call (P := P) (x := 12) (σ := input)
    (args := denseArgs)
    (by intro e he; simp only [denseArgs,List.mem_cons,List.not_mem_nil,or_false] at he;
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
    (oracleLightDenseTrialRegisterArgs (by decide) input ready)
    (show P[42]? = some oracleLightDenseSweepPackedPlannerBody from rfl)
    (by omega : d < lim.depth) (by rwa [hDenseArgs,← hProgram])
  let mid : State := ⟨Function.update input.loc 12 (dense.loc 0),dense.mem⟩
  let reqArgs : List Expr := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 9,v 10,v 11]
  have hReqArgs : reqArgs.map (·.val mid) =
      foldedScratchOracleTask.args x ++ [(requestBase : ℤ),oracleUnitSide x.p,bits] := by
    simp [reqArgs,mid,input,oracleLightPackedDenseRequestSetupInputs,foldedScratchOracleTask,Expr.val,frame]
  have hReqCall := OracleNativeInitializedExec.call (P := P) (x := 13) (σ := mid) (args := reqArgs)
    (by intro e he; simp only [reqArgs,List.mem_cons,List.not_mem_nil,or_false] at he;
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
    (oracleLightDenseTrialRegisterArgs (by decide) mid live)
    (show P[45]? = some (oraclePackedInputBody 9 44) from rfl)
    (by omega : d < lim.depth) (by rwa [hReqArgs,← hReqProgram])
  let postReq : State := ⟨Function.update mid.loc 13 (requests.loc 0),requests.mem⟩
  have hRet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final) (x := 0)
    (σ := postReq) (e := v 12) (by trivial) (by trivial)
  have hFinalKeep : Kept μ requests.mem cacheStart := fun z hz =>
    (hReqKeep z (hz.trans_le hCacheBefore)).trans (hDenseKeep z hz)
  refine ⟨_,_,final,?_,.seq hDenseCall (.seq hReqCall hRet),?_,?_,
    hLeft,hRight,hPowers,hPowerSeg,?_⟩
  · change 10+td+(12+tr+2) ≤ oracleLightPackedDenseRequestSetupTime x hp good bits
    unfold oracleLightPackedDenseRequestSetupTime
    omega
  · intro i hi hEnd
    exact hReq.keeps (hDenseReady i hi hEnd)
  · change OracleLightDenseSweepRecordPhaseResult x hp (cacheStart := cacheStart) good μ
      (Function.update postReq.loc 0 ((v 12).val postReq) 0) requests.mem
    have hCount : Function.update postReq.loc 0 ((v 12).val postReq) 0 = dense.loc 0 := by
      simp [postReq,mid,Expr.val]
    rw [hCount]
    refine ⟨hDensePost.1,?_,hFinalKeep⟩
    intro rightSide block band Q normal freq middle
    have hCell := walshDenseSweepPhysicalCell_lt_end (base := g.arena.table) good rightSide block band Q normal freq middle
    exact (hReqKeep _ (hCell.trans_le hTableEnd)).trans
      (hDensePost.2.1 rightSide block band Q normal freq middle)
  · refine ⟨?_,?_,fun i hi _ _ => hFinalKeep i hi⟩
    · intro i hi
      rw [hReqPost.1 i hi,hDenseKeep _ (by have := hPre.belowAB; omega)]
    · intro i hi
      rw [hReqPost.2.1 i hi,hDenseKeep _ (by have := hPre.belowAB; omega)]

/-- The binary width of n suffices for the quotient of a residue by
the canonical side. Both request arithmetic guards follow from the
same polynomial word bound as the dense encoder. -/
theorem oracleLightPackedDenseRequestGeometry
    {lim : Limits} {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpN : p ≤ n^2)
    (hWord : ((n^28 : ℕ) : ℤ) ≤ lim.word) :
    let side := oracleUnitSide p
    let bits := walshDenseUnitDivBits n
    p ≤ side*2^bits ∧ (side : ℤ)*((n : ℤ)+(2 : ℤ)^bits) ≤ lim.word := by
  intro side bits
  obtain ⟨hNFit,hPow⟩ := walshDenseUnitDivBits_pow (n := n) (by omega)
  have hCeil : Nat.clog 4 p ≤ bits := (Nat.clog_le_iff_le_pow (by decide)).2 (by
    rw [show (4 : ℕ)^bits = 2^bits*2^bits from mul_pow (2 : ℕ) 2 bits]
    exact hpN.trans (by simpa only [pow_two] using Nat.mul_le_mul hNFit.le hNFit.le))
  have hSide : side ≤ 2^bits := Nat.pow_le_pow_right (by decide) hCeil
  have hFit : p ≤ side*2^bits :=
    (oracleUnitSide_bounds hp).2.2.1.trans (Nat.mul_le_mul_left _ hSide)
  have hScaled : side*(n+2^bits) ≤ 6*n^2 := calc
    _ ≤ (2*n)*(n+2*n) := Nat.mul_le_mul (hSide.trans hPow) (Nat.add_le_add_left hPow n)
    _ = _ := by ring
  have hCap : 6*n^2 ≤ n^28 := calc
    _ ≤ n^3*n^2 := Nat.mul_le_mul_right _ ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hn 3))
    _ = n^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨hFit,(by exact_mod_cast hScaled.trans hCap :
    (side : ℤ)*((n : ℤ)+(2 : ℤ)^bits) ≤ ((n^28 : ℕ) : ℤ)).trans hWord⟩

/-- The combined entry and its linked callees use the established
29-local compiler frame. -/
theorem oracleLightPackedDenseRequestSetup_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightPackedDenseRequestSetupProcedures ++ suffix)
    (hWidth : 29 ≤ S.F) {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightPackedDenseRequestSetupProcedures ++ suffix) d
      oracleLightPackedDenseRequestSetupBody σ out t ready final) :
    OracleCompilerTrackedSimulates S d oracleLightPackedDenseRequestSetupBody σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightPackedDenseRequestSetupProcedures.length)
  have hBodies : oracleLightPackedDenseRequestSetupProcedures.all (oracleCompilerCallsFit 29 allowed) = true := by
    decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightPackedDenseRequestSetupProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

end APSPResearch

end

/-! ### merged from `OracleLightRedistributedNormalizeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

private def scaleLowStep : Stmt :=
  .store (v 0 +' v 3) (v 2 *' M (v 0 +' v 3))

private theorem scaleLowLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {stmt : Stmt} {a out : State} {ready : Set ℤ}
    (h : Exec lim P d stmt a out t)
    (hStmt : stmt = .while (v 3 <' v 1) (scaleLowStep ;; .set 3 (v 3 +' k 1)))
    (hStart : 0 ≤ a.loc 3)
    (hReady : oracleLightDenseSpan ready (a.loc 0) (a.loc 1)) :
    OracleNativeInitializedExec lim P d stmt a out t ready ready := by
  induction h with
  | whileFalse hs hc =>
    cases hStmt
    exact .whileFalse hs hc ⟨trivial,trivial⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound hNext _ ih =>
    cases hStmt
    have hIndex : start.loc 3 < start.loc 1 := hc
    have hCell : start.loc 0+start.loc 3 ∈ ready := hReady _ hStart hIndex
    cases hRound with | seq hScale hInc =>
    unfold scaleLowStep at hScale
    cases hScale with | store hAddr hValue hSpace =>
    cases hInc with | set hInc =>
    have hStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready)
      hAddr hValue hSpace ⟨trivial,trivial⟩ ⟨trivial,⟨⟨trivial,trivial⟩,hCell⟩⟩
    have hSetEq : insert (start.loc 0+start.loc 3) ready = ready := Set.insert_eq_of_mem hCell
    change OracleNativeInitializedExec lim P dep _ start _ _ ready
      (insert (start.loc 0+start.loc 3) ready) at hStore
    rw [hSetEq] at hStore
    refine .whileTrue hs hc ⟨trivial,trivial⟩ (.seq hStore (.set hInc ⟨trivial,trivial⟩))
      (ih rfl ?_ ?_)
    · simp [Expr.val,Op.eval]
      omega
    · simpa [Function.update_of_ne] using hReady
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hStmt

/-- In-place scaling reads and overwrites the same initialized low slot.
The ready set therefore stays exactly the same. -/
theorem oracleLightWalshScaleLow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a out : State} {ready : Set ℤ}
    (h : Exec lim P d walshScaleLowBody a out t)
    (hReady : oracleLightDenseSpan ready (a.loc 0) (a.loc 1)) :
    OracleNativeInitializedExec lim P d walshScaleLowBody a out t ready ready := by
  unfold walshScaleLowBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  exact .seq (.seq (.set hs trivial) (scaleLowLoop_initialized hLoop rfl
    (by simp [Expr.val]) (by simpa [Function.update_of_ne] using hReady))) (.set hr trivial)

theorem oracleLightWalshNormalizeRedistributed_initialized
    {lim : Limits} {P : Program} {d t pFactorial pLow pPrepare pBits pPow pNorm pQuot s : ℕ}
    {a out : State} {ready : Set ℤ}
    (hFactorial : P[pFactorial]? = some walshFactorialScaleBody)
    (hLow : P[pLow]? = some walshScaleLowBody)
    (hPrepare : P[pPrepare]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hBits : P[pBits]? = some blockBitsBody) (hPow : P[pPow]? = some powTableBody)
    (hNorm : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshNormalizeRedistributedBody pFactorial pLow pPrepare) a out t)
    (hS : a.loc 6 = s)
    (hSizeFit : (Nat.size s : ℤ) ≤ lim.word)
    (hMax : (2 : ℤ)^Nat.size s ≤ lim.word)
    (hDest : 0 ≤ a.loc 5)
    (hLiveLo : oracleLightDenseSpan ready (a.loc 1) (a.loc 3))
    (hLiveHi : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshNormalizeRedistributedBody pFactorial pLow pPrepare) a out t ready final ∧
      oracleLightDenseSpan final (a.loc 0) (a.loc 3) := by
  unfold walshNormalizeRedistributedBody at h ⊢
  cases h with | seq hFact hTail =>
  cases hFact with | call hf hCode hd hRun =>
  rw [hFactorial,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r,hFact⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hRun (by simp) (by decide) ready
  cases hTail with | seq hScale hTail =>
  cases hScale with | call hl hCode hd' hRun =>
  rw [hLow,Option.some.injEq] at hCode
  cases hCode
  have hLo' : oracleLightDenseSpan r (a.loc 1) (a.loc 3) :=
    fun i hi hj => hFact.keeps (hLiveLo i hi hj)
  have hScale := oracleLightWalshScaleLow_initialized hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLo')
  cases hTail with | seq hSet hCall =>
  cases hSet with | set hs =>
  cases hCall with | call hp hCode hd'' hRun =>
  rw [hPrepare,Option.some.injEq] at hCode
  cases hCode
  have hHi' : oracleLightDenseSpan r (a.loc 2) (a.loc 3) :=
    fun i hi hj => hFact.keeps (hLiveHi i hi hj)
  obtain ⟨final,hTrack,hSpan⟩ := prepareFoldedNormalize_initialized hBits hPow hNorm hQuot hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hS)
    hSizeFit hMax (by simpa [frame,Expr.val,Function.update_of_ne] using hDest)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLo')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hHi')
  refine ⟨final,.seq (.call hf (by simp [OracleNativeExpressionReads]) hFactorial hd hFact)
    (.seq (.call hl (by simp [OracleNativeExpressionReads]) hLow hd' hScale)
      (.seq (.set hs ⟨trivial,trivial⟩)
        (.call hp (by simp [OracleNativeExpressionReads]) hPrepare hd'' hTrack))),?_⟩
  simpa [frame,Expr.val,Function.update_of_ne] using hSpan

/-- The redistributed normalizer reuses the same exact quotient phase
and adds only the two native factorial-scaling procedures. -/
def oracleLightRedistributedNormalizeProcedures : Program :=
  oracleLightPackedDenseRequestSetupProcedures ++
    [walshFactorialScaleBody,walshScaleLowBody,walshNormalizeRedistributedBody 47 48 34]

theorem oracleLightRedistributedNormalize_entry (suffix : Program) :
    (oracleLightRedistributedNormalizeProcedures ++ suffix)[49]? =
      some (walshNormalizeRedistributedBody 47 48 34) := rfl

set_option maxHeartbeats 1000000 in
/-- The exact factorial-scaled numerator relation suffices for the actual
linked finalizer to produce the initialized oracle payload. -/
theorem oracleLightRedistributedNormalize_ends
    {lim : Limits} {d fr lo hi powers H scale : ℕ} {x : OracleInst}
    {μ₀ μ : ℕ → ℤ} {ready : Set ℤ} {suffix : Program}
    (hH : (H : ℤ) ≤ lim.word)
    (hdepth : d+2 < lim.depth)
    (hscale : 0 < scale)
    (hscaled : ∀ i < x.len, (H.factorial : ℤ)*μ (lo+i) + μ (hi+i) =
      ((scale : ℤ)*H.factorial) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hprod : ∀ i < x.len, |(H.factorial : ℤ)*μ (lo+i)| ≤ lim.word)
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
    (hmax : ((scale : ℤ)*H.factorial)*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr)
    (hLiveLo : oracleLightDenseSpan ready lo x.len)
    (hLiveHi : oracleLightDenseSpan ready hi x.len) :
    ∃ out t final, t ≤ walshNormalizeRedistributedTime x.len x.s H ∧
      OracleNativeInitializedExec lim (oracleLightRedistributedNormalizeProcedures ++ suffix) d
        (walshNormalizeRedistributedBody 47 48 34)
        ⟨frame [fr,lo,hi,x.len,scale,powers,x.s,H],μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  let P := oracleLightRedistributedNormalizeProcedures ++ suffix
  have he : P[49]? = some (walshNormalizeRedistributedBody 47 48 34) :=
    oracleLightRedistributedNormalize_entry suffix
  have hF : P[47]? = some walshFactorialScaleBody := rfl
  have hL : P[48]? = some walshScaleLowBody := rfl
  have hPrepare : P[34]? = some (prepareFoldedNormalizeBody 30 31 33) := rfl
  have hBits : P[30]? = some blockBitsBody := rfl
  have hPow : P[31]? = some powTableBody := rfl
  have hNorm : P[33]? = some (normalizePairedCountsBody 32) := rfl
  have hQuot : P[32]? = some exactQuotientBody := rfl
  obtain ⟨body,hCode,out,t,hExec,hTime,hPost⟩ := walshNormalizeRedistributed_meets
    he hF hL hH hPrepare hBits hPow hNorm hQuot hdepth hscale hscaled hprod hLowHigh hLowFr
    hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept
  rw [he,Option.some.injEq] at hCode
  cases hCode
  have hFactor : (1 : ℤ) ≤ (scale : ℤ)*H.factorial := by
    exact_mod_cast Nat.mul_pos hscale (Nat.factorial_pos H)
  have hPowWord := (le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ (2 : ℤ)^Nat.size x.s) hFactor).trans hmax
  have hSizeWord : (Nat.size x.s : ℤ) ≤ lim.word := by omega
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightWalshNormalizeRedistributed_initialized
    hF hL hPrepare hBits hPow hNorm hQuot hExec (s := x.s) rfl hSizeWord hPowWord
    (by change (0 : ℤ) ≤ powers; positivity) hLiveLo hLiveHi
  exact ⟨out,t,final,hTime,hTrack,hSpan,hPost⟩

theorem oracleLightRedistributedNormalize_tracked {W : ℕ} (S : Setting W)
    {suffix : Program} (hProgram : S.P = oracleLightRedistributedNormalizeProcedures ++ suffix)
    (hWidth : 29 ≤ S.F)
    {d t : ℕ} {σ out : State} {ready final : Set ℤ}
    (h : OracleNativeInitializedExec S.lim (oracleLightRedistributedNormalizeProcedures ++ suffix) d
      (walshNormalizeRedistributedBody 47 48 34) σ out t ready final) :
    OracleCompilerTrackedSimulates S d (walshNormalizeRedistributedBody 47 48 34)
      σ out t ready final := by
  let allowed (p : ℕ) := decide (p < oracleLightRedistributedNormalizeProcedures.length)
  have hBodies : oracleLightRedistributedNormalizeProcedures.all
      (oracleCompilerCallsFit 29 allowed) = true := by decide
  refine oracleCompilerTracked_sim S (allowed := allowed) (hProgram.symm ▸ h) ?_ ?_
  · intro p body hp hb
    have hp' : p < oracleLightRedistributedNormalizeProcedures.length := of_decide_eq_true hp
    rw [hProgram,List.getElem?_append_left hp'] at hb
    exact oracleCompilerCallsFit_mono hWidth (List.all_eq_true.mp hBodies body (List.mem_of_getElem? hb))
  · exact oracleCompilerCallsFit_mono hWidth (by decide)

end APSPResearch

end

/-! ### merged from `OracleWalshNormalizeLCM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the common multiple, scale the low numerator, and normalize. -/
def walshNormalizeLCMBody (pLCM pLow pPrepare : ℕ) : Stmt :=
  .call pLCM [v 7,v 8,v 9,v 10] 11 ;;
  .call pLow [v 1,v 3,v 11] 12 ;;
  .set 11 (v 4 *' v 11) ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 11,v 5,v 6] 0

def walshNormalizeLCMTime (len s H V bits : ℕ) : ℕ :=
  walshLCMTime H V bits + walshScaleLowTime len + prepareFoldedNormalizeTime len s + 45

theorem walshNormalizeLCM_meets
    {lim : Limits} {P : Program} {entry pEntry pLCM pLow pBits pPow pNorm pQuot pMod pGcd d fr lo hi powers H scale scratch lcmPowers bits V : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (he : P[entry]? = some (walshNormalizeLCMBody pLCM pLow pEntry))
    (hcEntry : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hm : P[pMod]? = some emodBody)
    (hLCMWord : (8*V+16 : ℤ) ≤ lim.word)
    (hLCMProd : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLCMFree : scratch+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hLCMPow : Seg μ lcmPowers (powList 2 bits)) (hLCMPowers : lcmPowers+bits ≤ scratch)
    (hHV : H ≤ V) (hVal : Nat.lcmUpto H ≤ V) (hBits : Nat.lcmUpto H < 2^bits)
    (hScratch : max (lo+x.len) (hi+x.len) ≤ scratch)
    (hLowEntry : P[pLow]? = some walshScaleLowBody)
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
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
    (hkept : Kept μ₀ μ fr) :
    Meets lim P entry d [fr,lo,hi,x.len,scale,powers,x.s,H,scratch,lcmPowers,bits] μ
      (walshNormalizeLCMTime x.len x.s H V bits)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  apply Meets.of_body he
  have hp : (1 : ℤ) ≤ 2^Nat.size x.s := one_le_pow₀ (by decide)
  have hFact : (1 : ℤ) ≤ (Nat.lcmUpto H) := by exact_mod_cast Nat.lcmUpto_pos H
  have hcombined : (scale : ℤ)*(Nat.lcmUpto H) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hp).trans hmax
  have hscaleW : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hFact).trans hcombined
  have hscale' : 0 < scale*(Nat.lcmUpto H) := Nat.mul_pos hscale (Nat.lcmUpto_pos _)
  have hsOne : (1 : ℤ) ≤ scale := by exact_mod_cast hscale
  have hfW : ((Nat.lcmUpto H) : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) hsOne).trans hcombined
  have hsize : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) (show (1 : ℤ) ≤ (scale : ℤ)*(Nat.lcmUpto H) by
      exact_mod_cast hscale')).trans hmax
  have hsW : (x.s : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self x.s).le :
      (x.s : ℤ) ≤ (2 : ℤ)^Nat.size x.s).trans hsize
  have hF := walshLCM_meets (d := d+1) hcEntry hg hm hquotEntry (by omega) hwords
    hLCMWord hLCMProd hLCMFree hLCMPow hLCMPowers hHV hVal hBits
  unfold walshNormalizeLCMBody walshNormalizeLCMTime
  light_call hF with ret mem hpost
  obtain ⟨rfl,hLCMKeep⟩ := hpost
  have hLoScratch : lo+x.len ≤ scratch := (le_max_left ..).trans hScratch
  have hHiScratch : hi+x.len ≤ scratch := (le_max_right ..).trans hScratch
  have hL := walshScaleLow_meets (d := d+1) (μ := mem)
    hLowEntry hlo hwords (Nat.lcmUpto_pos H) hfW
    (fun i hi => by rw [hLCMKeep _ (by omega)]; exact hprod i hi)
  light_call hL with r out hpost
  obtain ⟨rfl,hValues,hOutside⟩ := hpost
  have hcombinedPos : (0 : ℤ) ≤ (scale : ℤ)*(Nat.lcmUpto H) := by positivity
  light_set ((scale : ℤ)*(Nat.lcmUpto H))
  have hnew (i : ℕ) (hi' : i < x.len) : out (lo+i) + out (hi+i) =
      ((scale : ℤ)*(Nat.lcmUpto H)) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
    rw [hValues i hi', hOutside _ (by rcases hLowHigh with h | h <;> omega)]
    rw [hLCMKeep _ (by omega), hLCMKeep _ (by omega)]
    exact hscaled i hi' 
  have hpost : Kept μ₀ out fr := fun i hi => (hOutside i (Or.inl (by omega))).trans ((hLCMKeep i (by omega)).trans (hkept i hi))
  have hN := prepareFoldedNormalizeScaled_meets (scale := scale*(Nat.lcmUpto H))
    hentry hbitsEntry hpowEntry hnormEntry hquotEntry (by omega) hscale'
    (by simpa only [Nat.cast_mul] using hnew) hdst hlo hhi hpows
    hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock (by simpa only [Nat.cast_mul] using hmax) hpost
  simp only [Nat.cast_mul] at hN
  exact Ends.callTo hN (fun _ _ h => h) (by light_side) (by omega) (by light_time)

set_option maxHeartbeats 800000 in
theorem oracleLightWalshGcd_initialized {lim : Limits} {P : Program}
    {d t pMod : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (walshGcdBody pMod) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGcdBody pMod) a b t ready final := by
  generalize he : walshGcdBody pMod = s at h
  induction h generalizing ready with
  | whileFalse hs hc =>
    change Stmt.while (k 0 <' v 1) (walshGcdStepBody pMod) = _ at he
    cases he
    exact ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩⟩
  | whileTrue hs hc hStep hTail _ ih =>
    change Stmt.while (k 0 <' v 1) (walshGcdStepBody pMod) = _ at he
    cases he
    unfold walshGcdStepBody at hStep
    cases hStep with | seq hCall hSets =>
    cases hCall with | call hcs hce hcd hcr =>
    rw [hm,Option.some.injEq] at hce
    cases hce
    obtain ⟨mid,hm'⟩ := oracleLightEmod_initialized (r := ready) hcr
    cases hSets with | seq hSet hSet' =>
    cases hSet with | set hs0 =>
    cases hSet' with | set hs1 =>
    obtain ⟨final,hTail'⟩ := ih (ready := mid) rfl
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.call hcs ?_ hm hcd hm') (.seq (.set hs0 trivial) (.set hs1 trivial))) hTail'⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  | skip | set | store | seq | iteTrue | iteFalse | call =>
    unfold walshGcdBody at he
    cases he

private theorem walshLCMStep_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1)) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1)) a b t ready final ∧
      oracleLightDenseSpan final (b.loc 2) (b.loc 3) := by
  unfold walshLCMStepBody at h ⊢
  cases h with | seq hStep hIndex =>
  cases hStep with | seq hGcd hQuot =>
  cases hGcd with | call hgs hge hgd hgr =>
  rw [hg,Option.some.injEq] at hge
  cases hge
  obtain ⟨mid,hg'⟩ := oracleLightWalshGcd_initialized (ready := ready) hm hgr
  cases hQuot with | call hqs hqe hqd hqr =>
  rw [hq,Option.some.injEq] at hqe
  cases hqe
  have hLive : oracleLightDenseSpan mid (a.loc 2) (a.loc 3) :=
    fun i hi hEnd => hg'.keeps (hPowers i hi hEnd)
  have hq' := oracleLightExactQuotient_initialized hqr
    (by simpa [frame,Expr.val,Function.update_of_ne,oracleLightDenseSpan] using hLive)
  cases hIndex with | set hs =>
  refine ⟨mid,.seq (.seq (.call hgs ?_ hg hgd hg') (.call hqs ?_ hq hqd hq'))
    (.set hs ⟨trivial,trivial⟩),?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> first | trivial | exact ⟨trivial,trivial⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> first | trivial | exact ⟨trivial,⟨trivial,trivial⟩⟩
  · simpa [Function.update_of_ne] using hLive

private theorem walshLCMLoop_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (.while (v 5 <' v 0)
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (.while (v 5 <' v 0)
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) a b t ready final := by
  generalize he : (Stmt.while (v 5 <' v 0)
    (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) = s at h
  induction h generalizing ready with
  | whileFalse hs hc => cases he; exact ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩⟩
  | whileTrue hs hc hStep hTail _ ih =>
    cases he
    obtain ⟨mid,hStep',hLive⟩ := walshLCMStep_initialized hm hg hq hStep hPowers
    obtain ⟨final,hTail'⟩ := ih hLive rfl
    exact ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩ hStep' hTail'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightWalshLCM_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshLCMBody pGcd pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLCMBody pGcd pQuot) a b t ready final := by
  unfold walshLCMBody Stmt.for at h ⊢
  cases h with | seq hInit hTail =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIndex hLoop =>
  cases hInit with | set hinit =>
  cases hIndex with | set hindex =>
  cases hRet with | set hret =>
  obtain ⟨final,hLoop'⟩ := walshLCMLoop_initialized hm hg hq hLoop
    (by simpa [Function.update_of_ne] using hPowers)
  exact ⟨final,.seq (.set hinit trivial) (.seq (.seq (.set hindex trivial) hLoop') (.set hret trivial))⟩

theorem oracleLightWalshNormalizeLCM_initialized
    {lim : Limits} {P : Program} {d t pLCM pLow pPrepare pBits pPow pNorm pQuot pGcd pMod s : ℕ}
    {a out : State} {ready : Set ℤ}
    (hLCM : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hGcd : P[pGcd]? = some (walshGcdBody pMod)) (hMod : P[pMod]? = some emodBody)
    (hLow : P[pLow]? = some walshScaleLowBody)
    (hPrepare : P[pPrepare]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hBits : P[pBits]? = some blockBitsBody) (hPow : P[pPow]? = some powTableBody)
    (hNorm : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshNormalizeLCMBody pLCM pLow pPrepare) a out t)
    (hLiveLCMPowers : oracleLightDenseSpan ready (a.loc 9) (a.loc 10))
    (hS : a.loc 6 = s)
    (hSizeFit : (Nat.size s : ℤ) ≤ lim.word)
    (hMax : (2 : ℤ)^Nat.size s ≤ lim.word)
    (hDest : 0 ≤ a.loc 5)
    (hLiveLo : oracleLightDenseSpan ready (a.loc 1) (a.loc 3))
    (hLiveHi : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshNormalizeLCMBody pLCM pLow pPrepare) a out t ready final ∧
      oracleLightDenseSpan final (a.loc 0) (a.loc 3) := by
  unfold walshNormalizeLCMBody at h ⊢
  cases h with | seq hFact hTail =>
  cases hFact with | call hf hCode hd hRun =>
  rw [hLCM,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r,hFact⟩ := oracleLightWalshLCM_initialized hMod hGcd hQuot hRun
    (by simpa [frame,Expr.val] using hLiveLCMPowers)
  cases hTail with | seq hScale hTail =>
  cases hScale with | call hl hCode hd' hRun =>
  rw [hLow,Option.some.injEq] at hCode
  cases hCode
  have hLo' : oracleLightDenseSpan r (a.loc 1) (a.loc 3) :=
    fun i hi hj => hFact.keeps (hLiveLo i hi hj)
  have hScale := oracleLightWalshScaleLow_initialized hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLo')
  cases hTail with | seq hSet hCall =>
  cases hSet with | set hs =>
  cases hCall with | call hp hCode hd'' hRun =>
  rw [hPrepare,Option.some.injEq] at hCode
  cases hCode
  have hHi' : oracleLightDenseSpan r (a.loc 2) (a.loc 3) :=
    fun i hi hj => hFact.keeps (hLiveHi i hi hj)
  obtain ⟨final,hTrack,hSpan⟩ := prepareFoldedNormalize_initialized hBits hPow hNorm hQuot hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hS)
    hSizeFit hMax (by simpa [frame,Expr.val,Function.update_of_ne] using hDest)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLo')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hHi')
  refine ⟨final,.seq (.call hf (by simp [OracleNativeExpressionReads]) hLCM hd hFact)
    (.seq (.call hl (by simp [OracleNativeExpressionReads]) hLow hd' hScale)
      (.seq (.set hs ⟨trivial,trivial⟩)
        (.call hp (by simp [OracleNativeExpressionReads]) hPrepare hd'' hTrack))),?_⟩
  simpa [frame,Expr.val,Function.update_of_ne] using hSpan

/-- The executed LCM normalizer writes an initialized exact count payload. -/
theorem oracleLightWalshNormalizeLCM_ends
    {lim : Limits} {P : Program} {entry pEntry pLCM pLow pBits pPow pNorm pQuot pMod pGcd d fr lo hi powers H scale scratch lcmPowers bits V : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (walshNormalizeLCMBody pLCM pLow pEntry))
    (hcEntry : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hm : P[pMod]? = some emodBody)
    (hLCMWord : (8*V+16 : ℤ) ≤ lim.word)
    (hLCMProd : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLCMFree : scratch+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hLCMPow : Seg μ lcmPowers (powList 2 bits)) (hLCMPowers : lcmPowers+bits ≤ scratch)
    (hHV : H ≤ V) (hVal : Nat.lcmUpto H ≤ V) (hBits : Nat.lcmUpto H < 2^bits)
    (hScratch : max (lo+x.len) (hi+x.len) ≤ scratch)
    (hLowEntry : P[pLow]? = some walshScaleLowBody)
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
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
      OracleNativeInitializedExec lim P d (walshNormalizeLCMBody pLCM pLow pEntry)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro args
  obtain ⟨body,hCode,out,t,hExec,hTime,hPost⟩ := walshNormalizeLCM_meets he hcEntry hg hm
    hLCMWord hLCMProd hLCMFree hLCMPow hLCMPowers hHV hVal hBits hScratch hLowEntry hentry
    hbitsEntry hpowEntry hnormEntry hquotEntry hdepth hscale hscaled hprod hLowHigh hLowFr
    hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept
  rw [he,Option.some.injEq] at hCode
  cases hCode
  have hDenom : (1 : ℤ) ≤ (scale : ℤ)*Nat.lcmUpto H := by
    exact_mod_cast Nat.mul_pos hscale (Nat.lcmUpto_pos H)
  have hPowWord := (le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ (2 : ℤ)^Nat.size x.s) hDenom).trans hmax
  have hSizeWord : (Nat.size x.s : ℤ) ≤ lim.word := by omega
  obtain ⟨final,hRun,hSpan⟩ := oracleLightWalshNormalizeLCM_initialized
    hcEntry hg hm hLowEntry hentry hbitsEntry hpowEntry hnormEntry hquotEntry hExec
    (s := x.s) hLiveLCMPowers rfl hSizeWord hPowWord (by change (0 : ℤ) ≤ powers; positivity)
    hLiveLo hLiveHi
  exact ⟨out,t,final,hTime,hRun,hSpan,hPost⟩

end APSPResearch

end

/-! ### merged from `OracleWalshLCMAccumulatorBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2

/-- The same polynomial bound covers the raw low accumulator, its
LCM-scaled value, the scaled high accumulator, and every quotient probe. -/
theorem walshLCMAccumulatorEnvelope {n H m k s : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hmk : m+k ≤ 6*(Nat.log 2 n+1)) (hs : s ≤ n) :
    (Nat.lcmUpto H : ℤ)*(2 : ℤ)^(12*(m+k)) ≤ (2*n : ℤ)^132 ∧
      (4 : ℤ)^(m+k)*Nat.lcmUpto H*(2 : ℤ)^Nat.size s ≤ (2*n : ℤ)^132 := by
  have h := walshRedistribution_lcmEnvelope_le hn hH hmk hs
  have h0 : Nat.lcmUpto H*2^(12*(m+k)) ≤ (2*n)^132 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left ..))).trans h
  refine ⟨by exact_mod_cast h0,?_⟩
  have h1 : Nat.lcmUpto H*2^(2*(m+k)+Nat.size s) ≤ (2*n)^132 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right ..))).trans h
  have hEq : 4^(m+k)*Nat.lcmUpto H*2^Nat.size s =
      Nat.lcmUpto H*2^(2*(m+k)+Nat.size s) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, pow_add]
    ac_rfl
  exact_mod_cast hEq.le.trans h1

theorem FullFoldWalshRequest.lcm_abs_le {m k : ℕ}
    (q : FullFoldWalshRequest m k) (threshold H : ℕ)
    (hL : ∀ a b, |q.left a b| ≤ 1) (hR : ∀ a b, |q.right a b| ≤ 1) :
    let bound := (Nat.lcmUpto H : ℤ)*(2 : ℤ)^(12*(m+k))
    |q.low threshold| ≤ bound ∧
      |(Nat.lcmUpto H : ℤ)*q.low threshold| ≤ bound ∧
      |(Nat.lcmUpto H : ℤ)*q.high threshold| ≤ bound := by
  intro bound
  obtain ⟨hLow,hHigh⟩ := q.low_high_abs_le threshold hL hR
  have hPos : (1 : ℤ) ≤ Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
  have hMul (z : ℤ) (hz : |z| ≤ (2 : ℤ)^(12*(m+k))) : |(Nat.lcmUpto H : ℤ)*z| ≤ bound := by
    rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ Nat.lcmUpto H)]
    exact mul_le_mul_of_nonneg_left hz (by omega)
  exact ⟨hLow.trans (le_mul_of_one_le_left (by positivity) hPos),hMul _ hLow,hMul _ hHigh⟩

theorem walshScheduledLCMAccumulator_arithmetic {w : ℕ} {x : OracleInst} [NeZero x.p]
    {m k lo hi total threshold : ℕ} (hw : 0 < w) (H : ℕ)
    (jobs : ℕ → SelectorTileScheduledJob w) (before : ℤ → BitVec w) (tracked : Set ℤ)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (side : ℕ) (hside : 0 < side) (harea : x.p ≤ side*side)
    (hRep : ∀ i (h : i < x.len), (req i h).Represents x i side)
    (hTrack : ∀ i < x.len, ((lo+i : ℕ) : ℤ) ∈ tracked ∧ ((hi+i : ℕ) : ℤ) ∈ tracked)
    (hLow : ∀ i (h : i < x.len), before (lo+i : ℕ) = BitVec.ofInt w ((req i h).low threshold))
    (hHighZero : ∀ i < x.len, before (hi+i : ℕ) = 0)
    (hNoLowScatter : ∀ i < x.len, ∀ j < total, ∀ a < (jobs j).b.count,
      ((lo+i : ℕ) : ℤ) ≠ (jobs j).scatter.base+(jobs j).request a)
    (hHigh : ∀ i (h : i < x.len), (∑ j ∈ Finset.range total, (jobs j).contribution (hi+i : ℕ)) =
      ((Nat.lcmUpto H) : ℤ)*((req i h).high threshold))
    (hL : ∀ i (h : i < x.len) a b, |(req i h).left a b| ≤ 1)
    (hR : ∀ i (h : i < x.len) a b, |(req i h).right a b| ≤ 1)
    (limit : ℤ)
    (hn : 0 < x.n) (hH : H ≤ 6*(Nat.log 2 x.n+1))
    (hmk : m+k ≤ 6*(Nat.log 2 x.n+1)) (hs : x.s ≤ x.n)
    (hFit : (2*x.n : ℤ)^132 ≤ limit)
    (hWord : (2*x.n : ℤ)^132 < 2^(w-1)) :
    (∀ next, WalshScheduleEffect jobs total tracked before next →
      ∀ i < x.len, ((Nat.lcmUpto H) : ℤ)*(next (lo+i : ℕ)).toInt + (next (hi+i : ℕ)).toInt =
        (((Nat.lcmUpto H) : ℤ)*4^(m+k))*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ)) ∧
    (∀ next, WalshScheduleEffect jobs total tracked before next →
      ∀ i < x.len, |((Nat.lcmUpto H) : ℤ)*(next (lo+i : ℕ)).toInt| ≤ limit) := by
  have hBounds i (h : i < x.len) :=
    (req i h).lcm_abs_le threshold H (hL i h) (hR i h)
  have hEnvelope := (walshLCMAccumulatorEnvelope hn hH hmk hs).1
  have hSigned := hEnvelope.trans_lt hWord
  have hDecoded next hEffect := selectorTileHigh_redistributedCounts hw (Nat.lcmUpto H) jobs before next
    tracked req side hside harea hRep hTrack hLow hHighZero hNoLowScatter hHigh
    (fun i h => ⟨(hBounds i h).1.trans_lt hSigned,(hBounds i h).2.2.trans_lt hSigned⟩) hEffect
  refine ⟨fun next hEffect i h => (hDecoded next hEffect i h).2,?_⟩
  intro next hEffect i hi'
  rw [(hDecoded next hEffect i hi').1]
  exact (hBounds i hi').2.1.trans (hEnvelope.trans hFit)

/-- LCM setup uses cubic logarithmic fuel with power-table width
chosen from the private-site bound. -/
theorem walshLCMTime_log_le {n H : ℕ} (hH : H ≤ 6*(Nat.log 2 n+1)) :
    let L := Nat.log 2 n+1
    walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 := by
  intro L
  change H ≤ 6*L at hH
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hlog : Nat.log 2 (2^(60*L)+1)+1 ≤ 62*L := by
    have h : Nat.log 2 (2^(60*L)+1) < 60*L+1 := by
      apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity)).2
      rw [pow_succ]
      have hbig : 2 ≤ 2^(60*L) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 60*L by omega))
      omega
    omega
  have hpow2 : L^2 ≤ L^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow1 : L ≤ L^3 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ 3 by decide))
  have hpow0 : 1 ≤ L^3 := Nat.succ_le_of_lt (by positivity)
  unfold walshLCMTime walshGcdTime exactQuotientTime
  calc
    _ ≤ (6*L)*((6*L)*(43*(62*L)+90)+10+ (29*(61*L)+8)+88)+20 := by
      have hbits : 60*L+1 ≤ 61*L := by omega
      gcongr
    _ = 95976*L^3+13854*L^2+636*L+20 := by ring
    _ ≤ 120000*L^3 := by omega

/-- Canonical parameters discharge all numeric premises of the native
LCM computation from a single polynomial word bound. -/
theorem walshLCM_parameters_fit {n H : ℕ} {word : ℤ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hWord : (2*n : ℤ)^132 ≤ word) :
    let L := Nat.log 2 n+1
    let V := (2 : ℕ)^(60*L)
    let bits := 60*L+1
    H ≤ V ∧ Nat.lcmUpto H ≤ V ∧ Nat.lcmUpto H < 2^bits ∧
      (8*V+16 : ℤ) ≤ word ∧ (H+1 : ℤ)*(2 : ℤ)^bits ≤ word := by
  intro L V bits
  change H ≤ 6*L at hH
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hbase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hbig (a : ℕ) (ha : a ≤ L*132) : 2^a ≤ (2*n)^132 := calc
    _ ≤ 2^(L*132) := Nat.pow_le_pow_right (by decide) ha
    _ = (2^L)^132 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hbase _
  have hHpow : H+1 ≤ 2^(6*L) :=
    (Nat.add_le_add_right hH 1).trans (Nat.succ_le_of_lt (Nat.lt_pow_self (by decide)))
  have hHVal : H ≤ V := (Nat.le_succ H).trans
    (hHpow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hLCM : Nat.lcmUpto H ≤ V := (walshRedistribution_lcm_le H).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hHVal,hLCM,hLCM.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),?_,?_⟩
  · have hsmall : 16 ≤ V := by
      change (2 : ℕ)^4 ≤ 2^(60*L)
      exact Nat.pow_le_pow_right (by decide) (show 4 ≤ 60*L by omega)
    have h : 8*V+16 ≤ (2*n)^132 := calc
      _ ≤ V*16 := by omega
      _ = 2^(60*L+4) := by rw [pow_add]; rfl
      _ ≤ _ := hbig _ (by omega)
    exact (by exact_mod_cast h : (8*V+16 : ℤ) ≤ (2*n : ℤ)^132).trans hWord
  · have h : (H+1)*2^bits ≤ (2*n)^132 := calc
      _ ≤ 2^(6*L)*2^bits := Nat.mul_le_mul_right _ hHpow
      _ = 2^(6*L+bits) := (pow_add ..).symm
      _ ≤ _ := hbig _ (by dsimp [bits]; omega)
    exact (by exact_mod_cast h : (H+1 : ℤ)*(2 : ℤ)^bits ≤ (2*n : ℤ)^132).trans hWord

open Filter APSP.PriceCertificate

/-- The canonical LCM normalizer retains the existing certified
normalization rate in every prime phase. -/
theorem walshWitnessLCMNormalizeFuel_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (phase : ℝ) (H : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
      (walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨K,hK,hBase⟩ := walshWitnessNormalizeFuel_le
  let C : ℝ := 2/Real.log 2
  let δ : ℝ := 1/10^13
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 3 (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K+120000*C^3+1,by positivity,?_⟩
  filter_upwards [hBase,hlog,eventually_ge_atTop (2 : ℕ)] with n hBase hlog hn
  intro x phase H hx hs hH
  let L : ℕ := Nat.log 2 n+1
  let r : ℝ := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : (Real.log n)^3 ≤ (n : ℝ)^δ := by
    have hThree : (Real.log n)^(3 : ℝ) = (Real.log n)^(3 : ℕ) := Real.rpow_natCast _ 3
    apply (le_abs_self _).trans
    simpa only [hThree, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ n) δ)] using hlog
  have hL : (L : ℝ) ≤ C*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,C] at h ⊢
    exact h
  have hRate : δ ≤ r := by
    dsimp [r]
    simp only [savedFullFoldPhaseSavings]
    norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : (L : ℝ)^3 ≤ C^3*(n : ℝ)^r := calc
    _ ≤ (C*Real.log n)^3 := pow_le_pow_left₀ (by positivity) hL _
    _ = C^3*(Real.log n)^3 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hnR hRate)) (by positivity)
  have hOne : (1 : ℝ) ≤ (n : ℝ)^r := Real.one_le_rpow hnR (by unfold δ at hRate; linarith)
  have hBudget := walshLCMTime_log_le (n := n) hH
  have hBase' := hBase x phase H hx hs hH
  have hTime : walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) ≤
      walshNormalizeRedistributedTime x.len x.s H+120000*L^3+1 := by
    unfold walshNormalizeLCMTime walshNormalizeRedistributedTime
    change walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 at hBudget
    omega
  change (walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) : ℝ) ≤
    (K+120000*C^3+1)*(n : ℝ)^r
  have hTimeR : (walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) : ℝ) ≤
      (walshNormalizeRedistributedTime x.len x.s H : ℝ)+120000*(L : ℝ)^3+1 := by
    exact_mod_cast hTime
  change (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤ K*(n : ℝ)^r at hBase'
  have hResult := mul_le_mul_of_nonneg_left hExtra (show (0 : ℝ) ≤ 120000 by norm_num)
  linarith only [hTimeR,hBase',hResult,hOne]

end APSPResearch

end

/-! ### merged from `OracleWalshRedistributionWeights` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Write the weights at the absolute orders a through H. The second
quotient advances the binomial recurrence without forming a factorial. -/
def walshRedistributionWeightStep (pQuot : ℕ) : Stmt :=
  .call pQuot [v 2,v 7,v 3,v 4] 9 ;;
  .store (v 5 +' v 0 +' v 8) (v 9) ;;
  .call pQuot [v 7 *' (v 0 +' v 8 +' k 1),v 8 +' k 1,v 3,v 4] 7

def walshRedistributionWeightsBody (pQuot : ℕ) : Stmt :=
  .set 6 (v 1 -' v 0 +' k 1) ;;
  .set 7 (k 1) ;;
  .for 8 (v 6) (walshRedistributionWeightStep pQuot) ;;
  .set 0 (k 0)

def walshRedistributionWeightsTime (a H bits : ℕ) : ℕ :=
  (H-a+1)*(2*exactQuotientTime bits+60)+20

/-- The exact integer weight can seed any row with the same private
count and target order. Orders below the threshold are handled by the
existing seed guard. -/
theorem walshRedistributionWeights_meets
    {lim : Limits} {P : Program} {d entry pQuot a H powers bits dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightsBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (ha : a ≤ H) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ lim.space)
    (hDst : dst+H+1 ≤ lim.space) (hApart : Apart (dst+a) (H-a+1) powers bits)
    (hBitLimit : H+2 ≤ bits) (hScaleLimit : Nat.lcmUpto H < 2^bits)
    (hWord : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [a,H,Nat.lcmUpto H,powers,bits,dst] μ
      (walshRedistributionWeightsTime a H bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        SameOutside μ out (dst+a) (H-a+1)) := by
  let scale := Nat.lcmUpto H
  let count := H-a+1
  let value (j : ℕ) := ((scale/(a+j).choose a : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ temp : ℤ, σ = ⟨frame [a,H,scale,powers,bits,dst,count,(a+j).choose a,j,temp],
      wrote μ (dst+a) value j⟩
  have hPowOne : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by decide)
  have hPowWord : (2 : ℤ)^bits ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPowOne).trans hWord
  have hCountWord : (count : ℤ) ≤ lim.word := by
    have h : count ≤ H+1 := by dsimp [count]; omega
    have hh := (Nat.lt_pow_self (n := H+1) (by decide : 1 < (2 : ℕ))).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show H+1 ≤ bits by omega))
    exact (by exact_mod_cast h.trans hh : (count : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
  have hDiff : (0 : ℤ) ≤ (H : ℤ)-a := by omega
  have hCountCast : (count : ℤ) = (H : ℤ)-a+1 := by
    simp [count,Nat.cast_sub ha]
  have hOne : (1 : ℤ) ≤ lim.word := hPowOne.trans hPowWord
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (by exact_mod_cast hScaleLimit.le : (scale : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
  have hChooseFit (d : ℕ) (hd : d ≤ H+1) : d.choose a < 2^bits := by
    exact ((Nat.choose_le_two_pow d a).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd)).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega))
  have hPowerTable (j : ℕ) (hj : j ≤ count) : Seg (wrote μ (dst+a) value j) powers (powList 2 bits) := by
    apply hTable.congr
    intro i hi
    rw [length_powList] at hi
    exact wrote_rest (by unfold Outside Apart at *; omega)
  have hStepTime : ∀ b : ℕ, 2*exactQuotientTime b+52+8 = 2*exactQuotientTime b+60 := by
    intro b
    omega
  apply Meets.of_body he
  unfold walshRedistributionWeightsBody walshRedistributionWeightsTime
  light_set (count : ℤ) using hCountCast
  light_set (1 : ℤ)
  let stepTime := 2*exactQuotientTime bits+52
  have hLoop : Ends lim P d (.for 8 (v 6) (walshRedistributionWeightStep pQuot))
      ⟨frame [a,H,scale,powers,bits,dst,count,1],μ⟩ (count*(stepTime+8)+6) (Inv count) := by
    refine Ends.for Inv count stepTime ?_ ?_ ?_ ?_ hCountWord (by simp [Expr.cost, show 1+stepTime+7 = stepTime+8 by omega])
    · refine ⟨0,?_⟩
      simp only [update_frame_setLocal,Nat.cast_zero,Nat.add_zero,Nat.choose_self,Nat.cast_one,wrote_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [a,H,scale,powers,bits,dst,count,1,0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨temp,rfl⟩ := hInv
      let ord := a+j
      let binom := ord.choose a
      let next := (ord+1).choose a
      let weight := scale/binom
      have hOrd : ord ≤ H := by dsimp [ord,count] at *; omega
      have hBinomPos : 0 < binom := Nat.choose_pos (Nat.le_add_right _ _)
      have hBinomFit : binom < 2^bits := hChooseFit ord (by omega)
      have hNextFit : next < 2^bits := hChooseFit (ord+1) (by omega)
      have hWeightFit : weight < 2^bits := (Nat.div_le_self _ _).trans_lt hScaleLimit
      have hDiv : binom ∣ scale := walshRedistribution_choose_dvd_lcm (Nat.le_add_right _ _) hOrd
      have hWeightEq : (binom : ℤ)*weight = (scale : ℤ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hDiv)
      have hBinomWord : (binom : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hBinomFit.le) (by positivity)).trans hWord
      have hWeightSpec := exactQuotient_meets (d := d+1) hq hBinomPos hWeightFit
        (hPowerTable j hj.le) hPowEnd hSpace hBinomWord
      have hNextEq : (binom : ℤ)*((ord : ℤ)+1) = ((j : ℤ)+1)*(next : ℤ) := by
        have h := Nat.choose_mul_succ_eq ord a
        have hSub : ord+1-a = j+1 := by dsimp [ord]; omega
        rw [hSub,Nat.mul_comm (Nat.choose (ord+1) a)] at h
        exact_mod_cast h
      have hIndexFit : j+1 ≤ 2^bits := by
        have hh : j+1 ≤ H+1 := by dsimp [count] at *; omega
        exact hh.trans ((Nat.lt_pow_self (n := H+1) (by decide : 1 < 2)).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hIndexW : ((j : ℤ)+1)*(2 : ℤ)^bits ≤ lim.word :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hIndexFit) (by positivity)).trans hWord
      have hNextW : |(binom : ℤ)*((ord : ℤ)+1)| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity),hNextEq]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hNextFit.le) (by positivity)).trans hIndexW
      have hOrdWord : ((ord : ℤ)+1) ≤ lim.word := by
        have hz : ((ord : ℤ)+1) ≤ (2 : ℤ)^bits := by
          exact_mod_cast ((show ord+1 ≤ H+1 by omega).trans
            ((Nat.lt_pow_self (n := H+1) (by decide : 1 < 2)).le.trans
              (Nat.pow_le_pow_right (by decide) (by omega))))
        exact hz.trans hPowWord
      have hWriteAddress : dst+a+j < lim.space := by dsimp [count] at *; omega
      have hAddressWord : ((dst+a+j : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hWriteAddress.le).trans hSpace
      have hAddressPrefixWord : ((dst+a : ℕ) : ℤ) ≤ lim.word := by omega
      have hWeightWord : (weight : ℤ) ≤ lim.word :=
        (by exact_mod_cast hWeightFit.le : (weight : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
      unfold walshRedistributionWeightStep
      light_call hWeightSpec using scale,ord,binom,hWeightEq with ret mem hRet
      obtain ⟨rfl,rfl⟩ := hRet
      light_store (dst+a+j) (weight : ℤ) using Nat.cast_add
      have hNextSpec := exactQuotient_meets (d := d+1) (scale := j+1) (quotient := next)
        hq (by omega) hNextFit (hPowerTable (j+1) hj) hPowEnd hSpace (by simpa using hIndexW)
      have hWrote : Function.update (wrote μ (dst+a) value j) (dst+a+j) (weight : ℤ) =
          wrote μ (dst+a) value (j+1) := wrote_succ
      rw [← hWrote] at hNextSpec
      have hNextNonneg : 0 ≤ ((a+j).choose a : ℤ)*((a : ℤ)+j+1) := by positivity
      have hNextAbs : |((a+j).choose a : ℤ)*((a : ℤ)+j+1)| ≤ lim.word := by
        simpa [ord,binom,Nat.cast_add] using hNextW
      have hNextEq' : ((a+j).choose a : ℤ)*((a : ℤ)+j+1) = ((j : ℤ)+1)*(next : ℤ) := by
        simpa [ord,binom,Nat.cast_add] using hNextEq
      have hOrdWord' : (a : ℤ)+j+1 ≤ lim.word := by
        simpa [ord,Nat.cast_add] using hOrdWord
      have hNextProd0 : 0 ≤ ((j : ℤ)+1)*(next : ℤ) := by positivity
      have hNextProdWord : ((j : ℤ)+1)*(next : ℤ) ≤ lim.word := by
        rw [← hNextEq',← abs_of_nonneg hNextNonneg]
        exact hNextAbs
      light_call hNextSpec using hNextEq',hNextAbs,hOrdWord,hWrote,Nat.cast_add with ret mem hRet
      obtain ⟨rfl,rfl⟩ := hRet
      refine ⟨rfl,weight,?_⟩
      simp [update_frame_setLocal,Nat.cast_add,next,ord,add_assoc]
      simpa only [Nat.add_assoc] using hWrote
    · exact fun _ _ h => h
    · rintro j σ hj _ ⟨temp,rfl⟩
      exact ⟨trivial,rfl⟩
  have hLoopTime : count*(stepTime+8)+6 = (H-a+1)*(2*exactQuotientTime bits+60)+6 := by
    simp only [stepTime,count,hStepTime]
  rw [hLoopTime] at hLoop
  refine Ends.pieceThen hLoop ?_ ?_
  · rintro σ ⟨temp,rfl⟩
    light_set (0 : ℤ)
    refine ⟨rfl,?_,?_⟩
    · intro j hj
      exact wrote_done (μ := μ) (dst := dst+a) (f := value) hj
    · intro j hj
      exact wrote_rest (μ := μ) (f := value) (show Outside (dst+a) count j from hj)
  · simp only [Expr.cost]
    omega

/-- Make a single LCM and reuse it for the entire order-indexed table. -/
def walshRedistributionWeightSetupBody (pLCM pWeights : ℕ) : Stmt :=
  .call pLCM [v 1,v 2,v 3,v 4] 6 ;;
  .call pWeights [v 0,v 1,v 6,v 3,v 4,v 5] 0

def walshRedistributionWeightSetupTime (a H V bits : ℕ) : ℕ :=
  walshLCMTime H V bits+walshRedistributionWeightsTime a H bits+20

theorem walshRedistributionWeightSetup_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hModWord : (8*V+16 : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hTable : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ fr)
    (hDst : dst+H+1 ≤ fr) (hApart : Apart (dst+a) (H-a+1) powers bits)
    (hBitLimit : H+2 ≤ bits) (hScaleLimit : Nat.lcmUpto H < 2^bits)
    (hVal : Nat.lcmUpto H ≤ V) (hH : H ≤ V)
    (hWord : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (walshRedistributionWeightSetupTime a H V bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  have hHBits : H+1 ≤ 2^bits :=
    (Nat.lt_pow_self (n := H+1) (by decide : 1 < (2 : ℕ))).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hProduct : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hHBits) (by positivity)).trans hWord
  have hLCM := walshLCM_meets (d := d+1) hl hg hm hq (by omega)
    hSpace hModWord hProduct hFree hTable hPowEnd hH hVal hScaleLimit
  apply Meets.of_body he
  unfold walshRedistributionWeightSetupBody walshRedistributionWeightSetupTime
  light_call hLCM with scale mem hScale
  obtain ⟨hScale,hKeep⟩ := hScale
  have hTable' : Seg mem powers (powList 2 bits) :=
    hTable.of_kept hKeep (by simpa only [length_powList] using hPowEnd)
  have hWeights := walshRedistributionWeights_meets (d := d+1) hw hq ha (by omega) hSpace
    hTable' (hPowEnd.trans (by omega)) (hDst.trans (by omega)) hApart hBitLimit hScaleLimit hWord
  refine Ends.callTo hWeights ?_ (by light_side [hScale]) (by omega) (by light_time)
  rintro ret out ⟨hRet,hData,hKeep'⟩
  exact ⟨hRet,hData,fun _ h => (hKeep' _ h.2).trans (hKeep _ h.1)⟩

def walshRedistributionWeightBits (H : ℕ) : ℕ := 10*H+3

/-- The order-indexed weight setup fits a cubic bound in the number of
private sites, including Euclidean common-multiple construction. -/
theorem walshRedistributionWeightSetupTime_poly (a H : ℕ) :
    walshRedistributionWeightSetupTime a H (2^(10*H)) (walshRedistributionWeightBits H) ≤
      2000*(H+1)^3 := by
  let V := 2^(10*H)
  have hLog : Nat.log 2 (V+1) ≤ 10*H+1 := by
    apply Nat.le_of_lt_succ
    have hpos : 0 < V+1 := Nat.zero_lt_succ _
    apply (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').2
    change V+1 < 2^(10*H+2)
    rw [pow_add]
    change V+1 < V*4
    have h : 0 < V := by dsimp [V]; positivity
    omega
  have hGcd : walshGcdTime H V ≤ H*(430*H+176)+10 := by
    unfold walshGcdTime
    exact Nat.add_le_add_right (Nat.mul_le_mul_left H (by omega)) 10
  unfold walshRedistributionWeightSetupTime
  calc
    _ ≤ (H*(H*(430*H+176)+10+(290*H+95)+88)+20)+
        ((H+1)*(2*(290*H+95)+60)+20)+20 := by
      apply Nat.add_le_add_right
      apply Nat.add_le_add
      · unfold walshLCMTime
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_left
        have hq : exactQuotientTime (walshRedistributionWeightBits H) = 290*H+95 := by
          unfold exactQuotientTime walshRedistributionWeightBits
          ring
        rw [hq]
        exact Nat.add_le_add_right (Nat.add_le_add_right hGcd _) _
      · unfold walshRedistributionWeightsTime
        apply Nat.add_le_add_right
        have hq : exactQuotientTime (walshRedistributionWeightBits H) = 290*H+95 := by
          unfold exactQuotientTime walshRedistributionWeightBits
          ring
        rw [hq]
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by nlinarith

/-- For logarithmically many private sites, all table arithmetic fits
a polynomial word magnitude. -/
theorem walshRedistributionWeightSetup_word_le {n H : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) :
    2^(2*walshRedistributionWeightBits H) ≤ (2*n)^126 := by
  have hbits : 2*walshRedistributionWeightBits H ≤ 126*walshDenseUnitDivBits n := by
    unfold walshRedistributionWeightBits walshDenseUnitDivBits
    omega
  calc
    _ ≤ 2^(126*walshDenseUnitDivBits n) := Nat.pow_le_pow_right (by decide) hbits
    _ = (2^walshDenseUnitDivBits n)^126 := by rw [Nat.mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (walshDenseUnitDivBits_pow hn).2 126

/-- Canonical power width and mod bound for the LCM-and-weight setup. -/
theorem walshRedistributionWeightSetup_canonical_exact_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := walshRedistributionWeightBits H
    let V := 2^(10*H)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    dst+H+1 ≤ fr → Apart (dst+a) (H-a+1) powers bits →
    (2 : ℤ)^(2*bits) ≤ lim.word →
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (walshRedistributionWeightSetupTime a H V bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  intro bits V hFree hTable hPowEnd hDst hApart hWord
  have hV : (1 : ℤ) ≤ V := by
    exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ V)
  have hPow : (2 : ℤ)^bits = 8*(V : ℤ) := by
    simp only [bits,walshRedistributionWeightBits,pow_add,V,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hProduct : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word := by
    simpa only [two_mul,pow_add] using hWord
  have hMod : (8*V+16 : ℤ) ≤ lim.word := by
    apply le_trans _ hProduct
    rw [hPow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hV)]
  have hVal : Nat.lcmUpto H ≤ V := walshRedistribution_lcm_le H
  have hH : H ≤ V := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hLimit : Nat.lcmUpto H < 2^bits := hVal.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by dsimp [bits,walshRedistributionWeightBits]; omega))
  exact walshRedistributionWeightSetup_meets he hl hg hm hq hw ha hDepth hSpace hMod hFree
    hTable hPowEnd hDst hApart (by dsimp [bits,walshRedistributionWeightBits]; omega)
    hLimit hVal hH hProduct

theorem walshRedistributionWeightSetup_canonical_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := walshRedistributionWeightBits H
    let V := 2^(10*H)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    dst+H+1 ≤ fr → Apart (dst+a) (H-a+1) powers bits →
    (2 : ℤ)^(2*bits) ≤ lim.word →
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (2000*(H+1)^3)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  intro bits V hFree hTable hPowEnd hDst hApart hWord
  exact (walshRedistributionWeightSetup_canonical_exact_meets he hl hg hm hq hw ha hDepth
    hSpace hFree hTable hPowEnd hDst hApart hWord).mono
    (walshRedistributionWeightSetupTime_poly a H) (fun _ _ h => h)

end APSPResearch

end

/-! ### merged from `SelectorHighProductSquaredBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter APSP.PriceCertificate

/-- A squared logarithmic quotient-width cap can be paid from any positive
exponent allowance. This permits widths large enough for factorial scaling. -/
theorem selectorHighProductSquaredReadFuel_le (degree : ℕ) (C δ : ℝ)
    (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (rate : ℝ),
      bits ≤ degree*(Nat.log 2 n+1)^2 →
      (rows : ℝ) ≤ C*(n : ℝ)^rate →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(rate+δ) := by
  let D : ℝ := (2/Real.log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnsmall hn
  intro bits rows rate hbits hrows
  let L := Nat.log 2 n+1
  have hLone : 1 ≤ L^2 := Nat.succ_le_of_lt (by unfold L; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : (Real.log n)^2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hnsmall
  have hlogLevel := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num [L] at hlogLevel ⊢; exact hlogLevel
  have hl : (L : ℝ)^2 ≤ D*(n : ℝ)^δ := calc
    _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hL 2
    _ = D*(Real.log n)^2 := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hD
  have hb : 16*bits+52 ≤ (16*degree+52)*L^2 := by
    have hbase : 52 ≤ 52*L^2 := by simpa using Nat.mul_le_mul_left 52 hLone
    change bits ≤ degree*L^2 at hbits
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  calc
    _ ≤ (16*(degree : ℝ)+52)*(L : ℝ)^2*rows := by exact_mod_cast Nat.mul_le_mul_right rows hb
    _ ≤ (16*(degree : ℝ)+52)*(D*(n : ℝ)^δ)*(C*(n : ℝ)^rate) := by gcongr
    _ = _ := by rw [Real.rpow_add hpos]; unfold D; ring

theorem selectorHighProductSquaredReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      bits ≤ degree*(Nat.log 2 n+1)^2 →
      (rows : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductSquaredReadFuel_le degree C (1/10^13) hC (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hbound hn
  intro bits rows phase localRate hphase hRate hbits hrows
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate' := savedHighSparseIncidenceExponent_le_read phase localRate (1/10^13) hphase hRate le_rfl
  exact (hbound bits rows _ hbits hrows).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate') (by positivity))

/-- Apply the squared-logarithmic bound to the actual heterogeneous
dispatch rows, including repetitions of a physical coefficient. -/
theorem selectorScheduledSquaredReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (w total incidences columns qBits : ℕ)
      (jobs : ℕ → SelectorTileScheduledJob w)
      (assign : SelectorScheduledRow (total := total) jobs → Fin incidences × Fin columns)
      (phase localRate : ℝ),
      Function.Injective assign →
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ j < total, (jobs j).d.bits ≤ qBits) →
      qBits ≤ degree*(Nat.log 2 n+1)^2 →
      ((incidences*columns : ℕ) : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ j ∈ Finset.range total, (((16*(jobs j).d.bits+52)*(jobs j).b.count : ℕ) : ℝ)) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductSquaredReadFuel_saved degree C hC] with n hbudget
  intro w total incidences columns qBits jobs assign phase localRate
    hAssign hphase hRate hBits hqBits hcount
  have hCard := selectorScheduledRowCount_le jobs assign hAssign
  have hCount : ((∑ j ∈ Finset.range total, (jobs j).b.count : ℕ) : ℝ) ≤
      C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) :=
    (Nat.cast_le.mpr hCard).trans hcount
  have hSum : (∑ j ∈ Finset.range total, (16*(jobs j).d.bits+52)*(jobs j).b.count) ≤
      (16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hbit := hBits j (Finset.mem_range.mp hj)
    gcongr
  refine (show _ ≤ (((16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) : ℕ) : ℝ) by
    exact_mod_cast hSum).trans ?_
  exact hbudget qBits _ phase localRate hphase hRate hqBits hCount

/-- A strict quotient bound may need one more bit than the signed Walsh
accumulator's magnitude exponent. The factorial-dependent width from that
bound lies under the squared-logarithmic ledger cap. -/
theorem selectorWalshFactorialQuotientBits_le {n bits : ℕ}
    (hbits : let L := Nat.log 2 n+1; bits ≤ 72*L+6*L*Nat.size (6*L)+1) :
    bits ≤ 109*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hLsq : L ≤ L^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left L hL
  have hLsq1 : 1 ≤ L^2 := hL.trans hLsq
  have hSize : Nat.size (6*L) ≤ 6*L := Nat.size_le.mpr Nat.lt_two_pow_self
  have hprod := Nat.mul_le_mul_left (6*L) hSize
  change bits ≤ 72*L+6*L*Nat.size (6*L)+1 at hbits
  change bits ≤ 109*L^2
  calc
    _ ≤ 72*L+(6*L)*(6*L)+1 := by omega
    _ = 72*L+36*L^2+1 := by ring
    _ ≤ 109*L^2 := by omega

end APSPResearch

end

/-! ### merged from `OracleWalshTrialFuel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter APSP.PriceCertificate

/-- One complete block-major low request schedule. Additional band slots
must be supplied explicitly, with an injective label for every actual call. -/
structure WitnessLowRequests (x : OracleInst) (hp : 0 < x.p) (Job : Type*) (slots : ℕ) where
  calls : Finset Job
  index : Job → ℕ
  threshold : Job → ℕ
  len : Job → ℕ → ℕ
  route : Job → Fin (walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)) × Fin x.n × Fin x.n × Fin slots
  routeInjective : Set.InjOn route (↑calls : Set Job)
  thresholdPos : ∀ j ∈ calls, 0 < threshold j
  thresholdHalf : ∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits
  thresholdRate : ∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
    (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)
  thresholdFits : ∀ j ∈ calls, threshold j ≤ Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits)
  order : ∀ j ∈ calls, ∀ i : Fin (threshold j), Fin (len j i.val) ≃
    SelectorLowDotJob (oracleUnitPackedLayout x (index j) hp).middleBits i.val

def WitnessLowRequests.fuel {x : OracleInst} {hp : 0 < x.p} {Job : Type*} {slots : ℕ}
    (schedule : WitnessLowRequests x hp Job slots) : ℕ :=
  ∑ j ∈ schedule.calls, selectorLowEntryTime
    (Fintype.card (LowRunSite (oracleUnitPackedLayout x (schedule.index j) hp).middleBits))
    (schedule.threshold j) (schedule.len j)

theorem WitnessLowRequests.card_le {x : OracleInst} {hp : 0 < x.p} {Job : Type*} {slots : ℕ}
    (schedule : WitnessLowRequests x hp Job slots) (hn : 1 ≤ x.n) :
    (schedule.calls.card : ℝ) ≤ (2*slots)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  have hf := Finset.card_le_card_of_injOn schedule.route (fun _ _ => Finset.mem_univ _) schedule.routeInjective
  rw [Finset.card_univ] at hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hf
  calc
    _ ≤ ((walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n : ℕ) : ℝ)*slots := by
      have h : schedule.calls.card ≤ (walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n)*slots := by
        simpa only [Nat.mul_assoc] using hf
      exact_mod_cast h
    _ ≤ (2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent))*slots :=
      mul_le_mul_of_nonneg_right (selectorWitnessBlockMajorRequests_le hn) (by positivity)
    _ = _ := by ring

/-- The exact raw table encoder and scalar low readout supply entries 7
and 8 of the same trial ledger, with a shared reserve for equality stages. -/
theorem walshWitnessTrialEncoderLowFuel_le {Job : Type*} (slots cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (low : WitnessLowRequests x hp Job slots),
        x.n = n → 0 < x.s → x.s ≤ fullFoldWitnessBlock n →
        ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := η*(factors.length : ℝ)
        let rates := savedFullFoldPhaseSavings phase
        (walshRawPackedTrialTablesTime x hp : ℝ) ≤
          K*(n : ℝ)^(3-rates.get ⟨7, by simp [rates, savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) ∧
        (low.fuel : ℝ) ≤ K*(n : ℝ)^(3-rates.get ⟨8, by simp [rates, savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) := by
  obtain ⟨Kenc,N,hKenc,hencoder⟩ := walshRawPackedTrialTablesFuel_witness cutoff gapBits
    hcut hgap weightC weightA hweightC hweightA
  obtain ⟨Klow,hKlow,hlow⟩ := selectorWitnessLowEntryFuel_le (Job := Job) cutoff gapBits
    hcut hgap (2*slots) (1/10^13) 0 (by positivity) (by norm_num)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop N)
  refine ⟨max Kenc Klow, hKenc.trans (le_max_left _ _), ?_⟩
  filter_upwards [hlarge,hlow,eventually_ge_atTop (1 : ℕ)] with n hlarge hlow hn
  intro x hp factors low hx hs hblock hweights hmodulus hlen hpool η phase rates
  have hnX : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hphase : fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds = phase := by
    dsimp [phase, η]
    ring
  have hsn : x.s ≤ x.n := by rw [hx]; exact hblock.trans (fullFoldWitnessBlock_bounds hn).2.2.2
  have henc := hencoder x hp factors hnX (by simpa only [hx] using hlarge) hs hsn
    (by simpa only [hx] using hweights) hmodulus hlen (by simpa only [hx] using hpool)
  dsimp only at henc
  rw [hx,hphase] at henc
  have hrc := low.card_le hnX
  rw [hx] at hrc
  have hlo := hlow x hp factors hx hs hblock hmodulus hlen hpool low.calls low.index low.threshold low.len
    low.thresholdPos low.thresholdHalf low.thresholdRate low.thresholdFits low.order
    (by simpa only [sub_zero] using hrc)
  constructor
  · refine henc.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hnR ?_)
      (by positivity) (hKenc.trans (le_max_left _ _)))
    linarith
  · rw [WitnessLowRequests.fuel, Nat.cast_sum]
    refine hlo.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hnR ?_)
      (by positivity) (hKlow.trans (le_max_right _ _)))
    have hη := selectorLowPoolAllowance_le (δ := 1/10^13) le_rfl
    change 1/10^13 + η ≤ (1 : ℝ)/(2*10^12) at hη
    linarith only [hη]

/-- The certified list of good restrictions and the shared shift cover
used by one packed trial. -/
structure WitnessAxisTranslations (x : OracleInst) (hp : 0 < x.p) where
  index : ℕ
  cap : ℕ
  requestBits : ℕ
  good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits
    (oracleUnitPackedLayout x index hp).outerBits)
  matrix : Matrix (Fin (oracleUnitPackedLayout x index hp).middleBits)
    (Fin ((oracleUnitPackedLayout x index hp).middleBits+(oracleUnitPackedLayout x index hp).outerBits)) (ZMod 2)
  certified : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex
    (oracleUnitPackedLayout x index hp).middleBits (oracleUnitPackedLayout x index hp).outerBits Q) matrix = true

def WitnessAxisTranslations.fuel {x : OracleInst} {hp : 0 < x.p} (t : WitnessAxisTranslations x hp) : ℕ :=
  let shifts := (walshTranslationList t.good t.matrix t.cap t.requestBits).length
  t.good.card^2*walshTwoAxisTranslationTime (oracleUnitPackedLayout x t.index hp).middleBits shifts shifts

/-- Size parameters for the executable sparse high router. Shared inverse
construction is accounted for separately from its per-incidence work. -/
structure WitnessSparseHighRoute where
  a : ℕ
  b : ℕ
  depth : ℕ
  occurrences : ℕ
  rows : ℕ
  tags : ℕ
  groups : ℕ
  levelsC : ℕ
  levelsL : ℕ
  levelsR : ℕ
  localRate : ℝ

def WitnessSparseHighRoute.fuel (r : WitnessSparseHighRoute) : ℕ :=
  selectorHighSparseTagRoutingFuel r.a r.b r.depth r.occurrences r.rows r.tags r.groups
    r.levelsC r.levelsL r.levelsR - selectorSharedTensorInverseTime r.a r.b r.depth

abbrev WitnessSparseHighRoute.Priced (r : WitnessSparseHighRoute) (n degree : ℕ) (C phase : ℝ) : Prop :=
  r.localRate ≤ savedHighSparseReadBudget ∧
  r.rows ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n ∧
  r.tags ≤ r.occurrences ∧ r.groups ≤ r.occurrences ∧
  r.levelsC+r.levelsL+r.levelsR ≤ degree*(Nat.log 2 n+1) ∧
  (r.occurrences : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase r.localRate)

theorem walshWitnessSparseHighRouteFuel_le (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : WitnessSparseHighRoute) (phase : ℝ),
      0 ≤ phase → r.Priced n degree C phase →
      (r.fuel : ℝ) ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  refine ⟨1425+266*C+(70*(degree : ℝ)+915)*C*(2/Real.log 2),by positivity,?_⟩
  filter_upwards [selectorHighSparseTagRoutingFuel_saved degree C hC] with n hf
  intro r phase hphase ⟨hRate,hRows,hTags,hGroups,hLevels,hOccurrences⟩
  have h := hf r.a r.b r.depth r.occurrences r.rows r.tags r.groups r.levelsC r.levelsL r.levelsR
    phase r.localRate hphase hRate hRows hTags hGroups hLevels hOccurrences
  rw [selectorHighSparseTagRoutingFuel_eq] at h
  unfold WitnessSparseHighRoute.fuel
  rw [selectorHighSparseTagRoutingFuel_eq]
  simp only [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_add] at h ⊢
  linarith

/-- The quotient pass visits one physical row per scheduled
incidence/column assignment, with the size of the word machine allowed
to vary with the trial. -/
structure WitnessHighQuotientSchedule (r : WitnessSparseHighRoute) where
  wordWidth : ℕ
  total : ℕ
  columns : ℕ
  bits : ℕ
  jobs : ℕ → SelectorTileScheduledJob wordWidth
  assignment : SelectorScheduledRow (total := total) jobs → Fin r.occurrences × Fin columns
  injective : Function.Injective assignment
  quotientBits : ∀ j < total, (jobs j).d.bits ≤ bits

def WitnessHighQuotientSchedule.fuel {r : WitnessSparseHighRoute}
    (s : WitnessHighQuotientSchedule r) : ℕ :=
  ∑ j ∈ Finset.range s.total, (16*(s.jobs j).d.bits+52)*(s.jobs j).b.count

abbrev WitnessHighQuotientSchedule.Priced {r : WitnessSparseHighRoute}
    (s : WitnessHighQuotientSchedule r) (n degree : ℕ) (C phase : ℝ) : Prop :=
  s.bits ≤ degree*(Nat.log 2 n+1)^2 ∧
  ((r.occurrences*s.columns : ℕ) : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase r.localRate)

theorem walshWitnessSparseHighReadsFuel_le (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : WitnessSparseHighRoute)
      (s : WitnessHighQuotientSchedule r) (phase : ℝ),
      0 ≤ phase → r.Priced n degree C phase → s.Priced n degree C phase →
      ((r.fuel+s.fuel : ℕ) : ℝ) ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  obtain ⟨routeC,hRoute,hRouteFuel⟩ := walshWitnessSparseHighRouteFuel_le degree C hC
  let quotientC : ℝ := (16*(degree : ℝ)+52)*C*(2/Real.log 2)^2
  refine ⟨routeC+quotientC,add_nonneg hRoute (by unfold quotientC; positivity),?_⟩
  filter_upwards [hRouteFuel,selectorScheduledSquaredReadFuel_saved degree C hC] with n hroute hquot
  intro r s phase hphase hr ⟨hBits,hRows⟩
  have h := hquot s.wordWidth s.total r.occurrences s.columns s.bits s.jobs s.assignment
    phase r.localRate s.injective hphase hr.1 s.quotientBits hBits hRows
  simpa only [Nat.cast_add,WitnessHighQuotientSchedule.fuel,add_mul,quotientC,Nat.cast_sum] using
    add_le_add (hroute r phase hphase hr) h

/-- Charge normalization, the raw encoder, translation tables, scalar
low work, sparse high routing, and exact quotient decoding to the
verified trial ledger. The remaining high-read allowance pays for
other work such as the rectangular product core. -/
theorem walshWitnessPhaseWorkWithNormalize_le {Job Config : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC)
    (normalization : ℕ → OracleInst → ℕ → Config → ℕ)
    (validConfig : ℕ → Config → Prop)
    (hNormalization : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (phase : ℝ) (H : ℕ) (config : Config),
        x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
        validConfig n config →
        (normalization n x H config : ℝ) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ) (configFor : ℕ × ℕ → Config),
        (∀ trial ∈ attempts, validConfig n (configFor trial)) →
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          ∀ trial ∈ attempts, ∀ term : Fin (savedFullFoldPhaseSavings (phase trial)).length,
            (if term.val = 2 then (normalization n (instanceFor trial) (privateCount trial) (configFor trial) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12)) := by
  obtain ⟨nativeC,hNative,hFuel⟩ := walshWitnessTrialEncoderLowFuel_le (Job := Job) slots
    cutoff gapBits hcut hgap weightC weightA hweightC hweightA
  obtain ⟨normC,hNorm,hNormalize⟩ := hNormalization
  obtain ⟨translationC,hTranslationC,hTranslation⟩ :=
    walshWitnessAllAxisTranslationsTime_le cutoff gapBits hcut hgap (1/100) (by norm_num)
  obtain ⟨routingC,hRoutingC,hRouting⟩ := walshWitnessSparseHighReadsFuel_le degree routeC hRouteC
  let C := max normC (max (nativeC+translationC) (otherC+routingC))
  have hC : 0 ≤ C := hNorm.trans (le_max_left _ _)
  have hCombinedC : nativeC+translationC ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hNativeC : nativeC ≤ C := (le_add_of_nonneg_right hTranslationC).trans hCombinedC
  have hReadC : otherC+routingC ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hOtherC : otherC ≤ C := (le_add_of_nonneg_right hRoutingC).trans hReadC
  refine ⟨C,hC,?_⟩
  filter_upwards [hFuel,hNormalize,hTranslation,hRouting,eventually_ge_atTop (1 : ℕ)] with
    n hf hNormFuel hTranslationFuel hRoutingFuel hnOne
  intro attempts instanceFor hp factors low translations routing quotients privateCount configFor
    hConfig htrial hPrivate η phase hPriced other hother
  intro trial ht term
  obtain ⟨hn,hs,hblock,hweights,hmod,hlen,hpool⟩ := htrial trial ht
  have hBlockLe : (instanceFor trial).s ≤ fullFoldWitnessBlock n := le_of_eq hblock
  obtain ⟨hEncoder,hLow⟩ := hf (instanceFor trial) (hp trial) (factors trial) (low trial)
    hn hs hBlockLe hweights hmod hlen hpool
  by_cases hm : term.val = 2
  · have hindex : term = ⟨2, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext hm
    subst term
    exact (hNormFuel (instanceFor trial) (phase trial) (privateCount trial) (configFor trial) hn hblock (hPrivate trial ht) (hConfig trial ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · by_cases hrouting : term.val = 5
    · have hindex : term = ⟨5, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext hrouting
      subst term
      have hη : 0 ≤ η := by
        dsimp [η]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      have hphase0 : 0 ≤ phase trial := mul_nonneg hη (by positivity)
      have hRoute := hRoutingFuel (routing trial) (quotients trial) (phase trial) hphase0
        (hPriced trial ht).1 (hPriced trial ht).2
      have hBase : (1 : ℝ) ≤ n := by exact_mod_cast hnOne
      have hRoute' : (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ) ≤ routingC*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings (phase trial)).get ⟨5, by simp [savedFullFoldPhaseSavings]⟩-
            η+1/(2*10^12)) := by
        refine hRoute.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBase ?_) hRoutingC)
        unfold savedHighSparsePerTrialReadExponent η
        linarith
      have hOther := hother trial ht ⟨5, by simp [savedFullFoldPhaseSavings]⟩
        (by change (5 : ℕ) ≠ 2; decide) (by change (5 : ℕ) ≠ 7; decide)
        (by change (5 : ℕ) ≠ 8; decide)
      simp only [hm, ite_false]
      exact (add_le_add hOther hRoute').trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hReadC (by positivity))
    · by_cases he : term.val = 7
      · have hindex : term = ⟨7, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext he
        subst term
        simp only [hm, hrouting, ite_false]
        let t := translations trial
        have hAxis := hTranslationFuel (instanceFor trial) (hp trial) (factors trial)
          hn hs hBlockLe hmod hlen hpool t.index t.cap t.requestBits t.good t.matrix t.certified
        have hPhase : fullFoldWitnessBlockExponent*(factors trial).length/fullFoldWitnessPrimeRounds =
            phase trial := by dsimp [phase,η]; ring
        change (t.fuel : ℝ) ≤ _ at hAxis
        rw [hPhase] at hAxis
        have hη : 0 ≤ η := by
          dsimp [η]
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        have hphase0 : 0 ≤ phase trial := mul_nonneg hη (by positivity)
        have hphase : phase trial ≤ fullFoldWitnessBlockExponent := by
          calc
            _ ≤ η*(fullFoldWitnessPrimeRounds : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hη
            _ = _ := by
              dsimp [η]
              norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        have hr := walshAllAxisTranslationRate_le_saved (phase trial) hphase0 hphase
        have hBase : (1 : ℝ) ≤ n := by exact_mod_cast hnOne
        have hAxis' : (t.fuel : ℝ) ≤ translationC*(n : ℝ)^
            (3-(savedFullFoldPhaseSavings (phase trial)).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
              η+1/(2*10^12)) := by
          refine hAxis.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBase ?_) hTranslationC)
          change _ ≤ _ at hr
          linarith only [hr]
        rw [Nat.cast_add]
        exact (add_le_add hEncoder hAxis').trans
          (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hCombinedC (by positivity))
      · by_cases hl : term.val = 8
        · have hindex : term = ⟨8, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext hl
          subst term
          simp only [hm, hrouting, he, ite_false]
          exact hLow.trans (mul_le_mul_of_nonneg_right hNativeC (by positivity))
        · simp only [hm, hrouting, he, hl, ite_false]
          exact (hother trial ht term hm he hl).trans (mul_le_mul_of_nonneg_right hOtherC (by positivity))

/-- Sum the per-phase costs over the allowed prime-trial schedule. -/
theorem walshWitnessEqualityWorkWithNormalize_le {Job Config : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC)
    (normalization : ℕ → OracleInst → ℕ → Config → ℕ)
    (validConfig : ℕ → Config → Prop)
    (hNormalization : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (phase : ℝ) (H : ℕ) (config : Config),
        x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
        validConfig n config →
        (normalization n x H config : ℝ) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ incidences ≤ n^degree,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ) (configFor : ℕ × ℕ → Config),
        (∀ trial ∈ attempts, validConfig n (configFor trial)) →
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        attempts ⊆ (Finset.range (Nat.log 2 incidences+1)) ×ˢ
          (foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
            (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)).toFinset →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term,
            if term.val = 2 then (normalization n (instanceFor trial) (privateCount trial) (configFor trial) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  obtain ⟨C,hC,hPhases⟩ := walshWitnessPhaseWorkWithNormalize_le (Job := Job)
    slots degree cutoff gapBits hcut hgap weightC weightA otherC hweightC hweightA routeC hRouteC
    normalization validConfig hNormalization
  let K := 11*C*(((degree : ℝ)+1)/Real.log 2)*(2*cutoff+72*gapBits)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [hPhases,savedFullFoldEqualityTrialWork_le degree cutoff gapBits C hC hcut hgap] with
    n hPhases hAll
  intro incidences hInc attempts instanceFor hp factors low translations routing quotients privateCount configFor
    hConfig hTrial hPrivate hAttempts η phase hPriced other hOther
  exact hAll incidences hInc attempts (fun trial => (factors trial).length)
    (fun trial ht => (hTrial trial ht).2.2.2.2.2.1) hAttempts _
    (hPhases attempts instanceFor hp factors low translations routing quotients privateCount configFor
      hConfig hTrial hPrivate hPriced other hOther)

/-- The original factorial normalization instantiation. -/
theorem walshWitnessEqualityWork_le {Job : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ incidences ≤ n^degree,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ),
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        attempts ⊆ (Finset.range (Nat.log 2 incidences+1)) ×ˢ
          (foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
            (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)).toFinset →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term,
            if term.val = 2 then (walshNormalizeRedistributedTime (instanceFor trial).len (instanceFor trial).s (privateCount trial) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  obtain ⟨K,hK,hWork⟩ := walshWitnessEqualityWorkWithNormalize_le (Job := Job) (Config := Unit)
    slots degree cutoff gapBits hcut hgap weightC weightA otherC hweightC hweightA routeC hRouteC
    (fun _ x H _ => walshNormalizeRedistributedTime x.len x.s H) (fun _ _ => True) (by
      obtain ⟨C,hC,hFuel⟩ := walshWitnessNormalizeFuel_le
      refine ⟨C,hC,?_⟩
      filter_upwards [hFuel] with n hf
      exact fun x phase H _ hx hs hH _ => hf x phase H hx hs hH)
  exact ⟨K,hK,hWork.mono (fun _ h incidences hInc attempts instanceFor hp factors low translations routing
    quotients privateCount => h incidences hInc attempts instanceFor hp factors low translations routing
      quotients privateCount (fun _ => ()) (fun _ _ => trivial))⟩

/-- The trial ledger with executable polynomial-word LCM normalization. -/
theorem walshWitnessLCMEqualityWork_le {Job : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ incidences ≤ n^degree,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ),
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        attempts ⊆ (Finset.range (Nat.log 2 incidences+1)) ×ˢ
          (foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
            (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)).toFinset →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term,
            if term.val = 2 then (walshNormalizeLCMTime (instanceFor trial).len (instanceFor trial).s
              (privateCount trial) (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  obtain ⟨K,hK,hWork⟩ := walshWitnessEqualityWorkWithNormalize_le (Job := Job) (Config := Unit)
    slots degree cutoff gapBits hcut hgap weightC weightA otherC hweightC hweightA routeC hRouteC
    (fun n x H _ => walshNormalizeLCMTime x.len x.s H
      (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1)) (fun _ _ => True) (by
      obtain ⟨C,hC,hFuel⟩ := walshWitnessLCMNormalizeFuel_le
      refine ⟨C,hC,?_⟩
      filter_upwards [hFuel] with n hf
      exact fun x phase H _ hx hs hH _ => hf x phase H hx hs hH)
  exact ⟨K,hK,hWork.mono (fun _ h incidences hInc attempts instanceFor hp factors low translations routing
    quotients privateCount => h incidences hInc attempts instanceFor hp factors low translations routing
      quotients privateCount (fun _ => ()) (fun _ _ => trivial))⟩

/-- A polynomial-logarithmic family of weight tables and the LCM
normalizer fit together in the normalization allowance. -/
theorem walshWitnessLCMNormalizeWithWeightsFuel_le {Table : Type*} (degree : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (phase : ℝ) (H : ℕ) (tables : Finset Table)
        (order privateCount : Table → ℕ),
        x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
        tables.card ≤ (Nat.log 2 n+1)^degree →
        (∀ j ∈ tables, privateCount j ≤ 6*(Nat.log 2 n+1)) →
        ((walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
          ∑ j ∈ tables, walshRedistributionWeightSetupTime (order j) (privateCount j)
            (2^(10*privateCount j)) (walshRedistributionWeightBits (privateCount j)) : ℕ) : ℝ) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨K,hK,hNormal⟩ := walshWitnessLCMNormalizeFuel_le
  let C := 2/Real.log 2
  let δ : ℝ := 1/10^13
  have hC : 0 ≤ C := by unfold C; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop ((degree+3 : ℕ) : ℝ)
      (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K+686000*C^(degree+3),by positivity,?_⟩
  filter_upwards [hNormal,hLog,eventually_ge_atTop (2 : ℕ)] with n hNormal hLog hn
  intro x phase H tables order privateCount hx hs hH hCard hSize
  let L := Nat.log 2 n+1
  let rate : ℝ := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hL : (L : ℝ) ≤ C*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,C] at h ⊢
    exact h
  have hRate : δ ≤ rate := by
    dsimp [rate]
    simp only [savedFullFoldPhaseSavings]
    norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hSmall : (Real.log n)^(degree+3) ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ n) δ)] using hLog
  have hSum :
      (∑ j ∈ tables, walshRedistributionWeightSetupTime (order j) (privateCount j)
        (2^(10*privateCount j)) (walshRedistributionWeightBits (privateCount j))) ≤
        686000*L^(degree+3) := calc
    _ ≤ ∑ _ ∈ tables, 686000*L^3 := by
      apply Finset.sum_le_sum
      intro j hj
      refine (walshRedistributionWeightSetupTime_poly _ _).trans ?_
      have hjL := hSize j hj
      change privateCount j ≤ 6*L at hjL
      have hl : 1 ≤ L := by simp [L]
      calc
        _ ≤ 2000*(7*L)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 686000*L^3 := by ring
    _ = tables.card*(686000*L^3) := by simp
    _ ≤ L^degree*(686000*L^3) := Nat.mul_le_mul_right _ hCard
    _ = _ := by rw [pow_add]; ring
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hGrowth : (L : ℝ)^(degree+3) ≤ C^(degree+3)*(n : ℝ)^rate := calc
    _ ≤ (C*Real.log n)^(degree+3) := pow_le_pow_left₀ (by positivity) hL _
    _ = C^(degree+3)*(Real.log n)^(degree+3) := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hSmall.trans (Real.rpow_le_rpow_of_exponent_le hnR hRate)) (by positivity)
  push_cast
  rw [← Nat.cast_sum, add_mul]
  apply add_le_add (hNormal x phase H hx hs hH)
  exact (by exact_mod_cast hSum : _ ≤ 686000*(L : ℝ)^(degree+3)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGrowth (by norm_num))

/-- Weight tables depend only on target order and private-site count.
Caching by this pair gives a polynomial-logarithmic inventory. -/
theorem walshRedistributionWeightInventory_card_le {n : ℕ} (hn : 2 ≤ n)
    (tables : Finset (ℕ × ℕ))
    (hTable : ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) :
    tables.card ≤ (Nat.log 2 n+1)^8 := by
  let L := Nat.log 2 n+1
  have hlog : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hn)
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hSide : 6*L+1 ≤ L^4 := by
    have hCube : 7 ≤ L^3 := (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_left hL _)
    calc
      _ ≤ 7*L := by omega
      _ ≤ L^3*L := Nat.mul_le_mul_right _ hCube
      _ = _ := (pow_succ L 3).symm
  have hSubset : tables ⊆ Finset.range (6*L+1) ×ˢ Finset.range (6*L+1) := by
    intro j hj
    have h := hTable j hj
    change _ ∧ j.2 ≤ 6*L at h
    rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
    omega
  calc
    _ ≤ (Finset.range (6*L+1) ×ˢ Finset.range (6*L+1)).card := Finset.card_le_card hSubset
    _ = (6*L+1)*(6*L+1) := by simp
    _ ≤ L^4*L^4 := Nat.mul_le_mul hSide hSide
    _ = _ := (pow_add L 4 4).symm

set_option maxRecDepth 2048 in
/-- Full witness ledger with the executable LCM normalizer and the
weight-table inventory of each trial, charged at their actual costs. -/
theorem walshWitnessLCMWeightedEqualityWork_le {Job : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ incidences ≤ n^degree,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ) (tables : ℕ × ℕ → Finset (ℕ × ℕ)),
        (∀ trial ∈ attempts, ∀ j ∈ tables trial, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) →
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        attempts ⊆ (Finset.range (Nat.log 2 incidences+1)) ×ˢ
          (foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
            (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)).toFinset →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term,
            if term.val = 2 then ((walshNormalizeLCMTime (instanceFor trial).len (instanceFor trial).s
              (privateCount trial) (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
              ∑ j ∈ tables trial, walshRedistributionWeightSetupTime j.1 j.2
                (2^(10*j.2)) (walshRedistributionWeightBits j.2) : ℕ) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(29913519478954/10^13 : ℝ) :=
  walshWitnessEqualityWorkWithNormalize_le (Job := Job) (Config := Finset (ℕ × ℕ)) slots degree cutoff gapBits hcut hgap weightC weightA
    otherC hweightC hweightA routeC hRouteC
    (fun n x H (tables : Finset (ℕ × ℕ)) => walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
      ∑ j ∈ tables, walshRedistributionWeightSetupTime j.1 j.2
        (2^(10*j.2)) (walshRedistributionWeightBits j.2))
    (fun n (tables : Finset (ℕ × ℕ)) => ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) (by
      obtain ⟨C,hC,hFuel⟩ := walshWitnessLCMNormalizeWithWeightsFuel_le (Table := ℕ × ℕ) 8
      refine ⟨C,hC,?_⟩
      filter_upwards [hFuel,eventually_ge_atTop (2 : ℕ)] with n hf hn
      intro x phase H tables hx hs hH hTables
      exact hf x phase H tables Prod.fst Prod.snd hx hs hH
        (walshRedistributionWeightInventory_card_le hn tables hTables) (fun j hj => (hTables j hj).2))

set_option maxRecDepth 2048 in
/-- Per-phase bounds for the executable LCM normalization and cached
weight tables, before summing over the host prime schedule. -/
theorem walshWitnessLCMWeightedPhaseWork_le {Job : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (attempts : Finset (ℕ × ℕ)) (instanceFor : ℕ × ℕ → OracleInst)
        (hp : ∀ trial, 0 < (instanceFor trial).p) (factors : ℕ × ℕ → List ℕ)
        (low : ∀ trial, WitnessLowRequests (instanceFor trial) (hp trial) Job slots)
        (translations : ∀ trial, WitnessAxisTranslations (instanceFor trial) (hp trial))
        (routing : ℕ × ℕ → WitnessSparseHighRoute)
        (quotients : ∀ trial, WitnessHighQuotientSchedule (routing trial))
        (privateCount : ℕ × ℕ → ℕ) (tables : ℕ × ℕ → Finset (ℕ × ℕ)),
        (∀ trial ∈ attempts, ∀ j ∈ tables trial, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) →
        (∀ trial ∈ attempts, let x := instanceFor trial
          x.n = n ∧ 0 < x.s ∧ x.s = fullFoldWitnessBlock n ∧
          ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA ∧ x.p ≤ (factors trial).prod ∧
          (factors trial).length ≤ fullFoldWitnessPrimeRounds ∧
          ∀ q ∈ factors trial, q ∈ foldedPrimePoolList
            (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        (∀ trial ∈ attempts, privateCount trial ≤ 6*(Nat.log 2 n+1)) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := fun trial => η*((factors trial).length : ℝ)
        (∀ trial ∈ attempts, (routing trial).Priced n degree routeC (phase trial) ∧
          (quotients trial).Priced n degree routeC (phase trial)) →
        ∀ (other : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other trial term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          ∀ trial ∈ attempts, ∀ term : Fin (savedFullFoldPhaseSavings (phase trial)).length,
            (if term.val = 2 then ((walshNormalizeLCMTime (instanceFor trial).len (instanceFor trial).s
              (privateCount trial) (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
              ∑ j ∈ tables trial, walshRedistributionWeightSetupTime j.1 j.2
                (2^(10*j.2)) (walshRedistributionWeightBits j.2) : ℕ) : ℝ)
            else if term.val = 5 then other trial term + (((routing trial).fuel+(quotients trial).fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime (instanceFor trial) (hp trial) + (translations trial).fuel : ℕ) : ℝ)
            else if term.val = 8 then ((low trial).fuel : ℝ) else other trial term) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12)) :=
  walshWitnessPhaseWorkWithNormalize_le (Job := Job) (Config := Finset (ℕ × ℕ)) slots degree cutoff gapBits hcut hgap weightC weightA
    otherC hweightC hweightA routeC hRouteC
    (fun n x H (tables : Finset (ℕ × ℕ)) => walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
      ∑ j ∈ tables, walshRedistributionWeightSetupTime j.1 j.2
        (2^(10*j.2)) (walshRedistributionWeightBits j.2))
    (fun n (tables : Finset (ℕ × ℕ)) => ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) (by
      obtain ⟨C,hC,hFuel⟩ := walshWitnessLCMNormalizeWithWeightsFuel_le (Table := ℕ × ℕ) 8
      refine ⟨C,hC,?_⟩
      filter_upwards [hFuel,eventually_ge_atTop (2 : ℕ)] with n hf hn
      intro x phase H tables hx hs hH hTables
      exact hf x phase H tables Prod.fst Prod.snd hx hs hH
        (walshRedistributionWeightInventory_card_le hn tables hTables) (fun j hj => (hTables j hj).2))

/-- A single scheduled oracle invocation satisfies the phase-sum fuel
shape consumed by the APSP host reduction. -/
theorem walshWitnessLCMWeightedOracleWork_le {Job : Type*} (slots degree cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (weightC weightA otherC : ℝ)
    (hweightC : 1 ≤ weightC) (hweightA : 0 ≤ weightA)
    (routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ)
        (low : WitnessLowRequests x hp Job slots) (translations : WitnessAxisTranslations x hp)
        (routing : WitnessSparseHighRoute) (quotients : WitnessHighQuotientSchedule routing)
        (H : ℕ) (tables : Finset (ℕ × ℕ)),
        (∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) →
        x.n = n → 0 < x.s → x.s = fullFoldWitnessBlock n →
        ((x.U+1 : ℕ) : ℝ) ≤ weightC*(n : ℝ)^weightA →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        H ≤ 6*(Nat.log 2 n+1) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := η*(factors.length : ℝ)
        routing.Priced n degree routeC phase → quotients.Priced n degree routeC phase →
        ∀ (other : Fin (savedFullFoldPhaseSavings phase).length → ℝ),
          (∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12))) →
          (∑ term, if term.val = 2 then ((walshNormalizeLCMTime x.len x.s H
              (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
              ∑ j ∈ tables, walshRedistributionWeightSetupTime j.1 j.2
                (2^(10*j.2)) (walshRedistributionWeightBits j.2) : ℕ) : ℝ)
            else if term.val = 5 then other term + ((routing.fuel+quotients.fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime x hp + translations.fuel : ℕ) : ℝ)
            else if term.val = 8 then (low.fuel : ℝ) else other term) ≤
          ∑ term : Fin (savedFullFoldPhaseSavings phase).length,
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12)) := by
  obtain ⟨K,hK,hPhase⟩ := walshWitnessLCMWeightedPhaseWork_le (Job := Job) slots degree cutoff gapBits
    hcut hgap weightC weightA otherC hweightC hweightA routeC hRouteC
  refine ⟨K,hK,?_⟩
  filter_upwards [hPhase] with n hPhase
  intro x hp factors low translations routing quotients H tables hTables hx hs hBlock hWeight hProd
    hLen hPool hH η phase hRoute hQuot other hOther
  let trial : ℕ × ℕ := (0,0)
  exact Finset.sum_le_sum (fun term _ =>
    hPhase {trial} (fun _ => x) (fun _ => hp) (fun _ => factors)
      (fun _ => low) (fun _ => translations) (fun _ => routing) (fun _ => quotients)
      (fun _ => H) (fun _ => tables) (fun _ _ => hTables)
      (fun _ _ => ⟨hx,hs,hBlock,hWeight,hProd,hLen,hPool⟩) (fun _ _ => hH)
      (fun _ _ => ⟨hRoute,hQuot⟩) (fun _ => other) (fun _ _ => hOther)
      trial (Finset.mem_singleton_self trial) term)

end APSPResearch

end

/-! ### merged from `OracleLightWalshRedistributionWeights` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem walshRedistributionWeightStep_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshRedistributionWeightStep pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightStep pQuot) a b t ready final ∧
      a.loc 5+a.loc 0+a.loc 8 ∈ final := by
  unfold walshRedistributionWeightStep at h ⊢
  cases h with | seq hQuot hTail =>
  cases hQuot with | call hS hCode hDepth hRun =>
  rw [hq,Option.some.injEq] at hCode
  cases hCode
  have hQ := oracleLightExactQuotient_initialized (r := ready) hRun
    (by simpa [frame,Expr.val,oracleLightDenseSpan] using hPowers)
  cases hTail with | seq hStore hNext =>
  cases hStore with | store ha hv hAddr =>
  cases hNext with | call hs hCode hDepth' hRun' =>
  rw [hq,Option.some.injEq] at hCode
  cases hCode
  have hOther := oracleLightExactQuotient_initialized (r := insert (a.loc 5+a.loc 0+a.loc 8) ready) hRun' (by
    intro i hi hEnd
    simp [frame,Expr.val] at hEnd ⊢
    apply Set.mem_insert_of_mem
    exact hPowers i hi hEnd)
  refine ⟨_,.seq (.call hS (by simp [OracleNativeExpressionReads]) hq hDepth hQ)
    (.seq (.store ha hv hAddr (by trivial) (by trivial))
      (.call hs (by simp [OracleNativeExpressionReads]) hq hDepth' hOther)),?_⟩
  simp

private def walshRedistributionWeightLoop (pQuot : ℕ) : Stmt :=
  .while (v 8 <' v 6) (walshRedistributionWeightStep pQuot ;; .set 8 (v 8 +' k 1))

private theorem walshRedistributionWeightLoop_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ} {s : Stmt}
    {origin a b : State} {known ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t) (hCode : s = walshRedistributionWeightLoop pQuot)
    (hPowers : oracleLightDenseSpan known (origin.loc 3) (origin.loc 4))
    (hSubset : known ⊆ ready)
    (hLoc : ∀ i ≠ 7, i ≠ 8 → i ≠ 9 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 8)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 5+origin.loc 0) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 5+origin.loc 0) (origin.loc 6) := by
  unfold walshRedistributionWeightLoop at hCode
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 6 (by decide) (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hStepLoc (i : ℕ) (i7 : i ≠ 7) (i9 : i ≠ 9) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [walshRedistributionWeightStep,Stmt.assigns] using And.intro i9 i7)
    obtain ⟨r,hStepTrack,hWritten⟩ := walshRedistributionWeightStep_initialized hq hStep
      (by
        intro i hi hEnd
        rw [hLoc 3 (by decide) (by decide) (by decide)]
        exact hSubset (hPowers i hi (by simpa only [hLoc 4 (by decide) (by decide) (by decide)] using hEnd)))
    have hWritten' : origin.loc 5+origin.loc 0+before.loc 8 ∈ r := by
      simpa only [hLoc 5 (by decide) (by decide) (by decide),
        hLoc 0 (by decide) (by decide) (by decide)] using hWritten
    cases hInc with | set hIncSafe =>
    have hIdx := hStepLoc 8 (by decide) (by decide)
    obtain ⟨final,hTail,hResult⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h7 h8 h9 => by
        simpa only [Function.update_of_ne h8,hStepLoc i h7 h9] using hLoc i h7 h8 h9)
      (by simp [Expr.val,Op.eval,hIdx]; omega) (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hIdx] at hEnd
        by_cases heq : i = before.loc 8
        · simpa only [heq] using hWritten'
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hResult⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each physical destination word in the compact weight interval has
been initialized. Both quotient calls read a previously ready power
table and preserve earlier writes. -/
theorem oracleLightWalshRedistributionWeights_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshRedistributionWeightsBody pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightsBody pQuot) a b t ready final ∧
      oracleLightDenseSpan final (a.loc 5+a.loc 0) (a.loc 1-a.loc 0+1) := by
  unfold walshRedistributionWeightsBody at h ⊢
  cases h with | seq hCount hTail =>
  cases hCount with | set hCount =>
  cases hTail with | seq hChoose hTail =>
  cases hChoose with | set hChoose =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := walshRedistributionWeightLoop_initialized hq hLoop rfl
    (origin := ⟨Function.update a.loc 6 ((v 1 -' v 0 +' k 1).val a),a.mem⟩)
    (known := ready) (ready := ready)
    (by simpa only [Function.update_of_ne (by decide : 3 ≠ 6),Function.update_of_ne (by decide : 4 ≠ 6)] using hPowers)
    Set.Subset.rfl (fun i h7 h8 _ => by simp only [Function.update_of_ne h7,Function.update_of_ne h8])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  have hRetTrack := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := live) (x := 0)
    hRet (by trivial)
  refine ⟨live,.seq (.set hCount (by trivial)) (.seq (.set hChoose (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hLoopTrack) hRetTrack)),?_⟩
  simpa [Expr.val,Op.eval] using hSpan


/-- Both calls use the same initialized table. The Euclidean LCM loop
leaves that table ready for the binomial weight producer. -/
theorem oracleLightWalshRedistributionWeightSetup_initialized
    {lim : Limits} {P : Program} {d t pLCM pWeights pGcd pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (h : Exec lim P d (walshRedistributionWeightSetupBody pLCM pWeights) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightSetupBody pLCM pWeights)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 5+a.loc 0) (a.loc 1-a.loc 0+1) := by
  unfold walshRedistributionWeightSetupBody at h ⊢
  cases h with | seq hLCM hWeight =>
  cases hLCM with | call hs hLink hd hRun =>
  rw [hl,Option.some.injEq] at hLink
  cases hLink
  obtain ⟨live,hFirst⟩ := oracleLightWalshLCM_initialized hm hg hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  cases hWeight with | call hs' hLink' hd' hRun' =>
  rw [hw,Option.some.injEq] at hLink'
  cases hLink'
  obtain ⟨final,hSecond,hOutput⟩ := oracleLightWalshRedistributionWeights_initialized hq hRun'
    (by intro j hj hEnd; apply hFirst.keeps; simpa [frame,Expr.val] using
      hPowers j hj (by simpa [frame,Expr.val] using hEnd))
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hl hd hFirst)
    (.call hs' (by simp [OracleNativeExpressionReads]) hw hd' hSecond),?_⟩
  simpa [frame,Expr.val] using hOutput

end APSPResearch

end

/-! ### merged from `SelectorHighRedistributionWeightRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[order,cutoff,weights,value]`. Read the order-indexed LCM weight
only for a retained leaf and return its signed weighted contribution. -/
def selectorHighRedistributionWeightReadBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (k 0))
    (.set 0 (M (v 2 +' v 0) *' v 3))

theorem selectorHighRedistributionWeightRead_meets
    {lim : Limits} {P : Program} {d entry order a t H dst : ℕ}
    {μ : ℕ → ℤ} {value : ℤ}
    (he : P[entry]? = some selectorHighRedistributionWeightReadBody)
    (hat : a ≤ t) (hOrder : order ≤ H)
    (hDst : dst+H+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hT : (t : ℤ) ≤ lim.word) (_hValue : |value| ≤ lim.word)
    (hRead : ∀ j < H-a+1, μ (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ))
    (hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word)
    (hWord : (Nat.lcmUpto H : ℤ)*|value| ≤ lim.word) :
    Meets lim P entry d [order,t,dst,value] μ 24
      (fun ret out => ret = (if t ≤ order then
        ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ)*value else 0) ∧ out = μ) := by
  have hAddress : dst+order < lim.space := by omega
  have hOrdWord : (order : ℤ) ≤ lim.word := by omega
  have hDstWord : (dst : ℤ) ≤ lim.word := by omega
  have hWord0 : 0 ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighRedistributionWeightReadBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hLt
    have h : ¬ t ≤ order := by
      simp [Expr.val,frame] at hLt
      omega
    light_set (0 : ℤ)
    simp [h]
  · intro hNot
    have h : t ≤ order := by
      simp [Expr.val,frame] at hNot
      omega
    have hA : a ≤ order := hat.trans h
    have hi : order-a < H-a+1 := by omega
    have hEq : a+(order-a) = order := by omega
    have hr : μ (dst+order) = ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ) := by
      simpa [Nat.add_assoc,hEq] using hRead (order-a) hi
    have hAddrZ : ((dst : ℤ)+order).toNat = dst+order := by
      rw [← Nat.cast_add,Int.toNat_natCast]
    have hAddrWord : (dst : ℤ)+order ≤ lim.word := by omega
    let w := Nat.lcmUpto H / order.choose a
    have hw : (w : ℤ) ≤ (Nat.lcmUpto H : ℤ) := by
      exact_mod_cast Nat.div_le_self _ _
    have hwAbs : |(w : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact hw.trans hScale
    have hProduct : |(w : ℤ)*value| ≤ lim.word := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w : ℤ))]
      exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans hWord
    dsimp only [w] at hwAbs hProduct
    have hProdLower := (abs_le.mp hProduct).1
    have hProdUpper := (abs_le.mp hProduct).2
    have hCast : ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ) =
        (Nat.lcmUpto H : ℤ)/(order.choose a : ℤ) := by exact_mod_cast rfl
    rw [hCast] at hProdLower hProdUpper
    light_set ((w : ℤ)*value) using hr,hAddrZ,w,hProdLower,hProdUpper
    simp [h,w]

/-- This entry computes the shared seed used by the high capped-zeta
table from the ranked leaf's observation and its ordinary-site count. -/
theorem selectorHighRedistributionSeed_meets {I : Type*} [Fintype I]
    {lim : Limits} {P : Program} {d entry a t H baseline dst : ℕ} {μ : ℕ → ℤ}
    (observe : (I → Option (Bool × Bool)) → ℤ) (leaf : I → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighRedistributionWeightReadBody)
    (hat : a ≤ t) (hOrder : (ordinaryLeafSites leaf).card - baseline ≤ H)
    (hDst : dst+H+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hT : (t : ℤ) ≤ lim.word) (hValue : |observe leaf| ≤ lim.word)
    (hRead : ∀ j < H-a+1, μ (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ))
    (hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word)
    (hWord : (Nat.lcmUpto H : ℤ)*|observe leaf| ≤ lim.word) :
    Meets lim P entry d [((ordinaryLeafSites leaf).card-baseline : ℕ),t,dst,observe leaf] μ 24
      (fun ret out => ret = alignedSharedScaledRedistributionSeed (Nat.lcmUpto H)
        baseline a t observe leaf ∧ out = μ) :=
  selectorHighRedistributionWeightRead_meets he hat hOrder hDst hSpace hT hValue hRead hScale hWord

theorem selectorHighRedistributionWeightRead_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {σ σ' : State} {ready : Set ℤ}
    (hExec : Exec lim P d selectorHighRedistributionWeightReadBody σ σ' time)
    (hReady : σ.loc 1 ≤ σ.loc 0 → σ.loc 2+σ.loc 0 ∈ ready) :
    OracleNativeInitializedExec lim P d selectorHighRedistributionWeightReadBody
      σ σ' time ready ready := by
  unfold selectorHighRedistributionWeightReadBody at hExec ⊢
  cases hExec with
  | iteTrue hs hc hSet =>
    cases hSet with | set hv =>
    exact .iteTrue hs hc (by trivial) (.set hv (by trivial))
  | iteFalse hs hc hSet =>
    cases hSet with | set hv =>
    exact .iteFalse hs hc (by trivial) (.set hv (by
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using
        hReady (le_of_not_gt hc)))

/-- The exact span produced by weight initialization is enough for
every retained order. Skipped leaves need no initialized weight cell. -/
theorem selectorHighRedistributionWeightRead_initializedSpan
    {lim : Limits} {P : Program} {d time : ℕ} {σ σ' : State} {ready : Set ℤ}
    {a order t H dst : ℕ}
    (hExec : Exec lim P d selectorHighRedistributionWeightReadBody σ σ' time)
    (hOrder : order ≤ H) (hat : a ≤ t)
    (h0 : σ.loc 0 = order) (h1 : σ.loc 1 = t) (h2 : σ.loc 2 = dst)
    (hSpan : oracleLightDenseSpan ready ((dst : ℤ)+a) ((H : ℤ)-a+1)) :
    OracleNativeInitializedExec lim P d selectorHighRedistributionWeightReadBody
      σ σ' time ready ready := by
  apply selectorHighRedistributionWeightRead_initialized hExec
  rw [h0,h1,h2]
  intro ht
  have ha : (a : ℤ) ≤ order := by omega
  have hCell := hSpan ((order : ℤ)-a) (by omega) (by omega)
  convert hCell using 1
  omega

/-- The query itself fixes the shared baseline and private-site count.
Every full leaf, including leaves outside the query's descendant set,
has a valid saturated order for that shared table. -/
theorem selectorHighQueryRedistributionSeed_meets {I : Type*} [Fintype I] [DecidableEq I]
    {lim : Limits} {P : Program} {d entry a t dst : ℕ} {μ : ℕ → ℤ}
    (observe : (I → Option (Bool × Bool)) → ℤ)
    (query leaf : I → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighRedistributionWeightReadBody) (hat : a ≤ t) :
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    dst+H+1 ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    (t : ℤ) ≤ lim.word → |observe leaf| ≤ lim.word →
    (∀ j < H-a+1, μ (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) →
    (Nat.lcmUpto H : ℤ) ≤ lim.word →
    (Nat.lcmUpto H : ℤ)*|observe leaf| ≤ lim.word →
    Meets lim P entry d [((ordinaryLeafSites leaf).card-baseline : ℕ),t,dst,observe leaf] μ 24
      (fun ret out => ret = alignedSharedScaledRedistributionSeed (Nat.lcmUpto H)
        baseline a t observe leaf ∧ out = μ) := by
  intro H baseline hDst hSpace hT hValue hRead hScale hWord
  have hCard : H+baseline = Fintype.card I := by
    simpa only [H,baseline,Fintype.card_coe] using alignedPrivateOrdinary_card_add query
  have hLeaf := Finset.card_le_univ (ordinaryLeafSites leaf)
  exact selectorHighRedistributionSeed_meets observe leaf he hat (by omega)
    hDst hSpace hT hValue hRead hScale hWord

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneC2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: address and space bounds in plain naturals
-/

namespace APSPResearch
namespace Frontier

theorem h2q3k1ak_addr {r0 rw r1 ctx dsc oc space B : ℕ} (h1 : r0+10 ≤ oc) (h2 : rw+1 < oc)
    (h3 : r1+2 < oc) (h4 : ctx+6 < oc) (h5 : rw+2 < oc) (h6 : dsc < oc) (h7 : oc+16 ≤ space)
    (h8 : space ≤ B) :
    r0+1 < space ∧ rw+1 < space ∧ r1+1 < space ∧ r1+2 < space ∧ ctx < space ∧ ctx+6 < space ∧
    rw+2 < space ∧ dsc < space ∧ r0+7 < space ∧ r0+7 ≤ B ∧ rw+2 ≤ B ∧ r1+2 ≤ B ∧ ctx+6 ≤ B ∧
    dsc ≤ B ∧ r0+9 ≤ B ∧ r0+9 < space ∧ oc+8 ≤ B ∧ oc+8 ≤ space := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h2q3k1ak_s3 {oc S L cnt space B gt U : ℕ} (hspc : oc+16*U+S*S+cnt+cnt+16 ≤ space)
    (hgt : gt = oc+16*U+L*L) (hLS : L ≤ S) (hS : S = 2*L) (h2L : 2^L ≤ cnt) (hsB : space ≤ B)
    (hU4 : 4*S+16 ≤ U) (hS8 : S+8 ≤ U) (hLL : L*L ≤ S*S) :
    4*L+4 ≤ B ∧ 2^L ≤ B ∧ gt+2^L ≤ B ∧ U ≤ B ∧ 16*U ≤ B ∧ S+8 ≤ B ∧ L*L ≤ B ∧ oc+16*U ≤ B ∧
    cnt ≤ B ∧ gt+2^L ≤ space := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

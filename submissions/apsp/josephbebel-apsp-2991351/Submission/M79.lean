import Submission.M38
import Submission.M39
import Submission.M4
import Submission.M43
import Submission.M5
import Submission.M64
import Submission.M66
import Submission.M71
import Submission.M74
import Submission.M77
import Submission.M78
import Submission.M80

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleLightHighBankCSRBlock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Build the rank-major bank, then execute a single concrete CSR tile
loader. The CSR descriptor is unchanged by the return into slot 19. -/
def oracleLightHighBankCSRBlockBody (pBank pCSR : ℕ) : Stmt :=
  .call pBank [v 7,v 16,v 17,v 18,v 6] 19 ;;
  .call pCSR (selectorHighSeededDictionaryLocalArgs 0 16) 0

/-- The genuine bank loop supplies every initialized operand cell needed
by the concrete CSR compact-gather entry. No CSR callback is required. -/
theorem oracleLightHighBankCSRBlock_initialized
    {lim : Limits} {P : Program} {d time pBank pCSR pRecord pColumn records src bankFuel pAxis pTag pCompact pExpand pRow pMaterialize pMap pPack
      rows cols rowGroup rowPtr rowIDs rowTags bank ranks jobs colGroup colPtr colIDs colTags
      rowTmp colTmp table dst rlo rhi clo chi : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {columnCode : Stmt}
    (rowRank colRank : ℕ → ℕ)
    (words : Fin jobs → List ℤ) (Inv : (ℕ → ℤ) → Prop)
    (hBankCode : P[pBank]? = some (oracleLightHighSeededZetaBankBody pRecord))
    (hRecord : P[pRecord]? = some (oracleLightHighSeededZetaRecordBody pColumn))
    (hColumn : P[pColumn]? = some columnCode)
    (hCSRCode : P[pCSR]? = some (selectorHighCSRInputsBody pAxis pCompact))
    (hAxis : P[pAxis]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hCompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hExpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hRow : P[pRow]? = some selectorExpandTileTagRowBody)
    (hMat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hMap : P[pMap]? = some selectorTileOperandMapBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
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
    (hInv : Inv μ) →
    (∀ j, (words j).length = 116) →
    (∀ mem, Inv mem → ∀ j : Fin jobs, Seg mem (records+116*j.val) (words j)) →
    oracleLightDenseSpan ready records (jobs*116 : ℕ) →
    (∀ (j : Fin jobs) {mem ret fuel live}, Inv mem → ready ⊆ live →
      Exec lim P (d+3) columnCode
        ⟨frame (oracleLightHighSeededZetaColumnArgs (words j) ranks src bank jobs j.val),mem⟩ ret fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+3) columnCode
        ⟨frame (oracleLightHighSeededZetaColumnArgs (words j) ranks src bank jobs j.val),mem⟩ ret fuel live next ∧
        Inv ret.mem ∧ ∀ i : Fin ranks, ((bank+jobs*i.val+j.val : ℕ) : ℤ) ∈ next) →
    Meets lim P pBank (d+1) [jobs,ranks,records,src,bank] μ bankFuel (fun _ mem =>
      (∀ k < 2, mem (rowPtr+rowGroup+k) = μ (rowPtr+rowGroup+k)) ∧
      (∀ k < 2, mem (colPtr+colGroup+k) = μ (colPtr+colGroup+k)) ∧
      (∀ k < rhi-rlo, mem (rowIDs+rlo+k) = μ (rowIDs+rlo+k)) ∧
      (∀ k < chi-clo, mem (colIDs+clo+k) = μ (colIDs+clo+k))) →
    Exec lim P d (oracleLightHighBankCSRBlockBody pBank pCSR)
      ⟨frame (args++[(ranks : ℤ),records,src]),μ⟩ out time →
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighBankCSRBlockBody pBank pCSR)
      ⟨frame (args++[(ranks : ℤ),records,src]),μ⟩ out time ready final ∧
      oracleLightDenseSpan final bank (ranks*jobs : ℕ) ∧
      oracleLightDenseSpan final dst (rows*cols : ℕ) := by
  intro args hInv hLen hData hRecordsReady hPublish hSem h
  unfold oracleLightHighBankCSRBlockBody at h ⊢
  cases h with | seq hBankRun hCSRRun =>
  cases hBankRun with | @call _ _ middle _ _ _ _ _ hs he hd hExec =>
  rw [hBankCode,Option.some.injEq] at he
  cases he
  have hBankArgs : [v 7,v 16,v 17,v 18,v 6].map
      (·.val (⟨frame (args++[(ranks : ℤ),records,src]),μ⟩ : State)) = [jobs,ranks,records,src,bank] := by
    simp [args,Expr.val,frame]
  have hExec' := hBankArgs ▸ hExec
  obtain ⟨live,hTrace,_,hBankReady⟩ := oracleLightHighSeededZetaBank_fromRecords_initialized
    words Inv hRecord hColumn hExec' hInv hLen hData hRecordsReady hPublish
  have hFacts : (∀ k < 2, middle.mem (rowPtr+rowGroup+k) = μ (rowPtr+rowGroup+k)) ∧
      (∀ k < 2, middle.mem (colPtr+colGroup+k) = μ (colPtr+colGroup+k)) ∧
      (∀ k < rhi-rlo, middle.mem (rowIDs+rlo+k) = μ (rowIDs+rlo+k)) ∧
      (∀ k < chi-clo, middle.mem (colIDs+clo+k) = μ (colIDs+clo+k)) := by
    obtain ⟨code,hCode,reference,spent,hRef,_,hPost⟩ := hSem
    rw [hBankCode,Option.some.injEq] at hCode
    subst code
    exact (oracleNativeExec_unique hRef hExec').1 ▸ hPost
  obtain ⟨hRP,hCP,hRI,hCI⟩ := hFacts
  have hR0 : middle.mem (rowPtr+rowGroup) = μ (rowPtr+rowGroup) := by simpa using hRP 0 (by decide)
  have hC0 : middle.mem (colPtr+colGroup) = μ (colPtr+colGroup) := by simpa using hCP 0 (by decide)
  cases hCSRRun with | call hs' he' hd' hExecCSR =>
  rw [hCSRCode,Option.some.injEq] at he'
  cases he'
  have hCSRArgs : (selectorHighSeededDictionaryLocalArgs 0 16).map (·.val
      (⟨Function.update (frame (args++[(ranks : ℤ),records,src])) 19 (middle.loc 0),middle.mem⟩ : State)) = args := by
    have hLen : args.length = 16 := rfl
    rw [← hLen]
    apply selectorHighDictionaryLocalArgs_span [] args [(ranks : ℤ),records,src] 0 rfl
    intro i hi
    have hNe : i ≠ 19 := by omega
    simp [Function.update_of_ne hNe]
  have hExecCSR' := hCSRArgs ▸ hExecCSR
  obtain ⟨final,hTrack,hDstReady⟩ := oracleLightHighCSRInputs_fromBank_initialized rowRank colRank
    hAxis hTag hCompact hExpand hRow hMat hMap hPack (by omega) hSpace hOne
    (hR0.trans hRLo) ((hRP 1 (by decide)).trans hRHi)
    (hC0.trans hCLo) ((hCP 1 (by decide)).trans hCHi)
    hROrd hCOrd (fun i hi hI => hTrace.keeps (hRowPointer i hi hI))
    (fun i hi hI => hTrace.keeps (hColPointer i hi hI))
    (fun i hi hI => hTrace.keeps (hRowIDs i hi hI)) (fun i hi hI => hTrace.keeps (hColIDs i hi hI))
    hPointerSep hTagSep hRowBank hColBank hBankReady hBank hJobs hRowRank hColRank
    hRCap hCCap hRPtr hCPtr hRIds hCIds hRIdsSep hCIdsSep hCIdsKeep
    (fun i hi => (hRI i hi).trans (hRData i hi)) (fun i hi => (hCI i hi).trans (hCData i hi))
    hRowTagsFit hColTagsFit hRowFit hColFit hTableFit hTmpSep hTmpRR hTmpRC hTmpCR hTmpCC
    hTableR hTableC hDstTable hExecCSR'
  refine ⟨final,.seq (.call (r' := live) hs (by simp [OracleNativeExpressionReads]) hBankCode hd ?_)
    (.call hs' ?_ hCSRCode hd' ?_),?_,hDstReady⟩
  · rwa [hBankArgs]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    trivial
  · rwa [hCSRArgs]
  · exact fun i hi hI => hTrack.keeps (hBankReady i hi hI)


/-- The usual bank frame implies the exact metadata certificate expected
by the CSR block. Only the pointer pairs and selected CSR slices must
survive the bank generation. -/
theorem oracleLightHighBankCSR_metadata_of_kept
    {lim : Limits} {P : Program} {d entry fuel rowPtr rowGroup colPtr colGroup
      rowIDs rlo rhi colIDs clo chi : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (keep : ℕ → Prop)
    (hMeta : ∀ a len, (a,len) ∈
      [(rowPtr+rowGroup,2),(colPtr+colGroup,2),(rowIDs+rlo,rhi-rlo),(colIDs+clo,chi-clo)] →
      ∀ j < len, keep (a+j))
    (h : Meets lim P entry d args μ fuel (fun ret mem => Q ret mem ∧ ∀ z, keep z → mem z = μ z)) :
    Meets lim P entry d args μ fuel (fun _ mem =>
      (∀ k < 2, mem (rowPtr+rowGroup+k) = μ (rowPtr+rowGroup+k)) ∧
      (∀ k < 2, mem (colPtr+colGroup+k) = μ (colPtr+colGroup+k)) ∧
      (∀ k < rhi-rlo, mem (rowIDs+rlo+k) = μ (rowIDs+rlo+k)) ∧
      (∀ k < chi-clo, mem (colIDs+clo+k) = μ (colIDs+clo+k))) := by
  refine h.mono le_rfl ?_
  rintro _ _ ⟨_,hKeep⟩
  exact ⟨fun i hi => hKeep _ (hMeta _ _ (by simp) i hi),
    fun i hi => hKeep _ (hMeta _ _ (by simp) i hi),
    fun i hi => hKeep _ (hMeta _ _ (by simp) i hi),
    fun i hi => hKeep _ (hMeta _ _ (by simp) i hi)⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighCSRFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Interpret both CSR slices directly as finite row and column ranks.
All writes are confined to the six tile-local scratch regions. -/
theorem oracleLightHighCSRInputs_fromBank_frame_meets
    {lim : Limits} {P : Program} {d entry pAxis pTag pCompact pExpand pRow pMaterialize pMap pPack
      rows cols rowGroup rowPtr rowIDs rowTags bank ranks jobs colGroup colPtr colIDs colTags
      rowTmp colTmp table dst rlo rhi clo chi : ℕ}
    {μ : ℕ → ℤ}
    (rowRank colRank : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighCSRInputsBody pAxis pCompact))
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
    (hPointerSep : Apart rowTags rows (colPtr+colGroup) 2)
    (hTagSep : Apart rowTags rows colTags cols)
    (hRowBank : Apart bank (ranks*jobs) rowTags rows)
    (hColBank : Apart bank (ranks*jobs) colTags cols)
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
    (hDstTable : Apart dst (rows*cols) table (rows*cols))
    (hDstFit : dst+rows*cols ≤ lim.space)
    (hTmpRowBank : Apart bank (ranks*jobs) rowTmp (rows*cols))
    (hTmpColBank : Apart bank (ranks*jobs) colTmp (rows*cols))
    (hTableBank : Apart bank (ranks*jobs) table (rows*cols))
    (hDstBank : Apart bank (ranks*jobs) dst (rows*cols))
    (hValue : ∀ k < ranks*jobs, |μ (bank+k)| ≤ lim.word) :
    Meets lim P entry d
      [rows,cols,rowGroup,rowPtr,rowIDs,rowTags,bank,jobs,colGroup,colPtr,colIDs,colTags,rowTmp,colTmp,table,dst]
      μ (selectorHighCSRInputsTime rows cols) (fun _ mem =>
      (∀ i < rows, ∀ j < cols, mem (dst+(i*cols+j)) =
        if i < rhi-rlo ∧ j < chi-clo then μ (bank+jobs*rowRank i+colRank j) else 0) ∧
      ∀ z, Outside rowTags rows z → Outside colTags cols z →
        Outside rowTmp (rows*cols) z → Outside colTmp (rows*cols) z →
        Outside table (rows*cols) z → Outside dst (rows*cols) z → mem z = μ z) := by
  let copies : Fin 1 → List (Fin (rhi-rlo)) := fun _ => List.finRange (rhi-rlo)
  let width : Fin 1 → ℕ := fun _ => rhi-rlo
  let key : ∀ g, Fin (rhi-rlo) → Fin (width g) := fun _ b => b
  let value (i : Fin (rhi-rlo)) (_ : Fin 1) (j : Fin jobs) := μ (bank+jobs*rowRank i.val+j.val)
  let jobsList : List (Fin jobs) := List.ofFn fun j : Fin (chi-clo) => ⟨colRank j.val,hColRank _ j.isLt⟩
  have hLenR : rhi-rlo = (copies 0).length := by simp [copies]
  have hLenC : chi-clo = jobsList.length := by simp [jobsList]
  have hCopies : ∀ g, (copies g).Nodup := fun _ => List.nodup_finRange _
  have hKey : Set.InjOn (key 0) {b | b ∈ copies 0} := fun _ _ _ _ h => h
  have hBankRowFit (b : Fin (rhi-rlo)) (_ : b ∈ copies 0) :
      bank+jobs*rowRank b.val+jobs+2 ≤ lim.space := by
    have hNext := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (hRowRank _ b.isLt))
    rw [Nat.mul_succ,Nat.mul_comm jobs ranks] at hNext
    omega
  have hAddr (b : Fin (rhi-rlo)) (j : Fin jobs) : jobs*rowRank b.val+j.val < ranks*jobs := by
    have hNext := Nat.mul_le_mul_left jobs (Nat.succ_le_of_lt (hRowRank _ b.isLt))
    rw [Nat.mul_succ,Nat.mul_comm jobs ranks] at hNext
    have := j.isLt
    omega
  have hOutside (base len : ℕ) (sep : Apart bank (ranks*jobs) base len)
      (b : Fin (rhi-rlo)) (j : Fin jobs) : Outside base len (bank+jobs*rowRank b.val+j.val) := by
    have := hAddr b j
    rcases sep with h|h <;> unfold Outside <;> omega
  refine (selectorHighCSRInputs_meets (B := Fin (rhi-rlo))
    width copies hCopies key value 0 0 (fun i => rowRank i.val) hKey jobsList he hAxis hTag
    hCompact hExpand hRow hMat hMap hPack hDepth hSpace hOne hRPtr hCPtr hRLo hRHi hCLo hCHi hROrd hCOrd
    hLenR hLenC (hLenR ▸ hRCap) (hLenC ▸ hCCap) hRIds hCIds hRowTagsFit hColTagsFit hRIdsSep hCIdsSep
    hCIdsKeep.symm hPointerSep.symm hTagSep
    (by
      intro i hi
      have hI : i < rhi-rlo := by simpa [copies] using hi
      simpa [copies] using hRData i hI)
    (by
      intro i hi
      have hI : i < chi-clo := by simpa [jobsList] using hi
      simpa [jobsList] using hCData i hI)
    hRowFit hColFit hTableFit hDstFit hTmpSep hTmpRR hTmpRC hTmpCR hTmpCC hTableR hTableC hDstTable
    hJobs hBankRowFit (by
      intro b _ j
      refine ⟨rfl,?_,hOutside _ _ hRowBank b j,hOutside _ _ hColBank b j,
        hOutside _ _ hTmpRowBank b j,hOutside _ _ hTmpColBank b j,
        hOutside _ _ hTableBank b j,hOutside _ _ hDstBank b j⟩
      simpa [value,Nat.add_assoc] using hValue _ (hAddr b j))).mono le_rfl ?_
  rintro _ _ ⟨hResult,hKeep⟩
  refine ⟨?_,hKeep⟩
  intro i hi j hj
  specialize hResult i hi j hj
  by_cases hRi : i < rhi-rlo <;> by_cases hCj : j < chi-clo
  · rw [if_pos ⟨hRi,hCj⟩]
    have hr : i < ((copies 0).map (key 0)).length := by simpa [copies] using hRi
    have hc : j < jobsList.length := by simpa [jobsList] using hCj
    rw [selectorHighPaddedSlot_live hr,selectorHighPaddedSlot_live hc] at hResult
    simp only [copies,key,jobsList,List.getElem_map,List.getElem_finRange,List.getElem_ofFn,
      Option.bind_some,Option.map_some,Option.getD_some] at hResult
    have hCell : compressedCoefficientMatrices width copies key value 0 0
        ⟨i,hRi⟩ ⟨colRank j,hColRank j hCj⟩ = μ (bank+jobs*rowRank i+colRank j) := by
      rw [compressedCoefficientMatrices_correct width copies hCopies key value]
      simp [alignedCompressedOwnerValue,copies,key,value,Finset.sum_filter]
    exact hResult.trans hCell
  · have hc : jobsList.length ≤ j := by simpa [jobsList] using Nat.le_of_not_gt hCj
    rw [selectorHighPaddedSlot_pad hc] at hResult
    simpa [hRi,hCj] using hResult
  · have hr : ((copies 0).map (key 0)).length ≤ i := by simpa [copies] using Nat.le_of_not_gt hRi
    rw [selectorHighPaddedSlot_pad hr] at hResult
    simpa [hRi] using hResult
  · have hr : ((copies 0).map (key 0)).length ≤ i := by simpa [copies] using Nat.le_of_not_gt hRi
    rw [selectorHighPaddedSlot_pad hr] at hResult
    simpa [hRi] using hResult


/-- Every CSR write is in one of these six tile-local spans. -/
def highCSRWorkspace (rows cols rowTags colTags rowTmp colTmp table dst : ℕ) : List (ℕ × ℕ) :=
  [(rowTags,rows),(colTags,cols),(rowTmp,rows*cols),(colTmp,rows*cols),
    (table,rows*cols),(dst,rows*cols)]

/-- Transport an ordinary CSR frame certificate to the actual native run.
This gives a read-only bank frame for any scratch-disjoint layout. -/
theorem oracleLightHighCSRWorkspace_frame
    {lim : Limits} {P : Program} {d t fuel entry pAxis pCompact rows cols
      rowTags colTags rowTmp colTmp table dst : ℕ}
    {μ : ℕ → ℤ} {args : List ℤ} {out : State} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighCSRInputsBody pAxis pCompact))
    (h : Exec lim P d (selectorHighCSRInputsBody pAxis pCompact) ⟨frame args,μ⟩ out t)
    (hFrame : Meets lim P entry d args μ fuel (fun ret mem => Q ret mem ∧
      ∀ z, Outside rowTags rows z → Outside colTags cols z →
        Outside rowTmp (rows*cols) z → Outside colTmp (rows*cols) z →
        Outside table (rows*cols) z → Outside dst (rows*cols) z → mem z = μ z)) :
    ∀ z, (∀ a len, (a,len) ∈ highCSRWorkspace rows cols rowTags colTags rowTmp colTmp table dst →
      Outside a len z) → out.mem z = μ z := by
  obtain ⟨code,hCode,reference,spent,hRef,_,_,hPost⟩ := hFrame
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  intro z hZ
  exact hPost z (hZ _ _ (by simp [highCSRWorkspace])) (hZ _ _ (by simp [highCSRWorkspace]))
    (hZ _ _ (by simp [highCSRWorkspace])) (hZ _ _ (by simp [highCSRWorkspace]))
    (hZ _ _ (by simp [highCSRWorkspace])) (hZ _ _ (by simp [highCSRWorkspace]))

theorem oracleLightHighCSRWorkspace_preservesRange
    {before after : ℕ → ℤ} {base count rows cols rowTags colTags rowTmp colTmp table dst : ℕ}
    (hKeep : ∀ z, (∀ a len, (a,len) ∈ highCSRWorkspace rows cols rowTags colTags rowTmp colTmp table dst →
      Outside a len z) → after z = before z)
    (hApart : ∀ a len, (a,len) ∈ highCSRWorkspace rows cols rowTags colTags rowTmp colTmp table dst →
      Apart base count a len) :
    ∀ i < count, after (base+i) = before (base+i) := by
  intro i hi
  apply hKeep
  intro a len hMem
  rcases hApart a len hMem with h | h <;> unfold Outside <;> omega

end APSPResearch

end

/-! ### merged from `SelectorRaggedTileSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A position in the last tile is live only when its reconstructed
rank lies within the original axis. -/
abbrev SelectorLiveTileAxis (n side : ℕ) :=
  {p : Fin (n ⌈/⌉ side) × Fin side // side*p.1.val+p.2.val < n}

/-- Quotient and remainder identify the unique tile and local position
of each actual rank, including the partial last tile. -/
def selectorLiveTileAxisEquiv (n side : ℕ) (hside : 0 < side) :
    Fin n ≃ SelectorLiveTileAxis n side where
  toFun i :=
    ⟨(⟨i.val/side,(Nat.div_lt_iff_lt_mul hside).mpr
        (i.isLt.trans_le (Nat.le_ceilDiv_mul hside))⟩,
      ⟨i.val%side,Nat.mod_lt _ hside⟩),
      by simpa only [Nat.div_add_mod] using i.isLt⟩
  invFun p := ⟨side*p.val.1.val+p.val.2.val,p.property⟩
  left_inv i := Fin.ext (Nat.div_add_mod _ _)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change (side*p.val.1.val+p.val.2.val)/side = p.val.1.val
      rw [Nat.mul_add_div hside, Nat.div_eq_of_lt p.val.2.isLt, Nat.add_zero]
    · apply Fin.ext
      change (side*p.val.1.val+p.val.2.val)%side = p.val.2.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.val.2.isLt]

/-- Live positions of one two-dimensional tile. Rows and columns in
padding are absent from this type. -/
abbrev SelectorLiveTileRows (rows columns tileRows tileColumns : ℕ)
    (tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns)) :=
  {p : Fin tileRows × Fin tileColumns //
    tileRows*tile.1.val+p.1.val < rows ∧ tileColumns*tile.2.val+p.2.val < columns}

private def selectorTileAxesJoin (rows columns tileRows tileColumns : ℕ) :
    SelectorLiveTileAxis rows tileRows × SelectorLiveTileAxis columns tileColumns ≃
      Σ tile, SelectorLiveTileRows rows columns tileRows tileColumns tile where
  toFun p := ⟨(p.1.val.1,p.2.val.1),⟨(p.1.val.2,p.2.val.2),p.1.property,p.2.property⟩⟩
  invFun p := (⟨(p.1.1,p.2.val.1),p.2.property.1⟩,⟨(p.1.2,p.2.val.2),p.2.property.2⟩)
  left_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨⟨_,_⟩,_,_⟩⟩; rfl

/-- Tiling a rectangular readout creates one physical position per
original row/column pair, regardless of the partial tile dimensions. -/
def selectorRaggedTileEquiv (rows columns tileRows tileColumns : ℕ)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns) :
    Fin rows × Fin columns ≃ Σ tile, SelectorLiveTileRows rows columns tileRows tileColumns tile :=
  (Equiv.prodCongr (selectorLiveTileAxisEquiv rows tileRows hRow)
    (selectorLiveTileAxisEquiv columns tileColumns hCol)).trans
    (selectorTileAxesJoin rows columns tileRows tileColumns)

theorem selectorRaggedTileRows_count (rows columns tileRows tileColumns : ℕ)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns) :
    (∑ tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns),
      Fintype.card (SelectorLiveTileRows rows columns tileRows tileColumns tile)) = rows*columns := by
  rw [← Fintype.card_sigma, ← Fintype.card_congr (selectorRaggedTileEquiv rows columns tileRows tileColumns hRow hCol)]
  simp

/-- Once the scheduler indexes tiles and their selected positions by
the ragged partition, the advertised selector rows inject into the
logical route incidences times job columns. -/
def selectorRaggedScheduledRowAssignment {w total incidences columns tileRows tileColumns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns)
    (tiles : Fin total ↪ Fin (incidences ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns))
    (pos : ∀ job : Fin total,
      Fin (jobs job.val).b.count ↪ SelectorLiveTileRows incidences columns tileRows tileColumns (tiles job)) :
    SelectorScheduledRow (total := total) jobs ↪ Fin incidences × Fin columns :=
  ⟨fun r => (selectorRaggedTileEquiv incidences columns tileRows tileColumns hRow hCol).symm
      ⟨tiles r.1,pos r.1 r.2⟩,
    (selectorRaggedTileEquiv incidences columns tileRows tileColumns hRow hCol).symm.injective.comp
      (tiles.injective.sigma_map (fun job => (pos job).injective))⟩

abbrev SelectorGroupedTileKey {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) :=
  Σ g, Fin (rows g ⌈/⌉ tileRows g) × Fin (columns ⌈/⌉ tileColumns g)

abbrev SelectorGroupedLiveTileRows {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) (tile : SelectorGroupedTileKey rows columns tileRows tileColumns) :=
  SelectorLiveTileRows (rows tile.1) columns (tileRows tile.1) (tileColumns tile.1) tile.2

/-- Each group may choose its own tensor shape. Regrouping live positions
by the actual occupied tile creates no duplicate incidence/column pair. -/
def selectorGroupedRaggedTileEquiv {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g) :
    (Σ g, Fin (rows g) × Fin columns) ≃
      Σ tile, SelectorGroupedLiveTileRows rows columns tileRows tileColumns tile :=
  (Equiv.sigmaCongrRight fun g =>
    selectorRaggedTileEquiv (rows g) columns (tileRows g) (tileColumns g) (hRows g) (hCols g)).trans
    (Equiv.sigmaAssoc (fun g tile => SelectorLiveTileRows (rows g) columns (tileRows g) (tileColumns g) tile)).symm

/-- Group-local ranks are precisely the populated buckets of the
existing canonical incidence vector. -/
def selectorOwnerGroupRows {requests groups : ℕ} (route : Fin requests → Finset (Fin groups))
    (g : Fin groups) : ℕ :=
  ((ownerRouteBuckets route).buckets[g.val]).size

def selectorOwnerGroupIncidenceEquiv {requests groups : ℕ}
    (route : Fin requests → Finset (Fin groups)) :
    (Σ g, Fin (selectorOwnerGroupRows route g)) ≃ Fin (ownerRouteIncidences route).length :=
  let tag := fun i => ((ownerRouteIncidenceVector route).get i).2
  (Equiv.sigmaCongrRight fun g =>
    SelectorCoefficientBuckets.indexedEquiv tag (ownerRouteBuckets route) rfl g).trans
    (Equiv.sigmaFiberEquiv tag)

/-- Each boundary tile clips its counters independently, so its
physical row count is a product of the two clipped lengths. -/
def selectorTileLiveLength (n side tile : ℕ) : ℕ :=
  min side (n-side*tile)

theorem selectorTileLiveLength_iff {n side tile i : ℕ} :
    i < selectorTileLiveLength n side tile ↔ i < side ∧ side*tile+i < n := by
  unfold selectorTileLiveLength
  rw [lt_min_iff]
  omega

def selectorLiveTileRowMajorEquiv (rows columns tileRows tileColumns : ℕ)
    (tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns)) :
    Fin (selectorTileLiveLength rows tileRows tile.1.val *
      selectorTileLiveLength columns tileColumns tile.2.val) ≃
      SelectorLiveTileRows rows columns tileRows tileColumns tile :=
  finProdFinEquiv.symm.trans {
    toFun := fun p =>
      let hr := selectorTileLiveLength_iff.mp p.1.isLt
      let hc := selectorTileLiveLength_iff.mp p.2.isLt
      ⟨(⟨p.1.val,hr.1⟩,⟨p.2.val,hc.1⟩),hr.2,hc.2⟩
    invFun := fun p =>
      (⟨p.val.1.val,selectorTileLiveLength_iff.mpr ⟨p.val.1.isLt,p.property.1⟩⟩,
       ⟨p.val.2.val,selectorTileLiveLength_iff.mpr ⟨p.val.2.isLt,p.property.2⟩⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The finite identity gives the exact number of decodes in the
canonical ragged schedule before placing jobs in the arena. -/
theorem selectorRaggedTileRowMajor_count (rows columns tileRows tileColumns : ℕ)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns) :
    (∑ tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns),
      selectorTileLiveLength rows tileRows tile.1.val *
        selectorTileLiveLength columns tileColumns tile.2.val) = rows*columns := by
  rw [← selectorRaggedTileRows_count rows columns tileRows tileColumns hRow hCol]
  apply Finset.sum_congr rfl
  intro tile _
  simpa only [Fintype.card_fin] using Fintype.card_congr (selectorLiveTileRowMajorEquiv
    rows columns tileRows tileColumns tile)

/-- Construct the quotient ledger's assignment from actual owner-route
buckets and clipped tile coordinates, even when different groups use
different tile dimensions. -/
def selectorOwnerRaggedScheduledAssignment {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ↪
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (pos : ∀ job : Fin total, Fin (jobs job.val).b.count ↪
      SelectorGroupedLiveTileRows (selectorOwnerGroupRows route) columns tileRows tileColumns (tiles job)) :
    SelectorScheduledRow (total := total) jobs ↪
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let arrange := selectorGroupedRaggedTileEquiv (selectorOwnerGroupRows route)
    columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaProdDistrib (fun g => Fin (selectorOwnerGroupRows route g)) (Fin columns)).symm.trans
    (Equiv.prodCongr (selectorOwnerGroupIncidenceEquiv route) (Equiv.refl _))
  ⟨fun r => owner (arrange.symm ⟨tiles r.1,pos r.1 r.2⟩),
    owner.injective.comp (arrange.symm.injective.comp
      (tiles.injective.sigma_map (fun job => (pos job).injective)))⟩

/-- Instantiate the local-position embedding by consecutive row-major
enumeration with the clipped lengths already used by the scheduler. -/
def selectorOwnerRaggedRowMajorAssignment {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ↪
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ↪
      Fin (ownerRouteIncidences route).length × Fin columns :=
  selectorOwnerRaggedScheduledAssignment jobs route tileRows tileColumns hRows hCols tiles
    (fun job => let t := tiles job
      ((finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (selectorOwnerGroupRows route t.1)
        columns (tileRows t.1) (tileColumns t.1) t.2)).toEmbedding)

end APSPResearch

end

/-! ### merged from `SelectorHighJobRouteReady` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The two authenticated tables read during high-job metadata setup. -/
def SelectorHighJobRouteReady {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (mem : ℕ → ℤ) : Prop :=
  (∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ mem (J.ids+j).toNat = J.request j) ∧
  ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    mem (J.offsets+J.request j).toNat = J.offset j

/-- A canonical sorted owner slice supplies the exact route fields required
by the compiled job setup. -/
theorem selectorHighJobRouteReady_meets {w : ℕ} (J : SelectorTileScheduledJob w)
    {lim : Limits} {P : Program}
    {d entry requests groups bucket incidence offsets ids dst : ℕ} {μ : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups)) (g : Fin groups)
    (occ : Fin J.b.count ↪ Fin (ownerRouteIncidences route).length)
    (value : Fin (ownerRouteIncidences route).length → ℤ)
    (hGroup : ∀ i, ((ownerRouteIncidenceVector route).get (occ i)).2 = g)
    (hIdsBase : J.ids = (ids : ℤ)) (hOffsetBase : J.offsets = (dst : ℤ))
    (hRequest : ∀ i : Fin J.b.count,
      J.request i.val = (((ownerRouteIncidenceVector route).get (occ i)).1.val : ℤ))
    (hValue : ∀ i : Fin J.b.count, J.offset i.val = value (occ i))
    (he : P[entry]? = some selectorHighJobRouteBody)
    (hOcc : ∀ i : Fin J.b.count, μ (bucket+i.val) = ((occ i).val : ℤ))
    (hIDs : ∀ j : Fin (ownerRouteIncidences route).length,
      μ (incidence+2*j.val) = (((ownerRouteIncidenceVector route).get j).1.val : ℤ))
    (hOffsets : ∀ j : Fin (ownerRouteIncidences route).length,
      μ (offsets+j.val) = value j ∧ |value j| ≤ lim.word)
    (hBucket : bucket+J.b.count ≤ lim.space)
    (hIncidence : incidence+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hOffsetsFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hIdsFit : ids+J.b.count ≤ lim.space) (hDstFit : dst+requests ≤ lim.space)
    (hBucketI : Apart bucket J.b.count ids J.b.count)
    (hBucketD : Apart bucket J.b.count dst requests)
    (hIncI : Apart incidence (2*(ownerRouteIncidences route).length) ids J.b.count)
    (hIncD : Apart incidence (2*(ownerRouteIncidences route).length) dst requests)
    (hOffI : Apart offsets (ownerRouteIncidences route).length ids J.b.count)
    (hOffD : Apart offsets (ownerRouteIncidences route).length dst requests)
    (hSep : Apart ids J.b.count dst requests)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [J.b.count,bucket,incidence,offsets,ids,dst,requests] μ
      (selectorHighJobRouteTime J.b.count) (fun _ out =>
        SelectorHighJobRouteReady J lim out ∧
        ∀ z, Outside ids J.b.count z → Outside dst requests z → out z = μ z) := by
  obtain ⟨body,hBody,hEnd⟩ := selectorHighJobRoute_owner_meets (d := d) route g occ value hGroup he
    hOcc hIDs hOffsets hBucket hIncidence hOffsetsFit hIdsFit hDstFit hBucketI hBucketD
    hIncI hIncD hOffI hOffD hSep hSpace hTwo
  refine ⟨body,hBody,hEnd.mono le_rfl ?_⟩
  intro result h
  refine ⟨⟨?_,?_⟩,h.2⟩
  · intro i hi
    have hCell : ids+i < lim.space := by omega
    rw [hIdsBase,hRequest ⟨i,hi⟩,← Nat.cast_add]
    exact ⟨⟨by positivity,by exact_mod_cast hCell⟩,by simpa using (h.1 ⟨i,hi⟩).1⟩
  · intro i hi
    let r := ((ownerRouteIncidenceVector route).get (occ ⟨i,hi⟩)).1
    have hr := r.isLt
    have hCell : dst+r.val < lim.space := by omega
    rw [hOffsetBase,hRequest ⟨i,hi⟩,hValue ⟨i,hi⟩]
    change Limits.Addr lim ((dst : ℤ)+(r.val : ℤ)) ∧
      result.mem ((dst : ℤ)+(r.val : ℤ)).toNat = value (occ ⟨i,hi⟩)
    rw [← Nat.cast_add]
    exact ⟨⟨by positivity,by exact_mod_cast hCell⟩,by simpa [r] using (h.1 ⟨i,hi⟩).2⟩

/-- Run the route writer and then the shared job-preparation pipeline.
Both calls project their arguments from the immutable job row. -/
def selectorHighJobRoutedPreparationBody (pRoute pPrepare discard : ℕ)
    (routeArgs prepareArgs : List ℕ) : Stmt :=
  .call pRoute (routeArgs.map v) discard ;;
  .call pPrepare (prepareArgs.map v) 0

private theorem selectorHighJobRoute_callArgs {lim : Limits} (loc : ℕ → ℤ) (mem : ℕ → ℤ)
    (slots : List ℕ) :
    (∀ e ∈ slots.map v, e.Safe lim ⟨loc,mem⟩) ∧
    (slots.map v).map (·.val ⟨loc,mem⟩) = slots.map loc := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    trivial
  · simp [List.map_map,Function.comp_def,Expr.val]

private theorem selectorHighJobRoute_callCost (slots : List ℕ) :
    ((slots.map v).map Expr.cost).sum = slots.length := by
  induction slots with
  | nil => rfl
  | cons i slots ih =>
    simp only [List.map_cons,List.sum_cons,Expr.cost,List.length_cons,ih]
    omega

/-- Fixed composition suitable for the job-argument loader. The preparation
callback receives the actual authenticated route tables and writer frame. -/
theorem selectorHighJobRoutedPreparation_meets {w : ℕ} (J : SelectorTileScheduledJob w)
    {lim : Limits} {P : Program} {d entry pRoute pPrepare discard ids dst requests fuel row : ℕ}
    {μ : ℕ → ℤ} (args : List ℤ) (routeArgs prepareArgs : List ℕ) (saved : Set ℕ)
    (he : P[entry]? = some
      (selectorHighJobRoutedPreparationBody pRoute pPrepare discard routeArgs prepareArgs))
    (hDepth : d < lim.depth) (hDiscard : discard ∉ prepareArgs)
    (hSaved : ∀ z ∈ saved, Outside ids J.b.count z ∧ Outside dst requests z)
    (hRoute : Meets lim P pRoute (d+1) (routeArgs.map (frame args)) μ
      (selectorHighJobRouteTime J.b.count) (fun _ out =>
        SelectorHighJobRouteReady J lim out ∧
        ∀ z, Outside ids J.b.count z → Outside dst requests z → out z = μ z))
    (hPrepare : ∀ mem, SelectorHighJobRouteReady J lim mem →
      (∀ z, Outside ids J.b.count z → Outside dst requests z → mem z = μ z) →
      Meets lim P pPrepare (d+1) (prepareArgs.map (frame args)) mem fuel
        (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = mem z)) :
    Meets lim P entry d args μ
      (selectorHighJobRouteTime J.b.count+fuel+routeArgs.length+prepareArgs.length+4)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = μ z) := by
  have hArgs (r : ℤ) : prepareArgs.map (frame (setLocal args discard r)) =
      prepareArgs.map (frame args) := by
    apply List.map_congr_left
    intro i hi
    have hn : i ≠ discard := fun h => hDiscard (h ▸ hi)
    rw [frame_setLocal,if_neg hn]
  apply Meets.of_body he
  unfold selectorHighJobRoutedPreparationBody
  refine Ends.callToThen hRoute ?_ (selectorHighJobRoute_callArgs _ _ _) hDepth ?_
  · rintro r mem ⟨hReady,hFrame⟩
    refine Ends.callTo (hPrepare mem hReady hFrame) ?_ ?_ hDepth ?_
    · rintro _ out ⟨hPrepared,hKeep⟩
      exact ⟨hPrepared,fun z hz => (hKeep z hz).trans (hFrame z (hSaved z hz).1 (hSaved z hz).2)⟩
    · simpa only [hArgs] using
        (selectorHighJobRoute_callArgs (lim := lim) (frame (setLocal args discard r)) mem prepareArgs)
    · rw [selectorHighJobRoute_callCost,selectorHighJobRoute_callCost]
      omega
  · rw [selectorHighJobRoute_callCost]
    omega

/-- Use the existing concrete metadata and two tensor writers as the
preparation continuation of the authenticated route call. -/
theorem selectorHighConcreteJobRoutedPreparation_meets
    {w : ℕ} (J : SelectorTileScheduledJob w) (plan : SelectorHighConcreteJobPlan J)
    (A : SelectorHighCSRScheduleABI)
    {lim : Limits} {P : Program} {d entry pRoute discard ids dst requests row : ℕ}
    {μ : ℕ → ℤ} (args : List ℤ) (routeArgs prepareArgs : List ℕ) (saved : Set ℕ)
    (he : P[entry]? = some
      (selectorHighJobRoutedPreparationBody pRoute A.pPipeline discard routeArgs prepareArgs))
    (hPipe : P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDiscard : discard ∉ prepareArgs) (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSaved : ∀ z ∈ saved, Outside ids J.b.count z ∧ Outside dst requests z)
    (hRoute : Meets lim P pRoute (d+1) (routeArgs.map (frame args)) μ
      (selectorHighJobRouteTime J.b.count) (fun _ out =>
        SelectorHighJobRouteReady J lim out ∧
        ∀ z, Outside ids J.b.count z → Outside dst requests z → out z = μ z))
    (hReady : ∀ mem, SelectorHighJobRouteReady J lim mem →
      (∀ z, Outside ids J.b.count z → Outside dst requests z → mem z = μ z) →
      SelectorHighConcreteJobReady plan A lim P (d+1) row (prepareArgs.map (frame args)) mem saved) :
    Meets lim P entry d args μ
      (selectorHighJobRouteTime J.b.count +
        A.stageTime J (selectorHighConcreteMetadataTime J)
          (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live) +
        routeArgs.length+prepareArgs.length+4)
      (fun _ out => J.LightPrepared lim out row ∧ ∀ z ∈ saved, out z = μ z) := by
  refine selectorHighJobRoutedPreparation_meets J args routeArgs prepareArgs saved he
    (by omega) hDiscard hSaved hRoute ?_
  intro mem hRouteReady hFrame
  exact ((hReady mem hRouteReady hFrame).stages hSpace (by omega)).prepared hPipe
    (by omega) hL hR

end APSPResearch

end

/-! ### merged from `SelectorHighCSRScheduleProtected` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- Preserve every preserved input word through both the grouped CSR
visitor and the actual raw products. A preserved word lies in the
visitor's immutable set and is outside every job's scatter targets. -/
theorem selectorHighCSRSchedule_dispatch_preserves
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked preserved : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPipeline : S.P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hStart : Start S d (selectorVisitBucketsBody pJob)
      ⟨frame [total,ptr,ids,ctx],μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorVisitBucketsBody pJob).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hStages : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      SelectorHighCSRScheduleStages A (jobs j) S.lim S.P (d+2) (base+11*j)
        (metaFuel j) (leftFuel j) (args j) mem
        (selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j))
    (hProtectedFit : ∀ z ∈ preserved, Limits.Addr S.lim z ∧ z.toNat ∈ immutable)
    (hProtectedHigh : ∀ z ∈ preserved, 81 ≤ z)
    (hProtectedJob : ∀ j < total, (jobs j).b.count ≠ 0 → ∀ z ∈ preserved,
      (jobs j).b.RuntimeCallerCell (jobs j).p.start z)
    (hNoScatter : ∀ j < total, ∀ z ∈ preserved, ∀ k < (jobs j).b.count,
      z ≠ (jobs j).scatter.base+(jobs j).request k)
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = mid z) ∧
      (∀ z ∈ preserved, next z = BitVec.ofInt w (μ z.toNat)) ∧
      (∀ z, Limits.Addr S.lim z → z.toNat ∈ immutable → mid z = BitVec.ofInt w (μ z.toNat)) := by
  intro prepFuel rawFuel
  let Stable (mem : ℕ → ℤ) := ∀ z ∈ immutable, mem z = μ z
  let rows (j : ℕ) := base+11*j
  let work (j : ℕ) := A.stepTime (jobs j) (metaFuel j) (leftFuel j)
  have hStep (j : ℕ) (hj : j < total) (mem : ℕ → ℤ) (hs : Stable mem) :
      Meets S.lim S.P pJob (d+1) [ctx,j,((ids+j : ℕ) : ℤ),1] mem (work j) (fun _ out =>
        Stable out ∧ (jobs j).LightPrepared S.lim out (rows j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (rows i) z → out z = mem z) := by
    have hArgFit : ctx+A.argc*j+A.argc ≤ S.lim.space := by
      have hm := Nat.mul_le_mul_left A.argc (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hm
      omega
    exact selectorHighCSRSchedule_step A jobs rows immutable (args j) hJob hPipeline hDepth
      hSpace hL hR hSmall hArgFit (hArgs j hj)
      (fun i hi => (hs _ (hArgData j hj i hi).1).trans (hArgData j hj i hi).2) hs
      (hStages j hj mem hs)
  obtain ⟨mid,out,slack,hSlack,hStable,hFrame,hReady,hPrep⟩ :=
    selectorCompiledJobPreparation_reserved (t := t+rawFuel) S jobs rows work μ initial Stable he hStart
      (fun _ _ => rfl)
      (fun mem hs j hj => (hs _ (hPtr j hj).1).trans (hPtr j hj).2)
      hPtrFit hIdsFit hSpace (by omega) hStep
  have hb : mid baseCell = BitVec.ofInt w (base : ℤ) := by
    rw [hFrame.rel.read hBaseAddr,(hStable _ hBase.1).trans hBase.2]
  have hc : mid countCell = BitVec.ofInt w (total : ℤ) := by
    rw [hFrame.rel.read hCountAddr,(hStable _ hCount.1).trans hCount.2]
  have hp : ∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ)) := by
    intro j hj
    simpa only [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hReady j hj
  have hLayout : SelectorTileScheduledLayout jobs base total (tracked ∪ preserved) := by
    refine ⟨layout.baseLower,layout.tableTop,layout.futureHigh,layout.futureProtected,?_,?_⟩
    · intro z hz
      exact hz.elim (layout.trackedHigh z) (hProtectedHigh z)
    · intro j hj hn z hz
      exact hz.elim (layout.trackedProtected j hj hn z) (hProtectedJob j hj hn z)
  obtain ⟨next,hRun,_,hEffect,hNeg⟩ := selectorTileScheduledDispatch_fromCells
    jobs base total (t+slack) (tracked ∪ preserved) hLayout before after mid baseCell countCell hw
    hBaseCell hCountCell hb hc hp
  refine ⟨mid,next,out,slack,hSlack,hFrame,hp,?_,fun z hz => hEffect z (Or.inl hz),hNeg,?_,?_⟩
  · have hSwap : t+stepsPerStep S.disp*prepFuel+rawFuel = (t+rawFuel)+stepsPerStep S.disp*prepFuel := by omega
    rw [hSwap,hPrep,← hBefore,hCode]
    have hTime : t+rawFuel+slack = (t+slack)+7+
        ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel := by
      dsimp [rawFuel]
      omega
    rw [hTime]
    exact hRun
  · intro z hz
    have hZero : (∑ j ∈ Finset.range total, (jobs j).contribution z) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact (jobs j).contribution_eq_zero z (hNoScatter j (Finset.mem_range.mp hj) z hz)
    have hFrame' : next z = mid z := by simpa [hZero] using hEffect z (Or.inr hz)
    obtain ⟨hFit,hKeep⟩ := hProtectedFit z hz
    exact hFrame'.trans ((hFrame.rel.read hFit).trans (congrArg (BitVec.ofInt w) (hStable _ hKeep)))
  · intro z hFit hKeep
    rw [hFrame.rel.read hFit,hStable _ hKeep]


/-- The bank lies below the tile arena and outside the three raw
scratch ranges used by a job. Hence the raw caller frame applies
to every bank address. -/
theorem selectorHighCSRBank_runtimeCaller {w : ℕ}
    (J : SelectorTileScheduledJob w) {bank size : ℕ}
    (hHigh : 81 ≤ bank) (hArena : bank+size ≤ J.p.start)
    (hDiv : (bank : ℤ)+size ≤ J.d.table ∨ J.d.table+J.d.bits ≤ bank)
    (hRequests : (bank : ℤ)+size ≤ J.b.requests ∨ J.b.requests+J.b.count ≤ bank)
    (hResults : (bank : ℤ)+size ≤ J.b.results ∨ J.b.results+J.b.count ≤ bank) :
    ∀ z ∈ Set.Ico (bank : ℤ) ((bank : ℤ)+size),
      J.b.RuntimeCallerCell J.p.start z := by
  rintro z ⟨hLo,hHi⟩
  unfold SelectorTileBatch.RuntimeCallerCell SelectorTileBatchReadDivisor.Protected
  refine ⟨by omega,by omega,⟨by omega,?_⟩,Or.inr (by omega),?_,?_⟩
  · rcases hDiv with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hRequests with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hResults with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end APSPResearch

end

/-! ### merged from `OracleLightHighCountRunDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

/-- Run the actual grouped visitor and raw tile dispatcher. With an
authenticated per-rank product sum, the resulting signed slab is ready
to be consumed by the translated count loop. -/
theorem selectorHighCSRSchedule_dispatch_countSlab
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t requests left right dim H : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked preserved : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPipeline : S.P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hStart : Start S d (selectorVisitBucketsBody pJob)
      ⟨frame [total,ptr,ids,ctx],μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorVisitBucketsBody pJob).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hStages : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      SelectorHighCSRScheduleStages A (jobs j) S.lim S.P (d+2) (base+11*j)
        (metaFuel j) (leftFuel j) (args j) mem
        (selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j))
    (hProtectedFit : ∀ z ∈ preserved, Limits.Addr S.lim z ∧ z.toNat ∈ immutable)
    (hProtectedHigh : ∀ z ∈ preserved, 81 ≤ z)
    (hProtectedJob : ∀ j < total, (jobs j).b.count ≠ 0 → ∀ z ∈ preserved,
      (jobs j).b.RuntimeCallerCell (jobs j).p.start z)
    (hNoScatter : ∀ j < total, ∀ z ∈ preserved, ∀ k < (jobs j).b.count,
      z ≠ (jobs j).scatter.base+(jobs j).request k)
    (hi : ℕ) (high : Fin requests → Fin left → Fin right → ℤ → ℤ)
    (hSlabFit : hi+requests*(left*(right*(2*dim+1))) ≤ S.lim.space)
    (hSlabZero : ∀ x, hi ≤ x → x < hi+requests*(left*(right*(2*dim+1))) →
      x ∈ immutable ∧ μ x = 0)
    (hSlabTrack : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      ((selectorHighCountRunCell hi q i j r : ℕ) : ℤ) ∈ tracked)
    (hSlabSum : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      (∑ t ∈ Finset.range total, (jobs t).contribution (selectorHighCountRunCell hi q i j r)) =
        (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim))
    (hSlabWord : ∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
      |(Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)| < (2 : ℤ)^(w-1))
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = mid z) ∧
      (∀ z ∈ preserved, next z = BitVec.ofInt w (μ z.toNat)) ∧
      (∀ (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)),
        (next (selectorHighCountRunCell hi q i j r)).toInt =
          (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)) := by
  intro prepFuel rawFuel
  obtain ⟨mid,next,out,slack,hSlack,hFrame,hReady,hExec,hEffect,hNeg,hPreserved,hMid⟩ :=
    selectorHighCSRSchedule_dispatch_preserves S A jobs args metaFuel leftFuel immutable μ initial
      before after baseCell countCell tracked preserved layout he hJob hPipeline hStart hBefore hCode
      hPtrFit hIdsFit hSpace hDepth hL hR hSmall hArgsFit hPtr hArgs hArgData hStages
      hProtectedFit hProtectedHigh hProtectedJob hNoScatter hw hBaseCell hCountCell hBaseAddr hCountAddr
      hBase hCount
  exact ⟨mid,next,out,slack,hSlack,hFrame,hReady,hExec,hEffect,hNeg,hPreserved,
    selectorHighCountRunSlab_toInt jobs hi tracked mid next high hw hEffect hSlabTrack
      (selectorHighCountRunSlab_midZero hi immutable hMid hSlabFit hSlabZero) hSlabSum hSlabWord⟩

/-- Execute one grouped CSR pass into an existing accumulator. Preparation
keeps its incoming words, and the compiled scatter adds the per-cell
contribution modulo the word size. Decode only after the last pass. -/
theorem selectorHighCSRSchedule_dispatch_accumulator
    {w : ℕ} (S : Setting w) {d stack pos entry pJob total ptr ids ctx base t : ℕ}
    (A : SelectorHighCSRScheduleABI) (jobs : ℕ → SelectorTileScheduledJob w)
    (args : ℕ → List ℤ) (metaFuel leftFuel : ℕ → ℕ)
    (immutable : Set ℕ) (μ : ℕ → ℤ) (initial : ℤ → BitVec w)
    (before after : List EndStatement.Instr) (baseCell countCell : ℤ) (tracked preserved : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (he : S.P[entry]? = some (selectorVisitBucketsBody pJob))
    (hJob : S.P[pJob]? = some (selectorHighCSRScheduleStepBody A.pPipeline A.argc))
    (hPipeline : S.P[A.pPipeline]? = some (selectorLightJobPipelineBody A.pMeta A.pLeft A.pRight A.discard
      A.metaArgs A.leftArgs A.rightArgs))
    (hStart : Start S d (selectorVisitBucketsBody pJob)
      ⟨frame [total,ptr,ids,ctx],μ⟩ pos stack initial)
    (hBefore : before.length = pos+(selectorVisitBucketsBody pJob).size S.F)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hPtrFit : ptr+total+1 ≤ S.lim.space) (hIdsFit : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d+2 < S.lim.depth)
    (hL : A.discard ∉ A.leftArgs) (hR : A.discard ∉ A.rightArgs)
    (hSmall : (A.argc : ℤ) ≤ S.lim.word)
    (hArgsFit : ctx+A.argc*total ≤ S.lim.space)
    (hPtr : ∀ j ≤ total, ptr+j ∈ immutable ∧ μ (ptr+j) = (j : ℤ))
    (hArgs : ∀ j < total, (args j).length = A.argc)
    (hArgData : ∀ j < total, ∀ i (hi : i < (args j).length),
      ctx+A.argc*j+i ∈ immutable ∧ μ (ctx+A.argc*j+i) = (args j)[i])
    (hStages : ∀ j < total, ∀ mem, (∀ z ∈ immutable, mem z = μ z) →
      SelectorHighCSRScheduleStages A (jobs j) S.lim S.P (d+2) (base+11*j)
        (metaFuel j) (leftFuel j) (args j) mem
        (selectorHighCSRScheduleSaved jobs (fun i => base+11*i) immutable j))
    (hProtectedFit : ∀ z ∈ preserved, Limits.Addr S.lim z ∧ z.toNat ∈ immutable)
    (hProtectedHigh : ∀ z ∈ preserved, 81 ≤ z)
    (hProtectedJob : ∀ j < total, (jobs j).b.count ≠ 0 → ∀ z ∈ preserved,
      (jobs j).b.RuntimeCallerCell (jobs j).p.start z)
    (hNoScatter : ∀ j < total, ∀ z ∈ preserved, ∀ k < (jobs j).b.count,
      z ≠ (jobs j).scatter.base+(jobs j).request k)
    {Cell : Type*} (address : Cell → ℤ) (delta : Cell → ℤ)
    (hCell : ∀ c, address c ∈ tracked ∧ Limits.Addr S.lim (address c) ∧
      (address c).toNat ∈ immutable)
    (hSum : ∀ c, (∑ j ∈ Finset.range total, (jobs j).contribution (address c)) = delta c)
    (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseAddr : Limits.Addr S.lim baseCell) (hCountAddr : Limits.Addr S.lim countCell)
    (hBase : baseCell.toNat ∈ immutable ∧ μ baseCell.toNat = (base : ℤ))
    (hCount : countCell.toNat ∈ immutable ∧ μ countCell.toNat = (total : ℤ)) :
    let prepFuel := (∑ j ∈ Finset.range total, (A.stepTime (jobs j) (metaFuel j) (leftFuel j)+80))+10
    let rawFuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
    ∃ (mid next : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*prepFuel ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (base+11*(j : ℤ))) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*prepFuel+rawFuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+1083) next ∧
      (∀ z ∈ tracked, next z = mid z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = mid z) ∧
      (∀ z ∈ preserved, next z = BitVec.ofInt w (μ z.toNat)) ∧
      (∀ c, next (address c) = initial (address c) + BitVec.ofInt w (delta c)) := by
  intro prepFuel rawFuel
  obtain ⟨mid,next,out,slack,hSlack,hFrame,hReady,hExec,hEffect,hNeg,hPreserved,hMid⟩ :=
    selectorHighCSRSchedule_dispatch_preserves S A jobs args metaFuel leftFuel immutable μ initial
      before after baseCell countCell tracked preserved layout he hJob hPipeline hStart hBefore hCode
      hPtrFit hIdsFit hSpace hDepth hL hR hSmall hArgsFit hPtr hArgs hArgData hStages
      hProtectedFit hProtectedHigh hProtectedJob hNoScatter hw hBaseCell hCountCell hBaseAddr hCountAddr
      hBase hCount
  refine ⟨mid,next,out,slack,hSlack,hFrame,hReady,hExec,hEffect,hNeg,hPreserved,?_⟩
  intro c
  obtain ⟨hTracked,hAddr,hImmutable⟩ := hCell c
  rw [hEffect _ hTracked,hMid _ hAddr hImmutable,hStart.toFramed.rel.read hAddr,hSum]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerMaskQuota` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One Boolean count for each of the mask profile conditions. -/
def selectorHighOwnerMaskViolationBody : Stmt := .set 0 (v 2 *' (k 1 -' v 0))
def selectorHighOwnerMaskRemoveBody : Stmt := .set 0 (v 1 *' (k 1 -' v 2))
def selectorHighOwnerMaskAddBody : Stmt := .set 0 (v 2 *' (k 1 -' v 1))

theorem selectorHighOwnerMaskCounts_site_meets {lim : Limits} {P : Program}
    {d pViolation pRemove pAdd : ℕ} {μ : ℕ → ℤ} (q b o : Bool)
    (hViolation : P[pViolation]? = some selectorHighOwnerMaskViolationBody)
    (hRemove : P[pRemove]? = some selectorHighOwnerMaskRemoveBody)
    (hAdd : P[pAdd]? = some selectorHighOwnerMaskAddBody)
    (hWord : 1 ≤ lim.word) :
    let bit : Bool → ℤ := fun t => if t then 1 else 0
    (Meets lim P pViolation d [bit q,bit b,bit o] μ 12
      (fun ret out => ret = bit (o && !q) ∧ out = μ)) ∧
    (Meets lim P pRemove d [bit q,bit b,bit o] μ 12
      (fun ret out => ret = bit (b && !o) ∧ out = μ)) ∧
    (Meets lim P pAdd d [bit q,bit b,bit o] μ 12
      (fun ret out => ret = bit (o && !b) ∧ out = μ)) := by
  intro bit
  refine ⟨Meets.of_body hViolation ?_,Meets.of_body hRemove ?_,Meets.of_body hAdd ?_⟩ <;>
    simp only [selectorHighOwnerMaskViolationBody,selectorHighOwnerMaskRemoveBody,selectorHighOwnerMaskAddBody] <;>
    cases q <;> cases b <;> cases o <;>
    exact Ends.setTo _ ⟨rfl,rfl⟩ (by light_side [bit]) (by light_time)

/-- Compare all three read-only counts with the numerical profile and
return the original candidate code or the rejection sentinel. -/
def selectorHighOwnerMaskQuotaBody (pViolation pRemove pAdd : ℕ) : Stmt :=
  .call pViolation [v 0,v 1,v 2,v 3] 8 ;;
  .call pRemove [v 0,v 1,v 2,v 3] 9 ;;
  .call pAdd [v 0,v 1,v 2,v 3] 10 ;;
  .ite (v 8 =' k 0)
    (.ite (v 9 =' v 4)
      (.ite (v 10 =' v 5) (.set 0 (v 6)) (.set 0 (v 7)))
      (.set 0 (v 7)))
    (.set 0 (v 7))

theorem selectorHighOwnerMaskQuota_meets {lim : Limits} {P : Program}
    {d entry pViolation pRemove pAdd size q b o remove add code sentinel fuel : ℕ} {μ : ℕ → ℤ}
    (violations removed added : ℕ)
    (he : P[entry]? = some (selectorHighOwnerMaskQuotaBody pViolation pRemove pAdd))
    (hDepth : d < lim.depth)
    (hCode : (code : ℤ) ≤ lim.word) (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hV : Meets lim P pViolation (d+1) [size,q,b,o] μ fuel
      (fun ret out => ret = (violations : ℤ) ∧ out = μ))
    (hR : Meets lim P pRemove (d+1) [size,q,b,o] μ fuel
      (fun ret out => ret = (removed : ℤ) ∧ out = μ))
    (hA : Meets lim P pAdd (d+1) [size,q,b,o] μ fuel
      (fun ret out => ret = (added : ℤ) ∧ out = μ)) :
    Meets lim P entry d [size,q,b,o,remove,add,code,sentinel] μ (3*fuel+65) (fun ret out =>
      ret = (if violations = 0 ∧ removed = remove ∧ added = add then (code : ℤ) else sentinel) ∧
      out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerMaskQuotaBody
  light_call hV with vcount mem hV'
  obtain ⟨rfl,rfl⟩ := hV'
  light_call hR with rcount mem hR'
  obtain ⟨rfl,rfl⟩ := hR'
  light_call hA with acount mem hA'
  obtain ⟨rfl,rfl⟩ := hA'
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hv : violations = 0 := by simpa [Cond.Holds,Expr.val,setLocal] using h
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have hr : removed = remove := by simpa [Cond.Holds,Expr.val,setLocal] using h
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        have ha : added = add := by simpa [Cond.Holds,Expr.val,setLocal] using h
        exact Ends.setTo (code : ℤ) ⟨by simp [hv,hr,ha,setLocal],rfl⟩ (by light_side) (by light_time)
      · intro h
        have ha : added ≠ add := by simpa [Cond.Holds,Expr.val,setLocal] using h
        exact Ends.setTo (sentinel : ℤ) ⟨by simp [hv,hr,ha,setLocal],rfl⟩ (by light_side) (by light_time)
    · intro h
      have hr : removed ≠ remove := by simpa [Cond.Holds,Expr.val,setLocal] using h
      exact Ends.setTo (sentinel : ℤ) ⟨by simp [hv,hr,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hv : violations ≠ 0 := by simpa [Cond.Holds,Expr.val,setLocal] using h
    exact Ends.setTo (sentinel : ℤ) ⟨by simp [hv,setLocal],rfl⟩ (by light_side) (by light_time)

private theorem selectorHighOwnerMaskFold_meets {lim : Limits} {P : Program}
    {d entry pSite size q b o : ℕ} {μ : ℕ → ℤ}
    (Q B O pred : ℕ → Prop) [DecidablePred Q] [DecidablePred B]
    [DecidablePred O] [DecidablePred pred]
    (he : P[entry]? = some (selectorHighOwnerSiteFoldBody pSite))
    (hDepth : d < lim.depth)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space) (hO : o+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hData : ∀ i < size, μ (q+i) = (if Q i then 1 else 0) ∧
      μ (b+i) = (if B i then 1 else 0) ∧ μ (o+i) = (if O i then 1 else 0))
    (hSite : ∀ i < size, Meets lim P pSite (d+1)
      [if Q i then 1 else 0,if B i then 1 else 0,if O i then 1 else 0] μ 12
      (fun ret out => ret = (if pred i then 1 else 0) ∧ out = μ)) :
    Meets lim P entry d [size,q,b,o] μ (selectorHighOwnerSiteFoldTime size 12)
      (fun ret out => ret = (((Finset.range size).filter pred).card : ℤ) ∧ out = μ) := by
  have hOne : 1 ≤ lim.word ∨ size = 0 := by omega
  have hSum (i : ℕ) (hi : i ≤ size) :
      |∑ k ∈ Finset.range i, (if pred k then (1 : ℤ) else 0)| ≤ lim.word := by
    rw [Finset.sum_boole pred,abs_of_nonneg (by positivity)]
    have h := Finset.card_filter_le (s := Finset.range i) (p := pred)
    rw [Finset.card_range] at h
    exact (Nat.cast_le.mpr h).trans (by omega)
  have hWord (i : ℕ) (hi : i < size) :
      |(if Q i then (1 : ℤ) else 0)| ≤ lim.word ∧
        |(if B i then (1 : ℤ) else 0)| ≤ lim.word ∧
        |(if O i then (1 : ℤ) else 0)| ≤ lim.word := by
    split <;> split <;> split <;> simp_all <;> omega
  have hRun := selectorHighOwnerSiteFold_meets (fun i => if Q i then 1 else 0)
    (fun i => if B i then 1 else 0) (fun i => if O i then 1 else 0)
    (fun i => if pred i then 1 else 0) he hDepth hQ hB hO hSpace hData hWord hSum hSite
  simpa only [Finset.sum_boole] using hRun

/-- Full read-only mask-candidate checker on the decoded private-site
arrays, returning a candidate code exactly when it satisfies the profile. -/
theorem selectorHighOwnerMaskQuota_candidate_meets {lim : Limits} {P : Program}
    {d entry pV pR pA pVSite pRSite pASite size q b o remove add code sentinel : ℕ}
    {μ : ℕ → ℤ} (Q B O : Finset (Fin size))
    [Decidable (AlignedOwnerMaskEligible Q B O remove add)]
    (he : P[entry]? = some (selectorHighOwnerMaskQuotaBody pV pR pA))
    (hV : P[pV]? = some (selectorHighOwnerSiteFoldBody pVSite))
    (hR : P[pR]? = some (selectorHighOwnerSiteFoldBody pRSite))
    (hA : P[pA]? = some (selectorHighOwnerSiteFoldBody pASite))
    (hVSite : P[pVSite]? = some selectorHighOwnerMaskViolationBody)
    (hRSite : P[pRSite]? = some selectorHighOwnerMaskRemoveBody)
    (hASite : P[pASite]? = some selectorHighOwnerMaskAddBody)
    (hDepth : d+1 < lim.depth)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space) (hO : o+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hCode : (code : ℤ) ≤ lim.word) (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin size, μ (q+i.val) = (if i ∈ Q then 1 else 0) ∧
      μ (b+i.val) = (if i ∈ B then 1 else 0) ∧ μ (o+i.val) = (if i ∈ O then 1 else 0)) :
    Meets lim P entry d [size,q,b,o,remove,add,code,sentinel] μ
      (3*selectorHighOwnerSiteFoldTime size 12+65) (fun ret out =>
        ret = (if AlignedOwnerMaskEligible Q B O remove add then (code : ℤ) else sentinel) ∧
        out = μ) := by
  classical
  let Pq (i : ℕ) := ∃ hi : i < size, (⟨i,hi⟩ : Fin size) ∈ Q
  let Pb (i : ℕ) := ∃ hi : i < size, (⟨i,hi⟩ : Fin size) ∈ B
  let Po (i : ℕ) := ∃ hi : i < size, (⟨i,hi⟩ : Fin size) ∈ O
  have hNative (i : ℕ) (hi : i < size) :
      μ (q+i) = (if Pq i then 1 else 0) ∧ μ (b+i) = (if Pb i then 1 else 0) ∧
        μ (o+i) = (if Po i then 1 else 0) := by
    simpa [Pq,Pb,Po,hi] using hData ⟨i,hi⟩
  let v := ((Finset.range size).filter fun i => Po i ∧ ¬Pq i).card
  let r := ((Finset.range size).filter fun i => Pb i ∧ ¬Po i).card
  let a := ((Finset.range size).filter fun i => Po i ∧ ¬Pb i).card
  have hScalar (i : ℕ) :=
    selectorHighOwnerMaskCounts_site_meets (μ := μ) (d := d+2)
      (decide (Pq i)) (decide (Pb i)) (decide (Po i)) hVSite hRSite hASite hOne
  have hVRun := selectorHighOwnerMaskFold_meets (d := d+1) Pq Pb Po (fun i => Po i ∧ ¬Pq i)
    hV (by omega) hQ hB hO hSpace hNative (fun i _ => by simpa using (hScalar i).1)
  have hRRun := selectorHighOwnerMaskFold_meets (d := d+1) Pq Pb Po (fun i => Pb i ∧ ¬Po i)
    hR (by omega) hQ hB hO hSpace hNative (fun i _ => by simpa using (hScalar i).2.1)
  have hARun := selectorHighOwnerMaskFold_meets (d := d+1) Pq Pb Po (fun i => Po i ∧ ¬Pb i)
    hA (by omega) hQ hB hO hSpace hNative (fun i _ => by simpa using (hScalar i).2.2)
  have hCard (S T : Finset (Fin size)) :
      ((Finset.range size).filter fun i =>
        (∃ hi : i < size, (⟨i,hi⟩ : Fin size) ∈ S) ∧
          ¬ (∃ hi : i < size, (⟨i,hi⟩ : Fin size) ∈ T)).card =
        (Finset.univ.filter fun i => i ∈ S ∧ i ∉ T).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hi,⟨_,hs⟩,hn⟩
      exact ⟨⟨i,hi⟩,⟨hs,fun ht => hn ⟨hi,ht⟩⟩,rfl⟩
    · rintro ⟨j,⟨hs,hn⟩,rfl⟩
      exact ⟨j.isLt,⟨j.isLt,hs⟩,fun ⟨_,ht⟩ => hn ht⟩
  have hCheck : AlignedOwnerMaskEligible Q B O remove add ↔ v = 0 ∧ r = remove ∧ a = add := by
    rw [selectorHighOwnerMaskSite_eligible, show v = _ from hCard O Q,
      show r = _ from hCard B O, show a = _ from hCard O B]
  refine (selectorHighOwnerMaskQuota_meets (d := d) v r a he (by omega) hCode hSentinel
    hVRun hRRun hARun).mono le_rfl ?_
  intro _ _ h
  simpa only [hCheck] using h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelQuota` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the site classifier to the indicator for one quota.
The two callbacks use the fixed tags 1 and 2. -/
def selectorHighOwnerLabelIndicatorBody (pClassify tag : ℕ) : Stmt :=
  .call pClassify [v 0,v 1,v 2] 3 ;;
  .ite (v 3 =' k tag) (.set 0 (k 1)) (.set 0 (k 0))

def selectorHighOwnerLabelSiteCode (q b o : ℤ) : ℤ :=
  if b = 0 ∨ o = 0 ∨ b = o then 0 else if q = 0 then 1 else 2

theorem selectorHighOwnerLabelIndicator_meets {lim : Limits} {P : Program}
    {d entry pClassify tag : ℕ} {μ : ℕ → ℤ} {q b o : ℤ}
    (he : P[entry]? = some (selectorHighOwnerLabelIndicatorBody pClassify tag))
    (hc : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d < lim.depth) (hWord : 2 ≤ lim.word) (hTag : (tag : ℤ) ≤ lim.word) :
    Meets lim P entry d [q,b,o] μ 60 (fun ret out =>
      ret = (if selectorHighOwnerLabelSiteCode q b o = (tag : ℤ) then 1 else 0) ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerLabelIndicatorBody
  have hClassify := selectorHighOwnerLabelSite_meets (d := d+1) (μ := μ)
    (q := q) (b := b) (o := o) hc hWord
  light_call hClassify with ret mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have ht : selectorHighOwnerLabelSiteCode q b o = (tag : ℤ) := by
      simpa [selectorHighOwnerLabelSiteCode,Cond.Holds,Expr.val,setLocal] using h
    exact Ends.setTo 1 ⟨by simp [ht,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have ht : selectorHighOwnerLabelSiteCode q b o ≠ (tag : ℤ) := by
      simpa [selectorHighOwnerLabelSiteCode,Cond.Holds,Expr.val,setLocal] using h
    exact Ends.setTo 0 ⟨by simp [ht,setLocal],rfl⟩ (by light_side) (by light_time)

/-- Test the label profile with one fold per query-private status. The
chosen mask is supplied by the outer evaluator. -/
def selectorHighOwnerLabelQuotaBody (pPrivate pOrdinary : ℕ) : Stmt :=
  .call pPrivate [v 0,v 1,v 2,v 3] 8 ;;
  .call pOrdinary [v 0,v 1,v 2,v 3] 9 ;;
  .ite (v 8 =' v 4)
    (.ite (v 9 =' v 5) (.set 0 (v 6)) (.set 0 (v 7)))
    (.set 0 (v 7))

theorem selectorHighOwnerLabelQuota_meets {lim : Limits} {P : Program}
    {d entry pPrivate pOrdinary size q b o privateQuota ordinaryQuota code sentinel fuel : ℕ}
    {μ : ℕ → ℤ} (privateCount ordinaryCount : ℕ)
    (he : P[entry]? = some (selectorHighOwnerLabelQuotaBody pPrivate pOrdinary))
    (hDepth : d < lim.depth)
    (hCode : (code : ℤ) ≤ lim.word) (_hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hp : Meets lim P pPrivate (d+1) [size,q,b,o] μ fuel
      (fun ret out => ret = (privateCount : ℤ) ∧ out = μ))
    (ho : Meets lim P pOrdinary (d+1) [size,q,b,o] μ fuel
      (fun ret out => ret = (ordinaryCount : ℤ) ∧ out = μ)) :
    Meets lim P entry d [size,q,b,o,privateQuota,ordinaryQuota,code,sentinel] μ
      (2*fuel+45) (fun ret out =>
        ret = (if privateCount = privateQuota ∧ ordinaryCount = ordinaryQuota then
          (code : ℤ) else sentinel) ∧ out = μ) := by
  apply Meets.of_body he
  unfold selectorHighOwnerLabelQuotaBody
  light_call hp with pc mem hP
  obtain ⟨rfl,rfl⟩ := hP
  light_call ho with oc mem hO
  obtain ⟨rfl,rfl⟩ := hO
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hPriv : privateCount = privateQuota := by simpa [Cond.Holds,Expr.val,setLocal] using h
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have hOrd : ordinaryCount = ordinaryQuota := by simpa [Cond.Holds,Expr.val,setLocal] using h
      exact Ends.setTo (code : ℤ) ⟨by simp [hPriv,hOrd,setLocal],rfl⟩ (by light_side) (by light_time)
    · intro h
      have hOrd : ordinaryCount ≠ ordinaryQuota := by simpa [Cond.Holds,Expr.val,setLocal] using h
      exact Ends.setTo (sentinel : ℤ) ⟨by simp [hPriv,hOrd,setLocal],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hPriv : privateCount ≠ privateQuota := by simpa [Cond.Holds,Expr.val,setLocal] using h
    exact Ends.setTo (sentinel : ℤ) ⟨by simp [hPriv,setLocal],rfl⟩ (by light_side) (by light_time)

private theorem selectorHighOwnerLetterCode_injective :
    Function.Injective selectorHighAnchorLetterCode := by
  change ∀ a b : Option (Bool × Bool), selectorHighAnchorLetterCode a =
    selectorHighAnchorLetterCode b → a = b
  decide

private theorem selectorHighOwnerLetterCode_bound (a : Option (Bool × Bool)) :
    |selectorHighAnchorLetterCode a| ≤ 4 := by
  revert a
  decide

private theorem selectorHighOwnerLabelCode_iff
    (query base owner : Option (Bool × Bool)) (flag : Bool) :
    selectorHighOwnerLabelSiteCode (selectorHighAnchorLetterCode query)
      (selectorHighAnchorLetterCode base) (selectorHighAnchorLetterCode owner) =
        (if flag then (1 : ℤ) else 2) ↔
      owner ≠ none ∧ base ≠ none ∧ base ≠ owner ∧ decide (query = none) = flag := by
  have eqLetters : selectorHighAnchorLetterCode base = selectorHighAnchorLetterCode owner ↔
      base = owner := selectorHighOwnerLetterCode_injective.eq_iff
  unfold selectorHighOwnerLabelSiteCode
  simp only [selectorHighAnchorLetterCode_eq_zero,eqLetters]
  by_cases hb : base = none <;> by_cases ho : owner = none <;> by_cases he : base = owner <;>
    by_cases hq : query = none <;> cases flag <;> simp_all

theorem selectorHighOwnerLabelFold_meets {lim : Limits} {P : Program}
    {d entry pSite pClassify size q b o : ℕ} {μ : ℕ → ℤ} (flag : Bool)
    (query base owner : Fin size → Option (Bool × Bool))
    (he : P[entry]? = some (selectorHighOwnerSiteFoldBody pSite))
    (hSite : P[pSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify (if flag then 1 else 2)))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+1 < lim.depth)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space) (hO : o+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hData : ∀ i : Fin size, μ (q+i.val) = selectorHighAnchorLetterCode (query i) ∧
      μ (b+i.val) = selectorHighAnchorLetterCode (base i) ∧
      μ (o+i.val) = selectorHighAnchorLetterCode (owner i)) :
    Meets lim P entry d [size,q,b,o] μ (selectorHighOwnerSiteFoldTime size 60)
      (fun ret out => ret = ((alignedOwnerRelabelSites query owner base flag).card : ℤ) ∧ out = μ) := by
  let code (word : Fin size → Option (Bool × Bool)) (i : ℕ) :=
    if hi : i < size then selectorHighAnchorLetterCode (word ⟨i,hi⟩) else 0
  let pred (i : ℕ) := selectorHighOwnerLabelSiteCode (code query i) (code base i) (code owner i) =
    (if flag then (1 : ℤ) else 2)
  have hNative (i : ℕ) (hi : i < size) :
      μ (q+i) = code query i ∧ μ (b+i) = code base i ∧ μ (o+i) = code owner i := by
    simpa [code,hi] using hData ⟨i,hi⟩
  have hSum (i : ℕ) (hi : i ≤ size) :
      |∑ k ∈ Finset.range i, (if pred k then (1 : ℤ) else 0)| ≤ lim.word := by
    rw [Finset.sum_boole pred,abs_of_nonneg (by positivity)]
    have h := Finset.card_filter_le (s := Finset.range i) (p := pred)
    rw [Finset.card_range] at h
    exact (Nat.cast_le.mpr h).trans (by omega)
  have hWord (i : ℕ) (hi : i < size) :
      |code query i| ≤ lim.word ∧ |code base i| ≤ lim.word ∧ |code owner i| ≤ lim.word := by
    simpa [code,hi] using And.intro
      ((selectorHighOwnerLetterCode_bound (query ⟨i,hi⟩)).trans hFour)
      (And.intro ((selectorHighOwnerLetterCode_bound (base ⟨i,hi⟩)).trans hFour)
        ((selectorHighOwnerLetterCode_bound (owner ⟨i,hi⟩)).trans hFour))
  have hRun := selectorHighOwnerSiteFold_meets (d := d) (code query) (code base) (code owner)
    (fun i => if pred i then 1 else 0) he (by omega) hQ hB hO hSpace hNative hWord hSum
    (fun i _ => by
      have hh := selectorHighOwnerLabelIndicator_meets (μ := μ) (d := d+1)
        (q := code query i) (b := code base i) (o := code owner i)
        hSite hClassify (by omega) (by omega) (by cases flag <;> simp <;> omega)
      cases flag <;> exact hh)
  have hCard : ((Finset.range size).filter pred).card =
      (alignedOwnerRelabelSites query owner base flag).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_map,
      alignedOwnerRelabelSites,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hi,h⟩
      have hiff := (selectorHighOwnerLabelCode_iff (query ⟨i,hi⟩)
        (base ⟨i,hi⟩) (owner ⟨i,hi⟩) flag).mp
      exact ⟨⟨i,hi⟩,hiff (by simpa [pred,code,hi] using h),rfl⟩
    · rintro ⟨j,h,rfl⟩
      refine ⟨j.isLt,?_⟩
      have hx := (selectorHighOwnerLabelCode_iff (query j) (base j) (owner j) flag).mpr h
      simpa [pred,code,j.isLt] using hx
  simpa only [Finset.sum_boole,hCard] using hRun

/-- A candidate from the sampled label catalog is checked on its decoded
letters against the exact local owner profile. -/
theorem selectorHighOwnerLabelQuota_candidate_meets {lim : Limits} {P : Program}
    {d entry pPriv pOrd pPrivSite pOrdSite pClassify size q b o label sentinel : ℕ}
    {μ : ℕ → ℤ} (profile : AlignedLocalOwnerProfile (Fin size))
    (query base : Fin size → Option (Bool × Bool))
    (mask : Fin (2^Fintype.card (Fin size)))
    (hSample : label ∈ profile.sampleLabels mask)
    (he : P[entry]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+2 < lim.depth)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space) (hO : o+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCode : (label : ℤ) ≤ lim.word) (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin size,
      let owner := alignedIndexedOwnerWord ((alignedMaskCode (I := Fin size)).symm mask) label
      μ (q+i.val) = selectorHighAnchorLetterCode (query i) ∧
      μ (b+i.val) = selectorHighAnchorLetterCode (base i) ∧
      μ (o+i.val) = selectorHighAnchorLetterCode (owner i)) :
    Meets lim P entry d [size,q,b,o,profile.privateChanges,profile.ordinaryChanges,label,sentinel] μ
      (2*selectorHighOwnerSiteFoldTime size 60+45) (fun ret out =>
        ret = (if label ∈ profile.eligibleLabels query base mask then (label : ℤ) else sentinel) ∧
        out = μ) := by
  let m := (alignedMaskCode (I := Fin size)).symm mask
  let owner := alignedIndexedOwnerWord m label
  have hMask : alignedBasePrivateSites owner = m := by
    unfold AlignedLocalOwnerProfile.sampleLabels at hSample
    exact (alignedSampledLabelIndices_sound _ _ _ hSample).2
  have hp := selectorHighOwnerLabelFold_meets (d := d+1) true query base owner
    hPriv hPrivSite hClassify (by omega) hQ hB hO hSpace hFour hData
  have ho := selectorHighOwnerLabelFold_meets (d := d+1) false query base owner
    hOrd hOrdSite hClassify (by omega) hQ hB hO hSpace hFour hData
  have hCheck :
      label ∈ profile.eligibleLabels query base mask ↔
        (alignedOwnerRelabelSites query owner base true).card = profile.privateChanges ∧
        (alignedOwnerRelabelSites query owner base false).card = profile.ordinaryChanges := by
    change label ∈ (profile.sampleLabels mask).filter _ ↔ _
    rw [Finset.mem_filter]
    change (label ∈ profile.sampleLabels mask ∧ alignedBasePrivateSites owner = m ∧ _) ↔ _
    simp [hSample,hMask,owner,m]
  refine (selectorHighOwnerLabelQuota_meets (d := d) _ _ he (by omega)
    hCode hSentinel hp ho).mono le_rfl ?_
  intro _ _ h
  simpa only [hCheck] using h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSamplerRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Connect schedule-position bits to membership in the selected list. -/
theorem selectorHighSamplerSelected_mem {C : Type*} (schedule : List C) (choices : List Bool)
    (hlen : choices.length = schedule.length) (c : C) :
    c ∈ samplerScheduleSelected schedule choices ↔
      ∃ i : Fin schedule.length, schedule[i.val] = c ∧
        choices[i.val]'(hlen.symm ▸ i.isLt) = true := by
  induction schedule generalizing choices with
  | nil =>
    have hz : choices = [] := List.length_eq_zero_iff.mp hlen
    subst choices
    simp [samplerScheduleSelected]
  | cons j js ih =>
    cases choices with
    | nil => simp at hlen
    | cons bit rest =>
      have hRest : rest.length = js.length := by simpa using hlen
      cases bit <;> simp only [samplerScheduleSelected,Bool.false_eq_true,
        ite_false,ite_true,List.mem_cons]
      · constructor
        · intro h
          obtain ⟨i,hi,hbit⟩ := (ih rest hRest).mp h
          exact ⟨i.succ,hi,hbit⟩
        · rintro ⟨i,hi,hbit⟩
          refine Fin.cases ?_ (fun k => ?_) i hi hbit
          · intro _ h
            contradiction
          · intro h₁ h₂
            exact (ih rest hRest).mpr ⟨k,h₁,h₂⟩
      · constructor
        · rintro (rfl | h)
          · exact ⟨0,rfl,rfl⟩
          · obtain ⟨i,hi,hbit⟩ := (ih rest hRest).mp h
            exact ⟨i.succ,hi,hbit⟩
        · rintro ⟨i,hi,hbit⟩
          refine Fin.cases ?_ (fun k => ?_) i hi hbit
          · intro h _
            exact Or.inl h.symm
          · intro h₁ h₂
            exact Or.inr ((ih rest hRest).mpr ⟨k,h₁,h₂⟩)

/-- A complete nodup schedule fixes a unique native rank for every
candidate. Reordering its decision bits therefore authenticates precisely
the sampled membership row required by the rank compactor. -/
theorem selectorHighSamplerMembership_auth {width : ℕ}
    (schedule : List (Fin width)) (choices : List Bool)
    (hlen : choices.length = schedule.length) (hUnique : schedule.Nodup)
    (flags : ℕ → ℤ)
    (hChoice : ∀ i : Fin schedule.length,
      flags schedule[i.val].val = (choices[i.val]'(hlen.symm ▸ i.isLt)).toNat)
    (hComplete : ∀ c : Fin width, c ∈ schedule) :
    ∀ c : Fin width, flags c.val ≠ 0 ↔ c ∈ (samplerScheduleSelected schedule choices).toFinset := by
  intro c
  rw [List.mem_toFinset,selectorHighSamplerSelected_mem schedule choices hlen]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hComplete c)
  change schedule[i.val] = c at hi
  rw [← hi,hChoice i,hi]
  constructor
  · intro h
    refine ⟨i,hi,?_⟩
    cases choice : choices[i.val]'(hlen.symm ▸ i.isLt) <;> simp_all
  · rintro ⟨j,hj,hbit⟩
    have heq := hUnique.injective_get (show schedule.get i = schedule.get j from hi.trans hj.symm)
    subst j
    simp [hbit]

/-- Route sampler bits from schedule positions to native candidate ranks.
Completeness will cover every destination without a zero-fill pass. -/
def selectorHighSamplerFlagRouteBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' M (v 1 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)

theorem selectorHighSamplerFlagRoute_meets {lim : Limits} {P : Program}
    {d entry count width ranks decisions dst : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (bit : ℕ → Bool)
    (he : P[entry]? = some selectorHighSamplerFlagRouteBody)
    (hRanks : ranks+count ≤ lim.space) (hDecisions : decisions+count ≤ lim.space)
    (hDst : dst+width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hR : Apart dst width ranks count) (hB : Apart dst width decisions count)
    (hData : ∀ i < count, rank i < width ∧ μ (ranks+i) = (rank i : ℤ) ∧
      μ (decisions+i) = (bit i).toNat)
    (hUnique : Set.InjOn rank (Set.Iio count)) :
    Meets lim P entry d [count,ranks,decisions,dst] μ (40*count+20)
      (fun _ out => (∀ i < count, out (dst+rank i) = (bit i).toNat) ∧
        SameOutside μ out dst width) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (dst+rank j) = (bit j).toNat) ∧ SameOutside μ mem dst width
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighSamplerFlagRouteBody
  refine Ends.next (40*count+10)
    (Ends.forScratch [] inv count 30 ⟨by simp,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    obtain ⟨hr,hiRank,hiBit⟩ := hData i hi
    have hRank := (h.2 (ranks+i) (by unfold Apart Outside at *; omega)).trans hiRank
    have hBit := (h.2 (decisions+i) (by unfold Apart Outside at *; omega)).trans hiBit
    have ha : ((ranks : ℤ)+i).toNat = ranks+i := by omega
    have hb : ((decisions : ℤ)+i).toNat = decisions+i := by omega
    have hFit : ((bit i).toNat : ℤ) ≤ lim.word := by
      have hh : (bit i).toNat ≤ 1 := by cases bit i <;> decide
      omega
    refine Ends.storeTo (dst+rank i) ((bit i).toNat : ℤ) ?_
      (by light_side [hRank,hBit,ha,hb,Nat.cast_add]) (by light_time)
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hPrev
      · exact Function.update_self ..
      · have hn : rank j ≠ rank i :=
          fun e => (Nat.ne_of_lt hPrev) (hUnique (show j < count by omega) hi e)
        exact (Function.update_of_ne (by omega) _ _).trans (h.1 j hPrev)
    · intro z hz
      exact (Function.update_of_ne (by unfold Outside at hz; omega) _ _).trans (h.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

theorem selectorHighSamplerBit_toInt {w : ℕ} (hw : 2 ≤ w) (b : Bool) :
    (BitVec.ofNat w b.toNat).toInt = (b.toNat : ℤ) := by
  rw [BitVec.toInt_ofNat']
  have h : 4 ≤ (2 : ℕ)^w := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have hz : (4 : ℤ) ≤ 2^w := by exact_mod_cast h
  apply Int.bmod_eq_of_le_mul_two <;> cases b <;> simp <;> omega

/-- Use the position bits returned by the uniform conditioned sampler,
then authenticate the dense row against its exact selected finite set. -/
theorem selectorHighSamplerFlagRoute_schedule_meets {w width : ℕ}
    {lim : Limits} {P : Program} {d entry ranks decisions dst : ℕ}
    {μ : ℕ → ℤ} (raw : ℤ → BitVec w)
    (schedule : List (Fin width)) (choices : List Bool)
    (hlen : choices.length = schedule.length) (hUnique : schedule.Nodup)
    (hComplete : ∀ c : Fin width, c ∈ schedule) (hw : 2 ≤ w)
    (he : P[entry]? = some selectorHighSamplerFlagRouteBody)
    (hRanks : ranks+schedule.length ≤ lim.space) (hDecisions : decisions+schedule.length ≤ lim.space)
    (hDst : dst+width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hR : Apart dst width ranks schedule.length) (hB : Apart dst width decisions schedule.length)
    (hRank : ∀ i : Fin schedule.length, μ (ranks+i.val) = (schedule[i.val].val : ℤ))
    (hRaw : ∀ i (hi : i < choices.length), raw ((decisions : ℤ)+i) = BitVec.ofNat w choices[i].toNat)
    (hRead : ∀ i < schedule.length, μ (decisions+i) = (raw ((decisions : ℤ)+i)).toInt) :
    Meets lim P entry d [schedule.length,ranks,decisions,dst] μ (40*schedule.length+20)
      (fun _ out =>
        (∀ c : Fin width, out (dst+c.val) =
          if c ∈ (samplerScheduleSelected schedule choices).toFinset then 1 else 0) ∧
        SameOutside μ out dst width) := by
  let rank (i : ℕ) := if hi : i < schedule.length then schedule[i].val else 0
  let bit (i : ℕ) := choices[i]?.getD false
  have hBit (i : ℕ) (hi : i < choices.length) : bit i = choices[i] := by simp [bit,hi]
  have hData (i : ℕ) (hi : i < schedule.length) :
      rank i < width ∧ μ (ranks+i) = (rank i : ℤ) ∧ μ (decisions+i) = (bit i).toNat := by
    have hc : i < choices.length := hlen.symm ▸ hi
    refine ⟨by simpa [rank,hi] using schedule[i].isLt,by simpa [rank,hi] using hRank ⟨i,hi⟩,?_⟩
    rw [hRead i hi,hRaw i hc,selectorHighSamplerBit_toInt hw,hBit i hc]
  have hInj : Set.InjOn rank (Set.Iio schedule.length) := by
    intro i hi j hj hEq
    change i < schedule.length at hi
    change j < schedule.length at hj
    have e : schedule.get ⟨i,hi⟩ = schedule.get ⟨j,hj⟩ :=
      Fin.ext (by simpa [rank,hi,hj] using hEq)
    exact congrArg Fin.val (hUnique.injective_get e)
  refine (selectorHighSamplerFlagRoute_meets (d := d) rank bit he hRanks hDecisions
    hDst hSpace hR hB hData hInj).mono le_rfl ?_
  intro _ out h
  have hChoice (i : Fin schedule.length) :
      out (dst+schedule[i.val].val) = (choices[i.val]'(hlen.symm ▸ i.isLt)).toNat := by
    simpa [rank,i.isLt,hBit i.val (hlen.symm ▸ i.isLt)] using h.1 i.val i.isLt
  have hAuth := selectorHighSamplerMembership_auth schedule choices hlen hUnique
    (fun i => out (dst+i)) hChoice hComplete
  refine ⟨?_,h.2⟩
  intro c
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hComplete c)
  change schedule[i.val] = c at hi
  have hRead' : out (dst+c.val) = (choices[i.val]'(hlen.symm ▸ i.isLt)).toNat :=
    hi ▸ hChoice i
  by_cases hSel : c ∈ (samplerScheduleSelected schedule choices).toFinset
  · have hNZ := (hAuth c).mpr hSel
    rw [if_pos hSel,hRead']
    cases hBit' : choices[i.val]'(hlen.symm ▸ i.isLt) <;> simp_all
  · have hZ : out (dst+c.val) = 0 := by
      by_contra hn
      exact hSel ((hAuth c).mp hn)
    rw [if_neg hSel,hZ]

/-- Feed the rank-indexed membership row into the fixed compact/decode
path without reloading or recomputing the sampled result. -/
def selectorHighSamplerCatalogBody (pRoute pDecode : ℕ) : Stmt :=
  .call pRoute [v 0,v 1,v 2,v 3] 14 ;;
  .call pDecode [v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0

theorem selectorHighSamplerCatalog_meets {lim : Limits} {P : Program}
    {d entry pRoute pDecode count ranks decisions flags width dstRanks dstWeights size places radix
      fr powers bits dst fuel : ℕ} {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (sample : Finset (Fin width))
    (he : P[entry]? = some (selectorHighSamplerCatalogBody pRoute pDecode))
    (hDepth : d < lim.depth)
    (hRoute : Meets lim P pRoute (d+1) [count,ranks,decisions,flags] μ (40*count+20)
      (fun _ out => (∀ c : Fin width, out (flags+c.val) = if c ∈ sample then 1 else 0) ∧
        SameOutside μ out flags width))
    (hDecode : ∀ mid,
      (∀ c : Fin width, mid (flags+c.val) = if c ∈ sample then 1 else 0) →
      SameOutside μ mid flags width →
      Meets lim P pDecode (d+1) [flags,width,dstRanks,dstWeights,size,places,radix,fr,powers,bits,dst]
        mid fuel Post) :
    Meets lim P entry d [count,ranks,decisions,flags,width,dstRanks,dstWeights,size,places,radix,
      fr,powers,bits,dst] μ (40*count+20+fuel+25) Post := by
  apply Meets.of_body he
  unfold selectorHighSamplerCatalogBody
  light_call hRoute with ret mid hPost
  exact Ends.callTo (hDecode mid hPost.1 hPost.2) (fun _ _ h => h) (by light_side)
    hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSamplerEvents` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The nontrivial conditioned branch uses one common denominator exponent.
Scale each event's weight to that exponent before the native sampler. -/
def selectorHighSamplerEventBound {C E : Type*} (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (schedule : List C)
    (eligible margin : ℕ) (event : E) : ℕ :=
  if cover event then 0 else
    alignedUniformSampleBoundInteger eligible margin (schedule.countP fun c => decide (hit event c))

def selectorHighSamplerEventTake {C E : Type*} (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (event : E) (candidate : C) : ℕ :=
  if hit event candidate then (if cover event then 0 else 2) else 1

theorem selectorHighSamplerEventWeight_ratio (cap bound : ℕ) (h : bound ≤ cap) :
    ((2^(cap-bound) : ℕ) : ℚ)/(2 : ℚ)^cap = 1/(2 : ℚ)^bound := by
  push_cast
  have he : cap-bound+bound = cap := Nat.sub_add_cancel h
  rw [← he,pow_add,Nat.add_sub_cancel]
  field_simp

/-- The native branch decisions select exactly the indexed conditioned
sample, when each machine event stores the corresponding hit factors and
the common-denominator scaled initial weight. -/
theorem selectorHighSamplerEvents_selected {C E : Type*} [DecidableEq C]
    (cache : List (SamplerCacheEvent C)) (events : Finset E)
    (index : Fin cache.length ≃ ↥events) (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (schedule : List C)
    (unique : schedule.Nodup) (eligible margin cap : ℕ) (hRate : margin < eligible)
    (hTake : ∀ (e : Fin cache.length) c,
      cache[e.val].take c = selectorHighSamplerEventTake cover hit (index e).val c)
    (hWeight : ∀ e : Fin cache.length, cache[e.val].weight =
      2^(cap-selectorHighSamplerEventBound cover hit schedule eligible margin (index e).val))
    (hBound : ∀ e : Fin cache.length,
      selectorHighSamplerEventBound cover hit schedule eligible margin (index e).val ≤ cap) :
    (samplerScheduleSelected schedule
      (samplerScheduleChoices eligible margin cap cap schedule
        (cache.map SamplerCacheEvent.scheduleWeight))).toFinset =
      alignedUniformSampleIndexedUsing events index cover hit schedule unique eligible margin := by
  let bound (e : Fin cache.length) :=
    selectorHighSamplerEventBound cover hit schedule eligible margin (index e).val
  let take (e : Fin cache.length) (c : C) :=
    selectorHighSamplerEventTake cover hit (index e).val c
  have hEvents (e : Fin cache.length) :
      (cache[e.val].weight : ℚ)/(2 : ℚ)^cap = 1/(2 : ℚ)^bound e := by
    rw [hWeight e]
    exact selectorHighSamplerEventWeight_ratio cap (bound e) (hBound e)
  rw [samplerScheduleChoices_events_selected_eq eligible margin cap cap hRate le_rfl schedule unique cache]
  unfold alignedUniformSampleIndexedUsing
  rw [if_neg (Nat.not_le.mpr hRate)]
  dsimp only
  simp only [alignedVector_get_ofFn]
  have hNative : (Vector.ofFn bound).get = bound := by
    funext i
    exact alignedVector_get_ofFn _ _
  change _ = alignedSampleChoicesInteger eligible margin (Finset.univ.sup (Vector.ofFn bound).get)
    take schedule unique (Vector.ofFn bound).get (fun _ => 1)
  rw [hNative]
  have hLe (i : Fin cache.length) : bound i ≤ Finset.univ.sup bound :=
    Finset.le_sup (Finset.mem_univ i)
  change alignedSampleChoices Finset.univ ((margin : ℚ)/eligible) (fun _ _ => 1)
      (fun (e : Fin cache.length) c => (cache[e.val].take c : ℚ)) schedule
      (fun (e : Fin cache.length) => (cache[e.val].weight : ℚ)/(2 : ℚ)^cap) =
    alignedSampleChoicesInteger eligible margin (Finset.univ.sup bound) take schedule unique
      bound (fun _ => 1)
  rw [alignedSampleChoicesInteger_correct _ _ _ _ hRate _ unique _ _ hLe]
  simp only [hTake,hEvents,Nat.cast_one,take]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventPair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The header producer consumes [event cache address, take factor].
Translate the two authenticated bits without a branch. -/
def selectorHighOwnerEventPairBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (k 1 +' v 3 *' (k 1 -' k 2 *' v 2)) ;;
  .set 0 (k 0)

theorem selectorHighOwnerEventPair_meets {lim : Limits} {P : Program}
    {d entry dst base : ℕ} {μ : ℕ → ℤ} {C E : Type*}
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (event : E) (candidate : C)
    (he : P[entry]? = some selectorHighOwnerEventPairBody)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hBase : (base : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,base,(if cover event then 1 else 0),
      (if hit event candidate then 1 else 0)] μ 30 (fun _ out =>
      out dst = (base : ℤ) ∧ out (dst+1) = (selectorHighSamplerEventTake cover hit event candidate : ℤ) ∧
      SameOutside μ out dst 2) := by
  apply Meets.of_body he
  unfold selectorHighOwnerEventPairBody
  by_cases hc : cover event <;> by_cases hh : hit event candidate
  all_goals
    simp only [hc,hh,ite_true,ite_false,selectorHighSamplerEventTake,Bool.false_eq_true]
    light_store dst (base : ℤ)
    first
    | light_store (dst+1) (0 : ℤ)
    | light_store (dst+1) (1 : ℤ)
    | light_store (dst+1) (2 : ℤ)
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    refine ⟨?_,by simp,?_⟩
    · simp only [Function.update_of_ne (show dst ≠ dst+1 by omega), Function.update_self]
    · intro z hz
      unfold Outside at hz
      simp only [Function.update_of_ne (show z ≠ dst+1 by omega),
        Function.update_of_ne (show z ≠ dst by omega)]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventCandidate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Produce the sampler's complete input row for a single candidate. The
hit evaluator is called once per event and returns only a Boolean word. -/
def selectorHighOwnerEventCandidateBody (pHit pPair : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pHit [v 4,v 6,v 5] 7 ;;
    .call pPair [v 1 +' k 2 *' v 6,M (v 2 +' v 6),M (v 3 +' v 6),v 7] 8) ;;
  .set 0 (k 0)

theorem selectorHighOwnerEventCandidate_meets {lim : Limits} {P : Program}
    {d entry pHit pPair n dst bases covers candidateRank ctx tick : ℕ}
    {μ : ℕ → ℤ} {C E : Type*} (event : ℕ → E) (candidate : C) (base : ℕ → ℕ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (he : P[entry]? = some (selectorHighOwnerEventCandidateBody pHit pPair))
    (hPair : P[pPair]? = some selectorHighOwnerEventPairBody)
    (hDepth : d < lim.depth) (hDst : dst+2*n ≤ lim.space) (hBases : bases+n ≤ lim.space)
    (hCovers : covers+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hB : Apart dst (2*n) bases n) (hC : Apart dst (2*n) covers n)
    (hBase : ∀ i < n, μ (bases+i) = (base i : ℤ) ∧ (base i : ℤ) ≤ lim.word)
    (hCover : ∀ i < n, μ (covers+i) = if cover (event i) then 1 else 0)
    (hHit : ∀ i < n, ∀ mem, SameOutside μ mem dst (2*n) →
      Meets lim P pHit (d+1) [candidateRank,i,ctx] mem tick
        (fun ret out => ret = (if hit (event i) candidate then (1 : ℤ) else 0) ∧ out = mem)) :
    Meets lim P entry d [n,dst,bases,covers,candidateRank,ctx] μ (n*(tick+100)+20)
      (fun _ out => (∀ i < n, out (dst+2*i) = (base i : ℤ) ∧
        out (dst+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) candidate : ℤ)) ∧
        SameOutside μ out dst (2*n)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+2*i) = (base i : ℤ) ∧
      mem (dst+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) candidate : ℤ)) ∧
      SameOutside μ mem dst (2*n)
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerEventCandidateBody
  refine Ends.next (n*(tick+100)+10)
    (Ends.forScratch [7,8] inv n (tick+90) ⟨by simp,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro i loc mem hi h
    have hTest := hHit i hi mem h.2
    light_call hTest with b mid hPost
    obtain ⟨rfl,rfl⟩ := hPost
    have hBaseRead := (h.2 (bases+i) (by unfold Apart Outside at *; omega)).trans (hBase i hi).1
    have hCoverRead := (h.2 (covers+i) (by unfold Apart Outside at *; omega)).trans (hCover i hi)
    have hBaseAddr : ((bases : ℤ)+i).toNat = bases+i := by omega
    have hCoverAddr : ((covers : ℤ)+i).toNat = covers+i := by omega
    have hMul : (2 : ℤ)*i ≤ lim.word := by omega
    have hBaseWord := (hBase i hi).2
    have hCoverWord : |(if cover (event i) then (1 : ℤ) else 0)| ≤ lim.word := by split <;> norm_num <;> omega
    have hHitWord : |(if hit (event i) candidate then (1 : ℤ) else 0)| ≤ lim.word := by
      split <;> norm_num <;> omega
    have hPos : 0 ≤ (2 : ℤ)*i := by positivity
    have hRoom : dst+2*i+2 ≤ lim.space := by omega
    have hWrite := selectorHighOwnerEventPair_meets (d := d+1) (μ := mid) cover hit (event i) candidate
      hPair hRoom hSpace hTwo hBaseWord
    refine Ends.callTo hWrite ?_
      (by light_side [Nat.cast_mul,Nat.cast_add,hBaseRead,hCoverRead,hBaseAddr,hCoverAddr])
      hDepth (by light_time)
    rintro _ out ⟨hA,hF,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact ⟨hA,hF⟩
      · exact ⟨(hFrame _ (by unfold Outside; omega)).trans (h.1 j hj').1,
          (hFrame _ (by unfold Outside; omega)).trans (h.1 j hj').2⟩
    · intro z hz
      exact (hFrame _ (by unfold Outside at *; omega)).trans (h.2 z hz)
  · intro _ _ h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left n (show 1+(tick+90)+7 ≤ tick+100 by omega)
    omega
  · omega

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Candidate-major enumeration using the same contiguous row layout as
the raw sampler header emitter. -/
def selectorHighOwnerEventTableBody (pCandidate : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pCandidate [v 1,v 2 +' v 6 *' (k 2 *' v 1),v 3,v 4,v 6,v 5] 7) ;;
  .set 0 (k 0)

theorem selectorHighOwnerEventTable_meets {lim : Limits} {P : Program}
    {d entry pCandidate count n dst bases covers ctx tick : ℕ} {μ : ℕ → ℤ}
    {C E : Type*} (event : ℕ → E) (candidate : ℕ → C) (base : ℕ → ℕ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (he : P[entry]? = some (selectorHighOwnerEventTableBody pCandidate))
    (hDepth : d < lim.depth) (hDst : dst+count*(2*n) ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : ((2*n : ℕ) : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hCandidate : ∀ j < count, ∀ mem, SameOutside μ mem dst (count*(2*n)) →
      Meets lim P pCandidate (d+1) [n,(dst+j*(2*n) : ℕ),bases,covers,j,ctx] mem tick
        (fun _ out => (∀ i < n, out (dst+j*(2*n)+2*i) = (base i : ℤ) ∧
          out (dst+j*(2*n)+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) (candidate j) : ℤ)) ∧
          SameOutside mem out (dst+j*(2*n)) (2*n))) :
    Meets lim P entry d [count,n,dst,bases,covers,ctx] μ (count*(tick+55)+20)
      (fun _ out => (∀ j < count, ∀ i < n, out (dst+j*(2*n)+2*i) = (base i : ℤ) ∧
        out (dst+j*(2*n)+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) (candidate j) : ℤ)) ∧
        SameOutside μ out dst (count*(2*n))) := by
  let inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < k, ∀ i < n, mem (dst+j*(2*n)+2*i) = (base i : ℤ) ∧
      mem (dst+j*(2*n)+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) (candidate j) : ℤ)) ∧
    SameOutside μ mem dst (count*(2*n))
  apply Meets.of_body he
  unfold selectorHighOwnerEventTableBody
  refine Ends.next (count*(tick+55)+10)
    (Ends.forScratch [7] inv count (tick+40) ⟨by simp,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    have hMul := Nat.mul_le_mul_right (2*n) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hMul
    have hMulW : (j : ℤ)*(2*(n : ℤ)) ≤ lim.word := by
      have hp : ((j*(2*n) : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hp
    have hAddrW : (dst : ℤ)+(j : ℤ)*(2*(n : ℤ)) ≤ lim.word := by
      have hp : ((dst+j*(2*n) : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hp
    have hMulPos : 0 ≤ (j : ℤ)*(2*(n : ℤ)) := by positivity
    have hWidthPos : 0 ≤ (2 : ℤ)*n := by positivity
    have hWidth' : (2 : ℤ)*n ≤ lim.word := by exact_mod_cast hWidth
    refine Ends.callTo (hCandidate j hj mem h.2) ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨hNew,hFrame⟩
    refine ⟨?_,?_⟩
    · intro k hk i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
      · exact hNew i hi
      · have hPrev := Nat.mul_le_mul_right (2*n) (Nat.succ_le_of_lt hk')
        rw [Nat.succ_mul] at hPrev
        exact ⟨(hFrame _ (by unfold Outside; omega)).trans (h.1 k hk' i hi).1,
          (hFrame _ (by unfold Outside; omega)).trans (h.1 k hk' i hi).2⟩
    · intro z hz
      exact (hFrame _ (by unfold Outside at *; omega)).trans (h.2 z hz)
  · intro _ _ h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+40)+7 ≤ tick+55 by omega)
    omega
  · omega


theorem selectorHighOwnerEventTable_native_meets {lim : Limits} {P : Program}
    {d entry pCandidate pHit pPair count n dst bases covers ctx hitTick : ℕ} {μ : ℕ → ℤ}
    {C E : Type*} (event : ℕ → E) (candidate : ℕ → C) (base : ℕ → ℕ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (he : P[entry]? = some (selectorHighOwnerEventTableBody pCandidate))
    (hEntry : P[pCandidate]? = some (selectorHighOwnerEventCandidateBody pHit pPair))
    (hPair : P[pPair]? = some selectorHighOwnerEventPairBody)
    (hDepth : d+1 < lim.depth) (hDst : dst+count*(2*n) ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : ((2*n : ℕ) : ℤ) ≤ lim.word)
    (hBases : bases+n ≤ lim.space) (hCovers : covers+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hB : Apart dst (count*(2*n)) bases n) (hC : Apart dst (count*(2*n)) covers n)
    (hBase : ∀ i < n, μ (bases+i) = (base i : ℤ) ∧ (base i : ℤ) ≤ lim.word)
    (hCover : ∀ i < n, μ (covers+i) = if cover (event i) then 1 else 0)
    (hHit : ∀ j < count, ∀ i < n, ∀ mem, SameOutside μ mem dst (count*(2*n)) →
      Meets lim P pHit (d+2) [j,i,ctx] mem hitTick
        (fun ret out => ret = (if hit (event i) (candidate j) then (1 : ℤ) else 0) ∧ out = mem)) :
    Meets lim P entry d [count,n,dst,bases,covers,ctx] μ (count*(n*(hitTick+100)+20+55)+20)
      (fun _ out => (∀ j < count, ∀ i < n, out (dst+j*(2*n)+2*i) = (base i : ℤ) ∧
        out (dst+j*(2*n)+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) (candidate j) : ℤ)) ∧
        SameOutside μ out dst (count*(2*n))) := by
  refine selectorHighOwnerEventTable_meets event candidate base cover hit he (by omega)
    hDst hCount hWidth hSpace hTwo ?_
  intro j hj mem hKeep
  have hMul := Nat.mul_le_mul_right (2*n) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hMul
  have hRowFit : dst+j*(2*n)+2*n ≤ lim.space := by omega
  refine selectorHighOwnerEventCandidate_meets event (candidate j) base cover hit
    hEntry hPair hDepth hRowFit hBases hCovers hSpace hTwo ?_ ?_ ?_ ?_ ?_
  · unfold Apart at hB ⊢
    omega
  · unfold Apart at hC ⊢
    omega
  · intro i hi
    exact ⟨(hKeep _ (by unfold Apart at hB; unfold Outside; omega)).trans (hBase i hi).1,(hBase i hi).2⟩
  · intro i hi
    exact (hKeep _ (by unfold Apart at hC; unfold Outside; omega)).trans (hCover i hi)
  · intro i hi mid hMid
    exact hHit j hj i hi mid (fun z hz =>
      (hMid z (by unfold Outside at *; omega)).trans (hKeep z hz))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelEventHit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

abbrev SelectorHighOwnerLabelEvent (size : ℕ) :=
  ((Fin size → Option (Bool × Bool)) × (Fin size → Option (Bool × Bool))) ⊕
    ((Fin size → Option (Bool × Bool)) ⊕ (Fin size → Option (Bool × Bool)))

def selectorHighOwnerLabelEventWords {size : ℕ} (event : SelectorHighOwnerLabelEvent size) :
    (Fin size → Option (Bool × Bool)) × (Fin size → Option (Bool × Bool)) :=
  match event with
  | .inl (query,base) => (query,base)
  | .inr (.inl base) => (fun _ => none,base)
  | .inr (.inr query) => (query,query)

def selectorHighOwnerLabelEventQuotas {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (j₀ j₁ : ℕ) : ℕ × ℕ :=
  match event with
  | .inl _ => (j₀,j₁)
  | .inr (.inl _) => (j₀+j₁,0)
  | .inr (.inr _) => (0,j₁)

def selectorHighOwnerLabelEventHit {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (event : SelectorHighOwnerLabelEvent size) (owner : Fin size → Option (Bool × Bool)) : Prop :=
  match event with
  | .inl (query,base) => alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner base true).card = j₀ ∧
      (alignedOwnerRelabelSites query owner base false).card = j₁
  | .inr cap => owner ∈ alignedProfileLabelLimit mask j₀ j₁ cap

instance {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ) :
    DecidableRel (selectorHighOwnerLabelEventHit mask j₀ j₁) := fun e w => by
  rcases e with ⟨q,b⟩ | e <;> unfold selectorHighOwnerLabelEventHit <;> infer_instance

theorem selectorHighOwnerLabelEventHit_iff {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (event : SelectorHighOwnerLabelEvent size) (owner : Fin size → Option (Bool × Bool))
    (hMask : alignedBasePrivateSites owner = mask) :
    let words := selectorHighOwnerLabelEventWords event
    let quotas := selectorHighOwnerLabelEventQuotas event j₀ j₁
    selectorHighOwnerLabelEventHit mask j₀ j₁ event owner ↔
      (alignedOwnerRelabelSites words.1 owner words.2 true).card = quotas.1 ∧
      (alignedOwnerRelabelSites words.1 owner words.2 false).card = quotas.2 := by
  rcases event with ⟨q,b⟩ | (b | q)
  · simp [selectorHighOwnerLabelEventWords,selectorHighOwnerLabelEventQuotas,
      selectorHighOwnerLabelEventHit,hMask]
  · simp [selectorHighOwnerLabelEventWords,selectorHighOwnerLabelEventQuotas,
      selectorHighOwnerLabelEventHit,alignedProfileLabelLimit,hMask,alignedOwnerRelabelSites]
  · have hZero : alignedOwnerRelabelSites q owner q true = ∅ := by
      ext i
      simp only [alignedOwnerRelabelSites,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.notMem_empty,iff_false]
      intro h
      exact h.2.1 (of_decide_eq_true h.2.2.2)
    simp [selectorHighOwnerLabelEventWords,selectorHighOwnerLabelEventQuotas,
      selectorHighOwnerLabelEventHit,alignedProfileLabelLimit,hMask,hZero]

/-- Context holds [site count, candidate words base, event descriptors base].
Each event descriptor holds [query word, base word, private quota, ordinary
quota]. Cap events use the same executable test with specialized rows. -/
def selectorHighOwnerLabelEventHitBody (pQuota : ℕ) : Stmt :=
  .set 3 (M (v 2)) ;;
  .set 4 (M (v 2 +' k 1) +' v 0 *' v 3) ;;
  .set 5 (M (v 2 +' k 2) +' k 4 *' v 1) ;;
  .call pQuota [v 3,M (v 5),M (v 5 +' k 1),v 4,M (v 5 +' k 2),M (v 5 +' k 3),k 1,k 0] 0

set_option maxHeartbeats 450000 in
theorem selectorHighOwnerLabelEventHit_meets {lim : Limits} {P : Program}
    {d entry pQuota pPriv pOrd pPrivSite pOrdSite pClassify size candidateRank eventRank ctx
      ownerBase recordBase q b : ℕ} {μ : ℕ → ℤ}
    (mask : Finset (Fin size)) (event : SelectorHighOwnerLabelEvent size)
    (owner : Fin size → Option (Bool × Bool)) (j₀ j₁ : ℕ)
    (hMask : alignedBasePrivateSites owner = mask)
    (he : P[entry]? = some (selectorHighOwnerLabelEventHitBody pQuota))
    (hQuota : P[pQuota]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+3 < lim.depth) (hCtx : ctx+3 ≤ lim.space)
    (hRecord : recordBase+4*eventRank+4 ≤ lim.space)
    (hOwner : ownerBase+candidateRank*size+size ≤ lim.space)
    (hQ : q+size ≤ lim.space) (hB : b+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCtxData : Seg μ ctx [size,ownerBase,recordBase])
    (hRecData : Seg μ (recordBase+4*eventRank)
      [q,b,(selectorHighOwnerLabelEventQuotas event j₀ j₁).1,
        (selectorHighOwnerLabelEventQuotas event j₀ j₁).2])
    (hQuota0 : ((selectorHighOwnerLabelEventQuotas event j₀ j₁).1 : ℤ) ≤ lim.word)
    (hQuota1 : ((selectorHighOwnerLabelEventQuotas event j₀ j₁).2 : ℤ) ≤ lim.word)
    (hWords : ∀ i : Fin size,
      μ (q+i.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).1 i) ∧
      μ (b+i.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).2 i) ∧
      μ (ownerBase+candidateRank*size+i.val) = selectorHighAnchorLetterCode (owner i)) :
    Meets lim P entry d [candidateRank,eventRank,ctx] μ
      (2*selectorHighOwnerSiteFoldTime size 60+105) (fun ret out =>
        ret = (if selectorHighOwnerLabelEventHit mask j₀ j₁ event owner then 1 else 0) ∧ out = μ) := by
  let words := selectorHighOwnerLabelEventWords event
  let quotas := selectorHighOwnerLabelEventQuotas event j₀ j₁
  let o := ownerBase+candidateRank*size
  let recordAddr := recordBase+4*eventRank
  have hOFit : o+size ≤ lim.space := hOwner
  have hRFit : recordAddr+4 ≤ lim.space := hRecord
  have h0 : μ ctx = (size : ℤ) := hCtxData 0 (by simp)
  have h1 : μ (ctx+1) = (ownerBase : ℤ) := hCtxData 1 (by simp)
  have h2 : μ (ctx+2) = (recordBase : ℤ) := hCtxData 2 (by simp)
  have h3 : μ recordAddr = (q : ℤ) := hRecData 0 (by simp)
  have h4 : μ (recordAddr+1) = (b : ℤ) := hRecData 1 (by simp)
  have h5 : μ (recordAddr+2) = (quotas.1 : ℤ) := hRecData 2 (by simp)
  have h6 : μ (recordAddr+3) = (quotas.2 : ℤ) := hRecData 3 (by simp)
  have ha1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have ha2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have ha3 : ((recordAddr : ℤ)+1).toNat = recordAddr+1 := by omega
  have ha4 : ((recordAddr : ℤ)+2).toNat = recordAddr+2 := by omega
  have ha5 : ((recordAddr : ℤ)+3).toNat = recordAddr+3 := by omega
  have hProd : (candidateRank : ℤ)*size ≤ lim.word := by
    exact_mod_cast (show ((candidateRank*size : ℕ) : ℤ) ≤ lim.word by omega)
  have hProd' : 0 ≤ (candidateRank : ℤ)*size := by positivity
  have hAddrO : (ownerBase : ℤ)+(candidateRank : ℤ)*size ≤ lim.word := by
    exact_mod_cast (show (o : ℤ) ≤ lim.word by omega)
  have hAddrRec : (recordBase : ℤ)+4*(eventRank : ℤ) ≤ lim.word := by
    exact_mod_cast (show (recordAddr : ℤ) ≤ lim.word by omega)
  have hp := selectorHighOwnerLabelFold_meets (d := d+2) true words.1 words.2 owner
    hPriv hPrivSite hClassify (by omega) hQ hB hOFit hSpace hFour hWords
  have ho := selectorHighOwnerLabelFold_meets (d := d+2) false words.1 words.2 owner
    hOrd hOrdSite hClassify (by omega) hQ hB hOFit hSpace hFour hWords
  have hRun := selectorHighOwnerLabelQuota_meets (d := d+1)
    (privateQuota := quotas.1) (ordinaryQuota := quotas.2) (code := 1) (sentinel := 0)
    _ _ hQuota (by omega) (by omega) (by omega) hp ho
  apply Meets.of_body he
  unfold selectorHighOwnerLabelEventHitBody
  light_set (size : ℤ) using h0
  light_set (o : ℤ) using o,h1,ha1,Nat.cast_add,Nat.cast_mul
  light_set (recordAddr : ℤ) using recordAddr,h2,ha2,Nat.cast_add,Nat.cast_mul
  refine Ends.callTo hRun ?_ (by light_side [h3,h4,h5,h6,ha3,ha4,ha5]) (by omega) (by light_time)
  intro ret out h
  simpa [frame_setLocal, selectorHighOwnerLabelEventHit_iff mask j₀ j₁ event owner hMask,words,quotas] using h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelEventTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem labelEventOutside {a w b t i : ℕ} (h : Apart a w b t) (hi : i < t) :
    Outside a w (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 600000 in
/-- The actual candidate-major input table for conditioned label sampling.
All three exact hit predicates run in the same fixed code. -/
theorem selectorHighOwnerLabelEventTable_meets {lim : Limits} {P : Program}
    {d entry pCandidate pHit pPair pQuota pPriv pOrd pPrivSite pOrdSite pClassify
      size count n dst bases covers ctx ownerBase recordBase : ℕ} {μ : ℕ → ℤ}
    (event : ℕ → SelectorHighOwnerLabelEvent size) (owner : ℕ → Fin size → Option (Bool × Bool))
    (cacheBase q b : ℕ → ℕ) (cover : SelectorHighOwnerLabelEvent size → Bool)
    (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (he : P[entry]? = some (selectorHighOwnerEventTableBody pCandidate))
    (hEntry : P[pCandidate]? = some (selectorHighOwnerEventCandidateBody pHit pPair))
    (hHit : P[pHit]? = some (selectorHighOwnerLabelEventHitBody pQuota))
    (hPair : P[pPair]? = some selectorHighOwnerEventPairBody)
    (hQuota : P[pQuota]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+5 < lim.depth) (hDst : dst+count*(2*n) ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : ((2*n : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hRecord : recordBase+4*n ≤ lim.space)
    (hOwner : ownerBase+count*size ≤ lim.space)
    (hBases : bases+n ≤ lim.space) (hCovers : covers+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hB : Apart dst (count*(2*n)) bases n) (hC : Apart dst (count*(2*n)) covers n)
    (hCtxSep : Apart dst (count*(2*n)) ctx 3)
    (hRecordSep : Apart dst (count*(2*n)) recordBase (4*n))
    (hOwnerSep : Apart dst (count*(2*n)) ownerBase (count*size))
    (hQFit : ∀ i < n, q i+size ≤ lim.space)
    (hBFit : ∀ i < n, b i+size ≤ lim.space)
    (hQSep : ∀ i < n, Apart dst (count*(2*n)) (q i) size)
    (hBSep : ∀ i < n, Apart dst (count*(2*n)) (b i) size)
    (hBase : ∀ i < n, μ (bases+i) = (cacheBase i : ℤ) ∧ (cacheBase i : ℤ) ≤ lim.word)
    (hCover : ∀ i < n, μ (covers+i) = if cover (event i) then 1 else 0)
    (hCtxData : Seg μ ctx [size,ownerBase,recordBase])
    (hRecData : ∀ i < n, Seg μ (recordBase+4*i)
      [q i,b i,(selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1,
        (selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2])
    (hQuota0 : ∀ i < n, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1 : ℤ) ≤ lim.word)
    (hQuota1 : ∀ i < n, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2 : ℤ) ≤ lim.word)
    (hQB : ∀ i < n, ∀ k : Fin size,
      μ (q i+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).1 k) ∧
      μ (b i+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).2 k))
    (hWords : ∀ j < count, ∀ k : Fin size,
      μ (ownerBase+j*size+k.val) = selectorHighAnchorLetterCode (owner j k))
    (hMask : ∀ j < count, alignedBasePrivateSites (owner j) = mask) :
    let hit := selectorHighOwnerLabelEventHit mask j₀ j₁
    Meets lim P entry d [count,n,dst,bases,covers,ctx] μ
      (count*(n*(2*selectorHighOwnerSiteFoldTime size 60+205)+75)+20)
      (fun _ out => (∀ j < count, ∀ i < n, out (dst+j*(2*n)+2*i) = (cacheBase i : ℤ) ∧
        out (dst+j*(2*n)+2*i+1) = (selectorHighSamplerEventTake cover hit (event i) (owner j) : ℤ)) ∧
        SameOutside μ out dst (count*(2*n))) := by
  intro hit
  have hOuterDepth : d+1 < lim.depth := by omega
  have hRun := selectorHighOwnerEventTable_native_meets (ctx := ctx)
    (hitTick := 2*selectorHighOwnerSiteFoldTime size 60+105) event owner cacheBase cover hit he hEntry
    hPair hOuterDepth hDst hCount hWidth hBases hCovers hSpace (by omega) hB hC hBase hCover
  refine (hRun ?_).mono ?_ (fun _ _ h => h)
  · intro j hj i hi mem hKeep
    have hMul := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hMul
    have hRBound := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hRBound
    have hCtxMid := hCtxData.congr fun k hk => hKeep _ (labelEventOutside hCtxSep (show k < 3 from hk))
    have hRecMid : Seg mem (recordBase+4*i)
        [q i,b i,(selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1,
          (selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2] :=
      (hRecData i hi).congr fun k hk => by
      have hk' : k < 4 := hk
      rw [Nat.add_assoc]
      exact hKeep _ (labelEventOutside hRecordSep (show 4*i+k < 4*n by omega))
    refine selectorHighOwnerLabelEventHit_meets mask (event i) (owner j) j₀ j₁ (hMask j hj)
      hHit hQuota hPriv hOrd hPrivSite hOrdSite hClassify (by omega) hCtx (by omega)
      (by omega) (hQFit i hi) (hBFit i hi) hSpace hFour hCtxMid hRecMid
      (hQuota0 i hi) (hQuota1 i hi) ?_
    intro k
    have hk := k.isLt
    exact ⟨(hKeep _ (labelEventOutside (hQSep i hi) hk)).trans (hQB i hi k).1,
      (hKeep _ (labelEventOutside (hBSep i hi) hk)).trans (hQB i hi k).2,
      (hKeep _ (by rw [Nat.add_assoc]; exact labelEventOutside hOwnerSep (show j*size+k.val < count*size by omega))).trans
        (hWords j hj k)⟩
  · ring_nf
    omega

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelEventDescriptor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Event descriptors begin with the two word pointers. Cover events have
tag zero; base and query caps have tags one and two respectively. -/
def selectorHighOwnerLabelEventDescriptorBody : Stmt :=
  .ite (v 0 =' k 0)
    (.set 12 (v 1) ;; .set 13 (v 2) ;; .set 14 (v 4) ;; .set 15 (v 5) ;; .set 16 (k 1))
    (.ite (v 0 =' k 1)
      (.set 12 (v 3) ;; .set 13 (v 2) ;; .set 14 (v 4 +' v 5) ;; .set 15 (k 0) ;; .set 16 (k 0))
      (.set 12 (v 1) ;; .set 13 (v 1) ;; .set 14 (k 0) ;; .set 15 (v 5) ;; .set 16 (k 0))) ;;
  .store (v 6) (v 12) ;;
  .store (v 6 +' k 1) (v 13) ;;
  .store (v 6 +' k 2) (v 14) ;;
  .store (v 6 +' k 3) (v 15) ;;
  .store (v 7) (v 8) ;;
  .store (v 9) (v 16) ;;
  .set 0 (k 0)

def selectorHighOwnerEventTag {size : ℕ} (event : SelectorHighOwnerLabelEvent size) : ℕ :=
  match event with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def selectorHighOwnerEventDescriptorWords {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (q b zero j₀ j₁ : ℕ) : List ℤ :=
  let quotas := selectorHighOwnerLabelEventQuotas event j₀ j₁
  match event with
  | .inl _ => [q,b,quotas.1,quotas.2]
  | .inr (.inl _) => [zero,b,quotas.1,quotas.2]
  | .inr (.inr _) => [q,q,quotas.1,quotas.2]

def selectorHighOwnerEventCover {size : ℕ} (event : SelectorHighOwnerLabelEvent size) : Bool :=
  event.isLeft

private theorem eventDescriptorUpdate {μ : ℕ → ℤ}
    {dst baseDst coverDst cache : ℕ} {q b r s flag : ℤ}
    (hDB : Apart dst 4 baseDst 1) (hDC : Apart dst 4 coverDst 1)
    (hBC : baseDst ≠ coverDst) :
    let out := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update μ dst q) (dst+1) b) (dst+2) r) (dst+3) s) baseDst (cache : ℤ)) coverDst flag
    Seg out dst [q,b,r,s] ∧ out baseDst = (cache : ℤ) ∧ out coverDst = flag ∧
      ∀ z, Outside dst 4 z → z ≠ baseDst → z ≠ coverDst → out z = μ z := by
  intro out
  have hAwayB (i : ℕ) (hi : i < 4) : dst+i ≠ baseDst := by unfold Apart at hDB; omega
  have hAwayC (i : ℕ) (hi : i < 4) : dst+i ≠ coverDst := by unfold Apart at hDC; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < 4 := hi
    simp only [out,Function.update_of_ne (hAwayC i hi'),Function.update_of_ne (hAwayB i hi')]
    interval_cases i <;> simp [Function.update]
  · simp [out,Function.update_of_ne hBC]
  · simp [out]
  · intro z hz hb hc
    unfold Outside at hz
    simp [out,Function.update_of_ne hb,Function.update_of_ne hc,
      Function.update_of_ne (show z ≠ dst by omega), Function.update_of_ne (show z ≠ dst+1 by omega),
      Function.update_of_ne (show z ≠ dst+2 by omega), Function.update_of_ne (show z ≠ dst+3 by omega)]

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerLabelEventDescriptor_meets {lim : Limits} {P : Program}
    {d entry size q b zero j₀ j₁ dst baseDst cache coverDst : ℕ} {μ : ℕ → ℤ}
    (event : SelectorHighOwnerLabelEvent size)
    (he : P[entry]? = some selectorHighOwnerLabelEventDescriptorBody)
    (hDst : dst+4 ≤ lim.space) (hBase : baseDst+1 ≤ lim.space) (hCover : coverDst+1 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hQ : (q : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hZ : (zero : ℤ) ≤ lim.word)
    (hJ : (j₀ : ℤ)+j₁ ≤ lim.word) (hCache : (cache : ℤ) ≤ lim.word)
    (hDB : Apart dst 4 baseDst 1) (hDC : Apart dst 4 coverDst 1)
    (hBC : baseDst ≠ coverDst) :
    Meets lim P entry d [selectorHighOwnerEventTag event,q,b,zero,j₀,j₁,dst,baseDst,cache,coverDst] μ 100
      (fun _ out => Seg out dst (selectorHighOwnerEventDescriptorWords event q b zero j₀ j₁) ∧
        out baseDst = (cache : ℤ) ∧ out coverDst = (if selectorHighOwnerEventCover event then 1 else 0) ∧
        ∀ z, Outside dst 4 z → z ≠ baseDst → z ≠ coverDst → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorHighOwnerLabelEventDescriptorBody
  rcases event with ⟨query,base⟩ | (base | query)
  all_goals
    simp only [selectorHighOwnerEventTag,selectorHighOwnerEventDescriptorWords,
      selectorHighOwnerLabelEventQuotas,selectorHighOwnerEventCover,Sum.isLeft,ite_true,ite_false]
  · refine Ends.pieceThen (R := fun σ => σ = ⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal [0,↑q,↑b,↑zero,↑j₀,↑j₁,↑dst,↑baseDst,↑cache,↑coverDst] 12 ↑q) 13 ↑b) 14 ↑j₀) 15 ↑j₁) 16 1),μ⟩)
      (T₁ := 30) (Ends.iteLast ?_ ?_ (by light_side) (by light_time)) ?_ (by light_time)
    · intro _
      light_set (q : ℤ)
      light_set (b : ℤ)
      light_set (j₀ : ℤ)
      light_set (j₁ : ℤ)
      exact Ends.setTo 1 rfl (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,frame] at h
    · intro σ h
      subst σ
      light_store dst (q : ℤ)
      light_store (dst+1) (b : ℤ)
      light_store (dst+2) (j₀ : ℤ)
      light_store (dst+3) (j₁ : ℤ)
      light_store baseDst (cache : ℤ)
      light_store coverDst (1 : ℤ)
      exact Ends.setTo 0 (eventDescriptorUpdate hDB hDC hBC) (by light_side) (by light_time)
  · refine Ends.pieceThen (R := fun σ => σ = ⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal [1,↑q,↑b,↑zero,↑j₀,↑j₁,↑dst,↑baseDst,↑cache,↑coverDst] 12 ↑zero) 13 ↑b) 14 ↑(j₀+j₁ : ℕ)) 15 0) 16 0),μ⟩)
      (T₁ := 30) (Ends.iteLast ?_ ?_ (by light_side) (by light_time)) ?_ (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,frame] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro _
        light_set (zero : ℤ)
        light_set (b : ℤ)
        light_set ((j₀+j₁ : ℕ) : ℤ) using Nat.cast_add
        light_set (0 : ℤ)
        exact Ends.setTo 0 rfl (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,frame] at h
    · intro σ h
      subst σ
      light_store dst (zero : ℤ)
      light_store (dst+1) (b : ℤ)
      light_store (dst+2) ((j₀+j₁ : ℕ) : ℤ)
      light_store (dst+3) (0 : ℤ)
      light_store baseDst (cache : ℤ)
      light_store coverDst (0 : ℤ)
      exact Ends.setTo 0 (eventDescriptorUpdate hDB hDC hBC) (by light_side) (by light_time)
  · refine Ends.pieceThen (R := fun σ => σ = ⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal [2,↑q,↑b,↑zero,↑j₀,↑j₁,↑dst,↑baseDst,↑cache,↑coverDst] 12 ↑q) 13 ↑q) 14 0) 15 ↑j₁) 16 0),μ⟩)
      (T₁ := 30) (Ends.iteLast ?_ ?_ (by light_side) (by light_time)) ?_ (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,frame] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,frame] at h
      · intro _
        light_set (q : ℤ)
        light_set (q : ℤ)
        light_set (0 : ℤ)
        light_set (j₁ : ℤ)
        exact Ends.setTo 0 rfl (by light_side) (by light_time)
    · intro σ h
      subst σ
      light_store dst (q : ℤ)
      light_store (dst+1) (q : ℤ)
      light_store (dst+2) (0 : ℤ)
      light_store (dst+3) (j₁ : ℤ)
      light_store baseDst (cache : ℤ)
      light_store coverDst (0 : ℤ)
      exact Ends.setTo 0 (eventDescriptorUpdate hDB hDC hBC) (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelEventDescriptorBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Construct row pointers, cover flags, and consecutive cache bases for
the native event table. Input records are [tag, query address, base address]. -/
def selectorHighOwnerLabelEventDescriptorBatchBody (pRow : ℕ) : Stmt :=
  .for 9 (v 0) (
    .set 10 (v 1 +' k 3 *' v 9) ;;
    .call pRow [M (v 10),M (v 10 +' k 1),M (v 10 +' k 2),v 2,v 3,v 4,
      v 5 +' k 4 *' v 9,v 6 +' v 9,v 8 +' v 9 *' v 11,v 7 +' v 9] 12) ;;
  .set 0 (k 0)

set_option maxHeartbeats 650000 in
theorem selectorHighOwnerLabelEventDescriptorBatch_meets {lim : Limits} {P : Program}
    {d entry pRow size count src zero j₀ j₁ desc bases covers cache width : ℕ} {μ : ℕ → ℤ}
    (event : ℕ → SelectorHighOwnerLabelEvent size) (q b : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerLabelEventDescriptorBatchBody pRow))
    (hRow : P[pRow]? = some selectorHighOwnerLabelEventDescriptorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hSrc : src+3*count ≤ lim.space) (hDesc : desc+4*count ≤ lim.space)
    (hBases : bases+count ≤ lim.space) (hCovers : covers+count ≤ lim.space)
    (hCache : cache+count*width ≤ lim.space)
    (hZero : (zero : ℤ) ≤ lim.word) (hJ : (j₀ : ℤ)+j₁ ≤ lim.word)
    (hDS : Apart desc (4*count) src (3*count)) (hBS : Apart bases count src (3*count))
    (hCS : Apart covers count src (3*count)) (hDB : Apart desc (4*count) bases count)
    (hDC : Apart desc (4*count) covers count) (hBC : Apart bases count covers count)
    (hInput : ∀ i < count, Seg μ (src+3*i) [selectorHighOwnerEventTag (event i),q i,b i])
    (hQ : ∀ i < count, (q i : ℤ) ≤ lim.word) (hB : ∀ i < count, (b i : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,src,zero,j₀,j₁,desc,bases,covers,cache,0,0,width] μ (165*count+20)
      (fun _ out =>
        (∀ i < count, Seg out (desc+4*i) (selectorHighOwnerEventDescriptorWords (event i) (q i) (b i) zero j₀ j₁) ∧
          out (bases+i) = ((cache+i*width : ℕ) : ℤ) ∧
          out (covers+i) = (if selectorHighOwnerEventCover (event i) then 1 else 0)) ∧
        ∀ z, Outside desc (4*count) z → Outside bases count z → Outside covers count z → out z = μ z) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (desc+4*i) (selectorHighOwnerEventDescriptorWords (event i) (q i) (b i) zero j₀ j₁) ∧
      mem (bases+i) = ((cache+i*width : ℕ) : ℤ) ∧
      mem (covers+i) = (if selectorHighOwnerEventCover (event i) then 1 else 0)) ∧
    ∀ z, Outside desc (4*count) z → Outside bases count z → Outside covers count z → mem z = μ z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerLabelEventDescriptorBatchBody
  refine Ends.next (165*count+10)
    (Ends.forScratch [10,12] inv count 150 ⟨by simp,fun _ _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    let a := src+3*i
    let c := cache+i*width
    have hAT : a+3 ≤ lim.space := by dsimp [a]; omega
    have hCC := Nat.mul_le_mul_right width hi.le
    have hCacheWord : (c : ℤ) ≤ lim.word := by dsimp [c]; omega
    have hCacheAddr : (cache : ℤ)+(i : ℤ)*width ≤ lim.word := by exact_mod_cast hCacheWord
    have hCacheProd : (i : ℤ)*width ≤ lim.word := by omega
    have hCachePos : 0 ≤ (i : ℤ)*width := by positivity
    have hA0 : mem a = (selectorHighOwnerEventTag (event i) : ℤ) :=
      (h.2 a (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)).trans (hInput i hi 0 (by simp))
    have hA1 : mem (a+1) = (q i : ℤ) :=
      (h.2 (a+1) (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)).trans (hInput i hi 1 (by simp))
    have hA2 : mem (a+2) = (b i : ℤ) :=
      (h.2 (a+2) (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)
        (by dsimp [a]; unfold Apart Outside at *; omega)).trans (hInput i hi 2 (by simp))
    have hTag : (selectorHighOwnerEventTag (event i) : ℤ) ≤ lim.word := by
      cases event i with
      | inl p => simp [selectorHighOwnerEventTag]; omega
      | inr s => cases s <;> simp [selectorHighOwnerEventTag] <;> omega
    have hAddr1 : ((a : ℤ)+1).toNat = a+1 := by omega
    have hAddr2 : ((a : ℤ)+2).toNat = a+2 := by omega
    have hQ' := hQ i hi
    have hB' := hB i hi
    have hRun := selectorHighOwnerLabelEventDescriptor_meets (d := d+1) (μ := mem) (event i)
      hRow (dst := desc+4*i) (baseDst := bases+i) (coverDst := covers+i)
      (by omega) (by omega) (by omega) hSpace hFour hQ' hB' hZero hJ hCacheWord
      (by unfold Apart at hDB ⊢; omega) (by unfold Apart at hDC ⊢; omega)
      (by unfold Apart at hBC; omega)
    light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
    refine Ends.callTo hRun ?_
      (by light_side [hA0,hA1,hA2,hAddr1,hAddr2,c,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨hDescNew,hBaseNew,hCoverNew,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact ⟨hDescNew,hBaseNew,hCoverNew⟩
      · obtain ⟨hPrev,hPB,hPC⟩ := h.1 j hj'
        refine ⟨hPrev.congr ?_,?_,?_⟩
        · intro k hk
          have hK : k < 4 := by
            rcases hEvent : event j with p | (base | query) <;>
              simpa [selectorHighOwnerEventDescriptorWords,hEvent] using hk
          exact hFrame _ (by unfold Outside; omega) (by unfold Apart at hDB; omega)
            (by unfold Apart at hDC; omega)
        · exact (hFrame _ (by unfold Apart at hDB; unfold Outside; omega) (by omega)
            (by unfold Apart at hBC; omega)).trans hPB
        · exact (hFrame _ (by unfold Apart at hDC; unfold Outside; omega)
            (by unfold Apart at hBC; omega) (by omega)).trans hPC
    · intro z hz hzb hzc
      exact (hFrame _ (by unfold Outside at *; omega) (by unfold Outside at hzb; omega)
        (by unfold Outside at hzc; omega)).trans (h.2 z hz hzb hzc)
  · intro _ _ h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerAllCatalog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- When the target sampling rate saturates, the sampler keeps every candidate. -/
theorem selectorHighOwnerSample_all {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events) (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (schedule : List C) (unique : schedule.Nodup)
    (eligible margin : ℕ) (hAll : eligible ≤ margin) :
    alignedUniformSampleIndexedUsing events index cover hit schedule unique eligible margin =
      schedule.toFinset := by
  simp [alignedUniformSampleIndexedUsing,hAll,List.toFinset_eq unique]

/-- Emit the full rank catalog in increasing order. The saturated branch
does not need decision flags or a compaction scratch column. -/
def selectorHighOwnerAllRanksBody : Stmt :=
  .for 2 (v 0) (.store (v 1 +' v 2) (v 2)) ;;
  .set 0 (v 0)

theorem selectorHighOwnerAllRanks_meets {lim : Limits} {P : Program}
    {d entry width dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighOwnerAllRanksBody)
    (hDst : dst+width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [width,dst] μ (30*width+20) (fun ret out =>
      ret = (width : ℤ) ∧ (∀ i < width, out (dst+i) = (i : ℤ)) ∧
        SameOutside μ out dst width) := by
  let f (i : ℕ) : ℤ := i
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerAllRanksBody
  refine Ends.next (30*width+10)
    (Ends.forScratch [] (fun j mem => mem = wrote μ dst f j) width 20 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi h
    subst mem
    refine Ends.storeTo (dst+i) (f i) ?_ (by light_side [f,Nat.cast_add]) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo (width : ℤ) ⟨rfl,
      fun i hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- The saturated branch supplies the exact rank list to the same decoder
used by the conditioned branch. -/
def selectorHighOwnerAllDecodeBody (pRanks pDecode : ℕ) : Stmt :=
  .call pRanks [v 0,v 1] 9 ;;
  .call pDecode [v 9,v 2,v 1,v 3,v 4,v 5,v 6,v 7,v 8] 0

theorem selectorHighOwnerAllDecode_meets {lim : Limits} {P : Program}
    {d entry pRanks pDecode width ranks size places radix fr powers bits dst fuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighOwnerAllDecodeBody pRanks pDecode))
    (hRanks : P[pRanks]? = some selectorHighOwnerAllRanksBody)
    (hDepth : d < lim.depth)
    (hFit : ranks+width ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDecode : ∀ mid, (∀ j < width, mid (ranks+j) = (j : ℤ)) → SameOutside μ mid ranks width →
      Meets lim P pDecode (d+1) [width,size,ranks,places,radix,fr,powers,bits,dst] mid fuel Post) :
    Meets lim P entry d [width,ranks,size,places,radix,fr,powers,bits,dst] μ
      (30*width+fuel+45) Post := by
  apply Meets.of_body he
  unfold selectorHighOwnerAllDecodeBody
  have hRun := selectorHighOwnerAllRanks_meets (d := d+1) (μ := μ) hRanks hFit hSpace
  light_call hRun with ret mid hPost
  obtain ⟨rfl,hData,hFrame⟩ := hPost
  exact Ends.callTo (hDecode mid hData hFrame) (fun _ _ h => h) (by light_side)
    hDepth (by light_time)

/-- Saturation of the current mask profile yields every finite mask code. -/
theorem selectorHighOwnerAllMasks_eq_univ {I : Type*} [Fintype I] [LinearOrder I]
    (profile : AlignedLocalOwnerProfile I)
    (hSat : profile.basePrivate.choose profile.remove * profile.difference.choose profile.add ≤
      5*Fintype.card I+2) :
    profile.sampleMasks = Finset.univ := by
  unfold AlignedLocalOwnerProfile.sampleMasks alignedProfileMaskSample
  simp [profile.scheduleNodup,alignedUniformSampleIndexedUsing,hSat,
    List.toFinset_eq profile.scheduleNodup,profile.scheduleComplete]

/-- Saturation of a fixed-mask label profile takes all base-four ranks
of its ordinary sites. -/
theorem selectorHighOwnerAllLabels_eq_range {I : Type*} [Fintype I] [LinearOrder I]
    (profile : AlignedLocalOwnerProfile I) (m : Fin (2^Fintype.card I))
    (hSat : 4^profile.remove *
      ((profile.difference-profile.add).choose profile.privateChanges *
        (Fintype.card I-profile.queryPrivate).choose profile.ordinaryChanges) *
        3^(profile.privateChanges+profile.ordinaryChanges) ≤ 5*Fintype.card I+2) :
    profile.sampleLabels m =
      Finset.range (4^(((alignedMaskCode (I := I)).symm m)ᶜ : Finset I).card) := by
  classical
  let mask := (alignedMaskCode (I := I)).symm m
  have hAll : alignedProfileLabelSample profile.incidences profile.bases profile.queries
      mask profile.queryPrivate profile.difference profile.remove profile.add
      profile.privateChanges profile.ordinaryChanges (5*Fintype.card I+2) =
      (alignedOwnerLabelSchedule mask).toFinset := by
    unfold alignedProfileLabelSample
    simp [alignedUniformSampleIndexedUsing,hSat,List.toFinset_eq (alignedOwnerLabelSchedule_nodup mask)]
  unfold AlignedLocalOwnerProfile.sampleLabels
  change alignedSampledLabelIndices mask _ = _
  rw [hAll]
  ext k
  simp only [Finset.mem_range]
  constructor
  · intro hk
    unfold alignedSampledLabelIndices at hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    exact (alignedFixedOwnerRank mask ⟨i.val,(Finset.mem_filter.mp i.property).2⟩).isLt
  · intro hk
    let k' : Fin (4^(maskᶜ : Finset I).card) := ⟨k,hk⟩
    let word := (alignedFixedOwnerRank mask).symm k'
    have hMem : word.val ∈ (alignedOwnerLabelSchedule mask).toFinset := by
      rw [List.mem_toFinset,alignedOwnerLabelSchedule_mem]
      exact word.property
    have hDecode := (alignedSampledLabelIndices_decode mask _ word.val hMem word.property).1
    simpa [word,k'] using hDecode

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerFixedLabelExpand` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Label digits are stored at the sorted ordinary sites of the fixed mask. -/
theorem selectorHighFixedOwnerLabel_ordinary {size : ℕ} (mask : Finset (Fin size))
    (label : ℕ) (hLabel : label < 4^(maskᶜ : Finset (Fin size)).card)
    (i : Fin (maskᶜ : Finset (Fin size)).card) :
    selectorHighAnchorLetterCode
      (alignedIndexedOwnerWord mask label ((maskᶜ : Finset (Fin size)).orderIsoOfFin rfl i).val) =
      ((label/4^i.val%4+1 : ℕ) : ℤ) := by
  let sites := (maskᶜ : Finset (Fin size)).orderIsoOfFin rfl
  let digits := (alignedLabelRank (maskᶜ : Finset (Fin size)).card).symm ⟨label,hLabel⟩
  have hWord : alignedIndexedOwnerWord mask label (sites i).val = some (digits i) := by
    unfold alignedIndexedOwnerWord
    rw [dif_pos hLabel]
    change (if hp : (sites i).val ∈ (maskᶜ : Finset (Fin size)) then
      some (digits (sites.symm ⟨(sites i).val,hp⟩)) else none) = _
    rw [dif_pos (sites i).property,show (⟨(sites i).val,(sites i).property⟩ : (maskᶜ : Finset (Fin size))) =
      sites i from rfl,OrderIso.symm_apply_apply]
  let digit : Bool × Bool ≃ Fin 4 :=
    (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  have hRank : finFunctionFinEquiv (fun j => digit (digits j)) =
      (⟨label,hLabel⟩ : Fin (4^(maskᶜ : Finset (Fin size)).card)) := by
    rw [← selectorAlignedWordRank_eq_native]
    exact Equiv.apply_symm_apply _ _
  have hDigit := congrArg (fun r => (finFunctionFinEquiv.symm r i).val) hRank
  rw [Equiv.symm_apply_apply] at hDigit
  change (digit (digits i)).val = label/4^i.val%4 at hDigit
  rw [hWord,Nat.cast_add,Nat.cast_one]
  change ((digit (digits i)).val : ℤ)+1 = _
  rw [hDigit]

theorem selectorHighFixedOwnerLabel_private {size : ℕ} (mask : Finset (Fin size))
    (label : ℕ) (hLabel : label < 4^(maskᶜ : Finset (Fin size)).card)
    (i : Fin size) (hi : i ∈ mask) :
    selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label i) = 0 := by
  unfold alignedIndexedOwnerWord
  rw [dif_pos hLabel]
  change selectorHighAnchorLetterCode (if hp : i ∈ (maskᶜ : Finset (Fin size)) then
    some _ else none) = 0
  rw [dif_neg (by simpa using hi)]
  rfl

/-- Expand one fixed-mask base-four rank into the full positive-letter/
zero-private row, using the verified anchor word installer with a zero
template and identity support. -/
theorem selectorHighFixedOwnerLabelExpand_meets {lim : Limits} {P : Program}
    {d entry pCopy pLoop pDigit pDiv pMod pQuot size label support sites dst fr powers bits V zero : ℕ}
    {μ : ℕ → ℤ} (mask : Finset (Fin size))
    (he : P[entry]? = some (selectorHighAnchorWordBody pCopy pLoop))
    (hCopy : P[pCopy]? = some copyBody)
    (hLoop : P[pLoop]? = some (selectorHighAnchorWordLoopBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighAnchorDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hmod : Emod.Pre lim 4 V fr)
    (hRank : label ≤ V) (hBits : label/4 < 2^bits)
    (hLabel : label < 4^(maskᶜ : Finset (Fin size)).card)
    (hMax : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hZero : zero+size ≤ lim.space) (hDst : dst+size ≤ fr)
    (hSup : support+(maskᶜ : Finset (Fin size)).card ≤ fr)
    (hSites : sites+(maskᶜ : Finset (Fin size)).card ≤ fr)
    (hSepZero : Apart zero size dst size)
    (hSepSup : Apart dst size support (maskᶜ : Finset (Fin size)).card)
    (hSepSites : Apart dst size sites (maskᶜ : Finset (Fin size)).card)
    (hSepPow : Apart dst size powers bits)
    (hZeroData : ∀ i < size, μ (zero+i) = 0)
    (hSupport : ∀ i < (maskᶜ : Finset (Fin size)).card, μ (support+i) = (i : ℤ))
    (hSitesData : ∀ i : Fin (maskᶜ : Finset (Fin size)).card,
      μ (sites+i.val) = (((maskᶜ : Finset (Fin size)).orderIsoOfFin rfl i).val.val : ℤ)) :
    let count := (maskᶜ : Finset (Fin size)).card
    Meets lim P entry d [count,label,support,sites,dst,fr,powers,bits,size,zero] μ
      (copyTime size+selectorHighAnchorWordLoopTime count (selectorHighAnchorDigitBudget V bits)+30)
      (fun _ out =>
        (∀ i : Fin size, out (dst+i.val) =
          selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label i)) ∧
        ∀ z < fr, Outside dst size z → out z = μ z) := by
  intro count
  let s := (maskᶜ : Finset (Fin size)).orderIsoOfFin rfl
  let site (i : ℕ) := if hi : i < count then (s ⟨i,hi⟩).val.val else 0
  have hSiteFit (i : ℕ) (hi : i < count) : site i < size := by
    simpa [site,hi] using (s ⟨i,hi⟩).val.isLt
  have hSiteData (i : ℕ) (hi : i < count) : μ (sites+i) = (site i : ℤ) := by
    simpa [site,hi,s] using hSitesData ⟨i,hi⟩
  have hUnique : Set.InjOn (site ∘ id) (Set.Iio count) := by
    intro i hi j hj h
    change i < count at hi
    change j < count at hj
    have heq : (s ⟨i,hi⟩).val.val = (s ⟨j,hj⟩).val.val := by
      simpa [site,Function.comp_def,hi,hj] using h
    exact congrArg Fin.val (s.injective (Subtype.ext (Fin.ext heq)))
  have hRun := selectorHighAnchorWord_meets (d := d) (count := count) (n := count) id site
    he hCopy hLoop hDigit hDiv hm hq hDepth hmod hRank hBits hMax hPow hRegion hZero
    hSup hSites hDst hSepZero hSepSup hSepSites hSepPow (fun i hi => hi) hSiteFit hUnique
    hSupport hSiteData
  refine hRun.mono le_rfl ?_
  intro _ out h
  refine ⟨?_,h.2.2⟩
  intro i
  by_cases hi : i ∈ mask
  · have hNot (j : ℕ) (hj : j < count) : site j ≠ i.val := by
      intro hj'
      have heq : (s ⟨j,hj⟩).val = i := Fin.ext (by simpa [site,hj] using hj')
      have hp := (s ⟨j,hj⟩).property
      rw [heq] at hp
      exact (Finset.mem_compl.mp hp) hi
    rw [h.2.1 i.val i.isLt hNot,hZeroData i.val i.isLt,
      selectorHighFixedOwnerLabel_private mask label hLabel i hi]
  · let j := s.symm ⟨i,Finset.mem_compl.mpr hi⟩
    have hJ : (s j).val = i := congrArg Subtype.val (s.apply_symm_apply _)
    have hj : j.val < count := j.isLt
    have hAddr : site j.val = i.val := by simpa [site,hj] using congrArg Fin.val hJ
    have hOut := h.1 j.val j.isLt
    change out (dst+site j.val) = ((label/4^j.val%4+1 : ℕ) : ℤ) at hOut
    rw [hAddr] at hOut
    have hLetter := selectorHighFixedOwnerLabel_ordinary mask label hLabel j
    change selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label (s j).val) = _ at hLetter
    rw [hJ] at hLetter
    exact hOut.trans hLetter.symm

/-- Expand every label using its loop ordinal directly as the rank. -/
def selectorHighFixedOwnerAllRowsBody (pExpand : ℕ) : Stmt :=
  .for 10 (v 0) (
    .call pExpand [v 1,v 10,v 2,v 3,v 4 +' v 10 *' v 8,v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)

def selectorHighFixedOwnerAllRowsTime (count tick : ℕ) : ℕ :=
  count*(tick+40)+20

theorem selectorHighFixedOwnerAllRows_meets {lim : Limits} {P : Program}
    {d entry pExpand count ordinary support sites dst fr powers bits size template tick : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → Fin size → ℤ)
    (he : P[entry]? = some (selectorHighFixedOwnerAllRowsBody pExpand))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hDst : dst+count*size ≤ fr)
    (hExpand : ∀ i < count, ∀ mem,
      (∀ z < fr, Outside dst (count*size) z → mem z = μ z) →
      Meets lim P pExpand (d+1)
        [ordinary,i,support,sites,(dst+i*size : ℕ),fr,powers,bits,size,template] mem tick
        (fun _ out =>
          (∀ j : Fin size, out (dst+i*size+j.val) = word i j) ∧
          ∀ z < fr, Outside (dst+i*size) size z → out z = mem z)) :
    Meets lim P entry d [count,ordinary,support,sites,dst,fr,powers,bits,size,template] μ
      (selectorHighFixedOwnerAllRowsTime count tick) (fun _ out =>
        (∀ i < count, ∀ j : Fin size, out (dst+i*size+j.val) = word i j) ∧
        ∀ z < fr, Outside dst (count*size) z → out z = μ z) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < i, ∀ j : Fin size, mem (dst+k*size+j.val) = word k j) ∧
    ∀ z < fr, Outside dst (count*size) z → mem z = μ z
  apply Meets.of_body he
  unfold selectorHighFixedOwnerAllRowsBody selectorHighFixedOwnerAllRowsTime
  refine Ends.next (count*(tick+40)+10)
    (Ends.forScratch [11] inv count (tick+30) ⟨by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hMul := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hMul
    have hFit : dst+i*size+size ≤ fr := by omega
    have hMulWord : (i : ℤ)*size ≤ lim.word := by
      have hh : ((i*size : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hPos : 0 ≤ (i : ℤ)*size := by positivity
    refine Ends.callTo (hExpand i hi mem h.2) ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨hNew,hFrame⟩
    refine ⟨?_,?_⟩
    · intro k hk j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
      · exact hNew j
      · have hj := j.isLt
        have hNext := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hk')
        rw [Nat.succ_mul] at hNext
        exact (hFrame _ (by omega) (by unfold Outside; omega)).trans (h.1 k hk' j)
    · intro z hz ho
      exact (hFrame _ hz (by unfold Outside at *; omega)).trans (h.2 z hz ho)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+30)+7 ≤ tick+40 by omega)
    omega
  · omega

set_option maxHeartbeats 600000 in
theorem selectorHighFixedOwnerAllRows_native_meets {lim : Limits} {P : Program}
    {d entry pExpand pCopy pLoop pDigit pDiv pMod pQuot size support sites dst fr powers bits V template : ℕ}
    {μ : ℕ → ℤ} (mask : Finset (Fin size))
    (he : P[entry]? = some (selectorHighFixedOwnerAllRowsBody pExpand))
    (hExpand : P[pExpand]? = some (selectorHighAnchorWordBody pCopy pLoop))
    (hCopy : P[pCopy]? = some copyBody)
    (hLoop : P[pLoop]? = some (selectorHighAnchorWordLoopBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighAnchorDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+4 < lim.depth) (hmod : Emod.Pre lim 4 V fr)
    (hRank : ∀ label < 4^(maskᶜ : Finset (Fin size)).card, label ≤ V ∧ label/4 < 2^bits)
    (hCountWord : ((4^(maskᶜ : Finset (Fin size)).card : ℕ) : ℤ) ≤ lim.word)
    (hMax : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hZero : template+size ≤ fr)
    (hDst : dst+4^(maskᶜ : Finset (Fin size)).card*size ≤ fr)
    (hSup : support+(maskᶜ : Finset (Fin size)).card ≤ fr)
    (hSites : sites+(maskᶜ : Finset (Fin size)).card ≤ fr)
    (hSepZero : Apart dst (4^(maskᶜ : Finset (Fin size)).card*size) template size)
    (hSepSup : Apart dst (4^(maskᶜ : Finset (Fin size)).card*size) support (maskᶜ : Finset (Fin size)).card)
    (hSepSites : Apart dst (4^(maskᶜ : Finset (Fin size)).card*size) sites (maskᶜ : Finset (Fin size)).card)
    (hSepPow : Apart dst (4^(maskᶜ : Finset (Fin size)).card*size) powers bits)
    (hZeroData : ∀ i < size, μ (template+i) = 0)
    (hSupport : ∀ i < (maskᶜ : Finset (Fin size)).card, μ (support+i) = (i : ℤ))
    (hSitesData : ∀ i : Fin (maskᶜ : Finset (Fin size)).card,
      μ (sites+i.val) = (((maskᶜ : Finset (Fin size)).orderIsoOfFin rfl i).val.val : ℤ)) :
    let ordinary := (maskᶜ : Finset (Fin size)).card
    let count : ℕ := 4^ordinary
    let tick := copyTime size+selectorHighAnchorWordLoopTime ordinary
      (selectorHighAnchorDigitBudget V bits)+30
    Meets lim P entry d [count,ordinary,support,sites,dst,fr,powers,bits,size,template] μ
      (selectorHighFixedOwnerAllRowsTime count tick) (fun _ out =>
        (∀ label < count, ∀ i : Fin size, out (dst+label*size+i.val) =
          selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label i)) ∧
        ∀ z < fr, Outside dst (count*size) z → out z = μ z) := by
  intro ordinary count tick
  change dst+count*size ≤ fr at hDst
  change Apart dst (count*size) template size at hSepZero
  change Apart dst (count*size) support ordinary at hSepSup
  change Apart dst (count*size) sites ordinary at hSepSites
  change Apart dst (count*size) powers bits at hSepPow
  have hSpace := hmod.space
  have hFree := hmod.free
  refine selectorHighFixedOwnerAllRows_meets (count := count) (ordinary := ordinary) (tick := tick) (fun label i =>
    selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label i))
    he (by omega) hSpace hCountWord (by omega) hDst ?_
  intro label hl mem hFrame
  have hMul := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at hMul
  have hFit : dst+label*size+size ≤ fr := by omega
  obtain ⟨hlV,hlBits⟩ := hRank label hl
  have hPow' : Seg mem powers (powList 2 bits) := by
    apply hPow.congr
    intro i hi
    rw [length_powList] at hi
    exact hFrame _ (by omega) (by unfold Apart Outside at *; omega)
  refine selectorHighFixedOwnerLabelExpand_meets mask hExpand hCopy hLoop hDigit hDiv hm hq
    (by omega) hmod hlV hlBits hl hMax hPow' hRegion (by omega) hFit hSup hSites
    (by unfold Apart at *; omega) (by unfold Apart at *; omega)
    (by unfold Apart at *; omega) (by unfold Apart at *; omega) ?_ ?_ ?_
  · intro i hi
    exact (hFrame _ (by omega) (by unfold Apart Outside at *; omega)).trans (hZeroData i hi)
  · intro i hi
    exact (hFrame _ (by omega) (by unfold Apart Outside at *; omega)).trans (hSupport i hi)
  · intro i
    have hi := i.isLt
    exact (hFrame _ (by omega) (by unfold Apart Outside at *; omega)).trans (hSitesData i)

/-- Emit the label IDs consumed by the scanner, then build every paired
full word row in the same numeric order. -/
def selectorHighFixedOwnerAllCatalogBody (pRanks pRows : ℕ) : Stmt :=
  .call pRanks [v 0,v 10] 11 ;;
  .call pRows [v 11,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 0

theorem selectorHighFixedOwnerAllCatalog_meets {lim : Limits} {P : Program}
    {d entry pRanks pRows size ordinary support sites dst fr powers bits template ranks fuel : ℕ}
    {μ : ℕ → ℤ} (profile : AlignedLocalOwnerProfile (Fin size))
    (m : Fin (2^Fintype.card (Fin size)))
    (hSat : 4^profile.remove *
      ((profile.difference-profile.add).choose profile.privateChanges *
        (Fintype.card (Fin size)-profile.queryPrivate).choose profile.ordinaryChanges) *
        3^(profile.privateChanges+profile.ordinaryChanges) ≤ 5*Fintype.card (Fin size)+2)
    (hOrdinary : ordinary = ((((alignedMaskCode (I := Fin size)).symm m)ᶜ) : Finset (Fin size)).card)
    (he : P[entry]? = some (selectorHighFixedOwnerAllCatalogBody pRanks pRows))
    (hRanks : P[pRanks]? = some selectorHighOwnerAllRanksBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : ranks+4^ordinary ≤ fr) (hFr : fr ≤ lim.space)
    (hApart : Apart ranks (4^ordinary) dst (4^ordinary*size))
    (hRows : ∀ mem, SameOutside μ mem ranks (4^ordinary) →
      Meets lim P pRows (d+1)
        [(4^ordinary : ℕ),ordinary,support,sites,dst,fr,powers,bits,size,template] mem fuel
        (fun _ out =>
          (∀ label < 4^ordinary, ∀ i : Fin size, out (dst+label*size+i.val) =
            selectorHighAnchorLetterCode
              (alignedIndexedOwnerWord ((alignedMaskCode (I := Fin size)).symm m) label i)) ∧
          ∀ z < fr, Outside dst (4^ordinary*size) z → out z = mem z)) :
    Meets lim P entry d [(4^ordinary : ℕ),ordinary,support,sites,dst,fr,powers,bits,size,template,ranks] μ
      (30*4^ordinary+fuel+45) (fun _ out =>
        (∀ label < 4^ordinary, out (ranks+label) = (label : ℤ)) ∧
        (∀ label < 4^ordinary, ∀ i : Fin size, out (dst+label*size+i.val) =
          selectorHighAnchorLetterCode
            (alignedIndexedOwnerWord ((alignedMaskCode (I := Fin size)).symm m) label i)) ∧
        profile.sampleLabels m = Finset.range (4^ordinary) ∧
        ∀ z < fr, Outside ranks (4^ordinary) z → Outside dst (4^ordinary*size) z → out z = μ z) := by
  have hLabels : profile.sampleLabels m = Finset.range (4^ordinary) := by
    rw [hOrdinary]
    exact selectorHighOwnerAllLabels_eq_range profile m hSat
  apply Meets.of_body he
  unfold selectorHighFixedOwnerAllCatalogBody
  have hRun := selectorHighOwnerAllRanks_meets (d := d+1) (μ := μ) (dst := ranks)
    hRanks (hFit.trans hFr) hSpace
  light_call hRun with ret mid hPost
  obtain ⟨rfl,hLabelsAt,hRankFrame⟩ := hPost
  have hr := hRows mid hRankFrame
  light_call hr with ret out hPost
  obtain ⟨hWords,hFrame⟩ := hPost
  refine ⟨?_,hWords,hLabels,fun z hz hR hD => (hFrame z hz hD).trans (hRankFrame z hR)⟩
  intro label hl
  exact (hFrame _ (by omega) (by unfold Apart Outside at *; omega)).trans (hLabelsAt label hl)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerOrdinarySites` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the decoded private-mask membership row into ordinary flags. -/
def selectorHighOwnerOrdinaryFlagsBody : Stmt :=
  .for 3 (v 0) (.store (v 2 +' v 3) (k 1 -' M (v 1 +' v 3))) ;;
  .set 0 (k 0)

theorem selectorHighOwnerOrdinaryFlags_meets {lim : Limits} {P : Program}
    {d entry size privateBits flags : ℕ} {μ : ℕ → ℤ} (mask : Finset (Fin size))
    (he : P[entry]? = some selectorHighOwnerOrdinaryFlagsBody)
    (hPrivate : privateBits+size ≤ lim.space) (hDst : flags+size ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSep : Apart flags size privateBits size)
    (hData : ∀ i : Fin size, μ (privateBits+i.val) = if i ∈ mask then 1 else 0) :
    Meets lim P entry d [size,privateBits,flags] μ (40*size+20) (fun _ out =>
      (∀ i : Fin size, out (flags+i.val) = if i ∈ maskᶜ then 1 else 0) ∧
      SameOutside μ out flags size) := by
  let f (i : ℕ) : ℤ := if hi : i < size then if (⟨i,hi⟩ : Fin size) ∈ maskᶜ then 1 else 0 else 0
  have hSize : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerOrdinaryFlagsBody
  refine Ends.next (40*size+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ flags f i) size 30 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    subst mem
    let j : Fin size := ⟨i,hi⟩
    have hRead : wrote μ flags f i (privateBits+i) = if j ∈ mask then 1 else 0 :=
      (wrote_rest (by unfold Apart at hSep; omega)).trans (hData j)
    have hAddr : ((privateBits : ℤ)+i).toNat = privateBits+i := by omega
    refine Ends.storeTo (flags+i) (f i) ?_ ?_ (by light_time)
    · exact wrote_succ (μ := μ) (dst := flags) (f := f) (j := i)
    · by_cases hj : j ∈ mask
      · have hh : wrote μ flags f i (privateBits+i) = 1 := by simpa [hj] using hRead
        have hf : f i = 0 := by simpa [f,hi,j] using hj
        light_side [Nat.cast_add,hAddr,hh,hf]
      · have hh : wrote μ flags f i (privateBits+i) = 0 := by simpa [hj] using hRead
        have hf : f i = 1 := by simpa [f,hi,j] using hj
        light_side [Nat.cast_add,hAddr,hh,hf]
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨?_,sameOutside_wrote (μ := μ) (dst := flags) (f := f) le_rfl⟩
      (by light_side) (by light_time)
    intro i
    simpa [f,i.isLt] using wrote_done (μ := μ) (dst := flags) (f := f) i.isLt
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- Clear the common word template once, to reuse across every expanded row. -/
def selectorHighOwnerZeroTemplateBody : Stmt :=
  .for 2 (v 0) (.store (v 1 +' v 2) (k 0)) ;;
  .set 0 (k 0)

theorem selectorHighOwnerZeroTemplate_meets {lim : Limits} {P : Program}
    {d entry size dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighOwnerZeroTemplateBody)
    (hFit : dst+size ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [size,dst] μ (30*size+20) (fun _ out =>
      (∀ i < size, out (dst+i) = 0) ∧ SameOutside μ out dst size) := by
  let f (_ : ℕ) : ℤ := 0
  have hSize : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerZeroTemplateBody
  refine Ends.next (30*size+10)
    (Ends.forScratch [] (fun j mem => mem = wrote μ dst f j) size 20 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    subst mem
    refine Ends.storeTo (dst+i) (f i) ?_ (by light_side [f,Nat.cast_add]) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- Prepare all shared inputs for fixed-label expansion. The compacted
count is used directly as the width of the identity support table. -/
def selectorHighOwnerOrdinaryPrepareBody (pFlags pCompact pRanks pZero : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,v 2] 7 ;;
  .call pCompact [v 2,v 0,v 3,v 4,k 1] 7 ;;
  .call pRanks [v 7,v 5] 7 ;;
  .call pZero [v 0,v 6] 0

theorem selectorHighOwnerOrdinaryPrepare_meets {lim : Limits} {P : Program}
    {d entry pFlags pCompact pRanks pZero size privateBits flags sites weights support template : ℕ}
    {μ : ℕ → ℤ} (mask : Finset (Fin size))
    (he : P[entry]? = some (selectorHighOwnerOrdinaryPrepareBody pFlags pCompact pRanks pZero))
    (hFlags : P[pFlags]? = some selectorHighOwnerOrdinaryFlagsBody)
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hRanks : P[pRanks]? = some selectorHighOwnerAllRanksBody)
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hPrivate : privateBits+size ≤ lim.space) (hFlagFit : flags+size ≤ lim.space)
    (hSiteFit : sites+size ≤ lim.space) (hWeightFit : weights+size ≤ lim.space)
    (hSupportFit : support+(maskᶜ : Finset (Fin size)).card ≤ lim.space)
    (hTemplateFit : template+size ≤ lim.space)
    (hPrivateSep : Apart flags size privateBits size)
    (hSiteWeight : Apart sites size weights size)
    (hFlagSite : Apart flags size sites size) (hFlagWeight : Apart flags size weights size)
    (hSupportSite : Apart support (maskᶜ : Finset (Fin size)).card sites size)
    (hTemplateSite : Apart template size sites size)
    (hTemplateSupport : Apart template size support (maskᶜ : Finset (Fin size)).card)
    (hData : ∀ i : Fin size, μ (privateBits+i.val) = if i ∈ mask then 1 else 0) :
    let ordinary := (maskᶜ : Finset (Fin size)).card
    Meets lim P entry d [size,privateBits,flags,sites,weights,support,template] μ
      (160*size+30*ordinary+130) (fun _ out =>
        (∀ i : Fin ordinary,
          out (sites+i.val) = (((maskᶜ : Finset (Fin size)).orderIsoOfFin rfl i).val.val : ℤ)) ∧
        (∀ i < ordinary, out (support+i) = (i : ℤ)) ∧
        (∀ i < size, out (template+i) = 0) ∧
        ∀ z, Outside flags size z → Outside sites size z → Outside weights size z →
          Outside support ordinary z → Outside template size z → out z = μ z) := by
  intro ordinary
  let sample := (maskᶜ : Finset (Fin size))
  let flag (i : ℕ) : ℤ := if hi : i < size then if (⟨i,hi⟩ : Fin size) ∈ sample then 1 else 0 else 0
  have hOrd : ordinary ≤ size := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ sample
  apply Meets.of_body he
  unfold selectorHighOwnerOrdinaryPrepareBody
  have hRun := selectorHighOwnerOrdinaryFlags_meets (d := d+1) mask
    hFlags hPrivate hFlagFit hSpace hOne hPrivateSep hData
  light_call hRun with r mid hPost
  obtain ⟨hFlag,hFlagFrame⟩ := hPost
  have hFlagData (j : ℕ) (hj : j < size) : mid (flags+j) = flag j ∧ |flag j| ≤ lim.word := by
    refine ⟨by simpa [flag,hj,sample] using hFlag ⟨j,hj⟩,?_⟩
    simp only [flag,dif_pos hj]
    split <;> simp [hOne] <;> omega
  have hSelected (i : Fin size) : flag i.val ≠ 0 ↔ i ∈ sample := by
    simp [flag,i.isLt]
  have hCompactRun := selectorHighOwnerSampledRanks_meets (d := d+1) sample flag
    hCompact hSpace hOne hFlagFit hSiteFit hWeightFit hSiteWeight hFlagSite hFlagWeight hFlagData hSelected
  light_call hCompactRun with r mid₂ hPost
  obtain ⟨rfl,hSiteData,hCompactFrame⟩ := hPost
  have hSupport := selectorHighOwnerAllRanks_meets (d := d+1) (μ := mid₂)
    (width := ordinary) hRanks hSupportFit hSpace
  light_call hSupport using sample,ordinary with r mid₃ hPost
  obtain ⟨rfl,hSupportData,hSupportFrame⟩ := hPost
  have hZ := selectorHighOwnerZeroTemplate_meets (d := d+1) (μ := mid₃) hZero hTemplateFit hSpace
  light_call hZ with r out hPost
  obtain ⟨hZeroData,hZeroFrame⟩ := hPost
  refine ⟨?_,?_,hZeroData,?_⟩
  · intro i
    have hi : i.val < ordinary := i.isLt
    have hKeep := hZeroFrame (sites+i.val) (by unfold Apart Outside at *; omega)
    have hKeep' := hSupportFrame (sites+i.val) (by unfold Apart Outside at *; omega)
    exact hKeep.trans (hKeep'.trans (hSiteData i).1)
  · intro i hi
    exact (hZeroFrame _ (by unfold Apart Outside at *; omega)).trans (hSupportData i hi)
  · intro z hF hS hW hI hT
    exact (hZeroFrame z hT).trans ((hSupportFrame z hI).trans
      ((hCompactFrame z hS hW).trans (hFlagFrame z hF)))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventCacheSeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Little-endian cache seed carrying one nonzero limb. -/
def selectorHighOwnerSeedDigits (width limb digit : ℕ) : List ℕ :=
  List.replicate limb 0 ++ digit :: List.replicate (width-limb-1) 0

theorem selectorHighOwnerSeedDigits_length {width limb digit : ℕ} (hLimb : limb < width) :
    (selectorHighOwnerSeedDigits width limb digit).length = width := by
  simp [selectorHighOwnerSeedDigits]
  omega

theorem selectorHighOwnerSeedDigits_get {width limb digit i : ℕ}
    (hi : i < (selectorHighOwnerSeedDigits width limb digit).length) :
    (selectorHighOwnerSeedDigits width limb digit)[i] = if i=limb then digit else 0 := by
  unfold selectorHighOwnerSeedDigits at hi ⊢
  by_cases hBefore : i < limb
  · rw [List.getElem_append_left (as := List.replicate limb (0 : ℕ)) (by simpa using hBefore)]
    simp [show i ≠ limb by omega]
  · rw [List.getElem_append_right (as := List.replicate limb (0 : ℕ)) (by simpa using Nat.le_of_not_gt hBefore)]
    by_cases hAt : i = limb
    · subst i
      simp
    · have ht : 0 < i-limb := by omega
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht) with ⟨j,hj⟩
      simp [hAt,hj]

private theorem radixDigitsValue_zeros (radix count : ℕ) :
    radixDigitsValue radix (List.replicate count 0) = 0 := by
  induction count with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ,radixDigitsValue,ih]

private theorem radixDigitsValue_prependZeros (radix count : ℕ) (xs : List ℕ) :
    radixDigitsValue radix (List.replicate count 0 ++ xs) = radix^count*radixDigitsValue radix xs := by
  induction count with
  | zero => simp
  | succ i ih => simp [List.replicate_succ,radixDigitsValue,ih,pow_succ',Nat.mul_assoc]

theorem selectorHighOwnerSeedDigits_value {width exponent depth : ℕ} (hDepth : 0 < depth) :
    let digits := selectorHighOwnerSeedDigits width (exponent/depth) (2^(exponent%depth))
    radixDigitsValue (2^depth) digits = 2^exponent := by
  dsimp only
  unfold selectorHighOwnerSeedDigits
  rw [radixDigitsValue_prependZeros]
  simp only [radixDigitsValue,radixDigitsValue_zeros,Nat.mul_zero,Nat.add_zero,← pow_mul,← pow_add]
  congr 1
  rw [Nat.add_comm]
  exact Nat.mod_add_div exponent depth

theorem selectorHighOwnerSeedDigits_bound {width exponent depth : ℕ} (hDepth : 0 < depth) :
    ∀ x ∈ selectorHighOwnerSeedDigits width (exponent/depth) (2^(exponent%depth)),
      x < 2^depth := by
  intro x hx
  simp only [selectorHighOwnerSeedDigits,List.mem_append,List.mem_cons,List.mem_replicate] at hx
  rcases hx with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩
  · positivity
  · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hDepth)
  · positivity

private theorem seedOutside_ne {base limb width z : ℕ}
    (h : Outside base width z) (hi : limb < width) : z ≠ base+limb := by
  unfold Outside at h
  omega

/-- Reuse the verified zero fill and then load/write the single nonzero
limb from the already shared table of powers of two. -/
def selectorHighOwnerEventCacheSeedBody (pZero : ℕ) : Stmt :=
  .call pZero [v 0,v 1] 5 ;;
  .store (v 1 +' v 2) (M (v 3 +' v 4)) ;;
  .set 0 (k 0)

theorem selectorHighOwnerEventCacheSeed_meets {lim : Limits} {P : Program}
    {d entry pZero width base powers depth exponent : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerEventCacheSeedBody pZero))
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d < lim.depth) (hRadix : 0 < depth) (hExp : exponent < width*depth)
    (hDst : base+width ≤ lim.space) (hPow : powers+depth ≤ lim.space)
    (hSep : Apart base width powers depth) (hPower : Seg μ powers (powList 2 depth))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : ((2 : ℕ)^depth : ℤ) ≤ lim.word) :
    let limb := exponent/depth
    let rem := exponent%depth
    let digits := selectorHighOwnerSeedDigits width limb (2^rem)
    Meets lim P entry d [width,base,limb,powers,rem] μ (30*width+55) (fun _ out =>
      (∀ i (hi : i < digits.length), out (base+i) = (digits[i] : ℤ)) ∧
      SameOutside μ out base width) := by
  intro limb rem digits
  have hLimb : limb < width := (Nat.div_lt_iff_lt_mul hRadix).mpr hExp
  have hRem : rem < depth := Nat.mod_lt _ hRadix
  have hLen : digits.length = width := selectorHighOwnerSeedDigits_length hLimb
  have hDigit : ((2^rem : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hRem.le)).trans hWord
  apply Meets.of_body he
  unfold selectorHighOwnerEventCacheSeedBody
  have hInit := selectorHighOwnerZeroTemplate_meets (d := d+1) (μ := μ) hZero hDst hSpace
  light_call hInit with ret mid hPost
  obtain ⟨hZ,hFrame⟩ := hPost
  have hRemOff : ((powers : ℤ)+(rem : ℤ)).toNat = powers+rem := by omega
  have hpLen : rem < (powList 2 depth).length := by simpa using hRem
  have hpVal : mid (powers+rem) = ((2^rem : ℕ) : ℤ) :=
    (hFrame _ (by unfold Apart Outside at *; omega)).trans
      ((hPower rem hpLen).trans (by simpa using getElem_powList hpLen))
  have hAtPow : (powers : ℤ)+(rem : ℤ) < lim.space := by omega
  have hAtDst : (base : ℤ)+(limb : ℤ) < lim.space := by omega
  have hDstPos : 0 ≤ (base : ℤ)+(limb : ℤ) := by positivity
  have hPowPos : 0 ≤ (powers : ℤ)+(rem : ℤ) := by positivity
  have hDigPos : 0 ≤ ((2^rem : ℕ) : ℤ) := by positivity
  refine Ends.storeToThen (base+limb) ((2^rem : ℕ) : ℤ) ?_ ?_ (by light_time)
  swap
  · simp [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hRemOff,hpVal,Nat.cast_add,
      Limits.Addr,abs_of_nonneg hDstPos,abs_of_nonneg hPowPos,abs_of_nonneg hDigPos]
    omega
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨?_,?_⟩
  · intro i hi
    have hi' : i < width := by omega
    have hGet := selectorHighOwnerSeedDigits_get (digit := 2^rem) (limb := limb) hi
    change Function.update mid (base+limb) ((2^rem : ℕ) : ℤ) (base+i) = _
    rw [hGet]
    by_cases hAt : i=limb
    · subst i
      simp
    · rw [if_neg hAt,Function.update_of_ne (by omega)]
      exact hZ i hi'
  · intro z hz
    change Function.update mid (base+limb) ((2^rem : ℕ) : ℤ) z = μ z
    rw [Function.update_of_ne (seedOutside_ne hz hLimb)]
    exact hFrame z hz

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventCacheInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Given the scaled weight exponent, use the existing native quotient block
to find its nonzero limb and then initialize the cache slice. -/
def selectorHighOwnerEventCacheInitBody (pDiv pSeed : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pSeed [v 6,v 7,v 9,v 8,M (v 5)] 0

theorem selectorHighOwnerEventCacheInit_meets {lim : Limits} {P : Program}
    {d entry pDiv pSeed pMod pQuot pZero exponent depth fr powDiv divBits tmp width base powers V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerEventCacheInitBody pDiv pSeed))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighOwnerEventCacheSeedBody pZero))
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d+1 < lim.depth) (hMod : Emod.Pre lim depth V fr)
    (hV : exponent ≤ V) (hBits : exponent/depth < 2^divBits)
    (hMax : (depth : ℤ)*(2 : ℤ)^divBits ≤ lim.word)
    (hDivTable : Seg μ powDiv (powList 2 divBits)) (hDivFit : powDiv+divBits ≤ fr)
    (hTmp : tmp < fr) (hTmpPowers : Outside powers depth tmp)
    (hExp : exponent < width*depth)
    (hDst : base+width ≤ fr) (hPow : powers+depth ≤ fr)
    (hSep : Apart base width powers depth) (hPower : Seg μ powers (powList 2 depth))
    (hWord : ((2 : ℕ)^depth : ℤ) ≤ lim.word) :
    let digits := selectorHighOwnerSeedDigits width (exponent/depth) (2^(exponent%depth))
    Meets lim P entry d [exponent,depth,fr,powDiv,divBits,tmp,width,base,powers] μ
      (selectorNatDivmodTime exponent depth divBits+30*width+90) (fun _ out =>
      digits.length = width ∧ radixDigitsValue (2^depth) digits = 2^exponent ∧
      (∀ x ∈ digits, x < 2^depth) ∧
      (∀ i (hi : i < digits.length), out (base+i) = (digits[i] : ℤ)) ∧
      ∀ z < fr, z ≠ tmp → Outside base width z → out z = μ z) := by
  intro digits
  have hFr : fr ≤ lim.space := by have := hMod.free; omega
  have hRadix := hMod.mod_pos
  have hRem : exponent%depth < depth := Nat.mod_lt _ hRadix
  have hRemW : ((exponent%depth : ℕ) : ℤ) ≤ lim.word := by
    have hs := hMod.word
    omega
  apply Meets.of_body he
  unfold selectorHighOwnerEventCacheInitBody
  have hSplit := selectorNatDivmod_meets (d := d+1) hDiv hm hq (by omega) hMod hV hBits
    hMax hDivTable hDivFit hTmp
  light_call hSplit with ret mid hPost
  obtain ⟨rfl,hDigit,hKeep⟩ := hPost
  have hTable : Seg mid powers (powList 2 depth) := by
    apply hPower.congr
    intro i hi
    have hi' : i < depth := by simpa using hi
    exact hKeep _ (by omega) (by unfold Outside at hTmpPowers; omega)
  have hNext := selectorHighOwnerEventCacheSeed_meets (d := d+1) (exponent := exponent)
    hSeed hZero (by omega) hRadix hExp (hDst.trans hFr) (hPow.trans hFr) hSep hTable hMod.space hWord
  refine Ends.callTo hNext ?_ (by light_side [hDigit]) (by omega) (by light_time)
  rintro _ out ⟨hValues,hFrame⟩
  exact ⟨selectorHighOwnerSeedDigits_length ((Nat.div_lt_iff_lt_mul hRadix).mpr hExp),
    selectorHighOwnerSeedDigits_value hRadix,selectorHighOwnerSeedDigits_bound hRadix,
    hValues,fun z hz ht ho => (hFrame z ho).trans (hKeep z hz ht)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventTakeGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Collect the take factors for one event in candidate order. The sampler
uses a candidate-major source table, whereas cache initialization multiplies
all factors associated with the same event. -/
def selectorHighOwnerEventTakeGatherBody : Stmt :=
  .for 5 (v 0) (
    .store (v 4 +' v 5) (M (v 1 +' k 2 *' (v 5 *' v 2 +' v 3) +' k 1))) ;;
  .set 0 (k 0)

theorem selectorHighOwnerEventTakeGather_meets {lim : Limits} {P : Program}
    {d entry count source events event dst : ℕ} {μ : ℕ → ℤ}
    (take : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerEventTakeGatherBody)
    (hSource : source+2*(count*events) ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hEvent : event < events) (hTwo : 2 ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSep : Apart dst count source (2*(count*events)))
    (hData : ∀ i < count, μ (source+2*(i*events+event)+1) = (take i : ℤ) ∧ take i ≤ 2) :
    Meets lim P entry d [count,source,events,event,dst] μ (55*count+20) (fun _ out =>
      (∀ i < count, out (dst+i) = (take i : ℤ)) ∧ SameOutside μ out dst count) := by
  let f (i : ℕ) : ℤ := take i
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerEventTakeGatherBody
  refine Ends.next (55*count+10)
    (Ends.forScratch [] (fun j mem => mem = wrote μ dst f j) count 45 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    subst mem
    let addr := source+2*(i*events+event)+1
    have hMul := Nat.mul_le_mul_right events (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hMul
    have hAddr : addr < lim.space := by dsimp [addr]; omega
    have hRead : wrote μ dst f i addr = (take i : ℤ) :=
      (wrote_rest (by unfold Apart at hSep; dsimp [addr]; omega)).trans (hData i hi).1
    have hTake := (hData i hi).2
    have hCast : ((source : ℤ)+2*((i : ℤ)*events+event)+1) = (addr : ℤ) := by
      dsimp [addr]
    have hCalc : 2*((i : ℤ)*events+event) ≤ lim.word := by
      have hh : ((2*(i*events+event) : ℕ) : ℤ) ≤ lim.word := by dsimp [addr] at hAddr; omega
      exact_mod_cast hh
    have hCalc' : (i : ℤ)*events+event ≤ lim.word := by omega
    have hProd : (i : ℤ)*events ≤ lim.word := by omega
    have hPos : 0 ≤ (i : ℤ)*events := by positivity
    have hPos' : 0 ≤ (i : ℤ)*events+event := by positivity
    refine Ends.storeTo (dst+i) (f i) ?_
      (by light_side [hRead,hCast,f,Nat.cast_add]) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro _ _ h
    subst_vars
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventHitCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Noncover events encode a hit as take=2. The same routine is safe for
cover events, whose weight exponent is independent of this count. -/
def selectorHighOwnerEventHitCountBody : Stmt :=
  .set 3 (k 0) ;;
  .for 2 (v 0) (
    .ite (M (v 1 +' v 2) =' k 2) (.set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

def selectorHighOwnerEventHits (take : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i => take i = 2).card

theorem selectorHighOwnerEventHitCount_meets {lim : Limits} {P : Program}
    {d entry count src : ℕ} {μ : ℕ → ℤ} (take : ℕ → ℕ)
    (he : P[entry]? = some selectorHighOwnerEventHitCountBody)
    (hFit : src+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hData : ∀ i < count, μ (src+i) = (take i : ℤ) ∧ take i ≤ 2) :
    Meets lim P entry d [count,src] μ (45*count+30)
      (fun ret out => ret = (selectorHighOwnerEventHits take count : ℤ) ∧ out = μ) := by
  let h := selectorHighOwnerEventHits take
  let args (j : ℕ) : List ℤ := [count,src,j,h j]
  let inv (j : ℕ) (σ : State) := σ = ⟨frame (args j),μ⟩
  have hCard (j : ℕ) : h j ≤ j := by
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)
  have hStep (j : ℕ) : h (j+1) = h j + if take j = 2 then 1 else 0 := by
    unfold h selectorHighOwnerEventHits
    rw [Finset.range_add_one,Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem]
      simp [Finset.mem_filter]
    · simp
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerEventHitCountBody
  light_set (0 : ℤ)
  refine Ends.pieceThen (T₁ := 45*count+10) (Ends.for (Q := inv count) inv count 30
    ?_ ?_ ?_ ?_ hCount ?_) ?_ (by light_time)
  · rw [update_frame_setLocal]
    rfl
  · intro j _ hj _ hinv
    subst_vars
    have hAddr : ((src : ℤ)+j).toNat = src+j := by omega
    obtain ⟨hRead,hVal⟩ := hData j hj
    have hOld := hCard j
    have hNew := hCard (j+1)
    refine Ends.iteLast ?_ ?_ (by light_side [args,hAddr,hRead]) (by light_time)
    · intro ht
      have ht' : take j = 2 := by
        have hz : (take j : ℤ) = 2 := by
          simpa [args,Cond.Holds,Expr.val,Op.eval,hAddr,hRead] using ht
        exact_mod_cast hz
      have hPlus : (h (j+1) : ℤ) = (h j : ℤ)+1 := by
        rw [hStep,if_pos ht',Nat.cast_add,Nat.cast_one]
      refine Ends.setTo (h (j+1) : ℤ) ⟨by simp [args,setLocal],?_⟩
        (by light_side [args,hPlus]) (by light_time)
      simp [inv,args,setLocal,update_frame_setLocal]
    · intro ht
      have ht' : take j ≠ 2 := by
        have hz : (take j : ℤ) ≠ 2 := by
          simpa [args,Cond.Holds,Expr.val,Op.eval,hAddr,hRead] using ht
        exact_mod_cast hz
      have hSame : h (j+1) = h j := by rw [hStep,if_neg ht',Nat.add_zero]
      apply Ends.skip
      exact ⟨by simp [args],by simp [inv,args,update_frame_setLocal,setLocal,hSame]⟩
  · intro _ _ hi
    exact hi
  · intro j _ hj _ hinv
    subst_vars
    light_side [args]
  · light_time
  · intro σ hσ
    dsimp [inv] at hσ
    subst σ
    have hh := hCard count
    exact Ends.setTo (h count : ℤ) ⟨by simp [args,setLocal,h],rfl⟩
      (by light_side [args]) (by light_time)

theorem selectorHighOwnerEventHits_eq {C E : Type*} (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (event : E) (candidate : ℕ → C) (count : ℕ) (hCap : cover event = false) :
    selectorHighOwnerEventHits (fun i => selectorHighSamplerEventTake cover hit event (candidate i)) count =
      ((Finset.range count).filter fun i => hit event (candidate i)).card := by
  unfold selectorHighOwnerEventHits
  congr 1
  ext i
  by_cases hh : hit event (candidate i) <;>
    simp [selectorHighSamplerEventTake,hCap,hh]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventExponent` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the cap-event hit count into its scaled power-of-two exponent.
An incidence event has bound zero and returns the common cap unchanged. -/
def selectorHighOwnerEventExponentBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 =' k 1) (.set 0 (v 1)) (
    .call pDiv [v 2 *' v 4 +' (v 3 -' k 1),v 3,v 5,v 6,v 7,v 8] 9 ;;
    .set 0 (v 1 -' k 2 *' (v 9 +' v 2)))

theorem selectorHighOwnerEventExponent_meets {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot cap margin eligible hits fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (cover : Bool)
    (he : P[entry]? = some (selectorHighOwnerEventExponentBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hMod : Emod.Pre lim eligible V fr)
    (hV : margin*hits+(eligible-1) ≤ V) (hBits : (margin*hits+(eligible-1))/eligible < 2^bits)
    (hMax : (eligible : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr) (hTmp : tmp < fr)
    (hCap : (cap : ℤ) ≤ lim.word) (hBound : alignedUniformSampleBoundInteger eligible margin hits ≤ cap) :
    let rank := margin*hits+(eligible-1)
    let bound := if cover then 0 else alignedUniformSampleBoundInteger eligible margin hits
    Meets lim P entry d [(if cover then (1 : ℤ) else 0),cap,margin,eligible,hits,fr,powers,bits,tmp] μ
      (selectorNatDivmodTime rank eligible bits+45) (fun ret out =>
      ret = ((cap-bound : ℕ) : ℤ) ∧ ∀ z < fr, z ≠ tmp → out z = μ z) := by
  intro rank bound
  have hPos := hMod.mod_pos
  have hW := hMod.word
  have hWord : (rank : ℤ) ≤ lim.word := by omega
  have hProd : (margin : ℤ)*hits ≤ lim.word := by
    have hM : ((margin*hits : ℕ) : ℤ) ≤ lim.word := by dsimp [rank] at hWord; omega
    exact_mod_cast hM
  have hProdPos : 0 ≤ (margin : ℤ)*hits := by positivity
  have hRankExpr : (rank : ℤ) = (margin : ℤ)*hits+((eligible : ℤ)-1) := by
    dsimp [rank]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hFit : (margin : ℤ)*hits+((eligible : ℤ)-1) ≤ lim.word := hRankExpr ▸ hWord
  have hIdent : alignedUniformSampleBoundInteger eligible margin hits = 2*(rank/eligible+margin) := by
    unfold alignedUniformSampleBoundInteger
    rw [Nat.ceilDiv_eq_add_pred_div]
    congr 3
    dsimp [rank]
    omega
  have hBoundNat : 2*(rank/eligible+margin) ≤ cap := hIdent ▸ hBound
  have hBoundZ : 2*((rank/eligible : ℕ) + margin : ℕ) ≤ cap := hBoundNat
  have hBudget : (2 : ℤ)*((rank/eligible : ℕ)+ (margin : ℤ)) ≤ lim.word := by
    have h := (Nat.cast_le.mpr hBoundZ).trans hCap
    exact_mod_cast h
  have hHalf : ((rank/eligible : ℕ) : ℤ)+(margin : ℤ) ≤ lim.word := by omega
  have hResult : ((cap-2*(rank/eligible+margin) : ℕ) : ℤ) =
      (cap : ℤ)-2*((rank/eligible : ℕ)+(margin : ℤ)) := by
    rw [Nat.cast_sub hBoundNat,Nat.cast_mul,Nat.cast_add]
    rfl
  apply Meets.of_body he
  unfold selectorHighOwnerEventExponentBody
  cases cover
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,frame] at h
    · intro _
      have hNext := selectorNatDivmod_meets (d := d+1) (rank := rank) hDiv hm hq hDepth hMod hV hBits
        hMax hPow hRegion hTmp
      light_call hNext using hRankExpr with ret mid hPost
      obtain ⟨rfl,_,hKeep⟩ := hPost
      have hQuotEq : ((margin : ℤ)*hits+((eligible-1 : ℕ) : ℤ))/(eligible : ℤ) =
          (rank : ℤ)/(eligible : ℤ) := by
        congr 1
      refine Ends.setTo ((cap-2*(rank/eligible+margin) : ℕ) : ℤ) ?_
        (by light_side [hResult,hQuotEq]) (by light_time)
      exact ⟨by simp [bound,hIdent],hKeep⟩
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro _
      exact Ends.setTo (cap : ℤ) ⟨by simp [bound],fun _ _ _ => rfl⟩
        (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,frame] at h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheLightPrep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Shared Light prefix for one conditioned cache entry. Counters, weight
exponent, and mailbox all come from the actual executable stages. -/
def selectorHighOwnerCacheLightPrepBody (pGather pCount pExp pSeed pMail : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3,v 4] 24 ;;
  .call pCount [v 0,v 4] 22 ;;
  .call pExp [v 5,v 6,v 7,v 8,v 22,v 9,v 10,v 11,v 12] 23 ;;
  .call pSeed [v 23,v 13,v 9,v 10,v 11,v 12,v 14,v 15,v 16] 24 ;;
  .call pMail [v 17,v 4,v 18,v 20,v 15,v 8,v 7,v 21,v 19,v 14,v 0] 24 ;;
  .set 0 (v 17)

private theorem cachePrepOutside {a w b t j : ℕ} (h : Apart a w b t) (hj : j < t) :
    Outside a w (b+j) := by
  unfold Apart Outside at *
  omega

private theorem cachePrepLocalRead (l : List ℤ) (i j : ℕ) (z : ℤ) :
    ((setLocal l i z)[j]?).getD 0 = if j=i then z else (l[j]?).getD 0 :=
  frame_setLocal l i z j

set_option maxHeartbeats 850000 in
theorem selectorHighOwnerCacheLightPrep_ends {lim : Limits} {P : Program}
    {d pGather pCount pExp pSeed pMail pDiv pMod pQuot pSeedBlock pZero count input events event
      takesAddr cap margin eligible fr powDiv bits tmp depth width base powers mailbox factors scan
      table V₀ V₁ : ℕ} {μ : ℕ → ℤ}
    (cover : Bool) (take : ℕ → ℕ)
    (hGather : P[pGather]? = some selectorHighOwnerEventTakeGatherBody)
    (hCount : P[pCount]? = some selectorHighOwnerEventHitCountBody)
    (hExp : P[pExp]? = some (selectorHighOwnerEventExponentBody pDiv))
    (hSeed : P[pSeed]? = some (selectorHighOwnerEventCacheInitBody pDiv pSeedBlock))
    (hMail : P[pMail]? = some selectorHighOwnerCacheMailboxWriteBody)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeedBlock : P[pSeedBlock]? = some (selectorHighOwnerEventCacheSeedBody pZero))
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d+2 < lim.depth) (hMod₀ : Emod.Pre lim eligible V₀ fr)
    (hMod₁ : Emod.Pre lim depth V₁ fr)
    (hSource : input+2*(count*events) ≤ lim.space) (hDst : takesAddr+count ≤ fr)
    (hEvent : event < events) (hTwo : 2 ≤ lim.word)
    (hSrcSep : Apart takesAddr count input (2*(count*events)))
    (hData : ∀ i < count, μ (input+2*(i*events+event)+1) = (take i : ℤ) ∧ take i ≤ 2)
    (hDivTable : Seg μ powDiv (powList 2 bits)) (hDivFit : powDiv+bits ≤ fr)
    (hTmp : tmp < fr) (hTmpDiv : Outside powDiv bits tmp)
    (hTmpPowers : Outside powers depth tmp) (hTmpTakes : Outside takesAddr count tmp)
    (hTakesDiv : Apart takesAddr count powDiv bits)
    (hTakesPower : Apart takesAddr count powers depth)
    (hTakesSeed : Apart base width takesAddr count)
    (hBase : base+width ≤ fr) (hPowers : powers+depth ≤ fr)
    (hSeedPow : Apart base width powers depth) (hPower : Seg μ powers (powList 2 depth))
    (hMailFit : mailbox+15 ≤ fr)
    (hMailTakes : Apart mailbox 15 takesAddr count) (hMailSeed : Apart mailbox 15 base width)
    (hWord : ((2 : ℕ)^depth : ℤ) ≤ lim.word)
    (hCap : (cap : ℤ) ≤ lim.word)
    (hBound : alignedUniformSampleBoundInteger eligible margin
      (selectorHighOwnerEventHits take count) ≤ cap)
    (hRank : margin*selectorHighOwnerEventHits take count+(eligible-1) ≤ V₀)
    (hRankBits : (margin*selectorHighOwnerEventHits take count+(eligible-1))/eligible < 2^bits)
    (hMax₀ : (eligible : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax₁ : (depth : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hTable : (table : ℤ)+scan ≤ lim.word)
    (hWords : ∀ z ∈ selectorHighOwnerCacheMailboxWords takesAddr factors table base eligible margin
      depth scan width count, |z| ≤ lim.word)
    (hNext : let exp := cap-(if cover then 0 else alignedUniformSampleBoundInteger eligible margin
      (selectorHighOwnerEventHits take count))
      exp ≤ V₁ ∧ exp/depth < 2^bits ∧ exp < width*depth)
    (extraLocals : List ℤ := []) :
    let hits := selectorHighOwnerEventHits take count
    let exp := cap-(if cover then 0 else alignedUniformSampleBoundInteger eligible margin hits)
    let digits := selectorHighOwnerSeedDigits width (exp/depth) (2^(exp%depth))
    let args : List ℤ := ([count,input,events,event,takesAddr,(if cover then 1 else 0),cap,margin,eligible,
      fr,powDiv,bits,tmp,depth,width,base,powers,mailbox,factors,scan,table,((2 : ℕ)^depth : ℕ)] : List ℤ) ++ extraLocals
    Ends lim P d (selectorHighOwnerCacheLightPrepBody pGather pCount pExp pSeed pMail)
      ⟨frame args,μ⟩
      (100*count+30*width+selectorNatDivmodTime (margin*hits+(eligible-1)) eligible bits+
        selectorNatDivmodTime exp depth bits+450) (fun out =>
      out.loc 0 = (mailbox : ℤ) ∧
      (∀ i : Fin 15, out.mem (mailbox+i.val) =
        (selectorHighOwnerCacheMailboxWords takesAddr factors table base eligible margin depth scan
          width count)[i.val]'(by exact i.isLt)) ∧
      (∀ i < count, out.mem (takesAddr+i) = (take i : ℤ)) ∧
      (∀ i (hi : i < digits.length), out.mem (base+i) = (digits[i] : ℤ)) ∧
      ∀ z < fr, z ≠ tmp → Outside mailbox 15 z → Outside takesAddr count z →
        Outside base width z → out.mem z = μ z) := by
  intro hits exp digits args
  have hSpace := hMod₀.space
  have hFr : fr ≤ lim.space := by have := hMod₀.free; omega
  have hExpWord : (exp : ℤ) ≤ lim.word := by dsimp [exp]; omega
  obtain ⟨hExpV,hExpBits,hExpFit⟩ := hNext
  unfold selectorHighOwnerCacheLightPrepBody
  have hGatherRun := selectorHighOwnerEventTakeGather_meets (d := d+1) take hGather
    hSource (hDst.trans hFr) hEvent hTwo hSpace hSrcSep hData
  light_call hGatherRun using args with r m₁ hGatherPost
  obtain ⟨hTake₁,hGFrame⟩ := hGatherPost
  have hCountRun := selectorHighOwnerEventHitCount_meets (d := d+1) (μ := m₁) take hCount
    (hDst.trans hFr) hSpace hTwo (fun i hi => ⟨hTake₁ i hi,(hData i hi).2⟩)
  light_call hCountRun using args with r m₂ hCountPost
  obtain ⟨rfl,rfl⟩ := hCountPost
  have hPow₂ : Seg m₂ powDiv (powList 2 bits) := by
    apply hDivTable.congr
    intro i hi
    exact hGFrame _ (cachePrepOutside hTakesDiv (by simpa using hi))
  have hExpRun := selectorHighOwnerEventExponent_meets (d := d+1) cover hExp hDiv hm hq
    (by omega) hMod₀ hRank hRankBits hMax₀ hPow₂ hDivFit hTmp hCap hBound
  light_call hExpRun using args,hits,cachePrepLocalRead with r m₃ hExpPost
  obtain ⟨rfl,hEFrame⟩ := hExpPost
  have hPow₃ : Seg m₃ powDiv (powList 2 bits) := by
    apply hPow₂.congr
    intro i hi
    have hi' : i < bits := by simpa using hi
    exact hEFrame _ (by omega) (by unfold Outside at hTmpDiv; omega)
  have hSeedPow₃ : Seg m₃ powers (powList 2 depth) := by
    apply hPower.congr
    intro i hi
    have hi' : i < depth := by simpa using hi
    exact (hEFrame _ (by omega) (by unfold Outside at hTmpPowers; omega)).trans
      (hGFrame _ (cachePrepOutside hTakesPower hi'))
  have hSeedRun := selectorHighOwnerEventCacheInit_meets (d := d+1) hSeed hDiv hm hq
    hSeedBlock hZero (by omega) hMod₁ hExpV hExpBits hMax₁ hPow₃ hDivFit hTmp hTmpPowers
    hExpFit hBase hPowers hSeedPow hSeedPow₃ hWord
  light_call hSeedRun using args,exp,hits,cachePrepLocalRead with r m₄ hSeedPost
  obtain ⟨hLen,hValue,hDigits,hSeedAt,hSFrame⟩ := hSeedPost
  have hMailRun := selectorHighOwnerCacheMailboxWrite_meets (d := d+1) (μ := m₄) hMail
    (hMailFit.trans hFr) hSpace (by omega) hTable hWords
  light_call hMailRun using args,hits,exp with r out hMailPost
  obtain ⟨hMailAt,hMFrame⟩ := hMailPost
  refine Ends.setTo (mailbox : ℤ) ?_ (by light_side [args]) (by light_time [hits,exp])
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [frame,setLocal,args]
  · intro i
    exact hMailAt i.val i.isLt
  · intro i hi
    have hSafe : takesAddr+i ≠ tmp := by unfold Outside at hTmpTakes; omega
    exact (hMFrame _ (cachePrepOutside hMailTakes hi)).trans
      ((hSFrame _ (by omega) hSafe (cachePrepOutside hTakesSeed hi)).trans
        ((hEFrame _ (by omega) hSafe).trans (hTake₁ i hi)))
  · intro i hi
    have hLen' : digits.length = width := hLen
    have hi' : i < width := hLen' ▸ hi
    exact (hMFrame _ (cachePrepOutside hMailSeed hi')).trans (hSeedAt i hi)
  · intro z hz hTmp' hM hT hB
    exact (hMFrame _ hM).trans ((hSFrame _ hz hTmp' hB).trans
      ((hEFrame _ hz hTmp').trans (hGFrame _ hT)))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatLight` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One fixed compiled block for all events, consisting of the countdown
projection followed by the verified cache preparation body. -/
def selectorHighOwnerCacheRepeatLightBody (pGather pCount pExp pSeed pMail : ℕ) : Stmt :=
  selectorHighOwnerCacheRepeatArgsBody ;;
  selectorHighOwnerCacheLightPrepBody pGather pCount pExp pSeed pMail

theorem selectorHighOwnerCacheRepeatLight_ends {lim : Limits} {P : Program}
    {d pGather pCount pExp pSeed pMail tick : ℕ} {initial projected : State} {Q : State → Prop}
    (hProject : Ends lim P d selectorHighOwnerCacheRepeatArgsBody initial 35 (· = projected))
    (hPrepare : Ends lim P d (selectorHighOwnerCacheLightPrepBody pGather pCount pExp pSeed pMail)
      projected tick Q) :
    Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      initial (35+tick) (fun out => Q out ∧ ∀ i ≥ 25, out.loc i = initial.loc i) := by
  have hRun : Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      initial (35+tick) Q := by
    unfold selectorHighOwnerCacheRepeatLightBody
    exact Ends.pieceThen hProject (fun _ h => h.symm ▸ hPrepare.mono (by omega) (fun _ hh => hh)) (by omega)
  apply hRun.keeping.mono le_rfl
  intro out h
  refine ⟨h.1,fun i hi => h.2 i ?_⟩
  simp [selectorHighOwnerCacheRepeatLightBody,selectorHighOwnerCacheRepeatArgsBody,
    selectorHighOwnerCacheLightPrepBody]
  omega

/-- Exact local footprint, including the fixed low arguments that the
next cache round reuses. -/
theorem selectorHighOwnerCacheRepeatLight_preserves {lim : Limits} {P : Program}
    {d pGather pCount pExp pSeed pMail tick : ℕ} {initial : State} {Q : State → Prop}
    (hRun : Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      initial tick Q) :
    Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      initial tick (fun out => Q out ∧ ∀ i, i ∉ ([0,3,5,15,22,23,24] : List ℕ) →
        out.loc i = initial.loc i) := by
  apply hRun.keeping.mono le_rfl
  intro out h
  refine ⟨h.1,fun i hi => h.2 i ?_⟩
  simpa [selectorHighOwnerCacheRepeatLightBody,selectorHighOwnerCacheRepeatArgsBody,
    selectorHighOwnerCacheLightPrepBody,or_assoc,or_left_comm,or_comm] using hi

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Countdown update is a genuine compiler-local update. Cache cells and
every other heap word are preserved by the branch suffix. -/
theorem selectorHighOwnerCacheRepeatState_framed {w : ℕ} {Z : Sizes w}
    {state : State} {q localIdx : ℕ} {remaining : ℤ} {m : ℤ → BitVec w}
    (hFrame : Framed Z state q m) (hIdx : localIdx < Z.F) :
    Framed Z {state with loc := Function.update state.loc localIdx (remaining+1)} q
      (selectorHighOwnerCacheRepeatState q localIdx remaining m) := by
  let next := selectorHighOwnerCacheRepeatState q localIdx remaining m
  let addr := cStack (q+localIdx)
  have hKeep (z : ℤ) (ha : z ≠ addr) (hb : z ≠ cT 0) (hc : z ≠ cADDR) : next z = m z := by
    simp [next,addr,selectorHighOwnerCacheRepeatState,Function.update_of_ne ha,
      Function.update_of_ne hb,Function.update_of_ne hc]
  have hThis : next addr = wd w (remaining+1) := Function.update_self ..
  have hCellAddr : addr < 0 := by have := hFrame.low; unfold addr cStack; omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,hFrame.low,hFrame.high⟩
  · exact (hKeep _ (by unfold addr cStack cONE; omega) (by decide) (by decide)).trans hFrame.rel.one
  · exact (hKeep _ (by unfold addr cStack cZERO; omega) (by decide) (by decide)).trans hFrame.rel.zero
  · exact (hKeep _ (by unfold addr cStack cNEG; omega) (by decide) (by decide)).trans hFrame.rel.neg
  · intro n hn
    exact (hKeep _ (by unfold addr cStack cPool; omega) (by unfold cPool cT; omega)
      (by unfold cPool cADDR; omega)).trans (hFrame.rel.pool n hn)
  · exact (hKeep _ (by unfold addr cStack cFP; omega) (by decide) (by decide)).trans hFrame.rel.fp
  · intro i hi
    dsimp only [State.loc]
    by_cases h : i = localIdx
    · subst i
      rw [Function.update_self]
      exact hThis
    · rw [Function.update_of_ne h]
      exact (hKeep _ (by unfold addr cStack; omega) (by unfold cStack cT; omega)
        (by unfold cStack cADDR; omega)).trans (hFrame.rel.loc i hi)
  · intro i hi
    exact (hKeep _ (by omega) (by unfold cT; omega) (by unfold cADDR; omega)).trans
      (hFrame.rel.mem i hi)

theorem selectorHighOwnerCacheRepeatState_heap {w : ℕ} {q localIdx : ℕ} {remaining : ℤ}
    {m : ℤ → BitVec w} (hq : 1 ≤ q) (i : ℕ) :
    selectorHighOwnerCacheRepeatState q localIdx remaining m i = m i := by
  have h₁ : (i : ℤ) ≠ cStack (q+localIdx) := by unfold cStack; omega
  have h₂ : (i : ℤ) ≠ cT 0 := by unfold cT; omega
  have h₃ : (i : ℤ) ≠ cADDR := by unfold cADDR; omega
  simp [selectorHighOwnerCacheRepeatState,Function.update_of_ne h₁,
    Function.update_of_ne h₂,Function.update_of_ne h₃]


/-- The multiplier writes little-endian words. The sampler's read
predicate traverses the same cache from its most significant end. -/
theorem selectorHighOwnerCacheRead_reverse {w : ℕ} {C : Type*}
    (event : SamplerCacheEvent C) (mem : ℤ → BitVec w) (digits : List ℕ)
    (hRead : ∀ j (hj : j < digits.length), mem (event.base+j) = BitVec.ofInt w digits[j]) :
    event.read mem digits.reverse := by
  intro j hj
  have hJ : j < digits.length := by simpa using hj
  have hOff : digits.length-1-j < digits.length := by omega
  rw [List.getElem_reverse]
  simp only [List.length_reverse]
  have hAddr : event.base+(digits.length-1-j : ℕ) = event.base+(digits.length : ℤ)-1-j := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    omega
  exact hAddr ▸ hRead _ hOff

/-- Collect the initialized sampler entries across the fixed loop. Each
round certifies its own product and a frame over earlier cache entries. -/
theorem selectorHighOwnerCacheRepeatCaches_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (localIdx loopEntry q : ℕ)
    (events : List (SamplerCacheEvent C)) (schedule : List C)
    (eligible margin cap depth width : ℕ) (tick : ℕ → ℕ)
    (Ctrl : ℕ → (ℤ → BitVec w) → Prop)
    (hQ : 1 ≤ q) (hStack : InRange w (cStack (q+localIdx)))
    (hRange : ∀ left < events.length, InRange w (-(left : ℤ)))
    (hRun :
      let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
      ∀ (i : Fin events.length) m t, Ctrl i.val m →
        ∃ (mid : ℤ → BitVec w) (slack : ℕ) (digits : List ℕ),
          slack ≤ tick i.val ∧
          EndStatement.exec P (t+tick i.val) loopEntry m =
            EndStatement.exec P (t+slack) before.length mid ∧
          mid cFP = wd w (cStack q) ∧ mid (cPool (2*localIdx)) = wd w (2*localIdx : ℕ) ∧
          mid cONE = wd w 1 ∧ mid (cStack (q+localIdx)) = wd w (-(events.length-i.val : ℕ) : ℤ) ∧
          Ctrl (i.val+1) (selectorHighOwnerCacheRepeatState q localIdx (-(events.length-i.val : ℕ) : ℤ) mid) ∧
          digits.length = width ∧ (∀ digit ∈ digits, digit < 2^depth) ∧
          radixDigitsValue (2^depth) digits = alignedSamplingIntegerTerm schedule.toFinset
            eligible margin cap cap events[i.val].weight events[i.val].take ∧
          events[i.val].read mid digits.reverse ∧
          ∀ j : Fin events.length, j.val < i.val → ∀ k < width,
            mid (events[j.val].base+k) = m (events[j.val].base+k))
    (hBases : ∀ i : Fin events.length, 0 ≤ events[i.val].base)
    (hnonempty : 0 < events.length) (m : ℤ → BitVec w) (t : ℕ) (hInitial : Ctrl 0 m) :
    let P := before ++ selectorHighOwnerCacheRepeatAdvance localIdx loopEntry ++ after
    ∃ result slack,
      slack ≤ selectorHighOwnerCacheRepeatFuel tick 0 events.length ∧
      Ctrl events.length result ∧
      (∀ i : Fin events.length, ∃ digits : List ℕ,
        digits.length = width ∧ (∀ digit ∈ digits, digit < 2^depth) ∧
        radixDigitsValue (2^depth) digits = alignedSamplingIntegerTerm schedule.toFinset
          eligible margin cap cap events[i.val].weight events[i.val].take ∧
        events[i.val].read result digits.reverse) ∧
      EndStatement.exec P (t+selectorHighOwnerCacheRepeatFuel tick 0 events.length) loopEntry m =
        EndStatement.exec P (t+slack) (before.length+5) result := by
  intro P
  let I (i : ℕ) (μ : ℤ → BitVec w) := Ctrl i μ ∧
    ∀ j : Fin events.length, j.val < i → ∃ digits : List ℕ,
      digits.length = width ∧ (∀ digit ∈ digits, digit < 2^depth) ∧
      radixDigitsValue (2^depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        eligible margin cap cap events[j.val].weight events[j.val].take ∧ events[j.val].read μ digits.reverse
  have hInitial' : I 0 m := ⟨hInitial,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hDriver := selectorHighOwnerCacheRepeat_continue before after localIdx loopEntry q events.length
    tick I hStack hRange hQ
  have hLeft : events.length-1+1 = events.length := by omega
  obtain ⟨result,slack,hSlack,hI,hExec⟩ :=
      hDriver (by
        intro _ i hi mem t' h
        obtain ⟨mid,slack,digits,hSlack,hExec,hFP,hPool,hOne,hCount,hCtrl,hLen,hBits,hVal,hRead,hKeep⟩ :=
          hRun ⟨i,hi⟩ mem t' h.1
        let next := selectorHighOwnerCacheRepeatState q localIdx (-(events.length-i : ℕ) : ℤ) mid
        refine ⟨mid,slack,hSlack,hExec,hFP,hPool,hOne,hCount,hCtrl,?_⟩
        intro j hj
        have hHeap (k : ℕ) : next (events[j.val].base+k) = mid (events[j.val].base+k) := by
          have hNonneg : 0 ≤ events[j.val].base+(k : ℤ) := by have := hBases j; omega
          have hn := Int.toNat_of_nonneg hNonneg
          rw [← hn]
          exact selectorHighOwnerCacheRepeatState_heap hQ _
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjEq | hjPrev
        · have hIdx : j = (⟨i,hi⟩ : Fin events.length) := Fin.ext hjEq
          subst j
          refine ⟨digits,hLen,hBits,hVal,?_⟩
          intro k hk
          have hk' : k < digits.length := by simpa using hk
          have hAddr : events[i].base+(digits.length-1-k : ℕ) =
              events[i].base+(digits.reverse.length : ℤ)-1-k := by
            rw [List.length_reverse,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
            omega
          exact (hAddr ▸ hHeap (digits.length-1-k)).trans (hRead k hk)
        · obtain ⟨prior,hPriorLen,hPriorBits,hPriorVal,hPrior⟩ := h.2 j hjPrev
          refine ⟨prior,hPriorLen,hPriorBits,hPriorVal,?_⟩
          intro k hk
          have hk' : k < prior.length := by simpa using hk
          have hAddr : events[j.val].base+(prior.length-1-k : ℕ) =
              events[j.val].base+(prior.reverse.length : ℤ)-1-k := by
            rw [List.length_reverse,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
            omega
          exact (hAddr ▸ ((hHeap (prior.length-1-k)).trans
            (hKeep j hjPrev (prior.length-1-k) (by omega)))).trans (hPrior k hk))
      0 (events.length-1) m t (by omega) hInitial'
  rw [hLeft] at hSlack hExec
  exact ⟨result,slack,hSlack,hI.1,fun i => hI.2 i i.isLt,hExec⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 650000 in
/-- Derive the raw per-round control and heap invariants from actual
compiled preparation and protected cache multiplication. -/
theorem selectorHighOwnerCacheRepeatRound_continue {w : ℕ} (S : Setting w)
    {stmt : Stmt} {st : State} {initial : ℤ → BitVec w}
    {d pos q fuel t counterIdx backupIdx localIdx backup mailbox source factors table base denominator takeRate depth scan : ℕ}
    (before after : List EndStatement.Instr) (takes digits : List ℕ) (remaining : ℤ)
    (hrate : takeRate < denominator) (hden : 2*denominator ≤ 2^scan)
    (hw : depth+scan+1 ≤ w) (htake : ∀ x ∈ takes, x ≤ 2)
    (hs : 40 ≤ source) (hf : 40 ≤ factors) (hb : 40 ≤ base)
    (hse : (source : ℤ)+takes.length < (2 : ℤ)^(w-1))
    (hfe : (factors : ℤ)+takes.length < (2 : ℤ)^(w-1))
    (hbe : (base : ℤ)+digits.length < (2 : ℤ)^(w-1))
    (hsf : source+takes.length ≤ factors ∨ factors+takes.length ≤ source)
    (hbf : factors+takes.length ≤ base ∨ base+digits.length ≤ factors)
    (hft : factors+takes.length ≤ table ∨ table+scan ≤ factors)
    (hbt : base+digits.length ≤ table ∨ table+scan ≤ base)
    (hta : 39 < table) (hte : (table : ℤ)+scan < (2 : ℤ)^(w-1))
    (hn : (scan : ℤ) ≤ (2 : ℤ)^(w-1))
    (hfit : ∀ x ∈ wordDivisionTable (2^depth) scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hMailbox : 40 ≤ mailbox) (hMailboxEnd : (mailbox : ℤ)+15 < (2 : ℤ)^(w-1))
    (hLocal : localIdx < S.F) (hBackupLocal : backupIdx < S.F)
    (hBackup : 81 ≤ backup) (hBackupEnd : (backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hMailBefore : mailbox+15 ≤ backup) (hSourceBefore : source+takes.length ≤ backup)
    (hFactorsBefore : factors+takes.length ≤ backup) (hTableBefore : table+scan ≤ backup)
    (hBaseBefore : base+digits.length ≤ backup) (hArena : 81 ≤ base)
    (protectedCell : ℕ → Prop)
    (hProtectedFit : ∀ z, protectedCell z → z < S.lim.space)
    (hProtectedRaw : ∀ z : ℕ, protectedCell z → 81 ≤ z → (z : ℤ) < backup ∧
      ((z : ℤ) < factors ∨ factors+takes.length ≤ z) ∧
      ((z : ℤ) < table ∨ table+scan ≤ z) ∧
      ((z : ℤ) < base ∨ base+digits.length ≤ z))
    (hCounter : counterIdx < S.F)
    (hCounterValue : st.loc counterIdx = remaining)
    (hMailboxFit : mailbox+15 ≤ S.lim.space)
    (hTakesFit : source+takes.length ≤ S.lim.space)
    (hDigitsFit : base+digits.length ≤ S.lim.space)
    (hDigits : ∀ x ∈ digits, x < 2^depth)
    (hProduct : radixDigitsValue (2^depth) digits *
      (takes.map (fun x => denominator-takeRate+takeRate*x)).prod < (2^depth)^digits.length)
    (hLen : before.length = pos+stmt.size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheProtected backupIdx localIdx before.length ++ after)
    (hStart : Start S d stmt st pos q initial)
    (hLight : Ends S.lim S.P d stmt st fuel (fun out =>
      ((∀ z, protectedCell z → out.mem z = st.mem z) ∧
        out.loc counterIdx = st.loc counterIdx) ∧ out.loc backupIdx = (backup : ℤ) ∧ out.loc localIdx = (mailbox : ℤ) ∧
      (∀ i : Fin 15, out.mem (mailbox+i.val) =
        (selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
          digits.length takes.length)[i.val]'(by exact i.isLt)) ∧
      (∀ j (hj : j < takes.length), out.mem (source+j) = (takes[j] : ℤ)) ∧
      ∀ j (hj : j < digits.length), out.mem (base+j) = (digits[j] : ℤ))) :
    let work := ((16*scan+20)*digits.length+10)*takes.length+9*takes.length+367
    ∃ (result : ℤ → BitVec w) (afterState : State) (output : List ℕ) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*fuel ∧
      EndStatement.exec S.code (t+work+stepsPerStep S.disp*fuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      result cFP = wd w (cStack q) ∧ result (cPool (2*counterIdx)) = wd w (2*counterIdx : ℕ) ∧
      result cONE = wd w 1 ∧ result (cStack (q+counterIdx)) = wd w remaining ∧
      Framed S.toSizes {afterState with loc := Function.update afterState.loc counterIdx (remaining+1)} q
        (selectorHighOwnerCacheRepeatState q counterIdx remaining result) ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result ((base : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ z : ℕ, protectedCell z → result z = initial z) := by
  intro work
  obtain ⟨result,mid,out,output,slack,hSlack,hMid,⟨hProtect,hCount⟩,hAfter,hExec,hOutLen,
    hOutDigits,hValue,hRead,hLo,hNeg,hHigh⟩ :=
    selectorHighOwnerCacheProtectedCompiled_continue S before after takes digits
      hrate hden hw htake hs hf hb hse hfe hbe hsf hbf hft hbt hta hte hn hfit hMailbox hMailboxEnd
      hLocal hBackupLocal hBackup hBackupEnd hMailBefore hSourceBefore hFactorsBefore hTableBefore
      hBaseBefore hArena _ hMailboxFit hTakesFit hDigitsFit hDigits hProduct hLen hCode hStart hLight
  let afterState : State := {out with mem := fun i => (result i).toInt}
  have hAddr : 2*counterIdx ≤ S.disp :=
    (Nat.mul_le_mul_left 2 (show counterIdx ≤ S.F+1 by omega)).trans S.offsets_le
  have hCnt : result (cStack (q+counterIdx)) = wd w remaining :=
    (hAfter.rel.loc counterIdx hCounter).trans (congrArg _ (hCount.trans hCounterValue))
  refine ⟨result,afterState,output,slack,hSlack,hExec,hAfter.rel.fp,
    hAfter.rel.pool _ hAddr,hAfter.rel.one,hCnt,selectorHighOwnerCacheRepeatState_framed hAfter hCounter,
    hOutLen,hOutDigits,hValue,hRead,?_⟩
  intro z hz
  have hSame : result z = mid z := by
    by_cases hSmall : z < 81
    · exact hLo z hSmall
    · obtain ⟨hEnd,hF,hT,hB⟩ := hProtectedRaw z hz (by omega)
      exact hHigh z (by omega) hEnd (by exact_mod_cast hF) (by exact_mod_cast hT) (by exact_mod_cast hB)
  exact hSame.trans ((hMid.rel.mem z (hProtectedFit z hz)).trans
    ((congrArg (wd w) (hProtect z hz)).trans (hStart.rel.mem z (hProtectedFit z hz)).symm))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheAndSelect` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 650000 in
/-- Join a fixed repeated cache initializer directly to the raw conditioned
selector in the same machine program. The transition invariant keeps the
selector's input rows and mailbox live through the cache loop. -/
theorem selectorHighOwnerCacheAndSelect_continue {w : ℕ} {Z : Sizes w} {q : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (counterIdx mailboxIdx loopEntry : ℕ) (layout : SamplerTraversalLayout)
    (denominator rate cap bits t mass : ℕ)
    (m : ℤ → BitVec w) (mailbox source record : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 76 ≤ source)
    (hOutEnd : source+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ)*schedule.length ≤ event.base)
    (hTake : ∀ event ∈ events, ∀ c ∈ schedule, event.take c ≤ 2)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap cap event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hMailbox : 76 ≤ mailbox) (hMailboxEnd : mailbox+20 < (2 : ℤ)^(w-1))
    (hLocal : mailboxIdx < Z.F) (hPool : 38 ≤ Z.disp)
    (hCacheLow : ∀ event ∈ events, 81 ≤ event.base)
    (tick : ℕ → ℕ) (Ctrl : ℕ → (ℤ → BitVec w) → Prop)
    (hQ : 1 ≤ q) (hStack : InRange w (cStack (q+counterIdx)))
    (hRange : ∀ left < events.length, InRange w (-(left : ℤ)))
    (hNonempty : 0 < events.length) (hInitial : Ctrl 0 m)
    (hFinal : ∀ final, Ctrl events.length final →
      ∃ state, Framed Z state q final ∧ state.loc mailboxIdx = mailbox ∧
        (∀ i : Fin 20, final (mailbox+i.val) = BitVec.ofInt w
          ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
            events.length schedule.length)[i.val]'(by exact i.isLt))) ∧
        ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
          final (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
          final (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2)
    (hRun :
      let exitPrefix := before ++ selectorHighOwnerCacheRepeatAdvance counterIdx loopEntry
      let P := exitPrefix ++ selectorHighOwnerSelectProtected mailboxIdx exitPrefix.length ++ after
      ∀ (i : Fin events.length) mem fuel, Ctrl i.val mem →
        ∃ (mid : ℤ → BitVec w) (slack : ℕ) (digits : List ℕ),
          slack ≤ tick i.val ∧
          EndStatement.exec P (fuel+tick i.val) loopEntry mem =
            EndStatement.exec P (fuel+slack) before.length mid ∧
          mid cFP = wd w (cStack q) ∧ mid (cPool (2*counterIdx)) = wd w (2*counterIdx : ℕ) ∧
          mid cONE = wd w 1 ∧ mid (cStack (q+counterIdx)) = wd w (-(events.length-i.val : ℕ) : ℤ) ∧
          Ctrl (i.val+1) (selectorHighOwnerCacheRepeatState q counterIdx (-(events.length-i.val : ℕ) : ℤ) mid) ∧
          digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
          radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
            denominator rate cap cap events[i.val].weight events[i.val].take ∧
          events[i.val].read mid digits.reverse ∧
          ∀ j : Fin events.length, j.val < i.val → ∀ k < layout.width,
            mid (events[j.val].base+k) = mem (events[j.val].base+k)) :
    let exitPrefix := before ++ selectorHighOwnerCacheRepeatAdvance counterIdx loopEntry
    let P := exitPrefix ++ selectorHighOwnerSelectProtected mailboxIdx exitPrefix.length ++ after
    let cacheFuel := selectorHighOwnerCacheRepeatFuel tick 0 events.length
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap cap schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ (result : ℤ → BitVec w) (slack : ℕ),
      slack ≤ cacheFuel ∧
      (∀ output, EndStatement.exec P (t+slack) (exitPrefix.length+444) result = some output →
        EndStatement.exec P (t+prep+select+197+cacheFuel) loopEntry m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      ∃ cached, Ctrl events.length cached ∧
        (∀ z : ℕ, z < 38 → result z = cached z) ∧
        (∀ z : ℕ, 38 ≤ z → z < 76 → result z = cached (z-38 : ℕ)) ∧
        (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = cached z) ∧
        (∀ z : ℤ, 76 ≤ z → z < layout.left →
          (z < out ∨ out+schedule.length ≤ z) → result z = cached z) := by
  intro exitPrefix P cacheFuel out choices prep select
  let tail := selectorHighOwnerSelectProtected mailboxIdx exitPrefix.length ++ after
  have hExit : exitPrefix.length = before.length+5 := by simp [exitPrefix,selectorHighOwnerCacheRepeatAdvance]
  have hP : before ++ selectorHighOwnerCacheRepeatAdvance counterIdx loopEntry ++ tail = P := by
    simp [P,exitPrefix,tail,List.append_assoc]
  have hRun' := hRun
  change ∀ (i : Fin events.length) mem fuel, Ctrl i.val mem → _ at hRun'
  obtain ⟨cached,slack,hSlack,hCtrl,hCache,hCached⟩ :=
    selectorHighOwnerCacheRepeatCaches_continue before tail counterIdx loopEntry q events schedule
      denominator rate cap layout.depth layout.width tick Ctrl hQ hStack hRange
      (by rw [hP]; exact hRun') (fun i => by
        have h := hCacheLow events[i.val] (List.getElem_mem i.isLt)
        omega) hNonempty m (t+prep+select+197) hInitial
  obtain ⟨state,hFrame,hLocation,hWords,hInput⟩ := hFinal cached hCtrl
  obtain ⟨result,hSelect,hBits,hLow,hSaved,hNeg,hSelectFrame⟩ :=
    selectorHighOwnerSelectProtected_continue exitPrefix after mailboxIdx layout denominator rate
      cap bits (t+slack) mass cached mailbox source record events schedule hRate hDen hw hWidth
      hDepth hNum hCandCount hSource hOutEnd hRecord hRecordEnd hGeom hCacheAfter hTake
      hCache hInput hNodup hTotal hCap hMailbox hMailboxEnd hFrame hLocal hLocation
      hPool hWords
  refine ⟨result,slack,hSlack,?_,hBits,cached,hCtrl,hLow,hSaved,hNeg,hSelectFrame⟩
  intro verdict hVerdict
  have hSelected := hSelect verdict hVerdict
  rw [hP,← hExit] at hCached
  rw [hCached]
  have hBudget : t+prep+select+197+slack = (t+slack)+prep+select+197 := by omega
  rw [hBudget]
  exact hSelected

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectLayout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Consecutive scratch regions for one conditioned raw sampler invocation.
The header/decision array precedes its two accumulators. The emitted
record rows precede the actual initialized cache entries. -/
def selectorHighOwnerRawSelectLayout (source events candidates width depth : ℕ)
    (hSource : 81 ≤ source) : SamplerTraversalLayout where
  left := source+2*(events : ℤ)*candidates+candidates
  right := source+2*(events : ℤ)*candidates+candidates+width
  table := source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)
  cacheStart := source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)+depth
  width := width
  depth := depth
  leftStart := by
    have h : 0 ≤ 2*(events : ℤ)*candidates := by positivity
    omega
  leftEnd := le_rfl
  rightEnd := by omega
  tableEnd := le_rfl

def selectorHighOwnerRawCacheBase (source events candidates width depth : ℕ) : ℤ :=
  source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)+depth+3*(events : ℤ)*candidates

private theorem selectorHighOwnerCacheGeometry_strided {C : Type*}
    (layout : SamplerTraversalLayout) (limit base : ℤ) (events : List (SamplerCacheEvent C))
    (hBase : layout.cacheStart ≤ base)
    (hAll : base+events.length*(layout.width : ℤ) < limit)
    (hAt : ∀ i (hi : i < events.length), events[i].base = base+(i : ℤ)*layout.width) :
    samplerCacheGeometry layout limit events := by
  induction events generalizing base with
  | nil => trivial
  | cons e es ih =>
    have hE : e.base = base := by
      have ha := hAt 0 (by simp)
      change e.base = base+(0 : ℤ)*layout.width at ha
      simpa using ha
    have hNext : ∀ i (hi : i < es.length), es[i].base = base+layout.width+(i : ℤ)*layout.width := by
      intro i hi
      have ha := hAt (i+1) (by simpa using hi)
      simp only [List.getElem_cons_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ha
      linarith
    have hNonneg : 0 ≤ (es.length : ℤ)*layout.width := by positivity
    have hLimit : base+layout.width+es.length*(layout.width : ℤ) < limit := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hAll
      linarith
    refine ⟨by omega,by omega,?_,ih (base+layout.width) (by omega) hLimit hNext⟩
    intro later hLater
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hLater
    rw [hE,hNext i hi]
    have hP : 0 ≤ (i : ℤ)*layout.width := by positivity
    omega

/-- All ordinary cache/header/record address bounds follow from a single
strict signed-address bound for the end of the last cache slot. -/
theorem selectorHighOwnerRawSelectLayout_fits {C : Type*}
    (source candidates width depth : ℕ) (hSource : 81 ≤ source)
    (events : List (SamplerCacheEvent C)) (limit : ℤ)
    (hLimit : selectorHighOwnerRawCacheBase source events.length candidates width depth+
      (events.length : ℤ)*width < limit)
    (hAt : ∀ i (hi : i < events.length),
      events[i].base = selectorHighOwnerRawCacheBase source events.length candidates width depth+(i : ℤ)*width) :
    let layout := selectorHighOwnerRawSelectLayout source events.length candidates width depth hSource
    let record := layout.cacheStart
    (38 : ℤ) ≤ source ∧
    source+2*(events.length : ℤ)*candidates+candidates ≤ layout.left ∧
    layout.cacheStart ≤ record ∧
    record+3*(events.length : ℤ)*candidates < limit ∧
    samplerCacheGeometry layout limit events ∧
    (∀ event ∈ events, record+3*(events.length : ℤ)*candidates ≤ event.base) ∧
    ∀ event ∈ events, 81 ≤ event.base := by
  intro layout record
  let cache := selectorHighOwnerRawCacheBase source events.length candidates width depth
  have hCache : cache = record+3*(events.length : ℤ)*candidates := rfl
  have hRecs : 0 ≤ 3*(events.length : ℤ)*candidates := by positivity
  have hCaches : 0 ≤ (events.length : ℤ)*width := by positivity
  have hRecord : 81 ≤ record := by
    dsimp [record,layout,selectorHighOwnerRawSelectLayout]
    have h : 0 ≤ 2*(events.length : ℤ)*candidates := by positivity
    omega
  refine ⟨by omega,le_rfl,le_rfl,by omega,?_,?_,?_⟩
  · exact selectorHighOwnerCacheGeometry_strided layout limit cache events (by omega) hLimit hAt
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    rw [hAt i hi]
    have h : 0 ≤ (i : ℤ)*width := by positivity
    omega
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    rw [hAt i hi]
    have h : 0 ≤ (i : ℤ)*width := by positivity
    omega


/-- A single width inequality certifies the accumulated comparison mass
for every initialized conditioned event and its two branch totals. -/
theorem selectorHighOwnerRawSelectMass_fits {C : Type*} [DecidableEq C]
    (events : List (SamplerCacheEvent C)) (schedule : List C) (hNodup : schedule.Nodup)
    (eligible margin cap bits depth width eventBits : ℕ)
    (hRate : margin ≤ eligible) (hDen : eligible ≤ 2^bits)
    (hWeight : ∀ e ∈ events, e.weight ≤ 2^cap)
    (hTake : ∀ e ∈ events, ∀ c ∈ schedule, e.take c ≤ 2)
    (hEvents : events.length < 2^eventBits)
    (hWidth : cap+cap+(bits+1)*schedule.length+eventBits+1 ≤ depth*width) :
    let power := cap+cap+(bits+1)*schedule.length
    let mass := events.length*2^power
    (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset eligible margin
      cap cap event.weight event.take).sum ≤ mass ∧ 2*mass < (2^depth)^width := by
  intro power mass
  have hTerm (e : SamplerCacheEvent C) (he : e ∈ events) :
      alignedSamplingIntegerTerm schedule.toFinset eligible margin cap cap e.weight e.take ≤ 2^power := by
    have h := alignedSamplingIntegerTerm_le_pow schedule.toFinset eligible margin cap cap
      e.weight cap bits e.take hRate hDen (hWeight e he)
      (fun c hc => hTake e he c (List.mem_toFinset.mp hc))
    rw [List.toFinset_card_of_nodup hNodup] at h
    exact h
  have hSum : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset eligible margin
      cap cap event.weight event.take).sum ≤ events.length*2^power := by
    induction events with
    | nil => simp
    | cons event rest ih =>
      have hHead := hTerm event List.mem_cons_self
      have hRest := ih (fun e he => hWeight e (List.mem_cons_of_mem _ he))
        (fun e he => hTake e (List.mem_cons_of_mem _ he)) (by simpa using Nat.lt_of_succ_lt hEvents)
        (fun e he => hTerm e (List.mem_cons_of_mem _ he))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  refine ⟨hSum,?_⟩
  have hLess : 2*mass < 2*2^eventBits*2^power := by
    have hp : 0 < (2 : ℕ)^power := by positivity
    dsimp [mass]
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hEvents (by decide)) hp
  have hUpper : 2*2^eventBits*2^power ≤ (2^depth)^width := by
    have hFold : 2*2^eventBits*2^power = (2 : ℕ)^(1+eventBits+power) := by simp only [pow_add,pow_one]
    rw [hFold,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [power]
    omega
  exact hLess.trans_le hUpper

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectMailboxWrite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOwnerSelectMailboxExprs : List Expr :=
  [k 1,k 0,k 1,k 0 -' k 1,k 0 -' v 5,v 4 +' v 5 -' k 1,v 2,k 0 -' v 6,
    v 7,v 3,v 9,k 0 -' v 10,v 9,k 0 -' v 10,k 0 -' v 11,v 8,
    (k 0 -' v 10) *' v 11,v 9,v 12,v 13]

/-- Write the raw selector's own mailbox from its final physical layout. -/
def selectorHighOwnerSelectMailboxWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerSelectMailboxExprs

set_option maxHeartbeats 600000 in
theorem selectorHighOwnerSelectMailboxWrite_meets {lim : Limits} {P : Program}
    {d entry mailbox events candidates denominator rate : ℕ}
    {source record : ℤ} {μ : ℕ → ℤ} (layout : SamplerTraversalLayout)
    (he : P[entry]? = some selectorHighOwnerSelectMailboxWriteBody)
    (hFit : mailbox+20 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hTable : 0 ≤ layout.table) (hEnd : layout.table+layout.depth ≤ lim.word)
    (hWords : ∀ z ∈ selectorHighOwnerSelectMailboxWords layout denominator rate source record events candidates,
      |z| ≤ lim.word) :
    Meets lim P entry d [mailbox,0,layout.left,layout.right,layout.table,layout.depth,layout.width,
      ((2 : ℕ)^layout.depth : ℕ),source,record,events,candidates,denominator,rate] μ 170
      (fun _ out => Seg out mailbox
        (selectorHighOwnerSelectMailboxWords layout denominator rate source record events candidates) ∧
        SameOutside μ out mailbox 20) := by
  let args : List ℤ := [mailbox,0,layout.left,layout.right,layout.table,layout.depth,layout.width,
    ((2 : ℕ)^layout.depth : ℕ),source,record,events,candidates,denominator,rate]
  let words := selectorHighOwnerSelectMailboxWords layout denominator rate source record events candidates
  have hLeft := hWords layout.left (by simp [selectorHighOwnerSelectMailboxWords])
  have hRight := hWords layout.right (by simp [selectorHighOwnerSelectMailboxWords])
  have hNegDepth := hWords (-(layout.depth : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hNegWidth := hWords (-(layout.width : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hRadix := hWords ((2^layout.depth : ℕ) : ℤ) (by simp [selectorHighOwnerSelectMailboxWords])
  have hSource := hWords source (by simp [selectorHighOwnerSelectMailboxWords])
  have hRecord := hWords record (by simp [selectorHighOwnerSelectMailboxWords])
  have hNegEvents := hWords (-(events : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hNegCandidates := hWords (-(candidates : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hCountProd := hWords (-(events : ℤ)*candidates) (by simp [selectorHighOwnerSelectMailboxWords])
  have hDen := hWords denominator (by simp [selectorHighOwnerSelectMailboxWords])
  have hRate := hWords rate (by simp [selectorHighOwnerSelectMailboxWords])
  rw [abs_neg,abs_of_nonneg (by positivity)] at hNegDepth hNegWidth hNegEvents hNegCandidates
  have hProd : (events : ℤ)*candidates ≤ lim.word := by
    simpa [neg_mul,abs_neg,abs_of_nonneg (show 0 ≤ (events : ℤ)*candidates by positivity)] using hCountProd
  have hProdPos : 0 ≤ (events : ℤ)*candidates := by positivity
  apply Meets.of_body he
  unfold selectorHighOwnerSelectMailboxWriteBody
  have hRun := selectorArenaEmit_ends (P := P) (d := d) args (v 0) mailbox 0
    selectorHighOwnerSelectMailboxExprs words μ rfl (by simpa [selectorHighOwnerSelectMailboxExprs] using hFit)
    hSpace (fun mem => by light_side [args]) ?_
  · exact hRun.mono (by decide) (fun _ h => by
      simpa [selectorHighOwnerSelectMailboxExprs,words] using h)
  · intro i hi mem
    have hi' : i < 20 := hi
    interval_cases i <;>
      light_side [selectorHighOwnerSelectMailboxExprs,selectorHighOwnerSelectMailboxWords,args,words]

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerEventTableABI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Exact candidate-major indexing for the real raw header emission ABI. -/
theorem selectorHighOwnerSamplerInputRows_getElem {C : Type*}
    (events : List (SamplerCacheEvent C)) (schedule : List C)
    (j i : ℕ) (hj : j < schedule.length) (hi : i < events.length) :
    let k := j*events.length+i
    let hk : k < (samplerScheduleInputRows events schedule).length := by
      rw [samplerScheduleInputRows_length,Nat.mul_comm events.length schedule.length]
      have h := Nat.mul_le_mul_right events.length (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h
      dsimp [k]
      omega
    (samplerScheduleInputRows events schedule)[k] = (events[i].base,events[i].take schedule[j]) := by
  intro k hk
  induction schedule generalizing j with
  | nil => simp at hj
  | cons candidate rest ih =>
    cases j with
    | zero =>
      have hl : i < (events.map (fun e => (e.base,e.take candidate))).length := by simpa
      have heq : samplerScheduleInputRows events (candidate::rest) =
          (events.map fun e => (e.base,e.take candidate)) ++ samplerScheduleInputRows events rest := rfl
      simp only [k,Nat.zero_mul,zero_add]
      change ((events.map fun e => (e.base,e.take candidate)) ++
        samplerScheduleInputRows events rest)[i]'(by rw [List.length_append]; omega) = _
      rw [List.getElem_append_left hl,List.getElem_map]
      rfl
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      have heq : samplerScheduleInputRows events (candidate::rest) =
          (events.map fun e => (e.base,e.take candidate)) ++ samplerScheduleInputRows events rest := rfl
      have hidx : (events.map (fun e => (e.base,e.take candidate))).length ≤ k := by
        simp [k,Nat.succ_mul]
        omega
      change ((events.map fun e => (e.base,e.take candidate)) ++
        samplerScheduleInputRows events rest)[k]'(by simpa only [heq] using hk) = _
      rw [List.getElem_append_right hidx]
      have hOff : k - (List.map (fun e : SamplerCacheEvent C => (e.base,e.take candidate)) events).length =
          j*events.length+i := by
        simp [k,Nat.succ_mul]
        omega
      simpa only [hOff,List.getElem_cons_succ] using ih j hj'

private theorem selectorHighOwnerListIndex_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst j
  rfl

/-- Transport the materialized two-column table to the exact bit-vector
input premise of the raw sampler. -/
theorem selectorHighOwnerSamplerInputRows_read {w : ℕ} {C : Type*}
    (events : List (SamplerCacheEvent C)) (schedule : List C)
    (m : ℤ → BitVec w) (source : ℤ)
    (hRead : ∀ j (hj : j < schedule.length) i (hi : i < events.length),
      m (source+2*((j*events.length+i : ℕ) : ℤ)) = BitVec.ofInt w events[i].base ∧
      m (source+2*((j*events.length+i : ℕ) : ℤ)+1) = BitVec.ofInt w (events[i].take schedule[j])) :
    ∀ k (hk : k < (samplerScheduleInputRows events schedule).length),
      m (source+2*(k : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[k].1 ∧
      m (source+2*(k : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[k].2 := by
  intro k hk
  have hLen := samplerScheduleInputRows_length events schedule
  have hN : 0 < events.length := by
    by_contra! h
    have hZero : events.length = 0 := by omega
    rw [hZero,Nat.zero_mul] at hLen
    omega
  let j := k/events.length
  let i := k%events.length
  have hj : j < schedule.length :=
    (Nat.div_lt_iff_lt_mul hN).mpr (by rwa [hLen,Nat.mul_comm] at hk)
  have hi : i < events.length := Nat.mod_lt _ hN
  have heq : j*events.length+i = k := by
    dsimp [j,i]
    rw [Nat.mul_comm (k/events.length),Nat.div_add_mod]
  have h := hRead j hj i hi
  have hRow := selectorHighOwnerSamplerInputRows_getElem events schedule j i hj hi
  dsimp only at hRow
  rw [heq] at h
  have hm := selectorHighOwnerListIndex_eq (l := samplerScheduleInputRows events schedule)
    (by rwa [heq]) hk heq
  rw [← hm,hRow]
  exact h

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRoundLayout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Shared post-cache arenas used by the repeated initializer. The cache
loop only writes the current slot and these bounded scratch regions. -/
structure SelectorHighOwnerCacheRoundLayout where
  cover : ℕ
  selectMailbox : ℕ
  powDiv : ℕ
  powers : ℕ
  takes : ℕ
  mail : ℕ
  remainder : ℕ
  factors : ℕ
  divider : ℕ
  backup : ℕ
  fr : ℕ

def selectorHighOwnerCacheRoundLayout (cacheEnd events candidates bits depth scan : ℕ) :
    SelectorHighOwnerCacheRoundLayout :=
  let cover := cacheEnd
  let selectMailbox := cover+events
  let powDiv := selectMailbox+20
  let powers := powDiv+bits
  let takes := powers+depth
  let mail := takes+candidates
  let remainder := mail+15
  let factors := remainder+1
  let divider := factors+candidates
  let backup := divider+scan
  ⟨cover,selectMailbox,powDiv,powers,takes,mail,remainder,factors,divider,backup,backup+81⟩

theorem selectorHighOwnerCacheRoundLayout_fit (cacheEnd events candidates bits depth scan : ℕ) :
    let L := selectorHighOwnerCacheRoundLayout cacheEnd events candidates bits depth scan
    cacheEnd ≤ L.cover ∧ L.cover+events ≤ L.selectMailbox ∧ L.selectMailbox+20 ≤ L.powDiv ∧
    L.powDiv+bits ≤ L.powers ∧ L.powers+depth ≤ L.takes ∧ L.takes+candidates ≤ L.mail ∧
    L.mail+15 ≤ L.remainder ∧ L.remainder+1 ≤ L.factors ∧ L.factors+candidates ≤ L.divider ∧
    L.divider+scan ≤ L.backup ∧ L.backup+81 ≤ L.fr := by
  simp [selectorHighOwnerCacheRoundLayout]

/-- All fixed inputs in the protected prefix, other than the active cache
slot, survive both the Light preparation and the raw multiplication. -/
theorem selectorHighOwnerCacheRoundLayout_protected
    {origin events candidates bits depth scan width event : ℕ} (hEvent : event < events) :
    let cacheEnd := origin+events*width
    let base := origin+event*width
    let L := selectorHighOwnerCacheRoundLayout cacheEnd events candidates bits depth scan
    let keep (z : ℕ) := z < base ∨ cacheEnd ≤ z ∧ z < L.takes
    base+width ≤ cacheEnd ∧
    ∀ z, keep z → z < L.fr ∧ z ≠ L.remainder ∧ Outside L.mail 15 z ∧
      Outside L.takes candidates z ∧ Outside base width z ∧ z < L.backup ∧
      Outside L.factors candidates z ∧ Outside L.divider scan z := by
  intro cacheEnd base L keep
  have hMul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hEvent)
  rw [Nat.succ_mul] at hMul
  have hEnd : base+width ≤ cacheEnd := by dsimp [base,cacheEnd]; omega
  refine ⟨hEnd,?_⟩
  intro z hz
  have hOrder := selectorHighOwnerCacheRoundLayout_fit cacheEnd events candidates bits depth scan
  dsimp only at hOrder
  change cacheEnd ≤ L.cover ∧ L.cover+events ≤ L.selectMailbox ∧ L.selectMailbox+20 ≤ L.powDiv ∧
    L.powDiv+bits ≤ L.powers ∧ L.powers+depth ≤ L.takes ∧ L.takes+candidates ≤ L.mail ∧
    L.mail+15 ≤ L.remainder ∧ L.remainder+1 ≤ L.factors ∧ L.factors+candidates ≤ L.divider ∧
    L.divider+scan ≤ L.backup ∧ L.backup+81 ≤ L.fr at hOrder
  obtain ⟨hc,hcm,hm,hd,hp,ht,hr,hf,hdi,hb,hfr⟩ := hOrder
  change z < base ∨ cacheEnd ≤ z ∧ z < L.takes at hz
  have hZ : z < L.takes := by omega
  have hSlot : Outside base width z := by unfold Outside; omega
  refine ⟨by omega,by omega,Or.inl (by omega),Or.inl hZ,hSlot,by omega,Or.inl (by omega),Or.inl (by omega)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheNativeLight` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fixed numeric and physical inputs of the cache initialization loop. -/
structure SelectorHighOwnerCacheConfig where
  input : ℕ
  count : ℕ
  events : ℕ
  origin : ℕ
  eligible : ℕ
  margin : ℕ
  cap : ℕ
  depth : ℕ
  width : ℕ
  bits : ℕ
  scan : ℕ

def SelectorHighOwnerCacheConfig.cacheEnd (c : SelectorHighOwnerCacheConfig) : ℕ :=
  c.origin+c.events*c.width

def SelectorHighOwnerCacheConfig.layout (c : SelectorHighOwnerCacheConfig) : SelectorHighOwnerCacheRoundLayout :=
  selectorHighOwnerCacheRoundLayout c.cacheEnd c.events c.count c.bits c.depth c.scan

def SelectorHighOwnerCacheConfig.base (c : SelectorHighOwnerCacheConfig) (event : ℕ) : ℕ :=
  c.origin+event*c.width

def SelectorHighOwnerCacheConfig.keep (c : SelectorHighOwnerCacheConfig) (event z : ℕ) : Prop :=
  z < c.base event ∨ c.cacheEnd ≤ z ∧ z < c.layout.takes

def SelectorHighOwnerCacheConfig.args (c : SelectorHighOwnerCacheConfig) (v0 a b e : ℤ)
    (oldEvent oldBase : ℕ) (oldCover : Bool) (remaining : ℤ) : List ℤ :=
  let L := c.layout
  selectorHighOwnerCacheRepeatArgs v0 c.count c.input c.events oldEvent L.takes oldCover
    c.cap c.margin c.eligible L.fr L.powDiv c.bits L.remainder c.depth c.width oldBase L.powers
    L.mail L.factors c.scan L.divider (2^c.depth) L.backup c.origin L.cover a b e remaining ++
    [((L.selectMailbox : ℕ) : ℤ)]

def SelectorHighOwnerCacheConfig.hits (c : SelectorHighOwnerCacheConfig) (take : ℕ → ℕ) : ℕ :=
  selectorHighOwnerEventHits take c.count

def SelectorHighOwnerCacheConfig.exponent (c : SelectorHighOwnerCacheConfig) (cover : Bool)
    (take : ℕ → ℕ) : ℕ :=
  c.cap-(if cover then 0 else alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take))

def SelectorHighOwnerCacheConfig.lightTime (c : SelectorHighOwnerCacheConfig) (cover : Bool)
    (take : ℕ → ℕ) : ℕ :=
  35+(100*c.count+30*c.width+
    selectorNatDivmodTime (c.margin*c.hits take+(c.eligible-1)) c.eligible c.bits+
    selectorNatDivmodTime (c.exponent cover take) c.depth c.bits+450)

set_option maxHeartbeats 1100000 in
theorem selectorHighOwnerCacheNativeLight_ends {lim : Limits} {P : Program}
    {d pGather pCount pExp pSeed pMail pDiv pMod pQuot pSeedBlock pZero event V₀ V₁ oldEvent oldBase : ℕ}
    {μ : ℕ → ℤ} (c : SelectorHighOwnerCacheConfig) (oldCover cover : Bool)
    (oldValue a b e : ℤ) (take : ℕ → ℕ)
    (hGather : P[pGather]? = some selectorHighOwnerEventTakeGatherBody)
    (hCount : P[pCount]? = some selectorHighOwnerEventHitCountBody)
    (hExp : P[pExp]? = some (selectorHighOwnerEventExponentBody pDiv))
    (hSeed : P[pSeed]? = some (selectorHighOwnerEventCacheInitBody pDiv pSeedBlock))
    (hMail : P[pMail]? = some selectorHighOwnerCacheMailboxWriteBody)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeedBlock : P[pSeedBlock]? = some (selectorHighOwnerEventCacheSeedBody pZero))
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d+2 < lim.depth) (hMod₀ : Emod.Pre lim c.eligible V₀ c.layout.fr)
    (hMod₁ : Emod.Pre lim c.depth V₁ c.layout.fr)
    (hSource : c.input+2*(c.count*c.events) ≤ c.origin)
    (hEvent : event < c.events) (hTwo : 2 ≤ lim.word)
    (hData : ∀ i < c.count, μ (c.input+2*(i*c.events+event)+1) = (take i : ℤ) ∧ take i ≤ 2)
    (hDivTable : Seg μ c.layout.powDiv (powList 2 c.bits))
    (hPower : Seg μ c.layout.powers (powList 2 c.depth))
    (hCover : μ (c.layout.cover+event) = if cover then 1 else 0)
    (hCountWord : (c.count : ℤ) ≤ lim.word) (hWidthWord : (c.width : ℤ) ≤ lim.word)
    (hMarginWord : (c.margin : ℤ) ≤ lim.word)
    (hWord : ((2 : ℕ)^c.depth : ℤ) ≤ lim.word)
    (hCap : (c.cap : ℤ) ≤ lim.word)
    (hBound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap)
    (hRank : c.margin*c.hits take+(c.eligible-1) ≤ V₀)
    (hRankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits)
    (hMax₀ : (c.eligible : ℤ)*(2 : ℤ)^c.bits ≤ lim.word)
    (hMax₁ : (c.depth : ℤ)*(2 : ℤ)^c.bits ≤ lim.word)
    (hNext : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
      c.exponent cover take < c.width*c.depth) :
    let L := c.layout
    let remaining := (event : ℤ)-c.events
    let digits := selectorHighOwnerSeedDigits c.width (c.exponent cover take/c.depth)
      (2^(c.exponent cover take%c.depth))
    let args := c.args oldValue a b e oldEvent oldBase oldCover remaining
    Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      ⟨frame args,μ⟩ (c.lightTime cover take) (fun out =>
      out.loc 0 = (L.mail : ℤ) ∧ out.loc 25 = remaining ∧ out.loc 30 = (L.backup : ℤ) ∧
      (∀ i : Fin 15, out.mem (L.mail+i.val) =
        (selectorHighOwnerCacheMailboxWords L.takes L.factors L.divider (c.base event) c.eligible c.margin
          c.depth c.scan c.width c.count)[i.val]'(by exact i.isLt)) ∧
      (∀ i < c.count, out.mem (L.takes+i) = (take i : ℤ)) ∧
      (∀ i (hi : i < digits.length), out.mem (c.base event+i) = (digits[i] : ℤ)) ∧
      (∀ z, c.keep event z → out.mem z = μ z) ∧
      ∀ i, i ∉ ([0,3,5,15,22,23,24] : List ℕ) → out.loc i = frame args i) := by
  intro L remaining digits args
  have hFit : L.fr ≤ lim.space := by have h := hMod₀.free; change L.fr+Nat.log 2 (V₀+1)+2 ≤ lim.space at h; omega
  have hSpace := hMod₀.space
  have hLayout : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 ≤ L.factors ∧
      L.factors+c.count ≤ L.divider ∧ L.divider+c.scan ≤ L.backup ∧ L.backup+81 ≤ L.fr :=
    selectorHighOwnerCacheRoundLayout_fit c.cacheEnd c.events c.count c.bits c.depth c.scan
  obtain ⟨hc,hcs,hsd,hdp,hpt,htm,hmr,hrf,hfd,hdb,hbf⟩ := hLayout
  have hProtect := selectorHighOwnerCacheRoundLayout_protected (origin := c.origin) (candidates := c.count)
    (bits := c.bits) (depth := c.depth) (scan := c.scan) (width := c.width) hEvent
  change c.base event+c.width ≤ c.cacheEnd ∧
    ∀ z, c.keep event z → z < L.fr ∧ z ≠ L.remainder ∧ Outside L.mail 15 z ∧
      Outside L.takes c.count z ∧ Outside (c.base event) c.width z ∧ z < L.backup ∧
      Outside L.factors c.count z ∧ Outside L.divider c.scan z at hProtect
  have hOrigin : c.origin ≤ c.cacheEnd := Nat.le_add_right _ _
  have hEligible : (c.eligible : ℤ) ≤ lim.word := by have := hMod₀.word; omega
  have hTable : (L.divider : ℤ)+c.scan ≤ lim.word := by omega
  have hNegCount : |-(c.count : ℤ)| ≤ lim.word := by simpa using hCountWord
  have hNegWidth : |-(c.width : ℤ)| ≤ lim.word := by simpa using hWidthWord
  have hNegScan : |-(c.scan : ℤ)| ≤ lim.word := by simpa using (show (c.scan : ℤ) ≤ lim.word by omega)
  have hWords (z : ℤ) (hz : z ∈ selectorHighOwnerCacheMailboxWords L.takes L.factors L.divider
      (c.base event) c.eligible c.margin c.depth c.scan c.width c.count) : |z| ≤ lim.word := by
    simp only [selectorHighOwnerCacheMailboxWords,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [abs_le] <;> omega
  have hProjection := selectorHighOwnerCacheRepeatArgs_ends (d := d) (P := P)
    (count := c.count) (input := c.input) (oldEvent := oldEvent) (oldBase := oldBase)
    (takesAddr := L.takes) (cap := c.cap) (margin := c.margin) (eligible := c.eligible)
    (fr := L.fr) (powDiv := L.powDiv) (bits := c.bits) (tmp := L.remainder) (depth := c.depth)
    (width := c.width) (powers := L.powers) (mailbox := L.mail) (factors := L.factors)
    (scan := c.scan) (table := L.divider) (radix := 2^c.depth) (backup := L.backup)
    (cacheOrigin := c.origin) (coverBase := L.cover) oldValue a b e event oldCover cover
    hEvent hCountWord (show c.cacheEnd ≤ lim.space by omega) (by omega)
    hSpace (by omega) hCover [((L.selectMailbox : ℕ) : ℤ)]
  let extra : List ℤ := [a,b,e,remaining,c.events,c.origin,L.cover,c.count,L.backup,L.selectMailbox]
  have hPrep := selectorHighOwnerCacheLightPrep_ends (d := d) (event := event)
    (takesAddr := L.takes) (base := c.base event) (fr := L.fr) (powDiv := L.powDiv)
    (tmp := L.remainder) (powers := L.powers) (mailbox := L.mail) (factors := L.factors)
    (table := L.divider) (count := c.count) (input := c.input) (width := c.width)
    (scan := c.scan) (events := c.events) (eligible := c.eligible) (margin := c.margin)
    (cap := c.cap) (depth := c.depth) (bits := c.bits) cover take
    hGather hCount hExp hSeed hMail hDiv hm hq hSeedBlock hZero hDepth hMod₀ hMod₁
    (by omega) (by omega) hEvent hTwo (Or.inr (by omega)) hData hDivTable (by omega)
    (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega) (Or.inl (by omega))
    hPower (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hWord hCap hBound hRank hRankBits
    hMax₀ hMax₁ hTable hWords hNext extra
  have hRun := selectorHighOwnerCacheRepeatLight_ends hProjection hPrep
  apply (selectorHighOwnerCacheRepeatLight_preserves hRun).mono le_rfl
  intro out ⟨⟨⟨hRet,hMailAt,hTake,hDigits,hFrame⟩,hLarge⟩,hLoc⟩
  refine ⟨hRet,?_,?_,hMailAt,hTake,hDigits,?_,hLoc⟩
  · simpa [args,SelectorHighOwnerCacheConfig.args,selectorHighOwnerCacheRepeatArgs,frame] using hLarge 25 (by omega)
  · simpa [args,SelectorHighOwnerCacheConfig.args,selectorHighOwnerCacheRepeatArgs,frame] using hLarge 30 (by omega)
  · intro z hz
    obtain ⟨hf',hr',hm',ht',hb',_⟩ := hProtect.2 z hz
    exact hFrame z hf' hr' hm' ht' hb'

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheTerm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The candidate-major scan counts exactly the hits in the sampler's
ordered candidate list. -/
theorem selectorHighOwnerEventHits_schedule {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (event : E) (schedule : List C) (fallback : C)
    (hNodup : schedule.Nodup) (hCap : cover event = false) :
    selectorHighOwnerEventHits
      (fun i => selectorHighSamplerEventTake cover hit event (schedule.getD i fallback)) schedule.length =
      schedule.countP (fun c => decide (hit event c)) := by
  rw [selectorHighOwnerEventHits_eq cover hit _ _ _ hCap,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hNodup.filter _),List.toFinset_filter]
  refine Finset.card_bij (fun i _ => schedule.getD i fallback) ?_ ?_ ?_
  · intro i hi
    have ⟨hIndex,hHit⟩ := Finset.mem_filter.mp hi
    have hI := Finset.mem_range.mp hIndex
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,by simpa using hHit⟩
    rw [List.getD_eq_getElem _ _ hI]
    exact List.getElem_mem _
  · intro i hi j hj hEq
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [List.getD_eq_getElem _ _ hi',List.getD_eq_getElem _ _ hj'] at hEq
    exact hNodup.getElem_inj_iff.mp hEq
  · intro c hc
    obtain ⟨hC,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hC)
    have hRead : schedule.getD i fallback = c := by
      rw [List.getD_eq_getElem _ _ hi,hEq]
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by rw [hRead]; exact of_decide_eq_true hh⟩,hRead⟩

/-- The initialized digit vector is the exact starting weight needed by the
raw cache builder. The builder's product is the conditioned integer term. -/
theorem selectorHighOwnerCacheSeed_product {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit] (event : E)
    (schedule : List C) (fallback : C) (hNodup : schedule.Nodup)
    (eligible margin cap bits depth width : ℕ)
    (hRate : margin ≤ eligible) (hDen : eligible ≤ 2^bits) (hDepth : 0 < depth)
    (hCapacity : cap+cap+(bits+1)*schedule.length < depth*width) :
    let take := selectorHighSamplerEventTake cover hit event
    let bound := selectorHighSamplerEventBound cover hit schedule eligible margin event
    let exp := cap-bound
    let digits := selectorHighOwnerSeedDigits width (exp/depth) (2^(exp%depth))
    let hitCount := selectorHighOwnerEventHits (fun i => take (schedule.getD i fallback)) schedule.length
    (if cover event then 0 else alignedUniformSampleBoundInteger eligible margin hitCount) = bound ∧
    digits.length = width ∧
    let product := radixDigitsValue (2^depth) digits *
      ((schedule.map take).map (fun x => eligible-margin+margin*x)).prod
    product = alignedSamplingIntegerTerm schedule.toFinset eligible margin cap cap (2^exp) take ∧
      product < (2^depth)^digits.length := by
  intro take bound exp digits hitCount
  have hWeightBound : 2^exp ≤ 2^cap := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have hFits : exp < width*depth := by
    have hc : exp ≤ cap := Nat.sub_le ..
    rw [Nat.mul_comm]
    omega
  have hLen : digits.length = width :=
    selectorHighOwnerSeedDigits_length ((Nat.div_lt_iff_lt_mul hDepth).mpr hFits)
  refine ⟨?_,hLen,?_⟩
  · unfold bound selectorHighSamplerEventBound
    cases hCov : cover event
    · have hEq := selectorHighOwnerEventHits_schedule cover hit event schedule fallback hNodup hCov
      simp [hitCount,take,hEq]
    · simp
  · have hValue : radixDigitsValue (2^depth) digits = 2^(cap-cap)*2^exp := by
      simpa using selectorHighOwnerSeedDigits_value (width := width) (exponent := exp) hDepth
    exact samplerCacheBuild_value_and_capacity eligible margin cap cap (2^exp) bits cap depth
      take schedule digits hNodup hRate hDen hWeightBound
      (fun c _ => by unfold take selectorHighSamplerEventTake; by_cases hh : hit event c <;> cases hc : cover event <;> simp [hh,hc])
      hValue (by rwa [hLen])

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheNativeRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.nativeTakes (c : SelectorHighOwnerCacheConfig)
    (take : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin c.count => take i.val)

def SelectorHighOwnerCacheConfig.nativeDigits (c : SelectorHighOwnerCacheConfig)
    (cover : Bool) (take : ℕ → ℕ) : List ℕ :=
  selectorHighOwnerSeedDigits c.width (c.exponent cover take/c.depth)
    (2^(c.exponent cover take%c.depth))

theorem selectorHighOwnerCacheNativeTakes_length (c : SelectorHighOwnerCacheConfig)
    (take : ℕ → ℕ) : (c.nativeTakes take).length = c.count := by
  simp [SelectorHighOwnerCacheConfig.nativeTakes]

theorem selectorHighOwnerCacheNativeTakes_get (c : SelectorHighOwnerCacheConfig)
    (take : ℕ → ℕ) {i : ℕ} (hi : i < (c.nativeTakes take).length) :
    (c.nativeTakes take)[i] = take i := by
  simp [SelectorHighOwnerCacheConfig.nativeTakes]

theorem selectorHighOwnerCacheNativeTakes_bound (c : SelectorHighOwnerCacheConfig)
    (take : ℕ → ℕ) (h : ∀ i < c.count, take i ≤ 2) :
    ∀ x ∈ c.nativeTakes take, x ≤ 2 := by
  intro x hx
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hx
  rw [← heq,selectorHighOwnerCacheNativeTakes_get]
  exact h i (by simpa only [selectorHighOwnerCacheNativeTakes_length] using hi)

/-- The executable takes/seed representation evaluates to the exact integer
term of the sampler, and the configured cache row has enough limb capacity. -/
theorem selectorHighOwnerCacheNativeSeed_product {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (event : E) (schedule : List C) (fallback : C)
    (hCount : c.count = schedule.length) (hNodup : schedule.Nodup)
    (hRate : c.margin ≤ c.eligible) (hDen : c.eligible ≤ 2^c.bits)
    (hDepth : 0 < c.depth)
    (hCapacity : c.cap+c.cap+(c.bits+1)*c.count < c.depth*c.width) :
    let f := selectorHighSamplerEventTake cover hit event
    let take := fun i => f (schedule.getD i fallback)
    let digits := c.nativeDigits (cover event) take
    let product := radixDigitsValue (2^c.depth) digits *
      ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod
    digits.length = c.width ∧
    product = alignedSamplingIntegerTerm schedule.toFinset c.eligible c.margin c.cap c.cap
      (2^(c.cap-selectorHighSamplerEventBound cover hit schedule c.eligible c.margin event)) f ∧
    product < (2^c.depth)^c.width := by
  intro f take digits product
  have hTakes : c.nativeTakes take = schedule.map f := by
    apply List.ext_getElem
    · simp only [selectorHighOwnerCacheNativeTakes_length,List.length_map,hCount]
    · intro i hi hj
      rw [selectorHighOwnerCacheNativeTakes_get c take hi,List.getElem_map]
      exact congrArg f (List.getD_eq_getElem _ _ (by simpa using hj))
  have h := selectorHighOwnerCacheSeed_product cover hit event schedule fallback hNodup
    c.eligible c.margin c.cap c.bits c.depth c.width hRate hDen hDepth (by rwa [← hCount])
  dsimp only at h
  obtain ⟨hEq,hLen,hValue,hFit⟩ := h
  have hDigits : digits = selectorHighOwnerSeedDigits c.width
      ((c.cap-selectorHighSamplerEventBound cover hit schedule c.eligible c.margin event)/c.depth)
      (2^((c.cap-selectorHighSamplerEventBound cover hit schedule c.eligible c.margin event)%c.depth)) := by
    dsimp only [digits,SelectorHighOwnerCacheConfig.nativeDigits,SelectorHighOwnerCacheConfig.exponent,
      SelectorHighOwnerCacheConfig.hits,take,f]
    rw [hCount,hEq]
  refine ⟨(congrArg List.length hDigits).trans hLen,?_,?_⟩
  · simpa only [product,hDigits,hTakes] using hValue
  · simpa only [product,hDigits,hTakes,hLen] using hFit

set_option maxHeartbeats 1000000 in
/-- Combine the canonical compiled initializer with protected native factor
multiplication, and return the completed cache row in the same execution. -/
theorem selectorHighOwnerCacheNativeRound_continue {w : ℕ} (S : Setting w)
    {st : State} {initial : ℤ → BitVec w}
    {d pos q t pGather pCount pExp pSeed pMail event : ℕ}
    (c : SelectorHighOwnerCacheConfig) (cover : Bool) (take : ℕ → ℕ)
    (before after : List EndStatement.Instr)
    (hEvent : event < c.events) (hArena : 81 ≤ c.origin)
    (hSpace : c.layout.fr ≤ S.lim.space)
    (hWord : (c.layout.fr : ℤ) < (2 : ℤ)^(w-1))
    (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w)
    (hTake : ∀ i < c.count, take i ≤ 2)
    (hDiv : ∀ x ∈ wordDivisionTable (2^c.depth) c.scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hLen : (c.nativeDigits cover take).length = c.width)
    (hDigit : ∀ x ∈ c.nativeDigits cover take, x < 2^c.depth)
    (hProduct : radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
      ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod <
      (2^c.depth)^c.width)
    (hLoc : 30 < S.F) (hCount : st.loc 25 = (event : ℤ)-c.events)
    (hBefore : before.length = pos+(selectorHighOwnerCacheRepeatLightBody
      pGather pCount pExp pSeed pMail).size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ after)
    (hStart : Start S d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      st pos q initial)
    (hLight : Ends S.lim S.P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      st (c.lightTime cover take) (fun out =>
      out.loc 0 = (c.layout.mail : ℤ) ∧
      out.loc 25 = (event : ℤ)-c.events ∧ out.loc 30 = (c.layout.backup : ℤ) ∧
      (∀ i : Fin 15, out.mem (c.layout.mail+i.val) =
        (selectorHighOwnerCacheMailboxWords c.layout.takes c.layout.factors c.layout.divider
          (c.base event) c.eligible c.margin c.depth c.scan c.width c.count)[i.val]'(by exact i.isLt)) ∧
      (∀ i < c.count, out.mem (c.layout.takes+i) = (take i : ℤ)) ∧
      (∀ i (hi : i < (c.nativeDigits cover take).length),
        out.mem (c.base event+i) = ((c.nativeDigits cover take)[i] : ℤ)) ∧
      (∀ z, c.keep event z → out.mem z = st.mem z))) :
    let remaining := (event : ℤ)-c.events
    let light := stepsPerStep S.disp*(c.lightTime cover take)
    let work := ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367
    ∃ (result : ℤ → BitVec w) (afterState : State) (output : List ℕ) (slack : ℕ),
      slack ≤ light ∧
      EndStatement.exec S.code (t+work+light) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      result cFP = wd w (cStack q) ∧ result (cPool 50) = wd w (50 : ℕ) ∧
      result cONE = wd w 1 ∧ result (cStack (q+25)) = wd w remaining ∧
      Framed S.toSizes {afterState with loc := Function.update afterState.loc 25 (remaining+1)} q
        (selectorHighOwnerCacheRepeatState q 25 remaining result) ∧
      output.length = c.width ∧ (∀ digit ∈ output, digit < 2^c.depth) ∧
      radixDigitsValue (2^c.depth) output = radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
        ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod ∧
      (∀ j (hj : j < output.length), result (((c.base event) : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ z : ℕ, c.keep event z → result z = initial z) := by
  intro remaining light work
  let L := c.layout
  let base := c.base event
  let takes := c.nativeTakes take
  let digits := c.nativeDigits cover take
  have hTL : takes.length = c.count := selectorHighOwnerCacheNativeTakes_length c take
  change digits.length = c.width at hLen
  have hLayout : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 ≤ L.factors ∧
      L.factors+c.count ≤ L.divider ∧ L.divider+c.scan ≤ L.backup ∧ L.backup+81 ≤ L.fr :=
    selectorHighOwnerCacheRoundLayout_fit c.cacheEnd c.events c.count c.bits c.depth c.scan
  obtain ⟨hc,hcs,hsd,hdp,hpt,htm,hmr,hrf,hfd,hdb,hbf⟩ := hLayout
  have hProtect := selectorHighOwnerCacheRoundLayout_protected (origin := c.origin) (candidates := c.count)
    (bits := c.bits) (depth := c.depth) (scan := c.scan) (width := c.width) hEvent
  change base+c.width ≤ c.cacheEnd ∧
    ∀ z, c.keep event z → z < L.fr ∧ z ≠ L.remainder ∧ Outside L.mail 15 z ∧
      Outside L.takes c.count z ∧ Outside base c.width z ∧ z < L.backup ∧
      Outside L.factors c.count z ∧ Outside L.divider c.scan z at hProtect
  have hb : c.origin ≤ base := Nat.le_add_right _ _
  have hEnd : base+digits.length ≤ c.cacheEnd := by rw [hLen]; exact hProtect.1
  change (L.fr : ℤ) < (2 : ℤ)^(w-1) at hWord
  change L.fr ≤ S.lim.space at hSpace
  have hRaw (z : ℕ) (hz : c.keep event z) (ha : 81 ≤ z) :
      (z : ℤ) < L.backup ∧
      ((z : ℤ) < L.factors ∨ L.factors+takes.length ≤ z) ∧
      ((z : ℤ) < L.divider ∨ L.divider+c.scan ≤ z) ∧
      ((z : ℤ) < base ∨ base+digits.length ≤ z) := by
    obtain ⟨_,_,_,_,hBase,hBk,hF,hD⟩ := hProtect.2 z hz
    rw [hTL,hLen]
    exact_mod_cast (show z < L.backup ∧
      (z < L.factors ∨ L.factors+c.count ≤ z) ∧
      (z < L.divider ∨ L.divider+c.scan ≤ z) ∧
      (z < base ∨ base+c.width ≤ z) from ⟨hBk,hF,hD,hBase⟩)
  have hWork := selectorHighOwnerCacheRepeatRound_continue S
    (localIdx := 0) (backupIdx := 30) (counterIdx := 25) (source := L.takes)
    (backup := L.backup) (mailbox := L.mail) (factors := L.factors)
    (table := L.divider) (base := base) (t := t)
    before after takes digits remaining hRate hDen hWidth
    (selectorHighOwnerCacheNativeTakes_bound c take hTake)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (by omega) (by omega) (by omega) hDiv
    (by omega) (by omega) (by omega) hLoc (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (c.keep event) (fun z hz => lt_of_lt_of_le (hProtect.2 z hz).1 hSpace) hRaw
    (by omega) hCount (by omega) (by omega) (by omega) hDigit
    (by rw [hLen]; exact hProduct) hBefore hCode hStart
    (hLight.mono le_rfl (by
      intro out ⟨hRet,hCnt,hBk,hMail,hTakes,hDigits,hFrame⟩
      refine ⟨⟨hFrame,hCnt.trans hCount.symm⟩,hBk,hRet,?_,?_,hDigits⟩
      · intro i
        have h := hMail i
        fin_cases i <;> simpa [selectorHighOwnerCacheMailboxWords,L,base,hLen,hTL] using h
      · intro j hj
        rw [selectorHighOwnerCacheNativeTakes_get c take hj]
        exact hTakes j (by simpa only [hTL] using hj)))
  simpa only [hTL,hLen,work,light] using hWork

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitReentry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- Limit raw scratch to cells above the Light heap. The signed heap after
cache multiplication is then bounded by the bounds of the completed
Light preparation and of the modified cache digits. -/
theorem selectorHighOwnerCacheSplitHeap_bounded {w : ℕ} (S : Setting w)
    {q base factors table backup : ℕ} {out : State} {mid result : ℤ → BitVec w}
    (digits : List ℕ) (hFrame : Framed S.toSizes out q mid) (hBound : out.Bounded S.lim)
    (hFactors : S.lim.space ≤ factors) (hTable : S.lim.space ≤ table)
    (hBackup : S.lim.space ≤ backup)
    (hDigits : ∀ k (hk : k < digits.length), (digits[k] : ℤ) ≤ S.lim.word)
    (hRead : ∀ k (hk : k < digits.length), result ((base : ℤ)+k) = BitVec.ofInt w digits[k])
    (hLo : ∀ z : ℕ, z < 81 → result z = mid z)
    (hHigh : ∀ z : ℤ, 81 ≤ z → z < backup → z < factors → z < table →
      (z < base ∨ (base : ℤ)+digits.length ≤ z) → result z = mid z) :
    ∀ z < S.lim.space, |(result (z : ℤ)).toInt| ≤ S.lim.word := by
  intro z hz
  by_cases h : base ≤ z ∧ z < base+digits.length
  · let k := z-base
    have hk : k < digits.length := by dsimp [k]; omega
    have hAddr : (z : ℤ) = base+k := by dsimp [k]; omega
    have hD := hDigits k hk
    have hAbs : |(digits[k] : ℤ)| ≤ S.lim.word := by simpa using hD
    rw [hAddr,hRead k hk,toInt_wd (S.toSizes.fits.inRange hAbs)]
    exact hAbs
  · have hEq : result z = mid z := by
      by_cases hSmall : z < 81
      · exact hLo z hSmall
      · exact hHigh z (by omega) (by omega) (by omega) (by omega)
          (by push Not at h; omega)
    rw [hEq,oracleBoundedRawHeap_initial hFrame hz (hBound.2 z)]
    exact hBound.2 z

/-- Reenter the same fixed compiled cache round after the raw branch, with
the countdown advanced and all other locally bounded values retained. -/
theorem selectorHighOwnerCacheSplitReentry_start {w : ℕ} (S : Setting w)
    {s : Stmt} {d pos q counterIdx : ℕ} {out : State} {result : ℤ → BitVec w}
    {remaining : ℤ}
    (hPrev : Framed S.toSizes {out with mem := fun i => (result i).toInt} q result)
    (hIdx : counterIdx < S.F) (hCnt : |remaining+1| ≤ S.lim.word)
    (hBound : ∀ i, |out.loc i| ≤ S.lim.word)
    (hMem : ∀ z < S.lim.space, |(result (z : ℤ)).toInt| ≤ S.lim.word)
    (hQ : 1 ≤ q) (hCode : CodeAt S.code pos (compileStmt S.toCodeLayout s pos))
    (hBelow : pos+s.size S.F ≤ S.disp) (hWidth : s.width ≤ S.F)
    (hRoom : q+S.F+(S.F+1)*(S.lim.depth-d) ≤ S.Q) :
    let native := selectorHighOwnerCacheRepeatState q counterIdx remaining result
    let next : State :=
      {loc := Function.update out.loc counterIdx (remaining+1), mem := oracleBoundedRawHeap S.lim native}
    Start S d s next pos q native := by
  intro native next
  have hFrame := selectorHighOwnerCacheRepeatState_framed
    (state := {out with mem := fun i => (result i).toInt}) (remaining := remaining) hPrev hIdx
  have hCanon : Framed S.toSizes
      {next with mem := fun i => (native i).toInt} q native := by
    have heq (i : ℕ) : (result (i : ℤ)).toInt = (native (i : ℤ)).toInt :=
      congrArg BitVec.toInt (selectorHighOwnerCacheRepeatState_heap hQ i).symm
    simpa only [next,heq] using hFrame
  apply oracleBoundedRawHeap_start S hCanon hCode hBelow hWidth hRoom
  · intro i
    by_cases hi : i = counterIdx
    · simpa [next,hi] using hCnt
    · simpa [next,Function.update_of_ne hi] using hBound i
  · intro i hi
    dsimp only [native]
    rw [selectorHighOwnerCacheRepeatState_heap hQ]
    exact hMem i hi

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitLight` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Keep the Light setup addresses; relocate only raw-only work areas past
the entire compiler heap. `fr` now marks the first free Light scratch cell. -/
def SelectorHighOwnerCacheConfig.splitLayout (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) : SelectorHighOwnerCacheRoundLayout :=
  { c.layout with
    fr := c.layout.remainder+1
    factors := space
    divider := space+c.count
    backup := space+c.count+c.scan }

def SelectorHighOwnerCacheConfig.splitArgs (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) (v0 a b e : ℤ) (oldEvent oldBase : ℕ)
    (oldCover : Bool) (remaining : ℤ) : List ℤ :=
  let L := c.splitLayout space
  selectorHighOwnerCacheRepeatArgs v0 c.count c.input c.events oldEvent L.takes oldCover
    c.cap c.margin c.eligible L.fr L.powDiv c.bits L.remainder c.depth c.width oldBase L.powers
    L.mail L.factors c.scan L.divider (2^c.depth) L.backup c.origin L.cover a b e remaining ++
    [((L.selectMailbox : ℕ) : ℤ)]

theorem selectorHighOwnerCacheSplitLayout_fit (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) :
    let L := c.splitLayout space
    c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
    L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
    L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
    space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup := by
  obtain ⟨a,b,e,f,g,h,i,_⟩ :=
    selectorHighOwnerCacheRoundLayout_fit c.cacheEnd c.events c.count c.bits c.depth c.scan
  exact ⟨a,b,e,f,g,h,i,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1100000 in
theorem selectorHighOwnerCacheSplitLight_ends {lim : Limits} {P : Program}
    {d pGather pCount pExp pSeed pMail pDiv pMod pQuot pSeedBlock pZero event V₀ V₁ oldEvent oldBase : ℕ}
    {μ : ℕ → ℤ} (c : SelectorHighOwnerCacheConfig) (oldCover cover : Bool)
    (oldValue a b e : ℤ) (take : ℕ → ℕ)
    (hGather : P[pGather]? = some selectorHighOwnerEventTakeGatherBody)
    (hCount : P[pCount]? = some selectorHighOwnerEventHitCountBody)
    (hExp : P[pExp]? = some (selectorHighOwnerEventExponentBody pDiv))
    (hSeed : P[pSeed]? = some (selectorHighOwnerEventCacheInitBody pDiv pSeedBlock))
    (hMail : P[pMail]? = some selectorHighOwnerCacheMailboxWriteBody)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeedBlock : P[pSeedBlock]? = some (selectorHighOwnerEventCacheSeedBody pZero))
    (hZero : P[pZero]? = some selectorHighOwnerZeroTemplateBody)
    (hDepth : d+2 < lim.depth) (hMod₀ : Emod.Pre lim c.eligible V₀ (c.splitLayout lim.space).fr)
    (hMod₁ : Emod.Pre lim c.depth V₁ (c.splitLayout lim.space).fr)
    (hRawWord : ((lim.space+c.count+c.scan : ℕ) : ℤ) ≤ lim.word)
    (hSource : c.input+2*(c.count*c.events) ≤ c.origin)
    (hEvent : event < c.events) (hTwo : 2 ≤ lim.word)
    (hData : ∀ i < c.count, μ (c.input+2*(i*c.events+event)+1) = (take i : ℤ) ∧ take i ≤ 2)
    (hDivTable : Seg μ (c.splitLayout lim.space).powDiv (powList 2 c.bits))
    (hPower : Seg μ (c.splitLayout lim.space).powers (powList 2 c.depth))
    (hCover : μ ((c.splitLayout lim.space).cover+event) = if cover then 1 else 0)
    (hCountWord : (c.count : ℤ) ≤ lim.word) (hWidthWord : (c.width : ℤ) ≤ lim.word)
    (hMarginWord : (c.margin : ℤ) ≤ lim.word)
    (hWord : ((2 : ℕ)^c.depth : ℤ) ≤ lim.word)
    (hCap : (c.cap : ℤ) ≤ lim.word)
    (hBound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap)
    (hRank : c.margin*c.hits take+(c.eligible-1) ≤ V₀)
    (hRankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits)
    (hMax₀ : (c.eligible : ℤ)*(2 : ℤ)^c.bits ≤ lim.word)
    (hMax₁ : (c.depth : ℤ)*(2 : ℤ)^c.bits ≤ lim.word)
    (hNext : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
      c.exponent cover take < c.width*c.depth) :
    let L := (c.splitLayout lim.space)
    let remaining := (event : ℤ)-c.events
    let digits := selectorHighOwnerSeedDigits c.width (c.exponent cover take/c.depth)
      (2^(c.exponent cover take%c.depth))
    let args := c.splitArgs lim.space oldValue a b e oldEvent oldBase oldCover remaining
    Ends lim P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      ⟨frame args,μ⟩ (c.lightTime cover take) (fun out =>
      out.loc 0 = (L.mail : ℤ) ∧ out.loc 25 = remaining ∧ out.loc 30 = (L.backup : ℤ) ∧
      (∀ i : Fin 15, out.mem (L.mail+i.val) =
        (selectorHighOwnerCacheMailboxWords L.takes L.factors L.divider (c.base event) c.eligible c.margin
          c.depth c.scan c.width c.count)[i.val]'(by exact i.isLt)) ∧
      (∀ i < c.count, out.mem (L.takes+i) = (take i : ℤ)) ∧
      (∀ i (hi : i < digits.length), out.mem (c.base event+i) = (digits[i] : ℤ)) ∧
      (∀ z, c.keep event z → out.mem z = μ z) ∧
      out.loc =
        frame (c.splitArgs lim.space L.mail (out.loc 22) (out.loc 23) (out.loc 24)
          event (c.base event) cover remaining)) := by
  intro L remaining digits args
  have hFit : L.fr ≤ lim.space := by have h := hMod₀.free; change L.fr+Nat.log 2 (V₀+1)+2 ≤ lim.space at h; omega
  have hSpace := hMod₀.space
  have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c lim.space
  obtain ⟨hc,hcs,hsd,hdp,hpt,htm,hmr,hrf,hf,hfd,hdb⟩ := hOrder
  have hNative := selectorHighOwnerCacheRoundLayout_protected (origin := c.origin) (candidates := c.count)
    (bits := c.bits) (depth := c.depth) (scan := c.scan) (width := c.width) hEvent
  have hEnd : c.base event+c.width ≤ c.cacheEnd := hNative.1
  have hProtect (z : ℕ) (hz : c.keep event z) :
      z < L.fr ∧ z ≠ L.remainder ∧ Outside L.mail 15 z ∧ Outside L.takes c.count z ∧
      Outside (c.base event) c.width z := by
    have hTake : z < L.takes := by
      change z < c.base event ∨ c.cacheEnd ≤ z ∧ z < L.takes at hz
      omega
    exact ⟨by omega,by omega,Or.inl (by omega),Or.inl hTake,(hNative.2 z hz).2.2.2.2.1⟩
  have hBackupWord : (L.backup : ℤ) ≤ lim.word := hRawWord
  have hOrigin : c.origin ≤ c.cacheEnd := Nat.le_add_right _ _
  have hEligible : (c.eligible : ℤ) ≤ lim.word := by have := hMod₀.word; omega
  have hTable : (L.divider : ℤ)+c.scan ≤ lim.word := by omega
  have hNegCount : |-(c.count : ℤ)| ≤ lim.word := by simpa using hCountWord
  have hNegWidth : |-(c.width : ℤ)| ≤ lim.word := by simpa using hWidthWord
  have hNegScan : |-(c.scan : ℤ)| ≤ lim.word := by simpa using (show (c.scan : ℤ) ≤ lim.word by omega)
  have hWords (z : ℤ) (hz : z ∈ selectorHighOwnerCacheMailboxWords L.takes L.factors L.divider
      (c.base event) c.eligible c.margin c.depth c.scan c.width c.count) : |z| ≤ lim.word := by
    simp only [selectorHighOwnerCacheMailboxWords,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [abs_le] <;> omega
  have hProjection := selectorHighOwnerCacheRepeatArgs_ends (d := d) (P := P)
    (count := c.count) (input := c.input) (oldEvent := oldEvent) (oldBase := oldBase)
    (takesAddr := L.takes) (cap := c.cap) (margin := c.margin) (eligible := c.eligible)
    (fr := L.fr) (powDiv := L.powDiv) (bits := c.bits) (tmp := L.remainder) (depth := c.depth)
    (width := c.width) (powers := L.powers) (mailbox := L.mail) (factors := L.factors)
    (scan := c.scan) (table := L.divider) (radix := 2^c.depth) (backup := L.backup)
    (cacheOrigin := c.origin) (coverBase := L.cover) oldValue a b e event oldCover cover
    hEvent hCountWord (show c.cacheEnd ≤ lim.space by omega) (by omega)
    hSpace (by omega) hCover [((L.selectMailbox : ℕ) : ℤ)]
  let extra : List ℤ := [a,b,e,remaining,c.events,c.origin,L.cover,c.count,L.backup,L.selectMailbox]
  have hPrep := selectorHighOwnerCacheLightPrep_ends (d := d) (event := event)
    (takesAddr := L.takes) (base := c.base event) (fr := L.fr) (powDiv := L.powDiv)
    (tmp := L.remainder) (powers := L.powers) (mailbox := L.mail) (factors := L.factors)
    (table := L.divider) (count := c.count) (input := c.input) (width := c.width)
    (scan := c.scan) (events := c.events) (eligible := c.eligible) (margin := c.margin)
    (cap := c.cap) (depth := c.depth) (bits := c.bits) cover take
    hGather hCount hExp hSeed hMail hDiv hm hq hSeedBlock hZero hDepth hMod₀ hMod₁
    (by omega) (by omega) hEvent hTwo (Or.inr (by omega)) hData hDivTable (by omega)
    (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega) (Or.inl (by omega))
    hPower (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hWord hCap hBound hRank hRankBits
    hMax₀ hMax₁ hTable hWords hNext extra
  have hRun := selectorHighOwnerCacheRepeatLight_ends hProjection hPrep.keeping
  apply (selectorHighOwnerCacheRepeatLight_preserves hRun).mono le_rfl
  intro out ⟨⟨⟨⟨hRet,hMailAt,hTake,hDigits,hFrame⟩,hKeep⟩,hLarge⟩,hLoc⟩
  have h3 := hKeep 3 (by simp [selectorHighOwnerCacheLightPrepBody])
  have h5 := hKeep 5 (by simp [selectorHighOwnerCacheLightPrepBody])
  have h15 := hKeep 15 (by simp [selectorHighOwnerCacheLightPrepBody])
  refine ⟨hRet,?_,?_,hMailAt,hTake,hDigits,?_,?_⟩
  · simpa [args,SelectorHighOwnerCacheConfig.splitArgs,selectorHighOwnerCacheRepeatArgs,frame] using hLarge 25 (by omega)
  · simpa [args,SelectorHighOwnerCacheConfig.splitArgs,selectorHighOwnerCacheRepeatArgs,frame] using hLarge 30 (by omega)
  · intro z hz
    obtain ⟨hf',hr',hm',ht',hb'⟩ := hProtect z hz
    exact hFrame z hf' hr' hm' ht' hb'

  · funext i
    by_cases hi : i < 32
    · interval_cases i <;>
        first
        | exact hRet
        | exact h3
        | exact h5
        | exact h15
        | rfl
        | exact hLoc _ (by decide)
    · have hout := hLoc i (by simp; omega)
      have zeros (v a b e : ℤ) (oldEvent oldBase : ℕ) (oldCover : Bool) :
          frame (c.splitArgs lim.space v a b e oldEvent oldBase oldCover remaining) i = 0 := by
        unfold frame
        rw [List.getD_eq_default]
        simpa [SelectorHighOwnerCacheConfig.splitArgs,selectorHighOwnerCacheRepeatArgs] using Nat.le_of_not_gt hi
      rw [hout,zeros]
      exact zeros oldValue a b e oldEvent oldBase oldCover

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 1000000 in
/-- Combine the split-arena compiled initializer with protected native factor
multiplication, and return the completed cache row in the same execution. -/
theorem selectorHighOwnerCacheSplitRound_continue {w : ℕ} (S : Setting w)
    {st : State} {initial : ℤ → BitVec w}
    {d pos q t pGather pCount pExp pSeed pMail event : ℕ}
    (c : SelectorHighOwnerCacheConfig) (cover : Bool) (take : ℕ → ℕ)
    (before after : List EndStatement.Instr)
    (hEvent : event < c.events) (hArena : 81 ≤ c.origin)
    (hSpace : (c.splitLayout S.lim.space).fr ≤ S.lim.space)
    (hWord : ((c.splitLayout S.lim.space).backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hRadixWord : ((2 : ℕ)^c.depth : ℤ) ≤ S.lim.word) (hQ : 1 ≤ q)
    (hNextCount : |(event : ℤ)-c.events+1| ≤ S.lim.word)
    (Q : State → Prop)
    (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w)
    (hTake : ∀ i < c.count, take i ≤ 2)
    (hDiv : ∀ x ∈ wordDivisionTable (2^c.depth) c.scan, (x : ℤ) < (2 : ℤ)^(w-1))
    (hLen : (c.nativeDigits cover take).length = c.width)
    (hDigit : ∀ x ∈ c.nativeDigits cover take, x < 2^c.depth)
    (hProduct : radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
      ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod <
      (2^c.depth)^c.width)
    (hLoc : 30 < S.F) (hCount : st.loc 25 = (event : ℤ)-c.events)
    (hBefore : before.length = pos+(selectorHighOwnerCacheRepeatLightBody
      pGather pCount pExp pSeed pMail).size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ after)
    (hStart : Start S d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      st pos q initial)
    (hLight : Ends S.lim S.P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      st (c.lightTime cover take) (fun out =>
      out.loc 0 = ((c.splitLayout S.lim.space).mail : ℤ) ∧
      out.loc 25 = (event : ℤ)-c.events ∧ out.loc 30 = ((c.splitLayout S.lim.space).backup : ℤ) ∧
      (∀ i : Fin 15, out.mem ((c.splitLayout S.lim.space).mail+i.val) =
        (selectorHighOwnerCacheMailboxWords (c.splitLayout S.lim.space).takes (c.splitLayout S.lim.space).factors (c.splitLayout S.lim.space).divider
          (c.base event) c.eligible c.margin c.depth c.scan c.width c.count)[i.val]'(by exact i.isLt)) ∧
      (∀ i < c.count, out.mem ((c.splitLayout S.lim.space).takes+i) = (take i : ℤ)) ∧
      (∀ i (hi : i < (c.nativeDigits cover take).length),
        out.mem (c.base event+i) = ((c.nativeDigits cover take)[i] : ℤ)) ∧
      (∀ z, c.keep event z → out.mem z = st.mem z) ∧ Q out)) :
    let remaining := (event : ℤ)-c.events
    let light := stepsPerStep S.disp*(c.lightTime cover take)
    let work := ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367
    ∃ (result : ℤ → BitVec w) (afterState : State) (output : List ℕ) (slack : ℕ),
      slack ≤ light ∧
      EndStatement.exec S.code (t+work+light) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      result cFP = wd w (cStack q) ∧ result (cPool 50) = wd w (50 : ℕ) ∧
      result cONE = wd w 1 ∧ result (cStack (q+25)) = wd w remaining ∧
      (let native := selectorHighOwnerCacheRepeatState q 25 remaining result
       let next : State := ⟨Function.update afterState.loc 25 (remaining+1), oracleBoundedRawHeap S.lim native⟩
       Start S d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail) next pos q native) ∧
      Q afterState ∧
      output.length = c.width ∧ (∀ digit ∈ output, digit < 2^c.depth) ∧
      radixDigitsValue (2^c.depth) output = radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
        ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod ∧
      (∀ j (hj : j < output.length), result (((c.base event) : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ z : ℕ, c.keep event z → result z = initial z) := by
  intro remaining light work
  let L := (c.splitLayout S.lim.space)
  let base := c.base event
  let takes := c.nativeTakes take
  let digits := c.nativeDigits cover take
  have hTL : takes.length = c.count := selectorHighOwnerCacheNativeTakes_length c take
  change digits.length = c.width at hLen
  have hLayout : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      S.lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c S.lim.space
  obtain ⟨hc,hcs,hsd,hdp,hpt,htm,hmr,hrf,hf,hfd,hdb⟩ := hLayout
  have hProtect := selectorHighOwnerCacheRoundLayout_protected (origin := c.origin) (candidates := c.count)
    (bits := c.bits) (depth := c.depth) (scan := c.scan) (width := c.width) hEvent
  have hBase : base+c.width ≤ c.cacheEnd := hProtect.1
  have hKeep (z : ℕ) (hz : c.keep event z) :
      z < L.takes ∧ Outside base c.width z := by
    have hB : Outside base c.width z := (hProtect.2 z hz).2.2.2.2.1
    change z < base ∨ c.cacheEnd ≤ z ∧ z < L.takes at hz
    exact ⟨by omega,hB⟩
  have hb : c.origin ≤ base := Nat.le_add_right _ _
  have hEnd : base+digits.length ≤ c.cacheEnd := by rw [hLen]; exact hProtect.1
  change (L.backup : ℤ)+81 < (2 : ℤ)^(w-1) at hWord
  change L.fr ≤ S.lim.space at hSpace
  have hAddr : 2*25 ≤ S.disp :=
    (Nat.mul_le_mul_left 2 (show 25 ≤ S.F+1 by omega)).trans S.offsets_le
  let Post (out : State) := Q out ∧ out.Bounded S.lim ∧ out.loc 25 = remaining ∧
    ∀ z, c.keep event z → out.mem z = st.mem z
  have hInit : Ends S.lim S.P d (selectorHighOwnerCacheRepeatLightBody pGather pCount pExp pSeed pMail)
      st (c.lightTime cover take) (fun out =>
        Post out ∧ out.loc 30 = (L.backup : ℤ) ∧ out.loc 0 = (L.mail : ℤ) ∧
        (∀ i : Fin 15, out.mem (L.mail+i.val) =
          (selectorHighOwnerCacheMailboxWords L.takes L.factors L.divider base c.eligible c.margin
            c.depth c.scan digits.length takes.length)[i.val]'(by exact i.isLt)) ∧
        (∀ j (hj : j < takes.length), out.mem (L.takes+j) = (takes[j] : ℤ)) ∧
        ∀ j (hj : j < digits.length), out.mem (base+j) = (digits[j] : ℤ)) := by
    obtain ⟨out,k,hExec,hk,hRet,hCnt,hBk,hMail,hTakes,hDigits,hFrame,hQ⟩ := hLight
    refine ⟨out,k,hExec,hk,⟨hQ,hExec.bounded hStart.bounded,hCnt,hFrame⟩,hBk,hRet,?_,?_,hDigits⟩
    · intro i
      have h := hMail i
      fin_cases i <;> simpa [selectorHighOwnerCacheMailboxWords,L,base,hLen,hTL] using h
    · intro j hj
      rw [selectorHighOwnerCacheNativeTakes_get c take hj]
      exact hTakes j (by simpa only [hTL] using hj)
  obtain ⟨result,mid,out,output,slack,hSlack,hMid,⟨hQOut,hBound,hCnt,hFrame⟩,hAfter,hExec,
      hOutLen,hOutDigits,hValue,hRead,hLo,hNeg,hHigh⟩ :=
    selectorHighOwnerCacheProtectedCompiled_continue S
      (localIdx := 0) (backupIdx := 30) (source := L.takes)
      (backup := L.backup) (mailbox := L.mail) (factors := L.factors)
      (table := L.divider) (base := base) (t := t)
      before after takes digits hRate hDen hWidth
      (selectorHighOwnerCacheNativeTakes_bound c take hTake)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (by omega) hDiv
      (by omega) (by omega) (by omega) hLoc (by omega) hWord
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      Post (by omega) (by omega) (by omega) hDigit
      (by rw [hLen]; exact hProduct) hBefore hCode hStart hInit
  have hMem := selectorHighOwnerCacheSplitHeap_bounded S output hMid hBound
    (by omega : S.lim.space ≤ L.factors) (by omega : S.lim.space ≤ L.divider)
    (by omega : S.lim.space ≤ L.backup)
    (fun i hi => (Int.ofNat_le.mpr (hOutDigits output[i] (List.getElem_mem hi)).le).trans hRadixWord)
    hRead hLo (fun z hz hb hf ht hx => hHigh z hz hb (Or.inl hf) (Or.inl ht) (by simpa only [hOutLen] using hx))
  have hReentry := selectorHighOwnerCacheSplitReentry_start S hAfter
    (show 25 < S.F by omega) hNextCount hBound.1 hMem hQ hStart.codeAt hStart.below hStart.width hStart.room
  refine ⟨result,out,output,slack,hSlack,?_,hAfter.rel.fp,hAfter.rel.pool _ hAddr,hAfter.rel.one,?_,
    hReentry,hQOut,hOutLen.trans hLen,hOutDigits,hValue,hRead,?_⟩
  · simpa only [light,work,hLen,hTL] using hExec
  · exact (hAfter.rel.loc 25 (by omega)).trans (congrArg _ hCnt)
  · intro z hz
    have hz' := hKeep z hz
    have hSame : result z = mid z := by
      by_cases hSmall : z < 81
      · exact hLo z hSmall
      · exact hHigh z (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by
          rw [hLen]
          exact_mod_cast hz'.2)
    exact hSame.trans ((hMid.rel.mem z (by omega)).trans
      ((congrArg (wd w) (hFrame z hz)).trans (hStart.rel.mem z (by omega)).symm))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheNativeEvents` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- The sampler event list uses the very same contiguous cache addresses as
the native initializer. The digits are supplied by the executed cache loop. -/
def SelectorHighOwnerCacheConfig.nativeEvents {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (events : List E) (schedule : List C) : List (SamplerCacheEvent C) :=
  List.ofFn fun i : Fin events.length =>
    { base := c.base i.val
      digits := []
      weight := 2^(c.cap-selectorHighSamplerEventBound cover hit schedule c.eligible c.margin events[i])
      take := selectorHighSamplerEventTake cover hit events[i] }

theorem selectorHighOwnerCacheNativeEvents_length {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (events : List E) (schedule : List C) :
    (c.nativeEvents cover hit events schedule).length = events.length := by
  simp [SelectorHighOwnerCacheConfig.nativeEvents]

theorem selectorHighOwnerCacheNativeBase_previous (c : SelectorHighOwnerCacheConfig)
    {j i k : ℕ} (hj : j < i) (hk : k < c.width) :
    c.keep i (c.base j+k) := by
  have hMul := Nat.mul_le_mul_right c.width (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hMul
  exact Or.inl (by simp only [SelectorHighOwnerCacheConfig.base]; omega)

/-- A single concrete raw row certificate has precisely the cache-value and
previous-row frame facts used by the repeated selector composition. -/
theorem selectorHighOwnerCacheNativeEvent_correct {w : ℕ} {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (events : List E) (schedule : List C) (fallback : C) (i : Fin events.length)
    {before after : ℤ → BitVec w} {output : List ℕ}
    (hCount : c.count = schedule.length) (hNodup : schedule.Nodup)
    (hRate : c.margin ≤ c.eligible) (hDen : c.eligible ≤ 2^c.bits)
    (hDepth : 0 < c.depth) (hCapacity : c.cap+c.cap+(c.bits+1)*c.count < c.depth*c.width)
    (hValue : let take := fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k fallback)
      radixDigitsValue (2^c.depth) output = radixDigitsValue (2^c.depth) (c.nativeDigits (cover events[i]) take) *
        ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod)
    (hRead : ∀ k (hk : k < output.length), after (((c.base i.val) : ℤ)+k) = BitVec.ofInt w output[k])
    (hFrame : ∀ z : ℕ, c.keep i.val z → after z = before z) :
    let native := c.nativeEvents cover hit events schedule
    let e := native[i.val]'(by simpa only [native,selectorHighOwnerCacheNativeEvents_length] using i.isLt)
    radixDigitsValue (2^c.depth) output =
      alignedSamplingIntegerTerm schedule.toFinset c.eligible c.margin c.cap c.cap e.weight e.take ∧
    e.read after output.reverse ∧
    ∀ j (hj : j < native.length), j < i.val → ∀ k < c.width,
      after (native[j].base+k) = before (native[j].base+k) := by
  intro native e
  have hExact := (selectorHighOwnerCacheNativeSeed_product c cover hit events[i] schedule fallback
    hCount hNodup hRate hDen hDepth hCapacity).2.1
  refine ⟨?_,?_,?_⟩
  · simpa only [e,native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn] using
      hValue.trans hExact
  · apply selectorHighOwnerCacheRead_reverse
    intro k hk
    simpa only [e,native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn] using hRead k hk
  · intro j hj hji k hk
    simpa only [native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn,Nat.cast_add] using
      hFrame (c.base j+k) (selectorHighOwnerCacheNativeBase_previous c hji hk)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitABI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler

structure SelectorHighOwnerCacheProcedures where
  gather : ℕ
  count : ℕ
  exponent : ℕ
  seed : ℕ
  mailbox : ℕ
  divmod : ℕ
  emod : ℕ
  quotient : ℕ
  seedBlock : ℕ
  zero : ℕ

def SelectorHighOwnerCacheProcedures.round (p : SelectorHighOwnerCacheProcedures) : Stmt :=
  selectorHighOwnerCacheRepeatLightBody p.gather p.count p.exponent p.seed p.mailbox

structure SelectorHighOwnerCacheProcedures.Ready (p : SelectorHighOwnerCacheProcedures)
    (P : Program) : Prop where
  gather : P[p.gather]? = some selectorHighOwnerEventTakeGatherBody
  count : P[p.count]? = some selectorHighOwnerEventHitCountBody
  exponent : P[p.exponent]? = some (selectorHighOwnerEventExponentBody p.divmod)
  seed : P[p.seed]? = some (selectorHighOwnerEventCacheInitBody p.divmod p.seedBlock)
  mailbox : P[p.mailbox]? = some selectorHighOwnerCacheMailboxWriteBody
  divmod : P[p.divmod]? = some (selectorNatDivmodBody p.emod p.quotient)
  emod : P[p.emod]? = some emodBody
  quotient : P[p.quotient]? = some exactQuotientBody
  seedBlock : P[p.seedBlock]? = some (selectorHighOwnerEventCacheSeedBody p.zero)
  zero : P[p.zero]? = some selectorHighOwnerZeroTemplateBody

/-- Exactly the local arguments recorded between rounds, including arbitrary
values in the four result/work registers. -/
def SelectorHighOwnerCacheConfig.SplitFrame (c : SelectorHighOwnerCacheConfig)
    (space event : ℕ) (st : State) : Prop :=
  ∃ oldEvent oldBase : ℕ, ∃ oldCover : Bool,
    st.loc = frame (c.splitArgs space (st.loc 0) (st.loc 22) (st.loc 23) (st.loc 24)
      oldEvent oldBase oldCover ((event : ℤ)-c.events))

theorem selectorHighOwnerCacheSplitFrame_count
    {c : SelectorHighOwnerCacheConfig} {space event : ℕ} {st : State}
    (h : c.SplitFrame space event st) : st.loc 25 = (event : ℤ)-c.events := by
  obtain ⟨oldEvent,oldBase,oldCover,hh⟩ := h
  exact congrFun hh 25

theorem selectorHighOwnerCacheSplitFrame_mailbox
    {c : SelectorHighOwnerCacheConfig} {space event : ℕ} {st : State}
    (h : c.SplitFrame space event st) : st.loc 31 = ((c.splitLayout space).selectMailbox : ℤ) := by
  obtain ⟨oldEvent,oldBase,oldCover,hh⟩ := h
  exact congrFun hh 31

theorem selectorHighOwnerCacheSplitFrame_next
    {c : SelectorHighOwnerCacheConfig} {space event : ℕ} {st : State} {cover : Bool}
    (hLoc : st.loc = frame (c.splitArgs space (c.splitLayout space).mail (st.loc 22)
      (st.loc 23) (st.loc 24) event (c.base event) cover ((event : ℤ)-c.events)))
    (μ : ℕ → ℤ) :
    c.SplitFrame space (event+1)
      ⟨Function.update st.loc 25 ((event : ℤ)-c.events+1),μ⟩ := by
  refine ⟨event,c.base event,cover,?_⟩
  have hRet : st.loc 0 = ((c.splitLayout space).mail : ℤ) := congrFun hLoc 0
  funext i
  by_cases hi : i < 32
  · interval_cases i <;>
      first
      | simp [Function.update_self, frame,SelectorHighOwnerCacheConfig.splitArgs,
          selectorHighOwnerCacheRepeatArgs,Nat.cast_add] <;> omega
      | exact congrFun hLoc _
  · have hn (v a b e : ℤ) (remaining : ℤ) :
      frame (c.splitArgs space v a b e event (c.base event) cover remaining) i = 0 := by
      unfold frame
      rw [List.getD_eq_default]
      simpa [SelectorHighOwnerCacheConfig.splitArgs,selectorHighOwnerCacheRepeatArgs] using Nat.le_of_not_gt hi
    have ho : st.loc i = 0 := (congrFun hLoc i).trans (hn ..)
    simp only [Function.update_of_ne (show i ≠ 25 by omega),ho,hn]

/-- The cache seeds' sole nonzero limb, and hence every initialized digit,
fits in a single radix word. -/
theorem selectorHighOwnerCacheNativeDigits_bound (c : SelectorHighOwnerCacheConfig)
    (cover : Bool) (take : ℕ → ℕ) (hd : 0 < c.depth) :
    ∀ x ∈ c.nativeDigits cover take, x < 2^c.depth := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  unfold SelectorHighOwnerCacheConfig.nativeDigits at hi ⊢
  rw [selectorHighOwnerSeedDigits_get]
  split
  · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hd)
  · positivity

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

structure SelectorHighOwnerCacheConfig.LightReady (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (d V₀ V₁ : ℕ) : Prop where
  depthFit : d+2 < lim.depth
  modBound : Emod.Pre lim c.eligible V₀ (c.splitLayout lim.space).fr
  modExponent : Emod.Pre lim c.depth V₁ (c.splitLayout lim.space).fr
  rawWord : ((lim.space+c.count+c.scan : ℕ) : ℤ) ≤ lim.word
  source : c.input+2*(c.count*c.events) ≤ c.origin
  two : 2 ≤ lim.word
  countWord : (c.count : ℤ) ≤ lim.word
  widthWord : (c.width : ℤ) ≤ lim.word
  marginWord : (c.margin : ℤ) ≤ lim.word
  radixWord : ((2 : ℕ)^c.depth : ℤ) ≤ lim.word
  capWord : (c.cap : ℤ) ≤ lim.word
  maxBound : (c.eligible : ℤ)*(2 : ℤ)^c.bits ≤ lim.word
  maxExponent : (c.depth : ℤ)*(2 : ℤ)^c.bits ≤ lim.word

structure SelectorHighOwnerCacheConfig.LightEvent (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (V₀ V₁ event : ℕ) (cover : Bool) (take : ℕ → ℕ) (μ : ℕ → ℤ) : Prop where
  data : ∀ i < c.count, μ (c.input+2*(i*c.events+event)+1) = (take i : ℤ) ∧ take i ≤ 2
  divTable : Seg μ (c.splitLayout lim.space).powDiv (powList 2 c.bits)
  powers : Seg μ (c.splitLayout lim.space).powers (powList 2 c.depth)
  coverCell : μ ((c.splitLayout lim.space).cover+event) = if cover then 1 else 0
  bound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap
  rank : c.margin*c.hits take+(c.eligible-1) ≤ V₀
  rankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits
  exponent : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
      c.exponent cover take < c.width*c.depth

def SelectorHighOwnerCacheConfig.splitStepFuel (c : SelectorHighOwnerCacheConfig)
    (disp : ℕ) (cover : Bool) (take : ℕ → ℕ) : ℕ :=
  ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367+
    stepsPerStep disp*(c.lightTime cover take)

set_option maxHeartbeats 800000 in
/-- A complete fixed cache round executes the genuine Light initializer,
builds the exact radix cache entry, and preserves the compiler start
invariant for the next iteration. -/
theorem selectorHighOwnerCacheSplitStep_continue {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) (p : SelectorHighOwnerCacheProcedures)
    {st : State} {initial : ℤ → BitVec w} {d pos q t event V₀ V₁ : ℕ}
    (cover : Bool) (take : ℕ → ℕ) (before after : List EndStatement.Instr)
    (hProc : p.Ready S.P) (hReady : c.LightReady S.lim d V₀ V₁)
    (hEventInput : c.LightEvent S.lim V₀ V₁ event cover take st.mem)
    (hFrame : c.SplitFrame S.lim.space event st)
    (hEvent : event < c.events) (hArena : 81 ≤ c.origin)
    (hRawSpace : ((c.splitLayout S.lim.space).backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hDepth : 0 < c.depth)
    (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w)
    (hQ : 1 ≤ q) (hNext : |(event : ℤ)-c.events+1| ≤ S.lim.word)
    (hLen : (c.nativeDigits cover take).length = c.width)
    (hProduct : radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
      ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod <
      (2^c.depth)^c.width)
    (hLoc : 30 < S.F) (hBefore : before.length = pos+p.round.size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ after)
    (hStart : Start S d p.round st pos q initial) :
    let remaining := (event : ℤ)-c.events
    let fuel := c.splitStepFuel S.disp cover take
    ∃ (result : ℤ → BitVec w) (output : List ℕ) (slack : ℕ),
      slack ≤ fuel ∧
      EndStatement.exec S.code (t+fuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      result cFP = wd w (cStack q) ∧ result (cPool 50) = wd w (50 : ℕ) ∧
      result cONE = wd w 1 ∧ result (cStack (q+25)) = wd w remaining ∧
      (let native := selectorHighOwnerCacheRepeatState q 25 remaining result
       ∃ st', Start S d p.round st' pos q native ∧ c.SplitFrame S.lim.space (event+1) st') ∧
      output.length = c.width ∧ (∀ digit ∈ output, digit < 2^c.depth) ∧
      radixDigitsValue (2^c.depth) output = radixDigitsValue (2^c.depth) (c.nativeDigits cover take) *
        ((c.nativeTakes take).map (fun x => c.eligible-c.margin+c.margin*x)).prod ∧
      (∀ j (hj : j < output.length), result (((c.base event) : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ z : ℕ, c.keep event z → result z = initial z) := by
  intro remaining fuel
  let L := c.splitLayout S.lim.space
  have hDiv : ∀ x ∈ wordDivisionTable (2^c.depth) c.scan, (x : ℤ) < (2 : ℤ)^(w-1) := by
    intro x hx
    have hX := wordDivisionTable_le_largest hx
    have hPow : x ≤ 2^(c.depth+(c.scan-1)) := by rwa [Nat.pow_add]
    have hLt : c.depth+(c.scan-1) < w-1 := by
      have hDenPos : 0 < c.eligible := by omega
      have hScan : 0 < c.scan := by
        by_contra! hh
        simp [show c.scan = 0 by omega] at hDen
        omega
      omega
    exact_mod_cast hPow.trans_lt (Nat.pow_lt_pow_right (by decide) hLt)
  have hFit : L.fr ≤ S.lim.space := by
    have hFree := hReady.modBound.free
    change L.fr+Nat.log 2 (V₀+1)+2 ≤ S.lim.space at hFree
    omega
  obtain ⟨oldEvent,oldBase,oldCover,hArgs⟩ := hFrame
  have hCount : st.loc 25 = remaining := congrFun hArgs 25
  have hLight := selectorHighOwnerCacheSplitLight_ends (d := d) (oldEvent := oldEvent) (oldBase := oldBase) c oldCover cover
    (st.loc 0) (st.loc 22) (st.loc 23) (st.loc 24) take
    hProc.gather hProc.count hProc.exponent hProc.seed hProc.mailbox hProc.divmod
    hProc.emod hProc.quotient hProc.seedBlock hProc.zero hReady.depthFit hReady.modBound
    hReady.modExponent hReady.rawWord hReady.source hEvent hReady.two hEventInput.data
    hEventInput.divTable hEventInput.powers hEventInput.coverCell hReady.countWord
    hReady.widthWord hReady.marginWord hReady.radixWord hReady.capWord hEventInput.bound
    hEventInput.rank hEventInput.rankBits hReady.maxBound hReady.maxExponent hEventInput.exponent
  let Q (out : State) := out.loc =
    frame (c.splitArgs S.lim.space L.mail (out.loc 22) (out.loc 23) (out.loc 24)
      event (c.base event) cover remaining)
  have hState : st = ⟨frame (c.splitArgs S.lim.space (st.loc 0) (st.loc 22) (st.loc 23) (st.loc 24)
      oldEvent oldBase oldCover remaining),st.mem⟩ := by
    cases st
    exact congrArg (fun loc => State.mk loc _) hArgs
  have hLight' := cast (congrArg (fun x => Ends S.lim S.P d p.round x (c.lightTime cover take) _)
    hState.symm) hLight
  obtain ⟨result,out,output,slack,hSlack,hExec,hFP,hPool,hOne,hCounter,hStart',hPost,
      hOutLen,hOutDigits,hValue,hRead,hKeep⟩ :=
    selectorHighOwnerCacheSplitRound_continue S (t := t) c cover take before after hEvent hArena
      hFit hRawSpace hReady.radixWord hQ hNext Q hRate hDen hWidth
      (fun i hi => (hEventInput.data i hi).2) hDiv hLen
      (selectorHighOwnerCacheNativeDigits_bound c cover take hDepth) hProduct
      hLoc hCount hBefore hCode hStart hLight'
  refine ⟨result,output,slack,?_,?_,hFP,hPool,hOne,hCounter,?_,hOutLen,hOutDigits,hValue,hRead,hKeep⟩
  · unfold fuel SelectorHighOwnerCacheConfig.splitStepFuel; omega
  · simpa only [fuel,SelectorHighOwnerCacheConfig.splitStepFuel,Nat.add_assoc] using hExec
  · exact ⟨_,hStart',selectorHighOwnerCacheSplitFrame_next hPost _⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.static (c : SelectorHighOwnerCacheConfig) (z : ℕ) : Prop :=
  z < c.origin ∨ c.cacheEnd ≤ z ∧ z < c.layout.takes

theorem selectorHighOwnerCacheStatic_keep (c : SelectorHighOwnerCacheConfig)
    {i z : ℕ} (hz : c.static z) : c.keep i z := by
  rcases hz with hz | hz
  · exact Or.inl (hz.trans_le (Nat.le_add_right _ _))
  · exact Or.inr hz

def SelectorHighOwnerCacheConfig.SplitControl {w : ℕ} (c : SelectorHighOwnerCacheConfig)
    (S : Setting w) (p : SelectorHighOwnerCacheProcedures) (d pos q : ℕ)
    (reference : ℤ → BitVec w) (event : ℕ) (m : ℤ → BitVec w) : Prop :=
  (∃ st, Start S d p.round st pos q m ∧ c.SplitFrame S.lim.space event st) ∧
  ∀ z : ℕ, c.static z → m z = reference z

theorem selectorHighOwnerCacheProtected_length (backup mailbox pc : ℕ) :
    (selectorHighOwnerCacheProtected backup mailbox pc).length = 419 := by
  have hSave (rs : List ℤ) : (oracleSaveHeapCells rs).length = 2*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [oracleSaveHeapCells,ih]; omega
  have hRestore (rs : List ℤ) : (oracleRestoreHeapCells rs).length = 2*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [oracleRestoreHeapCells,ih]; omega
  simp [selectorHighOwnerCacheProtected,selectorHighOwnerCacheBackupLoad,oracleProtectHeap,
    oracleBorrowedCells_length,selectorHighOwnerCacheRawCore_length,hSave,hRestore]

set_option maxHeartbeats 800000 in
/-- Supplies the fixed-loop callback with an actual executable cache round,
and retains the immutable words the final raw selection call consumes. -/
theorem selectorHighOwnerCacheSplitLoop_step {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) (p : SelectorHighOwnerCacheProcedures)
    {C E : Type*} [DecidableEq C] (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (events : List E) (schedule : List C) (fallback : C)
    {d pos q t V₀ V₁ : ℕ} (i : Fin events.length)
    (before after : List EndStatement.Instr) (reference initial : ℤ → BitVec w)
    (hProc : p.Ready S.P) (hReady : c.LightReady S.lim d V₀ V₁)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hNodup : schedule.Nodup) (hArena : 81 ≤ c.origin)
    (hRawSpace : ((c.splitLayout S.lim.space).backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hDepth : 0 < c.depth)
    (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w) (hBits : c.eligible ≤ 2^c.bits)
    (hCapacity : c.cap+c.cap+(c.bits+1)*c.count < c.depth*c.width)
    (hQ : 1 ≤ q) (hEventWord : (c.events : ℤ) ≤ S.lim.word)
    (hLoc : 30 < S.F) (hBefore : before.length = pos+p.round.size S.F)
    (hCode : S.code = before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ after)
    (hState : c.SplitControl S p d pos q reference i.val initial)
    (hEventInput : ∀ st, Start S d p.round st pos q initial →
      (∀ z : ℕ, c.static z → initial z = reference z) →
      c.LightEvent S.lim V₀ V₁ i.val (cover events[i])
        (fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k fallback)) st.mem) :
    let native := c.nativeEvents cover hit events schedule
    let e := native[i.val]'(by simpa only [native,selectorHighOwnerCacheNativeEvents_length] using i.isLt)
    let take := fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k fallback)
    let fuel := c.splitStepFuel S.disp (cover events[i]) take
    ∃ (result : ℤ → BitVec w) (slack : ℕ) (output : List ℕ),
      slack ≤ fuel ∧
      EndStatement.exec S.code (t+fuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      result cFP = wd w (cStack q) ∧ result (cPool 50) = wd w (50 : ℕ) ∧
      result cONE = wd w 1 ∧ result (cStack (q+25)) = wd w (-(events.length-i.val : ℕ) : ℤ) ∧
      c.SplitControl S p d pos q reference (i.val+1)
        (selectorHighOwnerCacheRepeatState q 25 (-(events.length-i.val : ℕ) : ℤ) result) ∧
      output.length = c.width ∧ (∀ digit ∈ output, digit < 2^c.depth) ∧
      radixDigitsValue (2^c.depth) output =
        alignedSamplingIntegerTerm schedule.toFinset c.eligible c.margin c.cap c.cap e.weight e.take ∧
      e.read result output.reverse ∧
      ∀ j (hj : j < native.length), j < i.val → ∀ k < c.width,
        result (native[j].base+k) = initial (native[j].base+k) := by
  intro native e take fuel
  obtain ⟨⟨st,hStart,hFrame⟩,hStatic⟩ := hState
  have hE : i.val < c.events := by rw [hEvents]; exact i.isLt
  have hRemaining : (i.val : ℤ)-c.events = -(events.length-i.val : ℕ) := by
    rw [hEvents,Nat.cast_sub i.isLt.le]
    omega
  have hNext : |(i.val : ℤ)-c.events+1| ≤ S.lim.word := by
    rw [abs_le]
    omega
  obtain ⟨hLen,_,hProduct⟩ := selectorHighOwnerCacheNativeSeed_product c cover hit events[i]
    schedule fallback hCount hNodup hRate.le hBits hDepth hCapacity
  obtain ⟨result,output,slack,hSlack,hExec,hFP,hPool,hOne,hCountReg,hReentry,
      hOutLen,hDigits,hValue,hRead,hKeep⟩ :=
    selectorHighOwnerCacheSplitStep_continue S c p (t := t) (cover events[i]) take before after
      hProc hReady (hEventInput st hStart hStatic) hFrame hE hArena hRawSpace hDepth
      hRate hDen hWidth hQ hNext hLen hProduct hLoc hBefore hCode hStart
  obtain ⟨hExact,hOrder,hPrev⟩ := selectorHighOwnerCacheNativeEvent_correct
    c cover hit events schedule fallback i hCount hNodup hRate.le hBits hDepth hCapacity hValue hRead hKeep
  refine ⟨result,slack,output,hSlack,hExec,hFP,hPool,hOne,?_,?_,hOutLen,hDigits,hExact,hOrder,hPrev⟩
  · simpa only [hRemaining] using hCountReg
  · rw [← hRemaining]
    refine ⟨hReentry,?_⟩
    intro z hz
    exact (selectorHighOwnerCacheRepeatState_heap hQ z).trans
      ((hKeep z (selectorHighOwnerCacheStatic_keep c hz)).trans (hStatic z hz))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitSelect` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.splitTick {C E : Type*} (c : SelectorHighOwnerCacheConfig)
    (disp : ℕ) (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (eventDefault : E) (candidateDefault : C) (i : ℕ) : ℕ :=
  c.splitStepFuel disp (cover (events.getD i eventDefault))
    (fun k => selectorHighSamplerEventTake cover hit (events.getD i eventDefault)
      (schedule.getD k candidateDefault))

set_option maxHeartbeats 1100000 in
/-- Whole cache loop and conditioned selector share one compiled/raw
execution. The table and mailbox certificates are initial-memory facts. -/
theorem selectorHighOwnerCacheSplitSelect_continue {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) (p : SelectorHighOwnerCacheProcedures)
    {C E : Type*} [DecidableEq C] (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (eventDefault : E) (candidateDefault : C)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (layout : SamplerTraversalLayout) (record : ℤ) {d pos q t V₀ V₁ mass : ℕ}
    (hProc : p.Ready S.P) (hReady : c.LightReady S.lim d V₀ V₁)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hNodup : schedule.Nodup) (hArena : 81 ≤ c.origin)
    (hRawSpace : ((c.splitLayout S.lim.space).backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hDepth : 0 < c.depth) (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w) (hBits : c.eligible ≤ 2^c.bits)
    (hCapacity : c.cap+c.cap+(c.bits+1)*c.count < c.depth*c.width)
    (hQ : 1 ≤ q) (hEventWord : (c.events : ℤ) ≤ S.lim.word)
    (hLoc : 31 < S.F) (hBefore : before.length = pos+p.round.size S.F)
    (hCode : let body := before ++ selectorHighOwnerCacheProtected 30 0 before.length
      let exit := body ++ selectorHighOwnerCacheRepeatAdvance 25 pos
      S.code = exit ++ selectorHighOwnerSelectProtected 31 exit.length ++ after)
    (hInit : c.SplitControl S p d pos q m 0 m)
    (hInput : ∀ (i : Fin events.length) mem st, Start S d p.round st pos q mem →
      (∀ z : ℕ, c.static z → mem z = m z) →
      c.LightEvent S.lim V₀ V₁ i.val (cover events[i])
        (fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k candidateDefault)) st.mem)
    (hLayout : layout.depth = c.depth ∧ layout.width = c.width)
    (hSelectWidth : c.bits+layout.depth+3 ≤ w)
    (hDoubleRadix : (2 : ℤ) * ((2^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSelectDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 76 ≤ (c.input : ℤ))
    (hOutEnd : (c.input : ℤ)+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) (c.nativeEvents cover hit events schedule))
    (hCacheAfter : ∀ ev ∈ c.nativeEvents cover hit events schedule,
      record+3*(events.length : ℤ)*schedule.length ≤ ev.base)
    (hTake : ∀ ev ∈ c.nativeEvents cover hit events schedule, ∀ candidate ∈ schedule, ev.take candidate ≤ 2)
    (hTotal : ((c.nativeEvents cover hit events schedule).map fun ev => alignedSamplingIntegerTerm schedule.toFinset
      c.eligible c.margin c.cap c.cap ev.weight ev.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hStack : InRange w (cStack (q+25)))
    (hNonempty : 0 < events.length)
    (hMailbox : ∀ i : Fin 20,
      m (((c.splitLayout S.lim.space).selectMailbox : ℤ)+i.val) = BitVec.ofInt w
        ((selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record events.length schedule.length)[i.val]'(by exact i.isLt)))
    (hRows : let native := c.nativeEvents cover hit events schedule
      ∀ i (hi : i < (samplerScheduleInputRows native schedule).length),
        m ((c.input : ℤ)+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].1 ∧
        m ((c.input : ℤ)+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].2) :
    let native := c.nativeEvents cover hit events schedule
    let tick := c.splitTick S.disp cover hit events schedule eventDefault candidateDefault
    let exit := before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ selectorHighOwnerCacheRepeatAdvance 25 pos
    let cacheFuel := selectorHighOwnerCacheRepeatFuel tick 0 events.length
    let out := (c.input : ℤ)+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices c.eligible c.margin c.cap c.cap schedule
      (native.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ (result : ℤ → BitVec w) (slack : ℕ), slack ≤ cacheFuel ∧
      (∀ output, EndStatement.exec S.code (t+slack) (exit.length+444) result = some output →
        EndStatement.exec S.code (t+prep+select+197+cacheFuel) pos m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      ∃ cached, c.SplitControl S p d pos q m events.length cached ∧
        (∀ z : ℕ, z < 38 → result z = cached z) ∧
        (∀ z : ℕ, 38 ≤ z → z < 76 → result z = cached (z-38 : ℕ)) ∧
        (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = cached z) ∧
        (∀ z : ℤ, 76 ≤ z → z < layout.left →
          (z < out ∨ out+schedule.length ≤ z) → result z = cached z) := by
  intro native tick exit cacheFuel out choices prep select
  let L := c.splitLayout S.lim.space
  let body := before ++ selectorHighOwnerCacheProtected 30 0 before.length
  let tail := selectorHighOwnerCacheRepeatAdvance 25 pos ++ selectorHighOwnerSelectProtected 31 exit.length ++ after
  let Ctrl := c.SplitControl S p d pos q m
  have hBodyLen : body.length = before.length+419 := by
    simp [body,selectorHighOwnerCacheProtected_length]
  have hTall : S.code = before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ tail := by
    simpa only [exit,tail,List.append_assoc] using hCode
  have hN : native.length = events.length := selectorHighOwnerCacheNativeEvents_length .. 
  have hA : c.cacheEnd ≤ L.selectMailbox ∧ L.selectMailbox+20 ≤ L.takes ∧
      L.takes ≤ L.backup := by
    have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
        L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
        L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
        S.lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
      selectorHighOwnerCacheSplitLayout_fit c S.lim.space
    have hFree := hReady.modBound.free
    change L.fr+Nat.log 2 (V₀+1)+2 ≤ S.lim.space at hFree
    omega
  have hOrigin : c.origin ≤ c.cacheEnd := Nat.le_add_right _ _
  have hMailboxEnd : (L.selectMailbox : ℤ)+20 < (2 : ℤ)^(w-1) := by
    change (L.backup : ℤ)+81 < (2 : ℤ)^(w-1) at hRawSpace
    omega
  have hSrcEnd : c.input+2*(events.length*schedule.length) ≤ c.origin := by
    have h := hReady.source
    rw [hEvents,hCount,Nat.mul_comm schedule.length] at h
    exact h
  have hCacheLow (ev : SamplerCacheEvent C) (hev : ev ∈ native) : 81 ≤ ev.base := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hev
    simp only [native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn]
    have hB : c.origin ≤ c.base i := Nat.le_add_right _ _
    omega
  have hFinal (final : ℤ → BitVec w) (hCtrl : Ctrl native.length final) :
      ∃ state, Framed S.toSizes state q final ∧ state.loc 31 = L.selectMailbox ∧
        (∀ i : Fin 20, final ((L.selectMailbox : ℤ)+i.val) = BitVec.ofInt w
          ((selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record
            native.length schedule.length)[i.val]'(by exact i.isLt))) ∧
        ∀ i (hi : i < (samplerScheduleInputRows native schedule).length),
          final ((c.input : ℤ)+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].1 ∧
          final ((c.input : ℤ)+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].2 := by
    obtain ⟨⟨state,hStart,hFrame⟩,hPin⟩ := hCtrl
    refine ⟨state,hStart.toFramed,selectorHighOwnerCacheSplitFrame_mailbox hFrame,?_,?_⟩
    · intro i
      have hLt := i.isLt
      have hStatic : c.static (L.selectMailbox+i.val) := Or.inr ⟨by omega,by
        change L.selectMailbox+i.val < L.takes
        omega⟩
      rw [← Nat.cast_add,hPin _ hStatic,Nat.cast_add]
      have h := hMailbox i
      fin_cases i <;> simpa [hN,L,selectorHighOwnerSelectMailboxWords] using h
    · intro i hi
      have hi' : i < events.length*schedule.length := by
        simpa only [samplerScheduleInputRows_length,hN] using hi
      have hCell₀ : c.static (c.input+2*i) := Or.inl (by omega)
      have hCell₁ : c.static (c.input+2*i+1) := Or.inl (by omega)
      rw [show (c.input : ℤ)+2*(i : ℤ) = ((c.input+2*i : ℕ) : ℤ) by push_cast; rfl,
        show ((c.input+2*i : ℕ) : ℤ)+1 = ((c.input+2*i+1 : ℕ) : ℤ) by push_cast; rfl,
        hPin _ hCell₀,hPin _ hCell₁]
      exact hRows i hi
  have hReadyRun (i : Fin native.length) (mem : ℤ → BitVec w) (f : ℕ) (hCtrl : Ctrl i.val mem) :
      ∃ (mid : ℤ → BitVec w) (slack : ℕ) (digits : List ℕ),
        slack ≤ tick i.val ∧
        EndStatement.exec (exit ++ selectorHighOwnerSelectProtected 31 exit.length ++ after)
          (f+tick i.val) pos mem =
          EndStatement.exec (exit ++ selectorHighOwnerSelectProtected 31 exit.length ++ after)
            (f+slack) body.length mid ∧
        mid cFP = wd w (cStack q) ∧ mid (cPool 50) = wd w (50 : ℕ) ∧
        mid cONE = wd w 1 ∧ mid (cStack (q+25)) = wd w (-(native.length-i.val : ℕ) : ℤ) ∧
        Ctrl (i.val+1) (selectorHighOwnerCacheRepeatState q 25 (-(native.length-i.val : ℕ) : ℤ) mid) ∧
        digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
        radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
          c.eligible c.margin c.cap c.cap native[i.val].weight native[i.val].take ∧
        native[i.val].read mid digits.reverse ∧
        ∀ j : Fin native.length, j.val < i.val → ∀ k < layout.width,
          mid (native[j.val].base+k) = mem (native[j.val].base+k) := by
    let i' : Fin events.length := ⟨i.val,by simpa only [hN] using i.isLt⟩
    have hTick : tick i.val = c.splitStepFuel S.disp (cover events[i'])
        (fun k => selectorHighSamplerEventTake cover hit events[i'] (schedule.getD k candidateDefault)) := by
      dsimp [tick,SelectorHighOwnerCacheConfig.splitTick,i']
      rw [List.getD_eq_getElem _ _ i'.isLt]
    rw [← hCode,hTick,hBodyLen]
    obtain ⟨mid,slack,digits,hF,hExec,hFP,hPool,hOne,hC,hStep,hLen,hDs,hV,hRd,hPrev⟩ :=
      selectorHighOwnerCacheSplitLoop_step S c p cover hit events schedule candidateDefault (t := f)
        i' before tail m mem hProc hReady hCount hEvents hNodup hArena hRawSpace hDepth hRate hDen hWidth
        hBits hCapacity hQ hEventWord (by omega) hBefore hTall hCtrl (fun st hst hp => hInput i' mem st hst hp)
    refine ⟨mid,slack,digits,hF,hExec,hFP,hPool,hOne,?_,?_,?_,?_,?_,hRd,?_⟩
    · simpa only [hN] using hC
    · simpa only [hN,i'] using hStep
    · simpa only [hLayout.2] using hLen
    · simpa only [hLayout.1] using hDs
    · simpa only [hLayout.1] using hV
    · intro j hj k hk
      exact hPrev j.val j.isLt hj k (by simpa only [hLayout.2] using hk)
  have hRange : ∀ left < native.length, InRange w (-(left : ℤ)) := by
    intro left hleft
    apply S.toSizes.fits.inRange
    have hleft' : left ≤ c.events := by rw [hEvents,← hN]; omega
    simpa using (show (left : ℤ) ≤ S.lim.word by omega)
  have hNum : (native.length : ℤ) ≤ (2 : ℤ)^(w-1) := by
    have hB := S.toSizes.fits.inRange (show |-(c.events : ℤ)| ≤ S.lim.word by simpa)
    change -(2 : ℤ)^w ≤ 2*(-(c.events : ℤ)) ∧ _ at hB
    have hPow : (2 : ℤ)^w = (2 : ℤ)^(w-1)*2 := by
      nth_rw 1 [show w = w-1+1 by omega]
      rw [pow_succ]
    rw [hPow] at hB
    rw [hN,← hEvents]
    omega
  have hPool : 38 ≤ S.disp := by have := S.offsets_le; omega
  have hRun := selectorHighOwnerCacheAndSelect_continue (Z := S.toSizes)
    body after 25 31 pos layout c.eligible c.margin c.cap c.bits t mass m L.selectMailbox c.input record native schedule
    hRate hBits hSelectWidth hDoubleRadix hSelectDepth hNum hCandCount hSource
    (by simpa only [hN] using hOutEnd) hRecord (by simpa only [hN] using hRecordEnd)
    hGeom (by simpa only [hN] using hCacheAfter) hTake hNodup hTotal hCap
    (by omega) hMailboxEnd hLoc hPool hCacheLow tick Ctrl hQ hStack hRange (by simpa only [hN] using hNonempty)
    hInit hFinal hReadyRun
  simpa only [← hCode,hN,exit,cacheFuel,out,choices,prep,select,body] using hRun

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

structure SelectorHighOwnerCacheConfig.EventNumerics (c : SelectorHighOwnerCacheConfig)
    (V₀ V₁ : ℕ) (cover : Bool) (take : ℕ → ℕ) : Prop where
  bound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap
  rank : c.margin*c.hits take+(c.eligible-1) ≤ V₀
  rankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits
  exponent : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
    c.exponent cover take < c.width*c.depth

structure SelectorHighOwnerCacheConfig.RawEvent (c : SelectorHighOwnerCacheConfig)
    {w : ℕ} (space event : ℕ) (cover : Bool) (take : ℕ → ℕ)
    (μ : ℤ → BitVec w) : Prop where
  data : ∀ i < c.count, μ ((c.input+2*(i*c.events+event)+1 : ℕ) : ℤ) = wd w (take i) ∧ take i ≤ 2
  divTable : ∀ i < c.bits, μ ((((c.splitLayout space).powDiv+i) : ℕ) : ℤ) = wd w (2^i : ℕ)
  powers : ∀ i < c.depth, μ ((((c.splitLayout space).powers+i) : ℕ) : ℤ) = wd w (2^i : ℕ)
  coverCell : μ ((((c.splitLayout space).cover+event) : ℕ) : ℤ) = wd w (if cover then 1 else 0)

set_option maxHeartbeats 700000 in
/-- Compiled reentry authenticates its Light input words by decoding the
same immutable physical RAM cells allowed by the raw selector ABI. -/
theorem selectorHighOwnerCacheSplitInput_event {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) {d pos q V₀ V₁ event : ℕ}
    {s : Stmt} {st : State} {m reference : ℤ → BitVec w}
    {cover : Bool} {take : ℕ → ℕ}
    (hStart : Start S d s st pos q m) (hPin : ∀ z : ℕ, c.static z → m z = reference z)
    (hReady : c.LightReady S.lim d V₀ V₁) (hEvent : event < c.events)
    (hRaw : c.RawEvent S.lim.space event cover take reference)
    (hNumeric : c.EventNumerics V₀ V₁ cover take) :
    c.LightEvent S.lim V₀ V₁ event cover take st.mem := by
  let L := c.splitLayout S.lim.space
  have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      S.lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c S.lim.space
  have hFree := hReady.modBound.free
  change L.fr+Nat.log 2 (V₀+1)+2 ≤ S.lim.space at hFree
  have hO : c.origin ≤ c.cacheEnd := Nat.le_add_right _ _
  have hSource := hReady.source
  have hRead {z : ℕ} {v : ℤ} (hz : c.static z) (hWord : |v| ≤ S.lim.word) (hVal : reference z = wd w v) :
      st.mem z = v := by
    have hz' : z < S.lim.space := by
      change z < c.origin ∨ c.cacheEnd ≤ z ∧ z < L.takes at hz
      omega
    rw [← oracleBoundedRawHeap_initial hStart.toFramed hz' (hStart.bounded.2 z),
      hPin z hz,hVal,toInt_wd (S.toSizes.fits.inRange hWord)]
  refine ⟨?_,?_,?_,?_,hNumeric.bound,hNumeric.rank,hNumeric.rankBits,hNumeric.exponent⟩
  · intro i hi
    have hi' := Nat.mul_le_mul_right c.events (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hi'
    obtain ⟨hr,hT⟩ := hRaw.data i hi
    exact ⟨hRead (Or.inl (by omega)) (by
      have hTwo := hReady.two
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega) hr,hT⟩
  · intro i hi
    have hIdx : i < c.bits := by simpa only [length_powList] using hi
    have hStatic : c.static (L.powDiv+i) := Or.inr ⟨by omega,by change L.powDiv+i < L.takes; omega⟩
    have hPow : ((2 : ℕ)^i : ℤ) ≤ S.lim.word := by
      have hLe := Nat.pow_le_pow_right (by decide : 0 < 2) hIdx.le
      have hE : 1 ≤ (c.eligible : ℤ) := by have := hReady.modBound.mod_pos; omega
      have hW := hReady.maxBound
      have hp : (0 : ℤ) ≤ 2^c.bits := by positivity
      have hh := mul_le_mul_of_nonneg_right hE hp
      exact (Int.ofNat_le.mpr hLe).trans (by push_cast; simpa using hh.trans hW)
    rw [getElem_powList]
    simpa using hRead hStatic (by simpa using hPow) (hRaw.divTable i hIdx)
  · intro i hi
    have hIdx : i < c.depth := by simpa only [length_powList] using hi
    have hStatic : c.static (L.powers+i) := Or.inr ⟨by omega,by change L.powers+i < L.takes; omega⟩
    have hPow := (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hIdx.le)).trans hReady.radixWord
    rw [getElem_powList]
    simpa using hRead hStatic (by simpa using hPow) (hRaw.powers i hIdx)
  · have hStatic : c.static (L.cover+event) := Or.inr ⟨by omega,by change L.cover+event < L.takes; omega⟩
    exact hRead hStatic (by cases cover <;> simp <;> have := hReady.two <;> omega) hRaw.coverCell

/-- Uniform bounds for per-event arithmetic. The input-independent cap is
tested once at the maximal number of possible hits. -/
theorem selectorHighOwnerCacheEventNumerics (c : SelectorHighOwnerCacheConfig)
    {V₀ V₁ : ℕ} (cover : Bool) (take : ℕ → ℕ)
    (hCap : alignedUniformSampleBoundInteger c.eligible c.margin c.count ≤ c.cap)
    (hRank : c.margin*c.count+(c.eligible-1) ≤ V₀)
    (hRankBits : (c.margin*c.count+(c.eligible-1))/c.eligible < 2^c.bits)
    (hExponent : c.cap ≤ V₁) (hExpBits : c.cap/c.depth < 2^c.bits)
    (hCapacity : c.cap < c.width*c.depth) :
    c.EventNumerics V₀ V₁ cover take := by
  have hHits : c.hits take ≤ c.count :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range c.count)
  have hR := Nat.add_le_add_right (Nat.mul_le_mul_left c.margin hHits) (c.eligible-1)
  have hDiv := Nat.div_le_div_right (c := c.eligible) hR
  refine ⟨?_,hR.trans hRank,hDiv.trans_lt hRankBits,?_⟩
  · apply le_trans _ hCap
    simp only [alignedUniformSampleBoundInteger,Nat.ceilDiv_eq_add_pred_div]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left c.margin hHits) c.eligible) 1)) c.margin)
  · have hExp : c.exponent cover take ≤ c.cap := Nat.sub_le ..
    exact ⟨hExp.trans hExponent,(Nat.div_le_div_right hExp).trans_lt hExpBits,hExp.trans_lt hCapacity⟩

/-- Recover the actual event's per-candidate data directly from the
candidate-major two-column table consumed by the raw selector. -/
theorem selectorHighOwnerCacheSplitRawEvent_rows {w : ℕ} {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (fallback : C)
    (space : ℕ) (i : Fin events.length) (reference : ℤ → BitVec w)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hRows : let native := c.nativeEvents cover hit events schedule
      ∀ j (hj : j < (samplerScheduleInputRows native schedule).length),
        reference ((c.input : ℤ)+2*(j : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[j].2)
    (hDivTable : ∀ j < c.bits, reference ((((c.splitLayout space).powDiv+j) : ℕ) : ℤ) = wd w (2^j : ℕ))
    (hPowers : ∀ j < c.depth, reference ((((c.splitLayout space).powers+j) : ℕ) : ℤ) = wd w (2^j : ℕ))
    (hCover : reference ((((c.splitLayout space).cover+i.val) : ℕ) : ℤ) = wd w (if cover events[i] then 1 else 0)) :
    c.RawEvent space i.val (cover events[i])
      (fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k fallback)) reference := by
  refine ⟨?_,hDivTable,hPowers,hCover⟩
  intro j hj
  let native := c.nativeEvents cover hit events schedule
  have hN : native.length = events.length := selectorHighOwnerCacheNativeEvents_length ..
  have hj' : j < schedule.length := by simpa only [hCount] using hj
  have hi : i.val < native.length := by simpa only [hN] using i.isLt
  have hRow := selectorHighOwnerSamplerInputRows_getElem native schedule j i.val hj' hi
  dsimp only at hRow
  have hIdx : j*native.length+i.val < (samplerScheduleInputRows native schedule).length := by
    rw [samplerScheduleInputRows_length,Nat.mul_comm native.length schedule.length]
    have hh := Nat.mul_le_mul_right native.length (Nat.succ_le_of_lt hj')
    rw [Nat.succ_mul] at hh
    omega
  have hRead := hRows _ hIdx
  rw [hRow] at hRead
  refine ⟨?_,?_⟩
  · simp only [Nat.cast_add,Nat.cast_mul,hN] at hRead
    simpa only [native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn,hEvents,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,List.getD_eq_getElem _ _ hj'] using hRead
  · unfold selectorHighSamplerEventTake
    split <;> (first | omega | split <;> omega)

/-- Uniform input for the whole sampler execution follows from the
prepared candidate-major rows, cover flags, and the two power tables. -/
theorem selectorHighOwnerCacheSplitInput_all {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (fallback : C)
    (reference : ℤ → BitVec w) {d pos q V₀ V₁ : ℕ} {s : Stmt}
    (hReady : c.LightReady S.lim d V₀ V₁)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hRows : let native := c.nativeEvents cover hit events schedule
      ∀ j (hj : j < (samplerScheduleInputRows native schedule).length),
        reference ((c.input : ℤ)+2*(j : ℤ)+1) =
          BitVec.ofInt w (samplerScheduleInputRows native schedule)[j].2)
    (hDivTable : ∀ j < c.bits,
      reference ((((c.splitLayout S.lim.space).powDiv+j) : ℕ) : ℤ) = wd w (2^j : ℕ))
    (hPowers : ∀ j < c.depth,
      reference ((((c.splitLayout S.lim.space).powers+j) : ℕ) : ℤ) = wd w (2^j : ℕ))
    (hCover : ∀ i : Fin events.length,
      reference ((((c.splitLayout S.lim.space).cover+i.val) : ℕ) : ℤ) = wd w (if cover events[i] then 1 else 0))
    (hCap : alignedUniformSampleBoundInteger c.eligible c.margin c.count ≤ c.cap)
    (hRank : c.margin*c.count+(c.eligible-1) ≤ V₀)
    (hRankBits : (c.margin*c.count+(c.eligible-1))/c.eligible < 2^c.bits)
    (hExponent : c.cap ≤ V₁) (hExpBits : c.cap/c.depth < 2^c.bits)
    (hCapacity : c.cap < c.width*c.depth) :
    ∀ (i : Fin events.length) mem st, Start S d s st pos q mem →
      (∀ z : ℕ, c.static z → mem z = reference z) →
      c.LightEvent S.lim V₀ V₁ i.val (cover events[i])
        (fun k => selectorHighSamplerEventTake cover hit events[i] (schedule.getD k fallback)) st.mem := by
  intro i mem st hStart hPin
  exact selectorHighOwnerCacheSplitInput_event S c hStart hPin hReady
    (by rw [hEvents]; exact i.isLt)
    (selectorHighOwnerCacheSplitRawEvent_rows c cover hit events schedule fallback S.lim.space i reference
      hCount hEvents hRows hDivTable hPowers (hCover i))
    (selectorHighOwnerCacheEventNumerics c _ _ hCap hRank hRankBits hExponent hExpBits hCapacity)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler

/-- An event-independent fuel allowance for the exact cache initializer
and its protected raw multiply. -/
def SelectorHighOwnerCacheConfig.splitTickUpper (c : SelectorHighOwnerCacheConfig)
    (disp V₀ V₁ : ℕ) : ℕ :=
  ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367+
    stepsPerStep disp*(100*c.count+30*c.width+43*Nat.log 2 (V₀+1)+
      43*Nat.log 2 (V₁+1)+58*c.bits+725)

theorem selectorHighOwnerCacheSplitStepFuel_le (c : SelectorHighOwnerCacheConfig)
    (disp V₀ V₁ : ℕ) (cover : Bool) (take : ℕ → ℕ)
    (hRank : c.margin*c.hits take+(c.eligible-1) ≤ V₀)
    (hExp : c.exponent cover take ≤ V₁) :
    c.splitStepFuel disp cover take ≤ c.splitTickUpper disp V₀ V₁ := by
  have hA := emodRounds_le (M := c.eligible) hRank
  have hB := emodRounds_le (M := c.depth) hExp
  have hLight : c.lightTime cover take ≤
      100*c.count+30*c.width+43*Nat.log 2 (V₀+1)+
        43*Nat.log 2 (V₁+1)+58*c.bits+725 := by
    unfold SelectorHighOwnerCacheConfig.lightTime selectorNatDivmodTime emodTime exactQuotientTime
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (stepsPerStep disp) hLight) _

theorem selectorHighOwnerCacheRepeatFuel_le (tick : ℕ → ℕ) (top : ℕ)
    (hTick : ∀ i, tick i ≤ top) (start count : ℕ) :
    selectorHighOwnerCacheRepeatFuel tick start count ≤ (top+5)*count := by
  induction count generalizing start with
  | zero => simp [selectorHighOwnerCacheRepeatFuel]
  | succ n ih =>
    have h := ih (start+1)
    have hNow := hTick start
    rw [Nat.mul_succ,selectorHighOwnerCacheRepeatFuel]
    omega

theorem selectorHighOwnerCacheSplitFuel_le {C E : Type*}
    (c : SelectorHighOwnerCacheConfig) (disp V₀ V₁ : ℕ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (eventDefault : E) (candidateDefault : C)
    (hRank : c.margin*c.count+(c.eligible-1) ≤ V₀) (hExp : c.cap ≤ V₁) :
    selectorHighOwnerCacheRepeatFuel
      (c.splitTick disp cover hit events schedule eventDefault candidateDefault) 0 events.length ≤
      (c.splitTickUpper disp V₀ V₁+5)*events.length := by
  apply selectorHighOwnerCacheRepeatFuel_le
  intro i
  apply selectorHighOwnerCacheSplitStepFuel_le
  · refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) hRank
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range c.count)
  · exact (Nat.sub_le ..).trans hExp

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitPrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The round's preserved frame supplies both power table addresses and the
final selector mailbox. The preparer restores its one return register. -/
def selectorHighOwnerCacheSplitPrepareBody (pPow pMail : ℕ) : Stmt :=
  .call pPow [v 10,v 11,k 2] 3 ;;
  .call pPow [v 16,v 13,k 2] 3 ;;
  .call pMail [v 31,k 0,v 0,v 22,v 23,v 13,v 14,v 21,v 1,v 24,v 26,v 29,v 8,v 7] 3 ;;
  .set 3 (k 0)

def SelectorHighOwnerCacheConfig.splitPrepareArgs (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) (layout : SamplerTraversalLayout) (record : ℤ) : List ℤ :=
  c.splitArgs space layout.left layout.right layout.table record 0 0 false (-(c.events : ℤ))

set_option maxHeartbeats 850000 in
theorem selectorHighOwnerCacheSplitPrepare_ends {lim : Limits} {P : Program}
    {d pPow pMail V₀ V₁ : ℕ} {μ : ℕ → ℤ}
    (c : SelectorHighOwnerCacheConfig) (layout : SamplerTraversalLayout) (record : ℤ)
    (hReady : c.LightReady lim d V₀ V₁)
    (hPow : P[pPow]? = some powTableBody)
    (hMail : P[pMail]? = some selectorHighOwnerSelectMailboxWriteBody)
    (hLayout : layout.depth = c.depth ∧ layout.width = c.width)
    (hTable : 0 ≤ layout.table) (hEnd : layout.table+layout.depth ≤ lim.word)
    (hWords : ∀ z ∈ selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record c.events c.count,
      |z| ≤ lim.word)
    (_hEventsWord : (c.events : ℤ) ≤ lim.word) :
    let L := c.splitLayout lim.space
    let args := c.splitPrepareArgs lim.space layout record
    Ends lim P d (selectorHighOwnerCacheSplitPrepareBody pPow pMail) ⟨frame args,μ⟩
      (powTableTime c.bits+powTableTime c.depth+235)
      (fun out =>
        out.loc = frame args ∧ Seg out.mem L.powDiv (powList 2 c.bits) ∧
        Seg out.mem L.powers (powList 2 c.depth) ∧
        Seg out.mem L.selectMailbox
          (selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record c.events c.count) ∧
        ∀ i, Outside L.powDiv c.bits i → Outside L.powers c.depth i → Outside L.selectMailbox 20 i →
          out.mem i = μ i) := by
  intro L args
  have hArgs : args =
    [layout.left,c.input,c.events,0,L.takes,0,c.cap,c.margin,c.eligible,L.fr,L.powDiv,c.bits,
      L.remainder,c.depth,c.width,0,L.powers,L.mail,L.factors,c.scan,L.divider,(2^c.depth : ℕ),
      layout.right,layout.table,record,-(c.events : ℤ),c.events,c.origin,L.cover,c.count,L.backup,L.selectMailbox] := rfl
  have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c lim.space
  have hFree := hReady.modBound.free
  change L.fr+Nat.log 2 (V₀+1)+2 ≤ lim.space at hFree
  have hSpace := hReady.modBound.space
  have hTwo := hReady.two
  have hOne : 1 ≤ lim.word := by omega
  have hMaxBits : ((2 : ℕ)^c.bits : ℤ) ≤ lim.word := by
    have hp : (0 : ℤ) ≤ 2^c.bits := by positivity
    have he : (1 : ℤ) ≤ (c.eligible : ℤ) := by exact_mod_cast hReady.modBound.mod_pos
    simpa using (mul_le_mul_of_nonneg_right he hp).trans hReady.maxBound
  have hBound (j B : ℕ) (hj : j ≤ B) (hh : ((2 : ℕ)^B : ℤ) ≤ lim.word) :
      ((2 : ℕ)^j : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hh
  have hLeft := hWords layout.left (by simp [selectorHighOwnerSelectMailboxWords])
  have hRight := hWords layout.right (by simp [selectorHighOwnerSelectMailboxWords])
  have hRecord := hWords record (by simp [selectorHighOwnerSelectMailboxWords])
  have hDw := hWords (-(layout.depth : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hWw := hWords (-(layout.width : ℤ)) (by simp [selectorHighOwnerSelectMailboxWords])
  have hElig := hWords (c.eligible : ℤ) (by simp [selectorHighOwnerSelectMailboxWords])
  have hDepth := hReady.depthFit
  have hCountWord := hReady.countWord
  have hMarginWord := hReady.marginWord
  have hWidthWord := hReady.widthWord
  have hRadixWord := hReady.radixWord
  have hWord (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x ≤ lim.word) : |x| ≤ lim.word :=
    (abs_of_nonneg h₀).symm ▸ h₁
  have hBitWord : (c.bits : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_two_pow_self (n := c.bits)).le).trans hMaxBits
  have hDepthWord : (c.depth : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.lt_two_pow_self (n := c.depth)).le).trans hRadixWord
  unfold selectorHighOwnerCacheSplitPrepareBody
  have hDiv := powTable_meets (d := d+1) (μ := μ) (b := 2) hPow hSpace
    (show L.powDiv+c.bits ≤ lim.space by omega) (fun j hj => hBound j c.bits hj hMaxBits)
  light_call hDiv using hArgs with r₀ mem₀ post₀
  obtain ⟨hDivSeg,hDivFrame⟩ := post₀
  have hRadix := powTable_meets (d := d+1) (μ := mem₀) (b := 2) hPow hSpace
    (show L.powers+c.depth ≤ lim.space by omega) (fun j hj => hBound j c.depth hj hRadixWord)
  light_call hRadix using hArgs with r₁ mem₁ post₁
  obtain ⟨hPowerSeg,hPowFrame⟩ := post₁
  have hM := selectorHighOwnerSelectMailboxWrite_meets (d := d+1) (μ := mem₁)
    (mailbox := L.selectMailbox) layout hMail (by omega) hSpace hOne hTable hEnd hWords
  have hd := hLayout.1
  have hw := hLayout.2
  light_call hM using hArgs,hd,hw with r₂ mem₂ post₂
  obtain ⟨hMailSeg,hMailFrame⟩ := post₂
  refine Ends.setTo 0 ?_ ?_ (by light_time)
  · refine ⟨?_,?_,?_,hMailSeg,?_⟩
    · funext i
      by_cases hi : i = 3
      · subst i; rfl
      · simp only [← update_frame_setLocal, Function.update_of_ne hi]
    · apply hDivSeg.congr
      intro i hi
      rw [length_powList] at hi
      exact (hMailFrame _ (Or.inr (by omega))).trans (hPowFrame _ (Or.inl (by omega)))
    · apply hPowerSeg.congr
      intro i hi
      rw [length_powList] at hi
      exact hMailFrame _ (Or.inr (by omega))
    · intro i h₀ h₁ h₂
      exact (hMailFrame _ h₂).trans ((hPowFrame _ h₁).trans (hDivFrame _ h₀))
  · light_side

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- Prepare powers and selector ABI in the compiled heap, and start the
fixed cache event loop in the same raw machine execution. -/
theorem selectorHighOwnerCacheSplitLaunch_continue {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) (p : SelectorHighOwnerCacheProcedures)
    (layout : SamplerTraversalLayout) (record : ℤ)
    {d q pos t pPow pMail V₀ V₁ : ℕ} {μ : ℕ → ℤ} {initial : ℤ → BitVec w}
    (hReady : c.LightReady S.lim d V₀ V₁)
    (hPow : S.P[pPow]? = some powTableBody)
    (hMail : S.P[pMail]? = some selectorHighOwnerSelectMailboxWriteBody)
    (hLayout : layout.depth = c.depth ∧ layout.width = c.width)
    (hTable : 0 ≤ layout.table) (hEnd : layout.table+layout.depth ≤ S.lim.word)
    (hWords : ∀ z ∈ selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record c.events c.count,
      |z| ≤ S.lim.word)
    (hEventsWord : (c.events : ℤ) ≤ S.lim.word)
    (hStart : Start S d (selectorHighOwnerCacheSplitPrepareBody pPow pMail)
      ⟨frame (c.splitPrepareArgs S.lim.space layout record),μ⟩ pos q initial)
    (hCode : CodeAt S.code (pos+(selectorHighOwnerCacheSplitPrepareBody pPow pMail).size S.F)
      (compileStmt S.toCodeLayout p.round (pos+(selectorHighOwnerCacheSplitPrepareBody pPow pMail).size S.F)))
    (hBelow : pos+(selectorHighOwnerCacheSplitPrepareBody pPow pMail).size S.F+p.round.size S.F ≤ S.disp)
    (hWidth : p.round.width ≤ S.F) :
    let loopPc := pos+(selectorHighOwnerCacheSplitPrepareBody pPow pMail).size S.F
    let L := c.splitLayout S.lim.space
    let tick := stepsPerStep S.disp*(powTableTime c.bits+powTableTime c.depth+235)
    ∃ (mid : ℤ → BitVec w) (slack : ℕ), slack ≤ tick ∧
      EndStatement.exec S.code (t+tick) pos initial = EndStatement.exec S.code (t+slack) loopPc mid ∧
      c.SplitControl S p d loopPc q mid 0 mid ∧
      (∀ i < c.bits, mid ((((L.powDiv+i) : ℕ) : ℤ)) = wd w (2^i : ℕ)) ∧
      (∀ i < c.depth, mid ((((L.powers+i) : ℕ) : ℤ)) = wd w (2^i : ℕ)) ∧
      (∀ i : Fin 20, mid ((L.selectMailbox : ℤ)+i.val) = BitVec.ofInt w
        ((selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record
          c.events c.count)[i.val]'(by exact i.isLt))) ∧
      ∀ i < S.lim.space, Outside L.powDiv c.bits i → Outside L.powers c.depth i →
        Outside L.selectMailbox 20 i → mid i = initial i := by
  intro loopPc L tick
  have hPrepare := selectorHighOwnerCacheSplitPrepare_ends (μ := μ) c layout record hReady hPow hMail hLayout
    hTable hEnd hWords hEventsWord
  have hPrepare' : Ends S.lim S.P d (selectorHighOwnerCacheSplitPrepareBody pPow pMail)
      ⟨frame (c.splitPrepareArgs S.lim.space layout record),μ⟩
      (powTableTime c.bits+powTableTime c.depth+235)
      (fun out => out.Bounded S.lim ∧
        out.loc = frame (c.splitPrepareArgs S.lim.space layout record) ∧
        Seg out.mem L.powDiv (powList 2 c.bits) ∧
        Seg out.mem L.powers (powList 2 c.depth) ∧
        Seg out.mem L.selectMailbox
          (selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record c.events c.count) ∧
        ∀ i, Outside L.powDiv c.bits i → Outside L.powers c.depth i → Outside L.selectMailbox 20 i →
          out.mem i = μ i) := by
    obtain ⟨out,k,hExec,hk,hQ⟩ := hPrepare
    exact ⟨out,k,hExec,hk,hExec.bounded hStart.bounded,hQ⟩
  obtain ⟨mid,out,slack,hF,⟨hB,hLoc,hDiv,hPow,hM,hKeep⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := t) S hStart hPrepare'
  have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      S.lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c S.lim.space
  have hFree := hReady.modBound.free
  change L.fr+Nat.log 2 (V₀+1)+2 ≤ S.lim.space at hFree
  have hFrame' : c.SplitFrame S.lim.space 0 out := by
    refine ⟨0,0,false,?_⟩
    rw [hLoc]
    simp only [Nat.cast_zero,zero_sub]
    rfl
  have hNext : Start S d p.round out loopPc q mid :=
    ⟨hFrame,hCode,hBelow,hWidth,hB,hStart.room⟩
  refine ⟨mid,slack,hF,hExec,⟨⟨out,hNext,hFrame'⟩,fun _ _ => rfl⟩,?_,?_,?_,?_⟩
  · intro i hi
    have h := hDiv i (by simpa only [length_powList] using hi)
    rw [getElem_powList] at h
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (wd w) h)
  · intro i hi
    have h := hPow i (by simpa only [length_powList] using hi)
    rw [getElem_powList] at h
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (wd w) h)
  · intro i
    rw [← Nat.cast_add]
    exact (hFrame.rel.mem _ (by have := i.isLt; omega)).trans (congrArg (wd w) (hM i i.isLt))
  · intro i hi h₀ h₁ h₂
    exact (hFrame.rel.mem _ hi).trans ((congrArg (wd w) (hKeep i h₀ h₁ h₂)).trans
      (hStart.rel.mem _ hi).symm)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitPreparedSelect` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 1100000 in
/-- Prepare the two power tables and raw mailbox before executing the
fixed cache loop and conditioned selector in one code. -/
theorem selectorHighOwnerCacheSplitPreparedSelect_continue {w : ℕ} (S : Setting w)
    (c : SelectorHighOwnerCacheConfig) (p : SelectorHighOwnerCacheProcedures)
    {C E : Type*} [DecidableEq C] (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (eventDefault : E) (candidateDefault : C)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (layout : SamplerTraversalLayout) (record : ℤ) {d pos start q t V₀ V₁ mass pPow pMail : ℕ} {μ : ℕ → ℤ}
    (hProc : p.Ready S.P) (hReady : c.LightReady S.lim d V₀ V₁)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hNodup : schedule.Nodup) (hArena : 81 ≤ c.origin)
    (hRawSpace : ((c.splitLayout S.lim.space).backup : ℤ)+81 < (2 : ℤ)^(w-1))
    (hDepth : 0 < c.depth) (hRate : c.margin < c.eligible) (hDen : 2*c.eligible ≤ 2^c.scan)
    (hWidth : c.depth+c.scan+1 ≤ w) (hBits : c.eligible ≤ 2^c.bits)
    (hCapacity : c.cap+c.cap+(c.bits+1)*c.count < c.depth*c.width)
    (hQ : 1 ≤ q) (hEventWord : (c.events : ℤ) ≤ S.lim.word)
    (hLoc : 31 < S.F) (hBefore : before.length = pos+p.round.size S.F)
    (hCode : let body := before ++ selectorHighOwnerCacheProtected 30 0 before.length
      let exit := body ++ selectorHighOwnerCacheRepeatAdvance 25 pos
      S.code = exit ++ selectorHighOwnerSelectProtected 31 exit.length ++ after)
    (hPos : pos = start+(selectorHighOwnerCacheSplitPrepareBody pPow pMail).size S.F)
    (hPowCode : S.P[pPow]? = some powTableBody)
    (hMailCode : S.P[pMail]? = some selectorHighOwnerSelectMailboxWriteBody)
    (hLaunch : Start S d (selectorHighOwnerCacheSplitPrepareBody pPow pMail)
      ⟨frame (c.splitPrepareArgs S.lim.space layout record),μ⟩ start q m)
    (hRoundCode : CodeAt S.code pos (compileStmt S.toCodeLayout p.round pos))
    (hRoundBelow : pos+p.round.size S.F ≤ S.disp) (hRoundWidth : p.round.width ≤ S.F)
    (hTable : 0 ≤ layout.table) (hEnd : layout.table+layout.depth ≤ S.lim.word)
    (hMailboxWords : ∀ z ∈ selectorHighOwnerSelectMailboxWords layout c.eligible c.margin
      c.input record c.events c.count, |z| ≤ S.lim.word)
    (hNumericCap : alignedUniformSampleBoundInteger c.eligible c.margin c.count ≤ c.cap)
    (hRank : c.margin*c.count+(c.eligible-1) ≤ V₀)
    (hRankBits : (c.margin*c.count+(c.eligible-1))/c.eligible < 2^c.bits)
    (hExponent : c.cap ≤ V₁) (hExpBits : c.cap/c.depth < 2^c.bits)
    (hCover : ∀ i : Fin events.length,
      m ((((c.splitLayout S.lim.space).cover+i.val) : ℕ) : ℤ) = wd w (if cover events[i] then 1 else 0))
    (hLayout : layout.depth = c.depth ∧ layout.width = c.width)
    (hSelectWidth : c.bits+layout.depth+3 ≤ w)
    (hDoubleRadix : (2 : ℤ) * ((2^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSelectDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 76 ≤ (c.input : ℤ))
    (hOutEnd : (c.input : ℤ)+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) (c.nativeEvents cover hit events schedule))
    (hCacheAfter : ∀ ev ∈ c.nativeEvents cover hit events schedule,
      record+3*(events.length : ℤ)*schedule.length ≤ ev.base)
    (hTake : ∀ ev ∈ c.nativeEvents cover hit events schedule, ∀ candidate ∈ schedule, ev.take candidate ≤ 2)
    (hTotal : ((c.nativeEvents cover hit events schedule).map fun ev => alignedSamplingIntegerTerm schedule.toFinset
      c.eligible c.margin c.cap c.cap ev.weight ev.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hStack : InRange w (cStack (q+25)))
    (hNonempty : 0 < events.length)
    (hRows : let native := c.nativeEvents cover hit events schedule
      ∀ i (hi : i < (samplerScheduleInputRows native schedule).length),
        m ((c.input : ℤ)+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].1 ∧
        m ((c.input : ℤ)+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].2) :
    let native := c.nativeEvents cover hit events schedule
    let tick := c.splitTick S.disp cover hit events schedule eventDefault candidateDefault
    let exit := before ++ selectorHighOwnerCacheProtected 30 0 before.length ++ selectorHighOwnerCacheRepeatAdvance 25 pos
    let cacheFuel := selectorHighOwnerCacheRepeatFuel tick 0 events.length
    let out := (c.input : ℤ)+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices c.eligible c.margin c.cap c.cap schedule
      (native.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    let launchFuel := stepsPerStep S.disp*(powTableTime c.bits+powTableTime c.depth+235)
    ∃ (result : ℤ → BitVec w) (slack : ℕ), slack ≤ cacheFuel+launchFuel ∧
      (∀ output, EndStatement.exec S.code (t+slack) (exit.length+444) result = some output →
        EndStatement.exec S.code (t+prep+select+197+cacheFuel+launchFuel) start m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      ∃ cached state, Framed S.toSizes state q cached ∧ state.Bounded S.lim ∧ state.loc 1 = c.input ∧
        (∀ z : ℕ, 76 ≤ z → z < c.input → result z = m z) ∧
        (∀ z : ℕ, z < 38 → result z = cached z) ∧
        (∀ z : ℕ, 38 ≤ z → z < 76 → result z = cached (z-38 : ℕ)) ∧
        (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = cached z) ∧
        (∀ z : ℤ, 76 ≤ z → z < layout.left →
          (z < out ∨ out+schedule.length ≤ z) → result z = cached z) := by
  intro native tick exit cacheFuel out choices prep select launchFuel
  let L := c.splitLayout S.lim.space
  obtain ⟨mid,launchSlack,hSlack,hExec,hControl,hPow,hPower,hMail,hFrame⟩ :=
    selectorHighOwnerCacheSplitLaunch_continue S c p layout record
      (t := t+prep+select+197+cacheFuel) hReady hPowCode hMailCode hLayout hTable hEnd hMailboxWords hEventWord
      hLaunch (hPos ▸ hRoundCode) (hPos ▸ hRoundBelow) hRoundWidth
  rw [← hPos] at hExec hControl
  have hOrder : c.cacheEnd ≤ L.cover ∧ L.cover+c.events ≤ L.selectMailbox ∧
      L.selectMailbox+20 ≤ L.powDiv ∧ L.powDiv+c.bits ≤ L.powers ∧ L.powers+c.depth ≤ L.takes ∧
      L.takes+c.count ≤ L.mail ∧ L.mail+15 ≤ L.remainder ∧ L.remainder+1 = L.fr ∧
      S.lim.space = L.factors ∧ L.factors+c.count = L.divider ∧ L.divider+c.scan = L.backup :=
    selectorHighOwnerCacheSplitLayout_fit c S.lim.space
  have hFree := hReady.modBound.free
  change L.fr+Nat.log 2 (V₀+1)+2 ≤ S.lim.space at hFree
  have hOrigin : c.origin ≤ c.cacheEnd := Nat.le_add_right _ _
  have hRead (z : ℕ) (hz : z < L.selectMailbox) : mid z = m z :=
    hFrame z (by omega) (Or.inl (by change z < L.powDiv; omega))
      (Or.inl (by change z < L.powers; omega)) (Or.inl hz)
  have hRows' (i : ℕ) (hi : i < (samplerScheduleInputRows native schedule).length) :
        mid ((c.input : ℤ)+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].1 ∧
        mid ((c.input : ℤ)+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[i].2 := by
    have hN : native.length = events.length := selectorHighOwnerCacheNativeEvents_length ..
    have hi' : i < events.length*schedule.length := by
      simpa only [samplerScheduleInputRows_length,hN] using hi
    have hSrc := hReady.source
    rw [hEvents,hCount,Nat.mul_comm schedule.length] at hSrc
    obtain ⟨h₀,h₁⟩ := hRows i hi
    have hM₀ := hRead (c.input+2*i) (by omega)
    have hM₁ := hRead (c.input+2*i+1) (by omega)
    constructor
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        hM₀.trans (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h₀)
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        hM₁.trans (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h₁)
  have hCover' (i : Fin events.length) : mid ((((L.cover+i.val) : ℕ) : ℤ)) =
      wd w (if cover events[i] then 1 else 0) :=
    (hRead (L.cover+i.val) (by have := i.isLt; omega)).trans (hCover i)
  have hCapFit : c.cap < c.width*c.depth := by rw [Nat.mul_comm]; omega
  have hInputs := selectorHighOwnerCacheSplitInput_all S c (q := q) (pos := pos) (s := p.round) cover hit events schedule candidateDefault mid
    hReady hCount hEvents (fun i hi => (hRows' i hi).2) hPow hPower hCover' hNumericCap
    hRank hRankBits hExponent hExpBits hCapFit
  have hMail' (i : Fin 20) :
      mid ((L.selectMailbox : ℤ)+i.val) = BitVec.ofInt w
        ((selectorHighOwnerSelectMailboxWords layout c.eligible c.margin c.input record
          events.length schedule.length)[i.val]'(by exact i.isLt)) := by
    have h := hMail i
    fin_cases i <;> simpa [L,hEvents,hCount,selectorHighOwnerSelectMailboxWords] using h
  obtain ⟨result,cacheSlack,hCS,hEval,hChoices,cached,hCtrl,hLow,hSaved,hNeg,hPost⟩ :=
    selectorHighOwnerCacheSplitSelect_continue S c p cover hit events schedule eventDefault candidateDefault
      before after mid layout record (t := t+launchSlack) hProc hReady hCount hEvents hNodup hArena hRawSpace
      hDepth hRate hDen hWidth hBits hCapacity hQ hEventWord hLoc hBefore hCode hControl hInputs
      hLayout hSelectWidth hDoubleRadix hSelectDepth hCandCount hSource hOutEnd hRecord hRecordEnd
      hGeom hCacheAfter hTake hTotal hCap hStack hNonempty hMail' hRows'
  obtain ⟨⟨state,hStartFinal,hFrameFinal⟩,hPin⟩ := hCtrl
  have hLocSource : state.loc 1 = c.input := by
    obtain ⟨a,b,e,hFrame₀⟩ := hFrameFinal
    exact congrFun hFrame₀ 1
  have hBeforeSource (z : ℕ) (hz : 76 ≤ z) (hi : z < c.input) : result z = m z := by
    have hSrc := hReady.source
    have hLeft : (c.input : ℤ) ≤ layout.left := by
      have hNonneg : 0 ≤ 2*(events.length : ℤ)*schedule.length := by positivity
      omega
    have hOut : (c.input : ℤ) ≤ out := le_add_of_nonneg_right (by positivity)
    exact (hPost z (by omega) (by omega) (Or.inl (by omega))).trans
      ((hPin z (Or.inl (by omega))).trans (hRead z (by omega)))
  refine ⟨result,launchSlack+cacheSlack,?_,?_,hChoices,cached,state,
    hStartFinal.toFramed,hStartFinal.bounded,hLocSource,hBeforeSource,hLow,hSaved,hNeg,hPost⟩
  · change cacheSlack ≤ cacheFuel at hCS
    omega
  · intro output hOutput
    rw [hExec]
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,prep,select,cacheFuel,tick] using
      hEval output (by simpa only [Nat.add_assoc] using hOutput)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitEventBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 600000 in
/-- The native per-candidate event writer and the sampler share the same
address order and the same layout-defined cache bases. -/
theorem selectorHighOwnerCacheSplitRows_frame {w : ℕ} {Z : Sizes w} {q : ℕ}
    {out : State} {raw : ℤ → BitVec w} {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C)
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hFrame : Framed Z out q raw)
    (hFit : c.input+c.count*(2*c.events) ≤ Z.lim.space)
    (hRows : ∀ (j : Fin schedule.length) (i : Fin events.length),
      out.mem (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
      out.mem (c.input+j.val*(2*c.events)+2*i.val+1) =
        (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)) :
    let native := c.nativeEvents cover hit events schedule
    ∀ k (hk : k < (samplerScheduleInputRows native schedule).length),
      raw ((c.input : ℤ)+2*(k : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].1 ∧
      raw ((c.input : ℤ)+2*(k : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].2 := by
  intro native
  have hN : native.length = events.length := selectorHighOwnerCacheNativeEvents_length ..
  apply selectorHighOwnerSamplerInputRows_read
  intro j hj i hi
  let j' : Fin schedule.length := ⟨j,hj⟩
  let i' : Fin events.length := ⟨i,by simpa only [hN] using hi⟩
  have hBound : c.input+j*(2*c.events)+2*i+1 < Z.lim.space := by
    have hJ : j < c.count := by rw [hCount]; exact hj
    have hI : i < c.events := by rw [hEvents]; exact i'.isLt
    have hMul := Nat.mul_le_mul_right (2*c.events) (Nat.succ_le_of_lt hJ)
    rw [Nat.succ_mul] at hMul
    omega
  have hAddr : (c.input : ℤ)+2*((j*native.length+i : ℕ) : ℤ) =
      ((c.input+j*(2*c.events)+2*i : ℕ) : ℤ) := by
    push_cast
    rw [hEvents,hN]
    ring
  obtain ⟨hBase,hTake⟩ := hRows j' i'
  rw [hAddr,← Nat.cast_one,← Nat.cast_add]
  refine ⟨(hFrame.rel.mem _ (by omega)).trans ?_,(hFrame.rel.mem _ hBound).trans ?_⟩
  · simpa only [native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn,Fin.getElem_fin,i',j',wd] using
      congrArg (wd w) hBase
  · simpa only [native,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn,Fin.getElem_fin,i',j',wd] using
      congrArg (wd w) hTake

theorem selectorHighOwnerCacheSplitCover_frame {w : ℕ} {Z : Sizes w} {q : ℕ}
    {out : State} {raw : ℤ → BitVec w} {E : Type*}
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (events : List E)
    (hEvents : c.events = events.length) (hFrame : Framed Z out q raw)
    (hFit : (c.splitLayout Z.lim.space).cover+c.events ≤ Z.lim.space)
    (hCover : ∀ i : Fin events.length, out.mem ((c.splitLayout Z.lim.space).cover+i.val) =
      if cover events[i] then 1 else 0) :
    ∀ i : Fin events.length,
      raw ((((c.splitLayout Z.lim.space).cover+i.val) : ℕ) : ℤ) =
        wd w (if cover events[i] then 1 else 0) := by
  intro i
  have hi := i.isLt
  exact (hFrame.rel.mem _ (by omega)).trans (congrArg (wd w) (hCover i))

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitEventPrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- Invoke the native event table writer using its two extra context
arguments, then return the exact frame of the split-cache preparer. -/
def selectorHighOwnerCacheSplitEventPrepareBody (pEvent : ℕ) : Stmt :=
  .call pEvent [v 29,v 26,v 1,v 32,v 28,v 33] 3 ;;
  .set 3 (k 0) ;;
  .set 32 (k 0) ;;
  .set 33 (k 0)

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerCacheSplitEventPrepare_ends {lim : Limits} {P : Program}
    {d pEvent bases ctx fuel : ℕ} {μ : ℕ → ℤ} {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (layout : SamplerTraversalLayout) (record : ℤ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit] (events : List E) (schedule : List C)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth)
    (hOne : 1 ≤ lim.word) (hCountWord : (c.count : ℤ) ≤ lim.word)
    (hEventWord : (c.events : ℤ) ≤ lim.word) (hSource : c.input ≤ lim.space)
    (hBases : bases ≤ lim.space) (hCover : (c.splitLayout lim.space).cover ≤ lim.space)
    (hCtx : ctx ≤ lim.space)
    (hTable : Meets lim P pEvent (d+1)
      [c.count,c.events,c.input,bases,(c.splitLayout lim.space).cover,ctx] μ fuel
      (fun _ out =>
        (∀ (j : Fin schedule.length) (i : Fin events.length),
          out (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
          out (c.input+j.val*(2*c.events)+2*i.val+1) =
            (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)) ∧
        SameOutside μ out c.input (c.count*(2*c.events)))) :
    let args := c.splitPrepareArgs lim.space layout record
    Ends lim P d (selectorHighOwnerCacheSplitEventPrepareBody pEvent)
      ⟨frame (args++[(bases : ℤ),ctx]),μ⟩ (fuel+25)
      (fun out => out.loc = frame args ∧
        (∀ (j : Fin schedule.length) (i : Fin events.length),
          out.mem (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
          out.mem (c.input+j.val*(2*c.events)+2*i.val+1) =
            (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)) ∧
        SameOutside μ out.mem c.input (c.count*(2*c.events))) := by
  intro args
  let L := c.splitLayout lim.space
  have hArgs : args =
    [layout.left,c.input,c.events,0,L.takes,0,c.cap,c.margin,c.eligible,L.fr,L.powDiv,c.bits,
      L.remainder,c.depth,c.width,0,L.powers,L.mail,L.factors,c.scan,L.divider,(2^c.depth : ℕ),
      layout.right,layout.table,record,-(c.events : ℤ),c.events,c.origin,(c.splitLayout lim.space).cover,c.count,L.backup,L.selectMailbox] := rfl
  unfold selectorHighOwnerCacheSplitEventPrepareBody
  light_call hTable using hArgs with ret mem hPost
  light_set 0
  light_set 0
  refine Ends.setTo 0 ?_ ?_ (by light_time)
  · refine ⟨?_,hPost⟩
    funext i
    simp only [frame_setLocal]
    by_cases h33 : i = 33
    · subst i; rfl
    by_cases h32 : i = 32
    · subst i; rfl
    by_cases h3 : i = 3
    · subst i; rfl
    simp only [if_neg h33,if_neg h32,if_neg h3]
    by_cases hi : i < args.length
    · unfold frame
      rw [List.getD_eq_getElem _ _ (by simp; omega),List.getD_eq_getElem _ _ hi,
        List.getElem_append_left hi]
    · have hLen : args.length = 32 := by rw [hArgs]; rfl
      have hi' : (args++[(bases : ℤ),ctx]).length ≤ i := by simp [hLen]; omega
      unfold frame
      rw [List.getD_eq_default _ _ hi',List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
  · light_side

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitEventLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- The event-table phase transfers real physical rows and cover words to
the next sampler phase's initial compiler state. -/
theorem selectorHighOwnerCacheSplitEventLaunch_continue {w : ℕ} (S : Setting w)
    {C E : Type*} [DecidableEq C] (c : SelectorHighOwnerCacheConfig)
    (layout : SamplerTraversalLayout) (record : ℤ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C)
    {next : Stmt} {d q pos t pEvent bases ctx fuel : ℕ} {μ : ℕ → ℤ} {initial : ℤ → BitVec w}
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : d < S.lim.depth)
    (hOne : 1 ≤ S.lim.word) (hCountWord : (c.count : ℤ) ≤ S.lim.word)
    (hEventWord : (c.events : ℤ) ≤ S.lim.word)
    (hSrcEnd : c.input+c.count*(2*c.events) ≤ S.lim.space)
    (hBases : bases ≤ S.lim.space) (hCoverFit : (c.splitLayout S.lim.space).cover+c.events ≤ S.lim.space)
    (hCtx : ctx ≤ S.lim.space)
    (hCoverApart : c.input+c.count*(2*c.events) ≤ (c.splitLayout S.lim.space).cover)
    (hCoverRead : ∀ i : Fin events.length,
      μ ((c.splitLayout S.lim.space).cover+i.val) = if cover events[i] then 1 else 0)
    (hTable : Meets S.lim S.P pEvent (d+1)
      [c.count,c.events,c.input,bases,(c.splitLayout S.lim.space).cover,ctx] μ fuel
      (fun _ out =>
        (∀ (j : Fin schedule.length) (i : Fin events.length),
          out (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
          out (c.input+j.val*(2*c.events)+2*i.val+1) =
            (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)) ∧
        SameOutside μ out c.input (c.count*(2*c.events))))
    (hStart : Start S d (selectorHighOwnerCacheSplitEventPrepareBody pEvent)
      ⟨frame (c.splitPrepareArgs S.lim.space layout record++[(bases : ℤ),ctx]),μ⟩ pos q initial)
    (hCode : CodeAt S.code (pos+(selectorHighOwnerCacheSplitEventPrepareBody pEvent).size S.F)
      (compileStmt S.toCodeLayout next
        (pos+(selectorHighOwnerCacheSplitEventPrepareBody pEvent).size S.F)))
    (hBelow : pos+(selectorHighOwnerCacheSplitEventPrepareBody pEvent).size S.F+
      next.size S.F ≤ S.disp)
    (hWidth : next.width ≤ S.F) :
    let nextPc := pos+(selectorHighOwnerCacheSplitEventPrepareBody pEvent).size S.F
    let tick := stepsPerStep S.disp*(fuel+25)
    let native := c.nativeEvents cover hit events schedule
    ∃ (mid : ℤ → BitVec w) (mem : ℕ → ℤ) (slack : ℕ), slack ≤ tick ∧
      EndStatement.exec S.code (t+tick) pos initial =
        EndStatement.exec S.code (t+slack) nextPc mid ∧
      Start S d next
        ⟨frame (c.splitPrepareArgs S.lim.space layout record),mem⟩ nextPc q mid ∧
      (∀ i : Fin events.length,
        mid ((((c.splitLayout S.lim.space).cover+i.val) : ℕ) : ℤ) =
          wd w (if cover events[i] then 1 else 0)) ∧
      ∀ k (hk : k < (samplerScheduleInputRows native schedule).length),
        mid ((c.input : ℤ)+2*(k : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].1 ∧
        mid ((c.input : ℤ)+2*(k : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].2 := by
  intro nextPc tick native
  have hLight := selectorHighOwnerCacheSplitEventPrepare_ends c layout record cover hit events schedule
    hSpace hDepth hOne hCountWord hEventWord (by omega) hBases (by omega) hCtx hTable
  obtain ⟨out,k,hRun,hk,hLoc,hRead,hSame⟩ := hLight
  have hBound := hRun.bounded hStart.bounded
  obtain ⟨mid,out',slack,hFuel,hEq,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (Q := (· = out)) (t := t) S hStart ⟨out,k,hRun,hk,rfl⟩
  subst out'
  have hState : out = ⟨frame (c.splitPrepareArgs S.lim.space layout record),out.mem⟩ := by
    cases out
    exact congrArg (fun loc => State.mk loc _) hLoc
  have hNext : Start S d next
      out nextPc q mid := ⟨hFrame,hCode,hBelow,hWidth,hBound,hStart.room⟩
  refine ⟨mid,out.mem,slack,hFuel,hExec,hState ▸ hNext,?_,?_⟩
  · apply selectorHighOwnerCacheSplitCover_frame c cover events hEvents hFrame hCoverFit
    intro i
    exact (hSame _ (Or.inr (by omega))).trans (hCoverRead i)
  · exact selectorHighOwnerCacheSplitRows_frame c cover hit events schedule hCount hEvents hFrame hSrcEnd hRead

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheSplitLabelTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

set_option maxHeartbeats 650000 in
/-- Use the verified native label-incidence and quota scans directly as
the input loader of the split-cache sampler. -/
theorem selectorHighOwnerCacheSplitLabelTable_meets {lim : Limits} {P : Program}
    {d entry pCandidate pHit pPair pQuota pPriv pOrd pPrivSite pOrdSite pClassify
      size bases ctx ownerBase recordBase : ℕ} {μ : ℕ → ℤ}
    (c : SelectorHighOwnerCacheConfig)
    (events : List (SelectorHighOwnerLabelEvent size))
    (schedule : List (Fin size → Option (Bool × Bool)))
    (hEventLen : events.length = c.events) (hCount : schedule.length = c.count)
    (event : ℕ → SelectorHighOwnerLabelEvent size) (owner : ℕ → Fin size → Option (Bool × Bool))
    (q b : ℕ → ℕ) (cover : SelectorHighOwnerLabelEvent size → Bool)
    (hEvent : ∀ i : Fin events.length, event i.val = events[i])
    (hCand : ∀ j : Fin schedule.length, owner j.val = schedule[j])
    (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (he : P[entry]? = some (selectorHighOwnerEventTableBody pCandidate))
    (hEntry : P[pCandidate]? = some (selectorHighOwnerEventCandidateBody pHit pPair))
    (hHit : P[pHit]? = some (selectorHighOwnerLabelEventHitBody pQuota))
    (hPair : P[pPair]? = some selectorHighOwnerEventPairBody)
    (hQuota : P[pQuota]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+5 < lim.depth) (hDst : c.input+c.count*(2*c.events) ≤ lim.space)
    (hCountWord : (c.count : ℤ) ≤ lim.word) (hWidth : ((2*c.events : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hRecord : recordBase+4*c.events ≤ lim.space)
    (hOwner : ownerBase+c.count*size ≤ lim.space)
    (hBases : bases+c.events ≤ lim.space) (hCovers : (c.splitLayout lim.space).cover+c.events ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hB : Apart c.input (c.count*(2*c.events)) bases c.events) (hC : Apart c.input (c.count*(2*c.events)) (c.splitLayout lim.space).cover c.events)
    (hCtxSep : Apart c.input (c.count*(2*c.events)) ctx 3)
    (hRecordSep : Apart c.input (c.count*(2*c.events)) recordBase (4*c.events))
    (hOwnerSep : Apart c.input (c.count*(2*c.events)) ownerBase (c.count*size))
    (hQFit : ∀ i < c.events, q i+size ≤ lim.space)
    (hBFit : ∀ i < c.events, b i+size ≤ lim.space)
    (hQSep : ∀ i < c.events, Apart c.input (c.count*(2*c.events)) (q i) size)
    (hBSep : ∀ i < c.events, Apart c.input (c.count*(2*c.events)) (b i) size)
    (hBase : ∀ i < c.events, μ (bases+i) = (c.base i : ℤ) ∧ (c.base i : ℤ) ≤ lim.word)
    (hCover : ∀ i < c.events, μ ((c.splitLayout lim.space).cover+i) = if cover (event i) then 1 else 0)
    (hCtxData : Seg μ ctx [size,ownerBase,recordBase])
    (hRecData : ∀ i < c.events, Seg μ (recordBase+4*i)
      [q i,b i,(selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1,
        (selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2])
    (hQuota0 : ∀ i < c.events, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1 : ℤ) ≤ lim.word)
    (hQuota1 : ∀ i < c.events, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2 : ℤ) ≤ lim.word)
    (hQB : ∀ i < c.events, ∀ k : Fin size,
      μ (q i+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).1 k) ∧
      μ (b i+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).2 k))
    (hWords : ∀ j < c.count, ∀ k : Fin size,
      μ (ownerBase+j*size+k.val) = selectorHighAnchorLetterCode (owner j k))
    (hMask : ∀ j < c.count, alignedBasePrivateSites (owner j) = mask) :
    let hit := selectorHighOwnerLabelEventHit mask j₀ j₁
    Meets lim P entry d [c.count,c.events,c.input,bases,(c.splitLayout lim.space).cover,ctx] μ
      (c.count*(c.events*(2*selectorHighOwnerSiteFoldTime size 60+205)+75)+20)
      (fun _ out => (∀ (j : Fin schedule.length) (i : Fin events.length),
        out (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
        out (c.input+j.val*(2*c.events)+2*i.val+1) =
          (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)) ∧
        SameOutside μ out c.input (c.count*(2*c.events))) := by
  intro hit
  have h := selectorHighOwnerLabelEventTable_meets (d := d) event owner c.base q b cover mask j₀ j₁
    he hEntry hHit hPair hQuota hPriv hOrd hPrivSite hOrdSite hClassify hDepth hDst
    hCountWord hWidth hCtx hRecord hOwner hBases hCovers hSpace hFour hB hC hCtxSep hRecordSep
    hOwnerSep hQFit hBFit hQSep hBSep hBase hCover hCtxData hRecData hQuota0 hQuota1 hQB hWords hMask
  exact h.mono le_rfl fun _ _ ⟨hRows,hSame⟩ => ⟨fun j i => by
    have hj : j.val < c.count := hCount ▸ j.isLt
    have hi : i.val < c.events := hEventLen ▸ i.isLt
    simpa only [hEvent i,hCand j] using hRows j.val hj i.val hi,hSame⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheLabelSample` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

abbrev SelectorHighOwnerLabelWord (size : ℕ) := Fin size → Option (Bool × Bool)

def selectorHighOwnerLabelSampleEvents {size : ℕ}
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (bases queries : Finset (SelectorHighOwnerLabelWord size))
    (mask : Finset (Fin size)) (l d : ℕ) : Finset (SelectorHighOwnerLabelEvent size) :=
  letI : DecidablePred (fun p : SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d) :=
      fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  (incidences.filter fun p =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d).disjSum
      (bases.disjSum queries)

private def selectorHighOwnerSampleMembers {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (e : SelectorHighOwnerLabelEvent size) : Finset (SelectorHighOwnerLabelWord size) :=
  Finset.univ.filter (selectorHighOwnerLabelEventHit mask j₀ j₁ e)

/-- Event enumeration order does not affect the conditioned label sample.
A native producer may use any duplicate-free enumeration of these events. -/
theorem selectorHighOwnerLabelSample_indexed {size count : ℕ}
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (bases queries : Finset (SelectorHighOwnerLabelWord size))
    (mask : Finset (Fin size)) (h τ l d j₀ j₁ margin : ℕ)
    (index : Fin count ≃ ↥(selectorHighOwnerLabelSampleEvents incidences bases queries mask l d)) :
    let table := selectorHighOwnerLabelSampleEvents incidences bases queries mask l d
    let eligible := 4^l*((τ-d).choose j₀*(size-h).choose j₁)*3^(j₀+j₁)
    alignedUniformSampleIndexedUsing table index selectorHighOwnerEventCover
      (selectorHighOwnerLabelEventHit mask j₀ j₁) (alignedOwnerLabelSchedule mask)
      (alignedOwnerLabelSchedule_nodup mask) eligible margin =
        alignedProfileLabelSample incidences bases queries mask h τ l d j₀ j₁ margin := by
  intro table eligible
  rw [alignedUniformSampleIndexedUsing_correct _ _ _ _ _
    (selectorHighOwnerSampleMembers mask j₀ j₁) (by simp [selectorHighOwnerSampleMembers])]
  unfold alignedProfileLabelSample
  dsimp only
  rw [alignedUniformSampleIndexedUsing_correct _ _ _ _ _
    (selectorHighOwnerSampleMembers mask j₀ j₁) ?_]
  · have he : Fintype.card (Fin size) = size := Fintype.card_fin _
    have hCover : selectorHighOwnerEventCover (size := size) =
        Sum.elim (fun _ => true) (fun _ => false) := by
      funext e
      cases e <;> rfl
    rw [hCover]
    simp only [eligible,he]
    rfl
  · intro e w
    simp only [selectorHighOwnerSampleMembers,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases e with ⟨q,b⟩ | (b | q)
    · rfl
    · change _ ↔ w ∈ alignedProfileLabelLimit mask j₀ j₁ (.inl b)
      change (alignedBasePrivateSites w = mask ∧
        (alignedOwnerRelabelSites (fun _ => none) w b true).card = j₀+j₁) ↔ _
      simp [alignedProfileLabelLimit]
    · change (alignedBasePrivateSites w = mask ∧
        (alignedOwnerRelabelSites q w q false).card = j₁) ↔
        w ∈ alignedProfileLabelLimit mask j₀ j₁ (.inr q)
      simp [alignedProfileLabelLimit]

theorem selectorHighOwnerEventListEquiv_apply {E : Type*} [DecidableEq E]
    (events : List E) (hUnique : events.Nodup) :
    ∃ index : Fin events.length ≃ ↥events.toFinset,
      ∀ i : Fin events.length, (index i).val = events[i] := by
  classical
  let f (i : Fin events.length) : ↥events.toFinset :=
    ⟨events[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
  have hInj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hUnique.getElem_inj_iff.mp (congrArg Subtype.val hij)
  have hSurj : Function.Surjective f := by
    intro e
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp e.property)
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,fun _ => rfl⟩

open Classical in
/-- The verified sampler's native event weights and choices select exactly
the profiled combinatorial label catalog, in any verified event order. -/
theorem selectorHighOwnerCacheLabelSample_selected {size : ℕ} (c : SelectorHighOwnerCacheConfig)
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (bases queries : Finset (SelectorHighOwnerLabelWord size)) (mask : Finset (Fin size))
    (h τ l d j₀ j₁ : ℕ) (events : List (SelectorHighOwnerLabelEvent size))
    (hUnique : events.Nodup)
    (hEvents : events.toFinset = selectorHighOwnerLabelSampleEvents incidences bases queries mask l d)
    (hEligible : c.eligible = 4^l*((τ-d).choose j₀*(size-h).choose j₁)*3^(j₀+j₁))
    (hRate : c.margin < c.eligible)
    (hCap : ∀ e ∈ events, selectorHighSamplerEventBound selectorHighOwnerEventCover
      (selectorHighOwnerLabelEventHit mask j₀ j₁) (alignedOwnerLabelSchedule mask)
        c.eligible c.margin e ≤ c.cap) :
    let schedule := alignedOwnerLabelSchedule mask
    let cache := c.nativeEvents selectorHighOwnerEventCover (selectorHighOwnerLabelEventHit mask j₀ j₁)
      events schedule
    (samplerScheduleSelected schedule
      (samplerScheduleChoices c.eligible c.margin c.cap c.cap schedule
        (cache.map SamplerCacheEvent.scheduleWeight))).toFinset =
      alignedProfileLabelSample incidences bases queries mask h τ l d j₀ j₁ c.margin := by
  intro schedule cache
  obtain ⟨eventIndex,hRead⟩ := selectorHighOwnerEventListEquiv_apply events hUnique
  have hLen : cache.length = events.length := selectorHighOwnerCacheNativeEvents_length ..
  let index := (finCongr hLen).trans (eventIndex.trans (Equiv.subtypeEquivRight (fun e => by rw [hEvents])))
  have hIndex (i : Fin cache.length) : (index i).val = events[finCongr hLen i] := hRead _
  have hNative (i : Fin cache.length) : cache[i.val] =
      {base := c.base i.val, digits := [],
        weight := 2^(c.cap-selectorHighSamplerEventBound selectorHighOwnerEventCover
          (selectorHighOwnerLabelEventHit mask j₀ j₁) schedule c.eligible c.margin
          (index i).val),
        take := selectorHighSamplerEventTake selectorHighOwnerEventCover
          (selectorHighOwnerLabelEventHit mask j₀ j₁) (index i).val} := by
    rw [hIndex i]
    simp only [cache,SelectorHighOwnerCacheConfig.nativeEvents,List.getElem_ofFn,Fin.getElem_fin]
    rfl
  rw [selectorHighSamplerEvents_selected cache _ index selectorHighOwnerEventCover
    (selectorHighOwnerLabelEventHit mask j₀ j₁) schedule (alignedOwnerLabelSchedule_nodup mask)
    c.eligible c.margin c.cap hRate
    (fun i x => by rw [hNative]) (fun i => by rw [hNative])
    (fun i => hCap _ (by rw [hIndex]; exact List.getElem_mem (finCongr hLen i).isLt))]
  rw [hEligible]
  exact selectorHighOwnerLabelSample_indexed incidences bases queries mask h τ l d j₀ j₁ c.margin index

theorem selectorHighOwnerLabelSchedule_rank {size : ℕ} (mask : Finset (Fin size))
    (i : Fin (alignedOwnerLabelSchedule mask).length) :
    (alignedOwnerLabelSchedule mask)[i.val] = alignedIndexedOwnerWord mask i.val := by
  have hi : i.val < 4^(maskᶜ : Finset (Fin size)).card := by
    simpa [alignedOwnerLabelSchedule] using i.isLt
  unfold alignedIndexedOwnerWord
  rw [dif_pos hi]
  simp [alignedOwnerLabelSchedule,alignedFixedOwnerRank]

/-- The native sampler already writes in the numeric rank order required
by the membership compactor. Each raw read is the exact selected bit for
that physical owner-word rank. -/
theorem selectorHighOwnerLabelSample_rankBits {w size : ℕ}
    (mask : Finset (Fin size)) (choices : List Bool)
    (hLen : choices.length = (alignedOwnerLabelSchedule mask).length)
    (sample : Finset (SelectorHighOwnerLabelWord size))
    (hSample : (samplerScheduleSelected (alignedOwnerLabelSchedule mask) choices).toFinset = sample)
    (result : ℤ → BitVec w) (base : ℤ)
    (hChoice : ∀ j (hj : j < choices.length), result (base+j) = BitVec.ofNat w choices[j].toNat) :
    ∀ i : Fin (4^(maskᶜ : Finset (Fin size)).card),
      result (base+i.val) = BitVec.ofNat w
        (if alignedIndexedOwnerWord mask i.val ∈ sample then 1 else 0) := by
  intro i
  let schedule := alignedOwnerLabelSchedule mask
  have hSize : schedule.length = 4^(maskᶜ : Finset (Fin size)).card := by simp [schedule,alignedOwnerLabelSchedule]
  let j : Fin schedule.length := ⟨i.val,by rw [hSize]; exact i.isLt⟩
  have hj : j.val < choices.length := by rw [hLen]; exact j.isLt
  have hWord : schedule[j.val] = alignedIndexedOwnerWord mask i.val := selectorHighOwnerLabelSchedule_rank mask j
  have hMem : alignedIndexedOwnerWord mask i.val ∈ sample ↔ choices[j.val] = true := by
    rw [← hSample,List.mem_toFinset,selectorHighSamplerSelected_mem _ _ hLen]
    constructor
    · rintro ⟨k,hk,hBit⟩
      have hUnique : schedule.Nodup := alignedOwnerLabelSchedule_nodup mask
      have hjk : k = j := by
        apply Fin.ext
        exact hUnique.getElem_inj_iff.mp (hk.trans hWord.symm)
      subst k
      exact hBit
    · intro hBit
      exact ⟨j,hWord,hBit⟩
  rw [hChoice i.val hj]
  have hMem' : alignedIndexedOwnerWord mask i.val ∈ sample ↔ choices[i.val] = true := hMem
  cases h : choices[i.val] <;> simp [hMem',h]

/-- Rank-space view of the sampled catalog, ready for stable compaction. -/
def selectorHighOwnerLabelRankSample {size : ℕ} (mask : Finset (Fin size))
    (sample : Finset (SelectorHighOwnerLabelWord size)) : Finset (Fin (4^(maskᶜ : Finset (Fin size)).card)) :=
  Finset.univ.filter (fun rank => alignedIndexedOwnerWord mask rank.val ∈ sample)

theorem selectorHighOwnerLabelRankSample_exact {size : ℕ} (mask : Finset (Fin size))
    (sample : Finset (SelectorHighOwnerLabelWord size)) :
    (selectorHighOwnerLabelRankSample mask sample).image Fin.val =
      alignedSampledLabelIndices mask sample := by
  ext i
  constructor
  · intro hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have hMem : alignedIndexedOwnerWord mask k.val ∈ sample := by
      simpa [selectorHighOwnerLabelRankSample] using hk
    let owner := (alignedFixedOwnerRank mask).symm k
    have hWord : alignedIndexedOwnerWord mask k.val = owner.val := by
      unfold alignedIndexedOwnerWord
      rw [dif_pos k.isLt]
    have h := (alignedSampledLabelIndices_decode mask sample owner.val (hWord ▸ hMem) owner.property).1
    have he : alignedFixedOwnerRank mask owner = k := Equiv.apply_symm_apply _ _
    simpa only [he] using h
  · intro hi
    unfold alignedSampledLabelIndices at hi
    obtain ⟨owner,howner,hrank⟩ := Finset.mem_map.mp hi
    have hom := Finset.mem_filter.mp owner.property
    let k := alignedFixedOwnerRank mask ⟨owner.val,hom.2⟩
    have hk : k.val = i := hrank
    refine Finset.mem_image.mpr ⟨k,?_,hk⟩
    simp only [selectorHighOwnerLabelRankSample,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold alignedIndexedOwnerWord
    rw [dif_pos k.isLt]
    exact (Equiv.symm_apply_apply (alignedFixedOwnerRank mask) ⟨owner.val,hom.2⟩).symm ▸ hom.1

/-- Decode the physically returned choice words in the membership region
without rearranging them or traversing candidate words again. -/
theorem selectorHighOwnerLabelRankSample_read {w size : ℕ}
    (lim : Light.Limits) (mask : Finset (Fin size)) (sample : Finset (SelectorHighOwnerLabelWord size))
    (result : ℤ → BitVec w) (base : ℕ)
    (hWord : 2 ≤ w) (hFit : base+4^(maskᶜ : Finset (Fin size)).card ≤ lim.space)
    (hRaw : ∀ i : Fin (4^(maskᶜ : Finset (Fin size)).card),
      result ((base : ℤ)+i.val) = BitVec.ofNat w
        (if alignedIndexedOwnerWord mask i.val ∈ sample then 1 else 0)) :
    ∀ i : Fin (4^(maskᶜ : Finset (Fin size)).card),
      oracleBoundedRawHeap lim result (base+i.val) = if i ∈ selectorHighOwnerLabelRankSample mask sample then 1 else 0 := by
  intro i
  have hi := i.isLt
  rw [oracleBoundedRawHeap_read (by omega),Nat.cast_add,hRaw i]
  simp only [selectorHighOwnerLabelRankSample,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · exact BitVec.toInt_one (by omega)
  · exact BitVec.toInt_zero

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelEventDescriptorJoin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- The descriptor writer uses the zero word for base caps and shares
the query word on the two sides of a query cap. -/
def selectorHighOwnerEventWordAddresses {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (q b zeroBase : ℕ) : ℕ × ℕ :=
  match event with
  | .inl _ => (q,b)
  | .inr (.inl _) => (zeroBase,b)
  | .inr (.inr _) => (q,q)

theorem selectorHighOwnerEventDescriptorWords_resolved {size : ℕ}
    (event : SelectorHighOwnerLabelEvent size) (q b zeroBase j₀ j₁ : ℕ) :
    selectorHighOwnerEventDescriptorWords event q b zeroBase j₀ j₁ =
      let p := selectorHighOwnerEventWordAddresses event q b zeroBase
      let quota := selectorHighOwnerLabelEventQuotas event j₀ j₁
      [(p.1 : ℤ),(p.2 : ℤ),quota.1,quota.2] := by
  rcases event with _ | (_ | _) <;> rfl

theorem selectorHighOwnerEventWordAddresses_read {size : ℕ} {μ out : ℕ → ℤ}
    (event : SelectorHighOwnerLabelEvent size) (q b zeroBase : ℕ)
    (hQ : ∀ k : Fin size, μ (q+k.val) =
      selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).1 k))
    (hB : ∀ k : Fin size, μ (b+k.val) =
      selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).2 k))
    (hZero : ∀ k : Fin size, μ (zeroBase+k.val) = selectorHighAnchorLetterCode none)
    (hKeepQ : ∀ k : Fin size, out (q+k.val) = μ (q+k.val))
    (hKeepB : ∀ k : Fin size, out (b+k.val) = μ (b+k.val))
    (hKeepZero : ∀ k : Fin size, out (zeroBase+k.val) = μ (zeroBase+k.val)) :
    let p := selectorHighOwnerEventWordAddresses event q b zeroBase
    ∀ k : Fin size,
      out (p.1+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).1 k) ∧
      out (p.2+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords event).2 k) := by
  intro p k
  have hq := (hKeepQ k).trans (hQ k)
  have hb := (hKeepB k).trans (hB k)
  have hz := (hKeepZero k).trans (hZero k)
  rcases event with _ | (_ | _) <;> exact ⟨by first | exact hq | exact hz,by first | exact hb | exact hq⟩

/-- Descriptor data consumed by the native candidate/event table. -/
structure SelectorHighOwnerDescriptorHeap {size : ℕ} (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (out : ℕ → ℤ) (event : ℕ → SelectorHighOwnerLabelEvent size)
    (address : ℕ → ℕ × ℕ) (j₀ j₁ desc bases : ℕ) : Prop where
  descriptor : ∀ i < c.events, Seg out (desc+4*i)
    [(address i).1,(address i).2,(selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1,
      (selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2]
  base : ∀ i < c.events, out (bases+i) = (c.base i : ℤ) ∧ (c.base i : ℤ) ≤ lim.word
  cover : ∀ i < c.events, out ((c.splitLayout lim.space).cover+i) =
    if selectorHighOwnerEventCover (event i) then 1 else 0
  words : ∀ i < c.events, ∀ k : Fin size,
    out ((address i).1+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).1 k) ∧
    out ((address i).2+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).2 k)

set_option maxHeartbeats 800000 in
/-- The actual descriptor batch establishes the event-table input in
one pass over source triples, including the resolved word pointers. -/
theorem selectorHighOwnerLabelEventDescriptors_meets {lim : Limits} {P : Program}
    {d entry pRow size src zeroBase j₀ j₁ desc bases : ℕ} {μ : ℕ → ℤ}
    (c : SelectorHighOwnerCacheConfig)
    (event : ℕ → SelectorHighOwnerLabelEvent size) (q b : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerLabelEventDescriptorBatchBody pRow))
    (hRow : P[pRow]? = some selectorHighOwnerLabelEventDescriptorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hSrc : src+3*c.events ≤ lim.space) (hDesc : desc+4*c.events ≤ lim.space)
    (hBases : bases+c.events ≤ lim.space)
    (hCovers : (c.splitLayout lim.space).cover+c.events ≤ lim.space)
    (hCache : c.origin+c.events*c.width ≤ lim.space)
    (hZero : zeroBase+size ≤ lim.space) (hJ : (j₀ : ℤ)+j₁ ≤ lim.word)
    (hDS : Apart desc (4*c.events) src (3*c.events)) (hBS : Apart bases c.events src (3*c.events))
    (hCS : Apart (c.splitLayout lim.space).cover c.events src (3*c.events))
    (hDB : Apart desc (4*c.events) bases c.events)
    (hDC : Apart desc (4*c.events) (c.splitLayout lim.space).cover c.events)
    (hBC : Apart bases c.events (c.splitLayout lim.space).cover c.events)
    (hInput : ∀ i < c.events, Seg μ (src+3*i) [selectorHighOwnerEventTag (event i),q i,b i])
    (hQ : ∀ i < c.events, q i+size ≤ lim.space)
    (hB : ∀ i < c.events, b i+size ≤ lim.space)
    (hQWord : ∀ i < c.events, ∀ k : Fin size, μ (q i+k.val) =
      selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).1 k))
    (hBWord : ∀ i < c.events, ∀ k : Fin size, μ (b i+k.val) =
      selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).2 k))
    (hZeroWord : ∀ k : Fin size, μ (zeroBase+k.val) = selectorHighAnchorLetterCode none)
    (hWordFree : ∀ z, (∃ i < c.events, z ∈ Finset.Ico (q i) (q i+size) ∨
        z ∈ Finset.Ico (b i) (b i+size)) ∨ z ∈ Finset.Ico zeroBase (zeroBase+size) →
      Outside desc (4*c.events) z ∧ Outside bases c.events z ∧
        Outside (c.splitLayout lim.space).cover c.events z) :
    let covers := (c.splitLayout lim.space).cover
    let address i := selectorHighOwnerEventWordAddresses (event i) (q i) (b i) zeroBase
    Meets lim P entry d [c.events,src,zeroBase,j₀,j₁,desc,bases,covers,c.origin,0,0,c.width]
      μ (165*c.events+20) (fun _ out =>
        SelectorHighOwnerDescriptorHeap c lim out event address j₀ j₁ desc bases ∧
        ∀ z, Outside desc (4*c.events) z → Outside bases c.events z →
          Outside covers c.events z → out z = μ z) := by
  intro covers address
  have hZ : (zeroBase : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega)).trans hSpace
  have hQ' (i : ℕ) (hi : i < c.events) : (q i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (hQ i hi))).trans hSpace
  have hB' (i : ℕ) (hi : i < c.events) : (b i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (hB i hi))).trans hSpace
  apply (selectorHighOwnerLabelEventDescriptorBatch_meets event q b he hRow hDepth hSpace
    hFour hSrc hDesc hBases hCovers hCache hZ hJ hDS hBS hCS hDB hDC hBC hInput hQ' hB').mono le_rfl
  rintro _ out ⟨hData,hFrame⟩
  refine ⟨⟨?_,?_,?_,?_⟩,hFrame⟩
  · intro i hi
    simpa only [address,selectorHighOwnerEventDescriptorWords_resolved] using (hData i hi).1
  · intro i hi
    have hMul := Nat.mul_le_mul_right c.width hi.le
    exact ⟨(hData i hi).2.1,(Int.ofNat_le.mpr (by unfold SelectorHighOwnerCacheConfig.base; omega)).trans hSpace⟩
  · exact fun i hi => (hData i hi).2.2
  · intro i hi
    have hKeep (z : ℕ) (hz : (∃ j < c.events, z ∈ Finset.Ico (q j) (q j+size) ∨
        z ∈ Finset.Ico (b j) (b j+size)) ∨ z ∈ Finset.Ico zeroBase (zeroBase+size)) : out z = μ z :=
      let hh := hWordFree z hz
      hFrame z hh.1 hh.2.1 hh.2.2
    apply selectorHighOwnerEventWordAddresses_read (event i) (q i) (b i) zeroBase
      (hQWord i hi) (hBWord i hi) hZeroWord
    · intro k
      exact hKeep _ (Or.inl ⟨i,hi,Or.inl (Finset.mem_Ico.mpr ⟨by omega,by have := k.isLt; omega⟩)⟩)
    · intro k
      exact hKeep _ (Or.inl ⟨i,hi,Or.inr (Finset.mem_Ico.mpr ⟨by omega,by have := k.isLt; omega⟩)⟩)
    · intro k
      exact hKeep _ (Or.inr (Finset.mem_Ico.mpr ⟨by omega,by have := k.isLt; omega⟩))

/-- The event table consumes the descriptor batch's exact postcondition. -/
theorem selectorHighOwnerCacheSplitLabelTable_fromDescriptors_meets {lim : Limits} {P : Program}
    {d entry pCandidate pHit pPair pQuota pPriv pOrd pPrivSite pOrdSite pClassify
      size bases ctx ownerBase recordBase : ℕ} {μ : ℕ → ℤ}
    (c : SelectorHighOwnerCacheConfig)
    (events : List (SelectorHighOwnerLabelEvent size))
    (schedule : List (Fin size → Option (Bool × Bool)))
    (hEventLen : events.length = c.events) (hCount : schedule.length = c.count)
    (event : ℕ → SelectorHighOwnerLabelEvent size) (owner : ℕ → Fin size → Option (Bool × Bool))
    (address : ℕ → ℕ × ℕ)
    (hEvent : ∀ i : Fin events.length, event i.val = events[i])
    (hCand : ∀ j : Fin schedule.length, owner j.val = schedule[j])
    (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (he : P[entry]? = some (selectorHighOwnerEventTableBody pCandidate))
    (hEntry : P[pCandidate]? = some (selectorHighOwnerEventCandidateBody pHit pPair))
    (hHit : P[pHit]? = some (selectorHighOwnerLabelEventHitBody pQuota))
    (hPair : P[pPair]? = some selectorHighOwnerEventPairBody)
    (hQuota : P[pQuota]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+5 < lim.depth) (hDst : c.input+c.count*(2*c.events) ≤ lim.space)
    (hCountWord : (c.count : ℤ) ≤ lim.word) (hWidth : ((2*c.events : ℕ) : ℤ) ≤ lim.word)
    (hCtx : ctx+3 ≤ lim.space) (hRecord : recordBase+4*c.events ≤ lim.space)
    (hOwner : ownerBase+c.count*size ≤ lim.space)
    (hBases : bases+c.events ≤ lim.space) (hCovers : (c.splitLayout lim.space).cover+c.events ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hB : Apart c.input (c.count*(2*c.events)) bases c.events) (hC : Apart c.input (c.count*(2*c.events)) (c.splitLayout lim.space).cover c.events)
    (hCtxSep : Apart c.input (c.count*(2*c.events)) ctx 3)
    (hRecordSep : Apart c.input (c.count*(2*c.events)) recordBase (4*c.events))
    (hOwnerSep : Apart c.input (c.count*(2*c.events)) ownerBase (c.count*size))
    (hQFit : ∀ i < c.events, (address i).1+size ≤ lim.space)
    (hBFit : ∀ i < c.events, (address i).2+size ≤ lim.space)
    (hQSep : ∀ i < c.events, Apart c.input (c.count*(2*c.events)) (address i).1 size)
    (hBSep : ∀ i < c.events, Apart c.input (c.count*(2*c.events)) (address i).2 size)
    (hAuth : SelectorHighOwnerDescriptorHeap c lim μ event address j₀ j₁ recordBase bases)
    (hCtxData : Seg μ ctx [size,ownerBase,recordBase])
    (hQuota0 : ∀ i < c.events, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1 : ℤ) ≤ lim.word)
    (hQuota1 : ∀ i < c.events, ((selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2 : ℤ) ≤ lim.word)
    (hWords : ∀ j < c.count, ∀ k : Fin size,
      μ (ownerBase+j*size+k.val) = selectorHighAnchorLetterCode (owner j k))
    (hMask : ∀ j < c.count, alignedBasePrivateSites (owner j) = mask) :
    let hit := selectorHighOwnerLabelEventHit mask j₀ j₁
    Meets lim P entry d [c.count,c.events,c.input,bases,(c.splitLayout lim.space).cover,ctx] μ
      (c.count*(c.events*(2*selectorHighOwnerSiteFoldTime size 60+205)+75)+20)
      (fun _ out =>
        (∀ i : Fin events.length, out ((c.splitLayout lim.space).cover+i.val) =
          if selectorHighOwnerEventCover events[i] then 1 else 0) ∧
        (∀ (j : Fin schedule.length) (i : Fin events.length),
        out (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
        out (c.input+j.val*(2*c.events)+2*i.val+1) =
          (selectorHighSamplerEventTake selectorHighOwnerEventCover hit events[i] schedule[j] : ℤ)) ∧
        SameOutside μ out c.input (c.count*(2*c.events))) := by
  have hTable := selectorHighOwnerCacheSplitLabelTable_meets c events schedule hEventLen hCount event owner
    (fun i => (address i).1) (fun i => (address i).2) selectorHighOwnerEventCover hEvent hCand mask j₀ j₁
    he hEntry hHit hPair hQuota hPriv hOrd hPrivSite hOrdSite hClassify hDepth hDst hCountWord hWidth
    hCtx hRecord hOwner hBases hCovers hSpace hFour hB hC hCtxSep hRecordSep hOwnerSep hQFit hBFit
    hQSep hBSep hAuth.base hAuth.cover hCtxData hAuth.descriptor hQuota0 hQuota1 hAuth.words hWords hMask
  apply hTable.mono le_rfl
  rintro _ out ⟨hRows,hFrame⟩
  refine ⟨?_,hRows,hFrame⟩
  intro i
  have hi : i.val < c.events := hEventLen ▸ i.isLt
  have hOutside : Outside c.input (c.count*(2*c.events)) ((c.splitLayout lim.space).cover+i.val) := by
    unfold Apart at hC
    unfold Outside
    omega
  exact (hFrame _ hOutside).trans (by rw [← hEvent i]; exact hAuth.cover i hi)

/-- Generate descriptors, then generate the full candidate/event table
in the same procedure and with the same allocated descriptor arena. -/
def selectorHighOwnerLabelEventInputBody (pDescriptors pTable : ℕ) : Stmt :=
  .call pDescriptors [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,k 0,k 0,v 9] 13 ;;
  .call pTable [v 12,v 0,v 11,v 6,v 7,v 10] 0

theorem selectorHighOwnerLabelEventInput_meets {lim : Limits} {P : Program}
    {d entry pDescriptors pTable src zeroBase j₀ j₁ desc bases ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop} {size : ℕ}
    (c : SelectorHighOwnerCacheConfig) (event : ℕ → SelectorHighOwnerLabelEvent size)
    (address : ℕ → ℕ × ℕ)
    (he : P[entry]? = some (selectorHighOwnerLabelEventInputBody pDescriptors pTable))
    (hDepth : d < lim.depth)
    (hWords : ∀ z ∈ ([c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,
      c.origin,c.width,ctx,c.input,c.count] : List ℕ), (z : ℤ) ≤ lim.word)
    (hDescriptors : Meets lim P pDescriptors (d+1)
      [c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,c.origin,0,0,c.width]
      μ (165*c.events+20) (fun _ out => SelectorHighOwnerDescriptorHeap c lim out event address j₀ j₁ desc bases ∧
        ∀ z, Outside desc (4*c.events) z → Outside bases c.events z →
          Outside (c.splitLayout lim.space).cover c.events z → out z = μ z))
    (hTable : ∀ out, SelectorHighOwnerDescriptorHeap c lim out event address j₀ j₁ desc bases →
      (∀ z, Outside desc (4*c.events) z → Outside bases c.events z →
        Outside (c.splitLayout lim.space).cover c.events z → out z = μ z) →
      Meets lim P pTable (d+1) [c.count,c.events,c.input,bases,(c.splitLayout lim.space).cover,ctx]
        out fuel Post) :
    Meets lim P entry d [c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,
      c.origin,c.width,ctx,c.input,c.count] μ (165*c.events+fuel+60) Post := by
  have hEvents := hWords c.events (by simp)
  have hSrc := hWords src (by simp)
  have hZero := hWords zeroBase (by simp)
  have hJ₀ := hWords j₀ (by simp)
  have hJ₁ := hWords j₁ (by simp)
  have hDesc := hWords desc (by simp)
  have hBases := hWords bases (by simp)
  have hCover := hWords (c.splitLayout lim.space).cover (by simp)
  have hOrigin := hWords c.origin (by simp)
  have hWidth := hWords c.width (by simp)
  have hCtx := hWords ctx (by simp)
  have hInput := hWords c.input (by simp)
  have hCount := hWords c.count (by simp)
  apply Meets.of_body he
  unfold selectorHighOwnerLabelEventInputBody
  refine Ends.callToThen hDescriptors ?_ ?_ hDepth (by light_time)
  · intro _ out h
    exact Ends.callTo (hTable out h.1 h.2) (fun _ _ h => h) (by light_side) hDepth (by light_time)
  · light_side

/-- Finish both event-input passes and restore the frame of the next
compiler phase. -/
def selectorHighOwnerLabelEventInputPrepareBody (pInput : ℕ) : Stmt :=
  .call pInput [v 26,v 34,v 35,v 36,v 37,v 38,v 32,v 28,v 27,v 14,v 33,v 1,v 29] 3 ;;
  .set 3 (k 0) ;;
  .set 32 (k 0) ;; .set 33 (k 0) ;; .set 34 (k 0) ;; .set 35 (k 0) ;;
  .set 36 (k 0) ;; .set 37 (k 0) ;; .set 38 (k 0)

set_option maxHeartbeats 800000 in
theorem selectorHighOwnerLabelEventInputPrepare_ends {lim : Limits} {P : Program}
    {d pInput src zeroBase j₀ j₁ desc bases ctx fuel : ℕ} {μ : ℕ → ℤ}
    {Post : ℤ → (ℕ → ℤ) → Prop}
    (c : SelectorHighOwnerCacheConfig) (layout : SamplerTraversalLayout) (record : ℤ)
    (hDepth : d < lim.depth)
    (hWords : ∀ z ∈ ([c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout lim.space).cover,
      c.origin,c.width,ctx,c.input,c.count] : List ℕ), (z : ℤ) ≤ lim.word)
    (hInput : Meets lim P pInput (d+1) [c.events,src,zeroBase,j₀,j₁,desc,bases,
      (c.splitLayout lim.space).cover,c.origin,c.width,ctx,c.input,c.count] μ fuel Post) :
    let args := c.splitPrepareArgs lim.space layout record
    Ends lim P d (selectorHighOwnerLabelEventInputPrepareBody pInput)
      ⟨frame (args++[(bases : ℤ),ctx,src,zeroBase,j₀,j₁,desc]),μ⟩ (fuel+45)
      (fun out => out.loc = frame args ∧ ∃ ret, Post ret out.mem) := by
  intro args
  let L := c.splitLayout lim.space
  have hArgs : args =
    [layout.left,c.input,c.events,0,L.takes,0,c.cap,c.margin,c.eligible,L.fr,L.powDiv,c.bits,
      L.remainder,c.depth,c.width,0,L.powers,L.mail,L.factors,c.scan,L.divider,(2^c.depth : ℕ),
      layout.right,layout.table,record,-(c.events : ℤ),c.events,c.origin,L.cover,c.count,L.backup,L.selectMailbox] := rfl
  have hEvents := hWords c.events (by simp)
  have hSrc := hWords src (by simp)
  have hZero := hWords zeroBase (by simp)
  have hJ₀ := hWords j₀ (by simp)
  have hJ₁ := hWords j₁ (by simp)
  have hDesc := hWords desc (by simp)
  have hBases := hWords bases (by simp)
  have hCover := hWords L.cover (by dsimp [L]; simp)
  have hOrigin := hWords c.origin (by simp)
  have hWidth := hWords c.width (by simp)
  have hCtx := hWords ctx (by simp)
  have hSrcPos := hWords c.input (by simp)
  have hCount := hWords c.count (by simp)
  unfold selectorHighOwnerLabelEventInputPrepareBody
  light_call hInput using hArgs,L with ret mem hPost
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  refine Ends.setTo 0 ⟨?_,ret,hPost⟩ (by light_side) (by light_time)
  have hLoc : setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    (setLocal (args++[(bases : ℤ),ctx,src,zeroBase,j₀,j₁,desc]) 3 ret) 3 0) 32 0) 33 0)
    34 0) 35 0) 36 0) 37 0) 38 0 = args ++ List.replicate 7 0 := by rfl
  rw [hLoc]
  exact frame_append_zeros args 7

/-- Compile both event-input passes and enter the next sampler phase
with freshly generated flags and ABI rows. -/
theorem selectorHighOwnerLabelEventInputLaunch_continue {w : ℕ} (S : Setting w)
    {C E : Type*} [DecidableEq C] (c : SelectorHighOwnerCacheConfig)
    (layout : SamplerTraversalLayout) (record : ℤ)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C)
    {nextStmt : Stmt} {d q pc t pInput src zeroBase j₀ j₁ desc bases ctx fuel : ℕ}
    {μ : ℕ → ℤ} {initial : ℤ → BitVec w}
    (hCount : c.count = schedule.length) (hEvents : c.events = events.length)
    (hDepth : d < S.lim.depth)
    (hSrcEnd : c.input+c.count*(2*c.events) ≤ S.lim.space)
    (hCoverFit : (c.splitLayout S.lim.space).cover+c.events ≤ S.lim.space)
    (hWords : ∀ z ∈ ([c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout S.lim.space).cover,
      c.origin,c.width,ctx,c.input,c.count] : List ℕ), (z : ℤ) ≤ S.lim.word)
    (hInput : Meets S.lim S.P pInput (d+1)
      [c.events,src,zeroBase,j₀,j₁,desc,bases,(c.splitLayout S.lim.space).cover,c.origin,c.width,ctx,c.input,c.count]
      μ fuel (fun _ out =>
        (∀ i : Fin events.length, out ((c.splitLayout S.lim.space).cover+i.val) = if cover events[i] then 1 else 0) ∧
        ∀ (j : Fin schedule.length) (i : Fin events.length),
          out (c.input+j.val*(2*c.events)+2*i.val) = (c.base i.val : ℤ) ∧
          out (c.input+j.val*(2*c.events)+2*i.val+1) =
            (selectorHighSamplerEventTake cover hit events[i] schedule[j] : ℤ)))
    (hStart : Start S d (selectorHighOwnerLabelEventInputPrepareBody pInput)
      ⟨frame (c.splitPrepareArgs S.lim.space layout record++
        [(bases : ℤ),ctx,src,zeroBase,j₀,j₁,desc]),μ⟩ pc q initial)
    (hCode : let nextPc := pc+(selectorHighOwnerLabelEventInputPrepareBody pInput).size S.F
      CodeAt S.code nextPc (compileStmt S.toCodeLayout nextStmt nextPc))
    (hBelow : pc+(selectorHighOwnerLabelEventInputPrepareBody pInput).size S.F+nextStmt.size S.F ≤ S.disp)
    (hWidth : nextStmt.width ≤ S.F) :
    let nextPc := pc+(selectorHighOwnerLabelEventInputPrepareBody pInput).size S.F
    let tick := stepsPerStep S.disp*(fuel+45)
    let native := c.nativeEvents cover hit events schedule
    ∃ (mid : ℤ → BitVec w) (mem : ℕ → ℤ) (slack : ℕ), slack ≤ tick ∧
      EndStatement.exec S.code (t+tick) pc initial =
        EndStatement.exec S.code (t+slack) nextPc mid ∧
      Start S d nextStmt ⟨frame (c.splitPrepareArgs S.lim.space layout record),mem⟩ nextPc q mid ∧
      (∀ i : Fin events.length,
        mid ((((c.splitLayout S.lim.space).cover+i.val) : ℕ) : ℤ) =
          wd w (if cover events[i] then 1 else 0)) ∧
      ∀ k (hk : k < (samplerScheduleInputRows native schedule).length),
        mid ((c.input : ℤ)+2*(k : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].1 ∧
        mid ((c.input : ℤ)+2*(k : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows native schedule)[k].2 := by
  intro nextPc tick native
  have hLight := selectorHighOwnerLabelEventInputPrepare_ends c layout record hDepth hWords hInput
  obtain ⟨out,k,hRun,hk,hLoc,_,hCover,hRows⟩ := hLight
  have hBound := hRun.bounded hStart.bounded
  obtain ⟨mid,out',slack,hFuel,hEq,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (Q := (· = out)) (t := t) S hStart ⟨out,k,hRun,hk,rfl⟩
  subst out'
  have hState : out = ⟨frame (c.splitPrepareArgs S.lim.space layout record),out.mem⟩ := by
    cases out
    exact congrArg (fun loc => State.mk loc _) hLoc
  have hNext : Start S d nextStmt out nextPc q mid :=
    ⟨hFrame,hCode,hBelow,hWidth,hBound,hStart.room⟩
  exact ⟨mid,out.mem,slack,hFuel,hExec,hState ▸ hNext,
    selectorHighOwnerCacheSplitCover_frame c cover events hEvents hFrame hCoverFit hCover,
    selectorHighOwnerCacheSplitRows_frame c cover hit events schedule hCount hEvents hFrame hSrcEnd hRows⟩

/-- The native fixed-mask expansion supplies the catalog words in the
numeric order used by the actual sampler. -/
theorem selectorHighOwnerExpandedRows_authenticate {size : ℕ}
    (c : SelectorHighOwnerCacheConfig) (mask : Finset (Fin size)) (mem : ℕ → ℤ) (dst : ℕ)
    (hCount : c.count = 4^(maskᶜ : Finset (Fin size)).card)
    (hRows : ∀ label < 4^(maskᶜ : Finset (Fin size)).card, ∀ i : Fin size,
      mem (dst+label*size+i.val) =
        selectorHighAnchorLetterCode (alignedIndexedOwnerWord mask label i)) :
    let owner := alignedIndexedOwnerWord mask
    let schedule := alignedOwnerLabelSchedule mask
    schedule.length = c.count ∧
    (∀ j : Fin schedule.length, owner j.val = schedule[j]) ∧
    (∀ j < c.count, ∀ k : Fin size,
      mem (dst+j*size+k.val) = selectorHighAnchorLetterCode (owner j k)) ∧
    ∀ j < c.count, alignedBasePrivateSites (owner j) = mask := by
  intro owner schedule
  refine ⟨by simp [schedule,alignedOwnerLabelSchedule,hCount],?_,?_,?_⟩
  · exact fun j => (selectorHighOwnerLabelSchedule_rank mask j).symm
  · exact fun j hj => hRows j (hCount ▸ hj)
  · intro j hj
    unfold owner alignedIndexedOwnerWord
    rw [dif_pos (hCount ▸ hj)]
    exact ((alignedFixedOwnerRank mask).symm _).property

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerLabelLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Candidate callback ABI [query rank, base rank, context, sampled ordinal].
The context stores size, the three decoded tables, label codes, quotas,
and the rejection sentinel. -/
def selectorHighOwnerLabelLaunchBody (pQuota : ℕ) : Stmt :=
  .set 4 (M (v 2)) ;;
  .set 5 (M (v 2 +' k 1) +' v 0 *' v 4) ;;
  .set 6 (M (v 2 +' k 2) +' v 1 *' v 4) ;;
  .set 7 (M (v 2 +' k 3) +' v 3 *' v 4) ;;
  .set 8 (M (M (v 2 +' k 4) +' v 3)) ;;
  .call pQuota [v 4,v 5,v 6,v 7,M (v 2 +' k 5),M (v 2 +' k 6),v 8,M (v 2 +' k 7)] 0

theorem selectorHighOwnerLabelLaunch_meets {lim : Limits} {P : Program}
    {d entry pQuota size qr br ctx ordinal qTable bTable oTable codes
      privateQuota ordinaryQuota label sentinel fuel : ℕ} {μ : ℕ → ℤ}
    {Post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighOwnerLabelLaunchBody pQuota))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hCtx : ctx+8 ≤ lim.space)
    (hQ : qTable+(qr+1)*size ≤ lim.space) (hB : bTable+(br+1)*size ≤ lim.space)
    (hO : oTable+(ordinal+1)*size ≤ lim.space) (hCodes : codes+ordinal+1 ≤ lim.space)
    (hSize : (size : ℤ) ≤ lim.word)
    (hPrivate : (privateQuota : ℤ) ≤ lim.word) (hOrd : (ordinaryQuota : ℤ) ≤ lim.word)
    (hLabel : (label : ℤ) ≤ lim.word) (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData0 : μ ctx = (size : ℤ)) (hData1 : μ (ctx+1) = (qTable : ℤ))
    (hData2 : μ (ctx+2) = (bTable : ℤ)) (hData3 : μ (ctx+3) = (oTable : ℤ))
    (hData4 : μ (ctx+4) = (codes : ℤ))
    (hData5 : μ (ctx+5) = (privateQuota : ℤ)) (hData6 : μ (ctx+6) = (ordinaryQuota : ℤ))
    (hData7 : μ (ctx+7) = (sentinel : ℤ)) (hCode : μ (codes+ordinal) = (label : ℤ))
    (hQuota : Meets lim P pQuota (d+1)
      [size,(qTable+qr*size : ℕ),(bTable+br*size : ℕ),(oTable+ordinal*size : ℕ),
       privateQuota,ordinaryQuota,label,sentinel] μ fuel Post) :
    Meets lim P entry d [qr,br,ctx,ordinal] μ (fuel+85) Post := by
  rw [Nat.succ_mul] at hQ hB hO
  have hAt (j : ℤ) (hj : 0 ≤ j) : ((ctx : ℤ)+j).toNat = ctx+j.toNat := by omega
  have h1 : ((ctx : ℤ)+1).toNat = ctx+1 := hAt 1 (by decide)
  have h2 : ((ctx : ℤ)+2).toNat = ctx+2 := hAt 2 (by decide)
  have h3 : ((ctx : ℤ)+3).toNat = ctx+3 := hAt 3 (by decide)
  have h4 : ((ctx : ℤ)+4).toNat = ctx+4 := hAt 4 (by decide)
  have h5 : ((ctx : ℤ)+5).toNat = ctx+5 := hAt 5 (by decide)
  have h6 : ((ctx : ℤ)+6).toNat = ctx+6 := hAt 6 (by decide)
  have h7 : ((ctx : ℤ)+7).toNat = ctx+7 := hAt 7 (by decide)
  have hCodeAddr : ((codes : ℤ)+ordinal).toNat = codes+ordinal := by omega
  have hQP : (qr : ℤ)*size ≤ lim.word := by
    have h : ((qr*size : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast h
  have hBP : (br : ℤ)*size ≤ lim.word := by
    have h : ((br*size : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast h
  have hOP : (ordinal : ℤ)*size ≤ lim.word := by
    have h : ((ordinal*size : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast h
  have hQN : 0 ≤ (qr : ℤ)*size := by positivity
  have hBN : 0 ≤ (br : ℤ)*size := by positivity
  have hON : 0 ≤ (ordinal : ℤ)*size := by positivity
  apply Meets.of_body he
  unfold selectorHighOwnerLabelLaunchBody
  light_set (size : ℤ) using hData0
  light_set ((qTable+qr*size : ℕ) : ℤ) using h1,hData1,Nat.cast_mul,Nat.cast_add
  light_set ((bTable+br*size : ℕ) : ℤ) using h2,hData2,Nat.cast_mul,Nat.cast_add
  light_set ((oTable+ordinal*size : ℕ) : ℤ) using h3,hData3,Nat.cast_mul,Nat.cast_add
  light_set (label : ℤ) using h4,hData4,hCodeAddr,hCode
  exact Ends.callTo hQuota (fun _ _ h => h)
    (by light_side [h5,h6,h7,hData5,hData6,hData7]) hDepth (by light_time)

/-- Run the fixed minimum scan directly over the decoded catalog tables.
The candidate call is the label-quota checker on the resolved column addresses. -/
theorem selectorHighOwnerLabelLaunch_scan_meets {lim : Limits} {P : Program}
    {d entry pLaunch pQuota size qr br ctx count qTable bTable oTable codes
      privateQuota ordinaryQuota sentinel fuel : ℕ} {μ : ℕ → ℤ}
    (labels : Fin count → ℕ) (eligible : Finset ℕ)
    (he : P[entry]? = some (selectorHighOwnerScanBody pLaunch))
    (hLaunch : P[pLaunch]? = some (selectorHighOwnerLabelLaunchBody pQuota))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hCtx : ctx+8 ≤ lim.space)
    (hQ : qTable+(qr+1)*size ≤ lim.space) (hB : bTable+(br+1)*size ≤ lim.space)
    (hO : oTable+count*size ≤ lim.space) (hCodes : codes+count ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hSize : (size : ℤ) ≤ lim.word)
    (hPrivate : (privateQuota : ℤ) ≤ lim.word) (hOrd : (ordinaryQuota : ℤ) ≤ lim.word)
    (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData0 : μ ctx = (size : ℤ)) (hData1 : μ (ctx+1) = (qTable : ℤ))
    (hData2 : μ (ctx+2) = (bTable : ℤ)) (hData3 : μ (ctx+3) = (oTable : ℤ))
    (hData4 : μ (ctx+4) = (codes : ℤ))
    (hData5 : μ (ctx+5) = (privateQuota : ℤ)) (hData6 : μ (ctx+6) = (ordinaryQuota : ℤ))
    (hData7 : μ (ctx+7) = (sentinel : ℤ))
    (hCode : ∀ i : Fin count, μ (codes+i.val) = (labels i : ℤ) ∧ labels i < sentinel)
    (hCover : ∀ l ∈ eligible, ∃ i, labels i = l)
    (hQuota : ∀ i : Fin count, Meets lim P pQuota (d+2)
      [size,(qTable+qr*size : ℕ),(bTable+br*size : ℕ),(oTable+i.val*size : ℕ),
       privateQuota,ordinaryQuota,labels i,sentinel] μ fuel (fun ret out =>
        ret = (if labels i ∈ eligible then (labels i : ℤ) else sentinel) ∧ out = μ)) :
    Meets lim P entry d [count,sentinel,qr,br,ctx] μ (selectorHighOwnerScanTime count (fuel+85))
      (fun ret out => ret = (if h : eligible.Nonempty then (eligible.min' h : ℤ) else sentinel) ∧
        out = μ) := by
  classical
  let value (i : ℕ) :=
    if hi : i < count then if labels ⟨i,hi⟩ ∈ eligible then labels ⟨i,hi⟩ else sentinel
    else sentinel
  have hVal (i : ℕ) (hi : i < count) : value i ≤ sentinel := by
    have h := (hCode ⟨i,hi⟩).2
    simp only [value,dif_pos hi]
    split <;> omega
  have hSafe (i : ℕ) (hi : i < count) : value i = sentinel ∨ value i ∈ eligible := by
    simp only [value,dif_pos hi]
    split
    · exact Or.inr ‹_›
    · exact Or.inl rfl
  have hSpec := selectorHighOwnerScan_min_spec value sentinel count eligible hSafe
    (by
      intro l hl
      obtain ⟨i,hi⟩ := hCover l hl
      exact ⟨i.val,i.isLt,by simp [value,i.isLt,hi,hl]⟩)
    (by
      intro l hl
      obtain ⟨i,hi⟩ := hCover l hl
      exact hi ▸ (hCode i).2)
  have hRun := selectorHighOwnerScan_meets (μ := μ) (d := d) (pTest := pLaunch)
    (query := qr) (base := br) (ctx := ctx) (tick := fuel+85) value he
    (by omega) hCount hSentinel hVal ?_
  · refine hRun.mono le_rfl ?_
    intro ret out h
    by_cases hE : eligible.Nonempty <;> simp only [hE,dite_true,dite_false] at hSpec ⊢ <;> simpa only [hSpec] using h
  · intro i hi
    have hO' : oTable+(i+1)*size ≤ lim.space :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right size (Nat.succ_le_of_lt hi)) _).trans hO
    have hc := hCode ⟨i,hi⟩
    have hL : (labels ⟨i,hi⟩ : ℤ) ≤ lim.word := by omega
    simpa only [value,dif_pos hi,Nat.cast_ite] using
      selectorHighOwnerLabelLaunch_meets (d := d+1) hLaunch (by omega) hSpace hSmall hCtx
        hQ hB hO' (by omega) hSize hPrivate hOrd hL hSentinel hData0 hData1
        hData2 hData3 hData4 hData5 hData6 hData7 hc.1 (hQuota ⟨i,hi⟩)

/-- The actual local label scan over all sampled ranks of the chosen mask.
Both addressing and profile eligibility use the decoded heap words. -/
theorem selectorHighOwnerLabelLaunch_profile_meets {lim : Limits} {P : Program}
    {d entry pLaunch pQuota pPriv pOrd pPrivSite pOrdSite pClassify size qr br ctx count
      qTable bTable oTable codes sentinel : ℕ} {μ : ℕ → ℤ}
    (profile : AlignedLocalOwnerProfile (Fin size))
    (query base : Fin size → Option (Bool × Bool))
    (mask : Fin (2^Fintype.card (Fin size))) (labels : Fin count → ℕ)
    (he : P[entry]? = some (selectorHighOwnerScanBody pLaunch))
    (hLaunch : P[pLaunch]? = some (selectorHighOwnerLabelLaunchBody pQuota))
    (hQuota : P[pQuota]? = some (selectorHighOwnerLabelQuotaBody pPriv pOrd))
    (hPriv : P[pPriv]? = some (selectorHighOwnerSiteFoldBody pPrivSite))
    (hOrd : P[pOrd]? = some (selectorHighOwnerSiteFoldBody pOrdSite))
    (hPrivSite : P[pPrivSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 1))
    (hOrdSite : P[pOrdSite]? = some (selectorHighOwnerLabelIndicatorBody pClassify 2))
    (hClassify : P[pClassify]? = some selectorHighOwnerLabelSiteBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hCtx : ctx+8 ≤ lim.space)
    (hQ : qTable+(qr+1)*size ≤ lim.space) (hB : bTable+(br+1)*size ≤ lim.space)
    (hO : oTable+count*size ≤ lim.space) (hCodes : codes+count ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hSize : (size : ℤ) ≤ lim.word)
    (hPrivate : (profile.privateChanges : ℤ) ≤ lim.word)
    (hOrdinary : (profile.ordinaryChanges : ℤ) ≤ lim.word)
    (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hData0 : μ ctx = (size : ℤ)) (hData1 : μ (ctx+1) = (qTable : ℤ))
    (hData2 : μ (ctx+2) = (bTable : ℤ)) (hData3 : μ (ctx+3) = (oTable : ℤ))
    (hData4 : μ (ctx+4) = (codes : ℤ))
    (hData5 : μ (ctx+5) = (profile.privateChanges : ℤ))
    (hData6 : μ (ctx+6) = (profile.ordinaryChanges : ℤ))
    (hData7 : μ (ctx+7) = (sentinel : ℤ))
    (hCode : ∀ i : Fin count, μ (codes+i.val) = (labels i : ℤ) ∧ labels i < sentinel)
    (hSample : ∀ i, labels i ∈ profile.sampleLabels mask)
    (hCover : ∀ l ∈ profile.sampleLabels mask, ∃ i, labels i = l)
    (hWords : ∀ (i : Fin count) (j : Fin size),
      let owner := alignedIndexedOwnerWord ((alignedMaskCode (I := Fin size)).symm mask) (labels i)
      μ (qTable+qr*size+j.val) = selectorHighAnchorLetterCode (query j) ∧
      μ (bTable+br*size+j.val) = selectorHighAnchorLetterCode (base j) ∧
      μ (oTable+i.val*size+j.val) = selectorHighAnchorLetterCode (owner j)) :
    Meets lim P entry d [count,sentinel,qr,br,ctx] μ
      (selectorHighOwnerScanTime count (2*selectorHighOwnerSiteFoldTime size 60+45+85))
      (fun ret out =>
        let eligible := profile.eligibleLabels query base mask
        ret = (if h : eligible.Nonempty then (eligible.min' h : ℤ) else sentinel) ∧ out = μ) := by
  refine selectorHighOwnerLabelLaunch_scan_meets labels (profile.eligibleLabels query base mask)
    he hLaunch (by omega) hSpace hSmall hCtx hQ hB hO hCodes hCount hSize hPrivate hOrdinary
    hSentinel hData0 hData1 hData2 hData3 hData4 hData5 hData6 hData7 hCode ?_ ?_
  · intro l hl
    exact hCover l (Finset.mem_filter.mp hl).1
  · intro i
    have hi := i.isLt
    have hO' := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hO'
    have hL : (labels i : ℤ) ≤ lim.word := by have h := (hCode i).2; omega
    exact selectorHighOwnerLabelQuota_candidate_meets profile query base mask (hSample i)
      hQuota hPriv hOrd hPrivSite hOrdSite hClassify (by omega) (by
        have h := hQ
        rw [Nat.add_mul,Nat.one_mul] at h
        simpa [Nat.add_assoc] using h) (by
        have h := hB
        rw [Nat.add_mul,Nat.one_mul] at h
        simpa [Nat.add_assoc] using h) (by omega) hSpace (by omega) hL hSentinel (hWords i)

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedTileOccupiedJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load the next occupied key/count and its sorted source segment.
The dense configuration tables are read by tile key, while the raw
dispatch row is written by compact ordinal. Shared context:
`[keys,sizes,prefixPtr,sortedIds,routeConfigs,arenaConfigs,dispatchBase,leftArgs,rightArgs]`. -/
def selectorLowGroupedOccupiedJobBody (pReady : ℕ) : Stmt :=
  .set 2 (M (M (v 0) +' v 1)) ;;
  .set 3 (M (M (v 0 +' k 1) +' v 1)) ;;
  .set 4 (M (v 0 +' k 3) +' M (M (v 0 +' k 2) +' v 2)) ;;
  .call pReady [M (v 0 +' k 4),v 2,v 4,v 3,M (v 0 +' k 5) +' k 18 *' v 2,
    M (v 0 +' k 6),v 1,M (v 0 +' k 7) +' k 18 *' v 2,M (v 0 +' k 8) +' k 13 *' v 2] 0

set_option maxHeartbeats 2200000 in
theorem selectorLowGroupedOccupiedJob_meets {lim : Limits} {P : Program}
    {d entry pReady ctx ordinal tile count keys sizes prefixPtr sortedIds start routeConfigs arenaConfigs
      dispatchBase leftArgs rightArgs ignored time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowGroupedOccupiedJobBody pReady))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (18 : ℤ) ≤ lim.word)
    (hDepth : d < lim.depth)
    (hCtx : Seg μ ctx [keys,sizes,prefixPtr,sortedIds,routeConfigs,arenaConfigs,dispatchBase,leftArgs,rightArgs])
    (hCtxFit : ctx+9 ≤ lim.space)
    (hKeys : keys+ordinal < lim.space) (hSizes : sizes+ordinal < lim.space)
    (hPrefix : prefixPtr+tile < lim.space)
    (hIds : sortedIds+start ≤ lim.space) (_hRoute : routeConfigs ≤ lim.space)
    (hArena : arenaConfigs+18*tile ≤ lim.space)
    (_hDispatch : dispatchBase ≤ lim.space)
    (hLeft : leftArgs+18*tile ≤ lim.space) (hRight : rightArgs+13*tile ≤ lim.space)
    (hTile : μ (keys+ordinal) = (tile : ℤ))
    (hCount : μ (sizes+ordinal) = (count : ℤ)) (_hCountFit : (count : ℤ) ≤ lim.word)
    (hStart : μ (prefixPtr+tile) = (start : ℤ))
    (hRun : Meets lim P pReady (d+1)
      [routeConfigs,tile,((sortedIds+start : ℕ) : ℤ),count,((arenaConfigs+18*tile : ℕ) : ℤ),dispatchBase,
        ordinal,((leftArgs+18*tile : ℕ) : ℤ),((rightArgs+13*tile : ℕ) : ℤ)] μ time post) :
    Meets lim P entry d [ctx,ordinal,ignored] μ (time+200) post := by
  have h0 : μ ctx = (keys : ℤ) := by
    simpa using hCtx.get (i := 0) (by change 0 < 9; decide)
  have h1 : μ (ctx+1) = (sizes : ℤ) := hCtx.get (i := 1) (by change 1 < 9; decide)
  have h2 : μ (ctx+2) = (prefixPtr : ℤ) := hCtx.get (i := 2) (by change 2 < 9; decide)
  have h3 : μ (ctx+3) = (sortedIds : ℤ) := hCtx.get (i := 3) (by change 3 < 9; decide)
  have h4 : μ (ctx+4) = (routeConfigs : ℤ) := hCtx.get (i := 4) (by change 4 < 9; decide)
  have h5 : μ (ctx+5) = (arenaConfigs : ℤ) := hCtx.get (i := 5) (by change 5 < 9; decide)
  have h6 : μ (ctx+6) = (dispatchBase : ℤ) := hCtx.get (i := 6) (by change 6 < 9; decide)
  have h7 : μ (ctx+7) = (leftArgs : ℤ) := hCtx.get (i := 7) (by change 7 < 9; decide)
  have h8 : μ (ctx+8) = (rightArgs : ℤ) := hCtx.get (i := 8) (by change 8 < 9; decide)
  have hNat (i j : ℕ) : ((i : ℤ)+(j : ℤ)).toNat = i+j := by omega
  have hx (i : ℤ) (hi : 0 ≤ i) : ((ctx : ℤ)+i).toNat = ctx+i.toNat := by omega
  have ht : (18 : ℤ)*tile ≤ lim.word := by omega
  have ht' : (13 : ℤ)*tile ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowGroupedOccupiedJobBody
  light_set (tile : ℤ) using h0,hTile,hNat keys ordinal
  light_set (count : ℤ) using h1,hCount,hNat sizes ordinal,hx _ (by decide : (0 : ℤ) ≤ 1)
  light_set ((sortedIds+start : ℕ) : ℤ) using h2,h3,hStart,hNat prefixPtr tile,Nat.cast_add,
    hx _ (by decide : (0 : ℤ) ≤ 2),hx _ (by decide : (0 : ℤ) ≤ 3)
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [h4,h5,h6,h7,h8,Nat.cast_add,Nat.cast_mul,
      hx _ (by decide : (0 : ℤ) ≤ 4),hx _ (by decide : (0 : ℤ) ≤ 5),hx _ (by decide : (0 : ℤ) ≤ 6),
      hx _ (by decide : (0 : ℤ) ≤ 7),hx _ (by decide : (0 : ℤ) ≤ 8)])
    hDepth (by light_time)

/-- Visit occupied keys by compact ordinal. The callback may preserve
all previous tensor operands in addition to their descriptor rows. -/
def selectorLowGroupedOccupiedSweepBody (pJob : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .while (v 2 <' v 1) (
    .call pJob [v 0,v 2,k 0] 3 ;;
    .set 2 (v 2 +' k 1))

def selectorLowGroupedOccupiedSweepTime (count : ℕ) (fuel : ℕ → ℕ) : ℕ :=
  (∑ j ∈ Finset.range count, (fuel j+50))+15

theorem selectorLowGroupedOccupiedSweep_meets {lim : Limits} {P : Program}
    {d entry pJob ctx count : ℕ} {μ : ℕ → ℤ}
    (fuel : ℕ → ℕ) (ready : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGroupedOccupiedSweepBody pJob))
    (hDepth : d < lim.depth) (hOne : (1 : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word)
    (hInit : ready 0 μ)
    (hJob : ∀ j < count, ∀ mid, ready j mid →
      Meets lim P pJob (d+1) [ctx,j,0] mid (fuel j) (fun _ out => ready (j+1) out)) :
    Meets lim P entry d [ctx,count] μ (selectorLowGroupedOccupiedSweepTime count fuel)
      (fun _ out => ready count out) := by
  let Inv (j : ℕ) (σ : State) := ∃ ret : ℤ, σ.loc = frame [ctx,count,j,ret] ∧ ready j σ.mem
  apply Meets.of_body he
  unfold selectorLowGroupedOccupiedSweepBody selectorLowGroupedOccupiedSweepTime
  light_set (0 : ℤ)
  refine (Ends.while (Q := Inv count) Inv count (fun j => fuel j+35) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨0,?_,hInit⟩
    exact (frame_append_zeros [ctx,count,0] 1).symm
  · intro j σ hj h
    rcases σ with ⟨loc,mem⟩
    obtain ⟨ret,hloc,hMem⟩ := h
    change loc = _ at hloc
    subst loc
    refine ⟨by light_side,by light_side,?_⟩
    light_call (hJob j hj mem hMem) with ret' out hPost
    exact Ends.setTo ((j+1 : ℕ) : ℤ) ⟨ret',by simp [setLocal,Nat.cast_add],hPost⟩
      (by light_side) (by light_time)
  · intro σ hs
    obtain ⟨ret,hloc,hReady⟩ := hs
    exact ⟨by light_side [hloc],by light_side [hloc],⟨ret,hloc,hReady⟩⟩
  · simp only [Cond.cost,Expr.cost]
    have hSum : ∑ j ∈ Finset.range count, (1+1+1+1+(fuel j+35)) ≤
        ∑ j ∈ Finset.range count, (fuel j+50) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    omega
  · intro σ hs
    exact hs.choose_spec.2

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedCompiledDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler EndStatement ThreeSumApsp.WordRam
open scoped BigOperators

private theorem selectorLowCompiledSteps_continue {w n : ℕ} {P : List Instr}
    {c c' : Cfg w} (run : Steps P n c c') (t : ℕ) :
    exec P (t+n) c.pc c.mem = exec P t c'.pc c'.mem := by
  induction n generalizing c with
  | zero =>
    obtain rfl := run
    simp
  | succ n ih =>
    obtain ⟨mid,hStep,hRest⟩ := run
    rw [Nat.add_succ,exec_succ_of_step hStep]
    exact ih hRest

/-- Enter the raw grouped tile dispatcher immediately after a checked
compiled preparation statement. The compact occupied count and actual
descriptor table are read from the final Light state. -/
theorem selectorLowGroupedCompiledDispatch_continue {w : ℕ}
    (S : Setting w) {d pos q cost base total t : ℕ} {stmt : Stmt}
    {σ σ' : State} {m : ℤ → BitVec w}
    (hExec : Exec S.lim S.P d stmt σ σ' cost) (hStart : Start S d stmt σ pos q m)
    (jobs : ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (before after : List Instr) (baseCell countCell : ℕ)
    (hw : 0 < w)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hEnd : pos+stmt.size S.F = before.length)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < S.lim.space) (hCountFit : countCell < S.lim.space)
    (hBase : σ'.mem baseCell = (base : ℤ)) (hCount : σ'.mem countCell = (total : ℤ))
    (hPrepared : ∀ j < total, (jobs j).LightPrepared S.lim σ'.mem (base+11*j)) :
    ∃ (ready final : ℤ → BitVec w) (n : ℕ),
      n ≤ stepsPerStep S.disp*cost ∧
      exec S.code (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)+n) pos m =
      exec S.code t (before.length+1083) final ∧
      SelectorTileBatchDispatchCursor final base total total ∧
      (∀ z ∈ tracked, final z = ready z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → final z = ready z) := by
  obtain ⟨ready,n,done⟩ := sim S hExec pos q m hStart
  have hFrame : Framed S.toSizes σ' q ready := ⟨done.rel,hStart.low,hStart.high⟩
  obtain ⟨final,hMachine,hCursor,hValues,hNeg⟩ :=
    selectorTileScheduledDispatch_fromLightHeap jobs base total t tracked layout before after
      baseCell countCell hw hFrame hBaseCell hCountCell hBaseFit hCountFit hBase hCount hPrepared
  have hCompiled := selectorLowCompiledSteps_continue done.run
    (t+7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
  change exec S.code _ pos m = exec S.code _ (pos+stmt.size S.F) ready at hCompiled
  rw [hEnd,hCode] at hCompiled
  exact ⟨ready,final,n,done.le,by rw [hCode]; exact hCompiled.trans hMachine,hCursor,hValues,hNeg⟩

/-- The checked Light time bound also bounds the compiled preparation. -/
theorem selectorLowGroupedCompiledDispatch_ofEnds {w : ℕ}
    (S : Setting w) {d pos q cost base total t : ℕ} {stmt : Stmt}
    {σ : State} {m : ℤ → BitVec w}
    (hStart : Start S d stmt σ pos q m)
    (jobs : ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (before after : List Instr) (baseCell countCell : ℕ)
    (hw : 0 < w)
    (hCode : S.code = before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after)
    (hEnd : pos+stmt.size S.F = before.length)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hBaseFit : baseCell < S.lim.space) (hCountFit : countCell < S.lim.space)
    (hEnds : Ends S.lim S.P d stmt σ cost (fun out =>
      out.mem baseCell = (base : ℤ) ∧ out.mem countCell = (total : ℤ) ∧
      ∀ j < total, (jobs j).LightPrepared S.lim out.mem (base+11*j))) :
    ∃ (ready final : ℤ → BitVec w) (n : ℕ),
      n ≤ stepsPerStep S.disp*cost ∧
      exec S.code (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)+n) pos m =
      exec S.code t (before.length+1083) final ∧
      SelectorTileBatchDispatchCursor final base total total ∧
      (∀ z ∈ tracked, final z = ready z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → final z = ready z) := by
  obtain ⟨σ',ticks,hExec,hTicks,hBase,hCount,hPrep⟩ := hEnds
  obtain ⟨ready,final,n,hn,hRun,hCursor,hValues,hNeg⟩ :=
    selectorLowGroupedCompiledDispatch_continue S hExec hStart jobs tracked layout before after
      baseCell countCell hw hCode hEnd hBaseCell hCountCell hBaseFit hCountFit hBase hCount hPrep
  exact ⟨ready,final,n,hn.trans (Nat.mul_le_mul_left _ hTicks),hRun,hCursor,hValues,hNeg⟩

end APSPResearch

end

/-! ### merged from `FrontierH2_Mix_CountsBasic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 0: entropy counting tools

* `bE_homog`: `E(t·a, t·b) = t·E(a,b)`.
* `choose_le_two_rpow`, `two_rpow_le_choose`: `C(N,K) ≤ 2^E(N,K) ≤ (N+1)·C(N,K)`.
* `uc_box`: a continuous function on `ι → ℝ` is uniformly continuous on boxes.
* `prod_choose_le_choose_sum`: `∏ C(a_i,b_i) ≤ C(Σa, Σb)`.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section

theorem bE_homog (t a b : ℝ) (ht : 0 < t) :
    binomialEntropy (t*a) (t*b) = t*binomialEntropy a b := by
  unfold binomialEntropy
  rw [mul_div_mul_left _ _ ht.ne']
  ring

theorem bE_nat_eq (N K : ℕ) (hK : K ≤ N) :
    binomialEntropy N K*Real.log 2 = (N : ℝ)*Real.log N-(K : ℝ)*Real.log K-
      ((N-K : ℕ) : ℝ)*Real.log ((N-K : ℕ) : ℝ) := by
  rw [binomialEntropy_mul_log, Nat.cast_sub hK]
  field_simp

theorem choose_le_two_rpow (N K : ℕ) : (N.choose K : ℝ) ≤ (2:ℝ)^(binomialEntropy N K) := by
  by_cases hK : K ≤ N
  · have hC : 0 < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hK
    have h := (log_choose_entropy_bounds N K hK).2
    rw [← bE_nat_eq N K hK] at h
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hC]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hK)]
    simp only [Nat.cast_zero]; positivity

theorem two_rpow_le_choose (N K : ℕ) (hK : K ≤ N) :
    (2:ℝ)^(binomialEntropy N K) ≤ ((N : ℝ)+1)*N.choose K := by
  have hC : 0 < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hK
  have h := (log_choose_entropy_bounds N K hK).1
  rw [← bE_nat_eq N K hK] at h
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (by positivity : (0:ℝ) < ((N:ℝ)+1)*N.choose K),
    Real.log_mul (by positivity) hC.ne']
  exact Real.exp_le_exp.2 (by linarith)

/-- Uniform continuity on a box. -/
theorem uc_box {ι : Type*} [Fintype ι] (Φ : (ι → ℝ) → ℝ) (hΦ : Continuous Φ) (R η : ℝ)
    (hη : 0 < η) : ∃ δ > 0, ∀ x y : ι → ℝ, (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) →
      (∀ i, |x i-y i| ≤ δ) → |Φ x-Φ y| ≤ η := by
  have hK : IsCompact (Metric.closedBall (0 : ι → ℝ) (max R 0)) := isCompact_closedBall _ _
  have hu := hK.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu η hη
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have mem : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → z ∈ Metric.closedBall (0 : ι → ℝ) (max R 0) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs]; exact (hz i).trans (le_max_left _ _)
  have := h x (mem x hx) y (mem y hy) ((dist_pi_le_iff hδ.le).2 fun i => by
    rw [Real.dist_eq]; exact hxy i)
  rwa [Real.dist_eq] at this

/-- Products of binomials are at most the binomial of the sums. -/
theorem prod_choose_le_choose_sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    (∏ i ∈ s, (a i).choose (b i)) ≤ (∑ i ∈ s, a i).choose (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    calc (a i).choose (b i)*∏ j ∈ s, (a j).choose (b j)
        ≤ (a i).choose (b i)*(∑ j ∈ s, a j).choose (∑ j ∈ s, b j) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by
        rw [Nat.add_choose_eq]
        exact Finset.single_le_sum (f := fun p : ℕ × ℕ => (a i).choose p.1*(∑ j ∈ s, a j).choose p.2)
          (fun _ _ => Nat.zero_le _)
          (show (b i, ∑ j ∈ s, b j) ∈ Finset.antidiagonal _ from Finset.mem_antidiagonal.2 rfl)

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.bE_homog
#print axioms APSPResearch.Frontier.choose_le_two_rpow
#print axioms APSPResearch.Frontier.two_rpow_le_choose
#print axioms APSPResearch.Frontier.uc_box
#print axioms APSPResearch.Frontier.prod_choose_le_choose_sum

end

-- ported by pkg/scripts/port.py

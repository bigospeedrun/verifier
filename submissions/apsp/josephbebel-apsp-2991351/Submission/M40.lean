import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Submission.M29
import Submission.M31
import Submission.M33
import Submission.M37
import Submission.M4
import Submission.M41
import Submission.M42
import Submission.M6
import Submission.M7
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `UpstreamSelectorInterpreter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Run the serialized selector arithmetic in the Light host. The interpreter uses
the same six-word record layout as the raw word-RAM interpreter.
-/

namespace APSPResearch

open Light

namespace SelectorRecord

/-- Signed interpretation of a single selector operation in host memory. -/
def intValue (r : SelectorRecord) (μ : ℕ → ℤ) : ℤ :=
  match r.op with
  | .add => μ r.left.toNat + μ r.right.toNat
  | .sub => μ r.left.toNat - μ r.right.toNat
  | .mul => μ r.left.toNat * μ r.right.toNat

def intApply (r : SelectorRecord) (μ : ℕ → ℤ) : ℕ → ℤ :=
  Function.update μ r.dst.toNat (r.intValue μ)

def HostFits (r : SelectorRecord) (lim : Limits) (μ : ℕ → ℤ) : Prop :=
  lim.Addr r.dst ∧ lim.Addr r.left ∧ lim.Addr r.right ∧ |r.intValue μ| ≤ lim.word

end SelectorRecord

/-- Interpret one record whose address is in local zero. Only the selected
arithmetic operation is evaluated. -/
def lightSelectorRecordBody : Stmt :=
  .set 1 (M (v 0)) ;;
  .set 2 (M (M (v 0 +' k 1))) ;;
  .set 3 (M (M (v 0 +' k 2))) ;;
  .ite (M (v 0 +' k 3) =' k 1)
    (.store (v 1) (v 2 +' v 3))
    (.ite (M (v 0 +' k 4) =' k 1)
      (.store (v 1) (v 2 -' v 3))
      (.store (v 1) (v 2 *' v 3)))

def lightSelectorRecordTime : ℕ := 48

theorem lightSelectorRecord_meets
    {lim : Limits} {P : Program} {pEntry d p : ℕ} {μ : ℕ → ℤ} (r : SelectorRecord)
    (hentry : P[pEntry]? = some lightSelectorRecordBody)
    (hseg : Seg μ p r.encode) (hspace : p+6 ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hfit : r.HostFits lim μ) :
    Meets lim P pEntry d [p] μ lightSelectorRecordTime
      (fun _ μ' => μ' = r.intApply μ) := by
  apply Meets.of_body hentry
  obtain ⟨hd,hl,hr,hv⟩ := hfit
  obtain ⟨hd₀,hd₁⟩ := hd
  obtain ⟨hl₀,hl₁⟩ := hl
  obtain ⟨hr₀,hr₁⟩ := hr
  obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
  have hread0 : μ p = r.dst := by simpa [SelectorRecord.encode] using hseg 0 (by simp [SelectorRecord.encode])
  have hread1 : μ (p+1) = r.left := by simpa [SelectorRecord.encode] using hseg 1 (by simp [SelectorRecord.encode])
  have hread2 : μ (p+2) = r.right := by simpa [SelectorRecord.encode] using hseg 2 (by simp [SelectorRecord.encode])
  have hread3 : μ (p+3) = r.flag .add := by simpa [SelectorRecord.encode] using hseg 3 (by simp [SelectorRecord.encode])
  have hread4 : μ (p+4) = r.flag .sub := by simpa [SelectorRecord.encode] using hseg 4 (by simp [SelectorRecord.encode])
  have haddr2 : ((p : ℤ) + 2).toNat = p + 2 := by omega
  have haddr3 : ((p : ℤ) + 3).toNat = p + 3 := by omega
  have haddr4 : ((p : ℤ) + 4).toNat = p + 4 := by omega
  have hdst : (r.dst.toNat : ℤ) = r.dst := by omega
  unfold lightSelectorRecordBody
  unfold lightSelectorRecordTime
  light_set r.dst using hread0
  light_set (μ r.left.toNat) using hread1
  light_set (μ r.right.toNat) using haddr2, hread2
  have htestAdd : r.flag .add = 1 ↔ r.op = .add := by simp [SelectorRecord.flag]
  have htestSub : r.flag .sub = 1 ↔ r.op = .sub := by simp [SelectorRecord.flag]
  light_if ha hn : r.op = .add using haddr3, hread3, htestAdd
  · have hval : r.intValue μ = μ r.left.toNat + μ r.right.toNat := by simp [SelectorRecord.intValue, ha]
    light_store r.dst.toNat (r.intValue μ) using hval, hdst
    rfl
  · light_if hs hm : r.op = .sub using haddr4, hread4, htestSub
    · have hval : r.intValue μ = μ r.left.toNat - μ r.right.toNat := by simp [SelectorRecord.intValue, hs]
      light_store r.dst.toNat (r.intValue μ) using hval, hdst
      rfl
    · have hop : r.op = .mul := by cases h : r.op <;> simp_all
      have hval : r.intValue μ = μ r.left.toNat * μ r.right.toNat := by simp [SelectorRecord.intValue, hop]
      light_store r.dst.toNat (r.intValue μ) using hval, hdst
      rfl

/-- Encoding host memory into the raw machine commutes with a selector
operation at nonnegative addresses. -/
theorem selectorRecord_intApply_raw
    {w : ℕ} (r : SelectorRecord) (μ : ℕ → ℤ)
    (hd : 0 ≤ r.dst) (hl : 0 ≤ r.left) (hr : 0 ≤ r.right) :
    r.apply (fun i => if i < 0 then 0 else BitVec.ofInt w (μ i.toNat)) =
      fun i => if i < 0 then 0 else BitVec.ofInt w (r.intApply μ i.toNat) := by
  funext i
  by_cases hi : i < 0
  · simp [SelectorRecord.apply, Function.update_of_ne (by omega : i ≠ r.dst), hi]
  · have heq : i.toNat = r.dst.toNat ↔ i = r.dst := by omega
    by_cases h : i = r.dst
    · subst i
      simp only [SelectorRecord.apply, SelectorRecord.intApply, Function.update_self, if_neg hi]
      cases h : r.op <;> simp [h, SelectorRecord.intValue, not_lt.mpr hl, not_lt.mpr hr,
        ← BitVec.ofInt_add, ← BitVec.ofInt_mul, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, sub_eq_add_neg]
    · simp [SelectorRecord.apply, SelectorRecord.intApply, hi, h, heq]


/-- Run a sequence of fixed-width selector records. Locals zero and one hold
the record base and record count. -/
def lightSelectorStreamBody (pRecord : ℕ) : Stmt :=
  .for 2 (v 1) (.call pRecord [v 0 +' k 6 *' v 2] 3)

def lightSelectorStreamTime (len : ℕ) : ℕ :=
  len * (lightSelectorRecordTime + 15) + 6

theorem lightSelectorStream_meets
    {lim : Limits} {P : Program} {pEntry pRecord d base : ℕ} {μ : ℕ → ℤ}
    (records : List SelectorRecord)
    (hentry : P[pEntry]? = some (lightSelectorStreamBody pRecord))
    (hrecord : P[pRecord]? = some lightSelectorRecordBody)
    (hdepth : d < lim.depth)
    (hspace : base+6*records.length ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hconstant : 6 ≤ lim.word)
    (hsteps : ∀ j (hj : j < records.length),
      let current := (records.take j).foldl (fun m r => r.intApply m) μ
      Seg current (base+6*j) records[j].encode ∧ records[j].HostFits lim current) :
    Meets lim P pEntry d [base,records.length] μ (lightSelectorStreamTime records.length)
      (fun _ μ' => μ' = records.foldl (fun m r => r.intApply m) μ) := by
  apply Meets.of_body hentry
  let len := records.length
  let current (j : ℕ) := (records.take j).foldl (fun m r => r.intApply m) μ
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ scratch, σ = ⟨frame [(base : ℤ),len,j,scratch], current j⟩
  have hnword : (len : ℤ) ≤ lim.word := by omega
  have hloop : Ends lim P d (lightSelectorStreamBody pRecord)
      ⟨frame [(base : ℤ),len], μ⟩ (lightSelectorStreamTime len) (Inv len) := by
    unfold lightSelectorStreamBody
    refine Ends.for Inv len (lightSelectorRecordTime+7) ?_ ?_ ?_ ?_ hnword ?_
    · refine ⟨0,?_⟩
      simpa [current,update_frame_setLocal] using (frame_append_zeros [(base : ℤ),len,0] 1).symm
    · rintro j σ hj _ ⟨scratch,rfl⟩
      have haddress : base+6*j+6 ≤ lim.space := by omega
      obtain ⟨hseg,hfit⟩ := hsteps j hj
      have he := lightSelectorRecord_meets (d := d+1) records[j] hrecord hseg haddress hwords hfit
      light_call he with ret μ₁ hmem
      subst μ₁
      have hnext : current (j+1) = records[j].intApply (current j) := by
        unfold current
        rw [List.take_add_one]
        simp only [List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp,ret, ?_⟩
      simp [update_frame_setLocal,hnext,Nat.cast_add,current]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨scratch,rfl⟩
      simp
    · simp [lightSelectorStreamTime, Expr.cost]
      ring_nf
      exact le_rfl
  refine hloop.mono le_rfl ?_
  rintro σ ⟨scratch,rfl⟩
  exact congrArg (fun rs : List SelectorRecord => rs.foldl (fun m r => r.intApply m) μ)
    List.take_length


/-- The memory transformer used by the host trace is the raw interpreter's
transformer after encoding nonnegative host addresses as raw addresses. -/
theorem selectorStream_intApply_raw {w : ℕ} (records : List SelectorRecord) (μ : ℕ → ℤ)
    (haddr : ∀ r ∈ records, 0 ≤ r.dst ∧ 0 ≤ r.left ∧ 0 ≤ r.right) :
    records.foldl (fun m r => r.apply m) (fun i => if i < 0 then 0 else BitVec.ofInt w (μ i.toNat)) =
      fun i => if i < 0 then 0 else BitVec.ofInt w ((records.foldl (fun m r => r.intApply m) μ) i.toNat) := by
  induction records generalizing μ with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.foldl_cons]
    obtain ⟨hd,hl,hr⟩ := haddr r List.mem_cons_self
    rw [selectorRecord_intApply_raw r μ hd hl hr]
    exact ih _ (fun q hq => haddr q (List.mem_cons_of_mem r hq))


private theorem selectorRecord_segment {μ : ℕ → ℤ} {base : ℕ}
    (records : List SelectorRecord) (h : Seg μ base (selectorRecordsWords records))
    (j : ℕ) (hj : j < records.length) : Seg μ (base+6*j) records[j].encode := by
  induction records generalizing base j with
  | nil => simp at hj
  | cons r rs ih =>
    change Seg μ base (r.encode ++ selectorRecordsWords rs) at h
    obtain ⟨hhead,htail⟩ := seg_append.mp h
    cases j with
    | zero => simpa using hhead
    | succ j =>
      have hnext := ih htail j (by simpa using hj)
      simpa [SelectorRecord.encode, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext

private theorem selectorStream_read_unchanged (records : List SelectorRecord) (μ : ℕ → ℤ) (a : ℕ)
    (hout : ∀ r ∈ records, a ≠ r.dst.toNat) :
    records.foldl (fun m r => r.intApply m) μ a = μ a := by
  induction records generalizing μ with
  | nil => rfl
  | cons r rs ih =>
    change rs.foldl (fun m record => record.intApply m) (r.intApply μ) a = μ a
    rw [ih _ (fun q hq => hout q (List.mem_cons_of_mem r hq))]
    exact Function.update_of_ne (hout r List.mem_cons_self) _ _

/-- Execute a loaded selector stream from an immutable contiguous input region.
Only arithmetic fit of the actual stream must be established at each step. -/
theorem lightSelectorStream_loaded_meets
    {lim : Limits} {P : Program} {pEntry pRecord d base : ℕ} {μ : ℕ → ℤ}
    (records : List SelectorRecord)
    (hentry : P[pEntry]? = some (lightSelectorStreamBody pRecord))
    (hrecord : P[pRecord]? = some lightSelectorRecordBody)
    (hdepth : d < lim.depth)
    (hspace : base+6*records.length ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hconstant : 6 ≤ lim.word)
    (hload : Seg μ base (selectorRecordsWords records))
    (hdisjoint : ∀ r ∈ records, r.dst.toNat < base ∨ base+6*records.length ≤ r.dst.toNat)
    (hfit : ∀ j (hj : j < records.length),
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ)) :
    Meets lim P pEntry d [base,records.length] μ (lightSelectorStreamTime records.length)
      (fun _ μ' => μ' = records.foldl (fun m r => r.intApply m) μ) := by
  apply lightSelectorStream_meets records hentry hrecord hdepth hspace hwords hconstant
  intro j hj
  refine ⟨(selectorRecord_segment records hload j hj).congr ?_, hfit j hj⟩
  intro i hi
  have hi₆ : i < 6 := hi
  apply selectorStream_read_unchanged
  intro r hr
  have hsep := hdisjoint r (List.mem_of_mem_take hr)
  omega


/-- The Light stream can consume the serialized arithmetic program of an
existing raw selector trace. Its result agrees with the raw blocks after
encoding host memory into words. -/
theorem lightSelectorStream_compiled_meets
    {I : Type} {w : ℕ}
    {lim : Limits} {P : Program} {pEntry pRecord d base : ℕ} {μ : ℕ → ℤ}
    (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I))
    (hentry : P[pEntry]? = some (lightSelectorStreamBody pRecord))
    (hrecord : P[pRecord]? = some lightSelectorRecordBody)
    (hdepth : d < lim.depth)
    (hspace : base+6*(selectorProgramRecords layout ops).length ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hconstant : 6 ≤ lim.word)
    (hload : Seg μ base (selectorRecordsWords (selectorProgramRecords layout ops)))
    (hdisjoint : ∀ r ∈ selectorProgramRecords layout ops,
      r.dst.toNat < base ∨ base+6*(selectorProgramRecords layout ops).length ≤ r.dst.toNat)
    (hfit : ∀ j (hj : j < (selectorProgramRecords layout ops).length),
      let records := selectorProgramRecords layout ops
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ)) :
    Meets lim P pEntry d [base,(selectorProgramRecords layout ops).length] μ
      (lightSelectorStreamTime (selectorProgramRecords layout ops).length)
      (fun _ μ' =>
        layout.blockRun ops (fun i => if i < 0 then 0 else BitVec.ofInt w (μ i.toNat)) =
          fun i => if i < 0 then 0 else BitVec.ofInt w (μ' i.toNat)) := by
  refine (lightSelectorStream_loaded_meets (selectorProgramRecords layout ops)
    hentry hrecord hdepth hspace hwords hconstant hload hdisjoint hfit).mono le_rfl ?_
  rintro _ _ rfl
  rw [← selectorProgramRecords_fold]
  apply selectorStream_intApply_raw
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨(hfit j hj).1.1, (hfit j hj).2.1.1, (hfit j hj).2.2.1.1⟩

end APSPResearch

end

/-! ### merged from `UpstreamSelectorNormalize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Compose the host selector stream with the full-fold normalization pipeline.
The stream writes the paired numerator arrays before the normalizer builds
its table and materializes the caller's block-major count payload.
-/

namespace APSPResearch

open Light Light.Filter2

theorem selectorStream_kept (records : List SelectorRecord) (μ : ℕ → ℤ) (fr : ℕ)
    (hbelow : ∀ r ∈ records, fr ≤ r.dst.toNat) :
    Kept μ (records.foldl (fun m r => r.intApply m) μ) fr := by
  induction records generalizing μ with
  | nil => intro i _; rfl
  | cons r rs ih =>
    intro i hi
    have hrec : fr ≤ r.dst.toNat := hbelow r List.mem_cons_self
    change rs.foldl (fun m q => q.intApply m) (r.intApply μ) i = μ i
    rw [ih _ (fun q hq => hbelow q (List.mem_cons_of_mem r hq)) i hi]
    exact Function.update_of_ne (by omega) _ _

/-- Run the loaded trace and normalize its paired numerator output. The final
two arguments locate the serialized selector records. -/
def selectorNormalizeBody (pStream pPrepare : ℕ) : Stmt :=
  .call pStream [v 7, v 8] 9 ;;
  .call pPrepare [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 10 ;;
  .set 0 (v 10)

def selectorNormalizeTime (len s traceLength : ℕ) : ℕ :=
  lightSelectorStreamTime traceLength + prepareFoldedNormalizeTime len s + 15

theorem selectorNormalize_meets
    {lim : Limits} {P : Program}
    {pEntry pStream pRecord pPrepare pBits pPow pNorm pQuot : ℕ}
    {d fr lo hi powers depth base : ℕ} {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (records : List SelectorRecord)
    (hentry : P[pEntry]? = some (selectorNormalizeBody pStream pPrepare))
    (hstream : P[pStream]? = some (lightSelectorStreamBody pRecord))
    (hrecord : P[pRecord]? = some lightSelectorRecordBody)
    (hprepare : P[pPrepare]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (htraceSpace : base+6*records.length ≤ lim.space)
    (hconstant : 6 ≤ lim.word)
    (hload : Seg μ base (selectorRecordsWords records))
    (htraceDisjoint : ∀ r ∈ records, r.dst.toNat < base ∨ base+6*records.length ≤ r.dst.toNat)
    (htraceFrame : ∀ r ∈ records, fr ≤ r.dst.toNat)
    (hfit : ∀ j (hj : j < records.length),
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ))
    (hscaled : ∀ i < x.len,
      let result := records.foldl (fun m r => r.intApply m) μ
      result (lo+i) + result (hi+i) =
        (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : (4 : ℤ)^depth*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,(4 : ℤ)^depth,powers,x.s,base,records.length] μ
      (selectorNormalizeTime x.len x.s records.length)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  apply Meets.of_body hentry
  have hstreamdepth : d+1 < lim.depth := by omega
  have hpredepth : (d+1)+1 < lim.depth := by omega
  have hs := lightSelectorStream_loaded_meets (d := d+1) records hstream hrecord
    hstreamdepth htraceSpace hwords hconstant hload htraceDisjoint hfit
  unfold selectorNormalizeBody
  light_call hs using selectorNormalizeTime with ret μ₁ hmem
  subst μ₁
  have hkept' : Kept μ₀ (records.foldl (fun m r => r.intApply m) μ) fr := fun i hi =>
    (selectorStream_kept records μ fr htraceFrame i hi).trans (hkept i hi)
  have hp := prepareFoldedNormalize_meets hprepare hbitsEntry hpowEntry hnormEntry hquotEntry
    hpredepth hscaled hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept'
  light_call hp using selectorNormalizeTime with result μ₂ hpost
  have hret : result = (x.len : ℤ) := hpost.1
  have hlenWord : (x.len : ℤ) ≤ lim.word := by omega
  light_set (x.len : ℤ) using hret, selectorNormalizeTime
  simpa [hret, frame, setLocal] using hpost


/-- A cell fits after the trace if its initial value fits or the trace writes it. -/
theorem selectorStream_wordBounds (records : List SelectorRecord) (μ : ℕ → ℤ) (lim : Limits)
    (a : ℕ) (hμ : |μ a| ≤ lim.word ∨ ∃ r ∈ records, r.dst.toNat = a)
    (hfit : ∀ j (hj : j < records.length),
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ)) :
    |records.foldl (fun m r => r.intApply m) μ a| ≤ lim.word := by
  have hp (j : ℕ) (hj : j ≤ records.length) :
      (|μ a| ≤ lim.word ∨ ∃ r ∈ records.take j, r.dst.toNat = a) →
        |(records.take j).foldl (fun m r => r.intApply m) μ a| ≤ lim.word := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < records.length := by omega
      rw [List.take_add_one]
      simp only [List.getElem?_eq_getElem hj', Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil, SelectorRecord.intApply]
      by_cases ha : a = records[j].dst.toNat
      · intro _
        rw [ha, Function.update_self]
        exact (hfit j hj').2.2.2
      · rw [Function.update_of_ne ha]
        rintro (h | ⟨r, hr, heq⟩)
        · exact ih hj'.le (Or.inl h)
        · rcases List.mem_append.mp hr with hr | hr
          · exact ih hj'.le (Or.inr ⟨r, hr, heq⟩)
          · have : r = records[j] := by simpa using hr
            exact (ha (heq.symm.trans (congrArg (fun q : SelectorRecord => q.dst.toNat) this))).elim
  simpa only [List.take_length] using hp records.length le_rfl (by simpa only [List.take_length] using hμ)

/-- Translate a signed numerator identity established for the raw arithmetic
blocks into the integer identity required by the host normalizer. -/
theorem selectorStream_scaled_of_raw
    {I : Type} {w : ℕ} {lim : Limits} {x : OracleInst} {μ : ℕ → ℤ} {lo hi depth : ℕ}
    (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I))
    (hw : 0 < w) (hword : lim.word < (2 : ℤ)^(w-1))
    (hμ : ∀ i < x.len, ∀ a ∈ [lo+i, hi+i],
      |μ a| ≤ lim.word ∨ ∃ r ∈ selectorProgramRecords layout ops, r.dst.toNat = a)
    (hfit : ∀ j (hj : j < (selectorProgramRecords layout ops).length),
      let records := selectorProgramRecords layout ops
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ))
    (hraw : ∀ i < x.len,
      let result := layout.blockRun ops (fun a => if a < 0 then 0 else BitVec.ofInt w (μ a.toNat))
      (result (lo+i : ℕ)).toInt + (result (hi+i : ℕ)).toInt =
        (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ)) :
    ∀ i < x.len,
      let result := (selectorProgramRecords layout ops).foldl (fun m r => r.intApply m) μ
      result (lo+i) + result (hi+i) =
        (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
  let records := selectorProgramRecords layout ops
  let final := records.foldl (fun m r => r.intApply m) μ
  have heq := selectorStream_intApply_raw (w := w) records μ (by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨(hfit j hj).1.1, (hfit j hj).2.1.1, (hfit j hj).2.2.1.1⟩)
  have hrawCell (a : ℕ) (ha : |μ a| ≤ lim.word ∨ ∃ r ∈ records, r.dst.toNat = a) :
      (layout.blockRun ops (fun i => if i < 0 then 0 else BitVec.ofInt w (μ i.toNat)) a).toInt =
        final a := by
    rw [← selectorProgramRecords_fold]
    change ((records.foldl (fun m r => r.apply m)
      (fun i : ℤ => if i < 0 then 0 else BitVec.ofInt w (μ i.toNat))) (a : ℤ)).toInt = final a
    rw [heq]
    simp only [Int.toNat_natCast]
    obtain ⟨hlo,hhi⟩ := abs_le.mp (selectorStream_wordBounds records μ lim a ha hfit)
    exact BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  intro i hi
  have h := hraw i hi
  dsimp only at h
  rw [hrawCell _ (hμ i hi _ (by simp)), hrawCell _ (hμ i hi _ (by simp))] at h
  exact h

end APSPResearch

end

/-! ### merged from `UpstreamFullFoldArithmetic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Connect signed low and high selector outputs to the block-major count.
The proof reunites the saved-leaf partition and applies Walsh inversion
before reading the original modular agreement condition.
-/

namespace APSPResearch

open Light Light.Filter2

abbrev FoldMiddle (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)
abbrev FoldLeaf (k : ℕ) := Fin k → Option (Bool × Bool)

/-- The fixed-width arithmetic data for one request. Coordinate maps and
operand reads may depend on that request. -/
structure FullFoldWalshRequest (m k : ℕ) where
  normalL : Fin k → Bool
  normalR : Fin k → Bool
  signsL : Fin k → Bool
  signsR : Fin k → Bool
  middle : FoldMiddle m ≃ FoldMiddle m
  freqL : (Fin k → Bool) ≃ (Fin k → Bool)
  freqR : (Fin k → Bool) ≃ (Fin k → Bool)
  left : FoldMiddle m → (Fin k → Bool) → ℤ
  right : FoldMiddle m → (Fin k → Bool) → ℤ
  locL : Fin k → Bool
  locR : Fin k → Bool
  signL : ∀ p, binaryWalsh signsL p = (binaryWalsh locR (freqR p) : ℤ)
  signR : ∀ p, binaryWalsh signsR p = (binaryWalsh locL (freqL p) : ℤ)
  leaf : AlignedRawHalf m k × AlignedRawHalf m k → FoldLeaf k

namespace FullFoldWalshRequest

variable {m k : ℕ}

noncomputable def contribution (q : FullFoldWalshRequest m k) (p : AlignedRawHalf m k × AlignedRawHalf m k) : ℤ :=
  alignedRawPairTerm q.normalL q.normalR q.signsL q.signsR (fun l r =>
    let h := q.middle (alignedRareBits l, alignedRareBits r)
    (∑ b, binaryWalsh b (q.freqL (alignedFrequencyBits r)) * q.left h b) *
    (∑ b, binaryWalsh b (q.freqR (alignedFrequencyBits l)) * q.right h b)) p.1 p.2

noncomputable def leafValue (q : FullFoldWalshRequest m k) (leaf : FoldLeaf k) : ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p => q.leaf p = leaf), q.contribution p

noncomputable def low (q : FullFoldWalshRequest m k) (threshold : ℕ) : ℤ :=
  ∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < threshold),
    q.leafValue leaf

noncomputable def high (q : FullFoldWalshRequest m k) (threshold : ℕ) : ℤ :=
  alignedHighSavedSum threshold q.leafValue

theorem low_add_high (q : FullFoldWalshRequest m k) (threshold : ℕ) :
    q.low threshold + q.high threshold =
      (4 : ℤ)^(m+k) * ∑ h, q.left h q.locL * q.right h q.locR := by
  classical
  rw [low, high, ← alignedLowHighSaved_split]
  unfold leafValue
  rw [Finset.sum_fiberwise Finset.univ q.leaf q.contribution, Fintype.sum_prod_type]
  exact alignedRawWalshContraction q.normalL q.normalR q.signsL q.signsR
    q.middle q.freqL q.freqR q.left q.right q.locL q.locR q.signL q.signR

def blockIndices (x : OracleInst) (index : ℕ) : Finset ℕ :=
  (Finset.range x.n).filter (fun j =>
    index/(x.n*x.n)*x.s ≤ j ∧ j < (index/(x.n*x.n)+1)*x.s)

/-- The represented middle coordinates contain each genuine block position
and residue exactly once. Every padding coordinate has product zero. -/
structure Represents (q : FullFoldWalshRequest m k) (x : OracleInst) [NeZero x.p]
    (index : ℕ) (width : ℤ) where
  embed : (blockIndices x index) × ZMod x.p ↪ FoldMiddle m
  hleft : ∀ z,
      let pair := index % (x.n*x.n)
      let residue := x.AB.getD pair 0 % (x.p : ℤ)
      q.left (embed z) q.locL =
        if z.2 = (x.BC.getD (pair % x.n*x.n+z.1.val) 0 : ℤ) +
            (residue % width : ZMod x.p) then 1 else 0
  hright : ∀ z,
      let pair := index % (x.n*x.n)
      let residue := x.AB.getD pair 0 % (x.p : ℤ)
      q.right (embed z) q.locR =
        if z.2 = -(x.AC.getD (pair / x.n*x.n+z.1.val) 0 : ZMod x.p) -
            (width * (residue / width) : ℤ) then 1 else 0
  hpadding : ∀ h, h ∉ Set.range embed → q.left h q.locL * q.right h q.locR = 0

theorem selected_eq_count (q : FullFoldWalshRequest m k) (x : OracleInst) [NeZero x.p]
    (index threshold : ℕ) (width height : ℤ)
    (hw : 0 < width) (harea : (x.p : ℤ) ≤ height * width)
    (hrep : q.Represents x index width) :
    q.low threshold + q.high threshold =
      (4 : ℤ)^(m+k) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  classical
  obtain ⟨embed,hleft,hright,hpadding⟩ := hrep
  rw [q.low_add_high]
  congr 1
  rw [← Fintype.sum_of_injective embed embed.injective
    (fun z => q.left (embed z) q.locL * q.right (embed z) q.locR)
    (fun h => q.left h q.locL * q.right h q.locR) hpadding (fun _ => rfl)]
  simp_rw [hleft, hright]
  rw [Fintype.sum_prod_type]
  dsimp only [Prod.fst, Prod.snd]
  let pair := index % (x.n*x.n)
  let residue := x.AB.getD pair 0 % (x.p : ℤ)
  let read (j : ℕ) : ℤ :=
    ∑ y : ZMod x.p,
      (if y = (x.BC.getD (pair % x.n*x.n+j) 0 : ℤ) + (residue % width : ZMod x.p)
        then 1 else 0) *
      (if y = -(x.AC.getD (pair / x.n*x.n+j) 0 : ZMod x.p) -
        (width * (residue / width) : ℤ) then 1 else 0)
  change (∑ j : blockIndices x index, read j.val) = _
  rw [Finset.sum_coe_sort (blockIndices x index) read]
  obtain ⟨_,_,hdigits⟩ := blockMajor_requestDigits x.n x.p x.AB index width height hw harea
  have h := fullFold_blockMajorCount x.n x.s x.p x.AB x.BC x.AC index
    (residue % width) (width * (residue / width)) (by push_cast at hdigits ⊢; exact hdigits)
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) h
  simpa only [Nat.cast_sum, Nat.cast_mul, apply_ite, Nat.cast_one, Nat.cast_zero, blockIndices, read] using hcast

end FullFoldWalshRequest


/-- The two independently decoded output arrays suffice for the host
normalization premise. The operand encoding, padding, and signed selector
contractions are the inputs to this bridge. -/
theorem selectorStream_scaled_of_fullFold
    {I : Type} {m k w : ℕ} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {μ : ℕ → ℤ} {lo hi threshold : ℕ}
    (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I))
    (hw : 0 < w) (hword : lim.word < (2 : ℤ)^(w-1))
    (hμ : ∀ i < x.len, ∀ a ∈ [lo+i, hi+i],
      |μ a| ≤ lim.word ∨ ∃ r ∈ selectorProgramRecords layout ops, r.dst.toNat = a)
    (hfit : ∀ j (hj : j < (selectorProgramRecords layout ops).length),
      let records := selectorProgramRecords layout ops
      records[j].HostFits lim ((records.take j).foldl (fun m r => r.intApply m) μ))
    (width height : ℤ) (hwidth : 0 < width) (harea : (x.p : ℤ) ≤ height * width)
    (req : ∀ i, i < x.len → FullFoldWalshRequest m k)
    (hrep : ∀ i (hi' : i < x.len), (req i hi').Represents x i width)
    (hread : ∀ i (hi' : i < x.len),
      let result := layout.blockRun ops (fun a => if a < 0 then 0 else BitVec.ofInt w (μ a.toNat))
      (result (lo+i : ℕ)).toInt = (req i hi').low threshold ∧
        (result (hi+i : ℕ)).toInt = (req i hi').high threshold) :
    ∀ i < x.len,
      let result := (selectorProgramRecords layout ops).foldl (fun m r => r.intApply m) μ
      result (lo+i) + result (hi+i) =
        (4 : ℤ)^(m+k) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
  apply selectorStream_scaled_of_raw layout ops hw hword hμ hfit
  intro i hi'
  obtain ⟨hlo,hhi⟩ := hread i hi'
  dsimp only at hlo hhi ⊢
  rw [hlo,hhi]
  exact (req i hi').selected_eq_count x i threshold width height hwidth harea (hrep i hi')

end APSPResearch

end

/-! ### merged from `OraclePackedRequests` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open scoped Matrix

/-- A candidate's flattened pair index and its two original matrix rows. -/
def oracleFoldPair (x : OracleInst) (index : ℕ) : ℕ := index % (x.n*x.n)

def oracleFoldRows (x : OracleInst) (hn : 0 < x.n) (index : ℕ) : Fin x.n × Fin x.n :=
  let pair := oracleFoldPair x index
  ⟨⟨pair / x.n, (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt _ (Nat.mul_pos hn hn))⟩,
    ⟨pair % x.n,Nat.mod_lt _ hn⟩⟩

theorem oracleFoldRows_flatten (x : OracleInst) (hn : 0 < x.n) (index : ℕ) :
    let rows := oracleFoldRows x hn index
    rows.1.val*x.n + rows.2.val = oracleFoldPair x index := by
  dsimp only [oracleFoldRows]
  simpa only [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div (oracleFoldPair x index) x.n

theorem oracleFoldIndex_flatten (x : OracleInst) (hn : 0 < x.n) (index : ℕ) :
    let rows := oracleFoldRows x hn index
    (index/(x.n*x.n))*(x.n*x.n) + (rows.1.val*x.n+rows.2.val) = index := by
  dsimp only
  rw [oracleFoldRows_flatten]
  simpa only [oracleFoldPair,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div index (x.n*x.n)

private theorem oracleFoldRowIndex_lt {n : ℕ} (row : Fin n) {col : ℕ} (hc : col < n) :
    row.val*n+col < n*n := by
  calc
    _ < row.val*n+n := Nat.add_lt_add_left hc _
    _ = (row.val+1)*n := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ n*n := Nat.mul_le_mul_right _ row.isLt

/-- The factorization uses the BC row of the second endpoint and the AC
row of the first endpoint. The target is the negated AB entry. -/
def oraclePackedLeft (x : OracleInst) (μ : ℕ → ℤ) (j : Fin x.n) (v : ℕ) : ℤ :=
  μ (x.bc+j.val*x.n+v)

def oraclePackedRight (x : OracleInst) (μ : ℕ → ℤ) (v : ℕ) (i : Fin x.n) : ℤ :=
  μ (x.ac+i.val*x.n+v)

def oraclePackedTarget (x : OracleInst) (μ : ℕ → ℤ) (j i : Fin x.n) : ℤ :=
  -μ (x.ab+i.val*x.n+j.val)

theorem oraclePackedLeft_segment_fromMatrices (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.toTriInst.Pre μ fr) (j : Fin x.n) (v : ℕ) (hv : v < x.n) :
    oraclePackedLeft x μ j v = x.BC.getD (j.val*x.n+v) 0 := by
  have hi : j.val*x.n+v < x.BC.length := by rw [h.lenBC]; exact oracleFoldRowIndex_lt j hv
  have hh := h.segBC (j.val*x.n+v) hi
  simpa [oraclePackedLeft,Nat.add_assoc,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using hh

theorem oraclePackedLeft_segment (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre μ fr) (j : Fin x.n) (v : ℕ) (hv : v < x.n) :
    oraclePackedLeft x μ j v = x.BC.getD (j.val*x.n+v) 0 :=
  oraclePackedLeft_segment_fromMatrices x h.toPre j v hv

theorem oraclePackedRight_segment_fromMatrices (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.toTriInst.Pre μ fr) (v : ℕ) (i : Fin x.n) (hv : v < x.n) :
    oraclePackedRight x μ v i = x.AC.getD (i.val*x.n+v) 0 := by
  have hi : i.val*x.n+v < x.AC.length := by rw [h.lenAC]; exact oracleFoldRowIndex_lt i hv
  have hh := h.segAC (i.val*x.n+v) hi
  simpa [oraclePackedRight,Nat.add_assoc,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using hh

theorem oraclePackedRight_segment (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre μ fr) (v : ℕ) (i : Fin x.n) (hv : v < x.n) :
    oraclePackedRight x μ v i = x.AC.getD (i.val*x.n+v) 0 :=
  oraclePackedRight_segment_fromMatrices x h.toPre v i hv

theorem oraclePackedTarget_segment_fromMatrices (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.toTriInst.Pre μ fr) (hn : 0 < x.n) (index : ℕ) :
    let rows := oracleFoldRows x hn index
    oraclePackedTarget x μ rows.2 rows.1 = -x.AB.getD (oracleFoldPair x index) 0 := by
  let rows := oracleFoldRows x hn index
  have hi : rows.1.val*x.n+rows.2.val < x.AB.length := by
    rw [h.lenAB]
    exact oracleFoldRowIndex_lt rows.1 rows.2.isLt
  have hh := h.segAB (rows.1.val*x.n+rows.2.val) hi
  have hflat : rows.1.val*x.n+rows.2.val = oracleFoldPair x index :=
    oracleFoldRows_flatten x hn index
  change -μ (x.ab+rows.1.val*x.n+rows.2.val) = _
  rw [Nat.add_assoc,hh,← hflat]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem oraclePackedTarget_segment (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre μ fr) (hn : 0 < x.n) (index : ℕ) :
    let rows := oracleFoldRows x hn index
    oraclePackedTarget x μ rows.2 rows.1 = -x.AB.getD (oracleFoldPair x index) 0 :=
  oraclePackedTarget_segment_fromMatrices x h.toPre hn index

/-- The pair and local middle indices used by a raw request are genuine
positions in the corresponding matrix segments. -/
theorem oraclePackedRequest_belowFrame (x : OracleInst) {μ : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre μ fr) (index : ℕ) (v : FullFoldWalshRequest.blockIndices x index) :
    let rows := oracleFoldRows x (by have := h.n_pos; omega : 0 < x.n) index
    x.ab+oracleFoldPair x index < fr ∧
    x.bc+rows.2.val*x.n+v.val < fr ∧ x.ac+rows.1.val*x.n+v.val < fr := by
  let rows := oracleFoldRows x (by have := h.n_pos; omega : 0 < x.n) index
  have hv : v.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp v.property).1
  have hpair : oracleFoldPair x index < x.n*x.n := by
    rw [← oracleFoldRows_flatten x (by have := h.n_pos; omega) index]
    exact oracleFoldRowIndex_lt rows.1 rows.2.isLt
  have hl := oracleFoldRowIndex_lt rows.2 hv
  have hr := oracleFoldRowIndex_lt rows.1 hv
  have ha := h.belowAB
  have hb := h.belowBC
  have hc := h.belowAC
  change x.ab+oracleFoldPair x index < fr ∧
    x.bc+rows.2.val*x.n+v.val < fr ∧ x.ac+rows.1.val*x.n+v.val < fr
  omega

/-- A common binary shape fits the decoded middle block and both
physical endpoint coordinates. The bounds are uniform over the trial
moduli below the chosen maximum. -/
structure OraclePackedLayout (x : OracleInst) (index : ℕ) where
  side : ℕ
  middleBits : ℕ
  outerBits : ℕ
  sidePos : 0 < side
  squareFits : x.p ≤ side*side
  middleFits : min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p ≤ 2^middleBits*2^middleBits
  outerFits : x.n*side ≤ 2^outerBits

def oraclePackedLayout (x : OracleInst) (index maxModulus : ℕ)
    (hp : 0 < maxModulus) (hle : x.p ≤ maxModulus) : OraclePackedLayout x index :=
  let shape := fullFoldAddressShape x.n x.s maxModulus
  let hfit := fullFoldAddressShape_fits x.n x.s maxModulus
    (min x.s (x.n-(index/(x.n*x.n))*x.s)) x.p hp (min_le_left _ _) hle
  ⟨shape.1,shape.2.1,shape.2.2,hfit.1,hfit.2.1,hfit.2.2.1,hfit.2.2.2⟩

namespace OraclePackedLayout

variable {x : OracleInst} {index : ℕ} (layout : OraclePackedLayout x index)

def middleRank [NeZero x.p] :
    (FullFoldWalshRequest.blockIndices x index × ZMod x.p) ≃
      Fin (min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p) :=
  walshMiddleRank (blockMajorMiddleRank x.n x.s (index/(x.n*x.n)))

def middleEmbed [NeZero x.p] :
    (FullFoldWalshRequest.blockIndices x index × ZMod x.p) ↪ FoldMiddle layout.middleBits :=
  embedWalshAddress (middleRank (x := x) (index := index)) (walshMiddleLayout layout.middleBits)
    layout.middleFits

def middleDecode [NeZero x.p] (h : FoldMiddle layout.middleBits) :
    Option (FullFoldWalshRequest.blockIndices x index × ZMod x.p) :=
  decodeWalshAddress (middleRank (x := x) (index := index)) (walshMiddleLayout layout.middleBits) h

def outerEmbed : (Fin x.n × Fin layout.side) ↪ (Fin layout.outerBits → Bool) :=
  embedWalshAddress finProdFinEquiv (walshWordIndex layout.outerBits) layout.outerFits

def outerDecode (a : Fin layout.outerBits → Bool) : Option (Fin x.n × Fin layout.side) :=
  decodeWalshAddress finProdFinEquiv (walshWordIndex layout.outerBits) a

def positions [NeZero x.p] (μ : ℕ → ℤ) (hn : 0 < x.n) :
    (Fin x.n × Fin layout.side) × (Fin x.n × Fin layout.side) :=
  let rows := oracleFoldRows x hn index
  cyclicRequestPosition (oraclePackedTarget x μ) x.p layout.side layout.side
    layout.sidePos layout.squareFits rows.2 rows.1

def left [NeZero x.p] (μ : ℕ → ℤ) :
    FoldMiddle layout.middleBits → (Fin layout.outerBits → Bool) → ℤ :=
  fullFoldWalshLeftOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedLeft x μ)
    x.p layout.side layout.middleDecode layout.outerDecode

def right [NeZero x.p] (μ : ℕ → ℤ) :
    FoldMiddle layout.middleBits → (Fin layout.outerBits → Bool) → ℤ :=
  fullFoldWalshRightOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedRight x μ)
    x.p layout.side layout.side layout.middleDecode layout.outerDecode

/-- Build the request from the host memory. The middle and outer matrices
are the selected invertible restrictions of the coordinate transforms. -/
noncomputable def request [NeZero x.p] (μ : ℕ → ℤ) (hn : 0 < x.n)
    (normalL normalR : Fin layout.outerBits → Bool)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin layout.outerBits) (Fin layout.outerBits) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits layout.outerBits ×
      AlignedRawHalf layout.middleBits layout.outerBits → FoldLeaf layout.outerBits) :
    FullFoldWalshRequest layout.middleBits layout.outerBits :=
  let pos := layout.positions μ hn
  let aL := layout.outerEmbed pos.1
  let aR := layout.outerEmbed pos.2
  {
    normalL := normalL
    normalR := normalR
    signsL := (walshVectorEquiv layout.outerBits).symm (ΞLᵀ *ᵥ walshVectorEquiv layout.outerBits aR)
    signsR := (walshVectorEquiv layout.outerBits).symm (ΞRᵀ *ᵥ walshVectorEquiv layout.outerBits aL)
    middle := Equiv.prodCongr (binaryWalshMatrixEquiv ΓL hΓL) (binaryWalshMatrixEquiv ΓR hΓR)
    freqL := binaryWalshMatrixEquiv ΞR hΞR
    freqR := binaryWalshMatrixEquiv ΞL hΞL
    left := layout.left μ
    right := layout.right μ
    locL := aL
    locR := aR
    signL := binaryWalsh_matrixLocator ΞL hΞL aR
    signR := binaryWalsh_matrixLocator ΞR hΞR aL
    leaf := leaf
  }

/-- The digit coordinates use the exact Euclidean split of the AB word,
in the same orientation as the host's block-major specification. -/
theorem positions_digits_fromMatrices [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.toTriInst.Pre μ fr)
    (hn : 0 < x.n) :
    let pos := layout.positions μ hn
    let residue := x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ)
    ((pos.1.2.val : ℕ) : ℤ) = residue % layout.side ∧
      ((pos.2.2.val : ℕ) : ℤ) = residue / layout.side := by
  let residue := x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ)
  have hw : (0 : ℤ) < layout.side := by exact_mod_cast layout.sidePos
  have harea : (x.p : ℤ) ≤ (layout.side : ℤ)*(layout.side : ℤ) := by exact_mod_cast layout.squareFits
  obtain ⟨hl,hr,_⟩ := blockMajor_requestDigits x.n x.p x.AB index layout.side layout.side hw harea
  change ((((-oraclePackedTarget x μ (oracleFoldRows x hn index).2
    (oracleFoldRows x hn index).1) % (x.p : ℤ) % layout.side).toNat : ℕ) : ℤ) =
      residue % layout.side ∧
    ((((-oraclePackedTarget x μ (oracleFoldRows x hn index).2
    (oracleFoldRows x hn index).1) % (x.p : ℤ) / layout.side).toNat : ℕ) : ℤ) =
      residue / layout.side
  have ht := oraclePackedTarget_segment_fromMatrices x hpre hn index
  dsimp only at ht
  rw [ht, neg_neg]
  exact ⟨Int.toNat_of_nonneg hl.1,Int.toNat_of_nonneg hr.1⟩

theorem positions_digits [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hn : 0 < x.n) :
    let pos := layout.positions μ hn
    let residue := x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ)
    ((pos.1.2.val : ℕ) : ℤ) = residue % layout.side ∧
      ((pos.2.2.val : ℕ) : ℤ) = residue / layout.side :=
  layout.positions_digits_fromMatrices hpre.toPre hn

/-- The raw request from the three input segments satisfies the folded
representation condition, including the zero contribution of padding. -/
noncomputable def request_represents_fromMatrices [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.toTriInst.Pre μ fr)
    (hn : 0 < x.n) (normalL normalR : Fin layout.outerBits → Bool)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin layout.outerBits) (Fin layout.outerBits) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits layout.outerBits ×
      AlignedRawHalf layout.middleBits layout.outerBits → FoldLeaf layout.outerBits) :
    (layout.request μ hn normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side := by
  let pos := layout.positions μ hn
  have hmid (z : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
      (h : FoldMiddle layout.middleBits) :
      layout.middleDecode h = some z ↔ layout.middleEmbed z = h :=
    decodeWalshAddress_correct _ _ layout.middleFits z h
  have houter (t : Fin x.n × Fin layout.side) :
      layout.outerDecode (layout.outerEmbed t) = some t :=
    (decodeWalshAddress_correct _ _ layout.outerFits t _).2 rfl
  obtain ⟨hlo,hhi⟩ := layout.positions_digits_fromMatrices hpre hn
  refine ⟨layout.middleEmbed,?_,?_,?_⟩
  · intro z
    have hv : z.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp z.1.property).1
    have hlow : (pos.1.2.val : ZMod x.p) =
        ((x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ) % layout.side : ℤ) : ZMod x.p) := by
      rw [← hlo]
      simp [pos]
    dsimp only [request]
    unfold left fullFoldWalshLeftOperand
    rw [(hmid z _).2 rfl,houter pos.1]
    dsimp only
    rw [oraclePackedLeft_segment_fromMatrices x hpre _ _ hv,hlow]
    rfl
  · intro z
    have hv : z.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp z.1.property).1
    have hhigh : ((layout.side*pos.2.2.val : ℕ) : ZMod x.p) =
        ((layout.side * (x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ) / layout.side) : ℤ) : ZMod x.p) := by
      rw [← hhi]
      simp [pos]
    dsimp only [request]
    unfold right fullFoldWalshRightOperand
    rw [(hmid z _).2 rfl,houter pos.2]
    dsimp only
    rw [oraclePackedRight_segment_fromMatrices x hpre _ _ hv,hhigh]
    rfl
  · intro h hpad
    have hm : layout.middleDecode h = none := by
      cases he : layout.middleDecode h with
      | none => rfl
      | some z => exact (hpad ⟨z,(hmid z h).1 he⟩).elim
    simp [request,left,fullFoldWalshLeftOperand,hm]

noncomputable def request_represents [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hn : 0 < x.n) (normalL normalR : Fin layout.outerBits → Bool)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin layout.outerBits) (Fin layout.outerBits) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits layout.outerBits ×
      AlignedRawHalf layout.middleBits layout.outerBits → FoldLeaf layout.outerBits) :
    (layout.request μ hn normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side :=
  layout.request_represents_fromMatrices hpre.toPre hn normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf

/-- The resulting concrete request has the exact scaled block-major
count required by the upstream oracle. -/
theorem request_count [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hn : 0 < x.n) (threshold : ℕ) (normalL normalR : Fin layout.outerBits → Bool)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin layout.outerBits) (Fin layout.outerBits) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits layout.outerBits ×
      AlignedRawHalf layout.middleBits layout.outerBits → FoldLeaf layout.outerBits) :
    let req := layout.request μ hn normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
    req.low threshold + req.high threshold =
      (4 : ℤ)^(layout.middleBits+layout.outerBits) *
        (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  have hside : (0 : ℤ) < layout.side := by exact_mod_cast layout.sidePos
  have hfit : (x.p : ℤ) ≤ (layout.side : ℤ)*(layout.side : ℤ) := by exact_mod_cast layout.squareFits
  exact FullFoldWalshRequest.selected_eq_count _ x index threshold _ _ hside hfit
    (layout.request_represents hpre hn normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf)

/-- A packed outer locator is exactly the row-major arithmetic address
of the digit coordinate. This is the address used by a runtime producer. -/
theorem outerEmbed_rank (t : Fin x.n × Fin layout.side) :
    ((walshWordIndex layout.outerBits) (layout.outerEmbed t)).val =
      t.2.val + layout.side*t.1.val := by
  unfold outerEmbed embedWalshAddress
  change ((walshWordIndex layout.outerBits)
    ((walshWordIndex layout.outerBits).symm (Fin.castLE layout.outerFits (finProdFinEquiv t)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem request_locatorRanks [NeZero x.p] {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hn : 0 < x.n) :
    let pos := layout.positions μ hn
    let rows := oracleFoldRows x hn index
    let residue := x.AB.getD (oracleFoldPair x index) 0 % (x.p : ℤ)
    (((walshWordIndex layout.outerBits) (layout.outerEmbed pos.1)).val : ℤ) =
      residue % layout.side + layout.side*(rows.2.val : ℤ) ∧
    (((walshWordIndex layout.outerBits) (layout.outerEmbed pos.2)).val : ℤ) =
      residue / layout.side + layout.side*(rows.1.val : ℤ) := by
  obtain ⟨hlo,hhi⟩ := layout.positions_digits hpre hn
  dsimp only
  rw [layout.outerEmbed_rank,layout.outerEmbed_rank]
  push_cast
  rw [hlo,hhi]
  constructor <;> rfl

end OraclePackedLayout

end APSPResearch

end

/-! ### merged from `OracleRequestKernel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The input locals are the AB segment and pair index, two endpoint rows,
trial modulus, digit side, scratch base, power table, its bit count and a
destination for the right rank. The left rank is returned. -/
def oracleRequestKernelBody (pMod pQuot : ℕ) : Stmt :=
  .call pMod [M (v 0 +' v 1), v 4, v 6] 10 ;;
  .call pMod [v 10, v 5, v 6] 11 ;;
  .call pQuot [v 10 -' v 11, v 5, v 7, v 8] 12 ;;
  .store (v 9) (v 12 +' v 5 *' v 2) ;;
  .set 0 (v 11 +' v 5 *' v 3)

def oracleRequestKernelTime (raw : ℤ) (prime side bits : ℕ) : ℕ :=
  emodTime raw.natAbs prime + emodTime (raw % (prime : ℤ)).natAbs side +
    exactQuotientTime bits + 100

/-- Both ranks are computed from the raw signed AB entry. The modulus calls
use a common scratch region above the output and power table. -/
theorem oracleRequestKernel_meets
    {lim : Limits} {P : Program} {entry pMod pQuot d ab pair i j prime side fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (oracleRequestKernelBody pMod pQuot))
    (hmod : P[pMod]? = some emodBody) (hquot : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth)
    (hfirst : Emod.Pre lim prime V fr) (hsecond : Emod.Pre lim side prime fr)
    (hab : ab+pair < fr) (hraw : |μ (ab+pair)| ≤ (V : ℤ))
    (hpow : Seg μ powers (powList 2 bits)) (hpows : powers+bits ≤ fr)
    (hscale : (side : ℤ) * (2 : ℤ)^bits ≤ lim.word)
    (hfit : prime ≤ side*2^bits)
    (hdst : dst < fr)
    (hleft : (side : ℤ)*(j+1) ≤ lim.word) (hright : (side : ℤ)*(i+2^bits) ≤ lim.word) :
    let raw := μ (ab+pair)
    let r := raw % (prime : ℤ)
    Meets lim P entry d [ab,pair,i,j,prime,side,fr,powers,bits,dst] μ
      (oracleRequestKernelTime raw prime side bits)
      (fun ret ν =>
        ret = r % (side : ℤ) + (side : ℤ)*j ∧
        ν dst = r / (side : ℤ) + (side : ℤ)*i ∧
        ∀ k < fr, k ≠ dst → ν k = μ k) := by
  dsimp only
  apply Meets.of_body hentry
  let raw := μ (ab+pair)
  let r := raw % (prime : ℤ)
  let low := r % (side : ℤ)
  let high := (r / (side : ℤ)).toNat
  have hspace := hfirst.space
  have hfree := hfirst.free
  have hprime := hfirst.mod_pos
  have hside := hsecond.mod_pos
  have hwPrime := hfirst.word
  have hwSide := hsecond.word
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrp : r < (prime : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hlo0 : 0 ≤ low := Int.emod_nonneg _ (by omega)
  have hlos : low < (side : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hhigh0 : 0 ≤ r / (side : ℤ) := Int.ediv_nonneg hr0 (by omega)
  have hhighCast : (high : ℤ) = r / (side : ℤ) := Int.toNat_of_nonneg hhigh0
  have hhigh : high < 2^bits := by
    have hfit' : (prime : ℤ) ≤ (side : ℤ)*(2 : ℤ)^bits := by exact_mod_cast hfit
    have hlt : r / (side : ℤ) < (2 : ℤ)^bits :=
      (Int.ediv_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; omega)
    exact_mod_cast hhighCast ▸ hlt
  have hsub : r-low = (side : ℤ)*high := by
    rw [hhighCast]
    have h := Int.emod_add_mul_ediv r (side : ℤ)
    omega
  have hsubW : (side : ℤ)*high ≤ lim.word :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hhigh.le) (by positivity)).trans hscale
  have hsub0 : 0 ≤ (side : ℤ)*high := by positivity
  have hi0 : (0 : ℤ) ≤ (side : ℤ)*i := by positivity
  have hj0 : (0 : ℤ) ≤ (side : ℤ)*j := by positivity
  have hleftW : low + (side : ℤ)*j ≤ lim.word := by
    linarith only [hleft,hlos]
  have hrightW : (high : ℤ) + (side : ℤ)*i ≤ lim.word := by
    have hh : (high : ℤ) ≤ (side : ℤ)*(2 : ℤ)^bits := calc
      _ ≤ (2 : ℤ)^bits := by exact_mod_cast hhigh.le
      _ ≤ _ := by
        exact le_mul_of_one_le_left (by positivity) (by omega)
    linarith only [hright,hh]
  have hiW : (i : ℤ) ≤ lim.word := calc
    _ ≤ (side : ℤ)*i := le_mul_of_one_le_left (by positivity) (by omega)
    _ ≤ _ := by omega
  have hjW : (j : ℤ) ≤ lim.word := calc
    _ ≤ (side : ℤ)*j := le_mul_of_one_le_left (by positivity) (by omega)
    _ ≤ _ := by omega
  have hrAbs : |r| ≤ (prime : ℤ) := by rw [abs_of_nonneg hr0]; omega
  unfold oracleRequestKernelBody oracleRequestKernelTime
  have ha := emod_meets (x := raw) (μ := μ) (d := d+1) hmod hfirst hraw
  light_call ha using raw, Nat.cast_add, oracleRequestKernelTime with r₁ μ₁ ha'
  obtain ⟨hr, hkeep₁⟩ := ha'
  change r₁ = r at hr
  subst r₁
  have hb := emod_meets (x := r) (μ := μ₁) (d := d+1) hmod hsecond hrAbs
  light_call hb using raw, r, oracleRequestKernelTime with low₁ μ₂ hb'
  obtain ⟨hlow, hkeep₂⟩ := hb'
  change low₁ = low at hlow
  subst low₁
  have hpow₂ : Seg μ₂ powers (powList 2 bits) := by
    apply hpow.congr
    intro k hk
    rw [length_powList] at hk
    rw [hkeep₂ _ (by omega), hkeep₁ _ (by omega)]
  have hc := exactQuotient_meets (d := d+1) (quotient := high)
    hquot (by omega) hhigh hpow₂ (by omega) hspace hscale
  light_call hc using hsub, raw, r, oracleRequestKernelTime with high₁ μ₃ hc'
  obtain ⟨rfl,rfl⟩ := hc'
  dsimp only [raw, r]
  light_store dst ((high : ℤ)+(side : ℤ)*i)
  light_set (low+(side : ℤ)*j)
  refine ⟨rfl,?_,?_⟩
  · simp [hhighCast,r,raw]
  · intro k hk hne
    dsimp only
    rw [Function.update_of_ne hne, hkeep₂ k hk, hkeep₁ k hk]

/-- For the upstream oracle input ABI the two returned words are the locator
ranks of the concrete packed request. -/
theorem oraclePackedRequestKernel_meets
    {lim : Limits} {P : Program} {entry pMod pQuot d fr powers bits dst V index : ℕ}
    {μ : ℕ → ℤ} {x : OracleInst} [NeZero x.p]
    (layout : OraclePackedLayout x index) (hpre : x.Pre μ fr) (hn : 0 < x.n)
    (hentry : P[entry]? = some (oracleRequestKernelBody pMod pQuot))
    (hmod : P[pMod]? = some emodBody) (hquot : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth)
    (hfirst : Emod.Pre lim x.p V fr) (hsecond : Emod.Pre lim layout.side x.p fr)
    (hraw : |μ (x.ab+oracleFoldPair x index)| ≤ (V : ℤ))
    (hpow : Seg μ powers (powList 2 bits)) (hpows : powers+bits ≤ fr)
    (hscale : (layout.side : ℤ) * (2 : ℤ)^bits ≤ lim.word)
    (hfit : x.p ≤ layout.side*2^bits)
    (hdst : dst < fr)
    (hword : (layout.side : ℤ)*((x.n : ℤ)+(2 : ℤ)^bits) ≤ lim.word) :
    let rows := oracleFoldRows x hn index
    let positions := layout.positions μ hn
    let raw := μ (x.ab+oracleFoldPair x index)
    Meets lim P entry d [x.ab,oracleFoldPair x index,rows.1.val,rows.2.val,
        x.p,layout.side,fr,powers,bits,dst] μ
      (oracleRequestKernelTime raw x.p layout.side bits)
      (fun ret ν =>
        ret = (((walshWordIndex layout.outerBits) (layout.outerEmbed positions.1)).val : ℤ) ∧
        ν dst = (((walshWordIndex layout.outerBits) (layout.outerEmbed positions.2)).val : ℤ) ∧
        ∀ k < fr, k ≠ dst → ν k = μ k) := by
  let rows := oracleFoldRows x hn index
  have hab : x.ab+oracleFoldPair x index < fr := by
    have hpair := Nat.mod_lt index (Nat.mul_pos hn hn)
    have hbelow := hpre.belowAB
    unfold oracleFoldPair
    omega
  have hi : (rows.1.val : ℤ) ≤ x.n := by exact_mod_cast rows.1.isLt.le
  have hj : (rows.2.val : ℤ)+1 ≤ x.n := by exact_mod_cast rows.2.isLt
  have hpow1 : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hleft : (layout.side : ℤ)*((rows.2.val : ℤ)+1) ≤ lim.word :=
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)).trans hword
  have hright : (layout.side : ℤ)*((rows.1.val : ℤ)+(2 : ℤ)^bits) ≤ lim.word :=
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)).trans hword
  have hread : μ (x.ab+oracleFoldPair x index) = x.AB.getD (oracleFoldPair x index) 0 := by
    have hp := oraclePackedTarget_segment x hpre hn index
    dsimp only [oraclePackedTarget] at hp
    have hflat := oracleFoldRows_flatten x hn index
    dsimp only at hflat
    rw [Nat.add_assoc,hflat] at hp
    omega
  obtain ⟨hL,hR⟩ := layout.request_locatorRanks hpre hn
  dsimp only
  rw [hL,hR,← hread]
  exact oracleRequestKernel_meets hentry hmod hquot hdepth hfirst hsecond hab hraw hpow
    hpows hscale hfit hdst hleft hright

end APSPResearch

end

/-! ### merged from `OracleRequestTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The written prefix of the locator table. The two columns are contiguous
and disjoint. The prefix property permits a single pass over endpoint pairs. -/
def OracleRequestTablePrefix (μ mem : ℕ → ℤ) (ab left right prime side n fr len : ℕ) : Prop :=
  (∀ k < len, mem (left+k) =
    μ (ab+k) % (prime : ℤ) % (side : ℤ) + (side : ℤ)*(k%n : ℕ)) ∧
  (∀ k < len, mem (right+k) =
    μ (ab+k) % (prime : ℤ) / (side : ℤ) + (side : ℤ)*(k/n : ℕ)) ∧
  (∀ k < fr, Outside left len k → Outside right len k → mem k = μ k)

def oracleRequestTableStep (pKernel : ℕ) : Stmt :=
  .set 11 (v 9 *' v 3 +' v 10) ;;
  .call pKernel [v 0,v 11,v 9,v 10,v 4,v 5,v 6,v 7,v 8,v 2 +' v 11] 12 ;;
  .store (v 1 +' v 11) (v 12)

def oracleRequestTableBody (pKernel : ℕ) : Stmt :=
  .for 9 (v 3) (.for 10 (v 3) (oracleRequestTableStep pKernel)) ;;
  .set 0 (k 0)

def oracleRequestTableStepTime (V prime bits : ℕ) : ℕ :=
  43*(Nat.log 2 (V+1)+Nat.log 2 (prime+1)+2)+exactQuotientTime bits+300

def oracleRequestTableTime (n V prime bits : ℕ) : ℕ :=
  n*(n*(oracleRequestTableStepTime V prime bits+8)+14)+30

private theorem oracleRequestTime_le {raw : ℤ} {prime side bits V : ℕ}
    (hraw : |raw| ≤ (V : ℤ)) (hp : 0 < prime) :
    oracleRequestKernelTime raw prime side bits + 100 ≤ oracleRequestTableStepTime V prime bits := by
  have hrawN : raw.natAbs ≤ V := by exact_mod_cast (Int.natCast_natAbs raw).trans_le hraw
  have hres : (raw % (prime : ℤ)).natAbs ≤ prime := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_lt_of_pos _ (by omega)).le
  have h₁ := emodRounds_le (M := prime) hrawN
  have h₂ := emodRounds_le (M := side) hres
  unfold oracleRequestKernelTime oracleRequestTableStepTime emodTime
  omega

private theorem oracleRequestTablePrefix_step
    {μ mem mem' : ℕ → ℤ} {ab left right prime side n fr i j : ℕ}
    (hn : 0 < n) (hj : j < n)
    (hframe : OracleRequestTablePrefix μ mem ab left right prime side n fr (i*n+j))
    (hl : left+n*n ≤ fr) (hr : right+n*n ≤ fr)
    (hsep : Apart left (n*n) right (n*n)) (hk : i*n+j < n*n)
    (hL : ℤ) (hLe : hL = μ (ab+(i*n+j)) % (prime : ℤ) % (side : ℤ)+(side : ℤ)*j)
    (hRe : mem' (right+(i*n+j)) =
      μ (ab+(i*n+j)) % (prime : ℤ) / (side : ℤ)+(side : ℤ)*i)
    (hkeep : ∀ k < fr, k ≠ right+(i*n+j) → mem' k = mem k) :
    OracleRequestTablePrefix μ (Function.update mem' (left+(i*n+j)) hL)
      ab left right prime side n fr (i*n+j+1) := by
  have eMod : (i*n+j)%n = j := by
    rw [Nat.mul_comm i n,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have eDiv : (i*n+j)/n = i := by
    rw [Nat.mul_comm i n,Nat.mul_add_div hn,Nat.div_eq_of_lt hj,add_zero]
  obtain ⟨hleft,hright,hframe⟩ := hframe
  unfold Apart at hsep
  refine ⟨?_,?_,?_⟩
  · intro k hlt
    by_cases he : k=i*n+j
    · subst k
      rw [Function.update_self,eMod,hLe]
    · rw [Function.update_of_ne (by omega),hkeep _ (by omega) (by omega),hleft _ (by omega)]
  · intro k hlt
    rw [Function.update_of_ne (by omega)]
    by_cases he : k=i*n+j
    · subst k
      rw [eDiv,hRe]
    · rw [hkeep _ (by omega) (by omega),hright _ (by omega)]
  · intro k hlt hoL hoR
    unfold Outside at *
    rw [Function.update_of_ne (by omega),hkeep _ hlt (by omega),hframe _ hlt (by omega) (by omega)]

set_option maxRecDepth 2048 in
theorem oracleRequestTable_meets
    {lim : Limits} {P : Program} {entry pKernel pMod pQuot d ab left right n prime side fr powers bits V : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (oracleRequestTableBody pKernel))
    (hkernel : P[pKernel]? = some (oracleRequestKernelBody pMod pQuot))
    (hmod : P[pMod]? = some emodBody) (hquot : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth) (hn : 0 < n)
    (hfirst : Emod.Pre lim prime V fr) (hsecond : Emod.Pre lim side prime fr)
    (hab : ab+n*n ≤ fr) (hraw : ∀ k < n*n, |μ (ab+k)| ≤ (V : ℤ))
    (hpow : Seg μ powers (powList 2 bits)) (hpows : powers+bits ≤ fr)
    (hl : left+n*n ≤ fr) (hr : right+n*n ≤ fr)
    (habL : Apart left (n*n) ab (n*n)) (habR : Apart right (n*n) ab (n*n))
    (hpowL : Apart left (n*n) powers bits) (hpowR : Apart right (n*n) powers bits)
    (hsep : Apart left (n*n) right (n*n))
    (hscale : (side : ℤ)*(2 : ℤ)^bits ≤ lim.word) (hfit : prime ≤ side*2^bits)
    (hword : (side : ℤ)*((n : ℤ)+(2 : ℤ)^bits) ≤ lim.word) :
    Meets lim P entry d [ab,left,right,n,prime,side,fr,powers,bits] μ
      (oracleRequestTableTime n V prime bits)
      (fun _ mem => OracleRequestTablePrefix μ mem ab left right prime side n fr (n*n)) := by
  apply Meets.of_body hentry
  let pref (len : ℕ) (mem : ℕ → ℤ) :=
    OracleRequestTablePrefix μ mem ab left right prime side n fr len
  let step := oracleRequestTableStepTime V prime bits
  have hspace := hfirst.space
  have hfree := hfirst.free
  have hwp := hfirst.word
  have hws := hsecond.word
  have hp := hfirst.mod_pos
  have hs := hsecond.mod_pos
  have hnSq : n ≤ n*n := by simpa using Nat.mul_le_mul_left n ((by omega : 1 ≤ n))
  have hnWord : (n : ℤ) ≤ lim.word := by omega
  have hpowOne : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  unfold oracleRequestTableBody oracleRequestTableTime
  refine Ends.next (n*(n*(step+8)+14)+10) (Ends.forScratch [10,11,12] (fun i => pref (i*n)) n
    (n*(step+8)+6) ?_ ?_ ?_ (by intros; light_side) (by simp [oracleRequestTableStep])
    (by simp) hnWord ?_) ?_
  · exact ⟨by simp,by simp,fun _ _ _ _ => rfl⟩
  · intro i loc mem hi hiInv
    refine Ends.forScratch [11,12] (fun j => pref (i*n+j)) n step ?_ ?_ ?_
      (by intros; light_side) (by simp [oracleRequestTableStep]) (by simp) hnWord ?_
    · simpa using hiInv
    · intro j colLoc mem₁ hj hjInv
      have hkn : (i+1)*n ≤ n*n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hkn
      have hk : i*n+j < n*n := by omega
      have hab₁ : mem₁ (ab+(i*n+j)) = μ (ab+(i*n+j)) := by
        exact hjInv.2.2 _ (by omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
      have hpow₁ : Seg mem₁ powers (powList 2 bits) := by
        apply hpow.congr
        intro k hk'
        rw [length_powList] at hk'
        exact hjInv.2.2 _ (by omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
      have hleftW : (side : ℤ)*((j : ℤ)+1) ≤ lim.word :=
        (mul_le_mul_of_nonneg_left (by omega) (by positivity)).trans hword
      have hrightW : (side : ℤ)*((i : ℤ)+(2 : ℤ)^bits) ≤ lim.word :=
        (mul_le_mul_of_nonneg_left (by omega) (by positivity)).trans hword
      have hraw₁ : |mem₁ (ab+(i*n+j))| ≤ (V : ℤ) := by rw [hab₁]; exact hraw _ hk
      have hkernel₁ := oracleRequestKernel_meets (μ := mem₁) (d := d+1)
        (i := i) (j := j) (dst := right+(i*n+j)) hkernel hmod hquot hdepth hfirst hsecond
        (by omega) hraw₁ hpow₁ hpows hscale hfit (by omega) hleftW hrightW
      have htime := oracleRequestTime_le (side := side) (bits := bits) hraw₁ (by omega : 0 < prime)
      have hpairW : ((i : ℤ)*n+(j : ℤ)) ≤ lim.word := by
        have hpairSpace : i*n+j ≤ lim.space := by omega
        have he : ((i : ℤ)*n+(j : ℤ)) = ((i*n+j : ℕ) : ℤ) := by push_cast; rfl
        rw [he]
        omega
      unfold oracleRequestTableStep
      light_set ((i*n+j : ℕ) : ℤ)
      light_call hkernel₁ using Nat.cast_add, htime, step with ret mem₂ hout
      obtain ⟨hL,hR,hkeep⟩ := hout
      rw [hab₁] at hL hR
      have hres := oracleRequestTablePrefix_step hn hj hjInv hl hr hsep hk ret hL hR hkeep
      have hret0 : 0 ≤ ret := by
        rw [hL]
        exact add_nonneg (Int.emod_nonneg _ (by omega)) (by positivity)
      have hretW : ret ≤ lim.word := by
        rw [hL]
        have := Int.emod_lt_of_pos (μ (ab+(i*n+j)) % (prime : ℤ)) (by omega : (0 : ℤ) < side)
        linarith only [this,hleftW]
      light_store (left+(i*n+j)) ret using Nat.cast_add, step
      exact hres
    · intro loc' mem' h
      simpa [Nat.add_mul] using h
    · simp only [Expr.cost]; rw [show 1+step+7 = step+8 by omega]
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [step])
  · simp only [Expr.cost]
    rw [show 1+(n*(step+8)+6)+7 = n*(step+8)+14 by omega]
    omega
  · light_time [step]

/-- Each middle block uses the same two table cells for a given endpoint
pair. These cells contain the exact ranks of the concrete request. -/
theorem oracleRequestTable_readout
    {μ mem : ℕ → ℤ} {x : Light.Filter2.OracleInst} [NeZero x.p]
    {index left right fr : ℕ} (layout : OraclePackedLayout x index)
    (hpre : x.Pre μ fr) (hn : 0 < x.n)
    (htab : OracleRequestTablePrefix μ mem x.ab left right x.p layout.side x.n fr (x.n*x.n)) :
    let pair := oracleFoldPair x index
    let pos := layout.positions μ hn
    mem (left+pair) = (((walshWordIndex layout.outerBits) (layout.outerEmbed pos.1)).val : ℤ) ∧
    mem (right+pair) = (((walshWordIndex layout.outerBits) (layout.outerEmbed pos.2)).val : ℤ) := by
  have hpair : oracleFoldPair x index < x.n*x.n := Nat.mod_lt _ (Nat.mul_pos hn hn)
  have hread : μ (x.ab+oracleFoldPair x index) = x.AB.getD (oracleFoldPair x index) 0 := by
    have hp := oraclePackedTarget_segment x hpre hn index
    dsimp only [oraclePackedTarget] at hp
    have hflat := oracleFoldRows_flatten x hn index
    dsimp only at hflat
    rw [Nat.add_assoc,hflat] at hp
    omega
  obtain ⟨hL,hR⟩ := layout.request_locatorRanks hpre hn
  dsimp only
  rw [hL,hR,← hread]
  exact ⟨htab.1 _ hpair,htab.2.1 _ hpair⟩

end APSPResearch

end

/-! ### merged from `OraclePackedInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Reserve two pair-indexed locator columns followed by the quotient powers
table. This setup takes the native scratch evaluator ABI plus digit side and
quotient bit count. Scratch for both remainder calls starts after the table. -/
def oraclePackedInputBody (pPow pTable : ℕ) : Stmt :=
  .set 10 (v 0 *' v 0) ;;
  .set 11 (v 7 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;;
  .set 13 (v 12 +' v 9) ;;
  .call pPow [v 12,v 9,k 2] 14 ;;
  .call pTable [v 2,v 7,v 11,v 0,v 6,v 8,v 13,v 12,v 9] 0

def oraclePackedInputTime (n U p bits : ℕ) : ℕ :=
  powTableTime bits + oracleRequestTableTime n U p bits + 100

/-- Prepare the rank table starting from the raw oracle frame, including
building the powers table in the same execution. -/
theorem oraclePackedInput_meets
    {lim : Limits} {P : Program} {d entry pPow pTable pKernel pMod pQuot fr side bits : ℕ}
    {x : OracleInst} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (oraclePackedInputBody pPow pTable))
    (hpowEntry : P[pPow]? = some powTableBody)
    (htable : P[pTable]? = some (oracleRequestTableBody pKernel))
    (hkernel : P[pKernel]? = some (oracleRequestKernelBody pMod pQuot))
    (hmod : P[pMod]? = some emodBody)
    (hquot : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (hpre : foldedScratchOracleTask.Pre x μ fr)
    (hfirst : Emod.Pre lim x.p x.U (fr+x.n*x.n+x.n*x.n+bits))
    (hsecond : Emod.Pre lim side x.p (fr+x.n*x.n+x.n*x.n+bits))
    (hfit : x.p ≤ side*2^bits)
    (hword : (side : ℤ)*((x.n : ℤ)+(2 : ℤ)^bits) ≤ lim.word) :
    let right := fr+x.n*x.n
    let powers := right+x.n*x.n
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ),side,bits]) μ
      (oraclePackedInputTime x.n x.U x.p bits) (fun _ mem =>
        OracleRequestTablePrefix μ mem x.ab fr right x.p side x.n fr (x.n*x.n) ∧
        Seg mem powers (powList 2 bits) ∧ Kept μ mem fr) := by
  dsimp only
  apply Meets.of_body hentry
  obtain ⟨htri,hspos,hsn,hpp⟩ := hpre
  let NN := x.n*x.n
  let right := fr+NN
  let powers := right+NN
  let scratch := powers+bits
  have hfirst' : Emod.Pre lim x.p x.U scratch := hfirst
  have hsecond' : Emod.Pre lim side x.p scratch := hsecond
  have hfree := hfirst'.free
  have hspace := hfirst.space
  have hwSide := hsecond.word
  have hside := hsecond.mod_pos
  have hn : 0 < x.n := by have := htri.n_pos; omega
  have hab : x.ab+NN ≤ fr := htri.belowAB
  have hscale : (side : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
    (mul_le_mul_of_nonneg_left (by omega : (2 : ℤ)^bits ≤ (x.n : ℤ)+(2 : ℤ)^bits)
      (by positivity)).trans hword
  have hpowW (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word := calc
    _ ≤ (2 : ℤ)^bits := by exact_mod_cast Nat.pow_le_pow_right (by decide) hj
    _ ≤ (side : ℤ)*(2 : ℤ)^bits := le_mul_of_one_le_left (by positivity) (by omega)
    _ ≤ lim.word := hscale
  have hraw (k : ℕ) (hk : k < NN) : |μ (x.ab+k)| ≤ (x.U : ℤ) := by
    have hkl : k < x.AB.length := by rw [htri.lenAB]; exact hk
    rw [htri.segAB.get hkl]
    exact htri.leAB _ (List.getElem_mem _)
  unfold oraclePackedInputBody oraclePackedInputTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr,side,bits], μ⟩ _ _
  light_set (NN : ℤ) using NN
  light_set (right : ℤ) using right,Nat.cast_add
  light_set (powers : ℤ) using powers,Nat.cast_add
  light_set (scratch : ℤ) using scratch,Nat.cast_add
  have ht := powTable_meets (d := d+1) (dst := powers) (μ := μ)
    hpowEntry hspace (by omega) hpowW
  light_call ht with ret mem hout
  obtain ⟨hpow,hframe⟩ := hout
  have hraw' (k : ℕ) (hk : k < NN) : |mem (x.ab+k)| ≤ (x.U : ℤ) := by
    rw [hframe _ (by unfold Outside; omega)]
    exact hraw k hk
  have hT := oracleRequestTable_meets (d := d+1) htable hkernel hmod hquot hdepth hn
    hfirst' hsecond' (ab := x.ab) (left := fr) (right := right) (powers := powers)
    (by unfold scratch powers right; dsimp [NN] at hab; omega) hraw' hpow (by omega)
    (by unfold scratch powers right NN; omega) (by unfold scratch powers right NN; omega)
    (by unfold Apart; omega) (by unfold Apart right; omega)
    (by unfold Apart powers right; omega) (by unfold Apart powers; omega)
    (by unfold Apart right; omega) hscale hfit hword
  apply Ends.callTo hT
  · intro result mem' post
    obtain ⟨hL,hR,hkeep⟩ := post
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro k hk
      dsimp only
      rw [hL k hk, hframe _ (by unfold Outside; omega)]
    · intro k hk
      dsimp only
      rw [hR k hk, hframe _ (by unfold Outside; omega)]
    · intro k hk hL hR
      exact (hkeep k (by unfold scratch powers right; omega) hL hR).trans (hframe k (by unfold Outside powers right; omega))
    · apply hpow.congr
      intro k hk
      rw [length_powList] at hk
      exact hkeep _ (by unfold scratch; omega)
        (by unfold Outside powers right; omega) (by unfold Outside powers; omega)
    · intro k hk
      exact (hkeep k (by unfold scratch powers right; omega)
        (by unfold Outside; omega) (by unfold Outside right; omega)).trans
        (hframe k (by unfold Outside powers right; omega))

/-- Compose raw rank preparation, a paired-numerator evaluator, and the
upstream exact normalizer. The first eight locals use the scratch oracle
ABI. The appended locals are side, bits, low and high numerator bases,
payload length, scale, and normalization powers base. -/
def oraclePackedEvaluatorBody (pInput pEval pNormalize : ℕ) : Stmt :=
  .call pInput [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 15 ;;
  .call pEval [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 15 ;;
  .call pNormalize [v 7,v 10,v 11,v 12,v 13,v 14,v 5] 0

def oraclePackedEvaluatorTime (n U p bits len s evalTime : ℕ) : ℕ :=
  oraclePackedInputTime n U p bits + evalTime + prepareFoldedNormalizeTime len s + 100

/-- The only computational premise after preparation is that the evaluator
writes the two scaled numerator columns while preserving the original input
frame. The verified normalizer then emits the native oracle count payload. -/
theorem oraclePackedEvaluator_meets
    {lim : Limits} {P : Program} {d entry pInput pEval pNormalize pBits pPow pNorm pQuot : ℕ}
    {fr side bits lo hi depth normPowers evalTime : ℕ}
    {x : OracleInst} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (oraclePackedEvaluatorBody pInput pEval pNormalize))
    (hprepare : P[pNormalize]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (hblock : 0 < x.s)
    (hinput : Meets lim P pInput (d+1) (foldedScratchOracleTask.args x ++ [(fr : ℤ),side,bits]) μ
      (oraclePackedInputTime x.n x.U x.p bits) (fun _ mem =>
        OracleRequestTablePrefix μ mem x.ab fr (fr+x.n*x.n) x.p side x.n fr (x.n*x.n) ∧
        Seg mem (fr+x.n*x.n+x.n*x.n) (powList 2 bits) ∧ Kept μ mem fr))
    (heval : ∀ mem, OracleRequestTablePrefix μ mem x.ab fr (fr+x.n*x.n) x.p side x.n fr (x.n*x.n) →
      Seg mem (fr+x.n*x.n+x.n*x.n) (powList 2 bits) → Kept μ mem fr →
      Meets lim P pEval (d+1)
        (foldedScratchOracleTask.args x ++ [(fr : ℤ),side,bits,lo,hi]) mem evalTime (fun _ out =>
          (∀ i < x.len, out (lo+i)+out (hi+i) =
            (4 : ℤ)^depth*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ)) ∧ Kept μ out fr))
    (hdst : fr+x.len ≤ lim.space) (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : normPowers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len normPowers (Nat.size x.s))
    (hpLo : Apart normPowers (Nat.size x.s) lo x.len)
    (hpHi : Apart normPowers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ normPowers)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmax : (4 : ℤ)^depth*(2 : ℤ)^Nat.size x.s ≤ lim.word) :
    Meets lim P entry d
      (foldedScratchOracleTask.args x ++ [(fr : ℤ),side,bits,lo,hi,x.len,(4 : ℤ)^depth,normPowers]) μ
      (oraclePackedEvaluatorTime x.n x.U x.p bits x.len x.s evalTime)
      (foldedScratchOracleTask.Post x μ fr) := by
  apply Meets.of_body hentry
  unfold oraclePackedEvaluatorBody oraclePackedEvaluatorTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr,side,bits,lo,hi,x.len,
    (4 : ℤ)^depth,normPowers], μ⟩ _ _
  light_call hinput using foldedScratchOracleTask with ret mem hpost
  obtain ⟨hTable,hPower,hFrame⟩ := hpost
  have hEv := heval mem hTable hPower hFrame
  light_call hEv using foldedScratchOracleTask with val out hout
  obtain ⟨hscaled,hkept⟩ := hout
  have hNorm := prepareFoldedNormalize_meets hprepare hbitsEntry hpowEntry hnormEntry hquotEntry
    hdepth hscaled hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock hmax hkept
  exact Ends.callTo hNorm (fun _ _ post => post)

end APSPResearch

end

/-! ### merged from `OracleOperandResidues` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Reduce one native matrix segment modulo the trial modulus. Local four
is a sign, allowing a shared implementation for BC and the negated AC. -/
def oracleOperandResiduesBody (pMod : ℕ) : Stmt :=
  .for 6 (v 2)
    (.call pMod [v 4 *' M (v 0 +' v 6),v 3,v 5] 7 ;;
      .store (v 1 +' v 6) (v 7)) ;;
  .set 0 (k 0)

def oracleOperandResiduesTime (len U : ℕ) : ℕ :=
  len*(43*(Nat.log 2 (U+1)+1)+100)+20

theorem oracleOperandResidues_meets
    {lim : Limits} {P : Program} {entry pMod d src dst len p fr U : ℕ}
    {μ : ℕ → ℤ} {sign : ℤ}
    (hentry : P[entry]? = some (oracleOperandResiduesBody pMod))
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d < lim.depth)
    (hmodPre : Emod.Pre lim p U fr)
    (hsrc : src+len ≤ fr) (hdst : dst+len ≤ fr) (hsep : Apart src len dst len)
    (hsign : |sign| = 1)
    (hraw : ∀ k < len, |μ (src+k)| ≤ (U : ℤ)) :
    Meets lim P entry d [src,dst,len,p,sign,fr] μ (oracleOperandResiduesTime len U)
      (fun _ mem => (∀ k < len, mem (dst+k) = (sign*μ (src+k)) % (p : ℤ)) ∧
        KeptBut μ mem fr dst len) := by
  apply Meets.of_body hentry
  let residue (k : ℕ) := (sign*μ (src+k)) % (p : ℤ)
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < j, mem (dst+k) = residue k) ∧ KeptBut μ mem fr dst j
  let step := 43*(Nat.log 2 (U+1)+1) + 80
  have hfree := hmodPre.free
  have hspace := hmodPre.space
  have hword := hmodPre.word
  have hp := hmodPre.mod_pos
  have hlen : (len : ℤ) ≤ lim.word := by omega
  have hsign' : -1 ≤ sign ∧ sign ≤ 1 := by
    exact abs_le.mp hsign.le
  unfold oracleOperandResiduesBody oracleOperandResiduesTime
  refine Ends.next (len*(step+8)+10) (Ends.forScratch [7] Inv len step
    ⟨by simp, fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hlen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hKept⟩ := hInv
    have hread : mem (src+j) = μ (src+j) :=
      hKept _ ⟨by omega, by unfold Outside Apart at *; omega⟩
    have habs : |mem (src+j)| ≤ (U : ℤ) := by rw [hread]; exact hraw _ hj
    have hv : |sign*mem (src+j)| ≤ (U : ℤ) := by rwa [abs_mul, hsign, one_mul]
    have habs' := abs_le.mp habs
    have hv' := abs_le.mp hv
    have ht := emod_meets (d := d+1) (μ := mem) hmod hmodPre hv
    have hmodTime : emodTime (sign*mem (src+j)).natAbs p ≤ 43*(Nat.log 2 (U+1)+1)+34 := by
      have hb : (sign*mem (src+j)).natAbs ≤ U := by
        exact_mod_cast (Int.natCast_natAbs _).trans_le hv
      have hh := emodRounds_le (M := p) hb
      simp only [emodTime]
      omega
    light_call ht using Nat.cast_add, hmodTime, step with ret mem' hr
    obtain ⟨hret,hframe⟩ := hr
    have hre : ret = residue j := by rw [hret,hread]
    have hret0 : 0 ≤ ret := hret ▸ Int.emod_nonneg _ (by omega)
    have hretW : ret ≤ lim.word := by
      have hlt := Int.emod_lt_of_pos (sign * mem (src+j)) (by omega : (0 : ℤ) < p)
      omega
    light_store (dst+j) ret using Nat.cast_add, hmodTime, step
    refine ⟨?_,?_⟩
    · intro k hk
      dsimp only
      by_cases h : k=j
      · subst k
        rw [Function.update_self,hre]
      · rw [Function.update_of_ne (by omega),hframe _ (by omega),hWritten _ (by omega)]
    · intro k hk
      dsimp only
      obtain ⟨hk,ho⟩ := hk
      unfold Outside at ho
      rw [Function.update_of_ne (by omega), hframe _ hk]
      exact hKept _ ⟨hk,by unfold Outside; omega⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [step])
  · simp only [Expr.cost]
    rw [show 1+step+7 = step+8 by omega]
    omega
  · light_time [step]

/-- Retain one signed residue per physical native matrix entry. The original
scratch pointer is the BC output base. The AC output and the shared remainder
scratch immediately follow it. -/
def oracleNativeOperandResiduesBody (pResidues : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;;
  .set 9 (v 7 +' v 8) ;;
  .set 10 (v 9 +' v 8) ;;
  .call pResidues [v 3,v 7,v 8,v 6,k 1,v 10] 11 ;;
  .call pResidues [v 4,v 9,v 8,v 6,k 0 -' k 1,v 10] 0

def oracleNativeOperandResiduesTime (n U : ℕ) : ℕ :=
  2*oracleOperandResiduesTime (n*n) U+60

theorem oracleNativeOperandResidues_meets
    {lim : Limits} {P : Program} {entry pResidues pMod d fr : ℕ} {x : OracleInst}
    {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (oracleNativeOperandResiduesBody pResidues))
    (hres : P[pResidues]? = some (oracleOperandResiduesBody pMod))
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d+1 < lim.depth)
    (hpre : foldedScratchOracleTask.Pre x μ fr)
    (hmodPre : Emod.Pre lim x.p x.U (fr+x.n*x.n+x.n*x.n)) :
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleNativeOperandResiduesTime x.n x.U) (fun _ mem =>
        (∀ k < x.n*x.n, mem (fr+k) = μ (x.bc+k) % (x.p : ℤ)) ∧
        (∀ k < x.n*x.n, mem (fr+x.n*x.n+k) = (-μ (x.ac+k)) % (x.p : ℤ)) ∧
        Kept μ mem fr) := by
  apply Meets.of_body hentry
  obtain ⟨htri,_,_,_⟩ := hpre
  let NN := x.n*x.n
  let right := fr+NN
  let scratch := right+NN
  have hmo : Emod.Pre lim x.p x.U scratch := hmodPre
  have hspace := hmo.space
  have hfree := hmo.free
  have hword := hmo.word
  have hbc : x.bc+NN ≤ fr := htri.belowBC
  have hac : x.ac+NN ≤ fr := htri.belowAC
  have hbcRaw (k : ℕ) (hk : k < NN) : |μ (x.bc+k)| ≤ (x.U : ℤ) := by
    have hkl : k < x.BC.length := by rw [htri.lenBC]; exact hk
    rw [htri.segBC.get hkl]
    exact htri.leBC _ (List.getElem_mem _)
  have hacRaw (k : ℕ) (hk : k < NN) : |μ (x.ac+k)| ≤ (x.U : ℤ) := by
    have hkl : k < x.AC.length := by rw [htri.lenAC]; exact hk
    rw [htri.segAC.get hkl]
    exact htri.leAC _ (List.getElem_mem _)
  unfold oracleNativeOperandResiduesBody oracleNativeOperandResiduesTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr],μ⟩ _ _
  light_set (NN : ℤ) using NN
  light_set (right : ℤ) using right,Nat.cast_add
  light_set (scratch : ℤ) using scratch,Nat.cast_add
  have hL := oracleOperandResidues_meets (d := d+1) (sign := 1) (dst := fr)
    hres hmod hdepth hmo (by unfold scratch right; omega) (by unfold scratch right; omega)
    (by unfold Apart; omega) (by norm_num) hbcRaw
  light_call hL using NN with ret mem hLpost
  obtain ⟨hLarr,hLkeep⟩ := hLpost
  have hread (k : ℕ) (hk : k < NN) : mem (x.ac+k) = μ (x.ac+k) :=
    hLkeep _ ⟨by unfold scratch right; omega,by unfold Outside; omega⟩
  have hraw' (k : ℕ) (hk : k < NN) : |mem (x.ac+k)| ≤ (x.U : ℤ) := by
    rw [hread k hk]
    exact hacRaw k hk
  have hR := oracleOperandResidues_meets (d := d+1) (sign := -1) (dst := right)
    hres hmod hdepth hmo (by unfold scratch right; omega) (by unfold scratch; omega)
    (by unfold Apart right; omega) (by norm_num) hraw'
  refine Ends.callTo hR ?_ (by light_side) (by omega) (by light_time [NN])
  · intro result mem' hRpost
    obtain ⟨hRarr,hRkeep⟩ := hRpost
    refine ⟨?_,?_,?_⟩
    · intro k hk
      dsimp only
      rw [hRkeep _ ⟨by unfold scratch right; omega,by unfold Outside right; omega⟩]
      simpa only [one_mul] using hLarr k hk
    · intro k hk
      simpa only [neg_one_mul,hread k hk] using hRarr k hk
    · intro k hk
      exact (hRkeep _ ⟨by unfold scratch right; omega,by unfold Outside right; omega⟩).trans
        (hLkeep _ ⟨by unfold scratch right; omega,by unfold Outside; omega⟩)

/-- A cached native residue is enough to evaluate any requested left operand
cell in the padded coordinates. Lane padding still produces zero. -/
theorem oraclePackedLeft_readResidues
    {x : OracleInst} {index base : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) {μ mem : ℕ → ℤ}
    (hmem : ∀ k < x.n*x.n, mem (base+k) = μ (x.bc+k) % (x.p : ℤ))
    (h : FoldMiddle layout.middleBits) (l : Fin layout.outerBits → Bool) :
    layout.left μ h l =
      match layout.middleDecode h, layout.outerDecode l with
      | some t, some j =>
        if t.2 = (mem (base+j.1.val*x.n+t.1.val) : ZMod x.p) + (j.2.val : ZMod x.p)
        then 1 else 0
      | _, _ => 0 := by
  unfold OraclePackedLayout.left fullFoldWalshLeftOperand
  cases hm : layout.middleDecode h with
  | none => rfl
  | some t =>
    cases hl : layout.outerDecode l with
    | none => rfl
    | some j =>
      have hv : t.1.val < x.n :=
        Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
      have hk : j.1.val*x.n+t.1.val < x.n*x.n := calc
        _ < j.1.val*x.n+x.n := Nat.add_lt_add_left hv _
        _ = (j.1.val+1)*x.n := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ j.1.isLt
      dsimp only
      rw [Nat.add_assoc, hmem _ hk, ZMod.intCast_mod]
      simp only [oraclePackedLeft, Nat.add_assoc]

/-- The analogous right operand read uses the cached residue of negated AC. -/
theorem oraclePackedRight_readResidues
    {x : OracleInst} {index base : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) {μ mem : ℕ → ℤ}
    (hmem : ∀ k < x.n*x.n, mem (base+k) = (-μ (x.ac+k)) % (x.p : ℤ))
    (h : FoldMiddle layout.middleBits) (l : Fin layout.outerBits → Bool) :
    layout.right μ h l =
      match layout.middleDecode h, layout.outerDecode l with
      | some t, some i =>
        if t.2 = (mem (base+i.1.val*x.n+t.1.val) : ZMod x.p) -
          ((layout.side*i.2.val : ℕ) : ZMod x.p)
        then 1 else 0
      | _, _ => 0 := by
  unfold OraclePackedLayout.right fullFoldWalshRightOperand
  cases hm : layout.middleDecode h with
  | none => rfl
  | some t =>
    cases hl : layout.outerDecode l with
    | none => rfl
    | some i =>
      have hv : t.1.val < x.n :=
        Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
      have hk : i.1.val*x.n+t.1.val < x.n*x.n := calc
        _ < i.1.val*x.n+x.n := Nat.add_lt_add_left hv _
        _ = (i.1.val+1)*x.n := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ i.1.isLt
      dsimp only
      rw [Nat.add_assoc, hmem _ hk, ZMod.intCast_mod]
      simp only [oraclePackedRight, Nat.add_assoc, Int.cast_neg]

end APSPResearch

end

/-! ### merged from `OracleDirectTriangle` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- An exact triangle test used for moduli outside the fast path. Its
addresses are already decoded, so no quotient is needed here. -/
def oracleDirectTriangleBody (pMod : ℕ) : Stmt :=
  .set 5 (M (v 0)) ;;
  .set 6 (M (v 1)) ;;
  .set 7 (M (v 2)) ;;
  .call pMod [(v 5 +' v 6) +' v 7,v 3,v 4] 8 ;;
  .ite (v 8 =' k 0) (.set 0 (k 1)) (.set 0 (k 0))

def oracleDirectTriangleTime (U : ℕ) : ℕ := 43*(Nat.log 2 (3*U+1)+1)+90

theorem oracleDirectTriangle_meets {lim : Limits} {P : Program}
    {entry pMod d fr : ℕ} {μ : ℕ → ℤ} (x : OracleInst) {q c : ℕ}
    (he : P[entry]? = some (oracleDirectTriangleBody pMod))
    (hm : P[pMod]? = some emodBody) (hd : d < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hPre : Emod.Pre lim x.p (3*x.U) fr)
    (hq : q < x.n*x.n) (hc : c < x.n) :
    let b := q%x.n*x.n+c
    let a := q/x.n*x.n+c
    Meets lim P entry d [((x.ab+q : ℕ) : ℤ),((x.bc+b : ℕ) : ℤ),((x.ac+a : ℕ) : ℤ),x.p,fr]
      μ (oracleDirectTriangleTime x.U) (fun ret out =>
        ret = (if (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q c then 1 else 0) ∧ Kept μ out fr) := by
  intro b a
  have hn : 0 < x.n := hx.n_pos
  have hIndex (j : ℕ) (hj : j < x.n) : j*x.n+c < x.n*x.n := by
    have hh := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hh
    omega
  have hb := hIndex (q%x.n) (Nat.mod_lt _ hn)
  have ha := hIndex (q/x.n) ((Nat.div_lt_iff_lt_mul hn).2 hq)
  have hL : q < x.AB.length := hx.lenAB ▸ hq
  have hM : b < x.BC.length := hx.lenBC ▸ hb
  have hR : a < x.AC.length := hx.lenAC ▸ ha
  let L := x.AB[q]
  let Mv := x.BC[b]
  let R := x.AC[a]
  have hLeft : μ (x.ab+q) = L := hx.segAB q hL
  have hMiddle : μ (x.bc+b) = Mv := hx.segBC b hM
  have hRight : μ (x.ac+a) = R := hx.segAC a hR
  have hLBound : |L| ≤ (x.U : ℤ) := hx.leAB _ (List.getElem_mem hL)
  have hMBound : |Mv| ≤ (x.U : ℤ) := hx.leBC _ (List.getElem_mem hM)
  have hRBound : |R| ≤ (x.U : ℤ) := hx.leAC _ (List.getElem_mem hR)
  have hSumBound : |L+Mv+R| ≤ ((3*x.U : ℕ) : ℤ) := by
    push_cast
    linarith only [abs_add_le (L+Mv) R,abs_add_le L Mv,hLBound,hMBound,hRBound]
  have hSum : L+Mv+R = triSum x.n x.AB x.BC x.AC q c := by
    change _ = x.AB.getD q 0+x.BC.getD b 0+x.AC.getD a 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hL,List.getElem?_eq_getElem hM,
      List.getElem?_eq_getElem hR,Option.getD_some,L,Mv,R]
  have hnAbs : (L+Mv+R).natAbs ≤ 3*x.U := by
    exact Int.ofNat_le.mp ((Int.natCast_natAbs _).trans_le hSumBound)
  have ht : emodTime (L+Mv+R).natAbs x.p ≤ 43*(Nat.log 2 (3*x.U+1)+1)+34 := by
    have hh := emodRounds_le (M := x.p) hnAbs
    simp only [emodTime]
    omega
  have hs := hPre.space
  have hfree := hPre.free
  have hword := hPre.word
  have hBounds := abs_le.mp hSumBound
  have hLM : |L+Mv| ≤ (2 : ℤ)*x.U := (abs_add_le _ _).trans (by linarith only [hLBound,hMBound])
  have hLabs := abs_le.mp hLBound
  have hMabs := abs_le.mp hMBound
  have hRabs := abs_le.mp hRBound
  have hLMabs := abs_le.mp hLM
  have hABEnd := hx.belowAB
  have hBCEnd := hx.belowBC
  have hACEnd := hx.belowAC
  apply Meets.of_body he
  unfold oracleDirectTriangleBody oracleDirectTriangleTime
  light_set L using hLeft,Int.toNat_natCast
  light_set Mv using hMiddle,Int.toNat_natCast
  light_set R using hRight,Int.toNat_natCast
  have hr := emod_meets (d := d+1) (μ := μ) hm hPre hSumBound
  light_call hr using ht with ret mem ⟨hRet,hKeep⟩
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro heq
    have hRetZero : ret = 0 := heq
    have hDiv : (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q c :=
      Int.dvd_of_emod_eq_zero (by rw [← hSum,← hRet,hRetZero])
    exact Ends.setTo 1 ⟨by simp [hDiv,frame,setLocal],hKeep⟩ (by light_side) (by light_time)
  · intro hne
    have hRetNe : ret ≠ 0 := hne
    have hDiv : ¬ (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q c := by
      intro h
      apply hRetNe
      rw [hRet,hSum]
      exact Int.emod_eq_zero_of_dvd h
    exact Ends.setTo 0 ⟨by simp [hDiv,frame,setLocal],hKeep⟩ (by light_side) (by light_time)

/-- Scan one contiguous block for a fixed endpoint pair. -/
def oracleDirectBlockBody (pTriangle : ℕ) : Stmt :=
  .for 7 (v 5) (
    .call pTriangle [v 0,v 1 +' v 7,v 2 +' v 7,v 3,v 4] 8 ;;
    .set 6 (v 6 +' v 8)) ;;
  .set 0 (v 6)

def oracleDirectBlockTime (U len : ℕ) : ℕ :=
  len*(oracleDirectTriangleTime U+25)+20

def oracleDirectBlockCount (x : OracleInst) (q start len : ℕ) : ℕ :=
  ((Finset.range len).filter
    (fun j => (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q (start+j))).card

theorem oracleDirectBlockCount_succ (x : OracleInst) (q start j : ℕ) :
    oracleDirectBlockCount x q start (j+1) = oracleDirectBlockCount x q start j +
      if (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q (start+j) then 1 else 0 := by
  simp only [oracleDirectBlockCount,Finset.card_filter,Finset.sum_range_succ]

theorem oracleDirectBlock_meets {lim : Limits} {P : Program}
    {entry pTriangle pMod d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst) {q start len : ℕ}
    (he : P[entry]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) (hd : d+1 < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hPre : Emod.Pre lim x.p (3*x.U) fr)
    (hq : q < x.n*x.n) (hEnd : start+len ≤ x.n) :
    let l := x.ab+q
    let m := x.bc+q%x.n*x.n+start
    let r := x.ac+q/x.n*x.n+start
    Meets lim P entry d [l,m,r,x.p,fr,len] μ (oracleDirectBlockTime x.U len)
      (fun ret out => ret = (oracleDirectBlockCount x q start len : ℤ) ∧ Kept μ out fr) := by
  intro l m r
  let cnt := oracleDirectBlockCount x q start
  let I (j : ℕ) (σ : State) :=
    Kept μ σ.mem fr ∧ ∃ t : ℤ, σ.loc = frame [l,m,r,x.p,fr,len,cnt j,j,t]
  have hn : 0 < x.n := hx.n_pos
  have hFree := hPre.free
  have hSpace := hPre.space
  have hWord := hPre.word
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hNL : x.n ≤ x.n*x.n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.n hn
  have hLenWord : (len : ℤ) ≤ lim.word := by omega
  have hPCnt j : cnt j ≤ j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hIndex (j k : ℕ) (hj : j < x.n) (hk : k < x.n) : j*x.n+k < x.n*x.n := by
    have hh := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hh
    omega
  apply Meets.of_body he
  unfold oracleDirectBlockBody oracleDirectBlockTime
  refine Ends.next (len*(oracleDirectTriangleTime x.U+25)+8)
    (Ends.for I len (oracleDirectTriangleTime x.U+17) ?_ ?_ ?_ ?_ hLenWord ?_) ?_
  · refine ⟨fun _ _ => rfl,0,?_⟩
    change Function.update (frame [↑l,↑m,↑r,↑x.p,↑fr,↑len]) 7 0 =
      frame [↑l,↑m,↑r,↑x.p,↑fr,↑len,↑(cnt 0),0,0]
    have h0 : cnt 0 = 0 := Nat.eq_zero_of_le_zero (hPCnt 0)
    rw [h0,Nat.cast_zero]
    funext i
    have hframe := frame_append_zeros [↑l,↑m,↑r,↑x.p,↑fr,↑len] 3
    rw [Function.update_apply]
    by_cases hi : i = 7
    · subst i
      rfl
    · simpa [hi] using congrFun hframe.symm i
  · rintro j ⟨loc,mem⟩ hj _ ⟨hKeep,t,rfl⟩
    have hC : start+j < x.n := by omega
    have hb := hIndex _ _ (Nat.mod_lt q hn) hC
    have ha := hIndex _ _ ((Nat.div_lt_iff_lt_mul hn).2 hq) hC
    have hSumB : m+j = x.bc+(q%x.n*x.n+(start+j)) := by dsimp [m]; omega
    have hSumA : r+j = x.ac+(q/x.n*x.n+(start+j)) := by dsimp [r]; omega
    have hCall := oracleDirectTriangle_meets (d := d+1) x hTri hMod (by omega)
      (hx.keep hKeep) hPre hq hC
    dsimp only at hCall
    rw [← hSumB,← hSumA] at hCall
    let hit : ℕ := if (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC q (start+j) then 1 else 0
    have hHit : hit ≤ 1 := by dsimp [hit]; split <;> omega
    have hc : cnt (j+1) = cnt j+hit := oracleDirectBlockCount_succ x q start j
    have hCount := hPCnt (j+1)
    have hCountW : (cnt (j+1) : ℤ) ≤ lim.word := by omega
    have hBWord : ((m+j : ℕ) : ℤ) ≤ lim.word := by
      apply (Int.ofNat_le.mpr _).trans hSpace
      rw [hSumB]
      omega
    have hAWord : ((r+j : ℕ) : ℤ) ≤ lim.word := by
      apply (Int.ofNat_le.mpr _).trans hSpace
      rw [hSumA]
      omega
    push_cast at hBWord hAWord
    light_call hCall using frame,hBWord,hAWord,Nat.cast_add with ret out ⟨hRet,hFrame⟩
    have hRet' : ret = (hit : ℤ) := by rw [hRet]; dsimp [hit]; split <;> rfl
    light_set (cnt (j+1) : ℤ) using hRet',hc,Nat.cast_add
    refine ⟨by simp [setLocal,frame], hKeep.trans hFrame,ret,?_⟩
    simp [setLocal,update_frame_setLocal]
  · rintro ⟨loc,mem⟩ _ ⟨hKeep,t,rfl⟩
    have hCn : (cnt len : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (hPCnt len)).trans hLenWord
    light_set (cnt len : ℤ)
    exact ⟨by simp [setLocal,frame,cnt],hKeep⟩
  · rintro j σ _ _ ⟨_,t,hLoc⟩
    exact ⟨trivial,by simp [hLoc,frame]⟩
  · have hTick : 1+(oracleDirectTriangleTime x.U+17)+7 =
        oracleDirectTriangleTime x.U+25 := by omega
    simp only [Expr.cost,hTick]
    omega
  · omega

end APSPResearch

end

/-! ### merged from `OracleDirectFallback` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem oracleDirectBlockStart_lt (x : OracleInst) (hs : 0 < x.s) {j : ℕ}
    (hj : j < (x.n+x.s-1)/x.s) : j*x.s < x.n := by
  have h := (Nat.le_div_iff_mul_le hs).mp (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  omega

theorem oracleDirectBlockCount_eq_cntOf (x : OracleInst) {i : ℕ} (hn : 0 < x.n) (hs : 0 < x.s)
    (hi : i < x.len) :
    let j := i/(x.n*x.n)
    let start := j*x.s
    oracleDirectBlockCount x (i%(x.n*x.n)) start (min x.s (x.n-start)) =
      cntOf x.n x.s x.p x.AB x.BC x.AC i := by
  intro j start
  have hNN : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hj : j < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hNN).2 hi
  have hs' : start < x.n := oracleDirectBlockStart_lt x hs hj
  unfold oracleDirectBlockCount cntOf
  refine Finset.card_bij (fun c _ => start+c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff] at hc
    change start+c ∈ (Finset.range x.n).filter
      (fun c => InBlock x.n x.s j c ∧ (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC (i%(x.n*x.n)) c)
    rw [Finset.mem_filter,Finset.mem_range]
    change start+c < x.n ∧
      (start ≤ start+c ∧ start+c < (j+1)*x.s ∧ start+c < x.n) ∧ _
    rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,⟨by omega,by omega,by omega⟩,hc.2⟩
  · intro a ha b hb he
    omega
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,InBlock,Nat.add_mul,Nat.one_mul] at hc
    have hle : start ≤ c := hc.2.1.1
    have hEq : start+(c-start) = c := Nat.add_sub_of_le hle
    refine ⟨c-start,?_ ,hEq⟩
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff,hEq]
    change (c-start < x.s ∧ c-start < x.n-start) ∧ _
    exact ⟨⟨by have := hc.2.1.2.1; change c < start+x.s at this; omega,by omega⟩,hc.2.2⟩

/-- Decode a block-major candidate and count only its actual middle strip. -/
def oracleDirectTickBody (pDiv pBlock : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;;
  .call pDiv [v 7,v 8] 9 ;;
  .set 10 (v 7 -' v 9 *' v 8) ;;
  .call pDiv [v 10,v 0] 11 ;;
  .set 12 (v 10 -' v 11 *' v 0) ;;
  .set 13 (v 9 *' v 4) ;;
  .set 14 (v 0 -' v 13) ;;
  .ite (v 4 <' v 14)
    (.call pBlock [v 1 +' v 10,(v 2 +' v 12 *' v 0) +' v 13,
      (v 3 +' v 11 *' v 0) +' v 13,v 5,v 6,v 4] 0)
    (.call pBlock [v 1 +' v 10,(v 2 +' v 12 *' v 0) +' v 13,
      (v 3 +' v 11 *' v 0) +' v 13,v 5,v 6,v 14] 0)

def oracleDirectTickTime (n U : ℕ) : ℕ :=
  oracleDirectBlockTime U n+200*(n+1)

set_option maxHeartbeats 3500000 in
theorem oracleDirectTick_meets {lim : Limits} {P : Program}
    {entry pDiv pBlock pTriangle pMod d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst) {i : ℕ}
    (he : P[entry]? = some (oracleDirectTickBody pDiv pBlock))
    (hDiv : P[pDiv]? = some divBody)
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) (hDepth : d+2 < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hs : 0 < x.s) (hPre : Emod.Pre lim x.p (3*x.U) fr)
    (hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word)
    (hi : i < x.len) :
    Meets lim P entry d [x.n,x.ab,x.bc,x.ac,x.s,x.p,fr,i] μ (oracleDirectTickTime x.n x.U)
      (fun ret out => ret = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) ∧ Kept μ out fr) := by
  let N := x.n*x.n
  let block := i/N
  let q := i%N
  let row := q/x.n
  let col := q%x.n
  let start := block*x.s
  let len := min x.s (x.n-start)
  have hn : 0 < x.n := hx.n_pos
  have hN : 0 < N := Nat.mul_pos hn hn
  have hq := Nat.mod_lt i hN
  have hBlockBound : block < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hN).2 hi
  have hBlockN : block ≤ x.n := by
    have hCube := blockMajorLength_le_cube x.n x.s
    have hBlocks : (x.n+x.s-1)/x.s ≤ x.n := by
      apply Nat.le_of_mul_le_mul_right (c := N)
      · change (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n*(x.n*x.n)
        convert hCube using 1; ring
      · exact hN
    omega
  have hRow : row < x.n := (Nat.div_lt_iff_lt_mul hn).2 hq
  have hCol : col < x.n := Nat.mod_lt q hn
  have hStart : start < x.n := oracleDirectBlockStart_lt x hs hBlockBound
  have hEnd : start+len ≤ x.n := by dsimp [len]; omega
  have hLen : len ≤ x.n := by omega
  have hWord := hPre.word
  have hSpace := hPre.space
  have hFree := hPre.free
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hiWord : ((i+N+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hqWord : ((q+x.n+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hBlockMul : (block : ℤ)*(N : ℤ) ≤ i := by exact_mod_cast Nat.div_mul_le_self i N
  have hRowMul : (row : ℤ)*(x.n : ℤ) ≤ q := by exact_mod_cast Nat.div_mul_le_self q x.n
  have hQ : (i : ℤ)-(block : ℤ)*N = (q : ℤ) := by
    exact sub_eq_of_eq_add (by exact_mod_cast (show i = q + block*N by simpa [q,block,Nat.mul_comm] using (Nat.mod_add_div i N).symm))
  have hColEq : (q : ℤ)-(row : ℤ)*x.n = (col : ℤ) := by
    exact sub_eq_of_eq_add (by exact_mod_cast (show q = col + row*x.n by simpa [col,row,Nat.mul_comm] using (Nat.mod_add_div q x.n).symm))
  have hNval : (N : ℤ) = (x.n : ℤ)*(x.n : ℤ) := by simp [N]
  have hStartVal : (start : ℤ) = (block : ℤ)*x.s := by simp [start]
  have hRemain : ((x.n-start : ℕ) : ℤ) = (x.n : ℤ)-start := by omega
  have hColMul : col*x.n+start < N := by
    have h := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hCol)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left hStart _).trans_le h
  have hRowMul' : row*x.n+start < N := by
    have h := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hRow)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left hStart _).trans_le h
  have hFirst := div_meets (d := d+1) (μ := μ) hDiv hN hiWord
  have hSecond := div_meets (d := d+1) (μ := μ) hDiv hn hqWord
  have hTick := oracleDirectBlock_meets x hBlock hTri hMod (d := d+1) (by omega)
    hx hPre (q := q) (start := start) (len := len) hq hEnd
  have hCount : oracleDirectBlockCount x q start len = cntOf x.n x.s x.p x.AB x.BC x.AC i :=
    oracleDirectBlockCount_eq_cntOf x hn hs hi
  have hT1 : tDiv i N ≤ 14*x.n+12 := by dsimp only [tDiv]; change block ≤ x.n at hBlockN; omega
  have hT2 : tDiv q x.n ≤ 14*x.n+12 := by dsimp only [tDiv]; omega
  have hT3 : oracleDirectBlockTime x.U len ≤ oracleDirectBlockTime x.U x.n := by
    unfold oracleDirectBlockTime
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _
  apply Meets.of_body he
  unfold oracleDirectTickBody oracleDirectTickTime
  light_set (N : ℤ) using hNval
  light_call hFirst using hT1 with b mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hBlockMul' : ((i : ℤ)/(N : ℤ))*(N : ℤ) ≤ i := by
    simpa [block,Int.natCast_ediv] using hBlockMul
  have hQ' : (i : ℤ)-((i : ℤ)/(N : ℤ))*(N : ℤ) = (q : ℤ) := by
    simpa [block,Int.natCast_ediv] using hQ
  light_set (q : ℤ) using hQ' 
  light_call hSecond using hT2 with r mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hRowMul' : ((q : ℤ)/(x.n : ℤ))*(x.n : ℤ) ≤ q := by
    simpa [row,Int.natCast_ediv] using hRowMul
  have hColEq' : (q : ℤ)-((q : ℤ)/(x.n : ℤ))*(x.n : ℤ) = (col : ℤ) := by
    simpa [row,Int.natCast_ediv] using hColEq
  have hStartVal' : (start : ℤ) = ((i : ℤ)/(N : ℤ))*(x.s : ℤ) := by
    simpa [block,Int.natCast_ediv] using hStartVal
  light_set (col : ℤ) using hColEq' 
  light_set (start : ℤ) using hStartVal'
  light_set ((x.n-start : ℕ) : ℤ) using hRemain
  have hTick' : Meets lim P pBlock (d+1)
      [x.ab+q,x.bc+col*x.n+start,x.ac+row*x.n+start,x.p,fr,len] mid
      (oracleDirectBlockTime x.U x.n)
      (fun ret out => ret = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) ∧ Kept mid out fr) :=
    hTick.mono hT3 (fun _ _ h => ⟨h.1.trans (congrArg Int.ofNat hCount),h.2⟩)
  have hMWord : (x.bc : ℤ)+(col : ℤ)*(x.n : ℤ)+start ≤ lim.word := by
    have hFit : x.bc+col*x.n+start ≤ lim.space := by omega
    exact (by exact_mod_cast hFit : (x.bc : ℤ)+(col : ℤ)*(x.n : ℤ)+start ≤ lim.space).trans hSpace
  have hRWord : (x.ac : ℤ)+((q : ℤ)/(x.n : ℤ))*(x.n : ℤ)+start ≤ lim.word := by
    have hFit : x.ac+row*x.n+start ≤ lim.space := by omega
    have hFitZ : (x.ac : ℤ)+(row : ℤ)*(x.n : ℤ)+start ≤ lim.space := by exact_mod_cast hFit
    simpa [row,Int.natCast_ediv] using hFitZ.trans hSpace
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro ha
    change (x.s : ℤ) < ((x.n-start : ℕ) : ℤ) at ha
    have h : x.s ≤ x.n-start := Int.ofNat_le.mp ha.le
    have hLenEq : len = x.s := Nat.min_eq_left h
    exact Ends.callTo hTick' (fun _ _ h => h)
      (by light_side [hLenEq,row,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv]) (by omega) (by light_time)
  · intro ha
    change ¬ (x.s : ℤ) < ((x.n-start : ℕ) : ℤ) at ha
    have h : x.n-start ≤ x.s := Int.ofNat_le.mp (le_of_not_gt ha)
    have hLenEq : len = x.n-start := Nat.min_eq_right h
    exact Ends.callTo hTick' (fun _ _ h => h)
      (by light_side [hLenEq,row,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv]) (by omega) (by light_time)

/-- Scan all candidates in upstream block-major order, leaving the
payload at the incoming free address for the common oracle adapter. -/
def oracleDirectFallbackBody (pDiv pTick : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;;
  .call pDiv [(v 0 +' v 5) -' k 1,v 5] 9 ;;
  .set 10 (v 8 *' v 9) ;;
  .set 11 (v 7 +' v 10) ;;
  .for 12 (v 10)
    (.call pTick [v 0,v 2,v 3,v 4,v 5,v 6,v 11,v 12] 13 ;;
      .store (v 7 +' v 12) (v 13)) ;;
  .set 0 (v 10)

def oracleDirectFallbackTimeAt (n U s : ℕ) : ℕ :=
  tDiv (n+s-1) s+((n+s-1)/s*(n*n))*(oracleDirectTickTime n U+65)+120

set_option maxHeartbeats 4000000 in
theorem oracleDirectFallback_meets {lim : Limits} {P : Program}
    {entry pDiv pTick pBlock pTriangle pMod d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst)
    (he : P[entry]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) (hDepth : d+3 < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hPre : Emod.Pre lim x.p (3*x.U) (fr+x.len))
    (hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleDirectFallbackTimeAt x.n x.U x.s) (foldedScratchOracleTask.Post x μ fr) := by
  let N := x.n*x.n
  let blocks := (x.n+x.s-1)/x.s
  let len := x.len
  let value (i : ℕ) : ℤ := cntOf x.n x.s x.p x.AB x.BC x.AC i
  let I (j : ℕ) (mem : ℕ → ℤ) := (∀ i < j, mem (fr+i) = value i) ∧ Kept μ mem fr
  have hn := hx.n_pos
  have hNN : x.n ≤ N := by
    simpa only [N,Nat.mul_one] using Nat.mul_le_mul_left x.n hn
  have hDivWord : ((x.n+x.s-1+x.s+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hLenWord : (len : ℤ) ≤ lim.word := by omega
  have hSpace := hPre.space
  have hFree := hPre.free
  have hWord := hPre.word
  have hBlockEq : (↑(x.n+x.s-1 : ℕ) : ℤ) = (x.n : ℤ)+x.s-1 := by omega
  have hCountEq : (len : ℤ) = (N : ℤ)*(blocks : ℤ) := by
    exact_mod_cast (show len = N*blocks by simp [len,OracleInst.len,blocks,N,Nat.mul_comm])
  have hNval : (N : ℤ) = (x.n : ℤ)*(x.n : ℤ) := by simp [N]
  have hDivRun := div_meets (d := d+1) (μ := μ) (a := x.n+x.s-1) hDiv hs hDivWord
  change Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr] μ
    (oracleDirectFallbackTimeAt x.n x.U x.s) (foldedScratchOracleTask.Post x μ fr)
  apply Meets.of_body he
  unfold oracleDirectFallbackBody oracleDirectFallbackTimeAt
  light_set (N : ℤ) using hNval
  light_call hDivRun using hBlockEq with ret mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hCountEq' : (len : ℤ) = (N : ℤ)*((↑(x.n+x.s-1 : ℕ) : ℤ)/(x.s : ℤ)) := by
    simpa [blocks,Int.natCast_ediv] using hCountEq
  light_set (len : ℤ) using hCountEq' 
  light_set ((fr+len : ℕ) : ℤ) using Nat.cast_add
  refine Ends.next (len*(oracleDirectTickTime x.n x.U+65)+10)
    (Ends.forScratch [13] I len (oracleDirectTickTime x.n x.U+50)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩ ?_ ?_ ?_
      (by simp) (by simp) hLenWord ?_) ?_
  · intro i loc mem hi hI
    have hTickRun := oracleDirectTick_meets (d := d+1) (i := i) x hTick hDiv hBlock hTri hMod
      (by omega) ((hx.keep hI.2).mono (Nat.le_add_right fr len)) hs hPre hWords hi
    have hCountBound := cntOf_le_s (n := x.n) (s := x.s) (AB := x.AB) (BC := x.BC) (AC := x.AC) x.p i
    have hRetWord : |value i| ≤ lim.word := by
      have hS : (x.s : ℤ) ≤ lim.word := by omega
      simpa [value,abs_of_nonneg] using (Int.ofNat_le.mpr hCountBound).trans hS
    light_call hTickRun using Nat.cast_add with ret out hOut
    have hRet : ret = value i := hOut.1
    light_store (fr+i) (value i) using hRet
    refine ⟨?_,hI.2.trans ?_⟩
    · intro k hk
      by_cases hk' : k = i
      · subst k
        exact Function.update_self ..
      · change Function.update out (fr+i) (value i) (fr+k) = value k
        rw [Function.update_of_ne (by omega)]
        exact (hOut.2 _ (by omega)).trans (hI.1 k (by omega))
    · intro j hj
      change Function.update out (fr+i) (value i) j = mem j
      rw [Function.update_of_ne (by omega)]
      exact hOut.2 _ (by omega)
  · intro loc mem hI
    refine Ends.setTo (len : ℤ) ?_ (by light_side) (by dsimp only [len,OracleInst.len]; light_time)
    refine ⟨by simp [len,frame,setLocal],?_,hI.2⟩
    intro i hi
    have hLen : i < x.len := by simpa [cntList,OracleInst.len] using hi
    simpa [cntList,value] using hI.1 i hLen
  · intros
    light_side
  · light_time
  · dsimp only [len,OracleInst.len]
    light_time

def oracleDirectFallbackTime (pars : List ℕ) : ℕ :=
  oracleDirectFallbackTimeAt (pars[0]?.getD 0) (pars[1]?.getD 0) (pars[2]?.getD 0)

def oracleDirectFallbackNeed (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let p := pars[3]?.getD 0
  { word := max (n^3+n*n+3*n+2) (12*U+4*p+16)
    cells := n^3+(Nat.log 2 (3*U+1)+2)
    depth := 4 }

theorem oracleDirectFallback_scratch_solves {P : Program}
    {entry pDiv pTick pBlock pTriangle pMod : ℕ}
    (he : P[entry]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) :
    SolvesN foldedScratchOracleTask P entry oracleDirectFallbackTime oracleDirectFallbackNeed := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr hpre hneed
  obtain ⟨hx,hs,hsn,hp⟩ := hpre
  have hLen : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  have hw : ((max (x.n^3+x.n*x.n+3*x.n+2) (12*x.U+4*x.p+16) : ℕ) : ℤ) ≤ lim.word := hneed.word
  have hc : fr+(x.n^3+(Nat.log 2 (3*x.U+1)+2)) ≤ lim.space := hneed.cells
  have hd : d+4 ≤ lim.depth := hneed.depth
  have hFirst : ((x.n^3+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left ..)).trans hw
  have hSecond : ((12*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right ..)).trans hw
  have hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word := by omega
  have hPre : Emod.Pre lim x.p (3*x.U) (fr+x.len) := by
    refine ⟨hp,hneed.space,?_,by omega⟩
    push_cast at hSecond ⊢
    omega
  have hRun := oracleDirectFallback_meets x (d := d) (μ := μ)
    (getElem?_append_of_eq_some he R) (getElem?_append_of_eq_some hDiv R)
    (getElem?_append_of_eq_some hTick R) (getElem?_append_of_eq_some hBlock R)
    (getElem?_append_of_eq_some hTri R) (getElem?_append_of_eq_some hMod R)
    (by omega) hx hs hsn hPre hWords
  obtain ⟨body,hBody,hEnds⟩ := hRun
  have hEq := (getElem?_append_of_eq_some he R).symm.trans hBody
  exact (Option.some.inj hEq).symm ▸ hEnds

/-- The ordinary upstream oracle uses the same scratch solver and verified
linear payload copy, for every positive modulus. -/
theorem oracleDirectFallback_solves {P : Program}
    {entry pEval pCopy pDiv pTick pBlock pTriangle pMod : ℕ}
    (he : P[pEval]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody)
    (hCopy : P[pCopy]? = some copyBody)
    (hEntry : P[entry]? = some (foldedOracleBody pEval pCopy)) :
    SolvesN oracleTask P entry (foldedOracleTime oracleDirectFallbackTime)
      (foldedOracleNeed oracleDirectFallbackNeed) :=
  foldedOracle_solves (oracleDirectFallback_scratch_solves he hDiv hTick hBlock hTri hMod) hCopy hEntry

end APSPResearch

end

/-! ### merged from `OracleLightWordWrap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Convert an integer arithmetic result to the signed representative
used by the raw word machine. The remainder procedure borrows memory
only at and above the supplied scratch address. -/
def oracleLightWordWrapBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 2,v 3] 0 ;;
  .ite (v 0 <' v 1) .skip (.set 0 (v 0 -' v 2))

def oracleLightWordWrapTime (x : ℤ) (w : ℕ) : ℕ :=
  emodTime x.natAbs (2^w)+30

theorem oracleLightWordWrap_meets {lim : Limits} {P : Program}
    {entry pMod d w V fr : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some emodBody) (hd : d < lim.depth) (hw : 0 < w)
    (hpre : Emod.Pre lim (2^w) V fr) (hx : |x| ≤ (V : ℤ)) :
    Meets lim P entry d [x,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),fr] μ
      (oracleLightWordWrapTime x w)
      (fun ret out => ret = (BitVec.ofInt w x).toInt ∧ Kept μ out fr) := by
  apply Meets.of_body he
  let H : ℤ := ((2^(w-1) : ℕ) : ℤ)
  let M : ℤ := ((2^w : ℕ) : ℤ)
  have hM : M = 2*H := by
    have hw' : w-1+1 = w := by omega
    dsimp only [M,H]
    exact_mod_cast (calc
      (2 : ℕ)^w = 2^(w-1+1) := by rw [hw']
      _ = 2*2^(w-1) := pow_succ' ..)
  have hH : 0 < H := by dsimp [H]; positivity
  have hMo : 0 < M := by omega
  have hWord := hpre.word
  change 4*(V : ℤ)+4*M+16 ≤ lim.word at hWord
  have hSpace := hpre.space
  have hFree := hpre.free
  have hRem0 : 0 ≤ x%M := Int.emod_nonneg _ (by omega)
  have hRem1 : x%M < M := Int.emod_lt_of_pos _ hMo
  have hHalf : (M+1)/2 = H := by omega
  have hSigned : (BitVec.ofInt w x).toInt =
      if x%M < H then x%M else x%M-M := by
    rw [BitVec.toInt_ofInt]
    change (if x%M < (M+1)/2 then x%M else x%M-M) = _
    rw [hHalf]
  have hBounds : 0 ≤ x%(2 : ℤ)^w ∧ x%(2 : ℤ)^w < (2 : ℤ)^w ∧
      4*(V : ℤ)+4*(2 : ℤ)^w+16 ≤ lim.word := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using And.intro hRem0 (And.intro hRem1 hWord)
  obtain ⟨hR0,hR1,hW⟩ := hBounds
  have hCast : M = (2 : ℤ)^w := by simp only [M,Nat.cast_pow,Nat.cast_ofNat]
  have hRemCast : x%M = x%(2 : ℤ)^w := congrArg (fun m : ℤ => x%m) hCast
  change Ends lim P d (oracleLightWordWrapBody pMod) ⟨frame [x,H,M,fr],μ⟩ _ _
  unfold oracleLightWordWrapBody oracleLightWordWrapTime
  have hMod := emod_meets (μ := μ) (d := d+1) hm hpre hx
  light_call hMod using M with rem mem hPost
  obtain ⟨hRet,hKeep⟩ := hPost
  have hRet' : rem = x%M := hRet
  subst rem
  light_if hl hh : x%M < H
  · light_skip
    exact ⟨by simpa [frame,setLocal,hSigned,hl],hKeep⟩
  · light_set (x%M-M) using M,hR0,hR1,hW,hCast,hRemCast
    exact ⟨by simpa [frame,setLocal,hSigned,hh],hKeep⟩

/-- Apply one word arithmetic instruction to the addressed cells of a
virtual machine heap. -/
def oracleLightWordArithmeticBody (pWrap : ℕ) (op : Op) : Stmt :=
  .call pWrap [.op op (M (v 1)) (M (v 2)),v 3,v 4,v 5] 6 ;;
  .store (v 0) (v 6)

def oracleLightWordArithmeticTime (op : Op) (a b : ℤ) (w : ℕ) : ℕ :=
  oracleLightWordWrapTime (op.eval a b) w+40

/-- The surrounding integer evaluation can hold any arithmetic
intermediate on two virtual words with a squared word bound. -/
theorem oracleWordArithmetic_abs_le (op : Op) {w : ℕ} (hw : 0 < w)
    (a b : BitVec w) : |op.eval a.toInt b.toInt| ≤ (((2^w : ℕ) : ℤ)^2) := by
  let H : ℤ := (2 : ℤ)^(w-1)
  let M : ℕ := 2^w
  have hH : 1 ≤ H := by dsimp [H]; exact one_le_pow₀ (by decide)
  have hM : (M : ℤ) = 2*H := by
    have he : w-1+1 = w := by omega
    dsimp only [M,H]
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_succ',he]
  have ha : |a.toInt| ≤ H := abs_le.mpr ⟨BitVec.le_toInt a,BitVec.toInt_lt.le⟩
  have hb : |b.toInt| ≤ H := abs_le.mpr ⟨BitVec.le_toInt b,BitVec.toInt_lt.le⟩
  have hSum : H+H ≤ (M : ℤ)^2 := by nlinarith only [hM,hH,sq_nonneg (H-1)]
  have hProd : H*H ≤ (M : ℤ)^2 := by nlinarith only [hM,sq_nonneg H]
  cases op
  · exact (abs_add_le ..).trans ((add_le_add ha hb).trans hSum)
  · rw [Op.eval,sub_eq_add_neg]
    exact (abs_add_le ..).trans ((add_le_add ha (by simpa only [abs_neg] using hb)).trans hSum)
  · rw [Op.eval,abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by omega)).trans hProd

/-- Arithmetic on signed virtual words has a linear charge in the
virtual word width, even when its intermediate product wraps. -/
theorem oracleLightWordArithmeticTime_le (op : Op) {w : ℕ} (hw : 0 < w)
    (a b : BitVec w) :
    oracleLightWordArithmeticTime op a.toInt b.toInt w ≤ 43*(w+1)+104 := by
  let M : ℕ := 2^w
  have hx : |op.eval a.toInt b.toInt| ≤ (M : ℤ)^2 := oracleWordArithmetic_abs_le op hw a b
  have hxNat : (op.eval a.toInt b.toInt).natAbs ≤ M*M := by
    exact_mod_cast (show ((op.eval a.toInt b.toInt).natAbs : ℤ) ≤ (M : ℤ)*(M : ℤ) by
      rw [Int.natCast_natAbs,← pow_two]
      exact hx)
  have hQ : (op.eval a.toInt b.toInt).natAbs/M ≤ M :=
    (Nat.div_le_div_right hxNat).trans (by
      rw [Nat.mul_div_cancel _ (by dsimp [M]; positivity)])
  have hBits : Nat.size ((op.eval a.toInt b.toInt).natAbs/M) ≤ w+1 :=
    Nat.size_le.mpr (lt_of_le_of_lt hQ (by
      dsimp only [M]
      exact Nat.pow_lt_pow_right (by decide) (by omega)))
  unfold oracleLightWordArithmeticTime oracleLightWordWrapTime emodTime emodRounds
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 43 hBits) 34) 30) 40

def oracleWordArithmetic (op : Op) {w : ℕ} (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

theorem oracleWordArithmetic_repr (op : Op) {w : ℕ} (a b : BitVec w) :
    BitVec.ofInt w (op.eval a.toInt b.toInt) = oracleWordArithmetic op a b := by
  cases op <;> simp [Op.eval,oracleWordArithmetic,Int.sub_eq_add_neg,
    BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_neg,BitVec.add_neg_eq_sub]

theorem oracleLightWordArithmetic_meets {lim : Limits} {P : Program}
    {entry pWrap pMod d w V fr dst lhs rhs : ℕ} {μ : ℕ → ℤ}
    (op : Op) (a b : BitVec w)
    (he : P[entry]? = some (oracleLightWordArithmeticBody pWrap op))
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some emodBody) (hd : d+1 < lim.depth) (hw : 0 < w)
    (hpre : Emod.Pre lim (2^w) V fr)
    (hDst : dst < fr) (hL : lhs < fr) (hR : rhs < fr)
    (ha : μ lhs = a.toInt) (hb : μ rhs = b.toInt)
    (hx : |op.eval a.toInt b.toInt| ≤ (V : ℤ)) :
    Meets lim P entry d [dst,lhs,rhs,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),fr] μ
      (oracleLightWordArithmeticTime op a.toInt b.toInt w)
      (fun _ out => out dst = (oracleWordArithmetic op a b).toInt ∧
        KeptBut μ out fr dst 1) := by
  apply Meets.of_body he
  unfold oracleLightWordArithmeticBody oracleLightWordArithmeticTime
  let x := op.eval a.toInt b.toInt
  let M : ℤ := ((2^w : ℕ) : ℤ)
  let H : ℤ := ((2^(w-1) : ℕ) : ℤ)
  have hWord := hpre.word
  change 4*(V : ℤ)+4*M+16 ≤ lim.word at hWord
  have hSpace := hpre.space
  have hFree := hpre.free
  have hHalf : H ≤ M := Nat.cast_le.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hM1 : (2 : ℤ)^w = M := by simp only [M,Nat.cast_pow,Nat.cast_ofNat]
  have hH1 : (2 : ℤ)^(w-1) = H := by simp only [H,Nat.cast_pow,Nat.cast_ofNat]
  have hMod := oracleLightWordWrap_meets (μ := μ) (d := d+1)
    hWrap hm hd hw hpre hx
  light_head
  refine Ends.callToThen hMod ?_ ?_ (by omega) (by light_time)
  · rintro ret mem hPost
    obtain ⟨hRet,hKeep⟩ := hPost
    rw [oracleWordArithmetic_repr] at hRet
    have hRetFit : |ret| ≤ lim.word := by
      have hlu := BitVec.toInt_lt (x := oracleWordArithmetic op a b)
      have hll := BitVec.le_toInt (oracleWordArithmetic op a b)
      rw [hRet,abs_le]
      omega
    light_store dst ret
    refine ⟨by change Function.update mem dst ret dst = _; rwa [Function.update_self],?_⟩
    intro i ⟨hi,hOutside⟩
    change Function.update mem dst ret i = μ i
    rw [Function.update_of_ne (by omega),hKeep i hi]
  · constructor
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · change (True ∧ lim.Addr (lhs : ℤ)) ∧ (True ∧ lim.Addr (rhs : ℤ)) ∧
          |op.eval (μ lhs) (μ rhs)| ≤ lim.word
        rw [ha,hb]
        exact ⟨⟨trivial,by light_side⟩,⟨trivial,by light_side⟩,hx.trans (by omega)⟩
      · trivial
      · trivial
      · trivial
    · change [op.eval (μ lhs) (μ rhs),H,M,(fr : ℤ)] = _
      rw [ha,hb]

end APSPResearch

end

/-! ### merged from `OracleLightWordMemory` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Shift each signed virtual address into the nonnegative Light heap. -/
def oracleWordAddress (bias : ℕ) (z : ℤ) : ℕ :=
  ((bias : ℤ)+z).toNat

theorem oracleWordAddress_cast {bias : ℕ} {z : ℤ} (hz : -(bias : ℤ) ≤ z) :
    (oracleWordAddress bias z : ℤ) = (bias : ℤ)+z :=
  Int.toNat_of_nonneg (by omega)

theorem oracleWordAddress_inj {bias : ℕ} {x y : ℤ}
    (hx : -(bias : ℤ) ≤ x) (hy : -(bias : ℤ) ≤ y)
    (he : oracleWordAddress bias x = oracleWordAddress bias y) : x = y := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  rw [oracleWordAddress_cast hx,oracleWordAddress_cast hy] at h
  omega

/-- The relation only commits to cells written before they can be read. -/
def OracleWordTrackedHeap {w : ℕ} (bias lower bound : ℕ) (initialized : Set ℤ)
    (μ : ℕ → ℤ) (m : ℤ → BitVec w) : Prop :=
  ∀ z, -(bias : ℤ) ≤ z → oracleWordAddress bias z < bound →
    lower ≤ oracleWordAddress bias z → z ∈ initialized →
    μ (oracleWordAddress bias z) = (m z).toInt

def OracleWordHeap {w : ℕ} (bias lower bound : ℕ) (μ : ℕ → ℤ)
    (m : ℤ → BitVec w) : Prop :=
  ∀ z, -(bias : ℤ) ≤ z → oracleWordAddress bias z < bound → lower ≤ oracleWordAddress bias z →
    μ (oracleWordAddress bias z) = (m z).toInt

theorem oracleWordTrackedHeap_of_signed {w bias lower bound : ℕ} (hw : 0 < w)
    (initialized : Set ℤ) (μ : ℕ → ℤ)
    (h : ∀ z ∈ initialized, lower ≤ oracleWordAddress bias z → oracleWordAddress bias z < bound →
      -(2 : ℤ)^(w-1) ≤ μ (oracleWordAddress bias z) ∧
      μ (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) :
    OracleWordTrackedHeap bias lower bound initialized μ
      (fun z => BitVec.ofInt w (μ (oracleWordAddress bias z))) := by
  intro z _ hb hl hz
  exact (BitVec.toInt_ofInt_eq_self hw (h _ hz hl hb).1 (h _ hz hl hb).2).symm

/-- A signed bound is needed only on the virtual arena. Caller cells
outside it impose no constraints on the represented raw state. -/
theorem oracleWordHeap_of_signed {w bias lower bound : ℕ} (hw : 0 < w) (μ : ℕ → ℤ)
    (h : ∀ i, lower ≤ i → i < bound →
      -(2 : ℤ)^(w-1) ≤ μ i ∧ μ i < (2 : ℤ)^(w-1)) :
    OracleWordHeap bias lower bound μ
      (fun z => BitVec.ofInt w (μ (oracleWordAddress bias z))) :=
  fun z hz hb hl => oracleWordTrackedHeap_of_signed hw Set.univ μ (fun _ _ => h _) z hz hb hl (by trivial)

theorem OracleWordTrackedHeap.store {w bias lower bound : ℕ} {μ ν : ℕ → ℤ}
    {m : ℤ → BitVec w} {initialized : Set ℤ}
    {z : ℤ} (hHeap : OracleWordTrackedHeap bias lower bound initialized μ m)
    (hz : -(bias : ℤ) ≤ z) (word : BitVec w)
    (hWrite : ν (oracleWordAddress bias z) = word.toInt)
    (hKeep : KeptBut μ ν bound (oracleWordAddress bias z) 1) :
    OracleWordTrackedHeap bias lower bound (insert z initialized) ν (Function.update m z word) := by
  intro a ha hab hal hInit
  by_cases he : a = z
  · subst a
    simpa only [Function.update_self] using hWrite
  · have hne : oracleWordAddress bias a ≠ oracleWordAddress bias z :=
      fun h => he (oracleWordAddress_inj ha hz h)
    have hInit' : a ∈ initialized := by simpa [he] using hInit
    rw [Function.update_of_ne he]
    exact (hKeep _ ⟨hab,by have := hne; unfold Outside; omega⟩).trans (hHeap a ha hab hal hInit')

theorem OracleWordHeap.store {w bias lower bound : ℕ} {μ ν : ℕ → ℤ}
    {m : ℤ → BitVec w} {z : ℤ} (hHeap : OracleWordHeap bias lower bound μ m)
    (hz : -(bias : ℤ) ≤ z) (word : BitVec w)
    (hWrite : ν (oracleWordAddress bias z) = word.toInt)
    (hKeep : KeptBut μ ν bound (oracleWordAddress bias z) 1) :
    OracleWordHeap bias lower bound ν (Function.update m z word) := by
  intro a ha hb hl
  exact OracleWordTrackedHeap.store (initialized := Set.univ)
    (fun j hj hjb hjl _ => hHeap j hj hjb hjl) hz word hWrite hKeep a ha hb hl (by simp)

theorem oracleWordStore_kept {μ ν : ℕ → ℤ} {lower bound dst : ℕ}
    (hLower : lower ≤ dst) (hBound : dst < bound)
    (hKeep : KeptBut μ ν bound dst 1) : Kept μ ν lower := by
  intro i hi
  exact hKeep i ⟨by omega,by unfold Outside; omega⟩

/-- Read through a signed pointer stored in a virtual heap cell. -/
def oracleLightWordLoadBody : Stmt :=
  .store (v 0) (M (v 2 +' M (v 1)))

/-- Write through a signed pointer stored in a virtual heap cell. -/
def oracleLightWordStoreBody : Stmt :=
  .store (v 2 +' M (v 0)) (M (v 1))

def oracleLightWordOneBody : Stmt :=
  .store (v 0) (k 1)

def oracleLightWordZeroBody : Stmt :=
  .store (v 0) (k 0)

def oracleLightWordBranchBody : Stmt :=
  .ite (M (v 0) <' k 0) (.set 0 (v 1)) (.set 0 (v 2))

private theorem oracleWordStoreFrame {μ : ℕ → ℤ} {dst bound : ℕ} {value : ℤ} :
    KeptBut μ (Function.update μ dst value) bound dst 1 := by
  intro i ⟨_,hi⟩
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

theorem oracleLightWordLoad_meets {lim : Limits} {P : Program}
    {entry d dst cell bias bound : ℕ} {μ : ℕ → ℤ} {address value : ℤ}
    (he : P[entry]? = some oracleLightWordLoadBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) (hCell : cell < bound)
    (ha : -(bias : ℤ) ≤ address) (hAddr : oracleWordAddress bias address < bound)
    (hPointer : μ cell = address)
    (hValue : μ (oracleWordAddress bias address) = value) :
    Meets lim P entry d [dst,cell,bias] μ 12 fun _ out =>
      out dst = value ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordLoadBody
  have ha' := oracleWordAddress_cast ha
  have hav : ((bias : ℤ)+address).toNat = oracleWordAddress bias address := rfl
  have hVal : μ (((bias : ℤ)+address).toNat) = value := hav ▸ hValue
  light_store dst value using hPointer,hVal
  exact ⟨Function.update_self .., oracleWordStoreFrame⟩

theorem oracleLightWordStore_meets {lim : Limits} {P : Program}
    {entry d ptr src bias bound : ℕ} {μ : ℕ → ℤ} {address value : ℤ}
    (he : P[entry]? = some oracleLightWordStoreBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hPtr : ptr < bound) (hSrc : src < bound)
    (ha : -(bias : ℤ) ≤ address) (hAddr : oracleWordAddress bias address < bound)
    (hPointer : μ ptr = address) (hValue : μ src = value) :
    Meets lim P entry d [ptr,src,bias] μ 12 fun _ out =>
      out (oracleWordAddress bias address) = value ∧
        KeptBut μ out bound (oracleWordAddress bias address) 1 := by
  apply Meets.of_body he
  unfold oracleLightWordStoreBody
  have ha' := oracleWordAddress_cast ha
  light_store (oracleWordAddress bias address) value using hPointer,hValue,ha'
  exact ⟨Function.update_self .., oracleWordStoreFrame⟩

theorem oracleLightWordOne_meets {lim : Limits} {P : Program}
    {entry d dst bound : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordOneBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) :
    Meets lim P entry d [dst] μ 3 fun _ out =>
      out dst = 1 ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordOneBody
  light_store dst (1 : ℤ)
  exact ⟨Function.update_self ..,oracleWordStoreFrame⟩

theorem oracleLightWordZero_meets {lim : Limits} {P : Program}
    {entry d dst bound : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordZeroBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) :
    Meets lim P entry d [dst] μ 3 fun _ out =>
      out dst = 0 ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordZeroBody
  light_store dst (0 : ℤ)
  exact ⟨Function.update_self ..,oracleWordStoreFrame⟩

theorem oracleLightWordBranch_meets {lim : Limits} {P : Program}
    {entry d cell jump next : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordBranchBody)
    (hCell : cell < lim.space)
    (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [cell,jump,next] μ 8 fun ret out =>
      ret = (if μ cell < 0 then (jump : ℤ) else next) ∧ out = μ := by
  apply Meets.of_body he
  unfold oracleLightWordBranchBody
  light_if hNeg hPos : μ cell < 0
  · light_set (jump : ℤ)
    exact ⟨by simp [frame,setLocal,hNeg],rfl⟩
  · light_set (next : ℤ)
    exact ⟨by simp [frame,setLocal,hPos],rfl⟩

end APSPResearch

end

/-! ### merged from `OracleLightWordStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam

structure OracleWordProcedures where
  one : ℕ
  arithmetic : Op → ℕ
  load : ℕ
  store : ℕ
  branch : ℕ
  wrap : ℕ
  mod : ℕ
  zero : ℕ

def OracleWordProcedures.Linked (p : OracleWordProcedures) (P : Program) : Prop :=
  P[p.one]? = some oracleLightWordOneBody ∧
  (∀ op, P[p.arithmetic op]? = some (oracleLightWordArithmeticBody p.wrap op)) ∧
  P[p.load]? = some oracleLightWordLoadBody ∧
  P[p.store]? = some oracleLightWordStoreBody ∧
  P[p.branch]? = some oracleLightWordBranchBody ∧
  P[p.wrap]? = some (oracleLightWordWrapBody p.mod) ∧
  P[p.mod]? = some Light.emodBody ∧
  P[p.zero]? = some oracleLightWordZeroBody

def OracleWordAddressValid (bias lower bound : ℕ) (a : ℤ) : Prop :=
  -(bias : ℤ) ≤ a ∧ oracleWordAddress bias a < bound ∧ lower ≤ oracleWordAddress bias a

def oracleWordArithmeticArgs (bias bound w : ℕ) (i j k : ℤ) : List ℤ :=
  [oracleWordAddress bias i,oracleWordAddress bias j,oracleWordAddress bias k,
    ((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),bound]

def OracleWordInstructionSafe {w : ℕ} (bias lower bound V : ℕ) (m : ℤ → BitVec w) :
    EndStatement.Instr → Prop
  | .one i => OracleWordAddressValid bias lower bound i
  | .add i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.add.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .sub i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.sub.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .mul i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.mul.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .load i j => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound (m j).toInt
  | .store i j => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound (m i).toInt
  | .bltz i _ => OracleWordAddressValid bias lower bound i
  | .accept | .reject => False

/-- Decode the procedure and operands of one nonhalting raw instruction.
The boolean marks the only instruction whose procedure returns a PC. -/
def oracleWordInstructionCall (p : OracleWordProcedures) (bias bound w pc : ℕ) :
    EndStatement.Instr → Option (ℕ × List ℤ × Bool)
  | .one i => some (p.one,[oracleWordAddress bias i],false)
  | .add i j k => some (p.arithmetic .add,oracleWordArithmeticArgs bias bound w i j k,false)
  | .sub i j k =>
    if j = k then some (p.zero,[oracleWordAddress bias i],false)
    else some (p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false)
  | .mul i j k => some (p.arithmetic .mul,oracleWordArithmeticArgs bias bound w i j k,false)
  | .load i j => some (p.load,[oracleWordAddress bias i,oracleWordAddress bias j,bias],false)
  | .store i j => some (p.store,[oracleWordAddress bias i,oracleWordAddress bias j,bias],false)
  | .bltz i jump => some (p.branch,[oracleWordAddress bias i,jump,((pc+1 : ℕ) : ℤ)],true)
  | .accept | .reject => none

/-- Raw operands whose existing values must be present before the step. -/
def OracleWordReadsInitialized {w : ℕ} (m : ℤ → BitVec w) (initialized : Set ℤ) :
    EndStatement.Instr → Prop
  | .add _ j k | .mul _ j k => j ∈ initialized ∧ k ∈ initialized
  | .sub _ j k => j = k ∨ (j ∈ initialized ∧ k ∈ initialized)
  | .load _ j => j ∈ initialized ∧ (m j).toInt ∈ initialized
  | .store i j => i ∈ initialized ∧ j ∈ initialized
  | .bltz i _ => i ∈ initialized
  | .one _ | .accept | .reject => True

/-- A write initializes the destination even if its old value was absent. -/
def oracleWordInitializedAfter {w : ℕ} (m : ℤ → BitVec w) (initialized : Set ℤ) :
    EndStatement.Instr → Set ℤ
  | .one i | .add i _ _ | .sub i _ _ | .mul i _ _ | .load i _ => insert i initialized
  | .store i _ => insert (m i).toInt initialized
  | .bltz .. | .accept | .reject => initialized

private theorem oracleWordArithmeticTransition {lim : Limits} {P : Program}
    {entry pWrap pMod d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {i j k : ℤ} {initialized : Set ℤ} (op : Op)
    (he : P[entry]? = some (oracleLightWordArithmeticBody pWrap op))
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some Light.emodBody)
    (hd : d+1 < lim.depth) (hw : 0 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ m)
    (hRead : j ∈ initialized ∧ k ∈ initialized)
    (hi : OracleWordAddressValid bias lower bound i) (hj : OracleWordAddressValid bias lower bound j)
    (hk : OracleWordAddressValid bias lower bound k) (hV : |op.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)) :
    Meets lim P entry d (oracleWordArithmeticArgs bias bound w i j k) μ (43*(w+1)+104)
      (fun _ out => OracleWordTrackedHeap bias lower bound (insert i initialized) out (Function.update m i (oracleWordArithmetic op (m j) (m k))) ∧
        Kept μ out lower) := by
  apply (oracleLightWordArithmetic_meets (μ := μ) op (m j) (m k) he hWrap hm hd hw hpre hi.2.1 hj.2.1 hk.2.1
    (hHeap j hj.1 hj.2.1 hj.2.2 hRead.1) (hHeap k hk.1 hk.2.1 hk.2.2 hRead.2) hV).mono (oracleLightWordArithmeticTime_le op hw _ _)
  rintro _ out ⟨hWrite,hKeep⟩
  exact ⟨hHeap.store hi.1 _ hWrite hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep⟩

/-- A decoded Light call implements one step of the raw semantics and
re-establishes the signed heap relation on every address in the arena. -/
theorem oracleWordTrackedInstructionStep_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : Cfg w} {initialized : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+1 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hOne : 1 ≤ lim.word) (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ entry args isBranch next,
      oracleWordInstructionCall p bias bound w c.pc (raw.getD c.pc .reject) =
        some (entry,args,isBranch) ∧ step raw c = .inl next ∧
      Meets lim P entry d args μ (43*(w+1)+104) (fun ret out =>
        OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out next.mem ∧
        Kept μ out lower ∧
          (if isBranch then ret = (next.pc : ℤ) else next.pc = c.pc+1)) := by
  obtain ⟨hOneEntry,hArith,hLoad,hStore,hBranch,hWrap,hMod,hZeroEntry⟩ := hLink
  have hBound : bound ≤ lim.space := hpre.free.trans' (Nat.le_add_right ..)
  cases hI : raw.getD c.pc .reject with
  | accept | reject => simp only [hI,OracleWordInstructionSafe] at hSafe
  | one i =>
    have hi : OracleWordAddressValid bias lower bound i := by
      simpa only [hI,OracleWordInstructionSafe] using hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i 1⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordOne_meets (μ := μ) hOneEntry hpre.space hBound hi.2.1).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hi.1 1 (by simpa [BitVec.toInt_one hw] using hWrite) hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
  | add i j k | mul i j k =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hk,hV⟩ := hSafe
    let op : Op := match raw.getD c.pc .reject with
      | .sub .. => .sub
      | .mul .. => .mul
      | _ => .add
    have hV' : |op.eval (c.mem j).toInt (c.mem k).toInt| ≤ (V : ℤ) := by
      dsimp only [op]
      rw [hI]
      exact hV
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i (oracleWordArithmetic op (c.mem j) (c.mem k))⟩,rfl,?_,?_⟩
    · simp only [step,hI,op,oracleWordArithmetic,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    have h := oracleWordArithmeticTransition op (hArith op) hWrap hMod hd (by omega) hpre hHeap hRead hi hj hk hV'
    simp only [op,hI] at h
    apply h.mono le_rfl
    rintro _ out ⟨h,hKeep⟩
    exact ⟨by simpa only [op,hI,oracleWordInitializedAfter] using h,hKeep,rfl⟩
  | sub i j k =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    obtain ⟨hi,hj,hk,hV⟩ := hSafe
    by_cases he : j = k
    · subst k
      refine ⟨p.zero,[oracleWordAddress bias i],false,⟨c.pc+1,Function.update c.mem i 0⟩,
        by simp [oracleWordInstructionCall],?_,?_⟩
      · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
        funext z
        rw [Function.update_apply,BitVec.sub_self]
        rfl
      apply (oracleLightWordZero_meets (μ := μ) hZeroEntry hpre.space hBound hi.2.1).mono (by omega)
      rintro _ out ⟨hWrite,hKeep⟩
      exact ⟨hHeap.store hi.1 0 (by simpa using hWrite) hKeep,
        oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
    · have hRead' : j ∈ initialized ∧ k ∈ initialized := by
        simpa only [hI,OracleWordReadsInitialized,he,false_or] using hRead
      refine ⟨p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false,
        ⟨c.pc+1,Function.update c.mem i (oracleWordArithmetic .sub (c.mem j) (c.mem k))⟩,
        by simp [oracleWordInstructionCall,he],?_,?_⟩
      · simp only [step,hI,oracleWordArithmetic,Sum.inl.injEq,Cfg.mk.injEq,true_and]
        funext z
        rw [Function.update_apply]
      have h := oracleWordArithmeticTransition .sub (hArith .sub) hWrap hMod hd
        (by omega) hpre hHeap hRead' hi hj hk hV
      exact h.mono le_rfl (fun _ _ ⟨hOut,hKeep⟩ => ⟨hOut,hKeep,rfl⟩)
  | load i j =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hPtr⟩ := hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i (c.mem (c.mem j).toInt)⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordLoad_meets hLoad hpre.space hBound hi.2.1 hj.2.1 hPtr.1 hPtr.2.1
      (hHeap j hj.1 hj.2.1 hj.2.2 hRead.1) (hHeap _ hPtr.1 hPtr.2.1 hPtr.2.2 hRead.2)).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hi.1 _ hWrite hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
  | store i j =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hPtr⟩ := hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem (c.mem i).toInt (c.mem j)⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordStore_meets hStore hpre.space hBound hi.2.1 hj.2.1 hPtr.1 hPtr.2.1
      (hHeap i hi.1 hi.2.1 hi.2.2 hRead.1) (hHeap j hj.1 hj.2.1 hj.2.2 hRead.2)).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hPtr.1 _ hWrite hKeep,oracleWordStore_kept hPtr.2.2 hPtr.2.1 hKeep,rfl⟩
  | bltz i jump =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hi : OracleWordAddressValid bias lower bound i := by
      simpa only [hI,OracleWordInstructionSafe] using hSafe
    refine ⟨_,_,_,⟨if (c.mem i).toInt < 0 then jump else c.pc+1,c.mem⟩,rfl,?_,?_⟩
    · simp only [step,hI]
    apply (oracleLightWordBranch_meets (μ := μ) hBranch (hi.2.1.trans_le hBound) hOne).mono (by omega)
    rintro ret _ ⟨hRet,rfl⟩
    refine ⟨hHeap,fun _ _ => rfl,?_⟩
    rw [hRet,hHeap i hi.1 hi.2.1 hi.2.2 hRead]
    change (if (c.mem i).toInt < 0 then (jump : ℤ) else (c.pc+1 : ℕ)) =
      ((if (c.mem i).toInt < 0 then jump else c.pc+1 : ℕ) : ℤ)
    by_cases ht : (c.mem i).toInt < 0 <;> simp only [ht,ite_true,ite_false]

/-- The full-heap invariant is the special case where every address
is initialized. -/
theorem oracleWordInstructionStep_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : Cfg w}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+1 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hOne : 1 ≤ lim.word) (hHeap : OracleWordHeap bias lower bound μ c.mem)
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ entry args isBranch next,
      oracleWordInstructionCall p bias bound w c.pc (raw.getD c.pc .reject) =
        some (entry,args,isBranch) ∧ step raw c = .inl next ∧
      Meets lim P entry d args μ (43*(w+1)+104) (fun ret out =>
        OracleWordHeap bias lower bound out next.mem ∧ Kept μ out lower ∧
          (if isBranch then ret = (next.pc : ℤ) else next.pc = c.pc+1)) := by
  have hReads : OracleWordReadsInitialized c.mem Set.univ (raw.getD c.pc .reject) := by
    cases raw.getD c.pc .reject <;> simp [OracleWordReadsInitialized]
  obtain ⟨e,args,b,next,hc,hs,hr⟩ :=
    oracleWordTrackedInstructionStep_meets p hLink hd hw hpre hOne
      (fun z hz hb hl _ => hHeap z hz hb hl) hReads hSafe
  refine ⟨e,args,b,next,hc,hs,hr.mono le_rfl ?_⟩
  rintro _ _ ⟨hh,hk,hj⟩
  refine ⟨fun z hz hb hl => hh z hz hb hl ?_,hk,hj⟩
  cases raw.getD c.pc .reject <;> simp [oracleWordInitializedAfter]

end APSPResearch

end

/-! ### merged from `OracleLightWordDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Select a statement from a fixed instruction table by the value of
local zero. Each unsuccessful test leaves the machine state unchanged. -/
def oracleLightWordDispatch (base : ℕ) : List Stmt → Stmt
  | [] => .skip
  | handler :: rest =>
      .ite (.eq (v 0) (k base)) handler (oracleLightWordDispatch (base+1) rest)

theorem oracleLightWordDispatch_ends {lim : Limits} {P : Program} {d T : ℕ}
    {state : State} {Q : State → Prop} (handlers : List Stmt) {base pc : ℕ}
    (hpc : state.loc 0 = (pc : ℤ)) (hbase : base ≤ pc)
    (hIndex : pc < base+handlers.length)
    (hWord : ((base+handlers.length : ℕ) : ℤ) ≤ lim.word)
    (hHandler : Ends lim P d (handlers.getD (pc-base) .skip) state T Q) :
    Ends lim P d (oracleLightWordDispatch base handlers) state (T+4*handlers.length) Q := by
  induction handlers generalizing base with
  | nil => simp at hIndex; omega
  | cons handler rest ih =>
    rw [oracleLightWordDispatch]
    have hSafe : (Cond.eq (v 0) (k base)).Safe lim state := by
      change True ∧ (base : ℤ) ≤ lim.word
      push_cast at hWord
      exact ⟨trivial,by omega⟩
    refine Ends.ite (T+4*rest.length) hSafe ?_ ?_ (by
      change 4+(T+4*rest.length) ≤ T+4*(rest.length+1)
      omega)
    · intro ht
      change state.loc 0 = (base : ℤ) at ht
      rw [hpc] at ht
      have hp : pc = base := by exact_mod_cast ht
      subst pc
      have h := hHandler
      simp only [Nat.sub_self,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some] at h
      exact h.mono (by omega) (fun _ h => h)
    · intro hf
      change ¬ state.loc 0 = (base : ℤ) at hf
      rw [hpc] at hf
      have hNext : base+1 ≤ pc := by omega
      have hOffset : pc-base = (pc-(base+1))+1 := by omega
      have hTail : Ends lim P d (rest.getD (pc-(base+1)) .skip) state T Q := by
        rw [hOffset] at hHandler
        exact hHandler
      exact ih hNext (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hIndex)
        (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hWord) hTail

/-- The handler locals contain the program counter, heap bias, scratch
boundary, signed half range, and modulus, in that order. -/
def oracleLightWordHandlerLocals (pc bias bound w : ℕ) : List ℤ :=
  [pc,bias,bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ)]

def oracleLightWordAddressExpr (z : ℤ) : Expr :=
  if 0 ≤ z then v 1 +' k z.natAbs else v 1 -' k z.natAbs

private theorem oracleLightWordAddressExpr_correct {lim : Limits} {μ : ℕ → ℤ}
    {pc bias lower bound w : ℕ} {z : ℤ}
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hz : OracleWordAddressValid bias lower bound z) :
    let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
    (oracleLightWordAddressExpr z).Safe lim σ ∧
      (oracleLightWordAddressExpr z).val σ = (oracleWordAddress bias z : ℤ) := by
  intro σ
  obtain ⟨hz₁,hz₂,_⟩ := hz
  have hAddr := oracleWordAddress_cast hz₁
  have hAddrWord : (oracleWordAddress bias z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz₂.le).trans hBound
  have hBiasVal : (v 1).val σ = (bias : ℤ) := rfl
  have hAddr0 : 0 ≤ (bias : ℤ)+z := by omega
  have hNatAbs := Int.natCast_natAbs z
  by_cases hSign : 0 ≤ z
  · rw [oracleLightWordAddressExpr,if_pos hSign]
    change (True ∧ (z.natAbs : ℤ) ≤ lim.word ∧
      |(v 1).val σ+(z.natAbs : ℤ)| ≤ lim.word) ∧
      (v 1).val σ+(z.natAbs : ℤ) = (oracleWordAddress bias z : ℤ)
    rw [hBiasVal,hNatAbs,abs_of_nonneg hSign,abs_of_nonneg hAddr0]
    exact ⟨⟨trivial,by omega,by omega⟩,hAddr.symm⟩
  · rw [oracleLightWordAddressExpr,if_neg hSign]
    change (True ∧ (z.natAbs : ℤ) ≤ lim.word ∧
      |(v 1).val σ-(z.natAbs : ℤ)| ≤ lim.word) ∧
      (v 1).val σ-(z.natAbs : ℤ) = (oracleWordAddress bias z : ℤ)
    rw [hBiasVal,hNatAbs,abs_of_neg (by omega : z < 0),sub_neg_eq_add,abs_of_nonneg hAddr0]
    exact ⟨⟨trivial,by omega,by omega⟩,hAddr.symm⟩

def oracleLightWordArithmeticExprs (i j k : ℤ) : List Expr :=
  [oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,oracleLightWordAddressExpr k,
    v 3,v 4,v 2]

/-- Emit the call operands as Light expressions. The bias and word
width remain runtime parameters of the generated program. -/
def oracleLightWordInstructionExprs (p : OracleWordProcedures) :
    EndStatement.Instr → Option (ℕ × List Expr × Bool)
  | .one i => some (p.one,[oracleLightWordAddressExpr i],false)
  | .add i j k => some (p.arithmetic .add,oracleLightWordArithmeticExprs i j k,false)
  | .sub i j k =>
    if j = k then some (p.zero,[oracleLightWordAddressExpr i],false)
    else some (p.arithmetic .sub,oracleLightWordArithmeticExprs i j k,false)
  | .mul i j k => some (p.arithmetic .mul,oracleLightWordArithmeticExprs i j k,false)
  | .load i j => some (p.load,[oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1],false)
  | .store i j => some (p.store,[oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1],false)
  | .bltz i jump => some (p.branch,[oracleLightWordAddressExpr i,k jump,v 0 +' k 1],true)
  | .accept | .reject => none

theorem oracleLightWordInstructionExprs_correct {lim : Limits} {μ : ℕ → ℤ}
    {pc bias lower bound w V entry : ℕ} {m : ℤ → BitVec w}
    {isBranch : Bool} {vals : List ℤ} {instr : EndStatement.Instr}
    (p : OracleWordProcedures)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hPC : ((pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, instr = .bltz i target → (target : ℤ) ≤ lim.word)
    (hSafe : OracleWordInstructionSafe bias lower bound V m instr)
    (hCall : oracleWordInstructionCall p bias bound w pc instr = some (entry,vals,isBranch)) :
    ∃ args, oracleLightWordInstructionExprs p instr = some (entry,args,isBranch) ∧
      let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
      (∀ e ∈ args, e.Safe lim σ) ∧ args.map (·.val σ) = vals := by
  let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
  have addr (z : ℤ) (hz : OracleWordAddressValid bias lower bound z) :
      (oracleLightWordAddressExpr z).Safe lim σ ∧
        (oracleLightWordAddressExpr z).val σ = (oracleWordAddress bias z : ℤ) :=
    oracleLightWordAddressExpr_correct hBias hBound hz
  cases instr with
  | accept | reject => cases hCall
  | one i =>
    cases hCall
    have hi := addr i hSafe
    exact ⟨_,rfl,by simpa only [List.mem_singleton,forall_eq] using hi.1,by
      change [(oracleLightWordAddressExpr i).val σ] = _
      rw [hi.2]⟩
  | add i j k | mul i j k =>
    cases hCall
    obtain ⟨hi,hj,hk,_⟩ := hSafe
    have i' := addr i hi
    have j' := addr j hj
    have k' := addr k hk
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [oracleLightWordArithmeticExprs,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl
      · exact i'.1
      · exact j'.1
      · exact k'.1
      · trivial
      · trivial
      · trivial
    · change (oracleLightWordArithmeticExprs i j k).map (·.val σ) = _
      simp only [oracleLightWordArithmeticExprs,oracleWordArithmeticArgs,List.map_cons,List.map_nil,
        i'.2,j'.2,k'.2]
      rfl
  | sub i j k =>
    by_cases h : j = k
    · simp only [oracleWordInstructionCall,h,if_true] at hCall
      obtain ⟨⟩ := hCall
      have hi := addr i hSafe.1
      exact ⟨[oracleLightWordAddressExpr i],by simp [oracleLightWordInstructionExprs,h],
        by simpa only [List.mem_singleton,forall_eq] using hi.1,by
          change [(oracleLightWordAddressExpr i).val σ] = _
          rw [hi.2]⟩
    · simp only [oracleWordInstructionCall,h,if_false] at hCall
      obtain ⟨⟩ := hCall
      obtain ⟨hi,hj,hk,_⟩ := hSafe
      have i' := addr i hi
      have j' := addr j hj
      have k' := addr k hk
      refine ⟨oracleLightWordArithmeticExprs i j k,by simp [oracleLightWordInstructionExprs,h],?_,?_⟩
      · intro e he
        simp only [oracleLightWordArithmeticExprs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl
        · exact i'.1
        · exact j'.1
        · exact k'.1
        · trivial
        · trivial
        · trivial
      · change (oracleLightWordArithmeticExprs i j k).map (·.val σ) = _
        simp only [oracleLightWordArithmeticExprs,oracleWordArithmeticArgs,List.map_cons,List.map_nil,
          i'.2,j'.2,k'.2]
        rfl
  | load i j | store i j =>
    cases hCall
    obtain ⟨hi,hj,_⟩ := hSafe
    have i' := addr i hi
    have j' := addr j hj
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact i'.1
      · exact j'.1
      · trivial
    · change [oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1].map (·.val σ) = _
      simp only [List.map_cons,List.map_nil,i'.2,j'.2]
      rfl
  | bltz i jump =>
    cases hCall
    have hi := addr i hSafe
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact hi.1
      · exact hJump i jump rfl
      · change True ∧ (1 : ℤ) ≤ lim.word ∧ |(pc : ℤ)+1| ≤ lim.word
        push_cast at hPC
        exact ⟨trivial,by omega,by rwa [abs_of_nonneg (by positivity)]⟩
    · change [oracleLightWordAddressExpr i,k jump,v 0 +' k 1].map (·.val σ) = _
      simp only [List.map_cons,List.map_nil,hi.2]
      exact congrArg (fun x : ℤ => [(oracleWordAddress bias i : ℤ),jump,x])
        (Int.natCast_add pc 1).symm

def oracleLightWordHandler (p : OracleWordProcedures) (instr : EndStatement.Instr) : Stmt :=
  match oracleLightWordInstructionExprs p instr with
  | none => .skip
  | some (entry,args,isBranch) =>
    .call entry args 5 ;; .set 0 (if isBranch then v 5 else v 0 +' k 1)

private theorem oracleLightWordInstructionExprs_cost {p : OracleWordProcedures}
    {instr : EndStatement.Instr} {entry : ℕ} {args : List Expr} {flag : Bool}
    (he : oracleLightWordInstructionExprs p instr = some (entry,args,flag)) :
    (args.map Expr.cost).sum ≤ 15 := by
  have ha (i : ℤ) : (oracleLightWordAddressExpr i).cost = 3 := by
    unfold oracleLightWordAddressExpr
    split <;> rfl
  cases instr
  case sub i j k =>
    by_cases h : j = k
    · simp only [oracleLightWordInstructionExprs,if_pos h] at he
      cases he
      simp [ha,Expr.cost]
    · simp only [oracleLightWordInstructionExprs,if_neg h] at he
      cases he
      simp [oracleLightWordArithmeticExprs,ha,Expr.cost]
  all_goals
    cases he <;> simp [oracleLightWordArithmeticExprs,ha,Expr.cost]

theorem oracleLightWordTrackedHandler_ends {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : ThreeSumApsp.WordRam.Cfg w} {initialized : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+2 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ next, ThreeSumApsp.WordRam.step raw c = .inl next ∧
      Ends lim P d (oracleLightWordHandler p (raw.getD c.pc .reject))
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ (43*(w+1)+129)
      (fun out => OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out.mem next.mem ∧ Kept μ out.mem lower ∧
        ∃ tmp : ℤ, out.loc = frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [tmp])) := by
  have hOne : 1 ≤ lim.word := by push_cast at hPC; omega
  have hBound : (bound : ℤ) ≤ lim.word := by
    have h := hpre.free
    exact (Int.ofNat_le.mpr (by omega)).trans hpre.space
  obtain ⟨entry,vals,flag,next,hCall,hStep,hMeets⟩ :=
    oracleWordTrackedInstructionStep_meets (d := d+1) p hLink hd hw hpre hOne hHeap hRead hSafe
  obtain ⟨args,hExpr,hReady⟩ :=
    oracleLightWordInstructionExprs_correct p hBias hBound hPC hJump hSafe hCall
  have hCost := oracleLightWordInstructionExprs_cost hExpr
  refine ⟨next,hStep,?_⟩
  rw [oracleLightWordHandler,hExpr]
  simp only
  refine Ends.callToThen hMeets ?_ hReady (by omega) (by omega)
  rintro ret mem ⟨hMem,hKeep,hNext⟩
  cases flag
  · simp only [Bool.false_eq_true,ite_false] at hNext ⊢
    light_set ((c.pc : ℤ)+1) using oracleLightWordHandlerLocals
    refine ⟨hMem,hKeep,ret,?_⟩
    rw [hNext]
    simp [oracleLightWordHandlerLocals,setLocal]
  · simp only [ite_true] at hNext ⊢
    light_set ret using oracleLightWordHandlerLocals
    exact ⟨hMem,hKeep,ret,by simp [oracleLightWordHandlerLocals,setLocal,hNext]⟩

def oracleLightWordDispatchBody (p : OracleWordProcedures) (raw : List EndStatement.Instr) : Stmt :=
  oracleLightWordDispatch 0 (raw.map (oracleLightWordHandler p))

/-- The generated dispatcher runs the selected handler, with the cost
of the fixed dispatch table charged explicitly. -/
theorem oracleLightWordTrackedDispatchBody_ends {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {d w V bias lower bound : ℕ} {μ : ℕ → ℤ}
    {c : ThreeSumApsp.WordRam.Cfg w} {initialized : Set ℤ} (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+2 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hIdx : c.pc < raw.length)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ next, ThreeSumApsp.WordRam.step raw c = .inl next ∧
      Ends lim P d (oracleLightWordDispatchBody p raw)
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩
        (43*(w+1)+129+4*raw.length) (fun out =>
          OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out.mem next.mem ∧ Kept μ out.mem lower ∧
            ∃ tmp : ℤ, out.loc = frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [tmp])) := by
  have hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.succ_le_of_lt hIdx)).trans hCode
  obtain ⟨next,hStep,hEnds⟩ := oracleLightWordTrackedHandler_ends p hLink hd hw hpre hBias hPC hJump hHeap hRead hSafe
  refine ⟨next,hStep,?_⟩
  unfold oracleLightWordDispatchBody
  have hMap : (raw.map (oracleLightWordHandler p)).getD (c.pc-0) .skip =
      oracleLightWordHandler p (raw.getD c.pc .reject) := by
    simp only [Nat.sub_zero,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hIdx,
      Option.map_some,Option.getD_some]
  simpa only [List.length_map] using
    oracleLightWordDispatch_ends (raw.map (oracleLightWordHandler p)) (base := 0) (pc := c.pc)
      rfl (Nat.zero_le _) (by simpa only [List.length_map,Nat.zero_add] using hIdx)
      (by simpa only [List.length_map,Nat.zero_add] using hCode) (hMap ▸ hEnds)

theorem oracleLightWordDispatchBody_ends {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {d w V bias lower bound : ℕ} {μ : ℕ → ℤ}
    {c : ThreeSumApsp.WordRam.Cfg w} (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+2 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hIdx : c.pc < raw.length)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordHeap bias lower bound μ c.mem)
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ next, ThreeSumApsp.WordRam.step raw c = .inl next ∧
      Ends lim P d (oracleLightWordDispatchBody p raw)
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩
        (43*(w+1)+129+4*raw.length) (fun out =>
          OracleWordHeap bias lower bound out.mem next.mem ∧ Kept μ out.mem lower ∧
            ∃ tmp : ℤ, out.loc = frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [tmp])) := by
  have hReads : OracleWordReadsInitialized c.mem Set.univ (raw.getD c.pc .reject) := by
    cases raw.getD c.pc .reject <;> simp [OracleWordReadsInitialized]
  obtain ⟨next, hs, hr⟩ :=
    oracleLightWordTrackedDispatchBody_ends p hLink hd hw hpre hBias hCode hIdx hJump
      (fun z hz hb hl _ => hHeap z hz hb hl) hReads hSafe
  refine ⟨next,hs,hr.mono le_rfl ?_⟩
  rintro _ ⟨hh,hk,hj⟩
  refine ⟨fun z hz hb hl => hh z hz hb hl ?_,hk,hj⟩
  cases raw.getD c.pc .reject <;> simp [oracleWordInitializedAfter]

end APSPResearch

end

/-! ### merged from `OracleLightWordRunner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam

/-- Raw steps whose instruction reads, writes, and arithmetic all fit
the virtual arena. -/
def OracleWordSafeTrace {w : ℕ} (raw : List EndStatement.Instr) (bias lower bound V : ℕ) :
    ℕ → Cfg w → Cfg w → Prop
  | 0, c, last => c = last
  | n+1, c, last =>
      c.pc < raw.length ∧
      OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject) ∧
      ∃ next, step raw c = .inl next ∧ OracleWordSafeTrace raw bias lower bound V n next last

theorem OracleWordSafeTrace.steps {w : ℕ} {raw : List EndStatement.Instr}
    {bias lower bound V n : ℕ} {first last : Cfg w}
    (h : OracleWordSafeTrace raw bias lower bound V n first last) : Steps raw n first last := by
  induction n generalizing first with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,_,next,hs,ht⟩ := h
    exact ⟨next,hs,ih ht⟩

/-- Upgrade a raw execution proof with a safety invariant. The caller
can authenticate the arena once and propagate its invariant at steps. -/
theorem OracleWordSafeTrace.of_steps {w : ℕ} {raw : List EndStatement.Instr}
    {bias lower bound V n : ℕ} {first last : Cfg w} (hSteps : Steps raw n first last)
    (I : Cfg w → Prop) (hFirst : I first)
    (hStep : ∀ c next, I c → step raw c = .inl next →
      c.pc < raw.length ∧
        OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject) ∧ I next) :
    OracleWordSafeTrace raw bias lower bound V n first last := by
  induction n generalizing first with
  | zero => exact hSteps
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := hSteps
    obtain ⟨hp,hSafe,hNext⟩ := hStep first next hFirst hs
    exact ⟨hp,hSafe,next,hs,ih ht hNext⟩

/-- Addresses that occur literally in a raw instruction. Indirect
addresses are supplied by signed words at runtime. -/
def oracleWordLiteralAddresses : EndStatement.Instr → List ℤ
  | .one i | .bltz i _ => [i]
  | .load i j | .store i j => [i,j]
  | .add i j k | .sub i j k | .mul i j k => [i,j,k]
  | .accept | .reject => []

/-- A virtual arena containing the entire signed address range needs
only a static check of literal operands to certify raw execution. -/
theorem OracleWordSafeTrace.of_static {w : ℕ} {raw : List EndStatement.Instr}
    {bias lower bound V n : ℕ} {first last : Cfg w}
    (hw : 0 < w) (hBias : lower+2^(w-1) ≤ bias) (hBound : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias lower bound a)
    (hSteps : Steps raw n first last) :
    OracleWordSafeTrace raw bias lower bound V n first last := by
  have validPointer (v : BitVec w) : OracleWordAddressValid bias lower bound v.toInt := by
    have hLo := BitVec.le_toInt v
    have hHi := BitVec.toInt_lt (x := v)
    have hBias' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by exact_mod_cast hBias
    have hBound' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by exact_mod_cast hBound
    have h : -(bias : ℤ) ≤ v.toInt := by omega
    have hAddr := oracleWordAddress_cast h
    refine ⟨h,?_,?_⟩
    · exact Int.ofNat_lt.mp (by omega)
    · exact Int.ofNat_le.mp (by omega)
  have validCalc (op : Op) (a b : BitVec w) :
      |op.eval a.toInt b.toInt| ≤ (V : ℤ) :=
    (oracleWordArithmetic_abs_le op hw a b).trans (by exact_mod_cast hV)
  apply OracleWordSafeTrace.of_steps hSteps (fun _ => True) trivial
  intro c next _ hs
  have hPC : c.pc < raw.length := by
    by_contra! hn
    have hn' := List.getElem?_eq_none (l := raw) (i := c.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hn'] at hs
  have hMem : raw.getD c.pc .reject ∈ raw := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
    exact List.getElem_mem _
  refine ⟨hPC,?_,trivial⟩
  have hL := hLiteral _ hMem
  cases he : raw.getD c.pc .reject with
  | one i | bltz i _ =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact hL i (by simp)
  | load i j | store i j =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact ⟨hL i (by simp),hL j (by simp),validPointer _⟩
  | add i j k | sub i j k | mul i j k =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact ⟨hL i (by simp),hL j (by simp),hL k (by simp),validCalc _ _ _⟩
  | accept | reject =>
    simp only [step,he] at hs
    cases hs

/-- Run exactly the supplied number of steps. Locals zero through four
are the dispatcher inputs and local five is the remaining step count. -/
def oracleLightWordRunnerBody (pDispatch : ℕ) : Stmt :=
  .while (k 0 <' v 5)
    (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0 ;;
      .set 5 (v 5 -' k 1))

def oracleLightWordRunnerTime (w codeLength steps : ℕ) : ℕ :=
  steps*(43*(w+1)+149+4*codeLength)+4

theorem oracleLightWordRunner_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {entry pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordRunnerBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hCount : (n : ℤ) ≤ lim.word)
    (hHeap : OracleWordHeap bias lower bound μ first.mem)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(n : ℤ)]) μ
      (oracleLightWordRunnerTime w raw.length n)
      (fun ret out => ret = (last.pc : ℤ) ∧ OracleWordHeap bias lower bound out last.mem ∧ Kept μ out lower) := by
  apply Meets.of_body hEntry
  induction n generalizing μ first with
  | zero =>
    obtain rfl : first = last := hTrace
    unfold oracleLightWordRunnerBody oracleLightWordRunnerTime
    exact Ends.whileDone (by light_side [oracleLightWordHandlerLocals])
      (by simp [Cond.Holds,oracleLightWordHandlerLocals,frame]) ⟨rfl,hHeap,fun _ _ => rfl⟩
      (by simp [Cond.cost,Expr.cost])
  | succ n ih =>
    obtain ⟨hPC,hSafe,next,hStep,hRest⟩ := hTrace
    have hJump' i target (hh : raw.getD first.pc .reject = .bltz i target) : (target : ℤ) ≤ lim.word := by
      apply hJump i target
      rw [← hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨result,hRaw,hRun⟩ :=
      oracleLightWordDispatchBody_ends (d := d+1) p hLink hd hw hpre hBias hCode hPC hJump' hHeap hSafe
    have heq : result = next := Sum.inl.inj (hRaw.symm.trans hStep)
    subst result
    let tick := 43*(w+1)+129+4*raw.length
    have hCall : Meets lim P pDispatch (d+1) (oracleLightWordHandlerLocals first.pc bias bound w) μ tick
        (fun ret out => ret = (next.pc : ℤ) ∧ OracleWordHeap bias lower bound out next.mem ∧ Kept μ out lower) := by
      apply Meets.of_body hDispatch
      exact hRun.mono le_rfl (by
        rintro out ⟨h,hKeep,tmp,hLoc⟩
        exact ⟨by rw [hLoc]; rfl,h,hKeep⟩)
    have hn : (n : ℤ) ≤ lim.word := by push_cast at hCount; omega
    unfold oracleLightWordRunnerBody oracleLightWordRunnerTime
    refine Ends.whileStep (tick+16) (oracleLightWordRunnerTime w raw.length n)
      (by light_side [oracleLightWordHandlerLocals])
      (by simp [Cond.Holds,oracleLightWordHandlerLocals,frame]) ?_ ?_
    · light_call hCall using oracleLightWordHandlerLocals with ret mem ⟨hRet,hKeep,hFrame⟩
      light_set (n : ℤ) using oracleLightWordHandlerLocals
      have hRunRest := ih (μ := mem) (first := next) hn hKeep hRest
      have hFramed := hRunRest.mono (Q' := fun σ => σ.loc 0 = (last.pc : ℤ) ∧
        OracleWordHeap bias lower bound σ.mem last.mem ∧ Kept μ σ.mem lower)
        le_rfl (fun _ h => ⟨h.1,h.2.1,hFrame.trans h.2.2⟩)
      simpa [oracleLightWordRunnerBody,oracleLightWordHandlerLocals,setLocal,hRet] using hFramed
    · dsimp [tick,Cond.cost,Expr.cost,oracleLightWordRunnerTime]
      rw [show (n+1)*(43*(w+1)+149+4*raw.length) =
        n*(43*(w+1)+149+4*raw.length)+(43*(w+1)+149+4*raw.length) from Nat.succ_mul ..]
      omega

/-- Run until the designated exit PC. The endpoint must lie beyond
every PC executed during the segment. -/
def oracleLightWordUntilBody (pDispatch : ℕ) : Stmt :=
  .while (v 0 <' v 5) (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0)

def oracleLightWordUntilTime (w codeLength steps : ℕ) : ℕ :=
  steps*(43*(w+1)+143+4*codeLength)+4

def OracleWordBeforeExit {w : ℕ} (raw : List EndStatement.Instr) (exit : ℕ) :
    ℕ → Cfg w → Prop
  | 0, _ => True
  | n+1, c => c.pc < exit ∧ ∀ next, step raw c = .inl next → OracleWordBeforeExit raw exit n next

theorem OracleWordBeforeExit.of_steps {w : ℕ} {raw : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} (hExit : raw.length ≤ last.pc)
    (hSteps : Steps raw n first last) : OracleWordBeforeExit raw last.pc n first := by
  induction n generalizing first with
  | zero => trivial
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := hSteps
    have hp : first.pc < raw.length := by
      by_contra! hn
      have hNone := List.getElem?_eq_none (l := raw) (i := first.pc) hn
      simp [step,List.getD_eq_getElem?_getD,hNone] at hs
    refine ⟨hp.trans_le hExit,?_⟩
    intro next' hNext
    have he : next' = next := Sum.inl.inj (hNext.symm.trans hs)
    exact he ▸ ih ht

/-- Every raw read must come from the known input or a preceding write.
The tracked set is proof data and is never materialized by the runner. -/
def OracleWordInitializationTrace {w : ℕ} (raw : List EndStatement.Instr) :
    ℕ → Cfg w → Set ℤ → Set ℤ → Prop
  | 0, _, initialized, final => initialized = final
  | n+1, c, initialized, final =>
      OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject) ∧
      ∀ next, step raw c = .inl next →
        OracleWordInitializationTrace raw n next
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) final

theorem OracleWordInitializationTrace.univ {w : ℕ} (raw : List EndStatement.Instr)
    (n : ℕ) (c : Cfg w) : OracleWordInitializationTrace raw n c Set.univ Set.univ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    refine ⟨?_,fun next _ => ?_⟩
    · cases raw.getD c.pc .reject <;> simp [OracleWordReadsInitialized]
    · have h : oracleWordInitializedAfter c.mem Set.univ (raw.getD c.pc .reject) = Set.univ := by
        cases raw.getD c.pc .reject <;> simp [oracleWordInitializedAfter]
      rw [h]
      exact ih next

/-- Separately verified producer and consumer traces can be joined at
their shared intermediate memory and initialized address set. -/
theorem OracleWordInitializationTrace.trans {w : ℕ} {raw : List EndStatement.Instr}
    {n k : ℕ} {first mid : Cfg w} {initial middle final : Set ℤ}
    (hSteps : Steps raw n first mid)
    (hFirst : OracleWordInitializationTrace raw n first initial middle)
    (hSecond : OracleWordInitializationTrace raw k mid middle final) :
    OracleWordInitializationTrace raw (n+k) first initial final := by
  induction n generalizing first initial with
  | zero =>
    obtain rfl : first = mid := hSteps
    obtain rfl : initial = middle := hFirst
    simpa using hSecond
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨next,hStep,hRest⟩ := hSteps
    obtain ⟨hRead,hInit⟩ := hFirst
    refine ⟨hRead,fun c hc => ?_⟩
    obtain rfl : c = next := Sum.inl.inj (hc.symm.trans hStep)
    exact ih hRest (hInit _ hStep)

theorem oracleLightWordTrackedUntil_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {entry pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w} {initialized final : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ first.mem)
    (hInit : OracleWordInitializationTrace raw n first initialized final)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last)
    (hBefore : OracleWordBeforeExit raw last.pc n first) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]) μ
      (oracleLightWordUntilTime w raw.length n)
      (fun ret out => ret = (last.pc : ℤ) ∧ OracleWordTrackedHeap bias lower bound final out last.mem ∧ Kept μ out lower) := by
  apply Meets.of_body hEntry
  induction n generalizing μ first initialized with
  | zero =>
    obtain rfl : first = last := hTrace
    obtain rfl : initialized = final := hInit
    unfold oracleLightWordUntilBody oracleLightWordUntilTime
    exact Ends.whileDone (by light_side [oracleLightWordHandlerLocals])
      (by simp [Cond.Holds,oracleLightWordHandlerLocals,frame]) ⟨rfl,hHeap,fun _ _ => rfl⟩
      (by simp [Cond.cost,Expr.cost])
  | succ n ih =>
    obtain ⟨hPC,hSafe,next,hStep,hRest⟩ := hTrace
    obtain ⟨hBefore,hLater⟩ := hBefore
    obtain ⟨hRead,hInitRest⟩ := hInit
    let nextInit := oracleWordInitializedAfter first.mem initialized (raw.getD first.pc .reject)
    have hJump' i target (hh : raw.getD first.pc .reject = .bltz i target) : (target : ℤ) ≤ lim.word := by
      apply hJump i target
      rw [← hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨result,hRaw,hRun⟩ :=
      oracleLightWordTrackedDispatchBody_ends (d := d+1) p hLink hd hw hpre hBias hCode hPC hJump' hHeap hRead hSafe
    have heq : result = next := Sum.inl.inj (hRaw.symm.trans hStep)
    subst result
    let tick := 43*(w+1)+129+4*raw.length
    have hCall : Meets lim P pDispatch (d+1) (oracleLightWordHandlerLocals first.pc bias bound w) μ tick
        (fun ret out => ret = (next.pc : ℤ) ∧ OracleWordTrackedHeap bias lower bound nextInit out next.mem ∧ Kept μ out lower) := by
      apply Meets.of_body hDispatch
      exact hRun.mono le_rfl (by
        rintro out ⟨h,hKeep,tmp,hLoc⟩
        exact ⟨by rw [hLoc]; rfl,h,hKeep⟩)
    unfold oracleLightWordUntilBody oracleLightWordUntilTime
    refine Ends.whileStep (tick+10) (oracleLightWordUntilTime w raw.length n)
      (by light_side [oracleLightWordHandlerLocals])
      (by
        change (first.pc : ℤ) < (last.pc : ℤ)
        exact_mod_cast hBefore) ?_ ?_
    · refine Ends.callTo hCall ?_ (by light_side [oracleLightWordHandlerLocals]) (by omega) ?_
      · rintro ret mem ⟨hRet,hKeep,hFrame⟩
        have hRunRest := ih (μ := mem) (first := next) hKeep (hInitRest next hStep) hRest (hLater next hStep)
        have hFramed := hRunRest.mono (Q' := fun σ => σ.loc 0 = (last.pc : ℤ) ∧
          OracleWordTrackedHeap bias lower bound final σ.mem last.mem ∧ Kept μ σ.mem lower)
          le_rfl (fun _ h => ⟨h.1,h.2.1,hFrame.trans h.2.2⟩)
        simpa [oracleLightWordUntilBody,oracleLightWordHandlerLocals,setLocal,hRet] using hFramed
      · change 5+2+tick ≤ tick+10
        omega
    · dsimp [tick,Cond.cost,Expr.cost,oracleLightWordUntilTime]
      rw [show (n+1)*(43*(w+1)+143+4*raw.length) =
        n*(43*(w+1)+143+4*raw.length)+(43*(w+1)+143+4*raw.length) from Nat.succ_mul ..]
      omega

theorem oracleLightWordUntil_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {entry pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordHeap bias lower bound μ first.mem)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last)
    (hBefore : OracleWordBeforeExit raw last.pc n first) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]) μ
      (oracleLightWordUntilTime w raw.length n)
      (fun ret out => ret = (last.pc : ℤ) ∧ OracleWordHeap bias lower bound out last.mem ∧ Kept μ out lower) := by
  apply (oracleLightWordTrackedUntil_meets p hLink hEntry hDispatch hd hw hpre hBias hCode hJump
    (initialized := Set.univ) (final := Set.univ)
    (fun z hz hb hl _ => hHeap z hz hb hl) (OracleWordInitializationTrace.univ raw n first)
    hTrace hBefore).mono le_rfl
  rintro _ _ ⟨hPC,hMem,hKeep⟩
  exact ⟨hPC,fun z hz hb hl => hMem z hz hb hl (by trivial),hKeep⟩

/-- A verified raw segment that exits at the end of its code can be
executed by the generated Light loop from any matching virtual heap. -/
theorem oracleLightWordUntil_static_meets {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {entry pDispatch d w V bias lower bound n : ℕ}
    {μ : ℕ → ℤ} {first last : Cfg w}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias lower bound a)
    (hExit : raw.length ≤ last.pc) (hSteps : Steps raw n first last)
    (hHeap : OracleWordHeap bias lower bound μ first.mem) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]) μ
      (oracleLightWordUntilTime w raw.length n)
      (fun ret out => ret = (last.pc : ℤ) ∧ OracleWordHeap bias lower bound out last.mem ∧ Kept μ out lower) :=
  oracleLightWordUntil_meets p hLink hEntry hDispatch hd hw hpre hBias hCode hJump hHeap
    (OracleWordSafeTrace.of_static (by omega) hBiasRange hBoundRange hV hLiteral hSteps)
    (OracleWordBeforeExit.of_steps hExit hSteps)

/-- Recover the nonhalting prefix of an accepting raw execution, with
the final verdict instruction excluded from its step count. -/
theorem oracleAcceptedExec_steps {w fuel : ℕ} {code : List EndStatement.Instr}
    {first : Cfg w} {out : ℤ → BitVec w}
    (h : EndStatement.exec code fuel first.pc first.mem = some (true,out)) :
    ∃ n < fuel, ∃ last : Cfg w,
      Steps code n first last ∧ step code last = .inr true ∧ last.mem = out := by
  induction fuel generalizing first with
  | zero => simp [EndStatement.exec] at h
  | succ fuel ih =>
    cases hs : step code first with
    | inl next =>
      rw [exec_succ_of_step hs] at h
      obtain ⟨n,hn,last,hRun,hAccept,hMem⟩ := ih h
      exact ⟨n+1,by omega,last,⟨next,hs,hRun⟩,hAccept,hMem⟩
    | inr v =>
      rw [exec_succ_of_verdict hs] at h
      obtain ⟨hv,hMem⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0,by omega,first,rfl,hv ▸ hs,hMem⟩

private theorem oracleAcceptedExit_pc {w : ℕ} {raw : List EndStatement.Instr} {last : Cfg w}
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (h : step (raw ++ [.accept]) last = .inr true) : last.pc = raw.length := by
  by_cases hp : last.pc < raw.length
  · have hGet : (raw ++ [EndStatement.Instr.accept]).getD last.pc .reject = raw[last.pc] := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp,
        List.getElem?_eq_getElem hp,Option.getD_some]
    have hNot : raw[last.pc] ≠ .accept := fun he => hNoAccept (he ▸ List.getElem_mem _)
    rw [step,hGet] at h
    cases he : raw[last.pc] with
    | accept => exact False.elim (hNot he)
    | one | add | sub | mul | load | store | bltz | reject => simp only [he] at h; cases h
  · have hGet := List.getElem?_append_right (l₁ := raw) (l₂ := [EndStatement.Instr.accept])
      (i := last.pc) (by omega : raw.length ≤ last.pc)
    by_contra! hne
    have hPast : last.pc-raw.length ≠ 0 := by omega
    have hNone : ([EndStatement.Instr.accept] : List EndStatement.Instr)[last.pc-raw.length]? = none :=
      List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
    simp only [step,List.getD_eq_getElem?_getD,hGet,hNone,Option.getD_none] at h
    cases h

private theorem oracleSteps_stripAccept {w : ℕ} {raw : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} (h : Steps (raw ++ [.accept]) n first last) :
    Steps raw n first last := by
  induction n generalizing first with
  | zero => exact h
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := h
    have hp : first.pc < raw.length := by
      by_contra! hb
      have hGet := List.getElem?_append_right (l₁ := raw) (l₂ := [EndStatement.Instr.accept])
        (i := first.pc) hb
      by_cases he : first.pc = raw.length
      · rw [he,Nat.sub_self,List.getElem?_cons_zero] at hGet
        simp only [step,List.getD_eq_getElem?_getD,he,hGet,Option.getD_some] at hs
        cases hs
      · have hn : ([EndStatement.Instr.accept] : List EndStatement.Instr)[first.pc-raw.length]? = none :=
          List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
        simp only [step,List.getD_eq_getElem?_getD,hGet,hn,Option.getD_none] at hs
        cases hs
    have hs' : step raw first = .inl next := by
      simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left hp] using hs
    exact ⟨next,hs',ih ht⟩

/-- Appending an accepting exit to a segment that has no accepting
instruction certifies an exact run to the end of that segment. -/
theorem oracleAcceptedSegment_steps {w fuel : ℕ} {raw : List EndStatement.Instr}
    {first : Cfg w} {out : ℤ → BitVec w}
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (h : EndStatement.exec (raw ++ [.accept]) fuel first.pc first.mem = some (true,out)) :
    ∃ n < fuel, Steps raw n first ⟨raw.length,out⟩ := by
  obtain ⟨n,hn,last,hSteps,hAccept,hMem⟩ := oracleAcceptedExec_steps h
  have hPC := oracleAcceptedExit_pc hNoAccept hAccept
  have hLast : last = ⟨raw.length,out⟩ := by cases last; simp_all
  exact ⟨n,hn,hLast ▸ oracleSteps_stripAccept hSteps⟩

/-- The raw continuation certificates already used by the selector can
be instantiated with a one-instruction accepting suffix. -/
theorem oracleContinuationSegment_steps {w fuel : ℕ} {raw : List EndStatement.Instr}
    {first : Cfg w} {out : ℤ → BitVec w}
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (h : EndStatement.exec (raw ++ [.accept]) (fuel+1) first.pc first.mem =
      EndStatement.exec (raw ++ [.accept]) 1 raw.length out) :
    ∃ n ≤ fuel, Steps raw n first ⟨raw.length,out⟩ := by
  have hs : step (raw ++ [EndStatement.Instr.accept]) (⟨raw.length,out⟩ : Cfg w) = .inr true := by
    have hAt := List.getElem?_append_right (l₁ := raw) (l₂ := [EndStatement.Instr.accept])
      (i := raw.length) le_rfl
    simp only [Nat.sub_self,List.getElem?_cons_zero] at hAt
    simp only [step,List.getD_eq_getElem?_getD,hAt,Option.getD_some]
  rw [exec_succ_of_verdict hs] at h
  obtain ⟨n,hn,hSteps⟩ := oracleAcceptedSegment_steps hNoAccept h
  exact ⟨n,by omega,hSteps⟩

/-- Run a raw continuation certificate inside the fixed Light program.
The runtime bound uses the raw fuel allowance, while the generated
program exits by PC and never reads that allowance as an input. -/
theorem oracleLightWordContinuation_meets {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {entry pDispatch d w V bias lower bound fuel : ℕ}
    {μ : ℕ → ℤ} {first : Cfg w} {out : ℤ → BitVec w}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias lower bound a)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (hRun : EndStatement.exec (raw ++ [.accept]) (fuel+1) first.pc first.mem =
      EndStatement.exec (raw ++ [.accept]) 1 raw.length out)
    (hHeap : OracleWordHeap bias lower bound μ first.mem) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(raw.length : ℤ)]) μ
      (oracleLightWordUntilTime w raw.length fuel)
      (fun ret mem => ret = (raw.length : ℤ) ∧ OracleWordHeap bias lower bound mem out ∧ Kept μ mem lower) := by
  obtain ⟨n,hn,hSteps⟩ := oracleContinuationSegment_steps hNoAccept hRun
  exact (oracleLightWordUntil_static_meets p hLink hEntry hDispatch hd hw hpre hBias hCode hJump
    hBiasRange hBoundRange hV hLiteral le_rfl hSteps hHeap).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) (fun _ _ h => h)

theorem oracleLightWordTrackedContinuation_meets {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {entry pDispatch d w V bias lower bound fuel : ℕ}
    {μ : ℕ → ℤ} {first : Cfg w} {out : ℤ → BitVec w} {initialized final : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias lower bound a)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (hRun : EndStatement.exec (raw ++ [.accept]) (fuel+1) first.pc first.mem =
      EndStatement.exec (raw ++ [.accept]) 1 raw.length out)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ first.mem)
    (hInit : ∀ n ≤ fuel, Steps raw n first ⟨raw.length,out⟩ →
      OracleWordInitializationTrace raw n first initialized final) :
    Meets lim P entry d (oracleLightWordHandlerLocals first.pc bias bound w ++ [(raw.length : ℤ)]) μ
      (oracleLightWordUntilTime w raw.length fuel)
      (fun ret mem => ret = (raw.length : ℤ) ∧ OracleWordTrackedHeap bias lower bound final mem out ∧ Kept μ mem lower) := by
  obtain ⟨n,hn,hSteps⟩ := oracleContinuationSegment_steps hNoAccept hRun
  exact (oracleLightWordTrackedUntil_meets p hLink hEntry hDispatch hd hw hpre hBias hCode hJump
    hHeap (hInit n hn hSteps)
    (OracleWordSafeTrace.of_static (by omega) hBiasRange hBoundRange hV hLiteral hSteps)
    (OracleWordBeforeExit.of_steps le_rfl hSteps)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) (fun _ _ h => h)

end APSPResearch

end

/-! ### merged from `OracleLightSelectorDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam

/-- Execute the existing packed selector schedule as a Light procedure.
The raw dispatch proof supplies the arithmetic effect, and the fixed
interpreter transports it to the virtual heap. -/
theorem oracleLightSelectorDispatch_meets {lim : Limits} {P : Program}
    {entry pDispatch d w V bias lower bound total : ℕ} {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {base baseCell countCell : ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (jobs : ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some
      (oracleLightWordDispatchBody p (selectorTileScheduledDispatch 0 baseCell countCell)))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (1083 : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈
      selectorTileScheduledDispatch 0 baseCell countCell → (target : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ selectorTileScheduledDispatch 0 baseCell countCell,
      ∀ a ∈ oracleWordLiteralAddresses instr, OracleWordAddressValid bias lower bound a)
    (hNoAccept : EndStatement.Instr.accept ∉ selectorTileScheduledDispatch 0 baseCell countCell)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hb : m baseCell = BitVec.ofInt w base) (hc : m countCell = BitVec.ofInt w total)
    (hInit : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hHeap : OracleWordHeap bias lower bound μ m) :
    Meets lim P entry d (oracleLightWordHandlerLocals 0 bias bound w ++ [(1083 : ℤ)]) μ
      (oracleLightWordUntilTime w 1083 (7+∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
      (fun ret mem => ret = 1083 ∧
        ∀ z ∈ tracked, OracleWordAddressValid bias lower bound z →
          mem (oracleWordAddress bias z) =
            (m z + BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z)).toInt) := by
  let raw := selectorTileScheduledDispatch 0 baseCell countCell
  let fuel := 7+∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
  have hLen : raw.length = 1083 := selectorTileScheduledDispatch_length ..
  obtain ⟨out,hExec,_,hEffect,_⟩ := selectorTileScheduledDispatch_fromCells jobs base total 1
    tracked layout [] [.accept] m baseCell countCell (by omega) hBaseCell hCountCell hb hc hInit
  have hRaw : EndStatement.exec (raw ++ [.accept]) (fuel+1) 0 m =
      EndStatement.exec (raw ++ [.accept]) 1 raw.length out := by
    simpa only [List.nil_append,List.length_nil,Nat.zero_add,hLen,fuel,
      Nat.add_comm 1,Nat.add_assoc] using hExec
  have h := oracleLightWordContinuation_meets (first := ⟨0,m⟩) p hLink hEntry hDispatch
    hd hw hpre hBias (by rw [hLen]; exact hCode) hJump hBiasRange hBoundRange hV hLiteral
    hNoAccept hRaw hHeap
  rw [hLen] at h
  apply h.mono le_rfl
  rintro ret mem ⟨hRet,hOut,_⟩
  refine ⟨hRet,?_⟩
  intro z hz hAddr
  rw [hOut z hAddr.1 hAddr.2.1 hAddr.2.2,hEffect z hz]

/-- Fixed, adjacent mailbox cells immediately above the raw dispatch
register bank. -/
def oracleLightPackedSelectorCode : List EndStatement.Instr :=
  selectorTileScheduledDispatch 0 81 82

private def oracleLightPackedSelectorCheck (i : EndStatement.Instr) : Bool :=
  (oracleWordLiteralAddresses i).all (fun a => decide (|a| ≤ (82 : ℤ))) &&
    (match i with
      | .accept => false
      | .bltz _ target => decide (target ≤ 1083)
      | _ => true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem oracleLightPackedSelectorCheck_verified :
    oracleLightPackedSelectorCode.all oracleLightPackedSelectorCheck = true := by
  decide

theorem oracleLightPackedSelector_static :
    (∀ instr ∈ oracleLightPackedSelectorCode,
      ∀ a ∈ oracleWordLiteralAddresses instr, |a| ≤ (82 : ℤ)) ∧
    (∀ i target, EndStatement.Instr.bltz i target ∈ oracleLightPackedSelectorCode → target ≤ 1083) ∧
    EndStatement.Instr.accept ∉ oracleLightPackedSelectorCode := by
  have hc := List.all_eq_true.mp oracleLightPackedSelectorCheck_verified
  refine ⟨?_,?_,?_⟩
  · intro instr hi a ha
    have h := (Bool.and_eq_true_iff.mp (hc instr hi)).1
    exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)
  · intro i target hi
    exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (hc (.bltz i target) hi)).2)
  · intro ha
    exact Bool.false_ne_true ((Bool.and_eq_true_iff.mp (hc .accept ha)).2)

/-- The fixed selector dispatcher needs no hypotheses about its
instruction literals, branch destinations, or exit marker. -/
theorem oracleLightPackedSelector_meets {lim : Limits} {P : Program}
    {entry pDispatch d w V bias lower bound total : ℕ} {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {base : ℤ} (p : OracleWordProcedures) (hLink : p.Linked P)
    (jobs : ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (hEntry : P[entry]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p oracleLightPackedSelectorCode))
    (hd : d+3 < lim.depth) (hw : 8 ≤ w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (1083 : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hb : m 81 = BitVec.ofInt w base) (hc : m 82 = BitVec.ofInt w total)
    (hInit : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hHeap : OracleWordHeap bias lower bound μ m) :
    Meets lim P entry d (oracleLightWordHandlerLocals 0 bias bound w ++ [(1083 : ℤ)]) μ
      (oracleLightWordUntilTime w 1083 (7+∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
      (fun ret mem => ret = 1083 ∧
        ∀ z ∈ tracked, OracleWordAddressValid bias lower bound z →
          mem (oracleWordAddress bias z) =
            (m z + BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z)).toInt) := by
  obtain ⟨hAddr,hJump,hAccept⟩ := oracleLightPackedSelector_static
  refine oracleLightSelectorDispatch_meets p hLink jobs tracked layout hEntry hDispatch
    hd (by omega) hpre hBias hCode ?_ hBiasRange hBoundRange hV ?_ hAccept
    (Or.inr (by decide)) (Or.inr (by decide)) hb hc hInit hHeap
  · intro i target hi
    exact (Int.ofNat_le.mpr (hJump i target hi)).trans hCode
  · intro instr hi a ha
    have ⟨hLower,hUpper⟩ := abs_le.mp (hAddr instr hi a ha)
    have hHalf : (128 : ℤ) ≤ ((2^(w-1) : ℕ) : ℤ) := by
      exact_mod_cast (show 128 ≤ (2 : ℕ)^(w-1) from
        (show 128 ≤ (2 : ℕ)^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hBiasR := Int.ofNat_le.mpr hBiasRange
    have hBoundR := Int.ofNat_le.mpr hBoundRange
    push_cast at hBoundR
    have hLo : -(bias : ℤ) ≤ a := by omega
    refine ⟨hLo,Int.ofNat_lt.mp ?_,Int.ofNat_le.mp ?_⟩ <;>
      rw [oracleWordAddress_cast hLo] <;> push_cast at hBiasR <;> omega

/-- The native entry writes the dispatch mailbox and invokes the
fixed virtual selector program. -/
def oracleLightPackedSelectorBootBody (pRun : ℕ) : Stmt :=
  .store (v 0 +' k 81) (v 4) ;;
  .store (v 0 +' k 82) (v 5) ;;
  .call pRun [k 0,v 0,v 1,v 2,v 3,k 1083] 0 ;;
  .skip

theorem oracleLightPackedSelectorBoot_meets {lim : Limits} {P : Program}
    {entry pRun pDispatch d w V bias lower bound total : ℕ} {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {base : ℤ} (p : OracleWordProcedures) (hLink : p.Linked P)
    (jobs : ℕ → SelectorTileScheduledJob w) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked)
    (hBoot : P[entry]? = some (oracleLightPackedSelectorBootBody pRun))
    (hEntry : P[pRun]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p oracleLightPackedSelectorCode))
    (hd : d+4 < lim.depth) (hw : 8 ≤ w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (1083 : ℤ) ≤ lim.word)
    (hBiasRange : lower+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hBaseLo : -(2 : ℤ)^(w-1) ≤ base) (hBaseHi : base < (2 : ℤ)^(w-1))
    (hTotal : (total : ℤ) < (2 : ℤ)^(w-1))
    (hInit : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hReserved : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → z ≠ 81 ∧ z ≠ 82)
    (hTracked : ∀ z ∈ tracked, z ≠ 81 ∧ z ≠ 82)
    (hHeap : OracleWordHeap bias lower bound μ m) :
    Meets lim P entry d [bias,bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),base,total] μ
      (oracleLightWordUntilTime w 1083 (7+∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)+30)
      (fun ret mem => ret = 1083 ∧
        ∀ z ∈ tracked, OracleWordAddressValid bias lower bound z →
          mem (oracleWordAddress bias z) =
            (m z + BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z)).toInt) := by
  apply Meets.of_body hBoot
  unfold oracleLightPackedSelectorBootBody
  have hHalf : 128 ≤ (2 : ℕ)^(w-1) :=
    (show 128 ≤ (2 : ℕ)^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hShift (k : ℕ) : oracleWordAddress bias k = bias+k := by
    unfold oracleWordAddress
    rw [← Int.natCast_add,Int.toNat_natCast]
  have h81 : oracleWordAddress bias 81 = bias+81 := hShift 81
  have h82 : oracleWordAddress bias 82 = bias+82 := hShift 82
  have hFree := hpre.free
  have hWords := hpre.space
  let mem₁ := Function.update μ (bias+81) base
  let mem₂ := Function.update mem₁ (bias+82) (total : ℤ)
  let m₁ := Function.update m 81 (BitVec.ofInt w base)
  let m₂ := Function.update m₁ 82 (BitVec.ofInt w total)
  have hb : (BitVec.ofInt w base).toInt = base :=
    BitVec.toInt_ofInt_eq_self (by omega) hBaseLo hBaseHi
  have hc : (BitVec.ofInt w total).toInt = total :=
    BitVec.toInt_ofInt_eq_self (by omega)
      ((neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (2 : ℤ)^(w-1))).trans (Int.natCast_nonneg total))
      hTotal
  have hHeap₁ : OracleWordHeap bias lower bound mem₁ m₁ := by
    apply hHeap.store (z := 81) (by omega)
    · rw [h81,hb]
      exact Function.update_self ..
    · rw [h81]
      intro i ⟨_,hi⟩
      exact Function.update_of_ne (by unfold Outside at hi; omega) ..
  have hHeap₂ : OracleWordHeap bias lower bound mem₂ m₂ := by
    apply hHeap₁.store (z := 82) (by omega)
    · rw [h82,hc]
      exact Function.update_self ..
    · rw [h82]
      intro i ⟨_,hi⟩
      exact Function.update_of_ne (by unfold Outside at hi; omega) ..
  have hmFrame (z : ℤ) (hz₁ : z ≠ 81) (hz₂ : z ≠ 82) : m₂ z = m z := by
    simp only [m₂,m₁,Function.update_of_ne hz₂,Function.update_of_ne hz₁]
  have hBootInit j hj : (jobs j).Prepared m₂ (base+11*(j : ℤ)) :=
    (hInit j hj).transport fun z hz =>
      hmFrame z (hReserved j hj z hz).1 (hReserved j hj z hz).2
  light_store (bias+81) base
  light_store (bias+82) (total : ℤ)
  have hRun := oracleLightPackedSelector_meets (d := d+1) p hLink jobs tracked layout
    hEntry hDispatch (by omega) hw hpre hBias hCode hBiasRange hBoundRange hV
    (by simp [m₂,m₁,Function.update_of_ne]) (by simp [m₂]) hBootInit hHeap₂
  light_call hRun using oracleLightWordHandlerLocals,mem₁,mem₂ with ret mem hPost
  refine ⟨?_,?_⟩
  · simpa [frame,setLocal] using hPost.1
  · intro z hz ha
    change mem (oracleWordAddress bias z) = _
    rw [hPost.2 z hz ha,hmFrame z (hTracked z hz).1 (hTracked z hz).2]

end APSPResearch

end

/-! ### merged from `OracleLightHeapIO` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

/-- Lay out the three matrices consecutively in the virtual heap.
The destination is above the caller frame and above the virtual
instruction mailboxes. -/
def oracleLightLoadMatricesBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 4,v 3] 5 ;;
  .call pCopy [v 1,v 4 +' v 3,v 3] 5 ;;
  .call pCopy [v 2,v 4 +' (k 2 *' v 3),v 3] 5 ;;
  .skip

def oracleLightLoadMatricesTime (N : ℕ) : ℕ :=
  3*copyTime N+40

theorem oracleLightLoadMatrices_meets {lim : Limits} {P : Program}
    {entry pCopy d fr dst : ℕ} {μ : ℕ → ℤ} (x : OracleInst)
    (he : P[entry]? = some (oracleLightLoadMatricesBody pCopy))
    (hc : P[pCopy]? = some copyBody) (hd : d < lim.depth)
    (hPre : x.toTriInst.Pre μ fr)
    (hStart : fr ≤ dst) (hEnd : dst+3*(x.n*x.n) ≤ lim.space)
    (hWords : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [x.ab,x.bc,x.ac,((x.n*x.n : ℕ) : ℤ),dst] μ
      (oracleLightLoadMatricesTime (x.n*x.n)) (fun _ mem =>
        Seg mem dst x.AB ∧ Seg mem (dst+x.n*x.n) x.BC ∧
          Seg mem (dst+2*(x.n*x.n)) x.AC ∧ Kept μ mem fr) := by
  apply Meets.of_body he
  let N := x.n*x.n
  have hAB : x.ab+N ≤ fr := hPre.belowAB
  have hBC : x.bc+N ≤ fr := hPre.belowBC
  have hAC : x.ac+N ≤ fr := hPre.belowAC
  have hEnd' : dst+3*N ≤ lim.space := hEnd
  have hABLen : x.AB.length = N := hPre.lenAB
  have hBCLen : x.BC.length = N := hPre.lenBC
  have hACLen : x.AC.length = N := hPre.lenAC
  have hcopyAB := copy_meets (d := d+1) (μ := μ) (src := x.ab) (dst := dst) (n := N)
    hc hWords (by omega) (by omega) (Or.inl (by omega))
  unfold oracleLightLoadMatricesBody oracleLightLoadMatricesTime
  light_call hcopyAB using N with _ mem₁ ⟨ha,hFrame₁⟩
  have hcopyBC := copy_meets (d := d+1) (μ := mem₁) (src := x.bc) (dst := dst+N) (n := N)
    hc hWords (by omega) (by omega) (Or.inl (by omega))
  light_call hcopyBC using N with _ mem₂ ⟨hb,hFrame₂⟩
  have hcopyAC := copy_meets (d := d+1) (μ := mem₂) (src := x.ac) (dst := dst+2*N) (n := N)
    hc hWords (by omega) (by omega) (Or.inl (by omega))
  light_call hcopyAC using N with _ mem₃ ⟨hC,hFrame₃⟩
  have hk₁ : Kept μ mem₁ fr := fun i hi => hFrame₁ i (by unfold Outside; omega)
  have hk₂ : Kept mem₁ mem₂ fr := fun i hi => hFrame₂ i (by unfold Outside; omega)
  have hk₃ : Kept mem₂ mem₃ fr := fun i hi => hFrame₃ i (by unfold Outside; omega)
  have hSegAB : Seg mem₁ dst x.AB := by
    intro i hi
    exact (ha i (by omega)).trans (hPre.segAB i hi)
  have hSegBC : Seg mem₂ (dst+N) x.BC := by
    intro i hi
    exact (hb i (by omega)).trans ((hk₁ _ (by omega)).trans (hPre.segBC i hi))
  have hSegAC : Seg mem₃ (dst+2*N) x.AC := by
    intro i hi
    exact (hC i (by omega)).trans ((hk₂ _ (by omega)).trans
      ((hk₁ _ (by omega)).trans (hPre.segAC i hi)))
  have hab₂ : Seg mem₂ dst x.AB :=
    hSegAB.of_sameOn hFrame₂ (by intro i hi; unfold Outside; omega)
  have hab₃ : Seg mem₃ dst x.AB :=
    hab₂.of_sameOn hFrame₃ (by intro i hi; unfold Outside; omega)
  have hbc₃ : Seg mem₃ (dst+N) x.BC :=
    hSegBC.of_sameOn hFrame₃ (by intro i hi; unfold Outside; omega)
  exact ⟨hab₃,hbc₃,hSegAC,fun i hi => (hk₃ i hi).trans ((hk₂ i hi).trans (hk₁ i hi))⟩

/-- Copy the virtual count array back to the standard scratch-oracle
output slot. The source may be at any disjoint location. -/
theorem oracleLightCopyCounts_meets {lim : Limits} {P : Program} {pCopy d fr src : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hcopy : P[pCopy]? = some copyBody) (hSpace : fr+x.len ≤ lim.space)
    (hSrc : src+x.len ≤ lim.space) (hSep : fr+x.len ≤ src)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hSeg : Seg μ src (cntList x.n x.s x.p x.AB x.BC x.AC))
    (hKept : Kept μ₀ μ fr) :
    Meets lim P pCopy d [src,fr,x.len] μ (copyTime x.len) (fun _ mem =>
      Seg mem fr (cntList x.n x.s x.p x.AB x.BC x.AC) ∧ Kept μ₀ mem fr) := by
  refine (copy_meets hcopy hWords hSrc hSpace (Or.inr hSep)).mono le_rfl ?_
  rintro _ mem ⟨hRead,hFrame⟩
  refine ⟨?_,fun i hi => (hFrame i (by unfold Outside; omega)).trans (hKept i hi)⟩
  intro i hi
  exact (hRead i (by simpa only [upstreamCntList_length] using hi)).trans (hSeg i hi)

/-- A shifted contiguous segment has the same raw address arithmetic as
the unshifted interval, provided its base belongs to the arena. -/
theorem oracleWordAddress_add {bias : ℕ} {base : ℤ} (hb : -(bias : ℤ) ≤ base) (i : ℕ) :
    oracleWordAddress bias (base+(i : ℤ)) = oracleWordAddress bias base+i := by
  apply Int.ofNat_inj.mp
  push_cast
  rw [oracleWordAddress_cast (by omega : -(bias : ℤ) ≤ base+(i : ℤ)),oracleWordAddress_cast hb]
  omega

/-- Read the actual encoded input list from a matching virtual heap. -/
theorem oracleWordHeap_encodedSegment {w bias lower bound : ℕ} {μ : ℕ → ℤ}
    {m : ℤ → BitVec w} {base : ℤ} {values : List ℤ}
    (hHeap : OracleWordHeap bias lower bound μ m) (hb : -(bias : ℤ) ≤ base)
    (hLower : lower ≤ oracleWordAddress bias base)
    (hEnd : oracleWordAddress bias base+values.length ≤ bound)
    (hSeg : Seg μ (oracleWordAddress bias base) values) :
    ∀ i, ∀ hi : i < values.length, m (base+(i : ℤ)) = BitVec.ofInt w values[i] := by
  intro i hi
  have h := hHeap (base+(i : ℤ)) (by omega) (by rw [oracleWordAddress_add hb]; omega)
    (by rw [oracleWordAddress_add hb]; omega)
  rw [oracleWordAddress_add hb, hSeg i hi] at h
  rw [h,BitVec.ofInt_toInt]

/-- Return an exact integer payload from raw memory to the Light heap
using its checked signed representatives. -/
theorem oracleWordTrackedHeap_decodedSegment {w bias lower bound : ℕ} {μ : ℕ → ℤ}
    {m : ℤ → BitVec w} {base : ℤ} {values : List ℤ} {final : Set ℤ}
    (hHeap : OracleWordTrackedHeap bias lower bound final μ m) (hb : -(bias : ℤ) ≤ base)
    (hLower : lower ≤ oracleWordAddress bias base)
    (hEnd : oracleWordAddress bias base+values.length ≤ bound)
    (hValues : ∀ i, ∀ hi : i < values.length, base+(i : ℤ) ∈ final ∧
      (m (base+(i : ℤ))).toInt = values[i]) :
    Seg μ (oracleWordAddress bias base) values := by
  intro i hi
  have h := hHeap (base+(i : ℤ)) (by omega) (by rw [oracleWordAddress_add hb]; omega)
    (by rw [oracleWordAddress_add hb]; omega) (hValues i hi).1
  rw [oracleWordAddress_add hb] at h
  exact h.trans (hValues i hi).2

/-- The three matrix copies, fixed virtual execution, and count copy.
The caller supplies the virtual arena geometry and payload position. -/
def oracleLightScratchBridgeBody (pLoad pRun pCopy : ℕ) : Stmt :=
  .call pLoad [v 0,v 1,v 2,v 3,v 4] 13 ;;
  .call pRun [k 0,v 5,v 6,v 7,v 8,v 9] 13 ;;
  .call pCopy [v 10,v 11,v 12] 13 ;;
  .set 0 (v 12)

def oracleLightScratchBridgeTime (w codeLength fuel N len : ℕ) : ℕ :=
  oracleLightLoadMatricesTime N+oracleLightWordUntilTime w codeLength fuel+copyTime len+45

/-- The data required from the fixed raw modular-count kernel. The
matrix loader produces the input segments, and the kernel certifies
the exact final counts and the unchanged caller addresses. -/
def OracleLightScratchCertificate {w : ℕ} (raw : List EndStatement.Instr)
    (x : OracleInst) (fr dst bias bound fuel : ℕ) (outBase : ℤ) (μ : ℕ → ℤ) : Prop :=
  ∀ prep : ℕ → ℤ,
    Seg prep dst x.AB →
    Seg prep (dst+x.n*x.n) x.BC →
    Seg prep (dst+2*(x.n*x.n)) x.AC →
    Kept μ prep dst →
    ∃ (before after : ℤ → BitVec w) (initialized final : Set ℤ),
      OracleWordTrackedHeap bias fr bound initialized prep before ∧
      EndStatement.exec (raw ++ [.accept]) (fuel+1) 0 before =
        EndStatement.exec (raw ++ [.accept]) 1 raw.length after ∧
      (∀ n ≤ fuel, Steps raw n (⟨0,before⟩ : Cfg w) ⟨raw.length,after⟩ →
        OracleWordInitializationTrace raw n ⟨0,before⟩ initialized final) ∧
      ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
        outBase+(i : ℤ) ∈ final ∧ (after (outBase+(i : ℤ))).toInt = (cntList x.n x.s x.p x.AB x.BC x.AC)[i]

theorem oracleLightScratchBridge_meets {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr}
    {entry pLoad pRun pCopy pDispatch d w V fr dst bias bound fuel : ℕ}
    {μ : ℕ → ℤ} {outBase : ℤ} (x : OracleInst) (p : OracleWordProcedures)
    (hLink : p.Linked P)
    (he : P[entry]? = some (oracleLightScratchBridgeBody pLoad pRun pCopy))
    (hLoad : P[pLoad]? = some (oracleLightLoadMatricesBody pCopy))
    (hRun : P[pRun]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hCopy : P[pCopy]? = some copyBody)
    (hd : d+4 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hBiasRange : fr+2^(w-1) ≤ bias) (hBoundRange : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias fr bound a)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (hTri : x.toTriInst.Pre μ fr) (hDst : fr ≤ dst)
    (hInputSpace : dst+3*(x.n*x.n) ≤ lim.space)
    (hOutBase : -(bias : ℤ) ≤ outBase)
    (hOutSpace : oracleWordAddress bias outBase+x.len ≤ bound)
    (hOutApart : fr+x.len ≤ oracleWordAddress bias outBase)
    (hCertificate : OracleLightScratchCertificate (w := w) raw x fr dst bias bound fuel outBase μ) :
    Meets lim P entry d [x.ab,x.bc,x.ac,((x.n*x.n : ℕ) : ℤ),dst,bias,bound,
      ((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),raw.length,oracleWordAddress bias outBase,fr,x.len] μ
      (oracleLightScratchBridgeTime w raw.length fuel (x.n*x.n) x.len)
      (foldedScratchOracleTask.Post x μ fr) := by
  apply Meets.of_body he
  unfold oracleLightScratchBridgeBody oracleLightScratchBridgeTime
  have hWords := hpre.space
  have hFree := hpre.free
  have hW := hpre.word
  have hTwo : 2 ≤ lim.word := by omega
  have hTriDst : x.toTriInst.Pre μ dst := hTri.mono hDst
  have hLoadRun := oracleLightLoadMatrices_meets (d := d+1) (fr := dst) x hLoad hCopy
    (by omega) hTriDst le_rfl hInputSpace hWords hTwo
  light_call hLoadRun with _ prep ⟨hAB,hBC,hAC,hKeptDst⟩
  have hKept : Kept μ prep fr := fun i hi => hKeptDst i (hi.trans_le hDst)
  obtain ⟨before,after,initialized,final,hHeap,hRaw,hInit,hCounts⟩ := hCertificate prep hAB hBC hAC hKeptDst
  have hRunWord := oracleLightWordTrackedContinuation_meets (d := d+1) (first := ⟨0,before⟩)
    p hLink hRun hDispatch (by omega) hw hpre hBias hCode hJump hBiasRange
    hBoundRange hV hLiteral hNoAccept hRaw hHeap hInit
  light_call hRunWord using oracleLightWordHandlerLocals with _ evaluated ⟨_,hAfter,hFrame'⟩
  have hCounts' := oracleWordTrackedHeap_decodedSegment hAfter hOutBase (by omega)
    (by simpa only [upstreamCntList_length] using hOutSpace) hCounts
  have hCopyRun := oracleLightCopyCounts_meets (d := d+1) hCopy (by omega)
    (by omega) hOutApart hWords hCounts' (hKept.trans hFrame')
  light_call hCopyRun with _ out ⟨hSeg,hKeep⟩
  light_set (x.len : ℤ)
  exact ⟨by simp [frame,setLocal],hSeg,hKeep⟩

end APSPResearch

end

/-! ### merged from `UpstreamTrialCertificate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Word-RAM kernels for streaming final certification. A trial payload updates
pointwise minima. A second pass classifies each incidence using the minima
and the winning payload saved by the greedy phase.
-/

namespace APSPResearch

open Light

/-- Update `dst[i]` with the smaller of the stored minimum and trial count. -/
def trialMinUpdateBody : Stmt :=
  .for 3 (v 2)
    (.ite (M (v 1 +' v 3) <' M (v 0 +' v 3))
      (.store (v 0 +' v 3) (M (v 1 +' v 3)))
      (.store (v 0 +' v 3) (M (v 0 +' v 3))))

def trialMinUpdateTime (len : ℕ) : ℕ := 32*len+6

theorem trialMinUpdate_meets
    {lim : Limits} {P : Program} {p d dst src len : ℕ} {μ : ℕ → ℤ}
    (initial trial : ℕ → ℕ) (hentry : P[p]? = some trialMinUpdateBody)
    (hmin : ∀ i < len, μ (dst+i) = initial i)
    (htrial : ∀ i < len, μ (src+i) = trial i)
    (hdst : dst+len ≤ lim.space) (hsrc : src+len ≤ lim.space)
    (hsep : Apart dst len src len) (hwords : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [dst,src,len] μ (trialMinUpdateTime len)
      (fun _ μ' => (∀ i < len, μ' (dst+i) = min (initial i) (trial i)) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (j : ℕ) : ℤ := ((min (initial j) (trial j) : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(dst : ℤ),src,len,j], wrote μ dst f j⟩
  have hnword : (len : ℤ) ≤ lim.word := by omega
  unfold trialMinUpdateBody trialMinUpdateTime
  refine (Ends.for (Q := Inv len) Inv len 24 ?_ ?_ ?_ ?_ hnword ?_).mono le_rfl ?_
  · simp [Inv,update_frame_setLocal,wrote_zero]
  · intro j σ hj _ hs
    change σ = _ at hs
    subst σ
    have hdstRead : wrote μ dst f j (dst+j) = initial j :=
      (wrote_rest (by omega)).trans (hmin j hj)
    have hsrcRead : wrote μ dst f j (src+j) = trial j :=
      (wrote_rest (by omega)).trans (htrial j hj)
    light_if hlt hge : trial j < initial j using hdstRead, hsrcRead
    · light_store (dst+j) (trial j : ℤ) using hsrcRead
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = (trial j : ℤ) := by simp only [f, Nat.min_eq_right hlt.le]
      rw [← hf, wrote_succ]
      rfl
    · light_store (dst+j) (initial j : ℤ) using hdstRead
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = (initial j : ℤ) := by simp only [f, Nat.min_eq_left (show initial j ≤ trial j by omega)]
      rw [← hf, wrote_succ]
      rfl
  · intro σ _ h
    exact h
  · intro j σ _ _ hs
    change σ = _ at hs
    subst σ
    simp
  · simp [Expr.cost, Nat.mul_comm]
  · intro σ hs
    change σ = _ at hs
    subst σ
    change (∀ i < len, wrote μ dst f len (dst+i) = f i) ∧
      SameOutside μ (wrote μ dst f len) dst len
    exact ⟨fun i hi => wrote_done hi, sameOutside_wrote le_rfl⟩

/-- Zero marks a negative certificate, one a positive certificate, and two
an undecided incidence. -/
def trialCertificateCode : Certificate → ℤ
  | .no => 0
  | .yes => 1
  | .undecided => 2

def trialClassifyBody : Stmt :=
  .for 6 (v 3)
    (.ite (M (v 1 +' v 6) =' k 0)
      (.store (v 0 +' v 6) (k 0))
      (.ite (v 5 *' M (v 2 +' v 6) <' v 4 *' M (v 1 +' v 6))
        (.store (v 0 +' v 6) (k 1))
        (.store (v 0 +' v 6) (k 2))))

def trialClassifyTime (len : ℕ) : ℕ := 48*len+6

theorem trialClassify_meets
    {lim : Limits} {P : Program} {p d dst mins count len pool cutoff cap : ℕ} {μ : ℕ → ℤ}
    (least winning : ℕ → ℕ) (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i < len, μ (mins+i) = least i)
    (hcount : ∀ i < len, μ (count+i) = winning i)
    (hminCap : ∀ i < len, least i ≤ cap) (hcountCap : ∀ i < len, winning i ≤ cap)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((pool+cutoff+1)*(cap+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [dst,mins,count,len,pool,cutoff] μ (trialClassifyTime len)
      (fun _ μ' => (∀ i < len, μ' (dst+i) = trialCertificateCode (classifyTrial pool cutoff (least i) (winning i))) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (j : ℕ) : ℤ := trialCertificateCode (classifyTrial pool cutoff (least j) (winning j))
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(dst : ℤ),mins,count,len,pool,cutoff,j], wrote μ dst f j⟩
  have hnword : (len : ℤ) ≤ lim.word := by omega
  have hpool : (pool : ℤ)*cap ≤ lim.word := by push_cast at hproducts; nlinarith
  have hcutoff : (cutoff : ℤ)*cap ≤ lim.word := by push_cast at hproducts; nlinarith
  unfold trialClassifyBody trialClassifyTime
  refine (Ends.for (Q := Inv len) Inv len 40 ?_ ?_ ?_ ?_ hnword ?_).mono le_rfl ?_
  · simp [Inv,update_frame_setLocal,wrote_zero]
  · intro j σ hj _ hs
    change σ = _ at hs
    subst σ
    have hminRead : wrote μ dst f j (mins+j) = least j :=
      (wrote_rest (by omega)).trans (hmin j hj)
    have hcountRead : wrote μ dst f j (count+j) = winning j :=
      (wrote_rest (by omega)).trans (hcount j hj)
    have hp : (pool : ℤ)*(least j) ≤ lim.word := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hminCap j hj) (by positivity)).trans hpool
    have hc : (cutoff : ℤ)*(winning j) ≤ lim.word := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hcountCap j hj) (by positivity)).trans hcutoff
    have hp0 : (0 : ℤ) ≤ (pool : ℤ)*(least j) := by positivity
    have hc0 : (0 : ℤ) ≤ (cutoff : ℤ)*(winning j) := by positivity
    light_if hz hn : least j = 0 using hminRead
    · light_store (dst+j) 0
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = 0 := by simp [f,classifyTrial,hz,trialCertificateCode]
      rw [← hf,wrote_succ]
      rfl
    · light_if hy hu : cutoff * winning j < pool * least j using hminRead, hcountRead
      · light_store (dst+j) 1
        refine ⟨rfl, ?_⟩
        simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
        have hf : f j = 1 := by simp [f,classifyTrial,hn,hy,trialCertificateCode]
        rw [← hf,wrote_succ]
        rfl
      · light_store (dst+j) 2
        refine ⟨rfl, ?_⟩
        simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
        have hf : f j = 2 := by simp [f,classifyTrial,hn,hu,trialCertificateCode]
        rw [← hf,wrote_succ]
        rfl
  · intro σ _ h
    exact h
  · intro j σ _ _ hs
    change σ = _ at hs
    subst σ
    simp
  · simp [Expr.cost, Nat.mul_comm]
  · intro σ hs
    change σ = _ at hs
    subst σ
    change (∀ i < len, wrote μ dst f len (dst+i) = f i) ∧
      SameOutside μ (wrote μ dst f len) dst len
    exact ⟨fun i hi => wrote_done hi, sameOutside_wrote le_rfl⟩


/-- Soundness of each memory code when the minima array comes from the
verified streaming fold. The undecided code carries the survivor charge
at that incidence, which is used by stage contraction. -/
theorem trialClassify_scanned_meets {W : Type*}
    {lim : Limits} {P : Program} {p d dst mins count len cap cutoff : ℕ} {μ : ℕ → ℤ}
    (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i : Fin len, μ (mins+i.val) =
      ((scanTrialMinima state.remaining
        (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
        (Vector.replicate len cap)).get i : ℤ))
    (hcount : ∀ i < len, μ (count+i) = (state.payload[i]?.getD 0 : ℕ))
    (hcountCap : ∀ i < len, state.payload[i]?.getD 0 ≤ cap)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(cap+1) : ℕ) : ℤ) ≤ lim.word)
    (witnesses : Fin len → Finset W) (gap : Fin len → W → ℤ) (primeFloor gapBound : ℕ)
    (hne : state.remaining.toFinset.Nonempty) (distinct : state.remaining.Nodup)
    (stored : state.payload = read state.modulus)
    (correct : ∀ i : Fin len, ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m)
    (hcap : ∀ i : Fin len, (witnesses i).card ≤ cap)
    (hP : 0 < primeFloor) (next : gapBound < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q)
    (bound : ∀ i : Fin len, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ gapBound) :
    Meets lim P p d [dst,mins,count,len,state.remaining.length,cutoff] μ (trialClassifyTime len)
      (fun _ μ' => SameOutside μ μ' dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len cap cutoff read state).get i
        μ' (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < exactWitnessCount (witnesses i) (gap i)) ∧
        (c = .no → exactWitnessCount (witnesses i) (gap i) = 0) ∧
        (c = .undecided →
          state.remaining.length-cutoff ≤ cutoff*(falseWitnesses (witnesses i) (gap i) state.modulus).card)) := by
  let minima := scanTrialMinima state.remaining
    (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
    (Vector.replicate len cap)
  let least (i : ℕ) := if hi : i < len then minima.get ⟨i,hi⟩ else 0
  have hleast : ∀ i < len, μ (mins+i) = (least i : ℤ) := fun i hi => by
    simpa only [least, dif_pos hi] using hmin ⟨i,hi⟩
  have hminCap : ∀ i < len, least i ≤ cap := by
    intro i hi
    let j : Fin len := ⟨i,hi⟩
    have hlimit (m : ℕ) : totalWitnessCount (witnesses j) (gap j) m ≤ cap := by
      unfold totalWitnessCount
      rw [← Finset.card_filter]
      exact (Finset.card_filter_le _ _).trans (hcap j)
    have htrial (q : ℕ) (_ : q ∈ state.remaining) :
        (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0).get j =
          totalWitnessCount (witnesses j) (gap j) (state.modulus*q) := by
      change (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)[j.val] = _
      simpa using correct j (state.modulus*q)
    have hcap' : trialMinimum state.remaining.toFinset hne (witnesses j) (gap j) state.modulus ≤
        (Vector.replicate len cap).get j := by
      change trialMinimum state.remaining.toFinset hne (witnesses j) (gap j) state.modulus ≤ (Vector.replicate len cap)[j.val]
      simpa [trialMinimum] using hlimit (state.modulus *
        choosePrime state.remaining.toFinset (fun q => totalWitnessCount (witnesses j) (gap j) (state.modulus*q)) hne)
    have hm := scanTrialMinima_correct state.remaining hne _ (Vector.replicate len cap)
      j (witnesses j) (gap j) state.modulus htrial hcap'
    have hj : minima.get j ≤ cap := by
      change minima.get j = _ at hm
      rw [hm]
      dsimp [trialMinimum]
      exact hlimit _
    simpa only [least, dif_pos hi] using hj
  have he := trialClassify_meets (d := d) least (fun i => state.payload[i]?.getD 0) hentry hleast hcount hminCap
    hcountCap hdst hmins hcounts hsepM hsepC hwords htwo hproducts
  refine he.mono le_rfl ?_
  rintro _ μ' ⟨hread,hframe⟩
  refine ⟨hframe, ?_⟩
  intro i
  have hcert := certifyGreedyPayload_sound len cap cutoff read state i (witnesses i) (gap i)
    primeFloor gapBound hne distinct stored (correct i) (hcap i) hP next hcut prime large (bound i)
  refine ⟨?_, hcert⟩
  have hraw := hread i.val i.isLt
  change μ' (dst+i.val) = trialCertificateCode (certifyGreedyPayload len cap cutoff read state)[i.val]
  simpa [least, i.isLt, minima, certifyGreedyPayload] using hraw


/-- The certification scan calls the counting oracle once per remaining
prime and consumes its payload immediately. No trial matrix is retained. -/
def trialMinScanBody (pOracle pMin : ℕ) : Stmt :=
  .for 13 (v 12)
    (.call pOracle [v 0, v 1, v 2, v 3, v 4, v 5, v 6 *' M (v 11 +' v 13), v 8, v 9] 14 ;;
      .call pMin [v 7, v 8, v 10] 14)

def trialMinScanTime (trials len oracleTime : ℕ) : ℕ :=
  trials * (oracleTime + trialMinUpdateTime len + 38) + 6

private theorem scanTrialMinima_at {len : ℕ} (trials : List ℕ) (read : ℕ → Vector ℕ len)
    (initial : Vector ℕ len) (i : Fin len) :
    (scanTrialMinima trials read initial).get i =
      trials.foldl (fun m q => min m ((read q).get i)) (initial.get i) := by
  induction trials generalizing initial with
  | nil => rfl
  | cons q qs ih =>
    change (scanTrialMinima qs read (Vector.ofFn fun j => min (initial.get j) ((read q).get j))).get i =
      qs.foldl (fun m q => min m ((read q).get i)) (min (initial.get i) ((read q).get i))
    rw [ih]
    congr 1
    change (Vector.ofFn fun j => min (initial.get j) ((read q).get j))[i.val] = _
    simp

/-- The oracle callback is called with the ordinary upstream arguments.
Its only extra obligation is to preserve the cells before its output buffer,
which follows from the oracle's frame contract on a correctly laid out call. -/
theorem trialMinScan_meets
    {lim : Limits} {P : Program} {pEntry pOracle pMin d n U ab bc ac s mins cnt top base guard len time cap : ℕ}
    {μ : ℕ → ℤ} (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[pEntry]? = some (trialMinScanBody pOracle pMin))
    (hminEntry : P[pMin]? = some trialMinUpdateBody) (hdepth : d < lim.depth)
    (hlist : Seg μ base (List.map (fun p : ℕ => (p : ℤ)) state.remaining))
    (hbase : base+state.remaining.length ≤ guard) (hguard : guard ≤ mins)
    (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hinit : ∀ i < len, μ (mins+i) = (cap : ℤ))
    (horacle : ∀ j (hj : j < state.remaining.length) (ν : ℕ → ℤ), Kept μ ν guard →
      Meets lim P pOracle (d+1)
        [n,U,ab,bc,ac,s,(state.modulus*state.remaining[j] : ℕ),cnt,top] ν time
        (fun _ ν' => Kept ν ν' cnt ∧
          ∀ i < len, ν' (cnt+i) = ((read (state.modulus*state.remaining[j]))[i]?.getD 0 : ℕ))) :
    Meets lim P pEntry d [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ μ' => Kept μ μ' guard ∧ ∀ i : Fin len, μ' (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)) := by
  apply Meets.of_body hentry
  let trials := state.remaining
  let args : List ℤ := [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,trials.length]
  let low (j i : ℕ) := (trials.take j).foldl (fun m q => min m ((read (state.modulus*q))[i]?.getD 0)) cap
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ dummy ν, σ = ⟨frame (args ++ [(j : ℤ),dummy]), ν⟩ ∧ Kept μ ν guard ∧
      ∀ i < len, ν (mins+i) = (low j i : ℤ)
  have hlenword : (trials.length : ℤ) ≤ lim.word := by dsimp [trials]; omega
  unfold trialMinScanBody trialMinScanTime
  refine (Ends.for (Q := Inv trials.length) Inv trials.length
    (time + trialMinUpdateTime len + 30) ?_ ?_ ?_ ?_ hlenword ?_).mono le_rfl ?_
  · refine ⟨0, μ, ?_, .refl, ?_⟩
    · simp [args, update_frame_setLocal]
      exact (frame_append_zeros [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,trials.length,0] 1).symm
    · simpa [low] using hinit
  · rintro j σ hj _ ⟨dummy,ν,rfl,hkept,hminsRead⟩
    have hj' : j < state.remaining.length := hj
    have hlistRead : ν (base+j) = (state.remaining[j] : ℤ) := by
      rw [hkept _ (by omega)]
      have hs : j < (List.map (fun p : ℕ => (p : ℤ)) state.remaining).length := by
        rw [List.length_map]
        exact hj'
      rw [hlist j hs, List.getElem_map]
    have hprod := hmprod state.remaining[j] (List.getElem_mem hj')
    have hnneg : (0 : ℤ) ≤ (state.modulus : ℤ)*state.remaining[j] := by positivity
    have ho := horacle j hj ν hkept
    light_call ho using args, hlistRead, Nat.cast_mul with unused ν' hout
    have hminRead : ∀ i < len, ν' (mins+i) = (low j i : ℤ) := fun i hi =>
      (hout.1 _ (by omega)).trans (hminsRead i hi)
    have hsep : Apart mins len cnt len := Or.inl hmins
    have he := trialMinUpdate_meets (d := d+1) (low j)
      (fun i => (read (state.modulus*trials[j]))[i]?.getD 0) hminEntry
      hminRead hout.2 (hmins.trans (by omega)) hcnt hsep hwords
    light_call he using args with ret ν'' hfinal
    have hstep (i : ℕ) : low (j+1) i = min (low j i) ((read (state.modulus*trials[j]))[i]?.getD 0) := by
      unfold low
      rw [List.take_add_one]
      simp only [List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
        List.foldl_cons,List.foldl_nil]
    refine ⟨by simp [args],ret,ν'', ?_, ?_, ?_⟩
    · simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro i hi
      exact (hfinal.2 _ (Or.inl (by omega))).trans ((hout.1 _ (by omega)).trans (hkept i hi))
    · intro i hi
      rw [hstep]
      exact hfinal.1 i hi
  · intro σ _ h
    exact h
  · rintro j σ _ _ ⟨dummy,ν,rfl,_,_⟩
    simp [args]
  · simp [Expr.cost,trials]
    ring_nf
    exact le_rfl
  · rintro σ ⟨dummy,ν,rfl,hkept,hr⟩
    refine ⟨hkept, ?_⟩
    intro i
    rw [scanTrialMinima_at]
    have hv (q : ℕ) :
        (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0).get i =
          (read (state.modulus*q))[i.val]?.getD 0 := by
      change (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)[i.val] = _
      simp
    have hc : (Vector.replicate len cap).get i = cap := by
      change (Vector.replicate len cap)[i.val] = _
      simp
    simp_rw [hv,hc]
    simpa only [low,List.take_length] using hr i.val i.isLt


open Light.Filter2

/-- Adapt an upstream counting-oracle call to the final scan's streaming
payload and lower-frame contract. -/
theorem trialMinScan_oracleCall {P₀ R : Program} {p : ℕ} {To : List ℕ → ℕ}
    {need : List ℕ → Need} (hsol : SolvesN oracleTask P₀ p To need)
    {lim : Limits} {d top time len : ℕ} (x : OracleInst) {μ : ℕ → ℤ}
    (a : Array ℕ)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top d)
    (htime : To (oracleTask.pars x) ≤ time) (hlen : len = x.len)
    (hread : ∀ i < len, a[i]?.getD 0 = cntOf x.n x.s x.p x.AB x.BC x.AC i) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ time
      (fun _ μ' => Kept μ μ' x.cnt ∧ ∀ i < len, μ' (x.cnt+i) = (a[i]?.getD 0 : ℕ)) := by
  have he := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at he
  refine he.mono htime ?_
  rintro _ μ' ⟨hseg,hframe⟩
  refine ⟨fun i hi => hframe i ⟨by have := hpre.belowCnt; omega, Or.inl hi⟩, ?_⟩
  intro i hi
  rw [hread i hi]
  have hj : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
    rwa [upstreamCntList_length, ← hlen]
  simpa [cntList] using hseg i hj


/-- Call the streamed minima scan, then classify its result. The trailing
arguments locate the output codes, saved winning payload, and cutoff. -/
def finalTrialCertBody (pScan pClassify : ℕ) : Stmt :=
  .call pScan [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 16 ;;
  .call pClassify [v 13,v 7,v 14,v 10,v 12,v 15] 17 ;;
  .set 0 (k 0)

theorem finalTrialCert_meets
    {lim : Limits} {P : Program} {pEntry pScan pClassify d n U ab bc ac s mins cnt top base guard len cap time
      dst winning cutoff classTime : ℕ} {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[pEntry]? = some (finalTrialCertBody pScan pClassify))
    (hdepth : d < lim.depth) (hword : 0 ≤ lim.word)
    (hscan : Meets lim P pScan (d+1)
      [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ μ' => Kept μ μ' guard ∧ ∀ i : Fin len, μ' (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)))
    (hclass : ∀ ν, Kept μ ν guard →
      (∀ i : Fin len, ν (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)) →
      Meets lim P pClassify (d+1) [dst,mins,winning,len,state.remaining.length,cutoff] ν classTime
        (fun _ ν' => Post 0 ν')) :
    Meets lim P pEntry d
      [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length,dst,winning,cutoff] μ
      (trialMinScanTime state.remaining.length len time + classTime + 25) Post := by
  apply Meets.of_body hentry
  unfold finalTrialCertBody
  light_call hscan with unused ν hs
  have hc := hclass ν hs.1 hs.2
  light_call hc with unused₂ ν' hc'
  light_set 0
  simpa [frame,setLocal] using hc'

end APSPResearch

end

/-! ### merged from `UpstreamPrimeChoose` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Evaluate one trial modulus and aggregate its block counts by group.
The row address is supplied by the caller's live-pool scan. -/
def primeTrialRowBody (pOracle pAggr : ℕ) : Stmt :=
  .call pOracle [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 13 ;;
  .call pAggr [v 7, v 9, v 10, v 11, v 12] 0

theorem primeTrialRow_meets {lim : Limits} {P : Program}
    {d entry pOracle pAggr n U ab bc ac s modulus cnt top act dst N m cmax oracleTime : ℕ}
    {μ : ℕ → ℤ} {A : ℕ → Bool} {c : ℕ → ℕ}
    (hentry : P[entry]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : P[pAggr]? = some aggrBody)
    (horacle : Meets lim P pOracle (d+1) [n,U,ab,bc,ac,s,modulus,cnt,top] μ oracleTime
      fun _ μ' => Arr μ' cnt (m*N) (fun i => (c i : ℤ)) ∧
        Arr μ' act (m*N) (fun i => bitB (A i)) ∧ Kept μ μ' cnt)
    (hc : ∀ i < m*N, c i ≤ cmax)
    (hsa : act+m*N ≤ lim.space) (hsc : cnt+m*N ≤ lim.space)
    (hsd : dst+N ≤ lim.space) (hda : Apart dst N act (m*N))
    (hdc : Apart dst N cnt (m*N)) (hbelow : dst ≤ cnt)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((m*cmax+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,dst,N,m] μ
      (oracleTime+tAggr N m+50) fun _ μ' =>
      Arr μ' dst N (fun g => (aggrSum N g A c m : ℤ)) ∧ Kept μ μ' dst := by
  apply Meets.of_body hentry
  unfold primeTrialRowBody
  refine Ends.callToThen horacle ?_ ?_ hdepth ?_
  · rintro ret μ' ⟨hcnt, hact, hkept⟩
    refine Ends.callTo (aggr_meets haggr hact hcnt hc hsa hsc hsd hda hdc hw hword) ?_ ?_ hdepth ?_
    · rintro _ final ⟨harr, hframe⟩
      refine ⟨harr, fun i hi => ?_⟩
      exact (hframe i (Or.inl hi)).trans (hkept i (by omega))
    · light_side
    · light_time
  · light_side
  · light_time

/-- Feed the original counting-oracle ABI into a trial row. The active
marks lie below the count buffer and survive the oracle call. -/
theorem primeTrialRow_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pOracle pAggr top act dst N m oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ} {A : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top (d+1))
    (htime : To (oracleTask.pars x) ≤ oracleTime) (hlen : x.len = m*N)
    (hact : Arr μ act (m*N) fun i => bitB (A i))
    (hsa : act+m*N ≤ x.cnt) (hsc : x.cnt+m*N ≤ lim.space)
    (hsd : dst+N ≤ lim.space) (hda : Apart dst N act (m*N))
    (hdc : Apart dst N x.cnt (m*N)) (hbelow : dst ≤ x.cnt)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim (P₀ ++ R) entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top,act,dst,N,m] μ
      (oracleTime+tAggr N m+50) fun _ μ' =>
      Arr μ' dst N (fun g => (aggrSum N g A (cntOf x.n x.s x.p x.AB x.BC x.AC) m : ℤ)) ∧
        Kept μ μ' dst := by
  have hcall := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) pOracle (d+1)
    [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at hcall
  have htop := hpre.belowCnt
  have hcnt : x.cnt ≤ lim.space := by omega
  refine primeTrialRow_meets hentry haggr (hcall.mono htime ?_) (fun i _ => cntOf_le_s _ _)
    (hsa.trans hcnt) hsc hsd hda hdc hbelow hw hword hdepth
  rintro _ μ' ⟨hseg, hframe⟩
  have hkept : Kept μ μ' x.cnt := fun i hi => hframe i ⟨by omega, Or.inl hi⟩
  refine ⟨?_, fun i hi => (hkept _ (by omega)).trans (hact i hi), hkept⟩
  intro i hi
  have hidx : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
    rwa [upstreamCntList_length, hlen]
  simpa [cntList] using hseg i hidx

/-- Fill the trial table in pool order. The table is allocated before the
oracle's output buffer so later trials preserve every completed row. -/
def primeTrialScanBody (pRow : ℕ) : Stmt :=
  Stmt.for 15 (v 14) (
    .call pRow [v 0, v 1, v 2, v 3, v 4, v 5,
      v 6 *' M (v 13 +' v 15), v 7, v 8, v 9, v 10 +' v 15 *' v 11, v 11, v 12] 16) ;;
  .set 0 (k 0)

theorem primeTrialScan_meets {lim : Limits} {P : Program}
    {d entry pRow n U ab bc ac s modulus cnt top act gt N m base Q rowTime : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeTrialScanBody pRow))
    (hpool : ∀ i < Q, μ (base+i) = (pool i : ℤ))
    (hbase : base+Q ≤ gt) (htable : gt+Q*N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hprime : ∀ i < Q, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i < Q, (modulus : ℤ)*pool i ≤ lim.word)
    (hQ : (Q : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hrow : ∀ i < Q, ∀ μ' : ℕ → ℤ, Kept μ μ' gt →
      Meets lim P pRow (d+1) [n,U,ab,bc,ac,s,((modulus*pool i : ℕ) : ℤ),cnt,top,
        act,((gt+i*N : ℕ) : ℤ),N,m] μ' rowTime fun _ μ'' =>
        Arr μ'' (gt+i*N) N (fun g => (G i g : ℤ)) ∧ Kept μ' μ'' (gt+i*N)) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,Q] μ
      (Q*(rowTime+100)+20) fun _ μ' =>
      Kept μ μ' gt ∧ ∀ i < Q, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ) := by
  apply Meets.of_body hentry
  unfold primeTrialScanBody
  refine Ends.next (Q*(rowTime+100)+10) (Ends.forScratch [16]
    (fun j μ' => Kept μ μ' gt ∧ ∀ i < j, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ))
    Q (rowTime+80) ⟨fun _ _ => rfl, by simp⟩ ?_ ?_ ?_ (by simp) (by simp) ?_ ?_) ?_
  · rintro j loc μ' hj ⟨hkept, hprior⟩
    have hp := (hkept (base+j) (by omega)).trans (hpool j hj)
    have hjN : (j+1)*N ≤ Q*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hjN
    have hword := hprime j hj
    have hproduct := hprod j hj
    have hnonneg : 0 ≤ (modulus : ℤ)*pool j := by positivity
    refine Ends.callTo (hrow j hj μ' hkept) ?_ ?_ hdepth ?_
    · rintro _ μ'' ⟨harr, hframe⟩
      refine ⟨fun i hi => (hframe i (by omega)).trans (hkept i hi), ?_⟩
      intro i hi g hg
      by_cases hij : i = j
      · subst i
        simpa [Nat.add_assoc] using harr g hg
      · have hbound : (i+1)*N ≤ j*N := Nat.mul_le_mul_right N (by omega)
        rw [Nat.add_mul, one_mul] at hbound
        exact (hframe _ (by omega)).trans (hprior i (by omega) g hg)
    · light_side [hp]
    · light_time
  · intro loc μ' hμ'
    exact Ends.setTo 0 hμ' (by light_side) (by light_time)
  · intros
    simp only [refreshLocals]
    light_side
  · omega
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left Q (show 1+(rowTime+80)+7 ≤ rowTime+100 by omega)
    omega
  · light_time

/-- Instantiate the trial scan with the original oracle task, using only
the current pool entries and the input matrices preserved by previous rows. -/
theorem primeTrialScan_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pRow pOracle pAggr top act gt N m base Q modulus oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt)
    (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i < Q, μ (base+i) = (pool i : ℤ))
    (hact : Arr μ act (m*N) (fun i => bitB (A i)))
    (hbase : base+Q ≤ gt) (hacts : act+m*N ≤ gt) (htable : gt+Q*N ≤ x.cnt)
    (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hQ : (Q : ℤ) ≤ lim.word)
    (hprime : ∀ i < Q, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i < Q, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hneed : ∀ i < Q, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+2))
    (htime : ∀ i < Q, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,Q] μ
      (Q*(oracleTime+tAggr N m+150)+20) fun _ mem =>
      Kept μ mem gt ∧ ∀ i < Q, ∀ g < N, mem (gt+(i*N+g)) =
        (aggrSum N g A (cntOf x.n x.s (modulus*pool i) x.AB x.BC x.AC) m : ℤ) := by
  have hdepth' : d < lim.depth := by omega
  have ht : oracleTime+tAggr N m+150 = (oracleTime+tAggr N m+50)+100 := by omega
  rw [ht]
  refine primeTrialScan_meets hentry hpool hbase (by omega) hw hprime
    (fun i hi => (hprod i hi).2) hQ hdepth' ?_
  · intro i hi mem hk
    let xi : OracleInst := { x with p := modulus*pool i }
    have hxi : xi.cnt = x.cnt := rfl
    have hmul : (i+1)*N ≤ Q*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hab := htri.belowAB
    have hbc := htri.belowBC
    have hac := htri.belowAC
    have hpre : xi.Pre mem top :=
      { toPre := (htri.keep hk).mono (by omega)
        s_pos := hwidth
        s_le := hwidthN
        p_pos := (hprod i hi).1
        belowCnt := by change x.cnt+x.len ≤ top; omega
        apartAB := Or.inl (by change x.ab+x.n*x.n ≤ x.cnt; omega)
        apartBC := Or.inl (by change x.bc+x.n*x.n ≤ x.cnt; omega)
        apartAC := Or.inl (by change x.ac+x.n*x.n ≤ x.cnt; omega) }
    have ha : Arr mem act (m*N) (fun i => bitB (A i)) :=
      fun k hk' => (hk _ (by omega)).trans (hact k hk')
    exact primeTrialRow_of_oracle xi hrow haggr hsol hpre (hneed i hi) (htime i hi)
      hlen ha (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (by omega) hw hword hdepth

/-- Select a minimum-cost live prime from prepared trial counts.
Arguments are pool base, last live index, modulus, trial table, done flags,
and the number of groups. -/
def primeChooseBody (pArgmin pSelect : ℕ) : Stmt :=
  .call pArgmin [v 3, v 4, v 5, v 1 +' k 1] 6 ;;
  .call pSelect [v 0, v 6, v 1, v 2] 0

theorem primeChoose_meets {lim : Limits} {P : Program}
    {d entry pArgmin pSelect pErase base last modulus gt done N vmax : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {D : ℕ → Bool} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : P[pArgmin]? = some argminBody)
    (hselect : P[pSelect]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hG : ∀ t ≤ last, ∀ g < N, μ (gt + (t * N + g)) = G t g)
    (hGb : ∀ t ≤ last, ∀ g < N, G t g ≤ vmax)
    (hsd : done+N ≤ lim.space) (hsg : gt+(last+1)*N ≤ lim.space)
    (hspace : base+last < lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((N*vmax+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, (modulus : ℤ) * pool i ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [base,last,modulus,gt,done,N] μ (tArgmin N (last+1)+100) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D G chosen N ≤ remSum D G t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeChooseBody
  refine Ends.callToThen (argmin_meets (d := d+1) hargmin hdone
    (fun t ht => hG t (by omega)) (fun t ht => hGb t (by omega)) hsd hsg hw hword) ?_ ?_ (by omega) ?_
  · rintro ret μ' ⟨rfl, chosen, rfl, hmin⟩
    obtain ⟨hchosen, hmin⟩ := hmin (by omega)
    have hc : chosen ≤ last := by omega
    refine Ends.callTo
      (primeSelect_meets hselect herase hpool hdistinct hc hspace hw
        (hprime last le_rfl) hmod (hprime chosen hc) (hprod chosen hc) hdepth)
      (fun _ _ h => ⟨chosen, hc, fun t ht => hmin t (by omega), h⟩) ?_ (by omega) ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Run the full trial scan, then select and delete one prime.
The caller supplies the last live index, so the scan has at least one row. -/
def primeGreedyRoundBody (pScan pChoose : ℕ) : Stmt :=
  .call pScan [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11,
    v 12, v 13, v 14 +' k 1] 16 ;;
  .call pChoose [v 13, v 14, v 6, v 10, v 15, v 11] 0

theorem primeGreedyRound_meets {lim : Limits} {P : Program}
    {d entry pScan pChoose pArgmin pSelect pErase n U ab bc ac s modulus cnt top act gt
      N m base last done vmax rowTime : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {D : ℕ → Bool} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan :
      Meets lim P pScan (d+1) [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,
        ((last+1 : ℕ) : ℤ)] μ
        ((last+1)*(rowTime+100)+20) fun _ μ' =>
        Kept μ μ' gt ∧ ∀ i ≤ last, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ))
    (hchoose : P[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : P[pArgmin]? = some argminBody)
    (hselect : P[pSelect]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hGb : ∀ t ≤ last, ∀ g < N, G t g ≤ vmax)
    (hsd : done+N ≤ gt) (hbase : base+last < gt) (hsg : gt+(last+1)*N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((N*vmax+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, (modulus : ℤ) * pool i ≤ lim.word)
    (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(rowTime+100)+tArgmin N (last+1)+180) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D G chosen N ≤ remSum D G t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧
      (∀ a < gt, Outside base (last+1) a → μ' a = μ a) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeGreedyRoundBody
  have hgt : gt ≤ lim.space := by omega
  refine Ends.callToThen hscan ?_ ?_ (by omega) ?_
  · rintro _ μ' ⟨hkept, hrows⟩
    have hp : ∀ i ≤ last, μ' (base+i) = (pool i : ℤ) :=
      fun i hi => (hkept _ (by omega)).trans (hpool i hi)
    have hd : Arr μ' done N fun g => bitB (D g) :=
      fun i hi => (hkept _ (by omega)).trans (hdone i hi)
    refine Ends.callTo (primeChoose_meets hchoose hargmin hselect herase hp hdistinct hd hrows hGb
      (hsd.trans hgt) hsg (hbase.trans_le hgt) hw hword hmod hprime hprod (by omega))
      ?_ ?_ (by omega) ?_
    · rintro ret μ'' ⟨chosen, hc, hmin, hret, hframe, hlive⟩
      exact ⟨chosen, hc, hmin, hret, fun a ha hout => (hframe a hout).trans (hkept a ha), hlive⟩
    · light_side
    · light_time
  · have hQ : ((last+1 : ℕ) : ℤ) ≤ lim.word := by
      push_cast at hword ⊢
      have : (0 : ℤ) ≤ (N : ℤ)*vmax := by positivity
      omega
    light_side
  · light_time

/-- Score rows for the actual block-major modular oracle. -/
def primeOracleRows (x : OracleInst) (N m modulus : ℕ) (pool : ℕ → ℕ)
    (A : ℕ → Bool) (t g : ℕ) : ℕ :=
  aggrSum N g A (cntOf x.n x.s (modulus*pool t) x.AB x.BC x.AC) m

/-- The oracle's per-block cap supplies the argmin score bound for every
trial simultaneously, independent of the modulus or active mask. -/
theorem primeOracleRows_le (x : OracleInst) (N m modulus : ℕ) (pool : ℕ → ℕ)
    (A : ℕ → Bool) (t g : ℕ) :
    primeOracleRows x N m modulus pool A t g ≤ m*x.s :=
  aggrSum_le N g A m (fun i _ => cntOf_le_s _ (i*N+g))

/-- Compose the live-pool scan directly with selection and deletion. -/
theorem primeGreedyRound_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base last modulus done oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A D : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt) (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hact : Arr μ act (m*N) (fun i => bitB (A i))) (hdone : Arr μ done N (fun i => bitB (D i)))
    (hbase : base+last < gt) (hacts : act+m*N ≤ gt) (hdones : done+N ≤ gt)
    (htable : gt+(last+1)*N ≤ x.cnt) (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*x.s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+2 < lim.depth)
    (hneed : ∀ i ≤ last, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+3))
    (htime : ∀ i ≤ last, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(oracleTime+tAggr N m+150)+tArgmin N (last+1)+180) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D (primeOracleRows x N m modulus pool A) chosen N ≤
        remSum D (primeOracleRows x N m modulus pool A) t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧
      (∀ a < gt, Outside base (last+1) a → μ' a = μ a) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  have hQ : ((last+1 : ℕ) : ℤ) ≤ lim.word := by
    have hnonneg : 0 ≤ (N : ℤ)*(m*x.s : ℕ) := by positivity
    push_cast at hscore hnonneg ⊢
    omega
  have ht : oracleTime+tAggr N m+150 = (oracleTime+tAggr N m+50)+100 := by omega
  rw [ht]
  refine primeGreedyRound_meets hentry ?_ hchoose hargmin hselect herase hpool hdistinct hdone
    (fun i _ g _ => primeOracleRows_le x N m modulus pool A i g) hdones hbase (by omega)
    hw hscore hmod hprime (fun i hi => (hprod i hi).2) hdepth
  rw [← ht]
  have hs := primeTrialScan_of_oracle (d := d+1) x hscan hrow haggr hsol htri hwidth hwidthN hlen
    (fun i hi => hpool i (by omega)) hact (by omega) hacts htable hcnt htop hw hQ
    (fun i hi => hprime i (by omega)) (fun i hi => hprod i (by omega)) hword hdepth
    (fun i hi => hneed i (by omega)) (fun i hi => htime i (by omega))
  exact hs.mono le_rfl (fun _ _ ⟨hk,hrows⟩ => ⟨hk, fun i hi => hrows i (by omega)⟩)

/-- Repeat greedy selection, keeping the new modulus in local 6. The live
last index in round j is the initial last index minus j. -/
def primeGreedyLoopBody (pRound : ℕ) : Stmt :=
  Stmt.for 17 (v 16) (
    .call pRound [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14 -' v 17,v 15] 6) ;;
  .set 0 (v 6)

theorem primeGreedyLoop_meets {lim : Limits} {P : Program}
    {d entry pRound n U ab bc ac s modulus cnt top act gt N m base last done rounds roundTime : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeGreedyLoopBody pRound))
    (hstart : inv 0 modulus μ)
    (hroom : rounds ≤ last+1)
    (hrounds : (rounds : ℤ) ≤ lim.word) (hlast : (last : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hfit : ∀ j M mem, inv j M mem → (M : ℤ) ≤ lim.word)
    (hround : ∀ j < rounds, ∀ M mem, inv j M mem →
      Meets lim P pRound (d+1) [n,U,ab,bc,ac,s,M,cnt,top,act,gt,N,m,base,
        ((last-j : ℕ) : ℤ),done] mem roundTime fun ret mem' =>
        ∃ M' : ℕ, ret = (M' : ℤ) ∧ inv (j+1) M' mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds] μ
      (rounds*(roundTime+100)+20) fun ret mem =>
      ∃ M : ℕ, ret = (M : ℤ) ∧ inv rounds M mem := by
  apply Meets.of_body hentry
  unfold primeGreedyLoopBody
  refine Ends.next (rounds*(roundTime+100)+10) (Ends.for
    (fun j σ => ∃ M : ℕ,
      σ.loc = frame [n,U,ab,bc,ac,s,M,cnt,top,act,gt,N,m,base,last,done,rounds,j] ∧
      inv j M σ.mem) rounds (roundTime+80) ?_ ?_ ?_ ?_ hrounds ?_) ?_
  · refine ⟨modulus, ?_, hstart⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j ⟨loc,mem⟩ hj _ ⟨M,rfl,hinv⟩
    have hjlast : j ≤ last := by omega
    refine Ends.callTo (hround j hj M mem hinv) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨M', rfl, hnext⟩
      refine ⟨by simp, M', ?_, hnext⟩
      rw [update_frame_setLocal]
      simp [setLocal]
    · light_side
    · light_time
  · rintro ⟨loc,mem⟩ _ ⟨M,rfl,hinv⟩
    have := hfit rounds M mem hinv
    exact Ends.setTo (M : ℤ) ⟨M, rfl, hinv⟩ (by light_side) (by light_time)
  · rintro j ⟨loc,mem⟩ _ _ ⟨M,rfl,_⟩
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left rounds (show 1+(roundTime+80)+7 ≤ roundTime+100 by omega)
    omega
  · light_time

/-- Logical state for the live prefix, independent of its in-memory order. -/
structure PrimeGreedyState (initial : Finset ℕ) (base Q j modulus : ℕ)
    (mem : ℕ → ℤ) where
  selected : Finset ℕ
  selectedSubset : selected ⊆ initial
  selectedCard : selected.card = j
  modulusEq : modulus = ∏ p ∈ selected, p
  live : ℕ → ℕ
  liveRead : ∀ i < Q-j, mem (base+i) = (live i : ℤ)
  liveDistinct : ∀ i < Q-j, ∀ k < Q-j, live i = live k → i = k
  liveMem : ∀ p, (∃ i < Q-j, live i = p) ↔ p ∈ initial \ selected

theorem PrimeGreedyState.step {initial : Finset ℕ} {base Q j modulus chosen : ℕ}
    {mem mem' : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (hchosen : chosen < Q-j) (live' : ℕ → ℕ)
    (hread : ∀ i < Q-(j+1), mem' (base+i) = (live' i : ℤ))
    (hdistinct : ∀ i < Q-(j+1), ∀ k < Q-(j+1), live' i = live' k → i = k)
    (hmem : ∀ p, (∃ i < Q-(j+1), live' i = p) ↔
      (∃ i < Q-j, st.live i = p) ∧ p ≠ st.live chosen) :
    Nonempty (PrimeGreedyState initial base Q (j+1) (modulus*st.live chosen) mem') := by
  have hc := (st.liveMem (st.live chosen)).mp ⟨chosen, hchosen, rfl⟩
  obtain ⟨hin, hfresh⟩ := Finset.mem_sdiff.mp hc
  refine ⟨⟨insert (st.live chosen) st.selected, ?_, ?_, ?_, live', hread, hdistinct, ?_⟩⟩
  · exact Finset.insert_subset hin st.selectedSubset
  · rw [Finset.card_insert_of_notMem hfresh, st.selectedCard]
  · rw [Finset.prod_insert hfresh, ← st.modulusEq, mul_comm]
  · intro p
    rw [hmem, st.liveMem, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert]
    tauto

/-- Initialize the invariant from the materialized prime pool at modulus one. -/
def PrimeGreedyState.start {initial : Finset ℕ} {base Q : ℕ} {mem : ℕ → ℤ}
    (pool : ℕ → ℕ) (hread : ∀ i < Q, mem (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i < Q, ∀ k < Q, pool i = pool k → i = k)
    (hmem : ∀ p, (∃ i < Q, pool i = p) ↔ p ∈ initial) :
    PrimeGreedyState initial base Q 0 1 mem where
  selected := ∅
  selectedSubset := Finset.empty_subset _
  selectedCard := rfl
  modulusEq := by simp
  live := pool
  liveRead := hread
  liveDistinct := hdistinct
  liveMem := by simpa using hmem

/-- Initialize the logical greedy state directly from the sieve's
serialized output, with no separate enumeration premise. -/
def PrimeGreedyState.startFromPool {floor base : ℕ} {mem : ℕ → ℤ}
    (hpool : Seg mem base ((foldedPrimePoolList floor).map (fun p : ℕ => (p : ℤ)))) :
    PrimeGreedyState (foldedPrimePoolList floor).toFinset base (foldedPrimePoolList floor).length
      0 1 mem := by
  let ps := foldedPrimePoolList floor
  have hnd : ps.Nodup := (Finset.sort_nodup _ _).filter _
  have get (i : ℕ) (hi : i < ps.length) : ps.getD i 0 = ps[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine PrimeGreedyState.start (fun i => ps.getD i 0) ?_ ?_ ?_
  · intro i hi
    have hm := hpool i (by simpa [ps] using hi)
    simpa [ps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hm
  · intro i hi k hk he
    rw [get i hi, get k hk] at he
    exact hnd.getElem_inj_iff.mp he
  · intro p
    change (∃ i < ps.length, ps.getD i 0 = p) ↔ p ∈ ps.toFinset
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, he⟩
      exact List.mem_iff_getElem.mpr ⟨i, hi, (get i hi).symm.trans he⟩
    · rintro hp
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
      exact ⟨i, hi, (get i hi).trans he⟩

/-- A modulus assembled from at most the allotted number of pool primes. -/
def FullFoldScheduledModulus (floor maxFactors modulus : ℕ) : Prop :=
  ∃ factors : List ℕ, factors.length ≤ maxFactors ∧ factors.prod = modulus ∧
    ∀ p ∈ factors, p ∈ foldedPrimePoolList floor

theorem PrimeGreedyState.scheduledModulus {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    {maxFactors : ℕ} (hj : j ≤ maxFactors) :
    FullFoldScheduledModulus floor maxFactors modulus := by
  refine ⟨st.selected.toList,by simpa [st.selectedCard] using hj,?_,?_⟩
  · simp [Finset.prod_toList,st.modulusEq]
  · intro p hp
    exact List.mem_toFinset.mp (st.selectedSubset (Finset.mem_toList.mp hp))

theorem PrimeGreedyState.scheduledTrial {floor base Q j modulus i : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    (hi : i < Q-j) {maxFactors : ℕ} (hj : j+1 ≤ maxFactors) :
    FullFoldScheduledModulus floor maxFactors (modulus*st.live i) := by
  refine ⟨st.selected.toList ++ [st.live i],by simpa [st.selectedCard] using hj,?_,?_⟩
  · simp [Finset.prod_toList,st.modulusEq]
  · intro p hp
    simp only [List.mem_append,Finset.mem_toList,List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact List.mem_toFinset.mp (st.selectedSubset hp)
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp
        ((st.liveMem _).mp ⟨i,hi,rfl⟩)).1

/-- The modulus used by a real scan row has the certified phase exponent
for exactly one factor beyond the number of completed greedy rounds. -/
theorem PrimeGreedyState.trialRate
    {n cutoff gapBits base Q j modulus i : ℕ} {mem : ℕ → ℤ}
    (hn : 1 ≤ n) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (st : PrimeGreedyState
      (foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
        (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)).toFinset
      base Q j modulus mem)
    (hi : i < Q-j) :
    let phase := fullFoldWitnessBlockExponent * ((j+1 : ℕ) : ℝ) / fullFoldWitnessPrimeRounds
    (n : ℝ)^phase ≤ ((modulus*st.live i : ℕ) : ℝ) ∧
    ((modulus*st.live i : ℕ) : ℝ) ≤
      (4*cutoff+144*gapBits)^(j+1) * (n : ℝ)^phase := by
  let factors := st.selected.toList ++ [st.live i]
  have hlen : factors.length = j+1 := by simp [factors, st.selectedCard]
  have hprod : factors.prod = modulus*st.live i := by
    simp [factors, Finset.prod_toList, st.modulusEq]
  have hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits
      (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds) := by
    intro p hp
    simp only [factors, List.mem_append, Finset.mem_toList, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact List.mem_toFinset.mp (st.selectedSubset hp)
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp
        ((st.liveMem _).mp ⟨i, hi, rfl⟩)).1
  have h := fullFoldWitnessSchedule_rate hn hcutoff hgap factors hpool
  dsimp only at h ⊢
  rw [hlen, hprod] at h
  exact ⟨h.1, h.2.1⟩

/-- The score table aggregates exactly the witnesses of active incidences
in groups whose outcome has yet to be determined. -/
theorem remSum_eq_taggedWitnessCount {W : Type*} [DecidableEq W]
    (N blocks t modulus : ℕ) (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (block : ℕ → Finset W) (gap : ℕ → W → ℤ)
    (hrow : ∀ g < N, G t g = aggrSum N g A c blocks)
    (hcount : ∀ g < N, ∀ b < blocks,
      c (b*N+g) = totalWitnessCount (block (b*N+g)) (gap (b*N+g)) modulus) :
    remSum D G t N =
      totalWitnessCount
        (((Finset.range N).filter fun g => D g = false).sigma fun g =>
          ((Finset.range blocks).filter fun b => A (b*N+g) = true).sigma fun b => block (b*N+g))
        (fun w => gap (w.2.1*N+w.1) w.2.2) modulus := by
  unfold remSum totalWitnessCount
  simp only [Finset.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg
  cases D g
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [hrow g (Finset.mem_range.mp hg)]
    unfold aggrSum
    apply Finset.sum_congr rfl
    intro b hb
    rw [hcount g (Finset.mem_range.mp hg) b (Finset.mem_range.mp hb)]
    cases A (b*N+g) <;> simp [totalWitnessCount]
  · simp

/-- Reading by groups or by contiguous blocks visits exactly the same
incidence indices. -/
private theorem sum_blockMajor (N blocks : ℕ) (f : ℕ → ℕ) :
    (∑ g ∈ Finset.range N, ∑ b ∈ Finset.range blocks, f (b*N+g)) =
      ∑ i ∈ Finset.range (blocks*N), f i := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    simp only [Finset.sum_range_succ (n := b), Finset.sum_add_distrib]
    rw [ih, Nat.add_mul, one_mul, Finset.sum_range_add]

/-- When active incidences belong to unmarked pairs, the runtime argmin
score is the count over the same flat incidence set used for certification. -/
theorem remSum_eq_activeWitnessCount {W : Type*} [DecidableEq W]
    (N blocks t modulus : ℕ) (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (block : ℕ → Finset W) (gap : ℕ → W → ℤ)
    (hunmarked : ∀ g < N, ∀ b < blocks, A (b*N+g) = true → D g = false)
    (hrow : ∀ g < N, G t g = aggrSum N g A c blocks)
    (hcount : ∀ i < blocks*N, c i = totalWitnessCount (block i) (gap i) modulus) :
    remSum D G t N =
      totalWitnessCount (((Finset.range (blocks*N)).filter fun i => A i = true).sigma block)
        (fun w => gap w.1 w.2) modulus := by
  unfold remSum
  calc
    _ = ∑ g ∈ Finset.range N, ∑ b ∈ Finset.range blocks,
        if A (b*N+g) then c (b*N+g) else 0 := by
      apply Finset.sum_congr rfl
      intro g hg
      have hg' := Finset.mem_range.mp hg
      rw [hrow g hg']
      unfold aggrSum
      cases hd : D g
      · simp
      · simp only [ite_true]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have ha : A (b*N+g) = false := by
          cases he : A (b*N+g)
          · rfl
          · have := hunmarked g hg' b (Finset.mem_range.mp hb) he
            simp [hd] at this
        simp [ha]
    _ = ∑ i ∈ Finset.range (blocks*N), if A i then c i else 0 :=
      sum_blockMajor N blocks (fun i => if A i then c i else 0)
    _ = _ := by
      unfold totalWitnessCount
      simp only [Finset.sum_sigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcount i (Finset.mem_range.mp hi)]
      rfl

/-- Transfer the executable argmin guarantee to the contraction theorem,
regardless of the order in which the live pool is stored. -/
theorem PrimeGreedyState.contract {W : Type*}
    {initial : Finset ℕ} {base Q j modulus chosen P U cutoff : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hc : chosen < Q-j) (hmin : ∀ t < Q-j, score chosen ≤ score t)
    (hscore : ∀ t < Q-j, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (initial \ st.selected).card *
      (falseWitnesses witnesses gap (modulus*st.live chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card := by
  apply minimizingPrime_contract _ witnesses gap modulus P U cutoff hP hU
    (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1)
    (fun p hp => hlarge p (Finset.mem_sdiff.mp hp).1) hbound
  intro p hp
  obtain ⟨t, ht, rfl⟩ := (st.liveMem p).mpr hp
  rw [← hscore chosen hc, ← hscore t ht]
  exact hmin t ht

/-- Count the live primes using the actual compact RAM prefix. -/
theorem PrimeGreedyState.liveCard {initial : Finset ℕ} {base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem) :
    (initial \ st.selected).card = Q-j := by
  have he : (Finset.range (Q-j)).image st.live = initial \ st.selected := by
    ext p
    simpa only [Finset.mem_image, Finset.mem_range] using st.liveMem p
  rw [← he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk heq
  exact st.liveDistinct i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk) heq

/-- The live pool has the exact phase size, even after swap deletion. -/
theorem PrimeGreedyState.initialCard {initial : Finset ℕ} {base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem) :
    j ≤ Q → initial.card = Q := by
  intro hj
  have h := Finset.card_sdiff_add_card_eq_card st.selectedSubset
  rw [st.liveCard, st.selectedCard] at h
  omega

/-- Read the false-mass contraction in terms of the loop's live length. -/
theorem PrimeGreedyState.contract_liveLength {W : Type*}
    {initial : Finset ℕ} {base Q j modulus chosen P U cutoff : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hc : chosen < Q-j) (hmin : ∀ t < Q-j, score chosen ≤ score t)
    (hscore : ∀ t < Q-j, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (Q-j) * (falseWitnesses witnesses gap (modulus*st.live chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card := by
  simpa only [st.liveCard] using st.contract witnesses gap score hc hmin hscore
    hP hU hprime hlarge hbound

/-- Apply the dyadic density bound to the live RAM length. The proof uses
the set of selected primes, so swapping the live entries is harmless. -/
theorem primeGreedy_livePool_density (rounds : ℕ) :
    ∃ density : ℝ, 0 < density ∧ ∃ cutoff : ℕ, 2 ≤ cutoff ∧
      ∀ U gapBits blockSize : ℕ, 0 < U → Real.log U ≤ 4*density*gapBits →
      ∀ (base Q j modulus : ℕ) (mem : ℕ → ℤ),
      let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
      let root := rationalPowerBlockSize (4*blockSize) 1 rounds
      PrimeGreedyState (foldedPrimePoolList P).toFinset base Q j modulus mem →
      j ≤ rounds →
      0 < Q-j ∧ ((Nat.log P U : ℕ) : ℝ)/(Q-j : ℕ) ≤ 1/(root : ℝ) := by
  obtain ⟨density,hd,cutoff,hcut,trial⟩ := foldedPrimePool_trialBounds rounds
  refine ⟨density,hd,cutoff,hcut,?_⟩
  intro U gapBits blockSize hU hbits base Q j modulus mem
  dsimp only
  intro st hj
  obtain ⟨hne,hratio,_⟩ := trial U gapBits blockSize hU hbits st.selected
    (by rwa [st.selectedCard])
  have hpos := Finset.card_pos.mpr hne
  rw [st.liveCard] at hpos hratio
  exact ⟨hpos,hratio⟩

/-- Propagate the scalar false-mass invariant through an actual choice.
The live length in the round contract supplies the averaging divisor. -/
theorem primeGreedy_decayStep {W : Type*} {Q j modulus p cutoff : ℕ} {rate : ℝ}
    (witnesses : Finset W) (gap : W → ℤ)
    (hlive : 0 < Q-j) (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hcontract : (Q-j) * (falseWitnesses witnesses gap (modulus*p)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card)
    (hdecay : ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
      rate^j * (falseWitnesses witnesses gap 1).card) :
    ((falseWitnesses witnesses gap (modulus*p)).card : ℝ) ≤
      rate^(j+1) * (falseWitnesses witnesses gap 1).card := by
  let old := (falseWitnesses witnesses gap modulus).card
  let new := (falseWitnesses witnesses gap (modulus*p)).card
  have hliveR : (0 : ℝ) < (Q-j : ℕ) := by exact_mod_cast hlive
  have hc : ((Q-j : ℕ) : ℝ)*new ≤ (cutoff : ℝ)*old := by exact_mod_cast hcontract
  have hstep : (new : ℝ) ≤ rate*old := by
    apply le_of_mul_le_mul_left _ hliveR
    calc
      _ ≤ (cutoff : ℝ)*old := hc
      _ ≤ (rate*(Q-j : ℕ))*old := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  calc
    _ ≤ rate*old := hstep
    _ ≤ rate*(rate^j * (falseWitnesses witnesses gap 1).card) :=
      mul_le_mul_of_nonneg_left hdecay hrate
    _ = _ := by rw [pow_succ]; ring

/-- Advance the greedy-loop invariant from the concrete live-prefix
postcondition of a machine round. -/
theorem PrimeGreedyState.advance_round {W : Type*} {initial : Finset ℕ}
    {base Q j modulus last chosen P U cutoff protect gt : ℕ}
    {mem mem' : ℕ → ℤ} {rate : ℝ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hlast : last+1 = Q-j) (hc : chosen ≤ last) (hmin : ∀ t ≤ last, score chosen ≤ score t)
    (hscore : ∀ t ≤ last, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hdecay : ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
      rate^j * (falseWitnesses witnesses gap 1).card)
    (hpa : protect ≤ base) (hpg : protect ≤ gt)
    (hframe : ∀ a < gt, Outside base (last+1) a → mem' a = mem a)
    (live : ℕ → ℕ) (hread : ∀ i < last, mem' (base+i) = (live i : ℤ))
    (hdistinct : ∀ i < last, ∀ k < last, live i = live k → i = k)
    (hlive : ∀ p, (∃ i < last, live i = p) ↔
      (∃ i ≤ last, st.live i = p) ∧ p ≠ st.live chosen) :
    Nonempty (PrimeGreedyState initial base Q (j+1) (modulus*st.live chosen) mem') ∧
      ((falseWitnesses witnesses gap (modulus*st.live chosen)).card : ℝ) ≤
        rate^(j+1) * (falseWitnesses witnesses gap 1).card ∧ Kept mem mem' protect := by
  have hnew : Q-(j+1) = last := by omega
  have hchosen : chosen < Q-j := by omega
  have hstep := st.step hchosen live (by simpa only [hnew] using hread)
    (by simpa only [hnew] using hdistinct) (by
      intro p
      rw [hnew, hlive, ← hlast]
      simp only [Nat.lt_add_one_iff])
  have hcontract := st.contract_liveLength witnesses gap score hchosen
    (fun t ht => hmin t (by omega)) (fun t ht => hscore t (by omega))
    hP hU hprime hlarge hbound
  exact ⟨hstep, primeGreedy_decayStep witnesses gap (by omega) hrate hratio hcontract hdecay,
    fun i hi => hframe i (by omega) (Or.inl (by omega))⟩

end APSPResearch

end

/-! ### merged from `UpstreamEqualityMarks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Mark the pairs with an active positive incidence in one block.
The active and certificate addresses already point into that block. -/
def equalityMarkBlockBody : Stmt :=
  .for 4 (v 3)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.ite (M (v 1 +' v 4) =' k 1) (.store (v 2 +' v 4) (k 1)) .skip) .skip) ;;
  .set 0 (k 0)

theorem equalityMarkBlock_meets {lim : Limits} {P : Program}
    {d entry act cert marks N : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some equalityMarkBlockBody)
    (hact : Arr μ act N fun i => bitB (A i))
    (hcert : Arr μ cert N fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+N ≤ lim.space) (hsc : cert+N ≤ lim.space) (hsm : marks+N ≤ lim.space)
    (hda : Apart marks N act N) (hdc : Apart marks N cert N)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [act,cert,marks,N] μ (45*N+15) fun _ μ' =>
      Arr μ' marks N (fun i => bitB (D i || (A i && decide (C i = .yes)))) ∧
      SameOutside μ μ' marks N := by
  apply Meets.of_body hentry
  unfold equalityMarkBlockBody
  let f := fun i => bitB (D i || (A i && decide (C i = .yes)))
  refine Ends.next _ (Ends.forFrame (fun j mem => mem = wrote μ marks f j) N
    wrote_zero.symm ?_ ?_ (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hmem
    subst mem
    have ha : wrote μ marks f j (act+j) = bitB (A j) :=
      (wrote_rest (by omega)).trans (hact j hj)
    have hc : wrote μ marks f j (cert+j) = trialCertificateCode (C j) :=
      (wrote_rest (by omega)).trans (hcert j hj)
    have hcode : |trialCertificateCode (C j)| ≤ lim.word := by
      cases C j <;> simp [trialCertificateCode] <;> omega
    have hbit : |bitB (A j)| ≤ lim.word := by cases A j <;> simp [bitB] <;> omega
    have hskip (he : f j = bitB (D j)) : wrote μ marks f j = wrote μ marks f (j+1) :=
      (wrote_succ_of_eq (μ := μ) (dst := marks) (f := f) (j := j)
        ((hmarks j hj).trans he.symm)).symm
    refine Ends.iteLast (fun hA => ?_) (fun hA => ?_) (by light_side [ha]) (by decide)
    · have hA' : A j = true := by simpa [ha, bitB] using hA
      refine Ends.iteLast (fun hC => ?_) (fun hC => ?_) (by light_side [hc]) (by decide)
      · have hC' : C j = .yes := by
          have hh : trialCertificateCode (C j) = 1 := by simpa [hc] using hC
          cases he : C j <;> simp [he, trialCertificateCode] at hh ⊢
        refine Ends.storeTo (marks+j) 1 ⟨by simp, ?_⟩ (by light_side) (by decide)
        rw [← wrote_succ]
        simp [f, hA', hC', bitB]
      · have hC' : C j ≠ .yes := by
          have hh : trialCertificateCode (C j) ≠ 1 := by simpa [hc] using hC
          intro he
          exact hh (by simp [he, trialCertificateCode])
        exact Ends.skip ⟨by simp, hskip (by simp [f, hC'])⟩
    · have hA' : A j = false := by simpa [ha, bitB] using hA
      exact Ends.skip ⟨by simp, hskip (by simp [f, hA'])⟩
  · intro mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := marks) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := marks) (f := f) (j := N) le_rfl⟩
      (by light_side) (by light_time)

/-- Remove decided incidences and every incidence of a marked pair. -/
def equalityPruneBlockBody : Stmt :=
  .for 4 (v 3)
    (.ite (M (v 1 +' v 4) =' k 2)
      (.ite (M (v 2 +' v 4) =' k 1) (.store (v 0 +' v 4) (k 0)) .skip)
      (.store (v 0 +' v 4) (k 0))) ;;
  .set 0 (k 0)

theorem equalityPruneBlock_meets {lim : Limits} {P : Program}
    {d entry act cert marks N : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some equalityPruneBlockBody)
    (hact : Arr μ act N fun i => bitB (A i))
    (hcert : Arr μ cert N fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+N ≤ lim.space) (hsc : cert+N ≤ lim.space) (hsm : marks+N ≤ lim.space)
    (hda : Apart act N marks N) (hdc : Apart act N cert N)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [act,cert,marks,N] μ (45*N+15) fun _ μ' =>
      Arr μ' act N (fun i => bitB (A i && decide (C i = .undecided) && !D i)) ∧
      SameOutside μ μ' act N := by
  apply Meets.of_body hentry
  unfold equalityPruneBlockBody
  let f := fun i => bitB (A i && decide (C i = .undecided) && !D i)
  refine Ends.next _ (Ends.forFrame (fun j mem => mem = wrote μ act f j) N
    wrote_zero.symm ?_ ?_ (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hmem
    subst mem
    have hd : wrote μ act f j (marks+j) = bitB (D j) :=
      (wrote_rest (by omega)).trans (hmarks j hj)
    have hc : wrote μ act f j (cert+j) = trialCertificateCode (C j) :=
      (wrote_rest (by omega)).trans (hcert j hj)
    have hcode : |trialCertificateCode (C j)| ≤ lim.word := by
      cases C j <;> simp [trialCertificateCode] <;> omega
    have hbit : |bitB (D j)| ≤ lim.word := by cases D j <;> simp [bitB] <;> omega
    have hzero (he : f j = 0) :
        Function.update (wrote μ act f j) (act+j) 0 = wrote μ act f (j+1) := by
      rw [← wrote_succ, he]
    refine Ends.iteLast (fun hC => ?_) (fun hC => ?_) (by light_side [hc]) (by decide)
    · have hC' : C j = .undecided := by
        have hh : trialCertificateCode (C j) = 2 := by simpa [hc] using hC
        cases he : C j <;> simp [he, trialCertificateCode] at hh ⊢
      refine Ends.iteLast (fun hD => ?_) (fun hD => ?_) (by light_side [hd]) (by decide)
      · have hD' : D j = true := by simpa [hd, bitB] using hD
        exact Ends.storeTo (act+j) 0 ⟨by simp, hzero (by simp [f, hD', bitB])⟩
          (by light_side) (by decide)
      · have hD' : D j = false := by simpa [hd, bitB] using hD
        exact Ends.skip ⟨by simp, (wrote_succ_of_eq (μ := μ) (dst := act) (f := f) (j := j)
          (by simpa [f, hD', hC'] using hact j hj)).symm⟩
    · have hC' : C j ≠ .undecided := by
        have hh : trialCertificateCode (C j) ≠ 2 := by simpa [hc] using hC
        intro he
        exact hh (by simp [he, trialCertificateCode])
      exact Ends.storeTo (act+j) 0 ⟨by simp, hzero (by simp [f, hC', bitB])⟩
        (by light_side) (by decide)
  · intro mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := act) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := act) (f := f) (j := N) le_rfl⟩
      (by light_side) (by light_time)

/-- Pair marks after the first j blocks of a stage. -/
def equalityMarkPrefix (N : ℕ) (A D : ℕ → Bool) (C : ℕ → Certificate) : ℕ → ℕ → Bool
  | 0 => D
  | j+1 => fun g => equalityMarkPrefix N A D C j g ||
      (A (j*N+g) && decide (C (j*N+g) = .yes))

theorem equalityMarkPrefix_true (N : ℕ) (A D : ℕ → Bool) (C : ℕ → Certificate) (j g : ℕ) :
    equalityMarkPrefix N A D C j g = true ↔
      D g = true ∨ ∃ b < j, A (b*N+g) = true ∧ C (b*N+g) = .yes := by
  induction j with
  | zero => simp [equalityMarkPrefix]
  | succ j ih =>
    simp only [equalityMarkPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ((hd | ⟨b,hb,ha,hc⟩) | ⟨ha,hc⟩)
      · exact Or.inl hd
      · exact Or.inr ⟨b, by omega, ha, hc⟩
      · exact Or.inr ⟨j, by omega, ha, hc⟩
    · rintro (hd | ⟨b,hb,ha,hc⟩)
      · exact Or.inl (Or.inl hd)
      · by_cases he : b = j
        · subst b
          exact Or.inr ⟨ha,hc⟩
        · exact Or.inl (Or.inr ⟨b, by omega, ha, hc⟩)

def equalityMarkAllBody (pBlock : ℕ) : Stmt :=
  .for 5 (v 4) (
    .call pBlock [v 0 +' v 5 *' v 3, v 1 +' v 5 *' v 3, v 2, v 3] 6) ;;
  .set 0 (k 0)

theorem equalityMarkAll_meets {lim : Limits} {P : Program}
    {d entry pBlock act cert marks N blocks : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityMarkAllBody pBlock))
    (hblock : P[pBlock]? = some equalityMarkBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (blocks*(45*N+80)+20) fun _ μ' =>
      Arr μ' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)) ∧
      SameOutside μ μ' marks N := by
  apply Meets.of_body hentry
  unfold equalityMarkAllBody
  refine Ends.next (blocks*(45*N+80)+10) (Ends.forScratch [6]
    (fun j mem => Arr mem marks N (fun g => bitB (equalityMarkPrefix N A D C j g)) ∧
      SameOutside μ mem marks N) blocks (45*N+60)
    ⟨hmarks, fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hblocks ?_) ?_
  · rintro j loc mem hj ⟨hm,hframe⟩
    have hmul : (j+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have ha : Arr mem (act+j*N) N fun g => bitB (A (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hact _ (by omega)
    have hc : Arr mem (cert+j*N) N fun g => trialCertificateCode (C (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hcert _ (by omega)
    refine Ends.callTo (equalityMarkBlock_meets hblock ha hc hm (by omega) (by omega)
      hsm (by unfold Apart at *; omega) (by unfold Apart at *; omega) hw hword)
      ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hm',hf'⟩
      exact ⟨hm', fun i hi => (hf' i hi).trans (hframe i hi)⟩
    · light_side
    · light_time
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left blocks (show 1+(45*N+60)+7 ≤ 45*N+80 by omega)
    omega
  · light_time

def equalityPruneAllBody (pBlock : ℕ) : Stmt :=
  .for 5 (v 4) (
    .call pBlock [v 0 +' v 5 *' v 3, v 1 +' v 5 *' v 3, v 2, v 3] 6) ;;
  .set 0 (k 0)

/-- Apply the finished global marks to every incidence block. -/
theorem equalityPruneAll_meets {lim : Limits} {P : Program}
    {d entry pBlock act cert marks N blocks : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityPruneAllBody pBlock))
    (hblock : P[pBlock]? = some equalityPruneBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart act (blocks*N) marks N)
    (hdc : Apart act (blocks*N) cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (blocks*(45*N+80)+20) fun _ μ' =>
      Arr μ' act (blocks*N) (fun i => bitB (A i && decide (C i = .undecided) && !D (i%N))) ∧
      SameOutside μ μ' act (blocks*N) := by
  apply Meets.of_body hentry
  unfold equalityPruneAllBody
  let f := fun i => bitB (A i && decide (C i = .undecided) && !D (i%N))
  refine Ends.next (blocks*(45*N+80)+10) (Ends.forScratch [6]
    (fun j mem => Arr mem act (blocks*N) (fun i => if i < j*N then f i else bitB (A i)) ∧
      SameOutside μ mem act (blocks*N)) blocks (45*N+60)
    ⟨by simpa using hact, fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hblocks ?_) ?_
  · rintro j loc mem hj ⟨ha,hframe⟩
    have hmul : (j+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hab : Arr mem (act+j*N) N fun g => bitB (A (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, ha _ (by omega)]
      simp
    have hc : Arr mem (cert+j*N) N fun g => trialCertificateCode (C (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hcert _ (by omega)
    have hm : Arr mem marks N fun g => bitB (D g) := by
      intro g hg
      rw [hframe _ (by unfold Outside Apart at *; omega)]
      exact hmarks _ hg
    refine Ends.callTo (equalityPruneBlock_meets hblock hab hc hm (by omega)
      (by omega) hsm (by unfold Apart at *; omega) (by unfold Apart at *; omega) hw hword)
      ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hab',hf'⟩
      refine ⟨?_, fun i hi => (hf' i (by unfold Outside at *; omega)).trans (hframe i hi)⟩
      intro i hi
      change mem' (act+i) = if i < (j+1)*N then f i else bitB (A i)
      by_cases hinside : j*N ≤ i ∧ i < j*N+N
      · let g := i-j*N
        have hg : g < N := by dsimp [g]; omega
        have he : j*N+g = i := by dsimp [g]; omega
        have hmod : i % N = g := by
          rw [← he, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
        have hv := hab' g hg
        dsimp only at hv
        rw [Nat.add_assoc, he] at hv
        rw [if_pos (by rw [Nat.add_mul, one_mul]; omega)]
        simpa [f, hmod] using hv
      · rw [hf' (act+i) (by unfold Outside; omega), ha i hi]
        have he : (i < (j+1)*N) ↔ i < j*N := by rw [Nat.add_mul, one_mul]; omega
        simp [he]
    · light_side
    · light_time
  · rintro loc mem ⟨ha,hframe⟩
    exact Ends.setTo 0 ⟨fun i hi => by simpa [f, hi] using ha i hi, hframe⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left blocks (show 1+(45*N+60)+7 ≤ 45*N+80 by omega)
    omega
  · light_time

/-- Complete the inter-stage transition after the certificate scan. -/
def equalityUpdateBody (pMark pPrune : ℕ) : Stmt :=
  .call pMark [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pPrune [v 0,v 1,v 2,v 3,v 4] 0

theorem equalityUpdate_meets {lim : Limits} {P : Program}
    {d entry pMark pPrune pMarkBlock pPruneBlock act cert marks N blocks : ℕ}
    {μ : ℕ → ℤ} {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (2*(blocks*(45*N+80)+20)+40) fun _ μ' =>
      Arr μ' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)) ∧
      Arr μ' act (blocks*N) (fun i =>
        bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N))) ∧
      (∀ i, Outside marks N i → Outside act (blocks*N) i → μ' i = μ i) := by
  apply Meets.of_body hentry
  unfold equalityUpdateBody
  refine Ends.callToThen (equalityMarkAll_meets hmEntry hmBlock hact hcert hmarks
    hsa hsc hsm hda hdc hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hm,hframe⟩
    have ha : Arr mem act (blocks*N) fun i => bitB (A i) :=
      fun i hi => (hframe _ (by unfold Outside Apart at *; omega)).trans (hact i hi)
    have hc : Arr mem cert (blocks*N) fun i => trialCertificateCode (C i) :=
      fun i hi => (hframe _ (by unfold Outside Apart at *; omega)).trans (hcert i hi)
    refine Ends.callTo (equalityPruneAll_meets hpEntry hpBlock ha hc hm
      hsa hsc hsm (by unfold Apart at *; omega) hac hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨ha',hf'⟩
      exact ⟨fun i hi => (hf' _ (by unfold Outside Apart at *; omega)).trans (hm i hi), ha',
        fun i him hia => (hf' i hia).trans (hframe i him)⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- The two output arrays implement the finite-set transition used in the
stage contraction proof. -/
theorem equalityUpdate_eq_next {N blocks : ℕ} (hN : 0 < N)
    (A D : ℕ → Bool) (C : ℕ → Certificate) :
    let pair := fun i : Fin (blocks*N) => (⟨i.val % N, Nat.mod_lt _ hN⟩ : Fin N)
    let state : EqualityState (Fin (blocks*N)) (Fin N) :=
      ⟨Finset.univ.filter fun i => A i.val = true, Finset.univ.filter fun g => D g.val = true⟩
    let next := state.next pair (fun i => C i.val)
    (∀ g : Fin N, g ∈ next.marked ↔ equalityMarkPrefix N A D C blocks g.val = true) ∧
    (∀ i : Fin (blocks*N), i ∈ next.active ↔
      (A i.val && decide (C i.val = .undecided) &&
        !equalityMarkPrefix N A D C blocks (i.val % N)) = true) := by
  dsimp only
  have hm (g : Fin N) :
      g ∈ (Finset.univ.filter fun k : Fin N => D k.val = true) ∪
        ((Finset.univ.filter fun i : Fin (blocks*N) => A i.val = true).filter
          fun i => C i.val = .yes).image (fun i =>
            (⟨i.val % N, Nat.mod_lt _ hN⟩ : Fin N)) ↔
        equalityMarkPrefix N A D C blocks g.val = true := by
    rw [equalityMarkPrefix_true]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    apply or_congr_right
    constructor
    · rintro ⟨i, ⟨ha,hc⟩, hpair⟩
      have hg : i.val % N = g.val := congrArg Fin.val hpair
      have hb : i.val / N < blocks := (Nat.div_lt_iff_lt_mul hN).2 i.isLt
      have he : i.val / N * N + g.val = i.val := by
        rw [← hg, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      exact ⟨i.val / N, hb, by simpa [he] using ha, by simpa [he] using hc⟩
    · rintro ⟨b,hb,ha,hc⟩
      have hmul : (b+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      refine ⟨⟨b*N+g.val, by have := g.isLt; omega⟩, ⟨ha,hc⟩, Fin.ext ?_⟩
      change (b*N+g.val)%N = g.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt g.isLt]
  refine ⟨fun g => hm g, fun i => ?_⟩
  simp only [EqualityState.next, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [hm]
  simp [and_assoc]

/-- Memory representation and termination budget for the outer equality loop. -/
structure EqualityStageMemory {cells N : ℕ} (pair : Fin cells → Fin N)
    (z : Fin cells → ℕ) (act marks stage : ℕ) (mem : ℕ → ℤ) where
  state : EqualityState (Fin cells) (Fin N)
  activeRead : ∀ i : Fin cells, mem (act+i.val) = bitB (decide (i ∈ state.active))
  marksRead : ∀ g : Fin N, mem (marks+g.val) = bitB (decide (g ∈ state.marked))
  activeUnmarked : ∀ i ∈ state.active, pair i ∉ state.marked
  correct : state.Invariant Finset.univ pair z
  budget : 2^stage * state.active.card ≤ cells

def EqualityStageMemory.start {cells N act marks : ℕ} {mem : ℕ → ℤ}
    (pair : Fin cells → Fin N) (z : Fin cells → ℕ)
    (ha : Arr mem act cells (fun _ => bitB true))
    (hm : Arr mem marks N (fun _ => bitB false)) :
    EqualityStageMemory pair z act marks 0 mem where
  state := ⟨Finset.univ, ∅⟩
  activeRead i := by simpa using ha i i.isLt
  marksRead g := by simpa using hm g g.isLt
  activeUnmarked := by simp
  correct := EqualityState.initial_invariant Finset.univ pair z
  budget := by simp

/-- The host's two output arrays can be used as the next loop state
whenever the certificate pass establishes soundness and contraction. -/
theorem EqualityStageMemory.step {N blocks act marks stage : ℕ} (hN : 0 < N)
    {mem mem' : ℕ → ℤ} {z : Fin (blocks*N) → ℕ}
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks stage mem)
    (A D : ℕ → Bool) (C : ℕ → Certificate)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hyes : ∀ i ∈ st.state.active, C i.val = .yes → 0 < z i)
    (hno : ∀ i ∈ st.state.active, C i.val = .no → z i = 0)
    (hhalf : 2*(st.state.next (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => C i.val)).active.card ≤ st.state.active.card)
    (hm : Arr mem' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)))
    (ha : Arr mem' act (blocks*N) (fun i =>
      bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N)))) :
    Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      z act marks (stage+1) mem') := by
  let pair := fun i : Fin (blocks*N) => (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hstate : (⟨Finset.univ.filter fun i : Fin (blocks*N) => A i.val = true,
      Finset.univ.filter fun g : Fin N => D g.val = true⟩ :
      EqualityState (Fin (blocks*N)) (Fin N)) = st.state := by
    cases hs : st.state with
    | mk as ds =>
      congr 1
      · ext i
        simpa [hs] using hA i
      · ext g
        simpa [hs] using hD g
  have hp := equalityUpdate_eq_next (blocks := blocks) hN A D C
  dsimp only at hp
  rw [hstate] at hp
  have hbool {a b : Bool} (he : a = true ↔ b = true) : a = b := by
    cases a <;> cases b <;> simp_all
  refine ⟨⟨st.state.next pair (fun i => C i.val), ?_, ?_, ?_,
    EqualityState.next_invariant st.correct hyes hno, ?_⟩⟩
  · intro i
    rw [ha i i.isLt]
    apply congrArg bitB
    exact hbool (by simpa [pair] using (hp.2 i).symm)
  · intro g
    rw [hm g g.isLt]
    apply congrArg bitB
    exact hbool (by simpa [pair] using (hp.1 g).symm)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2
  · rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hhalf).trans st.budget

theorem EqualityStageMemory.final {cells N act marks : ℕ} {mem : ℕ → ℤ}
    {pair : Fin cells → Fin N} {z : Fin cells → ℕ}
    (st : EqualityStageMemory pair z act marks (Nat.log 2 cells+1) mem)
    (g : Fin N) :
    mem (marks+g.val) = 1 ↔ ∃ i : Fin cells, pair i = g ∧ 0 < z i := by
  have hc : st.state.active.card = 0 := by
    by_contra hn
    have hpow := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) cells
    exact (not_lt_of_ge (le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)) st.budget)) hpow
  rw [st.marksRead]
  simpa [bitB] using EqualityState.answer_exact st.correct (Finset.card_eq_zero.mp hc) g

/-- A certification pass need only expose the charge for each undecided
incidence. The host derives halving from the accumulated false-mass bound,
without depending on a particular order for equally good primes. -/
theorem EqualityStageMemory.step_of_charges {N blocks act marks stage : ℕ} (hN : 0 < N)
    {mem mem' : ℕ → ℤ} {z : Fin (blocks*N) → ℕ}
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks stage mem)
    (A D : ℕ → Bool) (C : ℕ → Certificate)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hyes : ∀ i ∈ st.state.active, C i.val = .yes → 0 < z i)
    (hno : ∀ i ∈ st.state.active, C i.val = .no → z i = 0)
    (falseCount : Fin (blocks*N) → ℕ) (initialMass finalMass live cutoff rounds blockSize : ℕ)
    (rate : ℝ)
    (hcharge : ∀ i ∈ st.state.active, C i.val = .undecided →
      live-cutoff ≤ cutoff*falseCount i)
    (hfinal : ∑ i ∈ st.state.active, falseCount i = finalMass)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2) (hpool : 0 < live)
    (hratio : (cutoff : ℝ) ≤ rate*live) (hdecay : (finalMass : ℝ) ≤ rate^rounds*initialMass)
    (hinitial : initialMass ≤ blockSize * st.state.active.card)
    (henough : 4*(blockSize : ℝ)*rate^(rounds+1) ≤ 1)
    (hm : Arr mem' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)))
    (ha : Arr mem' act (blocks*N) (fun i =>
      bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N)))) :
    Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      z act marks (stage+1) mem') := by
  apply EqualityStageMemory.step hN st A D C hA hD hyes hno _ hm ha
  let survivors := (st.state.next (fun i => (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N))
    (fun i => C i.val)).active
  have hsub : survivors ⊆ st.state.active := fun _ hi => (Finset.mem_filter.mp hi).1
  have hs := survivor_charge survivors falseCount live cutoff
    (fun i hi => hcharge i (hsub hi) (Finset.mem_filter.mp hi).2.1)
  have hmasses : ∑ i ∈ survivors, falseCount i ≤ finalMass := by
    rw [← hfinal]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact certificationDecay_halves initialMass finalMass live cutoff rounds _ _ blockSize rate
    hrate hhalf hpool hratio hdecay hinitial
    (hs.trans (Nat.mul_le_mul_left _ hmasses)) henough

end APSPResearch

end

/-! ### merged from `UpstreamFoldedStageInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Initialize the full-fold stage's prime pool in ascending order and its
streaming certification minima at the block-size cap.
-/

namespace APSPResearch

open Light Light.Filter2

/-- Arguments are the dyadic pool start, temporary sieve output, filtered pool
output, sieve table, minima address, payload length, and count cap. -/
def foldedStageInitBody (pSieve pFilter pFill : ℕ) : Stmt :=
  .call pSieve [k 2 *' v 0 -' k 1,v 1,v 3] 7 ;;
  .call pFilter [v 1,v 7,v 0,v 2] 8 ;;
  .call pFill [v 4,v 5,v 6] 9 ;;
  .set 0 (v 8)

def foldedStageInitTime (floor len : ℕ) : ℕ :=
  sieveTime (2*floor-1) + tPoolFilter (2*floor) + fillTime len + 32

theorem foldedStageInit_meets
    {lim : Limits} {P : Program} {pEntry pSieve pFilter pFill d fr floor tmp pool table mins len cap : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d < lim.depth) (hfloor : 0 < floor)
    (hprefix : fr ≤ tmp)
    (htmp : tmp+2*floor ≤ pool)
    (hpool : pool+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hspace : mins+len ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word) :
    Meets lim P pEntry d [floor,tmp,pool,table,mins,len,cap] μ
      (foldedStageInitTime floor len)
      (fun ret μ' => ret = ((foldedPrimePoolList floor).length : ℤ) ∧
        SegN μ' pool (foldedPrimePoolList floor) ∧
        Seg μ' mins (List.replicate len (cap : ℤ)) ∧ Kept μ μ' fr) := by
  apply Meets.of_body hentry
  have hpred : 2*floor-1+1 = 2*floor := by omega
  have hsieveLim : Sieve.Pre lim (2*floor-1) tmp table :=
    ⟨hword, by omega, by omega, by omega⟩
  have hcast : ((2*floor-1 : ℕ) : ℤ) = 2*(floor : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have htwice : (2 : ℤ)*(floor : ℤ) ≤ lim.word := by omega
  have hupper : (Nat.primesLE (2*floor-1)).card ≤ 2*floor := by
    rw [← Sieve.length_primesBelow, hpred]
    exact (List.length_filter_le _ _).trans (by simp)
  let first := (Nat.primesLE (2*floor-1)).sort (· ≤ ·)
  have hlen : first.length = (Nat.primesLE (2*floor-1)).card := Finset.length_sort _
  have hfirst (p : ℕ) (hp : p ∈ first) : p < 2*floor := by
    dsimp [first] at hp
    rw [Finset.mem_sort, Nat.mem_primesLE] at hp
    omega
  unfold foldedStageInitBody
  have hs := sieve_meets (d := d+1) (μ := μ) hsieve hsieveLim
  light_call hs using hcast, foldedStageInitTime with r ν hout
  obtain ⟨hr,hseg,hframe⟩ := hout
  have hf := poolFilter_meets (d := d+1) (R := floor) (W := 2*floor) (dst := pool) hfilter hseg hlen hfirst
    (by omega) (by omega) (Or.inl (by omega)) hword (by omega)
  have hf' := hf.mono_time (T' := tPoolFilter (2*floor)) (by unfold tPoolFilter; omega)
  light_call hf' using hr, foldedStageInitTime with q ν' hfiltered
  obtain ⟨hq,hpoolSeg,hfilterFrame⟩ := hfiltered
  change q = ((foldedPrimePoolList floor).length : ℤ) at hq
  change SegN ν' pool (foldedPrimePoolList floor) at hpoolSeg
  have hcountBound : (foldedPrimePoolList floor).length ≤ floor := foldedPrimePoolList_length_le hfloor
  have hfillExec := fill_meets (d := d+1) (μ := ν') (dst := mins) (n := len) (x := (cap : ℤ))
    hfill hword hspace
  light_call hfillExec using foldedStageInitTime with unused ν'' hfilled
  obtain ⟨hcap,hfillFrame⟩ := hfilled
  have hqword : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word := by omega
  light_set ((foldedPrimePoolList floor).length : ℤ) using hq, foldedStageInitTime
  refine ⟨by simp [frame,setLocal], hpoolSeg.congr ?_, hcap, ?_⟩
  · intro i hi
    exact hfillFrame _ (Or.inl (by
      simp only [List.length_map] at hi
      omega))
  · intro a ha
    change ν'' a = μ a
    rw [hfillFrame a (Or.inl (by omega)), hfilterFrame a (Or.inl (by omega)),
      hframe a ⟨Or.inl (by omega), Or.inl (by omega)⟩]


/-- Round a natural cutoff up to the first dyadic value that meets it. -/
def dyadicCeilBody : Stmt :=
  .set 1 (k 1) ;;
  .while (v 1 <' v 0) (.set 1 (v 1 *' k 2)) ;;
  .set 0 (v 1)

def dyadicCeilTime (guard : ℕ) : ℕ := 12*Nat.clog 2 guard+8

theorem dyadicCeil_meets
    {lim : Limits} {P : Program} {p d guard : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some dyadicCeilBody)
    (hword : (2 : ℤ)^Nat.clog 2 guard ≤ lim.word) :
    Meets lim P p d [guard] μ (dyadicCeilTime guard)
      (fun ret μ' => ret = (2 : ℤ)^Nat.clog 2 guard ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let bits := Nat.clog 2 guard
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(guard : ℤ),(2 : ℤ)^j], μ⟩
  have hpow (j : ℕ) (hj : j ≤ bits) : (2 : ℤ)^j ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hj).trans hword
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le bits)
  unfold dyadicCeilBody
  light_set 1 using dyadicCeilTime
  have hloop : Ends lim P d (.while (v 1 <' v 0) (.set 1 (v 1 *' k 2)))
      ⟨frame [(guard : ℤ),1],μ⟩ (12*bits+4) (Inv bits) := by
    refine Ends.whileConst Inv bits (Stmt.set 1 (v 1 *' k 2)).blockCost ?_ ?_ ?_ ?_
    · simp [Inv]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hguardN := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj
      have hguard : (2 : ℤ)^j < guard := by exact_mod_cast hguardN
      have hword2 : (2 : ℤ) ≤ lim.word := by simpa using hpow 1 (by omega)
      have hnext := hpow (j+1) hj
      have hnext0 : (0 : ℤ) ≤ (2 : ℤ)^(j+1) := by positivity
      refine ⟨by light_side,by light_side [hguard],?_⟩
      light_set ((2 : ℤ)^(j+1)) using pow_succ
      rfl
    · intro σ hσ
      change σ = _ at hσ
      subst σ
      have hguard : (guard : ℤ) ≤ (2 : ℤ)^bits := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) guard
      exact ⟨by light_side,by light_side [not_lt.mpr hguard],rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by simp [dyadicCeilTime,bits,Expr.cost])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set ((2 : ℤ)^bits) using dyadicCeilTime, bits
  exact ⟨rfl,rfl⟩


/-- Compute the pool start from the supplied unrounded guard before preparing
the stage buffers. The remaining arguments follow `foldedStageInitBody`. -/
def foldedStageInitFromGuardBody (pCeil pInit : ℕ) : Stmt :=
  .call pCeil [v 0] 7 ;;
  .call pInit [v 7,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (v 8)

theorem foldedStageInitFromGuard_meets
    {lim : Limits} {P : Program}
    {pEntry pCeil pInit pSieve pFilter pFill d fr guard tmp pool table mins len cap : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (foldedStageInitFromGuardBody pCeil pInit))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hinit : P[pInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d+1 < lim.depth) (hprefix : fr ≤ tmp)
    (htmp : tmp+2*2^Nat.clog 2 guard ≤ pool)
    (hpool : pool+2*2^Nat.clog 2 guard ≤ table)
    (htable : table+2*2^Nat.clog 2 guard ≤ mins)
    (hspace : mins+len ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*2^Nat.clog 2 guard+1 : ℕ) ≤ lim.word) :
    let floor : ℕ := 2^Nat.clog 2 guard
    Meets lim P pEntry d [guard,tmp,pool,table,mins,len,cap] μ
      (dyadicCeilTime guard + foldedStageInitTime floor len + 14)
      (fun ret μ' => ret = ((foldedPrimePoolList floor).length : ℤ) ∧
        SegN μ' pool (foldedPrimePoolList floor) ∧
        Seg μ' mins (List.replicate len (cap : ℤ)) ∧ Kept μ μ' fr) := by
  dsimp only
  apply Meets.of_body hentry
  let floor : ℕ := 2^Nat.clog 2 guard
  have hfloor : 0 < floor := by dsimp [floor]; positivity
  have hceilWordN : (floor : ℤ) ≤ lim.word := by
    change (4*floor+1 : ℕ) ≤ lim.word at hsize
    omega
  have hceilWord : (2 : ℤ)^Nat.clog 2 guard ≤ lim.word := by exact_mod_cast hceilWordN
  have he := dyadicCeil_meets (d := d+1) (μ := μ) hceil hceilWord
  unfold foldedStageInitFromGuardBody
  light_call he with ret ν hpost
  obtain ⟨hret,hmem⟩ := hpost
  subst ν
  have hretNat : ret = (floor : ℤ) := by simpa [floor] using hret
  have hi := foldedStageInit_meets (d := d+1) (μ := μ) (cap := cap) hinit hsieve hfilter hfill
    hdepth hfloor hprefix htmp hpool htable hspace hword hsize
  light_call hi using hretNat, floor with count ν' hf
  have hbound := foldedPrimePoolList_length_le hfloor
  have hcount : count = ((foldedPrimePoolList floor).length : ℤ) := hf.1
  have hcountWord : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word := by omega
  light_set ((foldedPrimePoolList floor).length : ℤ) using hcount, floor
  simpa [frame,setLocal,floor] using hf.2

end APSPResearch

end

/-! ### merged from `UpstreamFoldedScheduleGuard` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Native-word arithmetic for the full-fold schedule guard. Saturating the
power at the comparison threshold avoids large intermediate values.
-/

namespace APSPResearch

open Light

def cappedPowerStep : Stmt :=
  .set 3 (v 3 *' v 0) ;;
  .ite (v 2 <' v 3) (.set 3 (v 2)) .skip

/-- Return min(cap, base^exponent), with positive cap. -/
def cappedPowerBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1) cappedPowerStep ;;
  .set 0 (v 3)

def cappedPowerTime (exponent : ℕ) : ℕ := 24*exponent+10

private theorem cappedPower_step (cap base j : ℕ) :
    min cap (min cap (base^j) * base) = min cap (base^(j+1)) := by
  rw [pow_succ]
  by_cases hb : base = 0
  · simp [hb]
  by_cases h : base^j ≤ cap
  · rw [Nat.min_eq_right h]
  · have hd := (Nat.le_of_lt (Nat.lt_of_not_ge h))
    have hb' : 1 ≤ base := by omega
    have hc : cap ≤ cap*base := by simpa using Nat.mul_le_mul_left cap hb'
    have hp : cap ≤ base^j*base := hc.trans (Nat.mul_le_mul_right base hd)
    rw [Nat.min_eq_left hd, Nat.min_eq_left hc, Nat.min_eq_left hp]

theorem cappedPower_meets
    {lim : Limits} {P : Program} {p d base exponent cap : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some cappedPowerBody) (hcap : 0 < cap)
    (hcapWord : (cap : ℤ) ≤ lim.word) (hexpWord : (exponent : ℤ) ≤ lim.word)
    (hprodWord : (cap : ℤ)*base ≤ lim.word) :
    Meets lim P p d [base,exponent,cap] μ (cappedPowerTime exponent)
      (fun ret μ' => ret = ((min cap (base^exponent) : ℕ) : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let value (j : ℕ) := min cap (base^j)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(base : ℤ),exponent,cap,value j,j],μ⟩
  have h1 : (1 : ℤ) ≤ lim.word := by omega
  unfold cappedPowerBody
  light_set 1 using cappedPowerTime
  have hloop : Ends lim P d (.for 4 (v 1) cappedPowerStep)
      ⟨frame [(base : ℤ),exponent,cap,1],μ⟩ (24*exponent+6) (Inv exponent) := by
    refine Ends.for Inv exponent cappedPowerStep.blockCost ?_ ?_ ?_ ?_ hexpWord ?_
    · simp only [Inv,update_frame_setLocal]
      have hv : value 0 = 1 := by simp only [value,pow_zero,Nat.min_eq_right (show 1 ≤ cap by omega)]
      simp [hv,setLocal]
    · intro j σ _ _ hσ
      change σ = _ at hσ
      subst σ
      have hv : (value j : ℤ) ≤ cap := by exact_mod_cast min_le_left cap (base^j)
      have hprod := (mul_le_mul_of_nonneg_right hv (show (0 : ℤ) ≤ base by positivity)).trans hprodWord
      have hprod0 : (0 : ℤ) ≤ (value j : ℤ)*base := by positivity
      unfold cappedPowerStep
      light_set ((value j : ℤ)*base)
      light_if hp hn : cap < value j*base
      · light_set (cap : ℤ)
        have hs : value (j+1) = cap := (cappedPower_step cap base j).symm.trans (Nat.min_eq_left hp.le)
        simp [Inv,update_frame_setLocal,setLocal,hs,Nat.cast_add]
      · light_skip
        have hle : value j * base ≤ cap := by omega
        have hs : value (j+1) = value j*base :=
          (cappedPower_step cap base j).symm.trans (Nat.min_eq_right hle)
        simp [Inv,update_frame_setLocal,setLocal,hs,Nat.cast_add,Nat.cast_mul]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      simp
    · simp [cappedPowerStep,Cond.cost,Expr.cost,Nat.mul_comm]
      omega
  refine Ends.pieceThen hloop ?_ (by simp [cappedPowerTime,Expr.cost])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set (value exponent : ℤ) using cappedPowerTime
  exact ⟨by simp [value,setLocal,frame],rfl⟩


/-- Test the next root bit against the capped power threshold. -/
def cutoffRootStep (pPow : ℕ) : Stmt :=
  .set 6 (v 5 +' M (v 2 +' (v 3 -' v 4 -' k 1))) ;;
  .call pPow [v 6,v 1,v 0] 7 ;;
  .ite (v 7 <' v 0) (.set 5 (v 6)) .skip

/-- Arguments are the positive target, positive exponent, powers table
address, and its length. Return the least integer whose power reaches target. -/
def cutoffRootBody (pPow : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 4 (v 3) (cutoffRootStep pPow) ;;
  .set 0 (v 5 +' k 1)

def cutoffRootTime (target exponent : ℕ) : ℕ :=
  Nat.size target * (cappedPowerTime exponent+34)+12

theorem cutoffRoot_meets
    {lim : Limits} {P : Program} {pEntry pPow d target exponent powers : ℕ} {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (cutoffRootBody pPow))
    (hpow : P[pPow]? = some cappedPowerBody) (hdepth : d < lim.depth)
    (hpos : 0 < target) (hexp : 0 < exponent)
    (hseg : Seg μ powers (powList 2 (Nat.size target)))
    (hspace : powers+Nat.size target ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hexpWord : (exponent : ℤ) ≤ lim.word)
    (hprod : (target : ℤ)*(2 * 2^Nat.size target) ≤ lim.word) :
    Meets lim P pEntry d [target,exponent,powers,Nat.size target] μ (cutoffRootTime target exponent)
      (fun ret μ' => ret = ((Nat.nthRoot exponent (target-1)+1 : ℕ) : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let bits := Nat.size target
  let root := Nat.nthRoot exponent (target-1)
  let args : List ℤ := [target,exponent,powers,bits]
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (acc : ℕ) (probe tested : ℤ), acc ≤ root ∧ root < acc+2^(bits-j) ∧
      σ = ⟨frame (args ++ [(j : ℤ),acc,probe,tested]), μ⟩
  have hroot : root^exponent < target := by
    have hs := Nat.pow_nthRoot_le (n := exponent) (a := target-1) (.inl hexp.ne')
    dsimp [root]
    omega
  have htest (a : ℕ) : a^exponent < target ↔ a ≤ root := by
    constructor
    · intro ha
      by_contra! hg
      have hp := Nat.pow_le_pow_left (show root+1 ≤ a by omega) exponent
      have hs := Nat.lt_pow_nthRoot_add_one hexp.ne' (target-1)
      change target-1 < (root+1)^exponent at hs
      omega
    · intro ha
      exact (Nat.pow_le_pow_left ha _).trans_lt hroot
  have hroot' : root < target := by
    have hr : root ≤ root^exponent := by
      by_cases hz : root = 0
      · simp [hz]
      · simpa using Nat.pow_le_pow_right (show 0 < root by omega) (show 1 ≤ exponent by omega)
    omega
  have htbits : target < 2^bits := Nat.lt_size_self target
  have htargetWord : (target : ℤ) ≤ lim.word := by
    have hz : (1 : ℤ) ≤ 2*2^bits := one_le_mul_of_one_le_of_one_le (by decide) (one_le_pow₀ (by decide))
    exact (le_mul_of_one_le_right (by positivity) hz).trans hprod
  have hfullWord : (2 : ℤ)*2^bits ≤ lim.word := by
    exact (le_mul_of_one_le_left (by positivity) (show (1 : ℤ) ≤ target by omega)).trans hprod
  have hone : (1 : ℤ) ≤ lim.word := by omega
  have hbitsWord : (bits : ℤ) ≤ lim.word := by
    change powers + bits ≤ lim.space at hspace
    omega
  unfold cutoffRootBody
  light_set 0 using cutoffRootTime
  have hloop : Ends lim P d (.for 4 (v 3) (cutoffRootStep pPow))
      ⟨frame (args ++ [0,0]),μ⟩ (bits*(cappedPowerTime exponent+34)+6) (Inv bits) := by
    refine Ends.for Inv bits (cappedPowerTime exponent+26) ?_ ?_ ?_ ?_ hbitsWord ?_
    · refine ⟨0,0,0,by omega,by simpa using hroot'.trans htbits,?_⟩
      simp only [args,update_frame_setLocal,Nat.cast_zero]
      congr 1
      exact (frame_append_zeros [target,exponent,powers,bits,0,0] 2).symm
    · rintro j σ hj _ ⟨acc,probe,tested,hacc,hrem,rfl⟩
      let idx := bits-(j+1)
      let bit := 2^idx
      let candidate := acc+bit
      have hidx : idx < bits := by dsimp [idx]; omega
      have hsub : ((bits : ℤ)-j-1).toNat = idx := by dsimp [idx]; omega
      have heq : bits-j = idx+1 := by dsimp [idx]; omega
      have hstep : root < acc+bit+bit := by rw [heq,pow_succ] at hrem; dsimp [bit]; omega
      have hread : μ (powers+idx) = (bit : ℤ) := by
        rw [hseg.get (by simpa [bits] using hidx),getElem_powList]
      have hbit : bit ≤ 2^bits := Nat.pow_le_pow_right (by decide) hidx.le
      have hcand : (candidate : ℤ) ≤ 2*2^bits := by
        have hn : candidate ≤ 2*2^bits := by dsimp [candidate]; omega
        exact_mod_cast hn
      have hcandWord := hcand.trans hfullWord
      have hcandProd : (target : ℤ)*candidate ≤ lim.word :=
        (mul_le_mul_of_nonneg_left hcand (by positivity)).trans hprod
      have hreadAddr :
          ((powers : ℤ)+((bits : ℤ)-j-1)).toNat = powers+idx := by dsimp [idx]; omega
      unfold cutoffRootStep
      light_set (candidate : ℤ) using args,hreadAddr,hread,candidate,Nat.cast_add
      have hc := cappedPower_meets (d := d+1) (μ := μ) hpow hpos htargetWord hexpWord hcandProd
      light_call hc using args with ret ν hpost
      obtain ⟨hret,hmem⟩ := hpost
      subst ν
      have test : ret < (target : ℤ) ↔ candidate ≤ root := by
        rw [hret, Nat.cast_lt]
        simpa only [min_lt_iff, lt_irrefl, false_or] using htest candidate
      light_if hy hn : candidate ≤ root using args,test
      · light_set (candidate : ℤ) using args
        refine ⟨by simp [args],candidate,candidate,ret,hy,by dsimp [candidate]; omega,?_⟩
        simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
      · light_skip
        refine ⟨by simp [args],acc,candidate,ret,hacc,Nat.lt_of_not_ge hn,?_⟩
        simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨acc,probe,tested,_,_,rfl⟩
      simp [args]
    · simp [Expr.cost]
      ring_nf
      exact le_rfl
  refine Ends.pieceThen hloop ?_ (by simp [cutoffRootTime,bits,Expr.cost])
  rintro σ ⟨acc,probe,tested,hacc,hrem,rfl⟩
  have ha : acc = root := by simp only [Nat.sub_self,pow_zero] at hrem; omega
  have hrootWord : (root : ℤ)+1 ≤ lim.word := by omega
  light_set ((root+1 : ℕ) : ℤ) using args,ha,Nat.cast_add,cutoffRootTime,bits
  exact ⟨by simp [args,root,setLocal,frame],rfl⟩


/-- The parameter chosen from the prime-density constant multiplies the
actual gap bit length. -/
def scheduleGapBits (inflation gapBound : ℕ) : ℕ :=
  inflation * Nat.size gapBound

def scheduleCutoffGuard (cutoff inflation gapBound block rounds : ℕ) : ℕ :=
  let gapBits := scheduleGapBits inflation gapBound
  let root := rationalPowerBlockSize (4*block) 1 rounds
  max cutoff (max (8*gapBits) (4*gapBits*root))

private theorem rangeRoot_two_le {block rounds : ℕ} (hb : 0 < block) (hr : 0 < rounds) :
    2 ≤ rationalPowerBlockSize (4*block) 1 rounds := by
  by_contra! hu
  have h := Nat.lt_pow_nthRoot_add_one hr.ne' (4*block-1)
  have hs : Nat.nthRoot rounds (4*block-1) + 1 ≤ 1 := by
    simpa [rationalPowerBlockSize] using (show rationalPowerBlockSize (4*block) 1 rounds ≤ 1 by omega)
  have ht := Nat.pow_le_pow_left hs rounds
  simp only [one_pow] at ht
  omega

theorem scheduleCutoffGuard_eq (cutoff inflation gapBound : ℕ) {block rounds : ℕ}
    (hb : 0 < block) (hr : 0 < rounds) :
    scheduleCutoffGuard cutoff inflation gapBound block rounds =
      max cutoff (4*scheduleGapBits inflation gapBound*rationalPowerBlockSize (4*block) 1 rounds) := by
  unfold scheduleCutoffGuard
  dsimp only
  have hh := Nat.mul_le_mul_left (4*scheduleGapBits inflation gapBound) (rangeRoot_two_le hb hr)
  rw [max_eq_right (show 8*scheduleGapBits inflation gapBound ≤ _ by omega)]

/-- Compute the unrounded cutoff from [fixed cutoff, gap bound, block size,
round count, power table address, density inflation]. -/
def scheduleCutoffGuardBody (pBits pTable pRoot : ℕ) : Stmt :=
  .set 6 (k 4 *' v 2) ;;
  .call pBits [v 6] 7 ;;
  .call pTable [v 4,v 7,k 2] 8 ;;
  .call pRoot [v 6,v 3,v 4,v 7] 9 ;;
  .call pBits [v 1] 10 ;;
  .set 10 (v 5 *' v 10) ;;
  .set 11 (k 4 *' v 10 *' v 9) ;;
  .ite (v 0 <' v 11) (.set 0 (v 11)) .skip

def scheduleCutoffGuardTime (gapBound block rounds : ℕ) : ℕ :=
  blockBitsTime (4*block) + powTableTime (Nat.size (4*block)) +
    cutoffRootTime (4*block) rounds + blockBitsTime gapBound + 48

theorem scheduleCutoffGuard_meets
    {lim : Limits} {P : Program} {pEntry pBits pTable pRoot pPower d cutoff gapBound block rounds powers inflation : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hbits : P[pBits]? = some blockBitsBody)
    (htable : P[pTable]? = some powTableBody)
    (hroot : P[pRoot]? = some (cutoffRootBody pPower))
    (hpower : P[pPower]? = some cappedPowerBody)
    (hdepth : d+1 < lim.depth)
    (hb : 0 < block) (hr : 0 < rounds)
    (hspace : powers+Nat.size (4*block) ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hrWord : (rounds : ℤ) ≤ lim.word)
    (hfour : 4 ≤ lim.word)
    (hblockWord : (4*block : ℕ)*(2 * (2 : ℤ)^Nat.size (4*block)) ≤ lim.word)
    (hgapWord : (2 : ℤ)^Nat.size gapBound ≤ lim.word)
    (hgapBitsWord : (Nat.size gapBound : ℤ) ≤ lim.word)
    (hprod : (4*scheduleGapBits inflation gapBound *
      rationalPowerBlockSize (4*block) 1 rounds : ℕ) ≤ lim.word) :
    Meets lim P pEntry d [cutoff,gapBound,block,rounds,powers,inflation] μ
      (scheduleCutoffGuardTime gapBound block rounds)
      (fun ret μ' => ret = (scheduleCutoffGuard cutoff inflation gapBound block rounds : ℤ) ∧
        SameOutside μ μ' powers (Nat.size (4*block))) := by
  apply Meets.of_body hentry
  let target := 4*block
  let bits := Nat.size target
  let root := rationalPowerBlockSize target 1 rounds
  let gapBits := scheduleGapBits inflation gapBound
  have htarget : 0 < target := by dsimp [target]; omega
  have htargetPower : (2 : ℤ)^bits ≤ lim.word := by
    have ht : (1 : ℤ) ≤ (target : ℤ)*2 := by omega
    have hx := le_mul_of_one_le_left (show (0 : ℤ) ≤ 2^bits by positivity) ht
    exact hx.trans (by change (target : ℤ)*(2*2^bits) ≤ lim.word at hblockWord; simpa only [mul_assoc] using hblockWord)
  have htargetWord : (target : ℤ) ≤ lim.word := by
    have ht : (target : ℤ) < (2 : ℤ)^bits := by exact_mod_cast Nat.lt_size_self target
    omega
  have hbitsWord : (bits : ℤ) ≤ lim.word := by change powers+bits ≤ lim.space at hspace; omega
  have htwo : (2 : ℤ) ≤ lim.word := by omega
  have hrootPos : 2 ≤ root := rangeRoot_two_le hb hr
  have hscaleWord : (4 * (gapBits : ℤ)) ≤ lim.word := by
    have hs : 4*gapBits ≤ 4*gapBits*root := by
      exact (le_mul_of_one_le_right (by positivity) (show 1 ≤ root by omega))
    exact (by exact_mod_cast hs : (4 : ℤ)*gapBits ≤ (4 : ℤ)*gapBits*root).trans (by exact_mod_cast hprod)
  have hgapSmall : (gapBits : ℤ) ≤ lim.word := by omega
  have hprodZ : (4 : ℤ)*gapBits*root ≤ lim.word := by exact_mod_cast hprod
  have hprod0 : (0 : ℤ) ≤ (4 : ℤ)*gapBits*root := by positivity
  have hscale0 : (0 : ℤ) ≤ 4*(gapBits : ℤ) := by positivity
  have htEq : blockBitsTime target = blockBitsTime (block*4) := by simp only [target,Nat.mul_comm 4 block]
  have hpEq : powTableTime bits = powTableTime (Nat.size (block*4)) := by simp only [bits,target,Nat.mul_comm 4 block]
  have hrEq : cutoffRootTime target rounds = cutoffRootTime (block*4) rounds := by simp only [target,Nat.mul_comm 4 block]
  unfold scheduleCutoffGuardBody scheduleCutoffGuardTime
  light_set (target : ℤ) using target,Nat.cast_mul
  have hbexec := blockBits_meets (d := d+1) (μ := μ) hbits htargetPower hbitsWord
  light_call hbexec using target,Nat.mul_comm with ret ν hpost
  obtain ⟨hbret,hbmem⟩ := hpost
  subst ν
  subst ret
  have hpowBound (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj :
      ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans htargetPower
  have hp := powTable_meets (d := d+1) (μ := μ) htable hwords hspace hpowBound
  light_call hp using target,bits,Nat.mul_comm with unused ν' htablePost
  obtain ⟨hseg,hframe⟩ := htablePost
  have he := cutoffRoot_meets (d := d+1) hroot hpower hdepth htarget hr hseg hspace hwords hrWord hblockWord
  light_call he using target,bits,Nat.mul_comm with r ν'' hrootPost
  obtain ⟨hrootRet,hrootMem⟩ := hrootPost
  subst ν''
  have hrootZ : r = (root : ℤ) := by simpa [root,rationalPowerBlockSize] using hrootRet
  have hg := blockBits_meets (d := d+1) (μ := ν') hbits hgapWord hgapBitsWord
  light_call hg with g ν'' hgapPost
  obtain ⟨hgret,hgmem⟩ := hgapPost
  subst ν''
  have hgapZ : (gapBits : ℤ) = (inflation : ℤ)*Nat.size gapBound := by simp [gapBits,scheduleGapBits]
  light_set (gapBits : ℤ) using hgret,← hgapZ
  light_set ((4 : ℤ)*gapBits*root) using hrootZ
  light_if hc hn : (cutoff : ℤ) < (4 : ℤ)*gapBits*root
  · light_set ((4 : ℤ)*gapBits*root)
    refine ⟨?_,hframe⟩
    have hguard := scheduleCutoffGuard_eq cutoff inflation gapBound hb hr
    rw [hguard, Nat.max_eq_right (by exact_mod_cast hc.le)]
    simp [frame,setLocal,root,gapBits,target]
  · light_skip
    refine ⟨?_,hframe⟩
    have hguard := scheduleCutoffGuard_eq cutoff inflation gapBound hb hr
    rw [hguard, Nat.max_eq_left (by exact_mod_cast (le_of_not_gt hn))]
    simp [frame,setLocal]


/-- A fixed integer inflation implements the analytic gap-bit guard for
every positive gap bound, using its actual bit length. -/
theorem scheduleGapBits_sufficient (c : ℝ) (hc : 0 < c) :
    ∃ inflation : ℕ, 1 ≤ inflation ∧ ∀ {gapBound : ℕ}, 0 < gapBound →
      Real.log gapBound ≤ 4*c*(scheduleGapBits inflation gapBound : ℝ) := by
  obtain ⟨a,ha⟩ := exists_nat_ge (Real.log 2/(4*c))
  let inflation := max 1 a
  have hi : Real.log 2/(4*c) ≤ (inflation : ℝ) := ha.trans (by
    exact_mod_cast (le_max_right 1 a))
  have hconstant : Real.log 2 ≤ 4*c*(inflation : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4*c)).mp hi
  refine ⟨inflation,le_max_left _ _,?_⟩
  intro gapBound hgap
  have hg : (0 : ℝ) < gapBound := by exact_mod_cast hgap
  have hsize : (gapBound : ℝ) ≤ (2 : ℝ)^Nat.size gapBound := by
    exact_mod_cast (Nat.lt_size_self gapBound).le
  have hlog := Real.log_le_log hg hsize
  rw [Real.log_pow] at hlog
  have hscale := mul_le_mul_of_nonneg_left hconstant
    (show (0 : ℝ) ≤ Nat.size gapBound by positivity)
  unfold scheduleGapBits
  push_cast
  nlinarith only [hlog,hscale]

theorem foldedPrimePoolStart_eq_scheduleGuard (cutoff inflation gapBound block rounds : ℕ) :
    foldedPrimePoolStart cutoff (scheduleGapBits inflation gapBound) block rounds =
      2 ^ Nat.clog 2 (scheduleCutoffGuard cutoff inflation gapBound block rounds) := rfl

end APSPResearch

end

/-! ### merged from `UpstreamPrimeFinish` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the cutoff, then initialize the prime pool and minima. -/
def primeScheduleInitBody (pGuard pInit : ℕ) : Stmt :=
  .call pGuard [v 0,v 1,v 2,v 3,v 4,v 5] 11 ;;
  .call pInit [v 11,v 6,v 7,v 8,v 9,v 10,v 2] 0

theorem primeScheduleInit_meets {lim : Limits} {P : Program}
    {d entry pGuard pInit cutoff gapBound block rounds powers inflation tmp pool table mins len
      protect initTime : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (primeScheduleInitBody pGuard pInit))
    (hdepth : d < lim.depth) (hprotect : protect ≤ powers)
    (hguard : Meets lim P pGuard (d+1) [cutoff,gapBound,block,rounds,powers,inflation]
      μ (scheduleCutoffGuardTime gapBound block rounds)
      (fun ret mem => ret = (scheduleCutoffGuard cutoff inflation gapBound block rounds : ℤ) ∧
        SameOutside μ mem powers (Nat.size (4*block))))
    (hinit : let guard := scheduleCutoffGuard cutoff inflation gapBound block rounds
      let primes := foldedPrimePoolList (2^Nat.clog 2 guard)
      ∀ mem, Meets lim P pInit (d+1) [guard,tmp,pool,table,mins,len,block] mem initTime
        fun ret mem' => ret = (primes.length : ℤ) ∧ SegN mem' pool primes ∧
          Seg mem' mins (List.replicate len (block : ℤ)) ∧ Kept mem mem' protect) :
    let primes := foldedPrimePoolList
      (foldedPrimePoolStart cutoff (scheduleGapBits inflation gapBound) block rounds)
    Meets lim P entry d [cutoff,gapBound,block,rounds,powers,inflation,tmp,pool,table,mins,len] μ
      (scheduleCutoffGuardTime gapBound block rounds+initTime+40) fun ret mem =>
      ret = (primes.length : ℤ) ∧ SegN mem pool primes ∧
      Seg mem mins (List.replicate len (block : ℤ)) ∧ Kept μ mem protect := by
  dsimp only
  apply Meets.of_body hentry
  unfold primeScheduleInitBody
  simp only [foldedPrimePoolStart_eq_scheduleGuard]
  refine Ends.callToThen hguard ?_ ?_ hdepth ?_
  · rintro ret mem ⟨rfl,hframe⟩
    refine Ends.callTo (hinit mem) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨hr,hp,hm,hk⟩
      exact ⟨hr,hp,hm,fun i hi => (hk i hi).trans (hframe i (Or.inl (by omega)))⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- Materialize the winning payload once at the final modulus, then
certify using the unused primes. The oracle writes directly into the
winning buffer; the certification scan has a separate count buffer. -/
def primeFinishBody (pOracle pCert : ℕ) : Stmt :=
  .call pOracle [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 14,v 9] 16 ;;
  .call pCert [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

theorem primeFinish_meets {P₀ R : Program} {lim : Limits}
    {d entry pOracle pCert mins cnt top base len live dst cutoff oracleTime certTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {Post : ℤ → (ℕ → ℤ) → Prop}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeFinishBody pOracle pCert))
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top (d+1))
    (htime : To (oracleTask.pars x) ≤ oracleTime) (hlen : x.len = len)
    (hdepth : d < lim.depth)
    (hcert : ∀ ν,
      (∀ i < len, ν (x.cnt+i) = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ)) →
      KeptBut μ ν top x.cnt len →
      Meets lim (P₀ ++ R) pCert (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,mins,cnt,top,len,base,live,dst,x.cnt,cutoff]
        ν certTime Post) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,mins,cnt,top,len,base,live,dst,x.cnt,cutoff]
      μ (oracleTime+certTime+60) Post := by
  apply Meets.of_body hentry
  unfold primeFinishBody
  have hcall := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) pOracle (d+1)
    [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at hcall
  refine Ends.callToThen (hcall.mono htime (fun _ _ h => h)) ?_ ?_ hdepth ?_
  · rintro _ ν ⟨hseg, hframe⟩
    have hread : ∀ i < len, ν (x.cnt+i) = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
      intro i hi
      have hj : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
        rwa [upstreamCntList_length, hlen]
      simpa [cntList] using hseg i hj
    have hf : KeptBut μ ν top x.cnt len := by simpa [← hlen] using hframe
    exact Ends.callTo (hcert ν hread hf) (fun _ _ h => h) (by light_side) hdepth (by light_time)
  · light_side
  · light_time

/-- Complete a stage from its initialized prime pool and certification
buffers. Finish receives the exact number of primes left by the loop. -/
def primeStageBody (pLoop pFinish : ℕ) : Stmt :=
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16] 22 ;;
  .call pFinish [v 0,v 1,v 2,v 3,v 4,v 5,v 22,v 17,v 7,v 8,v 18,v 13,
    (v 14 +' k 1) -' v 16,v 19,v 20,v 21] 0

theorem primeStage_meets {lim : Limits} {P : Program}
    {d entry pLoop pFinish n U ab bc ac s modulus cnt top act gt N m base last done rounds
      mins len dst winning cutoff loopTime finishTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeStageBody pLoop pFinish))
    (hroom : rounds ≤ last+1) (hpoolWord : ((last+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hloop : Meets lim P pLoop (d+1)
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds] μ loopTime
      (fun ret mem => ∃ M : ℕ, ret = (M : ℤ) ∧ inv M mem))
    (hfinish : ∀ M mem, inv M mem →
      Meets lim P pFinish (d+1)
        [n,U,ab,bc,ac,s,M,mins,cnt,top,len,base,((last+1-rounds : ℕ) : ℤ),dst,winning,cutoff]
        mem finishTime Post) :
    Meets lim P entry d
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds,mins,len,dst,winning,cutoff]
      μ (loopTime+finishTime+80) Post := by
  apply Meets.of_body hentry
  unfold primeStageBody
  refine Ends.callToThen hloop ?_ ?_ hdepth ?_
  · rintro ret mem ⟨M, rfl, hstate⟩
    refine Ends.callTo (hfinish M mem hstate) (fun _ _ h => h) ?_ hdepth ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Run one certified stage and immediately apply its certificate array. -/
def primeEqualityStageBody (pStage pUpdate : ℕ) : Stmt :=
  .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17,v 18,v 19,v 20,v 21] 22 ;;
  .call pUpdate [v 9,v 19,v 15,v 11,v 12] 0

theorem primeEqualityStage_meets {lim : Limits} {P : Program}
    {d entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock
      n U ab bc ac s modulus cnt top act gt N blocks base last marks rounds
      mins len cert winning cutoff stageTime protect : ℕ}
    {μ : ℕ → ℤ} {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hstage : Meets lim P pStage (d+1)
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,mins,len,cert,winning,cutoff]
      μ stageTime fun _ mem =>
        Arr mem act (blocks*N) (fun i => bitB (A i)) ∧
        Arr mem cert (blocks*N) (fun i => trialCertificateCode (C i)) ∧
        Arr mem marks N (fun i => bitB (D i)) ∧ Kept μ mem protect)
    (huEntry : P[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hpa : protect ≤ act) (hpm : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,mins,len,cert,winning,cutoff]
      μ (stageTime+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
        Arr mem marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)) ∧
        Arr mem act (blocks*N) (fun i =>
          bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N))) ∧
        Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold primeEqualityStageBody
  refine Ends.callToThen hstage ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨ha,hc,hm,hprotect⟩
    refine Ends.callTo (equalityUpdate_meets huEntry hmEntry hpEntry hmBlock hpBlock ha hc hm
      hsa hsc hsm hda hdc hac hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hm',ha',hframe⟩
      exact ⟨hm',ha',fun i hi => (hframe i (Or.inl (by omega)) (Or.inl (by omega))).trans
        (hprotect i hi)⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- Initialize the stage from its cutoff guard. The greedy modulus starts
at one and the live last index comes from the sieve, not the caller. -/
def primeInitializedStageBody (pInit pStage : ℕ) : Stmt :=
  .call pInit [v 13,v 21,v 12,v 22,v 16,v 17,v 5] 23 ;;
  .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,k 1,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 23 -' k 1,v 14,v 15,v 16,v 17,v 18,v 19,v 20] 0

theorem primeInitializedStage_meets {lim : Limits} {P : Program}
    {d entry pInit pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table protect initTime stageTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (primeInitializedStageBody pInit pStage))
    (hdepth : d < lim.depth) (hword : (1 : ℤ) ≤ lim.word)
    (hpoolWord : ((foldedPrimePoolList (2^Nat.clog 2 guard)).length : ℤ) ≤ lim.word)
    (hpoolPos : 0 < (foldedPrimePoolList (2^Nat.clog 2 guard)).length)
    (hinit : Meets lim P pInit (d+1) [guard,tmp,base,table,mins,len,s] μ initTime
      fun ret mem =>
        ret = ((foldedPrimePoolList (2^Nat.clog 2 guard)).length : ℤ) ∧
        SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) ∧
        Seg mem mins (List.replicate len (s : ℤ)) ∧ Kept μ mem protect)
    (hstage : ∀ mem,
      SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) →
      Seg mem mins (List.replicate len (s : ℤ)) → Kept μ mem protect →
      Meets lim P pStage (d+1)
        [n,U,ab,bc,ac,s,1,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList (2^Nat.clog 2 guard)).length-1 : ℕ) : ℤ),
          marks,rounds,mins,len,cert,winning,cutoff] mem stageTime Post) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table] μ (initTime+stageTime+80) Post := by
  apply Meets.of_body hentry
  unfold primeInitializedStageBody
  refine Ends.callToThen hinit ?_ ?_ hdepth ?_
  · rintro ret mem ⟨rfl,hpool,hmins,hkeep⟩
    refine Ends.callTo (hstage mem hpool hmins hkeep) (fun _ _ h => h) ?_ hdepth ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Repeat initialized stages with fixed addresses. Only the memory state
flows between stages; each call rebuilds its own prime-pool scratch. -/
def primeEqualityLoopBody (pStage : ℕ) : Stmt :=
  .for 24 (v 23) (
    .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22] 25) ;;
  .set 0 (k 0)

theorem primeEqualityLoop_meets {lim : Limits} {P : Program}
    {d entry pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stages stageTime : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeEqualityLoopBody pStage))
    (hstart : inv 0 μ) (hword : (stages : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hstage : ∀ j < stages, ∀ mem, inv j mem →
      Meets lim P pStage (d+1) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' => inv (j+1) mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,stages] μ (stages*(stageTime+70)+20)
      fun _ mem => inv stages mem := by
  apply Meets.of_body hentry
  unfold primeEqualityLoopBody
  refine Ends.next (stages*(stageTime+70)+10) (Ends.forScratch [25]
    inv stages (stageTime+60) hstart ?_ ?_ ?_ (by simp) (by simp) hword ?_) ?_
  · rintro j loc mem hj hjinv
    exact Ends.callTo (hstage j hj mem hjinv) (fun _ _ h => h)
      (by light_side) hdepth (by light_time)
  · intro loc mem hm
    exact Ends.setTo 0 hm (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left stages (show 1+(stageTime+60)+7 ≤ stageTime+70 by omega)
    omega
  · light_time

/-- Decode the host's final mark array using the existing halving and
certificate proof. The layout uses the flat pair index as the address. -/
theorem primeEqualityFinalMarks_exact {I : Type*} {N marks : ℕ} {mem : ℕ → ℤ}
    (initial : Finset I) (pair : I → Fin N) (z : I → ℕ)
    (trial : ℕ → EqualityState I (Fin N) → I → Certificate)
    (yes : ∀ j i, i ∈ (EqualityState.run pair trial initial j).active →
      trial j (EqualityState.run pair trial initial j) i = .yes → 0 < z i)
    (no : ∀ j i, i ∈ (EqualityState.run pair trial initial j).active →
      trial j (EqualityState.run pair trial initial j) i = .no → z i = 0)
    (half : ∀ j < Nat.log 2 initial.card + 1,
      2*(EqualityState.run pair trial initial (j+1)).active.card ≤
        (EqualityState.run pair trial initial j).active.card)
    (hmarks : ∀ p : Fin N, mem (marks+p.val) =
      bitB (decide (p ∈ (EqualityState.run pair trial initial (Nat.log 2 initial.card+1)).marked))) :
    ∀ p : Fin N, mem (marks+p.val) = 1 ↔ ∃ i ∈ initial, pair i = p ∧ 0 < z i := by
  intro p
  rw [hmarks]
  simpa [bitB] using EqualityState.run_exact initial pair z trial yes no half p

/-- Initialize all incidences as active and all pair marks as false. -/
def primeEqualityInitBody (pFill : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 1] 4 ;;
  .call pFill [v 2,v 3,k 0] 0

theorem primeEqualityInit_meets {lim : Limits} {P : Program}
    {d entry pFill act len marks N protect : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,len,marks,N] μ (fillTime len+fillTime N+35) fun _ mem =>
      Arr mem act len (fun _ => bitB true) ∧ Arr mem marks N (fun _ => bitB false) ∧
      Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold primeEqualityInitBody
  refine Ends.callToThen (fill_meets (μ := μ) (dst := act) (n := len) (x := 1)
    hfill hw hspaceA) ?_ ?_ hdepth ?_
  · rintro _ mem ⟨ha,hframe⟩
    refine Ends.callTo (fill_meets (μ := mem) (dst := marks) (n := N) (x := 0)
      hfill hw hspaceM) ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hm,hframe'⟩
      refine ⟨?_, ?_, fun i hi => (hframe' i (Or.inl (by omega))).trans
        (hframe i (Or.inl (by omega)))⟩
      · intro i hi
        change mem' (act+i) = bitB true
        rw [hframe' (act+i) (by unfold Outside Apart at *; omega)]
        exact (ha i (by simpa)).trans (List.getElem_replicate ..)
      · intro i hi
        exact (hm i (by simpa)).trans (List.getElem_replicate ..)
    · light_side
    · light_time
  · light_side
  · light_time

/-- Initialize the block-major incidence arrays and run the stage loop. -/
def primeEqualityHostBody (pInit pLoop : ℕ) : Stmt :=
  .call pInit [v 8,v 17,v 14,v 10] 24 ;;
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23] 0

theorem primeEqualityHost_meets {lim : Limits} {P : Program}
    {d entry pInit pFill pLoop pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stages stageTime protect : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hstages : (stages : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hstart : ∀ mem,
      Arr mem act len (fun _ => bitB true) → Arr mem marks N (fun _ => bitB false) →
      Kept μ mem protect → inv 0 mem)
    (hstage : ∀ j < stages, ∀ mem, inv j mem →
      Meets lim P pStage (d+2) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' => inv (j+1) mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,stages] μ
      (fillTime len+fillTime N+stages*(stageTime+70)+115) fun _ mem => inv stages mem := by
  apply Meets.of_body hentry
  unfold primeEqualityHostBody
  refine Ends.callToThen (primeEqualityInit_meets hinit hfill hspaceA hspaceM hsep hact hmarks
    hw hword hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨ha,hm,hkeep⟩
    exact Ends.callTo (primeEqualityLoop_meets inv hloop (hstart mem ha hm hkeep) hstages hdepth hstage)
      (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · light_side
  · light_time

/-- An initialized host with invariant-preserving certified stages returns
the exact marked pairs after the fixed logarithmic stage budget. -/
theorem primeEqualityHost_exact {lim : Limits} {P : Program}
    {d entry pInit pFill pLoop pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stageTime protect : ℕ}
    {μ : ℕ → ℤ} (pair : Fin len → Fin N) (z : Fin len → ℕ)
    (hentry : P[entry]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hstages : ((Nat.log 2 len+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hstage : ∀ j < Nat.log 2 len+1, ∀ mem,
      Nonempty (EqualityStageMemory pair z act marks j mem) → Kept μ mem protect →
      Meets lim P pStage (d+2) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' =>
        Nonempty (EqualityStageMemory pair z act marks (j+1) mem') ∧ Kept μ mem' protect) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,((Nat.log 2 len+1 : ℕ) : ℤ)] μ
      (fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115) fun _ mem =>
      Kept μ mem protect ∧
        (∀ q < N, mem (marks+q) = 0 ∨ mem (marks+q) = 1) ∧
        ∀ g : Fin N, mem (marks+g.val) = 1 ↔ ∃ i : Fin len, pair i = g ∧ 0 < z i := by
  refine (primeEqualityHost_meets
    (fun j mem => Nonempty (EqualityStageMemory pair z act marks j mem) ∧ Kept μ mem protect)
    hentry hinit hfill hloop hspaceA hspaceM hsep hact hmarks hw hword hstages hdepth
    (fun _ ha hm hk => ⟨⟨EqualityStageMemory.start pair z ha hm⟩,hk⟩)
    (fun j hj mem h => hstage j hj mem h.1 h.2)).mono le_rfl ?_
  rintro _ mem ⟨⟨st⟩,hk⟩
  refine ⟨hk, ?_, st.final⟩
  intro q hq
  rw [st.marksRead ⟨q,hq⟩]
  by_cases h : (⟨q,hq⟩ : Fin N) ∈ st.state.marked <;> simp [bitB, h]

/-- Compute the halving-stage budget from the number of incidences. -/
def primeEqualityAutoBody (pBits pHost : ℕ) : Stmt :=
  .call pBits [v 17] 23 ;;
  .call pHost [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23] 0

theorem primeEqualityAuto_meets {lim : Limits} {P : Program}
    {d entry pBits pHost n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table hostTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : P[pBits]? = some blockBitsBody)
    (hmax : (2 : ℤ)^Nat.size len ≤ lim.word)
    (hbitsWord : (Nat.size len : ℤ) ≤ lim.word)
    (hlen : 0 < len) (hdepth : d < lim.depth)
    (hhost : Meets lim P pHost (d+1)
      [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,((Nat.log 2 len+1 : ℕ) : ℤ)] μ hostTime Post) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table] μ (blockBitsTime len+hostTime+45) Post := by
  apply Meets.of_body hentry
  unfold primeEqualityAutoBody
  have hlen' : Nat.size len = Nat.log 2 len+1 :=
    le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide) len))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hlen)))
  refine Ends.callToThen (blockBits_meets hbits hmax hbitsWord) ?_ ?_ hdepth ?_
  · rintro ret mem ⟨rfl,rfl⟩
    exact Ends.callTo hhost (fun _ _ h => h) (by light_side [hlen']) hdepth (by light_time)
  · light_side
  · light_time

/-- Exact witnesses in one block-major incidence of the all-edges input. -/
def primeIncidenceExactCount (x : Light.Sec3.AEInst) (s i : ℕ) : ℕ :=
  let q := i % (x.n*x.n)
  let b := i / (x.n*x.n)
  ((Finset.range x.n).filter fun k =>
    b*s ≤ k ∧ k < (b+1)*s ∧
      x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 + x.AC.getD (q/x.n*x.n+k) 0 = 0).card

theorem primeIncidenceExactCount_pair {x : Light.Sec3.AEInst} {s q : ℕ}
    (hs : 0 < s) (hq : q < x.n*x.n) :
    (∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i) ↔
      ∃ k < x.n, x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 +
        x.AC.getD (q/x.n*x.n+k) 0 = 0 := by
  constructor
  · rintro ⟨i, _, heq, hi⟩
    unfold primeIncidenceExactCount at hi
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hi
    obtain ⟨hk, _, _, hz⟩ := Finset.mem_filter.mp hk
    exact ⟨k, Finset.mem_range.mp hk, by simpa only [heq] using hz⟩
  · rintro ⟨k,hk,hz⟩
    obtain ⟨hi,heq,hlo,hhi⟩ := blockMajorWitnessIndex x.n s q k hs hq hk
    refine ⟨_,hi,heq,Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,
      hlo,hhi,?_⟩⟩⟩
    simpa only [heq] using hz

/-- Interpret the host's final boolean array as the canonical all-edges
answer, using the exact coverage of the middle blocks. -/
theorem primeEqualityFlags_aePost (x : Light.Sec3.AEInst) {s fr : ℕ} {ret : ℤ}
    {μ mem : ℕ → ℤ} (hs : 0 < s)
    (hbit : ∀ q < x.n*x.n, mem (x.out+q) = 0 ∨ mem (x.out+q) = 1)
    (hmarks : ∀ q < x.n*x.n, mem (x.out+q) = 1 ↔
      ∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i)
    (hframe : KeptBut μ mem fr x.out (x.n*x.n)) :
    Light.Sec3.aeTask.Post x μ fr ret mem := by
  refine ⟨?_,hframe⟩
  intro q hq
  have hq' : q < x.n*x.n := by rwa [Light.Sec3.length_aeFlags] at hq
  have he := (hmarks q hq').trans (primeIncidenceExactCount_pair hs hq')
  simp only [Light.Sec3.aeFlags, List.getElem_map, List.getElem_range]
  rcases hbit q hq' with hz | ho
  · rw [hz, ThreeSumApsp.flag]
    have hn : ¬ ∃ k < x.n, x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 +
        x.AC.getD (q/x.n*x.n+k) 0 = 0 := fun h => by
          have hh := he.mpr h
          rw [hz] at hh
          omega
    rw [if_neg hn]
  · rw [ho, ThreeSumApsp.flag]
    rw [if_pos (he.mp ho)]

/-- Copy the host's private mark array to the canonical answer buffer. -/
def primeEqualityCopyOutBody (pAuto pCopy : ℕ) : Stmt :=
  .call pAuto [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22] 24 ;;
  .call pCopy [v 14,v 23,v 10] 0

theorem primeEqualityCopyOut_meets {lim : Limits} {P : Program}
    {d entry pAuto pCopy s fr cnt top act gt blocks base guard marks rounds
      mins len cert winning cutoff tmp table autoTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (hentry : P[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : P[pCopy]? = some copyBody)
    (hauto : Meets lim P pAuto (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,((x.n*x.n : ℕ) : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] μ autoTime fun _ mem =>
      Kept μ mem fr ∧
      (∀ q < x.n*x.n, mem (marks+q) = 0 ∨ mem (marks+q) = 1) ∧
      ∀ q < x.n*x.n, mem (marks+q) = 1 ↔
        ∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i)
    (hs : 0 < s) (hdepth : d < lim.depth)
    (hspace : marks+x.n*x.n ≤ lim.space) (hmarks : fr ≤ marks)
    (hout : x.out+x.n*x.n ≤ fr) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,((x.n*x.n : ℕ) : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,x.out] μ (autoTime+copyTime (x.n*x.n)+60)
      (Light.Sec3.aeTask.Post x μ fr) := by
  apply Meets.of_body hentry
  unfold primeEqualityCopyOutBody
  refine Ends.callToThen hauto ?_ ?_ hdepth ?_
  · rintro _ mem ⟨hk,hbit,hmarks'⟩
    refine Ends.callTo (copy_meets (src := marks) (dst := x.out) (n := x.n*x.n)
      hcopy hw hspace (by omega) (Or.inr (by omega))) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨hread,hframe⟩
      change Light.Sec3.aeTask.Post x μ fr ret mem'
      refine primeEqualityFlags_aePost x hs ?_ ?_ ?_
      · intro q hq
        rw [hread q hq]
        exact hbit q hq
      · intro q hq
        rw [hread q hq]
        exact hmarks' q hq
      · exact fun i hi => (hframe i hi.2).trans (hk i hi.1)
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `FullFoldCertifiedStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- The witness set for one block-major all-edges count cell. -/
def fullFoldIncidenceWitnesses (x : Light.Sec3.AEInst) (s i : ℕ) : Finset ℕ :=
  (Finset.range x.n).filter (InBlock x.n s (i / (x.n*x.n)))

/-- The signed gap tested by all prime trials for this cell. -/
def fullFoldIncidenceGap (x : Light.Sec3.AEInst) (i k : ℕ) : ℤ :=
  triSum x.n x.AB x.BC x.AC (i % (x.n*x.n)) k

theorem fullFoldIncidence_modular (x : Light.Sec3.AEInst) (s i modulus : ℕ) :
    totalWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) modulus =
      cntOf x.n s modulus x.AB x.BC x.AC i := by
  rw [totalWitnessCount, ← Finset.card_filter, fullFoldIncidenceWitnesses, Finset.filter_filter]
  rfl

theorem fullFoldIncidence_exact (x : Light.Sec3.AEInst) (s i : ℕ) :
    exactWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) =
      primeIncidenceExactCount x s i := by
  rw [primeIncidenceExactCount, exactWitnessCount, fullFoldIncidenceWitnesses, Finset.filter_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  simp only [InBlock, fullFoldIncidenceGap, triSum]
  tauto

theorem fullFoldIncidence_card_le (x : Light.Sec3.AEInst) (s i : ℕ) :
    (fullFoldIncidenceWitnesses x s i).card ≤ s := by
  calc
    (fullFoldIncidenceWitnesses x s i).card =
        totalWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) 1 := by
      simp [totalWitnessCount]
    _ ≤ s := by rw [fullFoldIncidence_modular]; exact cntOf_le_s _ _

theorem fullFoldIncidence_gap_le (x : Light.Sec3.AEInst) {mem : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre mem fr) (i k : ℕ) : (fullFoldIncidenceGap x i k).natAbs ≤ 3*x.U := by
  have hu : (0 : ℤ) ≤ x.U := by positivity
  have hAB := AbsLe.abs_getD_le hu h.leAB (i % (x.n*x.n))
  have hBC := AbsLe.abs_getD_le hu h.leBC (i % (x.n*x.n) % x.n*x.n+k)
  have hAC := AbsLe.abs_getD_le hu h.leAC (i % (x.n*x.n) / x.n*x.n+k)
  unfold fullFoldIncidenceGap triSum
  rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-- Tag witnesses by active count cell, counting separate incidences of
the same third vertex separately. -/
def fullFoldActiveWitnesses {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) : Finset ((_:Fin len) × ℕ) :=
  active.sigma (fun i => fullFoldIncidenceWitnesses x s i.val)

theorem fullFoldActiveWitnesses_card_le {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) :
    (fullFoldActiveWitnesses x s active).card ≤ s * active.card := by
  rw [fullFoldActiveWitnesses,Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ active, s :=
      Finset.sum_le_sum fun i _ => fullFoldIncidence_card_le x s i.val
    _ = _ := by simp [Nat.mul_comm]

theorem fullFoldFalseMass_eq_sum {len : ℕ} (x : Light.Sec3.AEInst) (s modulus : ℕ)
    (active : Finset (Fin len)) :
    (falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card =
      ∑ i ∈ active, (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
        (fullFoldIncidenceGap x i.val) modulus).card := by
  have h :
      falseWitnesses (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus =
      active.sigma (fun i => falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
        (fullFoldIncidenceGap x i.val) modulus) := by
    ext w
    simp only [fullFoldActiveWitnesses, falseWitnesses, Finset.mem_sigma, Finset.mem_filter]
    tauto
  rw [h, Finset.card_sigma]

theorem fullFoldInitialFalseMass_le {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) :
    (falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ≤ s * active.card :=
  (Finset.card_filter_le _ _).trans (fullFoldActiveWitnesses_card_le x s active)

/-- The machine score is the modular count on the host's active witness
set. The marked-pair mask agrees with the active-state invariant. -/
theorem fullFoldGreedyScore_eq_total (x : Light.Sec3.AEInst)
    {N blocks t s modulus j act marks : ℕ} {mem : ℕ → ℤ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i : Fin (blocks*N) => primeIncidenceExactCount x s i.val) act marks j mem)
    (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hRow : ∀ g < N, G t g = aggrSum N g A
      (cntOf x.n s modulus x.AB x.BC x.AC) blocks) :
    remSum D G t N = totalWitnessCount (fullFoldActiveWitnesses x s st.state.active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus := by
  have hUnmarked (g : ℕ) (hg : g < N) (b : ℕ) (hb : b < blocks)
      (ha : A (b*N+g) = true) : D g = false := by
    have hi : b*N+g < blocks*N := by
      have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at h
      omega
    let i : Fin (blocks*N) := ⟨b*N+g,hi⟩
    have hmod : i.val % N = g := by
      dsimp [i]
      rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have hInactive := st.activeUnmarked i ((hA i).mp ha)
    have hpair : (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N) = ⟨g,hg⟩ := Fin.ext hmod
    rw [hpair] at hInactive
    exact Bool.eq_false_iff.mpr fun hd => hInactive ((hD ⟨g,hg⟩).mp hd)
  rw [remSum_eq_activeWitnessCount N blocks t modulus A D G
    (cntOf x.n s modulus x.AB x.BC x.AC) (fullFoldIncidenceWitnesses x s)
    (fullFoldIncidenceGap x) hUnmarked hRow
    (fun i _ => (fullFoldIncidence_modular x s i modulus).symm)]
  simp only [totalWitnessCount, fullFoldActiveWitnesses, Finset.sum_sigma]
  rw [Finset.sum_filter]
  have hAct : st.state.active = Finset.univ.filter (fun i : Fin (blocks*N) => A i.val = true) := by
    ext i
    simp [hA]
  rw [hAct, Finset.sum_filter]
  let f (i : ℕ) : ℕ := if A i = true then
    ∑ w ∈ fullFoldIncidenceWitnesses x s i,
      if (modulus : ℤ) ∣ fullFoldIncidenceGap x i w then 1 else 0
    else 0
  exact (Fin.sum_univ_eq_sum_range f (blocks*N)).symm

/-- A minimum machine score contracts tagged false witnesses on a native round. -/
theorem fullFoldGreedyContract (x : Light.Sec3.AEInst)
    {N blocks s stage act marks : ℕ} {mem : ℕ → ℤ} (hN : 0 < N)
    (state : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i : Fin (blocks*N) => primeIncidenceExactCount x s i.val) act marks stage mem)
    {initial : Finset ℕ} {base Q j modulus chosen P cutoff fr : ℕ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ state.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ state.state.marked)
    (hRow : ∀ t < Q-j, ∀ g < N, G t g = aggrSum N g A
      (cntOf x.n s (modulus*st.live t) x.AB x.BC x.AC) blocks)
    (hc : chosen < Q-j)
    (hmin : ∀ t < Q-j, remSum D G chosen N ≤ remSum D G t N)
    (hx : x.Pre mem fr) (hP : 0 < P) (hU : 3*x.U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    {rate : ℝ} (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hdecay : let W := fullFoldActiveWitnesses x s state.state.active
              let gap (w : (_ : Fin (blocks*N)) × ℕ) := fullFoldIncidenceGap x w.1.val w.2
              ((falseWitnesses W gap modulus).card : ℝ) ≤ rate^j * (falseWitnesses W gap 1).card) :
    let W := fullFoldActiveWitnesses x s state.state.active
    let gap (w : (_ : Fin (blocks*N)) × ℕ) := fullFoldIncidenceGap x w.1.val w.2
    ((falseWitnesses W gap (modulus*st.live chosen)).card : ℝ) ≤
      rate^(j+1) * (falseWitnesses W gap 1).card := by
  let W := fullFoldActiveWitnesses x s state.state.active
  let gap (w : (_ : Fin (blocks*N)) × ℕ) := fullFoldIncidenceGap x w.1.val w.2
  have hcontract := st.contract_liveLength W gap (fun t => remSum D G t N) hc hmin
    (fun t ht => fullFoldGreedyScore_eq_total x hN state A D G hA hD (hRow t ht))
    hP hU hprime hlarge (fun w _ => fullFoldIncidence_gap_le x hx w.1.val w.2)
  exact primeGreedy_decayStep W gap (by omega) hrate hratio hcontract hdecay

/-- Execute one greedy round and return the contracted full-fold invariant
at the modulus selected by the machine. -/
theorem fullFoldGreedyRound_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base last modulus done oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A D : ℕ → Bool}
    (x : OracleInst) (ae : Light.Sec3.AEInst) (heq : x.toTriInst = ae.toTriInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt) (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hact : Arr μ act (m*N) (fun i => bitB (A i))) (hdone : Arr μ done N (fun i => bitB (D i)))
    (hbase : base+last < gt) (hacts : act+m*N ≤ gt) (hdones : done+N ≤ gt)
    (htable : gt+(last+1)*N ≤ x.cnt) (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*x.s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+2 < lim.depth)
    (hneed : ∀ i ≤ last, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+3))
    (htime : ∀ i ≤ last, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime)
    {initial : Finset ℕ} {Q j stage primeFloor cutoff protect : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (state : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i : Fin (m*N) => primeIncidenceExactCount ae x.s i.val) act done stage μ)
    (st : PrimeGreedyState initial base Q j modulus μ)
    (hPoolEq : ∀ t ≤ last, pool t = st.live t)
    (hLast : last+1 = Q-j)
    (hA : ∀ i : Fin (m*N), A i.val = true ↔ i ∈ state.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ state.state.marked)
    (hae : ae.Pre μ protect) (hpa : protect ≤ base) (hpg : protect ≤ gt)
    (hP : 0 < primeFloor) (hGap : 3*ae.U < primeFloor^(cutoff+1))
    (hPrimes : ∀ p ∈ initial, p.Prime) (hLarge : ∀ p ∈ initial, primeFloor ≤ p)
    (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hdecay : let W := fullFoldActiveWitnesses ae x.s state.state.active
              let gap (w : (_ : Fin (m*N)) × ℕ) := fullFoldIncidenceGap ae w.1.val w.2
              ((falseWitnesses W gap modulus).card : ℝ) ≤ rate^j * (falseWitnesses W gap 1).card) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(oracleTime+tAggr N m+150)+tArgmin N (last+1)+180) fun ret out =>
      ∃ next : ℕ, ret = (next : ℤ) ∧
        Nonempty (PrimeGreedyState initial base Q (j+1) next out) ∧
        (let W := fullFoldActiveWitnesses ae x.s state.state.active
         let gap (w : (_ : Fin (m*N)) × ℕ) := fullFoldIncidenceGap ae w.1.val w.2
         ((falseWitnesses W gap next).card : ℝ) ≤ rate^(j+1) * (falseWitnesses W gap 1).card) ∧
        Kept μ out protect ∧ (∀ a < gt, Outside base (last+1) a → out a = μ a) := by
  refine (primeGreedyRound_of_oracle x hentry hscan hrow haggr hchoose hargmin hselect herase hsol
    htri hwidth hwidthN hlen hpool hdistinct hact hdone hbase hacts hdones htable hcnt htop hw
    hmod hprime hprod hword hscore hdepth hneed htime).mono le_rfl ?_
  rintro ret out ⟨k,hk,hargmin',hret,hframe,live,hread,hLiveDistinct,hLive⟩
  let G := primeOracleRows x N m modulus pool A
  have hRow (t : ℕ) (ht : t ≤ last) (g : ℕ) (_ : g < N) :
      G t g = aggrSum N g A (cntOf ae.n x.s (modulus*st.live t) ae.AB ae.BC ae.AC) m := by
    unfold G primeOracleRows
    rw [hPoolEq t ht]
    rw [heq]
  have hLive' (p : ℕ) : (∃ i < last, live i = p) ↔
      (∃ i ≤ last, st.live i = p) ∧ p ≠ st.live k := by
    rw [hLive p,hPoolEq k hk]
    constructor
    · rintro ⟨⟨i,hi,he⟩,hne⟩
      exact ⟨⟨i,hi,(hPoolEq i hi).symm.trans he⟩,hne⟩
    · rintro ⟨⟨i,hi,he⟩,hne⟩
      exact ⟨⟨i,hi,(hPoolEq i hi).trans he⟩,hne⟩
  have hNext := st.advance_round (fullFoldActiveWitnesses ae x.s state.state.active)
    (fun w => fullFoldIncidenceGap ae w.1.val w.2) (fun t => remSum D G t N)
    hLast hk hargmin' (fun t ht => fullFoldGreedyScore_eq_total ae hN state A D G hA hD (hRow t ht))
    hP hGap hPrimes hLarge (fun w _ => fullFoldIncidence_gap_le ae hae w.1.val w.2)
    hrate hratio hdecay hpa hpg hframe live hread hLiveDistinct hLive'
  exact ⟨modulus*st.live k,by rw [hret,hPoolEq k hk,Nat.cast_mul],hNext.1,hNext.2.1,hNext.2.2,hframe⟩

/-- The selected modulus is the product of exactly the selected primes. -/
theorem fullFoldGreedyModulus_le {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    modulus ≤ (2*floor)^j := by
  rw [st.modulusEq]
  calc
    _ ≤ ∏ _ ∈ st.selected, 2*floor := Finset.prod_le_prod' fun p hp =>
      ((mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (st.selectedSubset hp))).2.2.le
    _ = _ := by rw [Finset.prod_const,st.selectedCard]

theorem fullFoldGreedyTrialModulus_le {floor base Q j modulus slot : ℕ} {mem : ℕ → ℤ}
    (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    (hslot : slot < Q-j) : modulus*st.live slot ≤ (2*floor)^(j+1) := by
  have hmem := ((st.liveMem (st.live slot)).mp ⟨slot,hslot,rfl⟩)
  have hP := (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hmem).1)
  rw [pow_succ]
  exact Nat.mul_le_mul (fullFoldGreedyModulus_le hfloor st) hP.2.2.le

/-- State threaded through the greedy loop after the prime sieve. -/
def FullFoldGreedyMemory {W : Type*} (floor base protect : ℕ)
    (witnesses : Finset W) (gap : W → ℤ) (rate : ℝ) (μ : ℕ → ℤ)
    (j modulus : ℕ) (mem : ℕ → ℤ) : Prop :=
  Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base
    (foldedPrimePoolList floor).length j modulus mem) ∧
  ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
    rate^j * (falseWitnesses witnesses gap 1).card ∧ Kept μ mem protect

/-- Run the native greedy loop starting from the sieve's actual prime list
and modulus one. Round correctness is uniform over the live prefix. -/
theorem fullFoldGreedyLoop_meets {lim : Limits} {P : Program}
    {d entry pRound s cnt top act gt N blocks base marks mins rounds roundTime floor protect : ℕ}
    {μ : ℕ → ℤ} {rate : ℝ}
    (x : Light.Sec3.AEInst) (active : Finset (Fin (blocks*N)))
    (hentry : P[entry]? = some (primeGreedyLoopBody pRound))
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hroom : rounds < (foldedPrimePoolList floor).length)
    (hrounds : (rounds : ℤ) ≤ lim.word)
    (hlast : (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hminInit : ∀ i < blocks*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+blocks*N ≤ gt)
    (hminApart : Apart base (foldedPrimePoolList floor).length mins (blocks*N))
    (hfloor : 0 < floor) (hword : (((2*floor)^rounds : ℕ) : ℤ) ≤ lim.word)
    (hround : ∀ j < rounds, ∀ M mem,
      FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ j M mem →
      Meets lim P pRound (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,s,M,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList floor).length-1-j : ℕ) : ℤ),marks] mem roundTime
        fun ret out => ∃ M' : ℕ, ret = (M' : ℤ) ∧
          FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ (j+1) M' out ∧
          ∀ a < gt, Outside base ((foldedPrimePoolList floor).length-j) a → out a = mem a) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,
        (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ),marks,rounds] μ
      (rounds*(roundTime+100)+20) fun ret out =>
      ∃ M : ℕ, ret = (M : ℤ) ∧
        FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ rounds M out ∧
        ∀ i < blocks*N, out (mins+i) = (s : ℤ) := by
  let inv (j M : ℕ) (mem : ℕ → ℤ) :=
    j ≤ rounds ∧ FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ j M mem ∧
      ∀ i < blocks*N, mem (mins+i) = (s : ℤ)
  refine (primeGreedyLoop_meets inv hentry ?_ (by omega) hrounds hlast hdepth ?_ ?_).mono le_rfl ?_
  · exact ⟨Nat.zero_le _,⟨⟨PrimeGreedyState.startFromPool hpool⟩,by simp,fun _ _ => rfl⟩,hminInit⟩
  · rintro j M mem ⟨hj,⟨⟨st⟩,_,_⟩,_⟩
    have h := (fullFoldGreedyModulus_le hfloor st).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) hj)
    exact (Int.ofNat_le.mpr h).trans hword
  · intro j hj M mem hm
    refine (hround j hj M mem hm.2.1).mono le_rfl ?_
    rintro _ out ⟨next,hret,hnext,hFrame⟩
    refine ⟨next,hret,Nat.succ_le_of_lt hj,hnext,fun i hi => ?_⟩
    have hApart : Outside base ((foldedPrimePoolList floor).length-j) (mins+i) := by
      unfold Outside
      unfold Apart at hminApart
      omega
    exact (hFrame _ (by omega) hApart).trans (hm.2.2 i hi)
  · rintro _ _ ⟨M,hret,_,hm,hmin⟩
    exact ⟨M,hret,hm,hmin⟩

/-- Specialize the native classifier to the actual signed triangle sums
and block-major counts used by the full-fold host. -/
theorem fullFoldTrialClassify_meets
    {lim : Limits} {P : Program} {p d dst mins count len s cutoff fr : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hx : x.Pre μ fr)
    (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i : Fin len, μ (mins+i.val) =
      ((scanTrialMinima state.remaining
        (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
        (Vector.replicate len s)).get i : ℤ))
    (hcount : ∀ i < len, μ (count+i) = (state.payload[i]?.getD 0 : ℕ))
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup) (stored : state.payload = read state.modulus)
    (correct : ∀ i : Fin len, ∀ m, (read m)[i.val]?.getD 0 =
      cntOf x.n s m x.AB x.BC x.AC i.val)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim P p d [dst,mins,count,len,state.remaining.length,cutoff] μ (trialClassifyTime len)
      (fun _ out => SameOutside μ out dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff read state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  have hCap (i : ℕ) (hi : i < len) : state.payload[i]?.getD 0 ≤ s := by
    rw [stored, correct ⟨i,hi⟩]
    exact cntOf_le_s _ _
  have h := trialClassify_scanned_meets (d := d) read state hentry hmin hcount hCap hdst hmins hcounts
    hsepM hsepC hwords htwo hproducts
    (fun i => fullFoldIncidenceWitnesses x s i.val) (fun i => fullFoldIncidenceGap x i.val)
    primeFloor (3*x.U) hne distinct stored
    (fun i m => (correct i m).trans (fullFoldIncidence_modular x s i.val m).symm)
    (fun i => fullFoldIncidence_card_le x s i.val) hP hGap hcut prime large
    (fun i w _ => fullFoldIncidence_gap_le x hx i.val w)
  exact h.mono le_rfl (fun _ _ ⟨hframe,hcert⟩ => ⟨hframe,fun i => by
    simpa only [fullFoldIncidence_exact] using hcert i⟩)

/-- Mathematical payload of a count call. The executable scan reads the
oracle buffer and does not build this specification array separately. -/
def fullFoldTrialPayload (x : Light.Sec3.AEInst) (s len modulus : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin len => cntOf x.n s modulus x.AB x.BC x.AC i.val

theorem fullFoldTrialPayload_get (x : Light.Sec3.AEInst) (s len modulus i : ℕ)
    (hi : i < len) :
    (fullFoldTrialPayload x s len modulus)[i]?.getD 0 = cntOf x.n s modulus x.AB x.BC x.AC i := by
  have hi' : i < (fullFoldTrialPayload x s len modulus).size := by
    simpa [fullFoldTrialPayload] using hi
  rw [Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [fullFoldTrialPayload]

/-- Instantiate the remaining-prime scan with the modular-count task. -/
theorem fullFoldTrialScan_of_oracle {P₀ R : Program} {lim : Limits}
    {pEntry pOracle pMin d s mins cnt top base guard len time : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hentry : (P₀ ++ R)[pEntry]? = some (trialMinScanBody pOracle pMin))
    (hminEntry : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d < lim.depth) (hx : x.Pre μ guard)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hlist : Seg μ base (state.remaining.map fun p : ℕ => (p : ℤ)))
    (hbase : base+state.remaining.length ≤ guard) (hguard : guard ≤ mins)
    (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top) (htop : top ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hpos : ∀ q ∈ state.remaining, 1 ≤ state.modulus*q)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hneed : ∀ q ∈ state.remaining, (need [x.n,x.U,s,state.modulus*q]).Ok lim top (d+1))
    (htime : ∀ q ∈ state.remaining, To [x.n,x.U,s,state.modulus*q] ≤ time) :
    Meets lim (P₀ ++ R) pEntry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ out => Kept μ out guard ∧ ∀ i : Fin len, out (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (fullFoldTrialPayload x s len (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len s)).get i : ℤ)) := by
  refine trialMinScan_meets (fullFoldTrialPayload x s len) state hentry hminEntry hdepth hlist hbase hguard hmins
    (hcnt.trans htop) hwords hmprod hinit ?_
  intro j hj mem hkeep
  let q := state.remaining[j]
  have hq : q ∈ state.remaining := List.getElem_mem hj
  let y : OracleInst := ⟨x.toTriInst,s,state.modulus*q,cnt⟩
  have hylen : len = y.len := hlen
  have htri := hx.toPre.keep hkeep
  have hguardCnt : guard ≤ y.cnt := by change guard ≤ cnt; omega
  have hy : y.Pre mem top := by
    refine ⟨htri.mono (by omega),hs,hsN,hpos q hq,?_,?_,?_,?_⟩
    · exact hylen ▸ hcnt
    · exact Or.inl (htri.belowAB.trans hguardCnt)
    · exact Or.inl (htri.belowBC.trans hguardCnt)
    · exact Or.inl (htri.belowAC.trans hguardCnt)
  exact trialMinScan_oracleCall horacle y (fullFoldTrialPayload x s len (state.modulus*q)) hy (hneed q hq) (htime q hq)
    hylen (fullFoldTrialPayload_get x s len (state.modulus*q))

/-- Connect the actual remaining-prime scan to the native classifier. The
scan preserves the saved winning payload under its protected boundary. -/
theorem fullFoldFinalTrialCert_meets
    {lim : Limits} {P : Program} {p pScan pClassify d dst mins winning cnt top base len s cutoff fr time : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hx : x.Pre μ fr)
    (hentry : P[p]? = some (finalTrialCertBody pScan pClassify))
    (hclass : P[pClassify]? = some trialClassifyBody)
    (hdepth : d < lim.depth)
    (hscan : Meets lim P pScan (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ out => Kept μ out fr ∧ ∀ i : Fin len, out (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (fullFoldTrialPayload x s len (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len s)).get i : ℤ)))
    (hcount : ∀ i < len, μ (winning+i) = (state.payload[i]?.getD 0 : ℕ))
    (hwinning : winning+len ≤ fr)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : winning+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup)
    (stored : state.payload = fullFoldTrialPayload x s len state.modulus)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim P p d [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,
      state.remaining.length,dst,winning,cutoff] μ
      (trialMinScanTime state.remaining.length len time + trialClassifyTime len + 25)
      (fun _ out => KeptBut μ out fr dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  refine finalTrialCert_meets (fullFoldTrialPayload x s len) state hentry hdepth (le_trans (by norm_num) htwo) hscan ?_
  intro mem hkeep hmin
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hkeep }
  have hread (i : ℕ) (hi : i < len) :
      mem (winning+i) = (state.payload[i]?.getD 0 : ℕ) :=
    (hkeep _ (by omega)).trans (hcount i hi)
  refine (fullFoldTrialClassify_meets x (fullFoldTrialPayload x s len) state hx' hclass hmin hread hdst hmins hcounts
    hsepM hsepC hwords htwo hproducts primeFloor hne distinct stored (fun i m => fullFoldTrialPayload_get x s len m i.val i.isLt) hP hGap
    hcut prime large).mono le_rfl ?_
  rintro _ out ⟨hframe,hcert⟩
  exact ⟨fun i hi => (hframe i hi.2).trans (hkeep i hi.1),hcert⟩

/-- Compute the winning counts, scan the remaining primes, and classify.
The same modular-count solver supplies every payload in the phase. -/
theorem fullFoldPrimeFinish_of_oracle {P₀ R : Program} {lim : Limits}
    {p pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hentry : (P₀ ++ R)[p]? = some (primeFinishBody pOracle pCert))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+2 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hmod : 1 ≤ state.modulus)
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hlist : Seg μ base (state.remaining.map fun p : ℕ => (p : ℤ)))
    (hbase : base+state.remaining.length ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hneedWin : (need [x.n,x.U,s,state.modulus]).Ok lim top (d+1))
    (hneedTrial : ∀ q ∈ state.remaining, (need [x.n,x.U,s,state.modulus*q]).Ok lim top (d+3))
    (htimeWin : To [x.n,x.U,s,state.modulus] ≤ time)
    (htimeTrial : ∀ q ∈ state.remaining, To [x.n,x.U,s,state.modulus*q] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup)
    (stored : state.payload = fullFoldTrialPayload x s len state.modulus)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,
      state.remaining.length,dst,winning,cutoff] μ
      (time + (trialMinScanTime state.remaining.length len time + trialClassifyTime len + 25) + 60)
      (fun _ out => KeptBut μ out protect dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  let y : OracleInst := ⟨x.toTriInst,s,state.modulus,winning⟩
  have hylen : y.len = len := hlen.symm
  have hWinTop : winning+len ≤ top := by omega
  have hMinTop : mins+len ≤ top := by omega
  have hW : protect ≤ y.cnt := hprotect
  have hy : y.Pre μ top :=
    ⟨hx.toPre.mono (by omega),hs,hsN,hmod,hylen.symm ▸ hWinTop,
      Or.inl (hx.belowAB.trans hW),Or.inl (hx.belowBC.trans hW),Or.inl (hx.belowAC.trans hW)⟩
  refine primeFinish_meets y hentry horacle hy hneedWin htimeWin hylen (by omega) ?_
  intro mem hread hframe
  change (∀ i < len, mem (winning+i) = _) at hread
  change KeptBut μ mem top winning len at hframe
  have hKeep : Kept μ mem protect := fun i hi => hframe i ⟨by omega,Or.inl (by omega)⟩
  have hx' : x.Pre mem guard := { hx with
    toPre := (hx.toPre.keep hKeep).mono (by omega)
    belowOut := hx.belowOut.trans (by omega) }
  have hlist' : Seg mem base (state.remaining.map fun p : ℕ => (p : ℤ)) := by
    intro i hi
    have hi' : i < state.remaining.length := by simpa only [List.length_map] using hi
    exact (hframe _ ⟨by omega,Or.inl (by omega)⟩).trans (hlist i hi)
  have hinit' (i : ℕ) (hi : i < len) : mem (mins+i) = (s : ℤ) :=
    (hframe _ ⟨by omega,Or.inr (by omega)⟩).trans (hinit i hi)
  have hscanRun := fullFoldTrialScan_of_oracle x state hscan hmin horacle (by omega) hx'
    hs hsN hlen hlist' (by omega) hguard hmins hcnt htop hwords hmprod
    (fun q hq => Nat.mul_pos hmod (prime q hq).pos) hinit' hneedTrial htimeTrial
  refine (fullFoldFinalTrialCert_meets x state hx' hcert hclass (by omega) hscanRun
    (fun i hi => by rw [stored, fullFoldTrialPayload_get x s len _ _ hi]; exact hread i hi)
    hwinning hdst (hMinTop.trans htop) (hWinTop.trans htop) hsepM hsepC hwords htwo hproducts
    primeFloor hne distinct stored hP hGap hcut prime large).mono le_rfl ?_
  rintro _ out ⟨hout,hcerts⟩
  exact ⟨fun i hi => (hout i ⟨by omega,hi.2⟩).trans (hKeep i hi.1),hcerts⟩

/-- A certificate pass may choose its certificates at runtime. Its postcondition
supplies their soundness and the per-incidence charges used by the host. -/
theorem fullFoldCertifiedStage_meets {lim : Limits} {P : Program}
    {d entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock
      n U ab bc ac s modulus cnt top act gt N blocks base last marks rounds
      mins cert winning cutoff stageTime protect j : ℕ}
    {μ : ℕ → ℤ} {z : Fin (blocks*N) → ℕ} (hN : 0 < N)
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks j μ)
    (hentry : P[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hstage : Meets lim P pStage (d+1)
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ stageTime fun _ mem =>
      ∃ (A D : ℕ → Bool) (C : ℕ → Certificate)
        (falseCount : Fin (blocks*N) → ℕ) (initialMass finalMass live : ℕ) (rate : ℝ),
        Arr mem act (blocks*N) (fun i => bitB (A i)) ∧
        Arr mem cert (blocks*N) (fun i => trialCertificateCode (C i)) ∧
        Arr mem marks N (fun i => bitB (D i)) ∧ Kept μ mem protect ∧
        (∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active) ∧
        (∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked) ∧
        (∀ i ∈ st.state.active, C i.val = .yes → 0 < z i) ∧
        (∀ i ∈ st.state.active, C i.val = .no → z i = 0) ∧
        (∀ i ∈ st.state.active, C i.val = .undecided → live-cutoff ≤ cutoff*falseCount i) ∧
        (∑ i ∈ st.state.active, falseCount i) = finalMass ∧
        0 ≤ rate ∧ rate ≤ 1/2 ∧ 0 < live ∧ (cutoff : ℝ) ≤ rate*live ∧
        (finalMass : ℝ) ≤ rate^rounds*initialMass ∧ initialMass ≤ s * st.state.active.card ∧
        4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : P[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hpa : protect ≤ act) (hpm : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ (stageTime+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks (j+1) mem) ∧
        Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold primeEqualityStageBody
  refine Ends.callToThen hstage ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨A,D,C,falseCount,initialMass,finalMass,live,rate,ha,hc,hm,hkeep,hA,hD,hyes,hno,
      hcharge,hfinal,hrate,hhalf,hpool,hratio,hdecay,hinitial,henough⟩
    refine Ends.callTo (equalityUpdate_meets huEntry hmEntry hpEntry hmBlock hpBlock ha hc hm
      hsa hsc hsm hda hdc hac hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hm',ha',hframe⟩
      refine ⟨EqualityStageMemory.step_of_charges hN st A D C hA hD hyes hno
        falseCount initialMass finalMass live cutoff rounds s rate hcharge hfinal hrate hhalf
        hpool hratio hdecay hinitial henough hm' ha',?_⟩
      exact fun i hi => (hframe i (Or.inl (by omega)) (Or.inl (by omega))).trans (hkeep i hi)
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `FullFoldGreedyNative` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

theorem fullFoldGreedyLoop_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pRound pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base done oracleTime s cnt mins rounds roundTime floor protect stage cutoff : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (hN : 0 < N) {rate : ℝ}
    (st : EqualityStageMemory (fun i : Fin (m*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act done stage μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyLoopBody pRound))
    (hround : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hfloor : 0 < floor) (hroom : rounds < (foldedPrimePoolList floor).length)
    (hwidth : 1 ≤ s) (hwidthN : s ≤ x.n) (hlen : (x.n+s-1)/s*(x.n*x.n) = m*N)
    (hact : act+m*N ≤ protect) (hdone : done+N ≤ protect) (hpa : protect ≤ base)
    (hbase : base+(foldedPrimePoolList floor).length ≤ gt)
    (hminInit : ∀ i < m*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+m*N ≤ gt)
    (hminApart : Apart base (foldedPrimePoolList floor).length mins (m*N))
    (htable : gt+(foldedPrimePoolList floor).length*N ≤ cnt)
    (hcnt : cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hQ : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word)
    (hproducts : (((2*floor)^rounds : ℕ) : ℤ) ≤ lim.word)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hword : ((m*s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*s)+N+(foldedPrimePoolList floor).length+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+3 < lim.depth)
    (hneed : ∀ p ≤ (2*floor)^rounds, (need [x.n,x.U,s,p]).Ok lim top (d+4))
    (htime : ∀ p, FullFoldScheduledModulus floor (rounds+1) p → To [x.n,x.U,s,p] ≤ oracleTime)
    (hTick : ∀ q ≤ (foldedPrimePoolList floor).length,
      q*(oracleTime+tAggr N m+150)+tArgmin N q+180 ≤ roundTime)
    (hGap : 3*x.U < floor^(cutoff+1)) (hrate : 0 ≤ rate)
    (hratio : (cutoff : ℝ) ≤ rate*((foldedPrimePoolList floor).length-rounds : ℕ)) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,m,base,
        (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ),done,rounds] μ
      (rounds*(roundTime+100)+20) fun ret out =>
      ∃ M : ℕ, ret = (M : ℤ) ∧
        FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s st.state.active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ rounds M out ∧
        ∀ i < m*N, out (mins+i) = (s : ℤ) := by
  classical
  let Q := (foldedPrimePoolList floor).length
  refine fullFoldGreedyLoop_meets x st.state.active hentry hpool hroom (by omega) (by omega)
    (by omega) hminInit hminBound hminApart hfloor hproducts ?_
  rintro j hj M mem ⟨⟨pool⟩,hdecay,hkeep⟩
  let last := Q-1-j
  have hLast : last+1 = Q-j := by dsimp [last]; omega
  have hLive (i : ℕ) (hi : i ≤ last) : i < Q-j := by omega
  have hPrime (p : ℕ) (hp : p ∈ (foldedPrimePoolList floor).toFinset) :=
    (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp hp)
  have hLivePrime (i : ℕ) (hi : i ≤ last) :=
    hPrime (pool.live i) (Finset.mem_sdiff.mp ((pool.liveMem _).mp ⟨i,hLive i hi,rfl⟩)).1
  have hM : 0 < M := by
    rw [pool.modulusEq]
    exact Finset.prod_pos fun p hp => (hPrime p (pool.selectedSubset hp)).1.pos
  have hP (i : ℕ) (hi : i ≤ last) : M*pool.live i ≤ (2*floor)^rounds :=
    (fullFoldGreedyTrialModulus_le hfloor pool (hLive i hi)).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (by omega))
  have hMw : (M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((fullFoldGreedyModulus_le hfloor pool).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (by omega)))).trans hproducts
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hkeep }
  let current : EqualityStageMemory (fun i : Fin (m*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act done stage mem :=
    { st with activeRead := fun i => (hkeep _ (by have := i.isLt; omega)).trans (st.activeRead i)
              marksRead := fun g => (hkeep _ (by have := g.isLt; omega)).trans (st.marksRead g) }
  let A (i : ℕ) := if hi : i < m*N then decide (⟨i,hi⟩ ∈ st.state.active) else false
  let D (g : ℕ) := if hg : g < N then decide (⟨g,hg⟩ ∈ st.state.marked) else false
  have hA (i : Fin (m*N)) : A i.val = true ↔ i ∈ current.state.active := by simp [A,i.isLt,current]
  have hD (g : Fin N) : D g.val = true ↔ g ∈ current.state.marked := by simp [D,g.isLt,current]
  let y : OracleInst := ⟨x.toTriInst,s,M,cnt⟩
  have hRatio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ) :=
    hratio.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hrate)
  have hT : gt+(last+1)*N ≤ cnt :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right N (by omega : last+1 ≤ Q)) gt).trans htable
  have hS : ((N*(m*s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : N*(m*s)+N+(last+1)+1 ≤ N*(m*s)+N+Q+1)).trans hscore
  have hRun := fullFoldGreedyRound_of_oracle (d := d+1) y x rfl hround hscan hrow haggr hchoose
    hargmin hselect herase hsol (hx'.toPre.mono (by omega)) hwidth hwidthN hlen
    (fun i hi => pool.liveRead i (hLive i hi))
    (fun i hi k hk => pool.liveDistinct i (hLive i hi) k (hLive k hk))
    (fun i hi => by simpa only [A,dif_pos hi] using current.activeRead ⟨i,hi⟩)
    (fun g hg => by simpa only [D,dif_pos hg] using current.marksRead ⟨g,hg⟩)
    (by omega : base+last < gt) (by omega : act+m*N ≤ gt) (by omega : done+N ≤ gt)
    hT hcnt htop hw hMw
    (fun i hi => (Int.ofNat_le.mpr (hLivePrime i hi).2.2.le).trans hprimeWord)
    (fun i hi => ⟨Nat.mul_pos hM (hLivePrime i hi).1.pos,
      by rw [← Nat.cast_mul]; exact (Int.ofNat_le.mpr (hP i hi)).trans hproducts⟩)
    hword hS (by omega) (fun i hi => hneed _ (hP i hi)) (fun i hi => htime _ (pool.scheduledTrial (hLive i hi) (by omega)))
    hN current pool (fun _ _ => rfl) hLast hA hD hx' hpa (by omega)
    hfloor hGap (fun p hp => (hPrime p hp).1) (fun p hp => (hPrime p hp).2.1) hrate hRatio hdecay
  refine hRun.mono (hTick _ (by omega)) ?_
  rintro _ out ⟨next,hret,hst,hMass,hKeep,hFrame⟩
  exact ⟨next,hret,⟨hst,hMass,fun i hi => (hKeep i hi).trans (hkeep i hi)⟩,by simpa only [hLast] using hFrame⟩

end APSPResearch

end

/-! ### merged from `FullFoldAllEdgesHost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The concrete initialization and halving loop, followed by the canonical
answer copy. Each call to the stage entry must establish the certified
halving invariant for the block-major incidences. -/
theorem fullFoldAllEdgesHost_meets {lim : Limits} {P : Program}
    {d entry pAuto pCopy pBits pHost pInit pFill pLoop pStage s fr cnt top act gt blocks base guard
      marks rounds mins cert winning cutoff tmp table stageTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (hentry : P[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : P[pCopy]? = some copyBody)
    (hauto : P[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : P[pBits]? = some blockBitsBody)
    (hhost : P[pHost]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hs : 0 < s) (hn : 0 < x.n)
    (hblocks : blocks = (x.n+s-1)/s)
    (hact : fr ≤ act) (hmarks : fr ≤ marks)
    (hout : x.out+x.n*x.n ≤ fr)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hdepth : d+3 < lim.depth)
    (hgeometry :
      let N := x.n*x.n
      let len := blocks*N
      act+len ≤ lim.space ∧ marks+N ≤ lim.space ∧ Apart act len marks N ∧
      (2 : ℤ)^Nat.size len ≤ lim.word ∧ (Nat.size len : ℤ) ≤ lim.word)
    (hstage :
      let N := x.n*x.n
      let len := blocks*N
      let pair (i : Fin len) : Fin N := ⟨i.val%N,Nat.mod_lt _ (Nat.mul_pos hn hn)⟩
      let z (i : Fin len) := primeIncidenceExactCount x s i.val
      ∀ j < Nat.log 2 len+1, ∀ mem,
        Nonempty (EqualityStageMemory pair z act marks j mem) → Kept μ mem fr →
        Meets lim P pStage (d+4)
          [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,(N : ℤ),blocks,base,guard,marks,rounds,
            mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' =>
          Nonempty (EqualityStageMemory pair z act marks (j+1) mem') ∧ Kept μ mem' fr) :
    let N := x.n*x.n
    let len := blocks*N
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,(N : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,x.out] μ
      (blockBitsTime len+(fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime N+60)
      (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only at hgeometry hstage ⊢
  let N := x.n*x.n
  let len := blocks*N
  have hN : 0 < N := Nat.mul_pos hn hn
  have hB : 0 < blocks := by
    rw [hblocks]
    exact Nat.div_pos (by omega) hs
  have hLen : 0 < len := Nat.mul_pos hB hN
  obtain ⟨hfitA,hfitM,hsep,hmax,hsize⟩ := hgeometry
  have hLog : Nat.log 2 len+1 = Nat.size len :=
    le_antisymm (Nat.lt_size.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hLen)))
      (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide) len))
  let pair (i : Fin len) : Fin N := ⟨i.val%N,Nat.mod_lt _ hN⟩
  let z (i : Fin len) := primeIncidenceExactCount x s i.val
  refine primeEqualityCopyOut_meets x hentry hcopy ?_ hs (by omega) hfitM hmarks hout hw
  apply primeEqualityAuto_meets hauto hbits hmax hsize hLen (by omega)
  refine (primeEqualityHost_exact pair z hhost hinit hfill hloop hfitA hfitM hsep hact hmarks
    hw hword (by rw [hLog]; exact hsize) (by omega) ?_).mono le_rfl ?_
  · intro j hj mem hmem hkeep
    simpa only [Nat.add_assoc] using hstage j hj mem hmem hkeep
  · rintro _ mem ⟨hkeep,hbit,hHit⟩
    refine ⟨hkeep,hbit,?_⟩
    intro q hq
    have h := hHit ⟨q,hq⟩
    rw [← hblocks]
    exact h.trans ⟨fun ⟨i,hi,hz⟩ => ⟨i.val,i.isLt,congrArg Fin.val hi,hz⟩,
      fun ⟨i,hi,he,hz⟩ => ⟨⟨i,hi⟩,Fin.ext he,hz⟩⟩

end APSPResearch

end

/-! ### merged from `OracleWalshEncoderBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open scoped BigOperators

/-- For the native oracle packing, a signed unit input needs word capacity
at most twice the unpadded number of outer addresses. -/
theorem oraclePackedWalshUnitWordFit {x : OracleInst} {index maxModulus : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus)
    {word : ℤ}
    (hword : ((2*x.n*(oraclePackedLayout x index maxModulus hm hp).side : ℕ) : ℤ) ≤ word) :
    ((2^(oraclePackedLayout x index maxModulus hm hp).outerBits*1 : ℕ) : ℤ) ≤ word := by
  have hpadded := (fullFoldAddressShape_overhead x.n x.s maxModulus hn hs hm).2.1
  change 2^(oraclePackedLayout x index maxModulus hm hp).outerBits <
    2*(x.n*(oraclePackedLayout x index maxModulus hm hp).side) at hpadded
  rw [Nat.mul_one]
  exact (by exact_mod_cast (show 2^(oraclePackedLayout x index maxModulus hm hp).outerBits ≤
    2*x.n*(oraclePackedLayout x index maxModulus hm hp).side by
      rw [Nat.mul_assoc]
      exact hpadded.le) : ((2^(oraclePackedLayout x index maxModulus hm hp).outerBits : ℕ) : ℤ) ≤ _).trans hword

/-- The executable butterfly costs its materialized volume times a linear
factor in its address depth, including the power table and setup. -/
theorem walshButterflyInitTime_le_volume (bits : ℕ) :
    walshButterflyInitTime bits ≤ 191*(bits+1)*2^bits := by
  have hpow : 1 ≤ (2 : ℕ)^bits := Nat.succ_le_of_lt (by positivity)
  have hsmall := Nat.mul_le_mul_left (127*bits+53) hpow
  unfold walshButterflyInitTime walshButterflyLoopTime powTableTime
  calc
    _ = 64*bits*2^bits + (127*bits+53) := by ring
    _ ≤ 64*bits*2^bits + (127*bits+53)*2^bits := by
      simpa using Nat.add_le_add_left hsmall (64*bits*2^bits)
    _ = (191*bits+53)*2^bits := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A polynomial materialized-volume bound already controls every butterfly
depth, so the time overhead is logarithmic without a separate depth premise. -/
theorem walshEncoderFuel_le_log_volume {ι : Type*} (calls : Finset ι) (bits : ι → ℕ)
    (n C rate : ℝ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hrate : rate ≤ 3)
    (hvol : (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) ≤ C*n^rate) :
    (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤
      191 * ((Real.log C + 3*Real.log n) / Real.log 2 + 1) * (C*n^rate) := by
  have hnpos : 0 < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := (Real.log C + 3*Real.log n) / Real.log 2 + 1
  have hL : 0 ≤ L := by
    unfold L
    have := Real.log_nonneg hC
    have := Real.log_nonneg hn
    positivity
  calc
    _ ≤ ∑ call ∈ calls, (191*L) * ((2^bits call : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro call hc
      have hsingle : ((2^bits call : ℕ) : ℝ) ≤ C*n^rate :=
        (Finset.single_le_sum (f := fun c => ((2^bits c : ℕ) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hc).trans hvol
      have hlog := Real.log_le_log (show (0 : ℝ) < ((2^bits call : ℕ) : ℝ) by positivity) hsingle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        Real.log_mul (by linarith : C ≠ 0) (Real.rpow_pos_of_pos hnpos rate).ne',
        Real.log_rpow hnpos] at hlog
      have hb : (bits call : ℝ)+1 ≤ L := by
        unfold L
        apply add_le_add_left
        apply (le_div_iff₀ hlog2).mpr
        nlinarith only [hlog, mul_le_mul_of_nonneg_left hrate (Real.log_nonneg hn)]
      calc
        _ ≤ (191*((bits call : ℝ)+1)) * ((2^bits call : ℕ) : ℝ) := by
          exact_mod_cast walshButterflyInitTime_le_volume (bits call)
        _ ≤ _ := by gcongr
    _ = (191*L) * (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)


/-- Any fixed positive exponent allowance absorbs the executable scheduler's
logarithmic factor, uniformly over call schedules and polynomial rates. -/
theorem walshEncoderFuel_le_power_eventually {ι : Type*} (C δ : ℝ)
    (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℝ in Filter.atTop,
      ∀ (calls : Finset ι) (bits : ι → ℕ) (rate : ℝ), rate ≤ 3 →
        (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) ≤ C*n^rate →
        (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤ K*n^(rate+δ) := by
  let K := (191 : ℝ) * ((Real.log C + 3) / Real.log 2 + 1) * C
  have hlogC := Real.log_nonneg hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hδ).eventuallyLE
  filter_upwards [hlog, Filter.eventually_ge_atTop (Real.exp 1)] with n hnlog hn calls bits rate hr hv
  have hnpos : 0 < n := (Real.exp_pos _).trans_le hn
  have h1log := Real.log_le_log (Real.exp_pos 1) hn
  rw [Real.log_exp] at h1log
  have hn1 : 1 ≤ n := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hn
  have hnpow : 0 ≤ n^δ := Real.rpow_nonneg hnpos.le _
  have hlogn : Real.log n ≤ n^δ :=
    (le_abs_self _).trans (by simpa [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnpow] using hnlog)
  have hcoeff : (Real.log C + 3*Real.log n) / Real.log 2 + 1 ≤
      ((Real.log C + 3) / Real.log 2 + 1) * Real.log n := by
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    have hm := mul_le_mul_of_nonneg_left h1log hlogC
    have hh : (Real.log C + 3*Real.log n) / Real.log 2 ≤
        (Real.log C + 3)*Real.log n / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hm]) hlog2.le
    linarith only [hh, h1log]
  calc
    _ ≤ 191*((Real.log C + 3*Real.log n)/Real.log 2+1)*(C*n^rate) :=
      walshEncoderFuel_le_log_volume calls bits n C rate hn1 hC hr hv
    _ ≤ 191*(((Real.log C + 3)/Real.log 2+1)*Real.log n)*(C*n^rate) := by
      gcongr
    _ = K * (n^rate * Real.log n) := by dsimp only [K]; ring
    _ ≤ K * (n^rate*n^δ) := by gcongr
    _ = K*n^(rate+δ) := by rw [Real.rpow_add hnpos]


/-- A proved materialized-volume bound for any saved encoder phase carries
over to its executable butterflies. The charged overhead is only 10⁻¹³ in
the exponent, leaving room inside the certified 10⁻¹² headroom. -/
theorem savedFullFoldWalshEncoderFuel {ι : Type*} (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℝ in Filter.atTop,
      ∀ (x saving : ℝ), 0 ≤ x → x ≤ ((4460277595135337/10^17 : ℚ) : ℝ) →
        saving ∈ APSP.PriceCertificate.savedFullFoldPhaseSavings x →
        ∀ (calls : Finset ι) (bits : ι → ℕ),
          (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) ≤ C*n^(3-saving) →
          (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤
            K*n^(3-saving+1/10^13) ∧
          (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤
            K*n^(29913519478954/10^13 : ℝ) := by
  obtain ⟨K, hK, he⟩ := walshEncoderFuel_le_power_eventually (ι := ι) C (1/10^13)
    hC (by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [he, Filter.eventually_ge_atTop (1 : ℝ)] with n hfuel hn x saving hx hxb hs calls bits hvol
  have hsaving := APSP.PriceCertificate.savedFullFoldPhaseSavings_lower x hx hxb saving hs
  have hrate : 3-saving ≤ 3 := by linarith
  have hcharge := hfuel calls bits (3-saving) hrate hvol
  refine ⟨hcharge, hcharge.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)


/-- Transforming one outer slice per packed middle coordinate costs padded
volume within a factor eight of the corresponding unpadded volume. -/
theorem oraclePackedWalshVolume_le {x : OracleInst} {index maxModulus : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) :
    let layout := oraclePackedLayout x index maxModulus hm hp
    2^layout.middleBits * 2^layout.middleBits * 2^layout.outerBits ≤
      8*(x.s*maxModulus)*(x.n*layout.side) := by
  intro layout
  obtain ⟨_, ho, hmid⟩ := fullFoldAddressShape_overhead x.n x.s maxModulus hn hs hm
  have ho' : 2^layout.outerBits ≤ 2*(x.n*layout.side) := ho.le
  have hm' : 4^layout.middleBits ≤ 4*(x.s*maxModulus) := hmid.le
  rw [← mul_pow]
  calc
    _ ≤ (4*(x.s*maxModulus))*(2*(x.n*layout.side)) := Nat.mul_le_mul hm' ho'
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsIdsSize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

theorem h2q3wi_clk (n len mid T Lq c : ℕ) (hT : T ≤ 11*mid) (hL : mid+1 ≤ Lq) (hc : 1 ≤ c) (hn : n ≤ len) :
    60*T+50*n+len*(2*T+1)*((T+T)*40+100)+700 ≤ 23000*((len+1)*(Lq^2*c)) := by
  have h1 : 2*T+1 ≤ 22*Lq := by omega
  have h2 : (T+T)*40+100 ≤ 980*Lq := by omega
  have h3 : (2*T+1)*((T+T)*40+100) ≤ 22*Lq*(980*Lq) := Nat.mul_le_mul h1 h2
  have h4 : len*((2*T+1)*((T+T)*40+100)) ≤ len*(22*Lq*(980*Lq)) := Nat.mul_le_mul_left _ h3
  have h5 : Lq ≤ Lq^2 := by nlinarith
  have h6 : 1 ≤ Lq := by omega
  have h7 : Lq^2*1 ≤ Lq^2*c := Nat.mul_le_mul_left _ hc
  have h8 : (len+1)*(Lq^2) ≤ (len+1)*(Lq^2*c) := Nat.mul_le_mul_left _ (by omega)
  have h9 : len*(22*Lq*(980*Lq)) = 21560*(len*Lq^2) := by ring
  have h10 : len*Lq^2 ≤ (len+1)*Lq^2 := Nat.mul_le_mul_right _ (by omega)
  have h11 : 1 ≤ Lq^2 := Nat.one_le_pow _ _ h6
  have h12 : len+1 ≤ (len+1)*Lq^2 := Nat.le_mul_of_pos_right _ (by omega)
  have : len*(2*T+1)*((T+T)*40+100) = len*((2*T+1)*((T+T)*40+100)) := by ring
  nlinarith
theorem h2q3wi_pw (n T : ℕ) (hn : 1 ≤ n) (h : 2^T ≤ 65536*n^2) : 5^(T+T) ≤ (2*n)^132 := by
  have e : 5^(T+T) ≤ (2^T)^5 := by
    rw [← pow_mul, pow_add]
    calc 5^T*5^T = 25^T := by rw [← mul_pow]; norm_num
      _ ≤ 32^T := Nat.pow_le_pow_left (by norm_num) T
      _ = 2^(T*5) := by rw [show (32:ℕ) = 2^5 by norm_num, ← pow_mul, mul_comm]
  have h2 : (2^T)^5 ≤ (65536*n^2)^5 := Nat.pow_le_pow_left h 5
  have h3 : (65536*n^2)^5 = 2^80*n^10 := by
    rw [mul_pow, ← pow_mul, show (65536:ℕ) = 2^16 by norm_num, ← pow_mul]
  have h4 : 2^80*n^10 ≤ 2^132*n^132 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (Nat.pow_le_pow_right hn (by norm_num))
  rw [mul_pow]
  omega

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

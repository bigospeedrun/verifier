import Submission.M32
import Submission.M33
import Submission.M36
import Submission.M4
import Submission.M44
import Submission.M6
import Submission.M65
import Submission.M66

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorHighOwnerCacheProtectedCompiled` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 650000 in
/-- Compile one actual cache-preparation block, initialize its raw
sampler entry, and reenter the same protected compiler frame. -/
theorem selectorHighOwnerCacheProtectedCompiled_continue {w : ℕ} (S : Setting w)
    {stmt : Stmt} {st : State} {initial : ℤ → BitVec w}
    {d pos q fuel t backupIdx localIdx backup mailbox source factors table base denominator takeRate depth scan : ℕ}
    (before after : List EndStatement.Instr) (takes digits : List ℕ)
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
    (Q : State → Prop)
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
      Q out ∧ out.loc backupIdx = (backup : ℤ) ∧ out.loc localIdx = (mailbox : ℤ) ∧
      (∀ i : Fin 15, out.mem (mailbox+i.val) =
        (selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
          digits.length takes.length)[i.val]'(by exact i.isLt)) ∧
      (∀ j (hj : j < takes.length), out.mem (source+j) = (takes[j] : ℤ)) ∧
      ∀ j (hj : j < digits.length), out.mem (base+j) = (digits[j] : ℤ))) :
    let work := ((16*scan+20)*digits.length+10)*takes.length+9*takes.length+367
    ∃ (result mid : ℤ → BitVec w) (out : State) (output : List ℕ) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*fuel ∧ Framed S.toSizes out q mid ∧ Q out ∧
      Framed S.toSizes {out with mem := fun i => (result i).toInt} q result ∧
      EndStatement.exec S.code (t+work+stepsPerStep S.disp*fuel) pos initial =
        EndStatement.exec S.code (t+slack) (before.length+419) result ∧
      output.length = digits.length ∧ (∀ digit ∈ output, digit < 2^depth) ∧
      radixDigitsValue (2^depth) output = radixDigitsValue (2^depth) digits *
        (takes.map (fun x => denominator-takeRate+takeRate*x)).prod ∧
      (∀ j (hj : j < output.length), result ((base : ℤ)+j) = BitVec.ofInt w output[j]) ∧
      (∀ i : ℕ, i < 81 → result i = mid i) ∧
      (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = mid z) ∧
      (∀ z : ℤ, 81 ≤ z → z < backup → (z < factors ∨ (factors : ℤ)+takes.length ≤ z) →
        (z < table ∨ (table : ℤ)+scan ≤ z) → (z < base ∨ (base : ℤ)+digits.length ≤ z) →
        result z = mid z) := by
  intro work
  obtain ⟨mid,out,slack,hSlack,⟨hQ,hBackupLoc,hLoc,hMail,hTake,hCache⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := t+work) S hStart hLight
  have hM (i : Fin 15) : mid ((mailbox : ℤ)+i.val) = BitVec.ofInt w
      ((selectorHighOwnerCacheMailboxWords source factors table base denominator takeRate depth scan
        digits.length takes.length)[i.val]'(by exact i.isLt)) := by
    rw [← Nat.cast_add]
    exact (hFrame.rel.mem _ (by have := i.isLt; omega)).trans (congrArg (BitVec.ofInt w) (hMail i))
  have hT (j : ℕ) (hj : j < takes.length) : mid ((source : ℤ)+j) = BitVec.ofInt w takes[j] := by
    rw [← Nat.cast_add]
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (BitVec.ofInt w) (hTake j hj))
  have hB (j : ℕ) (hj : j < digits.length) : mid ((base : ℤ)+j) = BitVec.ofInt w digits[j] := by
    rw [← Nat.cast_add]
    exact (hFrame.rel.mem _ (by omega)).trans (congrArg (BitVec.ofInt w) (hCache j hj))
  obtain ⟨last,output,hRaw,hOutputLen,hOutputDigits,hValue,hRead,hAfter,hLo,hNeg,hHigh⟩ :=
    selectorHighOwnerCacheProtected_continue before after backupIdx localIdx mid backup mailbox
      source factors table base denominator takeRate depth scan (t+slack) takes digits
      hrate hden hw htake (by omega) (by omega) (by omega) hse hfe hbe
      (by exact_mod_cast hsf) (by exact_mod_cast hbf) (by exact_mod_cast hft)
      (by exact_mod_cast hbt) (by omega) hte hn hfit (by omega) hMailboxEnd hFrame
      hBackupLocal hLocal hBackupLoc hLoc (by omega) hBackupEnd
      (by exact_mod_cast hMailBefore) (by exact_mod_cast hSourceBefore)
      (by exact_mod_cast hFactorsBefore) (by exact_mod_cast hTableBefore)
      (by exact_mod_cast hBaseBefore) (by omega) hM hDigits hProduct hT hB
  refine ⟨last,mid,out,output,slack,hSlack,hFrame,hQ,hAfter,?_,hOutputLen,hOutputDigits,hValue,hRead,
    hLo,hNeg,hHigh⟩
  rw [← hLen] at hExec
  rw [← hCode] at hRaw
  exact hExec.trans (by simpa only [work,show t+work+slack = t+slack+work by omega] using hRaw)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheRepeatPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Assemble the actual sampler input witnesses from the checked cache
contents. The event base, initial weight and take map are unchanged. -/
theorem selectorHighOwnerCacheRepeat_pack {w : ℕ} {C : Type*} [DecidableEq C]
    (events : List (SamplerCacheEvent C)) (schedule : List C) (m : ℤ → BitVec w)
    (eligible margin cap depth width : ℕ)
    (hTake : ∀ e ∈ events, ∀ c ∈ schedule, e.take c ≤ 2)
    (hCache : ∀ i : Fin events.length, ∃ digits : List ℕ,
      digits.length = width ∧ (∀ digit ∈ digits, digit < 2^depth) ∧
      radixDigitsValue (2^depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        eligible margin cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read m digits.reverse) :
    ∃ packed : List (SamplerCacheEvent C),
      packed.length = events.length ∧
      (∀ i : Fin events.length,
        ∀ hi : i.val < packed.length, let out := packed[i.val]
        out.base = events[i.val].base ∧ out.weight = events[i.val].weight ∧ out.take = events[i.val].take) ∧
      (∀ e ∈ packed, e.digits.length = width ∧
        (∀ digit ∈ e.digits, digit < 2^depth) ∧
        (∀ c ∈ schedule, e.take c ≤ 2) ∧
        radixDigitsValue (2^depth) e.digits.reverse = alignedSamplingIntegerTerm schedule.toFinset
          eligible margin cap cap e.weight e.take) ∧
      (∀ e ∈ packed, e.read m e.digits) ∧
      samplerScheduleInputRows packed schedule = samplerScheduleInputRows events schedule := by
  classical
  choose digits hLen hBound hVal hRead using hCache
  let pack (i : Fin events.length) : SamplerCacheEvent C :=
    { events[i.val] with digits := (digits i).reverse }
  let packed := List.ofFn pack
  have hPacked : packed.length = events.length := by simp [packed]
  have hFields (i : Fin events.length) (hi : i.val < packed.length) : packed[i.val] = pack i := by
    simp [packed]
  refine ⟨packed,hPacked,?_,?_,?_,?_⟩
  · intro i hi
    rw [hFields]
    exact ⟨rfl,rfl,rfl⟩
  · intro event hEvent
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hEvent
    exact ⟨by simpa [pack] using hLen i,
      fun d hd => hBound i d (by simpa [pack] using hd),
      hTake events[i.val] (List.getElem_mem i.isLt),by simpa [pack] using hVal i⟩
  · intro event hEvent
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hEvent
    exact hRead i
  · unfold samplerScheduleInputRows
    apply congrArg (fun f => schedule.flatMap f)
    funext c
    apply List.ext_getElem
    · simpa using hPacked
    · intro i hi hj
      have hi' : i < packed.length := by simpa using hi
      have hj' : i < events.length := by simpa using hj
      simpa only [List.getElem_map,hFields ⟨i,hj'⟩ hi'] using
        (show ((pack ⟨i,hj'⟩).base,(pack ⟨i,hj'⟩).take c) =
          (events[i].base,events[i].take c) from rfl)

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectInvoke` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler

def selectorHighOwnerSelectMailboxRegisters : List ℤ :=
  [4,5,7,8,14,15,21,23,24,25,27,28,29,30,31,32,33,34,35,36]

def selectorHighOwnerSelectMailboxWords (layout : SamplerTraversalLayout)
    (denominator rate : ℕ) (source record : ℤ) (events candidates : ℕ) : List ℤ :=
  [1,0,1,-1,-(layout.depth : ℤ),layout.table+layout.depth-1,layout.left,-(layout.width : ℤ),
    ((2 : ℕ)^layout.depth : ℕ),layout.right,record,-(events : ℤ),record,-(events : ℤ),
    -(candidates : ℤ),source,-(events : ℤ)*candidates,record,denominator,rate]

def selectorHighOwnerSelectInvoke (entry : ℕ) : List EndStatement.Instr :=
  oracleRestoreHeapCells selectorHighOwnerSelectMailboxRegisters ++ samplerEmitAndSelect (entry+40)

@[simp] theorem selectorHighOwnerSelectInvoke_length (entry : ℕ) :
    (selectorHighOwnerSelectInvoke entry).length = 287 := by
  simp [selectorHighOwnerSelectInvoke,selectorHighOwnerSelectMailboxRegisters,oracleRestoreHeapCells,
    samplerEmitAndSelect_length]

set_option maxHeartbeats 1000000 in
/-- Install the raw sampler registers from a small mailbox, then execute
all candidate choices on the cache entries populated by the preceding loop. -/
theorem selectorHighOwnerSelectInvoke_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bound bits t mass : ℕ)
    (m : ℤ → BitVec w) (mailbox source record : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 38 ≤ source)
    (hOutEnd : source+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ)*schedule.length ≤ event.base)
    (hData : ∀ event ∈ events, event.digits.length = layout.width ∧
      (∀ digit ∈ event.digits, digit < 2^layout.depth) ∧
      (∀ c ∈ schedule, event.take c ≤ 2) ∧
      radixDigitsValue (2^layout.depth) event.digits.reverse =
        alignedSamplingIntegerTerm schedule.toFinset denominator rate cap bound event.weight event.take)
    (hReads : ∀ event ∈ events, event.read m event.digits)
    (hInput : ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap bound event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hMailbox : 38 ≤ mailbox) (hMailboxEnd : mailbox+20 < (2 : ℤ)^(w-1))
    (hCursor : m cADDR = BitVec.ofInt w mailbox) (hOne : m cONE = 1)
    (hCacheLow : ∀ event ∈ events, 38 ≤ event.base)
    (hWords : ∀ i : Fin 20, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt))) :
    let P := before ++ selectorHighOwnerSelectInvoke before.length ++ after
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap bound schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+287) result = some output →
        EndStatement.exec P (t+prep+select+40) before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z : ℤ, z ≠ cADDR → (z < 0 ∨ 38 ≤ z) → z < layout.left →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  let pre := before ++ oracleRestoreHeapCells selectorHighOwnerSelectMailboxRegisters
  have hPre : pre.length = before.length+40 := by
    simp [pre,selectorHighOwnerSelectMailboxRegisters,oracleRestoreHeapCells]
  let ready := oracleRestoreHeapState m mailbox selectorHighOwnerSelectMailboxRegisters
  have hRegs (z : ℤ) (hz : z ∈ selectorHighOwnerSelectMailboxRegisters) : 0 ≤ z ∧ z < mailbox := by
    simp only [selectorHighOwnerSelectMailboxRegisters,List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  have hWord (i : Fin 20) : ready (selectorHighOwnerSelectMailboxRegisters.get ⟨i.val,i.isLt⟩) =
      BitVec.ofInt w ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt)) :=
    (oracleRestoreHeapState_data m mailbox selectorHighOwnerSelectMailboxRegisters ⟨i.val,i.isLt⟩
      (by omega) (by decide) hRegs).trans (hWords i)
  have hKeep (z : ℤ) (hz : 38 ≤ z) : ready z = m z := by
    apply oracleRestoreHeapState_frame
    · unfold cADDR
      omega
    · intro h
      simp only [selectorHighOwnerSelectMailboxRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
  have hR4 : ready 4 = BitVec.ofInt w (1) :=
    hWord ⟨0,by decide⟩
  have hR5 : ready 5 = BitVec.ofInt w (0) :=
    hWord ⟨1,by decide⟩
  have hR7 : ready 7 = BitVec.ofInt w (1) :=
    hWord ⟨2,by decide⟩
  have hR8 : ready 8 = BitVec.ofInt w (-1) :=
    hWord ⟨3,by decide⟩
  have hR14 : ready 14 = BitVec.ofInt w (-(layout.depth : ℤ)) :=
    hWord ⟨4,by decide⟩
  have hR15 : ready 15 = BitVec.ofInt w (layout.table+layout.depth-1) :=
    hWord ⟨5,by decide⟩
  have hR21 : ready 21 = BitVec.ofInt w (layout.left) :=
    hWord ⟨6,by decide⟩
  have hR23 : ready 23 = BitVec.ofInt w (-(layout.width : ℤ)) :=
    hWord ⟨7,by decide⟩
  have hR24 : ready 24 = BitVec.ofInt w (((2 : ℕ)^layout.depth : ℕ)) :=
    hWord ⟨8,by decide⟩
  have hR25 : ready 25 = BitVec.ofInt w (layout.right) :=
    hWord ⟨9,by decide⟩
  have hR27 : ready 27 = BitVec.ofInt w (record) :=
    hWord ⟨10,by decide⟩
  have hR28 : ready 28 = BitVec.ofInt w (-(events.length : ℤ)) :=
    hWord ⟨11,by decide⟩
  have hR29 : ready 29 = BitVec.ofInt w (record) :=
    hWord ⟨12,by decide⟩
  have hR30 : ready 30 = BitVec.ofInt w (-(events.length : ℤ)) :=
    hWord ⟨13,by decide⟩
  have hR31 : ready 31 = BitVec.ofInt w (-(schedule.length : ℤ)) :=
    hWord ⟨14,by decide⟩
  have hR32 : ready 32 = BitVec.ofInt w (source) :=
    hWord ⟨15,by decide⟩
  have hR33 : ready 33 = BitVec.ofInt w (-(events.length : ℤ)*schedule.length) :=
    hWord ⟨16,by decide⟩
  have hR34 : ready 34 = BitVec.ofInt w (record) :=
    hWord ⟨17,by decide⟩
  have hR35 : ready 35 = BitVec.ofInt w (denominator) :=
    hWord ⟨18,by decide⟩
  have hR36 : ready 36 = BitVec.ofInt w (rate) :=
    hWord ⟨19,by decide⟩
  have hW : 0 < w := by omega
  have hPow : 0 < (2 : ℤ)^(w-1) := by positivity
  have hJump : (ready 8).toInt < 0 := by
    rw [hR8,BitVec.toInt_ofInt_eq_self hW (by omega) (by omega)]
    decide
  have hReads' (e : SamplerCacheEvent C) (he : e ∈ events) : e.read ready e.digits := by
    intro j hj
    have hb := hCacheLow e he
    exact (hKeep _ (by omega)).trans (hReads e he j hj)
  have hInput' (i : ℕ) (hi : i < (samplerScheduleInputRows events schedule).length) :
      ready (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      ready (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2 := by
    rw [hKeep _ (by omega),hKeep _ (by omega)]
    exact hInput i hi
  obtain ⟨result,hRun,hBits,hSelected⟩ :=
    samplerEmitAndSelect_continue pre after layout denominator rate cap bound bits t mass ready source record
      events schedule hRate hDen hw hWidth hDepth hNum hCandCount hSource hOutEnd hRecord hRecordEnd
      hGeom hCacheAfter hData hReads' hInput' hNodup hTotal hCap
      (by simpa using hR5) hR7 hJump hR14 hR15 hR24 hR21 hR25 hR23 hR27 hR28 hR29 hR30 hR32
      hR34 hR33 hR35 hR36 hR4 hR31
  let prep := 15*(events.length*schedule.length)+3
  let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
  let P := before ++ selectorHighOwnerSelectInvoke before.length ++ after
  have hProg : pre ++ samplerEmitAndSelect pre.length ++ after = P := by
    simp [P,pre,hPre,selectorHighOwnerSelectInvoke,List.append_assoc]
  have hLoad := oracleRestoreHeapCells_continue before (samplerEmitAndSelect pre.length ++ after)
    m selectorHighOwnerSelectMailboxRegisters mailbox (t+prep+select)
    hW (by omega) (by simpa [selectorHighOwnerSelectMailboxRegisters] using hMailboxEnd)
    hCursor hOne (fun z hz => (hRegs z hz).1)
  refine ⟨result,?_,hBits,?_⟩
  swap
  · intro z hAddr hz hLeft hOut
    apply (hSelected z hz hLeft hOut).trans
    apply oracleRestoreHeapState_frame m mailbox z selectorHighOwnerSelectMailboxRegisters hAddr
    intro hm
    simp only [selectorHighOwnerSelectMailboxRegisters,List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  intro out hOut
  rw [hProg,hPre] at hRun
  have hTail := hRun out (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hOut)
  have hLoad' : EndStatement.exec P (t+prep+select+40) before.length m =
      EndStatement.exec P (t+prep+select) pre.length ready := by
    simpa [P,ready,selectorHighOwnerSelectInvoke,hPre,List.append_assoc,
      selectorHighOwnerSelectMailboxRegisters,oracleRestoreHeapCells,pre] using hLoad
  rw [hLoad']
  simpa [hProg,hPre,prep,select] using hTail

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCacheGeometry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Equality of the immutable event fields across cache materialization. -/
def selectorHighOwnerSameEvent {C : Type*} (a b : SamplerCacheEvent C) : Prop :=
  a.base = b.base ∧ a.weight = b.weight ∧ a.take = b.take

theorem selectorHighOwnerSameEvent_mem {C : Type*} {as bs : List (SamplerCacheEvent C)}
    (h : List.Forall₂ selectorHighOwnerSameEvent as bs) {a} (ha : a ∈ as) :
    ∃ b ∈ bs, selectorHighOwnerSameEvent a b := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨hLen,hGet⟩ := List.forall₂_iff_get.mp h
  have hj : i < bs.length := by omega
  refine ⟨bs[i],List.getElem_mem hj,?_⟩
  rw [← he]
  exact hGet i hi hj

theorem selectorHighOwnerSameEvent_map {C X : Type*} {as bs : List (SamplerCacheEvent C)}
    (h : List.Forall₂ selectorHighOwnerSameEvent as bs) (f : SamplerCacheEvent C → X)
    (hf : ∀ a b, selectorHighOwnerSameEvent a b → f a = f b) :
    as.map f = bs.map f := by
  induction h with
  | nil => rfl
  | cons h₁ _ ih => simp [hf _ _ h₁,ih]

theorem selectorHighOwnerCacheGeometry_congr {C : Type*} (layout : SamplerTraversalLayout) (limit : ℤ)
    {as bs : List (SamplerCacheEvent C)} (h : List.Forall₂ selectorHighOwnerSameEvent as bs)
    (hGeom : samplerCacheGeometry layout limit bs) : samplerCacheGeometry layout limit as := by
  induction h with
  | nil => trivial
  | @cons a b as bs hAB hRest ih =>
    obtain ⟨hStart,hEnd,hAbove,hTail⟩ := hGeom
    rcases hAB with ⟨hBase,_,_⟩
    refine ⟨hBase.symm ▸ hStart,hBase.symm ▸ hEnd,?_,ih hTail⟩
    intro c hc
    obtain ⟨e,he,hEq⟩ := selectorHighOwnerSameEvent_mem hRest hc
    simpa [hBase,hEq.1] using hAbove e he

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectFromCaches` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler

set_option maxHeartbeats 650000 in
/-- Run the raw selector directly on the actual little-endian cache terms
established by the repeated initializer. -/
theorem selectorHighOwnerSelectFromCaches_continue {w : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (layout : SamplerTraversalLayout)
    (denominator rate cap bits t mass : ℕ)
    (m : ℤ → BitVec w) (mailbox source record : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 38 ≤ source)
    (hOutEnd : source+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ)*schedule.length ≤ event.base)
    (hTake : ∀ event ∈ events, ∀ c ∈ schedule, event.take c ≤ 2)
    (hCache : ∀ i : Fin events.length, ∃ digits : List ℕ,
      digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        denominator rate cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read m digits.reverse)
    (hInput : ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap cap event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hMailbox : 38 ≤ mailbox) (hMailboxEnd : mailbox+20 < (2 : ℤ)^(w-1))
    (hCursor : m cADDR = BitVec.ofInt w mailbox) (hOne : m cONE = 1)
    (hCacheLow : ∀ event ∈ events, 38 ≤ event.base)
    (hWords : ∀ i : Fin 20, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt))) :
    let P := before ++ selectorHighOwnerSelectInvoke before.length ++ after
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap cap schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+287) result = some output →
        EndStatement.exec P (t+prep+select+40) before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z : ℤ, z ≠ cADDR → (z < 0 ∨ 38 ≤ z) → z < layout.left →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  obtain ⟨packed,hLen,hFields,hData,hRead,hRows⟩ :=
    selectorHighOwnerCacheRepeat_pack events schedule m denominator rate cap layout.depth layout.width hTake hCache
  have hRelation : List.Forall₂ selectorHighOwnerSameEvent packed events := by
    rw [List.forall₂_iff_get]
    exact ⟨hLen,fun i hp he => hFields ⟨i,he⟩ hp⟩
  have hGeom' := selectorHighOwnerCacheGeometry_congr layout _ hRelation hGeom
  have hAfter' (e : SamplerCacheEvent C) (he : e ∈ packed) :
      record+3*(packed.length : ℤ)*schedule.length ≤ e.base := by
    obtain ⟨a,ha,hA⟩ := selectorHighOwnerSameEvent_mem hRelation he
    simpa [hLen,hA.1] using hCacheAfter a ha
  have hLow' (e : SamplerCacheEvent C) (he : e ∈ packed) : 38 ≤ e.base := by
    obtain ⟨a,ha,hA⟩ := selectorHighOwnerSameEvent_mem hRelation he
    simpa [hA.1] using hCacheLow a ha
  have hMap := selectorHighOwnerSameEvent_map hRelation
    (fun event => alignedSamplingIntegerTerm schedule.toFinset denominator rate cap cap event.weight event.take)
    (fun _ _ h => by rw [h.2.1,h.2.2])
  have hWeights := selectorHighOwnerSameEvent_map hRelation SamplerCacheEvent.scheduleWeight
    (fun a b h => by
      unfold SamplerCacheEvent.scheduleWeight
      rw [h.2.1,h.2.2])
  have hTotal' : (packed.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap cap event.weight event.take).sum ≤ mass := hMap ▸ hTotal
  have hWords' (i : Fin 20) : m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        packed.length schedule.length)[i.val]'(by exact i.isLt)) := by
    generalize packed.length = n at hLen ⊢
    subst n
    exact hWords i
  have hInput' (i : ℕ) (hi : i < (samplerScheduleInputRows packed schedule).length) :
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows packed schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows packed schedule)[i].2 := by
    revert hi
    rw [hRows]
    exact hInput i
  have hSel := selectorHighOwnerSelectInvoke_continue before after layout denominator rate cap cap bits t mass
    m mailbox source record packed schedule hRate hDen hw hWidth hDepth
    (by simpa [hLen] using hNum) hCandCount hSource (by simpa [hLen] using hOutEnd)
    hRecord (by simpa [hLen] using hRecordEnd) hGeom' hAfter' hData hRead hInput' hNodup
    hTotal' hCap hMailbox hMailboxEnd hCursor hOne hLow' hWords'
  simpa only [hLen,hWeights] using hSel

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectCursorInvoke` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

def selectorHighOwnerSelectCursorInvoke (localIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheCursor localIdx ++ selectorHighOwnerSelectInvoke (entry+2)

set_option maxHeartbeats 950000 in
/-- The selector reads its mailbox address from the live, updated compiler
frame left by the cache initializer. -/
theorem selectorHighOwnerSelectCursorInvoke_continue {w : ℕ} {Z : Sizes w} {state : State} {q : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (localIdx : ℕ) (layout : SamplerTraversalLayout)
    (denominator rate cap bits t mass : ℕ)
    (m : ℤ → BitVec w) (mailbox source record : ℤ) (events : List (SamplerCacheEvent C))
    (schedule : List C)
    (hRate : rate < denominator) (hDen : denominator ≤ 2^bits)
    (hw : bits+layout.depth+3 ≤ w)
    (hWidth : (2 : ℤ) * (((2 : ℕ)^layout.depth : ℕ) : ℤ) ≤ (2 : ℤ)^(w-1))
    (hDepth : (layout.depth : ℤ) ≤ (2 : ℤ)^(w-1))
    (hNum : (events.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hCandCount : (schedule.length : ℤ) ≤ (2 : ℤ)^(w-1))
    (hSource : 38 ≤ source)
    (hOutEnd : source+2*(events.length : ℤ)*schedule.length+schedule.length ≤ layout.left)
    (hRecord : layout.cacheStart ≤ record)
    (hRecordEnd : record+3*(events.length : ℤ)*schedule.length < (2 : ℤ)^(w-1))
    (hGeom : samplerCacheGeometry layout ((2 : ℤ)^(w-1)) events)
    (hCacheAfter : ∀ event ∈ events, record+3*(events.length : ℤ)*schedule.length ≤ event.base)
    (hTake : ∀ event ∈ events, ∀ c ∈ schedule, event.take c ≤ 2)
    (hCache : ∀ i : Fin events.length, ∃ digits : List ℕ,
      digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        denominator rate cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read m digits.reverse)
    (hInput : ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap cap event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hMailbox : 38 ≤ mailbox) (hMailboxEnd : mailbox+20 < (2 : ℤ)^(w-1))
    (hFrame : Framed Z state q m) (hLocal : localIdx < Z.F)
    (hLocation : state.loc localIdx = mailbox)
    (hCacheLow : ∀ event ∈ events, 38 ≤ event.base)
    (hWords : ∀ i : Fin 20, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt))) :
    let P := before ++ selectorHighOwnerSelectCursorInvoke localIdx before.length ++ after
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap cap schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+289) result = some output →
        EndStatement.exec P (t+prep+select+42) before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z : ℤ, z ≠ cADDR → (z < 0 ∨ 38 ≤ z) → z < layout.left →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  let pre := before ++ selectorHighOwnerCacheCursor localIdx
  have hPre : pre.length = before.length+2 := by simp [pre,selectorHighOwnerCacheCursor]
  let ready := Function.update m cADDR (BitVec.ofInt w mailbox)
  have hKeep (z : ℤ) (hz : 0 ≤ z) : ready z = m z := Function.update_of_ne (by unfold cADDR; omega) ..
  have hCache' (i : Fin events.length) : ∃ digits : List ℕ,
      digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        denominator rate cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read ready digits.reverse := by
    obtain ⟨digits,hLen,hValid,hVal,hRead⟩ := hCache i
    refine ⟨digits,hLen,hValid,hVal,?_⟩
    intro j hj
    have hB := hCacheLow events[i.val] (List.getElem_mem i.isLt)
    have hj' : (j : ℤ) < digits.reverse.length := by exact_mod_cast hj
    exact (hKeep _ (by omega)).trans (hRead j hj)
  have hInput' (i : ℕ) (hi : i < (samplerScheduleInputRows events schedule).length) :
      ready (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      ready (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2 := by
    rw [hKeep _ (by omega),hKeep _ (by omega)]
    exact hInput i hi
  have hWords' (i : Fin 20) : ready (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt)) :=
    (hKeep _ (by omega)).trans (hWords i)
  have hC : ready cADDR = BitVec.ofInt w mailbox := Function.update_self ..
  have hOne : ready cONE = 1 :=
    (Function.update_of_ne (show cONE ≠ cADDR by decide) ..).trans hFrame.rel.one
  obtain ⟨result,hRun,hBits,hSelected⟩ :=
    selectorHighOwnerSelectFromCaches_continue pre after layout denominator rate cap bits t mass
      ready mailbox source record events schedule hRate hDen hw hWidth hDepth hNum hCandCount
      hSource hOutEnd hRecord hRecordEnd hGeom hCacheAfter hTake hCache' hInput' hNodup
      hTotal hCap hMailbox hMailboxEnd hC hOne hCacheLow hWords'
  let prep := 15*(events.length*schedule.length)+3
  let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
  let P := before ++ selectorHighOwnerSelectCursorInvoke localIdx before.length ++ after
  have hProg : pre ++ selectorHighOwnerSelectInvoke pre.length ++ after = P := by
    simp [pre,hPre,P,selectorHighOwnerSelectCursorInvoke,List.append_assoc]
  have hCursor := selectorHighOwnerCacheCursor_continue before
    (selectorHighOwnerSelectInvoke pre.length ++ after) localIdx (t+prep+select+40) hFrame hLocal
  dsimp only at hCursor
  rw [hLocation] at hCursor
  rw [hProg,hPre] at hRun
  refine ⟨result,?_,hBits,?_⟩
  swap
  · intro z hAddr hz hLeft hOut
    exact (hSelected z hAddr hz hLeft hOut).trans (Function.update_of_ne hAddr ..)
  intro out hOut
  have hLast := hRun out (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hOut)
  have hC' : EndStatement.exec P (t+prep+select+42) before.length m =
      EndStatement.exec P (t+prep+select+40) (before.length+2) ready := by
    simpa [P,selectorHighOwnerSelectCursorInvoke,hPre,ready,Nat.add_assoc,List.append_assoc] using hCursor
  rw [hC']
  exact hLast

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectCompactFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def selectorHighOwnerSelectBorrowed : List ℤ :=
  (List.range 38).map (fun i : ℕ => (i : ℤ))

@[simp] theorem selectorHighOwnerSelectBorrowed_length :
    selectorHighOwnerSelectBorrowed.length = 38 := by simp [selectorHighOwnerSelectBorrowed]

theorem selectorHighOwnerSelectBorrowed_mem (z : ℤ) :
    z ∈ selectorHighOwnerSelectBorrowed ↔ 0 ≤ z ∧ z < 38 := by
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    omega
  · intro hz
    exact List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg hz.1⟩

/-- The 38 hardware words are saved into the caller-reserved prefix
38..75. The decision array begins at or after address 76. -/
def selectorHighOwnerSelectProtected (mailbox entry : ℕ) : List EndStatement.Instr :=
  [.add (cT 0) (cPool 38) cZERO] ++
    oracleProtectHeap selectorHighOwnerSelectBorrowed
      (selectorHighOwnerSelectCursorInvoke mailbox) (entry+1)

@[simp] theorem selectorHighOwnerSelectCursorInvoke_length (mailbox entry : ℕ) :
    (selectorHighOwnerSelectCursorInvoke mailbox entry).length = 289 := by
  simp [selectorHighOwnerSelectCursorInvoke,selectorHighOwnerCacheCursor]

theorem selectorHighOwnerSelectProtected_length (mailbox entry : ℕ) :
    (selectorHighOwnerSelectProtected mailbox entry).length = 444 := by
  simp [selectorHighOwnerSelectProtected,oracleProtectHeap,selectorHighOwnerSelectBorrowed,
    ]
  decide

/-- The post-selector compacting phase uses only the bounded heap below
the raw accumulators. The saved low words and the returned decision
words are bounded without interpreting any discarded selector scratch. -/
theorem selectorHighOwnerSelectCompactHeap_bounded {w : ℕ} {Z : Sizes w}
    {lim' : Limits} {st : State} {q source count : ℕ} {left : ℤ}
    {cached result : ℤ → BitVec w} (choice : Fin count → Bool)
    (hCached : Framed Z st q cached) (hBound : st.Bounded Z.lim)
    (hWord : 2 ≤ w) (hLimit : Z.lim.word ≤ lim'.word) (hSpace : lim'.space ≤ Z.lim.space)
    (hBelow : (lim'.space : ℤ) ≤ left) (hOne : 1 ≤ lim'.word)
    (hLo : ∀ z : ℕ, z < 38 → result z = cached z)
    (hSave : ∀ z : ℕ, 38 ≤ z → z < 76 → result z = cached (z-38 : ℕ))
    (hPost : ∀ z : ℕ, 76 ≤ z → (z : ℤ) < left → (z < source ∨ source+count ≤ z) →
      result z = cached z)
    (hChoices : ∀ i : Fin count, result (((source+i.val : ℕ) : ℤ)) = BitVec.ofNat w (choice i).toNat) :
    ∀ z < lim'.space, |(result (z : ℤ)).toInt| ≤ lim'.word := by
  intro z hz
  have hz' : z < Z.lim.space := hz.trans_le hSpace
  have hInitial (k : ℕ) (hk : k < Z.lim.space) : |(cached (k : ℤ)).toInt| ≤ lim'.word := by
    rw [oracleBoundedRawHeap_initial hCached hk (hBound.2 k)]
    exact (hBound.2 k).trans hLimit
  by_cases hChoice : source ≤ z ∧ z < source+count
  · have hi : z-source < count := by omega
    let i : Fin count := ⟨z-source,hi⟩
    have hAddr : source+i.val = z := by dsimp [i]; omega
    have h := hChoices i
    rw [hAddr] at h
    rw [h]
    cases choice i <;> simp [BitVec.toInt_zero,BitVec.toInt_one (by omega : 1 < w),hOne]
    exact le_trans (by decide : (0 : ℤ) ≤ 1) hOne
  by_cases hLow : z < 38
  · rw [hLo z hLow]
    exact hInitial z hz'
  by_cases hBackup : z < 76
  · rw [hSave z (by omega) hBackup]
    exact hInitial (z-38) (by omega)
  · rw [hPost z (by omega) (by omega) (by push Not at hChoice; omega)]
    exact hInitial z hz'

theorem selectorHighOwnerCompactFramed {w : ℕ} {sizes : Sizes w} {state : State} {q : ℕ}
    {before after : ℤ → BitVec w} (h : Framed sizes state q before)
    (heap : ℕ → ℤ)
    (hnegative : ∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → after z = before z)
    (hheap : ∀ i < sizes.lim.space, after (i : ℤ) = BitVec.ofInt w (heap i)) :
    Framed sizes { state with mem := heap } q after := by
  have hstack (x : ℕ) : cStack (q+x) < 0 := by
    have hq := h.low
    simp only [cStack]
    omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,hheap⟩,h.low,h.high⟩
  · exact (hnegative _ (by decide) (by decide) (by decide)).trans h.rel.one
  · exact (hnegative _ (by decide) (by decide) (by decide)).trans h.rel.zero
  · exact (hnegative _ (by decide) (by decide) (by decide)).trans h.rel.neg
  · intro n hn
    have hp : cPool n < 0 := by unfold cPool; omega
    exact (hnegative _ hp (by unfold cPool cADDR; omega) (by unfold cPool cT; omega)).trans (h.rel.pool n hn)
  · exact (hnegative _ (by decide) (by decide) (by decide)).trans h.rel.fp
  · intro x hx
    exact (hnegative _ (hstack x) (by unfold cStack cADDR; omega) (by unfold cStack cT; omega)).trans (h.rel.loc x hx)

/-- Read a bounded signed compiler frame after a protected raw selector. -/
theorem selectorHighOwnerSelectCompactStart {w : ℕ} (new : Setting w)
    {old : Sizes w} {st : State} {q d pos : ℕ} {s : Stmt} {cached result : ℤ → BitVec w}
    (hCached : Framed old st q cached) (hBound : st.Bounded old.lim)
    (hSpace : new.lim.space ≤ old.lim.space)
    (hWidth : new.F = old.F) (hPool : new.disp ≤ old.disp) (hStack : old.Q ≤ new.Q)
    (hLimit : old.lim.word ≤ new.lim.word)
    (hNeg : ∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = cached z)
    (hMem : ∀ z < new.lim.space, |(result (z : ℤ)).toInt| ≤ new.lim.word)
    (hCode : CodeAt new.code pos (compileStmt new.toCodeLayout s pos))
    (hBelow : pos+s.size new.F ≤ new.disp) (hStmtWidth : s.width ≤ new.F)
    (hRoom : q+new.F+(new.F+1)*(new.lim.depth-d) ≤ new.Q) :
    Start new d s {st with mem := oracleBoundedRawHeap new.lim result} pos q result := by
  have hOld := selectorHighOwnerCompactFramed hCached (fun i => (result i).toInt) hNeg
    (fun _ _ => BitVec.ofInt_toInt.symm)
  exact ⟨oracleBoundedRawHeap_restrict hOld hSpace hWidth hPool hStack,hCode,hBelow,hStmtWidth,
    oracleBoundedRawHeap_bounded (fun i => (hBound.1 i).trans hLimit) hMem,hRoom⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerSelectProtected` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
/-- Run conditioned selection and restore its borrowed machine words. -/
theorem selectorHighOwnerSelectProtected_continue {w : ℕ} {Z : Sizes w} {state : State} {q : ℕ} {C : Type*} [DecidableEq C]
    (before after : List EndStatement.Instr) (localIdx : ℕ) (layout : SamplerTraversalLayout)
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
    (hCache : ∀ i : Fin events.length, ∃ digits : List ℕ,
      digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        denominator rate cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read m digits.reverse)
    (hInput : ∀ i (hi : i < (samplerScheduleInputRows events schedule).length),
      m (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      m (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2)
    (hNodup : schedule.Nodup)
    (hTotal : (events.map fun event => alignedSamplingIntegerTerm schedule.toFinset
      denominator rate cap cap event.weight event.take).sum ≤ mass)
    (hCap : 2*mass < (2^layout.depth)^layout.width)
    (hMailbox : 76 ≤ mailbox) (hMailboxEnd : mailbox+20 < (2 : ℤ)^(w-1))
    (hFrame : Framed Z state q m) (hLocal : localIdx < Z.F)
    (hLocation : state.loc localIdx = mailbox)
    (hPool : 38 ≤ Z.disp)
    (hWords : ∀ i : Fin 20, m (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt))) :
    let P := before ++ selectorHighOwnerSelectProtected localIdx before.length ++ after
    let out := source+2*(events.length : ℤ)*schedule.length
    let choices := samplerScheduleChoices denominator rate cap cap schedule
      (events.map SamplerCacheEvent.scheduleWeight)
    let prep := 15*(events.length*schedule.length)+3
    let select := 2+(samplerScheduleRoundFuel layout events.length+4)*schedule.length
    ∃ result : ℤ → BitVec w,
      (∀ output, EndStatement.exec P t (before.length+444) result = some output →
        EndStatement.exec P (t+prep+select+197) before.length m = some output) ∧
      (∀ j (hj : j < choices.length), result (out+j) = BitVec.ofNat w choices[j].toNat) ∧
      (∀ z : ℕ, z < 38 → result z = m z) ∧
      (∀ z : ℕ, 38 ≤ z → z < 76 → result z = m (z-38 : ℕ)) ∧
      (∀ z : ℤ, z < 0 → z ≠ cADDR → z ≠ cT 0 → result z = m z) ∧
      (∀ z : ℤ, 76 ≤ z → z < layout.left →
        (z < out ∨ out+schedule.length ≤ z) → result z = m z) := by
  intro P out choices prep select
  let pre := before ++ [.add (cT 0) (cPool 38) cZERO]
  let copy := [oracleBackupCursor] ++ oracleSaveHeapCells selectorHighOwnerSelectBorrowed
  let restore := [oracleBackupCursor] ++ oracleRestoreHeapCells selectorHighOwnerSelectBorrowed
  let body := selectorHighOwnerSelectCursorInvoke localIdx
  let scope := pre ++ oracleProtectHeap selectorHighOwnerSelectBorrowed body pre.length ++ after
  let innerPre := pre ++ copy
  let innerAfter := restore ++ after
  let ready := Function.update m (cT 0) (wd w 38)
  let start := Function.update ready cADDR (wd w 38)
  let saved := oracleSaveHeapState start 38 selectorHighOwnerSelectBorrowed
  have hPre : pre.length = before.length+1 := by simp [pre]
  have hPos : innerPre.length = pre.length+77 := by
    have hSaveLen : (oracleSaveHeapCells selectorHighOwnerSelectBorrowed).length = 76 := by decide
    simp [innerPre,copy,hSaveLen]
  have hScope : innerPre ++ body innerPre.length ++ innerAfter = scope := by
    have hSaveLen : (oracleSaveHeapCells selectorHighOwnerSelectBorrowed).length = 76 := by decide
    simp [scope,innerPre,innerAfter,copy,restore,oracleProtectHeap,hSaveLen,List.append_assoc,Nat.add_assoc]
  have hP : scope = P := by
    simp [scope,P,pre,hPre,body,selectorHighOwnerSelectProtected,List.append_assoc]
  have hBorrow (r : ℤ) (hr : r ∈ selectorHighOwnerSelectBorrowed) : 0 ≤ r ∧ r < 38 :=
    (selectorHighOwnerSelectBorrowed_mem r).mp hr
  have hStable (z : ℤ) (hA : z ≠ cADDR) (hT : z ≠ cT 0) (hz : z < 38 ∨ 76 ≤ z) : saved z = m z :=
    (oracleSaveHeapState_frame start 38 z selectorHighOwnerSelectBorrowed hA
      (by simpa using hz)).trans
      ((Function.update_of_ne hA ..).trans (Function.update_of_ne hT ..))
  have hStableHi (z : ℤ) (hz : 76 ≤ z) : saved z = m z :=
    hStable z (by unfold cADDR; omega) (by unfold cT; omega) (Or.inr hz)
  have hStableNeg (z : ℤ) (hz : z < 0) (hA : z ≠ cADDR) : saved z = ready z :=
    (oracleSaveHeapState_frame start 38 z selectorHighOwnerSelectBorrowed hA (Or.inl (by omega))).trans
      (Function.update_of_ne hA ..)
  have hMinus (z : ℤ) (hz : z < 0) (hA : z ≠ cADDR) (hT : z ≠ cT 0) : saved z = m z :=
    hStable z hA hT (Or.inl (by omega))
  have hSaved : Framed Z {state with mem := fun i => (saved i).toInt} q saved :=
    selectorHighOwnerCompactFramed hFrame (fun i => (saved i).toInt) hMinus (fun _ _ => BitVec.ofInt_toInt.symm)
  have hOO : 76 ≤ out := by
    have hNonneg : 0 ≤ 2*(events.length : ℤ)*schedule.length := by positivity
    dsimp [out]
    omega
  have hOL : out ≤ layout.left := by
    have hCountPos : 0 ≤ (schedule.length : ℤ) := by positivity
    dsimp [out]
    omega
  have hLarge (event : SamplerCacheEvent C) (he : event ∈ events) : 76 ≤ event.base := by
    have := layout.leftEnd
    have := layout.rightEnd
    have := layout.tableEnd
    have := hCacheAfter event he
    have hPosRec : 0 ≤ 3*(events.length : ℤ)*schedule.length := by positivity
    omega
  have hDigits (i : Fin events.length) : ∃ digits : List ℕ,
      digits.length = layout.width ∧ (∀ digit ∈ digits, digit < 2^layout.depth) ∧
      radixDigitsValue (2^layout.depth) digits = alignedSamplingIntegerTerm schedule.toFinset
        denominator rate cap cap events[i.val].weight events[i.val].take ∧
      events[i.val].read saved digits.reverse := by
    obtain ⟨digits,hLen,hD,hValue,hRead⟩ := hCache i
    refine ⟨digits,hLen,hD,hValue,?_⟩
    intro j hj
    have h := hLarge _ (List.getElem_mem i.isLt)
    have hj' : (j : ℤ) < digits.reverse.length := by exact_mod_cast hj
    exact (hStableHi _ (by omega)).trans (hRead j hj)
  have hRows (i : ℕ) (hi : i < (samplerScheduleInputRows events schedule).length) :
      saved (source+2*(i : ℤ)) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].1 ∧
      saved (source+2*(i : ℤ)+1) = BitVec.ofInt w (samplerScheduleInputRows events schedule)[i].2 := by
    rw [hStableHi _ (by omega),hStableHi _ (by omega)]
    exact hInput i hi
  have hMail (i : Fin 20) : saved (mailbox+i.val) = BitVec.ofInt w
      ((selectorHighOwnerSelectMailboxWords layout denominator rate source record
        events.length schedule.length)[i.val]'(by exact i.isLt)) :=
    (hStableHi _ (by omega)).trans (hWords i)
  have hReadyOne : ready cONE = 1 :=
    (Function.update_of_ne (show cONE ≠ cT 0 by decide) ..).trans hFrame.rel.one
  have hReadyZero : ready cZERO = 0 :=
    (Function.update_of_ne (show cZERO ≠ cT 0 by decide) ..).trans hFrame.rel.zero
  have hReadyPtr : ready (cT 0) = wd w 38 := Function.update_self ..
  have hSign : (76 : ℤ) < (2 : ℤ)^(w-1) := by omega
  obtain ⟨mid,hSelect,hBits,hFrameRaw⟩ :=
    selectorHighOwnerSelectCursorInvoke_continue innerPre innerAfter localIdx layout denominator rate cap
      bits (t+77) mass saved mailbox source record events schedule hRate hDen hw hWidth hDepth hNum
      hCandCount (by omega) hOutEnd hRecord hRecordEnd hGeom hCacheAfter hTake hDigits hRows hNodup
      hTotal hCap (by omega) hMailboxEnd hSaved hLocal hLocation
      (fun event he => by have := hLarge event he; omega) hMail
  have hBackup (z : ℤ) (hz₀ : 38 ≤ z) (hz₁ : z < 76) : mid z = saved z :=
    hFrameRaw z (by unfold cADDR; omega) (Or.inr hz₀) (by omega) (Or.inl (by omega))
  have hRawNeg (z : ℤ) (hz : z < 0) (ha : z ≠ cADDR) : mid z = ready z :=
    (hFrameRaw z ha (Or.inl hz) (by omega) (Or.inl (by omega))).trans (hStableNeg z hz ha)
  have hW : 0 < w := by omega
  obtain ⟨result,atRestore,hRun,hQ,hLow,hNeg,hRemain⟩ :=
    oracleProtectHeap_continue_some selectorHighOwnerSelectBorrowed body pre after ready 38
      (prep+select+42) t hW (by omega) (by simpa using hSign) hBorrow
      (by decide) hReadyPtr hReadyZero hReadyOne
      (fun last => (∀ j (hj : j < choices.length), last (out+j) = BitVec.ofNat w choices[j].toNat) ∧
        (∀ z : ℤ, 76 ≤ z → z < layout.left → (z < out ∨ out+schedule.length ≤ z) → last z = m z) ∧
        (∀ z : ℤ, 38 ≤ z → z < 76 → last z = saved z))
      (by
        refine ⟨mid,?_,⟨hBits,?_,hBackup⟩,?_,hRawNeg⟩
        · simp only [selectorHighOwnerSelectBorrowed_length,Nat.reduceMul]
          rw [← hPos]
          change ∀ verdict, EndStatement.exec scope _ _ mid = some verdict →
            EndStatement.exec scope _ _ saved = some verdict
          rw [← hScope]
          simp only [body,selectorHighOwnerSelectCursorInvoke_length]
          intro verdict hv
          have hf : t+76+1+(prep+select+42) = t+77+prep+select+42 := by omega
          rw [hf]
          exact hSelect verdict hv
        · intro z hz hL ho
          exact (hFrameRaw z (by unfold cADDR; omega) (Or.inr (by omega)) hL ho).trans (hStableHi z hz)
        · intro z lo hi
          exact hBackup z lo (by simpa using hi))
  have hInit : P.getD before.length .reject = .add (cT 0) (cPool 38) cZERO := by
    simp [P,selectorHighOwnerSelectProtected]
  have hStep (fuel : ℕ) : EndStatement.exec P (fuel+1) before.length m =
      EndStatement.exec P fuel pre.length ready := by
    rw [EndStatement.exec,hInit]
    simp [hPre,ready,wd,hFrame.rel.pool 38 hPool,hFrame.rel.zero]
    congr 1
    funext x
    rw [Function.update_apply]
  have hEnd : pre.length+1+2*selectorHighOwnerSelectBorrowed.length+
      (body (pre.length+1+2*selectorHighOwnerSelectBorrowed.length)).length+1+
      2*selectorHighOwnerSelectBorrowed.length = before.length+444 := by
    simp [hPre,body]
  have hLowSaved (z : ℕ) (hz : z < 38) : result (z : ℤ) = m z := by
    have hr := (selectorHighOwnerSelectBorrowed_mem z).mpr (by omega)
    exact (hLow _ hr).trans (Function.update_of_ne (by unfold cT; omega) ..)
  refine ⟨result,?_,?_,hLowSaved,?_,?_,?_⟩
  · intro verdict hv
    have h : EndStatement.exec scope _ pre.length ready = some verdict :=
      hRun verdict (by
        change EndStatement.exec scope _ _ result = some verdict
        rwa [hP,hEnd])
    rw [hP] at h
    let budget := t+2*selectorHighOwnerSelectBorrowed.length+1+(prep+select+42)+
      2*selectorHighOwnerSelectBorrowed.length+1
    change EndStatement.exec P budget pre.length ready = some verdict at h
    have hFuel : t+prep+select+197 = budget+1 := by
      simp only [budget,selectorHighOwnerSelectBorrowed_length]
      omega
    rw [hFuel]
    exact (hStep budget).trans h
  · intro j hj
    have hOutJ : 76 ≤ out+j := by omega
    exact (hRemain _ (by unfold cADDR; omega) (by rw [selectorHighOwnerSelectBorrowed_mem]; omega)).trans
      (hQ.1 j hj)
  · intro z hz hz'
    let j : Fin selectorHighOwnerSelectBorrowed.length := ⟨z-38,by simp; omega⟩
    have hAddr : (38 : ℤ)+j.val = z := by dsimp [j]; omega
    have hGet : (selectorHighOwnerSelectBorrowed.get j : ℤ) = (z-38 : ℕ) := by
      simp [selectorHighOwnerSelectBorrowed,List.get_eq_getElem,j]
    rw [hRemain _ (by unfold cADDR; omega) (by rw [selectorHighOwnerSelectBorrowed_mem]; omega),
      hQ.2.2 _ (by omega) (by omega),← hAddr]
    unfold saved
    rw [oracleSaveHeapState_data start 38 selectorHighOwnerSelectBorrowed j (by omega) hBorrow,hGet]
    simp [start,ready,Function.update_of_ne (show ((z-38 : ℕ) : ℤ) ≠ cADDR by unfold cADDR; omega),
      Function.update_of_ne (show ((z-38 : ℕ) : ℤ) ≠ cT 0 by unfold cT; omega)]
  · intro z hz ha ht
    exact (hNeg z hz ha).trans (Function.update_of_ne ht ..)
  · intro z hz hL ho
    exact (hRemain _ (by unfold cADDR; omega) (by rw [selectorHighOwnerSelectBorrowed_mem]; omega)).trans
      (hQ.2.1 z hz hL ho)

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicWindowCover` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- Read an ordered cyclic window on one ordinary half. -/
def selectorLowCyclicWindowIndex {k width : ℕ} (hWidth : width ≤ k)
    (start : Fin k) (j : Fin width) : Fin k :=
  start+⟨j.val,j.isLt.trans_le hWidth⟩

/-- Counting predicate hits in the actual cyclic address order. -/
def selectorLowCyclicWindowCount {k width : ℕ} (hWidth : width ≤ k)
    (rare : Fin k → Bool) (start : Fin k) : ℕ :=
  ∑ j : Fin width, if rare (selectorLowCyclicWindowIndex hWidth start j) then 1 else 0

/-- Every ordinary coordinate appears in exactly one window start for
each fixed window slot. This is the integer averaging identity. -/
theorem selectorLowCyclicWindowCounts_sum {k width : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool) :
    (∑ start : Fin k, selectorLowCyclicWindowCount hWidth rare start) =
      width*(∑ j : Fin k, if rare j then 1 else 0) := by
  unfold selectorLowCyclicWindowCount
  rw [Finset.sum_comm]
  have hEach (j : Fin width) :
      (∑ i : Fin k, if rare (selectorLowCyclicWindowIndex hWidth i j) then 1 else 0) =
        ∑ i : Fin k, if rare i then 1 else 0 := by
    let offset : Fin k := ⟨j.val,j.isLt.trans_le hWidth⟩
    exact Fintype.sum_equiv (Equiv.addRight offset) _ _ (fun _ => rfl)
  simp_rw [hEach]
  simp

/-- The exact floor of the average is a valid cap for some start.
This holds also at width zero. -/
theorem selectorLowCyclicWindow_exists {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) :
    ∃ start, selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k := by
  by_contra h
  push Not at h
  have hSum : k*(budget*width/k+1) ≤ ∑ start : Fin k, selectorLowCyclicWindowCount hWidth rare start := by
    calc
      _ = ∑ _start : Fin k, (budget*width/k+1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun start _ => Nat.succ_le_of_lt (h start))
  rw [selectorLowCyclicWindowCounts_sum] at hSum
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hn : budget*width < (budget*width/k+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  exact (not_lt_of_ge (hSum.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left width hBudget)))
    (by simpa only [Nat.mul_comm] using hn)

/-- The unique canonical component is the least good start. -/
def selectorLowCyclicWindowOwner {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) : Fin k :=
  ((Finset.univ : Finset (Fin k)).filter fun start =>
    selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k).min'
      (by obtain ⟨start,h⟩ := selectorLowCyclicWindow_exists hWidth rare hBudget
          exact ⟨start,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

theorem selectorLowCyclicWindowOwner_spec {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) :
    let owner := selectorLowCyclicWindowOwner hWidth rare hBudget
    selectorLowCyclicWindowCount hWidth rare owner ≤ budget*width/k ∧
      ∀ start < owner, budget*width/k < selectorLowCyclicWindowCount hWidth rare start := by
  intro owner
  let valid := (Finset.univ : Finset (Fin k)).filter fun start =>
    selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k
  have hNonempty : valid.Nonempty := by
    obtain ⟨start,h⟩ := selectorLowCyclicWindow_exists hWidth rare hBudget
    exact ⟨start,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  change selectorLowCyclicWindowCount hWidth rare (valid.min' hNonempty) ≤ budget*width/k ∧ _
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem valid hNonempty)).2,?_⟩
  intro start hStart
  apply lt_of_not_ge
  intro hCap
  exact (not_le_of_gt hStart) (Finset.min'_le valid start (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCap⟩))

end APSPResearch

end

/-! ### merged from `SelectorLowChannelRemainingCap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Polynomial

open Classical in
private theorem selectorLowRareSum_card {I J : Type*} [Fintype I] [Fintype J]
    (p : I → Prop) (q : J → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (Sum.elim p q)).card =
      (Finset.univ.filter p).card+(Finset.univ.filter q).card := by
  have h : Finset.univ.filter (Sum.elim p q) =
      (Finset.univ.filter p).disjSum (Finset.univ.filter q) := by
    ext i
    cases i <;> simp
  rw [h,Finset.card_disjSum]

open Classical in
/-- The channel consumes one unit of the normal rare budget at every
selected private normal position. The ordinary half therefore carries
at most the global cap minus the corresponding private channel count. -/
theorem selectorLowChannelRoot_normalRemaining {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) (normalCap : ℕ)
    (hNormal : ∀ w, raw w ≠ 0 → (alignedNormalRare w.1).card ≤ normalCap) :
    let used := ((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inr i else Sum.inl i) ∈ channel)).card
    let outerRare := ((Finset.univ : Finset (Fin k)).filter (fun j => outer (.inl j) = (3 : Fin 4))).card
    normalCap-used < outerRare → lowRunChannelRoot right raw channel outer = 0 := by
  intro used outerRare hOuter
  rw [lowRunChannelRoot_privateFactored]
  suffices hZero : (∑ normal : Fin M → Fin 4,
        C (raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer)) *
          ∏ i : Fin M,
            lowRunPrivateNormalWeight (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel))
              (normal i)) = 0 by rw [hZero,mul_zero]
  apply Finset.sum_eq_zero
  intro normal _
  let word := lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer
  by_cases hZero : raw word = 0
  · change C (raw word) * _ = 0
    rw [hZero,map_zero,zero_mul]
  by_cases hRequired : ∀ i : Fin M,
      (if right then Sum.inr i else Sum.inl i) ∈ channel → normal i = 3
  · have hUsed : used ≤ (Finset.univ.filter (fun i => normal i = 3)).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRequired i (Finset.mem_filter.mp hi).2⟩
    have hCap := hNormal word hZero
    have hSplit : alignedNormalRare word.1 = Finset.univ.filter
        (Sum.elim (fun i => normal i = 3) (fun j => outer (.inl j) = (3 : Fin 4))) := by
      ext i
      unfold alignedNormalRare
      rw [Finset.mem_filter,Finset.mem_filter]
      cases i <;> rfl
    rw [hSplit,selectorLowRareSum_card] at hCap
    change normalCap-used < outerRare at hOuter
    dsimp [outerRare] at hOuter
    omega
  · push Not at hRequired
    obtain ⟨i,hUse,hLetter⟩ := hRequired
    have hFactor : lowRunPrivateNormalWeight
        (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)) (normal i) = 0 := by
      simp [lowRunPrivateNormalWeight,alignedChannelNormal,alignedChannelForms,hUse,Ne.symm hLetter]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor,mul_zero]

open Classical in
/-- The opposite private half is fixed by the chosen channel, so its
remaining budget is known without examining any normal summand. -/
theorem selectorLowChannelRoot_oppositeRemaining {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) (oppositeCap : ℕ)
    (hOpposite : ∀ w, raw w ≠ 0 → (alignedOppositeRare w.2).card ≤ oppositeCap) :
    let used := ((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∈ channel)).card
    let outerRare := ((Finset.univ : Finset (Fin k)).filter (fun j => outer (.inr j) = (2 : Fin 3))).card
    oppositeCap-used < outerRare → lowRunChannelRoot right raw channel outer = 0 := by
  intro used outerRare hOuter
  have hRaw (normal : Fin M → Fin 4) :
      raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer) = 0 := by
    by_contra hn
    have hCap := hOpposite _ hn
    have hSplit : alignedOppositeRare (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer).2 =
        Finset.univ.filter (Sum.elim (fun i => lowRunPrivateOpposite right channel i = 2)
          (fun j => outer (.inr j) = (2 : Fin 3))) := by
      ext i
      unfold alignedOppositeRare
      rw [Finset.mem_filter,Finset.mem_filter]
      cases i <;> rfl
    rw [hSplit,selectorLowRareSum_card] at hCap
    have hUsed : (Finset.univ.filter (fun i => lowRunPrivateOpposite right channel i = 2)).card = used := by
      dsimp [used]
      congr 1
      ext i
      by_cases h : (if right then Sum.inl i else Sum.inr i) ∈ channel <;>
        simp [lowRunPrivateOpposite,h]
    rw [hUsed] at hCap
    dsimp [outerRare] at hOuter
    omega
  rw [lowRunChannelRoot_privateFactored]
  simp [hRaw]

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicWindowRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Select a single ordinary axis of the mixed normal/opposite word. -/
def selectorLowCyclicAxis {k : ℕ} (opposite : Bool) (i : Fin k) : Fin k ⊕ Fin k :=
  if opposite then .inr i else .inl i

theorem selectorLowCyclicAxis_injective {k : ℕ} (opposite : Bool) :
    Function.Injective (selectorLowCyclicAxis (k := k) opposite) := by
  cases opposite
  · exact Sum.inl_injective
  · exact Sum.inr_injective

private def selectorLowMixedCyclicEmbed {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) : Fin width ↪ (Fin k ⊕ Fin k) where
  toFun j := selectorLowCyclicAxis opposite (selectorLowCyclicWindowIndex hWidth start j)
  inj' := by
    intro i j h
    have hidx := selectorLowCyclicAxis_injective opposite h
    change start+(⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
      start+⟨j.val,j.isLt.trans_le hWidth⟩ at hidx
    have hv := congrArg Fin.val ((Equiv.addLeft start).injective
      (show (Equiv.addLeft start) (⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
        (Equiv.addLeft start) ⟨j.val,j.isLt.trans_le hWidth⟩ from hidx))
    exact Fin.ext hv

/-- The concrete mixed-window sites retain the order of the cyclic
start on the selected half. -/
def selectorLowMixedCyclicSites {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) : Finset (Fin k ⊕ Fin k) :=
  Finset.univ.map (selectorLowMixedCyclicEmbed hWidth opposite start)

/-- The finite selector's local rare count equals the cyclic scan's
count in raw address order. -/
theorem selectorLowMixedCyclicSites_count {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) (word : LowRunOuterLetters k)
    (siteFintype : Fintype {i // i ∈ selectorLowMixedCyclicSites hWidth opposite start}) :
    let sites := selectorLowMixedCyclicSites hWidth opposite start
    letI := siteFintype
    let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
      (word (selectorLowCyclicAxis opposite i)))
    ((Finset.univ : Finset {i // i ∈ sites}).filter (fun i => lowWindowMixedRare i.val (word i.val))).card =
      selectorLowCyclicWindowCount hWidth rare start := by
  classical
  intro sites rare
  let e := selectorLowMixedCyclicEmbed hWidth opposite start
  let f : Fin width → ↥sites := fun j => ⟨e j, by
    change e j ∈ Finset.univ.map e
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hBij : Function.Bijective f := by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨j,_,h⟩ := Finset.mem_map.mp hi
      exact ⟨j,Subtype.ext h⟩
  trans ∑ i : {i // i ∈ sites}, if lowWindowMixedRare i.val (word i.val) then 1 else 0
  · exact (Finset.sum_boole (R := ℕ) _ _).symm
  unfold selectorLowCyclicWindowCount
  apply Fintype.sum_equiv (Equiv.ofBijective f hBij).symm
  intro i
  have he : f ((Equiv.ofBijective f hBij).symm i) = i :=
    (Equiv.ofBijective f hBij).apply_symm_apply i
  have hv := congrArg Subtype.val he
  change selectorLowCyclicAxis opposite
    (selectorLowCyclicWindowIndex hWidth start ((Equiv.ofBijective f hBij).symm i)) = i.val at hv
  simpa only [rare,decide_eq_true_eq] using
    (congrArg (fun x => if lowWindowMixedRare x (word x) then 1 else 0) hv).symm

/-- A source word with sufficient global support budget belongs to
the least good cyclic window, and contributes zero to other windows. -/
def selectorLowCyclicComponent {R : Type*} [Zero R] {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (opposite : Bool) (start : Fin k)
    (data : LowRunOuterLetters k → R) (word : LowRunOuterLetters k) : R :=
  let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
    (word (selectorLowCyclicAxis opposite i)))
  if h : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget then
    if selectorLowCyclicWindowOwner hWidth rare h = start then data word else 0
  else 0

/-- Reading each owned component at its actual floor-average radius
and summing the reads recovers the full mixed outer contraction. -/
theorem selectorLowCyclicComponents_read {R : Type*} [CommRing R]
    {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (opposite : Bool) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (data : LowRunOuterLetters k → R)
    (hData : ∀ word : LowRunOuterLetters k, budget <
      (∑ j : Fin k, if lowWindowMixedRare (selectorLowCyclicAxis opposite j)
        (word (selectorLowCyclicAxis opposite j)) then 1 else 0) → data word = 0) :
    (∑ start : Fin k, lowWindowRestrictedMixedRead
      (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (budget*width/k)
      labels (selectorLowCyclicComponent (budget := budget) hWidth opposite start data)) =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*data word := by
  classical
  have hLocal (start : Fin k) :
      lowWindowRestrictedMixedRead
        (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (budget*width/k)
        labels (selectorLowCyclicComponent (budget := budget) hWidth opposite start data) =
      ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*
        selectorLowCyclicComponent (budget := budget) hWidth opposite start data word := by
    apply lowWindowRestrictedMixed_correct
    intro inside hCount outside
    let pred := fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start
    let word : LowRunOuterLetters k := (lowWindowSplit pred).symm (inside,outside)
    let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
      (word (selectorLowCyclicAxis opposite i)))
    have hInside (i : Subtype pred) : word i.val = inside i :=
      congrFun (congrArg Prod.fst ((lowWindowSplit pred).apply_symm_apply (inside,outside))) i
    simp_rw [← hInside] at hCount
    rw [selectorLowMixedCyclicSites_count hWidth opposite start word
      (Subtype.fintype fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start)] at hCount
    change budget*width/k < selectorLowCyclicWindowCount hWidth rare start at hCount
    change selectorLowCyclicComponent (budget := budget) hWidth opposite start data word = 0
    unfold selectorLowCyclicComponent
    dsimp only
    split
    · rename_i hBudget
      split
      · rename_i hOwner
        have hGood := (selectorLowCyclicWindowOwner_spec hWidth rare hBudget).1
        rw [hOwner] at hGood
        exact (not_le_of_gt hCount hGood).elim
      · rfl
    · rfl
  simp_rw [hLocal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro word _
  rw [← Finset.mul_sum]
  congr 1
  let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
    (word (selectorLowCyclicAxis opposite i)))
  by_cases hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget
  · unfold selectorLowCyclicComponent
    dsimp only
    simp only [show (∑ j : Fin k, if decide (lowWindowMixedRare (selectorLowCyclicAxis opposite j)
      (word (selectorLowCyclicAxis opposite j))) then 1 else 0) = (∑ j : Fin k, if rare j then 1 else 0) from rfl,
      dif_pos hBudget]
    change (∑ start : Fin k, if selectorLowCyclicWindowOwner hWidth rare hBudget = start
      then data word else 0) = data word
    rw [Finset.sum_eq_single (selectorLowCyclicWindowOwner hWidth rare hBudget)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · unfold selectorLowCyclicComponent
    dsimp only
    simp only [show (∑ j : Fin k, if decide (lowWindowMixedRare (selectorLowCyclicAxis opposite j)
      (word (selectorLowCyclicAxis opposite j))) then 1 else 0) = (∑ j : Fin k, if rare j then 1 else 0) from rfl,
      dif_neg hBudget,Finset.sum_const_zero]
    symm
    apply hData
    simpa only [rare, decide_eq_true_eq] using lt_of_not_ge hBudget

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicCroppedChannel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Polynomial

/-- Number of private rare channel letters spent on the chosen axis. -/
def selectorLowChannelAxisUsed {M : ℕ} (right opposite : Bool)
    (channel : Finset (LowRunSite M)) : ℕ :=
  ((Finset.univ : Finset (Fin M)).filter (fun i =>
    selectorLowCyclicAxis (right != opposite) i ∈ channel)).card

/-- Select the larger channel count, keeping the normal axis on ties. -/
def selectorLowCyclicChannelAxis {M : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) : Bool :=
  decide (selectorLowChannelAxisUsed right false channel < selectorLowChannelAxisUsed right true channel)

theorem selectorLowCyclicChannelAxis_used {M : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) :
    selectorLowChannelAxisUsed right (selectorLowCyclicChannelAxis right channel) channel =
      max (selectorLowChannelAxisUsed right false channel)
        (selectorLowChannelAxisUsed right true channel) := by
  unfold selectorLowCyclicChannelAxis
  by_cases h : selectorLowChannelAxisUsed right false channel <
    selectorLowChannelAxisUsed right true channel
  · simp [h,max_eq_right h.le]
  · simp [h,max_eq_left (le_of_not_gt h)]

/-- For the actual cropped channel root, subtract the private channel
count and partition the ordinary word by its first valid window. The
sum of the local restricted reads recovers the entire signed channel
contraction. This implements the exact low window decomposition at
the chosen integer width and uniform global rare cap. -/
theorem selectorLowCyclicCroppedChannel_read {M k width : ℕ} [NeZero k]
    (hWidth : width ≤ k) (right : Bool) (cap : ℕ)
    (operand : WalshOperandWords (M+k) → ℤ)
    (normalPosition oppositePosition : Fin M ⊕ Fin k ≃ Fin (M+k))
    (channel : Finset (LowRunSite M)) (labels : Fin k ⊕ Fin k → Bool × Bool) :
    let raw : AlignedRawHalf M k → ℤ := fun w =>
      highWalshCrop cap cap operand (w.1 ∘ normalPosition.symm,w.2 ∘ oppositePosition.symm)
    let data := lowRunChannelRoot right raw channel
    let opposite := selectorLowCyclicChannelAxis right channel
    let remaining := cap-selectorLowChannelAxisUsed right opposite channel
    (∑ start : Fin k, lowWindowRestrictedMixedRead
      (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (remaining*width/k)
      labels (selectorLowCyclicComponent (budget := remaining) hWidth opposite start data)) =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*data word := by
  intro raw data opposite remaining
  apply selectorLowCyclicComponents_read
  intro word hCount
  have hCrop (w : AlignedRawHalf M k) (hw : raw w ≠ 0) :
      (alignedNormalRare w.1).card ≤ cap ∧ (alignedOppositeRare w.2).card ≤ cap := by
    dsimp only [raw,highWalshCrop] at hw
    rw [walshRare_normal_card,walshRare_opposite_card] at hw
    split at hw
    · assumption
    · exact (hw rfl).elim
  change cap-selectorLowChannelAxisUsed right opposite channel < _ at hCount
  by_cases hAxis : opposite = true
  · apply selectorLowChannelRoot_oppositeRemaining right raw channel word cap (fun w hw => (hCrop w hw).2)
    rw [Finset.sum_boole] at hCount
    rw [hAxis] at hCount
    cases right <;> simp [selectorLowChannelAxisUsed,selectorLowCyclicAxis,lowWindowMixedRare] at hCount ⊢ <;>
      convert hCount using 2 <;> congr 1
  · have hFalse : opposite = false := by simpa using hAxis
    apply selectorLowChannelRoot_normalRemaining right raw channel word cap (fun w hw => (hCrop w hw).1)
    rw [Finset.sum_boole] at hCount
    rw [hFalse] at hCount
    cases right <;> simp [selectorLowChannelAxisUsed,selectorLowCyclicAxis,lowWindowMixedRare] at hCount ⊢ <;>
      convert hCount using 2 <;> congr 1

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicOwnerRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Read the starts in increasing order. Once a first good start has
been found, the remaining outer iterations leave the result unchanged. -/
def selectorLowCyclicFirstBody (pCount : ℕ) : Stmt :=
  .set 5 (v 1) ;;
  .for 6 (v 1)
    (.ite (v 5 =' v 1)
      (.call pCount [v 0,v 1,v 2,v 6,v 3] 7 ;;
        .ite (v 4 <' v 7) .skip (.set 5 (v 6)) ;;
        .set 7 (k 0))
      .skip) ;;
  .set 0 (v 5)

def selectorLowCyclicFirstTime (len width : ℕ) : ℕ :=
  len*(selectorLowCyclicCountTime width+110)+50

/-- The prefix scan's sentinel is the physical axis length. -/
def selectorLowFirstWithin (len cap : ℕ) (count : ℕ → ℕ) : ℕ → ℕ
  | 0 => len
  | j+1 => if selectorLowFirstWithin len cap count j = len ∧ count j ≤ cap
      then j else selectorLowFirstWithin len cap count j

theorem selectorLowFirstWithin_spec (len cap : ℕ) (count : ℕ → ℕ) {j : ℕ} (hj : j ≤ len) :
    let out := selectorLowFirstWithin len cap count j
    (out = len ∧ ∀ t < j, cap < count t) ∨
      (out < j ∧ count out ≤ cap ∧ ∀ t < out, cap < count t) := by
  induction j with
  | zero =>
    exact Or.inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    rcases ih (by omega) with ⟨hSent,hEarly⟩ | ⟨hSeen,hCap,hEarly⟩
    · by_cases hGood : count j ≤ cap
      · exact Or.inr (by simpa [selectorLowFirstWithin,hSent,hGood] using
          (show j < j+1 ∧ count j ≤ cap ∧ ∀ t < j, cap < count t from ⟨by omega,hGood,hEarly⟩))
      · left
        rw [selectorLowFirstWithin,if_neg (fun h => hGood h.2),hSent]
        exact ⟨rfl,fun t ht => (Nat.lt_succ_iff_lt_or_eq.mp ht).elim
          (hEarly t) (fun he => he.symm ▸ Nat.lt_of_not_ge hGood)⟩
    · have hNe : selectorLowFirstWithin len cap count j ≠ len := by omega
      right
      rw [selectorLowFirstWithin,if_neg (fun h => hNe h.1)]
      exact ⟨by omega,hCap,hEarly⟩

theorem selectorLowCyclicFirst_meets {lim : Limits} {P : Program}
    {d entry pCount ptr len width symbol cap : ℕ} {μ : ℕ → ℤ} (word : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicFirstBody pCount))
    (hEntry : P[pCount]? = some selectorLowCyclicCountBody)
    (hDepth : d+1 < lim.depth)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hPtr : ptr+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word) (_hCap : (cap : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,len,width,symbol,cap] μ (selectorLowCyclicFirstTime len width)
      (fun ret out => ret = (selectorLowFirstWithin len cap
        (fun start => selectorLowCyclicPrefixCount len start width word symbol) len : ℤ) ∧ out = μ) := by
  let count := fun start => selectorLowCyclicPrefixCount len start width word symbol
  let first := selectorLowFirstWithin len cap count
  let state := fun j => State.mk (frame [ptr,len,width,symbol,cap,first j,j]) μ
  have hFirst (j : ℕ) (hj : j ≤ len) : first j ≤ len := by
    dsimp only [first]
    rcases selectorLowFirstWithin_spec len cap count hj with h | h <;> omega
  have hCount (j : ℕ) : count j ≤ width :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  apply Meets.of_body he
  unfold selectorLowCyclicFirstBody selectorLowCyclicFirstTime
  refine Ends.next 6 (Ends.setTo (len : ℤ) ?_ (by light_side) (by light_time)) (by light_time)
  refine Ends.pieceThen
    (Ends.for (fun j σ => σ = state j) len (selectorLowCyclicCountTime width+100)
      ?_ ?_ (fun _ _ he => he) ?_ (T := len*(selectorLowCyclicCountTime width+110)+20)
      (by omega) ?_) ?_ (by omega)
  · change (⟨Function.update (frame [ptr,len,width,symbol,cap,len]) 6 0, μ⟩ : State) = state 0
    congr 1
    rw [update_frame_setLocal]
    simp [first,selectorLowFirstWithin,setLocal]
  · rintro j σ hj _ rfl
    have hBound := hFirst j (by omega)
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hEq
      have hSent : first j = len := by simpa [state,Cond.Holds,Expr.val,frame] using hEq
      have hRun := selectorLowCyclicCount_meets (d := d+1) word hEntry hRead hFit hj hWidth hPtr
        hSpace hLen hSymbol hOne
      refine Ends.callToThen hRun ?_ (by light_side [state]) (by omega) (by light_time)
      intro ret out ⟨hRet,hMem⟩
      subst ret
      subst out
      have hC := hCount j
      refine Ends.pieceThen
        (show Ends lim P d
          (.ite (v 4 <' v 7) .skip (.set 5 (v 6)))
          ⟨frame [ptr,len,width,symbol,cap,first j,j,count j],μ⟩ 22
          (fun σ => σ = ⟨frame [ptr,len,width,symbol,cap,first (j+1),j,count j],μ⟩) from
          Ends.iteLast ?_ ?_ (by light_side) (by light_time)) ?_ (by light_time)
      · intro hBad
        have hBad' : cap < count j := by simpa [Cond.Holds,Expr.val,frame] using hBad
        apply Ends.skip
        have hNext : first (j+1) = first j := by
          unfold first
          rw [selectorLowFirstWithin,if_neg (fun h => (not_le_of_gt hBad') h.2)]
        rw [hNext]
      · intro hGood
        have hGood' : count j ≤ cap := by
          have hc : (count j : ℤ) ≤ cap := by simpa [Cond.Holds,Expr.val,frame] using hGood
          exact_mod_cast hc
        have hNext : first (j+1) = j := by
          unfold first
          rw [selectorLowFirstWithin,if_pos ⟨hSent,hGood'⟩]
        exact Ends.setTo (j : ℤ) (by simp [hNext,setLocal]) (by light_side) (by light_time)
      · rintro _ rfl
        refine Ends.setTo 0 ?_ (by light_side) (by light_time)
        simp only [state,update_frame_setLocal,setLocal,Nat.cast_add,Nat.cast_one]
        exact ⟨rfl,congrArg (fun loc => State.mk loc μ)
          (frame_append_zeros [↑ptr,↑len,↑width,↑symbol,↑cap,↑(first (j+1)),(j : ℤ)+1] 1)⟩
    · intro hNe
      have hOwned : first j ≠ len := by simpa [state,Cond.Holds,Expr.val,frame] using hNe
      have hNext : first (j+1) = first j := by
        unfold first
        rw [selectorLowFirstWithin,if_neg (fun h => hOwned h.1)]
      exact Ends.skip (by simp [state,hNext,update_frame_setLocal,setLocal])
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · rintro _ rfl
    have hBound := hFirst len le_rfl
    exact Ends.setTo (first len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicOwnerABI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Relate the physical raw-digit scan to the cyclic-window summation
used by the selector proof. -/
theorem selectorLowCyclicPrefixCount_eq_window {len width : ℕ} [NeZero len]
    (hWidth : width ≤ len) (word : ℕ → ℕ) (symbol : ℕ) (start : Fin len) :
    selectorLowCyclicPrefixCount len start.val width word symbol =
      selectorLowCyclicWindowCount hWidth (fun i => decide (word i.val = symbol)) start := by
  rw [selectorLowCyclicPrefixCount,Finset.card_filter,selectorLowCyclicWindowCount,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hAddr : (selectorLowCyclicWindowIndex hWidth start j).val = (start.val+j.val)%len := rfl
  simp [hAddr]

/-- The ordinary numeric prefix scan is extensionally the first good
cyclic-window selector whenever the source word obeys its support cap. -/
theorem selectorLowCyclicFirst_eq_owner {len width symbol budget : ℕ} [NeZero len]
    (hWidth : width ≤ len) (word : ℕ → ℕ)
    (hBudget : (∑ j : Fin len, if decide (word j.val = symbol) then 1 else 0) ≤ budget) :
    let owner := selectorLowCyclicWindowOwner hWidth (fun i => decide (word i.val = symbol)) hBudget
    selectorLowFirstWithin len (budget*width/len)
      (fun start => selectorLowCyclicPrefixCount len start width word symbol) len = owner.val := by
  intro owner
  let cap := budget*width/len
  let count := fun start => selectorLowCyclicPrefixCount len start width word symbol
  let first := selectorLowFirstWithin len cap count len
  have hOwner := selectorLowCyclicWindowOwner_spec hWidth (fun i => decide (word i.val = symbol)) hBudget
  change selectorLowCyclicWindowCount hWidth (fun i => decide (word i.val = symbol)) owner ≤ cap ∧
    (∀ start < owner, cap < selectorLowCyclicWindowCount hWidth (fun i => decide (word i.val = symbol)) start) at hOwner
  have hGood : count owner.val ≤ cap :=
    (selectorLowCyclicPrefixCount_eq_window hWidth word symbol owner).trans_le hOwner.1
  have hFirst : first = owner.val := by
    have hFirst := selectorLowFirstWithin_spec len cap count (j := len) le_rfl
    change (first = len ∧ ∀ t < len, cap < count t) ∨
      (first < len ∧ count first ≤ cap ∧ ∀ t < first, cap < count t) at hFirst
    rcases hFirst with hEmpty | hFound
    · exact (not_lt_of_ge hGood (hEmpty.2 owner.val owner.isLt)).elim
    · apply le_antisymm
      · by_contra hh
        exact not_lt_of_ge hGood (hFound.2.2 owner.val (Nat.lt_of_not_ge hh))
      · by_contra hh
        have hlt : (⟨first,hFound.1⟩ : Fin len) < owner := Nat.lt_of_not_ge hh
        have hEarly := hOwner.2 ⟨first,hFound.1⟩ hlt
        rw [← selectorLowCyclicPrefixCount_eq_window hWidth word symbol] at hEarly
        exact (not_lt_of_ge hFound.2.1 hEarly)
  exact hFirst

/-- The read-only executable scan returns the exact least-owner ordinal
used by the cyclic low-selector decomposition. -/
theorem selectorLowCyclicOwner_meets {lim : Limits} {P : Program}
    {d entry pCount ptr len width symbol budget : ℕ} [NeZero len] {μ : ℕ → ℤ}
    (word : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicFirstBody pCount))
    (hEntry : P[pCount]? = some selectorLowCyclicCountBody)
    (hDepth : d+1 < lim.depth)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hPtr : ptr+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word)
    (hCap : (↑(budget*width/len) : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBudget : (∑ j : Fin len, if decide (word j.val = symbol) then 1 else 0) ≤ budget) :
    let owner := selectorLowCyclicWindowOwner hWidth (fun i => decide (word i.val = symbol)) hBudget
    Meets lim P entry d [ptr,len,width,symbol,(budget*width/len : ℕ)] μ
      (selectorLowCyclicFirstTime len width) (fun ret out => ret = owner.val ∧ out = μ) := by
  intro owner
  have hFirst := selectorLowCyclicFirst_eq_owner hWidth word hBudget
  refine (selectorLowCyclicFirst_meets word he hEntry hDepth hRead hFit
    hWidth hPtr hSpace hLen hSymbol hCap hOne).mono le_rfl ?_
  intro ret out ⟨hRet,hOut⟩
  exact ⟨hRet.trans (congrArg Nat.cast hFirst),hOut⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicOwnerTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Publish one cyclic owner ordinal per packed raw source word. Axis
width and cap are shared by a channel. The sentinel len rejects a raw
word that has no admissible component. -/
def selectorLowCyclicOwnerTableBody (pOwner : ℕ) : Stmt :=
  .for 7 (v 2)
    (.call pOwner [v 0 +' v 3 *' v 7,v 3,v 4,v 5,v 6] 8 ;;
      .store (v 1 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorLowCyclicOwnerTableTime (rows len width : ℕ) : ℕ :=
  rows*(selectorLowCyclicFirstTime len width+80)+30

/-- Partitioning the raw records adds a quadratic factor in the
ordinary axis length and is linear in the number of source records. -/
theorem selectorLowCyclicOwnerTableTime_le {rows len width : ℕ} (hWidth : width ≤ len) :
    selectorLowCyclicOwnerTableTime rows len width ≤ 200*rows*(len+1)^2+30 := by
  unfold selectorLowCyclicOwnerTableTime selectorLowCyclicFirstTime selectorLowCyclicCountTime
  have hMul : len*width ≤ len*len := Nat.mul_le_mul_left len hWidth
  have hStep : len*(90*width+30+110)+50+80 ≤ 200*(len+1)^2 := by
    nlinarith only [hMul]
  calc
    _ ≤ rows*(200*(len+1)^2)+30 := Nat.add_le_add_right (Nat.mul_le_mul_left rows hStep) _
    _ = _ := by ring

theorem selectorLowCyclicOwnerTable_meets {lim : Limits} {P : Program}
    {d entry pOwner pCount src dst rows len width symbol cap : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicOwnerTableBody pOwner))
    (hOwner : P[pOwner]? = some (selectorLowCyclicFirstBody pCount))
    (hCount : P[pCount]? = some selectorLowCyclicCountBody)
    (hDepth : d+2 < lim.depth)
    (hSrc : src+len*rows ≤ lim.space) (hDst : dst+rows ≤ lim.space)
    (hApart : dst+rows ≤ src ∨ src+len*rows ≤ dst)
    (hRead : ∀ r < rows, ∀ j < len, μ (src+len*r+j) = (word r j : ℤ))
    (hFit : ∀ r < rows, ∀ j < len, (word r j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word) (hCap : (cap : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    let owner := fun r => selectorLowFirstWithin len cap
      (fun start => selectorLowCyclicPrefixCount len start width (word r) symbol) len
    Meets lim P entry d [src,dst,rows,len,width,symbol,cap] μ (selectorLowCyclicOwnerTableTime rows len width)
      (fun _ out => (∀ r < rows, out (dst+r) = owner r) ∧
        ∀ x, x < dst ∨ dst+rows ≤ x → out x = μ x) := by
  intro owner
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r < j, mem (dst+r) = (owner r : ℤ)) ∧ ∀ x, x < dst ∨ dst+rows ≤ x → mem x = μ x
  have hRows : (rows : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicOwnerTableBody selectorLowCyclicOwnerTableTime
  refine Ends.next (rows*(selectorLowCyclicFirstTime len width+80)+20)
    (Ends.forScratch [8] Inv rows (selectorLowCyclicFirstTime len width+70)
      ⟨fun r hr => (Nat.not_lt_zero r hr).elim,fun _ _ => rfl⟩ ?_ ?_
      (by intros; light_side) (by simp) (by simp) hRows ?_) ?_
  · intro r loc mem hr hInv
    have hRS : len*(r+1) ≤ len*rows := Nat.mul_le_mul_left len (by omega)
    rw [Nat.mul_succ] at hRS
    have hRead' (j : ℕ) (hj : j < len) :
        mem (src+len*r+j) = (word r j : ℤ) := by
      rw [hInv.2 _ (by rcases hApart <;> omega)]
      exact hRead r hr j hj
    have hRun := selectorLowCyclicFirst_meets (d := d+1) (word r) hOwner hCount
      (by omega) hRead' (hFit r hr) hWidth (by omega) hSpace hLen hSymbol hCap hOne
    have hOwnerBound : owner r ≤ len := by
      dsimp only [owner]
      rcases selectorLowFirstWithin_spec len cap
        (fun start => selectorLowCyclicPrefixCount len start width (word r) symbol)
        (j := len) le_rfl with h | h <;> omega
    light_call hRun using Nat.cast_add,Nat.cast_mul with ret out hPost
    obtain ⟨hRet,hOut⟩ := hPost
    subst out
    have hRet' : ret = (owner r : ℤ) := hRet
    subst ret
    light_store (dst+r) (owner r : ℤ)
    refine ⟨?_,?_⟩
    · intro q hq
      by_cases hq' : q = r
      · subst q
        exact Function.update_self ..
      · change Function.update mem (dst+r) (owner r : ℤ) (dst+q) = (owner q : ℤ)
        rw [Function.update_of_ne (by omega : dst+q ≠ dst+r)]
        exact hInv.1 q (by omega)
    · intro x hx
      change Function.update mem (dst+r) (owner r : ℤ) x = μ x
      rw [Function.update_of_ne (by omega : x ≠ dst+r)]
      exact hInv.2 x hx
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left rows
      (show 1+(selectorLowCyclicFirstTime len width+70)+7 ≤ selectorLowCyclicFirstTime len width+80 by omega)
    omega
  · light_time

/-- For a table of source words already supported by the channel,
the emitted owner column agrees with the canonical cyclic partition. -/
theorem selectorLowCyclicOwnerTable_canonical_meets {lim : Limits} {P : Program}
    {d entry pOwner pCount src dst rows len width symbol budget : ℕ} [NeZero len] {μ : ℕ → ℤ}
    (word : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicOwnerTableBody pOwner))
    (hOwner : P[pOwner]? = some (selectorLowCyclicFirstBody pCount))
    (hCount : P[pCount]? = some selectorLowCyclicCountBody)
    (hDepth : d+2 < lim.depth)
    (hSrc : src+len*rows ≤ lim.space) (hDst : dst+rows ≤ lim.space)
    (hApart : dst+rows ≤ src ∨ src+len*rows ≤ dst)
    (hRead : ∀ r < rows, ∀ j < len, μ (src+len*r+j) = (word r j : ℤ))
    (hFit : ∀ r < rows, ∀ j < len, (word r j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word) (hCap : (↑(budget*width/len) : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBudget : ∀ r < rows, (∑ j : Fin len, if decide (word r j.val = symbol) then 1 else 0) ≤ budget) :
    Meets lim P entry d [src,dst,rows,len,width,symbol,(budget*width/len : ℕ)] μ
      (selectorLowCyclicOwnerTableTime rows len width)
      (fun _ out => (∀ r (hr : r < rows), out (dst+r) =
        (selectorLowCyclicWindowOwner hWidth (fun i => decide (word r i.val = symbol))
          (hBudget r hr)).val) ∧ ∀ x, x < dst ∨ dst+rows ≤ x → out x = μ x) := by
  refine (selectorLowCyclicOwnerTable_meets word he hOwner hCount hDepth hSrc hDst
    hApart hRead hFit hWidth hSpace hLen hSymbol hCap hOne).mono le_rfl ?_
  intro _ out ⟨hOut,hFrame⟩
  refine ⟨fun r hr => (hOut r hr).trans ?_,hFrame⟩
  exact congrArg Nat.cast (selectorLowCyclicFirst_eq_owner hWidth (word r) (hBudget r hr))

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicOwnerBuckets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Compute the owner of each original source row, then materialize the
stable directory of cyclic components. The last bucket is the sentinel
len. A caller with supported rows can omit its empty slice. -/
def selectorLowCyclicOwnerBucketsBody (pOwners pBuckets : ℕ) : Stmt :=
  .call pOwners [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pBuckets [v 2,v 7,v 8,v 1,v 3 +' k 1,v 9] 0

def selectorLowCyclicOwnerBucketsTime (rows len width : ℕ) : ℕ :=
  selectorLowCyclicOwnerTableTime rows len width+13*rows+countSortTime rows (len+1)+115

/-- Characterize exact slice membership without enumerating the dense
outer label groups. Equal owner keys retain source order, including
duplicate raw source words. -/
theorem selectorLowOwnerSlice_iff (key : ℕ → ℕ) {rows i win : ℕ} (hi : i < rows) :
    cntLt key win rows ≤ sortPos key rows i ∧ sortPos key rows i < cntLt key (win+1) rows ↔
      key i = win := by
  constructor
  · rintro ⟨hLo,hHi⟩
    rcases lt_trichotomy (key i) win with h | h | h
    · have hNext := sortPos_lt_cntLt_succ (kf := key) hi
      have hMono : cntLt key (key i+1) rows ≤ cntLt key win rows :=
        cntLt_mono_left key (by omega) rows
      omega
    · exact h
    · have hMono : cntLt key (win+1) rows ≤ cntLt key (key i) rows :=
        cntLt_mono_left key (by omega) rows
      have hPos : cntLt key (key i) rows ≤ sortPos key rows i := Nat.le_add_right ..
      omega
  · intro h
    have hNext := sortPos_lt_cntLt_succ (kf := key) hi
    rw [← h]
    exact ⟨Nat.le_add_right ..,hNext⟩

/-- Reading a component slice by preserved source ID neither drops nor
duplicates a raw contribution. This applies to raw coefficients or to
already contracted payloads, including signed values. -/
theorem selectorLowOwnerSlice_gather {R : Type*} [AddCommMonoid R]
    (key : ℕ → ℕ) (value : ℕ → R) (mem : ℕ → ℤ) (rows ids win : ℕ)
    (hIds : ∀ i < rows, mem (ids+sortPos key rows i) = (i : ℤ)) :
    (∑ q ∈ Finset.Ico (cntLt key win rows) (cntLt key (win+1) rows),
      value (mem (ids+q)).toNat) =
      ∑ i ∈ (Finset.range rows).filter (fun i => key i = win), value i := by
  symm
  apply Finset.sum_bij (fun i _ => sortPos key rows i)
  · intro i hi
    obtain ⟨hr,hKey⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Ico.mpr ((selectorLowOwnerSlice_iff key (Finset.mem_range.mp hr)).mpr hKey)
  · intro i hi j hj hij
    exact eq_of_sortPos_eq (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij
  · intro q hq
    obtain ⟨hLo,hHi⟩ := Finset.mem_Ico.mp hq
    have hBound : q < rows := hHi.trans_le (cntLt_le key _ _)
    obtain ⟨i,hi,hPos⟩ := exists_sortPos_eq key hBound
    have hKey := (selectorLowOwnerSlice_iff (win := win) key hi).mp (hPos ▸ ⟨hLo,hHi⟩)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hKey⟩,hPos⟩
  · intro i hi
    rw [hIds i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),Int.toNat_natCast]

theorem selectorLowCyclicOwnerBuckets_meets {lim : Limits} {P : Program}
    {d entry pOwners pOwner pCount pBuckets pSort src owners rows len width symbol cap tmp ids ptr protect : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCyclicOwnerBucketsBody pOwners pBuckets))
    (hOwners : P[pOwners]? = some (selectorLowCyclicOwnerTableBody pOwner))
    (hOwner : P[pOwner]? = some (selectorLowCyclicFirstBody pCount))
    (hCount : P[pCount]? = some selectorLowCyclicCountBody)
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody) (hDepth : d+3 < lim.depth)
    (hSrc : src+len*rows ≤ protect) (hProtect : protect ≤ owners)
    (hOwnersFit : owners+rows ≤ lim.space)
    (hTmp : tmp+rows ≤ lim.space) (hIds : ids+rows ≤ lim.space) (hPtr : ptr+(len+2) ≤ lim.space)
    (hTmpIds : Apart tmp rows ids rows) (hTmpOwner : Apart tmp rows owners rows)
    (hTmpPtr : Apart tmp rows ptr (len+2))
    (hIdsOwner : Apart ids rows owners rows) (hIdsPtr : Apart ids rows ptr (len+2))
    (hOwnerPtr : Apart owners rows ptr (len+2))
    (hProtectTmp : protect ≤ tmp) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hRead : ∀ r < rows, ∀ j < len, μ (src+len*r+j) = (word r j : ℤ))
    (hFit : ∀ r < rows, ∀ j < len, (word r j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word) (hCap : (cap : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    let keyOf := fun r => selectorLowFirstWithin len cap
      (fun start => selectorLowCyclicPrefixCount len start width (word r) symbol) len
    Meets lim P entry d [src,owners,rows,len,width,symbol,cap,tmp,ids,ptr] μ
      (selectorLowCyclicOwnerBucketsTime rows len width) (fun _ out =>
        (∀ i < rows, out (owners+i) = (keyOf i : ℤ)) ∧
        (∀ i < rows, out (ids+sortPos keyOf rows i) = (i : ℤ)) ∧
        (∀ j ≤ len+1, out (ptr+j) = (cntLt keyOf j rows : ℤ)) ∧
        Kept μ out protect) := by
  intro keyOf
  have hKeys (r : ℕ) : keyOf r < len+1 := by
    dsimp only [keyOf]
    rcases selectorLowFirstWithin_spec len cap
      (fun start => selectorLowCyclicPrefixCount len start width (word r) symbol) (j := len) le_rfl
      with h | h <;> omega
  apply Meets.of_body he
  unfold selectorLowCyclicOwnerBucketsBody selectorLowCyclicOwnerBucketsTime
  have hOwnerRun := selectorLowCyclicOwnerTable_meets (d := d+1) word hOwners hOwner hCount
    (by omega) (by omega) hOwnersFit (Or.inr (by omega)) hRead hFit hWidth hSpace hLen hSymbol hCap hOne
  light_call hOwnerRun with r mem hOwn
  have hKeep : Kept μ mem protect := fun x hx => hOwn.2 x (Or.inl (by omega))
  have hBucketRun := selectorRequestBuckets_meets (d := d+1) (buckets := len+1)
    hBuckets hSort hOwn.1 (fun r _ => hKeys r) hTmp hIds hOwnersFit
    (by omega) hTmpIds hTmpOwner (by simpa only [Nat.add_assoc] using hTmpPtr)
    hIdsOwner (by simpa only [Nat.add_assoc] using hIdsPtr)
    (by simpa only [Nat.add_assoc] using hOwnerPtr)
    hProtectTmp hProtectIds hProtectPtr hSpace hOne (by omega)
  refine Ends.callTo hBucketRun ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  intro _ out ⟨hPlaced,hStarts,hOwnFrame,hFrame⟩
  exact ⟨fun i hi => (hOwnFrame i hi).trans (hOwn.1 i hi),hPlaced,hStarts,
    fun x hx => (hFrame x hx).trans (hKeep x hx)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicOwnerPayload` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Materialize the signed payload belonging to each original source ID
in its sorted component position. Only the destination payload span is
written, so the owner directory and raw source rows remain reusable. -/
def selectorLowCyclicOwnerPayloadBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' v 4) (M (v 2 +' M (v 1 +' v 4)))) ;;
  .set 0 (k 0)

def selectorLowCyclicOwnerPayloadTime (rows : ℕ) : ℕ := 34*rows+20

theorem selectorLowCyclicOwnerPayload_meets {lim : Limits} {P : Program}
    {d entry rows ids src dst : ℕ} {μ : ℕ → ℤ}
    (key : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorLowCyclicOwnerPayloadBody)
    (hIds : ∀ i < rows, μ (ids+sortPos key rows i) = (i : ℤ))
    (hData : ∀ i < rows, μ (src+i) = value i)
    (hBound : ∀ i < rows, |value i| ≤ lim.word)
    (hIdsFit : ids+rows ≤ lim.space) (hSrcFit : src+rows ≤ lim.space)
    (hDstFit : dst+rows ≤ lim.space)
    (hDi : Apart dst rows ids rows) (hDs : Apart dst rows src rows)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [rows,ids,src,dst] μ (selectorLowCyclicOwnerPayloadTime rows) (fun _ out =>
      (∀ i < rows, out (dst+sortPos key rows i) = value i) ∧
      (∀ win, (∑ j ∈ Finset.Ico (cntLt key win rows) (cntLt key (win+1) rows), out (dst+j)) =
        ∑ i ∈ (Finset.range rows).filter (fun i => key i = win), value i) ∧
      SameOutside μ out dst rows) := by
  let f (j : ℕ) := value (μ (ids+j)).toNat
  let Inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst f j
  apply Meets.of_body he
  unfold selectorLowCyclicOwnerPayloadBody selectorLowCyclicOwnerPayloadTime
  refine Ends.next (34*rows+10) (Ends.forScratch [] Inv rows 24
    wrote_zero.symm ?_ ?_ (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hInv
    dsimp only [Inv] at hInv
    subst mem
    obtain ⟨i,hi,hPos⟩ := exists_sortPos_eq key hj
    have hGet : μ (ids+j) = (i : ℤ) := hPos ▸ hIds i hi
    have hGet' : wrote μ dst f j (ids+j) = (i : ℤ) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans hGet
    have hVal : wrote μ dst f j (src+i) = value i :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans (hData i hi)
    have hV := hBound i hi
    have hGetZ : wrote μ dst f j ((ids : ℤ)+(j : ℤ)).toNat = (i : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hGet']
    have hValZ : wrote μ dst f j ((src : ℤ)+(i : ℤ)).toNat = value i := by
      rw [← Nat.cast_add,Int.toNat_natCast,hVal]
    have hF : f j = value i := by dsimp only [f]; rw [hGet,Int.toNat_natCast]
    refine Ends.storeTo (dst+j) (f j) ?_
      (by light_side [hGet',hVal,hGetZ,hValZ,hF]) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
  · intro loc mem hm
    dsimp only [Inv] at hm
    subst mem
    refine Ends.setTo 0 ⟨?_,?_,sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := rows) le_rfl⟩ (by light_side) (by light_time)
    · intro i hi
      change wrote μ dst f rows (dst+sortPos key rows i) = value i
      rw [wrote_done (sortPos_lt key hi)]
      dsimp only [f]
      rw [hIds i hi,Int.toNat_natCast]
    · intro win
      calc
        _ = ∑ j ∈ Finset.Ico (cntLt key win rows) (cntLt key (win+1) rows), f j :=
          Finset.sum_congr rfl (fun j hj =>
            wrote_done ((Finset.mem_Ico.mp hj).2.trans_le (cntLt_le key _ _)))
        _ = _ := selectorLowOwnerSlice_gather key value μ rows ids win hIds
  · simp only [Expr.cost]
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicGroupedSource` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Run the owner scan and stable sort, then materialize signed raw
coefficients in the resulting component order. -/
def selectorLowCyclicGroupedSourceBody (pPartition pPayload : ℕ) : Stmt :=
  .call pPartition [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 12 ;;
  .call pPayload [v 2,v 8,v 10,v 11] 0

def selectorLowCyclicGroupedSourceTime (rows len width : ℕ) : ℕ :=
  selectorLowCyclicOwnerBucketsTime rows len width+selectorLowCyclicOwnerPayloadTime rows+105

theorem selectorLowCyclicGroupedSourceTime_le {rows len width : ℕ}
    (hWidth : width ≤ len) :
    selectorLowCyclicGroupedSourceTime rows len width ≤
      200*rows*(len+1)^2+115*rows+58*(len+1)+322 := by
  unfold selectorLowCyclicGroupedSourceTime selectorLowCyclicOwnerBucketsTime
    selectorLowCyclicOwnerPayloadTime countSortTime
  have h := selectorLowCyclicOwnerTableTime_le (rows := rows) hWidth
  omega

theorem selectorLowCyclicGroupedSource_meets {lim : Limits} {P : Program}
    {d entry pPartition pPayload pOwners pOwner pCount pBuckets pSort src owners rows len width symbol cap tmp ids ptr protect source payload : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowCyclicGroupedSourceBody pPartition pPayload))
    (hPartition : P[pPartition]? = some (selectorLowCyclicOwnerBucketsBody pOwners pBuckets))
    (hPayload : P[pPayload]? = some selectorLowCyclicOwnerPayloadBody)
    (hOwners : P[pOwners]? = some (selectorLowCyclicOwnerTableBody pOwner))
    (hOwner : P[pOwner]? = some (selectorLowCyclicFirstBody pCount))
    (hCount : P[pCount]? = some selectorLowCyclicCountBody)
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody) (hDepth : d+4 < lim.depth)
    (hSrc : src+len*rows ≤ protect) (hProtect : protect ≤ owners)
    (hOwnersFit : owners+rows ≤ lim.space)
    (hTmp : tmp+rows ≤ lim.space) (hIds : ids+rows ≤ lim.space) (hPtr : ptr+(len+2) ≤ lim.space)
    (hTmpIds : Apart tmp rows ids rows) (hTmpOwner : Apart tmp rows owners rows)
    (hTmpPtr : Apart tmp rows ptr (len+2))
    (hIdsOwner : Apart ids rows owners rows) (hIdsPtr : Apart ids rows ptr (len+2))
    (hOwnerPtr : Apart owners rows ptr (len+2))
    (hProtectTmp : protect ≤ tmp) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSource : source+rows ≤ protect) (hPayloadProtect : protect ≤ payload)
    (hPayloadFit : payload+rows ≤ lim.space)
    (hPayloadIds : Apart payload rows ids rows) (hPayloadPtr : Apart payload rows ptr (len+2))
    (hPayloadOwner : Apart payload rows owners rows)
    (hValues : ∀ i < rows, μ (source+i) = value i)
    (hValueFit : ∀ i < rows, |value i| ≤ lim.word)
    (hRead : ∀ r < rows, ∀ j < len, μ (src+len*r+j) = (word r j : ℤ))
    (hFit : ∀ r < rows, ∀ j < len, (word r j : ℤ) ≤ lim.word)
    (hWidth : width ≤ len) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : (2*(len : ℤ)) ≤ lim.word)
    (hSymbol : (symbol : ℤ) ≤ lim.word) (hCap : (cap : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    let keyOf := fun r => selectorLowFirstWithin len cap
      (fun start => selectorLowCyclicPrefixCount len start width (word r) symbol) len
    Meets lim P entry d [src,owners,rows,len,width,symbol,cap,tmp,ids,ptr,source,payload] μ
      (selectorLowCyclicGroupedSourceTime rows len width) (fun _ out =>
        (∀ i < rows, out (owners+i) = (keyOf i : ℤ)) ∧
        (∀ i < rows, out (ids+sortPos keyOf rows i) = (i : ℤ)) ∧
        (∀ j ≤ len+1, out (ptr+j) = (cntLt keyOf j rows : ℤ)) ∧
        (∀ i < rows, out (payload+sortPos keyOf rows i) = value i) ∧
        (∀ win, (∑ j ∈ Finset.Ico (cntLt keyOf win rows) (cntLt keyOf (win+1) rows), out (payload+j)) =
          ∑ i ∈ (Finset.range rows).filter (fun i => keyOf i = win), value i) ∧
        Kept μ out protect) := by
  intro keyOf
  apply Meets.of_body he
  unfold selectorLowCyclicGroupedSourceBody selectorLowCyclicGroupedSourceTime
  have hRun := selectorLowCyclicOwnerBuckets_meets (d := d+1) word hPartition hOwners hOwner hCount
    hBuckets hSort (by omega) hSrc hProtect hOwnersFit hTmp hIds hPtr hTmpIds hTmpOwner
    hTmpPtr hIdsOwner hIdsPtr hOwnerPtr hProtectTmp hProtectIds hProtectPtr hRead hFit
    hWidth hSpace hLen hSymbol hCap hOne
  light_call hRun with ret mem hPost
  obtain ⟨hOwn,hPlace,hStarts,hKeep⟩ := hPost
  have hValue (i : ℕ) (hi : i < rows) : mem (source+i) = value i :=
    (hKeep _ (by omega)).trans (hValues i hi)
  have hPayloadRun := selectorLowCyclicOwnerPayload_meets (d := d+1) keyOf value hPayload
    hPlace hValue hValueFit hIds (by omega) hPayloadFit hPayloadIds
    (by unfold Apart; omega) hSpace
  refine Ends.callTo hPayloadRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hSlices,hFrame⟩
  refine ⟨?_,?_,?_,hPacked,hSlices,?_⟩
  · intro i hi
    exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hOwn i hi)
  · intro i hi
    have hs := sortPos_lt keyOf hi
    exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hPlace i hi)
  · intro i hi
    exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hStarts i hi)
  · intro i hi
    exact (hFrame _ (Or.inl (by omega))).trans (hKeep i hi)

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicComponentScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Scatter a signed slice back to the original dense coefficient
addresses. The source IDs are unique even if the source words repeat. -/
def selectorLowCyclicComponentScatterBody : Stmt :=
  .for 4 (v 0) (
    .store (v 3 +' M (v 1 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowCyclicComponentScatterTime (count : ℕ) : ℕ := 39*count+20

theorem selectorLowCyclicComponentScatter_meets {lim : Limits} {P : Program}
    {d entry count ids payload dst rows : ℕ} {μ : ℕ → ℤ}
    (item : ℕ → ℕ) (value : ℕ → ℤ) (keepOwner : ℕ → Prop) [DecidablePred keepOwner]
    (he : P[entry]? = some selectorLowCyclicComponentScatterBody)
    (hIds : ∀ j < count, μ (ids+j) = (item j : ℤ) ∧ item j < rows)
    (hData : ∀ j < count, μ (payload+j) = value (item j))
    (hFit : ∀ j < count, |value (item j)| ≤ lim.word)
    (hExact : ∀ i < rows, (∃ j < count, item j = i) ↔ keepOwner i)
    (hIdsFit : ids+count ≤ lim.space) (hPayload : payload+count ≤ lim.space)
    (hDstFit : dst+rows ≤ lim.space)
    (hIdsApart : Apart dst rows ids count) (hPayloadApart : Apart dst rows payload count)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hZero : ∀ i < rows, μ (dst+i) = 0) :
    Meets lim P entry d [count,ids,payload,dst] μ (selectorLowCyclicComponentScatterTime count)
      (fun _ out =>
        (∀ i < rows, out (dst+i) = if keepOwner i then value i else 0) ∧
        SameOutside μ out dst rows) := by
  classical
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < rows, mem (dst+i) = if ∃ q < j, item q = i then value i else 0) ∧
      SameOutside μ mem dst rows
  apply Meets.of_body he
  unfold selectorLowCyclicComponentScatterBody selectorLowCyclicComponentScatterTime
  refine Ends.next (39*count+10) (Ends.forScratch [] Inv count 29
    ⟨by simpa using hZero,SameOutside.refl⟩ ?_ ?_
    (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hKeep⟩ := hInv
    obtain ⟨hID,hRow⟩ := hIds j hj
    have hI : mem (ids+j) = (item j : ℤ) :=
      (hKeep _ (by unfold Apart Outside at *; omega)).trans hID
    have hP : mem (payload+j) = value (item j) :=
      (hKeep _ (by unfold Apart Outside at *; omega)).trans (hData j hj)
    have hIZ : mem ((ids : ℤ)+(j : ℤ)).toNat = (item j : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hI]
    have hPZ : mem ((payload : ℤ)+(j : ℤ)).toNat = value (item j) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hP]
    have hWord := hFit j hj
    light_store (dst+item j) (value (item j)) using hI,hP,hIZ,hPZ,Nat.cast_add
    refine ⟨?_,hKeep.write (by unfold Outside; omega) _⟩
    intro i hi
    change Function.update mem (dst+item j) (value (item j)) (dst+i) = _
    by_cases h : item j = i
    · rw [h,Function.update_self,if_pos ⟨j,by omega,h⟩]
    · rw [Function.update_of_ne (by omega),hWritten i hi]
      have heq : (∃ q < j+1, item q = i) ↔ ∃ q < j, item q = i := by
        constructor
        · rintro ⟨q,hq,he⟩
          exact ⟨q,by by_contra hn; exact h ((show q = j by omega) ▸ he),he⟩
        · rintro ⟨q,hq,he⟩
          exact ⟨q,by omega,he⟩
      simp only [heq]
  · intro loc mem h
    refine Ends.setTo 0 ⟨?_,h.2⟩ (by light_side) (by light_time)
    intro i hi
    change mem (dst+i) = _
    rw [h.1 i hi]
    by_cases hc : keepOwner i
    · rw [if_pos ((hExact i hi).mpr hc),if_pos hc]
    · rw [if_neg (fun h => hc ((hExact i hi).mp h)),if_neg hc]
  · simp only [Expr.cost]
    omega
  · light_time

/-- Initialize one reusable dense input bank from a protected signed
slice. This restores the existing source-order encoder layout. -/
def selectorLowCyclicComponentBankBody (pFill pScatter : ℕ) : Stmt :=
  .call pFill [v 3,v 4,k 0] 5 ;;
  .call pScatter [v 0,v 1,v 2,v 3] 0

def selectorLowCyclicComponentBankTime (rows count : ℕ) : ℕ :=
  fillTime rows+selectorLowCyclicComponentScatterTime count+65

theorem selectorLowCyclicComponentBank_meets {lim : Limits} {P : Program}
    {d entry pFill pScatter count ids payload dst rows : ℕ} {μ : ℕ → ℤ}
    (item : ℕ → ℕ) (value : ℕ → ℤ) (keepOwner : ℕ → Prop) [DecidablePred keepOwner]
    (he : P[entry]? = some (selectorLowCyclicComponentBankBody pFill pScatter))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some selectorLowCyclicComponentScatterBody)
    (hDepth : d < lim.depth)
    (hIds : ∀ j < count, μ (ids+j) = (item j : ℤ) ∧ item j < rows)
    (hData : ∀ j < count, μ (payload+j) = value (item j))
    (hFit : ∀ j < count, |value (item j)| ≤ lim.word)
    (hExact : ∀ i < rows, (∃ j < count, item j = i) ↔ keepOwner i)
    (hIdsFit : ids+count ≤ lim.space) (hPayload : payload+count ≤ lim.space)
    (hDstFit : dst+rows ≤ lim.space)
    (hIdsApart : Apart dst rows ids count) (hPayloadApart : Apart dst rows payload count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,ids,payload,dst,rows] μ (selectorLowCyclicComponentBankTime rows count)
      (fun _ out =>
        (∀ i < rows, out (dst+i) = if keepOwner i then value i else 0) ∧
        SameOutside μ out dst rows) := by
  apply Meets.of_body he
  unfold selectorLowCyclicComponentBankBody selectorLowCyclicComponentBankTime
  have hInit := fill_meets (μ := μ) (d := d+1) (x := 0) hFill hSpace hDstFit
  light_call hInit with ret mem hPost
  obtain ⟨hZero,hFrame⟩ := hPost
  have hI (j : ℕ) (hj : j < count) : mem (ids+j) = (item j : ℤ) ∧ item j < rows :=
    ⟨(hFrame _ (by unfold Apart Outside at *; omega)).trans (hIds j hj).1,(hIds j hj).2⟩
  have hV (j : ℕ) (hj : j < count) : mem (payload+j) = value (item j) :=
    (hFrame _ (by unfold Apart Outside at *; omega)).trans (hData j hj)
  have hZ (i : ℕ) (hi : i < rows) : mem (dst+i) = 0 := by
    rw [hZero.get (by simpa using hi),List.getElem_replicate]
  have hRun := selectorLowCyclicComponentScatter_meets (d := d+1) item value keepOwner hScatter
    hI hV hFit hExact hIdsFit hPayload hDstFit hIdsApart hPayloadApart hSpace hZ
  refine Ends.callTo hRun ?_ (by light_side) hDepth (by light_time)
  intro _ out h
  exact ⟨h.1,fun i hi => (h.2 i hi).trans (hFrame i hi)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCyclicComponentDirectory` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Use the stored component boundaries as the actual bank preparation
arguments. Neither the slice length nor its position is preloaded. -/
def selectorLowCyclicComponentDirectoryBody (pBank : ℕ) : Stmt :=
  .set 6 (M (v 0 +' v 1)) ;;
  .set 7 (M (v 0 +' v 1 +' k 1)) ;;
  .call pBank [v 7 -' v 6,v 2 +' v 6,v 3 +' v 6,v 4,v 5] 0

def selectorLowCyclicComponentDirectoryTime (rows count : ℕ) : ℕ :=
  selectorLowCyclicComponentBankTime rows count+85

theorem selectorLowCyclicComponentDirectory_meets {lim : Limits} {P : Program}
    {d entry pBank pFill pScatter ptr win windows ids payload dst rows : ℕ} {μ : ℕ → ℤ}
    (key : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowCyclicComponentDirectoryBody pBank))
    (hBank : P[pBank]? = some (selectorLowCyclicComponentBankBody pFill pScatter))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some selectorLowCyclicComponentScatterBody)
    (hDepth : d+1 < lim.depth) (hWin : win < windows)
    (hPtr : ptr+(windows+1) ≤ lim.space)
    (hDirectory : ∀ a ≤ windows, μ (ptr+a) = (cntLt key a rows : ℤ))
    (hIDs : ∀ i < rows, μ (ids+sortPos key rows i) = (i : ℤ))
    (hData : ∀ i < rows, μ (payload+sortPos key rows i) = value i)
    (hFit : ∀ i < rows, |value i| ≤ lim.word)
    (hIdsFit : ids+rows ≤ lim.space) (hPayload : payload+rows ≤ lim.space)
    (hDstFit : dst+rows ≤ lim.space)
    (hIdsApart : Apart dst rows ids rows) (hPayloadApart : Apart dst rows payload rows)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    let count := cntEq key win rows
    Meets lim P entry d [ptr,win,ids,payload,dst,rows] μ (selectorLowCyclicComponentDirectoryTime rows count)
      (fun _ out =>
        (∀ i < rows, out (dst+i) = if key i = win then value i else 0) ∧
        SameOutside μ out dst rows) := by
  intro count
  let lo := cntLt key win rows
  let hi := cntLt key (win+1) rows
  let item j := (μ (ids+lo+j)).toNat
  have hCount : hi = lo+count := cntLt_succ_left key win rows
  have hHi : hi ≤ rows := cntLt_le key _ _
  have hIDs' (j : ℕ) (hj : j < count) :
      μ (ids+lo+j) = (item j : ℤ) ∧ item j < rows ∧
      sortPos key rows (item j) = lo+j := by
    obtain ⟨i,hi,hPos⟩ := exists_sortPos_eq key (show lo+j < rows by omega)
    have hId := hIDs i hi
    rw [hPos] at hId
    have hItem : item j = i := by dsimp [item]; rw [Nat.add_assoc,hId,Int.toNat_natCast]
    exact ⟨by simpa only [Nat.add_assoc,hItem] using hId,hItem.symm ▸ hi,hItem.symm ▸ hPos⟩
  have hExact (i : ℕ) (hi' : i < rows) : (∃ j < count, item j = i) ↔ key i = win := by
    constructor
    · rintro ⟨j,hj,hEq⟩
      have hPos := (hIDs' j hj).2.2
      rw [hEq] at hPos
      exact (selectorLowOwnerSlice_iff key hi').mp (by omega)
    · intro hKey
      have hPos := (selectorLowOwnerSlice_iff key hi').mpr hKey
      let j := sortPos key rows i-lo
      have hj : j < count := by dsimp [j]; omega
      have hPos' : sortPos key rows i = lo+j := by dsimp [j]; omega
      have hI := hIDs i hi'
      rw [hPos'] at hI
      have hItem : item j = i := by dsimp only [item]; rw [Nat.add_assoc,hI,Int.toNat_natCast]
      exact ⟨j,hj,hItem⟩
  have hPayload' (j : ℕ) (hj : j < count) : μ (payload+lo+j) = value (item j) := by
    have h := hData _ (hIDs' j hj).2.1
    rwa [(hIDs' j hj).2.2,← Nat.add_assoc] at h
  have hRun := selectorLowCyclicComponentBank_meets (d := d+1) (ids := ids+lo)
    (payload := payload+lo) item value (fun i => key i = win)
    hBank hFill hScatter (by omega) (fun j hj => ⟨(hIDs' j hj).1,(hIDs' j hj).2.1⟩)
    hPayload' (fun j hj => hFit _ (hIDs' j hj).2.1) hExact (by omega) (by omega) hDstFit
    (by unfold Apart at *; omega) (by unfold Apart at *; omega) hSpace
  have hLo : μ (ptr+win) = (lo : ℤ) := hDirectory win hWin.le
  have hHiData : μ (ptr+win+1) = (hi : ℤ) := by simpa [Nat.add_assoc] using hDirectory (win+1) (by omega)
  have hLoZ : μ ((ptr : ℤ)+(win : ℤ)).toNat = (lo : ℤ) := by rw [← Nat.cast_add,Int.toNat_natCast,hLo]
  have hHiZ : μ ((ptr : ℤ)+(win : ℤ)+1).toNat = (hi : ℤ) := by
    rw [show ((ptr : ℤ)+(win : ℤ)+1).toNat = ptr+win+1 by omega,hHiData]
  have hSubZ : (hi : ℤ)-(lo : ℤ) = (count : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowCyclicComponentDirectoryBody selectorLowCyclicComponentDirectoryTime
  light_set (lo : ℤ) using hLoZ,hLo
  light_set (hi : ℤ) using hHiZ,hHiData
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side [hSubZ,Nat.cast_add]) (by omega) (by light_time)

end APSPResearch

end

-- ported by pkg/scripts/port.py

import Submission.M29
import Submission.M30
import Submission.M31
import Submission.M33
import Submission.M36
import Submission.M4
import Submission.M5
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorTransformFootprint` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The largest input address of a nonempty radix array with this stride. -/
def selectorInputLimit (b depth base stride : ℕ) : ℕ :=
  base+stride*(b^depth-1)

private def SelectorWorkWithin (a b workLo workHi depth base : ℕ) : Prop :=
  workLo ≤ base ∧ base+selectorTraceSpace a b depth ≤ workHi

private def SelectorInputWithin (b inputLo inputHi depth base stride : ℕ) : Prop :=
  inputLo ≤ base ∧ selectorInputLimit b depth base stride < inputHi

def SelectorTaskFootprint (a b workLo workHi inputLo inputHi : ℕ) : SelectorBuildTask → Prop
  | .visit n base ib stride => SelectorWorkWithin a b workLo workHi n base ∧
      SelectorInputWithin b inputLo inputHi n ib stride
  | .children n base ib stride _ => SelectorWorkWithin a b workLo workHi (n+1) base ∧
      SelectorInputWithin b inputLo inputHi (n+1) ib stride
  | .outputs n base _ _ _ => SelectorWorkWithin a b workLo workHi (n+1) base

private theorem selectorInputLimit_child (b n ib stride : ℕ) (digit : Fin b) :
    selectorInputLimit b n (ib+stride*digit.val) (stride*b) ≤ selectorInputLimit b (n+1) ib stride := by
  have hb : 0 < b := Nat.zero_lt_of_lt digit.isLt
  have hb' : 1 ≤ b^n := Nat.one_le_pow _ _ hb
  have hSub : b^n = (b^n-1)+1 := by omega
  have hPower : b^(n+1) = b*(b^n-1)+b := by
    rw [pow_succ']
    calc
      b*b^n = b*((b^n-1)+1) := congrArg (b*·) hSub
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have hDigit : digit.val+b*(b^n-1) ≤ b^(n+1)-1 := by
    rw [hPower]
    have h := digit.isLt
    omega
  unfold selectorInputLimit
  have hEquation : ib+stride*digit.val+stride*b*(b^n-1) = ib+stride*(digit.val+b*(b^n-1)) := by ring
  rw [hEquation]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left stride hDigit) ib

theorem selectorTaskFootprint_step {a b workLo workHi inputLo inputHi : ℕ}
    (weight : Fin a → Fin b → ℤ) (task : SelectorBuildTask)
    (h : SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    ∀ next ∈ (task.step weight).2, SelectorTaskFootprint a b workLo workHi inputLo inputHi next := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => simp [SelectorBuildTask.step]
    | succ n =>
      intro x hx
      simp only [SelectorBuildTask.step,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl
      · exact h
      · exact h.1
  | children n base ib stride d =>
    intro x hx
    by_cases hd : d < b
    · simp only [SelectorBuildTask.step,dif_pos hd,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl
      · have hw := h.1
        have hi := h.2
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
        · exact hw.1.trans (Nat.le_add_right _ _)
        · have hEnd := selectorTraceChildBase_end a b n base ⟨d,hd⟩
          have hAll := hw.2
          simp only [selectorTraceSpace] at hAll
          omega
        · exact hi.1.trans (Nat.le_add_right _ _)
        · exact (selectorInputLimit_child b n ib stride ⟨d,hd⟩).trans_lt hi.2
      · exact h
    · simp [SelectorBuildTask.step,hd] at hx
  | outputs n base index head tail =>
    intro x hx
    by_cases hi : index < a^(n+1)
    · by_cases hh : head < a
      · simp only [SelectorBuildTask.step,dif_pos hi,dif_pos hh,List.mem_cons,
          List.mem_nil_iff,or_false] at hx
        subst x
        exact h
      · simp [SelectorBuildTask.step,hi,hh] at hx
    · simp [SelectorBuildTask.step,hi] at hx

private theorem selectorOutputSourceWithin {a b workLo workHi n base index head tail : ℕ}
    (hi : index < a^(n+1)) (hh : head < a) (he : index = head+a*tail)
    (hw : SelectorWorkWithin a b workLo workHi (n+1) base) (d : Fin b) :
    workLo ≤ base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n ∧
      base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n < workHi := by
  have hr := selectorRank_head_tail (n := n) ⟨index,hi⟩ head tail hh he
  have ht : tail < a^n := by rw [← hr.2]; exact Fin.isLt _
  let child := selectorTraceChildBase a b n base d
  let addr := selectorTraceAddress a b n child ⟨tail,ht⟩
  have heq : addr = base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n := by
    simp [addr,child,selectorTraceAddress,selectorTraceChildBase]
    ring
  rw [← heq]
  have hv := selectorTraceAddress_mem a b n child ⟨tail,ht⟩
  refine ⟨hw.1.trans ((Nat.le_add_right _ _).trans hv.1),?_⟩
  have hEnd := selectorTraceChildBase_end a b n base d
  have hAll := hw.2
  simp only [selectorTraceSpace] at hAll
  exact hv.2.trans_le (hEnd.trans (by omega))

private theorem selectorOutputDestWithin {a b workLo workHi n base index : ℕ}
    (hi : index < a^(n+1)) (hw : SelectorWorkWithin a b workLo workHi (n+1) base) :
    let dst := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    workLo ≤ dst ∧ dst < workHi := by
  have hf := selectorTraceAddress_mem a b (n+1) base ⟨index,hi⟩
  exact ⟨hw.1.trans hf.1,hf.2.trans_le hw.2⟩

def selectorInterval (lo hi : ℕ) (x : ℕ) : Prop := lo ≤ x ∧ x < hi

def selectorTransformScratch (temp : ℤ) (lo hi : ℕ) (x : ℤ) : Prop :=
  x = temp ∨ (lo:ℤ) ≤ x ∧ x < hi

private theorem selectorFootprint_taskSafe {w a b workLo workHi inputLo inputHi : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (htemp : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi))
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    c.TaskSafe (selectorInterval inputLo inputHi) (selectorTransformScratch c.temp workLo workHi) task := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      refine ⟨Or.inr ⟨by exact_mod_cast hw.1.1,?_⟩,hw.2.1,?_⟩
      · have hh := hw.1.2
        simp [selectorTraceSpace] at hh
        exact_mod_cast hh
      · have hh := hw.2.2
        simpa [selectorInputLimit] using hh
    | succ => trivial
  | children => trivial
  | outputs n base index head tail =>
    intro hi
    have hd := selectorOutputDestWithin (b := b) hi hw
    have hDst : (workLo:ℤ) ≤ selectorTraceAddress a b (n+1) base ⟨index,hi⟩ ∧
        (selectorTraceAddress a b (n+1) base ⟨index,hi⟩:ℤ) < workHi :=
      ⟨by exact_mod_cast hd.1,by exact_mod_cast hd.2⟩
    refine ⟨hv.1,Or.inr hDst,fun h => htemp (h ▸ hDst),?_⟩
    intro d he
    have hs := selectorOutputSourceWithin hi hv.1 hv.2 hw d
    have hs' : (workLo:ℤ) ≤ (base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n:ℕ) ∧
        ((base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n:ℕ):ℤ) < workHi :=
      ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩
    exact htemp (he ▸ hs')

theorem selectorFootprint_safeFor {w a b workLo workHi inputLo inputHi : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (htemp : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi))
    (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    c.SafeFor weight (selectorInterval inputLo inputHi) (selectorTransformScratch c.temp workLo workHi) budget tasks := by
  induction budget generalizing tasks with
  | zero => trivial
  | succ n ih =>
    cases tasks with
    | nil => trivial
    | cons task rest =>
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      refine ⟨selectorFootprint_taskSafe c htemp task hv' hw',ih _ ?_ ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
        · exact hv q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact selectorTaskFootprint_step weight task hw' q hq
        · exact hw q (List.mem_cons_of_mem _ hq)


/-- Contiguous read and work ranges discharge the dynamic trace address
hypotheses. Input and coefficient cells are protected during setup. -/
structure SelectorTransformFootprint {w a b : ℕ} (c : SelectorGeneratorConfig w a b) where
  inputLo : ℕ
  inputHi : ℕ
  workLo : ℕ
  workHi : ℕ
  workLow : 12 ≤ workLo
  workEnd : (workHi:ℤ) ≤ c.records
  temporaryLow : 12 ≤ c.temp
  temporaryEnd : c.temp < c.records
  temporaryOutside : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi)
  zeroOutside : ¬selectorTransformScratch c.temp workLo workHi c.zero
  inputOutside : ∀ i, selectorInterval inputLo inputHi i →
    ¬selectorTransformScratch c.temp workLo workHi i
  coefficientOutside : ∀ i : Fin a, ∀ j : Fin b,
    ¬selectorTransformScratch c.temp workLo workHi (c.coefficient+i.val*b+j.val)
  inputCells : ∀ i, selectorInterval inputLo inputHi i → SelectorTransformDataCell c i
  coefficientCells : ∀ i : Fin a, ∀ j : Fin b,
    SelectorTransformDataCell c (c.coefficient+i.val*b+j.val)

namespace SelectorTransformFootprint

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

def readable (fp : SelectorTransformFootprint c) : ℕ → Prop :=
  selectorInterval fp.inputLo fp.inputHi

def scratch (fp : SelectorTransformFootprint c) : ℤ → Prop :=
  selectorTransformScratch c.temp fp.workLo fp.workHi

theorem arena (fp : SelectorTransformFootprint c) : c.RecordArena fp.readable fp.scratch where
  temp := Or.inl rfl
  zero := fp.zeroOutside
  input := fp.inputOutside
  coefficient := fp.coefficientOutside

private theorem task_record_fits (fp : SelectorTransformFootprint c)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack)
    (hrecord : c.records < (2:ℤ)^(w-1))
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) : r.Fits w ∧ r.dst < c.records := by
  let limit := (2:ℤ)^(w-1)
  have hstack := c.stackHigh
  have hWork (x : ℕ) (hl : fp.workLo ≤ x) (hh : x < fp.workHi) :
      12 ≤ (x:ℤ) ∧ (x:ℤ) < limit ∧ (x:ℤ) < c.records := by
    have hlo := fp.workLow
    have hend := fp.workEnd
    have hne : (x:ℤ) < fp.workHi := by exact_mod_cast hh
    have hl' : (fp.workLo:ℤ) ≤ x := by exact_mod_cast hl
    exact ⟨by exact_mod_cast (hlo.trans hl),by omega,by omega⟩
  have htemp : 12 ≤ c.temp ∧ c.temp < limit ∧ c.temp < c.records :=
    ⟨fp.temporaryLow,fp.temporaryEnd.trans hrecord,fp.temporaryEnd⟩
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have hr' : r = selectorLeafRecord base ib c.zero := by simpa [SelectorGeneratorConfig.emit] using hr
      subst r
      have hb : base < fp.workHi := by
        have h := hw.1.2
        simp [selectorTraceSpace] at h
        omega
      have hd := hWork base hw.1.1 hb
      have hread : fp.readable ib := ⟨hw.2.1,by simpa [selectorInputLimit] using hw.2.2⟩
      have hSrc := fp.inputCells ib hread
      change (12 ≤ (base:ℤ) ∧ (base:ℤ) < limit ∧ 12 ≤ (ib:ℤ) ∧ (ib:ℤ) < limit ∧
        12 ≤ c.zero ∧ c.zero < limit) ∧ (base:ℤ) < c.records
      exact ⟨⟨hd.1,hd.2.1,by have h := hSrc.1; omega,by have h := hSrc.2.1; omega,
        by omega,by omega⟩,hd.2.2⟩
    | succ => simp [SelectorGeneratorConfig.emit] at hr
  | children => simp [SelectorGeneratorConfig.emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
      have hDest := selectorOutputDestWithin (b := b) hi hw
      have hd := hWork dest hDest.1 hDest.2
      simp only [SelectorGeneratorConfig.emit,dif_pos hi,SelectorGeneratorConfig.dot,
        selectorPositionalDotRecords,List.mem_cons] at hr
      rcases hr with hr|hr
      · subst r
        exact ⟨⟨hd.1,hd.2.1,hd.1,hd.2.1,hd.1,hd.2.1⟩,hd.2.2⟩
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨j,rfl⟩,hr⟩ := hr
        have hh : head < a := hv.1
        have hSrc := selectorOutputSourceWithin hi hh hv.2 hw j
        have hs := hWork _ hSrc.1 hSrc.2
        have hc := fp.coefficientCells ⟨head,hh⟩ j
        have hc₁ : 12 ≤ c.coefficient+head*b+j.val := by have h := hc.1; exact le_trans (by decide) h
        have hc₂ : c.coefficient+head*b+j.val < limit := by
          have h : c.coefficient+head*b+j.val < c.stack := hc.2.1
          omega
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with hr|hr
        · subst r
          exact ⟨⟨htemp.1,htemp.2.1,hc₁,hc₂,hs.1,hs.2.1⟩,htemp.2.2⟩
        · subst r
          exact ⟨⟨hd.1,hd.2.1,hd.1,hd.2.1,htemp.1,htemp.2.1⟩,hd.2.2⟩
    · simp [SelectorGeneratorConfig.emit,hi] at hr

theorem emission_records_fit (fp : SelectorTransformFootprint c)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack) (hrecord : c.records < (2:ℤ)^(w-1))
    (weight : Fin a → Fin b → ℤ) (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task) :
    ∀ r ∈ selectorTraversalEmission weight c.emit budget tasks, r.Fits w ∧ r.dst < c.records := by
  induction budget generalizing tasks with
  | zero => simp [selectorTraversalEmission]
  | succ n ih =>
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      intro r hr
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      simp only [selectorTraversalEmission,List.mem_append] at hr
      rcases hr with hr|hr
      · exact fp.task_record_fits hzeroLo hzeroHi hrecord task hv' hw' r hr
      · apply ih _ ?_ ?_ r hr
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
          · exact hv q (List.mem_cons_of_mem _ hq)
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact selectorTaskFootprint_step weight task hw' q hq
          · exact hw q (List.mem_cons_of_mem _ hq)

end SelectorTransformFootprint


theorem SelectorTransformFootprint.initial_admissible {w a b : ℕ}
    {c : SelectorGeneratorConfig w a b} (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack) (hrecord : c.records < (2:ℤ)^(w-1))
    (hwork : fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi)
    (hinput : fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi) :
    c.SafeFor weight fp.readable fp.scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride) ∧
    (∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w ∧ r.dst < c.records) ∧
    (∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) := by
  let tasks := c.initialTasks base inputBase inputStride
  let budget := SelectorBuildTask.visitFuel a b c.depth
  have hv : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  have hf : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task := by
    intro task ht
    have he : task = .visit c.depth base inputBase inputStride := by
      simpa [tasks,SelectorGeneratorConfig.initialTasks] using ht
    subst task
    exact ⟨hwork,hinput⟩
  have hFit := fp.emission_records_fit hzeroLo hzeroHi hrecord weight budget tasks hv hf
  have hSafe := selectorFootprint_safeFor c weight fp.temporaryOutside budget tasks hv hf
  refine ⟨hSafe,hFit,?_⟩
  intro out
  let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
  have h := selectorTraceAddress_mem a b c.depth base (finFunctionFinEquiv out)
  have hd : fp.workLo ≤ dst := hwork.1.trans h.1
  have hd' : dst < fp.workHi := h.2.trans_le hwork.2
  refine ⟨fp.workLow.trans hd,?_⟩
  intro he
  apply fp.temporaryOutside
  have hl : (fp.workLo:ℤ) ≤ dst := by exact_mod_cast hd
  have hh : (dst:ℤ) < fp.workHi := by exact_mod_cast hd'
  exact he ▸ ⟨hl,hh⟩


/-- The initialized transform evaluator with safety discharged by the input
and workspace intervals. No dynamic record-list condition is needed. -/
theorem selectorTransformEvaluator_footprint {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (tableLayout : SelectorDepthTableLayout c)
    (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power)
    (hwork : fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi)
    (hinput : fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi)
    (hin : ∀ i, fp.readable i → m i = BitVec.ofInt w (input i))
    (hcoeff : ∀ i : Fin a, ∀ j : Fin b,
      m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) :
    let P := before ++ selectorTransformEvaluator before.length ++ after
    ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+265) next ∧
      ∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out) := by
  have hr : c.records < (2:ℤ)^(w-1) := by
    have hnonneg : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
    omega
  have hzs : c.zero < c.stack := by
    have h₁ := tableLayout.spaceStart
    have h₂ := tableLayout.offsetStart
    have h₃ := tableLayout.stackStart
    omega
  obtain ⟨hSafe,hrecord,hout⟩ := fp.initial_admissible weight base inputBase inputStride hzero.1 hzs hr hwork hinput
  exact selectorTransformEvaluator_continue c tableLayout weight before after m
    base inputBase inputStride t input fp.readable fp.scratch fp.arena hSafe args hreserve hzero
    fp.inputCells hin fp.coefficientCells hcoeff (fun r hr => (hrecord r hr).1)
    (fun r hr h => (not_le.mpr (hrecord r hr).2) h.1) hout


end APSPResearch

end

/-! ### merged from `SelectorTransformDescriptor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The ABI words stored in a descriptor, in increasing address order. -/
def SelectorGeneratorConfig.descriptor {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : List ℤ :=
  [c.temp,base,inputBase,inputStride,c.depth,c.stack,c.space,c.offset,b,c.coefficient,c.zero,a,c.power,c.records]

@[simp] theorem selectorDescriptor_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : (c.descriptor base inputBase inputStride).length = 14 := rfl

def selectorDescriptorRegisters : List ℤ := [44,42,39,35,34,33,32,31,21,19,18,17,16,5]

private theorem selectorDescriptorPop_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have h : x ≠ r ∧ x ∉ rs := by simpa using hn
    rw [selectorPopWordsState,ih _ _ h.2,Function.update_of_ne h.1,Function.update_of_ne hx]

private theorem selectorDescriptorPop_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 46 ∧ r ≠ 20) (hp : 46+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorDescriptorPop_frame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
      exact Function.update_self ..
    · rw [hlen] at hp
      change selectorPopWordsState mid (p-1) rs (rs.get j) = m _
      rw [ih mid (p-1) j hn'.2 hreg' (by omega)]
      have hj : (j.val:ℤ) < rs.length := by exact_mod_cast j.isLt
      have hv : mid (p-1-1-↑j.val) = m (p-1-1-↑j.val) := by
        simp only [mid,Function.update_of_ne (by omega : p-1-1-↑j.val ≠ r),
          Function.update_of_ne (by omega : p-1-1-↑j.val ≠ 20)]
      rw [hv]
      congr 1
      change p-1-1-(j.val:ℤ) = p-1-((j.val+1:ℕ):ℤ)
      push_cast
      omega

def selectorLoadDescriptor : List EndStatement.Instr :=
  .one 1 :: selectorStackPopWords selectorDescriptorRegisters

theorem selectorLoadDescriptor_length : selectorLoadDescriptor.length = 29 := by
  simp [selectorLoadDescriptor,selectorDescriptorRegisters]

/-- Load an immutable descriptor through its past-the-end pointer in cell
20. The fixed loader executes 29 instructions, then the transform can
reuse that cell for its own stack cursor. -/
theorem selectorLoadDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p : ℤ) (base inputBase inputStride t : ℕ)
    (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1)) (hptr : m 20 = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base inputBase inputStride)[i.val]) :
    let P := before ++ selectorLoadDescriptor ++ after
    ∃ next, EndStatement.exec P (t+29) before.length m = EndStatement.exec P t (before.length+29) next ∧
      SelectorInitArguments c next base inputBase inputStride ∧
      next 20 = BitVec.ofInt w p ∧
      ∀ x : ℤ, x ≠ 1 → x ≠ 20 → x ∉ selectorDescriptorRegisters → next x = m x := by
  let e := before.length
  let P := before ++ selectorLoadDescriptor ++ after
  let regs := selectorDescriptorRegisters
  let mid := Function.update m 1 (1:BitVec w)
  let pre := before ++ [EndStatement.Instr.one 1]
  let next := selectorPopWordsState mid (p+14) regs
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hFirst : EndStatement.exec P (t+29) e m = EndStatement.exec P (t+28) pre.length mid := by
    have hat : P.getD e .reject = .one 1 := by
      simp [P,e,selectorLoadDescriptor,List.append_assoc,List.getD]
    rw [show t+29 = (t+28)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+28) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show mid x = _ from Function.update_apply ..]
  have hregs (r : ℤ) (hr : r ∈ regs) : r < 46 ∧ r ≠ 20 ∧ r ≠ 1 := by
    simp [regs,selectorDescriptorRegisters] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hlen : regs.length = 14 := rfl
  have hnodup : regs.Nodup := by decide
  obtain ⟨he,hptr',hframe⟩ := selectorStackPopWords_continue pre after mid regs (p+14) t
    (by have h := c.wordWidth; omega) (by rw [hlen]; omega) hend
    ((Function.update_of_ne (by decide : (20:ℤ) ≠ 1) _ _).trans hptr) (Function.update_self ..)
    (fun r hr => (hregs r hr).2)
  have hSecond : EndStatement.exec P (t+28) pre.length mid = EndStatement.exec P t (e+29) next := by
    have hcode : pre ++ selectorStackPopWords regs ++ after = P := by
      simp [P,pre,regs,selectorLoadDescriptor,List.append_assoc]
    rw [hcode] at he
    simpa only [hlen,hpre,Nat.add_assoc,next] using he
  have hSlot (j : Fin regs.length) : next (regs.get j) =
      BitVec.ofInt w (c.descriptor base inputBase inputStride)[13-j.val] := by
    have hj : j.val < 14 := by exact j.isLt
    let i : Fin 14 := ⟨13-j.val,by omega⟩
    have he : p+14-1-(j.val:ℤ) = p+i.val := by
      have he' : (i.val:ℤ) = 13-j.val := Int.ofNat_sub (by omega)
      rw [he']
      omega
    have hx : p+(i.val:ℤ) ≠ 1 := by omega
    have hd := selectorDescriptorPop_data mid (p+14) regs j hnodup
      (fun r hr => ⟨(hregs r hr).1,(hregs r hr).2.1⟩) (by rw [hlen]; omega)
    rw [he,show mid (p+i.val) = m (p+i.val) from Function.update_of_ne hx _ _] at hd
    exact hd.trans (hdesc i)
  refine ⟨next,hFirst.trans hSecond,?_,?_,?_⟩
  · exact ⟨hSlot ⟨13,by rw [hlen]; decide⟩,hSlot ⟨12,by rw [hlen]; decide⟩,hSlot ⟨11,by rw [hlen]; decide⟩,hSlot ⟨10,by rw [hlen]; decide⟩,hSlot ⟨9,by rw [hlen]; decide⟩,hSlot ⟨8,by rw [hlen]; decide⟩,hSlot ⟨7,by rw [hlen]; decide⟩,hSlot ⟨6,by rw [hlen]; decide⟩,hSlot ⟨5,by rw [hlen]; decide⟩,
      hSlot ⟨4,by rw [hlen]; decide⟩,hSlot ⟨3,by rw [hlen]; decide⟩,hSlot ⟨2,by rw [hlen]; decide⟩,hSlot ⟨1,by rw [hlen]; decide⟩,hSlot ⟨0,by rw [hlen]; decide⟩⟩
  · simpa [hlen,next] using hptr'
  · intro x hx h20 hxr
    exact (hframe x h20 hxr).trans (Function.update_of_ne hx _ _)

/-- Descriptor words in increasing address order are the ID cursor, value
cursor, accumulator base, negative count, jump flag, and one. -/
def selectorScatterLoadRegisters : List ℤ := [19,15,14,12,11,10]

def selectorScatterLoadDescriptor : List EndStatement.Instr :=
  selectorStackPopWords selectorScatterLoadRegisters

theorem selectorScatterLoadDescriptor_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p ids values base : ℤ) (count t : ℕ) (hw : 0 < w)
    (hp : 46 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w (p+6)) (hone : m 1 = 1)
    (h0 : m p = BitVec.ofInt w ids) (h1 : m (p+1) = BitVec.ofInt w values)
    (h2 : m (p+2) = BitVec.ofInt w base) (h3 : m (p+3) = BitVec.ofInt w (-(count : ℤ)))
    (h4 : m (p+4) = BitVec.ofInt w (-1)) (h5 : m (p+5) = BitVec.ofInt w 1) :
    let P := before ++ selectorScatterLoadDescriptor ++ after
    ∃ next, EndStatement.exec P (t+12) before.length m =
      EndStatement.exec P t (before.length+12) next ∧
      next 10 = BitVec.ofInt w ids ∧ next 11 = BitVec.ofInt w values ∧
      next 12 = BitVec.ofInt w base ∧ next 14 = BitVec.ofInt w (-(count : ℤ)) ∧
      next 15 = BitVec.ofInt w (-1) ∧ next 19 = BitVec.ofInt w 1 ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z = m z := by
  let regs := selectorScatterLoadRegisters
  have hr (r : ℤ) (hm : r ∈ regs) : 0 ≤ r ∧ r < 46 ∧ r ≠ 20 := by
    simp [regs,selectorScatterLoadRegisters] at hm
    rcases hm with h|h|h|h|h|h <;> omega
  obtain ⟨he,_,hf⟩ := selectorStackPopWords_continue before after m regs (p+6) t
    hw (by change 21+6 ≤ p+6; omega) hend hptr hone (fun r hm => by
      simp [regs,selectorScatterLoadRegisters] at hm
      rcases hm with h|h|h|h|h|h <;> omega)
  have hSlot (j : Fin 6) :
      selectorPopWordsState m (p+6) regs (regs.get ⟨j.val,j.isLt⟩) =
        m (p+5-j.val) := by
    have hs := selectorDescriptorPop_data m (p+6) regs ⟨j.val,j.isLt⟩
      (by decide) (fun r h => (hr r h).2) (by change 46+6 ≤ p+6; omega)
    rw [show p+6-1 = p+5 by omega] at hs
    exact hs
  have hS0 := hSlot ⟨5,by decide⟩
  have hS1 := hSlot ⟨4,by decide⟩
  have hS2 := hSlot ⟨3,by decide⟩
  have hS3 := hSlot ⟨2,by decide⟩
  have hS4 := hSlot ⟨1,by decide⟩
  have hS5 := hSlot ⟨0,by decide⟩
  rw [show p+5-(5:ℕ) = p by omega,h0] at hS0
  rw [show p+5-(4:ℕ) = p+1 by omega,h1] at hS1
  rw [show p+5-(3:ℕ) = p+2 by omega,h2] at hS2
  rw [show p+5-(2:ℕ) = p+3 by omega,h3] at hS3
  rw [show p+5-(1:ℕ) = p+4 by omega,h4] at hS4
  rw [show p+5-(0:ℕ) = p+5 by omega,h5] at hS5
  exact ⟨_,he,hS0,hS1,hS2,hS3,hS4,hS5,fun z hz =>
    hf z (by omega) (fun hm => by have hh := hr z hm; omega)⟩

end APSPResearch

end

/-! ### merged from `SelectorTransformFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private def preservedEvaluatorInit : List SelectorRegisterOp :=
  [.add 0 44 2, .add 3 4 2, .add 2 45 2]

private theorem preservedEvaluatorInit_regs {w : ℕ} (m : ℤ → BitVec w) (hz : m 2 = 0) :
    let next := preservedEvaluatorInit.foldl SelectorRegisterOp.apply m
    next 0 = m 44 ∧ next 3 = m 4 ∧ next 2 = m 45 ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 2 → x ≠ 3 → next x = m x := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · intro x h0 h2 h3
    simp [preservedEvaluatorInit,SelectorRegisterOp.apply,h0,h2,h3]

theorem selectorPreparedEvaluator_continue_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (hSafe : c.SafeFor weight readable scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride))
    (hstack : SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride))
    (hregs : c.Registers m) (htab : c.Tables m) (hInput : c.RecordInputs readable input weight m)
    (hcursor : m 0 = BitVec.ofInt w c.records)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hxtra : 45 < c.stack) (hrstart : m 44 = BitVec.ofInt w c.records)
    (hrcount : m 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)))
    (hzd : 44 ≤ c.zero ∧ c.zero < c.stack)
    (hid : ∀ i, readable i → 44 ≤ (i:ℤ) ∧ (i:ℤ) < c.stack)
    (hcd : ∀ i : Fin a, ∀ j : Fin b,
      44 ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < c.stack)
    (hfit : ∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w)
    (hdisjoint : ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      ¬(c.records ≤ r.dst ∧ r.dst < c.records+6*((c.generatedRecords weight base inputBase inputStride).length:ℤ)))
    (hout : ∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) :
    let P := before ++ selectorPreparedEvaluator before.length ++ after
    let count := SelectorGeneratorConfig.recordCount a b c.depth
    let fuel := c.generatorFuel weight base inputBase inputStride+26*count+5
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+219) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, 44 ≤ x → (x : ℤ) < c.stack → (x : ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 44 ≤ x →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.temp → base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  let e := before.length
  let P := before ++ selectorPreparedEvaluator e ++ after
  let pre := before ++ selectorTraversalDriver e
  let pre' := pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr
  let post := selectorInterpreter (e+192) ++ after
  let rs := c.generatedRecords weight base inputBase inputStride
  let Count := SelectorGeneratorConfig.recordCount a b c.depth
  let gen := c.generatorFuel weight base inputBase inputStride
  let iters := 26*rs.length+2
  have hp : pre.length = e+189 := by simp [pre,e,selectorTraversalDriver_length]
  have hp' : pre'.length = e+192 := by simp [pre',hp,preservedEvaluatorInit,Nat.add_assoc]
  have hLen : rs.length = Count := c.generatedRecords_length weight base inputBase inputStride
  have hw := c.wordWidth
  have hlow := c.stackLow
  have hhigh := c.stackHigh
  obtain ⟨generated,he,hs,hframe⟩ :=
    c.generate weight before (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post)
      m base inputBase inputStride (t+iters+3) hstack hregs htab hcursor hreserve
  have hgen : EndStatement.exec P (t+iters+3+gen) e m =
      EndStatement.exec P (t+iters+3) pre.length generated := by
    have hcode : before ++ selectorTraversalDriver e ++
        (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post) = P := by
      change before ++ selectorTraversalDriver e ++
        (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post) =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [post,List.append_assoc]
    rw [hcode] at he
    simpa [pre,hp,e,gen,List.append_assoc] using he
  let ready := preservedEvaluatorInit.foldl SelectorRegisterOp.apply generated
  have hz : generated 2 = 0 := hs.registers 2 0 (by simp [SelectorGeneratorConfig.fixed])
  obtain ⟨h0,h3,h2,hf⟩ := preservedEvaluatorInit_regs generated hz
  have h0' : ready 0 = BitVec.ofInt w c.records := h0.trans ((hframe 44 (by decide) (Or.inl (by omega))).trans hrstart)
  have h2' : ready 2 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    rw [hLen]
    exact h2.trans ((hframe 45 (by decide) (Or.inl hxtra)).trans hrcount)
  have h1' : ready 1 = 1 := (hf 1 (by decide) (by decide) (by decide)).trans
    (hs.registers 1 1 (by simp [SelectorGeneratorConfig.fixed]))
  have h3' : (ready 3).toInt < 0 := by
    have hpos : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
    change ((preservedEvaluatorInit.foldl SelectorRegisterOp.apply generated) 3).toInt < 0
    rw [h3,hs.registers 4 (-1) (by simp [SelectorGeneratorConfig.fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hinit : EndStatement.exec P (t+iters+3) pre.length generated =
      EndStatement.exec P (t+iters) pre'.length ready := by
    have hcode : pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post = P := by
      change pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [pre,post,List.append_assoc]
    have hh := SelectorRegisterOp.run_continue pre post preservedEvaluatorInit generated (t+iters)
    rw [hcode] at hh
    simpa only [show preservedEvaluatorInit.length = 3 from rfl,ready, hp,hp'] using hh
  have hReadyFrame (x : ℤ) (hx : 44 ≤ x) (hs : x < c.stack) : ready x = m x :=
    (hf x (by omega) (by omega) (by omega)).trans (hframe x (Or.inr hx) (Or.inl hs))
  have hinput' : c.RecordInputs readable input weight ready := by
    exact ⟨(hReadyFrame _ hzd.1 hzd.2).trans hInput.zero,
      fun i hi => (hReadyFrame _ (hid i hi).1 (hid i hi).2).trans (hInput.input i hi),
      fun i j => (hReadyFrame _ (hcd i j).1 (hcd i j).2).trans (hInput.coefficient i j)⟩
  have hstream : selectorRecordsLoaded ready c.records rs := by
    intro i
    have haddr : 44 ≤ c.records+6*(i.val:ℤ) := by omega
    have h := hs.loaded i
    unfold SelectorRecord.Loaded at h ⊢
    rw [show ready (c.records+6*i.val) = generated (c.records+6*i.val) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+1) = generated (c.records+6*i.val+1) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+2) = generated (c.records+6*i.val+2) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+3) = generated (c.records+6*i.val+3) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+4) = generated (c.records+6*i.val+4) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+5) = generated (c.records+6*i.val+5) from
        hf _ (by omega) (by omega) (by omega)]
    exact h
  have hend : c.records+6*(rs.length:ℤ) < (2:ℤ)^(w-1) := by
    simpa [SelectorGeneratorConfig.cursor,SelectorGeneratorConfig.pending] using hs.reserve
  obtain ⟨hint,_,_,hfold⟩ := selectorInterpreter_continue pre' after rs ready c.records t
    (by omega) (by omega) hend h0' h1' h2' h3' hfit hstream hdisjoint
  let result := (selectorInterpreterTick^[rs.length]) ready
  have hint' : EndStatement.exec P (t+iters) pre'.length ready =
      EndStatement.exec P t (e+219) result := by
    have hcode : pre' ++ selectorInterpreter pre'.length ++ after = P := by
      rw [hp']
      change pre' ++ selectorInterpreter (e+192) ++ after =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [pre',pre,List.append_assoc]
    rw [hcode] at hint
    simpa only [iters,hp',result,Nat.add_assoc] using hint
  have hresult (x : ℕ) (hx : 12 ≤ x) (htemp : (x : ℤ) ≠ c.temp) :
      result x = BitVec.ofInt w (SelectorTraceOp.run input
        (selectorBuildSchedule weight c.depth base inputBase inputStride) (fun z : ℕ => (ready z).toInt) x) := by
    have hMem (y : ℕ) (_ : (y : ℤ) ≠ c.temp) : ready y = BitVec.ofInt w (ready y).toInt :=
      BitVec.ofInt_toInt.symm
    obtain ⟨_,hr⟩ := c.emission_sound input weight readable scratch hArena
      (SelectorBuildTask.visitFuel a b c.depth) (c.initialTasks base inputBase inputStride)
      hSafe ready (fun z : ℕ => (ready z).toInt) hinput' hMem
    exact (hfold x (Or.inr (by exact_mod_cast hx))).trans (hr x htemp)
  refine ⟨result,?_,?_,?_,?_,?_⟩
  · have hFuel : t+iters+3+gen = t+(gen+26*Count+5) := by
      dsimp only [iters]
      rw [hLen]
      omega
    rw [hFuel] at hgen
    exact hgen.trans (hinit.trans hint')
  · intro out
    let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
    have hlow' : 12 ≤ (dst:ℤ) := by exact_mod_cast (hout out).1
    have htemp := (hout out).2
    rw [hresult dst (hout out).1 htemp]
    exact congrArg (BitVec.ofInt w) (selectorBuildSchedule_run weight c.positive c.depth base
      inputBase inputStride input (fun z : ℕ => (ready z).toInt) out)
  · intro x hx hstack' htemp houtside
    rw [hresult x (by omega) htemp, selectorBuildSchedule_eq weight c.positive,
      selectorNumericTrace, selectorTraceCode_run_outside _ _ _ _ _ _ _ houtside, BitVec.ofInt_toInt]
    exact hReadyFrame _ (by exact_mod_cast hx) hstack'

  · intro x hx
    have hRecords (records : List SelectorRecord) (mem : ℤ → BitVec w)
        (hfit : ∀ r ∈ records, r.Fits w) : records.foldl SelectorRecord.apply mem x = mem x := by
      induction records generalizing mem with
      | nil => rfl
      | cons r rs ih =>
        have hDst := (hfit r List.mem_cons_self).1
        rw [List.foldl_cons, ih _ (fun r hr => hfit r (List.mem_cons_of_mem _ hr))]
        exact Function.update_of_ne (by omega) _ _
    exact (hfold x (Or.inl hx)).trans ((hRecords rs ready hfit).trans
      ((hf x (by omega) (by omega) (by omega)).trans (hframe x (Or.inl hx) (Or.inl (by omega)))))
  · intro x hx hcap htemp houtside
    rw [hresult x (by omega) htemp,selectorBuildSchedule_eq weight c.positive,
      selectorNumericTrace,selectorTraceCode_run_outside _ _ _ _ _ _ _ (Or.inr houtside),
      BitVec.ofInt_toInt]
    exact (hf x (by omega) (by omega) (by omega)).trans
      (hframe x (Or.inr (by omega)) (Or.inr hcap))

theorem selectorTransformEvaluator_continue_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (layout : SelectorDepthTableLayout c)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (hSafe : c.SafeFor weight readable scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride))
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power)
    (hid : ∀ i, readable i → SelectorTransformDataCell c i)
    (hin : ∀ i, readable i → m i = BitVec.ofInt w (input i))
    (hcd : ∀ i : Fin a, ∀ j : Fin b,
      SelectorTransformDataCell c (c.coefficient+i.val*b+j.val))
    (hcoeff : ∀ i : Fin a, ∀ j : Fin b,
      m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j))
    (hfit : ∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w)
    (hdisjoint : ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      ¬(c.records ≤ r.dst ∧ r.dst < c.records+6*((c.generatedRecords weight base inputBase inputStride).length:ℤ)))
    (hout : ∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) :
    let P := before ++ selectorTransformEvaluator before.length ++ after
    ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+265) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, SelectorTransformDataCell c x → (x : ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 46 ≤ x → c.offset+c.depth ≤ (x : ℤ) → c.stack+6 ≤ (x : ℤ) →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.zero → (x : ℤ) ≠ c.temp →
        base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  let e := before.length
  let P := before ++ selectorTransformEvaluator e ++ after
  let pre := before ++ selectorTransformInit e
  let post := selectorPreparedEvaluator (e+46) ++ after
  let remain := c.generatorFuel weight base inputBase inputStride+
    26*SelectorGeneratorConfig.recordCount a b c.depth+5
  have hpre : pre.length = e+46 := by simp [pre,e,selectorTransformInit_length]
  have hStackEnd := c.stackHigh
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStack := layout.stackStart
  have hzStack : c.zero < c.stack := by omega
  have hr : c.records < (2:ℤ)^(w-1) := by
    have hp : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
    omega
  obtain ⟨mid,hi,hStack',hRegs,hTables,hCursor,hBase,hCount,hZero,hFrame⟩ :=
    selectorTransformInit_continue c layout before post m base inputBase inputStride
      (t+remain) args (by omega) hzero
  have hcode : before ++ selectorTransformInit e ++ post = P := by
    simp [P,post,selectorTransformEvaluator,List.append_assoc]
  have hfirst : EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) e m =
      EndStatement.exec P (t+remain) pre.length mid := by
    have htime : t+remain+(15*c.depth+32) = t+selectorTransformFuel c weight base inputBase inputStride := by
      unfold remain selectorTransformFuel
      omega
    change EndStatement.exec (before ++ selectorTransformInit e ++ post) _ e m =
      EndStatement.exec (before ++ selectorTransformInit e ++ post) _ (e+46) mid at hi
    rw [hcode] at hi
    simpa only [hpre,htime] using hi
  have hread (i : ℕ) (hi : readable i) : mid i = BitVec.ofInt w (input i) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hid i hi
    exact (hFrame i (Or.inr h₁) h₃ (Or.inl h₂) h₄).trans (hin i hi)
  have hc (i : Fin a) (j : Fin b) : mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hcd i j
    exact (hFrame _ (Or.inr h₁) h₃ (Or.inl h₂) h₄).trans (hcoeff i j)
  have hInput : c.RecordInputs readable input weight mid := ⟨hZero,hread,hc⟩
  obtain ⟨next,he,ho,hEvalFrame,hNegEval,hEvalSuffix⟩ := selectorPreparedEvaluator_continue_frame c weight pre after mid
    base inputBase inputStride t input readable scratch hArena hSafe hStack' hRegs hTables hInput hCursor
    hreserve (by omega) hBase hCount ⟨by omega,hzStack⟩
    (fun i hi => ⟨by have h := (hid i hi).1; omega,(hid i hi).2.1⟩)
    (fun i j => ⟨by have h := (hcd i j).1; omega,(hcd i j).2.1⟩)
    hfit hdisjoint hout
  have hcode' : pre ++ selectorPreparedEvaluator pre.length ++ after = P := by
    rw [hpre]
    simp [P,pre,selectorTransformEvaluator,List.append_assoc]
  have hlast : EndStatement.exec P (t+remain) pre.length mid = EndStatement.exec P t (e+265) next := by
    rw [hcode'] at he
    simpa only [remain,hpre,Nat.add_assoc] using he
  refine ⟨next,hfirst.trans hlast,ho,?_,?_,?_⟩
  · intro x hdata htemp hregion
    obtain ⟨h46,hstack,hcols,hzero'⟩ := hdata
    exact (hEvalFrame x (by exact_mod_cast (show (44 : ℤ) ≤ x by omega)) hstack htemp hregion).trans
      (hFrame x (Or.inr h46) hcols (Or.inl hstack) hzero')
  · intro x hx
    exact (hNegEval x hx).trans (hFrame x (Or.inl hx) (Or.inl (by omega))
      (Or.inl (by omega)) (by omega))
  · intro x hlo hOffset hStack hCap hZero hTemp hWork
    exact (hEvalSuffix x (by omega) hCap hTemp hWork).trans
      (hFrame x (Or.inr (by omega)) (Or.inr hOffset) (Or.inr hStack) hZero)

end APSPResearch

end

/-! ### merged from `SelectorTransformFootprintFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem selectorTransformEvaluator_footprint_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (tableLayout : SelectorDepthTableLayout c)
    (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power)
    (hwork : fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi)
    (hinput : fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi)
    (hin : ∀ i, fp.readable i → m i = BitVec.ofInt w (input i))
    (hcoeff : ∀ i : Fin a, ∀ j : Fin b,
      m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) :
    let P := before ++ selectorTransformEvaluator before.length ++ after
    ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+265) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, SelectorTransformDataCell c x → (x:ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 46 ≤ x → c.offset+c.depth ≤ (x : ℤ) → c.stack+6 ≤ (x : ℤ) →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.zero → (x : ℤ) ≠ c.temp →
        base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  have hr : c.records < (2:ℤ)^(w-1) := by
    have hnonneg : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
    omega
  have hzs : c.zero < c.stack := by
    have h₁ := tableLayout.spaceStart
    have h₂ := tableLayout.offsetStart
    have h₃ := tableLayout.stackStart
    omega
  obtain ⟨hSafe,hrecord,hout⟩ := fp.initial_admissible weight base inputBase inputStride hzero.1 hzs hr hwork hinput
  exact selectorTransformEvaluator_continue_frame c tableLayout weight before after m
    base inputBase inputStride t input fp.readable fp.scratch fp.arena hSafe args hreserve hzero
    fp.inputCells hin fp.coefficientCells hcoeff (fun r hr => (hrecord r hr).1)
    (fun r hr h => (not_le.mpr (hrecord r hr).2) h.1) hout


end APSPResearch

end

/-! ### merged from `SelectorPointwiseRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! A fixed raw RAM loop for pointwise multiplication of contiguous arrays. -/

namespace APSPResearch

private def selectorPointwiseStep : List EndStatement.Instr :=
  [.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
   .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4]

/-- Registers 0, 1, and 2 point to left, right, and output. Register 3 is
the negative remaining length, register 4 is one, and register 7 is negative. -/
def selectorPointwiseRAM (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 3 (entry+2), .bltz 7 (entry+11)] ++ selectorPointwiseStep ++ [.bltz 7 entry]

@[simp] theorem selectorPointwiseRAM_length (entry : ℕ) :
    (selectorPointwiseRAM entry).length = 11 := rfl

private def selectorPointwiseNext {w : ℕ} (m : ℤ → BitVec w) (l r out : ℤ) : ℤ → BitVec w :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update m 6 (m r)) 5 (m l*m r)) out (m l*m r)) 0 (m 0+1)) 1 (m 1+1))
      2 (m 2+1)) 3 (m 3+1)

private theorem pointwiseUpdate {w : ℕ} (m : ℤ → BitVec w) (i : ℤ) (v : BitVec w) :
    (fun x => if x = i then v else m x) = Function.update m i v := by
  funext x
  rw [Function.update_apply]

set_option maxHeartbeats 1200000 in
private theorem selectorPointwiseRound {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (l r out : ℤ) (t : ℕ)
    (hl : (m 0).toInt = l) (hr : (m 1).toInt = r) (ho : (m 2).toInt = out)
    (_hL : 8 ≤ l) (hR : 8 ≤ r) (hO : 8 ≤ out)
    (hunit : m 4 = 1) (hcounter : (m 3).toInt < 0) (hjump : (m 7).toInt < 0) :
    let P := before ++ selectorPointwiseRAM before.length ++ after
    EndStatement.exec P (t+10) before.length m =
      EndStatement.exec P t before.length (selectorPointwiseNext m l r out) := by
  let e := before.length
  let P := before ++ selectorPointwiseRAM e ++ after
  have at₀ : P.getD e .reject = .bltz 3 (e+2) := by simp [P,e,selectorPointwiseRAM,List.getD,List.append_assoc]
  have lookup (j : ℕ) (hj : j < 11) :
      P.getD (e+j) .reject = (selectorPointwiseRAM e).getD j .reject := by
    have hEntry : before.length ≤ e+j := by omega
    have hStep : j < (selectorPointwiseRAM e).length := by simpa using hj
    simp only [P,List.getD,List.append_assoc,List.getElem?_append_right hEntry,
      show e+j-before.length=j by omega,List.getElem?_append_left (l₁ := selectorPointwiseRAM e) hStep]
  have a2 := lookup 2 (by decide)
  have a3 := lookup 3 (by decide)
  have a4 := lookup 4 (by decide)
  have a5 := lookup 5 (by decide)
  have a6 := lookup 6 (by decide)
  have a7 := lookup 7 (by decide)
  have a8 := lookup 8 (by decide)
  have a9 := lookup 9 (by decide)
  have a10 := lookup 10 (by decide)
  simp [selectorPointwiseRAM,selectorPointwiseStep,List.getD] at a2 a3 a4 a5 a6 a7 a8 a9 a10
  change EndStatement.exec P (t+9+1) e m = EndStatement.exec P t e (selectorPointwiseNext m l r out)
  rw [EndStatement.exec,at₀]
  simp only [if_pos hcounter]
  change EndStatement.exec P (t+8+1) (e+2) m = _
  rw [EndStatement.exec,show P.getD (e+2) .reject = .load 5 0 from a2]
  simp only [hl]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+7+1) (e+3) (Function.update m 5 (m l)) = _
  rw [EndStatement.exec,show P.getD (e+3) .reject = .load 6 1 from a3]
  have hr5 : r ≠ 5 := by omega
  simp only [Function.update_of_ne (by decide : (1 : ℤ) ≠ 5), hr, Function.update_of_ne hr5]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+6+1) (e+4)
    (Function.update (Function.update m 5 (m l)) 6 (m r)) = _
  rw [EndStatement.exec,show P.getD (e+4) .reject = .mul 5 5 6 from a4]
  simp only [Function.update_self, Function.update_of_ne (by decide : (5 : ℤ) ≠ 6)]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+5+1) (e+5)
    (Function.update (Function.update (Function.update m 5 (m l)) 6 (m r)) 5 (m l*m r)) = _
  rw [EndStatement.exec,show P.getD (e+5) .reject = .store 2 5 from a5]
  simp only [Function.update_self, Function.update_of_ne (by decide : (2 : ℤ) ≠ 5),
    Function.update_of_ne (by decide : (2 : ℤ) ≠ 6),ho]
  let data := Function.update
    (Function.update (Function.update (Function.update m 5 (m l)) 6 (m r)) 5 (m l*m r)) out (m l*m r)
  have hd (x : ℤ) (hx : x < 5) : data x = m x := by
    have h₅ : x ≠ 5 := by omega
    have h₆ : x ≠ 6 := by omega
    have ho' : x ≠ out := by omega
    simp [data,h₅,h₆,ho']
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+4+1) (e+6) data = _
  rw [EndStatement.exec,show P.getD (e+6) .reject = .add 0 0 4 from a6]
  simp only [hd 0 (by decide),hd 4 (by decide),hunit]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+3+1) (e+7) (Function.update data 0 (m 0+1)) = _
  rw [EndStatement.exec,show P.getD (e+7) .reject = .add 1 1 4 from a7]
  simp only [Function.update_of_ne (by decide : (1 : ℤ) ≠ 0),Function.update_of_ne (by decide : (4 : ℤ) ≠ 0),
    hd 1 (by decide),hd 4 (by decide),hunit]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+2+1) (e+8)
    (Function.update (Function.update data 0 (m 0+1)) 1 (m 1+1)) = _
  rw [EndStatement.exec,show P.getD (e+8) .reject = .add 2 2 4 from a8]
  simp only [Function.update_of_ne (by decide : (2 : ℤ) ≠ 1),Function.update_of_ne (by decide : (2 : ℤ) ≠ 0),
    Function.update_of_ne (by decide : (4 : ℤ) ≠ 1),Function.update_of_ne (by decide : (4 : ℤ) ≠ 0),
    hd 2 (by decide),hd 4 (by decide),hunit]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+1+1) (e+9)
    (Function.update (Function.update (Function.update data 0 (m 0+1)) 1 (m 1+1)) 2 (m 2+1)) = _
  rw [EndStatement.exec,show P.getD (e+9) .reject = .add 3 3 4 from a9]
  simp only [Function.update_of_ne (by decide : (3 : ℤ) ≠ 2),Function.update_of_ne (by decide : (3 : ℤ) ≠ 1),
    Function.update_of_ne (by decide : (3 : ℤ) ≠ 0),Function.update_of_ne (by decide : (4 : ℤ) ≠ 2),
    Function.update_of_ne (by decide : (4 : ℤ) ≠ 1),Function.update_of_ne (by decide : (4 : ℤ) ≠ 0),
    hd 3 (by decide),hd 4 (by decide),hunit]
  rw [pointwiseUpdate]
  change EndStatement.exec P (t+1) (e+10)
    (Function.update (Function.update (Function.update (Function.update data 0 (m 0+1)) 1 (m 1+1)) 2 (m 2+1)) 3 (m 3+1)) = _
  rw [EndStatement.exec,show P.getD (e+10) .reject = .bltz 7 e from a10]
  have h7 : (7 : ℤ) ≠ out := by omega
  simp only [Function.update_of_ne (by decide : (7 : ℤ) ≠ 3),
    Function.update_of_ne (by decide : (7 : ℤ) ≠ 2), Function.update_of_ne (by decide : (7 : ℤ) ≠ 1),
    Function.update_of_ne (by decide : (7 : ℤ) ≠ 0), data, Function.update_of_ne h7,
    Function.update_of_ne (by decide : (7 : ℤ) ≠ 5), Function.update_of_ne (by decide : (7 : ℤ) ≠ 6), if_pos hjump]
  congr 1
  funext x
  simp [selectorPointwiseNext,Function.update_apply]
  split_ifs <;> simp_all


/-- Execute the rank-product pass with modular word arithmetic. The end
pointers must fit because the last iteration increments them. -/
theorem selectorPointwiseRAM_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (l r out : ℤ) (n t : ℕ) (hw : 0 < w)
    (hl : m 0 = BitVec.ofInt w l) (hr : m 1 = BitVec.ofInt w r) (ho : m 2 = BitVec.ofInt w out)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hu : m 4 = 1) (hj : (m 7).toInt < 0)
    (hL : 8 ≤ l) (hR : 8 ≤ r) (hO : 8 ≤ out)
    (heL : l+n < (2 : ℤ)^(w-1)) (heR : r+n < (2 : ℤ)^(w-1)) (heO : out+n < (2 : ℤ)^(w-1))
    (hsL : l+n ≤ out ∨ out+n ≤ l) (hsR : r+n ≤ out ∨ out+n ≤ r) :
    let P := before ++ selectorPointwiseRAM before.length ++ after
    ∃ next, EndStatement.exec P (t+(10*n+2)) before.length m =
        EndStatement.exec P t (before.length+11) next ∧
      (∀ i : ℕ, i < n → next (out+i) = m (l+i)*m (r+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < out ∨ out+n ≤ x) → next x = m x := by
  induction n generalizing m l r out with
  | zero =>
    let e := before.length
    let P := before ++ selectorPointwiseRAM e ++ after
    have at₀ : P.getD e .reject = .bltz 3 (e+2) := by simp [P,e,selectorPointwiseRAM,List.getD,List.append_assoc]
    have at₁ : P.getD (e+1) .reject = .bltz 7 (e+11) := by
      simp [P,e,selectorPointwiseRAM,List.getD,List.append_assoc]
    have hn : ¬ (m 3).toInt < 0 := by simp [hc]
    refine ⟨m,?_,by simp,by simp⟩
    change EndStatement.exec P (t+1+1) e m = EndStatement.exec P t (e+11) m
    rw [EndStatement.exec,at₀]
    simp only [if_neg hn]
    rw [EndStatement.exec,at₁]
    simp only [if_pos hj]
  | succ n ih =>
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have hl' : (m 0).toInt = l := by rw [hl, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hr' : (m 1).toInt = r := by rw [hr, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have ho' : (m 2).toInt = out := by rw [ho, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hc' : (m 3).toInt < 0 := by rw [hc,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega
    let mid := selectorPointwiseNext m l r out
    have hmid (x : ℤ) (hx : x < 0 ∨ 8 ≤ x) : mid x = if x = out then m l*m r else m x := by
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      have h5 : x ≠ 5 := by omega
      have h6 : x ≠ 6 := by omega
      simp only [mid,selectorPointwiseNext,Function.update_of_ne h0,Function.update_of_ne h1,
        Function.update_of_ne h2,Function.update_of_ne h3,Function.update_apply,h5,h6,ite_false]
    have hml : mid 0 = BitVec.ofInt w (l+1) := by
      simp [mid,selectorPointwiseNext,hl,BitVec.ofInt_add]
    have hmr : mid 1 = BitVec.ofInt w (r+1) := by
      simp [mid,selectorPointwiseNext,hr,BitVec.ofInt_add]
    have hmo : mid 2 = BitVec.ofInt w (out+1) := by
      simp [mid,selectorPointwiseNext,ho,BitVec.ofInt_add]
    have hmc : mid 3 = BitVec.ofInt w (-(n : ℤ)) := by
      simp only [mid,selectorPointwiseNext,Function.update_self,hc]
      rw [← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_add]
      congr 1
      omega
    have h4 : (4 : ℤ) ≠ out := by omega
    have h7 : (7 : ℤ) ≠ out := by omega
    have hmu : mid 4 = 1 := by simp [mid,selectorPointwiseNext,h4,hu]
    have hmj : (mid 7).toInt < 0 := by simpa [mid,selectorPointwiseNext,h7] using hj
    obtain ⟨next,hrec,hout,hframe⟩ := ih mid (l+1) (r+1) (out+1) hml hmr hmo hmc hmu hmj
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨next,?_,?_,?_⟩
    · have hstep := selectorPointwiseRound before after m l r out (t+(10*n+2))
        hl' hr' ho' hL hR hO hu hc' hj
      rw [show t+(10*(n+1)+2) = t+(10*n+2)+10 by omega]
      exact hstep.trans hrec
    · intro i hi
      cases i with
      | zero =>
        simpa only [Nat.cast_zero,add_zero, hmid out (Or.inr hO),ite_true] using
          hframe out (Or.inr hO) (Or.inl (by omega))
      | succ i =>
        have h₁ := hout i (by omega)
        have lne : l+1+i ≠ out := by omega
        have rne : r+1+i ≠ out := by omega
        rw [hmid _ (by omega),hmid _ (by omega),if_neg lne,if_neg rne] at h₁
        simpa only [Nat.cast_succ,add_assoc,add_comm (1 : ℤ)] using h₁
    · intro x hx he
      have hne : x ≠ out := by omega
      exact (hframe x hx (by omega)).trans ((hmid x hx).trans (if_neg hne))


private def selectorPointwiseSetup (descriptor : ℤ) : List SelectorRegisterOp :=
  [.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6, .add 2 (descriptor+2) 6,
   .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6, .add 7 (descriptor+5) 6]

/-- A fixed-address descriptor stores the three pointers, negative rank size,
unit, and jump flag. It is read-only during a pointwise pass. -/
def selectorPointwiseFromDescriptor (entry : ℕ) (descriptor : ℤ) : List EndStatement.Instr :=
  (selectorPointwiseSetup descriptor).map SelectorRegisterOp.instr ++ selectorPointwiseRAM (entry+7)

@[simp] theorem selectorPointwiseFromDescriptor_length (entry : ℕ) (descriptor : ℤ) :
    (selectorPointwiseFromDescriptor entry descriptor).length = 18 := rfl

theorem selectorPointwiseFromDescriptor_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (descriptor l r out : ℤ) (n t : ℕ) (hw : 0 < w)
    (hdescriptor : 8 ≤ descriptor)
    (hl : m descriptor = BitVec.ofInt w l)
    (hr : m (descriptor+1) = BitVec.ofInt w r)
    (ho : m (descriptor+2) = BitVec.ofInt w out)
    (hc : m (descriptor+3) = BitVec.ofInt w (-(n : ℤ)))
    (hu : m (descriptor+4) = 1) (hj : (m (descriptor+5)).toInt < 0)
    (hL : 8 ≤ l) (hR : 8 ≤ r) (hO : 8 ≤ out)
    (heL : l+n < (2 : ℤ)^(w-1)) (heR : r+n < (2 : ℤ)^(w-1)) (heO : out+n < (2 : ℤ)^(w-1))
    (hsL : l+n ≤ out ∨ out+n ≤ l) (hsR : r+n ≤ out ∨ out+n ≤ r) :
    let P := before ++ selectorPointwiseFromDescriptor before.length descriptor ++ after
    ∃ next, EndStatement.exec P (t+(10*n+9)) before.length m =
        EndStatement.exec P t (before.length+18) next ∧
      (∀ i : ℕ, i < n → next (out+i) = m (l+i)*m (r+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < out ∨ out+n ≤ x) → next x = m x := by
  let pre := before ++ (selectorPointwiseSetup descriptor).map SelectorRegisterOp.instr
  let P := before ++ selectorPointwiseFromDescriptor before.length descriptor ++ after
  let mid := (selectorPointwiseSetup descriptor).foldl SelectorRegisterOp.apply m
  have hpre : pre.length = before.length+7 := by simp [pre,selectorPointwiseSetup]
  have hr₁ : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, q < 8 → descriptor+k ≠ q := by
    intro k hk q hq; omega
  have ha (q : ℤ) (hq : q < 0 ∨ 8 ≤ q) : mid q = m q := by
    have hne (i : ℤ) (hi : 0 ≤ i) (hi' : i < 8) : q ≠ i := by omega
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hne]
  have hm₀ : mid 0 = BitVec.ofInt w l := by
    have hne : descriptor ≠ 6 := by omega
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁,hl,hne]
  have hm₁ : mid 1 = BitVec.ofInt w r := by
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁,hr]
  have hm₂ : mid 2 = BitVec.ofInt w out := by
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁,ho]
  have hm₃ : mid 3 = BitVec.ofInt w (-(n : ℤ)) := by
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁,hc]
  have hm₄ : mid 4 = 1 := by
    simp [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁,hu]
  have hm₇ : (mid 7).toInt < 0 := by
    simpa [mid,selectorPointwiseSetup,SelectorRegisterOp.apply,hr₁] using hj
  have hc₀ : before ++ List.map SelectorRegisterOp.instr (selectorPointwiseSetup descriptor) ++
      (selectorPointwiseRAM (before.length+7) ++ after) = P := by
    simp [P,selectorPointwiseFromDescriptor,List.append_assoc]
  have hc₁ : pre ++ selectorPointwiseRAM pre.length ++ after = P := by
    rw [hpre]
    simpa only [pre,List.append_assoc] using hc₀
  have hsetup := SelectorRegisterOp.run_continue before (selectorPointwiseRAM (before.length+7) ++ after)
    (selectorPointwiseSetup descriptor) m (t+(10*n+2))
  rw [hc₀] at hsetup
  obtain ⟨next,he,hproducts,hframe⟩ := selectorPointwiseRAM_continue pre after mid l r out n t hw
    hm₀ hm₁ hm₂ hm₃ hm₄ hm₇ hL hR hO heL heR heO hsL hsR
  rw [hc₁,hpre] at he
  refine ⟨next,?_,?_,?_⟩
  · have hh : t+(10*n+2)+(selectorPointwiseSetup descriptor).length = t+(10*n+9) := by
      simp [selectorPointwiseSetup]; omega
    rw [hh] at hsetup
    simpa [P,pre,hpre,selectorPointwiseSetup,Nat.add_assoc,List.append_assoc] using hsetup.trans he
  · intro i hi
    exact (hproducts i hi).trans (by rw [ha _ (by omega),ha _ (by omega)])
  · intro x hx houtside
    exact (hframe x hx houtside).trans (ha x hx)

end APSPResearch

end

/-! ### merged from `WordDot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Two instructions perform a multiply-add and resume at the next
instruction with the remaining fuel. -/
theorem wordDotStep_continue {w : ℕ} (P : List EndStatement.Instr) (pc t : ℕ)
    (acc left right scratch : ℤ) (m : ℤ → BitVec w)
    (hacc : acc ≠ scratch)
    (hmul : P.getD pc .reject = .mul scratch left right)
    (hadd : P.getD (pc+1) .reject = .add acc acc scratch) :
    EndStatement.exec P (t+2) pc m =
      EndStatement.exec P t (pc+2) (fun x =>
        if x = acc then m acc + m left * m right
        else if x = scratch then m left * m right else m x) := by
  rw [show t+2 = (t+1)+1 by omega]
  simp only [EndStatement.exec, hmul, hadd, hacc, ite_false, ite_true]

/-- Straight-line blocks for a fixed list of factor addresses. -/
def wordDotCode (acc scratch : ℤ) : List (ℤ × ℤ) → List EndStatement.Instr
  | [] => []
  | (left, right) :: rest =>
    .mul scratch left right :: .add acc acc scratch :: wordDotCode acc scratch rest

/-- The unrolled dot product consumes two instructions per pair and then
resumes the program with the resulting memory. -/
theorem wordDotCode_continue {w : ℕ} (before suffix : List EndStatement.Instr)
    (t : ℕ) (acc scratch : ℤ) (hacc : acc ≠ scratch)
    (pairs : List (ℤ × ℤ)) (m : ℤ → BitVec w) :
    let P := before ++ wordDotCode acc scratch pairs ++ suffix
    EndStatement.exec P (t + 2*pairs.length) before.length m =
      EndStatement.exec P t (before.length + 2*pairs.length)
        (pairs.foldl (fun mem p x =>
          if x = acc then mem acc + mem p.1 * mem p.2
          else if x = scratch then mem p.1 * mem p.2 else mem x) m) := by
  induction pairs generalizing before m with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨left,right⟩ := p
    dsimp only [wordDotCode, List.length_cons, List.foldl_cons]
    rw [show t + 2 * (rest.length + 1) = (t + 2 * rest.length) + 2 by omega]
    rw [wordDotStep_continue _ _ _ acc left right scratch m hacc]
    · have hh := ih (before ++ [.mul scratch left right, .add acc acc scratch])
        (fun x => if x = acc then m acc + m left * m right
          else if x = scratch then m left * m right else m x)
      rw [show 2 * (rest.length + 1) = 2 + 2 * rest.length by omega]
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
    · simp [List.append_assoc, List.getD]
    · simp [List.append_assoc, List.getD]

/-- With disjoint work cells, the memory fold reads every factor from
the original input and agrees with the usual accumulator fold. -/
theorem wordDotMemory_acc {w : ℕ} (acc scratch : ℤ)
    (pairs : List (ℤ × ℤ)) (m : ℤ → BitVec w)
    (h : ∀ p ∈ pairs, p.1 ≠ acc ∧ p.1 ≠ scratch ∧ p.2 ≠ acc ∧ p.2 ≠ scratch) :
    (pairs.foldl (fun mem p x =>
      if x = acc then mem acc + mem p.1 * mem p.2
      else if x = scratch then mem p.1 * mem p.2 else mem x) m) acc =
      pairs.foldl (fun total p => total + m p.1 * m p.2) (m acc) := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rest ih =>
    let m' := fun x => if x = acc then m acc + m p.1 * m p.2
      else if x = scratch then m p.1 * m p.2 else m x
    rw [List.foldl_cons, List.foldl_cons]
    have hstart : m' acc = m acc + m p.1 * m p.2 := by simp [m']
    conv_rhs => rw [← hstart]
    change (rest.foldl (fun mem q x =>
      if x = acc then mem acc + mem q.1 * mem q.2
      else if x = scratch then mem q.1 * mem q.2 else mem x) m') acc = _
    rw [ih m' (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have heq (q) (hq : q ∈ rest) : m' q.1 * m' q.2 = m q.1 * m q.2 := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h q (List.mem_cons_of_mem _ hq)
      simp [m', h₁, h₂, h₃, h₄]
    suffices ∀ total : BitVec w,
        rest.foldl (fun s q => s + m' q.1 * m' q.2) total =
          rest.foldl (fun s q => s + m q.1 * m q.2) total from this _
    clear ih h
    induction rest with
    | nil => intro; rfl
    | cons q qs ih =>
      intro total
      simp only [List.foldl_cons]
      rw [heq q (by simp)]
      exact ih (fun r hr => heq r (List.mem_cons_of_mem _ hr)) _

/-- Cells zero, one and two hold the accumulator and factors. Cell three
is scratch. -/
def wordDotStep : List EndStatement.Instr :=
  [.mul 3 1 2, .add 0 0 3, .accept]

theorem wordDotStep_exec {w : ℕ} (m : ℤ → BitVec w) :
    EndStatement.exec wordDotStep 3 0 m =
      some (true, fun x => if x = 0 then m 0 + m 1 * m 2
        else if x = 3 then m 1 * m 2 else m x) := by
  rw [show (3 : ℕ) = 1 + 2 by decide]
  rw [wordDotStep_continue wordDotStep 0 1 0 1 2 3 m
    (by decide) rfl rfl]
  rfl

theorem wordDotStep_exec_signed (C n U : ℕ) (acc a b : ℤ)
    (h : (acc + a*b).natAbs ≤ C^n * U) :
    let w := ((Nat.log 2 C).succ * n + (Nat.log 2 U).succ).succ
    let m := EndStatement.loadWords w [acc, a, b]
    ∃ m', EndStatement.exec wordDotStep 3 0 m = some (true, m') ∧
      (m' 0).toInt = acc + a*b := by
  dsimp only
  rw [wordDotStep_exec]
  refine ⟨_, rfl, ?_⟩
  change (BitVec.ofInt _ acc + BitVec.ofInt _ a * BitVec.ofInt _ b).toInt = _
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  exact alignedTensorGrowth_signed_word C n U _ h

/-- A fixed loop over two contiguous arrays. Cells 1 and 2 hold signed
addresses, cell 3 starts at minus the length, and cell 4 holds minus one.
Cell 0 holds the accumulator, and cells 5 and 6 are scratch. -/
def wordDotLoop : List EndStatement.Instr :=
  [.bltz 3 2, .accept, .load 5 1, .load 6 2, .mul 5 5 6,
    .add 0 0 5, .sub 1 1 4, .sub 2 2 4, .sub 3 3 4, .bltz 4 0]

def wordDotLoopNext {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  let a := m (m 1).toInt
  let b := m (m 2).toInt
  fun x => if x = 3 then m 3 - m 4 else if x = 2 then m 2 - m 4
    else if x = 1 then m 1 - m 4 else if x = 0 then m 0 + a*b
    else if x = 5 then a*b else if x = 6 then b else m x

theorem wordDotLoop_step {w : ℕ} (m : ℤ → BitVec w) (t : ℕ)
    (hc : (m 3).toInt < 0) (hj : (m 4).toInt < 0)
    (haddr : (m 2).toInt ≠ 5) :
    EndStatement.exec wordDotLoop (t+9) 0 m =
      EndStatement.exec wordDotLoop t 0 (wordDotLoopNext m) := by
  simp only [EndStatement.exec, wordDotLoop, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, hc, ite_true]
  norm_num [wordDotLoopNext, hj, haddr]
  congr 1
  funext x
  by_cases h : x = 5 <;> simp [h]

theorem wordDotLoop_stop {w : ℕ} (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 3).toInt) :
    EndStatement.exec wordDotLoop (t+2) 0 m = some (true, m) := by
  simp [wordDotLoop, EndStatement.exec, not_lt.mpr hc]

/-- Each iteration contributes nine steps, followed by a two-step exit. -/
theorem wordDotLoop_exec {w : ℕ} (m : ℤ → BitVec w) (n : ℕ)
    (hstep : ∀ i < n, let s := (wordDotLoopNext^[i]) m
      (s 3).toInt < 0 ∧ (s 4).toInt < 0 ∧ (s 2).toInt ≠ 5)
    (hstop : 0 ≤ (((wordDotLoopNext^[n]) m) 3).toInt) :
    EndStatement.exec wordDotLoop (9*n+2) 0 m =
      some (true, (wordDotLoopNext^[n]) m) := by
  induction n generalizing m with
  | zero => exact wordDotLoop_stop m 0 hstop
  | succ n ih =>
    obtain ⟨hc,hj,ha⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show 9 * (n+1) + 2 = (9*n+2)+9 by omega,
      wordDotLoop_step m _ hc hj ha, Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

theorem wordDotLoop_registers {w : ℕ} (m : ℤ → BitVec w)
    (a b : ℤ) (n i : ℕ)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1)) :
    let s := (wordDotLoopNext^[i]) m
    s 1 = BitVec.ofInt w (a+i) ∧ s 2 = BitVec.ofInt w (b+i) ∧
    s 3 = BitVec.ofInt w ((i : ℤ)-n) ∧ s 4 = BitVec.ofInt w (-1) := by
  induction i with
  | zero => simpa using And.intro ha (And.intro hb (And.intro hc hj))
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [Function.iterate_succ_apply']
    have hinc (x : ℤ) : BitVec.ofInt w x - BitVec.ofInt w (-1) =
        BitVec.ofInt w (x+1) := by
      rw [BitVec.sub_eq_add_neg, BitVec.ofInt_neg, BitVec.neg_neg, ← BitVec.ofInt_add]
    have hcounter : (i : ℤ) - n + 1 = ((i : ℤ) + 1) - n := by ring
    norm_num [wordDotLoopNext, h₁, h₂, h₃, h₄, hinc, Nat.cast_succ, hcounter, add_assoc]

/-- Endpoint bounds suffice to ensure the counters and right-hand load
addresses retain their meaning throughout the fixed RAM program. -/
theorem wordDotLoop_guards {w : ℕ} (m : ℤ → BitVec w)
    (a b : ℤ) (n : ℕ) (hw : 0 < w)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1))
    (hb₀ : 5 < b) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    (∀ i < n, let s := (wordDotLoopNext^[i]) m
      (s 3).toInt < 0 ∧ (s 4).toInt < 0 ∧ (s 2).toInt ≠ 5) ∧
      (let s := (wordDotLoopNext^[n]) m
       0 ≤ (s 3).toInt ∧ (s 4).toInt < 0) := by
  have hp : (0 : ℤ) < 2^(w-1) := by positivity
  constructor
  · intro i hi
    obtain ⟨_,h₂,h₃,h₄⟩ := wordDotLoop_registers m a b n i ha hb hc hj
    have hi' : (i : ℤ) < n := by exact_mod_cast hi
    dsimp only
    rw [h₂, h₃, h₄]
    rw [BitVec.toInt_ofInt_eq_self hw
        (by have := hn; omega : -(2 : ℤ)^(w-1) ≤ (i : ℤ)-n)
        (by omega), BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ -1)
        (by omega), BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ b+i)
        (by omega)]
    omega
  · obtain ⟨_,_,h₃,h₄⟩ := wordDotLoop_registers m a b n n ha hb hc hj
    dsimp only
    rw [h₃, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hp,
      h₄, BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ -1) (by omega)]
    omega

theorem wordDotLoop_exec_initialized {w : ℕ} (m : ℤ → BitVec w)
    (a b : ℤ) (n : ℕ) (hw : 0 < w)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1))
    (hb₀ : 5 < b) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    EndStatement.exec wordDotLoop (9*n+2) 0 m =
      some (true, (wordDotLoopNext^[n]) m) := by
  obtain ⟨hstep,hstop⟩ := wordDotLoop_guards m a b n hw ha hb hc hj hb₀ hb₁ hn
  exact wordDotLoop_exec m n hstep hstop.1

theorem wordDotLoop_preserves {w : ℕ} (m : ℤ → BitVec w)
    (i : ℕ) (x : ℤ) (hx : 7 ≤ x) :
    (wordDotLoopNext^[i]) m x = m x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simpa [wordDotLoopNext, show x ≠ 0 by omega, show x ≠ 1 by omega,
      show x ≠ 2 by omega, show x ≠ 3 by omega, show x ≠ 5 by omega,
      show x ≠ 6 by omega] using ih

/-- The fixed RAM loop returns the integer dot product encoded as a word.
Both arrays start beyond the work cells, and their addresses fit signed words. -/
theorem wordDotLoop_acc {w : ℕ} (m : ℤ → BitVec w)
    (a b initial : ℤ) (n : ℕ) (hw : 0 < w) (input : ℤ → ℤ)
    (hinit : m 0 = BitVec.ofInt w initial)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1))
    (ha₀ : 7 ≤ a) (hb₀ : 7 ≤ b)
    (ha₁ : a+n < (2 : ℤ)^(w-1)) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hm : ∀ x, 7 ≤ x → m x = BitVec.ofInt w (input x)) :
    (wordDotLoopNext^[n]) m 0 = BitVec.ofInt w
        (initial + ∑ j ∈ Finset.range n, input (a+j) * input (b+j)) := by
  have hp : (0 : ℤ) < 2^(w-1) := by positivity
  suffices ∀ i ≤ n, (wordDotLoopNext^[i]) m 0 = BitVec.ofInt w
      (initial + ∑ j ∈ Finset.range i, input (a+j) * input (b+j)) from this n le_rfl
  intro i hi
  induction i with
  | zero => simpa using hinit
  | succ i ih =>
    obtain ⟨h₁,h₂,_,_⟩ := wordDotLoop_registers m a b n i ha hb hc hj
    have hi' : (i : ℤ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    rw [Function.iterate_succ_apply']
    simp only [wordDotLoopNext, Int.reduceEq, ite_false, ite_true, h₁, h₂]
    rw [BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ a+i) (by omega),
      BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ b+i) (by omega),
      wordDotLoop_preserves m i (a+i) (by omega),
      wordDotLoop_preserves m i (b+i) (by omega),
      hm (a+i) (by omega), hm (b+i) (by omega), ih (by omega),
      ← BitVec.ofInt_mul, ← BitVec.ofInt_add, Finset.sum_range_succ, add_assoc]

theorem wordDotLoop_exec_dot {w : ℕ} (m : ℤ → BitVec w)
    (a b initial : ℤ) (n : ℕ) (hw : 0 < w) (input : ℤ → ℤ)
    (hinit : m 0 = BitVec.ofInt w initial)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1))
    (ha₀ : 7 ≤ a) (hb₀ : 7 ≤ b)
    (ha₁ : a+n < (2 : ℤ)^(w-1)) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hm : ∀ x, 7 ≤ x → m x = BitVec.ofInt w (input x)) :
    ∃ result, EndStatement.exec wordDotLoop (9*n+2) 0 m = some (true,result) ∧
      result 0 = BitVec.ofInt w
        (initial + ∑ j ∈ Finset.range n, input (a+j) * input (b+j)) :=
  ⟨_, wordDotLoop_exec_initialized m a b n hw ha hb hc hj (by omega) hb₁ hn,
    wordDotLoop_acc m a b initial n hw input hinit ha hb hc hj ha₀ hb₀ ha₁ hb₁ hm⟩

/-- Relocate the loop and use a jump to the following block at exit. -/
def wordDotLoopBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 3 (entry+2), .bltz 4 (entry+10), .load 5 1, .load 6 2, .mul 5 5 6,
    .add 0 0 5, .sub 1 1 4, .sub 2 2 4, .sub 3 3 4, .bltz 4 entry]

theorem wordDotLoopBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDotLoopNext^[i]) m
      (s 3).toInt < 0 ∧ (s 4).toInt < 0 ∧ (s 2).toInt ≠ 5)
    (hstop : let s := (wordDotLoopNext^[n]) m
      0 ≤ (s 3).toInt ∧ (s 4).toInt < 0) :
    let P := before ++ wordDotLoopBlock before.length ++ after
    EndStatement.exec P (t + (9*n+2)) before.length m =
      EndStatement.exec P t (before.length+10) ((wordDotLoopNext^[n]) m) := by
  let e := before.length
  let P := before ++ wordDotLoopBlock e ++ after
  have lookup (i : ℕ) (hi : i < 10) :
      P.getD (e+i) .reject = (wordDotLoopBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDotLoopBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+10) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 3 (e+2) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 4 (e+10) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .load 5 1 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .load 6 2 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .mul 5 5 6 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .add 0 0 5 := lookup 5 (by decide)
  have l6 : P.getD (e+6) .reject = .sub 1 1 4 := lookup 6 (by decide)
  have l7 : P.getD (e+7) .reject = .sub 2 2 4 := lookup 7 (by decide)
  have l8 : P.getD (e+8) .reject = .sub 3 3 4 := lookup 8 (by decide)
  have l9 : P.getD (e+9) .reject = .bltz 4 e := lookup 9 (by decide)
  have step (s : ℤ → BitVec w) (fuel : ℕ)
      (hc : (s 3).toInt < 0) (hj : (s 4).toInt < 0) (ha : (s 2).toInt ≠ 5) :
      EndStatement.exec P (fuel+9) e s =
        EndStatement.exec P fuel e (wordDotLoopNext s) := by
    simp only [EndStatement.exec, l0, l2, l3, l4, l5, l6, l7, l8, l9, hc, ite_true]
    norm_num [wordDotLoopNext, hj, ha]
    congr 1
    funext x
    by_cases h : x = 5 <;> simp [h]
  induction n generalizing m with
  | zero =>
    obtain ⟨hc,hj⟩ := hstop
    simp only [Function.iterate_zero_apply] at hc hj
    simp only [Function.iterate_zero_apply, EndStatement.exec, l0, l1,
      not_lt.mpr hc, ite_false, hj, ite_true]
  | succ n ih =>
    obtain ⟨hc,hj,ha⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t + (9*(n+1)+2) = (t+(9*n+2))+9 by omega,
      step m _ hc hj ha, Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

theorem wordDotLoopBlock_continue_dot {w : ℕ} (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (a b initial : ℤ) (n : ℕ) (hw : 0 < w) (input : ℤ → ℤ)
    (hinit : m 0 = BitVec.ofInt w initial)
    (ha : m 1 = BitVec.ofInt w a) (hb : m 2 = BitVec.ofInt w b)
    (hc : m 3 = BitVec.ofInt w (-(n : ℤ))) (hj : m 4 = BitVec.ofInt w (-1))
    (ha₀ : 7 ≤ a) (hb₀ : 7 ≤ b)
    (ha₁ : a+n < (2 : ℤ)^(w-1)) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hm : ∀ x, 7 ≤ x → m x = BitVec.ofInt w (input x)) :
    let P := before ++ wordDotLoopBlock before.length ++ after
    ∃ result,
      EndStatement.exec P (t + (9*n+2)) before.length m =
        EndStatement.exec P t (before.length+10) result ∧
      result 0 = BitVec.ofInt w
        (initial + ∑ j ∈ Finset.range n, input (a+j) * input (b+j)) ∧
      (∀ x, 7 ≤ x → result x = m x) := by
  obtain ⟨hstep,hstop⟩ := wordDotLoop_guards m a b n hw ha hb hc hj (by omega) hb₁ hn
  exact ⟨_, wordDotLoopBlock_continue before after m n t hstep hstop,
    wordDotLoop_acc m a b initial n hw input hinit ha hb hc hj ha₀ hb₀ ha₁ hb₁ hm,
    wordDotLoop_preserves m n⟩

/-- Load a pair of array pointers and a length from caller-owned cells.
The first accumulator value is zero. -/
def wordDotSetup (left right count : ℤ) : List EndStatement.Instr :=
  [.sub 0 0 0, .add 1 left 0, .add 2 right 0, .sub 3 0 count, .one 4, .sub 4 0 4]

theorem wordDotSetup_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) (left right count : ℤ)
    (hl : 7 ≤ left) (hr : 7 ≤ right) (hc : 7 ≤ count) :
    let P := before ++ wordDotSetup left right count ++ after
    let result := fun x => if x = 4 then BitVec.ofInt w (-1)
      else if x = 3 then -(m count) else if x = 2 then m right
      else if x = 1 then m left else if x = 0 then 0 else m x
    EndStatement.exec P (t+6) before.length m =
      EndStatement.exec P t (before.length+6) result := by
  let e := before.length
  let P := before ++ wordDotSetup left right count ++ after
  have lookup (i : ℕ) (hi : i < 6) :
      P.getD (e+i) .reject = (wordDotSetup left right count).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDotSetup] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t _ _
  clear_value P
  have l0 : P.getD e .reject = .sub 0 0 0 := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .add 1 left 0 := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .add 2 right 0 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .sub 3 0 count := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .one 4 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .sub 4 0 4 := lookup 5 (by decide)
  simp only [EndStatement.exec, l0, l1, l2, l3, l4, l5]
  norm_num [show left ≠ 0 by omega, show right ≠ 0 by omega,
    show right ≠ 1 by omega, show count ≠ 0 by omega,
    show count ≠ 1 by omega, show count ≠ 2 by omega]
  congr 1
  funext x
  by_cases hx : x = 4 <;> simp [hx, BitVec.ofInt_neg]

/-- Store a completed accumulator at the runtime address held in a
descriptor cell and continue after one instruction. -/
theorem wordDotStore_continue {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (descriptor destination : ℤ)
    (hi : P.getD pc .reject = .store descriptor 0)
    (hd : (m descriptor).toInt = destination) :
    EndStatement.exec P (t+1) pc m =
      EndStatement.exec P t (pc+1)
        (fun x => if x = destination then m 0 else m x) := by
  simp only [EndStatement.exec, hi, hd]

/-- One complete dot product from caller descriptors to a runtime
destination. Its code size is independent of the vector length. -/
def wordDotCall (entry : ℕ) (left right count output : ℤ) : List EndStatement.Instr :=
  wordDotSetup left right count ++ wordDotLoopBlock (entry+6) ++ [.store output 0]

theorem wordDotCall_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) (left right count output destination : ℤ)
    (a b : ℤ) (n : ℕ) (hw : 0 < w) (input : ℤ → ℤ)
    (hl : 7 ≤ left) (hr : 7 ≤ right) (hc : 7 ≤ count) (ho : 7 ≤ output)
    (hma : m left = BitVec.ofInt w a) (hmb : m right = BitVec.ofInt w b)
    (hmn : m count = BitVec.ofInt w n) (hmd : (m output).toInt = destination)
    (ha₀ : 7 ≤ a) (hb₀ : 7 ≤ b)
    (ha₁ : a+n < (2 : ℤ)^(w-1)) (hb₁ : b+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (hm : ∀ x, 7 ≤ x → m x = BitVec.ofInt w (input x)) :
    let P := before ++ wordDotCall before.length left right count output ++ after
    ∃ result,
      EndStatement.exec P (t + (9*n+9)) before.length m =
        EndStatement.exec P t (before.length+17) result ∧
      result destination = BitVec.ofInt w (∑ j ∈ Finset.range n, input (a+j) * input (b+j)) ∧
      (∀ x, 7 ≤ x → x ≠ destination → result x = m x) := by
  let pre := before ++ wordDotSetup left right count
  have hpre : pre.length = before.length+6 := by simp [pre, wordDotSetup]
  let tail := EndStatement.Instr.store output 0 :: after
  let P := pre ++ wordDotLoopBlock pre.length ++ tail
  have hP : before ++ wordDotCall before.length left right count output ++ after = P := by
    simp [P, wordDotCall, hpre, pre, tail, List.append_assoc]
  dsimp only
  rw [hP]
  let ready := fun x => if x = 4 then BitVec.ofInt w (-1)
    else if x = 3 then -(m count) else if x = 2 then m right
    else if x = 1 then m left else if x = 0 then 0 else m x
  have hready (x : ℤ) (hx : 7 ≤ x) : ready x = m x := by
    simp [ready, show x ≠ 4 by omega, show x ≠ 3 by omega,
      show x ≠ 2 by omega, show x ≠ 1 by omega, show x ≠ 0 by omega]
  have hs := wordDotSetup_continue before (wordDotLoopBlock pre.length ++ tail)
    ((t+1)+(9*n+2)) m left right count hl hr hc
  have hsetup : EndStatement.exec P (t+(9*n+9)) before.length m =
      EndStatement.exec P ((t+1)+(9*n+2)) pre.length ready := by
    rw [show t+(9*n+9) = ((t+1)+(9*n+2))+6 by omega]
    simpa only [P, pre, List.append_assoc, hpre] using hs
  obtain ⟨s, hloop, hval, hmem⟩ := wordDotLoopBlock_continue_dot pre tail (t+1)
    ready a b 0 n hw input (by simp [ready]) (by norm_num [ready, hma])
    (by norm_num [ready, hmb]) (by norm_num [ready, hmn, BitVec.ofInt_neg])
    (by simp [ready]) ha₀ hb₀ ha₁ hb₁ hn (fun x hx => (hready x hx).trans (hm x hx))
  have hstore : P.getD (pre.length+10) .reject = .store output 0 := by
    have hlen : (pre ++ wordDotLoopBlock pre.length).length = pre.length+10 := by
      simp [wordDotLoopBlock]
    simp [P, ← hlen, tail, List.getD]
  have hd : (s output).toInt = destination := by rw [hmem output ho, hready output ho, hmd]
  have hpc : pre.length + 10 + 1 = before.length + 17 := by omega
  refine ⟨fun x => if x = destination then s 0 else s x, ?_, ?_, ?_⟩
  · rw [hsetup, hloop, wordDotStore_continue P _ t s output destination hstore hd, hpc]
  · simpa using hval
  · intro x hx hne
    simpa [hne, hmem x hx] using hready x hx

/-- Process the doubled denominators from largest to smallest. With
`x < d * 2^k`, the quotient needs at most `k` binary digits. -/
def wordDivisionScan (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | k+1, x =>
    let (q,r) := wordDivisionScan (2*d) k x
    if d ≤ r then (2*q+1, r-d) else (2*q, r)

theorem wordDivisionScan_spec (d k x : ℕ) (hx : x < d * 2^k) :
    let (q,r) := wordDivisionScan d k x
    x = d*q+r ∧ r < d := by
  induction k generalizing d with
  | zero => simpa [wordDivisionScan] using hx
  | succ k ih =>
    have h : x < (2*d) * 2^k := by
      rw [pow_succ] at hx
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hx
    have hs := ih (2*d) h
    cases he : wordDivisionScan (2*d) k x with
    | mk q r =>
      rw [he] at hs
      obtain ⟨heq, hr⟩ := hs
      by_cases hrd : d ≤ r
      · have hh : d*(2*q+1) = (2*d)*q+d := by ring
        simp only [wordDivisionScan, he, hrd, ite_true]
        rw [hh]
        have hsum := Nat.sub_add_cancel hrd
        omega
      · have hh : d*(2*q) = (2*d)*q := by ring
        simp only [wordDivisionScan, he, hrd, ite_false, hh]
        exact ⟨heq, Nat.lt_of_not_ge hrd⟩

theorem wordDivisionScan_quotient (d k x : ℕ) (hx : x < d * 2^k) :
    (wordDivisionScan d k x).1 = x / d := by
  have hd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hx
  have hs := wordDivisionScan_spec d k x hx
  cases he : wordDivisionScan d k x with
  | mk q r =>
    rw [he] at hs
    obtain ⟨heq, hr⟩ := hs
    change q = x / d
    apply Nat.le_antisymm
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm q d]
      omega
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.succ_mul, Nat.mul_comm q d]
      omega

/-- A denominator-free depth bound comes from the numerator's bit
length. The RAM can supply any larger depth as well. -/
theorem wordDivisionScan_bits (d x : ℕ) (hd : 0 < d) :
    (wordDivisionScan d (Nat.log 2 x).succ x).1 = x / d := by
  apply wordDivisionScan_quotient
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) x).trans_le
    (by simpa using Nat.mul_le_mul_right (2 ^ (Nat.log 2 x).succ) hd)

/-- Consume one quotient digit. Cells zero and one hold the quotient
prefix and remainder, cell two holds the current doubled denominator,
and cells four and five contain one and zero. -/
def wordDivisionDigit : List EndStatement.Instr :=
  [.add 0 0 0, .sub 3 1 2, .bltz 3 5, .add 0 0 4, .add 1 3 5, .accept]

theorem wordDivisionDigit_exec {w : ℕ} (m : ℤ → BitVec w) (q r d : ℕ)
    (hw : 0 < w) (hq : m 0 = BitVec.ofInt w q) (hr : m 1 = BitVec.ofInt w r)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (h₀ : m 5 = 0)
    (hrange : (r : ℤ) < (2 : ℤ)^(w-1)) (hdrange : (d : ℤ) < (2 : ℤ)^(w-1)) :
    let cost := if d ≤ r then 6 else 4
    ∃ result, EndStatement.exec wordDivisionDigit cost 0 m = some (true,result) ∧
      result 0 = BitVec.ofInt w (if d ≤ r then 2*q+1 else 2*q : ℕ) ∧
      result 1 = BitVec.ofInt w (if d ≤ r then r-d else r : ℕ) := by
  have hsub : m 1 - m 2 = BitVec.ofInt w ((r : ℤ)-d) := by
    rw [hr, hd, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
  have htest : (m 1 - m 2).toInt = (r : ℤ)-d := by
    rw [hsub, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hdouble : m 0 + m 0 = BitVec.ofInt w ((2*q : ℕ) : ℤ) := by
    rw [hq, ← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  by_cases h : d ≤ r
  · have ht : ¬ (m 1 - m 2).toInt < 0 := by rw [htest]; omega
    have hnew : m 1 - m 2 = BitVec.ofInt w ((r-d : ℕ) : ℤ) := by
      rw [hsub, Nat.cast_sub h]
    simp only [h, ite_true]
    refine ⟨fun x => if x = 1 then (m 1 - m 2) + m 5
      else if x = 0 then (m 0 + m 0) + m 4
      else if x = 3 then m 1 - m 2 else if x = 0 then m 0 + m 0 else m x, ?_, ?_, ?_⟩
    · simp only [wordDivisionDigit, EndStatement.exec, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Int.reduceEq, ht, ite_false, ite_true]
    · change (m 0 + m 0) + m 4 = _
      rw [hdouble, h₁, ← BitVec.ofInt_add]
      norm_cast
    · simp [h₀, hnew]
  · have ht : (m 1 - m 2).toInt < 0 := by rw [htest]; omega
    simp only [h, ite_false]
    refine ⟨fun x => if x = 3 then m 1 - m 2
      else if x = 0 then m 0+m 0 else m x, ?_, ?_, ?_⟩
    · simp only [wordDivisionDigit, EndStatement.exec, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Int.reduceEq, ht, ite_false, ite_true]
    · exact hdouble
    · exact hr

/-- Decode an exactly divisible signed value by scanning its magnitude
and restoring the sign. -/
def wordExactDivision (d k : ℕ) (x : ℤ) : ℤ :=
  let q := ((wordDivisionScan d k x.natAbs).1 : ℤ)
  if x < 0 then -q else q

theorem wordExactDivision_mul (d k : ℕ) (y : ℤ) (hd : 0 < d) (hy : y.natAbs < 2^k) :
    wordExactDivision d k ((d : ℤ) * y) = y := by
  have hmag : ((d : ℤ) * y).natAbs = d * y.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hq := wordDivisionScan_quotient d k ((d : ℤ) * y).natAbs
    (hmag ▸ Nat.mul_lt_mul_of_pos_left hy hd)
  have hquot : ((d : ℤ) * y).natAbs / d = y.natAbs := by
    rw [hmag, Nat.mul_comm, Nat.mul_div_cancel _ hd]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hs : (d : ℤ) * y < 0 ↔ y < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hd' : (d : ℤ) * y < (d : ℤ) * 0 ↔ y < 0)
  unfold wordExactDivision
  simp only [hq, hquot, hs, Int.natCast_natAbs]
  by_cases h : y < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

/-- The scan can decode scaled tensor outputs using the same coefficient
identity as the exact integer division theorem. -/
theorem RectangularBilinearFormula.evalPowerArray_scan
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula ℤ (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (scale k : ℕ) (hs : 0 < scale)
    (hf : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then (scale : ℤ) else 0)
    (n : ℕ) (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) ℤ)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) ℤ)
    (i : Fin n → Fin i₀) (j : Fin n → Fin j₀)
    (hfit : ((A * B) i j).natAbs < 2^k) :
    wordExactDivision (scale^n) k (f.evalPowerArray n A B i j) = (A * B) i j := by
  rw [f.evalPowerArray_eq, f.evalPower_eq,
    (f.power n).eval_scaled ((scale : ℤ)^n) (f.power_coeff_scaled (scale : ℤ) hf n),
    ← Nat.cast_pow]
  exact wordExactDivision_mul _ _ _ (pow_pos hs _) hfit

/-- Scan a table of descending doubled denominators. Cell 6 is the
negative loop count, cell 7 is the table pointer, and cell 8 is negative
for the unconditional back edge. Cells 4 and 5 contain one and zero. -/
def wordDivisionLoop : List EndStatement.Instr :=
  [.bltz 6 2, .accept, .load 2 7, .add 0 0 0, .sub 3 1 2,
    .bltz 3 8, .add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4, .bltz 8 0]

def wordDivisionLoopNext {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  let d := m (m 7).toInt
  let r := m 1 - d
  let skip := r.toInt < 0
  fun x =>
    if x = 6 then m 6 + m 4 else if x = 7 then m 7 + m 4
    else if x = 1 ∧ ¬ skip then r + m 5
    else if x = 0 then if skip then m 0 + m 0 else (m 0 + m 0) + m 4
    else if x = 3 then r else if x = 2 then d else m x

theorem wordDivisionLoop_step {w : ℕ} (m : ℤ → BitVec w) (t : ℕ)
    (hc : (m 6).toInt < 0) (hj : (m 8).toInt < 0) :
    let cost := if (m 1 - m (m 7).toInt).toInt < 0 then 8 else 10
    EndStatement.exec wordDivisionLoop (t+cost) 0 m =
      EndStatement.exec wordDivisionLoop t 0 (wordDivisionLoopNext m) := by
  dsimp only
  by_cases h : (m 1 - m (m 7).toInt).toInt < 0
  all_goals
    simp only [wordDivisionLoop, EndStatement.exec, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, Int.reduceEq, hc, hj, h,
      ite_true, ite_false, wordDivisionLoopNext, not_true_eq_false, not_false_eq_true,
      and_false, and_true]
  all_goals
    congr 1
    funext x
    by_cases hx : x = 0 <;> simp [hx]

theorem wordDivisionLoop_stop {w : ℕ} (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 6).toInt) :
    EndStatement.exec wordDivisionLoop (t+2) 0 m = some (true,m) := by
  simp [wordDivisionLoop, EndStatement.exec, not_lt.mpr hc]

/-- The fixed code scans a runtime number of entries with at most ten
instructions per digit and two instructions to exit. -/
theorem wordDivisionLoop_exec {w : ℕ} (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionLoopNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0)
    (hstop : 0 ≤ (((wordDivisionLoopNext^[n]) m) 6).toInt) :
    EndStatement.exec wordDivisionLoop (t+(10*n+2)) 0 m =
      some (true, (wordDivisionLoopNext^[n]) m) := by
  induction n generalizing m t with
  | zero => exact wordDivisionLoop_stop m t hstop
  | succ n ih =>
    obtain ⟨hc,hj⟩ := hstep 0 (Nat.zero_lt_succ _)
    have hs (i : ℕ) (hi : i < n) : let s := (wordDivisionLoopNext^[i]) (wordDivisionLoopNext m)
        (s 6).toInt < 0 ∧ (s 8).toInt < 0 := by
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    rw [Function.iterate_succ_apply] at hstop ⊢
    by_cases h : (m 1 - m (m 7).toInt).toInt < 0
    · have he := wordDivisionLoop_step m ((t+2)+(10*n+2)) hc hj
      dsimp only at he
      rw [show t+(10*(n+1)+2) = ((t+2)+(10*n+2))+8 by omega]
      simp only [h, ite_true] at he
      rw [he]
      exact ih _ _ hs hstop
    · have he := wordDivisionLoop_step m (t+(10*n+2)) hc hj
      dsimp only at he
      rw [show t+(10*(n+1)+2) = (t+(10*n+2))+10 by omega]
      simp only [h, ite_false] at he
      rw [he]
      exact ih _ _ hs hstop

theorem wordDivisionLoop_registers {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (n i : ℕ)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table) :
    let s := (wordDivisionLoopNext^[i]) m
    s 4 = m 4 ∧ s 5 = 0 ∧ s 6 = BitVec.ofInt w ((i : ℤ)-n) ∧
      s 7 = BitVec.ofInt w (table+i) ∧ (∀ address, (address < 0 ∨ 8 ≤ address) → s address = m address) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_sub, add_zero]
    exact ⟨trivial, h₀, hc, hp, fun _ _ => trivial⟩
  | succ i ih =>
    obtain ⟨h₄,h₅,h₆,h₇,ht⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [wordDivisionLoopNext] using h₄
    · simpa [wordDivisionLoopNext] using h₅
    · simp only [wordDivisionLoopNext, Int.reduceEq, ite_true, h₆, h₄, h₁,
        ← BitVec.ofInt_add, Nat.cast_succ]
      congr 1
      ring
    · simp only [wordDivisionLoopNext, Int.reduceEq, ite_false, ite_true, h₇, h₄, h₁,
        ← BitVec.ofInt_add, Nat.cast_succ, add_assoc]
    · intro address ha
      simpa [wordDivisionLoopNext, show address ≠ 6 by omega, show address ≠ 7 by omega,
        show address ≠ 1 by omega, show address ≠ 0 by omega,
        show address ≠ 3 by omega, show address ≠ 2 by omega] using ht address ha

private theorem wordDivisionLoop_guards {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (n : ℕ) (hw : 0 < w)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    (∀ i < n, let s := (wordDivisionLoopNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0) ∧
    (0 ≤ ((wordDivisionLoopNext^[n]) m 6).toInt ∧
      ((wordDivisionLoopNext^[n]) m 8).toInt < 0) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  constructor
  · intro i hi
    obtain ⟨_,_,h₆,_,ht⟩ := wordDivisionLoop_registers m table n i h₁ h₀ hc hp
    have hi' : (i : ℤ) < n := by exact_mod_cast hi
    dsimp only
    rw [h₆, ht 8 (by decide), BitVec.toInt_ofInt_eq_self hw
      (by have := hn; omega : -(2 : ℤ)^(w-1) ≤ (i : ℤ)-n) (by omega)]
    exact ⟨by omega,hj⟩
  · obtain ⟨_,_,h₆,_,ht⟩ := wordDivisionLoop_registers m table n n h₁ h₀ hc hp
    rw [h₆, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos, ht 8 (by decide)]
    exact ⟨le_rfl, hj⟩

theorem wordDivisionLoop_exec_initialized {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (n t : ℕ) (hw : 0 < w)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    EndStatement.exec wordDivisionLoop (t+(10*n+2)) 0 m =
      some (true, (wordDivisionLoopNext^[n]) m) := by
  obtain ⟨hstep,hstop⟩ := wordDivisionLoop_guards m table n hw h₁ h₀ hc hp hj hn
  exact wordDivisionLoop_exec m n t hstep hstop.1

/-- Order the denominators exactly as the RAM reads them. -/
def wordDivisionTable (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => wordDivisionTable (2*d) k ++ [d]

theorem wordDivisionTable_fold (d k x : ℕ) :
    (wordDivisionTable d k).foldl (fun (q,r) e =>
      if e ≤ r then (2*q+1,r-e) else (2*q,r)) (0,x) = wordDivisionScan d k x := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [wordDivisionTable, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      wordDivisionScan]

private def divisionDigit (s : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  if d ≤ s.2 then (2*s.1+1,s.2-d) else (2*s.1,s.2)

private theorem divisionFold_remainder_le (ds : List ℕ) (s : ℕ × ℕ) :
    (ds.foldl divisionDigit s).2 ≤ s.2 := by
  induction ds generalizing s with
  | nil => exact le_rfl
  | cons d ds ih =>
    refine (ih (divisionDigit s d)).trans ?_
    unfold divisionDigit
    split <;> simp

private theorem wordDivisionLoopNext_digit {w : ℕ} (m : ℤ → BitVec w)
    (q r d : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w q) (hr : m 1 = BitVec.ofInt w r)
    (hd : m (m 7).toInt = BitVec.ofInt w d)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hrange : (r : ℤ) < (2 : ℤ)^(w-1)) (hdrange : (d : ℤ) < (2 : ℤ)^(w-1)) :
    wordDivisionLoopNext m 0 = BitVec.ofInt w (divisionDigit (q,r) d).1 ∧
      wordDivisionLoopNext m 1 = BitVec.ofInt w (divisionDigit (q,r) d).2 := by
  have hsub : m 1 - m (m 7).toInt = BitVec.ofInt w ((r : ℤ)-d) := by
    rw [hr, hd, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
  have htest : (m 1 - m (m 7).toInt).toInt = (r : ℤ)-d := by
    rw [hsub, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hdouble : m 0 + m 0 = BitVec.ofInt w ((2*q : ℕ) : ℤ) := by
    rw [hq, ← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  by_cases h : d ≤ r
  · have ht : ¬ (m 1 - m (m 7).toInt).toInt < 0 := by rw [htest]; omega
    have hnew : m 1 - m (m 7).toInt = BitVec.ofInt w ((r-d : ℕ) : ℤ) := by
      rw [hsub, Nat.cast_sub h]
    constructor
    · simp only [wordDivisionLoopNext, divisionDigit, h, ht,
        Int.reduceEq, ite_false, ite_true, false_and, hdouble, h₁, ← BitVec.ofInt_add]
      norm_cast
    · simp only [wordDivisionLoopNext, divisionDigit, h, Int.reduceEq, ite_false,
        ite_true, true_and]
      simp only [ht, not_false_eq_true, ite_true]
      simpa [h₀] using hnew
  · have ht : (m 1 - m (m 7).toInt).toInt < 0 := by rw [htest]; omega
    simp only [wordDivisionLoopNext, divisionDigit, h, Int.reduceEq, ite_false,
      ite_true, true_and, false_and]
    simp only [ht, not_true_eq_false, ite_true, ite_false]
    exact ⟨hdouble, hr⟩

theorem wordDivisionLoop_prefix {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (ds : List ℕ) (x i : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(ds.length : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (ha : 8 ≤ table) (ha' : table+ds.length < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < ds.length), m (table+j) = BitVec.ofInt w ds[j])
    (hd : ∀ e ∈ ds, (e : ℤ) < (2 : ℤ)^(w-1)) (hi : i ≤ ds.length) :
    let s := (wordDivisionLoopNext^[i]) m
    let qr := (ds.take i).foldl divisionDigit (0,x)
    s 0 = BitVec.ofInt w qr.1 ∧ s 1 = BitVec.ofInt w qr.2 := by
  induction i with
  | zero => simpa using And.intro hq hr
  | succ i ih =>
    have hi' : i < ds.length := by omega
    let qr := (ds.take i).foldl divisionDigit (0,x)
    let s := (wordDivisionLoopNext^[i]) m
    obtain ⟨hq',hr'⟩ := ih hi'.le
    obtain ⟨h₄,h₅,_,h₇,hm⟩ := wordDivisionLoop_registers m table ds.length i h₁ h₀ hc hp
    have hiZ : (i : ℤ) < ds.length := by exact_mod_cast hi'
    have hload : s (s 7).toInt = BitVec.ofInt w ds[i] := by
      change s ((wordDivisionLoopNext^[i]) m 7).toInt = _
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      exact (hm (table+i) (by omega)).trans (ht i hi')
    have hrange : (qr.2 : ℤ) < (2 : ℤ)^(w-1) :=
      (by exact_mod_cast divisionFold_remainder_le (ds.take i) (0,x) :
        (qr.2 : ℤ) ≤ x).trans_lt hx
    simp only [Function.iterate_succ_apply', List.take_succ_eq_append_getElem hi',
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact wordDivisionLoopNext_digit s qr.1 qr.2 ds[i] hw hq' hr' hload
      (h₄.trans h₁) h₅ hrange (hd _ (List.getElem_mem hi'))

theorem wordDivisionTable_length (d n : ℕ) : (wordDivisionTable d n).length = n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [wordDivisionTable, ih]

private theorem wordDivisionLoop_scan_result {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n x : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (ha : 8 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < (wordDivisionTable d n).length),
      m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j])
    (hd : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let result := (wordDivisionLoopNext^[n]) m
    result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 := by
  let ds := wordDivisionTable d n
  have hlen : ds.length = n := wordDivisionTable_length d n
  have h := wordDivisionLoop_prefix m table ds x ds.length hw hq hr h₁ h₀
    (by simpa only [hlen] using hc) hp ha (by simpa only [hlen] using ha')
    hx ht hd le_rfl
  dsimp only at h
  rw [List.take_length] at h
  have hfold : ds.foldl divisionDigit (0,x) = wordDivisionScan d n x :=
    wordDivisionTable_fold d n x
  rw [hfold, hlen] at h
  exact h

theorem wordDivisionLoop_exec_scan {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n x : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 8 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < (wordDivisionTable d n).length),
      m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j])
    (hd : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    ∃ result, EndStatement.exec wordDivisionLoop (10*n+2) 0 m = some (true,result) ∧
      result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 := by
  refine ⟨(wordDivisionLoopNext^[n]) m, ?_, ?_⟩
  · simpa only [Nat.zero_add] using wordDivisionLoop_exec_initialized m table n 0 hw h₁ h₀ hc hp hj hn
  exact wordDivisionLoop_scan_result m table d n x hw hq hr h₁ h₀ hc hp ha ha' hx ht hd

/-- Write the denominator table backwards, starting with the original
denominator in cell 2 at the last table address in cell 7. -/
def wordDivisionBuild : List EndStatement.Instr :=
  [.bltz 6 2, .accept, .store 7 2, .add 2 2 2, .sub 7 7 4,
    .add 6 6 4, .bltz 8 0]

def wordDivisionBuildNext {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  fun x => if x = 6 then m 6 + m 4 else if x = 7 then m 7 - m 4
    else if x = 2 then m 2 + m 2 else if x = (m 7).toInt then m 2 else m x

theorem wordDivisionBuild_step {w : ℕ} (m : ℤ → BitVec w) (t : ℕ)
    (hc : (m 6).toInt < 0) (hj : (m 8).toInt < 0) (hp : 9 ≤ (m 7).toInt) :
    EndStatement.exec wordDivisionBuild (t+6) 0 m =
      EndStatement.exec wordDivisionBuild t 0 (wordDivisionBuildNext m) := by
  have h₂ : (2 : ℤ) ≠ (m 7).toInt := by omega
  have h₄ : (4 : ℤ) ≠ (m 7).toInt := by omega
  have h₆ : (6 : ℤ) ≠ (m 7).toInt := by omega
  have h₇ : (7 : ℤ) ≠ (m 7).toInt := by omega
  have h₈ : (8 : ℤ) ≠ (m 7).toInt := by omega
  simp only [wordDivisionBuild, EndStatement.exec, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Int.reduceEq, hc, hj, ite_true, ite_false,
    h₂, h₄, h₆, h₇, h₈]
  rfl

theorem wordDivisionBuild_exec {w : ℕ} (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionBuildNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt)
    (hstop : 0 ≤ (((wordDivisionBuildNext^[n]) m) 6).toInt) :
    EndStatement.exec wordDivisionBuild (t+(6*n+2)) 0 m =
      some (true, (wordDivisionBuildNext^[n]) m) := by
  induction n generalizing m with
  | zero =>
    change 0 ≤ (m 6).toInt at hstop
    simp [wordDivisionBuild, EndStatement.exec, not_lt.mpr hstop]
  | succ n ih =>
    obtain ⟨hc,hj,hp⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t+(6*(n+1)+2) = (t+(6*n+2))+6 by omega,
      wordDivisionBuild_step m _ hc hj hp, Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

set_option backward.isDefEq.respectTransparency false in
theorem wordDivisionTable_get (d n i : ℕ) (hi : i < (wordDivisionTable d n).length) :
    (wordDivisionTable d n)[i] = d * 2^(n-1-i) := by
  induction n generalizing d i with
  | zero => simp [wordDivisionTable] at hi
  | succ n ih =>
    have hin : i < n+1 := by simpa only [wordDivisionTable_length] using hi
    by_cases h : i < n
    · change (wordDivisionTable (2*d) n ++ [d])[i] = _
      have hl : i < (wordDivisionTable (2*d) n).length := by simpa [wordDivisionTable_length] using h
      rw [List.getElem_append_left hl, ih]
      rw [show n+1-1-i = (n-1-i)+1 by omega, pow_succ]
      ring
    · have he : i = n := by omega
      subst i
      simp [wordDivisionTable, List.getElem_append_right, wordDivisionTable_length]

theorem wordDivisionBuild_prefix {w : ℕ} (m : ℤ → BitVec w)
    (last : ℤ) (d n i : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w last)
    (hlo : 8 ≤ last-n) (hhi : last < (2 : ℤ)^(w-1)) (hi : i ≤ n) :
    let s := (wordDivisionBuildNext^[i]) m
    s 2 = BitVec.ofInt w ((d * 2^i : ℕ) : ℤ) ∧ s 4 = m 4 ∧
      s 6 = BitVec.ofInt w ((i : ℤ)-n) ∧ s 7 = BitVec.ofInt w (last-i) ∧
      s 8 = m 8 ∧ (∀ j < i, s (last-j) = BitVec.ofInt w ((d * 2^j : ℕ) : ℤ)) := by
  induction i with
  | zero =>
    simp [hd, hc, hp]
  | succ i ih =>
    obtain ⟨h₂,h₄,h₆,h₇,h₈,ht⟩ := ih (by omega)
    let s := (wordDivisionBuildNext^[i]) m
    change s 2 = _ at h₂
    change s 4 = _ at h₄
    change s 6 = _ at h₆
    change s 7 = _ at h₇
    change s 8 = _ at h₈
    change ∀ j < i, s (last-j) = _ at ht
    have hiZ : (i : ℤ) < n := by exact_mod_cast (show i < n by omega)
    have hh : (0 : ℤ) < 2^(w-1) := by positivity
    have hp' : (s 7).toInt = last-i := by
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have h₂' : s 2 + s 2 = BitVec.ofInt w ((d * 2^(i+1) : ℕ) : ℤ) := by
      rw [h₂, ← BitVec.ofInt_add]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    have inc (a : ℤ) : BitVec.ofInt w a + BitVec.ofInt w 1 = BitVec.ofInt w (a+1) :=
      (BitVec.ofInt_add _ _).symm
    have dec (a : ℤ) : BitVec.ofInt w a - BitVec.ofInt w 1 = BitVec.ofInt w (a-1) := by
      rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
    rw [Function.iterate_succ_apply']
    change wordDivisionBuildNext s 2 = _ ∧ wordDivisionBuildNext s 4 = _ ∧
      wordDivisionBuildNext s 6 = _ ∧ wordDivisionBuildNext s 7 = _ ∧
      wordDivisionBuildNext s 8 = _ ∧ ∀ j < i+1, wordDivisionBuildNext s (last-j) = _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [wordDivisionBuildNext] using h₂'
    · simpa [wordDivisionBuildNext, hp', show (4 : ℤ) ≠ last-i by omega] using h₄
    · simp only [wordDivisionBuildNext, Int.reduceEq, ite_true, h₆, h₄, h₁, inc, Nat.cast_succ]
      congr 1
      ring
    · simp only [wordDivisionBuildNext, Int.reduceEq, ite_false, ite_true,
        h₇, h₄, h₁, dec, Nat.cast_succ]
      congr 1
      ring
    · simpa [wordDivisionBuildNext, hp', show (8 : ℤ) ≠ last-i by omega] using h₈
    · intro j hj
      have hjZ : (j : ℤ) ≤ i := by exact_mod_cast (show j ≤ i by omega)
      have ha : 9 ≤ last-(j : ℤ) := by omega
      by_cases he : j = i
      · subst j
        simpa [wordDivisionBuildNext, hp', show last-(i : ℤ) ≠ 6 by omega,
          show last-(i : ℤ) ≠ 7 by omega, show last-(i : ℤ) ≠ 2 by omega] using h₂
      · have hne : (j : ℤ) ≠ i := by exact_mod_cast he
        have hold : last-(j : ℤ) ≠ last-(i : ℤ) := by omega
        simpa [wordDivisionBuildNext, hp', hold, show last-(j : ℤ) ≠ 6 by omega,
          show last-(j : ℤ) ≠ 7 by omega, show last-(j : ℤ) ≠ 2 by omega] using ht j (by omega)

/-- Executing the builder produces the exact table expected by the
division scanner in the caller's contiguous memory region. -/
private theorem wordDivisionBuild_table_spec {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+n-1)) (hj : (m 8).toInt < 0)
    (ha : 9 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    (∀ i < n, let s := (wordDivisionBuildNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt) ∧
    (0 ≤ ((wordDivisionBuildNext^[n]) m 6).toInt ∧
      ((wordDivisionBuildNext^[n]) m 8).toInt < 0) ∧
    (∀ j (h : j < (wordDivisionTable d n).length),
      (wordDivisionBuildNext^[n]) m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j]) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hinv (i : ℕ) (hi : i ≤ n) :=
    wordDivisionBuild_prefix m (table+n-1) d n i hw hd h₁ hc hp (by omega) (by omega) hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_,_,h₆,h₇,h₈,_⟩ := hinv i hi.le
    have hi' : (i : ℤ) < n := by exact_mod_cast hi
    dsimp only
    rw [h₆, h₇, h₈,
      BitVec.toInt_ofInt_eq_self hw (by have := hn; omega : -(2 : ℤ)^(w-1) ≤ (i : ℤ)-n) (by omega),
      BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ table+n-1-i) (by omega)]
    exact ⟨by omega, hj, by omega⟩
  · obtain ⟨_,_,h₆,_,h₈,_⟩ := hinv n le_rfl
    rw [h₆, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos, h₈]
    exact ⟨le_rfl, hj⟩
  · intro j h
    obtain ⟨_,_,_,_,_,ht⟩ := hinv n le_rfl
    have hjn : j < n := by simpa only [wordDivisionTable_length] using h
    have hk : n-1-j < n := by omega
    have haddr : table+(n : ℤ)-1-((n-1-j : ℕ) : ℤ) = table+j := by
      rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [wordDivisionTable_get d n j h]
    simpa only [haddr] using ht (n-1-j) hk

theorem wordDivisionBuild_exec_table {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n t : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+n-1)) (hj : (m 8).toInt < 0)
    (ha : 9 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    ∃ result, EndStatement.exec wordDivisionBuild (t+(6*n+2)) 0 m = some (true,result) ∧
      ∀ j (h : j < (wordDivisionTable d n).length),
        result (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j] := by
  obtain ⟨hstep,hstop,ht⟩ := wordDivisionBuild_table_spec m table d n hw hd h₁ hc hp hj ha ha' hn
  exact ⟨_, wordDivisionBuild_exec m n t hstep hstop.1, ht⟩

/-- Save the sign in cell 9 and replace the numerator in cell 1 by its
magnitude. Cell 5 is zero. The table starts above the saved sign. -/
def wordDivisionMagnitude : List EndStatement.Instr :=
  [.add 9 1 5, .bltz 9 3, .accept, .sub 1 5 1, .accept]

theorem wordDivisionMagnitude_exec {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (hw : 0 < w) (h₀ : m 5 = 0) (hx : m 1 = BitVec.ofInt w x)
    (hlo : -(2 : ℤ)^(w-1) ≤ x) (hhi : x < (2 : ℤ)^(w-1)) :
    ∃ s, EndStatement.exec wordDivisionMagnitude 4 0 m = some (true,s) ∧
      s 1 = BitVec.ofInt w x.natAbs ∧ s 9 = BitVec.ofInt w x := by
  have ht : (m 1).toInt = x := by rw [hx, BitVec.toInt_ofInt_eq_self hw hlo hhi]
  by_cases h : x < 0
  · refine ⟨fun a => if a = 1 then 0 - m 1 else if a = 9 then m 1 else m a, ?_, ?_, ?_⟩
    · simp only [wordDivisionMagnitude, EndStatement.exec, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ite_true, h₀]
      have hz (u : BitVec w) : u + 0 = u := by simp
      simp only [hz, ht, h, ite_true, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Int.reduceEq, ite_false, h₀]
    · change 0 - m 1 = _
      rw [hx, Int.natCast_natAbs, abs_of_neg h, BitVec.ofInt_neg]
      simp
    · exact hx
  · refine ⟨fun a => if a = 9 then m 1 else m a, ?_, ?_, ?_⟩
    · simp only [wordDivisionMagnitude, EndStatement.exec, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        ite_true, h₀]
      have hz (u : BitVec w) : u + 0 = u := by simp
      simp only [hz, ht, h, ite_false, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
    · change m 1 = _
      rw [hx, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)]
    · exact hx

/-- Restore the saved sign onto the quotient in cell zero. -/
def wordDivisionRestore : List EndStatement.Instr :=
  [.bltz 9 2, .accept, .sub 0 5 0, .accept]

theorem wordDivisionRestore_exec {w : ℕ} (m : ℤ → BitVec w) (x : ℤ) (q : ℕ)
    (h₀ : m 5 = 0) (hx : (m 9).toInt = x) (hq : m 0 = BitVec.ofInt w q) :
    ∃ s, EndStatement.exec wordDivisionRestore 3 0 m = some (true,s) ∧
      s 0 = BitVec.ofInt w (if x < 0 then -(q : ℤ) else q) := by
  by_cases h : x < 0
  · refine ⟨fun a => if a = 0 then 0 - m 0 else m a, ?_, ?_⟩
    · simp only [wordDivisionRestore, EndStatement.exec, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, hx, h, ite_true, h₀]
    · simp [hq, h, BitVec.ofInt_neg]
  · refine ⟨m, ?_, ?_⟩
    · simp only [wordDivisionRestore, EndStatement.exec, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, hx, h, ite_false]
    · simpa [h] using hq

/-- A relocated table builder returns to the instruction after its body. -/
def wordDivisionBuildBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 6 (entry+2), .bltz 8 (entry+7), .store 7 2, .add 2 2 2, .sub 7 7 4,
    .add 6 6 4, .bltz 8 entry]

theorem wordDivisionBuildBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionBuildNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt)
    (hstop : let s := (wordDivisionBuildNext^[n]) m
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0) :
    let P := before ++ wordDivisionBuildBlock before.length ++ after
    EndStatement.exec P (t+(6*n+2)) before.length m =
      EndStatement.exec P t (before.length+7) ((wordDivisionBuildNext^[n]) m) := by
  let e := before.length
  let P := before ++ wordDivisionBuildBlock e ++ after
  have lookup (i : ℕ) (hi : i < 7) :
      P.getD (e+i) .reject = (wordDivisionBuildBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionBuildBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+7) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 6 (e+2) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+7) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .store 7 2 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .add 2 2 2 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 7 7 4 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .add 6 6 4 := lookup 5 (by decide)
  have l6 : P.getD (e+6) .reject = .bltz 8 e := lookup 6 (by decide)
  have step (s : ℤ → BitVec w) (fuel : ℕ)
      (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) (hp : 9 ≤ (s 7).toInt) :
      EndStatement.exec P (fuel+6) e s =
        EndStatement.exec P fuel e (wordDivisionBuildNext s) := by
    have h₂ : (2 : ℤ) ≠ (s 7).toInt := by omega
    have h₄ : (4 : ℤ) ≠ (s 7).toInt := by omega
    have h₆ : (6 : ℤ) ≠ (s 7).toInt := by omega
    have h₇ : (7 : ℤ) ≠ (s 7).toInt := by omega
    have h₈ : (8 : ℤ) ≠ (s 7).toInt := by omega
    simp only [EndStatement.exec, l0, l2, l3, l4, l5, l6, Int.reduceEq, hc, hj,
      ite_true, ite_false, h₂, h₄, h₆, h₇, h₈]
    rfl
  induction n generalizing m with
  | zero =>
    obtain ⟨hc,hj⟩ := hstop
    simp only [Function.iterate_zero_apply] at hc hj
    simp only [Function.iterate_zero_apply, EndStatement.exec, l0, l1,
      not_lt.mpr hc, ite_false, hj, ite_true]
  | succ n ih =>
    obtain ⟨hc,hj,hp⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t+(6*(n+1)+2) = (t+(6*n+2))+6 by omega,
      step m _ hc hj hp, Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

theorem wordDivisionBuildBlock_continue_table {w : ℕ} (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table : ℤ) (d n t : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+n-1)) (hj : (m 8).toInt < 0)
    (ha : 9 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionBuildBlock before.length ++ after
    ∃ result, EndStatement.exec P (t+(6*n+2)) before.length m =
      EndStatement.exec P t (before.length+7) result ∧
      ∀ j (h : j < (wordDivisionTable d n).length),
        result (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j] := by
  obtain ⟨hstep,hstop,ht⟩ := wordDivisionBuild_table_spec m table d n hw hd h₁ hc hp hj ha ha' hn
  exact ⟨_, wordDivisionBuildBlock_continue before after m n t hstep hstop, ht⟩

/-- A relocated scan uses two extra jumps on the zero-digit branch, so
both paths consume ten instructions and the exit consumes two. -/
def wordDivisionLoopBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 6 (entry+2), .bltz 8 (entry+13), .load 2 7, .add 0 0 0, .sub 3 1 2,
    .bltz 3 (entry+11), .add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4,
    .bltz 8 entry, .bltz 8 (entry+12), .bltz 8 (entry+8)]

theorem wordDivisionLoopBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionLoopNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0)
    (hstop : let s := (wordDivisionLoopNext^[n]) m
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0) :
    let P := before ++ wordDivisionLoopBlock before.length ++ after
    EndStatement.exec P (t+(10*n+2)) before.length m =
      EndStatement.exec P t (before.length+13) ((wordDivisionLoopNext^[n]) m) := by
  let e := before.length
  let P := before ++ wordDivisionLoopBlock e ++ after
  have lookup (i : ℕ) (hi : i < 13) :
      P.getD (e+i) .reject = (wordDivisionLoopBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionLoopBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+13) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 6 (e+2) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+13) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .load 2 7 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .add 0 0 0 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 3 1 2 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .bltz 3 (e+11) := lookup 5 (by decide)
  have l6 : P.getD (e+6) .reject = .add 0 0 4 := lookup 6 (by decide)
  have l7 : P.getD (e+7) .reject = .add 1 3 5 := lookup 7 (by decide)
  have l8 : P.getD (e+8) .reject = .add 7 7 4 := lookup 8 (by decide)
  have l9 : P.getD (e+9) .reject = .add 6 6 4 := lookup 9 (by decide)
  have l10 : P.getD (e+10) .reject = .bltz 8 e := lookup 10 (by decide)
  have l11 : P.getD (e+11) .reject = .bltz 8 (e+12) := lookup 11 (by decide)
  have l12 : P.getD (e+12) .reject = .bltz 8 (e+8) := lookup 12 (by decide)
  have step (s : ℤ → BitVec w) (fuel : ℕ) (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) :
      EndStatement.exec P (fuel+10) e s =
        EndStatement.exec P fuel e (wordDivisionLoopNext s) := by
    by_cases h : (s 1 - s (s 7).toInt).toInt < 0
    all_goals
      simp only [EndStatement.exec, l0, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12,
        Int.reduceEq, hc, hj, h, ite_true, ite_false, wordDivisionLoopNext,
        not_true_eq_false, not_false_eq_true, and_false, and_true]
      congr 1
      funext x
      by_cases hx : x = 0 <;> simp [hx]
  induction n generalizing m with
  | zero =>
    obtain ⟨hc,hj⟩ := hstop
    simp only [Function.iterate_zero_apply] at hc hj
    simp only [Function.iterate_zero_apply, EndStatement.exec, l0, l1,
      not_lt.mpr hc, ite_false, hj, ite_true]
  | succ n ih =>
    obtain ⟨hc,hj⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t+(10*(n+1)+2) = (t+(10*n+2))+10 by omega, step m _ hc hj,
      Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

theorem wordDivisionLoopBlock_continue_scan {w : ℕ} (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (table : ℤ) (d n x : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 8 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < (wordDivisionTable d n).length),
      m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j])
    (hd : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionLoopBlock before.length ++ after
    ∃ result, EndStatement.exec P (t+(10*n+2)) before.length m =
      EndStatement.exec P t (before.length+13) result ∧
      result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 ∧
      result 5 = 0 ∧ result 4 = m 4 ∧ (∀ z, (z < 0 ∨ 8 ≤ z) → result z = m z) := by
  obtain ⟨hstep,hstop⟩ := wordDivisionLoop_guards m table n hw h₁ h₀ hc hp hj hn
  obtain ⟨hq',hr'⟩ := wordDivisionLoop_scan_result m table d n x hw hq hr h₁ h₀ hc hp ha ha' hx ht hd
  obtain ⟨h₄,h₅,_,_,hm⟩ := wordDivisionLoop_registers m table n n h₁ h₀ hc hp
  exact ⟨_, wordDivisionLoopBlock_continue before after m n t hstep hstop, hq', hr', h₅, h₄, hm⟩

theorem wordDivisionBuild_preserve_register {w : ℕ} (m : ℤ → BitVec w)
    (last z : ℤ) (d n i : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w last)
    (hlo : 8 ≤ last-n) (hhi : last < (2 : ℤ)^(w-1)) (hi : i ≤ n)
    (hz : z ≤ last-n ∨ last < z) (hz₂ : z ≠ 2) (hz₆ : z ≠ 6) (hz₇ : z ≠ 7) :
    (wordDivisionBuildNext^[i]) m z = m z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let s := (wordDivisionBuildNext^[i]) m
    obtain ⟨_,_,_,h₇,_,_⟩ := wordDivisionBuild_prefix m last d n i hw hd h₁ hc hp
      hlo hhi (by omega)
    have hiZ : (i : ℤ) < n := by exact_mod_cast (show i < n by omega)
    have ht : (s 7).toInt = last-i := by
      change (((wordDivisionBuildNext^[i]) m) 7).toInt = _
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    rw [Function.iterate_succ_apply']
    change wordDivisionBuildNext s z = _
    simpa [wordDivisionBuildNext, hz₂, hz₆, hz₇, ht, show z ≠ last-i by omega] using ih (by omega)

/-- Reload the negative count from cell 3 and advance the builder's
pointer from just before the table to its first entry. -/
def wordDivisionRewind : List EndStatement.Instr := [.add 6 3 5, .add 7 7 4]

theorem wordDivisionRewind_continue {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (h₀ : m 5 = 0)
    (hl : P.getD pc .reject = .add 6 3 5) (hr : P.getD (pc+1) .reject = .add 7 7 4) :
    EndStatement.exec P (t+2) pc m =
      EndStatement.exec P t (pc+2)
        (fun a => if a = 7 then m 7 + m 4 else if a = 6 then m 3 else m a) := by
  simp only [EndStatement.exec, hl, hr, Int.reduceEq, ite_false]
  have hz (u : BitVec w) : u + 0 = u := by simp
  rw [h₀, hz]

/-- Build the table, reset its cursor, and scan it without leaving the
surrounding RAM program. -/
def wordDivisionUnsigned (entry : ℕ) : List EndStatement.Instr :=
  wordDivisionBuildBlock entry ++ wordDivisionRewind ++ wordDivisionLoopBlock (entry+9)

theorem wordDivisionUnsigned_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (d n x t : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1)) (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionUnsigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+6)) before.length m =
      EndStatement.exec P t (before.length+22) result ∧
      result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 ∧
      result 5 = 0 ∧ result 8 = m 8 ∧ result 9 = m 9 ∧ result 4 = m 4 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ wordDivisionBuildBlock before.length
  let mid := pre ++ wordDivisionRewind
  let tail := wordDivisionLoopBlock mid.length ++ after
  let P := mid ++ tail
  have hpre : pre.length = before.length+7 := by simp [pre, wordDivisionBuildBlock]
  have hmid : mid.length = before.length+9 := by simp [mid, hpre, wordDivisionRewind]
  have hP : before ++ wordDivisionUnsigned before.length ++ after = P := by
    unfold P tail
    rw [hmid]
    simp [wordDivisionUnsigned, mid, pre, List.append_assoc]
  dsimp only
  rw [hP]
  let built := (wordDivisionBuildNext^[n]) m
  obtain ⟨hb_step,hb_stop,h_table⟩ :=
    wordDivisionBuild_table_spec m table d n hw hd h₁ hc hp hj (by omega) ha' hn
  have hb := wordDivisionBuildBlock_continue before (wordDivisionRewind ++ tail)
    m n (t+(10*n+2)+2) hb_step hb_stop
  have hbuild : EndStatement.exec P (t+(16*n+6)) before.length m =
      EndStatement.exec P (t+(10*n+2)+2) pre.length built := by
    rw [show t+(16*n+6) = (t+(10*n+2)+2)+(6*n+2) by omega]
    simpa only [P, mid, pre, built, hpre, List.append_assoc] using hb
  have hold (z : ℤ) (hz : z ≤ 9) (h₂ : z ≠ 2) (h₆ : z ≠ 6) (h₇ : z ≠ 7) :
      built z = m z :=
    wordDivisionBuild_preserve_register m (table+n-1) z d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl (Or.inl (by omega)) h₂ h₆ h₇
  have bp : built 7 = BitVec.ofInt w (table-1) := by
    obtain ⟨_,_,_,hh,_,_⟩ := wordDivisionBuild_prefix m (table+n-1) d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl
    rw [show table+(n : ℤ)-1-n = table-1 by ring] at hh
    exact hh
  let ready := fun a => if a = 7 then built 7 + built 4 else if a = 6 then built 3 else built a
  have br (z : ℤ) (hz : z ≤ 9) (h₂ : z ≠ 2) (h₆ : z ≠ 6) (h₇ : z ≠ 7) :
      ready z = m z := by simp [ready, h₆, h₇, hold z hz h₂ h₆ h₇]
  have p0 : P.getD pre.length .reject = .add 6 3 5 := by
    simp [P, mid, wordDivisionRewind, List.append_assoc, List.getD]
  have p1 : P.getD (pre.length+1) .reject = .add 7 7 4 := by
    simp [P, mid, wordDivisionRewind, List.append_assoc, List.getD]
  have hrewind := wordDivisionRewind_continue P pre.length (t+(10*n+2)) built
    ((hold 5 (by decide) (by decide) (by decide) (by decide)).trans h₀) p0 p1
  have hrw : EndStatement.exec P (t+(10*n+2)+2) pre.length built =
      EndStatement.exec P (t+(10*n+2)) mid.length ready := by
    simpa only [hmid, hpre, Nat.add_assoc, ready] using hrewind
  have hrp : ready 7 = BitVec.ofInt w table := by
    change built 7 + built 4 = _
    rw [bp, hold 4 (by decide) (by decide) (by decide) (by decide),
      h₁, ← BitVec.ofInt_add, sub_add_cancel]
  have hrc : ready 6 = BitVec.ofInt w (-(n : ℤ)) := by
    simpa [ready, Int.reduceEq, hold 3 (by decide) (by decide) (by decide) (by decide)] using hs
  have ht' (j) (h : j < (wordDivisionTable d n).length) :
      ready (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j] := by
    simpa [ready, built, show table+(j : ℤ) ≠ 7 by omega, show table+(j : ℤ) ≠ 6 by omega]
      using h_table j h
  obtain ⟨r, he, hq', hr', hzero, hconst, hsurvive⟩ := wordDivisionLoopBlock_continue_scan mid after t ready table d n x hw
    ((br 0 (by decide) (by decide) (by decide) (by decide)).trans hq)
    ((br 1 (by decide) (by decide) (by decide) (by decide)).trans hr)
    ((br 4 (by decide) (by decide) (by decide) (by decide)).trans h₁)
    ((br 5 (by decide) (by decide) (by decide) (by decide)).trans h₀) hrc hrp
    (by rw [br 8 (by decide) (by decide) (by decide) (by decide)]; exact hj)
    hn (by omega) ha' hx ht' hfit
  refine ⟨r, hbuild.trans (hrw.trans ?_), hq', hr', hzero,
    (hsurvive 8 (by decide)).trans (br 8 (by decide) (by decide) (by decide) (by decide)),
    (hsurvive 9 (by decide)).trans (br 9 (by decide) (by decide) (by decide) (by decide)),
    hconst.trans (br 4 (by decide) (by decide) (by decide) (by decide)), ?_⟩
  swap
  · intro z hz hout
    have hm := wordDivisionBuild_preserve_register m (table+n-1) z d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    exact (hsurvive z hz).trans (by simpa [ready, show z ≠ 7 by omega, show z ≠ 6 by omega] using hm)
  simpa only [P, tail, List.append_assoc, hmid, Nat.add_assoc] using he

/-- Save the original numerator in cell 9 and leave its magnitude in
cell 1. Cell 8 supplies the negative word used for unconditional jumps. -/
def wordDivisionMagnitudeBlock (entry : ℕ) : List EndStatement.Instr :=
  [.add 9 1 5, .bltz 9 (entry+4), .bltz 8 (entry+3), .bltz 8 (entry+6), .sub 1 5 1, .bltz 8 (entry+6)]

theorem wordDivisionMagnitudeBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (x : ℤ) (t : ℕ) (hw : 0 < w)
    (h₀ : m 5 = 0) (hj : (m 8).toInt < 0) (hx : m 1 = BitVec.ofInt w x)
    (hlo : -(2 : ℤ)^(w-1) ≤ x) (hhi : x < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionMagnitudeBlock before.length ++ after
    EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+6)
        (fun a => if a = 1 then BitVec.ofInt w x.natAbs else if a = 9 then m 1 else m a) := by
  let e := before.length
  let P := before ++ wordDivisionMagnitudeBlock e ++ after
  have lookup (i : ℕ) (hi : i < 6) :
      P.getD (e+i) .reject = (wordDivisionMagnitudeBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionMagnitudeBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+6) _
  clear_value P
  have l0 : P.getD e .reject = .add 9 1 5 := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 9 (e+4) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .bltz 8 (e+3) := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .bltz 8 (e+6) := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 1 5 1 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .bltz 8 (e+6) := lookup 5 (by decide)
  have hzero (u : BitVec w) : u + 0 = u := by simp
  have ht : (m 1).toInt = x := by rw [hx, BitVec.toInt_ofInt_eq_self hw hlo hhi]
  by_cases h : x < 0
  · have hmag : 0 - m 1 = BitVec.ofInt w x.natAbs := by
      rw [hx, Int.natCast_natAbs, abs_of_neg h, BitVec.ofInt_neg]
      simp
    simp only [EndStatement.exec, l0, l1, l4, l5, Int.reduceEq, ite_true, ite_false,
      h₀, hzero, ht, h, hj, hmag]
  · simp only [EndStatement.exec, l0, l1, l2, l3, Int.reduceEq, ite_true, ite_false,
      h₀, hzero, ht, h, hj]
    congr 1
    funext a
    by_cases ha : a = 1
    · subst a
      simpa [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)] using hx
    · simp [ha]

/-- Restore the sign from cell 9 to the quotient in cell zero. -/
def wordDivisionRestoreBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 9 (entry+3), .bltz 8 (entry+2), .bltz 8 (entry+5), .sub 0 5 0, .bltz 8 (entry+5)]

theorem wordDivisionRestoreBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (x : ℤ) (q t : ℕ)
    (h₀ : m 5 = 0) (hj : (m 8).toInt < 0) (hx : (m 9).toInt = x)
    (hq : m 0 = BitVec.ofInt w q) :
    let P := before ++ wordDivisionRestoreBlock before.length ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+5)
        (fun a => if a = 0 then BitVec.ofInt w (if x < 0 then -(q : ℤ) else q) else m a) := by
  let e := before.length
  let P := before ++ wordDivisionRestoreBlock e ++ after
  have lookup (i : ℕ) (hi : i < 5) :
      P.getD (e+i) .reject = (wordDivisionRestoreBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionRestoreBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+5) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 9 (e+3) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+2) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .bltz 8 (e+5) := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .sub 0 5 0 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .bltz 8 (e+5) := lookup 4 (by decide)
  by_cases h : x < 0
  · have hneg : m 5 - m 0 = BitVec.ofInt w (-(q : ℤ)) := by simp [h₀, hq, BitVec.ofInt_neg]
    simp only [EndStatement.exec, l0, l3, l4, hx, h, ite_true,
      Int.reduceEq, ite_false, hj, hneg]
  · simp only [EndStatement.exec, l0, l1, l2, hx, h, ite_false, hj, ite_true]
    congr 1
    funext a
    by_cases ha : a = 0 <;> simp [ha, hq]

/-- The complete callable exact divider, including sign handling and
scratch-table construction. -/
def wordDivisionSigned (entry : ℕ) : List EndStatement.Instr :=
  wordDivisionMagnitudeBlock entry ++ wordDivisionUnsigned (entry+6) ++
    wordDivisionRestoreBlock (entry+28)

theorem wordDivisionSigned_continue_exact_frame {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table x y : ℤ) (d n t : ℕ) (hw : 0 < w)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^n)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionSigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+13)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧ result 0 = BitVec.ofInt w y ∧
      (∀ z, (z < 0 ∨ 10 ≤ z) → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ wordDivisionMagnitudeBlock before.length
  let mid := pre ++ wordDivisionUnsigned pre.length
  let tail := wordDivisionRestoreBlock mid.length ++ after
  let P := mid ++ tail
  have hpre : pre.length = before.length+6 := by simp [pre, wordDivisionMagnitudeBlock]
  have hmid : mid.length = before.length+28 := by
    simp [mid, hpre, wordDivisionUnsigned, wordDivisionBuildBlock, wordDivisionRewind,
      wordDivisionLoopBlock, Nat.add_assoc]
  have hP : before ++ wordDivisionSigned before.length ++ after = P := by
    unfold P tail
    rw [hmid]
    simp [wordDivisionSigned, mid, hpre, pre, List.append_assoc]
  have habs : |x| < (2 : ℤ)^(w-1) := by simpa only [Int.natCast_natAbs] using hx
  have ⟨hlo,hhi⟩ := abs_lt.mp habs
  let ready := fun a => if a = 1 then BitVec.ofInt w x.natAbs else if a = 9 then m 1 else m a
  have hmag := wordDivisionMagnitudeBlock_continue before
    (wordDivisionUnsigned pre.length ++ tail) m x (t+3+(16*n+6)) hw h₀ hj hr hlo.le hhi
  have hfirst : EndStatement.exec P (t+(16*n+13)) before.length m =
      EndStatement.exec P (t+3+(16*n+6)) pre.length ready := by
    rw [show t+(16*n+13) = t+3+(16*n+6)+4 by omega]
    simpa only [P, mid, pre, List.append_assoc, hpre, ready] using hmag
  obtain ⟨s, hscan, hsq, _, hsz, hsj, hsign, _, hframe⟩ :=
    wordDivisionUnsigned_continue pre tail ready table d n x.natAbs (t+3) hw
      (by simpa [ready] using hq) (by simp [ready])
      (by simpa [ready] using hd) (by simpa [ready] using hs)
      (by simpa [ready] using h₁) (by simpa [ready] using h₀)
      (by simpa [ready] using hc) (by simpa [ready] using hp)
      (by simpa [ready] using hj) hn ha ha' hx hfit
  have hsign' : (s 9).toInt = x := by
    rw [hsign]
    change (m 1).toInt = x
    rw [hr, BitVec.toInt_ofInt_eq_self hw hlo.le hhi]
  have hend := wordDivisionRestoreBlock_continue mid after s x
    (wordDivisionScan d n x.natAbs).1 t hsz (by simpa [hsj, ready] using hj) hsign' hsq
  have hmiddle : EndStatement.exec P (t+3+(16*n+6)) pre.length ready =
      EndStatement.exec P (t+3) mid.length s := by
    have hpos : mid.length = pre.length+22 := by omega
    simpa only [P, mid, List.append_assoc, ← hpos] using hscan
  have hquot : wordExactDivision d n x = y := by
    rw [hdiv]
    exact wordExactDivision_mul d n y hdpos hy
  dsimp only
  rw [hP]
  refine ⟨fun a => if a = 0 then BitVec.ofInt w (wordExactDivision d n x) else s a,
    hfirst.trans (hmiddle.trans ?_), ?_, ?_⟩
  · simpa only [P, tail, hmid, Nat.add_assoc, List.append_assoc, wordExactDivision] using hend
  · change BitVec.ofInt w (wordExactDivision d n x) = _
    rw [hquot]

  · intro z hz hsep
    have hz0 : z ≠ 0 := by omega
    have hz1 : z ≠ 1 := by omega
    have hz9 : z ≠ 9 := by omega
    simpa [hz0, ready, hz1, hz9] using hframe z (by omega) hsep

theorem wordDivisionSigned_continue_exact {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table x y : ℤ) (d n t : ℕ) (hw : 0 < w)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^n)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionSigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+13)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧ result 0 = BitVec.ofInt w y := by
  obtain ⟨result, he, hy', _⟩ :=
    wordDivisionSigned_continue_exact_frame before after m table x y d n t hw
      hdiv hdpos hy hq hr hd hs h₁ h₀ hc hp hj hn ha ha' hx hfit
  exact ⟨result, he, hy'⟩

theorem wordDivisionTable_le_largest {d n e : ℕ} (he : e ∈ wordDivisionTable d n) :
    e ≤ d * 2^(n-1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rw [wordDivisionTable_get d n i hi]
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- Decode a scaled tensor output with actual leaderboard RAM
instructions and resume with the signed matrix entry. -/
theorem RectangularBilinearFormula.evalPowerArray_ram_decode
    {i₀ k₀ j₀ r₀ w : ℕ}
    (f : RectangularBilinearFormula ℤ (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (scale bits : ℕ) (hs : 0 < scale)
    (hf : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then (scale : ℤ) else 0)
    (n : ℕ) (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) ℤ)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) ℤ)
    (i : Fin n → Fin i₀) (j : Fin n → Fin j₀)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (table : ℤ)
    (t : ℕ) (hw : 0 < w)
    (hdepth : ((A * B) i j).natAbs < 2^bits)
    (hword : ((f.evalPowerArray n A B i j).natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hmax : ((scale^n * 2^(bits-1) : ℕ) : ℤ) < (2 : ℤ)^(w-1))
    (hq : m 0 = BitVec.ofInt w 0)
    (hr : m 1 = BitVec.ofInt w (f.evalPowerArray n A B i j))
    (hd : m 2 = BitVec.ofInt w ((scale^n : ℕ) : ℤ))
    (hc₁ : m 3 = BitVec.ofInt w (-(bits : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc₂ : m 6 = BitVec.ofInt w (-(bits : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+bits-1)) (hj : (m 8).toInt < 0)
    (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionSigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*bits+13)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧ (result 0).toInt = (A * B) i j := by
  let x := f.evalPowerArray n A B i j
  let y := (A * B) i j
  have heq : x = ((scale^n : ℕ) : ℤ) * y := by
    dsimp [x, y]
    rw [f.evalPowerArray_eq, f.evalPower_eq,
      (f.power n).eval_scaled ((scale : ℤ)^n) (f.power_coeff_scaled (scale : ℤ) hf n)]
  have hpos : 0 < scale^n := pow_pos hs n
  have hfit (e : ℕ) (he : e ∈ wordDivisionTable (scale^n) bits) :
      (e : ℤ) < (2 : ℤ)^(w-1) :=
    (by exact_mod_cast wordDivisionTable_le_largest he :
      (e : ℤ) ≤ ((scale^n * 2^(bits-1) : ℕ) : ℤ)).trans_lt hmax
  obtain ⟨result,hexec,hresult⟩ := wordDivisionSigned_continue_exact before after m table x y
    (scale^n) bits t hw heq hpos hdepth hq hr hd hc₁ h₁ h₀ hc₂ hp hj hn ha ha' hword hfit
  have hmag : x.natAbs = scale^n * y.natAbs := by
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
  have hle : y.natAbs ≤ x.natAbs := by
    rw [hmag]
    simpa using Nat.mul_le_mul_right y.natAbs hpos
  have habs : |y| < (2 : ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact (by exact_mod_cast hle : (y.natAbs : ℤ) ≤ x.natAbs).trans_lt hword
  exact ⟨result, hexec, hresult ▸ BitVec.toInt_ofInt_eq_self hw
    (abs_lt.mp habs).1.le (abs_lt.mp habs).2⟩

/-- Count only the doublings whose denominators are at most the
numerator. The fuel caps the search without using integer division. -/
def wordDivisionDepth (d x : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel+1 => if d ≤ x then (wordDivisionDepth (2*d) x fuel).succ else 0

theorem wordDivisionDepth_spec (d x fuel : ℕ) (h : x < d*2^fuel) :
    let k := wordDivisionDepth d x fuel
    k ≤ fuel ∧ x < d*2^k ∧ ∀ j < k, d*2^j ≤ x := by
  induction fuel generalizing d with
  | zero => simpa [wordDivisionDepth] using h
  | succ fuel ih =>
    by_cases hd : d ≤ x
    · have hh : x < (2*d)*2^fuel := by
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      obtain ⟨hk, hstop, hkeep⟩ := ih (2*d) hh
      simp only [wordDivisionDepth, hd, ite_true]
      refine ⟨Nat.succ_le_succ hk, ?_, ?_⟩
      · simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstop
      · intro j hj
        cases j with
        | zero => simpa using hd
        | succ j =>
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
            hkeep j (Nat.lt_of_succ_lt_succ hj)
    · simpa [wordDivisionDepth, hd] using Nat.lt_of_not_ge hd

/-- The scan depth is at most the numerator's bit length. Every stored
denominator fits whenever the numerator fits. -/
theorem wordDivisionDepth_bits (d x : ℕ) (hd : 0 < d) :
    let fuel := (Nat.log 2 x).succ
    let k := wordDivisionDepth d x fuel
    k ≤ fuel ∧ (wordDivisionScan d k x).1 = x / d ∧
      ∀ e ∈ wordDivisionTable d k, e ≤ x := by
  dsimp only
  have h : x < d * 2^(Nat.log 2 x).succ :=
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) x).trans_le
      (by simpa using Nat.mul_le_mul_right (2 ^ (Nat.log 2 x).succ) hd)
  obtain ⟨hk, hstop, hkeep⟩ := wordDivisionDepth_spec d x _ h
  refine ⟨hk, wordDivisionScan_quotient d _ x hstop, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rw [wordDivisionTable_get _ _ _ hi]
  rw [wordDivisionTable_length] at hi
  exact hkeep _ (by omega)

/-- For exact signed division, the chosen depth supplies both the
quotient capacity and the table-word condition of the callable RAM. -/
theorem wordDivisionDepth_exact (d : ℕ) (y : ℤ) (hd : 0 < d) :
    let x := ((d : ℤ)*y).natAbs
    let fuel := (Nat.log 2 x).succ
    let k := wordDivisionDepth d x fuel
    y.natAbs < 2^k ∧ (∀ e ∈ wordDivisionTable d k, e ≤ x) ∧ k ≤ fuel := by
  let x := ((d : ℤ)*y).natAbs
  let fuel := (Nat.log 2 x).succ
  have h : x < d * 2^fuel :=
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) x).trans_le
      (by simpa [fuel] using Nat.mul_le_mul_right (2^fuel) hd)
  obtain ⟨_, hstop, _⟩ := wordDivisionDepth_spec d x fuel h
  obtain ⟨hk, _, htable⟩ := wordDivisionDepth_bits d x hd
  have hm : x = d * y.natAbs := by simp [x, Int.natAbs_mul]
  have hmul : d * y.natAbs < d * 2^(wordDivisionDepth d x fuel) :=
    hm.symm.trans_lt hstop
  exact ⟨Nat.lt_of_mul_lt_mul_left hmul, htable, hk⟩

/-- Evaluate little-endian radix digits. -/
def radixDigitsValue (radix : ℕ) : List ℕ → ℕ
  | [] => 0
  | digit :: higher => digit + radix * radixDigitsValue radix higher

/-- Divide a multiword natural by a positive divisor. The division at
each digit uses only the previous remainder and the current digit. -/
def radixDivide (radix divisor : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | digit :: higher =>
    let (quotient, remainder) := radixDivide radix divisor higher
    let current := digit + radix * remainder
    (current / divisor :: quotient, current % divisor)

theorem radixDivide_current_lt (radix divisor digit remainder : ℕ)
    (hdigit : digit < radix) (hr : remainder < divisor) :
    digit + radix * remainder < radix * divisor := by
  have h := Nat.mul_le_mul_left radix (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at h
  omega

/-- Fit the per-digit division input in a signed machine word. -/
theorem radixDivide_current_fits (radix divisor digit remainder w : ℕ)
    (hdigit : digit < radix) (hr : remainder < divisor)
    (hword : radix * divisor ≤ 2 ^ (w - 1)) :
    digit + radix * remainder < 2 ^ (w - 1) :=
  (radixDivide_current_lt radix divisor digit remainder hdigit hr).trans_le hword

theorem radixDivide_spec (radix divisor : ℕ) (hd : 0 < divisor) (digits : List ℕ)
    (valid : ∀ digit ∈ digits, digit < radix) :
    let result := radixDivide radix divisor digits
    radixDigitsValue radix digits = radixDigitsValue radix result.1 * divisor + result.2 ∧
      result.2 < divisor ∧
      result.1.length = digits.length ∧
      ∀ digit ∈ result.1, digit < radix := by
  induction digits with
  | nil => simp [radixDivide, radixDigitsValue, hd]
  | cons digit higher ih =>
    have hhigh : ∀ d ∈ higher, d < radix := fun d h => valid d (List.mem_cons_of_mem _ h)
    obtain ⟨value, remainder, length, digitBound⟩ := ih hhigh
    let q := (radixDivide radix divisor higher).1
    let r := (radixDivide radix divisor higher).2
    let current := digit + radix * r
    change radixDigitsValue radix (digit :: higher) =
        radixDigitsValue radix (current / divisor :: q) * divisor + current % divisor ∧
      current % divisor < divisor ∧
      (current / divisor :: q).length = (digit :: higher).length ∧
      ∀ d ∈ current / divisor :: q, d < radix
    have hwidth : current < radix * divisor :=
      radixDivide_current_lt radix divisor digit r (valid digit List.mem_cons_self) remainder
    refine ⟨?_, Nat.mod_lt _ hd, by simpa [q] using length, ?_⟩
    · have hcurrent := Nat.mod_add_div current divisor
      change radixDigitsValue radix higher = radixDigitsValue radix q * divisor + r at value
      simp only [radixDigitsValue, value]
      calc
        _ = radix * radixDigitsValue radix q * divisor + current := by dsimp [current]; ring
        _ = _ := by
          nth_rw 1 [← hcurrent]
          ring
    · intro d h
      rcases List.mem_cons.mp h with h | h
      · subst d
        exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [Nat.mul_comm] using hwidth)
      · exact digitBound d h

/-- Visit the digits from high to low, accumulating the quotient in
little-endian order. This is the order used by the in-place word loop. -/
def radixDivideStep (radix divisor : ℕ) (state : List ℕ × ℕ) (digit : ℕ) :
    List ℕ × ℕ :=
  let current := digit + radix * state.2
  (current / divisor :: state.1, current % divisor)

theorem radixDivide_eq_reverse_fold (radix divisor : ℕ) (digits : List ℕ) :
    radixDivide radix divisor digits =
      digits.reverse.foldl (radixDivideStep radix divisor) ([], 0) := by
  induction digits with
  | nil => rfl
  | cons digit higher ih =>
    rw [List.reverse_cons, List.foldl_append, ← ih]
    cases h : radixDivide radix divisor higher
    simp [radixDivide, h, radixDivideStep]

private theorem wordDivisionScan_eq_div_mod (d n x : ℕ) (h : x < d * 2 ^ n) :
    wordDivisionScan d n x = (x / d, x % d) := by
  have hs := wordDivisionScan_spec d n x h
  cases he : wordDivisionScan d n x with
  | mk q r =>
    rw [he] at hs
    obtain ⟨hv, hr⟩ := hs
    have hq : x / d = q := Nat.div_eq_of_lt_le (by rw [hv, Nat.mul_comm d q]; omega)
      (by rw [hv, Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega)
    have hm : x % d = r := by
      rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [hq, hm]

/-- The unsigned divider returns both the tile coordinate and its local
offset whenever the numerator fits in the supplied division depth. -/
theorem wordDivisionUnsigned_continue_divmod {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (d n x t : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1)) (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hdepth : x < d * 2^n) :
    let P := before ++ wordDivisionUnsigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+6)) before.length m =
      EndStatement.exec P t (before.length+22) result ∧
      result 0 = BitVec.ofInt w (x / d : ℕ) ∧
      result 1 = BitVec.ofInt w (x % d : ℕ) ∧
      result 5 = 0 ∧ result 8 = m 8 ∧ result 9 = m 9 ∧ result 4 = m 4 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → (z < table ∨ table+n ≤ z) → result z = m z) := by
  simpa only [wordDivisionScan_eq_div_mod d n x hdepth] using
    wordDivisionUnsigned_continue before after m table d n x t hw hq hr hd hs h₁ h₀
      hc hp hj hn ha ha' hx hfit

/-- Load a radix dividend from digit, radix, and carried remainder registers. -/
def radixWordDividend : List EndStatement.Instr :=
  [.mul 12 10 11, .add 1 1 12]

/-- Run one radix digit through the verified unsigned divider. Register 0
receives the quotient digit and register 1 the next carried remainder. -/
theorem radixWordDivideDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (d radix digit remainder n t : ℕ)
    (hw : 0 < w) (hdigit : digit < radix) (hremainder : remainder < d)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w digit)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hradix : m 10 = BitVec.ofInt w radix) (hrem : m 11 = BitVec.ofInt w remainder) :
    let pre := before ++ radixWordDividend
    let P := pre ++ wordDivisionUnsigned pre.length ++ after
    let current := digit + radix * remainder
    ∃ result, EndStatement.exec P (t+(16*n+8)) before.length m =
      EndStatement.exec P t (before.length+24) result ∧
      result 0 = BitVec.ofInt w (current / d : ℕ) ∧
      result 1 = BitVec.ofInt w (current % d : ℕ) ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 12 → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ radixWordDividend
  let P := pre ++ wordDivisionUnsigned pre.length ++ after
  let current := digit + radix * remainder
  let loaded : ℤ → BitVec w := fun z =>
    if z = 1 then m 1 + m 10 * m 11
    else if z = 12 then m 10 * m 11 else m z
  have hpre : pre.length = before.length + 2 := by simp [pre, radixWordDividend]
  have hmul : P.getD before.length .reject = .mul 12 10 11 := by
    simp [P, pre, radixWordDividend, List.append_assoc, List.getD_append_right]
  have hadd : P.getD (before.length+1) .reject = .add 1 1 12 := by
    simp [P, pre, radixWordDividend, List.append_assoc, List.getD_append_right]
  have hload : loaded 1 = BitVec.ofInt w current := by
    simp only [loaded, if_pos rfl, hr, hradix, hrem, ← BitVec.ofInt_mul,
      ← BitVec.ofInt_add, current, Nat.cast_add, Nat.cast_mul]
  have hbound := radixDivide_current_lt radix d digit remainder hdigit hremainder
  have hscan : current < d * 2 ^ n :=
    hbound.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right d hnradix)
  have hfits : (current : ℤ) < (2 : ℤ) ^ (w-1) := by exact_mod_cast hbound.trans_le hword
  obtain ⟨result, hexec, hquotient, hremout, hzero, _, _, hconst, hframe⟩ :=
    wordDivisionUnsigned_continue pre after loaded table d n current t hw
      (by simpa [loaded] using hq) hload (by simpa [loaded] using hd)
      (by simpa [loaded] using hs) (by simpa [loaded] using h₁)
      (by simpa [loaded] using h₀) (by simpa [loaded] using hc)
      (by simpa [loaded] using hp) (by simpa [loaded] using hj) hn ha ha' hfits hfit
  rw [wordDivisionScan_eq_div_mod d n current hscan] at hquotient hremout
  refine ⟨result, ?_, hquotient, hremout,
    hconst.trans (by simp [loaded]), hzero.trans h₀.symm, ?_⟩
  swap
  · intro z hz hz12 hout
    exact (hframe z hz hout).trans (by simp [loaded, hz12, show z ≠ 1 by omega])
  change EndStatement.exec P (t+(16*n+8)) before.length m =
    EndStatement.exec P t (before.length+24) result
  rw [show t+(16*n+8) = (t+(16*n+6))+2 by omega]
  rw [wordDotStep_continue P before.length _ 1 10 11 12 m (by decide) hmul hadd]
  simpa [P, hpre, Nat.add_assoc, loaded] using hexec

/-- Save the carried remainder, load the next digit through register
13, and reset the registers consumed by unsigned division. Registers
14 and 15 hold the negative scan depth and the initial table pointer. -/
def radixWordLoadDigit : List EndStatement.Instr :=
  [.add 11 1 5, .load 1 13, .sub 0 5 5, .add 3 14 5, .add 6 14 5, .add 7 15 5]

theorem radixWordLoadDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (zero : m 5 = 0)
    (hsource : (m 13).toInt ≠ 11) :
    let P := before ++ radixWordLoadDigit ++ after
    let prepared : ℤ → BitVec w := fun z =>
      if z = 0 then 0
      else if z = 1 then m (m 13).toInt
      else if z = 3 ∨ z = 6 then m 14
      else if z = 7 then m 15
      else if z = 11 then m 1
      else m z
    EndStatement.exec P (t+6) before.length m =
      EndStatement.exec P t (before.length+6) prepared := by
  let P := before ++ radixWordLoadDigit ++ after
  have h₀ : P.getD before.length .reject = .add 11 1 5 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  have h₁ : P.getD (before.length+1) .reject = .load 1 13 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  have h₂ : P.getD (before.length+2) .reject = .sub 0 5 5 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  have h₃ : P.getD (before.length+3) .reject = .add 3 14 5 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  have h₄ : P.getD (before.length+4) .reject = .add 6 14 5 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  have h₅ : P.getD (before.length+5) .reject = .add 7 15 5 := by
    simp [P, radixWordLoadDigit, List.append_assoc]
  dsimp only
  change EndStatement.exec P (t+6) before.length m = _
  simp only [EndStatement.exec, h₀, h₁, h₂, h₃, h₄, h₅, Nat.add_assoc, Int.reduceEq,
    if_false, if_pos, BitVec.sub_self, zero, BitVec.add_zero]
  congr 1
  funext z
  by_cases hz₀ : z = 0 <;> by_cases hz₁ : z = 1 <;> by_cases hz₃ : z = 3 <;>
    by_cases hz₆ : z = 6 <;> by_cases hz₇ : z = 7 <;> by_cases hz₁₁ : z = 11 <;>
    simp_all

/-- Load one digit from memory and return its quotient and remainder. -/
theorem radixWordLoadAndDivide_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (d radix digit remainder n t : ℕ)
    (hw : 0 < w) (hdigit : digit < radix) (hremainder : remainder < d)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hcarry : m 1 = BitVec.ofInt w remainder)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hradix : m 10 = BitVec.ofInt w radix)
    (hsource : (m 13).toInt ≠ 11) (hinput : m (m 13).toInt = BitVec.ofInt w digit)
    (hdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (hpointer : m 15 = BitVec.ofInt w (table+n-1)) :
    let pre := before ++ radixWordLoadDigit
    let divide := pre ++ radixWordDividend
    let P := divide ++ wordDivisionUnsigned divide.length ++ after
    let current := digit + radix * remainder
    ∃ result, EndStatement.exec P (t+(16*n+14)) before.length m =
      EndStatement.exec P t (before.length+30) result ∧
      result 0 = BitVec.ofInt w (current / d : ℕ) ∧
      result 1 = BitVec.ofInt w (current % d : ℕ) ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ radixWordLoadDigit
  let divide := pre ++ radixWordDividend
  let P := divide ++ wordDivisionUnsigned divide.length ++ after
  let prepared : ℤ → BitVec w := fun z =>
    if z = 0 then 0
    else if z = 1 then m (m 13).toInt
    else if z = 3 ∨ z = 6 then m 14
    else if z = 7 then m 15
    else if z = 11 then m 1
    else m z
  have hpre : pre.length = before.length + 6 := by simp [pre, radixWordLoadDigit]
  have hload : EndStatement.exec P (t+(16*n+14)) before.length m =
      EndStatement.exec P (t+(16*n+8)) pre.length prepared := by
    have h := radixWordLoadDigit_continue before
      (radixWordDividend ++ wordDivisionUnsigned divide.length ++ after)
      m (t+(16*n+8)) h₀ hsource
    simpa [P, divide, pre, prepared, List.append_assoc, Nat.add_assoc, radixWordLoadDigit] using h
  obtain ⟨result, hexec, hquotient, hremout, hconst, hzero, hframe⟩ :=
    radixWordDivideDigit_continue pre after prepared table d radix digit remainder n t
      hw hdigit hremainder hnradix hword
      (by simp [prepared]) (by simpa [prepared] using hinput) (by simpa [prepared] using hd)
      (by simpa [prepared] using hdepth) (by simpa [prepared] using h₁)
      (by simpa [prepared] using h₀) (by simpa [prepared] using hdepth)
      (by simpa [prepared] using hpointer) (by simpa [prepared] using hj)
      hn ha ha' hfit (by simpa [prepared] using hradix) (by simpa [prepared] using hcarry)
  refine ⟨result, ?_, hquotient, hremout,
    hconst.trans (by simp [prepared]), hzero.trans (by simp [prepared]), ?_⟩
  swap
  · intro z hz hz11 hz12 hout
    exact (hframe z hz hz12 hout).trans (by
      simp [prepared, hz11, show z ≠ 0 by omega, show z ≠ 1 by omega,
        show z ≠ 3 by omega, show z ≠ 6 by omega, show z ≠ 7 by omega])
  change EndStatement.exec P (t+(16*n+14)) before.length m =
    EndStatement.exec P t (before.length+30) result
  rw [hload]
  simpa [P, divide, hpre, Nat.add_assoc] using hexec

/-- Write a quotient digit in place, then move from the current digit
to the next lower digit. -/
def radixWordStoreDigit : List EndStatement.Instr :=
  [.store 13 0, .sub 13 13 4]

theorem radixWordStoreDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (t : ℕ) (address : ℤ)
    (haddr : (m 13).toInt = address) (hone : m 4 = BitVec.ofInt w 1)
    (hreg : address ≠ 13) (hconst : address ≠ 4) :
    let P := before ++ radixWordStoreDigit ++ after
    let stored : ℤ → BitVec w := fun z =>
      if z = 13 then BitVec.ofInt w (address - 1)
      else if z = address then m 0 else m z
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) stored := by
  let P := before ++ radixWordStoreDigit ++ after
  have h₀ : P.getD before.length .reject = .store 13 0 := by
    simp [P, radixWordStoreDigit, List.append_assoc]
  have h₁ : P.getD (before.length+1) .reject = .sub 13 13 4 := by
    simp [P, radixWordStoreDigit, List.append_assoc]
  have hp : m 13 = BitVec.ofInt w address := by rw [← haddr, BitVec.ofInt_toInt]
  dsimp only
  change EndStatement.exec P (t+2) before.length m = _
  have hround : (BitVec.ofInt w address).toInt = address := hp ▸ haddr
  simp only [EndStatement.exec, h₀, h₁, hround, Ne.symm hreg, Ne.symm hconst, if_false,
    hone, hp, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg,
    Nat.add_assoc]
  rfl

/-- One in-place radix digit iteration. Register 16 holds the divisor
so it can be restored after the unsigned divider uses register 2. -/
def radixWordIteration (entry : ℕ) : List EndStatement.Instr :=
  radixWordLoadDigit ++ radixWordDividend ++ wordDivisionUnsigned (entry+8) ++
    radixWordStoreDigit ++ [.add 2 16 5]

theorem radixWordIteration_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table address : ℤ) (d radix digit remainder n t : ℕ)
    (hw : 0 < w) (hdigit : digit < radix) (hremainder : remainder < d)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hcarry : m 1 = BitVec.ofInt w remainder)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 16 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hradix : m 10 = BitVec.ofInt w radix)
    (hsource : (m 13).toInt = address) (hinput : m address = BitVec.ofInt w digit)
    (hdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (hpointer : m 15 = BitVec.ofInt w (table+n-1))
    (hdivisor : m 16 = BitVec.ofInt w d)
    (haddress : 17 ≤ address) (hdisjoint : address < table ∨ table+n ≤ address) :
    let P := before ++ radixWordIteration before.length ++ after
    let current := digit + radix * remainder
    ∃ result, EndStatement.exec P (t+(16*n+17)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧
      result address = BitVec.ofInt w (current / d : ℕ) ∧
      result 1 = BitVec.ofInt w (current % d : ℕ) ∧
      result 2 = m 2 ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      result 13 = BitVec.ofInt w (address-1) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ address →
        (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ radixWordLoadDigit ++ radixWordDividend
  let mid := pre ++ wordDivisionUnsigned (before.length+8)
  let tail := [.add 2 16 5] ++ after
  let P := (mid ++ radixWordStoreDigit) ++ tail
  have hpre : pre.length = before.length + 8 := by
    simp [pre, radixWordLoadDigit, radixWordDividend, Nat.add_assoc]
  have hmid : mid.length = before.length + 30 := by
    simp [mid, hpre, wordDivisionUnsigned, wordDivisionBuildBlock, wordDivisionRewind,
      wordDivisionLoopBlock, Nat.add_assoc]
  have hP : before ++ radixWordIteration before.length ++ after = P := by
    simp [P, mid, pre, tail, radixWordIteration, List.append_assoc]
  let current := digit + radix * remainder
  obtain ⟨divided, hexec, hq, hr, hfour, hzero, hframe⟩ :=
    radixWordLoadAndDivide_continue before (radixWordStoreDigit ++ tail) m
      table d radix digit remainder n (t+3) hw hdigit hremainder hnradix hword
      hcarry hd h₁ h₀ hj hn (by omega) ha' hfit hradix (by omega)
      (hsource.symm ▸ hinput) hdepth hpointer
  have hfirst : EndStatement.exec P (t+(16*n+17)) before.length m =
      EndStatement.exec P (t+3) mid.length divided := by
    have htime : t+(16*n+17) = t+3+(16*n+14) := by omega
    rw [htime, hmid]
    simpa [P, mid, pre, hpre, List.append_assoc, Nat.add_assoc,
      radixWordLoadDigit, radixWordDividend] using hexec
  have hthirteen := hframe 13 (by decide) (by decide) (by decide) (Or.inl (by omega))
  have hsixteen := hframe 16 (by decide) (by decide) (by decide) (Or.inl ha)
  let stored : ℤ → BitVec w := fun z =>
    if z = 13 then BitVec.ofInt w (address-1)
    else if z = address then divided 0 else divided z
  have hstore : EndStatement.exec P (t+3) mid.length divided =
      EndStatement.exec P (t+1) (mid.length+2) stored := by
    have h := radixWordStoreDigit_continue mid tail divided (t+1) address
      (by rw [hthirteen, hsource]) (hfour.trans h₁) (by omega) (by omega)
    simpa only [P, stored, List.append_assoc] using h
  have hreset : P.getD (mid.length+2) .reject = .add 2 16 5 := by
    simp [P, tail, radixWordStoreDigit, List.append_assoc]
  let result : ℤ → BitVec w := fun z => if z = 2 then m 2 else stored z
  have hfinish : EndStatement.exec P (t+1) (mid.length+2) stored =
      EndStatement.exec P t (before.length+33) result := by
    have hdigitNe16 : (16 : ℤ) ≠ address := by omega
    have hdigitNe5 : (5 : ℤ) ≠ address := by omega
    rw [EndStatement.exec, hreset]
    simp [hmid, Nat.add_assoc, result, stored, hdigitNe16,
      hdigitNe5, hsixteen, hdivisor, hzero, h₀, hd]
  dsimp only
  rw [hP]
  refine ⟨result, hfirst.trans (hstore.trans hfinish), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [result, stored, show address ≠ 2 by omega, show address ≠ 13 by omega] using hq
  · simpa [result, stored, show (1 : ℤ) ≠ address by omega] using hr
  · simp [result]
  · simpa [result, stored, show (4 : ℤ) ≠ address by omega] using hfour
  · simpa [result, stored, show (5 : ℤ) ≠ address by omega] using hzero
  · simp [result, stored]
  · intro z hz hz11 hz12 hz13 hzaddr hout
    simpa [result, stored, show z ≠ 2 by omega, hz13, hzaddr] using hframe z hz hz11 hz12 hout

/-- Fixed-size digit loop. Register 17 counts from the negative array
length to zero, and register 8 is negative throughout. -/
def radixWordLoopHead (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 17 (entry+2), .bltz 8 (entry+37)]

def radixWordLoopTail (entry : ℕ) : List EndStatement.Instr :=
  [.add 17 17 4, .bltz 8 entry]

def radixWordLoop (entry : ℕ) : List EndStatement.Instr :=
  radixWordLoopHead entry ++ radixWordIteration (entry+2) ++ radixWordLoopTail entry

theorem radixWordIteration_length (entry : ℕ) : (radixWordIteration entry).length = 33 := by
  simp [radixWordIteration, radixWordLoadDigit, radixWordDividend, wordDivisionUnsigned,
    wordDivisionBuildBlock, wordDivisionRewind, wordDivisionLoopBlock, radixWordStoreDigit]

private theorem radixWordBranch_taken {w : ℕ} (P : List EndStatement.Instr)
    (fuel pc target : ℕ) (reg : ℤ) (m : ℤ → BitVec w)
    (hcode : P.getD pc .reject = .bltz reg target) (hneg : (m reg).toInt < 0) :
    EndStatement.exec P (fuel+1) pc m = EndStatement.exec P fuel target m := by
  simp only [EndStatement.exec, hcode, hneg, ite_true]

/-- Compose the digit iterator with its loop counter. The per-digit
hypothesis supplies the verified execution of the body and its state
transition, while this theorem charges all control instructions. -/
theorem radixWordLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (state bodyResult : ℕ → ℤ → BitVec w) (count n t : ℕ)
    (hguard : ∀ i < count, ((state i) 17).toInt < 0)
    (hstop : 0 ≤ ((state count) 17).toInt ∧ ((state count) 8).toInt < 0)
    (hnegative : ∀ i < count, ((bodyResult i) 8).toInt < 0)
    (hnext : ∀ i < count, state (i+1) = fun z =>
      if z = 17 then bodyResult i 17 + bodyResult i 4 else bodyResult i z)
    (hbody : ∀ i < count, ∀ fuel,
      let P := before ++ radixWordLoop before.length ++ after
      EndStatement.exec P (fuel+(16*n+17)) (before.length+2) (state i) =
        EndStatement.exec P fuel (before.length+35) (bodyResult i)) :
    let P := before ++ radixWordLoop before.length ++ after
    EndStatement.exec P (t+((16*n+20)*count+2)) before.length (state 0) =
      EndStatement.exec P t (before.length+37) (state count) := by
  let e := before.length
  let P := before ++ radixWordLoop e ++ after
  have h₀ : P.getD e .reject = .bltz 17 (e+2) := by
    simp [P, e, radixWordLoop, radixWordLoopHead, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+37) := by
    simp [P, e, radixWordLoop, radixWordLoopHead, List.append_assoc]
  let pre := before ++ radixWordLoopHead e ++ radixWordIteration (e+2)
  have hpre : pre.length = e+35 := by
    simp [pre, e, radixWordLoopHead, radixWordIteration_length, Nat.add_assoc]
  have htail : P = pre ++ (radixWordLoopTail e ++ after) := by
    simp [P, pre, radixWordLoop, List.append_assoc]
  have h₃₅ : P.getD (e+35) .reject = .add 17 17 4 := by
    rw [htail, ← hpre]
    simp [radixWordLoopTail]
  have h₃₆ : P.getD (e+35+1) .reject = .bltz 8 e := by
    rw [htail, ← hpre]
    simp [radixWordLoopTail]
  have body (i : ℕ) (hi : i < count) (fuel : ℕ) :
      EndStatement.exec P (fuel+(16*n+17)) (e+2) (state i) =
        EndStatement.exec P fuel (e+35) (bodyResult i) := hbody i hi fuel
  change EndStatement.exec P _ e _ = EndStatement.exec P t (e+37) _
  clear hbody htail hpre
  clear_value P
  have step (i fuel : ℕ) (hi : i < count) :
      EndStatement.exec P (fuel+(16*n+20)) e (state i) =
        EndStatement.exec P fuel e (state (i+1)) := by
    have advance :
        EndStatement.exec P (fuel+2) (e+35) (bodyResult i) =
          EndStatement.exec P fuel e (state (i+1)) := by
      rw [hnext i hi]
      simp only [EndStatement.exec, h₃₅, h₃₆, Int.reduceEq, ite_false,
        hnegative i hi, ite_true]
    have hfuel : fuel+(16*n+20) = ((fuel+2)+(16*n+17))+1 := by omega
    calc
      _ = EndStatement.exec P (((fuel+2)+(16*n+17))+1) e (state i) :=
        congrArg (fun steps => EndStatement.exec P steps e (state i)) hfuel
      _ = EndStatement.exec P ((fuel+2)+(16*n+17)) (e+2) (state i) :=
        radixWordBranch_taken P _ e (e+2) 17 (state i) h₀ (hguard i hi)
      _ = EndStatement.exec P (fuel+2) (e+35) (bodyResult i) := body i hi (fuel+2)
      _ = _ := advance
  have run (left i : ℕ) (hi : i+left = count) :
      EndStatement.exec P (t+((16*n+20)*left+2)) e (state i) =
        EndStatement.exec P t (e+37) (state count) := by
    induction left generalizing i with
    | zero =>
      have heq : i = count := by omega
      subst i
      simp only [Nat.mul_zero, EndStatement.exec, h₀, h₁,
        not_lt.mpr hstop.1, ite_false, hstop.2, ite_true]
      rfl
    | succ left ih =>
      have htime : t+((16*n+20)*(left+1)+2) =
          (t+((16*n+20)*left+2))+(16*n+20) := by rw [Nat.mul_succ]; omega
      calc
        _ = EndStatement.exec P ((t+((16*n+20)*left+2))+(16*n+20)) e (state i) :=
          congrArg (fun steps => EndStatement.exec P steps e (state i)) htime
        _ = EndStatement.exec P (t+((16*n+20)*left+2)) e (state (i+1)) :=
          step i _ (by omega)
        _ = _ := ih (i+1) (by omega)
  exact run count 0 (Nat.zero_add _)

/-- A concrete loop step reads and updates the current digit, advances
the pointer, and increments the signed loop counter. -/
theorem radixWordLoop_step {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table address : ℤ) (d radix digit remainder n t remaining : ℕ)
    (hw : 0 < w) (hdigit : digit < radix) (hremainder : remainder < d)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hcarry : m 1 = BitVec.ofInt w remainder)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 17 < table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hradix : m 10 = BitVec.ofInt w radix)
    (hsource : (m 13).toInt = address) (hinput : m address = BitVec.ofInt w digit)
    (hdepth : m 14 = BitVec.ofInt w (-(n : ℤ)))
    (hpointer : m 15 = BitVec.ofInt w (table+n-1))
    (hdivisor : m 16 = BitVec.ofInt w d)
    (haddress : 18 ≤ address) (hdisjoint : address < table ∨ table+n ≤ address)
    (hcount : m 17 = BitVec.ofInt w (-(remaining : ℤ))) (hremaining : 0 < remaining)
    (hcountFit : (remaining : ℤ) ≤ (2 : ℤ) ^ (w-1)) :
    let P := before ++ radixWordLoop before.length ++ after
    let current := digit + radix * remainder
    ∃ result, EndStatement.exec P (t+(16*n+20)) before.length m =
      EndStatement.exec P t before.length result ∧
      result address = BitVec.ofInt w (current / d : ℕ) ∧
      result 1 = BitVec.ofInt w (current % d : ℕ) ∧
      result 2 = m 2 ∧ result 4 = m 4 ∧ result 5 = m 5 ∧
      result 13 = BitVec.ofInt w (address-1) ∧
      result 17 = BitVec.ofInt w (-((remaining-1 : ℕ) : ℤ)) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 17 → z ≠ address →
        (z < table ∨ table+n ≤ z) → result z = m z) := by
  let e := before.length
  let pre := before ++ radixWordLoopHead e
  let mid := pre ++ radixWordIteration (e+2)
  let tail := radixWordLoopTail e ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, e, radixWordLoopHead]
  have hmid : mid.length = e+35 := by simp [mid, hpre, radixWordIteration_length]
  have hP : before ++ radixWordLoop e ++ after = P := by
    simp [P, mid, pre, tail, radixWordLoop, List.append_assoc]
  have hhead : P.getD e .reject = .bltz 17 (e+2) := by
    rw [← hP]
    simp [e, radixWordLoop, radixWordLoopHead, List.append_assoc]
  have ha₀ : P.getD mid.length .reject = .add 17 17 4 := by
    simp [P, tail, radixWordLoopTail]
  have ha₁ : P.getD (mid.length+1) .reject = .bltz 8 e := by
    simp [P, tail, radixWordLoopTail]
  have hcneg : (m 17).toInt < 0 := by
    rw [hcount, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    omega
  obtain ⟨step, hexec, hq, hrem, htwo, hfour, hzero, hptr, hframe⟩ :=
    radixWordIteration_continue pre tail m table address d radix digit remainder n (t+2)
      hw hdigit hremainder hnradix hword hcarry hd h₁ h₀ hj hn (by omega) ha' hfit
      hradix hsource hinput hdepth hpointer hdivisor (by omega) hdisjoint
  have hbody : EndStatement.exec P ((t+2)+(16*n+17)) (e+2) m =
      EndStatement.exec P (t+2) mid.length step := by
    simpa [P, mid, hpre, hmid, Nat.add_assoc] using hexec
  have hstepcount := hframe 17 (by decide) (by decide) (by decide) (by decide)
    (by omega) (Or.inl ha)
  have hstepjump := hframe 8 (by decide) (by decide) (by decide) (by decide)
    (by omega) (Or.inl (by omega))
  let result : ℤ → BitVec w := fun z => if z = 17 then step 17 + step 4 else step z
  have hback : EndStatement.exec P (t+2) mid.length step = EndStatement.exec P t e result := by
    have hneg : (step 8).toInt < 0 := by rw [hstepjump]; exact hj
    simp only [EndStatement.exec, ha₀, ha₁, Int.reduceEq, ite_false, hneg, ite_true, result]
  have htime : t+(16*n+20) = ((t+2)+(16*n+17))+1 := by omega
  have hrun := (congrArg (fun fuel => EndStatement.exec P fuel e m) htime).trans
    ((radixWordBranch_taken P _ e (e+2) 17 m hhead hcneg).trans (hbody.trans hback))
  dsimp only
  rw [hP]
  refine ⟨result, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [result, show address ≠ 17 by omega] using hq
  · simpa [result] using hrem
  · simpa [result] using htwo
  · simpa [result] using hfour
  · simpa [result] using hzero
  · simpa [result] using hptr
  · rw [show result 17 = step 17 + step 4 by simp [result], hstepcount, hfour, hcount, h₁,
      ← BitVec.ofInt_add]
    congr 1
    omega
  · intro z hz h11 h12 h13 h17 haddr hout
    simpa [result, h17] using hframe z hz h11 h12 h13 haddr hout

/-- Divide a most-significant-first digit stream, starting with a carry. -/
def radixDivideStream (radix divisor : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], carry => ([], carry)
  | digit :: rest, carry =>
    let current := digit + radix * carry
    let tail := radixDivideStream radix divisor rest (current % divisor)
    (current / divisor :: tail.1, tail.2)

theorem radixDivideStream_length (radix divisor : ℕ) (digits : List ℕ) (carry : ℕ) :
    (radixDivideStream radix divisor digits carry).1.length = digits.length := by
  induction digits generalizing carry with
  | nil => rfl
  | cons digit rest ih => simp [radixDivideStream, ih]

theorem radixDivideStream_eq_fold (radix divisor : ℕ) (digits accumulated : List ℕ) (carry : ℕ) :
    digits.foldl (radixDivideStep radix divisor) (accumulated, carry) =
      ((radixDivideStream radix divisor digits carry).1.reverse ++ accumulated,
        (radixDivideStream radix divisor digits carry).2) := by
  induction digits generalizing accumulated carry with
  | nil => rfl
  | cons digit rest ih =>
    simp only [List.foldl_cons, radixDivideStep, radixDivideStream]
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

theorem radixDivideStream_reverse (radix divisor : ℕ) (digits : List ℕ) :
    radixDivide radix divisor digits =
      ((radixDivideStream radix divisor digits.reverse 0).1.reverse,
        (radixDivideStream radix divisor digits.reverse 0).2) := by
  rw [radixDivide_eq_reverse_fold, radixDivideStream_eq_fold, List.append_nil]

/-- Registers that must survive every digit iteration. -/
structure RadixWordRegisters {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d radix n : ℕ) : Prop where
  divisor : m 2 = BitVec.ofInt w d
  one : m 4 = BitVec.ofInt w 1
  zero : m 5 = 0
  jump : (m 8).toInt < 0
  base : m 10 = BitVec.ofInt w radix
  depth : m 14 = BitVec.ofInt w (-(n : ℤ))
  pointer : m 15 = BitVec.ofInt w (table+n-1)
  savedDivisor : m 16 = BitVec.ofInt w d

/-- In-place division over the entire digit array. The highest digit is
at the highest address and is processed first. -/
theorem radixWordLoop_array_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table base : ℤ) (d radix n t carry : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hcarry : carry < d)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 17 < table)
    (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hbase : 18 ≤ base) (hend : base+digits.length ≤ (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+n ≤ base)
    (hreg : RadixWordRegisters m table d radix n)
    (hmcarry : m 1 = BitVec.ofInt w carry)
    (hptr : m 13 = BitVec.ofInt w (base+digits.length-1))
    (hcounter : m 17 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < radix)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j]) :
    let P := before ++ radixWordLoop before.length ++ after
    let spec := radixDivideStream radix d digits carry
    ∃ result, EndStatement.exec P (t+((16*n+20)*digits.length+2)) before.length m =
      EndStatement.exec P t (before.length+37) result ∧
      result 1 = BitVec.ofInt w spec.2 ∧
      result 13 = BitVec.ofInt w (base-1) ∧ result 17 = 0 ∧
      (∀ j (hj : j < spec.1.length),
        result (base+digits.length-1-j) = BitVec.ofInt w spec.1[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 17 →
        (z < table ∨ table+n ≤ z) → (z < base ∨ base+digits.length ≤ z) →
        result z = m z) := by
  let e := before.length
  let P := before ++ radixWordLoop e ++ after
  have hhead : P.getD e .reject = .bltz 17 (e+2) := by
    simp [P, e, radixWordLoop, radixWordLoopHead, List.append_assoc]
  have hexit : P.getD (e+1) .reject = .bltz 8 (e+37) := by
    simp [P, e, radixWordLoop, radixWordLoopHead, List.append_assoc]
  induction digits generalizing m carry with
  | nil =>
    have hzero : m 17 = 0 := by simpa using hcounter
    simp only [List.length_nil, Nat.cast_zero, zero_add, add_zero] at hptr
    refine ⟨m, ?_, hmcarry, hptr, hzero, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
    · change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+37) m
      have hnot : ¬ (m 17).toInt < 0 := by rw [hzero]; simp
      simp only [EndStatement.exec, hhead, hexit, hnot, ite_false, hreg.jump, ite_true]
    · intro j hj
      simp [radixDivideStream] at hj
  | cons digit rest ih =>
    let address := base+(rest.length : ℤ)
    let current := digit + radix * carry
    let fuel := t+((16*n+20)*rest.length+2)
    have hpos : 0 < d := by omega
    have hcountFit : ((digit :: rest).length : ℤ) ≤ (2 : ℤ)^(w-1) := by omega
    have haddr : 18 ≤ address := by dsimp [address]; omega
    have htop : base+((digit :: rest).length : ℤ)-1 = address := by
      simp [address]
      omega
    have hadr : (m 13).toInt = address := by
      rw [hptr, htop, BitVec.toInt_ofInt_eq_self hw (by omega) (by dsimp [address]; omega)]
    have hread : m address = BitVec.ofInt w digit := by
      have h := harray 0 (by simp)
      rw [htop, Nat.cast_zero, sub_zero] at h
      exact h
    have hdisjoint : address < table ∨ table+n ≤ address := by
      rcases hsep with h | h
      · left; simp [address] at *; omega
      · right; dsimp [address]; omega
    obtain ⟨next, hstep, hq, hr, htwo, hfour, hzero, hnextptr, hnextcount, hframe⟩ :=
      radixWordLoop_step before after m table address d radix digit carry n fuel
        (digit :: rest).length hw (hdigits digit List.mem_cons_self) hcarry hnradix hword
        hmcarry hreg.divisor hreg.one hreg.zero hreg.jump hn ha ha' hfit hreg.base
        hadr hread hreg.depth hreg.pointer hreg.savedDivisor haddr hdisjoint hcounter
        (by simp) hcountFit
    have preserveRegister (z : ℤ) (hz : 8 ≤ z) (hsmall : z ≤ 16)
        (h11 : z ≠ 11) (h12 : z ≠ 12) (h13 : z ≠ 13) : next z = m z :=
      hframe z (Or.inr hz) h11 h12 h13 (by omega) (by omega) (Or.inl (by omega))
    have hnextReg : RadixWordRegisters next table d radix n :=
      ⟨htwo.trans hreg.divisor, hfour.trans hreg.one, hzero.trans hreg.zero,
        by rw [preserveRegister 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
           exact hreg.jump,
        (preserveRegister 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg.base,
        (preserveRegister 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg.depth,
        (preserveRegister 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg.pointer,
        (preserveRegister 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hreg.savedDivisor⟩
    have hnextArray (j : ℕ) (hj : j < rest.length) :
        next (base+rest.length-1-j) = BitVec.ofInt w rest[j] := by
      have hloc : 18 ≤ base+(rest.length : ℤ)-1-j := by omega
      have hsep' : base+(rest.length : ℤ)-1-j < table ∨ table+n ≤ base+rest.length-1-j := by
        rcases hsep with h | h
        · left; simp at h; omega
        · right; omega
      rw [hframe _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by dsimp [address]; omega) hsep']
      have hread' := harray (j+1) (by simpa using hj)
      convert hread' using 2 <;> simp <;> omega
    have hsepRest : base+(rest.length : ℤ) ≤ table ∨ table+n ≤ base := by
      rcases hsep with h | h
      · left; simp at h; omega
      · exact Or.inr h
    obtain ⟨result, hrun, hrem, hlast, hcount, hquot, hkeep⟩ :=
      ih next (current % d) (Nat.mod_lt _ hpos) (by simp at hend; omega)
        hsepRest hnextReg hr hnextptr (by simpa using hnextcount)
        (fun x hx => hdigits x (List.mem_cons_of_mem _ hx)) hnextArray
    have htime : t+((16*n+20)*(digit :: rest).length+2) = fuel+(16*n+20) := by
      simp [fuel, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    refine ⟨result, ?_, hrem, hlast, hcount, ?_, ?_⟩
    · exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans (hstep.trans hrun)
    · intro j hj
      cases j with
      | zero =>
        have hcell := hkeep address (by omega) (by omega) (by omega) (by omega) (by omega)
          hdisjoint (Or.inr (by dsimp [address]; omega))
        have hout : base+((digit :: rest).length : ℤ)-1-(0 : ℕ) = address := by simpa using htop
        rw [hout]
        exact hcell.trans hq
      | succ j =>
        have hj' : j < (radixDivideStream radix d rest (current % d)).1.length := by
          simpa [radixDivideStream, current] using hj
        convert hquot j hj' using 2 <;> simp [radixDivideStream, current] <;> omega
    · intro z hz h11 h12 h13 h17 hout hregion
      have hrest : z < base ∨ base+rest.length ≤ z := by
        rcases hregion with h | h
        · exact Or.inl h
        · right; simp at h; omega
      have hne : z ≠ address := by
        dsimp [address]
        rcases hregion with h | h
        · omega
        · simp at h
          omega
      exact (hkeep z hz h11 h12 h13 h17 hout hrest).trans (hframe z hz h11 h12 h13 h17 hne hout)

theorem radixDivideStream_digits_lt (radix divisor : ℕ) (digits : List ℕ) (carry : ℕ)
    (hcarry : carry < divisor) (hvalid : ∀ digit ∈ digits, digit < radix) :
    ∀ digit ∈ (radixDivideStream radix divisor digits carry).1, digit < radix := by
  induction digits generalizing carry with
  | nil => simp [radixDivideStream]
  | cons digit rest ih =>
    have hd : 0 < divisor := by omega
    let current := digit + radix * carry
    have hcur : current < radix * divisor :=
      radixDivide_current_lt radix divisor digit carry (hvalid digit List.mem_cons_self) hcarry
    intro x hx
    change x ∈ current / divisor :: (radixDivideStream radix divisor rest (current % divisor)).1 at hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]
      exact (Nat.div_lt_iff_lt_mul hd).2 hcur
    · exact ih (current % divisor) (Nat.mod_lt _ hd)
        (fun d h => hvalid d (List.mem_cons_of_mem _ h)) x hx

/-- Exact division of a high-to-low stream returns a zero remainder
and a digit representation of the natural-number quotient. -/
theorem radixDivideStream_exact (radix divisor : ℕ) (digits : List ℕ) (hd : 0 < divisor)
    (hvalid : ∀ digit ∈ digits, digit < radix)
    (hexact : divisor ∣ radixDigitsValue radix digits.reverse) :
    let result := radixDivideStream radix divisor digits 0
    radixDigitsValue radix result.1.reverse = radixDigitsValue radix digits.reverse / divisor ∧
      result.2 = 0 := by
  have hs := radixDivide_spec radix divisor hd digits.reverse (by simpa using hvalid)
  rw [radixDivideStream_reverse, List.reverse_reverse] at hs
  let q := radixDigitsValue radix (radixDivideStream radix divisor digits 0).1.reverse
  let r := (radixDivideStream radix divisor digits 0).2
  let x := radixDigitsValue radix digits.reverse
  change x = q * divisor + r ∧ r < divisor ∧ _ at hs
  have hmod : x % divisor = r := by
    rw [hs.1, Nat.mul_comm q divisor, Nat.mul_add_mod, Nat.mod_eq_of_lt hs.2.1]
  have hr : r = 0 := hmod.symm.trans (Nat.mod_eq_zero_of_dvd hexact)
  have hq : x / divisor = q := by rw [hs.1, hr, Nat.add_zero, Nat.mul_div_cancel _ hd]
  exact ⟨hq.symm, hr⟩

/-- The sampler's next Bernoulli factor satisfies the exact divider's
divisibility premise whenever the cached digits represent the stored term. -/
theorem radixSamplingCache_divisor {C : Type*} (remaining : Finset C) (c : C)
    (hc : c ∈ remaining) (denominator takeRate cap bound weight radix : ℕ)
    (take : C → ℕ) (digits : List ℕ)
    (hvalue : radixDigitsValue radix digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take) :
    (denominator - takeRate + takeRate * take c) ∣ radixDigitsValue radix digits.reverse := by
  rw [hvalue, alignedSamplingIntegerTerm]
  exact dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun x => denominator - takeRate + takeRate * take x) hc) _

/-- Execute an exact cache division in place. The exposed digit list
represents the quotient, and the remainder register is zero. -/
theorem radixWordLoop_exact_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table base : ℤ) (d radix n t : ℕ) (digits : List ℕ)
    (hw : 0 < w) (hd : 0 < d) (hexact : d ∣ radixDigitsValue radix digits.reverse)
    (hnradix : radix ≤ 2 ^ n) (hword : radix * d ≤ 2 ^ (w - 1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 17 < table)
    (ha' : table+n < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1))
    (hbase : 18 ≤ base) (hend : base+digits.length ≤ (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+n ≤ base)
    (hreg : RadixWordRegisters m table d radix n) (hmcarry : m 1 = 0)
    (hptr : m 13 = BitVec.ofInt w (base+digits.length-1))
    (hcounter : m 17 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < radix)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j]) :
    let P := before ++ radixWordLoop before.length ++ after
    ∃ (result : ℤ → BitVec w) (quotient : List ℕ), EndStatement.exec P (t+((16*n+20)*digits.length+2)) before.length m =
      EndStatement.exec P t (before.length+37) result ∧
      quotient.length = digits.length ∧ (∀ digit ∈ quotient, digit < radix) ∧
      radixDigitsValue radix quotient.reverse = radixDigitsValue radix digits.reverse / d ∧
      result 1 = 0 ∧ result 13 = BitVec.ofInt w (base-1) ∧ result 17 = 0 ∧
      (∀ j (hj : j < quotient.length),
        result (base+digits.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 17 →
        (z < table ∨ table+n ≤ z) → (z < base ∨ base+digits.length ≤ z) →
        result z = m z) := by
  obtain ⟨result, hrun, hcarry, hptr', hcount, hquotient, hframe⟩ :=
    radixWordLoop_array_continue before after m table base d radix n t 0 digits
      hw hd hnradix hword hn ha ha' hfit hbase hend hsep hreg (by simpa using hmcarry)
      hptr hcounter hdigits harray
  obtain ⟨hvalue, hzero⟩ := radixDivideStream_exact radix d digits hd hdigits hexact
  refine ⟨result, (radixDivideStream radix d digits 0).1, hrun,
    radixDivideStream_length radix d digits 0, radixDivideStream_digits_lt radix d digits 0 hd hdigits,
    hvalue, ?_, hptr', hcount, hquotient, hframe⟩
  simpa [hzero] using hcarry

/-- The radix width and denominator width leave room for a carry and
all unsigned division table entries. -/
theorem radixSamplingCache_word_fit (denominator takeRate take depth bits w : ℕ)
    (rate : takeRate < denominator) (htake : take ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits + depth + 3 ≤ w) :
    let d := denominator - takeRate + takeRate * take
    (2 ^ depth) * d ≤ 2 ^ (w - 1) ∧
      ∀ e ∈ wordDivisionTable d depth, (e : ℤ) < (2 : ℤ) ^ (w - 1) := by
  let d := denominator - takeRate + takeRate * take
  change 2 ^ depth * d ≤ 2 ^ (w - 1) ∧
    ∀ e ∈ wordDivisionTable d depth, (e : ℤ) < (2 : ℤ) ^ (w - 1)
  have hd : d ≤ 2 ^ (bits+1) := by
    have hm := Nat.mul_le_mul_left takeRate htake
    rw [pow_succ]
    dsimp [d]
    omega
  have hb : 2 ^ depth * d ≤ 2 ^ (depth+(bits+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hd
  have hstrict : 2 ^ (depth+(bits+1)) < (2 : ℕ) ^ (w-1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨(hb.trans_lt hstrict).le, ?_⟩
  intro e he
  have htable := wordDivisionTable_le_largest he
  have hpow : (2 : ℕ) ^ (depth-1) ≤ 2 ^ depth :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he' : e ≤ 2 ^ depth * d := by
    exact htable.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hpow)
  exact_mod_cast (he'.trans hb).trans_lt hstrict

/-- Run the skip update for one stored sampler event. The result encodes
the same prior weight with the current candidate's factor removed. -/
theorem radixWordLoop_samplingCache_continue {C : Type*} [DecidableEq C] {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (table base : ℤ) (denominator takeRate cap bound weight depth bits t : ℕ)
    (remaining : Finset C) (c : C) (hc : c ∈ remaining) (take : C → ℕ) (digits : List ℕ)
    (rate : takeRate < denominator) (htake : take c ≤ 2)
    (hden : denominator ≤ 2 ^ bits) (hw : bits+depth+3 ≤ w)
    (hn : (depth : ℤ) ≤ (2 : ℤ)^(w-1)) (ha : 17 < table)
    (ha' : table+depth < (2 : ℤ)^(w-1))
    (hbase : 18 ≤ base) (hend : base+digits.length ≤ (2 : ℤ)^(w-1))
    (hsep : base+digits.length ≤ table ∨ table+depth ≤ base)
    (hreg : RadixWordRegisters m table (denominator-takeRate+takeRate*take c) (2^depth) depth)
    (hmcarry : m 1 = 0) (hptr : m 13 = BitVec.ofInt w (base+digits.length-1))
    (hcounter : m 17 = BitVec.ofInt w (-(digits.length : ℤ)))
    (hdigits : ∀ digit ∈ digits, digit < 2 ^ depth)
    (hvalue : radixDigitsValue (2^depth) digits.reverse =
      alignedSamplingIntegerTerm remaining denominator takeRate cap bound weight take)
    (harray : ∀ j (hj : j < digits.length),
      m (base+digits.length-1-j) = BitVec.ofInt w digits[j]) :
    let P := before ++ radixWordLoop before.length ++ after
    ∃ (result : ℤ → BitVec w) (quotient : List ℕ),
      EndStatement.exec P (t+((16*depth+20)*digits.length+2)) before.length m =
      EndStatement.exec P t (before.length+37) result ∧
      quotient.length = digits.length ∧ (∀ digit ∈ quotient, digit < 2^depth) ∧
      radixDigitsValue (2^depth) quotient.reverse =
        alignedSamplingIntegerTerm (remaining.erase c) denominator takeRate cap bound weight take ∧
      result 1 = 0 ∧ result 13 = BitVec.ofInt w (base-1) ∧ result 17 = 0 ∧
      (∀ j (hj : j < quotient.length),
        result (base+digits.length-1-j) = BitVec.ofInt w quotient[j]) ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → z ≠ 11 → z ≠ 12 → z ≠ 13 → z ≠ 17 →
        (z < table ∨ table+depth ≤ z) → (z < base ∨ base+digits.length ≤ z) →
        result z = m z) := by
  let d := denominator-takeRate+takeRate*take c
  have hd : 0 < d := Nat.add_pos_left (Nat.sub_pos_of_lt rate) _
  obtain ⟨hword, hfit⟩ := radixSamplingCache_word_fit denominator takeRate (take c) depth bits w
    rate htake hden hw
  have hexact := radixSamplingCache_divisor remaining c hc denominator takeRate cap bound weight
    (2^depth) take digits hvalue
  obtain ⟨result, quotient, hrun, hlen, hwidth, hquot, hrem, hptr', hcounter', hvalues, hframe⟩ :=
    radixWordLoop_exact_continue before after m table base d (2^depth) depth t digits
      (by omega) hd hexact le_rfl hword hn ha ha' hfit hbase hend hsep hreg hmcarry hptr hcounter
      hdigits harray
  refine ⟨result, quotient, hrun, hlen, hwidth, hquot.trans ?_, hrem, hptr', hcounter', hvalues, hframe⟩
  rw [hvalue, alignedSamplingIntegerTerm, alignedSamplingIntegerTerm,
    ← Finset.mul_prod_erase remaining (fun x => denominator-takeRate+takeRate*take x) hc]
  change (2 ^ (cap-bound) * weight * (d * _)) / d = _
  rw [← mul_assoc, mul_comm (2 ^ (cap-bound) * weight) d, mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- Add equal-length little-endian arrays, producing the output digits
and the final carry. -/
def radixAdd (radix : ℕ) : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | a :: left, b :: right, carry =>
    let current := a+b+carry
    let tail := radixAdd radix left right (current / radix)
    (current % radix :: tail.1, tail.2)
  | _, _, carry => ([], carry)

theorem radixAdd_spec (radix : ℕ) (hr : 0 < radix) (left right : List ℕ) (carry : ℕ)
    (hlen : left.length = right.length) (hcarry : carry ≤ 1)
    (hleft : ∀ d ∈ left, d < radix) (hright : ∀ d ∈ right, d < radix) :
    let result := radixAdd radix left right carry
    result.1.length = left.length ∧ result.2 ≤ 1 ∧
      (∀ d ∈ result.1, d < radix) ∧
      radixDigitsValue radix result.1 + radix ^ left.length * result.2 =
        radixDigitsValue radix left + radixDigitsValue radix right + carry := by
  induction left generalizing right carry with
  | nil =>
    cases right with
    | nil => simp [radixAdd, radixDigitsValue, hcarry]
    | cons _ _ => simp at hlen
  | cons a left ih =>
    cases right with
    | nil => simp at hlen
    | cons b right =>
      let current := a+b+carry
      have ha := hleft a List.mem_cons_self
      have hb := hright b List.mem_cons_self
      have hc : current / radix ≤ 1 := by
        apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hr).2
        dsimp [current]
        omega
      obtain ⟨length, lastCarry, digitBound, value⟩ := ih right (current / radix)
        (by simpa using hlen) hc
        (fun d hd => hleft d (List.mem_cons_of_mem _ hd))
        (fun d hd => hright d (List.mem_cons_of_mem _ hd))
      let result := radixAdd radix left right (current / radix)
      change (current % radix :: result.1).length = (a :: left).length ∧ result.2 ≤ 1 ∧
        (∀ d ∈ current % radix :: result.1, d < radix) ∧ _
      refine ⟨by simpa [result] using length, lastCarry, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with h | h
        · rw [h]
          exact Nat.mod_lt _ hr
        · exact digitBound d h
      · change radixDigitsValue radix (current % radix :: result.1) +
          radix ^ (a :: left).length * result.2 =
          radixDigitsValue radix (a :: left) + radixDigitsValue radix (b :: right) + carry
        simp only [radixDigitsValue, List.length_cons, pow_succ]
        change radixDigitsValue radix result.1 + radix ^ left.length * result.2 =
          radixDigitsValue radix left + radixDigitsValue radix right + current / radix at value
        have hcurrent := Nat.mod_add_div current radix
        calc
          _ = current % radix + radix *
              (radixDigitsValue radix result.1 + radix ^ left.length * result.2) := by ring
          _ = _ := by
            rw [value]
            calc
              _ = (current % radix + radix * (current / radix)) +
                  radix * radixDigitsValue radix left + radix * radixDigitsValue radix right := by ring
              _ = _ := by rw [hcurrent]; dsimp [current]; ring

/-- The carry bit can be computed by comparing the one-word sum with the
radix. Each output digit requires at most one subtraction. -/
theorem radixAdd_digit (radix a b carry : ℕ) (hr : 0 < radix)
    (ha : a < radix) (hb : b < radix) (hc : carry ≤ 1) :
    let current := a+b+carry
    (current % radix, current / radix) =
      if current < radix then (current, 0) else (current-radix, 1) := by
  dsimp only
  by_cases h : a+b+carry < radix
  · simp [h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  · have hdiv : (a+b+carry) / radix = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hm := Nat.mod_add_div (a+b+carry) radix
    rw [hdiv, Nat.mul_one] at hm
    rw [if_neg h, hdiv]
    congr 1
    omega

/-- Add two radix digits and a carry. Registers 0 and 1 receive the
output digit and carry, and register 6 holds the signed difference. -/
def radixWordAddDigit (entry : ℕ) : List EndStatement.Instr :=
  [.add 0 2 3, .add 0 0 1, .sub 6 0 4, .sub 1 5 5,
    .bltz 6 (entry+7), .one 1, .add 0 6 5]

theorem radixWordAddDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (radix a b carry : ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (ha : a < radix) (hb : b < radix) (hc : carry ≤ 1)
    (ma : m 2 = BitVec.ofInt w a) (mb : m 3 = BitVec.ofInt w b)
    (mc : m 1 = BitVec.ofInt w carry) (mr : m 4 = BitVec.ofInt w radix) (mz : m 5 = 0) :
    let P := before ++ radixWordAddDigit before.length ++ after
    let current := a+b+carry
    let steps := if current < radix then 5 else 7
    ∃ result, (∀ t, EndStatement.exec P (t+steps) before.length m =
      EndStatement.exec P t (before.length+7) result) ∧
      result 0 = BitVec.ofInt w (current % radix : ℕ) ∧
      result 1 = BitVec.ofInt w (current / radix : ℕ) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 6 → result z = m z) := by
  let e := before.length
  let P := before ++ radixWordAddDigit e ++ after
  have lookup (i : ℕ) (hi : i < 7) :
      P.getD (e+i) .reject = (radixWordAddDigit e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length+i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [radixWordAddDigit] using hi)]
  have h₀ : P.getD e .reject = .add 0 2 3 := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .add 0 0 1 := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .sub 6 0 4 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .sub 1 5 5 := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .bltz 6 (e+7) := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .one 1 := lookup 5 (by decide)
  have h₆ : P.getD (e+6) .reject = .add 0 6 5 := lookup 6 (by decide)
  let current := a+b+carry
  let raw : ℤ → BitVec w := fun z =>
    if z = 0 then BitVec.ofInt w current
    else if z = 1 then 0
    else if z = 6 then BitVec.ofInt w ((current : ℤ)-radix) else m z
  change ∃ result, (∀ t, EndStatement.exec P (t + (if current < radix then 5 else 7)) e m =
    EndStatement.exec P t (e+7) result) ∧
    result 0 = BitVec.ofInt w (current % radix : ℕ) ∧
    result 1 = BitVec.ofInt w (current / radix : ℕ) ∧
    (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 6 → result z = m z)
  clear_value P
  have hprefix (fuel : ℕ) : EndStatement.exec P (fuel+4) e m =
      EndStatement.exec P fuel (e+4) raw := by
    simp only [EndStatement.exec, h₀, h₁, h₂, h₃, Int.reduceEq, ite_false, ite_true, BitVec.sub_self,
      ma, mb, mc, mr, raw, current, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      Nat.cast_add, sub_eq_add_neg]
    congr 1
    funext z
    by_cases h0 : z = 0 <;> by_cases h1 : z = 1 <;> by_cases h6 : z = 6 <;> simp_all
  have hsign : (raw 6).toInt = (current : ℤ)-radix := by
    simp only [raw, Int.reduceEq, ite_false, ite_true]
    apply BitVec.toInt_ofInt_eq_self hw <;> dsimp [current] <;> push_cast <;> omega
  have hmath := radixAdd_digit radix a b carry hr ha hb hc
  change (current % radix, current / radix) =
    (if current < radix then (current, 0) else (current-radix, 1)) at hmath
  by_cases hsmall : current < radix
  · rw [if_pos hsmall] at hmath ⊢
    have hneg : (raw 6).toInt < 0 := by rw [hsign]; exact sub_neg.mpr (by exact_mod_cast hsmall)
    refine ⟨raw, ?_, ?_, ?_, fun z h0 h1 h6 => by simp [raw, h0, h1, h6]⟩
    · intro t
      exact (hprefix (t+1)).trans (radixWordBranch_taken P t (e+4) (e+7) 6 raw h₄ hneg)
    · simpa [raw] using congrArg (fun p : ℕ × ℕ => BitVec.ofInt w (p.1 : ℤ)) hmath.symm
    · simpa [raw] using congrArg (fun p : ℕ × ℕ => BitVec.ofInt w (p.2 : ℤ)) hmath.symm
  · rw [if_neg hsmall] at hmath ⊢
    have hneg : ¬ (raw 6).toInt < 0 := by
      rw [hsign]
      exact not_lt.mpr (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_not_gt hsmall))
    let result : ℤ → BitVec w := fun z => if z = 0 then raw 6 else if z = 1 then 1 else raw z
    refine ⟨result, ?_, ?_, ?_, fun z h0 h1 h6 => by simp [result, raw, h0, h1, h6]⟩
    · intro t
      refine (hprefix (t+3)).trans ?_
      have hrawneg : ¬ (BitVec.ofInt w ((current : ℤ)-radix)).toInt < 0 := by
        simpa [raw] using hneg
      simp only [EndStatement.exec, h₄, h₅, h₆, hrawneg, ite_false, ite_true, Int.reduceEq,
        raw, mz, result]
      change EndStatement.exec P t (e+7) _ = _
      congr 1
      funext z
      by_cases hz : z = 0 <;> simp [hz]
    · have hsub : ((current-radix : ℕ) : ℤ) = (current : ℤ)-radix :=
        Nat.cast_sub (Nat.le_of_not_gt hsmall)
      simpa [result, raw, hsub] using congrArg (fun p : ℕ × ℕ => BitVec.ofInt w (p.1 : ℤ)) hmath.symm
    · simpa [result] using congrArg (fun p : ℕ × ℕ => BitVec.ofInt w (p.2 : ℤ)) hmath.symm

/-- Add one digit from each pointed-to array, replacing the left
digit and advancing both pointers. The two inputs may be the same cell. -/
def radixWordAddAtPointers (entry : ℕ) : List EndStatement.Instr :=
  [.load 2 18, .load 3 19] ++ radixWordAddDigit (entry+2) ++
    [.store 18 0, .add 18 18 7, .add 19 19 7]

theorem radixWordAddAtPointers_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (left right : ℤ) (radix a b carry : ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (ha : a < radix) (hb : b < radix) (hc : carry ≤ 1)
    (hleft : 20 ≤ left) (hright : 20 ≤ right)
    (ml : (m 18).toInt = left) (mp : (m 19).toInt = right)
    (ma : m left = BitVec.ofInt w a) (mb : m right = BitVec.ofInt w b)
    (mc : m 1 = BitVec.ofInt w carry) (mr : m 4 = BitVec.ofInt w radix)
    (mz : m 5 = 0) (mone : m 7 = BitVec.ofInt w 1) :
    let P := before ++ radixWordAddAtPointers before.length ++ after
    let current := a+b+carry
    let steps := if current < radix then 10 else 12
    ∃ result, (∀ t, EndStatement.exec P (t+steps) before.length m =
      EndStatement.exec P t (before.length+12) result) ∧
      result left = BitVec.ofInt w (current % radix : ℕ) ∧
      result 1 = BitVec.ofInt w (current / radix : ℕ) ∧
      result 18 = BitVec.ofInt w (left+1) ∧ result 19 = BitVec.ofInt w (right+1) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ left →
        result z = m z) := by
  let e := before.length
  let pre := before ++ [.load 2 18, .load 3 19]
  let mid := pre ++ radixWordAddDigit (e+2)
  let suffix := [.store 18 0, .add 18 18 7, .add 19 19 7] ++ after
  let P := mid ++ suffix
  let current := a+b+carry
  let inner := if current < radix then 5 else 7
  have hpre : pre.length = e+2 := by simp [pre, e]
  have hmid : mid.length = e+9 := by simp [mid, hpre, radixWordAddDigit]
  have hprogram : before ++ radixWordAddAtPointers e ++ after = P := by
    simp [P, mid, pre, suffix, radixWordAddAtPointers, List.append_assoc]
  have h₀ : P.getD e .reject = .load 2 18 := by
    simp [P, mid, pre, e, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .load 3 19 := by
    simp [P, mid, pre, e, List.append_assoc]
  have h₉ : P.getD mid.length .reject = .store 18 0 := by simp [P, suffix]
  have h₁₀ : P.getD (mid.length+1) .reject = .add 18 18 7 := by simp [P, suffix]
  have h₁₁ : P.getD (mid.length+2) .reject = .add 19 19 7 := by simp [P, suffix]
  let loaded : ℤ → BitVec w := fun z =>
    if z = 2 then m left else if z = 3 then m right else m z
  obtain ⟨added, hadd, hdigit, hcarry, hframe⟩ :=
    radixWordAddDigit_continue pre suffix loaded radix a b carry hw hwidth hr ha hb hc
      (by simpa [loaded] using ma) (by simpa [loaded] using mb) (by simpa [loaded] using mc)
      (by simpa [loaded] using mr) (by simpa [loaded] using mz)
  have hbody (t : ℕ) : EndStatement.exec P ((t+3)+inner) (e+2) loaded =
      EndStatement.exec P (t+3) mid.length added := by
    simpa [P, mid, hpre, hmid, inner, current, Nat.add_assoc] using hadd (t+3)
  have hpointers : added 18 = m 18 ∧ added 19 = m 19 :=
    ⟨(hframe 18 (by decide) (by decide) (by decide)).trans (by simp [loaded]),
      (hframe 19 (by decide) (by decide) (by decide)).trans (by simp [loaded])⟩
  have hone : added 7 = BitVec.ofInt w 1 :=
    (hframe 7 (by decide) (by decide) (by decide)).trans (by simpa [loaded] using mone)
  change ∃ result, (∀ t,
    EndStatement.exec (before ++ radixWordAddAtPointers e ++ after)
      (t+(if current < radix then 10 else 12)) e m =
      EndStatement.exec (before ++ radixWordAddAtPointers e ++ after) t (e+12) result) ∧ _
  rw [hprogram]
  clear hadd hprogram
  clear_value P
  have hload (fuel : ℕ) : EndStatement.exec P (fuel+2) e m =
      EndStatement.exec P fuel (e+2) loaded := by
    simp only [EndStatement.exec, h₀, h₁, Int.reduceEq, ite_false,
      ml, mp, show right ≠ 2 by omega, loaded]
    congr 1
    funext z
    by_cases h2 : z = 2 <;> by_cases h3 : z = 3 <;> simp_all
  let result : ℤ → BitVec w := fun z =>
    if z = 18 then BitVec.ofInt w (left+1)
    else if z = 19 then BitVec.ofInt w (right+1)
    else if z = left then added 0 else added z
  have hstore (t : ℕ) : EndStatement.exec P (t+3) mid.length added =
      EndStatement.exec P t (e+12) result := by
    have l18 : (added 18).toInt = left := by rw [hpointers.1, ml]
    have l19 : (added 19).toInt = right := by rw [hpointers.2, mp]
    have p18 : added 18 = BitVec.ofInt w left := by rw [← l18, BitVec.ofInt_toInt]
    have p19 : added 19 = BitVec.ofInt w right := by rw [← l19, BitVec.ofInt_toInt]
    have r18 : (BitVec.ofInt w left).toInt = left := p18 ▸ l18
    simp only [EndStatement.exec, h₉, h₁₀, h₁₁, p18, p19, r18, Int.reduceEq, ite_false,
      show (18 : ℤ) ≠ left by omega, show (19 : ℤ) ≠ left by omega,
      show (7 : ℤ) ≠ left by omega, hone, ← BitVec.ofInt_add, result]
    rw [hmid]
    congr 1
    funext z
    by_cases h18 : z = 18 <;> by_cases h19 : z = 19 <;> simp_all
  have htime (t : ℕ) : t+(if current < radix then 10 else 12) = ((t+3)+inner)+2 := by
    by_cases h : current < radix <;> simp [inner, h, Nat.add_assoc]
  refine ⟨result, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (congrArg (fun fuel => EndStatement.exec P fuel e m) (htime t)).trans
      ((hload _).trans ((hbody t).trans (hstore t)))
  · simpa [result, show left ≠ 18 by omega, show left ≠ 19 by omega, current] using hdigit
  · simpa [result, show (1 : ℤ) ≠ left by omega, current] using hcarry
  · simp [result]
  · simp [result]
  · intro z h0 h1 h2 h3 h6 h18 h19 hl
    simp [result, h18, h19, hl, hframe z h0 h1 h6, loaded, h2, h3]

/-- In-place addition loop. Register 20 counts upward from the
negative number of digits, and register 8 supplies an unconditional jump. -/
def radixWordAddLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 (entry+16)] ++ radixWordAddAtPointers (entry+2) ++
    [.add 20 20 7, .bltz 8 entry]

theorem radixWordAddLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right : ℤ) (radix carry t : ℕ) (xs ys : List ℕ)
    (hw : 0 < w) (hwidth : (2 : ℤ) * radix ≤ (2 : ℤ)^(w-1))
    (hr : 0 < radix) (hc : carry ≤ 1) (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ ys, b < radix)
    (hl : 21 ≤ left) (hp : 21 ≤ right)
    (hle : left+xs.length < (2 : ℤ)^(w-1)) (hpe : right+ys.length < (2 : ℤ)^(w-1))
    (hsep : left = right ∨ left+xs.length ≤ right ∨ right+ys.length ≤ left)
    (ml : m 18 = BitVec.ofInt w left) (mp : m 19 = BitVec.ofInt w right)
    (mc : m 1 = BitVec.ofInt w carry) (mr : m 4 = BitVec.ofInt w radix)
    (mz : m 5 = 0) (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0)
    (mn : m 20 = BitVec.ofInt w (-(xs.length : ℤ)))
    (mx : ∀ j (hj : j < xs.length), m (left+j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+j) = BitVec.ofInt w ys[j]) :
    let P := before ++ radixWordAddLoop before.length ++ after
    let sum := radixAdd radix xs ys carry
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 15*xs.length+2 ∧
      EndStatement.exec P (t+steps) before.length m =
        EndStatement.exec P t (before.length+16) result ∧
      result 1 = BitVec.ofInt w sum.2 ∧
      result 18 = BitVec.ofInt w (left+xs.length) ∧
      result 19 = BitVec.ofInt w (right+ys.length) ∧ result 20 = 0 ∧
      (∀ j (hj : j < sum.1.length), result (left+j) = BitVec.ofInt w sum.1[j]) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 →
        (z < left ∨ left+xs.length ≤ z) → result z = m z) := by
  let e := before.length
  let head : List EndStatement.Instr := [.bltz 20 (e+2), .bltz 8 (e+16)]
  let pre := before ++ head
  let mid := pre ++ radixWordAddAtPointers (e+2)
  let tail := [.add 20 20 7, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, head, e]
  have hmid : mid.length = e+14 := by
    simp [mid, hpre, radixWordAddAtPointers, radixWordAddDigit]
  have hprogram : before ++ radixWordAddLoop e ++ after = P := by
    simp [P, mid, pre, head, tail, radixWordAddLoop, List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 20 (e+2) := by
    rw [← hprogram]
    simp [e, radixWordAddLoop, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 (e+16) := by
    rw [← hprogram]
    simp [e, radixWordAddLoop, List.append_assoc]
  have h₁₄ : P.getD mid.length .reject = .add 20 20 7 := by simp [P, tail]
  have h₁₅ : P.getD (mid.length+1) .reject = .bltz 8 e := by simp [P, tail]
  induction xs generalizing ys m left right carry with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      have hzero : m 20 = 0 := by simpa using mn
      have hnot : ¬ (m 20).toInt < 0 := by rw [hzero]; simp
      refine ⟨m, 2, by simp, ?_, mc, ?_, ?_, hzero, ?_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
      · rw [show before ++ radixWordAddLoop before.length ++ after = P from hprogram]
        change EndStatement.exec P (t+2) e m = EndStatement.exec P t (e+16) m
        simp only [EndStatement.exec, h₀, h₁, hnot, mj, ite_false, ite_true]
      · simpa using ml
      · simpa using mp
      · intro j hj
        simp [radixAdd] at hj
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      let current := a+b+carry
      let charge := if current < radix then 10 else 12
      have ha := hx a List.mem_cons_self
      have hb := hy b List.mem_cons_self
      have hnextcarry : current / radix ≤ 1 := by
        apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hr).2
        dsimp [current]
        omega
      have hnneg : (m 20).toInt < 0 := by
        rw [mn, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
        simp
        omega
      have mladdr : (m 18).toInt = left := by
        rw [ml, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      have mpaddr : (m 19).toInt = right := by
        rw [mp, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      have mla : m left = BitVec.ofInt w a := by
        have h := mx 0 (by simp)
        rw [Nat.cast_zero, add_zero] at h
        exact h
      have mpb : m right = BitVec.ofInt w b := by
        have h := my 0 (by simp)
        rw [Nat.cast_zero, add_zero] at h
        exact h
      have sepNext : left+1 = right+1 ∨
          left+1+xs.length ≤ right+1 ∨ right+1+ys.length ≤ left+1 := by
        rcases hsep with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by simp at h; omega))
        · exact Or.inr (Or.inr (by simp at h; omega))
      obtain ⟨added, hbody, hdigit, hcarry', hlt, hrt, hframe⟩ :=
        radixWordAddAtPointers_continue pre tail m left right radix a b carry
          hw hwidth hr ha hb hc (by omega) (by omega) mladdr mpaddr mla mpb mc mr mz mone
      have preserve (z : ℤ) (hz : z < left) (h0 : z ≠ 0) (h1 : z ≠ 1)
          (h2 : z ≠ 2) (h3 : z ≠ 3) (h6 : z ≠ 6) (h18 : z ≠ 18) (h19 : z ≠ 19) :
          added z = m z := hframe z h0 h1 h2 h3 h6 h18 h19 (by omega)
      have h20 := preserve 20 (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have h7 := preserve 7 (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have h8 := preserve 8 (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have h4 := preserve 4 (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have h5 := preserve 5 (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      let next : ℤ → BitVec w := fun z => if z = 20 then added 20 + added 7 else added z
      have hback (fuel : ℕ) : EndStatement.exec P (fuel+2) mid.length added =
          EndStatement.exec P fuel e next := by
        have hneg : (added 8).toInt < 0 := by rw [h8]; exact mj
        simp only [EndStatement.exec, h₁₄, h₁₅, Int.reduceEq, ite_false, hneg, ite_true, next]
      have hnextCount : next 20 = BitVec.ofInt w (-(xs.length : ℤ)) := by
        simp only [next, if_pos rfl, h20, h7, mn, mone, ← BitVec.ofInt_add]
        congr 1
        simp
      have hnextX (j : ℕ) (hj : j < xs.length) : next (left+1+j) = BitVec.ofInt w xs[j] := by
        have hz : 21 < left+1+(j : ℤ) := by omega
        simp only [next, show left+1+(j : ℤ) ≠ 20 by omega, if_false]
        rw [hframe _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        convert mx (j+1) (by simpa using hj) using 2 <;> simp <;> omega
      have hnextY (j : ℕ) (hj : j < ys.length) : next (right+1+j) = BitVec.ofInt w ys[j] := by
        have hne : right+1+(j : ℤ) ≠ left := by
          rcases hsep with h | h | h
          · omega
          · simp at h
            omega
          · simp at h
            omega
        simp only [next, show right+1+(j : ℤ) ≠ 20 by omega, if_false]
        rw [hframe _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne]
        convert my (j+1) (by simpa using hj) using 2 <;> simp <;> omega
      obtain ⟨result, steps, hsteps, hrun, houtcarry, houtl, houtr, houtn, hout, hkeep⟩ :=
        ih next (left+1) (right+1) (current / radix) ys hnextcarry (by simpa using hlen)
          (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))
          (by omega) (by omega) (by simp at hle; omega) (by simp at hpe; omega) sepNext
          (by simpa [next] using hlt) (by simpa [next] using hrt) (by simpa [next, current] using hcarry')
          (by simpa [next, h4] using mr) (by simpa [next, h5] using mz)
          (by simpa [next, h7] using mone) (by simpa [next, h8] using mj) hnextCount hnextX hnextY
      have hcharge : charge ≤ 12 := by dsimp [charge]; split <;> decide
      refine ⟨result, steps+charge+3, by simp; omega, ?_, houtcarry, ?_, ?_, houtn, ?_, ?_⟩
      · rw [show before ++ radixWordAddLoop before.length ++ after = P from hprogram] at hrun ⊢
        let fuel := t+steps
        have htime : t+(steps+charge+3) = ((fuel+2)+charge)+1 := by dsimp [fuel]; omega
        have hb : EndStatement.exec P ((fuel+2)+charge) (e+2) m =
            EndStatement.exec P (fuel+2) mid.length added := by
          simpa [P, mid, hpre, hmid, charge, current, Nat.add_assoc] using hbody (fuel+2)
        exact (congrArg (fun time => EndStatement.exec P time e m) htime).trans
          ((radixWordBranch_taken P _ e (e+2) 20 m h₀ hnneg).trans
            (hb.trans ((hback fuel).trans hrun)))
      · convert houtl using 2 <;> simp <;> omega
      · convert houtr using 2 <;> simp <;> omega
      · intro j hj
        cases j with
        | zero =>
          have hs := hkeep left (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (Or.inl (by omega))
          have hs' : next left = BitVec.ofInt w (current % radix : ℕ) := by
            simpa [next, current, show left ≠ 20 by omega] using hdigit
          simpa [radixAdd, current] using hs.trans hs'
        | succ j =>
          have hj' : j < (radixAdd radix xs ys (current / radix)).1.length := by
            simpa [radixAdd, current] using hj
          convert hout j hj' using 2 <;> simp [radixAdd, current] <;> omega
      · intro z h0 h1 h2 h3 h6 h18 h19 h20' hz
        have hz' : z < left+1 ∨ left+1+xs.length ≤ z := by
          rcases hz with h | h
          · exact Or.inl (by omega)
          · right; simp at h; omega
        have hne : z ≠ left := by
          rcases hz with h | h
          · omega
          · simp at h
            omega
        exact (hkeep z h0 h1 h2 h3 h6 h18 h19 h20' hz').trans
          (by simpa [next, h20'] using hframe z h0 h1 h2 h3 h6 h18 h19 hne)

/-- Compare radix digits from most to least significant. Equality takes
the same branch as a smaller left operand. -/
def radixDigitsLE : List ℕ → List ℕ → Bool
  | a :: left, b :: right =>
    if a < b then true else if b < a then false else radixDigitsLE left right
  | [], _ => true
  | _, [] => false

/-- The value of a fixed-width valid radix array is strictly below the
place value of the next digit. -/
theorem radixDigitsValue_lt_pow (radix : ℕ) (hr : 0 < radix) (digits : List ℕ)
    (valid : ∀ d ∈ digits, d < radix) :
    radixDigitsValue radix digits < radix ^ digits.length := by
  induction digits with
  | nil => simp [radixDigitsValue]
  | cons digit rest ih =>
    have hrest := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    have hdigit := valid digit List.mem_cons_self
    have h := radixDivide_current_lt radix (radix ^ rest.length) digit
      (radixDigitsValue radix rest) hdigit hrest
    simpa [radixDigitsValue, pow_succ, Nat.mul_comm] using h

private theorem radixDigitsValue_append_singleton (radix : ℕ) (digits : List ℕ) (d : ℕ) :
    radixDigitsValue radix (digits ++ [d]) =
      radixDigitsValue radix digits + radix ^ digits.length * d := by
  induction digits with
  | nil => simp [radixDigitsValue]
  | cons a rest ih =>
    simp only [List.cons_append, radixDigitsValue, List.length_cons, pow_succ, ih]
    ring

theorem radixDigitsLE_correct (radix : ℕ) (hr : 0 < radix)
    (left right : List ℕ) (hlen : left.length = right.length)
    (hl : ∀ d ∈ left, d < radix) (hh : ∀ d ∈ right, d < radix) :
    radixDigitsLE left right = true ↔
      radixDigitsValue radix left.reverse ≤ radixDigitsValue radix right.reverse := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [radixDigitsLE, radixDigitsValue]
    | cons _ _ => simp at hlen
  | cons a left ih =>
    cases right with
    | nil => simp at hlen
    | cons b right =>
      have hlen' : left.length = right.length := by simpa using hlen
      have hl' (d : ℕ) (hd : d ∈ left) := hl d (List.mem_cons_of_mem _ hd)
      have hh' (d : ℕ) (hd : d ∈ right) := hh d (List.mem_cons_of_mem _ hd)
      have hleft := radixDigitsValue_lt_pow radix hr left.reverse (by simpa using hl')
      have hright := radixDigitsValue_lt_pow radix hr right.reverse (by simpa using hh')
      simp only [List.reverse_cons, radixDigitsValue_append_singleton, List.length_reverse, hlen']
      simp only [List.length_reverse, hlen'] at hleft hright
      let place := radix ^ right.length
      change radixDigitsLE (a :: left) (b :: right) = true ↔
        radixDigitsValue radix left.reverse + place*a ≤ radixDigitsValue radix right.reverse + place*b
      by_cases hab : a < b
      · have hp := Nat.mul_le_mul_left place (Nat.succ_le_of_lt hab)
        rw [Nat.mul_succ] at hp
        simp only [radixDigitsLE, if_pos hab, true_iff]
        change radixDigitsValue radix left.reverse < place at hleft
        omega
      · by_cases hba : b < a
        · have hp := Nat.mul_le_mul_left place (Nat.succ_le_of_lt hba)
          rw [Nat.mul_succ] at hp
          simp only [radixDigitsLE, if_neg hab, if_pos hba, Bool.false_eq_true, false_iff]
          change radixDigitsValue radix right.reverse < place at hright
          omega
        · have heq : a = b := by omega
          subst b
          simpa [radixDigitsLE] using ih right hlen' hl' hh'

/-- Read a pair of radix digits and dispatch to the first unequal
branch. Equal digits fall through to the next digit. -/
def radixWordCompareDigit (less greater : ℕ) : List EndStatement.Instr :=
  [.load 2 18, .load 3 19, .sub 6 2 3, .bltz 6 less, .sub 6 3 2, .bltz 6 greater]

theorem radixWordCompareDigit_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (less greater : ℕ) (left right : ℤ) (radix a b : ℕ)
    (hw : 0 < w) (hwidth : (radix : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : a < radix) (hb : b < radix) (hsource : right ≠ 2)
    (ml : (m 18).toInt = left) (mr : (m 19).toInt = right)
    (ma : m left = BitVec.ofInt w a) (mb : m right = BitVec.ofInt w b) :
    let P := before ++ radixWordCompareDigit less greater ++ after
    let target := if a < b then less else if b < a then greater else before.length+6
    let charge := if a < b then 4 else 6
    ∃ result, (∀ t, EndStatement.exec P (t+charge) before.length m =
      EndStatement.exec P t target result) ∧
      (∀ z, z ≠ 2 → z ≠ 3 → z ≠ 6 → result z = m z) := by
  let e := before.length
  let P := before ++ radixWordCompareDigit less greater ++ after
  have lookup (i : ℕ) (hi : i < 6) :
      P.getD (e+i) .reject = (radixWordCompareDigit less greater).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length+i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [radixWordCompareDigit] using hi)]
  have h₀ : P.getD e .reject = .load 2 18 := lookup 0 (by decide)
  have h₁ : P.getD (e+1) .reject = .load 3 19 := lookup 1 (by decide)
  have h₂ : P.getD (e+2) .reject = .sub 6 2 3 := lookup 2 (by decide)
  have h₃ : P.getD (e+3) .reject = .bltz 6 less := lookup 3 (by decide)
  have h₄ : P.getD (e+4) .reject = .sub 6 3 2 := lookup 4 (by decide)
  have h₅ : P.getD (e+5) .reject = .bltz 6 greater := lookup 5 (by decide)
  let raw : ℤ → BitVec w := fun z =>
    if z = 6 then BitVec.ofInt w ((a : ℤ)-b)
    else if z = 3 then m right else if z = 2 then m left else m z
  let reversed : ℤ → BitVec w := fun z =>
    if z = 6 then BitVec.ofInt w ((b : ℤ)-a) else raw z
  change ∃ result, (∀ t, EndStatement.exec P _ e m = EndStatement.exec P t _ result) ∧ _
  clear_value P
  have hload (fuel : ℕ) : EndStatement.exec P (fuel+3) e m =
      EndStatement.exec P fuel (e+3) raw := by
    simp only [EndStatement.exec, h₀, h₁, h₂, Int.reduceEq, ml, mr, hsource, ite_false, ite_true,
      ma, mb, raw, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
  have hsign : (BitVec.ofInt w ((a : ℤ)-b)).toInt = (a : ℤ)-b :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hsign' : (BitVec.ofInt w ((b : ℤ)-a)).toInt = (b : ℤ)-a :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  by_cases hab : a < b
  · rw [if_pos hab, if_pos hab]
    have hneg : (raw 6).toInt < 0 := by
      simp only [raw, if_pos rfl, hsign]
      omega
    exact ⟨raw, fun t => (hload (t+1)).trans (radixWordBranch_taken P t (e+3) less 6 raw h₃ hneg),
      fun z h2 h3 h6 => by simp [raw, h2, h3, h6]⟩
  · rw [if_neg hab, if_neg hab]
    have hneg : ¬ (BitVec.ofInt w ((a : ℤ)-b)).toInt < 0 := by rw [hsign]; omega
    have hsignCase : ((BitVec.ofInt w ((b : ℤ)-a)).toInt < 0) ↔ b < a := by rw [hsign']; omega
    simp only [sub_eq_add_neg] at hneg hsignCase
    refine ⟨reversed, ?_, fun z h2 h3 h6 => by simp [reversed, raw, h2, h3, h6]⟩
    intro t
    refine (hload (t+3)).trans ?_
    simp only [EndStatement.exec, h₃, h₄, h₅, raw, reversed, Int.reduceEq, ite_false, ite_true,
      hneg, hsignCase, mb, ma, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      sub_eq_add_neg, e, Nat.add_assoc]

/-- Read-only high-to-low comparison loop. The `le` continuation also
handles equality after the loop counter reaches zero. -/
def radixWordCompareLoop (entry le greater : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 le] ++ radixWordCompareDigit le greater ++
    [.sub 18 18 7, .sub 19 19 7, .add 20 20 7, .bltz 8 entry]

set_option maxHeartbeats 800000 in
theorem radixWordCompareLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (le greater : ℕ) (left right : ℤ) (radix t : ℕ) (xs ys : List ℕ)
    (hw : 0 < w) (hr : 0 < radix) (hwidth : (radix : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < radix) (hy : ∀ b ∈ ys, b < radix)
    (hl : 21 ≤ left) (hp : 21 ≤ right)
    (hle : left+xs.length ≤ (2 : ℤ)^(w-1)) (hpe : right+ys.length ≤ (2 : ℤ)^(w-1))
    (ml : m 18 = BitVec.ofInt w (left+xs.length-1))
    (mp : m 19 = BitVec.ofInt w (right+ys.length-1))
    (mone : m 7 = BitVec.ofInt w 1) (mj : (m 8).toInt < 0)
    (mn : m 20 = BitVec.ofInt w (-(xs.length : ℤ)))
    (mx : ∀ j (hj : j < xs.length), m (left+xs.length-1-j) = BitVec.ofInt w xs[j])
    (my : ∀ j (hj : j < ys.length), m (right+ys.length-1-j) = BitVec.ofInt w ys[j]) :
    let P := before ++ radixWordCompareLoop before.length le greater ++ after
    let target := if radixDigitsValue radix xs.reverse ≤ radixDigitsValue radix ys.reverse
      then le else greater
    ∃ (result : ℤ → BitVec w) (steps : ℕ), steps ≤ 11*xs.length+2 ∧
      EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target result ∧
      (∀ z, z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 → result z = m z) := by
  let e := before.length
  let head : List EndStatement.Instr := [.bltz 20 (e+2), .bltz 8 le]
  let pre := before ++ head
  let mid := pre ++ radixWordCompareDigit le greater
  let tail := [.sub 18 18 7, .sub 19 19 7, .add 20 20 7, .bltz 8 e] ++ after
  let P := mid ++ tail
  have hpre : pre.length = e+2 := by simp [pre, head, e]
  have hmid : mid.length = e+8 := by simp [mid, hpre, radixWordCompareDigit]
  have hprogram : before ++ radixWordCompareLoop before.length le greater ++ after = P := by
    simp [P, mid, pre, head, tail, e, radixWordCompareLoop, List.append_assoc]
  have h₀ : P.getD e .reject = .bltz 20 (e+2) := by
    rw [← hprogram]
    simp [e, radixWordCompareLoop, List.append_assoc]
  have h₁ : P.getD (e+1) .reject = .bltz 8 le := by
    rw [← hprogram]
    simp [e, radixWordCompareLoop, List.append_assoc]
  have h₈ : P.getD mid.length .reject = .sub 18 18 7 := by simp [P, tail]
  have h₉ : P.getD (mid.length+1) .reject = .sub 19 19 7 := by simp [P, tail]
  have h₁₀ : P.getD (mid.length+2) .reject = .add 20 20 7 := by simp [P, tail]
  have h₁₁ : P.getD (mid.length+3) .reject = .bltz 8 e := by simp [P, tail]
  have hcompare := radixDigitsLE_correct radix hr xs ys hlen hx hy
  have htarget : (if radixDigitsValue radix xs.reverse ≤ radixDigitsValue radix ys.reverse
      then le else greater) = (if radixDigitsLE xs ys = true then le else greater) := by
    by_cases h : radixDigitsLE xs ys = true
    · simp [h, hcompare.mp h]
    · have hn : ¬ radixDigitsValue radix xs.reverse ≤ radixDigitsValue radix ys.reverse :=
        fun hv => h (hcompare.mpr hv)
      rw [if_neg hn, if_neg h]
  dsimp only
  rw [hprogram, htarget]
  clear hcompare htarget
  induction xs generalizing ys m with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      have hzero : m 20 = 0 := by simpa using mn
      have hnot : ¬ (m 20).toInt < 0 := by rw [hzero]; simp
      refine ⟨m, 2, by simp, ?_, fun _ _ _ _ _ _ _ => rfl⟩
      change EndStatement.exec P (t+2) e m = EndStatement.exec P t le m
      simp only [EndStatement.exec, h₀, h₁, hnot, mj, ite_false, ite_true]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      let ltop := left+(xs.length : ℤ)
      let rtop := right+(ys.length : ℤ)
      have hL : left+((a :: xs).length : ℤ)-1 = ltop := by simp [ltop]; omega
      have hR : right+((b :: ys).length : ℤ)-1 = rtop := by simp [rtop]; omega
      have hleft : 21 ≤ ltop := by dsimp [ltop]; omega
      have hright : 21 ≤ rtop := by dsimp [rtop]; omega
      have hnneg : (m 20).toInt < 0 := by
        rw [mn, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
        simp
        omega
      have mladdr : (m 18).toInt = ltop := by
        rw [ml, hL, BitVec.toInt_ofInt_eq_self hw (by omega) (by dsimp [ltop]; omega)]
      have mpaddr : (m 19).toInt = rtop := by
        rw [mp, hR, BitVec.toInt_ofInt_eq_self hw (by omega) (by dsimp [rtop]; omega)]
      have mla : m ltop = BitVec.ofInt w a := by
        have h := mx 0 (by simp)
        rw [hL, Nat.cast_zero, sub_zero] at h
        exact h
      have mpb : m rtop = BitVec.ofInt w b := by
        have h := my 0 (by simp)
        rw [hR, Nat.cast_zero, sub_zero] at h
        exact h
      obtain ⟨compared, hbody, hframe⟩ :=
        radixWordCompareDigit_continue pre tail m le greater ltop rtop radix a b hw hwidth
          (hx a List.mem_cons_self) (hy b List.mem_cons_self) (by omega) mladdr mpaddr mla mpb
      have frame : ∀ z, z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 18 → z ≠ 19 → z ≠ 20 →
          compared z = m z := fun z h2 h3 h6 _ _ _ => hframe z h2 h3 h6
      by_cases hab : a < b
      · refine ⟨compared, 5, by simp; omega, ?_, frame⟩
        have h := hbody t
        simp only [if_pos hab] at h
        have he : EndStatement.exec P (t+4) (e+2) m = EndStatement.exec P t le compared := by
          simpa only [P, mid, hpre] using h
        simp only [radixDigitsLE, if_pos hab, ite_true]
        exact (radixWordBranch_taken P (t+4) e (e+2) 20 m h₀ hnneg).trans he
      · by_cases hba : b < a
        · refine ⟨compared, 7, by simp; omega, ?_, frame⟩
          have h := hbody t
          simp only [if_neg hab, if_pos hba] at h
          have he : EndStatement.exec P (t+6) (e+2) m = EndStatement.exec P t greater compared := by
            simpa only [P, mid, hpre] using h
          simp only [radixDigitsLE, if_neg hab, if_pos hba, Bool.false_eq_true, ite_false]
          exact (radixWordBranch_taken P (t+6) e (e+2) 20 m h₀ hnneg).trans he
        · let next : ℤ → BitVec w := fun z =>
            if z = 18 then BitVec.ofInt w (ltop-1)
            else if z = 19 then BitVec.ofInt w (rtop-1)
            else if z = 20 then BitVec.ofInt w (-(xs.length : ℤ)) else compared z
          have hp18 : compared 18 = m 18 := hframe 18 (by decide) (by decide) (by decide)
          have hp19 : compared 19 = m 19 := hframe 19 (by decide) (by decide) (by decide)
          have hp20 : compared 20 = m 20 := hframe 20 (by decide) (by decide) (by decide)
          have hp7 : compared 7 = m 7 := hframe 7 (by decide) (by decide) (by decide)
          have hp8 : compared 8 = m 8 := hframe 8 (by decide) (by decide) (by decide)
          have hback (fuel : ℕ) : EndStatement.exec P (fuel+4) mid.length compared =
              EndStatement.exec P fuel e next := by
            have hneg : (compared 8).toInt < 0 := by rw [hp8]; exact mj
            have hcount : -(↑(a :: xs).length : ℤ)+1 = -(xs.length : ℤ) := by simp <;> omega
            simp only [EndStatement.exec, h₈, h₉, h₁₀, h₁₁, Int.reduceEq, ite_false, ite_true,
              hneg, next, hp18, hp19, hp20, hp7, ml, mp, mn, mone, hL, hR,
              BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, hcount, sub_eq_add_neg]
            congr 1
            funext z
            by_cases h18 : z = 18 <;> by_cases h19 : z = 19 <;> by_cases h20 : z = 20 <;> simp_all
          have keep (z : ℤ) (h2 : z ≠ 2) (h3 : z ≠ 3) (h6 : z ≠ 6)
              (h18 : z ≠ 18) (h19 : z ≠ 19) (h20 : z ≠ 20) : next z = m z := by
            simp [next, h18, h19, h20, hframe z h2 h3 h6]
          have hnextX (j : ℕ) (hj : j < xs.length) :
              next (left+xs.length-1-j) = BitVec.ofInt w xs[j] := by
            have hz : 21 ≤ left+(xs.length : ℤ)-1-j := by omega
            rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            convert mx (j+1) (by simpa using hj) using 2 <;> simp <;> omega
          have hnextY (j : ℕ) (hj : j < ys.length) :
              next (right+ys.length-1-j) = BitVec.ofInt w ys[j] := by
            have hz : 21 ≤ right+(ys.length : ℤ)-1-j := by omega
            rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            convert my (j+1) (by simpa using hj) using 2 <;> simp <;> omega
          obtain ⟨result, steps, hsteps, hrun, hkeep⟩ := ih next ys (by simpa using hlen)
            (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun b hb => hy b (List.mem_cons_of_mem _ hb))
            (by simp at hle; omega) (by simp at hpe; omega)
            (by simp [next, ltop]) (by simp [next, rtop])
            (by simpa [next, hp7] using mone) (by simpa [next, hp8] using mj)
            (by simp [next]) hnextX hnextY
          refine ⟨result, steps+11, by simp; omega, ?_, ?_⟩
          · simp only [radixDigitsLE, if_neg hab, if_neg hba]
            let fuel := t+steps
            have htime : t+(steps+11) = ((fuel+4)+6)+1 := by dsimp [fuel]; omega
            have he : EndStatement.exec P ((fuel+4)+6) (e+2) m =
                EndStatement.exec P (fuel+4) mid.length compared := by
              simpa only [P, mid, hpre, hmid, if_neg hab, if_neg hba] using hbody (fuel+4)
            exact (congrArg (fun budget => EndStatement.exec P budget e m) htime).trans
              ((radixWordBranch_taken P _ e (e+2) 20 m h₀ hnneg).trans
                (he.trans ((hback fuel).trans hrun)))
          · intro z h2 h3 h6 h18 h19 h20
            exact (hkeep z h2 h3 h6 h18 h19 h20).trans (keep z h2 h3 h6 h18 h19 h20)

/-- Encode a natural into a fixed number of little-endian radix digits. -/
def radixFixedDigits (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count+1, value => value % radix :: radixFixedDigits radix count (value / radix)

theorem radixFixedDigits_spec (radix count value : ℕ) (hr : 0 < radix)
    (fits : value < radix ^ count) :
    let digits := radixFixedDigits radix count value
    digits.length = count ∧ (∀ digit ∈ digits, digit < radix) ∧
      radixDigitsValue radix digits = value := by
  induction count generalizing value with
  | zero =>
    have hvalue : value = 0 := by simpa using fits
    simp [radixFixedDigits, radixDigitsValue, hvalue]
  | succ count ih =>
    have hquot : value / radix < radix ^ count := by
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      simpa only [Nat.pow_succ] using fits
    obtain ⟨hlen, hdigits, hval⟩ := ih (value / radix) hquot
    simp only [radixFixedDigits, List.length_cons, hlen, true_and]
    constructor
    · intro digit h
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact Nat.mod_lt _ hr
      · exact hdigits digit h
    · simp only [radixDigitsValue, hval, Nat.mod_add_div]

/-- Allocate enough fixed-width limbs for the sampler's cache totals and
for either sum used in a branch comparison. The extra bit makes the
capacity bound strict even when an upper bound is attained. -/
theorem radixSamplingBranchSum_fits (events eventBits termBits depth limbs sum : ℕ)
    (hevents : events ≤ 2 ^ eventBits) (hsum : sum ≤ 2 * (events * 2 ^ termBits))
    (hcapacity : eventBits+termBits+2 ≤ depth*limbs) :
    sum < (2 ^ depth) ^ limbs := by
  have hsum' : sum ≤ 2 ^ (eventBits+termBits+1) := by
    calc
      sum ≤ 2 * (events * 2 ^ termBits) := hsum
      _ ≤ 2 * (2 ^ eventBits * 2 ^ termBits) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hevents)
      _ = _ := by rw [pow_succ, pow_add, Nat.mul_comm 2]
  rw [← pow_mul]
  exact hsum'.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Both branch sums can share a fixed radix layout. This instantiates
the per-event cache and arithmetic bounds used by the sampler loop. -/
theorem radixSamplingStep_sums_encode {C : Type*} {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ) (c : C) (current : Vector ℕ n)
    (eventBits termBits depth limbs : ℕ)
    (htake : ∀ e, take e c ≤ 2) (hevents : n ≤ 2 ^ eventBits)
    (hmass : current.toList.sum ≤ n * 2 ^ termBits)
    (hcapacity : eventBits+termBits+2 ≤ depth*limbs) :
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    ∀ total ∈ [skip.toList.sum, chosen.toList.sum],
      let digits := radixFixedDigits (2^depth) limbs total
      digits.length = limbs ∧ (∀ digit ∈ digits, digit < 2^depth) ∧
        radixDigitsValue (2^depth) digits = total := by
  let skip := Vector.ofFn fun e =>
    current.get e / (denominator - takeRate + takeRate * take e c)
  let chosen := Vector.ofFn fun e => skip.get e * take e c
  change ∀ total ∈ [skip.toList.sum, chosen.toList.sum], _
  obtain ⟨hskip, hchosen, _⟩ :=
    alignedSamplingIntegerStep_sum_bounds denominator takeRate take c current htake
  intro total htotal
  have htotal' : total ≤ 2 * (n * 2 ^ termBits) := by
    rcases List.mem_cons.mp htotal with h | h
    · rw [h]
      have hle : skip.toList.sum ≤ n * 2 ^ termBits := hskip.trans hmass
      omega
    · have h' : total = chosen.toList.sum := by simpa using h
      exact h'.le.trans (hchosen.trans (Nat.mul_le_mul_left _ hmass))
  exact radixFixedDigits_spec (2^depth) limbs total (by positivity)
    (radixSamplingBranchSum_fits n eventBits termBits depth limbs total hevents htotal' hcapacity)

end APSPResearch

end

/-! ### merged from `SelectorTileDescriptorPlan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- One tile's static metadata is 51 consecutive words. Each transform
descriptor is preceded by its own past-the-end pointer. -/
structure SelectorTileMetadataLayout where
  start : ℕ

namespace SelectorTileMetadataLayout

def leftPointer (p : SelectorTileMetadataLayout) : ℕ := p.start
def leftDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+1
def rightPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+15
def rightDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+16
def products (p : SelectorTileMetadataLayout) : ℕ := p.start+30
def outputPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+36
def outputDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+37
def limit (p : SelectorTileMetadataLayout) : ℕ := p.start+51

theorem slots_disjoint (p : SelectorTileMetadataLayout) :
    p.leftDescriptor+14 = p.rightPointer ∧ p.rightDescriptor+14 = p.products ∧
      p.products+6 = p.outputPointer ∧ p.outputDescriptor+14 = p.limit := by
  simp [leftDescriptor,rightPointer,rightDescriptor,products,outputPointer,outputDescriptor,limit]

/-- Metadata for distinct rows of a batch never overlaps. -/
def atRow (base row : ℕ) : SelectorTileMetadataLayout := ⟨base+51*row⟩

theorem rows_disjoint (base i j : ℕ) (h : i < j) :
    (atRow base i).limit ≤ (atRow base j).start := by
  simp only [atRow,limit]
  omega

theorem row_fits (base batch i : ℕ) (h : i < batch) :
    (atRow base i).limit ≤ base+51*batch := by
  simp only [atRow,limit]
  omega

end SelectorTileMetadataLayout

def SelectorGeneratorConfig.descriptorWithPointer {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) : List ℤ :=
  (p+15)::c.descriptor base inputBase stride

@[simp] theorem selectorDescriptorWithPointer_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) :
    (c.descriptorWithPointer p base inputBase stride).length = 15 := rfl

def selectorProductDescriptorWords (left right output len : ℕ) : List ℤ :=
  [left,right,output,-(len:ℤ),1,-1]

@[simp] theorem selectorProductDescriptorWords_length (left right output len : ℕ) :
    (selectorProductDescriptorWords left right output len).length = 6 := rfl

/-- Data contract for a contiguous metadata fragment. -/
def SelectorMetadataLoaded {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (values : List ℤ) : Prop :=
  ∀ i : Fin values.length, m (p+i.val) = BitVec.ofInt w (values.get i)

theorem selectorMetadataLoaded_split {w : ℕ} (m : ℤ → BitVec w)
    (p : ℤ) (left right : List ℤ) (h : SelectorMetadataLoaded m p (left++right)) :
    SelectorMetadataLoaded m p left ∧ SelectorMetadataLoaded m (p+left.length) right := by
  constructor
  · intro i
    have hi : i.val < (left++right).length := by simp; omega
    have hget : (left++right)[i.val] = left[i.val] := List.getElem_append_left i.isLt
    exact (h ⟨i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
  · intro i
    have hi : left.length+i.val < (left++right).length := by simp
    have hget : (left++right)[left.length+i.val] = right[i.val] := by
      rw [List.getElem_append_right (by omega : left.length ≤ left.length+i.val)]
      simp
    have h' := (h ⟨left.length+i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
    change m (p+((left.length+i.val:ℕ):ℤ)) = _ at h'
    simpa [Nat.cast_add,add_assoc] using h'

theorem selectorMetadataLoaded_transport {w : ℕ} {m m' : ℤ → BitVec w}
    {p : ℤ} {values : List ℤ} (h : SelectorMetadataLoaded m p values)
    (hf : ∀ x : ℤ, p ≤ x → x < p+values.length → m' x = m x) :
    SelectorMetadataLoaded m' p values := by
  intro i
  have hi : (i.val:ℤ) < values.length := by exact_mod_cast i.isLt
  exact (hf _ (by omega) (by omega)).trans (h i)

private def selectorTileDescriptorPrep : List SelectorRegisterOp :=
  [.add 3 1 1, .add 3 3 3, .add 3 3 3, .add 3 3 3, .sub 3 3 1,
    .add 3 20 3, .add 0 44 2]

private def selectorTileDescriptorSources : List ℤ :=
  [3,5,16,17,18,19,21,31,32,33,34,35,39,42,0]

/-- Emit one transform descriptor and its pointer from the scalar ABI.
Register 20 is the metadata cursor. -/
def selectorWriteTransformDescriptor : List EndStatement.Instr :=
  selectorTileDescriptorPrep.map SelectorRegisterOp.instr ++ selectorStackPushWords selectorTileDescriptorSources

theorem selectorWriteTransformDescriptor_length : selectorWriteTransformDescriptor.length = 37 := by
  simp [selectorWriteTransformDescriptor,selectorTileDescriptorPrep,selectorTileDescriptorSources]

private theorem selectorWriteMetadata_continue {w : ℕ} (before after : List EndStatement.Instr)
    (prep : List SelectorRegisterOp) (regs : List ℤ) (m : ℤ → BitVec w)
    (p : ℤ) (values : List ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+regs.length < (2:ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, r < 44 ∧ r ≠ 20)
    (hdata : regs.map (prep.foldl SelectorRegisterOp.apply m) = values.map (BitVec.ofInt w))
    (hptr : (prep.foldl SelectorRegisterOp.apply m) 20 = BitVec.ofInt w p)
    (hone : (prep.foldl SelectorRegisterOp.apply m) 1 = 1) :
    let P := before ++ prep.map SelectorRegisterOp.instr ++ selectorStackPushWords regs ++ after
    let next := selectorPushWordsState (prep.foldl SelectorRegisterOp.apply m) p regs
    EndStatement.exec P (t+(prep.length+2*regs.length)) before.length m =
      EndStatement.exec P t (before.length+(prep.length+2*regs.length)) next ∧
    next 20 = BitVec.ofInt w (p+regs.length) ∧ SelectorMetadataLoaded next p values ∧
    ∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) →
      next x = (prep.foldl SelectorRegisterOp.apply m) x := by
  let P := before ++ prep.map SelectorRegisterOp.instr ++ selectorStackPushWords regs ++ after
  let pre := before ++ prep.map SelectorRegisterOp.instr
  let mid := prep.foldl SelectorRegisterOp.apply m
  let next := selectorPushWordsState mid p regs
  have hpre : pre.length = before.length+prep.length := by simp [pre]
  have hcode : pre ++ selectorStackPushWords regs ++ after = P := rfl
  have he := SelectorRegisterOp.run_continue before (selectorStackPushWords regs ++ after) prep m (t+2*regs.length)
  have h₁ : EndStatement.exec P (t+(prep.length+2*regs.length)) before.length m =
      EndStatement.exec P (t+2*regs.length) pre.length mid := by
    simpa [P,hpre,mid,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he
  obtain ⟨hh,hout,hframe⟩ := selectorStackPushWords_continue pre after mid regs p t hw
    (by omega) hend hptr hone
  rw [hcode] at hh
  have h₂ : EndStatement.exec P (t+2*regs.length) pre.length mid =
      EndStatement.exec P t (before.length+(prep.length+2*regs.length)) next := by
    simpa only [hpre,Nat.add_assoc,next] using hh
  refine ⟨h₁.trans h₂,hout,?_,hframe⟩
  intro i
  have hlen : regs.length = values.length := by
    simpa only [List.length_map] using congrArg List.length hdata
  have hk : i.val < regs.length := by rw [hlen]; exact i.isLt
  let k : Fin regs.length := ⟨i.val,hk⟩
  have hval := congrArg (fun l : List (BitVec w) => l[i.val]?) hdata
  have hi := i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk,
    Option.map_some,Option.some.injEq] at hval
  exact (selectorPushWordsState_data mid p regs k hregs hp).trans hval

private theorem selectorTransformDescriptorPrep_frame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (h0 : x ≠ 0) (h3 : x ≠ 3) :
    (selectorTileDescriptorPrep.foldl SelectorRegisterOp.apply m) x = m x := by
  simp [selectorTileDescriptorPrep,SelectorRegisterOp.apply,h0,h3]

theorem selectorWriteTransformDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (p : ℤ)
    (base ib stride t : ℕ) (hp : 46 ≤ p) (hend : p+15 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (args : SelectorInitArguments c m base ib stride) :
    let P := before ++ selectorWriteTransformDescriptor ++ after
    ∃ next, EndStatement.exec P (t+37) before.length m = EndStatement.exec P t (before.length+37) next ∧
      SelectorMetadataLoaded next p (c.descriptorWithPointer p base ib stride) ∧
      next 20 = BitVec.ofInt w (p+15) ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 20 → (x < p ∨ p+15 ≤ x) → next x = m x := by
  let mid := selectorTileDescriptorPrep.foldl SelectorRegisterOp.apply m
  have hkeep (x : ℤ) (h0 : x ≠ 0) (h3 : x ≠ 3) : mid x = m x :=
    selectorTransformDescriptorPrep_frame m x h0 h3
  have h0 : mid 0 = BitVec.ofInt w c.records := by
    simp [mid,selectorTileDescriptorPrep,SelectorRegisterOp.apply,hzero,args.record]
  have h3 : mid 3 = BitVec.ofInt w (p+15) := by
    simp only [mid,selectorTileDescriptorPrep,List.foldl_cons,List.foldl_nil,SelectorRegisterOp.apply,
      Function.update_of_ne (by decide : (3:ℤ) ≠ 0),Function.update_of_ne (by decide : (20:ℤ) ≠ 3),
      Function.update_of_ne (by decide : (1:ℤ) ≠ 3),Function.update_self,hptr,hone]
    have hOne : (1:BitVec w) = BitVec.ofInt w 1 := rfl
    simp only [hOne,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]
    rfl
  have hdata : selectorTileDescriptorSources.map mid = (c.descriptorWithPointer p base ib stride).map (BitVec.ofInt w) := by
    simp (disch := decide) [selectorTileDescriptorSources,SelectorGeneratorConfig.descriptorWithPointer,SelectorGeneratorConfig.descriptor,
      h0,h3,hkeep,args.temporary,args.base,args.inputBase,args.inputStride,args.depth,args.stack,args.space,args.offset,
      args.right,args.coefficient,args.zeroCell,args.left,args.power]
  have hregs (r : ℤ) (hr : r ∈ selectorTileDescriptorSources) : r < 44 ∧ r ≠ 20 := by
    simp [selectorTileDescriptorSources] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨he,hp',hload,hf⟩ := selectorWriteMetadata_continue before after selectorTileDescriptorPrep
    selectorTileDescriptorSources m p (c.descriptorWithPointer p base ib stride) t
    (by have h := c.wordWidth; omega) (by omega) (by simpa [selectorTileDescriptorSources] using hend)
    hregs hdata ((hkeep 20 (by decide) (by decide)).trans hptr)
    ((hkeep 1 (by decide) (by decide)).trans hone)
  refine ⟨_,?_,hload,?_,?_⟩
  · simpa [selectorWriteTransformDescriptor,selectorTileDescriptorPrep,selectorTileDescriptorSources,List.append_assoc] using he
  · simpa [selectorTileDescriptorSources] using hp'
  · intro x h0 h3 h20 hout
    exact (hf x h20 (by simpa [selectorTileDescriptorSources] using hout)).trans (hkeep x h0 h3)

private def selectorTileProductPrep : List SelectorRegisterOp := [.sub 3 2 19, .sub 4 2 1]

private def selectorTileProductSources : List ℤ := [16,17,18,3,1,4]

/-- Emit the pointwise descriptor from cells 16–19 and the metadata cursor. -/
def selectorWriteProductDescriptor : List EndStatement.Instr :=
  selectorTileProductPrep.map SelectorRegisterOp.instr ++ selectorStackPushWords selectorTileProductSources

theorem selectorWriteProductDescriptor_length : selectorWriteProductDescriptor.length = 14 := by
  simp [selectorWriteProductDescriptor,selectorTileProductPrep,selectorTileProductSources]

theorem selectorWriteProductDescriptor_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (p : ℤ)
    (left right output len t : ℕ) (hw : 0 < w) (hp : 46 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hl : m 16 = BitVec.ofInt w left) (hr : m 17 = BitVec.ofInt w right)
    (ho : m 18 = BitVec.ofInt w output) (hn : m 19 = BitVec.ofInt w len) :
    let P := before ++ selectorWriteProductDescriptor ++ after
    ∃ next, EndStatement.exec P (t+14) before.length m = EndStatement.exec P t (before.length+14) next ∧
      SelectorMetadataLoaded next p (selectorProductDescriptorWords left right output len) ∧
      next 20 = BitVec.ofInt w (p+6) ∧
      ∀ x : ℤ, x ≠ 3 → x ≠ 4 → x ≠ 20 → (x < p ∨ p+6 ≤ x) → next x = m x := by
  let mid := selectorTileProductPrep.foldl SelectorRegisterOp.apply m
  have hkeep (x : ℤ) (h3 : x ≠ 3) (h4 : x ≠ 4) : mid x = m x := by
    simp [mid,selectorTileProductPrep,SelectorRegisterOp.apply,h3,h4]
  have hdata : selectorTileProductSources.map mid =
      (selectorProductDescriptorWords left right output len).map (BitVec.ofInt w) := by
    simp [selectorTileProductSources,selectorProductDescriptorWords,mid,selectorTileProductPrep,
      SelectorRegisterOp.apply,hl,hr,ho,hn,hzero,hone,BitVec.ofInt_neg]
  have hregs (r : ℤ) (hr : r ∈ selectorTileProductSources) : r < 44 ∧ r ≠ 20 := by
    simp [selectorTileProductSources] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  obtain ⟨he,hp',hload,hf⟩ := selectorWriteMetadata_continue before after selectorTileProductPrep
    selectorTileProductSources m p (selectorProductDescriptorWords left right output len) t
    hw (by omega) (by simpa [selectorTileProductSources] using hend)
    hregs hdata ((hkeep 20 (by decide) (by decide)).trans hptr)
    ((hkeep 1 (by decide) (by decide)).trans hone)
  refine ⟨_,?_,hload,?_,?_⟩
  · simpa [selectorWriteProductDescriptor,selectorTileProductPrep,selectorTileProductSources,List.append_assoc] using he
  · simpa [selectorTileProductSources] using hp'
  · intro x h3 h4 h20 hout
    exact (hf x h20 (by simpa [selectorTileProductSources] using hout)).trans (hkeep x h3 h4)

end APSPResearch

end

/-! ### merged from `SelectorRequestBuckets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Group requests by a dense selector key. Write request IDs first, then
use the verified stable counting sort to produce IDs and bucket starts. -/
def selectorRequestBucketsBody (pSort : ℕ) : Stmt :=
  pass 6 (v 0) (v 1) (v 6) ;;
  .call pSort [v 0,v 1,v 2,v 3,k 1,k 0,v 4,v 5] 0

theorem selectorRequestBuckets_meets {lim : Limits} {P : Program}
    {d entry pSort n src dst key buckets cnt protect : ℕ} {μ : ℕ → ℤ} {keyOf : ℕ → ℕ}
    (hentry : P[entry]? = some (selectorRequestBucketsBody pSort))
    (hsort : P[pSort]? = some countSortBody)
    (hkeys : ∀ i < n, μ (key+i) = (keyOf i : ℤ))
    (hkeyLt : ∀ i < n, keyOf i < buckets)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hkey : key+n ≤ lim.space) (hcnt : cnt+(buckets+1) ≤ lim.space)
    (hsd : Apart src n dst n) (hsk : Apart src n key n) (hsc : Apart src n cnt (buckets+1))
    (hdk : Apart dst n key n) (hdc : Apart dst n cnt (buckets+1))
    (hkc : Apart key n cnt (buckets+1))
    (hps : protect ≤ src) (hpd : protect ≤ dst) (hpc : protect ≤ cnt)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [n,src,dst,key,buckets,cnt] μ
      (13*n+countSortTime n buckets+35) fun _ mem =>
      (∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ)) ∧
      (∀ t ≤ buckets, mem (cnt+t) = (cntLt keyOf t n : ℤ)) ∧
      (∀ i < n, mem (key+i) = μ (key+i)) ∧ Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold selectorRequestBucketsBody
  let f := fun i : ℕ => (i : ℤ)
  refine Ends.next (13*n+6) ((Ends.pass (c := 6) (x := 0) (y := 1) (e := v 6)
    (T := 13*n+6) f (fun i hi => ?_)
      (Q := fun σ => σ.mem = wrote μ src f n ∧
      σ.loc = Function.update (frame [n,src,dst,key,buckets,cnt]) 6 n)
      ⟨rfl,rfl⟩ hw hsrc rfl rfl).mono le_rfl ?_) (by omega)
  · simp [f, Expr.Safe, Expr.val]
  · rintro ⟨loc,mem⟩ ⟨rfl,rfl⟩
    rw [update_frame_setLocal]
    let args : Light.CountSort.Args := ⟨n,src,dst,key,1,0,buckets,cnt⟩
    have hp : Light.CountSort.Pre lim (wrote μ src f n) args id keyOf :=
      { hw := hw
        srcB := hsrc
        dstB := hdst
        cntB := hcnt
        items := fun i hi => wrote_done hi
        keyB := fun i hi => by
          change i < n at hi
          simp [args, Light.CountSort.Args.keyCell]
          omega
        keys := fun i hi => by
          change i < n at hi
          simp only [args, Light.CountSort.Args.keyCell, id_eq, Nat.mul_one, Nat.add_zero]
          rw [wrote_rest (by unfold Apart at hsk; omega)]
          exact hkeys i hi
        keyLt := hkeyLt
        srcDst := hsd
        srcCnt := hsc
        dstCnt := hdc
        keyDst := fun i hi => by
          change i < n at hi
          simp only [args, Light.CountSort.Args.keyCell, id_eq, Nat.mul_one, Nat.add_zero]
          unfold Outside Apart at *
          omega
        keyCnt := fun i hi => by
          change i < n at hi
          simp only [args, Light.CountSort.Args.keyCell, id_eq, Nat.mul_one, Nat.add_zero]
          unfold Outside Apart at *
          omega }
    refine Ends.callTo (countSort_meets hsort hp) ?_ ?_ hdepth ?_
    · intro ret mem' post
      have hsame : SameOutside2 (wrote μ src f n) mem' dst n cnt (buckets+1) := post.same
      refine ⟨post.placed,post.starts,?_,?_⟩
      · intro i hi
        exact (hsame (key+i)
          ⟨by simpa [args, Light.CountSort.Args.keyCell] using hp.keyDst i hi,
           by simpa [args, Light.CountSort.Args.keyCell] using hp.keyCnt i hi⟩).trans
          (wrote_rest (by unfold Apart at hsk; omega))
      · intro i hi
        exact (hsame i ⟨Or.inl (by omega),Or.inl (by omega)⟩).trans (wrote_rest (by omega))
    · light_side [args]
    · light_time [args]

/-- Rank a tuple of bounded fields without enumerating tuples. -/
def selectorKeyRank (radix digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => selectorKeyRank radix digit j * radix j + digit j

def selectorKeySpace (radix : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => selectorKeySpace radix j * radix j

theorem selectorKeyRank_lt (radix digit : ℕ → ℕ) (len : ℕ)
    (hd : ∀ j < len, digit j < radix j) :
    selectorKeyRank radix digit len < selectorKeySpace radix len := by
  induction len with
  | zero => simp [selectorKeyRank, selectorKeySpace]
  | succ j ih =>
    have hj := ih (fun i hi => hd i (by omega))
    have hdj := hd j (by omega)
    rw [selectorKeyRank, selectorKeySpace]
    exact (Nat.add_lt_add_left hdj _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)

theorem selectorKeyRank_injective (radix left right : ℕ → ℕ) (len : ℕ)
    (hl : ∀ j < len, left j < radix j) (hr : ∀ j < len, right j < radix j)
    (he : selectorKeyRank radix left len = selectorKeyRank radix right len) :
    ∀ j < len, left j = right j := by
  induction len with
  | zero => simp
  | succ k ih =>
    have hk : 0 < radix k := (Nat.zero_le _).trans_lt (hl k (by omega))
    have hp := congrArg (fun x => x / radix k) he
    have hd := congrArg (fun x => x % radix k) he
    simp only [selectorKeyRank] at hp hd
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (hl k (by omega)),
      Nat.add_comm (selectorKeyRank radix right k * radix k),
      Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (hr k (by omega))] at hp
    simp only [zero_add] at hp
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hl k (by omega)),
      Nat.add_comm (selectorKeyRank radix right k * radix k),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr k (by omega))] at hd
    intro j hj
    by_cases heq : j = k
    · simpa [heq] using hd
    · exact ih (fun i hi => hl i (by omega)) (fun i hi => hr i (by omega)) hp j (by omega)

theorem selectorKeyRank_congr (radix left right : ℕ → ℕ) (len : ℕ)
    (h : ∀ i < len, left i = right i) :
    selectorKeyRank radix left len = selectorKeyRank radix right len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [selectorKeyRank, selectorKeyRank, h k (by omega), ih (fun t ht => h t (by omega))]

/-- Read radices and bounded fields in order and return their dense key. -/
def selectorKeyRankBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 0) (.set 3 (v 3 *' M (v 1 +' v 4) +' M (v 2 +' v 4))) ;;
  .set 0 (v 3)

theorem selectorKeyRank_meets {lim : Limits} {P : Program}
    {d entry len radices digits : ℕ} {μ : ℕ → ℤ} {radix digit : ℕ → ℕ}
    (hentry : P[entry]? = some selectorKeyRankBody)
    (hradix : ∀ i < len, μ (radices+i) = (radix i : ℤ))
    (hdigit : ∀ i < len, μ (digits+i) = (digit i : ℤ))
    (hbounded : ∀ i < len, digit i < radix i)
    (hcap : ∀ i ≤ len, (selectorKeySpace radix i : ℤ) ≤ lim.word)
    (hrword : ∀ i < len, (radix i : ℤ) ≤ lim.word)
    (hrs : radices+len ≤ lim.space) (hds : digits+len ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [len,radices,digits] μ (40*len+20) fun ret mem =>
      ret = (selectorKeyRank radix digit len : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorKeyRankBody
  have h0 := hcap 0 (Nat.zero_le _)
  change (1 : ℤ) ≤ lim.word at h0
  light_set (0 : ℤ)
  refine Ends.next (40*len+10) (Ends.for
    (fun j σ => σ = ⟨frame [len,radices,digits,selectorKeyRank radix digit j,j],μ⟩)
    len 25 ?_ ?_ ?_ ?_ (by omega) (by light_time)) (by light_time)
  · rw [update_frame_setLocal]
    rfl
  · rintro j _ hj _ rfl
    have hr := hradix j hj
    have hz := hdigit j hj
    have hrb := hrword j hj
    have hzb : (digit j : ℤ) ≤ lim.word := by
      exact (show (digit j : ℤ) ≤ radix j by exact_mod_cast (hbounded j hj).le).trans hrb
    have hbound := hcap (j+1) (by omega)
    have hfull := selectorKeyRank_lt radix digit (j+1) (fun i hi => hbounded i (by omega))
    have hh : ((selectorKeyRank radix digit j * radix j + digit j : ℕ) : ℤ) ≤ lim.word := by
      exact (show (selectorKeyRank radix digit (j+1) : ℤ) ≤ selectorKeySpace radix (j+1)
        by exact_mod_cast hfull.le).trans hbound
    have hmul : (selectorKeyRank radix digit j : ℤ)*radix j ≤ lim.word := by
      push_cast at hh
      omega
    refine Ends.setTo (selectorKeyRank radix digit (j+1) : ℤ) ⟨by simp, ?_⟩
      (by light_side [hr,hz,selectorKeyRank]) (by light_time)
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro _ _ rfl
    exact Ends.setTo (selectorKeyRank radix digit len : ℤ) ⟨rfl,rfl⟩ (by light_side) (by light_time)
  · rintro j _ _ _ rfl
    light_side

/-- Produce one dense key per request from a contiguous table of fields. -/
def selectorKeyTableBody (pRank : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pRank [v 1,v 3,v 2 +' v 5 *' v 1] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)

theorem selectorKeyTable_meets {lim : Limits} {P : Program}
    {d entry pRank n fields rows radices dst : ℕ} {μ : ℕ → ℤ}
    {radix : ℕ → ℕ} {digit : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (selectorKeyTableBody pRank))
    (hrank : P[pRank]? = some selectorKeyRankBody)
    (hradix : ∀ k < fields, μ (radices+k) = (radix k : ℤ))
    (hdigit : ∀ j < n, ∀ k < fields, μ (rows+(j*fields+k)) = (digit j k : ℤ))
    (hbounded : ∀ j < n, ∀ k < fields, digit j k < radix k)
    (hcap : ∀ k ≤ fields, (selectorKeySpace radix k : ℤ) ≤ lim.word)
    (hrword : ∀ k < fields, (radix k : ℤ) ≤ lim.word)
    (hrs : radices+fields ≤ lim.space) (hrows : rows+n*fields ≤ lim.space)
    (hdst : dst+n ≤ lim.space) (hdr : Apart dst n radices fields)
    (hdt : Apart dst n rows (n*fields)) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [n,fields,rows,radices,dst] μ (n*(40*fields+80)+20) fun _ mem =>
      (∀ j < n, mem (dst+j) = (selectorKeyRank radix (digit j) fields : ℤ)) ∧
      SameOutside μ mem dst n := by
  apply Meets.of_body hentry
  unfold selectorKeyTableBody
  let f := fun j => (selectorKeyRank radix (digit j) fields : ℤ)
  refine Ends.next (n*(40*fields+80)+10)
    (Ends.forScratch [6] (fun j mem => mem = wrote μ dst f j) n (40*fields+60)
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hmul : (j+1)*fields ≤ n*fields := Nat.mul_le_mul_right fields (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hrr : ∀ k < fields, wrote μ dst f j (radices+k) = (radix k : ℤ) :=
      fun k hk => (wrote_rest (by unfold Apart at hdr; omega)).trans (hradix k hk)
    have hdd : ∀ k < fields, wrote μ dst f j (rows+j*fields+k) = (digit j k : ℤ) := by
      intro k hk
      rw [wrote_rest (by unfold Apart at hdt; omega), Nat.add_assoc]
      exact hdigit j hj k hk
    refine Ends.callToThen (selectorKeyRank_meets hrank hrr hdd (hbounded j hj) hcap hrword
      hrs (by omega) hw) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨rfl,rfl⟩
      refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f]) (by light_time)
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
    · light_side
    · light_time
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := n) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left n (show 1+(40*fields+60)+7 ≤ 40*fields+80 by omega)
    omega
  · light_time

/-- Build dense keys and stably group the request IDs in one procedure. -/
def selectorGroupRequestsBody (pKeys pBuckets : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pBuckets [v 0,v 5,v 6,v 4,v 7,v 8] 0

theorem selectorGroupRequests_meets {lim : Limits} {P : Program}
    {d entry pKeys pRank pBuckets pSort n fields rows radices key src dst cnt protect : ℕ}
    {μ : ℕ → ℤ} {radix : ℕ → ℕ} {digit : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (selectorGroupRequestsBody pKeys pBuckets))
    (hkeyCode : P[pKeys]? = some (selectorKeyTableBody pRank))
    (hrank : P[pRank]? = some selectorKeyRankBody)
    (hbucketCode : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hsort : P[pSort]? = some countSortBody)
    (hradix : ∀ i < fields, μ (radices+i) = (radix i : ℤ))
    (hdigit : ∀ j < n, ∀ i < fields, μ (rows+(j*fields+i)) = (digit j i : ℤ))
    (hbounded : ∀ j < n, ∀ i < fields, digit j i < radix i)
    (hcap : ∀ i ≤ fields, (selectorKeySpace radix i : ℤ) ≤ lim.word)
    (hrword : ∀ i < fields, (radix i : ℤ) ≤ lim.word)
    (hrs : radices+fields ≤ lim.space) (hrows : rows+n*fields ≤ lim.space)
    (hkey : key+n ≤ lim.space) (hkr : Apart key n radices fields)
    (hkt : Apart key n rows (n*fields))
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hcnt : cnt+(selectorKeySpace radix fields+1) ≤ lim.space)
    (hsd : Apart src n dst n) (hsk : Apart src n key n)
    (hsc : Apart src n cnt (selectorKeySpace radix fields+1))
    (hdk : Apart dst n key n) (hdc : Apart dst n cnt (selectorKeySpace radix fields+1))
    (hkc : Apart key n cnt (selectorKeySpace radix fields+1))
    (hps : protect ≤ src) (hpd : protect ≤ dst) (hpc : protect ≤ cnt) (hpk : protect ≤ key)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth) :
    let buckets := selectorKeySpace radix fields
    let keyOf := fun i => selectorKeyRank radix (digit i) fields
    Meets lim P entry d [n,fields,rows,radices,key,src,dst,buckets,cnt] μ
      (n*(40*fields+93)+countSortTime n buckets+100) fun _ mem =>
      (∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ) ∧ mem (key+i) = (keyOf i : ℤ)) ∧
      (∀ t ≤ buckets, mem (cnt+t) = (cntLt keyOf t n : ℤ)) ∧
      (∀ i < n, ∀ j < n, keyOf i = keyOf j ↔ ∀ k < fields, digit i k = digit j k) ∧
      Kept μ mem protect := by
  dsimp only
  apply Meets.of_body hentry
  unfold selectorGroupRequestsBody
  refine Ends.callToThen (selectorKeyTable_meets hkeyCode hrank hradix hdigit hbounded
    hcap hrword hrs hrows hkey hkr hkt hw hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hkeys,hframe⟩
    refine Ends.callTo (selectorRequestBuckets_meets hbucketCode hsort hkeys
      (fun i hi => selectorKeyRank_lt radix (digit i) fields (hbounded i hi))
      hsrc hdst hkey hcnt hsd hsk hsc hdk hdc hkc hps hpd hpc hw hone hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hs,hstarts,hkeys',hk⟩
      refine ⟨fun i hi => ⟨hs i hi,(hkeys' i hi).trans (hkeys i hi)⟩,
        hstarts, ?_, fun i hi => (hk i hi).trans (hframe i (Or.inl (by omega)))⟩
      intro i hi j hj
      exact ⟨selectorKeyRank_injective radix (digit i) (digit j) fields
        (hbounded i hi) (hbounded j hj), selectorKeyRank_congr radix (digit i) (digit j) fields⟩
    · light_side
    · have ht : n*(40*fields+93) = n*(40*fields+80)+13*n := by ring
      rw [ht]
      light_time
  · light_side
  · have ht : n*(40*fields+93) = n*(40*fields+80)+13*n := by ring
    rw [ht]
    light_time

/-- Call the tile driver on each nonempty bucket. Each call receives the
index of the bucket, the first request-ID address, and its length. -/
def selectorVisitBucketsBody (pTile : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0) (
    .ite (M (v 1 +' v 4) <' M (v 1 +' v 4 +' k 1))
      (.call pTile [v 3,v 4,v 2 +' M (v 1 +' v 4),
        M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4)] 5)
      .skip ;;
    .set 4 (v 4 +' k 1))

def selectorVisitBucketsTime (buckets : ℕ) (start work : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range buckets, ((if start i < start (i+1) then work i else 0) + 80)) + 10

theorem selectorVisitBuckets_meets {lim : Limits} {P : Program}
    {d entry pTile buckets ptr ids ctx requests : ℕ} {μ : ℕ → ℤ}
    (start work : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitBucketsBody pTile))
    (hinit : inv 0 μ)
    (hstart : ∀ j ≤ buckets, ∀ mem, inv j mem → ∀ i ≤ buckets, mem (ptr+i) = (start i : ℤ))
    (hmono : Monotone start) (hrequests : start buckets ≤ requests)
    (hptr : ptr+buckets+1 ≤ lim.space) (hids : ids+requests ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hempty : ∀ i < buckets, ∀ mem, inv i mem → start i = start (i+1) → inv (i+1) mem)
    (htile : ∀ i < buckets, ∀ mem, inv i mem → start i < start (i+1) →
      Meets lim P pTile (d+1) [ctx,i,((ids+start i : ℕ) : ℤ),((start (i+1)-start i : ℕ) : ℤ)]
        mem (work i) fun _ mem' => inv (i+1) mem') :
    Meets lim P entry d [buckets,ptr,ids,ctx] μ (selectorVisitBucketsTime buckets start work)
      fun _ mem => inv buckets mem := by
  apply Meets.of_body hentry
  unfold selectorVisitBucketsBody selectorVisitBucketsTime
  have h1 : (1 : ℤ) ≤ lim.word := by omega
  light_set (0 : ℤ)
  refine (Ends.while (fun j σ => ∃ (scratch : ℤ) (mem : ℕ → ℤ),
    σ = ⟨frame [buckets,ptr,ids,ctx,j,scratch],mem⟩ ∧ inv j mem) buckets
    (fun i => (if start i < start (i+1) then work i else 0)+76)
    ?_ ?_ ?_).mono ?_ (fun _ h => h)
  · refine ⟨0,μ,?_,hinit⟩
    congr 1
    exact (frame_append_zeros [buckets,ptr,ids,ctx,0] 1).symm
  · rintro i _ hi ⟨scratch,mem,rfl,hm⟩
    have hp := hstart i hi.le mem hm i hi.le
    have hn := hstart i hi.le mem hm (i+1) (by omega)
    rw [← Nat.add_assoc] at hn
    have hn' : mem (((ptr : ℤ)+i+1).toNat) = (start (i+1) : ℤ) := by
      have hc := Int.toNat_natCast (ptr+i+1)
      push_cast at hc
      rwa [hc]
    have hle : start i ≤ start (i+1) := hmono (by omega)
    have hlast : start (i+1) ≤ requests := (hmono (by omega)).trans hrequests
    refine ⟨by light_side, by simpa using hi, ?_⟩
    refine Ends.iteIffThen (start i < start (i+1)) ?_ ?_ (by light_side [hp,hn,hn']) ?_
    · intro hnonempty
      rw [if_pos hnonempty]
      refine Ends.callToThen (htile i hi mem hm hnonempty) ?_ ?_ hdepth ?_
      · intro ret mem' hm'
        exact Ends.setTo ((i+1 : ℕ) : ℤ) ⟨ret,mem',by simp [setLocal],hm'⟩
          (by light_side) (by light_time)
      · light_side [hp,hn,hn']
      · light_time
    · intro hnot
      rw [if_neg hnot]
      refine Ends.next 0 (Ends.skip ?_) (by light_time)
      exact Ends.setTo ((i+1 : ℕ) : ℤ)
        ⟨scratch,mem,by simp [setLocal],hempty i hi mem hm (by omega)⟩
        (by light_side) (by light_time)
    · light_time
  · rintro _ ⟨scratch,mem,rfl,hm⟩
    exact ⟨by light_side, by simp, hm⟩
  · simp only [Cond.cost, Expr.cost, Nat.reduceAdd]
    have hs := Finset.sum_le_sum (s := Finset.range buckets) (fun i _ =>
      show 4+((if start i < start (i+1) then work i else 0)+76) ≤
        (if start i < start (i+1) then work i else 0)+80 by omega)
    omega

/-- The stable sort assigns each request to exactly its key's bucket. -/
theorem selectorSortPos_in_bucket_iff (keyOf : ℕ → ℕ) {n i b : ℕ}
    (hi : i < n) :
    (cntLt keyOf b n ≤ sortPos keyOf n i ∧
      sortPos keyOf n i < cntLt keyOf (b+1) n) ↔ keyOf i = b := by
  constructor
  · rintro ⟨hlo,hup⟩
    have hselfLo : cntLt keyOf (keyOf i) n ≤ sortPos keyOf n i := by
      unfold sortPos
      omega
    have hselfUp := sortPos_lt_cntLt_succ (kf := keyOf) hi
    rcases lt_trichotomy (keyOf i) b with h | h | h
    · have := cntLt_mono_left (kf := keyOf) (show keyOf i+1 ≤ b by omega) n
      omega
    · exact h
    · have := cntLt_mono_left (kf := keyOf) (show b+1 ≤ keyOf i by omega) n
      omega
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, sortPos_lt_cntLt_succ (kf := keyOf) hi⟩

/-- Every position in a bucket range contains the ID of a request with that key. -/
theorem selectorBucket_request_at {keyOf : ℕ → ℕ} {mem : ℕ → ℤ} {n dst b pos : ℕ}
    (hsorted : ∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ))
    (hlo : cntLt keyOf b n ≤ pos) (hup : pos < cntLt keyOf (b+1) n) :
    ∃! i, i < n ∧ keyOf i = b ∧ sortPos keyOf n i = pos ∧ mem (dst+pos) = (i : ℤ) := by
  have hp : pos < n := hup.trans_le (cntLt_le (kf := keyOf) (b+1) n)
  obtain ⟨i, hi, hpos⟩ := exists_sortPos_eq keyOf hp
  refine ⟨i, ⟨hi, (selectorSortPos_in_bucket_iff keyOf hi).mp ?_, hpos, ?_⟩, ?_⟩
  · rw [hpos]
    exact ⟨hlo,hup⟩
  · simpa only [hpos] using hsorted i hi
  · rintro j ⟨hj, _, hpj, _⟩
    exact eq_of_sortPos_eq (kf := keyOf) hj hi (hpj.trans hpos.symm)

theorem selectorBucket_lengths (keyOf : ℕ → ℕ) (n buckets : ℕ) :
    (∑ i ∈ Finset.range buckets, (cntLt keyOf (i+1) n - cntLt keyOf i n)) =
      cntLt keyOf buckets n := by
  induction buckets with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    exact Nat.add_sub_of_le (cntLt_mono_left (kf := keyOf) (by omega) n)

theorem selectorVisitSortedBuckets_meets {lim : Limits} {P : Program}
    {d entry pTile buckets ptr ids ctx n : ℕ} {μ : ℕ → ℤ}
    (keyOf work : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitBucketsBody pTile))
    (hinit : inv 0 μ)
    (hkeys : ∀ i < n, keyOf i < buckets)
    (hstart : ∀ j ≤ buckets, ∀ mem, inv j mem →
      ∀ i ≤ buckets, mem (ptr+i) = (cntLt keyOf i n : ℤ))
    (hsorted : ∀ j ≤ buckets, ∀ mem, inv j mem →
      ∀ i < n, mem (ids+sortPos keyOf n i) = (i : ℤ))
    (hptr : ptr+buckets+1 ≤ lim.space) (hids : ids+n ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hempty : ∀ i < buckets, ∀ mem, inv i mem → cntEq keyOf i n = 0 → inv (i+1) mem)
    (htile : ∀ i < buckets, ∀ mem, inv i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+1)
        [ctx,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) fun _ mem' => inv (i+1) mem') :
    Meets lim P entry d [buckets,ptr,ids,ctx] μ
      (selectorVisitBucketsTime buckets (fun i => cntLt keyOf i n) work)
      fun _ mem => inv buckets mem := by
  apply selectorVisitBuckets_meets (fun i => cntLt keyOf i n) work inv
    hentry hinit hstart (fun _ _ h => cntLt_mono_left (kf := keyOf) h n)
    (cntLt_of_forall_lt (kf := keyOf) hkeys).le hptr hids hw hdepth
  · intro i hi mem hm he
    rw [cntLt_succ_left] at he
    exact hempty i hi mem hm (by omega)
  · intro i hi mem hm hn
    change cntLt keyOf i n < cntLt keyOf (i+1) n at hn
    rw [cntLt_succ_left] at hn ⊢
    simp only [Nat.add_sub_cancel_left]
    refine htile i hi mem hm (by omega) fun j hj => ?_
    apply selectorBucket_request_at (hsorted i hi.le mem hm)
    · omega
    · rw [cntLt_succ_left]
      omega

/-- Charge startup only to occupied buckets and linear work to each request once. -/
theorem selectorVisitSortedBucketsTime_le (keyOf work startup : ℕ → ℕ)
    {n buckets : ℕ} (perRequest : ℕ)
    (hkeys : ∀ i < n, keyOf i < buckets)
    (hwork : ∀ i < buckets, 0 < cntEq keyOf i n →
      work i ≤ startup i + perRequest * cntEq keyOf i n) :
    selectorVisitBucketsTime buckets (fun i => cntLt keyOf i n) work ≤
      (∑ i ∈ Finset.range buckets, if 0 < cntEq keyOf i n then startup i else 0)
        + perRequest * n + 80 * buckets + 10 := by
  have hcount : (∑ i ∈ Finset.range buckets, cntEq keyOf i n) = n := by
    simpa only [cntLt_succ_left, Nat.add_sub_cancel_left,
      cntLt_of_forall_lt (kf := keyOf) hkeys] using selectorBucket_lengths keyOf n buckets
  have hsum := Finset.sum_le_sum (s := Finset.range buckets) (f := fun i =>
      (if cntLt keyOf i n < cntLt keyOf (i+1) n then work i else 0) + 80)
    (g := fun i => (if 0 < cntEq keyOf i n then startup i else 0) +
      perRequest * cntEq keyOf i n + 80) (by
      intro i hi
      simp only [cntLt_succ_left, Nat.lt_add_right_iff_pos]
      by_cases h : 0 < cntEq keyOf i n
      · simpa [h] using hwork i (Finset.mem_range.mp hi) h
      · simp [h])
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount] at hsum
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  unfold selectorVisitBucketsTime
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.add_le_add_right (by simpa [Nat.mul_comm buckets 80] using hsum) 10

/-- Sort a populated key table, then dispatch its occupied buckets. -/
def selectorSortAndVisitBody (pBuckets pVisit : ℕ) : Stmt :=
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pVisit [v 4,v 5,v 2,v 6] 0

theorem selectorSortAndVisit_meets {lim : Limits} {P : Program}
    {d entry pBuckets pVisit n src dst key buckets cnt ctx protect T : ℕ}
    {μ : ℕ → ℤ} {keyOf : ℕ → ℕ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hsort : Meets lim P pBuckets (d+1) [n,src,dst,key,buckets,cnt] μ
      (13*n+countSortTime n buckets+35) fun _ mem =>
      (∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ)) ∧
      (∀ t ≤ buckets, mem (cnt+t) = (cntLt keyOf t n : ℤ)) ∧
      (∀ i < n, mem (key+i) = μ (key+i)) ∧ Kept μ mem protect)
    (hvisit : ∀ mem,
      (∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ)) →
      (∀ t ≤ buckets, mem (cnt+t) = (cntLt keyOf t n : ℤ)) →
      (∀ i < n, mem (key+i) = μ (key+i)) → Kept μ mem protect →
      Meets lim P pVisit (d+1) [buckets,cnt,dst,ctx] mem T Q)
    (_hw : (lim.space : ℤ) ≤ lim.word)
    (_hn : n ≤ lim.space) (_hsrc : src ≤ lim.space) (_hdst : dst ≤ lim.space)
    (_hkey : key ≤ lim.space) (_hb : buckets ≤ lim.space)
    (_hcnt : cnt ≤ lim.space) (_hctx : ctx ≤ lim.space) (hdepth : d < lim.depth) :
    Meets lim P entry d [n,src,dst,key,buckets,cnt,ctx] μ
      (13*n+countSortTime n buckets+T+60) Q := by
  apply Meets.of_body hentry
  unfold selectorSortAndVisitBody
  refine Ends.callToThen hsort ?_ ?_ hdepth ?_
  · rintro _ mem ⟨hids,hstarts,hkeys,hkeep⟩
    refine Ends.callTo (hvisit mem hids hstarts hkeys hkeep) ?_ ?_ hdepth ?_
    · intro ret mem' h
      exact h
    · light_side
    · light_time
  · light_side
  · light_time

/-- Pack two selector fields directly from their separate RAM columns. -/
def selectorPairKeysBody : Stmt :=
  .for 5 (v 0) (
    .store (v 4 +' v 5) (M (v 1 +' v 5) *' v 3 +' M (v 2 +' v 5))) ;;
  .set 0 (k 0)

theorem selectorPairKeys_meets {lim : Limits} {P : Program}
    {d entry n left right radix dst : ℕ} {μ : ℕ → ℤ} {a b : ℕ → ℕ}
    (hentry : P[entry]? = some selectorPairKeysBody)
    (ha : ∀ j < n, μ (left+j) = (a j : ℤ))
    (hb : ∀ j < n, μ (right+j) = (b j : ℤ))
    (hcap : ∀ j < n, (a j * radix + b j : ℕ) ≤ lim.word)
    (haWord : ∀ j < n, (a j : ℤ) ≤ lim.word) (h_radix : (radix : ℤ) ≤ lim.word)
    (hl : left+n ≤ lim.space) (hr : right+n ≤ lim.space)
    (hdst : dst+n ≤ lim.space) (hdl : Apart dst n left n)
    (hdr : Apart dst n right n) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [n,left,right,radix,dst] μ (30*n+20) fun _ mem =>
      (∀ j < n, mem (dst+j) = ((a j * radix + b j : ℕ) : ℤ)) ∧
      SameOutside μ mem dst n := by
  apply Meets.of_body hentry
  unfold selectorPairKeysBody
  let f := fun j => ((a j * radix + b j : ℕ) : ℤ)
  refine Ends.next (30*n+10)
    (Ends.forScratch [] (fun j mem => mem = wrote μ dst f j) n 20
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hleft : wrote μ dst f j (left+j) = (a j : ℤ) :=
      (wrote_rest (by unfold Apart at hdl; omega)).trans (ha j hj)
    have hright : wrote μ dst f j (right+j) = (b j : ℤ) :=
      (wrote_rest (by unfold Apart at hdr; omega)).trans (hb j hj)
    have hc : (a j : ℤ) * radix + b j ≤ lim.word := by exact_mod_cast hcap j hj
    have haBound := haWord j hj
    have hmul : 0 ≤ (a j : ℤ) * radix := mul_nonneg (by positivity) (by positivity)
    have hleft' : wrote μ dst (fun i => (a i : ℤ) * radix + b i) j (left+j) = (a j : ℤ) := by
      simpa [f] using hleft
    have hright' : wrote μ dst (fun i => (a i : ℤ) * radix + b i) j (right+j) = (b j : ℤ) := by
      simpa [f] using hright
    refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hleft,hright,hleft',hright']) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := n) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

theorem selectorPairKey_lt {a b leftCount rightCount : ℕ}
    (ha : a < leftCount) (hb : b < rightCount) :
    a * rightCount + b < leftCount * rightCount := by
  calc
    a * rightCount + b < a * rightCount + rightCount := Nat.add_lt_add_left hb _
    _ = (a+1) * rightCount := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ leftCount * rightCount := Nat.mul_le_mul_right _ ha

theorem selectorPairKey_eq_iff {a b a' b' radix : ℕ}
    (hb : b < radix) (hb' : b' < radix) :
    a * radix + b = a' * radix + b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have hm := congrArg (fun x => x % radix) h
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at hm
    subst b'
    have hp : 0 < radix := Nat.zero_lt_of_lt hb
    exact ⟨(Nat.mul_le_mul_right_iff hp).mp (Nat.add_right_cancel h).le
      |>.antisymm ((Nat.mul_le_mul_right_iff hp).mp (Nat.add_right_cancel h).ge), rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Two requests are in the same sorted range exactly when both fields agree. -/
theorem selectorPair_sortPos_in_bucket_iff (left right : ℕ → ℕ) {n i j radix : ℕ}
    (hi : i < n) (hri : right i < radix) (hrj : right j < radix) :
    let key := fun k => left k * radix + right k
    (cntLt key (key j) n ≤ sortPos key n i ∧
      sortPos key n i < cntLt key (key j+1) n) ↔
      left i = left j ∧ right i = right j := by
  dsimp only
  exact (selectorSortPos_in_bucket_iff _ hi).trans (selectorPairKey_eq_iff hri hrj)

def selectorPairSortAndVisitBody (pKeys pDispatch : ℕ) : Stmt :=
  .call pKeys [v 0,v 7,v 8,v 9,v 3] 10 ;;
  .call pDispatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

theorem selectorPairSortAndVisit_meets {lim : Limits} {P : Program}
    {d entry pKeys pDispatch n src dst key buckets cnt ctx left right radix T : ℕ}
    {μ : ℕ → ℤ} {a b : ℕ → ℕ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (selectorPairSortAndVisitBody pKeys pDispatch))
    (hkeys : Meets lim P pKeys (d+1) [n,left,right,radix,key] μ (30*n+20) fun _ mem =>
      (∀ j < n, mem (key+j) = ((a j * radix + b j : ℕ) : ℤ)) ∧
      SameOutside μ mem key n)
    (hdispatch : ∀ mem,
      (∀ j < n, mem (key+j) = ((a j * radix + b j : ℕ) : ℤ)) →
      SameOutside μ mem key n →
      Meets lim P pDispatch (d+1) [n,src,dst,key,buckets,cnt,ctx] mem T Q)
    (_hw : (lim.space : ℤ) ≤ lim.word)
    (_hn : n ≤ lim.space) (_hsrc : src ≤ lim.space) (_hdst : dst ≤ lim.space)
    (_hkey : key ≤ lim.space) (_hb : buckets ≤ lim.space)
    (_hcnt : cnt ≤ lim.space) (_hctx : ctx ≤ lim.space)
    (_hl : left ≤ lim.space) (_hr : right ≤ lim.space)
    (_hradix : (radix : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [n,src,dst,key,buckets,cnt,ctx,left,right,radix] μ
      (30*n+T+60) Q := by
  apply Meets.of_body hentry
  unfold selectorPairSortAndVisitBody
  refine Ends.callToThen hkeys ?_ ?_ hdepth ?_
  · rintro _ mem ⟨hpacked,hframe⟩
    refine Ends.callTo (hdispatch mem hpacked hframe) ?_ ?_ hdepth ?_
    · intro ret mem' h
      exact h
    · light_side
    · light_time
  · light_side
  · light_time

/-- Gather one occupied tile's source addresses in stable request order. -/
def selectorGatherTileReadsBody : Stmt :=
  .for 5 (v 0) (
    .store (v 3 +' v 5) (v 4 +' M (v 2 +' M (v 1 +' v 5)))) ;;
  .set 0 (k 0)

theorem selectorGatherTileReads_meets {lim : Limits} {P : Program}
    {d entry count total ids offsets dst tile len : ℕ}
    {μ : ℕ → ℤ} {request offset : ℕ → ℕ}
    (hentry : P[entry]? = some selectorGatherTileReadsBody)
    (hids : ∀ i < count, μ (ids+i) = (request i : ℤ))
    (hrid : ∀ i < count, request i < total)
    (hoff : ∀ i < total, μ (offsets+i) = (offset i : ℤ))
    (hread : ∀ i < count, offset (request i) < len)
    (hi : ids+count ≤ lim.space) (ho : offsets+total ≤ lim.space)
    (hd : dst+count ≤ lim.space) (ht : tile+len ≤ lim.space)
    (hdi : Apart dst count ids count) (hdo : Apart dst count offsets total)
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,ids,offsets,dst,tile] μ (30*count+20) fun _ mem =>
      (∀ i < count, mem (dst+i) = ((tile+offset (request i) : ℕ) : ℤ)) ∧
      SameOutside μ mem dst count := by
  apply Meets.of_body hentry
  unfold selectorGatherTileReadsBody
  let f := fun i => ((tile+offset (request i) : ℕ) : ℤ)
  refine Ends.next (30*count+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ dst f i) count 20
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hj hm
    subst mem
    have hr := hrid i hj
    have hsz := hread i hj
    have hrow : wrote μ dst f i (ids+i) = (request i : ℤ) :=
      (wrote_rest (by unfold Apart at hdi; omega)).trans (hids i hj)
    have hcol : wrote μ dst f i (offsets+request i) = (offset (request i) : ℤ) :=
      (wrote_rest (by unfold Apart at hdo; omega)).trans (hoff _ hr)
    have hrow' : wrote μ dst (fun j => (tile : ℤ)+offset (request j)) i (ids+i) =
        (request i : ℤ) := by simpa [f] using hrow
    have hcol' : wrote μ dst (fun j => (tile : ℤ)+offset (request j)) i (offsets+request i) =
        (offset (request i) : ℤ) := by simpa [f] using hcol
    refine Ends.storeTo (dst+i) (f i) ?_ (by light_side [f,hrow,hcol,hrow',hcol']) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Materialize a padded operand from a table of source addresses plus one.
Zero in the address table means the corresponding operand word is zero. -/
def selectorPackTileOperandBody : Stmt :=
  .for 3 (v 0) (
    .set 4 (M (v 1 +' v 3)) ;;
    .ite (k 0 <' v 4)
      (.store (v 2 +' v 3) (M (v 4 -' k 1)))
      (.store (v 2 +' v 3) (k 0))) ;;
  .set 0 (k 0)

theorem selectorPackTileOperand_meets {lim : Limits} {P : Program}
    {d entry count table dst : ℕ} {μ : ℕ → ℤ} (source : ℕ → ℕ)
    (hentry : P[entry]? = some selectorPackTileOperandBody)
    (hmap : ∀ j < count, μ (table+j) = (source j : ℤ))
    (hsource : ∀ j < count, source j ≤ lim.space)
    (hvalue : ∀ j < count, 0 < source j → |μ (source j-1)| ≤ lim.word)
    (ht : table+count ≤ lim.space) (hd : dst+count ≤ lim.space)
    (hdt : Apart dst count table count)
    (hdisjoint : ∀ j < count, 0 < source j →
      source j-1 < dst ∨ dst+count ≤ source j-1)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    let packed := fun j => if source j = 0 then 0 else μ (source j-1)
    Meets lim P entry d [count,table,dst] μ (45*count+20) fun _ mem =>
      (∀ j < count, mem (dst+j) = packed j) ∧ SameOutside μ mem dst count := by
  dsimp only
  apply Meets.of_body hentry
  unfold selectorPackTileOperandBody
  let f := fun j => if source j = 0 then 0 else μ (source j-1)
  refine Ends.next (45*count+10)
    (Ends.forScratch [4] (fun j mem => mem = wrote μ dst f j) count 35
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hr : wrote μ dst f j (table+j) = (source j : ℤ) :=
      (wrote_rest (by unfold Apart at hdt; omega)).trans (hmap j hj)
    have hbound := hsource j hj
    light_set (source j : ℤ) using hr
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hp
      have hpN : 0 < source j := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hp
      have hv := hvalue j hj hpN
      have ha : source j-1 < lim.space := by omega
      have hread : wrote μ dst f j (source j-1) = μ (source j-1) :=
        wrote_rest (by
          have hh := hdisjoint j hj hpN
          omega)
      have hcast : ((source j : ℤ)-1).toNat = source j-1 := by omega
      refine Ends.storeTo (dst+j) (f j) ?_ ?_ (by light_time)
      · exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
      · light_side [f, hpN.ne', hcast, hread]
    · intro hz
      have hzN : ¬ 0 < source j := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hz
      have hz' : source j = 0 := by omega
      refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hz']) (by light_time)
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Convert the aligned row and column fields into source addresses.
Either field being zero marks a padded operand entry. Positive fields
encode the row start and column offset, respectively, plus one. -/
def selectorTileOperandMapBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 1 +' v 4)) ;;
    .set 6 (M (v 2 +' v 4)) ;;
    .ite (v 5 =' k 0) (.store (v 3 +' v 4) (k 0))
      (.ite (v 6 =' k 0) (.store (v 3 +' v 4) (k 0))
        (.store (v 3 +' v 4) (v 5 +' (v 6 -' k 1))))) ;;
  .set 0 (k 0)

theorem selectorTileOperandMap_meets {lim : Limits} {P : Program}
    {d entry count row col dst : ℕ} {μ : ℕ → ℤ} (rowTag colTag : ℕ → ℕ)
    (hentry : P[entry]? = some selectorTileOperandMapBody)
    (hrow : ∀ j < count, μ (row+j) = (rowTag j : ℤ))
    (hcol : ∀ j < count, μ (col+j) = (colTag j : ℤ))
    (hcap : ∀ j < count, rowTag j+colTag j ≤ lim.space)
    (hr : row+count ≤ lim.space) (hc : col+count ≤ lim.space) (hd : dst+count ≤ lim.space)
    (hdr : Apart dst count row count) (hdc : Apart dst count col count)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    let address := fun j => if rowTag j = 0 ∨ colTag j = 0 then 0 else rowTag j+colTag j-1
    Meets lim P entry d [count,row,col,dst] μ (65*count+20) fun _ mem =>
      (∀ j < count, mem (dst+j) = (address j : ℤ)) ∧ SameOutside μ mem dst count := by
  dsimp only
  apply Meets.of_body hentry
  unfold selectorTileOperandMapBody
  let f := fun j => ((if rowTag j = 0 ∨ colTag j = 0 then 0 else rowTag j+colTag j-1 : ℕ) : ℤ)
  refine Ends.next (65*count+10)
    (Ends.forScratch [5,6] (fun j mem => mem = wrote μ dst f j) count 55
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hR : wrote μ dst f j (row+j) = (rowTag j : ℤ) :=
      (wrote_rest (by unfold Apart at hdr; omega)).trans (hrow j hj)
    have hC : wrote μ dst f j (col+j) = (colTag j : ℤ) :=
      (wrote_rest (by unfold Apart at hdc; omega)).trans (hcol j hj)
    have hBound := hcap j hj
    light_set (rowTag j : ℤ) using hR
    light_set (colTag j : ℤ) using hC
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hp
      have hz : rowTag j = 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,eq_comm] using hp
      refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hz]) (by light_time)
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
    · intro hp
      have hn : rowTag j ≠ 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,eq_comm] using hp
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hp'
        have hz : colTag j = 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,eq_comm] using hp'
        refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hz]) (by light_time)
        exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
      · intro hp'
        have hn' : colTag j ≠ 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,eq_comm] using hp'
        have hcast : ((rowTag j+colTag j-1 : ℕ) : ℤ) = rowTag j+colTag j-1 := by omega
        refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hn,hn',hcast]) (by light_time)
        exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Build the indexed source map and then gather the padded tile operand. -/
def selectorMaterializeTileOperandBody (pMap pPack : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3] 5 ;;
  .call pPack [v 0,v 3,v 4] 0

theorem selectorMaterializeTileOperand_meets {lim : Limits} {P : Program}
    {d entry pMap pPack count row col table dst : ℕ} {μ : ℕ → ℤ}
    (rowTag colTag : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (hrow : ∀ j < count, μ (row+j) = (rowTag j : ℤ))
    (hcol : ∀ j < count, μ (col+j) = (colTag j : ℤ))
    (hcap : ∀ j < count, rowTag j+colTag j ≤ lim.space)
    (hr : row+count ≤ lim.space) (hc : col+count ≤ lim.space)
    (ht : table+count ≤ lim.space) (hd : dst+count ≤ lim.space)
    (htr : Apart table count row count) (htc : Apart table count col count)
    (hdt : Apart dst count table count)
    (hvalue : ∀ j < count, 0 < rowTag j → 0 < colTag j →
      |μ (rowTag j+colTag j-2)| ≤ lim.word)
    (hsrcTable : ∀ j < count, 0 < rowTag j → 0 < colTag j →
      rowTag j+colTag j-2 < table ∨ table+count ≤ rowTag j+colTag j-2)
    (hsrcDst : ∀ j < count, 0 < rowTag j → 0 < colTag j →
      rowTag j+colTag j-2 < dst ∨ dst+count ≤ rowTag j+colTag j-2)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [count,row,col,table,dst] μ (110*count+70) fun _ mem =>
      (∀ j < count, mem (dst+j) =
        if rowTag j = 0 ∨ colTag j = 0 then 0 else μ (rowTag j+colTag j-2)) ∧
      (∀ x, (x < table ∨ table+count ≤ x) → (x < dst ∨ dst+count ≤ x) → mem x = μ x) := by
  apply Meets.of_body hentry
  unfold selectorMaterializeTileOperandBody
  let addr := fun j => if rowTag j = 0 ∨ colTag j = 0 then 0 else rowTag j+colTag j-1
  have hbound j (hj : j < count) : addr j ≤ lim.space := by
    have hh := hcap j hj
    unfold addr
    split <;> omega
  have hpos j (hj : 0 < addr j) : 0 < rowTag j ∧ 0 < colTag j ∧
      addr j-1 = rowTag j+colTag j-2 := by
    unfold addr at *
    by_cases hz : rowTag j = 0 ∨ colTag j = 0 <;> simp [hz] at hj ⊢ <;> omega
  refine Ends.callToThen (selectorTileOperandMap_meets rowTag colTag hmap hrow hcol hcap
    hr hc ht htr htc hw hone) ?_ ?_ hdepth ?_
  · rintro _ mem ⟨hmapOut,hkeep⟩
    have hsrc j (hj : j < count) (hp : 0 < addr j) : mem (addr j-1) = μ (addr j-1) := by
      obtain ⟨hl,hh,he⟩ := hpos j hp
      exact hkeep _ (by rw [he]; exact hsrcTable j hj hl hh)
    refine Ends.callTo (selectorPackTileOperand_meets addr hpack hmapOut hbound
      (fun j hj hp => by
        obtain ⟨hl,hh,he⟩ := hpos j hp
        rw [hsrc j hj hp,he]
        exact hvalue j hj hl hh)
      ht hd hdt (fun j hj hp => by
        obtain ⟨hl,hh,he⟩ := hpos j hp
        rw [he]
        exact hsrcDst j hj hl hh) hw hone) ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hvalues,hkeep'⟩
      refine ⟨?_, fun x ht' hd' => (hkeep' x hd').trans (hkeep x ht')⟩
      intro j hj
      by_cases hz : rowTag j = 0 ∨ colTag j = 0
      · simpa [addr,hz] using hvalues j hj
      · have hp : 0 < addr j := by
          unfold addr
          rw [if_neg hz]
          omega
        obtain ⟨_,_,he⟩ := hpos j hp
        have hv := hvalues j hj
        dsimp only at hv
        rw [if_neg hp.ne', hsrc j hj hp, he] at hv
        simpa only [if_neg hz] using hv
    · light_side
    · light_time
  · light_side
  · light_time

/-- Expand one compact row tag against the compact column-tag array. -/
def selectorExpandTileTagRowBody : Stmt :=
  pass 4 (v 0) (v 1) (v 3) ;;
  pass 4 (v 0) (v 2) (M (v 5 +' v 4)) ;;
  .set 0 (k 0)

theorem selectorExpandTileTagRow_meets {lim : Limits} {P : Program}
    {d entry cols rowDst colDst rowTag colSrc : ℕ} {μ : ℕ → ℤ}
    (colTag : ℕ → ℕ)
    (hentry : P[entry]? = some selectorExpandTileTagRowBody)
    (hcol : ∀ j < cols, μ (colSrc+j) = (colTag j : ℤ))
    (hword : ∀ j < cols, (colTag j : ℤ) ≤ lim.word)
    (hrow : (rowTag : ℤ) ≤ lim.word)
    (hr : rowDst+cols ≤ lim.space) (hc : colDst+cols ≤ lim.space) (hs : colSrc+cols ≤ lim.space)
    (hrc : Apart rowDst cols colDst cols)
    (hrs : Apart rowDst cols colSrc cols) (hcs : Apart colDst cols colSrc cols)
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [cols,rowDst,colDst,rowTag,0,colSrc] μ (34*cols+24) fun _ mem =>
      (∀ j < cols, mem (rowDst+j) = (rowTag : ℤ) ∧ mem (colDst+j) = (colTag j : ℤ)) ∧
      (∀ x, (x < rowDst ∨ rowDst+cols ≤ x) → (x < colDst ∨ colDst+cols ≤ x) → mem x = μ x) := by
  apply Meets.of_body hentry
  unfold selectorExpandTileTagRowBody
  let f : ℕ → ℤ := fun _ => rowTag
  let g : ℕ → ℤ := fun j => colTag j
  refine Ends.next (13*cols+6)
    (Ends.pass (c := 4) (x := 0) (y := 1) (n := cols) (dst := rowDst) (e := v 3)
      f ?_ ?_ hw hr rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    light_side [f]
  · refine Ends.next (17*cols+6)
      (Ends.pass (c := 4) (x := 0) (y := 2) (n := cols) (dst := colDst) (e := M (v 5 +' v 4))
        g ?_ ?_ hw hc rfl rfl (hT := by light_time)) (by omega)
    · intro j hj
      have hh : wrote (wrote μ rowDst f cols) colDst g j (colSrc+j) = (colTag j : ℤ) := by
        rw [wrote_rest (by unfold Apart at hcs; omega),
          wrote_rest (by unfold Apart at hrs; omega)]
        exact hcol j hj
      have hb := hword j hj
      light_side [g,hh]
    · refine Ends.setVal 0 ⟨?_,?_⟩ (by light_side) (by light_time)
      · intro j hj
        dsimp only
        have ha : rowDst+j < colDst ∨ colDst+cols ≤ rowDst+j := by
          unfold Apart at hrc
          omega
        exact ⟨(wrote_rest ha).trans (wrote_done hj),wrote_done hj⟩
      · intro x hx hy
        dsimp only
        rw [wrote_rest hy,wrote_rest hx]

/-- Expand both compact axes in row-major order. -/
def selectorExpandTileTagsBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pRow [v 1,v 4 +' v 6 *' v 1,v 5 +' v 6 *' v 1,M (v 2 +' v 6),k 0,v 3] 7) ;;
  .set 0 (k 0)

theorem selectorExpandTileTags_meets {lim : Limits} {P : Program}
    {d entry pRow rows cols rowSrc colSrc rowDst colDst : ℕ} {μ : ℕ → ℤ}
    (rowTag colTag : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorExpandTileTagsBody pRow))
    (hrowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hrow : ∀ i < rows, μ (rowSrc+i) = (rowTag i : ℤ))
    (hcol : ∀ j < cols, μ (colSrc+j) = (colTag j : ℤ))
    (hrword : ∀ i < rows, (rowTag i : ℤ) ≤ lim.word)
    (hcword : ∀ j < cols, (colTag j : ℤ) ≤ lim.word)
    (hrs : rowSrc+rows ≤ lim.space) (hcs : colSrc+cols ≤ lim.space)
    (hr : rowDst+rows*cols ≤ lim.space) (hc : colDst+rows*cols ≤ lim.space)
    (hrc : Apart rowDst (rows*cols) colDst (rows*cols))
    (hrr : Apart rowDst (rows*cols) rowSrc rows) (hrcS : Apart rowDst (rows*cols) colSrc cols)
    (hcrS : Apart colDst (rows*cols) rowSrc rows) (hcc : Apart colDst (rows*cols) colSrc cols)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [rows,cols,rowSrc,colSrc,rowDst,colDst] μ (rows*(34*cols+70)+20) fun _ mem =>
      (∀ i < rows, ∀ j < cols, mem (rowDst+(i*cols+j)) = (rowTag i : ℤ) ∧
        mem (colDst+(i*cols+j)) = (colTag j : ℤ)) ∧
      (∀ x, (x < rowDst ∨ rowDst+rows*cols ≤ x) →
        (x < colDst ∨ colDst+rows*cols ≤ x) → mem x = μ x) := by
  apply Meets.of_body hentry
  unfold selectorExpandTileTagsBody
  let inv := fun i (mem : ℕ → ℤ) =>
    (∀ k < i, ∀ j < cols, mem (rowDst+(k*cols+j)) = (rowTag k : ℤ) ∧
      mem (colDst+(k*cols+j)) = (colTag j : ℤ)) ∧
    (∀ x, (x < rowDst ∨ rowDst+i*cols ≤ x) →
      (x < colDst ∨ colDst+i*cols ≤ x) → mem x = μ x)
  refine Ends.next (rows*(34*cols+70)+10)
    (Ends.forScratch [7] inv rows (34*cols+55)
      ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hm
    obtain ⟨hprefix,hframe⟩ := hm
    have hmul : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have hri : mem (rowSrc+i) = (rowTag i : ℤ) :=
      (hframe _ (by unfold Apart at hrr; omega) (by unfold Apart at hcrS; omega)).trans
        (hrow i hi)
    have hci (j : ℕ) (hj : j < cols) : mem (colSrc+j) = (colTag j : ℤ) :=
      (hframe _ (by unfold Apart at hrcS; omega) (by unfold Apart at hcc; omega)).trans
        (hcol j hj)
    have ha : Apart (rowDst+i*cols) cols (colDst+i*cols) cols := by
      unfold Apart at hrc ⊢
      omega
    have hb : Apart (rowDst+i*cols) cols colSrc cols := by
      unfold Apart at hrcS ⊢
      omega
    have hcc' : Apart (colDst+i*cols) cols colSrc cols := by
      unfold Apart at hcc ⊢
      omega
    refine Ends.callTo (selectorExpandTileTagRow_meets colTag hrowCode hci hcword (hrword i hi)
      (by omega) (by omega) hcs ha hb hcc' hw) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨hvals,hkept⟩
      refine ⟨?_,?_⟩
      · intro k hk j hj
        by_cases he : k = i
        · subst k
          simpa only [Nat.add_assoc] using hvals j hj
        · have hlt : k+1 ≤ i := by omega
          have hprod : (k+1)*cols ≤ i*cols := Nat.mul_le_mul_right cols hlt
          rw [Nat.add_mul,Nat.one_mul] at hprod
          obtain ⟨hl,hr'⟩ := hprefix k (by omega) j hj
          exact ⟨(hkept _ (Or.inl (by omega)) (by unfold Apart at hrc; omega)).trans hl,
            (hkept _ (by unfold Apart at hrc; omega) (Or.inl (by omega))).trans hr'⟩
      · intro x hx hy
        rw [Nat.add_mul,Nat.one_mul] at hx hy
        exact (hkept x (by omega) (by omega)).trans (hframe x (by omega) (by omega))
    · light_side [hri]
    · light_time
  · intro loc mem hi
    exact Ends.setTo 0 hi (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left rows (show 1+(34*cols+55)+7 ≤ 34*cols+70 by omega)
    omega
  · light_time

def selectorPackCompactTileBody (pExpand pMaterialize : ℕ) : Stmt :=
  .call pExpand [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pMaterialize [v 0 *' v 1,v 4,v 5,v 6,v 7] 0

theorem selectorPackCompactTile_meets {lim : Limits} {P : Program}
    {d entry pExpand pRow pMaterialize pMap pPack rows cols rowSrc colSrc rowDst colDst table dst : ℕ}
    {μ : ℕ → ℤ} (rowTag colTag : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hexpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hrowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hmat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (hrow : ∀ i < rows, μ (rowSrc+i) = (rowTag i : ℤ))
    (hcol : ∀ j < cols, μ (colSrc+j) = (colTag j : ℤ))
    (hrword : ∀ i < rows, (rowTag i : ℤ) ≤ lim.word)
    (hcword : ∀ j < cols, (colTag j : ℤ) ≤ lim.word)
    (hrs : rowSrc+rows ≤ lim.space) (hcs : colSrc+cols ≤ lim.space)
    (hr : rowDst+rows*cols ≤ lim.space) (hc : colDst+rows*cols ≤ lim.space)
    (ht : table+rows*cols ≤ lim.space) (hd : dst+rows*cols ≤ lim.space)
    (hrc : Apart rowDst (rows*cols) colDst (rows*cols))
    (hrr : Apart rowDst (rows*cols) rowSrc rows) (hrcS : Apart rowDst (rows*cols) colSrc cols)
    (hcrS : Apart colDst (rows*cols) rowSrc rows) (hcc : Apart colDst (rows*cols) colSrc cols)
    (htr : Apart table (rows*cols) rowDst (rows*cols)) (htc : Apart table (rows*cols) colDst (rows*cols))
    (hdt : Apart dst (rows*cols) table (rows*cols))
    (hcap : ∀ i < rows, ∀ j < cols, rowTag i+colTag j ≤ lim.space)
    (hvalue : ∀ i < rows, ∀ j < cols, 0 < rowTag i → 0 < colTag j →
      |μ (rowTag i+colTag j-2)| ≤ lim.word)
    (hsrc : ∀ i < rows, ∀ j < cols, 0 < rowTag i → 0 < colTag j →
      let x := rowTag i+colTag j-2
      (x < rowDst ∨ rowDst+rows*cols ≤ x) ∧ (x < colDst ∨ colDst+rows*cols ≤ x) ∧
      (x < table ∨ table+rows*cols ≤ x) ∧ (x < dst ∨ dst+rows*cols ≤ x))
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [rows,cols,rowSrc,colSrc,rowDst,colDst,table,dst] μ
      (rows*(34*cols+70)+110*(rows*cols)+140) fun _ mem =>
      (∀ i < rows, ∀ j < cols, mem (dst+(i*cols+j)) =
        if rowTag i = 0 ∨ colTag j = 0 then 0 else μ (rowTag i+colTag j-2)) ∧
      (∀ x, (x < rowDst ∨ rowDst+rows*cols ≤ x) → (x < colDst ∨ colDst+rows*cols ≤ x) →
        (x < table ∨ table+rows*cols ≤ x) → (x < dst ∨ dst+rows*cols ≤ x) → mem x = μ x) := by
  apply Meets.of_body hentry
  unfold selectorPackCompactTileBody
  refine Ends.callToThen (selectorExpandTileTags_meets rowTag colTag hexpand hrowCode hrow hcol
    hrword hcword hrs hcs hr hc hrc hrr hrcS hcrS hcc hw hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hflat,hkeep⟩
    let rTag := fun k => rowTag (k / cols)
    let cTag := fun k => colTag (k % cols)
    have hidx (k : ℕ) (hk : k < rows*cols) : k/cols < rows ∧ k%cols < cols := by
      have hp : 0 < cols := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hk
      exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr hk,Nat.mod_lt _ hp⟩
    have hfields (k : ℕ) (hk : k < rows*cols) :
        mem (rowDst+k) = (rTag k : ℤ) ∧ mem (colDst+k) = (cTag k : ℤ) := by
      have hsplit : k/cols*cols+k%cols = k := by
        simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k cols
      simpa only [hsplit] using hflat (k/cols) (hidx k hk).1 (k%cols) (hidx k hk).2
    have hdata (k : ℕ) (hk : k < rows*cols) (hl : 0 < rTag k) (hh : 0 < cTag k) :
        mem (rTag k+cTag k-2) = μ (rTag k+cTag k-2) := by
      have hv := hsrc (k/cols) (hidx k hk).1 (k%cols) (hidx k hk).2 hl hh
      exact hkeep _ hv.1 hv.2.1
    refine Ends.callTo (selectorMaterializeTileOperand_meets rTag cTag hmat hmap hpack
      (fun k hk => (hfields k hk).1) (fun k hk => (hfields k hk).2)
      (fun k hk => hcap _ (hidx k hk).1 _ (hidx k hk).2) hr hc ht hd htr htc hdt
      (fun k hk hl hh => by rw [hdata k hk hl hh]; exact hvalue _ (hidx k hk).1 _ (hidx k hk).2 hl hh)
      (fun k hk hl hh => (hsrc _ (hidx k hk).1 _ (hidx k hk).2 hl hh).2.2.1)
      (fun k hk hl hh => (hsrc _ (hidx k hk).1 _ (hidx k hk).2 hl hh).2.2.2)
      hw hone (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hpacked,hframe⟩
      refine ⟨?_,fun x hr' hc' ht' hd' => (hframe x ht' hd').trans (hkeep x hr' hc')⟩
      intro i hi j hj
      have hmul : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols hi
      have hk : i*cols+j < rows*cols := by rw [Nat.add_mul,Nat.one_mul] at hmul; omega
      have hdiv : (i*cols+j)/cols = i := by
        rw [Nat.mul_comm i cols,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hj,Nat.zero_add]
      have hmod : (i*cols+j)%cols = j := by
        rw [Nat.mul_comm i cols,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
      have hv := hpacked (i*cols+j) hk
      simp only [rTag,cTag,hdiv,hmod] at hv
      dsimp only
      rw [hv]
      by_cases hz : rowTag i = 0 ∨ colTag j = 0
      · simp [hz]
      · simp only [if_neg hz]
        have hs := hsrc i hi j hj (by omega) (by omega)
        exact hkeep _ hs.1 hs.2.1
    · light_side
    · light_time
  · light_side
  · light_time

/-- A nonzero result is one plus the last coordinate that can increase. -/
def selectorSubsetPivot (a : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if a i < n-k+i then i+1 else selectorSubsetPivot a n k i

theorem selectorSubsetPivot_spec (a : ℕ → ℕ) (n k : ℕ) :
    ∀ i, selectorSubsetPivot a n k i ≤ i ∧
      (∀ j < i, a j < n-k+j → j < selectorSubsetPivot a n k i) ∧
      (0 < selectorSubsetPivot a n k i →
        a (selectorSubsetPivot a n k i-1) < n-k+(selectorSubsetPivot a n k i-1)) := by
  intro i
  induction i with
  | zero => simp [selectorSubsetPivot]
  | succ i ih =>
    by_cases hi : a i < n-k+i
    · exact ⟨by simp [selectorSubsetPivot,hi],
        fun j hj _ => by simpa [selectorSubsetPivot,hi] using hj,
        fun _ => by simpa [selectorSubsetPivot,hi] using hi⟩
    · rw [selectorSubsetPivot,if_neg hi]
      refine ⟨ih.1.trans (Nat.le_succ _), ?_, ih.2.2⟩
      intro j hj hj'
      apply ih.2.1 j _ hj'
      by_contra! h
      have he : j = i := by omega
      exact hi (he ▸ hj')

/-- Scan only the coordinates of the current size-`k` subset. -/
def selectorSubsetPivotBody : Stmt :=
  .for 4 (v 0) (.ite (M (v 2 +' v 4) <' (v 1 -' v 0 +' v 4))
    (.set 3 (v 4 +' k 1)) .skip) ;;
  .set 0 (v 3)

theorem selectorSubsetPivot_meets {lim : Limits} {P : Program}
    {d entry k n ptr : ℕ} {μ : ℕ → ℤ} (a : ℕ → ℕ)
    (hentry : P[entry]? = some selectorSubsetPivotBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [k,n,ptr] μ (40*k+20) fun ret mem =>
      ret = (selectorSubsetPivot a n k k : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorSubsetPivotBody
  let state := fun j pivot => State.mk (frame [k,n,ptr,pivot,j]) μ
  refine Ends.next (40*k+10)
    (Ends.for (fun j σ => σ = state j (selectorSubsetPivot a n k j)) k 30
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [k,n,ptr]) 4 0, μ⟩ : State) = state 0 0
    congr 1
    funext x
    have hfr := frame_append_zeros [↑k,↑n,↑ptr] 2
    rw [Function.update_apply]
    by_cases hx : x = 4
    · subst x
      rfl
    · simpa [state,hx] using congrFun hfr.symm x
  · rintro j σ hj _ rfl
    have hval := ha j hj
    have haf := haFit j hj
    have hfit := (selectorSubsetPivot_spec a n k j).1
    refine Ends.iteLast ?_ ?_ (by light_side [state,hval]) (by light_time)
    · intro htest
      have ht : a j < n-k+j := by
        simp [state,Cond.Holds,Expr.val,hval,frame] at htest
        omega
      refine Ends.setTo ((j+1 : ℕ) : ℤ) ?_ (by light_side) (by light_time)
      simp [state,setLocal,update_frame_setLocal,selectorSubsetPivot,ht]
    · intro htest
      have ht : ¬ a j < n-k+j := by
        simp [state,Cond.Holds,Expr.val,hval,frame] at htest
        omega
      refine Ends.skip ?_
      simp [state,setLocal,update_frame_setLocal,selectorSubsetPivot,ht]
  · rintro σ _ rfl
    exact Ends.setTo (selectorSubsetPivot a n k k : ℤ) ⟨by simp [setLocal],rfl⟩
      (by have h := (selectorSubsetPivot_spec a n k k).1; light_side) (by light_time)
  · rintro j σ hj _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Reset a subset suffix to consecutive coordinates beginning at the
incremented pivot. -/
def selectorSubsetSuffixBody : Stmt :=
  pass 3 (v 0) (v 1) (v 2 +' v 3) ;;
  .set 0 (k 1)

theorem selectorSubsetSuffix_meets {lim : Limits} {P : Program}
    {d entry len ptr first : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorSubsetSuffixBody)
    (hp : ptr+len ≤ lim.space) (hfit : (first+len : ℕ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [len,ptr,first] μ (16*len+15) fun ret mem =>
      ret = 1 ∧ (∀ j < len, mem (ptr+j) = ((first+j : ℕ) : ℤ)) ∧
      SameOutside μ mem ptr len := by
  apply Meets.of_body hentry
  unfold selectorSubsetSuffixBody
  let f : ℕ → ℤ := fun j => ((first+j : ℕ) : ℤ)
  refine Ends.next (15*len+6)
    (Ends.pass (c := 3) (x := 0) (y := 1) (n := len) (dst := ptr) (e := v 2 +' v 3)
      f ?_ ?_ hw hp rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    light_side [f]
  · refine Ends.setVal 1 ⟨rfl,?_ ,?_⟩ (by light_side) (by light_time)
    · exact fun j hj => wrote_done (μ := μ) (dst := ptr) (f := f) hj
    · exact sameOutside_wrote (μ := μ) (dst := ptr) (f := f) (j := len) le_rfl

/-- Advance the subset in place, returning zero exactly at the last subset. -/
def selectorSubsetStepBody (pPivot pSuffix : ℕ) : Stmt :=
  .call pPivot [v 0,v 1,v 2] 3 ;;
  .ite (k 0 <' v 3)
    (.call pSuffix [v 0 -' v 3 +' k 1,v 2 +' (v 3 -' k 1),
      M (v 2 +' (v 3 -' k 1)) +' k 1] 0)
    (.set 0 (k 0))

theorem selectorSubsetStep_meets {lim : Limits} {P : Program}
    {d entry pPivot pSuffix k n ptr : ℕ} {μ : ℕ → ℤ} (a : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [k,n,ptr] μ (60*k+95) fun ret mem =>
      let p := selectorSubsetPivot a n k k
      if p = 0 then ret = 0 ∧ mem = μ else
        ret = 1 ∧
        (∀ j < k, mem (ptr+j) = ((if j < p-1 then a j else a (p-1)+1+(j-(p-1)) : ℕ) : ℤ)) ∧
        SameOutside μ mem ptr k := by
  apply Meets.of_body hentry
  unfold selectorSubsetStepBody
  refine Ends.callToThen (selectorSubsetPivot_meets a hPivot ha haFit hk hp hn hw hone)
    ?_ ?_ hdepth ?_
  · rintro _ _ ⟨rfl,rfl⟩
    let p := selectorSubsetPivot a n k k
    have hspec := selectorSubsetPivot_spec a n k k
    have hpk : p ≤ k := hspec.1
    refine Ends.iteLast ?_ ?_ (by light_side [p]) (by light_time)
    · intro hh
      have hpos : 0 < p := by simpa [p,Cond.Holds,Expr.val,frame,setLocal] using hh
      have hle : a (p-1) < n-k+(p-1) := hspec.2.2 hpos
      have hj : p-1 < k := by omega
      have ha₁ := ha (p-1) hj
      have hfit : ((a (p-1)+1+(k-(p-1)) : ℕ) : ℤ) ≤ lim.word := by omega
      have hcast : ((p : ℤ)-1).toNat = p-1 := by omega
      have haddr : ((ptr : ℤ)+((p : ℤ)-1)).toNat = ptr+(p-1) := by omega
      refine Ends.callTo (selectorSubsetSuffix_meets (len := k-(p-1)) (ptr := ptr+(p-1))
        (first := a (p-1)+1) hSuffix (by omega) hfit hw hone) ?_ ?_ hdepth ?_
      · rintro ret mem ⟨rfl,hvals,hkeep⟩
        change if p = 0 then _ else _
        rw [if_neg hpos.ne']
        dsimp only
        refine ⟨rfl,?_,?_⟩
        · intro j hj'
          by_cases hh' : j < p-1
          · rw [if_pos hh',hkeep _ (Or.inl (by omega)),ha j hj']
          · rw [if_neg hh']
            have he : ptr+j = ptr+(p-1)+(j-(p-1)) := by omega
            rw [he]
            exact hvals _ (by omega)
        · intro z hz
          exact hkeep z (by omega)
      · light_side [p,ha₁,hcast,haddr]
      · light_time
    · intro hh
      have hzero : p = 0 := by
        simp [Cond.Holds,Expr.val,frame,setLocal] at hh
        omega
      refine Ends.setTo 0 ?_ (by light_side) (by light_time)
      · change if p = 0 then _ else _
        simp [hzero,setLocal]
  · light_side
  · light_time

/-- Visit the current subset, then advance until the successor reports the end. -/
def selectorVisitSubsetsBody (pVisit pStep : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .while (k 0 <' v 4) (
    .call pVisit [v 0,v 2,v 3] 5 ;;
    .call pStep [v 0,v 1,v 2] 4) ;;
  .set 0 (k 0)

theorem selectorVisitSubsets_meets {lim : Limits} {P : Program}
    {d entry pVisit pStep k n ptr ctx total step : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (inv seen : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hpos : 0 < total) (hinit : inv 0 μ)
    (_hk : (k : ℤ) ≤ lim.word) (_hn : (n : ℤ) ≤ lim.word)
    (_hp : (ptr : ℤ) ≤ lim.word) (_hc : (ctx : ℤ) ≤ lim.word)
    (_hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : ∀ j < total, ∀ mem, inv j mem →
      Meets lim P pVisit (d+1) [k,ptr,ctx] mem (work j) fun _ out => seen j out)
    (hstep : ∀ j < total, ∀ mem, seen j mem →
      Meets lim P pStep (d+1) [k,n,ptr] mem step fun flag out =>
        flag = (if j+1 < total then 1 else 0) ∧ inv (j+1) out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      ((∑ j ∈ Finset.range total, (work j+step+40))+20) fun _ out => inv total out := by
  apply Meets.of_body hentry
  unfold selectorVisitSubsetsBody
  light_set (1 : ℤ)
  refine Ends.next ((∑ j ∈ Finset.range total, (work j+step+40))+8) ?_ ?_
  · refine (Ends.while (Q := fun σ => ∃ (scratch : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [k,n,ptr,ctx,0,scratch],mem⟩ ∧ inv total mem) (fun j σ => ∃ (scratch : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [k,n,ptr,ctx,(if j < total then 1 else 0),scratch],mem⟩ ∧ inv j mem)
      total (fun j => work j+step+36) ?_ ?_ ?_).mono ?_ ?_
    · refine ⟨0,μ,?_,hinit⟩
      rw [if_pos hpos]
      congr 1
      exact (frame_append_zeros [k,n,ptr,ctx,1] 1).symm
    · rintro j _ hj ⟨scratch,mem,rfl,hm⟩
      rw [if_pos hj]
      refine ⟨by light_side, by simp, ?_⟩
      refine Ends.callToThen (hvisit j hj mem hm) ?_ ?_ hdepth ?_
      · intro ret mid hvis
        refine Ends.callTo (hstep j hj mid hvis) ?_ ?_ hdepth ?_
        · rintro _ out ⟨rfl,hout⟩
          exact ⟨ret,out,by simp [setLocal],hout⟩
        · light_side
        · light_time
      · light_side
      · light_time
    · rintro _ ⟨scratch,mem,rfl,hm⟩
      exact ⟨by light_side, by simp, ⟨scratch,mem,by simp,hm⟩⟩
    · simp only [Cond.cost,Expr.cost,Nat.reduceAdd]
      have hs := Finset.sum_le_sum (s := Finset.range total) (fun j _ =>
        show 4+(work j+step+36) ≤ work j+step+40 by omega)
      omega
    · rintro _ ⟨scratch,mem,rfl,hm⟩
      exact Ends.setTo 0 hm (by light_side) (by light_time)
  · light_time

/-- Initialize the smallest subset before invoking the visitor loop. -/
def selectorInitVisitSubsetsBody (pInit pLoop : ℕ) : Stmt :=
  .call pInit [v 0,v 2,k 0] 4 ;;
  .call pLoop [v 0,v 1,v 2,v 3] 0

theorem selectorInitVisitSubsets_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop k n ptr ctx T : ℕ} {μ : ℕ → ℤ}
    (Q : ℤ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hp : ptr+k ≤ lim.space) (hk : (k : ℤ) ≤ lim.word)
    (_hn : (n : ℤ) ≤ lim.word) (_hc : (ctx : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hLoop : ∀ mem, (∀ i < k, mem (ptr+i) = (i : ℤ)) → SameOutside μ mem ptr k →
      Meets lim P pLoop (d+1) [k,n,ptr,ctx] mem T Q) :
    Meets lim P entry d [k,n,ptr,ctx] μ (16*k+T+45) Q := by
  apply Meets.of_body hentry
  unfold selectorInitVisitSubsetsBody
  refine Ends.callToThen (selectorSubsetSuffix_meets (len := k) (ptr := ptr) (first := 0)
    hInit hp (by simpa using hk) hw hone) ?_ ?_ hdepth ?_
  · rintro _ mem ⟨_,hcoords,hframe⟩
    refine Ends.callTo (hLoop mem (by simpa using hcoords) hframe) ?_ ?_ hdepth ?_
    · intro ret out hret
      exact hret
    · light_side
    · light_time
  · light_side
  · light_time

/-- Connect the visitor loop to its actual in-place subset successor.
The sequence hypotheses specify which subset is present at each iteration. -/
theorem selectorVisitSubsetSequence_meets {lim : Limits} {P : Program}
    {d entry pVisit pStep pPivot pSuffix k n ptr ctx total : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (subset : ℕ → ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hpos : 0 < total) (hinit : acc 0 μ)
    (hcoords : ∀ i < k, μ (ptr+i) = (subset 0 i : ℤ))
    (hfit : ∀ j < total, ∀ i < k, subset j i < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hseq : ∀ j < total, ∀ i < k,
      let p := selectorSubsetPivot (subset j) n k k
      subset (j+1) i = if p = 0 ∨ i < p-1 then subset j i else subset j (p-1)+1+(i-(p-1)))
    (hstop : ∀ j < total, selectorSubsetPivot (subset j) n k k = 0 ↔ ¬ j+1 < total)
    (hvisit : ∀ j < total, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = (subset j i : ℤ)) →
      Meets lim P pVisit (d+1) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = (subset j i : ℤ)))
    (hstable : ∀ j ≤ total, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      ((∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+20) fun _ out => acc total out := by
  let inv := fun j (mem : ℕ → ℤ) => acc j mem ∧ ∀ i < k, mem (ptr+i) = (subset j i : ℤ)
  let seen := fun j (mem : ℕ → ℤ) => acc (j+1) mem ∧ ∀ i < k, mem (ptr+i) = (subset j i : ℤ)
  refine (selectorVisitSubsets_meets work inv seen hentry hpos ⟨hinit,hcoords⟩
    (by omega) hn (by omega) hctx hone (by omega)
    (fun j hj mem hm => hvisit j hj mem hm.1 hm.2) ?_).mono le_rfl (fun _ _ h => h.1)
  intro j hj mem hm
  refine (selectorSubsetStep_meets (subset j) hstepCode hpivot hsuffix hm.2
    (hfit j hj) hk hp hn hw hone hdepth).mono le_rfl ?_
  intro ret out h
  let p := selectorSubsetPivot (subset j) n k k
  change (if p = 0 then ret = 0 ∧ out = mem else _) at h
  by_cases hz : p = 0
  · rw [if_pos hz] at h
    obtain ⟨hret,rfl⟩ := h
    refine ⟨?_,hm.1,?_⟩
    · rw [if_neg ((hstop j hj).mp hz)]
      exact hret
    · intro i hi
      rw [hseq j hj i hi]
      simpa [p,hz] using hm.2 i hi
  · rw [if_neg hz] at h
    obtain ⟨hret,hcoords',hframe⟩ := h
    have hs : j+1 < total := by
      by_contra hh
      exact hz ((hstop j hj).mpr hh)
    refine ⟨by rwa [if_pos hs],hstable (j+1) (by omega) mem out hm.1 hframe,?_⟩
    intro i hi
    rw [hseq j hj i hi]
    simpa [p,hz] using hcoords' i hi

/-- Run the checked successor and visitor starting at the first subset,
with no preinitialized coordinate table. -/
theorem selectorInitVisitSubsetSequence_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop pVisit pStep pPivot pSuffix k n ptr ctx total : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (subset : ℕ → ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hpos : 0 < total)
    (hfirst : ∀ i < k, subset 0 i = i)
    (hinitFrame : ∀ mem, SameOutside μ mem ptr k → acc 0 mem)
    (hfit : ∀ j < total, ∀ i < k, subset j i < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth)
    (hseq : ∀ j < total, ∀ i < k,
      let p := selectorSubsetPivot (subset j) n k k
      subset (j+1) i = if p = 0 ∨ i < p-1 then subset j i else subset j (p-1)+1+(i-(p-1)))
    (hstop : ∀ j < total, selectorSubsetPivot (subset j) n k k = 0 ↔ ¬ j+1 < total)
    (hvisit : ∀ j < total, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = (subset j i : ℤ)) →
      Meets lim P pVisit (d+2) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = (subset j i : ℤ)))
    (hstable : ∀ j ≤ total, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+(∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+65) fun _ out => acc total out := by
  have hcall := selectorInitVisitSubsets_meets (d := d)
    (T := (∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+20) (fun _ out => acc total out)
    hentry hInit hp (by omega) hn hctx hw hone (by omega)
    (fun mem hcoords hframe =>
      selectorVisitSubsetSequence_meets (d := d+1) work subset acc hLoop hstepCode hpivot hsuffix
        hpos (hinitFrame mem hframe) (fun i hi => by rw [hfirst i hi]; exact hcoords i hi)
        hfit hk hp hn hctx hw hone (by omega) hseq hstop
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hvisit) hstable)
  exact hcall.mono_time (by omega)

end APSPResearch

end

/-! ### merged from `SelectorTagTensorHandoff` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- The row-major address of a matrix entry encoded by paired tensor digits. -/
def selectorTensorRowMajor {a b n : ℕ} (word : Fin n → Fin (a*b)) : ℕ :=
  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val * b^n +
    (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val

theorem selectorTensorRowMajor_lt {a b n : ℕ} (word : Fin n → Fin (a*b)) :
    selectorTensorRowMajor word < (a*b)^n := by
  rw [mul_pow]
  unfold selectorTensorRowMajor
  let row : Fin (a^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let col : Fin (b^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change row.val*b^n+col.val < a^n*b^n
  have h := Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at h
  have hc := col.isLt
  omega

/-- Positive absolute-address map consumed directly by the verified operand
packer. The row-major source remains live until the copy completes. -/
def selectorTensorOperandSource (a b n src j : ℕ) : ℕ :=
  if h : j < (a*b)^n then
    src+selectorTensorRowMajor (finFunctionFinEquiv.symm ⟨j,h⟩)+1
  else 0

theorem selectorTensorOperandSource_at {a b n : ℕ} (src : ℕ) (word : Fin n → Fin (a*b)) :
    selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val =
      src+selectorTensorRowMajor word+1 := by
  unfold selectorTensorOperandSource
  rw [dif_pos (finFunctionFinEquiv word).isLt]
  have hw : (⟨(finFunctionFinEquiv word).val,(finFunctionFinEquiv word).isLt⟩ :
      Fin ((a*b)^n)) = finFunctionFinEquiv word := rfl
  rw [hw,Equiv.symm_apply_apply]

/-- Reuse the existing executable tile loader to copy a compact row-major
operand into exactly the paired-radix order required by the selector arena. -/
theorem selectorPackTensorOperand_meets {lim : Limits} {P : Program}
    {d entry a b n table src dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorPackTileOperandBody)
    (hMap : ∀ j < (a*b)^n, μ (table+j) = (selectorTensorOperandSource a b n src j : ℤ))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hApartMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hApartSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [(a*b)^n,table,dst] μ (45*((a*b)^n)+20) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        μ (src+selectorTensorRowMajor word)) ∧ SameOutside μ out dst ((a*b)^n) := by
  let map := selectorTensorOperandSource a b n src
  have hMapAt (j : ℕ) (hj : j < (a*b)^n) :
      map j = src+selectorTensorRowMajor (finFunctionFinEquiv.symm ⟨j,hj⟩)+1 := by
    simp [map,selectorTensorOperandSource,hj]
  have hBound (j : ℕ) (hj : j < (a*b)^n) : map j ≤ lim.space := by
    rw [hMapAt j hj]
    have ht := selectorTensorRowMajor_lt (finFunctionFinEquiv.symm ⟨j,hj⟩ :
      Fin n → Fin (a*b))
    omega
  have hRead (j : ℕ) (hj : j < (a*b)^n) : |μ (map j-1)| ≤ lim.word := by
    rw [hMapAt j hj,Nat.add_sub_cancel]
    exact hWord _ (selectorTensorRowMajor_lt _)
  have hSep (j : ℕ) (hj : j < (a*b)^n) : map j-1 < dst ∨ dst+(a*b)^n ≤ map j-1 := by
    rw [hMapAt j hj,Nat.add_sub_cancel]
    have ht := selectorTensorRowMajor_lt (finFunctionFinEquiv.symm ⟨j,hj⟩ :
      Fin n → Fin (a*b))
    unfold Apart at hApartSrc
    omega
  exact (selectorPackTileOperand_meets map hentry hMap hBound (fun j hj _ => hRead j hj)
    hTable hDst hApartMap (fun j hj _ => hSep j hj) hw hone).mono le_rfl (by
      rintro _ out ⟨hValues,hFrame⟩
      refine ⟨?_,hFrame⟩
      intro word
      have hv := hValues (finFunctionFinEquiv word).val (finFunctionFinEquiv word).isLt
      change out (dst+(finFunctionFinEquiv word).val) =
        (if selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val = 0 then 0
          else μ (selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val-1)) at hv
      rw [selectorTensorOperandSource_at] at hv
      simpa only [Nat.succ_ne_zero,Nat.add_sub_cancel,ite_false] using hv)

/-- The paired-radix copy establishes the exact mathematical operand
convention used in the scheduled job's `packL` and `packR` fields. -/
theorem selectorTensorPackedEntries {a b n src dst : ℕ}
    (A : Matrix (Fin n → Fin a) (Fin n → Fin b) ℤ) {μ out : ℕ → ℤ}
    (rowMajor : ∀ u v, μ (src+((finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val)) = A u v)
    (copy : ∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
      μ (src+selectorTensorRowMajor word)) :
    ∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
      A (fun s => (finProdFinEquiv.symm (word s)).1) (fun s => (finProdFinEquiv.symm (word s)).2) :=
  fun word => (copy word).trans (rowMajor _ _)

end APSPResearch

end

/-! ### merged from `SelectorTensorMapGenerate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Partially decoded address offset at one level, with the final matrix row
stride kept fixed across all digit extensions. -/
def selectorTensorStageOffset {a b n : ℕ} (stride : ℕ) (word : Fin n → Fin (a*b)) : ℕ :=
  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val * stride +
    (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val

theorem selectorTensorStageOffset_lt {a b n stride : ℕ} (hstride : b^n ≤ stride)
    (word : Fin n → Fin (a*b)) : selectorTensorStageOffset stride word < a^n*stride := by
  unfold selectorTensorStageOffset
  let row : Fin (a^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let col : Fin (b^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change row.val*stride+col.val < a^n*stride
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at h
  have hc := col.isLt
  omega

theorem selectorTensorRank_snoc {q n : ℕ} (word : Fin n → Fin q) (digit : Fin q) :
    (finFunctionFinEquiv (Fin.snoc word digit)).val =
      (finFunctionFinEquiv word).val+digit.val*q^n := by
  simp [Fin.sum_univ_castSucc]

theorem selectorTensorStageOffset_snoc {a b n : ℕ} (stride : ℕ) (word : Fin n → Fin (a*b))
    (r : Fin a) (c : Fin b) :
    selectorTensorStageOffset stride (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c))) =
      selectorTensorStageOffset stride word + r.val*(a^n*stride)+c.val*b^n := by
  have hl : (fun s => ((@finProdFinEquiv a b).symm (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c)) s)).1) =
      Fin.snoc (α := fun _ => Fin a) (fun s => ((@finProdFinEquiv a b).symm (word s)).1) r := by
    funext x
    refine Fin.lastCases ?_ (fun y => ?_) x <;> simp
  have hr : (fun s => ((@finProdFinEquiv a b).symm (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c)) s)).2) =
      Fin.snoc (α := fun _ => Fin b) (fun s => ((@finProdFinEquiv a b).symm (word s)).2) c := by
    funext x
    refine Fin.lastCases ?_ (fun y => ?_) x <;> simp
  unfold selectorTensorStageOffset
  rw [hl,hr,selectorTensorRank_snoc,selectorTensorRank_snoc]
  ring

/-- Replicate one prefix of the map into a digit block, adding the block's
contribution to every positive address. -/
def selectorTensorMapCopyBody : Stmt :=
  pass 4 (v 0) (v 2) (M (v 1 +' v 4) +' v 3) ;;
  .set 0 (k 0)

theorem selectorTensorMapCopy_meets {lim : Limits} {P : Program}
    {d entry len src dst delta : ℕ} {μ : ℕ → ℤ} (f : ℕ → ℕ)
    (hentry : P[entry]? = some selectorTensorMapCopyBody)
    (hread : ∀ j < len, μ (src+j) = (f j : ℤ))
    (hfit : ∀ j < len, (f j : ℤ)+delta ≤ lim.word)
    (hDelta : (delta : ℤ) ≤ lim.word)
    (hSrc : src+len ≤ lim.space) (hDst : dst+len ≤ lim.space)
    (hApart : Apart src len dst len) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [len,src,dst,delta] μ (19*len+10) fun _ out =>
      (∀ j < len, out (dst+j) = (f j : ℤ)+delta) ∧ SameOutside μ out dst len := by
  apply Meets.of_body hentry
  unfold selectorTensorMapCopyBody
  let vals (j : ℕ) : ℤ := (f j : ℤ)+delta
  refine Ends.next (19*len+6)
    (Ends.pass (c := 4) (x := 0) (y := 2) (n := len) (dst := dst) (e := M (v 1 +' v 4) +' v 3)
      vals ?_ ?_ hw hDst rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    have hread' : wrote μ dst vals j (src+j) = (f j : ℤ) :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hread j hj)
    have h := hfit j hj
    light_side [vals,hread']
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun _ hj => wrote_done (μ := μ) (dst := dst) (f := vals) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := vals) (j := len) le_rfl⟩


/-- Extend the prefix by the column digits of one row digit. Arguments are
column radix, prefix width, map base, row weight, column weight, row digit. -/
def selectorTensorMapRowBody (pCopy : ℕ) : Stmt :=
  .set 6 (v 5 *' v 0) ;;
  .set 7 (v 5 *' v 3) ;;
  .for 8 (v 0) (
    .ite (k 0 <' v 6 +' v 8)
      (.call pCopy [v 1,v 2,v 2 +' (v 6 +' v 8) *' v 1,v 7 +' v 8 *' v 4] 9)
      .skip) ;;
  .set 0 (k 0)

set_option maxHeartbeats 700000 in
theorem selectorTensorMapRow_meets {lim : Limits} {P : Program}
    {d entry pCopy b len table rowWeight colWeight row : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hb : 0 < b) (hlen : 0 < len)
    (hread : ∀ j < len, μ (table+j) = (f j : ℤ))
    (hfit : ∀ col < b, ∀ j < len, (f j : ℤ)+row*rowWeight+col*colWeight ≤ lim.word)
    (hRowWeight : (rowWeight : ℤ) ≤ lim.word) (_hColWeight : (colWeight : ℤ) ≤ lim.word)
    (hSpace : table+(row+1)*b*len ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [b,len,table,rowWeight,colWeight,row] μ (b*(19*len+75)+30) fun _ out =>
      (∀ col < b, ∀ j < len, out (table+((row*b+col)*len+j)) =
        (f j : ℤ)+row*rowWeight+col*colWeight) ∧
      (∀ j < len, out (table+j) = (f j : ℤ)) ∧
      SameOutside μ out (table+row*b*len) (b*len) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapRowBody
  let start := table+row*b*len
  have hSpace' : start+b*len ≤ lim.space := by
    have h := hSpace
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at h
    simpa [start,Nat.add_assoc] using h
  have hwidth : (row+1)*b ≤ (row+1)*b*len := Nat.le_mul_of_pos_right _ hlen
  have hrowCount : row ≤ (row+1)*b := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hb)
  have hbCount : b ≤ (row+1)*b := Nat.le_mul_of_pos_left _ (by omega)
  have hfit₀ := hfit 0 hb 0 hlen
  simp only [Nat.cast_zero,zero_mul,add_zero] at hfit₀
  have hRowNonneg : (0 : ℤ) ≤ row*rowWeight := by positivity
  have hKeyNonneg : (0 : ℤ) ≤ row*b := by positivity
  have hKeyWord : (row : ℤ)*b ≤ lim.word := by
    have hn : row*b ≤ (row+1)*b := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have ht : ((row*b : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast ht
  let inv (col : ℕ) (mem : ℕ → ℤ) :=
    (∀ c < col, ∀ j < len, mem (table+((row*b+c)*len+j)) =
      (f j : ℤ)+row*rowWeight+c*colWeight) ∧
    (∀ j < len, mem (table+j) = (f j : ℤ)) ∧
    SameOutside μ mem start (col*len)
  refine Ends.setToThen ((row*b : ℕ) : ℤ) ?_ ?_ ?_
  · refine Ends.setToThen ((row*rowWeight : ℕ) : ℤ) ?_ ?_ ?_
    · refine Ends.next (b*(19*len+75)+10)
        (Ends.forScratch [9] inv b (19*len+62)
          ⟨by simp,hread,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
      · intro c loc mem hc hm
        obtain ⟨hvals,hprefix,hframe⟩ := hm
        have hkey : row*b+c < (row+1)*b := by rw [Nat.add_mul,Nat.one_mul]; omega
        have hblockEnd : table+(row*b+c)*len+len ≤ lim.space := by
          have hM := Nat.mul_le_mul_right len (show row*b+c+1 ≤ (row+1)*b by omega)
          rw [Nat.add_mul,Nat.one_mul] at hM
          omega
        have hblock : table+(row*b+c)*len = start+c*len := by
          simp [start,Nat.add_mul,Nat.add_assoc]
        have hlenAddress : table+len ≤ lim.space := by
          have hM := Nat.le_mul_of_pos_left len (show 0 < (row+1)*b by positivity)
          omega
        let delta := row*rowWeight+c*colWeight
        have hfitC := hfit c hc 0 hlen
        have hDeltaWord : (delta : ℤ) ≤ lim.word := by
          dsimp [delta]
          omega
        refine Ends.iteLast ?_ ?_ (by light_side [Nat.cast_mul]) (by light_time)
        · intro ht
          have hpos : 0 < row*b+c := by
            have hh : (0 : ℤ) < row*b+c := by
              simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,Nat.cast_mul] using ht
            exact_mod_cast hh
          have hApart : Apart table len (table+(row*b+c)*len) len :=
            Or.inl (by have hM := Nat.le_mul_of_pos_left len hpos; omega)
          refine Ends.callTo (selectorTensorMapCopy_meets f hcopy hprefix
            (fun j hj => by have h := hfit c hc j hj; push_cast [delta]; omega)
            hDeltaWord hlenAddress hblockEnd hApart hw) ?_ ?_ hdepth ?_
          · rintro _ out ⟨hnew,hsame⟩
            refine ⟨?_,?_,?_⟩
            · intro col hcol j hj
              by_cases he : col = c
              · subst col
                simpa [delta,Nat.add_assoc,Int.add_assoc] using hnew j hj
              · change out (table+((row*b+col)*len+j)) = _
                have hlt : col+1 ≤ c := by omega
                have hl := Nat.mul_le_mul_right len hlt
                rw [Nat.add_mul,Nat.one_mul] at hl
                rw [show table+((row*b+col)*len+j) = start+col*len+j by simp [start,Nat.add_mul,Nat.add_assoc]]
                rw [hsame _ (Or.inl (by omega))]
                simpa [start,Nat.add_mul,Nat.add_assoc] using hvals col (by omega) j hj
            · intro j hj
              exact (hsame _ (Or.inl (by unfold Apart at hApart; omega))).trans (hprefix j hj)
            · intro x hx
              unfold Outside at hx
              rw [Nat.add_mul,Nat.one_mul] at hx
              exact (hsame x (by unfold Outside; omega)).trans (hframe x (by unfold Outside; omega))
          · have hkWord : (row : ℤ)*b+c ≤ lim.word := by
              have ht : ((row*b+c : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast ht
            have hkAddr : ((row : ℤ)*b+c)*len = ((row*b+c)*len : ℕ) := by push_cast; rfl
            have hC : (0 : ℤ) ≤ c*colWeight := by positivity
            have hA : (0 : ℤ) ≤ ((row : ℤ)*b+c)*len := by positivity
            have hW : (table : ℤ)+((row : ℤ)*b+c)*len ≤ lim.word := by rw [hkAddr]; omega
            light_side [delta,Nat.cast_add,Nat.cast_mul]
          · light_time
        · intro ht
          have hzero : row*b+c = 0 := by
            simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal,Nat.cast_mul] at ht
            omega
          have hr : row = 0 := by
            by_contra! hn
            have hpos : 0 < row*b := Nat.mul_pos (by omega) hb
            omega
          have hc' : c = 0 := by omega
          refine Ends.skip ?_
          refine ⟨?_,hprefix,?_⟩
          · intro col hcol j hj
            have he : col = 0 := by omega
            simpa [hr,he] using hprefix j hj
          · intro x hx
            apply hframe x
            unfold Outside at hx ⊢
            rw [Nat.add_mul,Nat.one_mul] at hx
            omega
      · intro loc mem hm
        exact Ends.setTo 0 hm (by light_side) (by light_time)
      · intros
        light_side
      · simp only [Expr.cost]
        have h := Nat.mul_le_mul_left b (show 1+(19*len+62)+7 ≤ 19*len+75 by omega)
        omega
      · light_time
    · light_side [Nat.cast_mul]
    · light_time
  · light_side [Nat.cast_mul]
  · light_time


def selectorTensorMapStageBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0) (.call pRow [v 1,v 2,v 3,v 4,v 5,v 6] 7) ;;
  .set 0 (k 0)

def selectorTensorMapStageTime (a b len : ℕ) : ℕ := a*(b*(19*len+75)+60)+20

theorem selectorTensorMapStage_meets {lim : Limits} {P : Program}
    {d entry pRow pCopy a b len table rowWeight colWeight : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hlen : 0 < len)
    (hread : ∀ j < len, μ (table+j) = (f j : ℤ))
    (hfit : ∀ r < a, ∀ c < b, ∀ j < len, (f j : ℤ)+r*rowWeight+c*colWeight ≤ lim.word)
    (hRowWeight : (rowWeight : ℤ) ≤ lim.word) (hColWeight : (colWeight : ℤ) ≤ lim.word)
    (hSpace : table+a*b*len ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [a,b,len,table,rowWeight,colWeight] μ (selectorTensorMapStageTime a b len) fun _ out =>
      (∀ r < a, ∀ c < b, ∀ j < len, out (table+((r*b+c)*len+j)) =
        (f j : ℤ)+r*rowWeight+c*colWeight) ∧
      SameOutside μ out table (a*b*len) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapStageBody selectorTensorMapStageTime
  have hab : 0 < a*b := Nat.mul_pos ha hb
  have hLenWord : (len : ℤ) ≤ lim.word := by have := Nat.le_mul_of_pos_left len hab; omega
  have hAWord : (a : ℤ) ≤ lim.word := by
    have h₀ := Nat.le_mul_of_pos_right a hb
    have h₁ := Nat.le_mul_of_pos_right (a*b) hlen
    omega
  have hBWord : (b : ℤ) ≤ lim.word := by
    have h₀ := Nat.le_mul_of_pos_left b ha
    have h₁ := Nat.le_mul_of_pos_right (a*b) hlen
    omega
  let inv (r : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < r, ∀ c < b, ∀ j < len, mem (table+((i*b+c)*len+j)) =
      (f j : ℤ)+i*rowWeight+c*colWeight) ∧
    (∀ j < len, mem (table+j) = (f j : ℤ)) ∧ SameOutside μ mem table (r*b*len)
  refine Ends.next (a*(b*(19*len+75)+60)+10)
    (Ends.forScratch [7] inv a (b*(19*len+75)+45)
      ⟨by simp,hread,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro r loc mem hr hm
    obtain ⟨hVals,hRead,hFrame⟩ := hm
    have hGrow : (r+1)*b*len ≤ a*b*len := Nat.mul_le_mul_right len (Nat.mul_le_mul_right b (Nat.succ_le_of_lt hr))
    refine Ends.callTo (selectorTensorMapRow_meets f hrow hcopy hb hlen hRead (hfit r hr)
      hRowWeight hColWeight (by omega) hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hNew,hKeepPrefix,hKeep⟩
      refine ⟨?_,hKeepPrefix,?_⟩
      · intro i hi c hc j hj
        by_cases he : i = r
        · subst i
          exact hNew c hc j hj
        · have hkey : i*b+c+1 ≤ r*b := by
            have hb' := Nat.mul_le_mul_right b (show i+1 ≤ r by omega)
            rw [Nat.add_mul,Nat.one_mul] at hb'
            omega
          have hblock := Nat.mul_le_mul_right len hkey
          rw [Nat.add_mul,Nat.one_mul] at hblock
          change out (table+((i*b+c)*len+j)) = _
          rw [hKeep _ (Or.inl (by omega))]
          exact hVals i (by omega) c hc j hj
      · intro x hx
        change out x = μ x
        unfold Outside at hx
        rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at hx
        exact (hKeep x (by unfold Outside; omega)).trans (hFrame x (by unfold Outside; omega))
    · light_side
    · light_time
  · intro loc mem hm
    exact Ends.setTo 0 ⟨hm.1,hm.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left a (show 1+(b*(19*len+75)+45)+7 ≤ b*(19*len+75)+60 by omega)
    omega
  · light_time


/-- A prefix address table at one tensor depth. -/
def SelectorTensorMapPrefix (a b depth stride src table : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ word : Fin depth → Fin (a*b),
    mem (table+(finFunctionFinEquiv word).val) =
      ((src+selectorTensorStageOffset stride word+1 : ℕ) : ℤ)

theorem selectorTensorMapExtend_meets {lim : Limits} {P : Program}
    {d entry pRow pCopy a b depth stride src table : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hStride : b^(depth+1) ≤ stride)
    (hread : SelectorTensorMapPrefix a b depth stride src table μ)
    (hSpace : table+(a*b)^(depth+1) ≤ lim.space)
    (hSource : src+a^(depth+1)*stride ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [a,b,(a*b)^depth,table,a^depth*stride,b^depth] μ
      (selectorTensorMapStageTime a b ((a*b)^depth)) fun _ out =>
      SelectorTensorMapPrefix a b (depth+1) stride src table out ∧
      SameOutside μ out table ((a*b)^(depth+1)) := by
  let f (j : ℕ) : ℕ := if hj : j < (a*b)^depth then
    src+selectorTensorStageOffset stride (finFunctionFinEquiv.symm ⟨j,hj⟩)+1 else 0
  have hab := Nat.mul_pos ha hb
  have hLen : 0 < (a*b)^depth := pow_pos hab _
  have hRowWord : ((a^depth*stride : ℕ) : ℤ) ≤ lim.word := by
    have hPow := Nat.pow_le_pow_right ha (Nat.le_succ depth)
    have h : a^depth*stride ≤ a^(depth+1)*stride := Nat.mul_le_mul_right stride hPow
    omega
  have hColWord : ((b^depth : ℕ) : ℤ) ≤ lim.word := by
    have hPow : b^depth ≤ b^(depth+1) := Nat.pow_le_pow_right hb (Nat.le_succ depth)
    have ha' : 0 < a^(depth+1) := pow_pos ha _
    have := Nat.le_mul_of_pos_left stride ha'
    omega
  have hF (j : ℕ) (hj : j < (a*b)^depth) :
      f j = src+selectorTensorStageOffset stride
        (finFunctionFinEquiv.symm ⟨j,hj⟩ : Fin depth → Fin (a*b))+1 := by simp [f,hj]
  have hRead (j : ℕ) (hj : j < (a*b)^depth) : μ (table+j) = (f j : ℤ) := by
    rw [hF j hj]
    exact_mod_cast (by
      have h := hread (finFunctionFinEquiv.symm ⟨j,hj⟩)
      rw [Equiv.apply_symm_apply] at h
      exact h)
  have hFit (r : ℕ) (hr : r < a) (c : ℕ) (hc : c < b) (j : ℕ) (hj : j < (a*b)^depth) :
      (f j : ℤ)+r*(a^depth*stride)+c*b^depth ≤ lim.word := by
    rw [hF j hj]
    let word := finFunctionFinEquiv.symm ⟨j,hj⟩
    have ht := selectorTensorStageOffset_lt hStride
      (Fin.snoc (α := fun _ => Fin (a*b)) word (finProdFinEquiv (⟨r,hr⟩,⟨c,hc⟩)))
    rw [selectorTensorStageOffset_snoc] at ht
    change selectorTensorStageOffset stride word+r*(a^depth*stride)+c*b^depth < a^(depth+1)*stride at ht
    have hv : ((src + (selectorTensorStageOffset stride word+r*(a^depth*stride)+c*b^depth) + 1 : ℕ) : ℤ)
        ≤ lim.word := by omega
    push_cast at hv ⊢
    dsimp only [word] at hv
    linarith
  have hspace' : table+a*b*(a*b)^depth ≤ lim.space := by
    simpa only [pow_succ'] using hSpace
  refine (selectorTensorMapStage_meets f hentry hrow hcopy ha hb hLen hRead hFit
    hRowWord hColWord hspace' hw hdepth).mono le_rfl ?_
  rintro _ out ⟨hvalues,hframe⟩
  refine ⟨?_,by simpa only [pow_succ'] using hframe⟩
  intro word
  let prefixWord := Fin.init word
  let pair := finProdFinEquiv.symm (word (Fin.last depth))
  have hword : Fin.snoc (α := fun _ => Fin (a*b)) prefixWord (finProdFinEquiv pair) = word := by
    simp only [pair,Equiv.apply_symm_apply,prefixWord,Fin.snoc_init_self]
  have hrank := selectorTensorRank_snoc prefixWord (finProdFinEquiv pair)
  rw [hword] at hrank
  have hp : (finProdFinEquiv pair).val = pair.1.val*b+pair.2.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hp,Nat.add_comm ((finFunctionFinEquiv prefixWord).val)] at hrank
  have hOffset := selectorTensorStageOffset_snoc stride prefixWord pair.1 pair.2
  rw [hword] at hOffset
  have hval := hvalues pair.1.val pair.1.isLt pair.2.val pair.2.isLt
    (finFunctionFinEquiv prefixWord).val (finFunctionFinEquiv prefixWord).isLt
  rw [hF _ (finFunctionFinEquiv prefixWord).isLt] at hval
  have hpref : (⟨(finFunctionFinEquiv prefixWord).val,(finFunctionFinEquiv prefixWord).isLt⟩ :
      Fin ((a*b)^depth)) = finFunctionFinEquiv prefixWord := rfl
  rw [hpref,Equiv.symm_apply_apply] at hval
  rw [hrank,hval,hOffset]
  push_cast
  ring


private def selectorTensorMapStep (pStage : ℕ) : Stmt :=
  .call pStage [v 1,v 2,v 6,v 5,v 7,v 8] 10 ;;
  .set 6 (v 6 *' (v 1 *' v 2)) ;;
  .set 7 (v 7 *' v 1) ;;
  .set 8 (v 8 *' v 2)

/-- Generate every positive source address at runtime. Arguments are depth,
row radix, column radix, final row stride, source base and map base. -/
def selectorTensorMapGenerateBody (pStage : ℕ) : Stmt :=
  .store (v 5) (v 4 +' k 1) ;;
  .set 6 (k 1) ;;
  .set 7 (v 3) ;;
  .set 8 (k 1) ;;
  .for 9 (v 0) (selectorTensorMapStep pStage) ;;
  .set 0 (k 0)

def selectorTensorMapGenerateTime (a b n : ℕ) : ℕ :=
  n*(selectorTensorMapStageTime a b ((a*b)^n)+85)+50

set_option maxHeartbeats 1200000 in
theorem selectorTensorMapGenerate_meets {lim : Limits} {P : Program}
    {d entry pStage pRow pCopy a b n src table : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (_hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space)
    (hSrc : src+(a*b)^n ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table] μ (selectorTensorMapGenerateTime a b n) fun _ out =>
      (∀ j < (a*b)^n, out (table+j) = (selectorTensorOperandSource a b n src j : ℤ)) ∧
      SameOutside μ out table ((a*b)^n) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapGenerateBody
  let stride := b^n
  let count := (a*b)^n
  let args : List ℤ := [n,a,b,stride,src,table]
  let tMax := selectorTensorMapStageTime a b count
  let S (idx level : ℕ) (ret : ℤ) (mem : ℕ → ℤ) : State :=
    ⟨frame (args ++ ([((a*b)^level : ℕ), (a^level*stride : ℕ), (b^level : ℕ), idx,ret] : List ℤ)),mem⟩
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ ret mem, σ = S j j ret mem ∧ SelectorTensorMapPrefix a b j stride src table mem ∧
      SameOutside μ mem table ((a*b)^j)
  have hCount : 0 < count := pow_pos (Nat.mul_pos ha hb) _
  have hStride : 0 < stride := pow_pos hb _
  have hSizes (j : ℕ) (hj : j ≤ n) :
      (a*b)^j ≤ count ∧ a^j*stride ≤ count ∧ b^j ≤ stride := by
    refine ⟨Nat.pow_le_pow_right (Nat.mul_pos ha hb) hj,?_,Nat.pow_le_pow_right hb hj⟩
    have h := Nat.mul_le_mul_right stride (Nat.pow_le_pow_right ha hj)
    simpa only [count,stride,mul_pow] using h
  have hStrideSize : stride ≤ count := by simpa only [pow_zero,one_mul] using (hSizes 0 (by omega)).2.1
  let mem0 := Function.update μ table ((src+1 : ℕ) : ℤ)
  have hPrefix0 : SelectorTensorMapPrefix a b 0 stride src table mem0 := by
    intro word
    simp [selectorTensorStageOffset,mem0]
  have hTime (j : ℕ) (hj : j ≤ n) : selectorTensorMapStageTime a b ((a*b)^j) ≤ tMax := by
    have hs := (hSizes j hj).1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.add_le_add_right
      (Nat.mul_le_mul_left b (Nat.add_le_add_right (Nat.mul_le_mul_left 19 hs) 75)) 60)) 20
  have hFrame0 : SameOutside μ mem0 table ((a*b)^0) := by
    intro x hx
    unfold Outside at hx
    exact Function.update_of_ne (by simp at hx; omega) ..
  have hOne : 1 ≤ lim.word := by omega
  refine Ends.storeToThen table ((src+1 : ℕ) : ℤ) ?_ ?_ ?_
  · refine Ends.setToThen 1 ?_ ?_ ?_
    · refine Ends.setToThen (stride : ℤ) ?_ ?_ ?_
      · refine Ends.setToThen 1 ?_ ?_ ?_
        · refine Ends.next (n*(tMax+85)+6) (Ends.for Inv n (tMax+65) ?_ ?_ ?_ ?_ hN ?_) ?_
          · refine ⟨0,mem0,?_,hPrefix0,hFrame0⟩
            simp only [S,args,pow_zero,one_mul,update_frame_setLocal,Nat.cast_one,Nat.cast_zero]
            congr 1
            exact (frame_append_zeros [n,a,b,stride,src,table,1,stride,1,0] 1).symm
          · intro j σ hj _ hInv
            obtain ⟨ret,mem,rfl,hPrefix,hKeep⟩ := hInv
            have hs := hSizes j (by omega)
            have hs' := hSizes (j+1) (by omega)
            have ht := hTime j (by omega)
            have hSizeWord : (count : ℤ) ≤ lim.word := by omega
            have hCWord : (b : ℤ)^j*b ≤ lim.word := by
              rw [← pow_succ]
              have hh : ((b^(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hCN : (0 : ℤ) ≤ (b : ℤ)^j*b := by positivity
            have hRW : (a : ℤ)*((a : ℤ)^j*stride) ≤ lim.word := by
              rw [← mul_assoc,mul_comm (a : ℤ),← pow_succ]
              have hh : ((a^(j+1)*stride : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hRN : (0 : ℤ) ≤ (a : ℤ)*((a : ℤ)^j*stride) := by positivity
            have hLW : ((a : ℤ)*b)^j*((a : ℤ)*b) ≤ lim.word := by
              rw [← pow_succ]
              have hh : (((a*b)^(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hLN : (0 : ℤ) ≤ ((a : ℤ)*b)^j*((a : ℤ)*b) := by positivity
            have hstageResult := selectorTensorMapExtend_meets (src := src) (μ := mem) hstage hrow hcopy
              ha hb hs'.2.2 hPrefix (by omega) (by omega) hw (by omega)
            unfold selectorTensorMapStep
            refine Ends.callToThen hstageResult ?_ ?_ (by omega) ?_
            · rintro r out ⟨hNext,hFrame⟩
              refine Ends.setToThen (((a*b)^(j+1) : ℕ) : ℤ) ?_ ?_ ?_
              · refine Ends.setToThen ((a^(j+1)*stride : ℕ) : ℤ) ?_ ?_ ?_
                · refine Ends.setTo ((b^(j+1) : ℕ) : ℤ) ?_ ?_ ?_
                  · refine ⟨?_,r,out,?_,hNext,?_⟩
                    · simp [args,setLocal]
                    · simp only [S,args,update_frame_setLocal,Nat.cast_succ]
                      rfl
                    · intro x hx
                      have hPow : (a*b)^j ≤ (a*b)^(j+1) :=
                        Nat.pow_le_pow_right (Nat.mul_pos ha hb) (Nat.le_succ j)
                      exact (hFrame x hx).trans (hKeep x (by unfold Outside at hx ⊢; omega))
                  · light_side [S,args,pow_succ,Nat.cast_mul]
                  · light_time
                · light_side [S,args,pow_succ,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm]
                · light_time
              · light_side [S,args,pow_succ,Nat.cast_mul,mul_assoc]
              · light_time
            · light_side [S,args]
            · light_time
          · intro σ _ hInv
            obtain ⟨ret,mem,rfl,hPrefix,hKeep⟩ := hInv
            refine Ends.setVal 0 ?_ (by light_side) (by light_time [selectorTensorMapGenerateTime,tMax,count])
            refine ⟨?_,hKeep⟩
            intro j hj
            let word := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((a*b)^n))
            have h := hPrefix word
            rw [show finFunctionFinEquiv word = ⟨j,hj⟩ by exact Equiv.apply_symm_apply _ _] at h
            simpa only [S,selectorTensorOperandSource,dif_pos hj,selectorTensorStageOffset,
              selectorTensorRowMajor,stride] using h
          · intro j σ hj _ hInv
            obtain ⟨ret,mem,rfl,_,_⟩ := hInv
            light_side [S,args]
          · simp only [Expr.cost]
            have h := Nat.mul_le_mul_left n (show 1+(tMax+65)+7 ≤ tMax+85 by omega)
            omega
          · light_time [selectorTensorMapGenerateTime,tMax,count]
        · light_side
        · light_time [selectorTensorMapGenerateTime,tMax,count]
      · light_side [stride]
      · light_time [selectorTensorMapGenerateTime,tMax,count]
    · light_side
    · light_time [selectorTensorMapGenerateTime,tMax,count]
  · light_side
  · light_time [selectorTensorMapGenerateTime,tMax,count]


/-- Generate the source map, then copy the operand to the tile arena. The
last two arguments are the padded entry count and the arena operand base. -/
def selectorGenerateAndPackTensorOperandBody (pGenerate pPack : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pPack [v 6,v 5,v 7] 0

theorem selectorGenerateAndPackTensorOperand_meets {lim : Limits} {P : Program}
    {d entry pGenerate pStage pRow pCopy pPack a b n src table dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+3 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table,(a*b)^n,dst] μ
      (selectorTensorMapGenerateTime a b n+45*((a*b)^n)+90) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        μ (src+selectorTensorRowMajor word)) ∧
      (∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  apply Meets.of_body hentry
  unfold selectorGenerateAndPackTensorOperandBody
  let count := (a*b)^n
  have hStride : b^n ≤ count := by
    rw [show count = a^n*b^n by simp [count,mul_pow]]
    exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  have hcount : 0 < count := pow_pos (Nat.mul_pos ha hb) _
  refine Ends.callToThen (selectorTensorMapGenerate_meets hgenerate hstage hrow hcopy ha hb hN hA hB
    hMul hTable hSrc hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hMap,hFrame⟩
    have hKeepSrc (j : ℕ) (hj : j < count) : mem (src+j) = μ (src+j) := by
      apply hFrame
      unfold Outside
      unfold Apart at hSrcMap
      omega
    refine Ends.callTo (selectorPackTensorOperand_meets hpack hMap
      (fun j hj => by rw [hKeepSrc j hj]; exact hWord j hj)
      hTable hSrc hDst hDstMap hDstSrc hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hValues,hKeep⟩
      exact ⟨fun word => (hValues word).trans (hKeepSrc _ (selectorTensorRowMajor_lt word)),
        fun z hz ht => (hKeep z ht).trans (hFrame z hz)⟩
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorDescendantGain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Filter

/-- The number of locators in one full private-letter band. -/
def selectorPrivateBandWidth (sites privateCount : ℕ) : ℕ :=
  sites.choose privateCount * 4^(sites-privateCount)

noncomputable def selectorPrivateBandEntropy (sites privateCount : ℕ) : ℝ :=
  selectionEntropy sites privateCount + ((sites-privateCount : ℕ) : ℝ)*Real.log 4

theorem selectorPrivateBandWidth_log_lower {L M : ℕ} (hM : M ≤ L) :
    selectorPrivateBandEntropy L M-Real.log ((L : ℝ)+1) ≤
      Real.log (selectorPrivateBandWidth L M : ℝ) := by
  have hp : (0 : ℝ) < L.choose M := by exact_mod_cast Nat.choose_pos hM
  unfold selectorPrivateBandWidth selectorPrivateBandEntropy
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul hp.ne' (by positivity),Real.log_pow]
  have h := (log_choose_entropy_bounds L M hM).1
  change selectionEntropy L M-Real.log ((L : ℝ)+1) ≤ _ at h
  linarith

/-- The single global cap costs one weighted binomial tail. Relative to
a pair of full bands, the only finite counting loss is the explicit
polynomial factor. Local caps can only reduce this number of bases. -/
theorem selectorDescendantInventory_le {L M p : ℕ} (hM : M ≤ L) (hp : 5*p ≤ 2*L+1) :
    let S := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
    let B := (selectorPrivateBandWidth L M : ℝ)
    (S : ℝ) ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*
      Real.exp (selectorPrivateBandEntropy (2*L) p-2*selectorPrivateBandEntropy L M) := by
  intro S B
  have hS : 0 < S := by
    have hpNat : p ≤ 2*L := by omega
    have h := alignedGlobalMaskBlocks_ge_cutoff (I := Fin (2*L)) p
    simp only [Fintype.card_fin] at h
    exact (Nat.mul_pos (Nat.choose_pos hpNat) (by positivity)).trans_le h
  have hB : 0 < B := by
    unfold B selectorPrivateBandWidth
    have hchoose : 0 < L.choose M := Nat.choose_pos hM
    positivity
  have hLogS := (alignedGlobalMaskBlocks_log_bounds (I := Fin (2*L)) p
    (by simpa only [Fintype.card_fin] using hp)).2
  simp only [Fintype.card_fin] at hLogS
  change Real.log (S : ℝ) ≤ selectorPrivateBandEntropy (2*L) p + Real.log ((p : ℝ)+1) at hLogS
  have hBLower := selectorPrivateBandWidth_log_lower hM
  change selectorPrivateBandEntropy L M-Real.log ((L : ℝ)+1) ≤ Real.log B at hBLower
  apply (Real.log_le_log_iff (by positivity : 0 < (S : ℝ)) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith

private theorem selectorSelectionEntropy_to_binomial {n k : ℕ} (hk : k ≤ n) :
    selectionEntropy n k = binomialEntropy n k*Real.log 2 := by
  rw [binomialEntropy_mul_log,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  simp [selectionEntropy,Nat.cast_sub hk]

private theorem selectorBinomialEntropy_scale (s n k : ℝ) (hs : 0 < s) :
    binomialEntropy (s*n) (s*k) = s*binomialEntropy n k := by
  have h : (s*k)/(s*n) = k/n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · field_simp
  unfold binomialEntropy
  rw [h]
  ring

private theorem selectorPrimeGain_entropy_difference (c v : ℝ) :
    binomialEntropy c (1-v)-binomialEntropy c 1+2*v = -PriceTreeReplay.realPrimeGain c v := by
  rw [binomialEntropy_mul_log,binomialEntropy_mul_log,PriceTreeReplay.realPrimeGain]
  rw [show c-(1-v) = c-1+v by ring,Real.log_one,mul_zero,sub_zero]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']
  ring

/-- The effective aspect and cutoff are computed from the actual integer
band dimensions. The exponent identity requires no rounding hypothesis. -/
theorem selectorDescendantGain_entropy {L M p : ℕ} (hm : 0 < M)
    (hM : M ≤ L) (hp : p ≤ 2*L) :
    let c := (L : ℝ)/M
    let v := 1-(p : ℝ)/(2*M)
    selectorPrivateBandEntropy (2*L) p-2*selectorPrivateBandEntropy L M =
      -((M : ℝ)*Real.log 4)*PriceTreeReplay.realPrimeGain c v := by
  intro c v
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  have hL : (M : ℝ)*c = L := by dsimp [c]; field_simp [hm'.ne']
  have hLL : (2*(M : ℝ))*c = ((2*L : ℕ) : ℝ) := by
    push_cast
    rw [mul_assoc,hL]
  have hp' : (2*(M : ℝ))*(1-v) = p := by
    dsimp [v]
    rw [show 1-(1-(p : ℝ)/(2*M)) = (p : ℝ)/(2*M) by ring]
    field_simp [hm'.ne']
  have hBand := selectorBinomialEntropy_scale M c 1 hm'
  rw [hL,mul_one] at hBand
  have hCap := selectorBinomialEntropy_scale (2*M) c (1-v) (by positivity)
  rw [hLL,hp'] at hCap
  have hWide : (2*(M : ℝ))*v = 2*M-p := by linarith only [hp']
  have hlog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hDiff := selectorPrimeGain_entropy_difference c v
  unfold selectorPrivateBandEntropy
  rw [selectorSelectionEntropy_to_binomial hp,selectorSelectionEntropy_to_binomial hM,hBand,hCap,
    Nat.cast_sub hp,Nat.cast_sub hM]
  push_cast
  calc
    _ = (2*(M : ℝ))*Real.log 2*(binomialEntropy c (1-v)-binomialEntropy c 1+2*v) := by
      rw [hlog]
      linear_combination -2*Real.log 2*hWide
    _ = _ := by rw [hDiff,hlog]; ring

/-- A finite descendant-to-band ratio at the effective, rounded aspect.
The slack needed to replace this gain by the saved rational-grid gain
is isolated from the exact count. -/
theorem selectorDescendantInventory_gain_le {L M p : ℕ} (hm : 0 < M)
    (hM : M ≤ L) (hp : 5*p ≤ 2*L+1) :
    let c := (L : ℝ)/M
    let v := 1-(p : ℝ)/(2*M)
    let S := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
    let B := (selectorPrivateBandWidth L M : ℝ)
    (S : ℝ) ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*
      ((4 : ℝ)^M)^(-PriceTreeReplay.realPrimeGain c v) := by
  intro c v S B
  have h := selectorDescendantInventory_le hM hp
  rw [selectorDescendantGain_entropy hm hM (by omega)] at h
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
  rw [show (M : ℝ)*Real.log 4*(-PriceTreeReplay.realPrimeGain c v) =
    -((M : ℝ)*Real.log 4)*PriceTreeReplay.realPrimeGain c v by ring]
  exact h

/-- The explicit counting prefactor from the finite descendant ratio
uses arbitrarily small positive logarithmic slack in the local volume. -/
theorem selectorDescendantPrefactor_le_rpow (aspect δ : ℝ) (hAspect : 0 ≤ aspect)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ L p : ℕ,
      (L : ℝ) ≤ aspect*M+1 → p ≤ 2*M →
      ((p : ℝ)+1)*((L : ℝ)+1)^2 ≤ C*((4 : ℝ)^M)^δ := by
  let C := 3*(aspect+2)^2/(Real.log 4)^3
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 hδ).eventuallyLE
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually hlog
  refine ⟨C,hC,?_⟩
  filter_upwards [hpow,eventually_ge_atTop (1 : ℕ)] with M hlogM hM
  intro L p hL hp
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpR : (p : ℝ) ≤ 2*M := by exact_mod_cast hp
  have hLP : (L : ℝ)+1 ≤ (aspect+2)*M := by
    linarith only [hL,hM']
  have hSmall : (Real.log ((4 : ℝ)^M))^3 ≤ ((4 : ℝ)^M)^δ := by
    apply (le_abs_self _).trans
    have he : (Real.log ((4 : ℝ)^M))^(3 : ℝ) =
      (Real.log ((4 : ℝ)^M))^(3 : ℕ) := Real.rpow_natCast _ 3
    have hz : 0 ≤ ((4 : ℝ)^M)^δ := by positivity
    simpa only [he,Real.norm_eq_abs,abs_of_nonneg hz] using hlogM
  calc
    _ ≤ (3*(M : ℝ))*(((aspect+2)*M)^2) := by gcongr; linarith only [hpR,hM']
    _ = C*(Real.log ((4 : ℝ)^M))^3 := by
      rw [Real.log_pow]
      unfold C
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hSmall hC

/-- Combine the exact finite count and its polynomial loss. This
accepts any certified lower bound for the effective gain. -/
theorem selectorDescendantInventory_eventual_le (aspect δ gain : ℝ) (hAspect : 0 ≤ aspect)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ L p : ℕ,
      M ≤ L → (L : ℝ) ≤ aspect*M+1 → p ≤ 2*M → 5*p ≤ 2*L+1 →
      gain ≤ PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M)) →
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-gain) := by
  obtain ⟨C,hC,hPrefactor⟩ := selectorDescendantPrefactor_le_rpow aspect δ hAspect hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hPrefactor,eventually_ge_atTop (1 : ℕ)] with M hPrefactor hM
  intro L p hLM hL hp hCap hGain S B
  let D := (4 : ℝ)^M
  let effective := PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M))
  have hD : 1 ≤ D := by unfold D; exact one_le_pow₀ (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  calc
    _ ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*D^(-effective) :=
      selectorDescendantInventory_gain_le (by omega : 0 < M) hLM hCap
    _ ≤ (C*D^δ)*B^2*D^(-gain) := by
      apply mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hD (neg_le_neg hGain))
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (hPrefactor L p hL hp) (by positivity)
    _ = _ := by rw [Real.rpow_sub hDpos]; rw [div_eq_mul_inv,← Real.rpow_neg hDpos.le]; ring

end APSPResearch

end

/-! ### merged from `LowWindowSelector` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Ordinary forms in a window use one of two nonrare letters and can
also use the rare letter, with a sign determined by the pair. -/
def ordinaryPairForm {R : Type*} [Ring R] (pair active : Bool)
    (read : Option Bool → R) : R :=
  read (some pair) + if active then (if pair then -1 else 1) * read none else 0

/-- Normal ordinary forms have the pair-bit pattern on their three
relevant raw letters. -/
theorem alignedNormalForm_ordinaryPairForm {R : Type*} [Ring R]
    (i j : Bool) (read : Fin 4 → R) :
    alignedNormalForm (some (i,j)) read =
      ordinaryPairForm i (!j) (fun
        | some false => read 0
        | some true => read 1
        | none => read 3) := by
  cases i <;> cases j <;> simp [alignedNormalForm, ordinaryPairForm, sub_eq_add_neg]

/-- The opposite-axis integer forward map and the permuted requested
key give the same pair-bit pattern as the normal forms. -/
theorem alignedOppositeForm_ordinaryPairForm {R : Type*} [Ring R]
    (i j : Bool) (read : Fin 3 → R) :
    alignedOppositeForm (some (i,j)) read =
      ordinaryPairForm j i (fun
        | some false => read 0 + read 1
        | some true => read 0 - read 1
        | none => -read 2) := by
  cases i <;> cases j <;> simp [alignedOppositeForm, ordinaryPairForm, sub_eq_add_neg]

/-- Coefficient of one raw letter in the pair form. -/
def lowWindowRawWeight {R : Type*} [Ring R] (pair active : Bool) :
    Option Bool → R
  | some b => if b = pair then 1 else 0
  | none => if active then (if pair then -1 else 1) else 0

theorem ordinaryPairForm_sum {R : Type*} [Ring R] (pair active : Bool)
    (read : Option Bool → R) :
    ordinaryPairForm pair active read =
      ∑ w, lowWindowRawWeight pair active w * read w := by
  cases pair <;> cases active <;>
    simp [ordinaryPairForm, lowWindowRawWeight, Fintype.sum_option, add_comm]

/-- The normal forward basis reads raw letters zero, one, and three. -/
def lowWindowNormalBasis {R : Type*} [Ring R] (label : Option Bool) (a : Fin 4) : R :=
  if a = (match label with | some false => 0 | some true => 1 | none => 3) then 1 else 0

/-- The opposite forward basis takes the sum and difference of the two
common letters and negates the rare letter. -/
def lowWindowOppositeBasis {R : Type*} [Ring R] (label : Option Bool) (a : Fin 3) : R :=
  match label with
  | some false => (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0)
  | some true => (if a = 0 then 1 else 0) - (if a = 1 then 1 else 0)
  | none => if a = 2 then -1 else 0

@[simp] theorem lowWindowNormalBasis_none {R : Type*} [Ring R] (a : Fin 4) (h : a ≠ 3) :
    lowWindowNormalBasis (R := R) none a = 0 := by
  simp [lowWindowNormalBasis, h]

@[simp] theorem lowWindowOppositeBasis_none {R : Type*} [Ring R] (a : Fin 3) (h : a ≠ 2) :
    lowWindowOppositeBasis (R := R) none a = 0 := by
  simp [lowWindowOppositeBasis, h]

theorem ordinaryPairForm_normalBasis {R : Type*} [Ring R] (i j : Bool) (a : Fin 4) :
    ordinaryPairForm i (!j) (fun label => lowWindowNormalBasis (R := R) label a) =
      alignedNormalForm (some (i,j)) (fun b => if b = a then 1 else 0) := by
  rw [alignedNormalForm_ordinaryPairForm]
  cases i <;> cases j <;> simp [ordinaryPairForm, lowWindowNormalBasis, eq_comm]

theorem ordinaryPairForm_oppositeBasis {R : Type*} [Ring R] (i j : Bool) (a : Fin 3) :
    ordinaryPairForm j i (fun label => lowWindowOppositeBasis (R := R) label a) =
      alignedOppositeForm (some (i,j)) (fun b => if b = a then 1 else 0) := by
  rw [alignedOppositeForm_ordinaryPairForm]
  cases i <;> cases j <;> by_cases h : a = 2 <;> simp [ordinaryPairForm, lowWindowOppositeBasis, eq_comm, h]

/-- A window word is determined by its rare positions and its group's
chosen nonrare letter at every other position. -/
def lowWindowWord {I : Type*} [DecidableEq I] (pair : I → Bool)
    (rare : Finset I) : I → Option Bool :=
  fun i => if i ∈ rare then none else some (pair i)

def lowWindowRareSites {I : Type*} [Fintype I] (word : I → Option Bool) : Finset I :=
  Finset.univ.filter (fun i => word i = none)

@[simp] theorem lowWindowRareSites_word {I : Type*} [Fintype I] [DecidableEq I]
    (pair : I → Bool) (rare : Finset I) :
    lowWindowRareSites (lowWindowWord pair rare) = rare := by
  ext i
  by_cases hi : i ∈ rare <;> simp [lowWindowRareSites, lowWindowWord, hi]

/-- Only rare sets within the cap occupy stored coordinates. -/
abbrev LowWindowCoordinate (I : Type*) (cap : ℕ) :=
  {J : Finset I // J.card ≤ cap}

def lowWindowStoredVector {I R : Type*} [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (root : (I → Option Bool) → R) :
    LowWindowCoordinate I cap → R :=
  fun J => (∏ i ∈ J.val, if pair i then (-1 : R) else 1) * root (lowWindowWord pair J.val)

def lowWindowSelectorRow {I R : Type*} [DecidableEq I] [Zero R] [One R]
    (cap : ℕ) (active : Finset I) : LowWindowCoordinate I cap → R :=
  fun J => if J.val ⊆ active then 1 else 0

private theorem lowWindowWeight_word {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (pair : I → Bool) (active J : Finset I) :
    (∏ i, (lowWindowRawWeight (pair i) (decide (i ∈ active)) (lowWindowWord pair J i) : R)) =
      if J ⊆ active then (∏ i ∈ J, if pair i then (-1 : R) else 1) else 0 := by
  by_cases h : J ⊆ active
  · rw [if_pos h]
    have he (i : I) : (lowWindowRawWeight (pair i) (decide (i ∈ active))
        (lowWindowWord pair J i) : R) =
          if i ∈ J then (if pair i then (-1 : R) else 1) else 1 := by
      by_cases hi : i ∈ J
      · simp [lowWindowRawWeight, lowWindowWord, hi, h hi]
      · simp [lowWindowRawWeight, lowWindowWord, hi]
    simp only [he, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const_one, mul_one]
  · obtain ⟨i, hi, hia⟩ := Finset.not_subset.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [lowWindowRawWeight, lowWindowWord, hi, hia]

/-- A request recovers its capped window contraction by the common
subset-indicator row on the stored vector. -/
theorem lowWindowSelectorRow_correct {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Finset I) (root : (I → Option Bool) → R)
    (hcap : ∀ word, cap < (lowWindowRareSites word).card → root word = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J * lowWindowStoredVector cap pair root J) =
      ∑ word, (∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active)) (word i)) * root word := by
  classical
  let f (J : LowWindowCoordinate I cap) := lowWindowWord pair J.val
  have hf : Function.Injective f := by
    intro J K h
    apply Subtype.ext
    simpa only [f, lowWindowRareSites_word] using congrArg lowWindowRareSites h
  apply Fintype.sum_of_injective f hf
  · intro w hw
    by_cases hc : (lowWindowRareSites w).card ≤ cap
    · by_contra hz
      apply hw
      refine ⟨⟨lowWindowRareSites w,hc⟩, ?_⟩
      funext i
      cases hi : w i with
      | none => simp [f, lowWindowWord, lowWindowRareSites, hi]
      | some b =>
        have hb : b = pair i := by
          by_contra hb
          have hprod : (∏ j, (lowWindowRawWeight (pair j) (decide (j ∈ active)) (w j) : R)) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [lowWindowRawWeight, hi, hb]
          exact hz (by simp [hprod])
        simp [f, lowWindowWord, lowWindowRareSites, hi, hb]
    · simp [hcap w (lt_of_not_ge hc)]
  · intro J
    rw [show f J = lowWindowWord pair J.val from rfl, lowWindowWeight_word]
    by_cases h : J.val ⊆ active <;>
      simp [lowWindowSelectorRow, lowWindowStoredVector, h]

/-- One subset-indicator matrix evaluates the window coefficients for
all jobs, with each job providing its own stored data column. -/
theorem lowWindowSelectorMatrix_correct {I Q J R : Type*}
    [Fintype I] [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Q → Finset I)
    (root : J → (I → Option Bool) → R)
    (hcap : ∀ job word, cap < (lowWindowRareSites word).card → root job word = 0)
    (query : Q) (job : J) :
    let selector : Matrix Q (LowWindowCoordinate I cap) R :=
      fun q => lowWindowSelectorRow cap (active q)
    let stored : Matrix (LowWindowCoordinate I cap) J R :=
      fun s b => lowWindowStoredVector cap pair (root b) s
    (selector * stored) query job =
      ∑ word, (∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active query)) (word i)) * root job word := by
  exact lowWindowSelectorRow_correct cap pair (active query) (root job) (hcap job)

/-- The window length and rare cap determine the exact stored-vector size. -/
theorem lowWindowCoordinate_card {I : Type*} [Fintype I] [DecidableEq I] (cap : ℕ) :
    Fintype.card (LowWindowCoordinate I cap) =
      ∑ n ∈ Finset.range (cap+1), (Fintype.card I).choose n := by
  unfold LowWindowCoordinate
  rw [Fintype.card_subtype]
  let allowed : Finset (Finset I) := Finset.univ.filter (fun J => J.card ≤ cap)
  have hmap : Set.MapsTo Finset.card (allowed : Set (Finset I)) (Finset.range (cap+1) : Set ℕ) := by
    intro J hJ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hJ).2)
  rw [show ((Finset.univ : Finset (Finset I)).filter (fun J => J.card ≤ cap)) = allowed from rfl,
    Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro n hn
  have hle : n ≤ cap := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hfilter : allowed.filter (fun J => J.card = n) = (Finset.univ : Finset I).powersetCard n := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
    ext J
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hJ => hJ ▸ hle
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ]

/-- All outside forms can be applied independently before the stored
window vector is filled. -/
def lowWindowOutsideValues {I O R : Type*} [Fintype O] [DecidableEq O] [CommRing R]
    (pair : O → Bool) (active : Finset O)
    (root : (I → Option Bool) → (O → Option Bool) → R) (word : I → Option Bool) : R :=
  ∑ outside, (∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active)) (outside i)) *
    root word outside

/-- Applying the outside forms first and reading the stored window
vector recovers the complete ordinary contraction. -/
theorem lowWindowOutsideSelector_correct {I O R : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Finset I)
    (outsidePair : O → Bool) (outsideActive : Finset O)
    (root : (I → Option Bool) → (O → Option Bool) → R)
    (hcap : ∀ word, cap < (lowWindowRareSites word).card → ∀ outside, root word outside = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowOutsideValues outsidePair outsideActive root) J) =
      ∑ word, ∑ outside,
        ((∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active)) (word i)) *
         (∏ i, lowWindowRawWeight (outsidePair i) (decide (i ∈ outsideActive)) (outside i))) *
          root word outside := by
  have hz (word : I → Option Bool) (h : cap < (lowWindowRareSites word).card) :
      lowWindowOutsideValues outsidePair outsideActive root word = 0 := by
    simp only [lowWindowOutsideValues, hcap word h, mul_zero, Finset.sum_const_zero]
  rw [lowWindowSelectorRow_correct _ _ _ _ hz]
  simp only [lowWindowOutsideValues, Finset.mul_sum, mul_assoc]

/-- Apply the ordinary-letter forward maps to a coupled raw input array.
The forward maps may differ across sites, including between normal and
opposite axes. -/
def lowWindowForward {I R : Type*} {A : I → Type*} [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I]
    [CommRing R] (basis : (i : I) → Option Bool → A i → R) (raw : ((i : I) → A i) → R)
    (word : I → Option Bool) : R :=
  ∑ letters, (∏ i, basis i (word i) (letters i)) * raw letters

open Classical in
/-- Forward maps preserve the cap if their rare output can only read
rare input letters at the same site. -/
theorem lowWindowForward_support {I R : Type*} {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I] [CommRing R]
    (cap : ℕ) (basis : (i : I) → Option Bool → A i → R)
    (raw : ((i : I) → A i) → R) (rare : (i : I) → A i → Prop)
    [∀ i, DecidablePred (rare i)]
    (hbasis : ∀ i a, ¬rare i a → basis i none a = 0)
    (hraw : ∀ letters, cap < (Finset.univ.filter (fun i => rare i (letters i))).card →
      raw letters = 0) (word : I → Option Bool)
    (hw : cap < (lowWindowRareSites word).card) :
    lowWindowForward basis raw word = 0 := by
  apply Finset.sum_eq_zero
  intro letters _
  by_cases h : ∀ i, word i = none → rare i (letters i)
  · have hs : lowWindowRareSites word ⊆ Finset.univ.filter (fun i => rare i (letters i)) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
    rw [hraw letters (hw.trans_le (Finset.card_le_card hs)), mul_zero]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' := Classical.not_imp.mp hi
    have hz : (∏ j, basis j (word j) (letters j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi'.1, hbasis i _ hi'.2])
    rw [hz, zero_mul]

open Classical in
/-- A selector read of the forward array recovers the original ordinary
forms applied to the coupled input, whenever the forward array has the
required rare support. -/
theorem lowWindowForwardSelector_correct {I R : Type*} {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Finset I)
    (basis : (i : I) → Option Bool → A i → R) (raw : ((i : I) → A i) → R)
    (hcap : ∀ word, cap < (lowWindowRareSites word).card →
      lowWindowForward basis raw word = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward basis raw) J) =
    ∑ letters, (∏ i, ordinaryPairForm (pair i) (decide (i ∈ active))
      (fun label => basis i label (letters i))) * raw letters := by
  rw [lowWindowSelectorRow_correct _ _ _ _ hcap]
  simp only [lowWindowForward, ordinaryPairForm_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro letters _
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro word _
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- A mixed window uses normal letters at left sites and opposite letters
at right sites. -/
abbrev LowWindowLetter {N O : Type*} (i : N ⊕ O) :=
  Fin (Sum.elim (fun _ => 4) (fun _ => 3) i)

def lowWindowMixedBasis {N O R : Type*} [Ring R] (i : N ⊕ O) :
    Option Bool → LowWindowLetter i → R :=
  match i with
  | .inl _ => lowWindowNormalBasis
  | .inr _ => lowWindowOppositeBasis

def lowWindowMixedRare {N O : Type*} (i : N ⊕ O) : LowWindowLetter i → Prop :=
  match i with
  | .inl _ => (fun a : Fin 4 => a = 3)
  | .inr _ => (fun a : Fin 3 => a = 2)

instance {N O : Type*} (i : N ⊕ O) : DecidablePred (lowWindowMixedRare i) := by
  intro a
  cases i
  · exact (inferInstance : DecidableEq (Fin 4)) a 3
  · exact (inferInstance : DecidableEq (Fin 3)) a 2

def lowWindowMixedWeight {N O R : Type*} [Ring R]
    (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : LowWindowLetter i → R :=
  match i with
  | .inl n => fun (a : Fin 4) => alignedNormalForm (some (labels (.inl n))) (fun b => if b = a then 1 else 0)
  | .inr o => fun (a : Fin 3) => alignedOppositeForm (some (labels (.inr o))) (fun b => if b = a then 1 else 0)

/-- Read a capped mixed window using its pair and activation bits. -/
def lowWindowMixedRead {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R) : R :=
    let pair := fun i => match i with | .inl _ => (labels i).1 | .inr _ => (labels i).2
    let active := Finset.univ.filter fun i =>
      (match i with | .inl _ => !(labels i).2 | .inr _ => (labels i).1) = true
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward lowWindowMixedBasis raw) J)

open Classical in
/-- The mixed window reads the actual normal and opposite kernel forms.
The rare support hypothesis is on the raw array, before its forward map. -/
theorem lowWindowMixedSelector_correct {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R)
    (hraw : ∀ letters, cap < (Finset.univ.filter (fun i => lowWindowMixedRare i (letters i))).card →
      raw letters = 0) :
    lowWindowMixedRead cap labels raw =
    ∑ letters, (∏ i, lowWindowMixedWeight labels i (letters i)) * raw letters := by
  unfold lowWindowMixedRead
  dsimp only
  rw [lowWindowForwardSelector_correct]
  · apply Finset.sum_congr rfl
    intro letters _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    cases i with
    | inl n =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_normalBasis (R := R) (labels (.inl n)).1 (labels (.inl n)).2 (letters (.inl n)))
    | inr o =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_oppositeBasis (R := R) (labels (.inr o)).1 (labels (.inr o)).2 (letters (.inr o)))
  · apply lowWindowForward_support cap lowWindowMixedBasis raw lowWindowMixedRare _ hraw
    intro i a ha
    cases i with
    | inl n => exact lowWindowNormalBasis_none a ha
    | inr o => exact lowWindowOppositeBasis_none a ha

/-- Split a word into its window and outside letters. -/
def lowWindowSplit {I : Type*} {A : I → Type*} (inside : I → Prop) [DecidablePred inside] :
    ((i : I) → A i) ≃
      (((i : {i // inside i}) → A i.val) × ((i : {i // ¬inside i}) → A i.val)) where
  toFun word := (fun i => word i.val, fun i => word i.val)
  invFun p i := if h : inside i then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩
  left_inv word := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext i
    · exact dif_pos i.property
    · exact dif_neg i.property

/-- Contract all outside factors while keeping the letters inside the
window available for forward encoding. -/
def lowWindowRestrictedRaw {I R : Type*} {A : I → Type*} [DecidableEq I] [CommRing R]
    (inside : I → Prop) [DecidablePred inside]
    [Fintype {i // ¬inside i}] [∀ i, Fintype (A i)]
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → R)
    (raw : ((i : I) → A i) → R) (word : (i : {i // inside i}) → A i.val) : R :=
  ∑ outside, (∏ i, outsideWeight i (outside i)) * raw ((lowWindowSplit inside).symm (word,outside))

open Classical in
/-- A single subwindow selector recovers the full contraction whenever
the raw array satisfies the local cap on that subwindow. -/
theorem lowWindowRestrictedSelector_correct {I R : Type*} {A : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [CommRing R]
    (inside : I → Prop) [DecidablePred inside]
    (cap : ℕ) (pair : {i // inside i} → Bool) (active : Finset {i // inside i})
    (basis : (i : {i // inside i}) → Option Bool → A i.val → R)
    (rare : (i : {i // inside i}) → A i.val → Prop) [∀ i, DecidablePred (rare i)]
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → R)
    (raw : ((i : I) → A i) → R)
    (hbasis : ∀ i x, ¬rare i x → basis i none x = 0)
    (hraw : ∀ word, cap < (Finset.univ.filter (fun i => rare i (word i))).card →
      ∀ outside, raw ((lowWindowSplit inside).symm (word,outside)) = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair
        (lowWindowForward basis (lowWindowRestrictedRaw inside outsideWeight raw)) J) =
    ∑ word : (i : I) → A i,
      ((∏ i : {i // inside i}, ordinaryPairForm (pair i) (decide (i ∈ active))
        (fun label => basis i label (word i.val))) *
       ∏ i : {i // ¬inside i}, outsideWeight i (word i.val)) * raw word := by
  have hz (word : (i : {i // inside i}) → A i.val)
      (h : cap < (Finset.univ.filter (fun i => rare i (word i))).card) :
      lowWindowRestrictedRaw inside outsideWeight raw word = 0 := by
    simp only [lowWindowRestrictedRaw, hraw word h, mul_zero, Finset.sum_const_zero]
  rw [lowWindowForwardSelector_correct cap pair active basis _ (lowWindowForward_support _ _ _
    rare hbasis hz)]
  unfold lowWindowRestrictedRaw
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (lowWindowSplit inside)
  intro word
  rw [(lowWindowSplit inside).symm_apply_apply word, mul_assoc]
  rfl

/-- The group key fixes these bits on the window. -/
def lowWindowMixedPair {N O : Type*} (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : Bool :=
  match i with
  | .inl _ => (labels i).1
  | .inr _ => (labels i).2

/-- The remaining label bits determine the subset-indicator row. -/
def lowWindowMixedActive {N O : Type*} (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : Bool :=
  match i with
  | .inl _ => !(labels i).2
  | .inr _ => (labels i).1

/-- Read the window after contracting the ordinary forms on its complement. -/
def lowWindowRestrictedMixedRead {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R) : R :=
    let pair (i : {i // inside i}) := match i.val with
      | .inl _ => (labels i.val).1
      | .inr _ => (labels i.val).2
    let active := Finset.univ.filter fun i : {i // inside i} =>
      (match i.val with | .inl _ => !(labels i.val).2 | .inr _ => (labels i.val).1) = true
    let restricted := lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight labels i.val) raw
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward (fun i => lowWindowMixedBasis i.val) restricted) J)

/-- The outside weights use the same normal and opposite forms as the
window, but are contracted before the subset-indicator read. -/
theorem lowWindowRestrictedMixed_correct {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R)
    (hraw : ∀ word : (i : {i // inside i}) → LowWindowLetter i.val,
      cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card →
      ∀ outside, raw ((lowWindowSplit inside).symm (word,outside)) = 0) :
    lowWindowRestrictedMixedRead inside cap labels raw =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i)) * raw word := by
  unfold lowWindowRestrictedMixedRead
  dsimp only
  refine (lowWindowRestrictedSelector_correct inside cap _ _
    (fun i => lowWindowMixedBasis i.val) (fun i => lowWindowMixedRare i.val)
    (fun i => lowWindowMixedWeight labels i.val) raw ?_ hraw).trans ?_
  · rintro ⟨i,hi⟩ x hx
    cases i with
    | inl n => exact lowWindowNormalBasis_none x hx
    | inr o => exact lowWindowOppositeBasis_none x hx
  · apply Finset.sum_congr rfl
    intro word _
    rw [← Fintype.prod_subtype_mul_prod_subtype inside]
    congr 2
    apply Finset.prod_congr rfl
    rintro ⟨i,hi⟩ _
    cases i with
    | inl n =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_normalBasis (R := R) (labels (.inl n)).1 (labels (.inl n)).2 (word (.inl n)))
    | inr o =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_oppositeBasis (R := R) (labels (.inr o)).1 (labels (.inr o)).2 (word (.inr o)))

/-- Requests in one mixed-window group share the stored matrix. Their
active sets select rows while the pair bits and outside labels stay fixed. -/
theorem lowWindowRestrictedMixedMatrix_read {N O Q J R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (anchor : N ⊕ O → Bool × Bool) (labels : Q → N ⊕ O → Bool × Bool)
    (raw : J → ((i : N ⊕ O) → LowWindowLetter i) → R)
    (pairFixed : ∀ q i, inside i → lowWindowMixedPair (labels q) i = lowWindowMixedPair anchor i)
    (outsideFixed : ∀ q i, ¬inside i → labels q i = anchor i)
    (q : Q) (j : J) :
    let selector : Matrix Q (LowWindowCoordinate {i // inside i} cap) R :=
      fun q => lowWindowSelectorRow cap
        (Finset.univ.filter fun i : {i // inside i} => lowWindowMixedActive (labels q) i.val = true)
    let stored : Matrix (LowWindowCoordinate {i // inside i} cap) J R :=
      fun s j => lowWindowStoredVector cap (fun i => lowWindowMixedPair anchor i.val)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight anchor i.val) (raw j))) s
    (selector * stored) q j = lowWindowRestrictedMixedRead inside cap (labels q) (raw j) := by
  have hp : (fun i : {i // inside i} => lowWindowMixedPair (labels q) i.val) =
      fun i => lowWindowMixedPair anchor i.val := funext fun i => pairFixed q i.val i.property
  have hw : (fun (i : {i // ¬inside i}) (x : LowWindowLetter i.val) =>
      lowWindowMixedWeight (R := R) (labels q) i.val x) =
      fun i x => lowWindowMixedWeight (R := R) anchor i.val x := by
    funext i x
    obtain ⟨i, hi⟩ := i
    cases i <;> simp [lowWindowMixedWeight, outsideFixed q _ hi]
  dsimp only
  unfold lowWindowRestrictedMixedRead
  dsimp only
  change (∑ s : LowWindowCoordinate {i // inside i} cap, _) =
    ∑ s : LowWindowCoordinate {i // inside i} cap,
      lowWindowSelectorRow cap (Finset.univ.filter fun i : {i // inside i} =>
        lowWindowMixedActive (labels q) i.val = true) s *
      lowWindowStoredVector cap (fun i => lowWindowMixedPair (labels q) i.val)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight (labels q) i.val) (raw j))) s
  rw [hp, hw]

/-- A group records one pair bit inside the window and both label
bits outside it. -/
abbrev LowWindowMixedGroup {I : Type*} (inside : I → Prop) :=
  ({i // inside i} → Bool) × ({i // ¬inside i} → Bool × Bool)

def lowWindowMixedGroupKey {N O : Type*} (inside : N ⊕ O → Prop)
    (labels : N ⊕ O → Bool × Bool) : LowWindowMixedGroup inside :=
  (fun i => lowWindowMixedPair labels i.val, fun i => labels i.val)

def lowWindowMixedGroupAnchor {N O : Type*} (inside : N ⊕ O → Prop)
    [DecidablePred inside] (group : LowWindowMixedGroup inside) : N ⊕ O → Bool × Bool :=
  (lowWindowSplit inside).symm
    ((fun i => match i.val with
      | .inl _ => (group.1 i, false)
      | .inr _ => (false, group.1 i)), group.2)

theorem lowWindowMixedGroupAnchor_key {N O : Type*} (inside : N ⊕ O → Prop)
    [DecidablePred inside] (group : LowWindowMixedGroup inside) :
    lowWindowMixedGroupKey inside (lowWindowMixedGroupAnchor inside group) = group := by
  unfold lowWindowMixedGroupKey lowWindowMixedGroupAnchor
  apply Prod.ext
  · funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> simp [lowWindowSplit, hi, lowWindowMixedPair]
  · funext i
    exact dif_neg i.property

theorem lowWindowMixedGroup_card {I : Type*} [DecidableEq I] (inside : I → Prop)
    [Fintype {i // inside i}] [Fintype {i // ¬inside i}] :
    Fintype.card (LowWindowMixedGroup inside) =
      2^(Fintype.card {i // inside i}) * 4^(Fintype.card {i // ¬inside i}) := by
  simp [LowWindowMixedGroup, Fintype.card_fun, Fintype.card_prod]

/-- On a concrete request group, the selector recovers the requested
window read with a shared stored matrix and no choice of a representative. -/
theorem lowWindowRestrictedMixedMatrix_group {N O Q J R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (labels : Q → N ⊕ O → Bool × Bool)
    (raw : J → ((i : N ⊕ O) → LowWindowLetter i) → R)
    (q : {q // lowWindowMixedGroupKey inside (labels q) = group}) (j : J) :
    let anchor := lowWindowMixedGroupAnchor inside group
    let selector : Matrix {q // lowWindowMixedGroupKey inside (labels q) = group}
        (LowWindowCoordinate {i // inside i} cap) R :=
      fun q => lowWindowSelectorRow cap
        (Finset.univ.filter fun i : {i // inside i} => lowWindowMixedActive (labels q.val) i.val = true)
    let stored : Matrix (LowWindowCoordinate {i // inside i} cap) J R :=
      fun s j => lowWindowStoredVector cap (fun i => group.1 i)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight anchor i.val) (raw j))) s
    (selector * stored) q j = lowWindowRestrictedMixedRead inside cap (labels q.val) (raw j) := by
  let anchor := lowWindowMixedGroupAnchor inside group
  have ha := lowWindowMixedGroupAnchor_key inside group
  have same (p : {p // lowWindowMixedGroupKey inside (labels p) = group}) :
      lowWindowMixedGroupKey inside (labels p.val) = lowWindowMixedGroupKey inside anchor :=
    p.property.trans ha.symm
  have hp : (fun i : {i // inside i} => lowWindowMixedPair anchor i.val) = group.1 :=
    congrArg Prod.fst ha
  have h := lowWindowRestrictedMixedMatrix_read inside cap anchor
    (fun (p : {p : Q // lowWindowMixedGroupKey inside (labels p) = group}) => labels p.val) raw
    (fun p i hi => congrFun (congrArg Prod.fst (same p)) ⟨i,hi⟩)
    (fun p i hi => congrFun (congrArg Prod.snd (same p)) ⟨i,hi⟩) q j
  simpa only [hp] using h

end APSPResearch

end

/-! ### merged from `SelectorDescendantRoundedGain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter APSP.PriceCertificate

/-- The integer band uses a ceiling for the site count and a floor for
the retained private count. These choices preserve the directional
inequalities required by the gain certificate. -/
theorem selectorDescendantRoundedBand_bounds {M : ℕ} (hm : 1 ≤ M)
    {c v : ℝ} (hc : 5 ≤ c) (hv : 0 ≤ v) (hvHalf : v ≤ 1/2) :
    let L := ⌈c*(M : ℝ)⌉₊
    let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
    M ≤ L ∧ (L : ℝ) ≤ c*M+1 ∧ p ≤ 2*M ∧ 5*p ≤ 2*L+1 ∧
      PriceTreeReplay.realPrimeGain c v ≤
        PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M)) := by
  intro L p
  have hmR : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < M := by linarith
  have hL1 : c*(M : ℝ) ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ c*M+1 := (Nat.ceil_lt_add_one (show 0 ≤ c*(M : ℝ) by
    exact mul_nonneg (by linarith) hmPos.le)).le
  have hCap0 : 0 ≤ (1-v)*(2*(M : ℝ)) := by
    apply mul_nonneg (by linarith) (by positivity)
  have hp1 : (p : ℝ) ≤ (1-v)*(2*(M : ℝ)) := Nat.floor_le hCap0
  have hp2 : 1 ≤ p := by
    have hmCap : (M : ℝ) ≤ (1-v)*(2*(M : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2*(1-v) by linarith) hmPos.le
      linarith only [h]
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hmR.trans hmCap)
  have hp3 : p ≤ 2*M := by
    have h : (p : ℝ) ≤ 2*M := hp1.trans
      (by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show 1-v ≤ 1 by linarith) (show 0 ≤ (2 : ℝ)*M by positivity)))
    exact_mod_cast h
  have hLM : 5*M ≤ L := by
    have h : 5*(M : ℝ) ≤ L := (mul_le_mul_of_nonneg_right hc hmPos.le).trans hL1
    exact_mod_cast h
  have hcc : c ≤ (L : ℝ)/M := (le_div_iff₀ hmPos).mpr hL1
  have hvc : (p : ℝ)/(2*M) ≤ 1-v := (div_le_iff₀ (by positivity)).mpr hp1
  have hvv : v ≤ 1-(p : ℝ)/(2*M) := by linarith
  have hv' : 1-(p : ℝ)/(2*M) < 1 := by
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hp2
    have h := div_pos hpPos (show 0 < 2*(M : ℝ) by positivity)
    linarith
  exact ⟨by omega,hL2,hp3,by omega,realPrimeGain_le_of_shape_and_fraction hc hcc hv hvv hv'⟩

/-- On the rounded saved band the finite descendant inventory has
the certified prime gain, up to arbitrarily small positive slack. -/
theorem selectorWitnessRoundedDescendants_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop,
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-PriceTreeReplay.realPrimeGain c v) := by
  let c : ℝ := 10107/1000
  let v : ℝ := 8024864471460624/10^17
  obtain ⟨C,hC,hCount⟩ := selectorDescendantInventory_eventual_le c δ
    (PriceTreeReplay.realPrimeGain c v) (by norm_num [c]) hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hCount,eventually_ge_atTop (1 : ℕ)] with M hCount hm
  obtain ⟨hML,hL,hp,hCap,hGain⟩ := selectorDescendantRoundedBand_bounds hm
    (c := c) (v := v) (by norm_num [c]) (by norm_num [v]) (by norm_num [v])
  exact hCount _ _ hML hL hp hCap hGain

end APSPResearch

end

/-! ### merged from `SelectorLowOuterSupport` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Normal forward basis has one raw letter for each selected local label;
opposite forward basis has two on a common label and one on a rare label. -/
theorem selectorLowNormalBasis_support_card (label : Option Bool) :
    ((Finset.univ : Finset (Fin 4)).filter
      (fun a => (lowWindowNormalBasis label a : ℤ) ≠ 0)).card = 1 := by
  cases label with
  | none => decide
  | some bit => cases bit <;> decide

theorem selectorLowOppositeBasis_support_card (label : Option Bool) :
    ((Finset.univ : Finset (Fin 3)).filter
      (fun a => (lowWindowOppositeBasis label a : ℤ) ≠ 0)).card =
      if label.isSome then 2 else 1 := by
  cases label with
  | none => decide
  | some bit => cases bit <;> decide

/-- Outside-window forms read one or two normal letters and two or three
opposite letters, according to their fixed ordinary label. -/
theorem selectorLowOutsideNormal_support_card (label : Bool × Bool) :
    ((Finset.univ : Finset (Fin 4)).filter
      (fun a => (alignedNormalForm (some label) (fun b => if b = a then (1 : ℤ) else 0)) ≠ 0)).card =
      if label.2 then 1 else 2 := by
  rcases label with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem selectorLowOutsideOpposite_support_card (label : Bool × Bool) :
    ((Finset.univ : Finset (Fin 3)).filter
      (fun a => (alignedOppositeForm (some label) (fun b => if b = a then (1 : ℤ) else 0)) ≠ 0)).card =
      if label.1 then 3 else 2 := by
  rcases label with ⟨a,b⟩
  cases a <;> cases b <;> decide

private def selectorLowSupportPiEquiv {I : Type*} {A : I → Type*} (S : (i : I) → Finset (A i)) :
    {w : (i : I) → A i // ∀ i, w i ∈ S i} ≃ ((i : I) → ↥(S i)) where
  toFun w i := ⟨w.val i,w.property i⟩
  invFun w := ⟨fun i => (w i).val,fun i => (w i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- The outer support is a true product of local supports; there is no hidden
correlation at this step. Crop and run gates can only reduce it. -/
theorem selectorLowOuterSupport_card {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] (weight : (i : I) → A i → ℤ) :
    Fintype.card {w : (i : I) → A i // ∏ i, weight i (w i) ≠ 0} =
      ∏ i, (((Finset.univ : Finset (A i)).filter fun a => weight i a ≠ 0).card) := by
  classical
  let S (i : I) := (Finset.univ : Finset (A i)).filter (fun a => weight i a ≠ 0)
  let e : {w : (i : I) → A i // ∏ i, weight i (w i) ≠ 0} ≃
      {w : (i : I) → A i // ∀ i, w i ∈ S i} :=
    Equiv.subtypeEquivRight (fun w => by
      simp [S,Finset.prod_ne_zero_iff])
  rw [Fintype.card_congr (e.trans (selectorLowSupportPiEquiv S)),Fintype.card_pi]
  simp only [Fintype.card_coe,S]

end APSPResearch

end

-- ported by pkg/scripts/port.py

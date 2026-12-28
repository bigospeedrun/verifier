module

public meta import Submission.M4
public import Submission.M41
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Fixed parameters and disjoint arenas for the record generator.
The three depth tables occupy initialized memory below the stack. -/
structure SelectorGeneratorConfig (w a b : ℕ) where
  depth : ℕ
  stack : ℤ
  records : ℤ
  temp : ℤ
  zero : ℤ
  coefficient : ℤ
  power : ℤ
  space : ℤ
  offset : ℤ
  wordWidth : 3 ≤ w
  positive : 0 < a
  baseFit : (b:ℤ) ≤ (2:ℤ)^(w-1)
  powerFit : (a^depth:ℕ) ≤ (2:ℤ)^(w-1)
  depthFit : (depth:ℤ) < (2:ℤ)^(w-1)
  stackLow : 44 ≤ stack
  stackHigh : stack+6*(2*(depth:ℤ)+1) ≤ records
  powerAddress : ∀ n : ℕ, n < depth → 44 ≤ power+n ∧ power+n < stack
  spaceAddress : ∀ n : ℕ, n < depth → 44 ≤ space+n ∧ space+n < stack
  offsetAddress : ∀ n : ℕ, n < depth → 44 ≤ offset+n ∧ offset+n < stack

namespace SelectorGeneratorConfig

variable {w a b : ℕ}

def fixed (c : SelectorGeneratorConfig w a b) : List (ℤ × ℤ) :=
  [(1,1),(2,0),(4,-1),(5,c.temp),(21,c.stack),(31,c.space),(32,c.offset),
   (33,b),(34,c.coefficient),(35,c.zero),(39,a),(41,2),(42,c.power)]

def Registers (c : SelectorGeneratorConfig w a b) (m : ℤ → BitVec w) : Prop :=
  ∀ x v : ℤ, (x,v) ∈ c.fixed → m x = BitVec.ofInt w v

def Tables (c : SelectorGeneratorConfig w a b) (m : ℤ → BitVec w) : Prop :=
  ∀ n : ℕ, n < c.depth →
    m (c.power+n) = BitVec.ofInt w (a^(n+1):ℕ) ∧
    m (c.space+n) = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    m (c.offset+n) = BitVec.ofInt w (selectorTraceOffset a b n)

def dot (c : SelectorGeneratorConfig w a b) (n base index head tail : ℕ)
    (hi : index < a^(n+1)) : List SelectorRecord :=
  selectorPositionalDotRecords c.temp (selectorTraceAddress a b (n+1) base ⟨index,hi⟩)
    (fun j : Fin b => base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n)
    (fun j => c.coefficient+head*b+j.val)

def emit (c : SelectorGeneratorConfig w a b) : SelectorBuildTask → List SelectorRecord
  | .visit 0 base ib _ => [selectorLeafRecord base ib c.zero]
  | .outputs n base index head tail =>
    if h : index < a^(n+1) then c.dot n base index head tail h else []
  | _ => []

@[simp] theorem dot_length (c : SelectorGeneratorConfig w a b) (n base index head tail : ℕ)
    (hi : index < a^(n+1)) : (c.dot n base index head tail hi).length = 1+2*b := by
  simp [dot,selectorPositionalDotRecords,selectorPositionalMaddRecords_length,Nat.add_comm]

theorem emit_length_le (c : SelectorGeneratorConfig w a b) (task : SelectorBuildTask) :
    (c.emit task).length ≤ 1+2*b := by
  cases task with
  | visit n base ib stride => cases n <;> simp [emit]
  | children n base ib stride digit => simp [emit]
  | outputs n base index head tail => simp only [emit]; split <;> simp

def cursor (c : SelectorGeneratorConfig w a b) (records : List SelectorRecord) : ℤ :=
  c.records+6*(records.length:ℤ)

def pending (a b : ℕ) (tasks : List SelectorBuildTask) : ℕ :=
  (tasks.map (SelectorBuildTask.fuel a b)).sum

structure State (c : SelectorGeneratorConfig w a b)
    (tasks : List SelectorBuildTask) (records : List SelectorRecord) (m : ℤ → BitVec w) : Prop where
  stack : SelectorStackLoaded m c.stack tasks
  stackBudget : selectorStackBudget (2*c.depth) tasks
  valid : ∀ task ∈ tasks, task.Valid a
  bounded : ∀ task ∈ tasks, task.bounded a b c.depth
  registers : c.Registers m
  tables : c.Tables m
  cursor : m 0 = BitVec.ofInt w (c.cursor records)
  loaded : selectorRecordsLoaded m c.records records
  reserve : c.cursor records+6*(1+2*(b:ℤ))*pending a b tasks < (2:ℤ)^(w-1)

private theorem wordLimit_pos (w : ℕ) : (0:ℤ) < 2^(w-1) := by
  positivity

private theorem leftFit (c : SelectorGeneratorConfig w a b) :
    (a:ℤ) ≤ (2:ℤ)^(w-1) ∨ c.depth = 0 := by
  by_cases n : c.depth = 0
  · exact Or.inr n
  · left
    have hp := Nat.pow_le_pow_right c.positive (show 1 ≤ c.depth by omega)
    have ha : a ≤ a^c.depth := by simpa using hp
    exact (by exact_mod_cast ha : (a:ℤ) ≤ (a^c.depth:ℕ)).trans c.powerFit

private theorem liveFit (c : SelectorGeneratorConfig w a b) (n : ℕ) (hn : n < c.depth) :
    ((a^(n+1):ℕ):ℤ) ≤ (2:ℤ)^(w-1) := by
  have hp := Nat.pow_le_pow_right c.positive (show n+1 ≤ c.depth by omega)
  exact (by exact_mod_cast hp : ((a^(n+1):ℕ):ℤ) ≤ (a^c.depth:ℕ)).trans c.powerFit

private theorem stable_register {c : SelectorGeneratorConfig w a b} {x v : ℤ}
    (hx : (x,v) ∈ c.fixed) : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) := by
  simp [fixed] at hx
  simp
  aesop

private theorem loaded_frame {m m' : ℤ → BitVec w} (p : ℤ) (rs : List SelectorRecord)
    (h : selectorRecordsLoaded m p rs)
    (hf : ∀ x : ℤ, p ≤ x → x < p+6*(rs.length:ℤ) → m' x = m x) :
    selectorRecordsLoaded m' p rs := by
  intro i
  have hi : (i.val:ℤ) < rs.length := by exact_mod_cast i.isLt
  have q := h i
  unfold SelectorRecord.Loaded at q ⊢
  rw [hf (p+6*i.val) (by omega) (by omega),
    hf (p+6*i.val+1) (by omega) (by omega), hf (p+6*i.val+2) (by omega) (by omega),
    hf (p+6*i.val+3) (by omega) (by omega), hf (p+6*i.val+4) (by omega) (by omega),
    hf (p+6*i.val+5) (by omega) (by omega)]
  exact q

theorem State.next {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord}
    {m m' : ℤ → BitVec w} (weight : Fin a → Fin b → ℤ)
    (h : c.State (task::rest) records m)
    (hstack : SelectorStackLoaded m' c.stack ((task.step weight).2++rest))
    (hcursor : m' 0 = BitVec.ofInt w (c.cursor records+6*((c.emit task).length:ℤ)))
    (hloaded : selectorRecordsLoaded m' (c.cursor records) (c.emit task))
    (hframe : ∀ x : ℤ, (x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) → x < c.cursor records → m' x = m x) :
    c.State ((task.step weight).2++rest) (records++c.emit task) m' := by
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hp : c.records ≤ c.cursor records := le_add_of_nonneg_right (by positivity)
  have hs : c.stack ≤ c.records := by have hh := c.stackHigh; omega
  have hcursor' : c.cursor (records++c.emit task) = c.cursor records+6*((c.emit task).length:ℤ) := by
    simp [SelectorGeneratorConfig.cursor]
    ring
  refine ⟨hstack,selectorStackBudget_step weight task rest h.stackBudget,?_,?_,?_,?_,by rwa [hcursor'],?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact SelectorBuildTask.step_preserves_valid weight c.positive task hvalid q hq
    · exact h.valid q (List.mem_cons_of_mem _ hq)
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact task.step_bounded weight c.depth hbounded q hq
    · exact h.bounded q (List.mem_cons_of_mem _ hq)
  · intro x v hx
    have hx' := stable_register hx
    have hsmall : x < c.cursor records := by
      simp at hx'
      rcases hx' with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> have hlow := c.stackLow <;> omega
    exact (hframe x (Or.inl hx') hsmall).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp',hs',ho'⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    exact ⟨(hframe _ (Or.inr ⟨hpa.1,Or.inl hpa.2⟩) (by omega)).trans hp',
      (hframe _ (Or.inr ⟨hsa.1,Or.inl hsa.2⟩) (by omega)).trans hs',
      (hframe _ (Or.inr ⟨hoa.1,Or.inl hoa.2⟩) (by omega)).trans ho'⟩
  · apply selectorRecordsLoaded_append
    · exact loaded_frame c.records records h.loaded fun x hx hxc =>
        hframe x (Or.inr ⟨by have hlow := c.stackLow; omega,Or.inr hx⟩) hxc
    · exact hloaded
  · have hz := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hz' : (pending a b (task::rest):ℤ) = (pending a b ((task.step weight).2++rest):ℤ)+1 := by
      unfold pending
      exact_mod_cast hz.symm
    have hf := h.reserve
    rw [hz'] at hf
    rw [hcursor']
    apply selectorTraversalRecordReserve_step _ hf
    have hl := c.emit_length_le task
    have hl' : ((c.emit task).length:ℤ) ≤ 1+2*(b:ℤ) := by exact_mod_cast hl
    omega


theorem step {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord} {m : ℤ → BitVec w}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (h : c.State (task::rest) records m) (t : ℕ) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, c.State ((task.step weight).2++rest) (records++c.emit task) next ∧
      EndStatement.exec P (t+selectorTraversalStepCost a b task) before.length m =
        EndStatement.exec P t before.length next ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ c.cursor records+6*(1+2*(b:ℤ)) ≤ x) → next x = m x) := by
  let p := c.cursor records
  let Q := (2:ℤ)^(w-1)
  have hpos : 0 < Q := wordLimit_pos w
  have hp : c.records ≤ p := le_add_of_nonneg_right (by positivity)
  have hl := c.stackLow
  have hh := c.stackHigh
  have hw := c.wordWidth
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hr := h.registers
  have h1 : m 1 = 1 := hr 1 1 (by simp [fixed])
  have h2 : m 2 = 0 := hr 2 0 (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    rw [hr 4 (-1) (by simp [fixed]),BitVec.toInt_ofInt_eq_self (by omega)
      (show -Q ≤ -1 by omega) (show -1 < Q by omega)]
    decide
  have hs : m 21 = BitVec.ofInt w c.stack := hr 21 _ (by simp [fixed])
  have hb : m 33 = BitVec.ofInt w b := hr 33 _ (by simp [fixed])
  have hpow : m 42 = BitVec.ofInt w c.power := hr 42 _ (by simp [fixed])
  have hspace : m 31 = BitVec.ofInt w c.space := hr 31 _ (by simp [fixed])
  have hoffset : m 32 = BitVec.ofInt w c.offset := hr 32 _ (by simp [fixed])
  have hc : m 34 = BitVec.ofInt w c.coefficient := hr 34 _ (by simp [fixed])
  have ha : m 39 = BitVec.ofInt w a := hr 39 _ (by simp [fixed])
  have htemp : m 5 = BitVec.ofInt w c.temp := hr 5 _ (by simp [fixed])
  have hzero : m 35 = BitVec.ofInt w c.zero := hr 35 _ (by simp [fixed])
  have htag : m 41 = 2 := hr 41 2 (by simp [fixed])
  have hcharge : p+6+12*(b:ℤ) < Q := by
    have hr := h.reserve
    have he := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hn : 1 ≤ pending a b (task::rest) := by rw [pending,← he]; omega
    have hn' : 1 ≤ (pending a b (task::rest):ℤ) := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 6*(1+2*(b:ℤ)))
    simp only [mul_one] at hm
    change p+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) < Q at hr
    omega
  have hstackEnd : c.stack+6*(rest.length:ℤ)+6 ≤ c.records := by
    have hs' := selectorStackBudget_length h.stackBudget
    have hlen : ((task::rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hlen
    omega
  have htop : c.stack+6*(rest.length:ℤ)+6 < Q := by omega
  have hnextEnd : c.stack+6*(rest.length:ℤ)+6*((task.step weight).2.length:ℤ) ≤ c.records := by
    have hs' := selectorStackBudget_length (selectorStackBudget_step weight task rest h.stackBudget)
    have hlen : (((task.step weight).2++rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_append,Nat.cast_add] at hlen
    omega
  have hf (x : ℤ)
      (hx : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) :
      ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) ∧
      (x < c.stack ∨ c.records ≤ x) := by
    rcases hx with hx|⟨hx,hx'⟩
    · refine ⟨Or.inr hx,Or.inl ?_⟩
      simp at hx
      rcases hx with he|he|he|he|he|he|he|he|he|he|he|he|he <;> omega
    · exact ⟨Or.inl (Or.inr hx),hx'⟩
  have hfn (x : ℤ)
      (hx : (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) :
      (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) :=
    hx.imp id (List.mem_cons_of_mem _)
  have hno (next : ℤ → BitVec w) (hemit : c.emit task = [])
      (hstack' : SelectorStackLoaded next c.stack ((task.step weight).2++rest))
      (hfr : ∀ x, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) →
        (x < c.stack ∨ c.records ≤ x) → next x = m x) :
      c.State ((task.step weight).2++rest) (records++c.emit task) next := by
    apply h.next weight hstack'
    · rw [hemit]
      have hh0 := hfr 0 (Or.inr (by decide)) (Or.inl (by omega))
      simpa [hh0] using h.cursor
    · rw [hemit]
      intro i
      exact i.elim0
    · intro x hx _
      exact hfr x (hfn x (hf x hx).1) (hf x hx).2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      obtain ⟨next,he,hstack',hptr',hrec,hfr⟩ := selectorTraversalDriver_leaf_loaded before after m
        c.stack p c.zero base ib stride t rest hw hl (by omega) (by omega) h1 h2 hs hj h.cursor hzero h.stack
      refine ⟨next,?_,he,fun x hx hx' => ?_⟩
      swap
      · exact hfr x (Or.inl hx) (by rcases hx' with h | h <;> [left; right] <;> omega)
      apply h.next weight hstack'
      · exact hptr'
      · intro j
        fin_cases j
        change (selectorLeafRecord (base:ℤ) (ib:ℤ) c.zero).Loaded next (p+6*(0:ℤ))
        simpa only [mul_zero,add_zero] using hrec
      · intro x hx hxp
        exact hfr x (hf x hx).1 (Or.inl hxp)
    | succ n =>
      have hn : (n:ℤ) < Q := by
        have hnd : n < c.depth := hbounded
        have hnd' : (n:ℤ) < c.depth := by exact_mod_cast hnd
        exact hnd'.trans c.depthFit
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_enter_loaded weight before after m
        c.stack n base ib stride t rest hw hl (by omega) hn h1 h2 hs hj htag h.stack
      refine ⟨next,hno next rfl hstack' ?_,he,fun x hx hx' => hfr x (Or.inl hx) (by omega)⟩
      intro x hx hx'
      exact hfr x hx (by omega)
  | children n base ib stride digit =>
    obtain ⟨hn,hd⟩ := hbounded
    by_cases hlt : digit < b
    · obtain ⟨_,hst,hot⟩ := h.tables n hn
      have hsa := c.spaceAddress n hn
      have hoa := c.offsetAddress n hn
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := by
        simpa [SelectorBuildTask.step,hlt] using hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_child_loaded weight before after m
        c.stack c.space c.offset n base ib stride digit t rest hw hl (by omega) hlt c.baseFit
        ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩ hspace hoffset hst hot h1 h2 hs hj hb h.stack
      refine ⟨next,hno next rfl hstack' ?_,?_,fun x hx hx' => hfr x (Or.inl hx) (by omega)⟩
      · intro x hx hx'
        exact hfr x hx (by omega)
      · simpa [selectorTraversalStepCost,hlt] using he
    · have heq : digit = b := by omega
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_endChildren_loaded weight before after m
        c.stack n base ib stride digit t rest hw hl htop (by omega) (by rw [heq]; omega) h1 hs hj hb h.stack
      refine ⟨next,hno next rfl hstack' (fun x hx _ => hfr x hx),?_,fun x hx _ => hfr x (Or.inl hx)⟩
      simpa [selectorTraversalStepCost,hlt] using he
  | outputs n base index head tail =>
    obtain ⟨hn,hi⟩ := hbounded
    obtain ⟨hpt,hst,hot⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    by_cases hlt : index < a^(n+1)
    · have hhead : head < a := hvalid.1
      have hafit : (a:ℤ) ≤ Q := (c.leftFit).resolve_right (by omega)
      obtain ⟨next,he,hstack',hptr',hreset,hterms,hfr⟩ :=
        selectorTraversalDriver_outputLive_loaded weight before after m c.stack p c.temp c.coefficient
          c.power c.space c.offset n base index head tail t rest hw hl (by omega) hcharge
          hlt hhead hafit (c.liveFit n hn) ⟨hpa.1,by omega⟩ ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩
          hpow hspace hoffset hpt hst hot h1 h2 hs hj h.cursor htemp hc hb ha h.stack
      refine ⟨next,?_,he,fun x hx hx' => hfr x (Or.inl hx) (by omega) (by omega)⟩
      apply h.next weight hstack'
      · have hemit : (c.emit (.outputs n base index head tail)).length = 1+2*b := by
          simp [emit,hlt]
        rw [hemit]
        push_cast
        (convert hptr' using 2; ring)
      · simp only [emit,dif_pos hlt,dot]
        apply selectorPositionalDotRecords_loaded _ _ _ _ _ _ hreset
        intro j
        have hsrc : ((base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ):ℤ) =
            ((base+selectorTraceOffset a b n+tail:ℕ):ℤ)+j.val*selectorTraceSpace a b n := by
          push_cast
          ring
        simpa only [hsrc] using hterms j
      · intro x hx hxp
        exact hfr x (hf x hx).1 (by have h := (hf x hx).2; omega) (Or.inl hxp)
    · have heq : index = a^(n+1) := by omega
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_endOutputs_loaded weight before after m
        c.stack c.power n base index head tail t rest hw hl htop ⟨hpa.1,by omega⟩
        (by omega) (by rw [heq]; omega) h1 hs hj hpow hpt h.stack
      refine ⟨next,hno next (by simp [emit,hlt]) hstack' (fun x hx _ => hfr x hx),?_,fun x hx _ => hfr x (Or.inl hx)⟩
      simpa [selectorTraversalStepCost,hlt] using he


private theorem finish {c : SelectorGeneratorConfig w a b} (before after : List EndStatement.Instr)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (h : c.State [] records m) (t : ℕ) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, c.State [] records next ∧ EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) next ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → next x = m x) := by
  let next := Function.update m 28 (0:BitVec w)
  have hw := c.wordWidth
  have hs : m 21 = BitVec.ofInt w c.stack := h.registers 21 _ (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := wordLimit_pos w
    rw [h.registers 4 (-1) (by simp [fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  obtain ⟨he,hstack⟩ := selectorTraversalDriver_empty_loaded before after m c.stack t (by omega) hs hj h.stack
  refine ⟨next,⟨hstack,h.stackBudget,h.valid,h.bounded,?_,?_,?_,?_,h.reserve⟩,he,
    fun x hx => Function.update_of_ne (by omega) _ _⟩
  · intro x v hx
    have hh := stable_register hx
    have hn : x ≠ 28 := by
      simp at hh
      rcases hh with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;> omega
    exact (Function.update_of_ne hn _ _).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp,hsp,ho⟩ := h.tables n hn
    have hpa := (c.powerAddress n hn).1
    have hsa := (c.spaceAddress n hn).1
    have hoa := (c.offsetAddress n hn).1
    exact ⟨(Function.update_of_ne (by omega) _ _).trans hp,
      (Function.update_of_ne (by omega) _ _).trans hsp,
      (Function.update_of_ne (by omega) _ _).trans ho⟩
  · exact (Function.update_of_ne (by decide : (0:ℤ) ≠ 28) _ _).trans h.cursor
  · apply loaded_frame c.records records h.loaded
    intro x hx _
    have hr := c.stackHigh
    have hl := c.stackLow
    exact Function.update_of_ne (by omega) _ _

def initialTasks (c : SelectorGeneratorConfig w a b) (base inputBase inputStride : ℕ) :
    List SelectorBuildTask := [.visit c.depth base inputBase inputStride]

def generatedRecords (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : List SelectorRecord :=
  selectorTraversalEmission weight c.emit (SelectorBuildTask.visitFuel a b c.depth)
    (c.initialTasks base inputBase inputStride)

def generatorFuel (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : ℕ :=
  selectorTraversalRunCost weight (selectorTraversalStepCost a b) (SelectorBuildTask.visitFuel a b c.depth)
    (c.initialTasks base inputBase inputStride)


/-- A fixed 189-instruction program generates the complete positional record
stream. The input memory contains the three depth tables and one initial
stack frame. Record memory need not be initialized. -/
theorem generate (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ)
    (hstack : SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride))
    (hregs : c.Registers m) (htab : c.Tables m)
    (hcursor : m 0 = BitVec.ofInt w c.records)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let rs := c.generatedRecords weight base inputBase inputStride
    ∃ next, EndStatement.exec P (t+c.generatorFuel weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+189) next ∧
      c.State [] rs next ∧ (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ x) →
        next x = m x) := by
  let tasks := c.initialTasks base inputBase inputStride
  let fuel := SelectorBuildTask.visitFuel a b c.depth
  have hvalid : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,initialTasks,SelectorBuildTask.Valid]
  have hbound : ∀ task ∈ tasks, task.bounded a b c.depth := by
    simp [tasks,initialTasks,SelectorBuildTask.bounded]
  have hm : c.State tasks [] m := by
    refine ⟨hstack,selectorStackBudget_start c.depth base inputBase inputStride,hvalid,hbound,hregs,htab,?_,?_,?_⟩
    · simpa [cursor] using hcursor
    · intro i
      exact i.elim0
    · simpa [tasks,initialTasks,pending,cursor,SelectorBuildTask.fuel] using hreserve
  have hp : pending a b tasks ≤ fuel := by
    simp [tasks,initialTasks,pending,fuel,SelectorBuildTask.fuel]
  have hr := SelectorBuildTask.run_eq_reference weight c.positive tasks fuel hvalid hp
  have hf : (SelectorBuildTask.run weight fuel tasks).2 = [] := by
    rw [hr]
  let cap : ℤ := c.records+6*(1+2*(b:ℤ))*fuel
  let reserve (ts : List SelectorBuildTask) (rs : List SelectorRecord) : ℤ :=
    c.cursor rs+6*(1+2*(b:ℤ))*pending a b ts
  let S (tasks : List SelectorBuildTask) (rs : List SelectorRecord) (state : ℤ → BitVec w) :=
    c.State tasks rs state ∧ reserve tasks rs ≤ cap ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ cap ≤ x) → state x = m x)
  have hStep (task : SelectorBuildTask) (rest : List SelectorBuildTask) (rs : List SelectorRecord)
      (state : ℤ → BitVec w) (h : S (task::rest) rs state) (t : ℕ) :
      ∃ next, S ((task.step weight).2++rest) (rs++c.emit task) next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+selectorTraversalStepCost a b task) before.length state =
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t before.length next := by
    obtain ⟨next,hs,he,hf⟩ := step weight before after h.1 t
    have hvalid := h.1.valid task List.mem_cons_self
    have hPending : (pending a b (task::rest) : ℤ) =
        (pending a b ((task.step weight).2++rest) : ℤ)+1 := by
      unfold pending
      exact_mod_cast (selectorTraversalRemainingFuel_cons weight task rest hvalid).symm
    have hEmit : ((c.emit task).length : ℤ) ≤ 1+2*(b:ℤ) := by
      exact_mod_cast c.emit_length_le task
    have hCost : 0 ≤ 6*(1+2*(b:ℤ)) := by positivity
    have hCap := h.2.1
    change c.cursor rs+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) ≤ cap at hCap
    rw [hPending,mul_add,mul_one] at hCap
    have hRemaining : 0 ≤ 6*(1+2*(b:ℤ))*(pending a b ((task.step weight).2++rest):ℤ) := by
      positivity
    refine ⟨next,⟨hs,?_,?_⟩,he⟩
    · have hCursor : c.cursor (rs++c.emit task) = c.cursor rs+6*((c.emit task).length:ℤ) := by
        simp [cursor]
        ring
      change c.cursor (rs++c.emit task)+6*(1+2*(b:ℤ))*(pending a b ((task.step weight).2++rest):ℤ) ≤ cap
      rw [hCursor]
      omega
    · intro x hx hx'
      exact (hf x hx (hx'.imp id (by intro h; omega))).trans (h.2.2 x hx hx')
  have hExit (rs : List SelectorRecord) (state : ℤ → BitVec w) (h : S [] rs state) (t : ℕ) :
      ∃ next, S [] rs next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+3) before.length state =
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next := by
    obtain ⟨next,hs,he,hf⟩ := finish before after rs state h.1 t
    refine ⟨next,⟨hs,h.2.1,?_⟩,he⟩
    intro x hx hx'
    exact (hf x hx).trans (h.2.2 x hx hx')
  have hStartReserve : reserve tasks [] ≤ cap := by
    simpa [reserve,cap,cursor] using mul_le_mul_of_nonneg_left
      (show (pending a b tasks : ℤ) ≤ fuel by exact_mod_cast hp)
      (show 0 ≤ (6*(1+2*(b:ℤ))) by positivity)
  obtain ⟨next,hs,he⟩ := selectorTraversalLoop_continue weight before after S c.emit
    (selectorTraversalStepCost a b) hStep hExit fuel tasks [] m ⟨hm,hStartReserve,fun _ _ _ => rfl⟩ hf t
  exact ⟨next,he,by simpa [generatedRecords,tasks,fuel] using hs.1,hs.2.2⟩

/-- The number of emitted records depends only on depth and the radices.
Its recurrence uses the same powers as the output-count table. -/
def recordCount (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*recordCount a b n+(1+2*b)*a^(n+1)

def taskRecordCount (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit n .. => recordCount a b n
  | .children n _ _ _ d => (b-d)*recordCount a b n
  | .outputs n _ index _ _ => (a^(n+1)-index)*(1+2*b)

private theorem stepRecordCount (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    (c.emit task).length+(((task.step weight).2.map (taskRecordCount a b)).sum) =
      taskRecordCount a b task := by
  cases task with
  | visit n base ib stride =>
    cases n <;> simp [SelectorBuildTask.step,emit,taskRecordCount,recordCount,Nat.mul_comm]
  | children n base ib stride d =>
    by_cases hd : d < b
    · have he : b-d = (b-(d+1))+1 := by omega
      simp [SelectorBuildTask.step,emit,hd,taskRecordCount]
      rw [he,Nat.add_mul,one_mul]
      omega
    · simp [SelectorBuildTask.step,emit,hd,taskRecordCount,Nat.sub_eq_zero_of_le (not_lt.mp hd)]
  | outputs n base index head tail =>
    have hh : head < a := h.1
    by_cases hi : index < a^(n+1)
    · have he : a^(n+1)-index = (a^(n+1)-(index+1))+1 := by omega
      simp [SelectorBuildTask.step,emit,hi,hh,taskRecordCount]
      rw [he,Nat.add_mul,one_mul]
      omega
    · simp [SelectorBuildTask.step,emit,hi,taskRecordCount,Nat.sub_eq_zero_of_le (not_lt.mp hi)]

private theorem emissionRecordCount (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a) (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) :
    (selectorTraversalEmission weight c.emit budget tasks).length = (tasks.map (taskRecordCount a b)).sum := by
  induction budget generalizing tasks with
  | zero =>
    have he : tasks = [] := hfin
    subst tasks
    rfl
  | succ n ih =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      let next := (task.step weight).2++rest
      have ht := hv task List.mem_cons_self
      have hv' : ∀ q ∈ next, q.Valid a := by
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact SelectorBuildTask.step_preserves_valid weight c.positive task ht q hq
        · exact hv q (List.mem_cons_of_mem _ hq)
      have hc := stepRecordCount c weight task ht
      have h := ih next hv' hfin
      simp only [selectorTraversalEmission,List.length_append,List.map_cons,List.sum_cons]
      rw [h]
      simp only [next,List.map_append,List.sum_append]
      omega

theorem generatedRecords_length (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) :
    (c.generatedRecords weight base inputBase inputStride).length = recordCount a b c.depth := by
  let task := c.initialTasks base inputBase inputStride
  have ht : ∀ q ∈ task, q.Valid a := by simp [task,initialTasks,SelectorBuildTask.Valid]
  have hf := SelectorBuildTask.run_eq_reference weight c.positive task
    (SelectorBuildTask.visitFuel a b c.depth) ht (by rfl)
  have he := emissionRecordCount c weight (SelectorBuildTask.visitFuel a b c.depth) task ht (by rw [hf])
  exact he

end SelectorGeneratorConfig

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

namespace SelectorGeneratorConfig

variable {w a b : ℕ}

/-- Input addresses and constant cells live outside the output scratch
arena. The scratch arena includes the one-word product temporary. -/
structure RecordInputs (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (input : ℕ → ℤ) (weight : Fin a → Fin b → ℤ)
    (m : ℤ → BitVec w) : Prop where
  zero : m c.zero = 0
  input : ∀ i, readable i → m i = BitVec.ofInt w (input i)
  coefficient : ∀ i : Fin a, ∀ j : Fin b,
    m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)

structure RecordArena (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : Prop where
  temp : scratch c.temp
  zero : ¬scratch c.zero
  input : ∀ i, readable i → ¬scratch i
  coefficient : ∀ i : Fin a, ∀ j : Fin b, ¬scratch (c.coefficient+i.val*b+j.val)

def TaskSafe (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : SelectorBuildTask → Prop
  | .visit 0 base ib _ => scratch base ∧ readable ib
  | .outputs n base index head tail =>
    ∀ hi : index < a^(n+1), head < a ∧
      scratch (selectorTraceAddress a b (n+1) base ⟨index,hi⟩) ∧
      (selectorTraceAddress a b (n+1) base ⟨index,hi⟩ : ℤ) ≠ c.temp ∧
      ∀ j : Fin b, (base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ) ≠ c.temp
  | _ => True

def SafeFor (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : ℕ → List SelectorBuildTask → Prop
  | 0, _ => True
  | _+1, [] => True
  | n+1, task::rest => c.TaskSafe readable scratch task ∧
    c.SafeFor weight readable scratch n ((task.step weight).2++rest)

private theorem taskWrites (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) (hArena : c.RecordArena readable scratch)
    (task : SelectorBuildTask) (hSafe : c.TaskSafe readable scratch task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) : scratch r.dst := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have he : r = selectorLeafRecord base ib c.zero := by simpa [emit] using hr
      subst r
      exact hSafe.1
    | succ => simp [emit] at hr
  | children => simp [emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · simp only [emit,dif_pos hi,dot,selectorPositionalDotRecords,List.mem_cons] at hr
      obtain ⟨_,hd,_,_⟩ := hSafe hi
      rcases hr with hr|hr
      · subst r
        exact hd
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨i,rfl⟩,hr⟩ := hr
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with h|h <;> subst r
        · exact hArena.temp
        · exact hd
    · simp [emit,hi] at hr

private theorem selectorRecordFold_preserve (m : ℤ → BitVec w) (records : List SelectorRecord)
    (x : ℤ) (hframe : ∀ r ∈ records, x ≠ r.dst) :
    records.foldl SelectorRecord.apply m x = m x := by
  induction records generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih (r.apply m) (fun r hr => hframe r (List.mem_cons_of_mem _ hr))]
    exact Function.update_of_ne (hframe r List.mem_cons_self) _ _

private theorem stepSound (c : SelectorGeneratorConfig w a b) (input : ℕ → ℤ)
    (weight : Fin a → Fin b → ℤ) (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (task : SelectorBuildTask) (hSafe : c.TaskSafe readable scratch task)
    (hInput : c.RecordInputs readable input weight m)
    (hMem : ∀ x : ℕ, (x:ℤ) ≠ c.temp → m x = BitVec.ofInt w (mem x)) :
    let records := c.emit task
    let ops := (task.step weight).1
    let out := records.foldl SelectorRecord.apply m
    c.RecordInputs readable input weight out ∧
      ∀ x : ℕ, (x:ℤ) ≠ c.temp → out x = BitVec.ofInt w (SelectorTraceOp.run input ops mem x) := by
  have hframe (x : ℤ) (hx : ¬scratch x) : (c.emit task).foldl SelectorRecord.apply m x = m x :=
    selectorRecordFold_preserve m (c.emit task) x (fun r hr he => hx (he ▸ c.taskWrites readable scratch hArena task hSafe r hr))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (hframe c.zero hArena.zero).trans hInput.zero
  · intro i hi
    exact (hframe i (hArena.input i hi)).trans (hInput.input i hi)
  · intro i j
    exact (hframe _ (hArena.coefficient i j)).trans (hInput.coefficient i j)
  · intro x hx
    cases task with
    | visit n base ib stride =>
      cases n with
      | zero =>
        change (selectorLeafRecord (base:ℤ) ib c.zero).apply m x =
          BitVec.ofInt w (Function.update mem base (input ib) x)
        rw [selectorLeafRecord_correct m base ib c.zero hInput.zero]
        by_cases he : x = base
        · subst x
          rw [Function.update_self,Function.update_self]
          exact hInput.input ib hSafe.2
        · have he' : (x:ℤ) ≠ base := by exact_mod_cast he
          rw [Function.update_of_ne he',Function.update_of_ne he]
          exact hMem x hx
      | succ => exact hMem x hx
    | children n base ib stride digit =>
      by_cases hd : digit < b <;> simpa [emit,SelectorBuildTask.step,hd] using hMem x hx
    | outputs n base index head tail =>
      by_cases hi : index < a^(n+1)
      · obtain ⟨hh,hd,hdt,hs⟩ := hSafe hi
        let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
        let src (j : Fin b) := base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n
        let coeff (j : Fin b) := c.coefficient+head*b+j.val
        have hc (j : Fin b) : coeff j ≠ c.temp ∧ coeff j ≠ dest := by
          have hn : ¬scratch (coeff j) := hArena.coefficient ⟨head,hh⟩ j
          exact ⟨fun he => hn (he.symm ▸ hArena.temp),fun he => hn (he.symm ▸ hd)⟩
        have hRun := selectorPositionalDotRecords_run input m mem c.temp dest src coeff (weight ⟨head,hh⟩)
          hdt hs hc (hInput.coefficient ⟨head,hh⟩) hMem x hx
        simp only [emit,SelectorBuildTask.step,dif_pos hi,dif_pos hh,dot]
        exact hRun
      · simpa [emit,SelectorBuildTask.step,hi] using hMem x hx

/-- The positional stream and the corresponding selector trace have the
same mathematical action, modulo the machine word size. -/
theorem emission_sound (c : SelectorGeneratorConfig w a b) (input : ℕ → ℤ)
    (weight : Fin a → Fin b → ℤ) (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (budget : ℕ) (tasks : List SelectorBuildTask) (hSafe : c.SafeFor weight readable scratch budget tasks)
    (m : ℤ → BitVec w) (mem : ℕ → ℤ) (hInput : c.RecordInputs readable input weight m)
    (hMem : ∀ x : ℕ, (x:ℤ) ≠ c.temp → m x = BitVec.ofInt w (mem x)) :
    let records := selectorTraversalEmission weight c.emit budget tasks
    let ops := (SelectorBuildTask.run weight budget tasks).1
    let out := records.foldl SelectorRecord.apply m
    c.RecordInputs readable input weight out ∧
      ∀ x : ℕ, (x:ℤ) ≠ c.temp → out x = BitVec.ofInt w (SelectorTraceOp.run input ops mem x) := by
  induction budget generalizing tasks m mem with
  | zero => exact ⟨hInput,hMem⟩
  | succ budget ih =>
    cases tasks with
    | nil => exact ⟨hInput,hMem⟩
    | cons task rest =>
      obtain ⟨ht,hs⟩ := hSafe
      obtain ⟨hr,hv⟩ := c.stepSound input weight readable scratch hArena m mem task ht hInput hMem
      simpa only [selectorTraversalEmission,List.foldl_append,SelectorBuildTask.run,SelectorTraceOp.run_append] using
        ih ((task.step weight).2++rest) hs _ _ hr hv

end SelectorGeneratorConfig

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

def selectorEvaluatorInit : List SelectorRegisterOp :=
  [.add 0 44 2, .add 3 4 2, .add 2 45 2]

/-- Fixed combined record generator and interpreter. The caller places the
record base and negative record count in cells 44 and 45. -/
def selectorPreparedEvaluator (entry : ℕ) : List EndStatement.Instr :=
  selectorTraversalDriver entry ++ selectorEvaluatorInit.map SelectorRegisterOp.instr ++
    selectorInterpreter (entry+192)

theorem selectorPreparedEvaluator_length (entry : ℕ) : (selectorPreparedEvaluator entry).length = 219 := by
  simp [selectorPreparedEvaluator,selectorTraversalDriver_length,selectorEvaluatorInit,selectorInterpreter_length]



end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

def selectorDepthStores : List EndStatement.Instr :=
  [.store 11 6, .store 12 7, .store 13 8]

def selectorDepthAdvance : List SelectorRegisterOp :=
  [.mul 8 33 7, .add 7 8 6, .mul 9 33 9, .mul 15 14 6, .add 9 9 15,
   .mul 6 6 39, .add 10 10 1, .add 11 11 1, .add 12 12 1, .add 13 13 1]

def selectorInitJump (reg : ℤ) (target : ℕ) : List EndStatement.Instr :=
  [.bltz reg target]

/-- At row j, write the three depth table values, then advance the recurrence
and the negative row counter. The loop has fixed code for arbitrary depth. -/
def selectorDepthInitLoop (entry : ℕ) : List EndStatement.Instr :=
  [selectorInitJump 10 (entry+2), selectorInitJump 4 (entry+16), selectorDepthStores,
    selectorDepthAdvance.map SelectorRegisterOp.instr, selectorInitJump 4 entry].flatten

@[simp] theorem selectorDepthInitLoop_length (entry : ℕ) : (selectorDepthInitLoop entry).length = 16 := by
  rfl

private theorem selectorInitJump_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (reg : ℤ) (target t : ℕ) :
    EndStatement.exec (before ++ selectorInitJump reg target ++ after) (t+1) before.length m =
      EndStatement.exec (before ++ selectorInitJump reg target ++ after) t
        (if (m reg).toInt < 0 then target else before.length+1) m := by
  let P := before ++ selectorInitJump reg target ++ after
  have h : P.getD before.length .reject = .bltz reg target := by
    simp [P,selectorInitJump,List.append_assoc,List.getD]
  change EndStatement.exec P _ _ _ = _
  rw [EndStatement.exec,h]

private theorem selectorInitStore_at {w : ℕ} (P : List EndStatement.Instr)
    (m : ℤ → BitVec w) (i t : ℕ) (dst src : ℤ)
    (h : P.getD i .reject = .store dst src) :
    EndStatement.exec P (t+1) i m =
      EndStatement.exec P t (i+1) (Function.update m (m dst).toInt (m src)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P t (i+1) (fun x => if x = (m dst).toInt then m src else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorInit_lookup (before body after : List EndStatement.Instr)
    (i : ℕ) (hi : i < body.length) :
    (before ++ body ++ after).getD (before.length+i) .reject = body.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private def selectorDepthStored {w : ℕ} (m : ℤ → BitVec w) (p s o : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update m p (m 6)) s (m 7)) o (m 8)

private theorem selectorDepthStores_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p s o : ℤ) (t : ℕ) (hlo : 44 ≤ p ∧ 44 ≤ s ∧ 44 ≤ o)
    (hp : (m 11).toInt = p) (hs : (m 12).toInt = s) (ho : (m 13).toInt = o) :
    let P := before ++ selectorDepthStores ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+3) (selectorDepthStored m p s o) := by
  let P := before ++ selectorDepthStores ++ after
  let e := before.length
  let m₁ := Function.update m p (m 6)
  let m₂ := Function.update m₁ s (m 7)
  have h₀ : P.getD e .reject = .store 11 6 :=
    (selectorInit_lookup before selectorDepthStores after 0 (by decide)).trans rfl
  have h₁ : P.getD (e+1) .reject = .store 12 7 :=
    (selectorInit_lookup before selectorDepthStores after 1 (by decide)).trans rfl
  have h₂ : P.getD (e+2) .reject = .store 13 8 :=
    (selectorInit_lookup before selectorDepthStores after 2 (by decide)).trans rfl
  have hFirst : EndStatement.exec P (t+3) e m = EndStatement.exec P (t+2) (e+1) m₁ := by
    simpa [m₁,hp] using selectorInitStore_at P m e (t+2) 11 6 h₀
  have hSecond : EndStatement.exec P (t+2) (e+1) m₁ = EndStatement.exec P (t+1) (e+2) m₂ := by
    have hf (x : ℤ) (hx : x < 44) : m₁ x = m x := Function.update_of_ne (by omega) _ _
    simpa [m₂,hf 12 (by decide),hf 7 (by decide),hs] using selectorInitStore_at P m₁ (e+1) (t+1) 12 7 h₁
  have hThird : EndStatement.exec P (t+1) (e+2) m₂ =
      EndStatement.exec P t (e+3) (selectorDepthStored m p s o) := by
    have hf (x : ℤ) (hx : x < 44) : m₂ x = m x := by
      rw [show m₂ x = m₁ x from Function.update_of_ne (by omega) _ _]
      exact Function.update_of_ne (by omega) _ _
    simpa only [hf 13 (by decide),hf 8 (by decide),ho,selectorDepthStored,m₂,m₁,Nat.add_assoc] using
      selectorInitStore_at P m₂ (e+2) t 13 8 h₂
  exact hFirst.trans (hSecond.trans hThird)

structure SelectorDepthState {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (j : ℕ) (m : ℤ → BitVec w) : Prop where
  pow : m 6 = BitVec.ofInt w (a^(j+1):ℕ)
  space : m 7 = BitVec.ofInt w (selectorTraceSpace a b j)
  offset : m 8 = BitVec.ofInt w (selectorTraceOffset a b j)
  count : m 9 = BitVec.ofInt w (SelectorGeneratorConfig.recordCount a b j)
  counter : m 10 = BitVec.ofInt w ((j:ℤ)-c.depth)
  powerPtr : m 11 = BitVec.ofInt w (c.power+j)
  spacePtr : m 12 = BitVec.ofInt w (c.space+j)
  offsetPtr : m 13 = BitVec.ofInt w (c.offset+j)
  band : m 14 = BitVec.ofInt w (1+2*(b:ℤ))
  unit : m 1 = 1
  negative : (m 4).toInt < 0
  left : m 39 = BitVec.ofInt w a
  right : m 33 = BitVec.ofInt w b

private theorem SelectorDepthState.frame {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m m' : ℤ → BitVec w} (h : SelectorDepthState c j m)
    (hf : ∀ x : ℤ, x < 44 → m' x = m x) : SelectorDepthState c j m' := by
  constructor
  · exact (hf 6 (by decide)).trans h.pow
  · exact (hf 7 (by decide)).trans h.space
  · exact (hf 8 (by decide)).trans h.offset
  · exact (hf 9 (by decide)).trans h.count
  · exact (hf 10 (by decide)).trans h.counter
  · exact (hf 11 (by decide)).trans h.powerPtr
  · exact (hf 12 (by decide)).trans h.spacePtr
  · exact (hf 13 (by decide)).trans h.offsetPtr
  · exact (hf 14 (by decide)).trans h.band
  · exact (hf 1 (by decide)).trans h.unit
  · rw [hf 4 (by decide)]; exact h.negative
  · exact (hf 39 (by decide)).trans h.left
  · exact (hf 33 (by decide)).trans h.right

private theorem selectorDepthAdvance_frame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (hx : x < 6 ∨ 14 ≤ x ∧ x ≠ 15) :
    selectorDepthAdvance.foldl SelectorRegisterOp.apply m x = m x := by
  simp [selectorDepthAdvance,SelectorRegisterOp.apply,Function.update_of_ne
    (show x ≠ 6 by omega),Function.update_of_ne (show x ≠ 7 by omega),
    Function.update_of_ne (show x ≠ 8 by omega),Function.update_of_ne (show x ≠ 9 by omega),
    Function.update_of_ne (show x ≠ 10 by omega),Function.update_of_ne (show x ≠ 11 by omega),
    Function.update_of_ne (show x ≠ 12 by omega),Function.update_of_ne (show x ≠ 13 by omega),
    Function.update_of_ne (show x ≠ 15 by omega)]

theorem SelectorDepthState.advance {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m : ℤ → BitVec w} (h : SelectorDepthState c j m) :
    SelectorDepthState c (j+1) (selectorDepthAdvance.foldl SelectorRegisterOp.apply m) := by
  have ha : a^(j+2) = a^(j+1)*a := pow_succ _ _
  have hi : (j:ℤ)+1-c.depth = ((j:ℤ)-c.depth)+1 := by ring
  have hCount : ((SelectorGeneratorConfig.recordCount a b (j+1):ℕ):ℤ) =
      b*(SelectorGeneratorConfig.recordCount a b j:ℕ)+(1+2*(b:ℤ))*(a^(j+1):ℕ) := by
    simp only [SelectorGeneratorConfig.recordCount,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.pow,h.left,ha,
      -BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.space,h.right,h.pow,
      selectorTraceSpace,-BitVec.ofInt_natCast,← BitVec.ofInt_mul,← BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.space,h.right,
      selectorTraceOffset,-BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.count,h.right,h.band,h.pow,
      hCount,-BitVec.ofInt_natCast,← BitVec.ofInt_mul,← BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.counter,h.unit,hi,
      BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.powerPtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.spacePtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.offsetPtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · exact (selectorDepthAdvance_frame m 14 (by decide)).trans h.band
  · exact (selectorDepthAdvance_frame m 1 (by decide)).trans h.unit
  · rw [selectorDepthAdvance_frame m 4 (by decide)]; exact h.negative
  · exact (selectorDepthAdvance_frame m 39 (by decide)).trans h.left
  · exact (selectorDepthAdvance_frame m 33 (by decide)).trans h.right


/-- The initialization requires a separate column for each depth-table
value, leaving cells 44 and 45 for the evaluator. -/
structure SelectorDepthTableLayout {w a b : ℕ} (c : SelectorGeneratorConfig w a b) : Prop where
  powerLow : 46 ≤ c.power
  spaceStart : c.power+c.depth ≤ c.space
  offsetStart : c.space+c.depth ≤ c.offset
  stackStart : c.offset+c.depth ≤ c.stack

private theorem SelectorDepthState.counter_toInt {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m : ℤ → BitVec w} (h : SelectorDepthState c j m) (hj : j ≤ c.depth) :
    (m 10).toInt = (j:ℤ)-c.depth := by
  have hp : (0:ℤ) < 2^(w-1) := by positivity
  have hfit := c.depthFit
  have hpos := c.wordWidth
  rw [h.counter,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]

private theorem selectorDepthInitLoop_step {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (j t : ℕ) (hj : j < c.depth)
    (hfit : c.stack ≤ (2:ℤ)^(w-1)) (hstate : SelectorDepthState c j m) :
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    ∃ next, EndStatement.exec P (t+15) e m = EndStatement.exec P t e next ∧
      SelectorDepthState c (j+1) next ∧
      next (c.power+j) = BitVec.ofInt w (a^(j+1):ℕ) ∧
      next (c.space+j) = BitVec.ofInt w (selectorTraceSpace a b j) ∧
      next (c.offset+j) = BitVec.ofInt w (selectorTraceOffset a b j) ∧
      ∀ x : ℤ, (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) →
        x ≠ c.power+j → x ≠ c.space+j → x ≠ c.offset+j → next x = m x := by
  let e := before.length
  let P := before ++ selectorDepthInitLoop e ++ after
  let pre := before ++ selectorInitJump 10 (e+2) ++ selectorInitJump 4 (e+16)
  let pre' := pre ++ selectorDepthStores
  let pre'' := pre' ++ selectorDepthAdvance.map SelectorRegisterOp.instr
  let post := selectorInitJump 4 e ++ after
  let stored := selectorDepthStored m (c.power+j) (c.space+j) (c.offset+j)
  let next := selectorDepthAdvance.foldl SelectorRegisterOp.apply stored
  have head : pre.length = e+2 := by simp [pre,e,selectorInitJump]
  have hslen : pre'.length = e+5 := by simp [pre',head,selectorDepthStores,Nat.add_assoc]
  have halen : pre''.length = e+15 := by simp [pre'',hslen,selectorDepthAdvance,Nat.add_assoc]
  have hp := c.powerAddress j hj
  have hs := c.spaceAddress j hj
  have ho := c.offsetAddress j hj
  have hword := c.wordWidth
  have hpow : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
  have hp' : (m 11).toInt = c.power+j := by
    rw [hstate.powerPtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hs' : (m 12).toInt = c.space+j := by
    rw [hstate.spacePtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have ho' : (m 13).toInt = c.offset+j := by
    rw [hstate.offsetPtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hgate : (m 10).toInt < 0 := by rw [hstate.counter_toInt (by omega)]; omega
  have hpf : before ++ selectorInitJump 10 (e+2) ++
      (selectorInitJump 4 (e+16) ++ selectorDepthStores ++
      selectorDepthAdvance.map SelectorRegisterOp.instr ++ post) = P := by
    simp only [P,selectorDepthInitLoop,post,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have hfirst : EndStatement.exec P (t+15) e m = EndStatement.exec P (t+14) pre.length m := by
    have h := selectorInitJump_continue before
      (selectorInitJump 4 (e+16) ++ selectorDepthStores ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++ post)
      m 10 (e+2) (t+14)
    rw [hpf,if_pos hgate] at h
    simpa only [head] using h
  have hstore : EndStatement.exec P (t+14) pre.length m = EndStatement.exec P (t+11) pre'.length stored := by
    have hcode : pre ++ selectorDepthStores ++ (selectorDepthAdvance.map SelectorRegisterOp.instr ++ post) = P := by
      simpa only [pre,List.append_assoc] using hpf
    have h := selectorDepthStores_continue pre (selectorDepthAdvance.map SelectorRegisterOp.instr ++ post)
      m (c.power+j) (c.space+j) (c.offset+j) (t+11) ⟨hp.1,hs.1,ho.1⟩ hp' hs' ho'
    rw [hcode] at h
    simpa only [head,hslen,stored] using h
  have hAdvance : EndStatement.exec P (t+11) pre'.length stored = EndStatement.exec P (t+1) pre''.length next := by
    have hcode : pre' ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++ post = P := by
      simpa only [pre',pre,List.append_assoc] using hpf
    have h := SelectorRegisterOp.run_continue pre' post selectorDepthAdvance stored (t+1)
    simp only [hcode,show selectorDepthAdvance.length = 10 from rfl] at h
    simpa only [hslen,halen,next] using h
  have hStoredSmall (x : ℤ) (hx : x < 44) : stored x = m x := by
    simp only [stored,selectorDepthStored,
      Function.update_of_ne (by omega : x ≠ c.power+j),
      Function.update_of_ne (by omega : x ≠ c.space+j),
      Function.update_of_ne (by omega : x ≠ c.offset+j)]
  have hNext := (hstate.frame hStoredSmall).advance
  have hlast : EndStatement.exec P (t+1) pre''.length next = EndStatement.exec P t e next := by
    have hcode : pre'' ++ selectorInitJump 4 e ++ after = P := by
      simpa only [pre'',pre',pre,post,List.append_assoc] using hpf
    have h := selectorInitJump_continue pre'' after next 4 e t
    rw [hcode,if_pos hNext.negative] at h
    exact h
  have hps := layout.spaceStart
  have hso := layout.offsetStart
  refine ⟨next,hfirst.trans (hstore.trans (hAdvance.trans hlast)),hNext,?_,?_,?_,?_⟩
  · rw [show next (c.power+j) = stored (c.power+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.pow,Function.update_of_ne
      (by omega : c.power+j ≠ c.space+j),Function.update_of_ne (by omega : c.power+j ≠ c.offset+j)]
  · rw [show next (c.space+j) = stored (c.space+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.space,Function.update_of_ne (by omega : c.space+j ≠ c.offset+j)]
  · rw [show next (c.offset+j) = stored (c.offset+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.offset]
  · intro x hx hx₁ hx₂ hx₃
    exact (selectorDepthAdvance_frame stored x hx).trans
      (by simp [stored,selectorDepthStored,Function.update_of_ne hx₁,Function.update_of_ne hx₂,
        Function.update_of_ne hx₃])


private def SelectorDepthPrefix {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (j : ℕ) (m : ℤ → BitVec w) : Prop :=
  ∀ n : ℕ, n < j →
    m (c.power+n) = BitVec.ofInt w (a^(n+1):ℕ) ∧
    m (c.space+n) = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    m (c.offset+n) = BitVec.ofInt w (selectorTraceOffset a b n)

private theorem selectorDepthInitLoop_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (j left t : ℕ) (hj : j+left = c.depth)
    (hfit : c.stack ≤ (2:ℤ)^(w-1)) (hstate : SelectorDepthState c j m)
    (hprefix : SelectorDepthPrefix c j m) :
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    ∃ next, EndStatement.exec P (t+(15*left+2)) e m = EndStatement.exec P t (e+16) next ∧
      SelectorDepthState c c.depth next ∧ c.Tables next ∧
      ∀ x : ℤ, (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) →
        (x < c.power ∨ c.offset+c.depth ≤ x) → next x = m x := by
  induction left generalizing j m with
  | zero =>
    have he : j = c.depth := by omega
    subst j
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    let pre := before ++ selectorInitJump 10 (e+2)
    let post := selectorDepthStores ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++
      selectorInitJump 4 e ++ after
    have hpre : pre.length = e+1 := by simp [pre,e,selectorInitJump]
    have hcode : pre ++ selectorInitJump 4 (e+16) ++ post = P := by
      simp only [P,selectorDepthInitLoop,pre,post,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    have hc : ¬(m 10).toInt < 0 := by rw [hstate.counter_toInt (by omega),sub_self]; omega
    have h₁ := selectorInitJump_continue before (selectorInitJump 4 (e+16) ++ post) m 10 (e+2) (t+1)
    have hc' : before ++ selectorInitJump 10 (e+2) ++ (selectorInitJump 4 (e+16) ++ post) = P := by
      simpa only [pre,List.append_assoc] using hcode
    rw [hc',if_neg hc] at h₁
    have h₂ := selectorInitJump_continue pre post m 4 (e+16) t
    rw [hcode,if_pos hstate.negative,hpre] at h₂
    exact ⟨m,h₁.trans h₂,hstate,hprefix,fun _ _ _ => rfl⟩
  | succ left ih =>
    have hlt : j < c.depth := by omega
    have hps := layout.spaceStart
    have hso := layout.offsetStart
    obtain ⟨mid,he,hmid,hp,hs,ho,hf⟩ :=
      selectorDepthInitLoop_step c layout before after m j (t+(15*left+2)) hlt hfit hstate
    have hprefix' : SelectorDepthPrefix c (j+1) mid := by
      intro n hn
      by_cases he : n = j
      · subst n
        exact ⟨hp,hs,ho⟩
      · have hnj : n < j := by omega
        have hp' := (c.powerAddress n (by omega)).1
        have hs' := (c.spaceAddress n (by omega)).1
        have ho' := (c.offsetAddress n (by omega)).1
        obtain ⟨hp',hs',ho'⟩ : mid (c.power+n) = m (c.power+n) ∧
            mid (c.space+n) = m (c.space+n) ∧ mid (c.offset+n) = m (c.offset+n) := by
          exact ⟨hf _ (by omega) (by omega) (by omega) (by omega),
            hf _ (by omega) (by omega) (by omega) (by omega),
            hf _ (by omega) (by omega) (by omega) (by omega)⟩
        obtain ⟨h₁,h₂,h₃⟩ := hprefix n hnj
        exact ⟨hp'.trans h₁,hs'.trans h₂,ho'.trans h₃⟩
    obtain ⟨next,he',hn,ht,hf'⟩ := ih mid (j+1) (by omega) hmid hprefix'
    refine ⟨next,?_,hn,ht,?_⟩
    · have htime : t+(15*left+2)+15 = t+(15*(left+1)+2) := by rw [Nat.mul_succ]; omega
      simpa only [htime] using he.trans he'
    · intro x hx ho'
      exact (hf' x hx ho').trans (hf x hx (by omega) (by omega) (by omega))


/-- Scalar inputs are in fixed argument registers. The initialized counters,
stack, depth-table columns and record stream need not be supplied. -/
structure SelectorInitArguments {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (m : ℤ → BitVec w) (base inputBase inputStride : ℕ) : Prop where
  temporary : m 5 = BitVec.ofInt w c.temp
  base : m 16 = BitVec.ofInt w base
  inputBase : m 17 = BitVec.ofInt w inputBase
  inputStride : m 18 = BitVec.ofInt w inputStride
  depth : m 19 = BitVec.ofInt w c.depth
  stack : m 21 = BitVec.ofInt w c.stack
  space : m 31 = BitVec.ofInt w c.space
  offset : m 32 = BitVec.ofInt w c.offset
  right : m 33 = BitVec.ofInt w b
  coefficient : m 34 = BitVec.ofInt w c.coefficient
  zeroCell : m 35 = BitVec.ofInt w c.zero
  left : m 39 = BitVec.ofInt w a
  power : m 42 = BitVec.ofInt w c.power
  record : m 44 = BitVec.ofInt w c.records

def selectorInitSeedOps : List SelectorRegisterOp :=
  [.sub 2 1 1, .sub 4 2 1, .add 41 1 1, .add 6 39 2, .add 7 1 2, .add 8 2 2,
   .add 9 1 2, .sub 10 2 19, .add 11 42 2, .add 12 31 2, .add 13 32 2, .add 14 33 33,
   .add 14 14 1, .add 20 21 2, .add 0 44 2]

def selectorInitSeed : List EndStatement.Instr :=
  .one 1 :: selectorInitSeedOps.map SelectorRegisterOp.instr

private def selectorInitSeedState {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorInitSeedOps.foldl SelectorRegisterOp.apply (Function.update m 1 1)

private theorem selectorInitSeed_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) :
    let P := before ++ selectorInitSeed ++ after
    EndStatement.exec P (t+16) before.length m =
      EndStatement.exec P t (before.length+16) (selectorInitSeedState m) := by
  let e := before.length
  let P := before ++ selectorInitSeed ++ after
  let m' := Function.update m 1 (1:BitVec w)
  let pre := before ++ [EndStatement.Instr.one 1]
  have hcode : pre ++ selectorInitSeedOps.map SelectorRegisterOp.instr ++ after = P := by
    simp [pre,P,selectorInitSeed,List.append_assoc]
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hat : P.getD e .reject = .one 1 := by
    simp [P,e,selectorInitSeed,List.append_assoc,List.getD]
  have hfirst : EndStatement.exec P (t+16) e m = EndStatement.exec P (t+15) pre.length m' := by
    rw [show t+16 = (t+15)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+15) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show m' x = _ from Function.update_apply ..]
  have hlast : EndStatement.exec P (t+15) pre.length m' =
      EndStatement.exec P t (e+16) (selectorInitSeedState m) := by
    have h := SelectorRegisterOp.run_continue pre after selectorInitSeedOps m' t
    rw [hcode] at h
    simpa only [show selectorInitSeedOps.length = 15 from rfl,hpre,m',selectorInitSeedState,Nat.add_assoc] using h
  exact hfirst.trans hlast

private theorem selectorInitSeed_frame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (hx : x ∉ ([0,1,2,4,6,7,8,9,10,11,12,13,14,20,41] : List ℤ)) :
    selectorInitSeedState m x = m x := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hx
  obtain ⟨h0,h1,h2,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h20,h41⟩ := hx
  simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,
    h0,h1,h2,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h20,h41]

private theorem selectorInitSeed_regs {w a b base ib stride : ℕ} {c : SelectorGeneratorConfig w a b}
    (m : ℤ → BitVec w) (args : SelectorInitArguments c m base ib stride) :
    let next := selectorInitSeedState m
    SelectorDepthState c 0 next ∧ c.Registers next ∧
      next 20 = BitVec.ofInt w c.stack ∧ next 0 = BitVec.ofInt w c.records := by
  let next := selectorInitSeedState m
  have h0 : next 0 = BitVec.ofInt w c.records := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.record]
  have h1 : next 1 = 1 := by simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
  have h2 : next 2 = 0 := by simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
  have h4 : next 4 = BitVec.ofInt w (-1) := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,BitVec.ofInt_neg]
  have h20 : next 20 = BitVec.ofInt w c.stack := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.stack]
  have h41 : next 41 = BitVec.ofInt w 2 := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
    change BitVec.ofInt w 1 + BitVec.ofInt w 1 = BitVec.ofInt w 2
    rw [← BitVec.ofInt_add]
    rfl
  have hneg : (next 4).toInt < 0 := by
    have hp : (0:ℤ) < 2^(w-1) := by positivity
    have hw := c.wordWidth
    rw [h4,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hleft : next 39 = BitVec.ofInt w a := (selectorInitSeed_frame m 39 (by decide)).trans args.left
  have hright : next 33 = BitVec.ofInt w b := (selectorInitSeed_frame m 33 (by decide)).trans args.right
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h1,hneg,hleft,hright⟩,?_,h20,h0⟩
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.left]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,selectorTraceSpace]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,selectorTraceOffset]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,SelectorGeneratorConfig.recordCount]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.depth,BitVec.ofInt_neg]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.power]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.space]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.offset]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.right,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add, two_mul,add_comm]
    change BitVec.ofInt w ((b:ℤ)+b)+BitVec.ofInt w 1 = _
    rw [← BitVec.ofInt_add]
  · intro x v hx
    simp only [SelectorGeneratorConfig.fixed,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h1
    · exact h2
    · exact h4
    · exact (selectorInitSeed_frame m 5 (by decide)).trans args.temporary
    · exact (selectorInitSeed_frame m 21 (by decide)).trans args.stack
    · exact (selectorInitSeed_frame m 31 (by decide)).trans args.space
    · exact (selectorInitSeed_frame m 32 (by decide)).trans args.offset
    · exact hright
    · exact (selectorInitSeed_frame m 34 (by decide)).trans args.coefficient
    · exact (selectorInitSeed_frame m 35 (by decide)).trans args.zeroCell
    · exact hleft
    · exact h41
    · exact (selectorInitSeed_frame m 42 (by decide)).trans args.power


def selectorInitCountOps : List SelectorRegisterOp := [.sub 45 2 9]

def selectorInitInitialRegs : List ℤ := [2,19,16,17,18,2]

def selectorInitFinish : List EndStatement.Instr :=
  selectorInitCountOps.map SelectorRegisterOp.instr ++ [.store 35 2] ++
    selectorStackPushWords selectorInitInitialRegs

private theorem selectorInitFinish_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t base ib stride : ℕ)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < (2:ℤ)^(w-1))
    (hstack : c.stack+6 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w c.stack) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hzaddr : m 35 = BitVec.ofInt w c.zero)
    (hcount : m 9 = BitVec.ofInt w (SelectorGeneratorConfig.recordCount a b c.depth))
    (hn : m 19 = BitVec.ofInt w c.depth) (hb : m 16 = BitVec.ofInt w base)
    (hi : m 17 = BitVec.ofInt w ib) (hs : m 18 = BitVec.ofInt w stride)
    (hdisjoint : c.zero < c.stack) :
    let P := before ++ selectorInitFinish ++ after
    ∃ next, EndStatement.exec P (t+14) before.length m = EndStatement.exec P t (before.length+14) next ∧
      SelectorStackLoaded next c.stack (c.initialTasks base ib stride) ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)) ∧
      next c.zero = 0 ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 45 → x ≠ c.zero → (x < c.stack ∨ c.stack+6 ≤ x) → next x = m x := by
  let e := before.length
  let P := before ++ selectorInitFinish ++ after
  let pre := before ++ selectorInitCountOps.map SelectorRegisterOp.instr
  let pre' := pre ++ [EndStatement.Instr.store 35 2]
  let post := selectorStackPushWords selectorInitInitialRegs ++ after
  let mid := selectorInitCountOps.foldl SelectorRegisterOp.apply m
  let ready := Function.update mid c.zero (0:BitVec w)
  let result := selectorPushWordsState ready c.stack selectorInitInitialRegs
  have hlow := c.stackLow
  have hw := c.wordWidth
  have hpre : pre.length = e+1 := by simp [pre,e,selectorInitCountOps]
  have hpre' : pre'.length = e+2 := by simp [pre',hpre,Nat.add_assoc]
  have hprog : pre ++ [EndStatement.Instr.store 35 2] ++ post = P := by
    simp [P,selectorInitFinish,pre,post,List.append_assoc]
  have hm (x : ℤ) (hx : x ≠ 45) : mid x = m x := by
    simp [mid,selectorInitCountOps,SelectorRegisterOp.apply,hx]
  have hr (x : ℤ) (hx : x ≠ 45) (hx' : x ≠ c.zero) : ready x = m x := by
    exact (Function.update_of_ne hx' _ _).trans (hm x hx)
  have hraw := SelectorRegisterOp.run_continue before (.store 35 2::post) selectorInitCountOps m (t+13)
  have hfirst : EndStatement.exec P (t+14) e m = EndStatement.exec P (t+13) pre.length mid := by
    have hcode : before ++ selectorInitCountOps.map SelectorRegisterOp.instr ++
        (.store 35 2::post) = P := by
      simpa only [pre,List.append_assoc,List.singleton_append] using hprog
    rw [hcode] at hraw
    simpa only [show selectorInitCountOps.length = 1 from rfl,hpre,mid,Nat.add_assoc] using hraw
  have hzeroAddr : (mid 35).toInt = c.zero := by
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    rw [hm 35 (by decide),hzaddr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) hzeroHi]
  have hat : P.getD pre.length .reject = .store 35 2 := by
    rw [← hprog]
    simp [List.getD,List.append_assoc]
  have hsecond : EndStatement.exec P (t+13) pre.length mid =
      EndStatement.exec P (t+12) pre'.length ready := by
    have hh := selectorInitStore_at P mid pre.length (t+12) 35 2 hat
    rw [hzeroAddr,hm 2 (by decide),hzero] at hh
    simpa only [ready,hpre,hpre',Nat.add_assoc] using hh
  obtain ⟨he,hptr',hframe⟩ := selectorStackPushWords_continue pre' after ready
    selectorInitInitialRegs c.stack t (by omega) (by omega) (by simpa [selectorInitInitialRegs] using hstack)
    ((hr 20 (by decide) (by omega)).trans hptr) ((hr 1 (by decide) (by omega)).trans hone)
  have hend : EndStatement.exec P (t+12) pre'.length ready =
      EndStatement.exec P t (e+14) result := by
    have hcode : pre' ++ selectorStackPushWords selectorInitInitialRegs ++ after = P := by
      simpa only [pre',post,List.append_assoc] using hprog
    rw [hcode] at he
    simpa [hpre',selectorInitInitialRegs,result,Nat.add_assoc] using he
  have hframe' (x : ℤ) (hx : x ≠ 20) (ho : x < c.stack ∨ c.stack+6 ≤ x) : result x = ready x :=
    hframe x hx (by simpa [selectorInitInitialRegs] using ho)
  refine ⟨result,hfirst.trans (hsecond.trans hend),⟨?_,?_⟩,?_,?_,?_⟩
  · simpa [SelectorGeneratorConfig.initialTasks,selectorInitInitialRegs,result] using hptr'
  · let task := SelectorBuildTask.visit c.depth base ib stride
    change SelectorStackData result c.stack task.words
    have hdata : selectorInitInitialRegs.map ready = task.words.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
      simp [selectorInitInitialRegs,task,SelectorBuildTask.words,hzero,hn,hb,hi,hs,
        hr 2 (by decide) (by omega),hr 19 (by decide) (by omega),hr 16 (by decide) (by omega),
        hr 17 (by decide) (by omega),hr 18 (by decide) (by omega)]
    have hregs (r : ℤ) (h : r ∈ selectorInitInitialRegs) : r < 44 ∧ r ≠ 20 := by
      simp [selectorInitInitialRegs] at h
      rcases h with h|h|h|h|h <;> omega
    intro i
    have hlen : selectorInitInitialRegs.length = task.words.length := by simp [selectorInitInitialRegs]
    have hj : i.val < selectorInitInitialRegs.length := by rw [hlen]; exact i.isLt
    let j : Fin selectorInitInitialRegs.length := ⟨i.val,hj⟩
    have hval := congrArg (fun l : List (BitVec w) => l[i.val]?) hdata
    have hi := i.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.map_some,Option.some.injEq] at hval
    exact (selectorPushWordsState_data ready c.stack selectorInitInitialRegs j hregs hlow).trans hval
  · have hh : 45 < c.stack := by omega
    rw [hframe' 45 (by decide) (Or.inl hh)]
    change ready 45 = _
    rw [show ready 45 = mid 45 from Function.update_of_ne (by omega) _ _]
    simp [mid,selectorInitCountOps,SelectorRegisterOp.apply,hzero,hcount,BitVec.ofInt_neg]
  · rw [hframe' c.zero (by omega) (Or.inl hdisjoint)]
    exact Function.update_self ..
  · intro x hx hy hz hstack
    exact (hframe' x hx hstack).trans (hr x hy hz)


/-- Fixed setup block for one transform. The number of executed loop
iterations is the depth in argument register 19. -/
def selectorTransformInit (entry : ℕ) : List EndStatement.Instr :=
  [selectorInitSeed,selectorDepthInitLoop (entry+16),selectorInitFinish].flatten

theorem selectorTransformInit_length (entry : ℕ) :
    (selectorTransformInit entry).length = 46 := by
  simp [selectorTransformInit,selectorInitSeed,selectorInitSeedOps,selectorInitFinish,
    selectorInitCountOps,selectorInitInitialRegs]

private theorem selectorFixedRegister_range {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {x v : ℤ} (hx : (x,v) ∈ c.fixed) :
    (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) ∧ x < 44 ∧ x ≠ 20 := by
  simp [SelectorGeneratorConfig.fixed] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

/-- From raw scalar argument registers, initialize the stack, configuration
registers, depth tables, negative record count, and zero data cell. -/
theorem selectorTransformInit_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ)
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hstack : c.stack+6 < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power) :
    let e := before.length
    let P := before ++ selectorTransformInit e ++ after
    ∃ next,
      EndStatement.exec P (t+(15*c.depth+32)) e m = EndStatement.exec P t (e+46) next ∧
      SelectorStackLoaded next c.stack (c.initialTasks base inputBase inputStride) ∧
      c.Registers next ∧ c.Tables next ∧ next 0 = BitVec.ofInt w c.records ∧
      next 44 = BitVec.ofInt w c.records ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)) ∧
      next c.zero = 0 ∧
      ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → (x < c.power ∨ c.offset+c.depth ≤ x) →
        (x < c.stack ∨ c.stack+6 ≤ x) → x ≠ c.zero → next x = m x := by
  let e := before.length
  let P := before ++ selectorTransformInit e ++ after
  let pre := before ++ selectorInitSeed
  let pre' := pre ++ selectorDepthInitLoop (e+16)
  let post := selectorInitFinish ++ after
  let seed := selectorInitSeedState m
  have hpre : pre.length = e+16 := by simp [pre,e,selectorInitSeed,selectorInitSeedOps]
  have hpre' : pre'.length = e+32 := by simp [pre',hpre,Nat.add_assoc]
  have hprog : pre ++ selectorDepthInitLoop pre.length ++ post = P := by
    rw [hpre]
    simp [P,pre,post,selectorTransformInit,List.append_assoc]
  have hseed : EndStatement.exec P (t+(15*c.depth+32)) e m =
      EndStatement.exec P (t+14+(15*c.depth+2)) pre.length seed := by
    have hh := selectorInitSeed_continue before (selectorDepthInitLoop (e+16) ++ post)
      (t+14+(15*c.depth+2)) m
    have hcode : before ++ selectorInitSeed ++ (selectorDepthInitLoop (e+16) ++ post) = P := by
      simpa only [pre,hpre,List.append_assoc] using hprog
    rw [hcode] at hh
    have htime : t+14+(15*c.depth+2)+16 = t+(15*c.depth+32) := by omega
    simpa only [htime,hpre,seed] using hh
  obtain ⟨hseedState,hseedRegs,hseedStack,hseedCursor⟩ := selectorInitSeed_regs m args
  obtain ⟨mid,hloop,hfinal,hTables,hframe⟩ := selectorDepthInitLoop_continue c layout pre post seed
    0 c.depth (t+14) (by simp) (by omega) hseedState (by simp [SelectorDepthPrefix])
  have hLoop : EndStatement.exec P (t+14+(15*c.depth+2)) pre.length seed =
      EndStatement.exec P (t+14) pre'.length mid := by
    rw [hprog] at hloop
    simpa only [hpre,hpre',Nat.add_assoc] using hloop
  have hMidRegs : c.Registers mid := by
    intro x v hx
    obtain ⟨hStable,hSmall,_⟩ := selectorFixedRegister_range hx
    have hp := layout.powerLow
    exact (hframe x hStable (Or.inl (by omega))).trans (hseedRegs x v hx)
  have hSmall (x : ℤ) (hx : x < 46) (hs : x < 6 ∨ 14 ≤ x ∧ x ≠ 15)
      (he : x ∉ ([0,1,2,4,6,7,8,9,10,11,12,13,14,20,41] : List ℤ)) : mid x = m x := by
    have hp := layout.powerLow
    exact (hframe x hs (Or.inl (by omega))).trans (selectorInitSeed_frame m x he)
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStack := layout.stackStart
  have hzStack : c.zero < c.stack := by omega
  have hpc : mid 20 = BitVec.ofInt w c.stack := (hframe 20 (by decide) (Or.inl (by omega))).trans hseedStack
  have hz : mid 2 = 0 := hMidRegs 2 0 (by simp [SelectorGeneratorConfig.fixed])
  obtain ⟨next,hend,hLoaded,hCount,hZero,hEndFrame⟩ :=
    selectorInitFinish_continue c pre' after mid t base inputBase inputStride hzero.1
      (by omega) hstack hpc hfinal.unit hz (hMidRegs 35 _ (by simp [SelectorGeneratorConfig.fixed]))
      hfinal.count
      ((hSmall 19 (by decide) (by decide) (by decide)).trans args.depth)
      ((hSmall 16 (by decide) (by decide) (by decide)).trans args.base)
      ((hSmall 17 (by decide) (by decide) (by decide)).trans args.inputBase)
      ((hSmall 18 (by decide) (by decide) (by decide)).trans args.inputStride) hzStack
  have hEnd : EndStatement.exec P (t+14) pre'.length mid =
      EndStatement.exec P t (e+46) next := by
    have hcode : pre' ++ selectorInitFinish ++ after = P := by
      simpa only [pre',post,hpre,List.append_assoc] using hprog
    rw [hcode] at hend
    simpa only [hpre',Nat.add_assoc] using hend
  refine ⟨next,hseed.trans (hLoop.trans hEnd),hLoaded,?_,?_,?_,?_,hCount,hZero,?_⟩
  · intro x v hx
    obtain ⟨_,hLow,hp⟩ := selectorFixedRegister_range hx
    exact (hEndFrame x hp (by omega) (by omega) (Or.inl (by omega))).trans (hMidRegs x v hx)
  · intro n hn
    have hp' := c.powerAddress n hn
    have hs' := c.spaceAddress n hn
    have ho' := c.offsetAddress n hn
    have hAddr (x : ℤ) (hx : c.power ≤ x) (hy : x < c.stack) : next x = mid x :=
      hEndFrame x (by omega) (by omega) (by omega) (Or.inl hy)
    obtain ⟨hp'',hs'',ho''⟩ := hTables n hn
    exact ⟨(hAddr _ (by omega) hp'.2).trans hp'',(hAddr _ (by omega) hs'.2).trans hs'',
      (hAddr _ (by omega) ho'.2).trans ho''⟩
  · exact (hEndFrame 0 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans
      ((hframe 0 (by decide) (Or.inl (by omega))).trans hseedCursor)
  · exact (hEndFrame 44 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans
      ((hSmall 44 (by decide) (by decide) (by decide)).trans args.record)
  · intro x hx htbl hstack' hz
    exact (hEndFrame x (by omega) (by omega) hz hstack').trans
      ((hframe x (by omega) htbl).trans (selectorInitSeed_frame m x (by simp; omega)))


/-- Complete fixed transform code with table and stack initialization. -/
def selectorTransformEvaluator (entry : ℕ) : List EndStatement.Instr :=
  selectorTransformInit entry ++ selectorPreparedEvaluator (entry+46)

theorem selectorTransformEvaluator_length (entry : ℕ) :
    (selectorTransformEvaluator entry).length = 265 := by
  simp [selectorTransformEvaluator,selectorTransformInit_length,selectorPreparedEvaluator_length]

def selectorTransformFuel {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : ℕ :=
  15*c.depth+32+c.generatorFuel weight base inputBase inputStride+
    26*SelectorGeneratorConfig.recordCount a b c.depth+5


/-- Input and coefficient data are below the stack and outside the
initialization table columns and the zero cell. -/
def SelectorTransformDataCell {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (x : ℤ) : Prop :=
  46 ≤ x ∧ x < c.stack ∧ (x < c.power ∨ c.offset+c.depth ≤ x) ∧ x ≠ c.zero


end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- The largest input address of a nonempty radix array with this stride. -/
def selectorInputLimit (b depth base stride : ℕ) : ℕ :=
  base+stride*(b^depth-1)

def SelectorWorkWithin (a b workLo workHi depth base : ℕ) : Prop :=
  workLo ≤ base ∧ base+selectorTraceSpace a b depth ≤ workHi

def SelectorInputWithin (b inputLo inputHi depth base stride : ℕ) : Prop :=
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




end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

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
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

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
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! A fixed raw RAM loop for pointwise multiplication of contiguous arrays. -/

namespace APSPResearch

def selectorPointwiseStep : List EndStatement.Instr :=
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


def selectorPointwiseSetup (descriptor : ℤ) : List SelectorRegisterOp :=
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
end

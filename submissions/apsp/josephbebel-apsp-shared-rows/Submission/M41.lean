module

public import Submission.M39
public meta import Submission.M4
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Six scalar cells encode a traversal continuation. Its depth, bases and
counter positions agree with the virtual traversal parameters. -/
def SelectorBuildTask.words : SelectorBuildTask → List ℕ
  | .visit n base ib stride => [0,n,base,ib,stride,0]
  | .children n base ib stride d => [1,n,base,ib,stride,d]
  | .outputs n base index head tail => [2,n,base,index,head,tail]

@[simp] theorem SelectorBuildTask.words_length (task : SelectorBuildTask) :
    task.words.length = 6 := by cases task <;> rfl


def selectorStackPush (src : ℤ) : List EndStatement.Instr :=
  [.store 20 src, .add 20 20 1]

def selectorStackPop (dst : ℤ) : List EndStatement.Instr :=
  [.sub 20 20 1, .load dst 20]

private theorem selectorStack_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

/-- Cell 20 is the cursor above the stack. Each store advances the cursor by
one cell and leaves the remaining memory available to other arenas. -/
theorem selectorStackPush_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (src p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 ≤ p) (hend : p+1 < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPush src ++ after
    let next := Function.update (Function.update m p (m src)) 20 (BitVec.ofInt w (p+1))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) next := by
  let P := before ++ selectorStackPush src ++ after
  let e := before.length
  have hi₀ : P.getD e .reject = .store 20 src :=
    (selectorStack_lookup before (selectorStackPush src) after 0 (by simp [selectorStackPush])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .add 20 20 1 :=
    (selectorStack_lookup before (selectorStackPush src) after 1 (by simp [selectorStackPush])).trans rfl
  have hpow : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hp' : (m 20).toInt = p := by rw [hptr,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  change EndStatement.exec P (t+2) e m = _
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, hi₀]
  change EndStatement.exec P (t+1) (e+1) (fun x => if x = (m 20).toInt then m src else m x) = _
  rw [EndStatement.exec, hi₁]
  change EndStatement.exec P t (e+2) (fun x => if x = 20 then
      (if (20 : ℤ) = (m 20).toInt then m src else m 20) +
      (if (1 : ℤ) = (m 20).toInt then m src else m 1)
    else if x = (m 20).toInt then m src else m x) = _
  simp only [hp',if_neg (by omega : (20:ℤ) ≠ p),
    if_neg (by omega : (1:ℤ) ≠ p)]
  have hinc : m 20 + m 1 = BitVec.ofInt w (p+1) := by
    rw [hptr,hone,BitVec.ofInt_add]
    rfl
  rw [hinc]
  congr 1
  funext x
  rw [Function.update_apply, Function.update_apply]

/-- Pop one word from immediately below the cursor into a caller register. -/
theorem selectorStackPop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (dst p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 < p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPop dst ++ after
    let next := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) dst (m (p-1))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) next := by
  let P := before ++ selectorStackPop dst ++ after
  let e := before.length
  have hi₀ : P.getD e .reject = .sub 20 20 1 :=
    (selectorStack_lookup before (selectorStackPop dst) after 0 (by simp [selectorStackPop])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .load dst 20 :=
    (selectorStack_lookup before (selectorStackPop dst) after 1 (by simp [selectorStackPop])).trans rfl
  have hpow : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hdec : m 20 - m 1 = BitVec.ofInt w (p-1) := by
    rw [hptr,hone,BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
    rfl
  let mid := Function.update m 20 (BitVec.ofInt w (p-1))
  have haddr : (mid 20).toInt = p-1 := by
    dsimp only [mid]
    rw [Function.update_self, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hslot : mid (p-1) = m (p-1) := Function.update_of_ne (by omega) _ _
  change EndStatement.exec P (t+2) e m = _
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, hi₀]
  change EndStatement.exec P (t+1) (e+1) (fun x => if x = 20 then m 20 - m 1 else m x) = _
  rw [hdec]
  simp only [← Function.update_apply (f := m) (a' := 20) (b := BitVec.ofInt w (p-1))]
  change EndStatement.exec P (t+1) (e+1) mid = _
  rw [EndStatement.exec,hi₁]
  change EndStatement.exec P t (e+2) (fun x => if x = dst then mid (mid 20).toInt else mid x) = _
  rw [haddr,hslot]
  congr 1
  funext x
  rw [Function.update_apply]

/-- A fresh child visit releases one unit of pending-stack capacity.
Expanding a visit into its two continuations releases one as well. -/
def SelectorBuildTask.stackRank : SelectorBuildTask → ℕ
  | .visit n .. => 2*n
  | .children n .. | .outputs n .. => 2*n+1

def selectorStackBudget (limit : ℕ) : List SelectorBuildTask → Prop
  | [] => True
  | task::rest => task.stackRank+rest.length ≤ limit ∧ selectorStackBudget limit rest

theorem selectorStackBudget_length {limit : ℕ} {tasks : List SelectorBuildTask}
    (h : selectorStackBudget limit tasks) : tasks.length ≤ limit+1 := by
  cases tasks with
  | nil => simp
  | cons task rest =>
    have ht := h.1
    simp only [List.length_cons]
    omega

theorem selectorStackBudget_step {a b limit : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (h : selectorStackBudget limit (task::rest)) :
    selectorStackBudget limit ((task.step weight).2 ++ rest) := by
  have hrank := h.1
  have hrest := h.2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => exact hrest
    | succ n =>
      simp only [SelectorBuildTask.stackRank] at hrank
      simp only [SelectorBuildTask.step,List.cons_append,List.nil_append,
        selectorStackBudget,SelectorBuildTask.stackRank,List.length_cons]
      exact ⟨by omega, by omega, hrest⟩
  | children n base ib stride digit =>
    simp only [SelectorBuildTask.step]
    split
    · simp only [SelectorBuildTask.stackRank] at hrank
      simp only [List.cons_append,List.nil_append,selectorStackBudget,
        SelectorBuildTask.stackRank,List.length_cons]
      exact ⟨by omega,hrank,hrest⟩
    · exact hrest
  | outputs n base i head tail =>
    simp only [SelectorBuildTask.step]
    split
    · split
      · exact ⟨hrank,hrest⟩
      · exact hrest
    · exact hrest

theorem selectorStackBudget_start (n base inputBase inputStride : ℕ) :
    selectorStackBudget (2*n) [.visit n base inputBase inputStride] := by
  simp [selectorStackBudget,SelectorBuildTask.stackRank]



def selectorStackDispatch (visit children : ℕ) : List EndStatement.Instr :=
  [.sub 28 22 1, .bltz 28 visit, .sub 28 28 1, .bltz 28 children]

private theorem selectorDispatchSub_at {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (d l r : ℤ) (h : P.getD pc .reject = .sub d l r) :
    EndStatement.exec P (t+1) pc m =
      EndStatement.exec P t (pc+1) (Function.update m d (m l-m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P t (pc+1) (fun x => if x = d then m l-m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorDispatchBranch_at {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (d : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz d target) :
    EndStatement.exec P (t+1) pc m =
      EndStatement.exec P t (if (m d).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

private theorem selectorStackSub_one {w : ℕ} (z : ℤ) :
    BitVec.ofInt w z - 1 = BitVec.ofInt w (z-1) := by
  rw [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  rfl

/-- Two sign tests distinguish visit, child and output continuations.
The fall-through address is the output handler. The only clobbered
register is 28. -/
theorem selectorStackDispatch_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (tag : Fin 3) (visit children t : ℕ)
    (hw : 3 ≤ w) (htag : m 22 = BitVec.ofInt w tag.val) (hone : m 1 = 1) :
    let P := before ++ selectorStackDispatch visit children ++ after
    let target := if tag.val = 0 then visit else if tag.val = 1 then children else before.length+4
    let steps := if tag.val = 0 then 2 else 4
    ∃ next, EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target next ∧
      ∀ x : ℤ, x ≠ 28 → next x = m x := by
  let P := before ++ selectorStackDispatch visit children ++ after
  let e := before.length
  let m₁ := Function.update m 28 (m 22-m 1)
  let m₂ := Function.update m₁ 28 (m₁ 28-m₁ 1)
  have hi₀ : P.getD e .reject = .sub 28 22 1 :=
    (selectorStack_lookup before _ after 0 (by simp [selectorStackDispatch])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .bltz 28 visit :=
    (selectorStack_lookup before _ after 1 (by simp [selectorStackDispatch])).trans rfl
  have hi₂ : P.getD (e+2) .reject = .sub 28 28 1 :=
    (selectorStack_lookup before _ after 2 (by simp [selectorStackDispatch])).trans rfl
  have hi₃ : P.getD (e+3) .reject = .bltz 28 children :=
    (selectorStack_lookup before _ after 3 (by simp [selectorStackDispatch])).trans rfl
  have hpowNat := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ w-1 by omega)
  have hpow : (4 : ℤ) ≤ (2 : ℤ)^(w-1) := by exact_mod_cast hpowNat
  have ht := tag.isLt
  have hm₁ : m₁ 28 = BitVec.ofInt w ((tag.val : ℤ)-1) := by
    dsimp only [m₁]
    rw [Function.update_self,htag,hone,selectorStackSub_one]
  have hm₂ : m₂ 28 = BitVec.ofInt w ((tag.val : ℤ)-2) := by
    dsimp only [m₂]
    rw [Function.update_self,hm₁,show m₁ 1 = 1 by simp [m₁,hone],selectorStackSub_one,
      show (tag.val : ℤ)-1-1 = (tag.val : ℤ)-2 by omega]
  have hval₁ : (m₁ 28).toInt = (tag.val : ℤ)-1 := by
    rw [hm₁,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hval₂ : (m₂ 28).toInt = (tag.val : ℤ)-2 := by
    rw [hm₂,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  by_cases ht₀ : tag.val = 0
  · simp only [ht₀,ite_true]
    refine ⟨m₁,?_,fun x hx => Function.update_of_ne hx _ _⟩
    have hj := selectorDispatchBranch_at P (e+1) t m₁ 28 visit hi₁
    rw [if_pos (by rw [hval₁]; omega)] at hj
    exact (selectorDispatchSub_at P e (t+1) m 28 22 1 hi₀).trans hj
  · simp only [ht₀,ite_false]
    refine ⟨m₂,?_,?_⟩
    · have hj := selectorDispatchBranch_at P (e+1) (t+2) m₁ 28 visit hi₁
      rw [if_neg (by rw [hval₁]; omega)] at hj
      have hk := selectorDispatchBranch_at P (e+3) t m₂ 28 children hi₃
      simp only [hval₂,show ((tag.val : ℤ)-2 < 0) ↔ tag.val = 1 by omega] at hk
      exact (selectorDispatchSub_at P e (t+3) m 28 22 1 hi₀).trans
        (hj.trans ((selectorDispatchSub_at P (e+2) (t+1) m₁ 28 28 1 hi₂).trans hk))
    · intro x hx
      simp [m₂,m₁,Function.update_of_ne hx]






def selectorStackPushWords (regs : List ℤ) : List EndStatement.Instr :=
  regs.flatMap selectorStackPush

def selectorStackPopWords (regs : List ℤ) : List EndStatement.Instr :=
  regs.flatMap selectorStackPop

@[simp] theorem selectorStackPushWords_length (regs : List ℤ) :
    (selectorStackPushWords regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp [selectorStackPushWords,selectorStackPush,List.flatMap_cons,Nat.mul_succ,
      show (rs.flatMap selectorStackPush).length = 2*rs.length from ih, Nat.add_comm]
    omega

@[simp] theorem selectorStackPopWords_length (regs : List ℤ) :
    (selectorStackPopWords regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp [selectorStackPopWords,selectorStackPop,List.flatMap_cons,Nat.mul_succ,
      show (rs.flatMap selectorStackPop).length = 2*rs.length from ih, Nat.add_comm]
    omega

def selectorPushWordsState {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r::rs =>
    selectorPushWordsState (Function.update (Function.update m p (m r)) 20
      (BitVec.ofInt w (p+1))) (p+1) rs

def selectorPopWordsState {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r::rs =>
    selectorPopWordsState (Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r
      (m (p-1))) (p-1) rs

theorem selectorStackPushWords_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 ≤ p) (hend : p+regs.length < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPushWords regs ++ after
    let next := selectorPushWordsState m p regs
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) next ∧
    next 20 = BitVec.ofInt w (p+regs.length) ∧
    (∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → next x = m x) := by
  induction regs generalizing before m p with
  | nil => exact ⟨rfl, by simpa [selectorPushWordsState] using hptr, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    let mid := Function.update (Function.update m p (m r)) 20 (BitVec.ofInt w (p+1))
    have hcast : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hcast] at hend
    have h := selectorStackPush_continue before (selectorStackPushWords rs ++ after)
      m r p (t+2*rs.length) hw hp (by omega) hptr hone
    have hmid : mid 20 = BitVec.ofInt w (p+1) := Function.update_self ..
    have hstay (x : ℤ) (h₁ : x ≠ 20) (h₂ : x ≠ p) : mid x = m x := by
      simp only [mid,Function.update_of_ne h₁,Function.update_of_ne h₂]
    obtain ⟨hr,hptr',hframe⟩ :=
      ih (before ++ selectorStackPush r) mid (p+1) (by omega) (by omega) hmid
        ((hstay 1 (by decide) (by omega)).trans hone)
    change _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simpa [selectorStackPushWords,List.flatMap_cons,selectorPushWordsState,List.append_assoc,
        Nat.mul_succ, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,selectorStackPush] using
        h.trans (show EndStatement.exec _ _ (before.length+2) mid = _ from
          by simpa [List.append_assoc,Nat.add_assoc,selectorStackPush,selectorStackPushWords,mid] using hr)
    · simpa [selectorPushWordsState, hcast, add_assoc,add_left_comm,add_comm] using hptr'
    · intro x hx ho
      rw [hcast] at ho
      change selectorPushWordsState mid (p+1) rs x = _
      rw [hframe x hx (by omega),hstay x hx (by omega)]

theorem selectorStackPopWords_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21+regs.length ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1) :
    let P := before ++ selectorStackPopWords regs ++ after
    let next := selectorPopWordsState m p regs
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) next ∧
    next 20 = BitVec.ofInt w (p-regs.length) ∧
    (∀ x : ℤ, x ≠ 20 → x ∉ regs → next x = m x) := by
  induction regs generalizing before m p with
  | nil => exact ⟨rfl, by simpa [selectorPopWordsState] using hptr, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    have hcast : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hcast] at hp
    have h := selectorStackPop_continue before (selectorStackPopWords rs ++ after)
      m r p (t+2*rs.length) hw (by omega) hend hptr hone
    have hmid : mid 20 = BitVec.ofInt w (p-1) := by
      simp [mid,Function.update_of_ne (Ne.symm (hregs r List.mem_cons_self).1)]
    have hstay (x : ℤ) (h₁ : x ≠ 20) (h₂ : x ≠ r) : mid x = m x := by
      simp only [mid,Function.update_of_ne h₁,Function.update_of_ne h₂]
    obtain ⟨hr,hptr',hframe⟩ :=
      ih (before ++ selectorStackPop r) mid (p-1) (by omega) (by omega) hmid
        ((hstay 1 (by decide) (Ne.symm (hregs r List.mem_cons_self).2)).trans hone)
        (fun x hx => hregs x (List.mem_cons_of_mem _ hx))
    change _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simpa [selectorStackPopWords,List.flatMap_cons,selectorPopWordsState,List.append_assoc,
        Nat.mul_succ, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,selectorStackPop] using
        h.trans (show EndStatement.exec _ _ (before.length+2) mid = _ from
          by simpa [List.append_assoc,Nat.add_assoc,selectorStackPop,selectorStackPopWords,mid] using hr)
    · have he : p-1-(rs.length:ℤ) = p-((r::rs).length:ℤ) := by rw [hcast]; omega
      simpa only [selectorPopWordsState,he] using hptr'
    · intro x hx ho
      change selectorPopWordsState mid (p-1) rs x = _
      rw [hframe x hx (by simp_all),hstay x hx (by simp_all)]


def selectorStackTaskRegs : List ℤ := [22,23,24,25,26,27]

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Arithmetic on fixed registers used to prepare emitter and stack fields. -/
inductive SelectorRegisterOp
  | add (dst left right : ℤ)
  | mul (dst left right : ℤ)
  | sub (dst left right : ℤ)
  | load (dst address : ℤ)

namespace SelectorRegisterOp

def instr : SelectorRegisterOp → EndStatement.Instr
  | .add d l r => .add d l r
  | .mul d l r => .mul d l r
  | .sub d l r => .sub d l r
  | .load d r => .load d r

def apply {w : ℕ} (m : ℤ → BitVec w) : SelectorRegisterOp → ℤ → BitVec w
  | .add d l r => Function.update m d (m l+m r)
  | .mul d l r => Function.update m d (m l*m r)
  | .sub d l r => Function.update m d (m l-m r)
  | .load d r => Function.update m d (m (m r).toInt)

theorem run_continue {w : ℕ} (pre post : List EndStatement.Instr)
    (ops : List SelectorRegisterOp) (m : ℤ → BitVec w) (t : ℕ) :
    let P := pre ++ ops.map instr ++ post
    EndStatement.exec P (t+ops.length) pre.length m =
      EndStatement.exec P t (pre.length+ops.length) (ops.foldl apply m) := by
  induction ops generalizing pre m with
  | nil => simp
  | cons op ops ih =>
    let P := pre ++ (op::ops).map instr ++ post
    have hlookup : P.getD pre.length .reject = op.instr := by
      simp [P,List.getD,List.append_assoc]
    change EndStatement.exec P (t+(op::ops).length) pre.length m =
      EndStatement.exec P t (pre.length+(op::ops).length) ((op::ops).foldl apply m)
    have hfirst : EndStatement.exec P (t+(op::ops).length) pre.length m =
        EndStatement.exec P (t+ops.length) (pre.length+1) (op.apply m) := by
      cases op
      all_goals
        simp only [List.length_cons,← Nat.add_assoc,EndStatement.exec,hlookup,instr,apply]
        congr 1
        funext x
        rw [Function.update_apply]
    rw [hfirst]
    simpa [P,List.append_assoc, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih (pre++[op.instr]) (op.apply m)

end SelectorRegisterOp

/-- The leaf handler takes base and input addresses directly from the visit frame. -/
def selectorPrepareLeaf : List SelectorRegisterOp := [.add 8 24 2, .add 7 25 2, .add 10 35 2]

theorem selectorPrepareLeaf_regs {w : ℕ} (m : ℤ → BitVec w) (hzero : m 2 = 0) :
    let q := selectorPrepareLeaf.foldl SelectorRegisterOp.apply m
    q 8 = m 24 ∧ q 7 = m 25 ∧ q 10 = m 35 ∧
    (∀ x : ℤ, x ≠ 8 → x ≠ 7 → x ≠ 10 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

/-- Read the depth-indexed space and offset from a two-column table, with
registers 31 and 32 holding the table bases. -/
def selectorPrepareDepth : List SelectorRegisterOp :=
  [.add 28 31 23, .load 29 28, .add 28 32 23, .load 30 28]

theorem selectorPrepareDepth_regs {w : ℕ} (a b n : ℕ) (spaceTable offsetTable : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w)
    (hs : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (ho : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hn : m 23 = BitVec.ofInt w n)
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n)) :
    let q := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
    q 29 = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    q 30 = BitVec.ofInt w (selectorTraceOffset a b n) ∧
    (∀ x : ℤ, x ≠ 28 → x ≠ 29 → x ≠ 30 → q x = m x) := by
  have hp : 0 ≤ (2:ℤ)^(w-1) := by positivity
  have eSpace : (BitVec.ofInt w spaceTable + BitVec.ofInt w n).toInt = spaceTable+n := by
    rw [← BitVec.ofInt_add, BitVec.toInt_ofInt_eq_self hw (by omega) hs.2]
  have eOffset : (BitVec.ofInt w offsetTable + BitVec.ofInt w n).toInt = offsetTable+n := by
    rw [← BitVec.ofInt_add, BitVec.toInt_ofInt_eq_self hw (by omega) ho.2]
  have hSafeS : spaceTable+n ≠ 28 := by
    omega
  have hSafeO : offsetTable+n ≠ 28 ∧ offsetTable+n ≠ 29 := by
    omega
  change _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,-BitVec.ofInt_natCast,-BitVec.toInt_add,
      hst,hn,eSpace,hSafeS,hspace]
  · simp [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,-BitVec.ofInt_natCast,-BitVec.toInt_add,
      hst,hot,hn,eOffset,hSafeO.1,hSafeO.2,hoffset]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareDepth,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

/-- Child frame arithmetic leaves the parent continuation registers live
and computes the visit payload in registers 36 through 38. -/
def selectorPrepareChild : List SelectorRegisterOp :=
  [.mul 36 27 29, .add 36 24 36, .mul 37 26 27, .add 37 25 37, .mul 38 26 33]

/-- Dot fields for the first child, destination and coefficient row. -/
def selectorPrepareOutput : List SelectorRegisterOp :=
  [.sub 3 2 33, .mul 6 26 33, .add 6 34 6, .add 7 24 30, .add 7 7 27,
    .mul 8 33 29, .add 8 24 8, .add 8 8 25, .add 9 29 2]


theorem selectorPrepareChild_regs {w : ℕ} (m : ℤ → BitVec w)
    (a b n base ib stride d : ℕ) (hd : d < b)
    (hbase : m 24 = BitVec.ofInt w base) (hib : m 25 = BitVec.ofInt w ib)
    (hstride : m 26 = BitVec.ofInt w stride) (hdigit : m 27 = BitVec.ofInt w d)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n)) (hb : m 33 = BitVec.ofInt w b) :
    let q := selectorPrepareChild.foldl SelectorRegisterOp.apply m
    q 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) ∧
    q 37 = BitVec.ofInt w (ib+stride*d : ℕ) ∧ q 38 = BitVec.ofInt w (stride*b : ℕ) ∧
    (∀ x : ℤ, x ≠ 36 → x ≠ 37 → x ≠ 38 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hbase,hdigit,hspace,
      selectorTraceChildBase, -BitVec.ofInt_natCast,← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hib,hstride,hdigit,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hstride,hb,
      -BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareChild,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

theorem selectorPrepareOutput_regs {w : ℕ} (m : ℤ → BitVec w)
    (a b n base index head tail : ℕ) (coeff : ℤ) (hi : index < a^(n+1))
    (hzero : m 2 = 0) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m 30 = BitVec.ofInt w (selectorTraceOffset a b n))
    (hb : m 33 = BitVec.ofInt w b) (hcoeff : m 34 = BitVec.ofInt w coeff) :
    let q := selectorPrepareOutput.foldl SelectorRegisterOp.apply m
    q 3 = BitVec.ofInt w (-(b:ℤ)) ∧ q 6 = BitVec.ofInt w (coeff+head*b) ∧
    q 7 = BitVec.ofInt w (base+selectorTraceOffset a b n+tail : ℕ) ∧
    q 8 = BitVec.ofInt w (selectorTraceAddress a b (n+1) base ⟨index,hi⟩) ∧
    q 9 = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    (∀ x : ℤ, x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hzero,hb,BitVec.ofInt_neg]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hhead,hb,hcoeff,
      ← BitVec.ofInt_mul, -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hbase,hoffset,htail,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hspace,hb,hbase,hindex,
      selectorTraceAddress,selectorTraceOffset, ← BitVec.ofInt_mul, -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hspace,hzero]
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅
    simp [selectorPrepareOutput,SelectorRegisterOp.apply,hx₁,hx₂,hx₃,hx₄,hx₅]


def selectorVisitLeafHandler : List EndStatement.Instr :=
  selectorPrepareLeaf.map SelectorRegisterOp.instr ++ selectorEmitLeaf

theorem selectorVisitLeafHandler_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    let P := before ++ selectorVisitLeafHandler ++ after
    ∃ result, EndStatement.exec P (t+15) before.length m =
        EndStatement.exec P t (before.length+15) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  let mid := selectorPrepareLeaf.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareLeaf.map SelectorRegisterOp.instr
  obtain ⟨hd,hs,hz',hframe⟩ := selectorPrepareLeaf_regs m hzero
  have hmid (x : ℤ) (hx : x ≠ 8) (hy : x ≠ 7) (hz : x ≠ 10) :
      mid x = m x := hframe x hx hy hz
  obtain ⟨result,he,hptr',hloaded,hf⟩ :=
    selectorEmitLeaf_continue pre after mid p dst src zero t hw hp hend
      ((hmid 0 (by decide) (by decide) (by decide)).trans hptr)
      ((hmid 1 (by decide) (by decide) (by decide)).trans hone)
      ((hmid 2 (by decide) (by decide) (by decide)).trans hzero)
      (hd.trans hdst) (hs.trans hsrc) (hz'.trans hz)
  refine ⟨result,?_,hptr',hloaded,?_⟩
  · let P := before ++ selectorVisitLeafHandler ++ after
    have hpre : pre.length = before.length+3 := by simp [pre,selectorPrepareLeaf]
    have hrun : EndStatement.exec P (t+15) before.length m =
        EndStatement.exec P (t+12) pre.length mid := by
      simpa [P,selectorVisitLeafHandler,List.append_assoc,hpre,mid,
        show selectorPrepareLeaf.length = 3 from rfl] using
        SelectorRegisterOp.run_continue before (selectorEmitLeaf ++ after) selectorPrepareLeaf m (t+12)
    have he' : EndStatement.exec P (t+12) pre.length mid =
        EndStatement.exec P t (before.length+15) result := by
      simpa [P,selectorVisitLeafHandler,pre,List.append_assoc,Nat.add_assoc,
        show selectorPrepareLeaf.length = 3 from rfl] using he
    exact hrun.trans he'
  · intro x h0 h7 h8 h10 hout
    exact (hf x h0 hout).trans (hframe x h8 h7 h10)

def selectorOutputHandler (entry : ℕ) : List EndStatement.Instr :=
  selectorPrepareOutput.map SelectorRegisterOp.instr ++ selectorEmitDotProgram (entry+9)

theorem selectorOutputHandler_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base index head tail : ℕ) (p temp coeff : ℤ) (t : ℕ)
    (hi : index < a^(n+1))
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (hbase : m 24 = BitVec.ofInt w base) (hindex : m 25 = BitVec.ofInt w index)
    (hhead : m 26 = BitVec.ofInt w head) (htail : m 27 = BitVec.ofInt w tail)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m 30 = BitVec.ofInt w (selectorTraceOffset a b n))
    (hb : m 33 = BitVec.ofInt w b) (hcoeff : m 34 = BitVec.ofInt w coeff) :
    let P := before ++ selectorOutputHandler before.length ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ result, EndStatement.exec P (t+(29*b+23)) before.length m =
        EndStatement.exec P t (before.length+51) result ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val)
          (src+i.val*selectorTraceSpace a b n) dst)) ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x := by
  let mid := selectorPrepareOutput.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareOutput.map SelectorRegisterOp.instr
  have hpre : pre.length = before.length+9 := by simp [pre,selectorPrepareOutput]
  obtain ⟨hcnt,hrow,hsrc,hdst,hstride,hframe⟩ :=
    selectorPrepareOutput_regs m a b n base index head tail coeff hi
      hzero hbase hindex hhead htail hspace hoffset hb hcoeff
  have hmid (x : ℤ) (hx : x ≠ 3) (hy : x ≠ 6) (hz : x ≠ 7)
      (hx' : x ≠ 8) (hy' : x ≠ 9) : mid x = m x := hframe x hx hy hz hx' hy'
  obtain ⟨result,he,hptr',hstop,hclear,hterms,hf⟩ :=
    selectorEmitDotProgram_continue pre after mid b p temp (coeff+head*b)
      (base+selectorTraceOffset a b n+tail : ℕ) (selectorTraceAddress a b (n+1) base ⟨index,hi⟩)
      (selectorTraceSpace a b n) t hw hp hend
      ((hmid 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
      ((hmid 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((hmid 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
      hcnt (by rw [hmid 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hjump)
      ((hmid 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans htemp)
      hrow hsrc hdst hstride
  refine ⟨result,?_,hptr',hclear,hterms,?_⟩
  · let P := before ++ selectorOutputHandler before.length ++ after
    have hrun : EndStatement.exec P (t+(29*b+23)) before.length m =
        EndStatement.exec P (t+(29*b+14)) pre.length mid := by
      simpa [P,selectorOutputHandler,List.append_assoc,Nat.add_assoc,hpre,mid,
        show selectorPrepareOutput.length = 9 from rfl] using
        SelectorRegisterOp.run_continue before (selectorEmitDotProgram (before.length+9) ++ after)
          selectorPrepareOutput m (t+(29*b+14))
    have he' : EndStatement.exec P (t+(29*b+14)) pre.length mid =
        EndStatement.exec P t (before.length+51) result := by
      rw [hpre] at he ⊢
      simpa [P,selectorOutputHandler,pre,List.append_assoc,Nat.add_assoc,
        show selectorPrepareOutput.length = 9 from rfl] using he
    exact hrun.trans he'
  · intro x h0 h3 h6 h7 h8 h9 hout
    exact (hf x h0 h3 h6 h7 hout).trans (hframe x h3 h6 h7 h8 h9)


def selectorTaskGuard (left right : ℤ) (yes : ℕ) : List EndStatement.Instr :=
  [.sub 28 left right, .bltz 28 yes]

/-- The same checked signed comparison serves the depth, digit and output
bounds. The signed-fit premise applies only to the difference. -/
theorem selectorTaskGuard_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right l r : ℤ) (yes t : ℕ)
    (hw : 0 < w) (hlo : -((2:ℤ)^(w-1)) ≤ l-r) (hhi : l-r < (2:ℤ)^(w-1))
    (hl : m left = BitVec.ofInt w l) (hr : m right = BitVec.ofInt w r) :
    let P := before ++ selectorTaskGuard left right yes ++ after
    let next := Function.update m 28 (BitVec.ofInt w (l-r))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (if l < r then yes else before.length+2) next := by
  let pre := before ++ [EndStatement.Instr.sub 28 left right]
  let P := before ++ selectorTaskGuard left right yes ++ after
  let next := Function.update m 28 (BitVec.ofInt w (l-r))
  have hv : m left-m right = BitVec.ofInt w (l-r) := by
    rw [hl,hr,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
  have hfirst : EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P (t+1) pre.length next := by
    simpa [pre,P,next,selectorTaskGuard,SelectorRegisterOp.instr,SelectorRegisterOp.apply,hv,
      List.append_assoc] using
      SelectorRegisterOp.run_continue before (.bltz 28 yes :: after) [.sub 28 left right] m (t+1)
  have hat : P.getD pre.length .reject = .bltz 28 yes := by
    have hp : P = pre ++ .bltz 28 yes :: after := by simp [P,pre,selectorTaskGuard,List.append_assoc]
    simp [hp,List.getD]
  have hd : (next 28).toInt = l-r := by
    dsimp only [next]
    rw [Function.update_self,BitVec.toInt_ofInt_eq_self hw hlo hhi]
  change EndStatement.exec P (t+2) before.length m = _
  rw [hfirst,EndStatement.exec,hat]
  change EndStatement.exec P t (if (next 28).toInt < 0 then yes else pre.length+1) next = _
  rw [hd]
  simp [sub_neg,pre,Nat.add_assoc,P,next,List.append_assoc]

def selectorPrepareCarry : List SelectorRegisterOp :=
  [.add 10 26 2, .add 11 27 2, .sub 12 26 39, .sub 13 2 39, .add 14 25 2]

theorem selectorPrepareCarry_regs {w : ℕ} (m : ℤ → BitVec w) (a index head tail : ℕ)
    (hzero : m 2 = 0) (ha : m 39 = BitVec.ofInt w a)
    (hidx : m 25 = BitVec.ofInt w index) (hh : m 26 = BitVec.ofInt w head)
    (ht : m 27 = BitVec.ofInt w tail) :
    let q := selectorPrepareCarry.foldl SelectorRegisterOp.apply m
    q 10 = BitVec.ofInt w head ∧ q 11 = BitVec.ofInt w tail ∧
    q 12 = BitVec.ofInt w ((head:ℤ)-a) ∧ q 13 = BitVec.ofInt w (-(a:ℤ)) ∧
    q 14 = BitVec.ofInt w index ∧
    ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → q x = m x := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hh,hzero]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,ht,hzero]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hh,ha,-BitVec.ofInt_natCast,
      BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_neg,BitVec.ofInt_add]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hzero,ha,BitVec.ofInt_neg]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hidx,hzero]
  · intro x h₁ h₂ h₃ h₄ h₅
    simp [selectorPrepareCarry,SelectorRegisterOp.apply,h₁,h₂,h₃,h₄,h₅]

def selectorCommitCarry : List SelectorRegisterOp := [.add 25 14 2, .add 26 10 2, .add 27 11 2]

theorem selectorCommitCarry_regs {w : ℕ} (m : ℤ → BitVec w) (hzero : m 2 = 0) :
    let q := selectorCommitCarry.foldl SelectorRegisterOp.apply m
    q 25 = m 14 ∧ q 26 = m 10 ∧ q 27 = m 11 ∧
    ∀ x : ℤ, x ≠ 25 → x ≠ 26 → x ≠ 27 → q x = m x := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · intro x h₁ h₂ h₃
    simp [selectorCommitCarry,SelectorRegisterOp.apply,h₁,h₂,h₃]


def selectorOutputAdvance (entry : ℕ) : List EndStatement.Instr :=
  selectorPrepareCarry.map SelectorRegisterOp.instr ++ selectorRankCarry (entry+5) ++
    selectorCommitCarry.map SelectorRegisterOp.instr

/-- Advance the output continuation in its stack registers, with a fixed
sequence of code and an input-dependent sign branch. -/
theorem selectorOutputAdvance_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a index head tail t : ℕ)
    (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hhead : head < a)
    (hone : m 1 = 1) (hzero : m 2 = 0) (ha : m 39 = BitVec.ofInt w a)
    (hidx : m 25 = BitVec.ofInt w index) (hh : m 26 = BitVec.ofInt w head)
    (ht : m 27 = BitVec.ofInt w tail) :
    let P := before ++ selectorOutputAdvance before.length ++ after
    let steps := if head+1 < a then 4 else 7
    let rank := selectorNextRank a head tail
    ∃ result, EndStatement.exec P (t+(8+steps)) before.length m =
        EndStatement.exec P t (before.length+15) result ∧
      result 25 = BitVec.ofInt w ((index:ℤ)+1) ∧ result 26 = BitVec.ofInt w rank.1 ∧
      result 27 = BitVec.ofInt w rank.2 ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        x ≠ 25 → x ≠ 26 → x ≠ 27 → result x = m x := by
  let mid := selectorPrepareCarry.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareCarry.map SelectorRegisterOp.instr
  let post := selectorCommitCarry.map SelectorRegisterOp.instr ++ after
  let pre' := pre ++ selectorRankCarry pre.length
  let P := before ++ selectorOutputAdvance before.length ++ after
  let steps := if head+1 < a then 4 else 7
  have hpre : pre.length = before.length+5 := by simp [pre,selectorPrepareCarry]
  have hpre' : pre'.length = before.length+12 := by simp [pre',hpre,selectorRankCarry]
  obtain ⟨rh,rt,rg,rr,ri,hframe⟩ := selectorPrepareCarry_regs m a index head tail hzero ha hidx hh ht
  have hkeep (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) : mid x = m x := hframe x hx₁ hx₂ hx₃ hx₄ hx₅
  obtain ⟨s,he,sh,st,_,si,hf⟩ :=
    selectorRankCarry_continue pre post mid a head tail index (t+3) hw hhead ha'
      ((hkeep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((hkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
      rh rt rg rr ri
  have szero : s 2 = 0 := (hf 2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
  obtain ⟨ci,ch,ct,hcf⟩ := selectorCommitCarry_regs s szero
  let result := selectorCommitCarry.foldl SelectorRegisterOp.apply s
  refine ⟨result,?_,ci.trans si,ch.trans sh,ct.trans st,?_⟩
  · have hrun : EndStatement.exec P (t+(8+steps)) before.length m =
        EndStatement.exec P (t+3+steps) pre.length mid := by
      have h := SelectorRegisterOp.run_continue before (selectorRankCarry (before.length+5) ++ post)
        selectorPrepareCarry m (t+3+steps)
      have htime : t+3+steps+5 = t+(8+steps) := by omega
      simpa [P,hpre,post,selectorOutputAdvance,List.append_assoc,mid,htime,
        show selectorPrepareCarry.length = 5 from rfl] using h
    have hcarry : EndStatement.exec P (t+3+steps) pre.length mid =
        EndStatement.exec P (t+3) pre'.length s := by
      have hprog : pre ++ selectorRankCarry pre.length ++ post = P := by
        simp [P,pre,post,hpre,selectorOutputAdvance,List.append_assoc]
      have hpc : pre.length+7 = pre'.length := by rw [hpre,hpre']
      simpa only [hprog,hpc,steps] using he
    have hfinish : EndStatement.exec P (t+3) pre'.length s =
        EndStatement.exec P t (before.length+15) result := by
      have hprog : pre' ++ selectorCommitCarry.map SelectorRegisterOp.instr ++ after = P := by
        simp [P,pre',pre,hpre,selectorOutputAdvance,List.append_assoc]
      simpa [hprog,hpre',Nat.add_assoc,result,show selectorCommitCarry.length = 3 from rfl] using
        SelectorRegisterOp.run_continue pre' after selectorCommitCarry s t
    exact hrun.trans (hcarry.trans hfinish)
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
    exact (hcf x hx₆ hx₇ hx₈).trans ((hf x hx₁ hx₂ hx₃ hx₅).trans
      (hframe x hx₁ hx₂ hx₃ hx₄ hx₅))

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

def selectorDriverBranch (target : ℕ) : List EndStatement.Instr :=
  [.bltz 4 target]

def selectorDriverRegs (ops : List SelectorRegisterOp) : List EndStatement.Instr :=
  ops.map SelectorRegisterOp.instr

def selectorPowerOps : List SelectorRegisterOp := [.add 28 42 23, .load 43 28]

def selectorDriverPowerRead : List EndStatement.Instr :=
  selectorDriverRegs selectorPowerOps

def selectorEnterRegs : List ℤ := [41,23,24,2,2,2,1,23,24,25,26,2]

def selectorEnterOps : List SelectorRegisterOp := [.sub 23 23 1]

def selectorDriverEnter : List EndStatement.Instr :=
  selectorDriverRegs selectorEnterOps ++ selectorStackPushWords selectorEnterRegs

def selectorChildRegs : List ℤ := [22,23,24,25,26,27,2,23,36,37,38,2]

def selectorChildOps : List SelectorRegisterOp :=
  selectorPrepareDepth ++ selectorPrepareChild ++ [.add 27 27 1]

def selectorDriverChild : List EndStatement.Instr :=
  selectorDriverRegs selectorChildOps ++ selectorStackPushWords selectorChildRegs

def selectorDriverOutputLive (entry : ℕ) : List EndStatement.Instr :=
  [selectorDriverRegs selectorPrepareDepth, selectorOutputHandler (entry+28),
   selectorOutputAdvance (entry+79), selectorStackPushWords selectorStackTaskRegs,
   selectorDriverBranch entry].flatten

def selectorDriverOutputCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorDriverPowerRead, selectorTaskGuard 25 43 (entry+24), selectorDriverBranch entry,
   selectorDriverOutputLive entry].flatten

def selectorDriverVisitCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 23 1 (entry+135), selectorDriverEnter, selectorDriverBranch entry,
   selectorVisitLeafHandler, selectorDriverBranch entry].flatten

def selectorDriverChildCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 27 33 (entry+154), selectorDriverBranch entry,
   selectorDriverChild, selectorDriverBranch entry].flatten

def selectorDriverHandlers (entry : ℕ) : List EndStatement.Instr :=
  selectorDriverOutputCode entry ++ selectorDriverVisitCode entry ++ selectorDriverChildCode entry

def selectorDriverBody (entry : ℕ) : List EndStatement.Instr :=
  selectorStackPopWords selectorStackTaskRegs.reverse ++ selectorStackDispatch (entry+107) (entry+151) ++
    selectorDriverHandlers entry

/-- Main fixed loop for the selector transformation.
The constant in register 4 is negative, registers 1 and 2 are one and zero,
and register 41 holds the output-task tag two. Register 21 contains the
stack base and register 42 contains the base of the output-count table,
with row n holding the number of outputs at depth n+1. -/
def selectorTraversalDriver (entry : ℕ) : List EndStatement.Instr :=
  selectorTaskGuard 21 20 (entry+3) ++ selectorDriverBranch (entry+189) ++ selectorDriverBody entry

theorem selectorTraversalDriver_length (entry : ℕ) :
    (selectorTraversalDriver entry).length = 189 := by
  simp only [selectorTraversalDriver,selectorDriverBody,selectorDriverHandlers,selectorDriverOutputCode,selectorDriverOutputLive,selectorDriverVisitCode,selectorDriverChildCode,selectorDriverBranch,selectorDriverRegs,selectorDriverPowerRead,selectorPowerOps,
    selectorDriverEnter,selectorDriverChild,selectorEnterRegs,selectorEnterOps,selectorChildRegs,selectorChildOps,selectorPrepareDepth,selectorPrepareChild,
    selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,selectorStackDispatch,
    selectorTaskGuard,selectorStackTaskRegs,selectorOutputHandler,selectorPrepareOutput,
    selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,
    selectorEmitDotProgram_length,List.flatten_cons,List.flatten_nil,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_reverse,selectorStackPushWords_length,selectorStackPopWords_length]

private theorem selectorPopWordsState_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have hr : x ≠ r := fun h => hn (List.mem_cons.mpr (Or.inl h))
    have hs : x ∉ rs := fun h => hn (List.mem_cons_of_mem r h)
    rw [selectorPopWordsState,ih _ _ hs,Function.update_of_ne hr,Function.update_of_ne hx]

/-- Reverse position order is used by a pop. No stack address can alias
the register being written or the pointer. -/
theorem selectorPopWordsState_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 44 ∧ r ≠ 20) (hp : 44+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr : r < 44 := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorPopWordsState_frame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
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


private theorem selectorPushWordsState_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (h : x < p ∨ p+regs.length ≤ x) :
    selectorPushWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hlen] at h
    rw [selectorPushWordsState, ih _ _ (by omega), Function.update_of_ne hx,
      Function.update_of_ne (by omega : x ≠ p)]

/-- Push stores the original contents of every source register in increasing
position order. The register bank lies below the entire stack interval. -/
theorem selectorPushWordsState_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length)
    (hreg : ∀ r ∈ regs, r < 44 ∧ r ≠ 20) (hp : 44 ≤ p) :
    selectorPushWordsState m p regs (p+j.val) = m (regs.get j) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    let mid := Function.update (Function.update m p (m r)) 20 (BitVec.ofInt w (p+1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPushWordsState mid (p+1) rs (p+0) = m r
      rw [add_zero,selectorPushWordsState_frame mid _ p rs (by omega) (Or.inl (by omega))]
      exact (Function.update_of_ne (by omega : p ≠ 20) ..).trans (Function.update_self ..)
    · have he : p+((j.val+1:ℕ):ℤ) = (p+1)+(j.val:ℤ) := by push_cast; omega
      change selectorPushWordsState mid (p+1) rs (p+((j.val+1:ℕ):ℤ)) = m (rs.get j)
      rw [he,ih mid (p+1) j hreg' (by omega)]
      obtain ⟨hr,hr'⟩ := hreg' _ (List.get_mem rs j)
      simp only [mid,Function.update_of_ne hr',Function.update_of_ne (by omega : rs.get j ≠ p)]


/-- Empty stack termination takes three instructions and changes only the
comparison scratch register. -/
theorem selectorTraversalDriver_empty {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hbase : m 21 = BitVec.ofInt w p) (hptr : m 20 = BitVec.ofInt w p)
    (hjump : (m 4).toInt < 0) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) (Function.update m 28 0) := by
  let P := before ++ selectorTraversalDriver before.length ++ after
  let pre := before ++ selectorTaskGuard 21 20 (before.length+3)
  let mid := Function.update m 28 (0 : BitVec w)
  have hpre : pre.length = before.length+2 := by simp [pre,selectorTaskGuard]
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hguard : EndStatement.exec P (t+3) before.length m = EndStatement.exec P (t+1) pre.length mid := by
    simpa [P,selectorTraversalDriver,List.append_assoc,mid,hpre] using
      selectorTaskGuard_continue before
        (selectorDriverBranch (before.length+189) ++ selectorDriverBody before.length ++ after)
        m 21 20 p p (before.length+3) (t+1) hw (by rw [sub_self]; omega)
        (by rwa [sub_self]) hbase hptr
  have hat : P.getD pre.length .reject = .bltz 4 (before.length+189) := by
    have hp : P = pre ++ .bltz 4 (before.length+189) :: (selectorDriverBody before.length ++ after) := by
      simp [P,pre,selectorTraversalDriver,selectorDriverBranch,List.append_assoc]
    simp [hp,List.getD]
  have hmid : (mid 4).toInt < 0 := by
    simpa [mid] using hjump
  change EndStatement.exec P (t+3) before.length m = _
  rw [hguard,EndStatement.exec,hat]
  change EndStatement.exec P t (if (mid 4).toInt < 0 then before.length+189 else pre.length+1) mid = _
  simp only [hmid,ite_true]
  rfl


/-- A live dispatch pops a record, retaining the popped fields in the task
registers and jumping to the corresponding fixed handler. -/
theorem selectorTraversalDriver_fetch {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (s p : ℤ) (tag : Fin 3) (t : ℕ)
    (hw : 3 ≤ w) (hbase : 44 ≤ s) (hdepth : s+6 ≤ p)
    (hfit : p < (2:ℤ)^(w-1)) (h₁ : m 1 = 1)
    (hs : m 21 = BitVec.ofInt w s) (hp : m 20 = BitVec.ofInt w p)
    (htag : m (p-6) = BitVec.ofInt w tag.val) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let target := if tag.val = 0 then before.length+107
      else if tag.val = 1 then before.length+151 else before.length+19
    let cost := if tag.val = 0 then 16 else 18
    ∃ next, EndStatement.exec P (t+cost) before.length m = EndStatement.exec P t target next ∧
      next 20 = BitVec.ofInt w (p-6) ∧
      (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let flags := selectorTaskGuard 21 20 (e+3) ++ selectorDriverBranch (e+189)
  let regs := selectorStackTaskRegs.reverse
  let pop := selectorStackPopWords regs
  let dispatch := selectorStackDispatch (e+107) (e+151)
  let prePop := before ++ flags
  let preDispatch := prePop ++ pop
  let post := selectorDriverHandlers e ++ after
  let cost := if tag.val = 0 then 2 else 4
  let mid := Function.update m 28 (BitVec.ofInt w (s-p))
  let popped := selectorPopWordsState mid p regs
  have he₁ : prePop.length = e+3 := by simp [prePop,flags,e,selectorTaskGuard,selectorDriverBranch]
  have hlen : regs.length = 6 := rfl
  have he₂ : preDispatch.length = e+15 := by
    simp [preDispatch,pop,hlen,he₁,Nat.add_assoc]
  have hregs (r : ℤ) (hr : r ∈ regs) : 22 ≤ r ∧ r < 28 := by
    simp [regs,selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hfirst : EndStatement.exec P (t+cost+14) e m =
      EndStatement.exec P (t+cost+12) prePop.length mid := by
    have hsgn : s < p := by omega
    have h := selectorTaskGuard_continue before
      (selectorDriverBranch (e+189) ++ selectorDriverBody e ++ after)
      m 21 20 s p (e+3) (t+cost+12) (by omega) (by omega) (by omega) hs hp
    simpa [P,selectorTraversalDriver,List.append_assoc,mid,he₁,hsgn,e,Nat.add_assoc] using h
  obtain ⟨hpop,hptr,hframe⟩ := selectorStackPopWords_continue prePop (dispatch ++ post)
    mid regs p (t+cost) (by omega) (by rw [hlen]; omega) hfit
    (by simpa [mid] using hp) (by simpa [mid] using h₁)
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
  have hP₂ : prePop ++ pop ++ (dispatch ++ post) = P := by
    simp [P,prePop,pop,dispatch,post,flags,selectorTraversalDriver,selectorDriverBody,List.append_assoc,regs]
  have hpop' : EndStatement.exec P (t+cost+12) prePop.length mid =
      EndStatement.exec P (t+cost) preDispatch.length popped := by
    simpa [hP₂,pop,hlen,preDispatch,popped,he₁,he₂,Nat.add_assoc] using hpop
  have hdata (j : Fin 6) : popped (22+j.val) = m (p-6+j.val) := by
    have hnodup : regs.Nodup := by decide
    have hreg (r : ℤ) (hr : r ∈ regs) : r < 44 ∧ r ≠ 20 := by
      have h := hregs r hr
      omega
    have hh : 44+(regs.length:ℤ) ≤ p := by rw [hlen]; omega
    let k : Fin regs.length := ⟨5-j.val, by rw [hlen]; omega⟩
    have hr : regs.get k = (22:ℤ)+j.val := by fin_cases j <;> rfl
    have hk : (k.val:ℤ) = 5-j.val := by
      have hle : j.val ≤ 5 := by omega
      dsimp [k]
      exact Int.ofNat_sub hle
    have hi : p-1-(k.val:ℤ) = p-6+j.val := by rw [hk]; omega
    have hx : p-6+(j.val:ℤ) ≠ 28 := by omega
    simpa only [popped,hr,hi,mid,Function.update_of_ne hx] using
      selectorPopWordsState_data mid p regs k hnodup hreg hh
  have htag' : popped 22 = BitVec.ofInt w tag.val := by
    have h : popped 22 = m (p-6) := by simpa using hdata ⟨0,by decide⟩
    exact h.trans htag
  have h₁' : popped 1 = 1 := (hframe 1 (by decide) (fun hr => by have h := hregs 1 hr; omega)).trans
    (by simpa [mid] using h₁)
  obtain ⟨next,hexec,hnext⟩ := selectorStackDispatch_continue preDispatch post popped tag
    (e+107) (e+151) t hw htag' h₁'
  have hP₃ : preDispatch ++ dispatch ++ post = P := by
    simp [preDispatch,List.append_assoc] at hP₂ ⊢
    exact hP₂
  refine ⟨next,?_,?_,?_,?_⟩
  · have hfinal : EndStatement.exec P (t+cost) preDispatch.length popped =
        EndStatement.exec P t (if tag.val = 0 then e+107 else if tag.val = 1 then e+151 else e+19) next := by
      simpa [hP₃,dispatch,cost,he₂,Nat.add_assoc] using hexec
    have hc : cost+14 = (if tag.val = 0 then 16 else 18) := by
      simp [cost]; split <;> rfl
    simpa only [Nat.add_assoc,hc] using hfirst.trans (hpop'.trans hfinal)
  · rw [hnext 20 (by decide)]
    simpa [hlen] using hptr
  · intro j
    have hj : (j.val : ℤ) < 6 := by exact_mod_cast j.isLt
    exact (hnext _ (by omega)).trans (hdata j)
  · intro x hx₁ hx₂ hx₃
    exact (hnext x hx₂).trans ((hframe x hx₁ (fun h => by have hh := hregs x h; omega)).trans
      (Function.update_of_ne hx₂ _ _))


private theorem selectorDriverBranch_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (target t : ℕ) (hj : (m 4).toInt < 0) :
    let P := before ++ selectorDriverBranch target ++ after
    EndStatement.exec P (t+1) before.length m = EndStatement.exec P t target m := by
  let P := before ++ selectorDriverBranch target ++ after
  have hat : P.getD before.length .reject = .bltz 4 target := by
    simp [P,selectorDriverBranch,List.append_assoc,List.getD]
  change EndStatement.exec P (t+1) before.length m = EndStatement.exec P t target m
  rw [EndStatement.exec,hat]
  change EndStatement.exec P t (if (m 4).toInt < 0 then target else before.length+1) m = _
  rw [if_pos hj]

def selectorPushPayload {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (payload : List ℕ) : Prop :=
  ∀ j : Fin payload.length, m (p+j.val) = BitVec.ofInt w (payload.get j)

private theorem selectorDriverPush_jump {w : ℕ} (before after : List EndStatement.Instr)
    (ops : List SelectorRegisterOp) (regs : List ℤ) (m : ℤ → BitVec w)
    (p : ℤ) (payload : List ℕ) (target t : ℕ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+regs.length < (2:ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, r < 44 ∧ r ≠ 20)
    (hdata : regs.map (ops.foldl SelectorRegisterOp.apply m) = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)))
    (hptr : (ops.foldl SelectorRegisterOp.apply m) 20 = BitVec.ofInt w p)
    (hone : (ops.foldl SelectorRegisterOp.apply m) 1 = 1)
    (hjump : ((ops.foldl SelectorRegisterOp.apply m) 4).toInt < 0) :
    let P := before ++ selectorDriverRegs ops ++ selectorStackPushWords regs ++ selectorDriverBranch target ++ after
    let result := selectorPushWordsState (ops.foldl SelectorRegisterOp.apply m) p regs
    EndStatement.exec P (t+(ops.length+2*regs.length+1)) before.length m =
      EndStatement.exec P t target result ∧
    result 20 = BitVec.ofInt w (p+regs.length) ∧ selectorPushPayload result p payload ∧
    ∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → result x = (ops.foldl SelectorRegisterOp.apply m) x := by
  let mid := ops.foldl SelectorRegisterOp.apply m
  let P := before ++ selectorDriverRegs ops ++ selectorStackPushWords regs ++ selectorDriverBranch target ++ after
  let pre := before ++ selectorDriverRegs ops
  let pre' := pre ++ selectorStackPushWords regs
  let result := selectorPushWordsState mid p regs
  have he : pre.length = before.length+ops.length := by simp [pre,selectorDriverRegs]
  have he' : pre'.length = pre.length+2*regs.length := by simp [pre']
  have hfirst : EndStatement.exec P (t+(ops.length+2*regs.length+1)) before.length m =
      EndStatement.exec P (t+1+2*regs.length) pre.length mid := by
    have h := SelectorRegisterOp.run_continue before
      (selectorStackPushWords regs ++ selectorDriverBranch target ++ after)
      ops m (t+1+2*regs.length)
    have htime : t+1+2*regs.length+ops.length = t+(ops.length+2*regs.length+1) := by omega
    simpa [P,List.append_assoc,selectorDriverRegs,he,mid,htime] using h
  obtain ⟨hpush,hptr',hframe⟩ := selectorStackPushWords_continue pre
    (selectorDriverBranch target ++ after) mid regs p (t+1) hw (by omega) hend hptr hone
  have hpush' : EndStatement.exec P (t+1+2*regs.length) pre.length mid =
      EndStatement.exec P (t+1) pre'.length result := by
    simpa [P,pre,List.append_assoc,he',result] using hpush
  have hj' : (result 4).toInt < 0 := by change (selectorPushWordsState mid p regs 4).toInt < 0; rw [hframe 4 (by decide) (Or.inl (by omega))]; exact hjump
  have hfinish : EndStatement.exec P (t+1) pre'.length result = EndStatement.exec P t target result := by
    simpa [P,pre',pre,List.append_assoc] using selectorDriverBranch_continue pre' after result target t hj'
  refine ⟨hfirst.trans (hpush'.trans hfinish),hptr',?_,hframe⟩
  intro j
  have hh := congrArg List.length hdata
  simp only [List.length_map] at hh
  have hk : j.val < regs.length := by rw [hh]; exact j.isLt
  let k : Fin regs.length := ⟨j.val, hk⟩
  have hslot := selectorPushWordsState_data mid p regs k hregs hp
  have hval := congrArg (fun l : List (BitVec w) => l[j.val]?) hdata
  have hj := j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
    Option.map_some,Option.some.injEq] at hval
  exact hslot.trans hval


/-- The internal visit replaces a visit at depth n+1 by two continuation
frames. The output continuation is stored first, below the child traversal. -/
theorem selectorDriverEnter_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n base ib stride target t : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    let P := before ++ selectorDriverEnter ++ selectorDriverBranch target ++ after
    let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
    ∃ result, EndStatement.exec P (t+26) before.length m = EndStatement.exec P t target result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let mid := selectorEnterOps.foldl SelectorRegisterOp.apply m
  have hmid (x : ℤ) (hx : x ≠ 23) : mid x = m x := by
    simp [mid,selectorEnterOps,SelectorRegisterOp.apply,hx]
  have hn' : mid 23 = BitVec.ofInt w n := by
    change m 23 - m 1 = _
    rw [hn,h₁,Nat.cast_add,Nat.cast_one,BitVec.ofInt_add]
    change BitVec.ofInt w n + 1 - 1 = _
    rw [BitVec.add_sub_cancel]
  let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
  have hdata : selectorEnterRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorEnterRegs,payload,SelectorBuildTask.words,hn',hmid,h₁,h₂,hbase,hib,hstride,htag]
  have hregs (r : ℤ) (hr : r ∈ selectorEnterRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorEnterRegs] at hr
    rcases hr with h|h|h|h|h|h|h <;> omega
  obtain ⟨he,hptr',hfields,hf⟩ := selectorDriverPush_jump before after selectorEnterOps
    selectorEnterRegs m p payload target t hw hp (by simpa [selectorEnterRegs] using hend)
    hregs hdata ((hmid 20 (by decide)).trans hptr) ((hmid 1 (by decide)).trans h₁)
    (by change (mid 4).toInt < 0; rwa [hmid 4 (by decide)])
  refine ⟨_,?_,?_,hfields,?_⟩
  · simpa [selectorDriverEnter,selectorEnterOps,selectorEnterRegs] using he
  · simpa [selectorEnterRegs] using hptr'
  · intro x h20 h23 hout
    exact (hf x h20 (by simpa [selectorEnterRegs] using hout)).trans (hmid x h23)

/-- The child handler pushes the incremented sibling counter below the
recursive visit. Both recursive input coordinates are computed in the RAM. -/
theorem selectorDriverChild_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base ib stride d target t : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let P := before ++ selectorDriverChild ++ selectorDriverBranch target ++ after
    let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
    ∃ result, EndStatement.exec P (t+35) before.length m = EndStatement.exec P t target result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  let depth := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  let child := selectorPrepareChild.foldl SelectorRegisterOp.apply depth
  let mid := selectorChildOps.foldl SelectorRegisterOp.apply m
  obtain ⟨hs',_,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hdepth (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : depth x = m x :=
    hf x h28 h29 h30
  obtain ⟨hcb,hci,hcs,hcf⟩ := selectorPrepareChild_regs depth a b n base ib stride d hd
    ((hdepth 24 (by decide) (by decide) (by decide)).trans hbase)
    ((hdepth 25 (by decide) (by decide) (by decide)).trans hib)
    ((hdepth 26 (by decide) (by decide) (by decide)).trans hstride)
    ((hdepth 27 (by decide) (by decide) (by decide)).trans hdigit) hs'
    ((hdepth 33 (by decide) (by decide) (by decide)).trans hb)
  have hchild (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : child x = m x :=
    (hcf x h36 h37 h38).trans (hdepth x h28 h29 h30)
  have hmid : mid = Function.update child 27 (child 27+child 1) := by
    simp [mid,child,depth,selectorChildOps,List.foldl_append,SelectorRegisterOp.apply]
  have hkeep (x : ℤ) (h27 : x ≠ 27) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : mid x = m x := by
    rw [hmid,Function.update_of_ne h27,hchild x h28 h29 h30 h36 h37 h38]
  have hd' : mid 27 = BitVec.ofInt w (d+1:ℕ) := by
    rw [hmid,Function.update_self,hchild 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hchild 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdigit,h₁,Nat.cast_add,BitVec.ofInt_add]
    rfl
  let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
  have hdata : selectorChildRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have hw₃₆ : mid 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) := by
      rw [hmid,Function.update_of_ne (by decide : (36:ℤ) ≠ 27)]; exact hcb
    have hw₃₇ : mid 37 = BitVec.ofInt w (ib+stride*d:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (37:ℤ) ≠ 27)]; exact hci
    have hw₃₈ : mid 38 = BitVec.ofInt w (stride*b:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (38:ℤ) ≠ 27)]; exact hcs
    simp [selectorChildRegs,payload,SelectorBuildTask.words,hd',hw₃₆,hw₃₇,hw₃₈,hkeep,
      htag,hn,hbase,hib,hstride,h₂]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorChildRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorChildRegs] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨he,hptr',hfields,hf'⟩ := selectorDriverPush_jump before after selectorChildOps
    selectorChildRegs m p payload target t hw hp (by simpa [selectorChildRegs] using hend)
    hregs hdata
    ((hkeep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
    ((hkeep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁)
    (by change (mid 4).toInt < 0; rwa [hkeep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  refine ⟨_,?_,?_,hfields,?_⟩
  · simpa [selectorDriverChild,selectorChildOps,selectorChildRegs,selectorPrepareDepth,selectorPrepareChild] using he
  · simpa [selectorChildRegs] using hptr'
  · intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
    exact (hf' x h20 (by simpa [selectorChildRegs] using hout)).trans (hkeep x h27 h28 h29 h30 h36 h37 h38)


private def selectorDriverBeforeVisit (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 21 20 (entry+3), selectorDriverBranch (entry+189),
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (entry+107) (entry+151),
   selectorDriverOutputCode entry].flatten

private theorem selectorDriverBeforeVisit_length (entry : ℕ) :
    (selectorDriverBeforeVisit entry).length = 107 := by
  simp only [selectorDriverBeforeVisit,selectorDriverOutputCode,selectorDriverOutputLive,
    selectorDriverBranch,selectorDriverRegs,selectorDriverPowerRead,selectorPowerOps,selectorPrepareDepth,
    selectorStackDispatch,selectorTaskGuard,selectorStackTaskRegs,selectorOutputHandler,
    selectorPrepareOutput,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,
    selectorCommitCarry,selectorEmitDotProgram_length,List.flatten_cons,List.flatten_nil,
    List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_reverse,
    selectorStackPushWords_length,selectorStackPopWords_length]

private theorem selectorDriverVisitCode_length (entry : ℕ) :
    (selectorDriverVisitCode entry).length = 44 := by
  simp only [selectorDriverVisitCode,selectorTaskGuard,selectorDriverEnter,selectorDriverRegs,
    selectorEnterOps,selectorEnterRegs,selectorDriverBranch,selectorVisitLeafHandler,
    selectorPrepareLeaf,selectorEmitLeaf_length,List.flatten_cons,List.flatten_nil,List.length_append,
    List.length_map,List.length_cons,List.length_nil,selectorStackPushWords_length]

private theorem selectorDriver_at_visit (entry : ℕ) :
    selectorTraversalDriver entry =
      selectorDriverBeforeVisit entry ++ selectorDriverVisitCode entry ++ selectorDriverChildCode entry := by
  simp only [selectorTraversalDriver,selectorDriverBeforeVisit,selectorDriverBody,selectorDriverHandlers,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

private theorem selectorDriver_at_child (entry : ℕ) :
    selectorTraversalDriver entry =
      (selectorDriverBeforeVisit entry ++ selectorDriverVisitCode entry) ++ selectorDriverChildCode entry :=
  selectorDriver_at_visit entry

/-- A live internal visit at the driver's actual PC takes 28 instructions
including the depth test and return jump. -/
theorem selectorTraversalDriver_enter {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n base ib stride t : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
    ∃ result, EndStatement.exec P (t+28) (e+107) m = EndStatement.exec P t e result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → x ≠ 28 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeVisit e
  let pre' := pre ++ selectorTaskGuard 23 1 (e+135)
  let post := selectorVisitLeafHandler ++ selectorDriverBranch e ++ selectorDriverChildCode e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w (n:ℤ))
  have hpre : pre.length = e+107 := by simp [pre,e,selectorDriverBeforeVisit_length]
  have hpre' : pre'.length = pre.length+2 := by simp [pre',selectorTaskGuard]
  have hprog : pre ++ selectorTaskGuard 23 1 (e+135) ++
      (selectorDriverEnter ++ selectorDriverBranch e ++ post) = P := by
    simp only [P,selectorDriver_at_visit,pre,post,selectorDriverVisitCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+28) (e+107) m =
      EndStatement.exec P (t+26) pre'.length mid := by
    have h₁' : m 1 = BitVec.ofInt w 1 := h₁
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have hne : ¬((n:ℤ)+1 < 1) := by omega
    have hn' : m 23 = BitVec.ofInt w ((n:ℤ)+1) := by exact_mod_cast hn
    have h := selectorTaskGuard_continue pre (selectorDriverEnter ++ selectorDriverBranch e ++ post)
      m 23 1 ((n:ℤ)+1) 1 (e+135) (t+26) hw (by omega) (by omega) hn' h₁'
    have hp' : pre ++ (selectorTaskGuard 23 1 (e+135) ++
        (selectorDriverEnter ++ (selectorDriverBranch e ++ post))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,hne,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorDriverEnter_continue pre' post mid n base ib stride e t p hw hp hend
      ((hkeep 20 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
      ((hkeep 2 (by decide)).trans h₂) (by rwa [hkeep 4 (by decide)])
      ((hkeep 41 (by decide)).trans htag) ((hkeep 23 (by decide)).trans hn)
      ((hkeep 24 (by decide)).trans hbase) ((hkeep 25 (by decide)).trans hib)
      ((hkeep 26 (by decide)).trans hstride)
  have hprog' : pre' ++ selectorDriverEnter ++ selectorDriverBranch e ++ post = P := by
    simpa only [pre',List.append_assoc] using hprog
  refine ⟨result,hguard.trans (by simpa only [hprog'] using he),hptr',hdata,?_⟩
  intro x h20 h23 h28 hout
  exact (hf x h20 h23 hout).trans (hkeep x h28)


/-- A routed child at the actual driver PC pays the signed digit test and
then performs the two-frame transition before returning to the loop head. -/
theorem selectorTraversalDriver_child {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base ib stride d t : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
    ∃ result, EndStatement.exec P (t+37) (e+151) m = EndStatement.exec P t e result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ (selectorDriverBeforeVisit e ++ selectorDriverVisitCode e)
  let pre' := pre ++ selectorTaskGuard 27 33 (e+154) ++ selectorDriverBranch e
  let mid := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))
  have hpre : pre.length = e+151 := by
    simp [pre,e,selectorDriverBeforeVisit_length,selectorDriverVisitCode_length]
  have hpre' : pre'.length = e+154 := by simp [pre',hpre,selectorTaskGuard,selectorDriverBranch,Nat.add_assoc]
  have hprog : pre ++ selectorTaskGuard 27 33 (e+154) ++
      (selectorDriverBranch e ++ selectorDriverChild ++ selectorDriverBranch e ++ after) = P := by
    simp only [P,selectorDriver_at_child,pre,selectorDriverChildCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+37) (e+151) m =
      EndStatement.exec P (t+35) pre'.length mid := by
    have hlt : (d:ℤ) < b := by exact_mod_cast hd
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre
      (selectorDriverBranch e ++ selectorDriverChild ++ selectorDriverBranch e ++ after)
      m 27 33 d b (e+154) (t+35) hw (by omega) (by omega) hdigit hb
    have hp' : pre ++ (selectorTaskGuard 27 33 (e+154) ++
        (selectorDriverBranch e ++ (selectorDriverChild ++ (selectorDriverBranch e ++ after)))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,hlt,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorDriverChild_continue pre' after mid a b n base ib stride d e t p spaceTable offsetTable
      hw hp hend hd hsp hof ((hkeep 31 (by decide)).trans hst) ((hkeep 32 (by decide)).trans hot)
      ((hkeep _ (by omega)).trans hspace) ((hkeep _ (by omega)).trans hoffset)
      ((hkeep 20 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
      ((hkeep 2 (by decide)).trans h₂) (by rwa [hkeep 4 (by decide)])
      ((hkeep 22 (by decide)).trans htag) ((hkeep 33 (by decide)).trans hb) ((hkeep 23 (by decide)).trans hn)
      ((hkeep 24 (by decide)).trans hbase) ((hkeep 25 (by decide)).trans hib)
      ((hkeep 26 (by decide)).trans hstride) ((hkeep 27 (by decide)).trans hdigit)
  have hprog' : pre' ++ selectorDriverChild ++ selectorDriverBranch e ++ after = P := by
    simpa only [pre',List.append_assoc] using hprog
  refine ⟨result,hguard.trans (by simpa only [hprog'] using he),hptr',hdata,?_⟩
  intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
  exact (hf x h20 h27 h28 h29 h30 h36 h37 h38 hout).trans (hkeep x h28)


/-- A leaf at depth zero makes the actual loop's forward jump to the
fixed leaf emitter, writes one record, and returns to the loop head. -/
theorem selectorTraversalDriver_leaf {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (hn : m 23 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    ∃ result, EndStatement.exec P (t+18) (e+107) m = EndStatement.exec P t e result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → x ≠ 28 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeVisit e
  let gap := selectorTaskGuard 23 1 (e+135) ++ selectorDriverEnter ++ selectorDriverBranch e
  let pre' := pre ++ gap
  let pre'' := pre' ++ selectorVisitLeafHandler
  let post := selectorDriverChildCode e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w (-1))
  have hpre : pre.length = e+107 := by simp [pre,e,selectorDriverBeforeVisit_length]
  have hgap : gap.length = 28 := by
    simp [gap,selectorTaskGuard,selectorDriverEnter,selectorDriverRegs,selectorEnterOps,
      selectorEnterRegs,selectorDriverBranch]
  have hpre' : pre'.length = e+135 := by simp [pre',hgap,hpre,Nat.add_assoc]
  have hleafLen : selectorVisitLeafHandler.length = 15 := by
    simp [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length]
  have hpre'' : pre''.length = pre'.length+15 := by simp [pre'',hleafLen]
  have hprog : pre ++ selectorTaskGuard 23 1 (e+135) ++
      (selectorDriverEnter ++ selectorDriverBranch e ++ selectorVisitLeafHandler ++ selectorDriverBranch e ++ post) = P := by
    simp only [P,selectorDriver_at_visit,pre,post,selectorDriverVisitCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+18) (e+107) m =
      EndStatement.exec P (t+16) pre'.length mid := by
    have h₁' : m 1 = BitVec.ofInt w 1 := h₁
    have hn' : m 23 = BitVec.ofInt w 0 := hn
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre
      (selectorDriverEnter ++ selectorDriverBranch e ++ selectorVisitLeafHandler ++ selectorDriverBranch e ++ post)
      m 23 1 0 1 (e+135) (t+16) hw (by omega) (by omega) hn' h₁'
    have hp' : pre ++ (selectorTaskGuard 23 1 (e+135) ++
        (selectorDriverEnter ++ (selectorDriverBranch e ++ (selectorVisitLeafHandler ++
          (selectorDriverBranch e ++ post))))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorVisitLeafHandler_continue pre' (selectorDriverBranch e ++ post) mid p dst src zero
      (t+1) hw hp hend ((hkeep 0 (by decide)).trans hptr)
      ((hkeep 1 (by decide)).trans h₁) ((hkeep 2 (by decide)).trans h₂)
      ((hkeep 24 (by decide)).trans hdst) ((hkeep 25 (by decide)).trans hsrc)
      ((hkeep 35 (by decide)).trans hz)
  have hprog' : pre' ++ selectorVisitLeafHandler ++ (selectorDriverBranch e ++ post) = P := by
    simpa only [pre',gap,List.append_assoc] using hprog
  have hleaf : EndStatement.exec P (t+16) pre'.length mid = EndStatement.exec P (t+1) pre''.length result := by
    simpa only [hprog',hpre'',Nat.add_assoc] using he
  have hj' : (result 4).toInt < 0 := by
    rw [hf 4 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),hkeep 4 (by decide)]
    exact hjump
  have hfinish : EndStatement.exec P (t+1) pre''.length result = EndStatement.exec P t e result := by
    have hp' : pre'' ++ selectorDriverBranch e ++ post = P := by
      simpa [pre'',List.append_assoc] using hprog'
    simpa only [hp'] using selectorDriverBranch_continue pre'' post result e t hj'
  refine ⟨result,hguard.trans (hleaf.trans hfinish),hptr',hdata,?_⟩
  intro x hx₁ hx₂ hx₃ hx₄ hx₅ hout
  exact (hf x hx₁ hx₂ hx₃ hx₄ hout).trans (hkeep x hx₅)

/-- An exhausted child continuation uses three instructions and allocates
no replacement frame. -/
theorem selectorTraversalDriver_endChildren {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (b d t : ℕ) (hw : 0 < w)
    (hd : b ≤ d) (hfit : (d:ℤ)-b < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    EndStatement.exec P (t+3) (e+151) m =
      EndStatement.exec P t e (Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ (selectorDriverBeforeVisit e ++ selectorDriverVisitCode e)
  let pre' := pre ++ selectorTaskGuard 27 33 (e+154)
  let post := selectorDriverChild ++ selectorDriverBranch e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))
  have hpre : pre.length = e+151 := by
    simp [pre,e,selectorDriverBeforeVisit_length,selectorDriverVisitCode_length]
  have hpre' : pre'.length = pre.length+2 := by simp [pre',selectorTaskGuard]
  have hprog : pre ++ (selectorTaskGuard 27 33 (e+154) ++ (selectorDriverBranch e ++ post)) = P := by
    simp only [P,selectorDriver_at_child,pre,post,selectorDriverChildCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+3) (e+151) m =
      EndStatement.exec P (t+1) pre'.length mid := by
    have hlt : ¬((d:ℤ) < b) := by omega
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre (selectorDriverBranch e ++ post)
      m 27 33 d b (e+154) (t+1) hw (by omega) hfit hdigit hb
    have hp' : pre ++ (selectorTaskGuard 27 33 (e+154) ++ (selectorDriverBranch e ++ post)) = P := hprog
    simpa [hp',hpre,hpre',mid,hlt] using h
  have hprog' : pre' ++ selectorDriverBranch e ++ post = P := by
    simpa only [pre',List.append_assoc] using hprog
  have hj' : (mid 4).toInt < 0 := by simpa [mid] using hjump
  exact hguard.trans (by simpa only [hprog'] using selectorDriverBranch_continue pre' post mid e t hj')


private def selectorDriverBeforeOutput (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 21 20 (entry+3), selectorDriverBranch (entry+189),
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (entry+107) (entry+151)].flatten

private theorem selectorDriverBeforeOutput_length (entry : ℕ) :
    (selectorDriverBeforeOutput entry).length = 19 := by
  simp only [selectorDriverBeforeOutput,selectorTaskGuard,selectorDriverBranch,selectorStackDispatch,
    selectorStackTaskRegs,List.flatten_cons,List.flatten_nil,List.length_append,List.length_cons,List.length_nil,
    List.length_reverse,selectorStackPopWords_length]

private theorem selectorDriver_at_output (entry : ℕ) :
    selectorTraversalDriver entry = selectorDriverBeforeOutput entry ++ selectorDriverOutputCode entry ++
      selectorDriverVisitCode entry ++ selectorDriverChildCode entry := by
  simp only [selectorTraversalDriver,selectorDriverBeforeOutput,selectorDriverBody,selectorDriverHandlers,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

/-- Read the output count from the depth-indexed power table, then either
reach the live output handler or return directly to the loop head. -/
theorem selectorTraversalDriver_outputGate {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a n index t : ℕ) (powTable : ℤ)
    (hw : 0 < w) (hpf : 43 < powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hn : m 23 = BitVec.ofInt w n)
    (hindex : m 25 = BitVec.ofInt w index) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ)) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 4 else 5
    let next := Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
      28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
    EndStatement.exec P (t+cost) (e+19) m = EndStatement.exec P t target next := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeOutput e
  let ppre := pre ++ selectorDriverPowerRead
  let ppost := selectorDriverVisitCode e ++ selectorDriverChildCode e ++ after
  let qpost := selectorDriverBranch e ++ selectorDriverOutputLive e ++ ppost
  let pre' := ppre ++ selectorTaskGuard 25 43 (e+24)
  let mid := selectorPowerOps.foldl SelectorRegisterOp.apply m
  let nxt := Function.update mid 28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hpre : pre.length = e+19 := by simp [pre,e,selectorDriverBeforeOutput_length]
  have hppre : ppre.length = e+21 := by simp [ppre,hpre,selectorDriverPowerRead,selectorDriverRegs,selectorPowerOps]
  have hpre' : pre'.length = e+23 := by simp [pre',hppre,selectorTaskGuard]
  have hprog : pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost)) = P := by
    simp only [P,selectorDriver_at_output,pre,qpost,ppost,selectorDriverOutputCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hp₂ : ppre ++ (selectorTaskGuard 25 43 (e+24) ++ qpost) = P := by
    simpa only [ppre,List.append_assoc] using hprog
  have hd : (m 42 + m 23).toInt = powTable+n := by
    have hp : (0:ℤ) ≤ 2^(w-1) := by positivity
    rw [hpt,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hpf.2]
  have hm : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
      (BitVec.ofInt w (a^(n+1):ℕ)) := by
    have hm' : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
        ((Function.update m 28 (m 42+m 23)) ((m 42+m 23).toInt)) := rfl
    rw [hm',hd,Function.update_of_ne (by omega : powTable+n ≠ 28),hpow]
  have hnxt : nxt = Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
      28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) := by
    dsimp only [nxt]
    rw [hm]
    funext x
    by_cases hx : x = 28 <;> by_cases hx' : x = 43 <;> simp [hx,hx']
  have h43 : mid 43 = BitVec.ofInt w (a^(n+1):ℕ) := by rw [hm,Function.update_self]
  have hmid (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 43) : mid x = m x := by
    rw [hm,Function.update_of_ne hy,Function.update_of_ne hx]
  have hread (k : ℕ) : EndStatement.exec P (k+2) (e+19) m = EndStatement.exec P k ppre.length mid := by
    have h : EndStatement.exec
        (pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost))) (k+2)
        pre.length m = EndStatement.exec
        (pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost))) k
        (pre.length+2) mid := by
      simpa [selectorDriverPowerRead,selectorDriverRegs,selectorPowerOps,mid,List.append_assoc] using
        SelectorRegisterOp.run_continue pre (selectorTaskGuard 25 43 (e+24) ++ qpost) selectorPowerOps m k
    simpa [hprog,hpre,hppre] using h
  have hguard (k : ℕ) : EndStatement.exec P (k+2) ppre.length mid =
      EndStatement.exec P k (if index < a^(n+1) then e+24 else pre'.length) nxt := by
    have h := selectorTaskGuard_continue ppre qpost mid 25 43 index (a^(n+1):ℕ) (e+24) k hw
      hlo hhi ((hmid 25 (by decide) (by decide)).trans hindex) h43
    have hcast : ((index:ℤ) < (a^(n+1):ℕ)) ↔ index < a^(n+1) := by exact_mod_cast Iff.rfl
    have hp₂' : ppre ++ selectorTaskGuard 25 43 (e+24) ++ qpost = P := by
      simpa only [List.append_assoc] using hp₂
    simpa only [hp₂',hppre,hpre',hcast,nxt,Nat.add_assoc] using h
  change EndStatement.exec P (t+(if index < a^(n+1) then 4 else 5)) (e+19) m =
    EndStatement.exec P t (if index < a^(n+1) then e+24 else e) _
  rw [← hnxt]
  by_cases h : index < a^(n+1)
  · simpa [h,Nat.add_assoc] using (hread (t+2)).trans (hguard t)
  · have hp' : pre' ++ (selectorDriverBranch e ++ (selectorDriverOutputLive e ++ ppost)) = P := by
      simpa only [pre',qpost,List.append_assoc] using hp₂
    have hj' : (nxt 4).toInt < 0 := by
      rw [hnxt,Function.update_of_ne (by decide : (4:ℤ) ≠ 28),
        Function.update_of_ne (by decide : (4:ℤ) ≠ 43)]
      exact hjump
    have hjump' : EndStatement.exec P (t+1) pre'.length nxt = EndStatement.exec P t e nxt := by
      simpa [hp',List.append_assoc] using
        selectorDriverBranch_continue pre' (selectorDriverOutputLive e ++ ppost) nxt e t hj'
    have hg : EndStatement.exec P (t+3) ppre.length mid = EndStatement.exec P (t+1) pre'.length nxt := by
      simpa [h,Nat.add_assoc] using hguard (t+1)
    simpa [h,Nat.add_assoc] using (hread (t+3)).trans (hg.trans hjump')


private theorem selectorLoaded_transfer {w : ℕ} {m m' : ℤ → BitVec w}
    {r : SelectorRecord} {p : ℤ} (h : r.Loaded m p)
    (hf : ∀ x : ℤ, p ≤ x → x < p+6 → m' x = m x) : r.Loaded m' p := by
  unfold SelectorRecord.Loaded at h ⊢
  rw [hf p (by omega) (by omega),hf (p+1) (by omega) (by omega),
    hf (p+2) (by omega) (by omega),hf (p+3) (by omega) (by omega),
    hf (p+4) (by omega) (by omega),hf (p+5) (by omega) (by omega)]
  exact h

/-- The fixed live output arm emits a complete dot and pushes exactly the
next requested radix index. The stack is below the emitted records. -/
theorem selectorTraversalDriver_outputLive {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base index head tail t : ℕ)
    (p stack temp coeff spaceTable offsetTable : ℤ)
    (hi : index < a^(n+1)) (hh : head < a) (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1))
    (hstack : 44 ≤ stack) (hsep : stack+6 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hrp : m 0 = BitVec.ofInt w p) (hsptr : m 20 = BitVec.ofInt w stack)
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (htag : m 22 = 2) (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail) (hb : m 33 = BitVec.ofInt w b)
    (hcoeff : m 34 = BitVec.ofInt w coeff) (ha : m 39 = BitVec.ofInt w a) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    let rank := selectorNextRank a head tail
    let advance := if head+1 < a then 12 else 15
    ∃ result, EndStatement.exec P (t+(29*b+40+advance)) (e+24) m = EndStatement.exec P t e result ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧ result 20 = BitVec.ofInt w (stack+6) ∧
      selectorPushPayload result stack (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) → (x < stack ∨ stack+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeOutput e ++ selectorDriverPowerRead ++
    selectorTaskGuard 25 43 (e+24) ++ selectorDriverBranch e
  let preDot := pre ++ selectorDriverRegs selectorPrepareDepth
  let preAdvance := preDot ++ selectorOutputHandler (e+28)
  let prePush := preAdvance ++ selectorOutputAdvance (e+79)
  let post := selectorDriverVisitCode e ++ selectorDriverChildCode e ++ after
  let postPush := selectorStackPushWords selectorStackTaskRegs ++ selectorDriverBranch e ++ post
  let advance := if head+1 < a then 12 else 15
  let rank := selectorNextRank a head tail
  let payload := (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words
  let setup := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  have hp : 44 ≤ p := by omega
  have hpre : pre.length = e+24 := by
    simp [pre,e,selectorDriverBeforeOutput_length,selectorDriverPowerRead,selectorDriverRegs,
      selectorPowerOps,selectorTaskGuard,selectorDriverBranch]
  have hdot : preDot.length = e+28 := by simp [preDot,hpre,selectorDriverRegs,selectorPrepareDepth]
  have hadvance : preAdvance.length = e+79 := by
    simp [preAdvance,hdot,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,Nat.add_assoc]
  have hpush : prePush.length = e+94 := by
    simp [prePush,hadvance,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,Nat.add_assoc]
  have hprog : pre ++ (selectorDriverRegs selectorPrepareDepth ++
      (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush))) = P := by
    simp only [P,selectorDriver_at_output,pre,post,postPush,selectorDriverOutputCode,selectorDriverOutputLive,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have hprogDot : preDot ++ selectorOutputHandler preDot.length ++
      (selectorOutputAdvance (e+79) ++ postPush) = P := by
    simpa only [preDot,hdot,List.append_assoc] using hprog
  have hprogAdvance : preAdvance ++ selectorOutputAdvance preAdvance.length ++ postPush = P := by
    rw [hadvance]
    simpa only [preAdvance,preDot,List.append_assoc] using hprog
  have hprogPush : prePush ++ selectorStackPushWords selectorStackTaskRegs ++ selectorDriverBranch e ++ post = P := by
    simpa only [prePush,preAdvance,preDot,postPush,List.append_assoc] using hprog
  obtain ⟨hs,ho,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hsetup (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 29) (hz : x ≠ 30) : setup x = m x := hf x hx hy hz
  let afterDot := t+13+advance
  let afterSetup := afterDot+(29*b+23)
  have hprepare : EndStatement.exec P (afterSetup+4) (e+24) m =
      EndStatement.exec P afterSetup preDot.length setup := by
    have h := SelectorRegisterOp.run_continue pre
      (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush))
      selectorPrepareDepth m afterSetup
    have hs' : selectorPrepareDepth.length = 4 := rfl
    have hPg : pre ++ selectorPrepareDepth.map SelectorRegisterOp.instr ++
        (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush)) = P := by
      simpa only [selectorDriverRegs,List.append_assoc] using hprog
    simpa only [hPg,hpre,hs',hdot,setup] using h
  obtain ⟨dot,hde,hrp',hc,hm,hdframe⟩ :=
    selectorOutputHandler_continue preDot (selectorOutputAdvance (e+79) ++ postPush) setup
      a b n base index head tail p temp coeff afterDot hi hw (by omega) hend
      ((hsetup 0 (by decide) (by decide) (by decide)).trans hrp)
      ((hsetup 1 (by decide) (by decide) (by decide)).trans h₁)
      ((hsetup 2 (by decide) (by decide) (by decide)).trans h₂)
      (by rwa [hsetup 4 (by decide) (by decide) (by decide)])
      ((hsetup 5 (by decide) (by decide) (by decide)).trans htemp)
      ((hsetup 24 (by decide) (by decide) (by decide)).trans hbase)
      ((hsetup 25 (by decide) (by decide) (by decide)).trans hindex)
      ((hsetup 26 (by decide) (by decide) (by decide)).trans hhead)
      ((hsetup 27 (by decide) (by decide) (by decide)).trans htail) hs ho
      ((hsetup 33 (by decide) (by decide) (by decide)).trans hb)
      ((hsetup 34 (by decide) (by decide) (by decide)).trans hcoeff)
  have hdotrun : EndStatement.exec P afterSetup preDot.length setup =
      EndStatement.exec P afterDot preAdvance.length dot := by
    rw [hprogDot] at hde
    simpa only [afterSetup,hdot,hadvance] using hde
  have hsmall (x : ℤ) (hx : x < 44) (h0 : x ≠ 0) (h3 : x ≠ 3) (h6 : x ≠ 6) (h7 : x ≠ 7)
      (h8 : x ≠ 8) (h9 : x ≠ 9) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : dot x = m x :=
    (hdframe x h0 h3 h6 h7 h8 h9 (Or.inl (by omega))).trans (hsetup x h28 h29 h30)
  have m1 : dot 1 = 1 := (hsmall 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁
  have m2 : dot 2 = 0 := (hsmall 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₂
  have m4 : (dot 4).toInt < 0 := by
    rw [hsmall 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hjump
  have m39 : dot 39 = BitVec.ofInt w a := (hsmall 39 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha
  obtain ⟨carried,hca,hidx,hhead',htail',hcframe⟩ :=
    selectorOutputAdvance_continue preAdvance postPush dot a index head tail (t+13)
      hw ha' hh m1 m2 m39
      ((hsmall 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hindex)
      ((hsmall 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hhead)
      ((hsmall 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans htail)
  have hcarryrun : EndStatement.exec P afterDot preAdvance.length dot =
      EndStatement.exec P (t+13) prePush.length carried := by
    have ha'' : 8+(if head+1 < a then 4 else 7) = advance := by simp [advance]; split <;> rfl
    rw [hprogAdvance] at hca
    simpa only [afterDot,hadvance,hpush,ha'',Nat.add_assoc] using hca
  have hcarried (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) (hx₆ : x ≠ 25) (hx₇ : x ≠ 26) (hx₈ : x ≠ 27) :
      carried x = dot x := hcframe x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
  have hfixed (x : ℤ) (hx : x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24) : carried x = m x := by
    rcases hx with h|h|h|h <;> subst x <;>
      (rw [hcarried _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact hsmall _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
  have hfields : selectorStackTaskRegs.map carried = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorStackTaskRegs,payload,SelectorBuildTask.words,hidx,hhead',htail',rank,
      hfixed 22 (by decide),hfixed 23 (by decide),hfixed 24 (by decide),htag,hn,hbase]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorStackTaskRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hc1 : carried 1 = 1 := (hcarried 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans m1
  have hc4 : (carried 4).toInt < 0 := by
    rw [hcarried 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact m4
  have hcsp : carried 20 = BitVec.ofInt w stack := (hfixed 20 (by decide)).trans hsptr
  obtain ⟨hpe,hps,hpayload,hpframe⟩ := selectorDriverPush_jump prePush post [] selectorStackTaskRegs
    carried stack payload e t hw hstack (by simp [selectorStackTaskRegs]; omega)
    hregs hfields hcsp hc1 hc4
  let result := selectorPushWordsState carried stack selectorStackTaskRegs
  have hpushrun : EndStatement.exec P (t+13) prePush.length carried = EndStatement.exec P t e result := by
    have hpg : prePush ++ (selectorStackPushWords selectorStackTaskRegs ++
        (selectorDriverBranch e ++ post)) = P := by
      simpa only [List.append_assoc] using hprogPush
    have he' : prePush ++ selectorDriverRegs [] ++ selectorStackPushWords selectorStackTaskRegs ++
        selectorDriverBranch e ++ post = P := by
      simpa only [selectorDriverRegs,List.map_nil,List.append_nil,List.append_assoc] using hpg
    rw [he'] at hpe
    simpa [selectorStackTaskRegs,result] using hpe
  have hrecord (x : ℤ) (hx : p ≤ x) : result x = dot x := by
    exact (hpframe x (by omega) (Or.inr (by simp [selectorStackTaskRegs]; omega))).trans
      (hcarried x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrp'' : result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) := by
    change selectorPushWordsState (List.foldl SelectorRegisterOp.apply carried []) stack selectorStackTaskRegs 0 = _
    rw [hpframe 0 (by decide) (Or.inl (by omega)),List.foldl_nil,hcarried 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hrp'
  refine ⟨result,?_,hrp'',by simpa [selectorStackTaskRegs,result] using hps,hpayload,?_,?_,?_⟩
  · have htime : afterSetup+4 = t+(29*b+40+advance) := by dsimp [afterSetup,afterDot]; omega
    have hcost : advance = (if head+1 < a then 12 else 15) := rfl
    simpa only [htime,hcost] using hprepare.trans (hdotrun.trans (hcarryrun.trans hpushrun))
  · exact selectorLoaded_transfer hc (fun x hx _ => hrecord x hx)
  · intro i j
    exact selectorLoaded_transfer (hm i j) (fun x hx _ => hrecord x (by
      have hi : (0:ℤ) ≤ i.val := by positivity
      have hj : (0:ℤ) ≤ j.val := by positivity
      omega))
  · intro x hx hs' hr
    have hx' : x ≠ 0 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧
        x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 20 ∧
        x ≠ 25 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hpframe x (by omega) (by simpa [selectorStackTaskRegs] using hs')).trans
      ((hcarried x (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans
        ((hdframe x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr).trans
          (hsetup x (by omega) (by omega) (by omega))))

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Physical stack order starts with the bottom continuation. -/
def selectorStackWords (tasks : List SelectorBuildTask) : List ℕ :=
  tasks.reverse.flatMap SelectorBuildTask.words

@[simp] theorem selectorStackWords_cons (task : SelectorBuildTask) (rest : List SelectorBuildTask) :
    selectorStackWords (task::rest) = selectorStackWords rest ++ task.words := by
  simp [selectorStackWords,List.reverse_cons,List.flatMap_append]

@[simp] theorem selectorStackWords_length (tasks : List SelectorBuildTask) :
    (selectorStackWords tasks).length = 6*tasks.length := by
  induction tasks with
  | nil => rfl
  | cons task tasks ih => simp [ih,Nat.mul_succ]

/-- Serialized stack contents over a contiguous memory region. -/
def SelectorStackData {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (words : List ℕ) : Prop :=
  ∀ i : Fin words.length, m (p+i.val) = BitVec.ofInt w (words.get i)

theorem selectorStackData_append {w : ℕ} (m : ℤ → BitVec w)
    (p : ℤ) (xs ys : List ℕ) :
    SelectorStackData m p (xs++ys) ↔
      SelectorStackData m p xs ∧ SelectorStackData m (p+xs.length) ys := by
  have htotal : (xs++ys).length = xs.length+ys.length := List.length_append
  constructor
  · intro h
    constructor
    · intro i
      have hi : i.val < (xs++ys).length := by rw [htotal]; omega
      have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left i.isLt
      exact (h ⟨i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget)
    · intro i
      have hi : xs.length+i.val < (xs++ys).length := by rw [htotal]; omega
      have hc : p+((xs.length+i.val:ℕ):ℤ) = p+(xs.length:ℤ)+i.val := by push_cast; omega
      have hget : (xs++ys)[xs.length+i.val] = ys[i.val] := by
        rw [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val)]
        simp
      have hs := (h ⟨xs.length+i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget)
      change m (p+((xs.length+i.val:ℕ):ℤ)) = _ at hs
      rw [hc] at hs
      exact hs
  · rintro ⟨h₁,h₂⟩ i
    by_cases hi : i.val < xs.length
    · have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left hi
      exact (h₁ ⟨i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget.symm)
    · have h'i : i.val < xs.length+ys.length := by simpa only [htotal] using i.isLt
      let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
      have hget : (xs++ys)[i.val] = ys[j.val] := List.getElem_append_right (by omega)
      have hc : p+xs.length+(j.val:ℤ) = p+i.val := by
        have hj : (j.val:ℤ) = (i.val:ℤ)-xs.length := Int.ofNat_sub (by omega)
        rw [hj]
        omega
      have hval := (h₂ j).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget.symm)
      rwa [← hc]

def SelectorStackLoaded {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (tasks : List SelectorBuildTask) : Prop :=
  m 20 = BitVec.ofInt w (p+6*(tasks.length:ℤ)) ∧ SelectorStackData m p (selectorStackWords tasks)

theorem selectorStackLoaded_split {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (h : SelectorStackLoaded m p (task::rest)) :
    m 20 = BitVec.ofInt w (p+6*(rest.length:ℤ)+6) ∧
      SelectorStackData m p (selectorStackWords rest) ∧
      SelectorStackData m (p+6*(rest.length:ℤ)) task.words := by
  obtain ⟨hp,hd⟩ := h
  rw [selectorStackWords_cons,selectorStackData_append,selectorStackWords_length] at hd
  have he : p+6*((task::rest).length:ℤ) = p+6*(rest.length:ℤ)+6 := by simp; omega
  rw [he] at hp
  exact ⟨hp,hd.1,by simpa using hd.2⟩

/-- Keep the older stack cells and place a suffix of replacement frames
above them in physical order. -/
theorem selectorStackLoaded_replace {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (fresh rest : List SelectorBuildTask)
    (hptr : m 20 = BitVec.ofInt w (p+6*(rest.length:ℤ)+6*(fresh.length:ℤ)))
    (hrest : SelectorStackData m p (selectorStackWords rest))
    (hnew : SelectorStackData m (p+6*(rest.length:ℤ)) (selectorStackWords fresh)) :
    SelectorStackLoaded m p (fresh++rest) := by
  have he : p+6*((fresh++rest).length:ℤ) = p+6*(rest.length:ℤ)+6*(fresh.length:ℤ) := by simp; omega
  have hw : selectorStackWords (fresh++rest) = selectorStackWords rest ++ selectorStackWords fresh := by
    simp [selectorStackWords,List.reverse_append,List.flatMap_append]
  refine ⟨by rwa [he],?_⟩
  rw [hw,selectorStackData_append,selectorStackWords_length]
  exact ⟨hrest,by simpa using hnew⟩

def selectorTraversalRunCost {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (stepCost : SelectorBuildTask → ℕ) : ℕ → List SelectorBuildTask → ℕ
  | 0, _ => 3
  | _+1, [] => 3
  | budget+1, task::rest => stepCost task +
      selectorTraversalRunCost weight stepCost budget ((task.step weight).2++rest)


def selectorTraversalEmission {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ)
    (emit : SelectorBuildTask → List O) : ℕ → List SelectorBuildTask → List O
  | 0, _ => []
  | _+1, [] => []
  | budget+1, task::rest => emit task ++
      selectorTraversalEmission weight emit budget ((task.step weight).2++rest)


/-- Compose deterministic per-task continuations at a statically computed
fuel. Local memory witnesses can depend on the continuation budget. -/
theorem selectorTraversalLoop_continue {w a b : ℕ} {O : Type}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (State : List SelectorBuildTask → List O → (ℤ → BitVec w) → Prop)
    (emit : SelectorBuildTask → List O) (stepCost : SelectorBuildTask → ℕ)
    (hstep : ∀ task rest emitted m, State (task::rest) emitted m → ∀ t,
      ∃ next, State ((task.step weight).2++rest) (emitted++emit task) next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+stepCost task) before.length m = EndStatement.exec
            (before ++ selectorTraversalDriver before.length ++ after) t before.length next)
    (hexit : ∀ emitted m, State [] emitted m → ∀ t,
      ∃ next, State [] emitted next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) (t+3) before.length m =
          EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next)
    (budget : ℕ) (tasks : List SelectorBuildTask) (emitted : List O)
    (m : ℤ → BitVec w) (hstart : State tasks emitted m)
    (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) (t : ℕ) :
    ∃ next, State [] (emitted++selectorTraversalEmission weight emit budget tasks) next ∧
      EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
        (t+selectorTraversalRunCost weight stepCost budget tasks) before.length m = EndStatement.exec
          (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next := by
  induction budget generalizing tasks emitted m with
  | zero =>
    have hnil : tasks = [] := hfin
    subst tasks
    obtain ⟨next,hs,he⟩ := hexit emitted m hstart t
    exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
  | succ budget ih =>
    cases tasks with
    | nil =>
      obtain ⟨next,hs,he⟩ := hexit emitted m hstart t
      exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
    | cons task rest =>
      let remaining := selectorTraversalRunCost weight stepCost budget ((task.step weight).2++rest)
      obtain ⟨mid,hmid,he⟩ := hstep task rest emitted m hstart (t+remaining)
      obtain ⟨next,hstate,hend⟩ := ih _ _ _ hmid hfin
      refine ⟨next,?_,?_⟩
      · simpa [selectorTraversalEmission,List.append_assoc] using hstate
      · simpa only [selectorTraversalRunCost,remaining,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          he.trans hend

def SelectorBuildTask.tag : SelectorBuildTask → Fin 3
  | .visit .. => 0
  | .children .. => 1
  | .outputs .. => 2

def SelectorBuildTask.handler (task : SelectorBuildTask) (entry : ℕ) : ℕ :=
  match task with
  | .visit .. => entry+107
  | .children .. => entry+151
  | .outputs .. => entry+19

def SelectorBuildTask.fetchCost : SelectorBuildTask → ℕ
  | .visit .. => 16
  | .children .. | .outputs .. => 18

/-- The raw driver consumes one represented task and preserves the
representation of the remaining stack. -/
theorem selectorTraversalDriver_fetch_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (t : ℕ) (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hstack : SelectorStackLoaded m stack (task::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+task.fetchCost) before.length m =
        EndStatement.exec P t (task.handler before.length) next ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 task.words ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  obtain ⟨hp,hr,ht⟩ := selectorStackLoaded_split m stack task rest hstack
  let addr := stack+6*(rest.length:ℤ)
  have htag : m (addr+6-6) = BitVec.ofInt w task.tag.val := by
    have h := ht ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩
    have he : task.words.get ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩ = task.tag.val := by
      cases task <;> rfl
    rw [he] at h
    simpa [addr] using h
  obtain ⟨next,he,hp',hdata,hframe⟩ := selectorTraversalDriver_fetch before after m stack
    (addr+6) task.tag t hw hbase (by dsimp [addr]; omega) hfit h₁ hs hp htag
  refine ⟨next,?_,⟨?_,?_⟩,?_,hframe⟩
  · cases task <;> simpa [SelectorBuildTask.tag,SelectorBuildTask.fetchCost,SelectorBuildTask.handler] using he
  · simpa [addr] using hp'
  · intro i
    have hx : 44 ≤ stack+(i.val:ℤ) := by omega
    exact (hframe _ (by omega) (by omega) (Or.inr (by omega))).trans (hr i)
  · intro i
    let j : Fin 6 := i.cast task.words_length
    have hv := hdata j
    have hw' := ht i
    have haddr : addr+6-6+(j.val:ℤ) = stack+6*(rest.length:ℤ)+i.val := by simp [addr,j]
    rw [haddr] at hv
    simpa [j] using hv.trans hw'


/-- Exact cost of a task, including fetch and its actual return jump. -/
def selectorTraversalStepCost (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit 0 .. => 34
  | .visit (_+1) .. => 44
  | .children _ _ _ _ digit => if digit < b then 55 else 21
  | .outputs n _ index head _ =>
    if index < a^(n+1) then 29*b+62+(if head+1 < a then 12 else 15) else 23


theorem selectorTraversalDriver_empty_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (t : ℕ)
    (hw : 0 < w) (hs : m 21 = BitVec.ofInt w stack) (hjump : (m 4).toInt < 0)
    (hstack : SelectorStackLoaded m stack []) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let next := Function.update m 28 0
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) next ∧ SelectorStackLoaded next stack [] := by
  have hp : m 20 = BitVec.ofInt w stack := by simpa using hstack.1
  refine ⟨selectorTraversalDriver_empty before after m stack t hw hs hp hjump,?_,?_⟩
  · simpa using hp
  · intro i
    exact i.elim0


theorem selectorStackData_transport {w : ℕ} {m m' : ℤ → BitVec w} (p : ℤ) (words : List ℕ)
    (h : SelectorStackData m p words) (hf : ∀ x : ℤ, p ≤ x → x < p+words.length → m' x = m x) :
    SelectorStackData m' p words := by
  intro j
  have hj : (j.val:ℤ) < words.length := by exact_mod_cast j.isLt
  exact (hf (p+j.val) (by omega) (by omega)).trans (h j)

theorem selectorTraversalDriver_enter_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack : ℤ) (n base ib stride t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hstack : SelectorStackLoaded m stack (.visit (n+1) base ib stride::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
    ∃ next, EndStatement.exec P (t+44) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit (n+1) base ib stride
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+28) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have ht : mid 41 = 2 := (hframe 41 (by decide) (by decide) (Or.inr (by decide))).trans htag
  have hd23 : mid 23 = BitVec.ofInt w (n+1:ℕ) := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := selectorTraversalDriver_enter before after mid
    n base ib stride t p (by omega) (by dsimp [p]; omega) hfit hnfit
    hm.1 hm1 hm2 hj ht hd23 hd24 hd25 hd26
  let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    change SelectorStackData next p ((SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words)
    exact hpayload
  refine ⟨next,?_,?_,?_⟩
  · exact hf.trans he
  · apply selectorStackLoaded_replace next stack fresh rest
    · exact hptr
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by dsimp [p]; omega)).trans
      (hframe x (by omega) (by omega) h.2.2.2)


theorem selectorTraversalDriver_child_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack spaceTable offsetTable : ℤ) (n base ib stride digit t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hdigit : digit < b) (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
    ∃ next, EndStatement.exec P (t+55) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+37) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm31 : mid 31 = BitVec.ofInt w spaceTable :=
    (hframe 31 (by decide) (by decide) (Or.inr (by decide))).trans hst
  have hm32 : mid 32 = BitVec.ofInt w offsetTable :=
    (hframe 32 (by decide) (by decide) (Or.inr (by decide))).trans hot
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd22 : mid 22 = 1 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := selectorTraversalDriver_child before after mid
    a b n base ib stride digit t p spaceTable offsetTable (by omega) (by dsimp [p]; omega)
    hfit hdigit hbfit ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩ hm31 hm32
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hspace)
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hoffset)
    hm.1 hm1 hm2 hj hd22 hm33 hd23 hd24 hd25 hd26 hd27
  let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
  have hfresh : fresh = [.visit n (selectorTraceChildBase a b n base ⟨digit,hdigit⟩)
        (ib+stride*digit) (stride*b), .children n base ib stride (digit+1)] := by
    simp [fresh,SelectorBuildTask.step,hdigit]
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    rw [hfresh]
    exact hpayload
  refine ⟨next,hf.trans he,?_,?_⟩
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 36 ∧ x ≠ 37 ∧ x ≠ 38 ∧
        (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by dsimp [p]; omega)).trans (hframe x (by omega) (by omega) h.2.2.2.2.2.2.2.2)


theorem selectorTraversalDriver_leaf_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack p zero : ℤ) (base ib stride t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hp : m 0 = BitVec.ofInt w p) (hz : m 35 = BitVec.ofInt w zero)
    (hstack : SelectorStackLoaded m stack (.visit 0 base ib stride::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+34) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack rest ∧
      next 0 = BitVec.ofInt w (p+6) ∧
      (selectorLeafRecord base ib zero).Loaded next p ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < p ∨ p+6 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit 0 base ib stride
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+18) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm0 : mid 0 = BitVec.ofInt w p := (hframe 0 (by decide) (by decide) (Or.inl (by decide))).trans hp
  have hm35 : mid 35 = BitVec.ofInt w zero := (hframe 35 (by decide) (by decide) (Or.inr (by decide))).trans hz
  have hd23 : mid 23 = 0 := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hrec,hend'⟩ := selectorTraversalDriver_leaf before after mid p base ib zero t
    (by omega) (by omega) hend hm0 hm1 hm2 hj hd23 hd24 hd25 hm35
  refine ⟨next,hf.trans he,⟨?_,?_⟩,hptr,hrec,?_⟩
  · rw [hend' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl hxh
    rw [selectorStackWords_length] at hxh
    have hxp : x < p := by push_cast at hxh; omega
    exact hend' x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hxp)
  · intro x hx ho
    have h : x ≠ 0 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 10 ∧ x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend' x (by omega) (by omega) (by omega) (by omega) (by omega) ho).trans
      (hframe x (by omega) (by omega) h.2.2.2.2.2.2)

theorem selectorTraversalDriver_endChildren_loaded {w a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (n base ib stride digit t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hdigit : b ≤ digit) (hdfit : (digit:ℤ)-b < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+21) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.children n base ib stride digit).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+3) hw hbase hfit h₁ hs hstack
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  have he := selectorTraversalDriver_endChildren before after mid b digit t (by omega) hdigit hdfit hj hm33 hd27
  let next := Function.update mid 28 (BitVec.ofInt w ((digit:ℤ)-b))
  have hn : ¬digit < b := by omega
  refine ⟨next,hf.trans he,?_,?_⟩
  · simp only [SelectorBuildTask.step,hn]
    refine ⟨hm.1,?_⟩
    apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact Function.update_of_ne (by omega) _ _
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (Function.update_of_ne hx'.2.1 _ _).trans (hframe x hx'.1 hx'.2.1 hx'.2.2)


/-- Fetch an output task and test its numeric bound using the runtime power
table. The task fields remain available in the output handler registers. -/
theorem selectorTraversalDriver_outputGate_loaded {w a : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 22 else 23
    ∃ next, EndStatement.exec P (t+cost) e m = EndStatement.exec P t target next ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 (SelectorBuildTask.outputs n base index head tail).words ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let gateCost := if index < a^(n+1) then 4 else 5
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+gateCost) hw hbase hfit h₁ hs hstack
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm42 : mid 42 = BitVec.ofInt w powTable :=
    (hframe 42 (by decide) (by decide) (Or.inr (by decide))).trans hpt
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have he := selectorTraversalDriver_outputGate before after mid a n index t powTable
    (by omega) ⟨by omega,hpf.2⟩ hlo hhi hj hd23 hd25 hm42
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hpow)
  let next := Function.update (Function.update mid 43 (BitVec.ofInt w (a^(n+1):ℕ)))
    28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hn (x : ℤ) (h28 : x ≠ 28) (h43 : x ≠ 43) : next x = mid x := by
    simp [next,h28,h43]
  refine ⟨next,?_,⟨?_,?_⟩,?_,?_⟩
  · have hcost : gateCost+task.fetchCost = (if index < a^(n+1) then 22 else 23) := by
      simp [gateCost,task,SelectorBuildTask.fetchCost]; split <;> rfl
    change EndStatement.exec _ (t+(if index < a^(n+1) then 22 else 23)) before.length m = _
    rw [← hcost,← Nat.add_assoc]
    exact hf.trans he
  · rw [hn 20 (by decide) (by decide)]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact hn x (by omega) (by omega)
  · intro i
    have hi : (i.val:ℤ) < 6 := by
      have hh : i.val < 6 := by simpa only [SelectorBuildTask.words_length] using i.isLt
      exact_mod_cast hh
    exact (hn _ (by omega) (by omega)).trans (hd i)
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ x ≠ 43 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hn x hx'.2.1 hx'.2.2.1).trans (hframe x hx'.1 hx'.2.1 hx'.2.2.2)


theorem selectorTraversalDriver_outputLive_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack p temp coeff powTable spaceTable offsetTable : ℤ)
    (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p)
    (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hi : index < a^(n+1)) (hh : head < a)
    (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hpowfit : (a^(n+1):ℕ) ≤ (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hpt : m 42 = BitVec.ofInt w powTable) (hst : m 31 = BitVec.ofInt w spaceTable)
    (hot : m 32 = BitVec.ofInt w offsetTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hrp : m 0 = BitVec.ofInt w p) (htemp : m 5 = BitVec.ofInt w temp)
    (hc : m 34 = BitVec.ofInt w coeff) (hb : m 33 = BitVec.ofInt w b) (ha : m 39 = BitVec.ofInt w a)
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let task := SelectorBuildTask.outputs n base index head tail
    let P := before ++ selectorTraversalDriver before.length ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ next, EndStatement.exec P (t+selectorTraversalStepCost a b task) before.length m =
        EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack ((task.step weight).2++rest) ∧
      next 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded next p ∧
      (∀ i : Fin b, selectorRecordsLoaded next (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let advance := if head+1 < a then 12 else 15
  let post := t+(29*b+40+advance)
  let pStack := stack+6*(rest.length:ℤ)
  have hlt : (index:ℤ) < (a^(n+1):ℕ) := by exact_mod_cast hi
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_outputGate_loaded before after m
    stack powTable n base index head tail post rest hw hbase (by omega) hpf
    (by omega) (by omega) h₁ hs hjump hpt hpow hstack
  have hj : (mid 4).toInt < 0 := by rw [hframe 4 (Or.inr (by decide))]; exact hjump
  have hd22 : mid 22 = 2 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w head := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w tail := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hpr,hs',hdata,hclear,hterms,hfr⟩ :=
    selectorTraversalDriver_outputLive before after mid a b n base index head tail t p pStack temp
      coeff spaceTable offsetTable hi hh (by omega) ha' (by dsimp [pStack]; omega) hfit hend
      ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩
      ((hframe 31 (Or.inr (by decide))).trans hst) ((hframe 32 (Or.inr (by decide))).trans hot)
      ((hframe _ (Or.inl (Or.inr hsp.1))).trans hspace) ((hframe _ (Or.inl (Or.inr hof.1))).trans hoffset)
      ((hframe 0 (Or.inr (by decide))).trans hrp) hm.1
      ((hframe 1 (Or.inr (by decide))).trans h₁) ((hframe 2 (Or.inr (by decide))).trans h₂) hj
      ((hframe 5 (Or.inr (by decide))).trans htemp) hd22 hd23 hd24 hd25 hd26 hd27
      ((hframe 33 (Or.inr (by decide))).trans hb) ((hframe 34 (Or.inr (by decide))).trans hc)
      ((hframe 39 (Or.inr (by decide))).trans ha)
  let fresh := (task.step weight).2
  have hfresh : fresh = [.outputs n base (index+1)
      (selectorNextRank a head tail).1 (selectorNextRank a head tail).2] := by
    simp [fresh,task,SelectorBuildTask.step,hi,hh]
  refine ⟨next,?_,?_,hpr,hclear,hterms,?_⟩
  · let P := before ++ selectorTraversalDriver before.length ++ after
    have hm' : EndStatement.exec P (post+22) before.length m =
        EndStatement.exec P post (before.length+24) mid := by simpa [hi,P] using hf
    have hex := hm'.trans he
    have htime : post+22 = t+selectorTraversalStepCost a b task := by
      simp [post,task,selectorTraversalStepCost,hi,← show (if head+1 < a then 12 else 15) = advance from rfl]
      omega
    rw [htime] at hex
    exact hex
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      have hxp : x < pStack := by dsimp [pStack]; push_cast at hxh; omega
      exact hfr x (Or.inl (by omega)) (Or.inl hxp) (Or.inl (by dsimp [pStack] at hxp; omega))
    · rw [hfresh]
      exact hdata
  · intro x hx hstack' hp'
    have hx' : (x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42] := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    exact (hfr x hx (by dsimp [pStack]; omega) hp').trans (hframe x hx')


theorem selectorTraversalDriver_endOutputs_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hindex : a^(n+1) ≤ index) (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+23) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.outputs n base index head tail).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hini : ((a^(n+1):ℕ):ℤ) ≤ index := by exact_mod_cast hindex
  obtain ⟨next,he,hs',_,hf⟩ := selectorTraversalDriver_outputGate_loaded before after m
    stack powTable n base index head tail t rest hw hbase hfit hpf (by omega) hhi h₁ hs hjump hpt hpow hstack
  have hn : ¬index < a^(n+1) := by omega
  refine ⟨next,by simpa [hn] using he,?_,hf⟩
  simpa [SelectorBuildTask.step,hn] using hs'

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Addresses used for table lookup and signed loop guards stay within
the initial depth and the corresponding radix counters. -/
def SelectorBuildTask.bounded (a b depth : ℕ) : SelectorBuildTask → Prop
  | .visit n .. => n ≤ depth
  | .children n _ _ _ d => n < depth ∧ d ≤ b
  | .outputs n _ index _ _ => n < depth ∧ index ≤ a^(n+1)

theorem SelectorBuildTask.step_bounded {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (depth : ℕ) (task : SelectorBuildTask) (ht : task.bounded a b depth) :
    ∀ next ∈ (task.step weight).2, next.bounded a b depth := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => simp [SelectorBuildTask.step]
    | succ n =>
      have h : n < depth := ht
      simp [SelectorBuildTask.step,SelectorBuildTask.bounded,h]
  | children n base ib stride d =>
    have hn : n < depth := ht.1
    by_cases hd : d < b
    · have h₁ : n ≤ depth := by omega
      have h₂ : d+1 ≤ b := hd
      simp [SelectorBuildTask.step,hd,SelectorBuildTask.bounded,h₁,hn,h₂]
    · simp [SelectorBuildTask.step,hd]
  | outputs n base i head tail =>
    by_cases hi : i < a^(n+1)
    · by_cases hh : head < a
      · have hn : n < depth := ht.1
        have h' : i+1 ≤ a^(n+1) := hi
        simp [SelectorBuildTask.step,hi,hh,SelectorBuildTask.bounded,hn,h']
      · simp [SelectorBuildTask.step,hi,hh]
    · simp [SelectorBuildTask.step,hi]

theorem selectorTraversalRemainingFuel_cons {a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (ht : task.Valid a) :
    ((((task.step weight).2++rest).map (SelectorBuildTask.fuel a b)).sum)+1 =
      (((task::rest).map (SelectorBuildTask.fuel a b)).sum) := by
  have h := SelectorBuildTask.step_fuel weight task ht
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

/-- A record reserve of one full dot per pending virtual task covers each
execution branch. This intentionally charges non-emitting cases as well. -/
theorem selectorTraversalRecordReserve_step {cap p count next limit : ℤ}
    (hsize : count ≤ cap) (hbudget : p+cap*(next+1) < limit) :
    p+count+cap*next < limit := by
  rw [mul_add,mul_one] at hbudget
  omega

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Explicit coefficient cells allow repeated coefficient values at
different row positions. -/
def selectorPositionalMaddRecords {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) : List SelectorRecord :=
  (List.ofFn fun j => selectorMaddRecords temp (coefficient j) (source j) dest).flatten

def selectorPositionalDotRecords {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) : List SelectorRecord :=
  selectorClearRecord dest :: selectorPositionalMaddRecords temp dest source coefficient

theorem selectorPositionalMaddRecords_length {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) :
    (selectorPositionalMaddRecords temp dest source coefficient).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons,List.length_append]
    change 2+(selectorPositionalMaddRecords temp dest (fun j => source j.succ)
      (fun j => coefficient j.succ)).length = _
    rw [ih]
    omega

private theorem selectorMaddRecordPair_eval {w : ℕ} (m : ℤ → BitVec w) (temp coef : ℤ)
    (dest src : ℕ) (ht : (dest:ℤ) ≠ temp) :
    (selectorMaddRecords temp coef src dest).foldl (fun state r => r.apply state) m =
      Function.update (Function.update m temp (m coef*m src)) dest (m dest+m coef*m src) := by
  simp [selectorMaddRecords,SelectorRecord.apply,Function.update_of_ne ht]

private theorem selectorPositionalMaddRecords_run {w n : ℕ} {I : Type}
    (input : I → ℤ) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ) (weight : Fin n → ℤ)
    (ht : (dest:ℤ) ≠ temp) (hs : ∀ j, (source j:ℤ) ≠ temp)
    (hc : ∀ j, coefficient j ≠ temp ∧ coefficient j ≠ dest)
    (hw : ∀ j, m (coefficient j) = BitVec.ofInt w (weight j))
    (hmem : ∀ x : ℕ, (x:ℤ) ≠ temp → m x = BitVec.ofInt w (mem x)) :
    ∀ x : ℕ, (x:ℤ) ≠ temp →
      (selectorPositionalMaddRecords temp dest source coefficient).foldl
        (fun state r => r.apply state) m x =
      BitVec.ofInt w
        (SelectorTraceOp.run input (List.ofFn fun j => .madd dest (source j) (weight j)) mem x) := by
  induction n generalizing m mem with
  | zero => exact hmem
  | succ n ih =>
    intro x hx
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons,List.foldl_append,
      SelectorTraceOp.run_cons]
    rw [selectorMaddRecordPair_eval m temp (coefficient 0) dest (source 0) ht]
    let m' := Function.update (Function.update m temp (m (coefficient 0)*m (source 0))) dest
      (m dest+m (coefficient 0)*m (source 0))
    let mem' := SelectorTraceOp.step input mem (.madd dest (source 0) (weight 0))
    have hm' (y : ℕ) (hy : (y:ℤ) ≠ temp) : m' y = BitVec.ofInt w (mem' y) := by
      by_cases h : y = dest
      · subst y
        dsimp only [m']
        rw [Function.update_self,hmem dest ht,hw 0,hmem _ (hs 0)]
        simp [mem',SelectorTraceOp.step,BitVec.ofInt_add,BitVec.ofInt_mul]
      · have h' : (y:ℤ) ≠ dest := by exact_mod_cast h
        simp [m',mem',SelectorTraceOp.step,Function.update_of_ne h',Function.update_of_ne hy,
          Function.update_of_ne h,hmem y hy]
    have hcoeff' (j : Fin n) : m' (coefficient j.succ) = BitVec.ofInt w (weight j.succ) := by
      rw [show m' (coefficient j.succ) = m (coefficient j.succ) from by
        simp only [m',Function.update_of_ne (hc j.succ).1,Function.update_of_ne (hc j.succ).2]]
      exact hw j.succ
    exact ih m' mem' (fun j => source j.succ) (fun j => coefficient j.succ) (fun j => weight j.succ)
      (fun j => hs j.succ) (fun j => hc j.succ) hcoeff' hm' x hx

/-- Running the positional records simulates the same dot product in
word arithmetic. Repeated coefficients need only carry the same value. -/
theorem selectorPositionalDotRecords_run {w n : ℕ} {I : Type}
    (input : I → ℤ) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ) (weight : Fin n → ℤ)
    (ht : (dest:ℤ) ≠ temp) (hs : ∀ j, (source j:ℤ) ≠ temp)
    (hc : ∀ j, coefficient j ≠ temp ∧ coefficient j ≠ dest)
    (hw : ∀ j, m (coefficient j) = BitVec.ofInt w (weight j))
    (hmem : ∀ x : ℕ, (x:ℤ) ≠ temp → m x = BitVec.ofInt w (mem x)) :
    ∀ x : ℕ, (x:ℤ) ≠ temp →
      (selectorPositionalDotRecords temp dest source coefficient).foldl
        (fun state r => r.apply state) m x =
      BitVec.ofInt w (SelectorTraceOp.run input (selectorTraceDot dest source weight) mem x) := by
  let m' := Function.update m (dest:ℤ) 0
  let mem' := Function.update mem dest 0
  have hclear : (selectorClearRecord (dest:ℤ)).apply m = m' := by
    simp [selectorClearRecord,SelectorRecord.apply,m']
  have hm' (x : ℕ) (hx : (x:ℤ) ≠ temp) : m' x = BitVec.ofInt w (mem' x) := by
    by_cases h : x = dest
    · subst x
      simp [m',mem']
    · have h' : (x:ℤ) ≠ dest := by exact_mod_cast h
      rw [show m' x = m x from Function.update_of_ne h' _ _,
        show mem' x = mem x from Function.update_of_ne h _ _,hmem x hx]
  have hc' (j : Fin n) : m' (coefficient j) = BitVec.ofInt w (weight j) :=
    (Function.update_of_ne (hc j).2 _ _).trans (hw j)
  intro x hx
  simp only [selectorPositionalDotRecords,List.foldl_cons,selectorTraceDot,SelectorTraceOp.run_cons,hclear]
  exact selectorPositionalMaddRecords_run input m' mem' temp dest source coefficient weight
    ht hs hc hc' hm' x hx


theorem selectorRecordsLoaded_append {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (xs ys : List SelectorRecord) (hx : selectorRecordsLoaded m p xs)
    (hy : selectorRecordsLoaded m (p+6*(xs.length:ℤ)) ys) :
    selectorRecordsLoaded m p (xs++ys) := by
  intro i
  by_cases hi : i.val < xs.length
  · have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left hi
    change (xs++ys)[i.val].Loaded m _
    rw [hget]
    exact hx ⟨i.val,hi⟩
  · have ht : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    have hget : (xs++ys)[i.val] = ys[j.val] := List.getElem_append_right (by omega)
    have hj : (j.val:ℤ) = (i.val:ℤ)-xs.length := Int.ofNat_sub (by omega)
    have he : p+6*(xs.length:ℤ)+6*(j.val:ℤ) = p+6*(i.val:ℤ) := by rw [hj]; omega
    have hf := hy j
    rw [he] at hf
    change (xs++ys)[i.val].Loaded m _
    rw [hget]
    exact hf

private theorem selectorPositionalMaddRecords_loaded {w n : ℕ} (m : ℤ → BitVec w)
    (p temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ)
    (h : ∀ i : Fin n, selectorRecordsLoaded m (p+12*(i.val:ℤ))
      (selectorMaddRecords temp (coefficient i) (source i) dest)) :
    selectorRecordsLoaded m p (selectorPositionalMaddRecords temp dest source coefficient) := by
  induction n generalizing p with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons]
    apply selectorRecordsLoaded_append
    · simpa using h 0
    · have hlen : (selectorMaddRecords temp (coefficient 0) (source 0) dest).length = 2 := rfl
      rw [hlen]
      have h' (i : Fin n) : selectorRecordsLoaded m (p+12+12*(i.val:ℤ))
          (selectorMaddRecords temp (coefficient i.succ) (source i.succ) dest) := by
        have he : p+12*((i.succ).val:ℤ) = p+12+12*(i.val:ℤ) := by simp; omega
        simpa only [he] using h i.succ
      exact ih (p+12) (fun j => source j.succ) (fun j => coefficient j.succ) h'

/-- Convert the separate reset and term contracts of the raw emitter to
the contiguous record sequence expected by the fixed interpreter. -/
theorem selectorPositionalDotRecords_loaded {w n : ℕ} (m : ℤ → BitVec w)
    (p temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ)
    (hc : (selectorClearRecord dest).Loaded m p)
    (ht : ∀ i : Fin n, selectorRecordsLoaded m (p+6+12*(i.val:ℤ))
      (selectorMaddRecords temp (coefficient i) (source i) dest)) :
    selectorRecordsLoaded m p (selectorPositionalDotRecords temp dest source coefficient) := by
  change selectorRecordsLoaded m p ([selectorClearRecord dest] ++
    selectorPositionalMaddRecords temp dest source coefficient)
  apply selectorRecordsLoaded_append
  · intro i
    fin_cases i
    change (selectorClearRecord (dest:ℤ)).Loaded m (p+6*(0:ℤ))
    simpa only [mul_zero,add_zero] using hc
  · exact selectorPositionalMaddRecords_loaded m (p+6) temp dest source coefficient ht

end APSPResearch

end
end
